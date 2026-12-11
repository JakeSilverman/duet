open Syntax
open BatPervasives
open Vas
module V = Linear.QQVector
module M = Linear.QQMatrix
module Z = Linear.ZZVector
module Q = Quantifier
module TF = TransitionFormula
module Int = SrkUtil.Int
module IS = Iteration.Solver
module PLT = PolyhedronLatticeTiling
include Log.Make(struct let name = "srk.vass" end)

let closure solver =
  Iteration.closure
    (Iteration.product [Iteration.LossyTranslation.exp; Iteration.PolyhedronGuard.exp])
    solver

(* TODO: Experiment with affine hull of phi as scc transition function *)
(* sccvass is a vass abstraction such that
 * the control states (vertices) form a strongly connected
 * component.
 * graph[i][j] contains the set of vas transformers from
 * control state i to control state j (empty if no edge).
 * vas transformers must overapproximate transitions from 
 * transition states that model i to transition states that model 
 * j when s_lst is used as lin simulation.
 *
 * s_lst (simulation list) defined as in vas:
 *
 * Each matrix in S_lst starts at the 0th row. No S_lst
 * may contain the column representing all 0s.
 * The first row of the first item
 * in S_lst is matched with the first row of "a" and "b"
 * in a given transformer.
 *
 * There is exactly one item in S_lst for each coherence class
 * of V. A coherence class is defined as a set of rows that
 * reset together in every transformer.
 *
*)
type 'a sccvas = 
  { control_states : ('a formula) array;
    graph : vas array array;
    s_lst : M.t list
  }

(* vasses are the set of maximal sccvass
 * that can be formed for the derived control states
 *
 * formula is the initial formula used for this abstract
 * interpretation procedure (consider replacing with affine hull)
 *
 * sink is the end state; all paths in closure must terminate here.
 * Must at least overapproximate possible "post-states".
*)
type 'a t = {
  vasses : 'a sccvas array;
  condensation : bool array array;
  formula : 'a formula;
  sink : 'a formula
}


(* Adjacency matrix with boolean true in g[i][j] if
 * edge from i to j.*)
module BoolGraph = struct
  type t = bool array array
  module V = Int
  let is_directed = true
  let iter_vertex f g =
    BatEnum.iter f (0 -- (Array.length g - 1))
  let iter_succ f g v = Array.iteri (fun ind ele -> if ele then f ind ) g.(v)
  let fold_vertex f g a = BatEnum.fold (fun acc v -> f v acc) a (0 -- (Array.length g - 1))
  let fold_succ f g v a = BatArray.fold_righti 
      (fun ind ele acc -> if ele then f ind acc else acc) g.(v) a
end
(* Adjacency matrix; g[i][j] has set of vas transformers
 * v which represent transformers that can be taken from i to j*)
module VassGraph = struct
  type t = vas array array
  module V = Int
  let is_directed = true
  let iter_vertex f g =
    BatEnum.iter f (0 -- (Array.length g - 1))
  let iter_succ f g v = Array.iteri 
      (fun ind ele -> if not (TSet.is_empty ele) then f ind ) g.(v)
  let fold_vertex f g a = BatEnum.fold (fun acc v -> f v acc) a (0 -- (Array.length g - 1))
  let fold_succ f g v a = BatArray.fold_righti 
      (fun ind ele acc -> if not (TSet.is_empty ele) then f ind acc else acc) g.(v) a
end

module BGraphComp = Graph.Components.Make(BoolGraph)
module BGraphTrav = Graph.Traverse.Dfs(BoolGraph)
module BGraphTopo = Graph.Topological.Make(BoolGraph)
module GraphComp = Graph.Components.Make(VassGraph) 
module GraphTrav = Graph.Traverse.Dfs(VassGraph)



let mk_all_nonnegative srk terms =
  terms
  |> List.map (mk_leq srk (mk_zero srk))
  |> mk_and srk

let unify matrices =
  BatList.enum matrices
  /@ M.rowsi
  |> BatEnum.concat
  |> BatEnum.map snd
  |> BatList.of_enum
  |> M.of_rows

let map_terms srk xs = List.map (fun (var : Syntax.symbol) -> mk_const srk var) xs

(*Determine if there exists a transition from cs1 to cs2
 * using transition system phi*)
let exists_transition srk cs1 cs2 tr_symbols phi =
  let postify = substitute_map srk (TF.post_map srk tr_symbols) in
  Smt.is_sat srk (mk_and srk [cs1; postify cs2; phi]) != `Unsat

(*Compute boolean adjacency graph of control states for transition system phi*)
let compute_edges srk tr_symbols c_states phi =
  let graph = Array.make_matrix (Array.length c_states) (Array.length c_states) false in
  BatArray.iteri (fun ind1 arr ->
      BatArray.modifyi (fun ind2 _ ->
          exists_transition srk c_states.(ind1) c_states.(ind2) tr_symbols phi)
        arr)
    graph;
  graph


(* Enumerate the destinations of one source in a solver that already
   contains the common edge relation. One UNSAT check can finish a row. *)
let row_edges srk pairs states phi =
  let n = Array.length states in
  if n < 3 || get_theory srk <> `LIRA then compute_edges srk pairs states phi else
  let post = Array.map (substitute_map srk (TF.post_map srk pairs)) states in
  let phi = if n < 16 || size phi < 300 then phi else
    let keep = Array.fold_left (fun set p -> Symbol.Set.union set (symbols p)) Symbol.Set.empty
        (Array.append states post) in
    LocalDefs.simplify srk keep phi in
  let graph = Array.make_matrix n n false in
  let solver = Smt.StdSolver.make srk in
  Smt.StdSolver.add solver [phi];
  let rec solve_row i remaining = match remaining with
    | [] -> ()
    | js ->
      let union = mk_or srk (List.map (Array.get post) js) in
      match Smt.StdSolver.get_model ~assumptions:[union] solver with
      | `Unsat -> ()
      | `Unknown ->
        List.iter (fun j -> graph.(i).(j) <- exists_transition srk states.(i) states.(j) pairs phi) js
      | `Sat m ->
        let found,rest = List.partition (fun j -> Interpretation.evaluate_formula m post.(j)) js in
        if found = [] then List.iter (fun j ->
            graph.(i).(j) <- exists_transition srk states.(i) states.(j) pairs phi) js
        else begin
          List.iter (fun j -> graph.(i).(j) <- true) found; solve_row i rest
        end in
  Array.iteri (fun i state ->
      Smt.StdSolver.push solver;
      Fun.protect ~finally:(fun () -> Smt.StdSolver.pop solver 1)
        (fun () -> Smt.StdSolver.add solver [state];solve_row i (List.init n Fun.id))) states;
  graph

(*TODO: make pretty print prettier*)
let pp solver formatter vasses =
  let srk = IS.get_context solver in
  BatArray.iteri (fun ind sccvas ->
      Format.fprintf formatter "Vass %n has the following control states \n" ind;
      BatArray.iteri (fun ind2 lab -> Format.fprintf formatter "Label %n is %a \n" ind2 (Formula.pp srk) (lab)) sccvas.control_states;
      Format.fprintf formatter "END LABELS \n\n" ;
      Format.fprintf formatter "Vass %n has the following graph \n" ind;
      BatArray.iteri (fun ind arr ->
          BatArray.iteri (fun ind2 trans ->
              Format.fprintf formatter "Num connections from control state %d to control state %d is: %d \n" ind ind2 (TSet.cardinal trans);
              TSet.iter (fun trans ->
                  Format.fprintf formatter "Label %d admits trans a: %a b: %a \n" ind (Z.pp) trans.a (V.pp) trans.b) trans) arr) sccvas.graph;
      Format.fprintf formatter "END PRINT GRAPH \n\n";
      Format.fprintf formatter "Vass %n has the following alphas \n" ind;
      BatList.iter (fun alph -> Format.fprintf formatter "Matrix %a\n" (M.pp) alph) sccvas.s_lst) vasses.vasses

(*Computes vass for a given list of control states and formula*)
let compute_single_scc_vass ?(exists=fun _ -> true) srk tr_symbols cs_lst possible phi =
  (* Restrict phi to configurations that model a control state *)
  (*pre_graph represents adjacency (transformers, sim) graph for control states
   * prior to converting all cells of graph to use same sim matrix*)
  let pre_graph = BatArray.init 
      (List.length cs_lst) 
      (fun _ -> (BatArray.init 
                   (List.length cs_lst) 
                   (fun _ -> (TSet.empty,[]))))
  in
  (*Populate graph with transformers between two control states*)
  let abstract formula =
    Vas.abstract (IS.make srk (TF.make ~exists formula tr_symbols))
  in
  let postify = substitute_map srk (TF.post_map srk tr_symbols) in
  BatArray.iteri (fun ind1 arr ->
      BatArray.modifyi (fun ind2 _ ->
          let {v; s_lst} =
            if not (possible ind1 ind2) then Vas.mk_bottom tr_symbols else
            abstract
              (mk_and srk 
                 [(List.nth cs_lst ind1); 
                  postify (List.nth cs_lst ind2);
                  phi]) 
          in
          (v, s_lst))
        arr
    ) pre_graph; 
  (* Computes list of lin transformation that determines
   * how to transform each cell of pregraph to use same sim matrix
   * Also computes the sim matrix that will be used *)
  let imglist, s_lst =
    let sim =
      List.map (fun (_, x') -> V.of_term QQ.one (Linear.dim_of_sym x')) tr_symbols
      |> M.of_rows
    in
    BatArray.fold_left
      (fun (imglst, s_lst) arr ->
         BatArray.fold_left 
           (fun (imglist, s_lst) (_, pregraph_s_lst) ->
              let r1, r2, s_lst' = coprod_find_transformation s_lst pregraph_s_lst in
              (r1, r2) :: imglist, s_lst') 
           (imglst, s_lst) arr) 
      ([], [sim]) pre_graph
  in
  (*Will hold transformer adjacency graph such that each cell uses same sim matrix*)
  let graph = BatArray.init 
      (List.length cs_lst) 
      (fun _ -> 
         (BatArray.init (List.length cs_lst) 
            (fun _ -> (TSet.empty))))
  in
  let image_mul left right =
    M.rowsi left |> BatEnum.fold (fun result (i, row) ->
      let product = M.vector_left_mul row right in
      let rebuilt = V.enum product |> BatEnum.fold (fun acc (coefficient, j) ->
        V.add_term coefficient j acc) V.zero in
      M.add_row i rebuilt result) M.zero
  in
  let rec apply_images base_img imglist ind1 ind2 =
    match imglist with
    | (r1, r2) :: tl ->
      let r1 = unify r1 in
      let r2 = unify r2 in
      let r1' = image_mul base_img r1 in
      let r2' = image_mul base_img r2 in
      let (v, _) = pre_graph.(ind1).(ind2) in
      let v' = coprod_compute_image v [r2'] in
      graph.(ind1).(ind2)<-v';
      let ind1', ind2' = if ind2 = 0 then ind1 - 1, (List.length cs_lst) - 1
        else ind1, ind2 - 1 in
      apply_images r1' tl ind1' ind2'
    | [] -> ()
  in
  let dimensions = SrkUtil.Int.Set.elements (M.row_set (unify s_lst)) in
  apply_images (M.identity dimensions) imglist
    ((List.length cs_lst) - 1) ((List.length cs_lst) - 1);
  {control_states=Array.of_list cs_lst;graph;s_lst}

(* Project a formula onto the symbols that satisfy the "exists"
   predicate, and convert to DNF *)
let normalize_integrality srk plt =
  let module Vec = Linear.QQVector in
  let reduce v =
    Vec.fold (fun dim k result ->
        let integral =
          match Linear.sym_of_dim dim with
          | None -> dim = Linear.const_dim
          | Some symbol -> typ_symbol srk symbol = `TyInt
        in
        let k = if integral then QQ.sub k (QQ.of_zz (QQ.floor k)) else k in
        Vec.add_term k dim result) v Vec.zero
  in
  let normalized xs = List.map reduce xs |> List.sort_uniq Vec.compare in
  let lattice_part =
    normalized (PLT.lattice_part plt) |> List.filter (fun v -> not (Vec.equal v Vec.zero))
  in
  let tiling_part = normalized (PLT.tiling_part plt) in
  PLT.make_plt_constraints ~lattice_part ~tiling_part (PLT.poly_part plt)

let project_dnf srk exists phi =
  (* PLT model-based projection requires LIRA atoms: linearize (sound
     over-approximation), then eliminate floor/mod/div and ite, and push
     negations into atoms. *)
  let phi =
    (if Sys.getenv_opt "DIAG_PRE" = Some "exactfirst" then
       Nonlinear.linearize srk (eliminate_floor_mod_div srk phi)
     else Nonlinear.linearize srk phi)
    |> eliminate_floor_mod_div srk
    |> eliminate_ite srk
    |> rewrite srk ~down:(pos_rewriter srk)
    |> SrkSimplify.simplify_terms srk
  in
  let exception Cover_budget in
  let enumerate use_lattice =
  let module Solver = Smt.StdSolver in
  let solver = Solver.make srk in
  Solver.add solver [phi];
  let elim dim =
    match Linear.sym_of_dim dim with
    | None -> false
    | Some k -> not (exists k)
  in
  let rec go count cubes =
    match Solver.get_model solver with
    | `Unsat -> cubes
    | `Unknown -> assert false
    | `Sat _ when use_lattice && count >= 16 -> raise Cover_budget
    | `Sat m ->
       match PLT.select_cube srk phi m with
       | None -> assert false
       | Some cube ->
          let valuation i =
            match Linear.sym_of_dim i with
            | Some k -> Interpretation.real m k
            | None -> QQ.one
          in
          let cube =
            (if use_lattice
             then PLT.plt_of_cube cube
             else PLT.make_plt_constraints (PLT.poly_part (PLT.plt_of_cube cube)))
            |> PLT.local_project_plt ~elim valuation
            |> normalize_integrality srk
            |> PLT.formula_of_plt srk
          in
          Solver.add solver [mk_not srk cube];
          go (count + 1) (cube :: cubes)
  in
  go 0 []
  in
  try enumerate true with Cover_budget ->
    if Sys.getenv_opt "DIAG_TRACE" = Some "1" then Printf.eprintf "DIAG_POLY_FALLBACK after 16 projected cubes\n%!";
    enumerate false

(*Given a set of control, combine control states that overlap*)
let get_largest_polyhedrons srk control_states =
  let rec intersect_ele non_intersect ele unchecked changed =
    match unchecked with
    | [] -> non_intersect, ele, changed
    | hd :: tl ->
      let solver = Smt.StdSolver.make srk in
      let phi = (rewrite srk ~down:(pos_rewriter srk) (mk_and srk [ele; hd])) in 
      Smt.StdSolver.add solver [phi];
      match Smt.StdSolver.get_model solver with
      | `Unsat -> intersect_ele (hd :: non_intersect) ele tl changed
      | `Unknown -> assert false
      | `Sat _ -> intersect_ele non_intersect (mk_or srk [ele; hd]) tl true
  in

  let rec loop_states front back =
    match back with
    | [] -> front
    | hd :: tl ->
      let back', ele, changed = intersect_ele [] hd tl false in
      if changed = true 
      then loop_states front (ele :: back')
      else loop_states (ele :: front) back'
  in
  loop_states [] control_states

(*Compute control states using projection to pre transition states.
 * Also compute sink*)
(* Close each projected pre-state cube after the complete DNF has been
   enumerated. The original cubes still block models during enumeration. *)
let closure_policy = match Sys.getenv_opt "DUET_VASS_CLOSURE" with
  | None | Some "original" -> `Original
  | Some "typed" -> `Typed
  | Some "polyhedral" -> `Polyhedral
  | Some s -> invalid_arg ("unknown VASS closure policy: " ^ s)

let rec close_halfspaces srk phi =
  match Formula.destruct srk phi with
  | `And terms ->
    let closed = List.map (close_halfspaces srk) terms in
    if List.for_all2 Formula.equal terms closed then phi else mk_and srk closed
  | `Atom (`Arith (`Lt, a, b)) -> mk_leq srk a b
  | _ -> phi

let rec ordinary_polyhedron srk phi =
  match Formula.destruct srk phi with
  | `And terms -> List.for_all (ordinary_polyhedron srk) terms
  | `Atom (`Arith _) | `Tru | `Fls -> true
  | _ -> false

(* Fix discrete coordinates, and quantify over a nearby point in every
   positive-radius open box in the remaining coordinates. *)
let mixed_closure srk real_symbols phi =
  let radius = mk_symbol srk ~name:"radius" `TyReal in
  let eps = mk_const srk radius in
  let map, nearby, distances =
    Symbol.Set.fold (fun x (map, nearby, distances) ->
      let y = mk_symbol srk ~name:"nearby" `TyReal in
      let v = mk_const srk x and w = mk_const srk y in
      (Symbol.Map.add x w map, y :: nearby,
       mk_lt srk (mk_sub srk w v) eps :: mk_lt srk (mk_sub srk v w) eps :: distances))
      real_symbols (Symbol.Map.empty, [], [])
  in
  let in_box = mk_and srk (substitute_map srk map phi :: distances) in
  let exists_nearby = List.fold_right (mk_exists_const srk) nearby in_box in
  mk_forall_const srk radius
    (mk_or srk [mk_leq srk eps (mk_zero srk); exists_nearby])
  |> SrkZ3.qe srk

let close_control_cubes srk cubes =
  let discrete = ref 0 and rational = ref 0 and mixed = ref 0 in
  let changed = ref 0 in
  let close phi =
    let vars = symbols phi in
    let reals = Symbol.Set.filter (fun x -> typ_symbol srk x = `TyReal) vars in
    let shape =
      if Symbol.Set.is_empty reals then (incr discrete; `Discrete)
      else if Symbol.Set.equal reals vars && ordinary_polyhedron srk phi
      then (incr rational; `Rational)
      else (incr mixed; `Mixed)
    in
    let closed = match closure_policy, shape with
      | `Original, _ | `Typed, `Discrete -> phi
      | `Polyhedral, _ | `Typed, `Rational -> close_halfspaces srk phi
      | `Typed, `Mixed -> mixed_closure srk reals phi
    in
    if not (Formula.equal closed phi) then incr changed;
    closed
  in
  let result = List.map close cubes in
  if Sys.getenv_opt "CLOSURE_STATS" = Some "1" then
    Printf.eprintf "CLOSURE_CUBES %d %d %d %d\n" !discrete !rational !mixed !changed;
  result

let get_control_states srk tf =
  let tr_symbols = TF.symbols tf in
  let pre_symbols = TF.pre_symbols tr_symbols in
  let post_symbols = TF.post_symbols tr_symbols in
  let exists_pre x =
    TF.exists tf x && not (Symbol.Set.mem x post_symbols)
  in
  let exists_post x =
    TF.exists tf x && not (Symbol.Set.mem x pre_symbols)
  in
  let control_states = project_dnf srk exists_pre (TF.formula tf) in
  (*sink can also just be true given while exact phi used as transition to sink*)
  let sink =
    if !SummaryCounts.rational || Sys.getenv_opt "DUET_TERMINAL_SINK" <> Some "symbolic" then mk_or srk (project_dnf srk exists_post (TF.formula tf))
    else begin
      let rename = Memo.memo (fun sym ->
          if exists_post sym then mk_const srk sym
          else mk_const srk (mk_symbol srk ~name:"sink_witness" (typ_symbol srk sym)))
      in
      substitute_const srk rename (TF.formula tf)
    end
  in
  let control_states' = get_largest_polyhedrons srk (close_control_cubes srk control_states) in
  if Sys.getenv_opt "DIAG_TRACE" = Some "1" then
    (Printf.eprintf "DIAG_STATES %d\n" (List.length control_states');
     List.iter (fun p -> Format.eprintf "DIAG_STATE %a@." (Formula.pp srk) p) control_states');
  BatArray.of_list control_states', sink


let abstract solver =
  let tr_symbols = IS.get_numeric_symbols solver in
  let srk = IS.get_context solver in
  let tf =
    let numeric_symbols =
      Symbol.Set.union (IS.get_numeric_constants solver)
        (Symbol.Set.union (TF.pre_symbols tr_symbols) (TF.post_symbols tr_symbols))
    in
    TF.make
      ~exists:(fun x -> Symbol.Set.mem x numeric_symbols)
      (IS.get_formula solver)
      tr_symbols
  in
  let phi = IS.get_formula solver in
  let control_states, sink = get_control_states srk tf in
  let graph = row_edges srk tr_symbols control_states phi in
  let exists = TF.exists tf in
  let num_sccs, func_sccs = BGraphComp.scc graph in
  let condensation = Array.make_matrix num_sccs num_sccs false in
  Array.iteri (fun i row -> Array.iteri (fun j edge ->
      let a = func_sccs i and b = func_sccs j in
      if edge && a <> b then condensation.(a).(b) <- true) row) graph;
  let sccs = Array.make num_sccs  [] in
  BatArray.iteri (fun ind lab -> sccs.(func_sccs ind)<-((ind,lab) :: sccs.(func_sccs ind)))
    control_states;
  if num_sccs = 0 then
    {vasses= BatArray.init 0 (fun _ -> assert false); 
     condensation; formula=phi; sink=sink}
  else(
    let vassarrays = BatArray.map 
        (fun scc ->
          let indices = Array.of_list (List.map fst scc) in
          let possible i j = Array.length graph < 16 || graph.(indices.(i)).(indices.(j)) in
          if Sys.getenv_opt "EXP_TRACE" = Some "1" then Printf.eprintf "SCC n=%d count=%d cpu=%.2f\n%!" (Array.length indices)
              (List.fold_left (fun n (i,_) -> n+List.length (List.filter (fun (j,_) -> graph.(i).(j)) scc)) 0 scc) (Sys.time());
          compute_single_scc_vass ~exists srk tr_symbols (List.map snd scc) possible phi) sccs in
    if Sys.getenv_opt "EXP_TRACE" = Some "1" then Printf.eprintf "SCCs finished %.2f\n%!" (Sys.time());
    let result = {vasses=vassarrays;condensation; formula=phi; sink=sink} in
    logf "%a" (pp solver) result;
    result
  )


(*Create array of list of indices of transformers going in and
 * out of each single control state*)
let get_incoming_outgoing_edges transformersmap num_cs =
  let entry, exit = Array.make num_cs [], Array.make num_cs [] in
  List.iteri (fun index (n1, _, n2) -> 
      entry.(n2)<-(index :: entry.(n2)); exit.(n1)<- (index :: exit.(n1)))
    transformersmap;
  entry, exit


(*either node is local source/sink or is not*)
let exp_each_ests_one_or_zero srk local_s_t =
  (*This redundant condition seems to reduce runtime for more complex cases*)
  if (List.length local_s_t = 1) then
    (
      let (source, sink) = List.hd local_s_t in
      mk_and srk [mk_eq srk source (mk_one srk); mk_eq srk sink (mk_one srk)]
    )
  else(
    mk_and srk
      (List.map (fun (source, sink) -> 
           mk_and srk
             [mk_or srk [mk_eq srk source (mk_zero srk); mk_eq srk source (mk_one srk)];
              mk_or srk [mk_eq srk sink (mk_zero srk); mk_eq srk sink (mk_one srk)]])
          local_s_t))

(* Requires entry and exit point *)
let split_terms_add_to_one srk local_s_t = 
  let source,sink = List.split local_s_t in
  mk_and srk 
    [mk_eq srk (mk_add srk source) (mk_one srk);
     mk_eq srk (mk_add srk sink) (mk_one srk)]



let upper_bound_nonneg_terms srk terms upper_bound = 
  if !SummaryCounts.rational then
    let choices = List.init (upper_bound + 1) (mk_int srk) in
    mk_and srk (List.map (fun var ->
        mk_or srk (List.map (mk_eq srk var) choices)) terms)
  else
    mk_and srk  (BatList.map 
                 (fun var -> mk_and srk 
                     [mk_leq srk (mk_zero srk) var;
                      mk_leq srk var (mk_real srk (QQ.of_int upper_bound))]) 
                 terms)


(*Distance is 0 if and only if source cs; reset taken version*)
let set_flow_source_from_reset srk distvars entry reset_trans =
  mk_and srk (BatList.mapi
                (fun ind distvar ->
                   if (BatList.mem reset_trans entry.(ind))
                   then (mk_eq srk distvar (mk_zero srk))
                   else (mk_not srk (mk_eq srk distvar (mk_zero srk))))
                distvars)



(*Distance is 0 if and only if source cs; reset not taken version*)
let set_flow_source srk distvars sources =
  mk_and srk (BatList.mapi
                (fun ind distvar ->
                   mk_iff 
                     srk 
                     (mk_eq srk (List.nth sources ind) (mk_one srk))
                     (mk_eq srk distvar (mk_zero srk)))
                distvars)


(*For all control states, if is not source and there is a path from source with flow and
 * (dist < n), then there is flow on an edge to control state
 * originating from a node with dist - 1*)
let dist_vars_path srk distvars transformer_w_ends coh_class_kvars entry =
  mk_and srk (BatList.mapi 
                (fun ind var ->
                   mk_if srk 
                     (mk_and srk
                        [mk_lt srk (mk_zero srk) var;
                         mk_lt srk var (mk_real srk (QQ.of_int (List.length distvars)))])
                     (mk_or srk
                        (List.fold_left
                           (fun acc ele ->
                              let (pred, _, _) = List.nth transformer_w_ends ele in
                              (mk_and srk
                                 [mk_leq srk (mk_one srk) (List.nth coh_class_kvars ele);
                                  mk_eq srk 
                                    (mk_add srk [(List.nth distvars pred); (mk_one srk)])
                                    var]) 
                              :: acc)
                           [mk_false srk] 
                           entry.(ind))))
                distvars)


(*If dist from source = inf (n), then no outgoing flow allowed*)
let dist_inf_constr srk distvars local_s_t entry exit coh_class_kvars =
  mk_and srk 
    (BatList.mapi
       (fun ind var ->
          let (_,sink) = List.nth local_s_t ind in
          let entry_this = List.map (fun ind -> List.nth coh_class_kvars ind) entry.(ind)
          in
          let exit_this = List.map (fun ind -> List.nth coh_class_kvars ind) exit.(ind) in
          mk_if srk
            (mk_eq srk var (mk_real srk (QQ.of_int (List.length distvars))))
            (mk_and srk
               (List.map 
                  (fun term -> mk_eq srk (mk_zero srk) term) 
                  (sink :: (entry_this @ exit_this)))))
       distvars)


(* Generates consv of flow constraints for each individual cs and a given coh classes
 * transformers, assuming that flow starts on the active local source *) 
let consv_of_flow srk entry exit local_s_t coh_class_kvars =
  let entry_kvars = BatArray.map 
      (fun indlist -> List.map (fun ind -> List.nth coh_class_kvars ind) indlist) entry in
  let exit_kvars = BatArray.map 
      (fun indlist -> List.map (fun ind -> List.nth coh_class_kvars ind) indlist) exit in 
  mk_and srk
    (List.mapi (fun ind (source, sink) ->
         mk_eq srk
           (mk_add srk (source  :: entry_kvars.(ind)))
           (mk_add srk (sink :: exit_kvars.(ind))))
        local_s_t)

(* Generates consv of flow constraints for each individual cs and a given coh classes
 * transformers, assuming that flow starts on transformer reset_trans *)
let consv_of_flow_after_last_reset srk entry exit local_s_t coh_class_kvars reset_trans =
  let entry_kvars = BatArray.map 
      (fun indlist -> List.map (fun ind -> List.nth coh_class_kvars ind) indlist) entry in
  let exit_kvars = BatArray.map 
      (fun indlist -> List.map (fun ind -> List.nth coh_class_kvars ind) indlist) exit in
  mk_and srk
    (List.mapi (fun ind (_, sink) ->
         mk_eq srk
           (mk_add srk 
              ((if (BatList.mem reset_trans entry.(ind)) 
                then mk_one srk 
                else mk_zero srk) :: entry_kvars.(ind)))
           (mk_add srk (sink :: exit_kvars.(ind))))
        local_s_t)



(* The last reset for a given coh class determines the starting values for that
 * dimensions of that coh class, the entry point for that coh class flow, and 
 * a restriction that all coh class reset prior to this coh class must've taken
 * the transformer this coh class was reset on. This function generates those
 * constraints for a single coh class*)
let last_reset_constr_coh_class srk rvar ksum ksums svar_dim_pairs 
    transformers kvars_coh_classes unified_s tr_symbols coh_class_kvars entry
    exit local_s_t coh_class_dist_vars =
  let preify = substitute_map srk (TF.pre_map srk tr_symbols) in
  mk_or srk
    (* The coh class was never reset. Set the coh class reset indicator var to -1,
     * Configure entry point for coh class flow. Set init val for lin terms of 
     * coh class equal to val of lin terms at start of program execution.
     * Consv of coh class flow taken care of by convs of master flow, 
     * in another part of program. *)
    ((mk_and srk
        (mk_eq srk rvar (mk_real srk (QQ.of_int (-1))) ::
         set_flow_source srk coh_class_dist_vars (fst (List.split local_s_t)) :: 
         (List.map
            (fun (svar, dim) -> 
               mk_eq srk svar 
                 (preify (Linear.of_linterm srk (M.row dim unified_s))))
            svar_dim_pairs)))
     (* The coh class was reset at some point. Set coh class reset indicator to
      * denote transformer # last reset occured at. Set constraints for consv of coh
      * class flow and starting point of coh class flow. Require that coh classes
      * whose last reset occured earlier to this coh class last reset used the transformer
      * that this coh class reset on. Set init val for lin terms of coh class to val
      * at last reset*)
     :: (BatList.mapi 
           (fun ind {a; b} ->
              if ZZ.equal (Z.coeff (snd (List.hd svar_dim_pairs)) a) ZZ.one 
              then (mk_false srk)
              else (
                mk_and srk
                  (consv_of_flow_after_last_reset srk entry exit local_s_t 
                     coh_class_kvars ind ::
                   (mk_eq srk rvar (mk_real srk (QQ.of_int ind))) ::
                   exp_other_reset_helper srk ksum ksums kvars_coh_classes ind ::
                   set_flow_source_from_reset srk coh_class_dist_vars entry ind :: 
                   (List.map
                      (fun (svar, dim) -> 
                         mk_eq srk svar (mk_real srk (V.coeff dim b))) svar_dim_pairs)))) 
           transformers))


(*For each coh class, set constraints  relating to the transformer on which this coh
 * class takes last reset. Includes setting reset indicator var for coh class,
 * setting init values for coh class dims, and setting up coh class flow constraints.
 * *)
let coh_classes_last_reset_constr srk coh_class_pairs transformers kvars_coh_classes ksums
    unified_s tr_symbols entry exit local_s_t coh_classes_dist_vars num_cs 
    transformer_w_ends =
  mk_and srk
    (List.mapi (fun ind (coh_class_kvars, svarstdims, rvar, ksum) ->
         mk_and srk [
           upper_bound_nonneg_terms srk (List.nth coh_classes_dist_vars ind) num_cs;
           dist_vars_path srk (List.nth coh_classes_dist_vars ind) transformer_w_ends
             coh_class_kvars entry;
           dist_inf_constr srk (List.nth coh_classes_dist_vars ind) local_s_t entry exit
             coh_class_kvars; 
           last_reset_constr_coh_class srk rvar ksum ksums svarstdims transformers
             kvars_coh_classes unified_s tr_symbols coh_class_kvars entry exit local_s_t 
             (List.nth coh_classes_dist_vars ind)])
        coh_class_pairs)



let rec create_n_intvars srk num vars basename =
  begin match num <= 0 with
    | true -> List.rev vars
    | false -> create_n_intvars srk (num - 1) 
                 ((mk_symbol srk ~name:(basename^(string_of_int num)) (SummaryCounts.witness_type ())) :: vars
                 ) basename
  end



(*Creates source and sink vars for a scc. 1 s/t pair per control state in scc
 * 1 if s/t for scc, 0 otherwise*)
let create_local_s_t srk num =
  let sources = map_terms srk (create_n_intvars srk num [] "source") in
  let sinks = map_terms srk (create_n_intvars srk num [] "sink") in
  List.combine sources sinks

(* Each control state is a predicate; the source predicate must be satisified
 * on entry and the sink predicate must be satisfied on exit for run of the vass *)
let source_sink_conds_satisfied srk local_s_t cs tr_symbols =
  let postify = substitute_map srk (TF.post_map srk tr_symbols) in
  mk_and srk
    (List.mapi (fun ind (source, sink) ->
         mk_and srk
           [mk_if srk (mk_eq srk source (mk_one srk)) (cs.(ind));
            mk_if srk (mk_eq srk sink (mk_one srk)) (postify (cs.(ind)))])
        local_s_t)

(* Each coh class can take a transformer at most as many times
 * as the "master coh class" (effectively a coh class with no resets) *)
let coh_class_trans_less_master_trans srk master kvars_coh_classes =
  mk_and srk
    (List.map (fun kstack ->
         mk_and srk
           (List.mapi (fun ind k ->
                mk_leq srk k (List.nth master ind))
               kstack))
        kvars_coh_classes)

(*Compute the condition that must hold if a given transformer is taken*)
let compute_trans_post_cond srk pre_cs post_cs trans gamma_trans term_list tr_symbols = 
  let pre_symbols = TF.pre_symbols tr_symbols in
  let man = Polka.manager_alloc_strict () in
  let exists_post x = not (Symbol.Set.mem x pre_symbols) in
  let trans' = gamma_transformer srk term_list trans in
  let complete_trans_form = (mk_and srk [pre_cs;trans';post_cs]) in
  let post_trans = SrkApron.formula_of_property 
      (SrkApron.abstract ~exists:exists_post srk man complete_trans_form) in
  let lri_form =
    IS.make srk (TF.make
                   (rewrite srk ~down:(pos_rewriter srk) gamma_trans)
                   tr_symbols)
  in
  let preify = substitute_map srk (TF.pre_map srk tr_symbols) in
  let rslt =
    SrkApron.formula_of_property
      (SrkApron.abstract ~exists:exists_post srk man
         (mk_and srk
            [preify post_trans; closure lri_form]))
  in
  rslt


(* If a transformers is taken, that transformer post condition must hold*)
let transformers_post_conds_constrs srk cs transformersmap gamma_trans
      term_list master tr_symbols =
  let postify = substitute_map srk (TF.post_map srk tr_symbols) in
  mk_and srk 
    (BatList.mapi (fun ind (n1, trans, n2) -> 
         let post_cond = 
           compute_trans_post_cond srk cs.(n1) (postify cs.(n2))
             trans gamma_trans term_list tr_symbols in
         mk_if srk (mk_lt srk (mk_zero srk) (List.nth master ind)) post_cond) 
        transformersmap)


(* At integer path lengths, consider concrete endpoints Sx and Sx'. When
   all resettable rows track multiples of a conserved form, and one copy is
   always reset to zero, positive paths start and finish with that form zero.
   The other copies stay zero along every control path. *)
let compact_conserved_copies vass =
  let blocks, _ =
    List.fold_left (fun (acc, offset) block ->
      ((offset, block) :: acc, offset + M.nb_rows block)) ([], 0) vass.s_lst
  in
  let labels = Array.fold_left (Array.fold_left TSet.union) TSet.empty vass.graph in
  let increments t i = ZZ.equal (Z.coeff i t.a) ZZ.one in
  let additive, others = List.partition (fun (i, _) ->
    TSet.for_all (fun t -> increments t i) labels) blocks in
  let always_reset (i, _) = TSet.for_all (fun t -> not (increments t i)) labels in
  match additive, List.find_opt always_reset others with
  | [(offset, base)], Some (reset, anchor) when M.nb_rows anchor = 1 ->
    let copies = List.for_all (fun (i, block) ->
      M.nb_rows block = 1 &&
      Linear.divide_right block anchor <> None &&
      TSet.for_all (fun t -> QQ.equal (V.coeff i t.b) QQ.zero) labels) others in
    if not copies then vass
    else begin match Linear.divide_right anchor base with
    | None -> vass
    | Some change ->
      let conserved t = V.enum (M.row 0 change) |> BatEnum.fold (fun delta (q,j) ->
        QQ.add delta (QQ.mul q (V.coeff (offset+j) t.b))) QQ.zero |> QQ.equal QQ.zero in
      if not (TSet.for_all conserved labels) then vass
      else begin
        let n = M.nb_rows base in
        let indices = List.init n (fun j -> offset+j) @ [reset] in
        let project t =
          let a, b, _ = List.fold_left (fun (a,b,j) i ->
            (Z.add_term (Z.coeff i t.a) j a, V.add_term (V.coeff i t.b) j b, j+1))
            (Z.zero,V.zero,0) indices in
          {a; b}
        in
        let graph = Array.map (Array.map (fun edge ->
          TSet.fold (fun t acc -> TSet.add (project t) acc) edge TSet.empty)) vass.graph in
        {vass with s_lst=[base;anchor]; graph}
      end
    end
  | _ -> vass

let closure_of_an_scc srk tr_symbols loop_counter vass =
  let vass =
    if SummaryCounts.witness_type () = `TyInt &&
       Sys.getenv_opt "DUET_USED_EDGE_POST" = Some "off" && List.length vass.s_lst >= 32
    then compact_conserved_copies vass else vass
  in

  let cs, graph, s_lst = vass.control_states, vass.graph, vass.s_lst in
  let local_s_t = create_local_s_t srk (Array.length cs) in
  let constr1 = split_terms_add_to_one srk local_s_t in
  let constr2 = exp_each_ests_one_or_zero srk local_s_t in
  let constr3 = source_sink_conds_satisfied srk local_s_t cs tr_symbols in

  (*Even if top; still require that a cs is used*)
  if(M.nb_rows (unify (vass.s_lst)) = 0) then
    ((mk_and srk [constr1; constr2; constr3]), (fst (List.split local_s_t)))
  else(
    (* list of form (cs, trans, cs) *)
    let transformersmap = List.flatten
        (List.flatten
           (Array.to_list
              (Array.mapi (fun n1 arr ->
                   Array.to_list (Array.mapi (fun n2 vas ->
                       BatEnum.fold (fun acc trans -> 
                           (n1, trans, n2) :: acc) [] (TSet.enum vas))
                       arr))
                  graph)))
    in
    let transformers = List.map (fun (_, t, _) -> t) transformersmap in
    (* kvars but for a path with no resets *)
    let master = map_terms srk (create_n_intvars srk (List.length transformers) [] "N") in
    (* Each coh class has a set of "distvars", including master coh class, which are used
     * to ensure flow consistancy for that coh class path.*)
    let distvarsmaster = map_terms srk 
        (create_n_intvars srk (Array.length cs) [] "distM") in
    let distvars_coh_classes = BatList.mapi 
        (fun ind _ ->  map_terms srk 
            (create_n_intvars srk (Array.length cs) [] ("distC"^(string_of_int ind)))) 
        s_lst in
    let (phi, (coh_class_pairs, kvars_equiv_classes, ksums)) =
      exp_base_helper srk tr_symbols loop_counter s_lst transformers in
    let entry, exit  = get_incoming_outgoing_edges transformersmap (Array.length cs) in
    (* Having this constraint early makes things faster for unknown reason*)
    let constr0 = consv_of_flow srk entry exit local_s_t master in

    let constr4 = mk_all_nonnegative srk master in
    let constr5 = mk_eq srk (mk_add srk master) loop_counter in
    let constr6 = coh_class_trans_less_master_trans srk master kvars_equiv_classes in
    let constr7 = upper_bound_nonneg_terms srk distvarsmaster (Array.length cs) in
    let constr8 = set_flow_source srk distvarsmaster (fst (List.split local_s_t)) in
    let constr9 = dist_vars_path srk distvarsmaster transformersmap master entry in
    let constr10 = dist_inf_constr srk distvarsmaster local_s_t entry exit master in
    let constr11 =
      if Sys.getenv_opt "DUET_USED_EDGE_POST" = Some "off" then mk_true srk
      else
    let gamma_trans = gamma srk 
        {v=(TSet.of_list transformers);s_lst} tr_symbols in
      transformers_post_conds_constrs srk cs
        transformersmap gamma_trans (term_list srk s_lst tr_symbols) master tr_symbols
    in
    let constr12 = coh_classes_last_reset_constr srk coh_class_pairs 
        transformers (master :: kvars_equiv_classes) 
        ((mk_add srk master) :: ksums) (unify s_lst) tr_symbols entry exit
        local_s_t distvars_coh_classes (Array.length cs) transformersmap in

    let phi' = mk_and srk [phi; constr0; 
                           constr1; constr2; constr3; constr4; constr5; constr6;
                           constr7; constr8; constr9; constr10; constr11; constr12] in
    phi', (fst (List.split local_s_t)))

(*Take (x, x') list and (y, y') list and makes new tuple of form
 * (x, y') on false false; (x, y) on false true; (x', y') on true false; 
 * (x', y) on true true *)
let merge_mappings pre post use_x' use_y =
  BatList.fold_left2 (fun acc (x, x') (y, y') -> 
      if use_y then (
        if use_x' then (x',  y) :: acc
        else (x, y) :: acc
      )
      else if use_x' then (x', y') :: acc
      else (x, y') :: acc) [] pre post

(*If no trans is taken, vars do not change; loop counter is 0*)
let no_trans_taken srk loop_counter tr_symbols =
  let eqs = (List.map (fun (x, x') -> 
      mk_eq srk (mk_const srk x) (mk_const srk x'))) tr_symbols in
  mk_and srk ((mk_eq srk loop_counter (mk_zero srk)) :: eqs)

(*Each term in order_vars is unique*)
let no_dups_ordering srk ordering_vars =
  let ord_list = BatArray.to_list ordering_vars in
  let rec helper_no_dups ele ord_tl =
    match ord_tl with
    | [] -> []
    | hd :: tl -> mk_not srk (mk_eq srk ele hd) :: (helper_no_dups ele tl)
  in
  let rec helper_no_dups_2 ord_tl =
    match ord_tl with
    | [] -> []
    | hd :: tl -> (helper_no_dups_2 tl) @ (helper_no_dups hd tl)
  in
  mk_and srk (helper_no_dups_2 ord_list)


(* Constraints for sequence of sccs 
 * sources is a [[si1, si2...], [sj1, sj2...]] where each inner list
 * is a list of the source vars for the ith scc
*)
let seq_scc_constrs srk ordering_vars sources loop_counters sink_ordering 
    scc_closures symmappings tr_symbols phi skolemmappings =
  let n = Array.length ordering_vars in
  let share = n >= 3 && Sys.getenv_opt "HP_DAG_TEST" <> Some "reference" in
  let subst pairs = substitute_map srk (TF.post_map srk pairs) in
  let out = if share then Array.init n (fun _ ->
      List.map (fun (_,post) -> mk_symbol srk ~name:"link_post" (typ_symbol srk post)) tr_symbols)
    else [||] in
  let active = if share then Array.init n (fun _ -> mk_const srk (mk_symbol srk ~name:"take_link" `TyBool))
    else [||] in
  let exact i target =
    subst skolemmappings.(i)
      (subst (List.map2 (fun (_,post) dest -> post,dest) tr_symbols target)
         (subst (merge_mappings tr_symbols symmappings.(i) false false) phi)) in
  let link i j =
    let destination = List.map fst symmappings.(j) in
    if not share then exact i destination else
      mk_and srk (active.(i) :: List.map2 (fun a b ->
          mk_eq srk (mk_const srk a) (mk_const srk b)) out.(i) destination) in
  let obligations = if not share then [] else
      Array.to_list (Array.mapi (fun i enabled -> mk_if srk enabled (exact i out.(i))) active) in
  let pairs =
  mk_and srk (BatList.flatten (BatArray.to_list (BatArray.mapi (fun ind1 o_var1 ->
      BatArray.to_list (BatArray.mapi (fun ind2 o_var2 ->
          if ind1 <> ind2 then(
            (*If o_vari immediatly precedes o_varj: 
             * if scci is "unused" (no source var = 1), 
             * then sccj must be unused too. 
             * Otherwise, if scci is used (one of its source vars = 1)
             * and sccj is unused, then sink_ordering used is ovari
             * (ovari is the largest ovar value used, and all smaller ovar
             * values also have scc used). Another way to right this is
             * that if ovari <= sink_ordering, then scci is turned on.
             * Finally, if both scci and sccj are used, then there
             * is a transition from scci to sccj.
             *)
            mk_if srk (mk_eq srk o_var1 (mk_sub srk o_var2 (mk_one srk)))
              (*scci unused*)
              (mk_ite srk (mk_eq srk (mk_add srk sources.(ind1)) (mk_zero srk))
                 (mk_and srk [(mk_eq srk (mk_add srk sources.(ind2)) (mk_zero srk));
                              mk_eq srk loop_counters.(ind2) (mk_zero srk)])
                 (mk_or srk 
                    (* scci used; sccj unused*)
                    [(mk_and srk [(mk_eq srk (mk_add srk sources.(ind2)) 
                                     (mk_zero srk));
                                  mk_eq srk loop_counters.(ind2) (mk_zero srk);
                                  mk_eq srk sink_ordering o_var1]);
                     (* scci used and sccj used*)
                     mk_and srk [scc_closures.(ind2);
                                 link ind1 ind2;
                                 mk_leq srk o_var2 sink_ordering]])))
          else (mk_true srk)) ordering_vars)) 
      ordering_vars))) in
  mk_and srk (pairs :: obligations)

(* Constraint requiring scc in place 0 to be "used", and linking this scc unprimed vars
 * up with real initial vals for respective vars *)
let first_scc_constrs srk ordering_vars sources sccs_closures symmappings tr_symbols =
  mk_and srk (BatArray.to_list (BatArray.mapi (fun ind1 o_var1 ->
      mk_if srk (mk_eq srk o_var1 (mk_zero srk))
        (mk_and srk 
           (mk_eq srk (mk_add srk sources.(ind1)) (mk_one srk) 
            :: sccs_closures.(ind1) 
            :: (BatList.map2 (fun (x, _) (sccx, _) -> 
                mk_eq srk (mk_const srk x) (mk_const srk sccx))
                tr_symbols symmappings.(ind1))))) ordering_vars))

(* A selected path through the SCC condensation replaces the permutation of
   all components. The exact link and the local closure are both retained. *)
let dag_summary srk dag tr_symbols symmappings closures counters skolems body length =
  let sink = Array.length dag in
  let flag name = mk_const srk (mk_symbol srk ~name `TyBool) in
  let bit p = mk_ite srk p (mk_one srk) (mk_zero srk) in
  let count ps = mk_add srk (List.map bit ps) in
  let start = Array.init (sink+1) (fun _ -> flag "start_scc") in
  let incoming = Array.map (fun p -> [p]) start in
  let arcs = Array.init sink (fun i -> List.filter_map (fun j ->
      if j = sink || dag.(i).(j) then begin
        let edge = flag "scc_edge" in
        incoming.(j) <- edge::incoming.(j); Some (edge,j)
      end else None) (List.init (sink+1) Fun.id)) in
  let clauses = ref [mk_eq srk (count (Array.to_list start)) (mk_one srk);
                     mk_eq srk (count incoming.(sink)) (mk_one srk);
                     closures.(sink)] in
  let require p = clauses := p :: !clauses in
  let subst pairs = substitute_map srk (TF.post_map srk pairs) in
  Array.iteri (fun i s ->
      require (mk_if srk s (mk_and srk (List.map2 (fun (x,_) (y,_) ->
          mk_eq srk (mk_const srk x) (mk_const srk y)) tr_symbols symmappings.(i))))) start;
  Array.iteri (fun i edges ->
      let entries = count incoming.(i) and used = mk_or srk incoming.(i) in
      require (mk_leq srk entries (mk_one srk));
      require (mk_eq srk entries (count (List.map fst edges)));
      require (mk_if srk used closures.(i));
      require (mk_if srk (mk_not srk used) (mk_eq srk counters.(i) (mk_zero srk)));
      let target = List.map (fun (_,post) -> mk_symbol srk ~name:"link_post" (typ_symbol srk post)) tr_symbols in
      let exact = subst skolems.(i)
          (subst (List.map2 (fun (_,post) t -> post,t) tr_symbols target)
             (subst (merge_mappings tr_symbols symmappings.(i) false false) body)) in
      require (mk_if srk used exact);
      List.iter (fun (edge,j) -> require (mk_if srk edge
          (mk_and srk (List.map2 (fun a (b,_) -> mk_eq srk (mk_const srk a) (mk_const srk b))
                     target symmappings.(j))))) edges) arcs;
  let selected = Array.to_list arcs |> List.concat_map (List.map fst) in
  require (mk_eq srk (mk_add srk (count selected :: Array.to_list counters)) length);
  require (mk_all_nonnegative srk (Array.to_list counters));
  mk_and srk !clauses

let exp_t solver sccsform loop_counter =
  let srk = IS.get_context solver in
  let tr_symbols = IS.get_numeric_symbols solver in
  (*No sccs <-> no possible transitions*)
  if BatArray.length sccsform.vasses = 0 then (no_trans_taken srk loop_counter tr_symbols) 
  else(
    (* Sink is formula over solely primed vars *)
    let sink = sccsform.sink in
    (* Each scc has its own unqiue (x, x') for each symbol *)
    let symmappings = BatArray.mapi (fun ind1 _ ->
        List.rev
          (BatList.fold_left (fun acc (x, x') ->
               ((mk_symbol srk 
                   ~name:((show_symbol srk x)^"_"^(string_of_int ind1)) 
                   (typ_symbol srk x)),
                (mk_symbol srk 
                   ~name:((show_symbol srk x')^"_"^(string_of_int ind1)) 
                   (typ_symbol srk x'))) :: acc) [] tr_symbols))
        sccsform.vasses
    in
    (* By including a symmapping for sink, code is a bit nicer.
     * But sink vars, which are only primed vars, should not change *)
    let sink_mapping = List.map (fun (_, x') -> (x', x')) tr_symbols in
    let symmappings = BatArray.append symmappings (BatArray.make 1 sink_mapping) in
    (* Each scc has its own loop counter *)
    let subloop_counters = BatArray.mapi (fun ind1 _ ->
        mk_const srk ((mk_symbol srk ~name:("counter_"^(string_of_int ind1)) (SummaryCounts.witness_type ())))) 
        symmappings in
    (* Skolem vars in phi will need own copy of var when linking between
       sccs.  So do non-numeric transition symbols (e.g., Booleans), which
       the VASS abstraction does not track: each link step is a separate
       transition, which constrains its own copies of them. *)
    let link_symbols =
      let numeric =
        Symbol.Set.union (TF.pre_symbols tr_symbols) (TF.post_symbols tr_symbols)
      in
      Symbol.Set.filter (fun x ->
          not (Symbol.Set.mem x numeric)
          && (Sys.getenv_opt "DIAG_LINK" <> Some "stable" ||
              not (Symbol.Set.mem x (IS.get_numeric_constants solver)))
          && (match typ_symbol srk x with
              | `TyFun _ -> false
              | _ -> true))
        (symbols sccsform.formula)
    in
    let skolem_mappings_transitions = BatArray.mapi (fun ind1 _ ->
        BatList.fold_left 
          (fun acc x -> 
             (x, 
              (mk_symbol srk ~name:((show_symbol srk x)^"_"^(string_of_int ind1)) 
                 (typ_symbol srk x))) 
             :: acc) 
          []
          (Symbol.Set.elements link_symbols))
        symmappings
    in

    let sccclosures_sources = BatArray.mapi (fun ind vass -> 
        closure_of_an_scc srk tr_symbols subloop_counters.(ind) vass) sccsform.vasses in
    (* The ith source array contains all source vars for the ith scc *)
    let sccclosures, sources = BatList.split (BatArray.to_list sccclosures_sources) in
    let sccclosures, sources = BatArray.of_list sccclosures, BatArray.of_list sources in
    (* Add sink state to closures *)
    let sccclosures = BatArray.append sccclosures (BatArray.make 1 sink) in
    (* The closures currently all use (x, x') from tr_symbols;
     * switch to using the vars in symmappings *)
    let subst symbol_pairs = substitute_map srk (TF.post_map srk symbol_pairs) in
    let sccclosures = BatArray.mapi (fun ind closure ->   
        (subst (merge_mappings tr_symbols symmappings.(ind) false true)
           (subst (merge_mappings tr_symbols symmappings.(ind) true false)
              closure)))
        sccclosures in
    (* Make the sources for sink always on (sink always an entered) if
     * any transition is taken *)
    let sources = BatArray.append sources 
        (BatArray.make 1 [(mk_real srk (QQ.of_int 1))]) in
    let scc_ordering_pre_sink = BatArray.mapi (fun ind1 _ ->
        mk_const srk ((mk_symbol srk ~name:("ordering_"^(string_of_int ind1)) (SummaryCounts.witness_type ())))) 
        sccsform.vasses in
    let sink_ordering = mk_const srk (mk_symbol srk ~name:("ordering_SINK") (SummaryCounts.witness_type ())) in
    let scc_ordering = BatArray.append scc_ordering_pre_sink 
        (BatArray.make 1 sink_ordering) in
    let ranked scc_ordering =
    let sink_ordering = scc_ordering.(Array.length scc_ordering - 1) in
    let constr1 = mk_all_nonnegative srk (Array.to_list subloop_counters) in 
    let constr2 = upper_bound_nonneg_terms srk (Array.to_list scc_ordering) 
        ((BatArray.length sccclosures) - 1) in
    let constr3 = no_dups_ordering srk scc_ordering in
    let constr4 = seq_scc_constrs srk scc_ordering sources subloop_counters 
        sink_ordering sccclosures symmappings tr_symbols sccsform.formula 
        skolem_mappings_transitions in
    let constr5 = first_scc_constrs srk scc_ordering sources sccclosures symmappings 
        tr_symbols in
    let constr6 = mk_eq srk 
        (mk_add srk (sink_ordering :: (BatArray.to_list subloop_counters))) loop_counter in
    mk_and srk [constr1; constr2; constr3; constr4; constr5; constr6] in
    let positive = if Sys.getenv_opt "DIAG_LINK" = Some "stable" && Sys.getenv_opt "HP_DAG_TEST" <> Some "reference" &&
        Array.length scc_ordering >= 3 then
        dag_summary srk sccsform.condensation tr_symbols symmappings sccclosures
          subloop_counters skolem_mappings_transitions sccsform.formula loop_counter
      else if Array.length scc_ordering = 2 then
        mk_or srk [ranked [|mk_zero srk; mk_one srk|]; ranked [|mk_one srk; mk_zero srk|]]
      else ranked scc_ordering in
    let result = mk_or srk 
        [positive;
         no_trans_taken srk loop_counter tr_symbols] in
    result
  )

let exp solver loop_counter = exp_t solver (abstract solver) loop_counter
