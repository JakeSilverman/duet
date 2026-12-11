open Syntax
module V = Linear.QQVector
exception Unsupported

(* Use this fast path for large affine queries with integral output terms.
   A large multiplier makes fractional corners particularly costly for the
   ordinary model-based hull. All other cases use the existing algorithm. *)
let applicable srk phi terms =
  let n = Array.length terms in
  let nodes = size phi in
  let rec large_scalar e =
    match Expr.destruct_sexpr srk e with
    | Mul, args ->
      List.exists (fun a -> match Expr.destruct_sexpr srk a with
          | Real q, [] -> QQ.leq (QQ.of_int 256) (QQ.abs q)
          | _ -> false) args || List.exists large_scalar args
    | _, args -> List.exists large_scalar args in
  n >= 3 && n <= 10 && nodes >= 650 && nodes <= 15000 &&
  Array.for_all (fun t -> expr_typ srk t = `TyInt) terms &&
  large_scalar (phi :> (_,typ_fo) expr)

(* Each bucket mentions just one eliminated real and the factors in which
   it occurs. Z3 must return a quantifier-free formula. Check the SRK
   translation against the quantifier-free Z3 result before accepting it. *)
let eliminate_reals srk factors =
  let ctx = lazy (Z3.mk_context []) in
  let vars phi=symbols phi in
  let rec flatten acc phi=match Formula.destruct srk phi with
    | `And l -> List.fold_left flatten acc l | _ -> phi::acc in
  let operations=ref 0 in
  let rec go factors =
    let all=List.fold_left (fun s (_,vs)->Symbol.Set.union s vs) Symbol.Set.empty factors in
    let reals=Symbol.Set.filter (fun s->typ_symbol srk s=`TyReal) all in
    if Symbol.Set.is_empty reals then List.map fst factors else begin
      incr operations; if !operations>90 then raise Unsupported;
      let bucket x =
        let uses,rest=List.partition (fun (_,s)->Symbol.Set.mem x s) factors in
        let support=List.fold_left (fun s (_,ts)->Symbol.Set.union s ts) Symbol.Set.empty uses in
        (Symbol.Set.cardinal support, List.length uses),uses,rest in
      let _,x,uses,rest=Symbol.Set.fold (fun x acc->
          let cost,uses,rest=bucket x in
          match acc with Some (c,_,_,_) when c<=cost ->acc
          | _ ->Some (cost,x,uses,rest)) reals None |> Option.get in
      let body=mk_and srk (List.map fst uses) in
      let z3=Lazy.force ctx in
      let goal=Z3.Goal.mk_goal z3 false false false in
      let quant=mk_exists_const srk x body in
      Z3.Goal.add goal [SrkZ3.z3_of_formula srk z3 quant];
      let tactic=Z3.Tactic.try_for z3 (Z3.Tactic.mk_tactic z3 "qe") 100 in
      let r=Z3.Tactic.apply tactic goal None in
      let zs=match Z3.Tactic.ApplyResult.get_subgoals r with
        | [g] -> Z3.Goal.get_formulas g | _ -> raise Unsupported in
      let qfree e =
        let rec walk e = match Z3.AST.get_ast_kind (Z3.Expr.ast_of_expr e) with
          | Z3enums.QUANTIFIER_AST | Z3enums.VAR_AST -> false
          | _ -> List.for_all walk (Z3.Expr.get_args e) in walk e in
      if not (List.for_all qfree zs) then raise Unsupported;
      let reduced=mk_and srk (List.map (SrkZ3.formula_of_z3 srk) zs) in
      if not (Symbol.Set.subset (vars reduced) (Symbol.Set.remove x (vars body))) then raise Unsupported;
      if size reduced > 4*size body+100 then raise Unsupported;
      let a=Z3.Boolean.mk_and z3 zs and b=SrkZ3.z3_of_formula srk z3 reduced in
      if not (Z3.Expr.equal (Z3.Expr.simplify a None) (Z3.Expr.simplify b None)) then begin
        let s=Z3.Solver.mk_solver z3 None and params=Z3.Params.mk_params z3 in
        Z3.Params.add_int params (Z3.Symbol.mk_string z3 "timeout") 60;
        Z3.Solver.set_parameters s params;
        if Z3.Solver.check s [Z3.Boolean.mk_not z3 (Z3.Boolean.mk_eq z3 a b)] <> Z3.Solver.UNSATISFIABLE then raise Unsupported
      end;
      go (List.map (fun p->p,vars p) (flatten [] reduced) @ rest)
    end in
  go (List.map (fun p->p,vars p) factors)

let hull ~man srk phi terms helper =
  let keep = Array.fold_left (fun all t -> Symbol.Set.union all (symbols t)) Symbol.Set.empty terms in
  let phi = LocalDefs.simplify srk keep phi in
  let n=Array.length terms in
  let name s="v" ^ string_of_int (int_of_symbol s) in
  let nums=Array.init n (fun i -> mk_symbol srk ~name:"image" `TyInt) in
  let source s=if typ_symbol srk s <> `TyInt then raise Unsupported else V.of_term QQ.one (Linear.dim_of_sym s) in
  let dest s=match Array.to_list nums |> List.find_index ((=) s) with
    | Some i -> "o" ^ string_of_int i | None -> name s in
  let vector x=Linear.linterm_of srk ~vec_of_sym:source x in
  let linear v=
    let a=V.scalar_mul (QQ.of_zz (V.common_denominator v)) v in
    let xs=V.fold (fun d k acc ->
        let t=if d=Linear.const_dim then QQ.show k else
            QQ.show k ^ "*" ^ dest (Option.get (Linear.sym_of_dim d)) in t::acc) a [] in
    if xs=[] then "0" else "(" ^ String.concat " + " xs ^ ")" in
  let rec encode p = match Formula.destruct srk p with
    | `And l -> join " and " l
    | `Or l -> join " or " l
    | `Not t -> "(not " ^ encode t ^ ")"
    | `Tru -> "(0=0)" | `Fls -> "(0=1)"
    | `Proposition (`App (s,[])) -> "(" ^ dest s ^ "=1)"
    | `Atom (`Arith (op,l,r)) ->
      "(" ^ linear (V.sub (vector l) (vector r)) ^
      (match op with `Eq->"=0)"|`Leq->"<=0)"|`Lt->"<0)")
    | _ -> raise Unsupported
  and join op xs = "(" ^ String.concat op (List.map encode xs) ^ ")" in
  let rec flatten acc phi=match Formula.destruct srk phi with
    | `And ts -> List.fold_left flatten acc ts | _ -> phi::acc in
  let defs=Array.to_list (Array.mapi (fun i t ->
      if expr_typ srk t <> `TyInt then raise Unsupported;
      mk_eq srk (mk_const srk nums.(i)) t) terms) in
  let all=eliminate_reals srk (flatten defs phi) in
  let bools=Symbol.Set.elements (List.fold_left (fun acc p -> Symbol.Set.union acc (symbols p)) Symbol.Set.empty all) |> List.filter (fun s->typ_symbol srk s=`TyBool) in
  let rows=List.map (fun p -> String.concat " " (List.map dest (Symbol.Set.elements (symbols p))) ^ "\t" ^ encode p) all
        @ List.map (fun s -> let x=dest s in x ^ "\t0 <= " ^ x ^ " <= 1") bools in
  let input=Filename.temp_file "bucket-in" ".txt" and output=Filename.temp_file "bucket-out" ".txt" in
  Fun.protect ~finally:(fun () -> Sys.remove input; Sys.remove output) (fun () ->
    let oc=Stdlib.open_out input in
    Fun.protect ~finally:(fun () -> Stdlib.close_out oc) (fun () ->
      Printf.fprintf oc "%d\n" n; List.iter (Printf.fprintf oc "%s\n") rows);
    let argv=[|"timeout";"12";"python3";helper;input;output|] in
    let pid=Unix.create_process "timeout" argv Unix.stdin Unix.stdout Unix.stderr in
    if snd (Unix.waitpid [] pid) <> Unix.WEXITED 0 then raise Unsupported;
    let ic=Stdlib.open_in output in
    let line ()=Stdlib.input_line ic in
    Fun.protect ~finally:(fun ()->Stdlib.close_in ic) (fun () ->
      let pieces=List.init (int_of_string (line ())) (fun _ ->
        let atoms=List.init (int_of_string (line ())) (fun _ ->
          match String.split_on_char ' ' (line ()) with
          | tag::c::ks when List.length ks=n ->
            let v=List.mapi (fun i k->QQ.of_string k,i) ks |> V.of_list
                |> V.add_term (QQ.of_string c) Linear.const_dim in
            (if tag="1" then `Zero else if tag="0" then `Nonneg else raise Unsupported),v
          | _ -> raise Unsupported) in
        atoms) in
      Cuts.union ~man n pieces))
