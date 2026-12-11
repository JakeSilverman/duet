open Syntax
module V = Linear.QQVector
module P = Polyhedron
module IntSet = SrkUtil.Int.Set
exception Unsupported

let primitive (kind, v) =
  let c, linear = V.pivot Linear.const_dim v in
  let g = V.fold (fun _ q gcd -> QQ.gcd (QQ.abs q) gcd) linear QQ.zero in
  if QQ.equal g QQ.zero then
    let true_ = match kind with `Zero -> QQ.equal c QQ.zero | `Pos -> QQ.lt QQ.zero c | `Nonneg -> QQ.leq QQ.zero c in
    `Zero,Linear.const_linterm (if true_ then QQ.zero else QQ.one)
  else
    let ax = V.scalar_mul (QQ.inverse g) linear and c = QQ.div c g in
    let k, c = match kind with
      | `Zero -> `Zero,c
      | `Nonneg -> `Nonneg, QQ.of_zz (QQ.floor c)
      | `Pos -> `Nonneg, QQ.sub (QQ.of_zz (QQ.ceiling c)) QQ.one in
    if k = `Zero && Option.is_none (QQ.to_zz c) then `Zero,Linear.const_linterm QQ.one
    else k,V.add_term c Linear.const_dim ax

let normalize p = P.of_constraints (BatEnum.map primitive (P.enum_constraints p))

(* An integral lower bound or an integral upper bound supplies an integer
   witness for the eliminated variable whenever the rational interval is
   nonempty. An equality with unit coefficient determines the witness. *)
let eliminate hidden p =
  let rec reduce hidden p =
    let cs = BatList.of_enum (P.enum_constraints p) in
    let cost d =
      let eq,unit_eq,l,u,unit_l,unit_u = List.fold_left (fun (e,ue,l,u,ul,uu) (k,v) ->
        let a = V.coeff d v in
        if QQ.equal a QQ.zero then e,ue,l,u,ul,uu else
        let unit = QQ.equal (QQ.abs a) QQ.one in
        if k = `Zero then true,ue || unit,l,u,ul,uu
        else if QQ.lt QQ.zero a then e,ue,l+1,u,ul && unit,uu
        else e,ue,l,u+1,ul,uu && unit) (false,false,0,0,true,true) cs in
      if unit_eq then Some (-1) else if eq then None else
      if (unit_l || unit_u) && l*u <= 64 then Some (l*u) else None in
    let choice = List.fold_left (fun best d -> match cost d,best with
      | Some c,Some (b,_) when c >= b -> best
      | Some c,_ -> Some (c,d)
      | None,_ -> best) None hidden in
    match choice with None -> p,hidden | Some (_,d) ->
      reduce (List.filter ((<>) d) hidden) (normalize (P.project [d] p)) in
  reduce hidden p

let support v = V.fold (fun d _ set ->
  if d = Linear.const_dim then set else IntSet.add d set) v IntSet.empty

(* For integral variables, conv((P1 x P2) intersect Z^n) factors. *)
let factors p =
  BatEnum.fold (fun groups ((_,v) as c) ->
    let vars = support v in
    if IntSet.is_empty vars then raise Unsupported;
    let hits,rest = List.partition (fun (s,_) -> not (IntSet.disjoint s vars)) groups in
    List.fold_left (fun (vs,cs) (w,ds) -> IntSet.union vs w, List.rev_append ds cs)
      (vars,[c]) hits :: rest) [] (P.enum_constraints p)

let integer_hull man dim constraints =
  let left = ref 20 in
  let rec branch depth poly =
    if depth > 10 || !left = 0 then raise Unsupported;
    decr left;
    let dd = P.dd_of ~man dim (normalize poly) in
    if DD.is_bottom dd then dd else
    let gens = BatList.of_enum (DD.enum_generators dd) in
    let fractional = List.find_map (function
      | `Vertex,v -> List.find_map (fun (q,i) ->
          if Option.is_none (QQ.to_zz q) then Some (i,q) else None) (BatList.of_enum (V.enum v))
      | _ -> None) gens in
    match fractional with
    | None -> dd
    | Some (d,q) ->
      let half coeff constant = P.of_constraints (BatList.enum
        [`Nonneg,V.add_term coeff d (Linear.const_linterm constant)]) in
      let low = branch (depth+1) (P.meet poly (half (QQ.negate QQ.one) (QQ.of_zz (QQ.floor q)))) in
      let high = branch (depth+1) (P.meet poly (half QQ.one (QQ.negate (QQ.of_zz (QQ.ceiling q))))) in
      DD.join low high in
  branch 0 (P.of_constraints (BatList.enum constraints))

(* The candidate contains only projections of integer points and recession
   directions of the input. Certify its facets against the integer input. *)
let integer_image man dim out rows =
  let poly = DD.of_constraints_closed ~man dim (BatList.enum rows) in
  let gens = DD.enum_generators poly |> BatList.of_enum in
  if List.length gens > 256 then raise Unsupported;
  let project v = V.fold (fun i q a -> if i < out then V.add_term q i a else a) v V.zero in
  let directions = List.filter_map (fun (k,v) -> let w = project v in
      if k = `Vertex || V.equal w V.zero then None else Some (k,w)) gens in
  let evaluate v x = QQ.add (V.coeff Linear.const_dim v) (V.dot v x) in
  let feasible x = List.for_all (fun (k,v) -> let c = QQ.compare (evaluate v x) QQ.zero in
          if k = `Zero then c = 0 else c >= 0) rows in
  let points = ref [] in
  let sample (_,v) =
    let vars = V.fold (fun i q l -> if Option.is_some (QQ.to_zz q) then l else (i,q)::l) v [] in
    let rec round x = function
      | [] -> if feasible x then points := project x :: !points
      | (i,q)::rest -> List.iter (fun z -> round (V.set i (QQ.of_zz z) x) rest) [QQ.floor q;QQ.ceiling q] in
    if List.length vars <= 7 then round v vars in
  List.iter sample (List.filter (fun (k,_) -> k = `Vertex) gens);
  let ctx = Z3.mk_context [] in
  let module I = Z3.Arithmetic.Integer in
  let vars = Array.init dim (fun i -> I.mk_const_s ctx (string_of_int i)) in
  let scalar q = I.mk_numeral_s ctx (ZZ.show (Option.get (QQ.to_zz q))) in
  let lin v = V.fold (fun i q acc ->
      let t = if i = Linear.const_dim then scalar q else if QQ.equal q QQ.one then vars.(i)
        else Z3.Arithmetic.mk_mul ctx [scalar q; vars.(i)] in t::acc) v []
    |> function [] -> scalar QQ.zero | [t] -> t | ts -> Z3.Arithmetic.mk_add ctx ts in
  let atom (k,v) =
    let lhs = lin v and zero = scalar QQ.zero in
    if k = `Zero then Z3.Boolean.mk_eq ctx lhs zero else Z3.Arithmetic.mk_ge ctx lhs zero in
  let constraints = List.map atom rows in
  let solver = Z3.Solver.mk_solver ctx None in
  let params = Z3.Params.mk_params ctx in
  Z3.Params.add_int params (Z3.Symbol.mk_string ctx "timeout") 350;
  Z3.Solver.set_parameters solver params; Z3.Solver.add solver constraints;
  let point m = Array.to_list (Array.mapi (fun i x ->
      let t = Option.get (Z3.Model.eval m x true) in
      QQ.of_string (Z3.Arithmetic.Integer.numeral_to_string t), i) vars) |> V.of_list in
  let sample_outside facets =
    let outside = Z3.Boolean.mk_not ctx (Z3.Boolean.mk_and ctx (List.map atom facets)) in
    match Z3.Solver.check solver [outside] with
    | Z3.Solver.UNSATISFIABLE -> None
    | Z3.Solver.UNKNOWN -> raise Unsupported
    | Z3.Solver.SATISFIABLE -> Some (point (Option.get (Z3.Solver.get_model solver))) in
  let support v =
    let opt = Z3.Optimize.mk_opt ctx in
    Z3.Optimize.set_parameters opt params;
    Z3.Optimize.add opt constraints;
    ignore (Z3.Optimize.minimize opt (lin v));
    match Z3.Optimize.check opt with
    | Z3.Solver.SATISFIABLE -> Option.map point (Z3.Optimize.get_model opt)
    | _ -> None in
  if !points = [] then (match Z3.Solver.check solver [] with
    | Z3.Solver.SATISFIABLE -> points := [project (point (Option.get (Z3.Solver.get_model solver)))]
    | _ -> raise Unsupported);
  let hull = DD.of_generators ~man out (BatList.enum (List.map (fun v -> `Vertex,v)
      (List.sort_uniq V.compare !points) @ directions)) in
  let rec certify fuel h =
    let facets = DD.enum_constraints h |> BatEnum.map primitive |> BatList.of_enum in
    match sample_outside facets with None -> h | Some x ->
      if fuel = 0 then raise Unsupported;
      let x = project x in
      let violated = List.find_map (fun (k,v) ->
          let sign = QQ.compare (evaluate v x) QQ.zero in
          if sign < 0 then Some v else if k = `Zero && sign > 0 then Some (V.negate v) else None) facets in
      let pts = match Option.bind violated support with
        | Some w when feasible w -> [x;project w] | _ -> [x] in
      let step = DD.of_generators ~man out (List.map (fun p -> `Vertex,p) pts |> BatList.enum) in
      certify (fuel-1) (DD.join h step) in
  certify 60 hull

(* Eliminate genuinely rational witnesses before using integer rounding.
   Strict bounds remain strict through this projection. *)
let project_reals dims p =
  let rec go dims p = match dims with [] -> p | _ ->
    let rows = P.enum_constraints p |> BatList.of_enum in
    let cost i =
      let eq,lo,hi = List.fold_left (fun (e,l,h) (k,v) ->
          let s = QQ.compare (V.coeff i v) QQ.zero in
          if s = 0 then e,l,h else if k = `Zero then true,l,h
          else if s > 0 then e,l+1,h else e,l,h+1) (false,0,0) rows in
      if eq then 0 else lo * hi in
    let c,i = List.map (fun i -> cost i,i) dims |> List.fold_left min (max_int,0) in
    if c > 80 || List.length rows > 240 then raise Unsupported;
    go (List.filter ((<>) i) dims) (P.project [i] p) in
  go dims p

let image ~man srk terms atoms model =
  try

    let symbols = List.fold_left (fun set a -> Symbol.Set.union set (symbols a))
      (Array.fold_left (fun set t -> Symbol.Set.union set (symbols t)) Symbol.Set.empty terms) atoms in
    if not (Symbol.Set.for_all (fun s -> match typ_symbol srk s with `TyInt | `TyReal | `TyBool -> true | _ -> false) symbols)
       || List.length atoms > 160 then raise Unsupported;
    let syms = Symbol.Set.filter (fun s -> is_arith_typ (typ_symbol srk s)) symbols |> Symbol.Set.elements in
    let n = Array.length terms in
    let dims = List.mapi (fun i s -> s,i+n) syms |> Symbol.Map.of_list in
    let coord s = V.of_term QQ.one (Symbol.Map.find s dims) in
    let next = ref (n + List.length syms) in
    let reals = List.filter_map (fun sym -> if typ_symbol srk sym = `TyReal then Some (Symbol.Map.find sym dims) else None) syms in
    let integral v = V.is_integral v && List.for_all (fun i -> QQ.equal (V.coeff i v) QQ.zero) reals in
    let rows = List.fold_left (fun cs atom -> match Linear.destruct_lira srk ~vec_of_sym:coord atom with
      | `Tru | `Literal _ -> cs
      | `Atom ((`Zero | `Pos | `Nonneg) as k,v) -> (k,v)::cs
      | `Atom ((`IsInt | `NotInt) as k,v) ->
        if integral v then (if k = `NotInt then raise Unsupported else cs)
        else begin
          let residual = V.add_term (QQ.negate QQ.one) !next v in
          incr next;
          if k = `IsInt then (`Zero,residual)::cs
          else (`Pos,residual)::(`Pos,V.add_term QQ.one Linear.const_dim (V.negate residual))::cs
        end
      | _ -> raise Unsupported) [] atoms in
    let defs = Array.mapi (fun i t ->
      let v = Linear.linterm_of srk ~vec_of_sym:coord t in
      if not (integral v) then raise Unsupported;
      primitive (`Zero, V.add_term (QQ.negate QQ.one) i v)) terms in
    let p = P.of_constraints (BatEnum.append (BatArray.enum defs) (BatList.enum rows)) in
    let p = normalize (project_reals reals p) in
    let hidden = List.init (!next-n) (fun i -> i+n) |> List.filter (fun i -> not (List.mem i reals)) in
    let projected,_ = eliminate hidden p in
    let cs = List.concat_map (fun (vars,rows) ->
      let order = IntSet.elements vars in
      let out_count = List.length (List.filter (fun d -> d<n) order) in
      if out_count = 0 then [] else begin
        if List.length order > 14 then raise Unsupported;
        let indices = Hashtbl.create 17 in
        List.iteri (fun i d -> Hashtbl.add indices d i) order;
        let remap f v = V.fold (fun d q w ->
          V.add_term q (if d=Linear.const_dim then d else f d) w) v V.zero in
        let packed = List.map (fun (k,v) -> k,remap (Hashtbl.find indices) v) rows in
        let d = List.length order in
        let hull = try
            let h = integer_hull man d packed in
            if out_count = d then h else DD.project (List.init (d-out_count) (fun i -> out_count+i)) h
          with Unsupported ->
            if d > 9 then raise Unsupported;
            integer_image man d out_count packed in
        let order = Array.of_list order in
        DD.enum_constraints hull |> BatEnum.map (fun (k,v) -> k,remap (Array.get order) v) |> BatList.of_enum
      end) (factors projected) in
    Some (DD.of_constraints_closed ~man n (BatList.enum cs),
      fun i -> Interpretation.evaluate_term model terms.(i))
  with Unsupported | Z3.Error _ | Linear.Nonlinear | Invalid_argument _ | Not_found -> None
(* Ask for feasible extreme points in directions that the current iterate
   violates. They are extra generators. The ordinary closure test still
   decides when to stop. *)
let make_support ~man srk phi terms =
  let ctx = Z3.mk_context [] in
  let base = SrkZ3.z3_of_formula srk ctx phi in
  let outputs = Array.map (SrkZ3.z3_of_arith_term srk ctx) terms in
  let dim = Array.length outputs in
  let tried = ref [] in
  let coeff q = Z3.Arithmetic.Real.mk_numeral_s ctx (QQ.show q) in
  fun h model ->
    if DD.is_bottom h then None else
    let point = Array.mapi (fun i t -> Interpretation.evaluate_term model t,i) terms
        |> Array.to_list |> V.of_list |> V.add_term QQ.one Linear.const_dim in
    let normals = DD.enum_constraints h |> BatEnum.filter_map (fun (kind,v) ->
        let s = QQ.compare (V.dot point v) QQ.zero in
        if s < 0 then Some v else if kind = `Zero && s > 0 then Some (V.negate v) else None)
        |> BatList.of_enum in
    match List.find_map (fun v ->
        let normal = snd (V.pivot Linear.const_dim v) in
        let g = V.gcd_entries normal in
        if QQ.equal g QQ.zero then None else
        let normal = V.scalar_mul (QQ.inverse g) normal in
        if List.exists (V.equal normal) !tried then None else Some normal) normals with
    | None -> None
    | Some normal ->
      tried := normal :: !tried;
      let objective = V.fold (fun i q acc ->
          Z3.Arithmetic.mk_mul ctx [coeff q;outputs.(i)]::acc) normal [] |> Z3.Arithmetic.mk_add ctx in
      let opt = Z3.Optimize.mk_opt ctx in
      let params = Z3.Params.mk_params ctx in
      Z3.Params.add_int params (Z3.Symbol.mk_string ctx "timeout") 200;
      Z3.Optimize.set_parameters opt params;
      Z3.Optimize.add opt [base]; ignore (Z3.Optimize.minimize opt objective);
      match Z3.Optimize.check opt with
      | Z3.Solver.SATISFIABLE ->
        let m = Option.get (Z3.Optimize.get_model opt) in
        if not ((match Z3.Model.eval m base true with Some v -> Z3.Boolean.is_true v | None -> false)) then None else
        let read i t = let v = Option.get (Z3.Model.eval m t true) in
          if not (Z3.Expr.is_numeral v) then raise Unsupported;
          QQ.of_string (Z3.Arithmetic.Real.numeral_to_string v),i in
        let v = Array.mapi read outputs |> Array.to_list |> V.of_list in
        Some (DD.of_generators ~man dim (BatList.enum [`Vertex,v]))
      | _ -> None

