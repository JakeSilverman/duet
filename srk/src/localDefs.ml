open Syntax

(* Every variable outside the protected set is existential at this interface.
   At a conjunction protect symbols shared by two children before descending.
   Disjuncts can choose their private witnesses independently. *)
let simplify srk protected phi =
  let free = Expr.ExprMemo.memo symbols in
  let flatten tag phi =
    let rec collect acc phi = match tag, Formula.destruct srk phi with
      | And, `And xs | Or, `Or xs -> List.fold_left collect acc xs
      | _ -> phi :: acc in
    List.rev (collect [] phi)
  in
  let definition locked blocked defined a b =
    match ArithTerm.destruct srk a with
    | `App (x, []) when not (Symbol.Set.mem x locked || Symbol.Set.mem x blocked ||
                            Symbol.Map.mem x defined) &&
                      typ_symbol srk x = expr_typ srk b && size b <= 16 ->
      let deps = free (b :> (_, typ_fo) expr) in
      if Symbol.Set.mem x deps || Symbol.Set.exists (fun y -> Symbol.Map.mem y defined) deps
      then None else Some (x,b,deps)
    | _ -> None
  in
  let rec go locked phi =
    match Formula.destruct srk phi with
    | `Or _ -> mk_or srk (List.map (go locked) (flatten Or phi))
    | `And _ ->
      let xs = flatten And phi in
      let defs,_,rest = List.fold_left (fun (defs,blocked,rest) child ->
        let binding = match Formula.destruct srk child with
          | `Atom (`Arith (`Eq,a,b)) ->
            (match definition locked blocked defs a b with
             | Some _ as found -> found | None -> definition locked blocked defs b a)
          | _ -> None in
        match binding with
        | None -> defs,blocked,child::rest
        | Some (x,t,deps) -> Symbol.Map.add x (t :> (_, typ_fo) expr) defs,
                              Symbol.Set.union blocked deps,rest)
        (Symbol.Map.empty,Symbol.Set.empty,[]) xs in
      let rest = List.rev rest in
      let rest = if Symbol.Map.is_empty defs then rest
        else List.map (substitute_map srk defs) rest in
      let _,visible = List.fold_left (fun (seen,overlap) child ->
        let fs = free (child :> (_,typ_fo) expr) in
        Symbol.Set.union seen fs, Symbol.Set.union overlap (Symbol.Set.inter seen fs))
        (Symbol.Set.empty,locked) rest in
      mk_and srk (List.map (go visible) rest)
    | _ -> phi in
  go protected phi
