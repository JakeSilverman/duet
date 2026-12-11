open Syntax
module P = Polyhedron
module V = Linear.QQVector
module M = Linear.QQMatrix
let frac q = QQ.sub q (QQ.of_zz (QQ.floor q))

(* For tight integral rows a_i x + c_i = s_i >= 0 at a vertex v,
   x_j + sum_i (-lambda_i) s_i = v_j whenever sum_i lambda_i a_i = e_j.
   Integer x and slacks imply sum_i frac(-lambda_i) s_i >= frac(v_j). *)
let at_vertex rows v =
  let tight = List.filter (fun (_,r) ->
      QQ.equal (QQ.add (V.coeff Linear.const_dim r) (V.dot v r)) QQ.zero) rows
    |> Array.of_list in
  let a = Array.fold_left (fun (i,m) (_,r) ->
      i+1,M.add_row i (snd (V.pivot Linear.const_dim r)) m) (0,M.zero) tight |> snd |> M.transpose in
  let one j q =
    match Linear.solve a (V.of_term QQ.one j) with
    | None -> []
    | Some lambda ->
      List.filter_map (fun sign ->
          let beta = frac (QQ.mul sign q) in
          if QQ.equal beta QQ.zero then None else
          let row = V.fold (fun i l acc ->
              V.add acc (V.scalar_mul (frac (QQ.negate (QQ.mul sign l))) (snd tight.(i))))
              lambda (Linear.const_linterm (QQ.negate beta)) in
          Some (ProjectHull.primitive (`Nonneg,row))) [QQ.one;QQ.negate QQ.one] in
  V.fold (fun j q acc -> if Option.is_some (QQ.to_zz q) then acc else one j q @ acc) v []

let union ~man n pieces =
  let make rows = DD.of_constraints_closed ~man n (BatList.enum rows) in
  let initial=List.map make pieces in
  let join ps=List.fold_left DD.join (P.dd_of ~man n P.bottom) ps in
  let value v r = QQ.add (V.coeff Linear.const_dim r) (V.dot v r) in
  let contained v = List.exists (List.for_all (fun (k,r) ->
      let q = value v r in if k = `Zero then QQ.equal q QQ.zero else QQ.leq QQ.zero q)) pieces in
  let rec iter fuel ps =
    let h=join ps in
    let vertices=BatList.of_enum (BatEnum.filter_map (function `Vertex,v -> Some v | _-> None) (DD.enum_generators h)) in
    let bad=List.filter (fun v-> not (V.is_integral v && contained v)) vertices in
    if vertices=[] && not (DD.is_bottom h) then raise ProjectHull.Unsupported;
    if bad=[] then h else if fuel=0 || List.length bad>200 then raise ProjectHull.Unsupported else
    let strengthen poly =
      let rows = DD.enum_constraints poly |> BatEnum.map ProjectHull.primitive |> BatList.of_enum in
      let local = List.filter (fun v -> List.for_all (fun (k,r) ->
          let q=value v r in if k=`Zero then QQ.equal q QQ.zero else QQ.leq QQ.zero q) rows) bad in
      let cuts=List.concat_map (at_vertex rows) local in
      (* Retain integer points on either side of a fractional coordinate, then
         intersect the resulting split cuts. Splitting each disjunct separately
         lets facets hidden in the union disappear without being enumerated. *)
      let splits=List.concat_map (fun v -> V.fold (fun d q acc ->
          if Option.is_some (QQ.to_zz q) then acc else (d,QQ.floor q)::acc) v []) local |> List.sort_uniq compare in
      let base=make (cuts@rows) in
      List.fold_left (fun current (d,k) ->
          let row=V.add_term (QQ.negate QQ.one) d (Linear.const_linterm (QQ.of_zz k)) in
          let high=V.add_term (QQ.negate QQ.one) Linear.const_dim (V.negate row) in
          let split r=DD.meet base (make [`Nonneg,r]) in
          DD.meet current (DD.join (split row) (split high))) base splits in
    let next = List.map strengthen ps in
    if List.for_all2 DD.equal ps next then raise ProjectHull.Unsupported;
    iter (fuel-1) next in
  iter 30 initial
