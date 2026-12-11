(* The two interpretations agree until the first star. A shared path
   expression (including a procedure summary) can have both consumers. *)
type 'a t =
  | Shared of 'a
  | Split of { final : 'a Lazy.t; inner : 'a Lazy.t }

let shared x = Shared x
let final = function Shared x -> x | Split s -> Lazy.force s.final
let inner = function Shared x -> x | Split s -> Lazy.force s.inner

let map f = function
  | Shared x -> Shared (f x)
  | Split s -> Split { final = lazy (f (Lazy.force s.final));
                       inner = lazy (f (Lazy.force s.inner)) }

let map2 f x y = match x, y with
  | Shared a, Shared b -> Shared (f a b)
  | _ -> Split { final = lazy (f (final x) (final y));
                 inner = lazy (f (inner x) (inner y)) }

let equal eq x y =
  x == y || match x, y with
  | Shared a, Shared b -> eq a b
  | _ -> eq (final x) (final y) && eq (inner x) (inner y)

let star ~terminal ~reusable body =
  (* Every star consumes its body's rational interpretation. Only the new
     witnesses depend on who subsequently consumes this star. *)
  Split { final = lazy (terminal (inner body));
          inner = lazy (reusable (inner body)) }
