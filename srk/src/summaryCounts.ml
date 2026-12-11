(* Dynamic scope covers the auxiliary closures that VASS builds while
   constructing a summary. DUET evaluates each closure synchronously. *)
let rational = ref false

let witness_type () : Syntax.typ =
  if !rational then `TyReal else `TyInt

let with_rational value f x =
  let previous = !rational in
  rational := value;
  Fun.protect ~finally:(fun () -> rational := previous) (fun () -> f x)
