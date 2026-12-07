(* ========================================================================= *)
(* Coalgebras, and the coalgebra of the chains of a simplicial set (the     *)
(* Alexander-Whitney diagonal) (terzo-ocaml/src/coalgebras.ml).  Kenzo:      *)
(* coalgebras.lisp, simplicial-sets.lisp (face-dgnl).                        *)
(* ========================================================================= *)

needs "port/cartesian_products.ml";;

(* Clgb c delta is a coalgebra: a chain complex c with a coproduct
   delta : C -> C (x) C of degree 0.  Invariants (proof obligations):
   delta is a chain map and coassociative.  (The counit, given by the
   base point for the chains of a reduced simplicial set, is not used:
   the cobar construction needs only the coproduct.)  Kenzo: coalgebra,
   with its cprd slot *)
let coalgebra_INDUCT,coalgebra_RECURSION = define_type
  "coalgebra = Clgb chain_complex linear_map";;

(* the chain complex of a coalgebra *)
let coalgebra_complex = new_recursive_definition coalgebra_RECURSION
  `coalgebra_complex (Clgb c dl) = c`;;

(* the coproduct of a coalgebra *)
let coproduct = new_recursive_definition coalgebra_RECURSION
  `coproduct (Clgb c dl) = dl`;;

(* the Alexander-Whitney diagonal C X -> C X (x) C X of the given chain
   complex of X: x -> sum_p (front p-face of x) (x) (back (n-p)-face of
   x), degenerate faces omitted (on a generator that is not a simplex,
   OCaml raises Invalid_argument; here the zero combination).  Kenzo:
   face-dgnl *)
let simplicial_coalgebra = new_definition
  `simplicial_coalgebra x c =
     let cc = tensor_product c c in
     Clgb c
       (map_on_generators c cc (&0) (\n g.
          match g with
            Gmsm s ->
              let a = abstract_simplex s in
              let fronts = front_faces x n a in
              let backs = REVERSE (back_faces x n a) in
              combination_of_terms n
                (list_concat
                   (MAP2 (\front back.
                            match (front,back) with
                              ((p,Absm (Dgop []) u),Absm (Dgop []) v) ->
                                [(&1,Tnpr (Deg p (Gmsm u))
                                       (Deg (n - p) (Gmsm v)))]
                            | _ -> [])
                      (list_mapi (\k f. (n - k,f)) fronts)
                      backs))
          | _ -> zero_combination n))`;;
