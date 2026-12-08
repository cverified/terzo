(* ========================================================================= *)
(* Algebras, and the algebra of the chains of a simplicial group (the       *)
(* Eilenberg-MacLane map followed by the group law)                         *)
(* (terzo-ocaml/src/algebras.ml).  Kenzo: algebras.lisp,                    *)
(* simplicial-groups.lisp (smgr-aprd).                                       *)
(* ========================================================================= *)

needs "port/simplicial_groups.ml";;
needs "port/cartesian_products.ml";;

(* Algb a mu is an algebra: a chain complex a with a product
   mu : A (x) A -> A of degree 0.  Invariants (proof obligations): mu is
   a chain map and associative, with the base point as unit.  Kenzo:
   algebra, with its aprd slot *)
let algebra_INDUCT,algebra_RECURSION = define_type
  "algebra = Algb chain_complex linear_map";;

(* the chain complex of an algebra *)
let algebra_complex = new_recursive_definition algebra_RECURSION
  `algebra_complex (Algb a mu) = a`;;

(* the product of an algebra *)
let algebra_product = new_recursive_definition algebra_RECURSION
  `algebra_product (Algb a mu) = mu`;;

(* the algebra of the given chain complex of a simplicial group G: the
   shuffle map followed by the group law, so the product of x (x) y is
   the sum over the terms (c, (mu, nu)) of the shuffle operator of
   c (x . mu) . (y . nu), the degenerate products omitted.  On a
   generator that is not a tensor of simplices (OCaml raises
   Invalid_argument) it is the zero combination.  Kenzo: smgr-aprd
   (cmps grml eml) *)
let simplicial_group_algebra = new_definition
  `simplicial_group_algebra g c =
     let cc = tensor_product c c in
     let shuffles =
       \p q. operator_degeneracies (shuffle_operator p q) in
     Algb c
       (map_on_generators cc c (&0) (\n t.
          match t with
            Tnpr (Deg p (Gmsm u)) (Deg q (Gmsm v)) ->
              sum_combinations n
                (MAP (\(k,(d1,d2)).
                        scale_combination k
                          (abstract_chain n
                             (simplicial_product g n (Absm d1 u)
                                (Absm d2 v))))
                   (shuffles p q))
          | _ -> zero_combination n))`;;
