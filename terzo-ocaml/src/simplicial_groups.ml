(* Simplicial groups and twisting operators.  Kenzo:
   simplicial-groups.lisp, and the fibrations of simplicial-mrphs.lisp
   (simplicial morphisms of degree -1). *)

open Datatypes
open Simplicial_sets

(* Smgr (x, product, inverse) is a simplicial group with underlying
   simplicial set x: product n a b and inverse n a are the group law and
   the inverse in the group of all (abstract) n-simplices, whose unit is
   the degenerate base point.  Invariants (proof obligations): the group
   axioms in each dimension, and the faces and degeneracies are group
   homomorphisms.  Kenzo: simplicial-group, with grml and grin (there
   given on non-degenerate pairs and extended by a-grml4) *)
type simplicial_group =
  Smgr of simplicial_set
          * (int -> abstract_simplex -> abstract_simplex -> abstract_simplex)
          * (int -> abstract_simplex -> abstract_simplex)

(* an abelian simplicial group: the product is commutative.  Kenzo:
   ab-simplicial-group *)
type abelian_simplicial_group = Sab of simplicial_group

(* the simplicial group with the given data.  Kenzo: build-smgr *)
let simplicial_group (x : simplicial_set)
    (product : int -> abstract_simplex -> abstract_simplex -> abstract_simplex)
    (inverse : int -> abstract_simplex -> abstract_simplex)
  : simplicial_group =
  Smgr (x, product, inverse)

(* the underlying simplicial set *)
let group_simplicial_set (Smgr (x, _, _)) : simplicial_set = x

(* the product of two abstract n-simplices.  Kenzo: a-grml4 *)
let simplicial_product (Smgr (_, p, _)) (n : int) (a : abstract_simplex)
    (b : abstract_simplex) : abstract_simplex =
  p n a b

(* the inverse of an abstract n-simplex.  Kenzo: a-grin4 *)
let simplicial_inverse (Smgr (_, _, i)) (n : int) (a : abstract_simplex)
  : abstract_simplex =
  i n a

(* the unit of the group of n-simplices: the degenerate base point *)
let simplicial_unit (Smgr (x, _, _)) (n : int) : abstract_simplex =
  degenerate_base_point x n

(* the simplicial group of an abelian simplicial group *)
let abelian_group_of (Sab g) : simplicial_group = g

(* Twist (b, g, tau) is a twisting operator from the simplicial set b to
   the simplicial group g: tau n x is an abstract (n-1)-simplex of g for
   every non-degenerate n-simplex x of b with n >= 1.  On degenerate
   simplices tau is extended by tau (s_K x) = s_K (tau x) when n - 1 is
   not in K, and tau (s_K x) = e otherwise (see twist).  Invariants
   (the twisting identities, proof obligations):
     d_i tau x = tau d_i x                              (i < n - 1),
     d_(n-1) tau x = (tau d_n x)^-1 . tau d_(n-1) x     in Kenzo's
   convention, as checked by the simplicial identities of the twisted
   product, and tau of the base point degeneracies is e.  Kenzo: a
   fibration, a simplicial morphism of degree -1 *)
type twisting_operator =
  Twist of simplicial_set * simplicial_group
          * (int -> simplex -> abstract_simplex)

(* the base of a twisting operator *)
let twisting_base (Twist (b, _, _)) : simplicial_set = b

(* the group of a twisting operator *)
let twisting_group (Twist (_, g, _)) : simplicial_group = g

(* the twisting operator on an abstract n-simplex (n >= 1).  Kenzo:
   tw-a-sintr3 *)
let twist (Twist (_, g, tau)) (n : int) (Absm (d, x)) : abstract_simplex =
  if List.mem (n - 1) (degeneracy_indices d) then simplicial_unit g (n - 1)
  else degenerate d (tau (n - degeneracy_length d) x)
