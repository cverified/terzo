(* ========================================================================= *)
(* Simplicial groups and twisting operators                                 *)
(* (terzo-ocaml/src/simplicial_groups.ml).  Kenzo: simplicial-groups.lisp,  *)
(* and the fibrations of simplicial-mrphs.lisp (simplicial morphisms of     *)
(* degree -1).                                                               *)
(* ========================================================================= *)

needs "port/simplicial_sets.ml";;

(* Smgr x product inverse is a simplicial group with underlying
   simplicial set x: product n a b and inverse n a are the group law and
   the inverse in the group of all (abstract) n-simplices, whose unit is
   the degenerate base point.  Invariants (proof obligations): the group
   axioms in each dimension, and the faces and degeneracies are group
   homomorphisms.  Kenzo: simplicial-group, with grml and grin (there
   given on non-degenerate pairs and extended by a-grml4) *)
let simplicial_group_INDUCT,simplicial_group_RECURSION = define_type
  "simplicial_group =
     Smgr simplicial_set
          (int->abstract_simplex->abstract_simplex->abstract_simplex)
          (int->abstract_simplex->abstract_simplex)";;

(* an abelian simplicial group: the product is commutative.  Kenzo:
   ab-simplicial-group *)
let abelian_simplicial_group_INDUCT,abelian_simplicial_group_RECURSION =
  define_type "abelian_simplicial_group = Sab simplicial_group";;

(* the simplicial group with the given data (product is a constant of
   HOL Light, so the arguments are called pr and iv).  Kenzo:
   build-smgr *)
let simplicial_group = new_definition
  `simplicial_group x pr iv = Smgr x pr iv`;;

(* the underlying simplicial set *)
let group_simplicial_set = new_recursive_definition
  simplicial_group_RECURSION
  `group_simplicial_set (Smgr x p i) = x`;;

(* the product of two abstract n-simplices.  Kenzo: a-grml4 *)
let simplicial_product = new_recursive_definition
  simplicial_group_RECURSION
  `simplicial_product (Smgr x p i) n a b = p n a b`;;

(* the inverse of an abstract n-simplex.  Kenzo: a-grin4 *)
let simplicial_inverse = new_recursive_definition
  simplicial_group_RECURSION
  `simplicial_inverse (Smgr x p i) n a = i n a`;;

(* the unit of the group of n-simplices: the degenerate base point *)
let simplicial_unit = new_recursive_definition
  simplicial_group_RECURSION
  `simplicial_unit (Smgr x p i) n = degenerate_base_point x n`;;

(* the simplicial group of an abelian simplicial group *)
let abelian_group_of = new_recursive_definition
  abelian_simplicial_group_RECURSION
  `abelian_group_of (Sab g) = g`;;

(* Twist b g tau is a twisting operator from the simplicial set b to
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
let twisting_operator_INDUCT,twisting_operator_RECURSION = define_type
  "twisting_operator =
     Twist simplicial_set simplicial_group
           (int->simplex->abstract_simplex)";;

(* the base of a twisting operator *)
let twisting_base = new_recursive_definition twisting_operator_RECURSION
  `twisting_base (Twist b g tau) = b`;;

(* the group of a twisting operator *)
let twisting_group = new_recursive_definition
  twisting_operator_RECURSION
  `twisting_group (Twist b g tau) = g`;;

(* the twisting operator on an abstract n-simplex (n >= 1).  Kenzo:
   tw-a-sintr3 *)
let twist = new_definition
  `twist t n a =
     match t with
       Twist b g tau ->
         match a with
           Absm d x ->
             if MEM (n - &1) (degeneracy_indices d)
             then simplicial_unit g (n - &1)
             else degenerate d (tau (n - degeneracy_length d) x)`;;
