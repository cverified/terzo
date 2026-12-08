(* ========================================================================= *)
(* Terzo in HOL Light: loads the definitions (port/) and the theorems       *)
(* (proof/) of milestones M0 to M9, and prints the number of axioms (3:     *)
(* extensionality, choice and infinity).  The tests by evaluation are       *)
(* tests/run.ml and the examples tests/examples.ml; they take minutes and   *)
(* are not loaded here.                                                      *)
(* ========================================================================= *)

(* the libraries of HOL Light that the files below need, first, so that
   hol-check takes them from its kept session *)
needs "Library/grouptheory.ml";;
needs "Multivariate/homology.ml";;
needs "Library/iter.ml";;

(* M1: linear algebra, TERZO_COMPLEX_HOMOLOGY *)
needs "proof/basics.ml";;
needs "proof/combinations.ml";;
needs "proof/complexes.ml";;
needs "proof/smith.ml";;
needs "proof/invariant.ml";;
needs "proof/smith_homology.ml";;

(* M2: simplicial sets, TERZO_EFFECTIVE_SPACE_HOMOLOGY and the finite
   simplicial sets *)
needs "proof/simplicial.ml";;
needs "proof/finite.ml";;

(* M3: simplicial homology is singular homology, SIMPLICIAL_EQ_SINGULAR
   and TERZO_SINGULAR_HOMOLOGY *)
needs "proof/vertex_complexes.ml";;
needs "proof/relative.ml";;
needs "proof/polyhedra.ml";;
needs "proof/singular.ml";;

(* M4: reductions, equivalences, the perturbation lemmas, cones, bicones
   and tensor products; TERZO_SPACE_HOMOLOGY *)
needs "proof/reductions.ml";;
needs "proof/perturbation.ml";;
needs "proof/cones.ml";;
needs "proof/bicones.ml";;
needs "proof/tensor_products.ml";;

(* M5: monotone maps acting on simplices, Cartesian products and the
   Eilenberg-Zilber reduction; IS_SPACE_PRODUCT_SPACE *)
needs "proof/monotone.ml";;
needs "proof/operators.ml";;
needs "proof/cartesian_products.ml";;

(* M6: simplicial groups, twisting operators, the twisted product, the
   twisted Eilenberg-Zilber reduction and the total space of a
   fibration; IS_SPACE_FIBRATION_TOTAL_SPACE *)
needs "proof/simplicial_groups.ml";;
needs "proof/filtrations.ml";;
needs "proof/twisted_products.ml";;

(* M7: the nerves of cyclic groups, W-bar, the simplicial group algebra,
   the bar construction and the classifying space; VALID_NERVE_GROUP,
   VALID_CLASSIFYING_SET, VALID_CLASSIFYING_GROUP,
   IS_SPACE_CLASSIFYING_SPACE and IS_SPACE_EILENBERG_MACLANE_SPACE *)
needs "proof/presentations.ml";;
needs "proof/nerves.ml";;
needs "proof/classifying_sets.ml";;
needs "proof/algebras.ml";;
needs "proof/bar.ml";;
needs "proof/classifying_spaces.ml";;
needs "proof/eilenberg_maclane_spaces.ml";;

(* M8: Kan's loop group, the canonical twisting, the coalgebra of a
   simplicial set, the cobar construction and the loop space;
   VALID_LOOP_GROUP, VALID_CANONICAL_TWISTING, VALID_SIMPLICIAL_COALGEBRA,
   VALID_COBAR, VALID_COBAR_EFHM, IS_SPACE_LOOP_SPACE and
   IS_SPACE_ITERATED_LOOP_SPACE *)
needs "proof/free_groups.ml";;
needs "proof/loop_groups.ml";;
needs "proof/coalgebras.ml";;
needs "proof/cobar.ml";;
needs "proof/contractions.ml";;
needs "proof/loop_spaces.ml";;

(* M9: the cohomology class of an effective complex, the cocycles of
   K(Z/m, n) and the Whitehead tower; COHOMOLOGY_CLASS,
   COCYCLE_ELEMENT, WHITEHEAD_COCYCLE, IS_SPACE_WHITEHEAD_STAGE and
   TERZO_HOMOTOPY_GROUP *)
needs "proof/cohomology.ml";;
needs "proof/cocycles.ml";;
needs "proof/whitehead.ml";;

(* the number of axioms *)
Format.print_string
  ("Terzo: " ^ Stdlib.string_of_int (length (axioms ())) ^ " axioms");;
Format.print_newline ();;
