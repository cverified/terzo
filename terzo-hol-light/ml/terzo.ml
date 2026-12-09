(* ========================================================================= *)
(* Terzo in HOL Light: loads the definitions (port/) and the theorems        *)
(* (proof/), and prints the number of axioms (3: extensionality, choice and  *)
(* infinity).  The tests by evaluation are tests/run.ml and the examples     *)
(* tests/examples.ml; they take minutes and are not loaded here.             *)
(* ========================================================================= *)

(* the libraries of HOL Light that the files below need, first, so that
   a session in which they are loaded can be saved and reused *)
needs "Library/grouptheory.ml";;
needs "Multivariate/homology.ml";;
needs "Library/iter.ml";;

(* linear algebra (blueprint, sections "Orders, combinations, complexes
   and maps" and "The Smith normal form and the homology of an effective
   complex"); TERZO_COMPLEX_HOMOLOGY *)
needs "proof/basics.ml";;
needs "proof/combinations.ml";;
needs "proof/complexes.ml";;
needs "proof/smith.ml";;
needs "proof/invariant.ml";;
needs "proof/smith_homology.ml";;

(* simplicial sets (blueprint, section "Simplicial sets and their
   chains"); TERZO_EFFECTIVE_SPACE_HOMOLOGY and the finite simplicial
   sets *)
needs "proof/simplicial.ml";;
needs "proof/finite.ml";;

(* simplicial homology is singular homology (blueprint, section
   "Simplicial and singular homology of a finite simplicial complex");
   SIMPLICIAL_EQ_SINGULAR and TERZO_SINGULAR_HOMOLOGY *)
needs "proof/vertex_complexes.ml";;
needs "proof/relative.ml";;
needs "proof/polyhedra.ml";;
needs "proof/singular.ml";;

(* reductions, equivalences, the perturbation lemmas, cones, bicones
   and tensor products (blueprint, section "Reductions, equivalences and
   the perturbation lemmas"); TERZO_SPACE_HOMOLOGY *)
needs "proof/reductions.ml";;
needs "proof/perturbation.ml";;
needs "proof/cones.ml";;
needs "proof/bicones.ml";;
needs "proof/tensor_products.ml";;

(* monotone maps acting on simplices, Cartesian products and the
   Eilenberg-Zilber reduction (blueprint, section "Cartesian products and
   the Eilenberg-Zilber reduction"); IS_SPACE_PRODUCT_SPACE *)
needs "proof/monotone.ml";;
needs "proof/operators.ml";;
needs "proof/cartesian_products.ml";;

(* simplicial groups, twisting operators, the twisted product, the
   twisted Eilenberg-Zilber reduction and the total space of a
   fibration (blueprint, section "Fibrations");
   IS_SPACE_FIBRATION_TOTAL_SPACE *)
needs "proof/simplicial_groups.ml";;
needs "proof/filtrations.ml";;
needs "proof/twisted_products.ml";;

(* the nerves of cyclic groups, W-bar, the simplicial group algebra,
   the bar construction and the classifying space (blueprint, section
   "Classifying spaces and Eilenberg-MacLane spaces"); VALID_NERVE_GROUP,
   VALID_CLASSIFYING_SET, VALID_CLASSIFYING_GROUP,
   IS_SPACE_CLASSIFYING_SPACE and IS_SPACE_EILENBERG_MACLANE_SPACE *)
needs "proof/presentations.ml";;
needs "proof/nerves.ml";;
needs "proof/classifying_sets.ml";;
needs "proof/algebras.ml";;
needs "proof/bar.ml";;
needs "proof/classifying_spaces.ml";;
needs "proof/eilenberg_maclane_spaces.ml";;

(* Kan's loop group, the canonical twisting, the coalgebra of a
   simplicial set, the cobar construction and the loop space
   (blueprint, section "Loop spaces");
   VALID_LOOP_GROUP, VALID_CANONICAL_TWISTING, VALID_SIMPLICIAL_COALGEBRA,
   VALID_COBAR, VALID_COBAR_EFHM, IS_SPACE_LOOP_SPACE and
   IS_SPACE_ITERATED_LOOP_SPACE *)
needs "proof/free_groups.ml";;
needs "proof/loop_groups.ml";;
needs "proof/coalgebras.ml";;
needs "proof/cobar.ml";;
needs "proof/contractions.ml";;
needs "proof/loop_spaces.ml";;

(* the cohomology class of an effective complex, the cocycles of
   K(Z/m, n) and the Whitehead tower (blueprint, section "The Whitehead
   tower"); COHOMOLOGY_CLASS,
   COCYCLE_ELEMENT, WHITEHEAD_COCYCLE, IS_SPACE_WHITEHEAD_STAGE and
   TERZO_HOMOTOPY_GROUP *)
needs "proof/cohomology.ml";;
needs "proof/cocycles.ml";;
needs "proof/whitehead.ml";;

(* the number of axioms *)
Format.print_string
  ("Terzo: " ^ Stdlib.string_of_int (length (axioms ())) ^ " axioms");;
Format.print_newline ();;
