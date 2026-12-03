(* ========================================================================= *)
(* Reductions, equivalences, effective homology and spaces (blueprint,      *)
(* section "M4", subsection "Reductions and equivalences").                  *)
(* ========================================================================= *)

needs "proof/finite.ml";;

(* ------------------------------------------------------------------------- *)
(* Definition "Valid reductions, equivalences, effective homology, spaces". *)
(* ------------------------------------------------------------------------- *)

(* the comment of reduction: c and d are valid complexes, f a chain map
   from c to d, g one from d to c, h a map of degree 1 from c to c, and
   f g = 1, d h + h d = 1 - g f, f h = 0, h g = 0, h h = 0 on the
   carriers *)
let valid_reduction = new_recursive_definition reduction_RECURSION
  `valid_reduction (Rdct c d f g h) <=>
     valid_complex c /\ valid_complex d /\
     valid_chain_map f /\ map_source f = c /\ map_target f = d /\
     valid_chain_map g /\ map_source g = d /\ map_target g = c /\
     valid_map h /\ map_degree h = &1 /\
     map_source h = c /\ map_target h = c /\
     (!n x. x IN group_carrier (FST (complex_of d) n)
            ==> map_frag f n (map_frag g n x) = x) /\
     (!n x. x IN group_carrier (FST (complex_of c) n)
            ==> frag_add (SND (complex_of c) (n + &1) (map_frag h n x))
                  (map_frag h (n - &1) (SND (complex_of c) n x)) =
                frag_sub x (map_frag g n (map_frag f n x))) /\
     (!n x. x IN group_carrier (FST (complex_of c) n)
            ==> map_frag f (n + &1) (map_frag h n x) = frag_0) /\
     (!n x. x IN group_carrier (FST (complex_of d) n)
            ==> map_frag h n (map_frag g n x) = frag_0) /\
     (!n x. x IN group_carrier (FST (complex_of c) n)
            ==> map_frag h (n + &1) (map_frag h n x) = frag_0)`;;

(* the comment of equivalence: two valid reductions with the same top *)
let valid_equivalence = new_recursive_definition equivalence_RECURSION
  `valid_equivalence (Hmeq l r) <=>
     valid_reduction l /\ valid_reduction r /\
     reduction_top l = reduction_top r`;;

(* the comment of effective_homology: a valid equivalence whose right
   bottom is the complex of a valid effective complex *)
let valid_efhm = new_recursive_definition effective_homology_RECURSION
  `valid_efhm (Efhm q e) <=>
     valid_equivalence q /\ valid_effective e /\
     equivalence_right q = effective_complex e`;;

(* the comment of space: a valid simplicial set with valid effective
   homology of its normalized chain complex *)
let is_space = new_recursive_definition space_RECURSION
  `is_space (Space x q) <=>
     valid_simplicial_set x /\ valid_efhm q
       /\ efhm_complex q = chains x`;;

(* ------------------------------------------------------------------------- *)
(* Lemma "A reduction is an isomorphism on homology".                        *)
(* ------------------------------------------------------------------------- *)

(* f of a valid reduction induces isomorphisms on homology *)
let REDUCTION_HOMOLOGY = prove
 (`!c d f g h n.
     valid_reduction (Rdct c d f g h)
     ==> group_isomorphism
           (complex_homology (complex_of c) n,
            complex_homology (complex_of d) n)
           (complex_induced (complex_of c) (complex_of d)
             (map_frag f) n)`,
  HOLE_TAC);;

(* g of a valid reduction induces the inverse isomorphisms *)
let REDUCTION_HOMOLOGY_INVERSE = prove
 (`!c d f g h n x.
     valid_reduction (Rdct c d f g h) /\
     x IN group_carrier (complex_homology (complex_of c) n)
     ==> complex_induced (complex_of d) (complex_of c) (map_frag g) n
           (complex_induced (complex_of c) (complex_of d) (map_frag f) n
              x) = x`,
  HOLE_TAC);;

(* the left and right bottom complexes of a valid equivalence have
   isomorphic homology groups *)
let EQUIVALENCE_HOMOLOGY = prove
 (`!q n. valid_equivalence q
         ==> complex_homology (complex_of (equivalence_left q)) n
             isomorphic_group
             complex_homology (complex_of (equivalence_right q)) n`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Lemma "Trivial and composite reductions".                                 *)
(* ------------------------------------------------------------------------- *)

(* the trivial reduction of a valid complex is valid *)
let VALID_TRIVIAL_REDUCTION = prove
 (`!c. valid_complex c ==> valid_reduction (trivial_reduction c)`,
  HOLE_TAC);;

(* the trivial equivalence of a valid complex is valid *)
let VALID_TRIVIAL_EQUIVALENCE = prove
 (`!c. valid_complex c ==> valid_equivalence (trivial_equivalence c)`,
  HOLE_TAC);;

(* the equivalence of a valid reduction is valid *)
let VALID_EQUIVALENCE_OF_REDUCTION = prove
 (`!r. valid_reduction r
   ==> valid_equivalence (equivalence_of_reduction r)`,
  HOLE_TAC);;

(* the composite of valid reductions from c to d and from d to e is a
   valid reduction from c to e *)
let VALID_COMPOSE_REDUCTIONS = prove
 (`!r1 r2. valid_reduction r1 /\ valid_reduction r2 /\
           reduction_bottom r1 = reduction_top r2
           ==> valid_reduction (compose_reductions r2 r1) /\
               reduction_top (compose_reductions r2 r1) =
               reduction_top r1 /\
               reduction_bottom (compose_reductions r2 r1) =
               reduction_bottom r2`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Lemma "Validity is extensional".                                          *)
(* ------------------------------------------------------------------------- *)

(* a valid reduction stays valid when its complexes are replaced by valid
   ones with the same memberships and the same chains of the
   differentials on members, and its maps by valid ones between the new
   complexes with the same degrees and the same map_frag on the carriers *)
let VALID_REDUCTION_EXTENSIONAL = prove
 (`!c d f g h c' d' f' g' h'.
     valid_reduction (Rdct c d f g h) /\
     valid_complex c' /\ valid_complex d' /\
     complex_member c' = complex_member c /\
     complex_member d' = complex_member d /\
     (!n x. complex_member c n x
            ==> chain_of (differential c' n x) =
                chain_of (differential c n x)) /\
     (!n x. complex_member d n x
            ==> chain_of (differential d' n x) =
                chain_of (differential d n x)) /\
     valid_map f' /\ map_source f' = c' /\ map_target f' = d' /\
     map_degree f' = &0 /\
     valid_map g' /\ map_source g' = d' /\ map_target g' = c' /\
     map_degree g' = &0 /\
     valid_map h' /\ map_source h' = c' /\ map_target h' = c' /\
     map_degree h' = &1 /\
     (!n x. x IN group_carrier (FST (complex_of c) n)
            ==> map_frag f' n x = map_frag f n x) /\
     (!n x. x IN group_carrier (FST (complex_of d) n)
            ==> map_frag g' n x = map_frag g n x) /\
     (!n x. x IN group_carrier (FST (complex_of c) n)
            ==> map_frag h' n x = map_frag h n x)
     ==> valid_reduction (Rdct c' d' f' g' h')`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Theorem TERZO_SPACE_HOMOLOGY.                                             *)
(* ------------------------------------------------------------------------- *)

(* the homology that a valid effective homology computes is that of its
   complex *)
let TERZO_EFHM_HOMOLOGY = prove
 (`!q n. valid_efhm q
         ==> group_of (efhm_homology q n) isomorphic_group
             complex_homology (complex_of (efhm_complex q)) n`,
  HOLE_TAC);;

(* goal 1: the homology that Terzo computes for a space is the homology
   of the normalized chain complex of its simplicial set *)
let TERZO_SPACE_HOMOLOGY = prove
 (`!X n. is_space X
         ==> group_of (space_homology X n) isomorphic_group
             simplicial_homology (space_simplicial_set X) n`,
  HOLE_TAC);;

(* an effective space, under the hypotheses of
   TERZO_EFFECTIVE_SPACE_HOMOLOGY, is a space *)
let IS_SPACE_EFFECTIVE_SPACE = prove
 (`!X b. valid_simplicial_set X /\
         (!k x. MEM x (b k) <=> simplicial_member X k x)
         ==> is_space (effective_space X b)`,
  HOLE_TAC);;

(* the space of a valid table is a space *)
let IS_SPACE_FINITE_SPACE = prove
 (`!t. valid_table t ==> is_space (finite_space t)`,
  HOLE_TAC);;

(* the spheres are spaces *)
let IS_SPACE_SPHERE = prove
 (`!n. &1 <= n ==> is_space (sphere n)`,
  HOLE_TAC);;

(* the Moore spaces are spaces *)
let IS_SPACE_MOORE = prove
 (`!m n. &2 <= n /\ &1 <= m /\ &2 * m <= n + &2
         ==> is_space (moore m n)`,
  HOLE_TAC);;

(* the standard simplices are spaces *)
let IS_SPACE_DELTA = prove
 (`!k. &0 <= k ==> is_space (delta k)`,
  HOLE_TAC);;

(* the finite simplicial complexes are spaces *)
let IS_SPACE_COMPLEX_SPACE = prove
 (`!fs. valid_facets fs ==> is_space (complex_space fs)`,
  HOLE_TAC);;
