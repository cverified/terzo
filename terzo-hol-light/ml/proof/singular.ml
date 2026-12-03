(* ========================================================================= *)
(* Simplicial homology is singular homology, for finite simplicial          *)
(* complexes (blueprint: Lemmas "The comparison for a simplex", "Excision   *)
(* of a maximal simplex", Theorems "Simplicial and singular homology",       *)
(* SIMPLICIAL_EQ_SINGULAR and TERZO_SINGULAR_HOMOLOGY).                      *)
(* ========================================================================= *)

needs "proof/polyhedra.ml";;
needs "proof/finite.ml";;

type_invention_error := true;;
prioritize_int ();;

(* a convex set of the product of copies of the reals with a point is
   contractible: the straight line homotopy to the point *)
let CONTRACTIBLE_CONVEX_PRODUCT = prove
 (`!s a:num->real.
     a IN s /\
     (!x y t. x IN s /\ y IN s /\ &0 <= t /\ t <= &1
              ==> (\i. (&1 - t) * x i + t * y i) IN s)
     ==> contractible_space
           (subtopology (product_topology (:num) (\i.
             euclideanreal)) s)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CONTRACTIBLE_SPACE] THEN
    DISJ2_TAC THEN
  EXISTS_TAC `a:num->real` THEN
  REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; TOPSPACE_PRODUCT_TOPOLOGY; o_DEF;
              TOPSPACE_EUCLIDEANREAL; IN_INTER; IN_CARTESIAN_PRODUCT;
              EXTENSIONAL_UNIV; IN_UNIV] THEN
  ASM_REWRITE_TAC[homotopic_with] THEN
  EXISTS_TAC `\z:real#(num->real). \i. (&1 - FST z) * SND z i +
                                       FST z * (a:num->real) i` THEN
  REWRITE_TAC[FUN_EQ_THM] THEN
  REPEAT CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC; REAL_ARITH_TAC] THEN
  ABBREV_TAC
   `X = prod_topology (subtopology euclideanreal (real_interval[&0,&1]))
          (subtopology (product_topology (:num) (\i.
            euclideanreal)) s)` THEN
  SUBGOAL_THEN `continuous_map (X,euclideanreal) (\z:real#(num->real).
                  FST z) /\
                !i. continuous_map (X,euclideanreal)
                      (\z:real#(num->real). SND z i)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "X" THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`euclideanreal`;
                     `subtopology euclideanreal (real_interval[&0,&1])`;
                     `subtopology (product_topology (:num)
                        (\i. euclideanreal)) s`; `\t:real. t`]
        CONTINUOUS_MAP_OF_FST);
      GEN_TAC THEN
      MP_TAC(ISPECL [`euclideanreal`;
                     `subtopology euclideanreal (real_interval[&0,&1])`;
                     `subtopology (product_topology (:num)
                        (\i. euclideanreal)) s`; `\y:num->real. y i`]
        CONTINUOUS_MAP_OF_SND)] THEN
    REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISJ2_TAC THEN
    MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
    REWRITE_TAC[CONTINUOUS_MAP_ID] THEN
    MP_TAC(ISPECL [`\i:num. euclideanreal`; `(:num)`; `i:num`]
      CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN
    REWRITE_TAC[IN_UNIV];
    ALL_TAC] THEN
  REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY;
              CONTINUOUS_MAP_COMPONENTWISE_UNIV] THEN
  CONJ_TAC THENL
   [GEN_TAC THEN
    REPEAT((MATCH_MP_TAC CONTINUOUS_MAP_REAL_ADD ORELSE
            MATCH_MP_TAC CONTINUOUS_MAP_REAL_MUL ORELSE
            MATCH_MP_TAC CONTINUOUS_MAP_REAL_SUB) THEN CONJ_TAC) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ETA_AX]) THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_REAL_CONST];
    EXPAND_TAC "X" THEN
    REWRITE_TAC[TOPSPACE_PROD_TOPOLOGY; TOPSPACE_SUBTOPOLOGY;
                TOPSPACE_PRODUCT_TOPOLOGY; o_DEF;
                  TOPSPACE_EUCLIDEANREAL;
                SUBSET; FORALL_IN_IMAGE; FORALL_PAIR_THM; IN_CROSS;
                IN_INTER; IN_REAL_INTERVAL; IN_UNIV] THEN
    ASM_SIMP_TAC[]]);;

(* the polyhedron of a simplex is its closed simplex, which is
   contractible *)
let REALIZATION_SIMPLEX_FACES = prove
 (`!l. vertex_list l ==> realization (simplex_faces
   l) = closed_simplex l`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[realization; simplex_faces] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [REWRITE_TAC[UNIONS_SUBSET; FORALL_IN_GSPEC; IN_ELIM_THM] THEN
    SIMP_TAC[CLOSED_SIMPLEX_SUBSEQUENCE];
    MATCH_MP_TAC(SET_RULE
     `x IN s ==> (x:(num->real)->bool) SUBSET UNIONS s`) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `l:int list` THEN
    RULE_ASSUM_TAC(REWRITE_RULE[vertex_list]) THEN
    ASM_SIMP_TAC[SUBSEQUENCE_INCREASING; GSYM ALL_MEM]]);;

let CONTRACTIBLE_REALIZATION_SIMPLEX = prove
 (`!l. vertex_list l
       ==> contractible_space (realization_topology (simplex_faces l))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[realization_topology; REALIZATION_SIMPLEX_FACES] THEN
  MATCH_MP_TAC CONTRACTIBLE_CONVEX_PRODUCT THEN
  REWRITE_TAC[CLOSED_SIMPLEX_CONVEX] THEN
  ASM_SIMP_TAC[CLOSED_SIMPLEX_IMAGE; MEMBER_NOT_EMPTY; IMAGE_EQ_EMPTY;
               NONEMPTY_STANDARD_SIMPLEX]);;

(* the relative boundaries modulo the empty complex are the
   boundaries *)
let RELATIVE_BOUNDARIES_EMPTY = prove
 (`!K n. relative_boundaries (vertex_chains K)
   (vertex_subcomplex {}) n =
         group_image (FST (vertex_chains K) (n + &1),
           FST (vertex_chains K) n)
           (SND (vertex_chains K) (n + &1))`,
  REWRITE_TAC[RELATIVE_BOUNDARIES_PAIR] THEN
  REWRITE_TAC[VERTEX_SUBCOMPLEX_EMPTY; zero_subcomplex; group_image;
              vertex_chains; FREE_ABELIAN_GROUP; IN_SING] THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
  REWRITE_TAC[RIGHT_EXISTS_AND_THM; UNWIND_THM2;
              FRAG_MODULE `frag_add a frag_0 = a:generator frag`] THEN
  MESON_TAC[]);;

(* the first vertex of a simplex is one of its faces *)
let HD_IN_SIMPLEX_FACES = prove
 (`!l. vertex_list l ==> [HD l] IN simplex_faces l`,
  GEN_TAC THEN REWRITE_TAC[vertex_list] THEN
  STRUCT_CASES_TAC(ISPEC `l:int list` list_CASES) THEN
  REWRITE_TAC[NOT_CONS_NIL] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[simplex_faces; IN_ELIM_THM; NOT_CONS_NIL;
               SUBSEQUENCE_INCREASING; HD; PAIRWISE; ALL; MEM]);;

(* a homomorphism between trivial groups is an isomorphism *)
let GROUP_ISOMORPHISM_BETWEEN_TRIVIAL = prove
 (`!G H (f:A->B).
     group_homomorphism (G,H) f /\ trivial_group G /\ trivial_group H
     ==> group_isomorphism (G,H) f`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_ISOMORPHISM_EQ THEN
  EXISTS_TAC `\x:A. group_id H:B` THEN
  ASM_REWRITE_TAC[GROUP_ISOMORPHISM_TRIVIAL] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[trivial_group; group_homomorphism]) THEN
  ASM SET_TAC[]);;

(* Lemma "The comparison for a simplex" *)
let FULL_SIMPLEX_COMPARISON = prove
 (`!l n. vertex_list l
         ==> group_isomorphism
               (complex_homology (vertex_chains (simplex_faces l)) n,
                homology_group (n,
                  realization_topology (simplex_faces l)))
               (relative_comparison (simplex_faces l) {} n)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `K = simplex_faces l` THEN
  SUBGOAL_THEN `vertex_complex K` ASSUME_TAC THENL
   [ASM_MESON_TAC[VERTEX_COMPLEX_SIMPLEX_FACES]; ALL_TAC] THEN
  SUBGOAL_THEN `contractible_space (realization_topology K)` ASSUME_TAC
  THENL [ASM_MESON_TAC[CONTRACTIBLE_REALIZATION_SIMPLEX]; ALL_TAC] THEN
  MP_TAC(SPEC `l:int list` SIMPLEX_HOMOLOGY) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `n:int = &0` THENL
   [ALL_TAC;
    MATCH_MP_TAC GROUP_ISOMORPHISM_BETWEEN_TRIVIAL THEN
    ASM_SIMP_TAC[ABSOLUTE_COMPARISON;
                 TRIVIAL_HOMOLOGY_GROUP_CONTRACTIBLE_SPACE]] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  ABBREV_TAC `g0 = Gmsm (Vertices [HD l])` THEN
  ABBREV_TAC `s0 = vertex_simplex [HD l]` THEN
  SUBGOAL_THEN `[HD (l:int list)] IN K` ASSUME_TAC THENL
   [ASM_MESON_TAC[HD_IN_SIMPLEX_FACES]; ALL_TAC] THEN
  SUBGOAL_THEN `singular_simplex (0,realization_topology K)
                  (s0:(num->real)->num->real)`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`K:(int list)->bool`; `[HD (l:int list)]`]
      VERTEX_SINGULAR_SIMPLEX) THEN
    ASM_REWRITE_TAC[LENGTH; ARITH];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\a. right_coset (FST (vertex_chains K) (&0))
           (group_image (FST (vertex_chains K) (&1),
                         FST (vertex_chains K) (&0))
                        (SND (vertex_chains K) (&1)))
           (frag_cmul a (frag_of (g0:generator)))`;
    `relative_comparison K {} (&0)`; `integer_group`;
    `complex_homology (vertex_chains K) (&0)`;
    `homology_group (&0,realization_topology K)`]
   GROUP_EPIMORPHISM_ISOMORPHISM_COMPOSE_REV) THEN
  MATCH_MP_TAC(TAUT `a ==> (a ==> b /\ c) ==> c`) THEN
  ASM_SIMP_TAC[GROUP_ISOMORPHISM_IMP_EPIMORPHISM;
    ABSOLUTE_COMPARISON] THEN
  MATCH_MP_TAC GROUP_ISOMORPHISM_EQ THEN
  EXISTS_TAC `group_zpow (homology_group (&0,realization_topology K))
                (homologous_rel (0,realization_topology K,
                  {}) (frag_of s0))`
  THEN CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_ISOMORPHISM_INTEGER_ZEROTH_HOMOLOGY_GROUP THEN
    ASM_SIMP_TAC[CONTRACTIBLE_IMP_PATH_CONNECTED_SPACE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_zpow (homology_group (&0,realization_topology K))
      (homologous_rel (0,realization_topology K,{}) (frag_of s0)) =
    \n. homologous_rel (0,realization_topology K,{})
          (frag_cmul n (frag_of s0))`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `n:int` THEN
    SIMP_TAC[GSYM RIGHT_COSET_SINGULAR_RELBOUNDARY] THEN
    SIMP_TAC[homology_group; relative_homology_group; INT_LT_REFL;
             NUM_OF_INT_OF_NUM] THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP_ZPOW; CONJUNCT1 RELCYCLE_GROUP; IN;
                 NORMAL_SUBGROUP_SINGULAR_RELBOUNDARY_RELCYCLE;
                 SINGULAR_RELCYCLE; SINGULAR_CHAIN_OF; chain_boundary;
                 SINGULAR_CHAIN_0] THEN
    AP_TERM_TAC THEN
    REWRITE_TAC[GROUP_ZPOW_SUBGROUP_GENERATED; relcycle_group] THEN
    REWRITE_TAC[FREE_ABELIAN_GROUP_ZPOW; chain_group];
    ALL_TAC] THEN
  REWRITE_TAC[INTEGER_GROUP; IN_UNIV; o_THM] THEN X_GEN_TAC `a:int` THEN
  SUBGOAL_THEN
   `frag_cmul a (frag_of (g0:generator)) IN
    relative_cycles (vertex_chains K) (vertex_subcomplex {}) (&0)`
  ASSUME_TAC THENL
   [MP_TAC(SPEC `K:(int list)->bool` GROUP_COMPLEX_VERTEX_CHAINS) THEN
    ONCE_REWRITE_TAC[GSYM PAIR] THEN
    ASM_REWRITE_TAC[group_complex; PAIR] THEN
    DISCH_THEN(MP_TAC o SPEC `&0:int` o CONJUNCT1 o CONJUNCT2) THEN
    REWRITE_TAC[RELATIVE_CYCLES_PAIR; IN_ELIM_THM;
                VERTEX_SUBCOMPLEX_EMPTY; zero_subcomplex; IN_SING] THEN
    SUBGOAL_THEN `frag_cmul a (frag_of (g0:generator)) IN
                  group_carrier (FST (vertex_chains K) (&0))`
    ASSUME_TAC THENL
     [REWRITE_TAC[vertex_chains; FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN
      MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `{g0:generator}` THEN
      CONJ_TAC THENL
       [MESON_TAC[FRAG_SUPPORT_CMUL; FRAG_SUPPORT_OF; SUBSET_TRANS];
        ALL_TAC] THEN
      REWRITE_TAC[SING_SUBSET; vertex_generators; IN_ELIM_THM] THEN
      EXPAND_TAC "g0" THEN EXISTS_TAC `[HD (l:int list)]` THEN
      ASM_REWRITE_TAC[LENGTH] THEN CONV_TAC NUM_REDUCE_CONV THEN
      INT_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[group_homomorphism] THEN
    STRIP_TAC THEN
    REWRITE_TAC[vertex_chains; FREE_ABELIAN_GROUP] THEN
    REWRITE_TAC[FRAG_EXTEND_CMUL; FRAG_EXTEND_OF; vertex_boundary] THEN
    CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[FRAG_MODULE
     `frag_cmul a (frag_0:generator frag) = frag_0`];
    ALL_TAC] THEN
  MP_TAC(SPECL [`K:(int list)->bool`; `{}:(int list)->bool`; `&0:int`]
    RELATIVE_COMPARISON) THEN
  ASM_REWRITE_TAC[VERTEX_COMPLEX_EMPTY; EMPTY_SUBSET] THEN
  DISCH_THEN(MP_TAC o SPEC `frag_cmul a (frag_of
    (g0:generator))` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[RELATIVE_BOUNDARIES_EMPTY; INT_LE_REFL;
                  INT_ADD_LID; NUM_OF_INT_OF_NUM;
                    REALIZATION_EMPTY] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[comparison_chain; FRAG_EXTEND_CMUL; FRAG_EXTEND_OF] THEN
  MAP_EVERY EXPAND_TAC ["g0"; "s0"] THEN
  REWRITE_TAC[GENERATOR_VERTICES]);;

(* Lemma "Excision of a maximal simplex" *)
let MAXIMAL_SIMPLEX_EXCISION = prove
 (`!K s n.
     vertex_complex K /\ s IN K /\
     (!t. t IN K /\ subsequence s t ==> t = s)
     ==> group_isomorphism
           (relative_homology_group
              (n,realization_topology (simplex_faces s),
               realization (simplex_faces s DELETE s)),
            relative_homology_group
              (n,realization_topology K,realization (K DELETE s)))
           (hom_induced n
              (realization_topology (simplex_faces s),
               realization (simplex_faces s DELETE s))
              (realization_topology K,
                realization (K DELETE s)) (\x. x))`,
  HOLE_TAC);;

(* the zero subcomplex of the chains of a vertex complex is the
   subcomplex of the empty complex *)
let ZERO_SUBCOMPLEX_VERTEX = prove
 (`!K. zero_subcomplex (FST (vertex_chains K)) = vertex_subcomplex {}`,
  REWRITE_TAC[VERTEX_SUBCOMPLEX_EMPTY]);;

(* homology modulo the empty complex is homology *)
let RELATIVE_HOMOLOGY_EMPTY = prove
 (`!K n. vertex_complex K
         ==> relative_complex_homology (vertex_chains K)
               (vertex_subcomplex {}) n =
             complex_homology (vertex_chains K) n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`FST (vertex_chains K)`; `SND (vertex_chains K)`;
                 `n:int`] RELATIVE_HOMOLOGY_ZERO) THEN
  ASM_SIMP_TAC[PAIR; GROUP_COMPLEX_VERTEX_CHAINS;
    ZERO_SUBCOMPLEX_VERTEX]);;

(* the long exact sequence of the chains of a pair of vertex
   complexes *)
let SIMPLICIAL_EXACT_SEQUENCE = prove
 (`!K L n.
     vertex_complex K /\ vertex_complex L /\ L SUBSET K
     ==> group_exactness
           (complex_homology (vertex_chains L) n,
            complex_homology (vertex_chains K) n,
            relative_complex_homology (vertex_chains K)
              (vertex_subcomplex L) n)
           (complex_induced (vertex_chains L) (vertex_chains K)
              (\n x. x) n,
            relative_complex_induced (vertex_chains K)
              (vertex_subcomplex {}) (vertex_chains K)
              (vertex_subcomplex L) (\n x. x) n) /\
         group_exactness
           (complex_homology (vertex_chains K) n,
            relative_complex_homology (vertex_chains K)
              (vertex_subcomplex L) n,
            complex_homology (vertex_chains L) (n - &1))
           (relative_complex_induced (vertex_chains K)
              (vertex_subcomplex {}) (vertex_chains K)
              (vertex_subcomplex L) (\n x. x) n,
            relative_connecting (vertex_chains K)
              (vertex_subcomplex L) n)
         /\
         group_exactness
           (relative_complex_homology (vertex_chains K)
              (vertex_subcomplex L) n,
            complex_homology (vertex_chains L) (n - &1),
            complex_homology (vertex_chains K) (n - &1))
           (relative_connecting (vertex_chains K)
             (vertex_subcomplex L) n,
            complex_induced (vertex_chains L) (vertex_chains K)
              (\n x. x) (n - &1))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`FST (vertex_chains K)`; `SND (vertex_chains K)`;
                 `vertex_subcomplex L`;
                   `n:int`] EXACT_SEQUENCE_OF_PAIR) THEN
  MP_TAC(SPECL [`K:(int list)->bool`; `L:(int list)->bool`]
    GROUP_SUBCOMPLEX_VERTEX) THEN
  ASM_SIMP_TAC[PAIR; GROUP_COMPLEX_VERTEX_CHAINS;
    ZERO_SUBCOMPLEX_VERTEX]);;

(* the long exact sequence of singular homology of the pair of
   polyhedra *)
let SINGULAR_EXACT_SEQUENCE = prove
 (`!K L n.
     L SUBSET K
     ==> group_exactness
           (homology_group (n,realization_topology L),
            homology_group (n,realization_topology K),
            relative_homology_group
              (n,realization_topology K,realization L))
           (hom_induced n (realization_topology L,{})
              (realization_topology K,{}) (\x. x),
            hom_induced n (realization_topology K,{})
              (realization_topology K,realization L) (\x. x)) /\
         group_exactness
           (homology_group (n,realization_topology K),
            relative_homology_group
              (n,realization_topology K,realization L),
            homology_group (n - &1,realization_topology L))
           (hom_induced n (realization_topology K,{})
              (realization_topology K,realization L) (\x. x),
            hom_boundary n (realization_topology K,realization L)) /\
         group_exactness
           (relative_homology_group
              (n,realization_topology K,realization L),
            homology_group (n - &1,realization_topology L),
            homology_group (n - &1,realization_topology K))
           (hom_boundary n (realization_topology K,realization L),
            hom_induced (n - &1) (realization_topology L,{})
              (realization_topology K,{}) (\x. x))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o CONJUNCT2 o
    MATCH_MP REALIZATION_SUBTOPOLOGY) THEN
  REWRITE_TAC[HOMOLOGY_EXACTNESS_AXIOM_1; HOMOLOGY_EXACTNESS_AXIOM_2;
              HOMOLOGY_EXACTNESS_AXIOM_3]);;

(* the comparison commutes with the maps of the two exact sequences *)
let COMPARISON_LADDER = prove
 (`!K L n.
     vertex_complex K /\ vertex_complex L /\ L SUBSET K
     ==> (!x. x IN group_carrier (complex_homology (vertex_chains L) n)
              ==> hom_induced n (realization_topology L,{})
                    (realization_topology K,{}) (\x. x)
                    (relative_comparison L {} n x) =
                  relative_comparison K {} n
                    (complex_induced (vertex_chains L) (vertex_chains K)
                       (\n x. x) n x)) /\
         (!x. x IN group_carrier (complex_homology (vertex_chains K) n)
              ==> hom_induced n (realization_topology K,{})
                    (realization_topology K,realization L) (\x. x)
                    (relative_comparison K {} n x) =
                  relative_comparison K L n
                    (relative_complex_induced (vertex_chains K)
                       (vertex_subcomplex {}) (vertex_chains K)
                       (vertex_subcomplex L) (\n x. x) n x)) /\
         (!x. x IN group_carrier (relative_complex_homology
                                    (vertex_chains K)
                                    (vertex_subcomplex L) n)
              ==> hom_boundary n (realization_topology K,realization L)
                    (relative_comparison K L n x) =
                  relative_comparison L {} (n - &1)
                    (relative_connecting (vertex_chains K)
                       (vertex_subcomplex L) n x))`,
  REPEAT STRIP_TAC THENL
   [MP_TAC(SPECL [`K:(int list)->bool`; `{}:(int list)->bool`;
                  `L:(int list)->bool`; `{}:(int list)->bool`; `n:int`;
                  `x:generator frag->bool`] COMPARISON_INCLUSION) THEN
    ASM_SIMP_TAC[VERTEX_COMPLEX_EMPTY; EMPTY_SUBSET; SUBSET_REFL;
                 RELATIVE_HOMOLOGY_EMPTY; REALIZATION_EMPTY] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`FST (vertex_chains L)`; `SND (vertex_chains L)`;
                   `FST (vertex_chains K)`; `SND (vertex_chains K)`;
                   `\n:int x:generator frag. x`; `n:int`;
                   `x:generator frag->bool`] RELATIVE_INDUCED_ZERO) THEN
    ASM_REWRITE_TAC[PAIR; ZERO_SUBCOMPLEX_VERTEX] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(SPECL [`K:(int list)->bool`; `{}:(int list)->bool`;
                  `L:(int list)->bool`; `{}:(int list)->bool`]
      RELATIVE_CHAIN_MAP_INCLUSION) THEN
    ASM_REWRITE_TAC[VERTEX_COMPLEX_EMPTY; EMPTY_SUBSET;
      SUBSET_REFL] THEN
    ONCE_REWRITE_TAC[GSYM PAIR] THEN SIMP_TAC[relative_chain_map; PAIR];
    MP_TAC(SPECL [`K:(int list)->bool`; `L:(int list)->bool`;
                  `K:(int list)->bool`; `{}:(int list)->bool`; `n:int`;
                  `x:generator frag->bool`] COMPARISON_INCLUSION) THEN
    ASM_SIMP_TAC[VERTEX_COMPLEX_EMPTY; EMPTY_SUBSET; SUBSET_REFL;
                 RELATIVE_HOMOLOGY_EMPTY; REALIZATION_EMPTY];
    MP_TAC(SPECL [`K:(int list)->bool`; `L:(int list)->bool`; `n:int`;
                  `x:generator frag->bool`] COMPARISON_CONNECTING) THEN
    ASM_SIMP_TAC[]]);;

(* the five lemma on the ladder: if the comparison is an isomorphism
   for the two complexes, it is one for the pair *)
let PAIR_COMPARISON_FROM_ABSOLUTE = prove
 (`!K L n.
     vertex_complex K /\ vertex_complex L /\ L SUBSET K /\
     (!n. group_isomorphism
            (complex_homology (vertex_chains L) n,
             homology_group (n,realization_topology L))
            (relative_comparison L {} n)) /\
     (!n. group_isomorphism
            (complex_homology (vertex_chains K) n,
             homology_group (n,realization_topology K))
            (relative_comparison K {} n))
     ==> group_isomorphism
           (relative_complex_homology (vertex_chains K)
              (vertex_subcomplex L) n,
            relative_homology_group
              (n,realization_topology K,realization L))
           (relative_comparison K L n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`K:(int list)->bool`; `L:(int list)->bool`; `n:int`]
    SIMPLICIAL_EXACT_SEQUENCE) THEN
  MP_TAC(SPECL [`K:(int list)->bool`; `L:(int list)->bool`; `n:int`]
    SINGULAR_EXACT_SEQUENCE) THEN
  MP_TAC(SPECL [`K:(int list)->bool`; `L:(int list)->bool`; `n:int`]
    COMPARISON_LADDER) THEN
  MP_TAC(SPECL [`K:(int list)->bool`; `L:(int list)->bool`; `n - &1`]
    COMPARISON_LADDER) THEN
  MP_TAC(SPECL [`K:(int list)->bool`; `L:(int list)->bool`; `n:int`]
    RELATIVE_COMPARISON) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`complex_induced (vertex_chains L) (vertex_chains K) (\n x. x) n`;
    `relative_complex_induced (vertex_chains K) (vertex_subcomplex {})
       (vertex_chains K) (vertex_subcomplex L) (\n x. x) n`;
    `relative_connecting (vertex_chains K) (vertex_subcomplex L) n`;
    `complex_induced (vertex_chains L) (vertex_chains K) (\n x. x)
       (n - &1)`;
    `hom_induced n (realization_topology L,{})
       (realization_topology K,{}) (\x. x)`;
    `hom_induced n (realization_topology K,{})
       (realization_topology K,realization L) (\x. x)`;
    `hom_boundary n (realization_topology K,realization L)`;
    `hom_induced (n - &1) (realization_topology L,{})
       (realization_topology K,{}) (\x. x)`;
    `relative_comparison L {} n`; `relative_comparison K {} n`;
    `relative_comparison K L n`; `relative_comparison L {} (n - &1)`;
    `relative_comparison K {} (n - &1)`;
    `complex_homology (vertex_chains L) n`;
    `complex_homology (vertex_chains K) n`;
    `relative_complex_homology (vertex_chains K)
      (vertex_subcomplex L) n`;
    `complex_homology (vertex_chains L) (n - &1)`;
    `complex_homology (vertex_chains K) (n - &1)`;
    `homology_group (n,realization_topology L)`;
    `homology_group (n,realization_topology K)`;
    `relative_homology_group (n,realization_topology K,realization L)`;
    `homology_group (n - &1,realization_topology L)`;
    `homology_group (n - &1,realization_topology K)`] FIVE_LEMMA) THEN
  ASM_SIMP_TAC[GROUP_ISOMORPHISM_IMP_EPIMORPHISM;
               GROUP_ISOMORPHISM_IMP_MONOMORPHISM]);;

(* the five lemma on the ladder: if the comparison is an isomorphism
   for the subcomplex and the pair, it is one for the complex *)
let ABSOLUTE_COMPARISON_FROM_PAIR = prove
 (`!K L n.
     vertex_complex K /\ vertex_complex L /\ L SUBSET K /\
     (!n. group_isomorphism
            (complex_homology (vertex_chains L) n,
             homology_group (n,realization_topology L))
            (relative_comparison L {} n)) /\
     (!n. group_isomorphism
            (relative_complex_homology (vertex_chains K)
               (vertex_subcomplex L) n,
             relative_homology_group
               (n,realization_topology K,realization L))
            (relative_comparison K L n))
     ==> group_isomorphism
           (complex_homology (vertex_chains K) n,
            homology_group (n,realization_topology K))
           (relative_comparison K {} n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`K:(int list)->bool`; `L:(int list)->bool`; `n:int`]
    SIMPLICIAL_EXACT_SEQUENCE) THEN
  MP_TAC(SPECL [`K:(int list)->bool`; `L:(int list)->bool`; `n + &1`]
    SIMPLICIAL_EXACT_SEQUENCE) THEN
  MP_TAC(SPECL [`K:(int list)->bool`; `L:(int list)->bool`; `n:int`]
    SINGULAR_EXACT_SEQUENCE) THEN
  MP_TAC(SPECL [`K:(int list)->bool`; `L:(int list)->bool`; `n + &1`]
    SINGULAR_EXACT_SEQUENCE) THEN
  MP_TAC(SPECL [`K:(int list)->bool`; `L:(int list)->bool`; `n:int`]
    COMPARISON_LADDER) THEN
  MP_TAC(SPECL [`K:(int list)->bool`; `L:(int list)->bool`; `n + &1`]
    COMPARISON_LADDER) THEN
  MP_TAC(SPEC `K:(int list)->bool` ABSOLUTE_COMPARISON) THEN
  ASM_REWRITE_TAC[INT_ARITH `(n + &1) - &1:int = n`] THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`relative_connecting (vertex_chains K) (vertex_subcomplex
     L) (n + &1)`;
    `complex_induced (vertex_chains L) (vertex_chains K) (\n x. x) n`;
    `relative_complex_induced (vertex_chains K) (vertex_subcomplex {})
       (vertex_chains K) (vertex_subcomplex L) (\n x. x) n`;
    `relative_connecting (vertex_chains K) (vertex_subcomplex L) n`;
    `hom_boundary (n + &1) (realization_topology K,realization L)`;
    `hom_induced n (realization_topology L,{})
       (realization_topology K,{}) (\x. x)`;
    `hom_induced n (realization_topology K,{})
       (realization_topology K,realization L) (\x. x)`;
    `hom_boundary n (realization_topology K,realization L)`;
    `relative_comparison K L (n + &1)`; `relative_comparison L {} n`;
    `relative_comparison K {} n`; `relative_comparison K L n`;
    `relative_comparison L {} (n - &1)`;
    `relative_complex_homology (vertex_chains K) (vertex_subcomplex L)
       (n + &1)`;
    `complex_homology (vertex_chains L) n`;
    `complex_homology (vertex_chains K) n`;
    `relative_complex_homology (vertex_chains K)
      (vertex_subcomplex L) n`;
    `complex_homology (vertex_chains L) (n - &1)`;
    `relative_homology_group
       (n + &1,realization_topology K,realization L)`;
    `homology_group (n,realization_topology L)`;
    `homology_group (n,realization_topology K)`;
    `relative_homology_group (n,realization_topology K,realization L)`;
    `homology_group (n - &1,realization_topology L)`] FIVE_LEMMA) THEN
  ASM_SIMP_TAC[GROUP_ISOMORPHISM_IMP_EPIMORPHISM;
               GROUP_ISOMORPHISM_IMP_MONOMORPHISM]);;

(* the empty complex has trivial homology *)
let TRIVIAL_HOMOLOGY_EMPTY_COMPLEX = prove
 (`!n. trivial_group (complex_homology (vertex_chains {}) n)`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`FST (vertex_chains {})`; `SND (vertex_chains {})`;
                 `n:int`] COMPLEX_HOMOLOGY_COSETS) THEN
  SIMP_TAC[PAIR; GROUP_COMPLEX_VERTEX_CHAINS; VERTEX_COMPLEX_EMPTY] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[TRIVIAL_GROUP_ALT] THEN
  EXISTS_TAC `right_coset (FST (vertex_chains {}) n)
                (group_image (FST (vertex_chains {}) (n + &1),
                              FST (vertex_chains {}) n)
                   (SND (vertex_chains {}) (n + &1))) frag_0` THEN
  REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_SING] THEN
  X_GEN_TAC `z:generator frag` THEN
  REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[vertex_chains; FREE_ABELIAN_GROUP; IN_ELIM_THM;
              vertex_generators; NOT_IN_EMPTY] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; GSYM FRAG_SUPPORT_EQ_EMPTY;
              NOT_IN_EMPTY] THEN
  DISCH_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[GSYM FRAG_SUPPORT_EQ_EMPTY]
  THEN ASM SET_TAC[]);;

(* two strictly increasing lists with the same elements are equal *)
let PAIRWISE_LT_MEM_EQ = prove
 (`!l m:int list.
     PAIRWISE (<) l /\ PAIRWISE (<) m /\ (!x. MEM x l <=> MEM x m)
     ==> l = m`,
  LIST_INDUCT_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[MEM; NOT_CONS_NIL; CONS_11; PAIRWISE; GSYM ALL_MEM] THENL
   [MESON_TAC[]; MESON_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `h:int = h'` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[INT_LT_ANTISYM]; ALL_TAC] THEN
  REWRITE_TAC[] THEN
  FIRST_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[INT_LT_REFL]);;

(* a vertex complex that is not empty has a simplex that is a
   subsequence of no other simplex: one with the most vertices *)
let VERTEX_COMPLEX_MAXIMAL_SIMPLEX = prove
 (`!K. vertex_complex K /\ ~(K = {})
       ==> ?s. s IN K /\ !t. t IN K /\ subsequence s t ==> t = s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(fst(EQ_IMP_RULE(BETA_RULE(ISPEC
   `\k. ?t. t IN K /\ CARD (set_of_list (t:int list)) = k` num_MAX))))
  THEN ANTS_TAC THENL
   [CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`\t:int list. CARD (set_of_list t)`;
                   `K:(int list)->bool`] FINITE_IMAGE) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[vertex_complex]) THEN
    ASM_REWRITE_TAC[num_FINITE; FORALL_IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `s:int list` STRIP_ASSUME_TAC) ASSUME_TAC)) THEN
  EXISTS_TAC `s:int list` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `t:int list` THEN STRIP_TAC THEN
  SUBGOAL_THEN `vertex_list s /\ vertex_list t` MP_TAC THENL
   [ASM_MESON_TAC[vertex_complex]; REWRITE_TAC[vertex_list]] THEN
  STRIP_TAC THEN MATCH_MP_TAC PAIRWISE_LT_MEM_EQ THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `set_of_list (s:int list) = set_of_list t` MP_TAC THENL
   [MATCH_MP_TAC CARD_SUBSET_EQ THEN
    REWRITE_TAC[FINITE_SET_OF_LIST] THEN
    UNDISCH_TAC `subsequence (s:int list) t` THEN
    ASM_SIMP_TAC[SUBSEQUENCE_INCREASING; GSYM ALL_MEM] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `set_of_list (s:int list) SUBSET set_of_list t`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[SUBSET; IN_SET_OF_LIST]; ALL_TAC] THEN
    ASM_REWRITE_TAC[GSYM LE_ANTISYM] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[CARD_SUBSET; FINITE_SET_OF_LIST]; ASM_MESON_TAC[]];
    REWRITE_TAC[EXTENSION; IN_SET_OF_LIST] THEN MESON_TAC[]]);;

(* a simplex is one of its own faces *)
let SIMPLEX_IN_FACES = prove
 (`!l. vertex_list l ==> l IN simplex_faces l`,
  REWRITE_TAC[vertex_list; simplex_faces; IN_ELIM_THM] THEN
  SIMP_TAC[SUBSEQUENCE_INCREASING; GSYM ALL_MEM]);;

(* Theorem "Simplicial and singular homology" *)
let VERTEX_COMPLEX_COMPARISON = prove
 (`!K n. vertex_complex K
         ==> group_isomorphism
               (complex_homology (vertex_chains K) n,
                homology_group (n,realization_topology K))
               (relative_comparison K {} n)`,
  SUBGOAL_THEN
   `!N K. CARD K = N /\ vertex_complex K
          ==> !n. group_isomorphism
                    (complex_homology (vertex_chains K) n,
                     homology_group (n,realization_topology K))
                    (relative_comparison K {} n)`
   (fun th -> MESON_TAC[th]) THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `N:num` THEN DISCH_TAC THEN
  X_GEN_TAC `K:(int list)->bool` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  SUBGOAL_THEN
   `!L. vertex_complex L /\ CARD L < CARD (K:(int list)->bool)
        ==> !n. group_isomorphism
                  (complex_homology (vertex_chains L) n,
                   homology_group (n,realization_topology L))
                  (relative_comparison L {} n)`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `K:(int list)->bool = {}` THENL
   [ASM_REWRITE_TAC[] THEN GEN_TAC THEN
    MATCH_MP_TAC GROUP_ISOMORPHISM_BETWEEN_TRIVIAL THEN
    SIMP_TAC[ABSOLUTE_COMPARISON; VERTEX_COMPLEX_EMPTY;
             TRIVIAL_HOMOLOGY_EMPTY_COMPLEX] THEN
    MATCH_MP_TAC TRIVIAL_HOMOLOGY_GROUP_EMPTY THEN
    REWRITE_TAC[realization_topology; TOPSPACE_SUBTOPOLOGY;
                REALIZATION_EMPTY; INTER_EMPTY];
    ALL_TAC] THEN
  MP_TAC(SPEC `K:(int list)->bool` VERTEX_COMPLEX_MAXIMAL_SIMPLEX) THEN
  ASM_REWRITE_TAC[] THEN
  (* the maximality in a form that the simplifier does not use *)
  DISCH_THEN(X_CHOOSE_THEN `s:int list` (CONJUNCTS_THEN2 ASSUME_TAC
    (ASSUME_TAC o GEN_REWRITE_RULE I [MESON[]
      `(!t:int list. P t ==> t = s) <=> ~(?t. P t /\ ~(t = s))`]))) THEN
  SUBGOAL_THEN `vertex_list s` ASSUME_TAC THENL
   [ASM_MESON_TAC[vertex_complex]; ALL_TAC] THEN
  SUBGOAL_THEN `s IN simplex_faces s` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SIMPLEX_IN_FACES]; ALL_TAC] THEN
  SUBGOAL_THEN `simplex_faces s SUBSET K` ASSUME_TAC THENL
   [REWRITE_TAC[simplex_faces; SUBSET; IN_ELIM_THM] THEN
    ASM_MESON_TAC[vertex_complex];
    ALL_TAC] THEN
  ASM_CASES_TAC `simplex_faces s = K` THENL
   [FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
    ASM_SIMP_TAC[FULL_SIMPLEX_COMPARISON];
    ALL_TAC] THEN
  SUBGOAL_THEN `vertex_complex (simplex_faces s)` ASSUME_TAC THENL
   [ASM_MESON_TAC[VERTEX_COMPLEX_SIMPLEX_FACES]; ALL_TAC] THEN
  ABBREV_TAC `S = simplex_faces s` THEN
  ABBREV_TAC `L = (K:(int list)->bool) DELETE s` THEN
  ABBREV_TAC `U = (S:(int list)->bool) DELETE s` THEN
  SUBGOAL_THEN `vertex_complex L /\ vertex_complex U` STRIP_ASSUME_TAC
  THENL
   [MAP_EVERY EXPAND_TAC ["L"; "U"] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[vertex_complex]) THEN
    REWRITE_TAC[vertex_complex; FINITE_DELETE; IN_DELETE] THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `L SUBSET K /\ U SUBSET S /\ U SUBSET L /\
    L INTER S = U /\ L UNION S = (K:(int list)->bool)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["L"; "U"] THEN ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `CARD (L:(int list)->bool) < CARD (K:(int list)->bool) /\
    CARD (S:(int list)->bool) < CARD K /\
    CARD (U:(int list)->bool) < CARD K`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[vertex_complex]) THEN
    SUBGOAL_THEN `CARD (S:(int list)->bool) < CARD (K:(int list)->bool)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CARD_PSUBSET THEN ASM_REWRITE_TAC[PSUBSET];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [EXPAND_TAC "L" THEN ASM_SIMP_TAC[CARD_DELETE] THEN
      MATCH_MP_TAC(ARITH_RULE `~(n = 0) ==> n - 1 < n`) THEN
      ASM_SIMP_TAC[CARD_EQ_0];
      MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `CARD (S:(int list)->bool)`
      THEN ASM_SIMP_TAC[CARD_SUBSET]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. group_isomorphism
          (relative_complex_homology (vertex_chains S)
             (vertex_subcomplex U) n,
           relative_homology_group
             (n,realization_topology S,realization U))
          (relative_comparison S U n)`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC PAIR_COMPARISON_FROM_ABSOLUTE THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  GEN_TAC THEN MATCH_MP_TAC ABSOLUTE_COMPARISON_FROM_PAIR THEN
  EXISTS_TAC `L:(int list)->bool` THEN ASM_SIMP_TAC[] THEN
  X_GEN_TAC `n:int` THEN
  MP_TAC(SPECL [`K:(int list)->bool`; `L:(int list)->bool`;
                `S:(int list)->bool`; `n:int`] ALGEBRAIC_EXCISION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`K:(int list)->bool`; `s:int list`; `n:int`]
    MAXIMAL_SIMPLEX_EXCISION) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ASM_REWRITE_TAC[] THEN
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`relative_complex_induced (vertex_chains S) (vertex_subcomplex U)
       (vertex_chains K) (vertex_subcomplex L) (\n x. x) n`;
    `relative_comparison K L n`;
    `relative_complex_homology (vertex_chains S)
      (vertex_subcomplex U) n`;
    `relative_complex_homology (vertex_chains K)
      (vertex_subcomplex L) n`;
    `relative_homology_group (n,realization_topology K,realization L)`]
   GROUP_EPIMORPHISM_ISOMORPHISM_COMPOSE_REV) THEN
  MATCH_MP_TAC(TAUT `a ==> (a ==> b /\ c) ==> c`) THEN
  ASM_SIMP_TAC[GROUP_ISOMORPHISM_IMP_EPIMORPHISM;
    RELATIVE_COMPARISON] THEN
  MATCH_MP_TAC GROUP_ISOMORPHISM_EQ THEN
  EXISTS_TAC
   `hom_induced n (realization_topology S,realization U)
      (realization_topology K,realization L) (\x. x) o
    relative_comparison S U n` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_ISOMORPHISM_COMPOSE THEN
    EXISTS_TAC
     `relative_homology_group (n,realization_topology S,
       realization U)` THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[o_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC COMPARISON_INCLUSION THEN ASM_REWRITE_TAC[]]);;

(* Theorem SIMPLICIAL_EQ_SINGULAR *)
let SIMPLICIAL_EQ_SINGULAR = prove
 (`!fs n. valid_facets fs
          ==> simplicial_homology (complex_set fs) n isomorphic_group
              homology_group (n,
                realization_topology (facet_simplices fs))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[SIMPLICIAL_HOMOLOGY_COMPLEX_SET; isomorphic_group] THEN
  EXISTS_TAC `relative_comparison (facet_simplices fs) {} n` THEN
  ASM_SIMP_TAC[VERTEX_COMPLEX_COMPARISON;
    VERTEX_COMPLEX_FACET_SIMPLICES]);;

(* Theorem TERZO_SINGULAR_HOMOLOGY *)
let TERZO_SINGULAR_HOMOLOGY = prove
 (`!fs n. valid_facets fs
          ==> group_of (space_homology (complex_space fs) n)
              isomorphic_group
              homology_group (n,
                realization_topology (facet_simplices fs))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP COMPLEX_SPACE) THEN
  MATCH_MP_TAC(INST_TYPE [`:generator frag->bool`,`:B`]
    ISOMORPHIC_GROUP_TRANS) THEN
  EXISTS_TAC `simplicial_homology (complex_set fs) n` THEN
  ASM_SIMP_TAC[SIMPLICIAL_EQ_SINGULAR] THEN
  MATCH_MP_TAC TERZO_EFFECTIVE_SPACE_HOMOLOGY THEN ASM_REWRITE_TAC[]);;
