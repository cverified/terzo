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

(* two strictly increasing lists of integers with the same elements are
   equal *)
let INCREASING_LIST_MEM_EQ = prove
 (`!l m:int list. PAIRWISE (<) l /\ PAIRWISE (<) m /\
                  (!v. MEM v l <=> MEM v m) ==> l = m`,
  LIST_INDUCT_TAC THENL
   [LIST_INDUCT_TAC THEN REWRITE_TAC[MEM; NOT_CONS_NIL] THEN
     MESON_TAC[];
    ALL_TAC] THEN
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[MEM; NOT_CONS_NIL] THEN MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[PAIRWISE; MEM; CONS_11; GSYM ALL_MEM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `h:int = h'` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[INT_LT_ANTISYM]; ALL_TAC] THEN
  REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[INT_LT_REFL]);;

(* a vertex list is a maximal element of its vertex complex of faces *)
let SIMPLEX_FACES_MAXIMAL = prove
 (`!s. vertex_list s
       ==> vertex_complex (simplex_faces s) /\ s IN simplex_faces s /\
           (!t. t IN simplex_faces s /\ subsequence s t ==> t = s)`,
  REPEAT STRIP_TAC THENL
   [ASM_SIMP_TAC[VERTEX_COMPLEX_SIMPLEX_FACES];
    REWRITE_TAC[simplex_faces; IN_ELIM_THM] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[vertex_list]) THEN
    ASM_SIMP_TAC[SUBSEQUENCE_INCREASING; GSYM ALL_MEM];
    RULE_ASSUM_TAC(REWRITE_RULE[simplex_faces; IN_ELIM_THM;
                                vertex_list]) THEN
    SUBGOAL_THEN `PAIRWISE (<) (t:int list) /\ ALL (\v. MEM v s) t`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[SUBSEQUENCE_INCREASING]; ALL_TAC] THEN
    SUBGOAL_THEN `ALL (\v. MEM v t) (s:int list)` MP_TAC THENL
     [ASM_MESON_TAC[SUBSEQUENCE_INCREASING]; ALL_TAC] THEN
    UNDISCH_TAC `ALL (\v. MEM v s) (t:int list)` THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC INCREASING_LIST_MEM_EQ THEN ASM_MESON_TAC[]]);;

(* the polyhedron of K is covered by that of K without s and the closed
   simplex of s *)
let REALIZATION_DELETE_UNION = prove
 (`!K s. realization K SUBSET
         realization (K DELETE s) UNION closed_simplex s`,
  REWRITE_TAC[realization; SUBSET; IN_UNION; IN_UNIONS; IN_ELIM_THM;
              IN_DELETE] THEN
  MESON_TAC[]);;

(* a point of the polyhedron of K without the maximal simplex s has a
   zero coordinate at a vertex of s *)
let MAXIMAL_SIMPLEX_ZERO_COORDINATE = prove
 (`!K s x. vertex_complex K /\ s IN K /\
           (!t. t IN K /\ subsequence s t ==> t = s) /\
           x IN realization (K DELETE s)
           ==> ?i. MEM (&i) s /\ x i = &0`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[realization; IN_UNIONS; IN_ELIM_THM; IN_DELETE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  DISCH_THEN(X_CHOOSE_THEN `u:(num->real)->bool` (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `l:int list` STRIP_ASSUME_TAC) MP_TAC)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_CASES_TAC `?i. MEM (&i) s /\ (x:num->real) i = &0` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `subsequence s (l:int list)` ASSUME_TAC THENL
   [ALL_TAC; ASM_MESON_TAC[]] THEN
  SUBGOAL_THEN `vertex_list s /\ vertex_list l` MP_TAC THENL
   [ASM_MESON_TAC[vertex_complex]; ALL_TAC] THEN
  REWRITE_TAC[vertex_list; GSYM ALL_MEM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`s:int list`;
    `l:int list`] SUBSEQUENCE_INCREASING) THEN
  ASM_REWRITE_TAC[GSYM ALL_MEM] THEN DISCH_THEN SUBST1_TAC THEN
  X_GEN_TAC `v:int` THEN DISCH_TAC THEN
  SUBGOAL_THEN `v = &(num_of_int v)` SUBST1_TAC THENL
   [ASM_MESON_TAC[INT_OF_NUM_OF_INT]; ALL_TAC] THEN
  UNDISCH_TAC `(x:num->real) IN closed_simplex l` THEN
  REWRITE_TAC[closed_simplex; IN_ELIM_THM] THEN
  ASM_MESON_TAC[INT_OF_NUM_OF_INT]);;

(* a point of the closed simplex of s with a zero coordinate at a
   vertex of s is in the polyhedron of K without s *)
let CLOSED_SIMPLEX_ZERO_IN_DELETE = prove
 (`!K s y j. vertex_complex K /\ s IN K /\ y IN closed_simplex s /\
             MEM (&j) s /\ y j = &0
             ==> y IN realization (K DELETE s)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `vertex_list s` MP_TAC THENL
   [ASM_MESON_TAC[vertex_complex]; ALL_TAC] THEN
  REWRITE_TAC[vertex_list] THEN STRIP_TAC THEN
  ABBREV_TAC `t = FILTER (\v. ~(v = &j)) (s:int list)` THEN
  SUBGOAL_THEN `!v. MEM v t <=> MEM v s /\ ~(v = &j)` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN REWRITE_TAC[MEM_FILTER] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(y:num->real) IN closed_simplex t` ASSUME_TAC THENL
   [UNDISCH_TAC `(y:num->real) IN closed_simplex s` THEN
    REWRITE_TAC[closed_simplex; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[DE_MORGAN_THM; INT_OF_NUM_EQ] THEN ASM_MESON_TAC[];
      UNDISCH_TAC `sum {i | MEM (&i) s} (y:num->real) = &1` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC SUM_SUPERSET THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM; INT_OF_NUM_EQ] THEN
      ASM_MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(t:int list = [])` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `(y:num->real) IN closed_simplex t` THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[closed_simplex; IN_ELIM_THM; MEM; EMPTY_GSPEC;
                SUM_CLAUSES] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[realization; IN_UNIONS; IN_ELIM_THM; IN_DELETE] THEN
  EXISTS_TAC `closed_simplex t` THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `t:int list` THEN REWRITE_TAC[] THEN CONJ_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[vertex_complex]) THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o last o CONJUNCTS) THEN
    EXISTS_TAC `s:int list` THEN
    MP_TAC(ISPECL [`t:int list`;
      `s:int list`] SUBSEQUENCE_INCREASING) THEN
    ASM_REWRITE_TAC[GSYM ALL_MEM] THEN DISCH_THEN SUBST1_TAC THEN
      CONJ_TAC THENL
     [EXPAND_TAC "t" THEN ASM_SIMP_TAC[PAIRWISE_FILTER_LIST];
      ASM_MESON_TAC[]];
    DISCH_TAC THEN UNDISCH_TAC `!v. MEM v t <=> MEM v s
      /\ ~(v = &j)` THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `&j:int`) THEN
    ASM_REWRITE_TAC[]]);;

(* the barycentre of a vertex list is in its closed simplex, with
   positive coordinates at its vertices *)
let BARYCENTRE_CLOSED_SIMPLEX = prove
 (`!s. vertex_list s
       ==> &0 < (&(CARD {i | MEM (&i) s}):real) /\
           (\i. if MEM (&i) s then inv(&(CARD {i | MEM (&i) s}))
                else &0) IN closed_simplex s`,
  GEN_TAC THEN REWRITE_TAC[vertex_list] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < (&(CARD {i | MEM (&i) s}):real)` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ] THEN
    SIMP_TAC[CARD_EQ_0; FINITE_VERTEX_INDICES] THEN
    UNDISCH_TAC `ALL (\v. &0 <= v) (s:int list)` THEN
    UNDISCH_TAC `~(s:int list = [])` THEN
    STRUCT_CASES_TAC(ISPEC `s:int list` list_CASES) THEN
    REWRITE_TAC[NOT_CONS_NIL; ALL] THEN STRIP_TAC THEN
    REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; IN_ELIM_THM; NOT_FORALL_THM;
                MEM] THEN
    EXISTS_TAC `num_of_int h` THEN ASM_SIMP_TAC[INT_OF_NUM_OF_INT];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[closed_simplex; IN_ELIM_THM] THEN
    REPEAT CONJ_TAC THENL
   [GEN_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[REAL_LE_INV; REAL_LT_IMP_LE; REAL_LE_REFL];
    SIMP_TAC[];
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `sum {i | MEM (&i) s}
                  (\i. inv(&(CARD {i | MEM (&i) s})))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_EQ THEN SIMP_TAC[IN_ELIM_THM];
      SIMP_TAC[SUM_CONST; FINITE_VERTEX_INDICES] THEN
      MATCH_MP_TAC REAL_MUL_RINV THEN ASM_SIMP_TAC[REAL_LT_IMP_NZ]]]);;

(* the smallest coordinate at the vertices of a vertex list is a
   continuous function *)
let VERTEX_LIST_MIN_COORDINATE = prove
 (`!s. vertex_list s
       ==> ?mu. continuous_map
                  (product_topology (:num) (\i. euclideanreal),
                   euclideanreal) mu /\
                (!x i. MEM (&i) s ==> mu x <= x i) /\
                (!x. ?j. MEM (&j) s /\ mu x = x j)`,
  GEN_TAC THEN REWRITE_TAC[vertex_list; GSYM ALL_MEM] THEN
  STRUCT_CASES_TAC(ISPEC `s:int list` list_CASES) THEN
  REWRITE_TAC[NOT_CONS_NIL] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!t. continuous_map (product_topology (:num) (\i. euclideanreal),
                        euclideanreal)
          (\x:num->real. ITLIST (\v m. min (x(num_of_int v)) m) t
                      (x(num_of_int h))) /\
        (!(x:num->real) v. MEM v (CONS h t)
               ==> ITLIST (\v m. min (x(num_of_int v)) m) t
                          (x(num_of_int h)) <= x(num_of_int v)) /\
        (!x:num->real. ?v. MEM v (CONS h t) /\
                 ITLIST (\v m. min (x(num_of_int v)) m) t
                        (x(num_of_int h)) = x(num_of_int v))`
  (MP_TAC o SPEC `t:int list`) THENL
   [LIST_INDUCT_TAC THEN REWRITE_TAC[ITLIST; MEM] THENL
     [SIMP_TAC[CONTINUOUS_MAP_PRODUCT_PROJECTION; IN_UNIV] THEN
      REWRITE_TAC[REAL_LE_REFL] THEN MESON_TAC[];
      ALL_TAC] THEN
    POP_ASSUM STRIP_ASSUME_TAC THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_REAL_MIN THEN ASM_REWRITE_TAC[] THEN
      SIMP_TAC[CONTINUOUS_MAP_PRODUCT_PROJECTION; IN_UNIV];
      REPEAT GEN_TAC THEN REWRITE_TAC[REAL_MIN_LE] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[MEM]) THEN
      ASM_MESON_TAC[REAL_LE_REFL];
      X_GEN_TAC `x:num->real` THEN
      DISJ_CASES_TAC(REAL_ARITH
       `!a b:real. min a b = a \/ min a b = b`
        |> SPECL [`(x:num->real)(num_of_int h')`;
                  `ITLIST (\v m. min ((x:num->real)(num_of_int v)) m) t'
                          (x(num_of_int h))`]) THEN
      ASM_REWRITE_TAC[] THENL
       [MESON_TAC[];
        FIRST_X_ASSUM(X_CHOOSE_TAC `w:int` o SPEC `x:num->real`) THEN
        EXISTS_TAC `w:int` THEN RULE_ASSUM_TAC(REWRITE_RULE[MEM]) THEN
        ASM_MESON_TAC[]]];
    ALL_TAC] THEN
  STRIP_TAC THEN
  EXISTS_TAC `\x:num->real. ITLIST (\v m. min (x(num_of_int v)) m) t
                                   (x(num_of_int h))` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPECL
     [`x:num->real`; `&i:int`]) THEN
    ASM_REWRITE_TAC[NUM_OF_INT_OF_NUM];
    X_GEN_TAC `x:num->real` THEN
    FIRST_X_ASSUM(X_CHOOSE_TAC `v:int` o SPEC `x:num->real`) THEN
    EXISTS_TAC `num_of_int v` THEN ASM_MESON_TAC[INT_OF_NUM_OF_INT]]);;

(* the coordinate equation behind the radial projection: if a point of
   the segment from r(x) to x has the coordinate 1/N of the barycentre,
   so has x *)
let RADIAL_COORDINATE_EQ = prove
 (`!d n m t x:real.
     &0 < d /\ d = &1 - n * m /\ &0 < n /\ &0 < &1 - t * n * m /\
     (&1 - t) * ((x - m) / d) + t * x = inv n
     ==> x = inv n`,
  REPEAT GEN_TAC THEN CONV_TAC REAL_FIELD);;

(* the radial projection from the barycentre b of a maximal simplex s:
   the polyhedron of K without s does not contain b, and its inclusion
   in the polyhedron of K without b is a homotopy equivalence, so it
   induces isomorphisms of the homology groups *)
let MAXIMAL_SIMPLEX_HOMOTOPY_EQUIVALENCE = prove
 (`!K s. vertex_complex K /\ s IN K /\
         (!t. t IN K /\ subsequence s t ==> t = s)
         ==> realization (K DELETE s) SUBSET
             realization K DELETE
               (\i. if MEM (&i) s then inv(&(CARD {i | MEM (&i) s}))
                    else &0) /\
             !p. group_isomorphism
                   (homology_group
                      (p,subtopology (realization_topology K)
                           (realization (K DELETE s))),
                    homology_group
                      (p,subtopology (realization_topology K)
                           (realization K DELETE
                              (\i. if MEM (&i) s
                                   then inv(&(CARD {i | MEM (&i) s}))
                                   else &0))))
                   (hom_induced p
                      (subtopology (realization_topology K)
                         (realization (K DELETE s)),{})
                      (subtopology (realization_topology K)
                         (realization K DELETE
                            (\i. if MEM (&i) s
                                 then inv(&(CARD {i | MEM (&i) s}))
                                 else &0)),{})
                      (\x. x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `vertex_list s` ASSUME_TAC THENL
   [ASM_MESON_TAC[vertex_complex]; ALL_TAC] THEN
  MP_TAC(SPEC `s:int list` BARYCENTRE_CLOSED_SIMPLEX) THEN
  MP_TAC(SPEC `s:int list` VERTEX_LIST_MIN_COORDINATE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `mu:(num->real)->real` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `N = CARD {i | MEM (&i) s}` THEN
  ABBREV_TAC `b = \i. if MEM (&i) s then inv(&N) else &0` THEN
  STRIP_TAC THEN
  ABBREV_TAC `L = realization (K DELETE s)` THEN
  ABBREV_TAC `R = realization K` THEN
  (* the facts about the polyhedra *)
  SUBGOAL_THEN `!x:num->real. x IN R ==> !i. &0 <= x i` ASSUME_TAC THENL
   [EXPAND_TAC "R" THEN REWRITE_TAC[realization; IN_UNIONS;
     IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN UNDISCH_TAC `(x:num->real) IN t` THEN
    ASM_REWRITE_TAC[closed_simplex; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `L SUBSET R /\ closed_simplex s SUBSET R /\
                R SUBSET L UNION closed_simplex s`
                  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["L"; "R"] THEN
    REWRITE_TAC[REALIZATION_DELETE_UNION] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REALIZATION_MONO THEN SET_TAC[];
      REWRITE_TAC[realization] THEN
      MATCH_MP_TAC(SET_RULE `(x:(num->real)->bool) IN s
        ==> x SUBSET UNIONS s`) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:num->real. x IN L ==> ?j. MEM (&j) s /\ x j = &0`
  ASSUME_TAC THENL
   [EXPAND_TAC "L" THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC MAXIMAL_SIMPLEX_ZERO_COORDINATE THEN
    EXISTS_TAC `K:int list->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:num->real. x IN R ==> &0 <= (mu:(num->real)->real) x`
    ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPEC `x:num->real`
      (ASSUME `!x:num->real. ?j. MEM (&j) s
        /\ (mu:(num->real)->real) x = x j`)) THEN
    STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:num->real. x IN L ==> (mu:(num->real)->real) x = &0`
    ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `a <= &0 /\ &0 <= a ==> a = &0:real`) THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `x:num->real` o check
        (fun th -> is_exists(snd(dest_imp(snd(dest_forall(concl
          th)))))))
      THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < inv(&N:real)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_INV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~((b:num->real) IN L)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `!x:num->real. x IN L ==> ?j. MEM (&j) s
      /\ x j = &0` THEN
    DISCH_THEN(MP_TAC o SPEC `b:num->real`) THEN
    ASM_REWRITE_TAC[NOT_EXISTS_THM] THEN X_GEN_TAC `j:num` THEN
    EXPAND_TAC "b" THEN REWRITE_TAC[] THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[REAL_LT_IMP_NZ];
    ALL_TAC] THEN
  (* the denominator of the radial projection is positive *)
  SUBGOAL_THEN `!x:num->real. x IN closed_simplex s /\ ~(x = b)
                              ==>
                                &0 < &1 - &N * (mu:(num->real)->real) x`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `sum {i | MEM (&i) s} (\i. (x:num->real)
      i - (mu:(num->real)->real) x) =
                  &1 - &N * (mu:(num->real)->real) x` ASSUME_TAC THENL
     [UNDISCH_TAC `(x:num->real) IN closed_simplex s` THEN
      REWRITE_TAC[closed_simplex; IN_ELIM_THM] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[SUM_SUB; FINITE_VERTEX_INDICES; SUM_CONST; ETA_AX];
      ALL_TAC] THEN
    SUBGOAL_THEN `!i. i IN {i | MEM (&i) s}
      ==> &0 <= (x:num->real) i - (mu:(num->real)->real) x`
    ASSUME_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM; REAL_SUB_LE] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(&1 - &N * (mu:(num->real)->real) x = &0)`
      ASSUME_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(ISPECL [`\i. (x:num->real) i - (mu:(num->real)->real) x`;
        `{i | MEM (&i) s}`]
        SUM_POS_EQ_0) THEN
      ASM_SIMP_TAC[FINITE_VERTEX_INDICES] THEN DISCH_TAC THEN
      UNDISCH_TAC `~(x:num->real = b)` THEN REWRITE_TAC[] THEN
      EXPAND_TAC "b" THEN REWRITE_TAC[FUN_EQ_THM] THEN
      X_GEN_TAC `i:num` THEN COND_CASES_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN
        ASM_REWRITE_TAC[IN_ELIM_THM] THEN
        UNDISCH_TAC `&1 - &N * (mu:(num->real)->real) x = &0` THEN
        UNDISCH_TAC `&0 < (&N:real)` THEN CONV_TAC REAL_FIELD;
        UNDISCH_TAC `(x:num->real) IN closed_simplex s` THEN
        ASM_SIMP_TAC[closed_simplex; IN_ELIM_THM]];
      ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= a /\ ~(a = &0) ==> &0 < a:real`) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `sum {i | MEM (&i) s} (\i. (x:num->real)
      i - (mu:(num->real)->real) x) =
                 &1 - &N * (mu:(num->real)->real) x` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC SUM_POS_LE THEN ASM_SIMP_TAC[FINITE_VERTEX_INDICES];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:num->real. x IN R DELETE b
    ==> &0 < &1 - &N * (mu:(num->real)->real) x`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_DELETE] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(x:num->real) IN L \/ x IN closed_simplex s`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `R SUBSET L UNION closed_simplex s` THEN
      UNDISCH_TAC `(x:num->real) IN R` THEN SET_TAC[];
      ASM_SIMP_TAC[] THEN REAL_ARITH_TAC;
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  (* the radial projection r *)
  ABBREV_TAC `r = \(x:num->real) i. if MEM (&i) s
                                    then (x i - (mu:(num->real)->real)
                                      x) / (&1 - &N *
                                      (mu:(num->real)->real) x)
                                    else x i` THEN
  SUBGOAL_THEN `!x:num->real. x IN L ==> r x = x` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "r" THEN
     REWRITE_TAC[FUN_EQ_THM] THEN
    ASM_SIMP_TAC[] THEN
    REWRITE_TAC[REAL_MUL_RZERO; REAL_SUB_RZERO; REAL_DIV_1; COND_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:num->real. x IN closed_simplex s /\ ~(x = b)
                              ==> r x IN closed_simplex s /\ r x IN L`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 < &1 - &N * (mu:(num->real)->real) x`
      ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(r:(num->real)->num->real) x IN closed_simplex s`
    ASSUME_TAC THENL
     [UNDISCH_TAC `(x:num->real) IN closed_simplex s` THEN
      EXPAND_TAC "r" THEN REWRITE_TAC[closed_simplex; IN_ELIM_THM] THEN
      STRIP_TAC THEN REPEAT CONJ_TAC THENL
       [GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC THENL
         [REWRITE_TAC[REAL_SUB_LE] THEN ASM_SIMP_TAC[];
          ASM_SIMP_TAC[REAL_LT_IMP_LE]];
        ASM_SIMP_TAC[];
        MATCH_MP_TAC EQ_TRANS THEN
        EXISTS_TAC `sum {i | MEM (&i) s}
                      (\i. ((x:num->real)
                        i - (mu:(num->real)->real) x) /
                           (&1 - &N * (mu:(num->real)->real) x))` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC SUM_EQ THEN SIMP_TAC[IN_ELIM_THM];
          REWRITE_TAC[real_div] THEN
          ASM_SIMP_TAC[SUM_RMUL; SUM_SUB; FINITE_VERTEX_INDICES;
                       SUM_CONST; ETA_AX] THEN
          MATCH_MP_TAC REAL_MUL_RINV THEN
            ASM_SIMP_TAC[REAL_LT_IMP_NZ]]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `x:num->real`
      (ASSUME `!x:num->real. ?j. MEM (&j) s
        /\ (mu:(num->real)->real) x = x j`)) THEN
    DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
    EXPAND_TAC "L" THEN MATCH_MP_TAC CLOSED_SIMPLEX_ZERO_IN_DELETE THEN
    EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "r" THEN
    ASM_REWRITE_TAC[REAL_SUB_REFL; real_div; REAL_MUL_LZERO];
    ALL_TAC] THEN
  (* the straight-line homotopy from r to the identity stays in R - b *)
  SUBGOAL_THEN
   `!x:num->real t. x IN R DELETE b /\ &0 <= t /\ t <= &1
                    ==> (\i. (&1 - t) * r x i + t * x i) IN R DELETE b`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_DELETE] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(x:num->real) IN L \/ x IN closed_simplex s`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `R SUBSET L UNION closed_simplex s` THEN
      UNDISCH_TAC `(x:num->real) IN R` THEN SET_TAC[];
      ASM_SIMP_TAC[] THEN
      REWRITE_TAC[REAL_ARITH `(&1 - t) * a + t * a = a:real`;
        ETA_AX] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < &1 - &N * (mu:(num->real)->real) x`
      ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(r:(num->real)->num->real) x IN closed_simplex s`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `closed_simplex s SUBSET R` THEN
       REWRITE_TAC[SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC CLOSED_SIMPLEX_CONVEX THEN ASM_REWRITE_TAC[ETA_AX];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < &1 - t * &N * (mu:(num->real)->real) x`
      ASSUME_TAC THENL
     [SUBGOAL_THEN `&0 <= (mu:(num->real)->real) x` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `t * &N * (mu:(num->real)->real)
        x <= &N * (mu:(num->real)->real) x` MP_TAC THENL
       [MATCH_MP_TAC(REAL_ARITH `&0 <= (&1 - t) * a
         ==> t * a <= a:real`) THEN
        MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
         [UNDISCH_TAC `t <= &1:real` THEN REAL_ARITH_TAC;
          MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]];
        UNDISCH_TAC `&0 < &1 - &N * (mu:(num->real)->real) x` THEN
          REAL_ARITH_TAC];
      ALL_TAC] THEN
    DISCH_TAC THEN UNDISCH_TAC `~(x:num->real = b)` THEN
      REWRITE_TAC[] THEN
    EXPAND_TAC "b" THEN REWRITE_TAC[FUN_EQ_THM] THEN
      X_GEN_TAC `i:num` THEN
    FIRST_X_ASSUM(MP_TAC o C AP_THM `i:num`) THEN
    EXPAND_TAC "b" THEN EXPAND_TAC "r" THEN REWRITE_TAC[] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THENL
     [DISCH_THEN(fun th -> REWRITE_TAC[th] THEN ASSUME_TAC th) THEN
      MATCH_MP_TAC RADIAL_COORDINATE_EQ THEN
      MAP_EVERY EXISTS_TAC
       [`&1 - &N * (mu:(num->real)->real) x`; `(mu:(num->real)->real)
         x`; `t:real`] THEN
      ASM_REWRITE_TAC[];
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `(L:(num->real)->bool) SUBSET R` THEN
     UNDISCH_TAC `~((b:num->real) IN L)` THEN
    SET_TAC[];
    ALL_TAC] THEN
  (* the homotopy equivalence *)
  SUBGOAL_THEN
   `subtopology (realization_topology K) L =
    subtopology (product_topology (:num) (\i. euclideanreal)) L /\
    subtopology (realization_topology K) (R DELETE b) =
    subtopology (product_topology (:num) (\i. euclideanreal))
      (R DELETE b)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [ASM_REWRITE_TAC[realization_topology; SUBTOPOLOGY_SUBTOPOLOGY] THEN
    CONJ_TAC THEN AP_TERM_TAC THEN
      UNDISCH_TAC `(L:(num->real)->bool) SUBSET R` THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. continuous_map
          (subtopology (product_topology (:num) (\i. euclideanreal))
                       (R DELETE b),euclideanreal)
          (\x. (r:(num->real)->num->real) x i)`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN EXPAND_TAC "r" THEN REWRITE_TAC[] THEN
    ASM_CASES_TAC `MEM (&i:int) s` THEN ASM_REWRITE_TAC[] THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_REAL_DIV THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_MAP_REAL_SUB THEN CONJ_TAC THEN
        MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
        ASM_SIMP_TAC[CONTINUOUS_MAP_PRODUCT_PROJECTION;
          IN_UNIV; ETA_AX];
        MATCH_MP_TAC CONTINUOUS_MAP_REAL_SUB THEN
        REWRITE_TAC[CONTINUOUS_MAP_REAL_CONST] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_REAL_LMUL THEN
        MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
        ASM_REWRITE_TAC[ETA_AX];
        REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; IN_INTER] THEN
        ASM_SIMP_TAC[REAL_LT_IMP_NZ]];
      MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
      SIMP_TAC[CONTINUOUS_MAP_PRODUCT_PROJECTION; IN_UNIV]];
    ALL_TAC] THEN
  GEN_TAC THEN
  MATCH_MP_TAC HOMOTOPY_EQUIVALENCE_HOMOLOGY_GROUP_ISOMORPHISM THEN
  EXISTS_TAC `r:(num->real)->num->real` THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN
    SIMP_TAC[CONTINUOUS_MAP_FROM_SUBTOPOLOGY; CONTINUOUS_MAP_ID] THEN
    REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; IMAGE_ID] THEN
    UNDISCH_TAC `(L:(num->real)->bool) SUBSET R` THEN
      UNDISCH_TAC `~((b:num->real) IN L)` THEN
    SET_TAC[];
    ASM_REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY;
                    CONTINUOUS_MAP_COMPONENTWISE_UNIV] THEN
    REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; SUBSET; FORALL_IN_IMAGE; IN_INTER;
                IN_DELETE] THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(x:num->real) IN L \/ x IN closed_simplex s`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `R SUBSET L UNION closed_simplex s` THEN
      UNDISCH_TAC `(x:num->real) IN R` THEN SET_TAC[];
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[]];
    MATCH_MP_TAC HOMOTOPIC_WITH_EQUAL THEN
    REWRITE_TAC[o_THM; I_THM; TOPSPACE_SUBTOPOLOGY; IN_INTER] THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
      EXISTS_TAC `\x:num->real. x` THEN
    REWRITE_TAC[CONTINUOUS_MAP_ID; o_THM; TOPSPACE_SUBTOPOLOGY;
                IN_INTER] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[homotopic_with] THEN
  EXISTS_TAC `\z:real#(num->real). \i. (&1 - FST z) * r (SND z) i +
                                       FST z * SND z i` THEN
  REWRITE_TAC[o_THM; I_THM; FUN_EQ_THM] THEN
  REPEAT CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC; REAL_ARITH_TAC] THEN
  ABBREV_TAC
   `X = prod_topology (subtopology euclideanreal (real_interval[&0,&1]))
          (subtopology (product_topology (:num) (\i. euclideanreal))
                       (R DELETE (b:num->real)))` THEN
  REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN CONJ_TAC THENL
   [REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE_UNIV] THEN
    X_GEN_TAC `i:num` THEN
    SUBGOAL_THEN
     `continuous_map (X,euclideanreal) (\z:real#(num->real). FST z) /\
      continuous_map (X,euclideanreal) (\z:real#(num->real). SND z i) /\
      continuous_map (X,euclideanreal)
        (\z:real#(num->real). r (SND z) i)`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "X" THEN REPEAT CONJ_TAC THENL
       [REWRITE_TAC[ETA_AX] THEN
        MP_TAC(ISPECL
         [`subtopology euclideanreal (real_interval[&0,&1])`;
          `subtopology (product_topology (:num) (\i. euclideanreal))
                       (R DELETE (b:num->real))`]
                         CONTINUOUS_MAP_FST) THEN
        SIMP_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY];
        SUBGOAL_THEN `(\z:real#(num->real). SND z i) =
                      (\x. x i) o SND` SUBST1_TAC THENL
         [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
        EXISTS_TAC `subtopology (product_topology (:num)
                      (\i. euclideanreal)) (R DELETE
                        (b:num->real))` THEN
        REWRITE_TAC[CONTINUOUS_MAP_SND] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
        SIMP_TAC[CONTINUOUS_MAP_PRODUCT_PROJECTION; IN_UNIV];
        SUBGOAL_THEN `(\z:real#(num->real). r (SND z) i) =
                      (\x. (r:(num->real)->num->real) x i) o SND`
        SUBST1_TAC THENL
         [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
        EXISTS_TAC `subtopology (product_topology (:num)
                      (\i. euclideanreal)) (R DELETE
                        (b:num->real))` THEN
        ASM_REWRITE_TAC[CONTINUOUS_MAP_SND]];
      ALL_TAC] THEN
    REPEAT((MATCH_MP_TAC CONTINUOUS_MAP_REAL_ADD ORELSE
            MATCH_MP_TAC CONTINUOUS_MAP_REAL_MUL ORELSE
            MATCH_MP_TAC CONTINUOUS_MAP_REAL_SUB) THEN CONJ_TAC) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ETA_AX]) THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_REAL_CONST];
    EXPAND_TAC "X" THEN
    REWRITE_TAC[TOPSPACE_PROD_TOPOLOGY; TOPSPACE_SUBTOPOLOGY; SUBSET;
                FORALL_IN_IMAGE; FORALL_PAIR_THM; IN_CROSS; IN_INTER;
                IN_REAL_INTERVAL] THEN
    ASM_SIMP_TAC[]]);;

(* the five lemma on the exact sequences of the pairs (top,t) and
   (top,s): when the inclusion of t in s induces isomorphisms of the
   homology groups, so does (top,t) -> (top,s) of the relative ones *)
let RELATIVE_HOMOLOGY_FIVE_LEMMA = prove
 (`!top s t:A->bool.
     t SUBSET s /\
     (!p. group_isomorphism
            (homology_group (p,subtopology top t),
             homology_group (p,subtopology top s))
            (hom_induced p (subtopology top t,{}) (subtopology top s,{})
               (\x. x)))
     ==> !p. group_isomorphism
               (relative_homology_group (p,top,t),
                relative_homology_group (p,top,s))
               (hom_induced p (top,t) (top,s) (\x. x))`,
  REPEAT STRIP_TAC THEN MP_TAC(ISPECL
   [`hom_induced p (subtopology top t,{}) (top,{}) (\x:A. x)`;
    `hom_induced p (top,{}) (top,t) (\x:A. x)`;
    `hom_boundary p (top,t:A->bool)`;
    `hom_induced (p - &1) (subtopology top t,{}) (top,{}) (\x:A. x)`;
    `hom_induced p (subtopology top s,{}) (top,{}) (\x:A. x)`;
    `hom_induced p (top,{}) (top,s) (\x:A. x)`;
    `hom_boundary p (top,s:A->bool)`;
    `hom_induced (p - &1) (subtopology top s,{}) (top,{}) (\x:A. x)`;
    `hom_induced p (subtopology top t,{}) (subtopology top s,{})
       (\x:A. x)`;
    `\x:((num->real)->A)frag->bool. x`;
    `hom_induced p (top,t) (top,s) (\x:A. x)`;
    `hom_induced (p - &1) (subtopology top t,{}) (subtopology top s,{})
       (\x:A. x)`;
    `\x:((num->real)->A)frag->bool. x`;
    `homology_group (p,subtopology top (t:A->bool))`;
    `homology_group (p,top:A topology)`;
    `relative_homology_group (p,top:A topology,t)`;
    `homology_group (p - &1,subtopology top (t:A->bool))`;
    `homology_group (p - &1,top:A topology)`;
    `homology_group (p,subtopology top (s:A->bool))`;
    `homology_group (p,top:A topology)`;
    `relative_homology_group (p,top:A topology,s)`;
    `homology_group (p - &1,subtopology top (s:A->bool))`;
    `homology_group (p - &1,top:A topology)`]
   FIVE_LEMMA) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[GROUP_ISOMORPHISM_IMP_EPIMORPHISM; GROUP_ISOMORPHISM_ID;
               GROUP_MONOMORPHISM_ID; HOMOLOGY_EXACTNESS_AXIOM_1;
               HOMOLOGY_EXACTNESS_AXIOM_2;
                 HOMOLOGY_EXACTNESS_AXIOM_3] THEN
  SUBGOAL_THEN
   `continuous_map (subtopology top t,subtopology top s) (\x:A. x) /\
    continuous_map (subtopology top s,top) (\x:A. x) /\
    continuous_map (subtopology top t,top) (\x:A. x) /\
    continuous_map (top,top) (\x:A. x)`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[CONTINUOUS_MAP_ID; CONTINUOUS_MAP_FROM_SUBTOPOLOGY] THEN
    REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN
    SIMP_TAC[CONTINUOUS_MAP_ID; CONTINUOUS_MAP_FROM_SUBTOPOLOGY] THEN
    REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; IMAGE_ID] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  let COMPOSE_ID_TAC q (t1,s1) (t2,s2) (t3,s3) =
    MP_TAC(ISPECL [q; t1; s1; t2; s2; t3; s3; `\x:A. x`; `\x:A. x`]
      HOM_INDUCED_COMPOSE) THEN
    ASM_REWRITE_TAC[IMAGE_ID; IMAGE_CLAUSES; EMPTY_SUBSET;
      SUBSET_REFL] THEN
    REWRITE_TAC[o_DEF; FUN_EQ_THM] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) in
  REWRITE_TAC[GROUP_HOMOMORPHISM_HOM_INDUCED] THEN REPEAT CONJ_TAC THENL
   [COMPOSE_ID_TAC `p:int` (`subtopology top (t:A->bool)`,`{}:A->bool`)
      (`subtopology top (s:A->bool)`,`{}:A->bool`)
      (`top:A topology`,`{}:A->bool`);
    COMPOSE_ID_TAC `p:int` (`top:A topology`,`{}:A->bool`)
      (`top:A topology`,`t:A->bool`) (`top:A topology`,`s:A->bool`);
    MP_TAC(ISPECL [`p:int`; `top:A topology`; `t:A->bool`;
                   `top:A topology`; `s:A->bool`; `\x:A. x`]
      NATURALITY_HOM_INDUCED) THEN
    ASM_REWRITE_TAC[IMAGE_ID; FUN_EQ_THM; o_THM] THEN SIMP_TAC[];
    COMPOSE_ID_TAC `p - &1:int`
      (`subtopology top (t:A->bool)`,`{}:A->bool`)
      (`subtopology top (s:A->bool)`,`{}:A->bool`)
      (`top:A topology`,`{}:A->bool`)]);;

(* the coordinates of a point of a polyhedron are nonnegative *)
let REALIZATION_NONNEG = prove
 (`!K x i. x IN realization K ==> &0 <= x i`,
  REWRITE_TAC[realization; IN_UNIONS; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN UNDISCH_TAC `(x:num->real) IN t` THEN
  ASM_REWRITE_TAC[closed_simplex; IN_ELIM_THM] THEN SIMP_TAC[]);;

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
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `vertex_list s` ASSUME_TAC THENL
   [ASM_MESON_TAC[vertex_complex]; ALL_TAC] THEN
  SUBGOAL_THEN `simplex_faces s SUBSET K` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; simplex_faces; IN_ELIM_THM] THEN
    ASM_MESON_TAC[vertex_complex];
    ALL_TAC] THEN
  MP_TAC(SPEC `s:int list` BARYCENTRE_CLOSED_SIMPLEX) THEN
  MP_TAC(SPEC `s:int list` VERTEX_LIST_MIN_COORDINATE) THEN
  MP_TAC(SPECL [`K:int list->bool`; `s:int list`]
    MAXIMAL_SIMPLEX_HOMOTOPY_EQUIVALENCE) THEN
  MP_TAC(SPECL [`simplex_faces s`; `s:int list`]
    MAXIMAL_SIMPLEX_HOMOTOPY_EQUIVALENCE) THEN
  ASM_SIMP_TAC[SIMPLEX_FACES_MAXIMAL; REALIZATION_SIMPLEX_FACES] THEN
  ABBREV_TAC `b = \i. if MEM (&i) s then inv(&(CARD {i | MEM (&i) s}))
                      else &0` THEN
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `S = closed_simplex s` THEN
  ABBREV_TAC `Bd = realization (simplex_faces s DELETE s)` THEN
  ABBREV_TAC `L = realization (K DELETE s)` THEN
  ABBREV_TAC `R = realization K` THEN
  SUBGOAL_THEN
   `S SUBSET R /\ (Bd:(num->real)->bool) SUBSET L /\
    subtopology (realization_topology K) S =
    realization_topology (simplex_faces s) /\
    subtopology (realization_topology K) R = realization_topology K`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`K:int list->bool`; `simplex_faces s`]
      REALIZATION_SUBTOPOLOGY) THEN
    ASM_SIMP_TAC[REALIZATION_SIMPLEX_FACES] THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [MAP_EVERY EXPAND_TAC ["Bd"; "L"] THEN
      MATCH_MP_TAC REALIZATION_MONO THEN
      UNDISCH_TAC `simplex_faces s SUBSET K` THEN SET_TAC[];
      EXPAND_TAC "R" THEN
      REWRITE_TAC[realization_topology; SUBTOPOLOGY_SUBTOPOLOGY;
                  INTER_IDEMPOT]];
    ALL_TAC] THEN
  (* (i) and (ii): the five lemma *)
  MP_TAC(ISPECL [`realization_topology K`; `R DELETE (b:num->real)`;
                 `L:(num->real)->bool`]
                   RELATIVE_HOMOLOGY_FIVE_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SPEC `n:int`) THEN
  MP_TAC(ISPECL [`realization_topology (simplex_faces s)`;
                 `S DELETE (b:num->real)`; `Bd:(num->real)->bool`]
    RELATIVE_HOMOLOGY_FIVE_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SPEC `n:int`) THEN
  (* (iii): excision *)
  MP_TAC(ISPECL [`n:int`; `realization_topology K`;
    `R:(num->real)->bool`;
                 `R DELETE (b:num->real)`; `R DIFF S:(num->real)->bool`]
    HOMOLOGY_EXCISION_AXIOM) THEN
  ASM_SIMP_TAC[SET_RULE `S SUBSET R ==> R DIFF (R DIFF S) = S:A->bool`;
               SET_RULE `S SUBSET R
                         ==> (R DELETE b) DIFF (R DIFF S) =
                             S DELETE (b:A)`;
               DELETE_SUBSET] THEN
  ANTS_TAC THENL
   [SUBGOAL_THEN `topspace (realization_topology K) = R`
     ASSUME_TAC THENL
     [EXPAND_TAC "R" THEN
      REWRITE_TAC[realization_topology; TOPSPACE_SUBTOPOLOGY;
                  TOPSPACE_PRODUCT_TOPOLOGY; o_DEF;
                    TOPSPACE_EUCLIDEANREAL;
                  EXTENSION; IN_INTER; IN_CARTESIAN_PRODUCT;
                  EXTENSIONAL_UNIV; IN_UNIV];
      ALL_TAC] THEN
    SUBGOAL_THEN `t1_space (realization_topology K)` ASSUME_TAC THENL
     [REWRITE_TAC[realization_topology] THEN
      MATCH_MP_TAC HAUSDORFF_IMP_T1_SPACE THEN
      MATCH_MP_TAC HAUSDORFF_SPACE_SUBTOPOLOGY THEN
      REWRITE_TAC[HAUSDORFF_SPACE_PRODUCT_REAL];
      ALL_TAC] THEN
    SUBGOAL_THEN `realization_topology K interior_of (R DELETE b) =
                  R DELETE (b:num->real)` SUBST1_TAC THENL
     [MATCH_MP_TAC INTERIOR_OF_OPEN_IN THEN
      SUBGOAL_THEN `R DELETE (b:num->real) =
                    topspace (realization_topology K) DIFF {b}`
      SUBST1_TAC THENL [ASM_REWRITE_TAC[] THEN SET_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC OPEN_IN_DIFF THEN REWRITE_TAC[OPEN_IN_TOPSPACE] THEN
      UNDISCH_TAC `t1_space (realization_topology K)` THEN
      REWRITE_TAC[T1_SPACE_CLOSED_IN_SING] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(S:(num->real)->bool) SUBSET R` THEN
      UNDISCH_TAC `(b:num->real) IN S` THEN SET_TAC[];
      ALL_TAC] THEN
    (* the closure of R - S misses b: the points with positive
       coordinates on s are in S *)
    MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `{x | x IN topspace (realization_topology K) /\
                     (mu:(num->real)->real) x IN {&0}}` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CLOSURE_OF_MINIMAL THEN CONJ_TAC THENL
       [ASM_REWRITE_TAC[SUBSET; IN_DIFF; IN_ELIM_THM; IN_SING] THEN
        X_GEN_TAC `x:num->real` THEN STRIP_TAC THEN
        ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `!i. &0 <= (x:num->real) i` ASSUME_TAC THENL
         [GEN_TAC THEN MATCH_MP_TAC REALIZATION_NONNEG THEN
          EXISTS_TAC `K:int list->bool` THEN ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        MP_TAC(SPEC `x:num->real`
          (ASSUME `!x:num->real. ?j. MEM (&j) s /\ mu x = x j`)) THEN
        DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
        MATCH_MP_TAC(REAL_ARITH `&0 <= a /\ ~(&0 < a)
          ==> a = &0:real`) THEN
        CONJ_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
        UNDISCH_TAC `~((x:num->real) IN S)` THEN REWRITE_TAC[] THEN
        SUBGOAL_THEN `~((x:num->real) IN L)` MP_TAC THENL
         [EXPAND_TAC "L" THEN DISCH_TAC THEN
          MP_TAC(SPECL [`K:int list->bool`; `s:int list`; `x:num->real`]
            MAXIMAL_SIMPLEX_ZERO_COORDINATE) THEN
          ASM_REWRITE_TAC[] THEN
          DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
          MP_TAC(SPECL [`x:num->real`; `i:num`] (ASSUME
           `!x i. MEM (&i) s ==> (mu:(num->real)->real) x <= x i`)) THEN
          REWRITE_TAC[ASSUME `MEM (&i) (s:int list)`;
                      ASSUME `(x:num->real) i = &0`] THEN
          UNDISCH_TAC `&0 < (mu:(num->real)->real) x` THEN
            REAL_ARITH_TAC;
          MP_TAC(SPECL [`K:int list->bool`; `s:int list`]
            REALIZATION_DELETE_UNION) THEN
          ASM_REWRITE_TAC[] THEN
          UNDISCH_TAC `(x:num->real) IN R` THEN SET_TAC[]];
        MATCH_MP_TAC CLOSED_IN_CONTINUOUS_MAP_PREIMAGE THEN
        EXISTS_TAC `euclideanreal` THEN CONJ_TAC THENL
         [REWRITE_TAC[realization_topology] THEN
          MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
          ASM_REWRITE_TAC[];
          MP_TAC(ISPEC `euclideanreal` T1_SPACE_CLOSED_IN_SING) THEN
          SIMP_TAC[HAUSDORFF_IMP_T1_SPACE;
            HAUSDORFF_SPACE_EUCLIDEANREAL;
                   TOPSPACE_EUCLIDEANREAL; IN_UNIV]]];
      ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_SING; IN_DELETE] THEN
      X_GEN_TAC `x:num->real` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN SUBST_ALL_TAC THEN
      MP_TAC(SPEC `b:num->real`
        (ASSUME `!x:num->real. ?j. MEM (&j) s /\ mu x = x j`)) THEN
      DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
      UNDISCH_TAC `(mu:(num->real)->real) b = &0` THEN
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "b" THEN
      ASM_SIMP_TAC[REAL_INV_EQ_0; REAL_LT_IMP_NZ]];
    DISCH_TAC] THEN
  (* compose *)
  SUBGOAL_THEN
   `continuous_map (realization_topology (simplex_faces s),
                    realization_topology K) (\x:num->real. x) /\
    continuous_map (realization_topology K,realization_topology K)
      (\x:num->real. x) /\
    continuous_map (realization_topology (simplex_faces s),
                    realization_topology (simplex_faces s))
      (\x:num->real. x)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[CONTINUOUS_MAP_ID] THEN
    UNDISCH_TAC `subtopology (realization_topology K) S =
                 realization_topology (simplex_faces s)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    SIMP_TAC[CONTINUOUS_MAP_ID; CONTINUOUS_MAP_FROM_SUBTOPOLOGY];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`hom_induced n (realization_topology (simplex_faces s),Bd)
       (realization_topology K,L) (\x:num->real. x)`;
    `hom_induced n (realization_topology K,L)
       (realization_topology K,R DELETE b) (\x:num->real. x)`;
    `relative_homology_group (n,
      realization_topology (simplex_faces s),Bd)`;
    `relative_homology_group (n,realization_topology K,L)`;
    `relative_homology_group
       (n,realization_topology K,R DELETE (b:num->real))`]
   GROUP_MONOMORPHISM_ISOMORPHISM_COMPOSE_REV) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_HOM_INDUCED;
               GROUP_ISOMORPHISM_IMP_MONOMORPHISM] THEN
  SUBGOAL_THEN
   `hom_induced n (realization_topology (simplex_faces s),Bd)
      (realization_topology K,R DELETE b) (\x:num->real. x) =
    hom_induced n (realization_topology K,L)
      (realization_topology K,R DELETE b) (\x. x) o
    hom_induced n (realization_topology (simplex_faces s),Bd)
      (realization_topology K,L) (\x. x) /\
    hom_induced n (realization_topology (simplex_faces s),Bd)
      (realization_topology K,R DELETE b) (\x:num->real. x) =
    hom_induced n (realization_topology (simplex_faces s),S DELETE b)
      (realization_topology K,R DELETE b) (\x. x) o
    hom_induced n (realization_topology (simplex_faces s),Bd)
      (realization_topology (simplex_faces s),S DELETE b) (\x. x)`
  (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) SUBST1_TAC) THENL
   [CONJ_TAC THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM I_O_ID] THEN
    REWRITE_TAC[I_DEF] THEN MATCH_MP_TAC HOM_INDUCED_COMPOSE THEN
    ASM_REWRITE_TAC[IMAGE_ID] THEN
    UNDISCH_TAC `(S:(num->real)->bool) SUBSET R` THEN SET_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC GROUP_ISOMORPHISM_COMPOSE THEN
  EXISTS_TAC `relative_homology_group
                (n,realization_topology (simplex_faces s),
                 S DELETE (b:num->real))` THEN
  ASM_REWRITE_TAC[]);;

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
  STRIP_TAC THEN MATCH_MP_TAC INCREASING_LIST_MEM_EQ THEN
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
