(* ========================================================================= *)
(* The polyhedron of a vertex complex and the comparison with singular      *)
(* homology (blueprint: Definitions "The polyhedron", "The comparison map", *)
(* Lemmas "Closed simplices", "The comparison is natural").                  *)
(* ========================================================================= *)

needs "Multivariate/homology.ml";;
needs "proof/relative.ml";;

type_invention_error := true;;
prioritize_int ();;

(* the vertex v as a point: the v-th unit vector *)
let vertex_point = new_definition
  `vertex_point (v:int) = \i:num. if &i = v then (&1:real) else &0`;;

(* the closed simplex of a vertex list *)
let closed_simplex = new_definition
  `closed_simplex (l:int list) =
     {x:num->real | (!i. &0 <= x i) /\ (!i. ~MEM (&i) l ==> x i = &0) /\
                    sum {i | MEM (&i) l} x = &1}`;;

(* the polyhedron of a vertex complex *)
let realization = new_definition
  `realization K = UNIONS {closed_simplex l | l IN K}`;;

(* its topology, as a subspace of the product of the reals *)
let realization_topology = new_definition
  `realization_topology K =
     subtopology (product_topology (:num) (\i. euclideanreal))
                 (realization K)`;;

(* the singular simplex of a vertex list: the affine map from the
   standard simplex onto its closed simplex *)
let vertex_simplex = new_definition
  `vertex_simplex l =
     oriented_simplex (LENGTH l - 1) (\j. vertex_point (EL j l))`;;

(* the comparison of chains: each simplex to its singular simplex *)
let comparison_chain = new_definition
  `comparison_chain =
     frag_extend (\g. frag_of (vertex_simplex (generator_vertices g)))`;;

(* the comparison on relative homology: the class of x goes to the class
   of its singular chain; in negative degrees to the unique element *)
let relative_comparison = new_definition
  `relative_comparison K L n x =
     if &0 <= n
     then homologous_rel (num_of_int n,realization_topology K,realization L)
            (comparison_chain (@z. z IN x))
     else group_id (relative_homology_group
                      (n,realization_topology K,realization L))`;;

(* the indices of the vertices of a list form a finite set *)
let FINITE_VERTEX_INDICES = prove
 (`!l:int list. FINITE {i | MEM (&i) l}`,
  GEN_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `IMAGE num_of_int (set_of_list l)` THEN
  SIMP_TAC[FINITE_IMAGE; FINITE_SET_OF_LIST] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE; IN_SET_OF_LIST] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN EXISTS_TAC `&i:int` THEN
  ASM_REWRITE_TAC[NUM_OF_INT_OF_NUM]);;

(* the elements of a strictly increasing list increase with the index *)
let PAIRWISE_LT_EL = prove
 (`!l:int list. PAIRWISE (<) l
                ==> !i j. i < j /\ j < LENGTH l ==> EL i l < EL j l`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[PAIRWISE; LENGTH; CONJUNCT1 LT] THEN
  STRIP_TAC THEN REPEAT GEN_TAC THEN
  MAP_EVERY (fun v -> STRUCT_CASES_TAC(SPEC v num_CASES))
    [`i:num`; `j:num`]
  THEN REWRITE_TAC[LT_REFL; LT_0; LT_SUC; EL; HD; TL;
    CONJUNCT1 LT] THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[GSYM ALL_MEM]) THEN
    ASM_MESON_TAC[MEM_EL];
    ASM_MESON_TAC[]]);;

(* so the elements of a vertex list are distinct *)
let VERTEX_LIST_EL_INJ = prove
 (`!l i j. vertex_list l /\ i < LENGTH l /\ j < LENGTH l /\
           EL i l = EL j l ==> i = j`,
  REWRITE_TAC[vertex_list] THEN REPEAT STRIP_TAC THEN
  REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC (SPECL [`i:num`; `j:num`]
    LT_CASES) THEN
  ASM_MESON_TAC[PAIRWISE_LT_EL; INT_LT_REFL]);;

(* the indices of the vertices of a vertex list *)
let VERTEX_INDICES_IMAGE = prove
 (`!l. vertex_list l
       ==> {i | MEM (&i) l} =
           IMAGE (\k. num_of_int (EL k l)) (0..LENGTH l - 1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
    `~(LENGTH (l:int list) = 0) /\ (!v. MEM v l ==> &0 <= v)`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[vertex_list; GSYM ALL_MEM]) THEN
    ASM_REWRITE_TAC[LENGTH_EQ_NIL];
    ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE; IN_NUMSEG; LE_0] THEN
  X_GEN_TAC `i:num` THEN REWRITE_TAC[MEM_EXISTS_EL] THEN EQ_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `k:num` THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[NUM_OF_INT_OF_NUM] THEN ASM_ARITH_TAC;
    SUBGOAL_THEN `k < LENGTH (l:int list)` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ASM_REWRITE_TAC[]] THEN
    ASM_MESON_TAC[INT_OF_NUM_OF_INT; MEM_EL]]);;

(* the singular simplex of a vertex list at a point of the standard
   simplex: at the vertex with index k it is the k-th coordinate, and it
   is zero at the indices that are not vertices *)
let VERTEX_SIMPLEX_AT = prove
 (`!l x. vertex_list l /\ x IN standard_simplex (LENGTH l - 1)
         ==> (!k. k < LENGTH l
                  ==> vertex_simplex l x (num_of_int (EL k l)) = x k) /\
             (!i. ~MEM (&i) l ==> vertex_simplex l x i = &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[vertex_simplex; oriented_simplex; RESTRICTION;
                  vertex_point] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `&(num_of_int (EL k l)) = EL k (l:int list)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC INT_OF_NUM_OF_INT THEN
      RULE_ASSUM_TAC(REWRITE_RULE[vertex_list; GSYM ALL_MEM]) THEN
      ASM_MESON_TAC[MEM_EL];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
      `sum (0..LENGTH (l:int list) - 1)
           (\j. if j = k then (x:num->real) k else &0)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `j:num` THEN
      STRIP_TAC THEN ASM_CASES_TAC `j:num = k` THEN
      ASM_REWRITE_TAC[REAL_MUL_LZERO; REAL_MUL_LID] THEN
      COND_CASES_TAC THEN REWRITE_TAC[REAL_MUL_LZERO] THEN
      ASM_MESON_TAC[VERTEX_LIST_EL_INJ; ARITH_RULE
        `~(n = 0) /\ j <= n - 1 ==> j < n`; LENGTH_EQ_NIL; vertex_list];
      REWRITE_TAC[SUM_DELTA; IN_NUMSEG; LE_0] THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_ARITH_TAC];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC SUM_EQ_0_NUMSEG THEN
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN BETA_TAC THEN
      COND_CASES_TAC THEN
    REWRITE_TAC[REAL_MUL_LZERO] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
    ASM_REWRITE_TAC[MEM_EXISTS_EL] THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN EXISTS_TAC `j:num` THEN
    REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[vertex_list; GSYM LENGTH_EQ_NIL]) THEN
    ASM_ARITH_TAC]);;

(* a nonnegative function is at most its sum over a finite set *)
let SUM_POS_ELEMENT = prove
 (`!s (f:num->real) a. FINITE s /\ (!x. x IN s ==> &0 <= f x) /\ a IN s
                       ==> f a <= sum s f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:num->real`; `s:num->bool`; `a:num`] SUM_DELETE) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `&0 <= d ==> d = s - a
    ==> (a:real) <= s`) THEN
  MATCH_MP_TAC SUM_POS_LE THEN ASM_SIMP_TAC[FINITE_DELETE; IN_DELETE]);;

(* the sum over the vertex indices, as a sum over the positions *)
let SUM_VERTEX_INDICES = prove
 (`!l (f:num->real).
     vertex_list l
     ==> sum {i | MEM (&i) l} f =
         sum (0..LENGTH l - 1) (\k. f (num_of_int (EL k l)))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[VERTEX_INDICES_IMAGE] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUM_IMAGE o lhand o snd) THEN
  REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[IN_NUMSEG; LE_0] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC VERTEX_LIST_EL_INJ THEN EXISTS_TAC `l:int list` THEN
  SUBGOAL_THEN `~(LENGTH (l:int list) = 0) /\ (!v. MEM v l ==> &0 <= v)`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[vertex_list; GSYM ALL_MEM]) THEN
    ASM_REWRITE_TAC[LENGTH_EQ_NIL];
    ALL_TAC] THEN
  REPEAT(CONJ_TAC THENL [ASM_ARITH_TAC ORELSE ASM_REWRITE_TAC[];
                         ALL_TAC]) THEN
  MAP_EVERY (fun t -> SUBGOAL_THEN t ASSUME_TAC THENL
    [FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC MEM_EL THEN
     ASM_ARITH_TAC; ALL_TAC])
   [`&0 <= EL k (l:int list)`; `&0 <= EL y (l:int list)`] THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `int_of_num` o
    check (is_eq o concl)) THEN
  ASM_SIMP_TAC[INT_OF_NUM_OF_INT]);;

(* ------------------------------------------------------------------------- *)
(* Lemma "Closed simplices".                                                 *)
(* ------------------------------------------------------------------------- *)

(* (a) *)
let CLOSED_SIMPLEX_IMAGE = prove
 (`!l. vertex_list l
       ==> closed_simplex l =
           IMAGE (vertex_simplex l) (standard_simplex (LENGTH l - 1))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(LENGTH (l:int list) = 0) /\ (!v. MEM v l ==> &0 <= v)`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[vertex_list; GSYM ALL_MEM]) THEN
    ASM_REWRITE_TAC[LENGTH_EQ_NIL];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; IN_IMAGE] THEN X_GEN_TAC `y:num->real` THEN
    REWRITE_TAC[closed_simplex; IN_ELIM_THM] THEN STRIP_TAC THEN
    EXISTS_TAC `\j. if j <= LENGTH (l:int list) - 1
                    then (y:num->real) (num_of_int (EL j l))
                      else &0` THEN
    MATCH_MP_TAC(TAUT `b /\ (b ==> a) ==> a /\ b`) THEN CONJ_TAC THENL
     [REWRITE_TAC[standard_simplex; IN_ELIM_THM] THEN
      REPEAT CONJ_TAC THENL
       [X_GEN_TAC `j:num` THEN COND_CASES_TAC THEN
        REWRITE_TAC[REAL_LE_REFL; REAL_POS] THEN ASM_REWRITE_TAC[] THEN
        FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
        MATCH_MP_TAC SUM_POS_ELEMENT THEN
        ASM_REWRITE_TAC[FINITE_VERTEX_INDICES; IN_ELIM_THM] THEN
        SUBGOAL_THEN `j < LENGTH (l:int list)` ASSUME_TAC THENL
         [ASM_ARITH_TAC; ASM_MESON_TAC[INT_OF_NUM_OF_INT; MEM_EL]];
        GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
          ASM_ARITH_TAC;
        FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
        ASM_SIMP_TAC[SUM_VERTEX_INDICES] THEN
        MATCH_MP_TAC SUM_EQ_NUMSEG THEN SIMP_TAC[]];
      DISCH_TAC THEN
      MP_TAC(SPECL [`l:int list`;
        `\j. if j <= LENGTH (l:int list) - 1
             then (y:num->real) (num_of_int (EL j l)) else &0`]
        VERTEX_SIMPLEX_AT) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `i:num` THEN
      ASM_CASES_TAC `MEM (&i:int) l` THENL
       [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [MEM_EXISTS_EL]) THEN
        DISCH_THEN(X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC) THEN
        SUBGOAL_THEN `i = num_of_int (EL k l)` SUBST1_TAC THENL
         [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
          REWRITE_TAC[NUM_OF_INT_OF_NUM];
          ALL_TAC] THEN
        ASM_SIMP_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
        ASM_ARITH_TAC;
        ASM_SIMP_TAC[]]];
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `x:num->real` THEN
    DISCH_TAC THEN
    MP_TAC(SPECL [`l:int list`; `x:num->real`] VERTEX_SIMPLEX_AT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REWRITE_TAC[closed_simplex; IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN
      ASM_CASES_TAC `MEM (&i:int) l` THENL
       [ALL_TAC; ASM_SIMP_TAC[REAL_LE_REFL]] THEN
      FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [MEM_EXISTS_EL]) THEN
      DISCH_THEN(X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `i = num_of_int (EL k l)` SUBST1_TAC THENL
       [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
        REWRITE_TAC[NUM_OF_INT_OF_NUM];
        ASM_SIMP_TAC[]] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[standard_simplex; IN_ELIM_THM]) THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[SUM_VERTEX_INDICES] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[standard_simplex; IN_ELIM_THM]) THEN
      TRANS_TAC EQ_TRANS `sum (0..LENGTH (l:int list) - 1) x` THEN
      CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
      MATCH_MP_TAC SUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN
      BETA_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]]);;

let CLOSED_SIMPLEX_CONVEX = prove
 (`!l x y t. x IN closed_simplex l /\ y IN closed_simplex l /\
             &0 <= t /\ t <= &1
             ==> (\i. (&1 - t) * x i + t * y i) IN closed_simplex l`,
  REWRITE_TAC[closed_simplex; IN_ELIM_THM] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    ASM_SIMP_TAC[] THEN REAL_ARITH_TAC;
    ASM_SIMP_TAC[SUM_ADD; SUM_LMUL; FINITE_VERTEX_INDICES] THEN
    REAL_ARITH_TAC]);;

(* the singular simplex of a vertex list is continuous *)
let CONTINUOUS_MAP_VERTEX_SIMPLEX = prove
 (`!l. continuous_map
         (subtopology (product_topology (:num) (\i. euclideanreal))
                      (standard_simplex (LENGTH l - 1)),
          product_topology (:num) (\i. euclideanreal))
         (vertex_simplex l)`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`LENGTH (l:int list) - 1`; `(:num->real)`;
                 `\j. vertex_point (EL j l)`]
    SIMPLICIAL_SIMPLEX_ORIENTED_SIMPLEX) THEN
  REWRITE_TAC[SUBSET_UNIV; simplicial_simplex; singular_simplex;
              SUBTOPOLOGY_UNIV] THEN
  SIMP_TAC[vertex_simplex]);;

(* closed simplices are compact *)
let COMPACT_IN_CLOSED_SIMPLEX = prove
 (`!l. vertex_list l
       ==> compact_in (product_topology (:num) (\i. euclideanreal))
                      (closed_simplex l)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[CLOSED_SIMPLEX_IMAGE] THEN
  MATCH_MP_TAC IMAGE_COMPACT_IN THEN
  EXISTS_TAC `subtopology (product_topology (:num) (\i. euclideanreal))
                          (standard_simplex (LENGTH (l:int
                            list) - 1))` THEN
  REWRITE_TAC[CONTINUOUS_MAP_VERTEX_SIMPLEX; COMPACT_IN_SUBTOPOLOGY;
              COMPACT_IN_STANDARD_SIMPLEX; SUBSET_REFL]);;

(* the product of the reals is a Hausdorff space *)
let HAUSDORFF_SPACE_PRODUCT_REAL = prove
 (`hausdorff_space (product_topology (:num) (\i. euclideanreal))`,
  REWRITE_TAC[HAUSDORFF_SPACE_PRODUCT_TOPOLOGY;
              HAUSDORFF_SPACE_EUCLIDEANREAL]);;

let CLOSED_IN_CLOSED_SIMPLEX = prove
 (`!l. vertex_list l
       ==> closed_in (product_topology (:num) (\i. euclideanreal))
                     (closed_simplex l)`,
  SIMP_TAC[COMPACT_IN_IMP_CLOSED_IN; HAUSDORFF_SPACE_PRODUCT_REAL;
           COMPACT_IN_CLOSED_SIMPLEX]);;

(* the polyhedron of a vertex complex is compact *)
let COMPACT_IN_REALIZATION = prove
 (`!K. vertex_complex K
       ==> compact_in (product_topology (:num) (\i. euclideanreal))
                      (realization K)`,
  REWRITE_TAC[vertex_complex; realization] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC COMPACT_IN_UNIONS THEN
  ASM_SIMP_TAC[SIMPLE_IMAGE; FINITE_IMAGE; FORALL_IN_IMAGE;
               COMPACT_IN_CLOSED_SIMPLEX]);;

let CLOSED_IN_REALIZATION = prove
 (`!K. vertex_complex K
       ==> closed_in (product_topology (:num) (\i. euclideanreal))
                     (realization K)`,
  SIMP_TAC[COMPACT_IN_IMP_CLOSED_IN; HAUSDORFF_SPACE_PRODUCT_REAL;
           COMPACT_IN_REALIZATION]);;

(* a filter is empty iff no element passes *)
let FILTER_EQ_NIL_ALL = prove
 (`!P (l:A list). FILTER P l = [] <=> ALL (\x. ~P x) l`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[FILTER; ALL] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[NOT_CONS_NIL]);;

(* (b) *)
let CLOSED_SIMPLEX_INTER = prove
 (`!l m. vertex_list l /\ vertex_list m
         ==> closed_simplex l INTER closed_simplex m =
             if FILTER (\v. MEM v m) l = [] then {}
             else closed_simplex (FILTER (\v. MEM v m) l)`,
  REPEAT STRIP_TAC THEN COND_CASES_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[FILTER_EQ_NIL_ALL; GSYM ALL_MEM]) THEN
    REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; IN_INTER; closed_simplex;
                IN_ELIM_THM] THEN
    X_GEN_TAC `x:num->real` THEN STRIP_TAC THEN
    UNDISCH_TAC `sum {i | MEM (&i) l} (x:num->real) = &1` THEN
    MATCH_MP_TAC(REAL_ARITH `(s:real) = &0 ==> s = &1 ==> F`) THEN
    MATCH_MP_TAC SUM_EQ_0 THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_INTER; closed_simplex; IN_ELIM_THM;
              MEM_FILTER] THEN
  X_GEN_TAC `x:num->real` THEN EQ_TAC THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THEN
  (fun (asl,w as g) ->
     if not (can (term_match [] `sum s (f:num->real) = &1`) w)
     then ASM_MESON_TAC[] g else
     let common = can (find_term is_conj) (lhand (lhs w)) in
     (FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
      (if common then CONV_TAC SYM_CONV else ALL_TAC) THEN
      MATCH_MP_TAC SUM_SUPERSET THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_MESON_TAC[]) g));;

let CLOSED_SIMPLEX_SUBSEQUENCE = prove
 (`!l m. subsequence l m ==> closed_simplex l SUBSET closed_simplex m`,
  REPEAT GEN_TAC THEN REWRITE_TAC[subsequence] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num list` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!v:int. MEM v l ==> MEM v m` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MEM_MAP] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM ALL_MEM]) THEN
      REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[MEM_EXISTS_EL] THEN EXISTS_TAC `x:num` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[closed_simplex; SUBSET; IN_ELIM_THM] THEN
  X_GEN_TAC `x:num->real` THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL [ASM_REWRITE_TAC[]; ASM_MESON_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
  MATCH_MP_TAC SUM_SUPERSET THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_MESON_TAC[]);;

(* the polyhedron is monotone in the complex *)
let REALIZATION_MONO = prove
 (`!K L. L SUBSET K ==> realization L SUBSET realization K`,
  REWRITE_TAC[realization; SUBSET; IN_UNIONS; IN_ELIM_THM] THEN
  MESON_TAC[]);;

(* a filter of a pairwise related list is pairwise related *)
let PAIRWISE_FILTER_LIST = prove
 (`!R P (l:A list). PAIRWISE R l ==> PAIRWISE R (FILTER P l)`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[FILTER; PAIRWISE] THEN STRIP_TAC THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[PAIRWISE] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM ALL_MEM]) THEN
  ASM_SIMP_TAC[GSYM ALL_MEM; MEM_FILTER]);;

(* (c) *)
let REALIZATION_INTER = prove
 (`!K L. vertex_complex K /\ vertex_complex L
         ==> realization K INTER realization L = realization
           (K INTER L)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
  SIMP_TAC[SUBSET_INTER; REALIZATION_MONO; INTER_SUBSET] THEN
  REWRITE_TAC[SUBSET; IN_INTER; realization; IN_UNIONS;
    IN_ELIM_THM] THEN
  X_GEN_TAC `x:num->real` THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `s:(num->real)->bool` (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `l:int list` STRIP_ASSUME_TAC) ASSUME_TAC))
   (X_CHOOSE_THEN `t:(num->real)->bool` (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `m:int list` STRIP_ASSUME_TAC) ASSUME_TAC))) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[vertex_complex]) THEN
  SUBGOAL_THEN `vertex_list l /\ vertex_list m` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`l:int list`; `m:int list`] CLOSED_SIMPLEX_INTER) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(x:num->real) IN closed_simplex l INTER
    closed_simplex m`
  MP_TAC THENL [ASM_REWRITE_TAC[IN_INTER]; ALL_TAC] THEN
  ABBREV_TAC `c = FILTER (\v:int. MEM v m) l` THEN
  COND_CASES_TAC THENL [MESON_TAC[NOT_IN_EMPTY]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN EXISTS_TAC `closed_simplex c` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    UNDISCH_TAC `(x:num->real) IN closed_simplex l INTER
      closed_simplex m`
    THEN ASM_REWRITE_TAC[]] THEN
  EXISTS_TAC `c:int list` THEN REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[vertex_list]) THEN
  SUBGOAL_THEN `PAIRWISE (<) (c:int list) /\ ALL (\v. MEM v l) c /\
                ALL (\v. MEM v m) c`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN REWRITE_TAC[GSYM ALL_MEM; MEM_FILTER] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC PAIRWISE_FILTER_LIST THEN ASM_REWRITE_TAC[];
      MESON_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[IN_INTER] THEN CONJ_TAC THEN
  FIRST_X_ASSUM(fun th -> MATCH_MP_TAC(CONJUNCT2(CONJUNCT2 th)) THEN
    ASSUME_TAC th) THENL
   [EXISTS_TAC `m:int list`; EXISTS_TAC `l:int list`] THEN
  ASM_SIMP_TAC[SUBSEQUENCE_INCREASING]);;

let REALIZATION_UNION = prove
 (`!K L. realization (K UNION L) = realization K UNION realization L`,
  REWRITE_TAC[realization; EXTENSION; IN_UNIONS; IN_ELIM_THM;
    IN_UNION] THEN
  MESON_TAC[]);;

let REALIZATION_SUBTOPOLOGY = prove
 (`!K L. L SUBSET K
         ==> realization L SUBSET realization K /\
             subtopology (realization_topology K) (realization L) =
             realization_topology L`,
  SIMP_TAC[REALIZATION_MONO; realization_topology;
    SUBTOPOLOGY_SUBTOPOLOGY;
           SET_RULE `(s:A->bool) SUBSET t ==> t INTER s = s`]);;

let REALIZATION_EMPTY = prove
 (`realization {} = {}`,
  REWRITE_TAC[realization; EXTENSION; IN_UNIONS; IN_ELIM_THM;
              NOT_IN_EMPTY] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Lemma "The comparison is natural".                                        *)
(* ------------------------------------------------------------------------- *)

(* (a) *)
let VERTEX_SINGULAR_SIMPLEX = prove
 (`!K l. vertex_complex K /\ l IN K
         ==> singular_simplex (LENGTH l - 1,realization_topology K)
               (vertex_simplex l)`,
  HOLE_TAC);;

(* (b) *)
let SINGULAR_FACE_VERTEX_SIMPLEX = prove
 (`!l k. vertex_list l /\ 2 <= LENGTH l /\ k <= LENGTH l - 1
         ==> singular_face (LENGTH l - 1) k (vertex_simplex l) =
             vertex_simplex (vertices_face (&k) l)`,
  HOLE_TAC);;

let COMPARISON_CHAIN_SINGULAR = prove
 (`!K n x. vertex_complex K /\ &0 <= n /\
           x IN group_carrier (FST (vertex_chains K) n)
           ==> singular_chain (num_of_int n,realization_topology K)
                 (comparison_chain x)`,
  HOLE_TAC);;

let COMPARISON_CHAIN_BOUNDARY = prove
 (`!K n x. vertex_complex K /\ &0 <= n /\
           x IN group_carrier (FST (vertex_chains K) n)
           ==> chain_boundary (num_of_int n) (comparison_chain x) =
               comparison_chain (SND (vertex_chains K) n x)`,
  HOLE_TAC);;

(* (c) the comparison is a well-defined homomorphism *)
let RELATIVE_COMPARISON = prove
 (`!K L n.
     vertex_complex K /\ vertex_complex L /\ L SUBSET K
     ==> group_homomorphism
           (relative_complex_homology (vertex_chains K)
              (vertex_subcomplex L) n,
            relative_homology_group (n,realization_topology K,realization L))
           (relative_comparison K L n) /\
         !z. &0 <= n /\
             z IN relative_cycles (vertex_chains K) (vertex_subcomplex L) n
             ==> relative_comparison K L n
                   (right_coset (FST (vertex_chains K) n)
                      (relative_boundaries (vertex_chains K)
                         (vertex_subcomplex L) n) z) =
                 homologous_rel
                   (num_of_int n,realization_topology K,realization L)
                   (comparison_chain z)`,
  HOLE_TAC);;

(* the absolute comparison *)
let ABSOLUTE_COMPARISON = prove
 (`!K n. vertex_complex K
         ==> group_homomorphism
               (complex_homology (vertex_chains K) n,
                homology_group (n,realization_topology K))
               (relative_comparison K {} n)`,
  HOLE_TAC);;

(* (d) inclusions *)
let COMPARISON_INCLUSION = prove
 (`!K L K' L' n x.
     vertex_complex K /\ vertex_complex L /\ vertex_complex K' /\
     vertex_complex L' /\ L SUBSET K /\ L' SUBSET K' /\ K' SUBSET K /\
     L' SUBSET L /\
     x IN group_carrier (relative_complex_homology (vertex_chains K')
                           (vertex_subcomplex L') n)
     ==> relative_comparison K L n
           (relative_complex_induced (vertex_chains K') (vertex_subcomplex L')
              (vertex_chains K) (vertex_subcomplex L) (\n x. x) n x) =
         hom_induced n (realization_topology K',realization L')
           (realization_topology K,realization L) (\x. x)
           (relative_comparison K' L' n x)`,
  HOLE_TAC);;

(* (e) connecting maps *)
let COMPARISON_CONNECTING = prove
 (`!K L n x.
     vertex_complex K /\ vertex_complex L /\ L SUBSET K /\
     x IN group_carrier (relative_complex_homology (vertex_chains K)
                           (vertex_subcomplex L) n)
     ==> relative_comparison L {} (n - &1)
           (relative_connecting (vertex_chains K) (vertex_subcomplex L) n x) =
         hom_boundary n (realization_topology K,realization L)
           (relative_comparison K L n x)`,
  HOLE_TAC);;
