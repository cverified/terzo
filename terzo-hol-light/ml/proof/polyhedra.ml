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
     frag_extend (\g. frag_of (vertex_simplex
       (generator_vertices g)))`;;

(* the comparison on relative homology: the class of x goes to the class
   of its singular chain; in negative degrees to the unique element *)
let relative_comparison = new_definition
  `relative_comparison K L n x =
     if &0 <= n
     then homologous_rel (num_of_int n,realization_topology K,
       realization L)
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
    ASSUME_TAC th) THEN
  FIRST (map (fun t -> EXISTS_TAC t THEN
                ASM_SIMP_TAC[SUBSEQUENCE_INCREASING] THEN NO_TAC)
             [`l:int list`; `m:int list`]));;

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
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `vertex_list l` ASSUME_TAC THENL
   [ASM_MESON_TAC[vertex_complex]; ALL_TAC] THEN
  SUBGOAL_THEN `simplicial_simplex (LENGTH (l:int list) - 1,
    realization K)
                  (vertex_simplex l)` MP_TAC THENL
   [REWRITE_TAC[vertex_simplex;
     SIMPLICIAL_SIMPLEX_ORIENTED_SIMPLEX] THEN
    TRANS_TAC SUBSET_TRANS `closed_simplex l` THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[CLOSED_SIMPLEX_IMAGE] THEN
      REWRITE_TAC[vertex_simplex; oriented_simplex; SUBSET;
                  FORALL_IN_IMAGE; IN_IMAGE; RESTRICTION] THEN
      MESON_TAC[];
      REWRITE_TAC[realization; SUBSET; IN_UNIONS; IN_ELIM_THM] THEN
      ASM_MESON_TAC[]];
    SIMP_TAC[simplicial_simplex; realization_topology]]);;

(* removing an index that is already passed keeps the whole list *)
let LIST_FILTERI_FROM_PASSED = prove
 (`!l:A list m k. k < m
                  ==> list_filteri_from (&m) (\j v. ~(j = &k)) l = l`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[list_filteri_from] THEN
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[INT_OF_NUM_EQ; INT_OF_NUM_ADD] THEN
  ASM_SIMP_TAC[ARITH_RULE `k < m ==> ~(m:num = k)`] THEN
    AP_TERM_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

(* the list without the element with index k - m: its length and its
   elements *)
let LIST_FILTERI_FROM_FACE = prove
 (`!l:A list m k.
     m <= k /\ k < m + LENGTH l
     ==> LENGTH (list_filteri_from (&m) (\j v. ~(j = &k)) l) =
         LENGTH l - 1 /\
         !j. (j + 1 < LENGTH l
          ==> EL j (list_filteri_from (&m) (\j v. ~(j = &k)) l) =
              if m + j < k then EL j l else EL (j + 1) l)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[list_filteri_from; LENGTH] THENL
   [ARITH_TAC; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[INT_OF_NUM_EQ; INT_OF_NUM_ADD] THEN
  ASM_CASES_TAC `m:num = k` THEN ASM_REWRITE_TAC[] THENL
   [ASM_SIMP_TAC[LIST_FILTERI_FROM_PASSED;
     ARITH_RULE `k < k + 1:num`] THEN
    REWRITE_TAC[ARITH_RULE `~(k + j < k:num)`; SUC_SUB1;
      GSYM ADD1; EL; TL];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`m + 1`; `k:num`]) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> MP_TAC(CONJUNCT1 th) THEN
    ASSUME_TAC(CONJUNCT2 th)) THEN
  REWRITE_TAC[LENGTH] THEN DISCH_TAC THEN CONJ_TAC THENL
   [ASM_ARITH_TAC; X_GEN_TAC `j:num`] THEN
  STRUCT_CASES_TAC(SPEC `j:num` num_CASES) THEN
  REWRITE_TAC[EL; HD; TL; ADD_CLAUSES] THENL
   [COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[ARITH_RULE `(m + 1) + n = SUC (m + n:num)`;
    GSYM ADD1; EL; TL]);;

(* the faces of a vertex list *)
let VERTICES_FACE_EL = prove
 (`!l:int list k.
     k < LENGTH l
     ==> LENGTH (vertices_face (&k) l) = LENGTH l - 1 /\
         !j. (j + 1 < LENGTH l
          ==> EL j (vertices_face (&k) l) =
              if j < k then EL j l else EL (j + 1) l)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[vertices_face; list_filteri] THEN
  MP_TAC(ISPECL [`l:int list`; `0`;
    `k:num`] LIST_FILTERI_FROM_FACE) THEN
  ASM_SIMP_TAC[ADD_CLAUSES; LE_0]);;

(* (b) *)
let SINGULAR_FACE_VERTEX_SIMPLEX = prove
 (`!l k. vertex_list l /\ 2 <= LENGTH l /\ k <= LENGTH l - 1
         ==> singular_face (LENGTH l - 1) k (vertex_simplex l) =
             vertex_simplex (vertices_face (&k) l)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`l:int list`; `k:num`] VERTICES_FACE_EL) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1 th) THEN
    ASSUME_TAC(CONJUNCT2 th)) THEN
  REWRITE_TAC[vertex_simplex] THEN
  ASM_SIMP_TAC[SINGULAR_FACE_ORIENTED_SIMPLEX;
               ARITH_RULE `2 <= n ==> 1 <= n - 1:num`] THEN
  REWRITE_TAC[ARITH_RULE `n - 1 - 1 = n - 2:num`] THEN
  REWRITE_TAC[ORIENTED_SIMPLEX_EQ] THEN X_GEN_TAC `j:num` THEN
  DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  COND_CASES_TAC THEN REWRITE_TAC[]);;

(* the degree of a generator of the chains of a vertex complex *)
let VERTEX_GENERATOR_DEGREE = prove
 (`!K n g. g IN vertex_generators K n /\ &0 <= n
           ==> ?l. l IN K /\ g = Gmsm (Vertices l) /\
                   num_of_int n = LENGTH l - 1`,
  REWRITE_TAC[vertex_generators; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `l:int list` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
  SUBGOAL_THEN `1 <= LENGTH (l:int list)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[INT_OF_NUM_OF_INT; GSYM INT_OF_NUM_SUB] THEN
  ASM_ARITH_TAC);;

let COMPARISON_CHAIN_SINGULAR = prove
 (`!K n x. vertex_complex K /\ &0 <= n /\
           x IN group_carrier (FST (vertex_chains K) n)
           ==> singular_chain (num_of_int n,realization_topology K)
                 (comparison_chain x)`,
  REWRITE_TAC[vertex_chains; FREE_ABELIAN_GROUP; IN_ELIM_THM;
    SUBSET] THEN
  REPEAT STRIP_TAC THEN
    REWRITE_TAC[comparison_chain; singular_chain] THEN
  W(MP_TAC o PART_MATCH lhand FRAG_SUPPORT_FRAG_EXTEND o lhand
    o snd) THEN
  MATCH_MP_TAC(SET_RULE
   `t SUBSET u ==> (s:((num->real)->num->real)->bool) SUBSET t
    ==> s SUBSET u`) THEN
  REWRITE_TAC[UNIONS_SUBSET; FORALL_IN_GSPEC; FRAG_SUPPORT_OF;
              SING_SUBSET] THEN
  X_GEN_TAC `g:generator` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`K:(int list)->bool`; `n:int`; `g:generator`]
    VERTEX_GENERATOR_DEGREE) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:int list` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[GENERATOR_VERTICES; IN] THEN
  ASM_SIMP_TAC[VERTEX_SINGULAR_SIMPLEX]);;

(* a sum by ITLIST with an accumulator *)
let ITLIST_FRAG_ADD_ACC = prove
 (`!(h:B->A frag) l c.
     ITLIST (\i c. frag_add (h i) c) l c =
     frag_add (ITLIST (\i c. frag_add (h i) c) l frag_0) c`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ITLIST] THENL
   [CONV_TAC(EQT_INTRO o FRAG_MODULE); ALL_TAC] THEN
  GEN_TAC THEN FIRST_X_ASSUM(fun th ->
    ONCE_REWRITE_TAC[th]) THEN CONV_TAC(EQT_INTRO o FRAG_MODULE));;

(* a sum by ITLIST over 0, ..., k - 1 is a sum by iterate *)
let ITLIST_LIST_INIT_NUM_FRAG = prove
 (`!(h:int->A frag) k.
     ITLIST (\i c. frag_add (h i) c) (list_init_num k (\i. i)) frag_0 =
     iterate frag_add {i | i < k} (\i. h (&i))`,
  GEN_TAC THEN INDUCT_TAC THEN
  ASM_SIMP_TAC[list_init_num; ITLIST; ITERATE_CLAUSES_NUMSEG_LT;
               MONOIDAL_FRAG_ADD; NEUTRAL_FRAG_ADD; ITLIST_APPEND] THEN
  ONCE_REWRITE_TAC[ITLIST_FRAG_ADD_ACC] THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(EQT_INTRO o FRAG_MODULE));;

(* frag_extend commutes with a sum by ITLIST *)
let FRAG_EXTEND_ITLIST = prove
 (`!(f:A->B frag) (G:C->A frag) l.
     frag_extend f (ITLIST (\i c. frag_add (G i) c) l frag_0) =
     ITLIST (\i c. frag_add (frag_extend f (G i)) c) l frag_0`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[ITLIST; FRAG_EXTEND_0; FRAG_EXTEND_ADD]);;

let COMPARISON_CHAIN_BOUNDARY = prove
 (`!K n x. vertex_complex K /\ &0 <= n /\
           x IN group_carrier (FST (vertex_chains K) n)
           ==> chain_boundary (num_of_int n) (comparison_chain x) =
               comparison_chain (SND (vertex_chains K) n x)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[vertex_chains; FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN
  STRIP_TAC THEN UNDISCH_TAC
    `frag_support x SUBSET vertex_generators K n` THEN
  SPEC_TAC(`x:generator frag`,`x:generator frag`) THEN
  MATCH_MP_TAC FRAG_INDUCTION THEN
  REWRITE_TAC[comparison_chain; FRAG_EXTEND_0; CHAIN_BOUNDARY_0;
              FRAG_EXTEND_SUB; CHAIN_BOUNDARY_SUB] THEN
  CONJ_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  REWRITE_TAC[vertex_generators; IN_ELIM_THM] THEN
  X_GEN_TAC `g:generator` THEN
  DISCH_THEN(X_CHOOSE_THEN `l:int list` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[FRAG_EXTEND_OF; GENERATOR_VERTICES] THEN
  SUBGOAL_THEN `vertex_list l` ASSUME_TAC THENL
   [ASM_MESON_TAC[vertex_complex]; ALL_TAC] THEN
  SUBGOAL_THEN `1 <= LENGTH (l:int list)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `n = &(LENGTH (l:int list) - 1)` SUBST_ALL_TAC THENL
   [ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check
   (fun th -> concl th = `&(LENGTH (l:int list)) = &(LENGTH
     l - 1) + &1`))
  THEN
  REWRITE_TAC[NUM_OF_INT_OF_NUM] THEN
  ASM_REWRITE_TAC[CHAIN_BOUNDARY_OF; vertex_boundary] THEN
  ASM_CASES_TAC `LENGTH (l:int list) - 1 = 0` THEN
    ASM_REWRITE_TAC[] THENL
   [REWRITE_TAC[INT_OF_NUM_LT; ARITH; FRAG_EXTEND_0]; ALL_TAC] THEN
  SUBGOAL_THEN `~(&(LENGTH (l:int list) - 1) < &1)`
    (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[INT_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[FRAG_EXTEND_ITLIST; FRAG_EXTEND_CMUL; FRAG_EXTEND_OF;
              GENERATOR_VERTICES] THEN
  ASM_REWRITE_TAC[list_init; INT_ARITH `~(&n:int < &0)`;
                  NUM_OF_INT_OF_NUM; ITLIST_LIST_INIT_NUM_FRAG] THEN
  SUBGOAL_THEN `{i | i < LENGTH (l:int list)} = 0..LENGTH l - 1`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_NUMSEG; IN_ELIM_THM] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(MATCH_MP ITERATE_EQ MONOIDAL_FRAG_ADD) THEN
  X_GEN_TAC `k:num` THEN REWRITE_TAC[IN_NUMSEG; LE_0] THEN
    DISCH_TAC THEN
  BETA_TAC THEN
  ASM_SIMP_TAC[SIGN_POWER; INT_POS; NUM_OF_INT_OF_NUM] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC SINGULAR_FACE_VERTEX_SIMPLEX THEN ASM_REWRITE_TAC[] THEN
  ASM_ARITH_TAC);;

(* the right cosets of a subgroup lie in the group *)
let RIGHT_COSET_SUBSET_CARRIER = prove
 (`!G h x:A. h subgroup_of G /\ x IN group_carrier G
             ==> right_coset G h x SUBSET group_carrier G`,
  REWRITE_TAC[subgroup_of; right_coset; group_setmul; SUBSET;
              IN_ELIM_THM; IN_SING] THEN
  MESON_TAC[GROUP_MUL]);;

(* a homomorphism that maps n into m induces a homomorphism of the
   quotients, given on representatives chosen by the Hilbert choice *)
let QUOTIENT_MAP_COSET = prove
 (`!G n H m (f:A->B).
     n normal_subgroup_of G /\ m normal_subgroup_of H /\
     group_homomorphism (G,H) f /\ (!x. x IN n ==> f x IN m)
     ==> group_homomorphism (quotient_group G n,quotient_group H m)
           (\x. right_coset H m (f (@z. z IN x))) /\
         !x. x IN group_carrier G
             ==> right_coset H m (f (@z. z IN right_coset G n x)) =
                 right_coset H m (f x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `n subgroup_of (G:A group) /\ m subgroup_of (H:B group)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NORMAL_SUBGROUP_IMP_SUBGROUP]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `b /\ (b ==> a) ==> a /\ b`) THEN CONJ_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    ABBREV_TAC `z = @z:A. z IN right_coset G n x` THEN
    SUBGOAL_THEN `(z:A) IN right_coset G n x` ASSUME_TAC THENL
     [EXPAND_TAC "z" THEN CONV_TAC SELECT_CONV THEN
       EXISTS_TAC `x:A` THEN
      ASM_SIMP_TAC[IN_RIGHT_COSET_SELF];
      ALL_TAC] THEN
    SUBGOAL_THEN `(z:A) IN group_carrier G` ASSUME_TAC THENL
     [ASM_MESON_TAC[RIGHT_COSET_SUBSET_CARRIER; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `right_coset G n (z:A) = right_coset G n x`
      MP_TAC THENL
     [ASM_SIMP_TAC[RIGHT_COSETS_EQ] THEN
      REWRITE_TAC[SET_RULE
        `~DISJOINT (s:A->bool) t <=> ?y. y IN s /\ y IN t`] THEN
      EXISTS_TAC `z:A` THEN ASM_SIMP_TAC[IN_RIGHT_COSET_SELF];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`z:A`; `x:A`] o MATCH_MP
      GROUP_HOMOMORPHISM_DIV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
    SUBGOAL_THEN `(f:A->B) z IN group_carrier H
      /\ f x IN group_carrier H`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[group_homomorphism; SUBSET; FUN_IN_IMAGE];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RIGHT_COSET_EQ];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `quotient_group H (m:B->bool)`;
    `n:A->bool`;
                 `right_coset H (m:B->bool) o (f:A->B)`]
    QUOTIENT_GROUP_UNIVERSAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `H:B group` THEN
      ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RIGHT_COSET];
      REWRITE_TAC[SUBSET; group_kernel; IN_ELIM_THM; o_THM] THEN
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
       [ASM_MESON_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
      ASM_SIMP_TAC[QUOTIENT_GROUP_ID] THEN
      SUBGOAL_THEN `(f:A->B) x IN group_carrier H` ASSUME_TAC THENL
       [ASM_MESON_TAC[group_homomorphism; SUBSET; FUN_IN_IMAGE];
        ASM_SIMP_TAC[RIGHT_COSET_EQ_SUBGROUP]]];
    REWRITE_TAC[o_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:(A->bool)->(B->bool)`
      STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_EQ THEN
    EXISTS_TAC `g:(A->bool)->(B->bool)` THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP; FORALL_IN_GSPEC]]);;

(* the relative boundaries are a normal subgroup of the relative cycles,
   which are a subgroup *)
let RELATIVE_BOUNDARIES_NORMAL_CYCLES = prove
 (`!(C:int->A group) d D n.
     group_complex (C,d) /\ group_subcomplex (C,d) D
     ==> relative_cycles (C,d) D n subgroup_of C n /\
         relative_boundaries (C,
           d) D n SUBSET relative_cycles (C,d) D n /\
         relative_boundaries (C,d) D n normal_subgroup_of
         subgroup_generated (C n) (relative_cycles (C,d) D n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[group_complex; group_subcomplex] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `group_homomorphism (C (n + &1),(C:int->A group) n)
                  (d (n + &1))` ASSUME_TAC THENL
   [MP_TAC(SPEC `n + &1` (ASSUME `!n. group_homomorphism
      ((C:int->A group) n,C (n - &1)) ((d:int->A->A) n)`)) THEN
    REWRITE_TAC[INT_ARITH `(n + &1) - &1 = n`];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y. y IN group_carrier (C (n + &1))
                    ==> (d:int->A->A) n (d (n + &1) y) =
                        group_id (C (n - &1))` ASSUME_TAC THENL
   [GEN_TAC THEN MP_TAC(SPECL [`n + &1`; `y:A`] (ASSUME
     `!n x. x IN group_carrier ((C:int->A group) n)
            ==> (d:int->A->A) (n - &1) (d n x) = group_id (C
              (n - &2))`))
    THEN
    REWRITE_TAC[INT_ARITH `(n + &1) - &1 = n
      /\ (n + &1) - &2 = n - &1`];
    ALL_TAC] THEN
  SUBGOAL_THEN
    `relative_cycles ((C:int->A group),d) D n subgroup_of C n`
  ASSUME_TAC THENL
   [REWRITE_TAC[relative_cycles] THEN
    MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_PREIMAGE THEN
    EXISTS_TAC `(C:int->A group) (n - &1)` THEN ASM_SIMP_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN `relative_boundaries ((C:int->A group),d) D n =
                group_setmul (C n)
                  (group_image (C (n + &1),C n) (d (n + &1))) (D n)`
  ASSUME_TAC THENL
   [REWRITE_TAC[relative_boundaries; group_setmul; group_image] THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `relative_boundaries ((C:int->A group),d) D n SUBSET
                relative_cycles (C,d) D (n:int)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[group_setmul; group_image; relative_cycles; SUBSET;
                    IN_ELIM_THM] THEN
    X_GEN_TAC `z:A` THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `x:A` MP_TAC)) THEN
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2
      (X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) ASSUME_TAC)
        SUBST1_TAC) THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN `(x:A) IN group_carrier (C (n:int)) /\
                  (d:int->A->A) (n + &1) y IN group_carrier (C n)`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[subgroup_of; SUBSET; group_homomorphism;
                    FUN_IN_IMAGE];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN
    MP_TAC(SPEC `n:int` (ASSUME `!n. group_homomorphism
      ((C:int->A group) n,C (n - &1)) ((d:int->A->A) n)`)) THEN
    REWRITE_TAC[group_homomorphism] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL_LID] THEN
    SUBGOAL_THEN `(d:int->A->A) n x IN group_carrier (C (n - &1))`
    ASSUME_TAC THENL [ASM SET_TAC[]; ASM_SIMP_TAC[GROUP_MUL_LID]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP;
    ABELIAN_SUBGROUP_GENERATED] THEN
  MATCH_MP_TAC SUBGROUP_OF_SUBGROUP_GENERATED THEN
  CONJ_TAC THENL [ALL_TAC; ASM_MESON_TAC[]] THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (is_eq o concl)) THEN
  MATCH_MP_TAC SUBGROUP_SETMUL THEN
    ASM_SIMP_TAC[SUBGROUP_GROUP_IMAGE]);;

(* the relative cycles and boundaries of a complex given as a pair *)
let RELATIVE_CYCLES_PAIR = prove
 (`!X (D:int->A->bool) n.
     relative_cycles X D n =
     {x | x IN group_carrier (FST X n) /\ SND X n x IN D (n - &1)}`,
  REPEAT GEN_TAC THEN
  SUBST1_TAC(ISPEC `X:(int->A group)#(int->A->A)` (GSYM PAIR)) THEN
  REWRITE_TAC[relative_cycles]);;

let RELATIVE_BOUNDARIES_PAIR = prove
 (`!X (D:int->A->bool) n.
     relative_boundaries X D n =
     {z | ?y x. y IN group_carrier (FST X (n + &1)) /\ x IN D n /\
                z = group_mul (FST X n) (SND X (n + &1) y) x}`,
  REPEAT GEN_TAC THEN
  SUBST1_TAC(ISPEC `X:(int->A group)#(int->A->A)` (GSYM PAIR)) THEN
  REWRITE_TAC[relative_boundaries]);;

(* the comparison maps relative cycles to singular relative cycles *)
let COMPARISON_RELCYCLE = prove
 (`!K L n z.
     vertex_complex K /\ vertex_complex L /\ L SUBSET K /\ &0 <= n /\
     z IN relative_cycles (vertex_chains K) (vertex_subcomplex L) n
     ==> singular_relcycle
           (num_of_int n,realization_topology K,realization L)
           (comparison_chain z)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[RELATIVE_CYCLES_PAIR; IN_ELIM_THM; vertex_subcomplex] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(X_CHOOSE_THEN `p:num` SUBST_ALL_TAC o
    GEN_REWRITE_RULE I [GSYM INT_OF_NUM_EXISTS]) THEN
  REWRITE_TAC[SINGULAR_RELCYCLE] THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`K:(int list)->bool`; `&p:int`; `z:generator frag`]
      COMPARISON_CHAIN_SINGULAR) THEN
    ASM_REWRITE_TAC[INT_POS; NUM_OF_INT_OF_NUM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REALIZATION_SUBTOPOLOGY; NUM_OF_INT_OF_NUM] THEN
  ASM_CASES_TAC `p = 0` THENL
   [ASM_REWRITE_TAC[chain_boundary; SINGULAR_CHAIN_0]; ALL_TAC] THEN
  MP_TAC(SPECL [`K:(int list)->bool`; `&p:int`; `z:generator frag`]
    COMPARISON_CHAIN_BOUNDARY) THEN
  ASM_REWRITE_TAC[INT_POS; NUM_OF_INT_OF_NUM] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`L:(int list)->bool`; `&p - &1:int`;
                `SND (vertex_chains K) (&p) (z:generator frag)`]
    COMPARISON_CHAIN_SINGULAR) THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[INT_OF_NUM_SUB; INT_OF_NUM_LE;
    ARITH_RULE `~(p = 0) ==> 1 <= p`; NUM_OF_INT_OF_NUM; INT_POS]);;

(* the comparison maps relative boundaries to singular relative
   boundaries *)
let COMPARISON_RELBOUNDARY = prove
 (`!K L n z.
     vertex_complex K /\ vertex_complex L /\ L SUBSET K /\ &0 <= n /\
     z IN relative_boundaries (vertex_chains K) (vertex_subcomplex L) n
     ==> singular_relboundary
           (num_of_int n,realization_topology K,realization L)
           (comparison_chain z)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[RELATIVE_BOUNDARIES_PAIR; IN_ELIM_THM;
    vertex_subcomplex] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC
    (X_CHOOSE_THEN `y:generator frag` (X_CHOOSE_THEN `x:generator frag`
      STRIP_ASSUME_TAC)))))) THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` SUBST_ALL_TAC o
    GEN_REWRITE_RULE I [GSYM INT_OF_NUM_EXISTS]) THEN
  ASM_REWRITE_TAC[singular_relboundary; NUM_OF_INT_OF_NUM; cong;
                  mod_subset] THEN
  EXISTS_TAC `comparison_chain y` THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_OF_NUM_ADD]) THEN
  ASM_SIMP_TAC[REALIZATION_SUBTOPOLOGY] THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`K:(int list)->bool`; `&(p + 1):int`;
                  `y:generator frag`] COMPARISON_CHAIN_SINGULAR) THEN
    ASM_REWRITE_TAC[INT_POS; NUM_OF_INT_OF_NUM];
    ALL_TAC] THEN
  MP_TAC(SPECL [`K:(int list)->bool`; `&(p + 1):int`;
    `y:generator frag`]
    COMPARISON_CHAIN_BOUNDARY) THEN
  ASM_REWRITE_TAC[INT_POS; NUM_OF_INT_OF_NUM] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[vertex_chains; FREE_ABELIAN_GROUP; comparison_chain;
              FRAG_EXTEND_ADD; INT_OF_NUM_ADD] THEN
  REWRITE_TAC[FRAG_MODULE
   `frag_sub a (frag_add a b) = frag_neg
     b:((num->real)->num->real)frag`]
  THEN
  REWRITE_TAC[SINGULAR_CHAIN_NEG; GSYM comparison_chain] THEN
  MP_TAC(SPECL [`L:(int list)->bool`; `&p:int`; `x:generator frag`]
    COMPARISON_CHAIN_SINGULAR) THEN
  ASM_REWRITE_TAC[INT_POS; NUM_OF_INT_OF_NUM]);;

(* relative homology of a complex given as a pair *)
let RELATIVE_COMPLEX_HOMOLOGY_PAIR = prove
 (`!X (D:int->A->bool) n.
     relative_complex_homology X D n =
     quotient_group (subgroup_generated (FST X n)
       (relative_cycles X D n))
                    (relative_boundaries X D n)`,
  REPEAT GEN_TAC THEN
  SUBST1_TAC(ISPEC `X:(int->A group)#(int->A->A)` (GSYM PAIR)) THEN
  REWRITE_TAC[relative_complex_homology]);;

(* (c) the comparison is a well-defined homomorphism *)
let RELATIVE_COMPARISON = prove
 (`!K L n.
     vertex_complex K /\ vertex_complex L /\ L SUBSET K
     ==> group_homomorphism
           (relative_complex_homology (vertex_chains K)
              (vertex_subcomplex L) n,
            relative_homology_group (n,realization_topology K,
              realization L))
           (relative_comparison K L n) /\
         !z. &0 <= n /\
             z IN relative_cycles (vertex_chains K)
               (vertex_subcomplex L) n
             ==> relative_comparison K L n
                   (right_coset (FST (vertex_chains K) n)
                      (relative_boundaries (vertex_chains K)
                         (vertex_subcomplex L) n) z) =
                 homologous_rel
                   (num_of_int n,realization_topology K,realization L)
                   (comparison_chain z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `&0 <= n:int` THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `relative_comparison K L n =
                  (\x. group_id (relative_homology_group
                     (n,realization_topology K,realization L)))`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[FUN_EQ_THM; relative_comparison];
      REWRITE_TAC[GROUP_HOMOMORPHISM_TRIVIAL]]] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `p:num` SUBST_ALL_TAC o
    GEN_REWRITE_RULE I [GSYM INT_OF_NUM_EXISTS]) THEN
  MP_TAC(ISPECL [`FST (vertex_chains K)`; `SND (vertex_chains K)`;
                 `vertex_subcomplex L`; `&p:int`]
    RELATIVE_BOUNDARIES_NORMAL_CYCLES) THEN
  ASM_SIMP_TAC[PAIR; GROUP_COMPLEX_VERTEX_CHAINS;
    GROUP_SUBCOMPLEX_VERTEX]
  THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`subgroup_generated (FST (vertex_chains K) (&p))
       (relative_cycles (vertex_chains K) (vertex_subcomplex L) (&p))`;
    `relative_boundaries (vertex_chains K) (vertex_subcomplex L) (&p)`;
    `relcycle_group (p,realization_topology K,realization L)`;
    `singular_relboundary (p,realization_topology K,realization L)`;
    `comparison_chain`] QUOTIENT_MAP_COSET) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[NORMAL_SUBGROUP_SINGULAR_RELBOUNDARY_RELCYCLE] THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[GROUP_HOMOMORPHISM;
       CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                   RELCYCLE_GROUP; SUBSET;
                   CONJUNCT2(CONJUNCT2(CONJUNCT2 SUBGROUP_GENERATED));
                   FORALL_IN_IMAGE] THEN
      CONJ_TAC THENL
       [REWRITE_TAC[IN] THEN REPEAT STRIP_TAC THEN
        MP_TAC(SPECL [`K:(int list)->bool`; `L:(int list)->bool`;
                      `&p:int`; `x:generator frag`]
                        COMPARISON_RELCYCLE) THEN
        ASM_REWRITE_TAC[INT_POS; NUM_OF_INT_OF_NUM; IN];
        REWRITE_TAC[vertex_chains; FREE_ABELIAN_GROUP; comparison_chain;
                    FRAG_EXTEND_ADD]];
      REWRITE_TAC[IN] THEN REPEAT STRIP_TAC THEN
      MP_TAC(SPECL [`K:(int list)->bool`; `L:(int list)->bool`;
                    `&p:int`; `x:generator frag`]
                      COMPARISON_RELBOUNDARY) THEN
      ASM_REWRITE_TAC[INT_POS; NUM_OF_INT_OF_NUM; IN]];
    ALL_TAC] THEN
  REWRITE_TAC[RIGHT_COSET_SINGULAR_RELBOUNDARY] THEN
  SUBGOAL_THEN
   `relative_comparison K L (&p) =
    (\x. homologous_rel (p,realization_topology K,realization L)
           (comparison_chain (@z. z IN x)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; relative_comparison; INT_POS;
                NUM_OF_INT_OF_NUM];
    ALL_TAC] THEN
  REWRITE_TAC[RELATIVE_COMPLEX_HOMOLOGY_PAIR;
              NONTRIVIAL_RELATIVE_HOMOLOGY_GROUP] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[NUM_OF_INT_OF_NUM] THEN
  X_GEN_TAC `z:generator frag` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:generator frag`) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               RIGHT_COSET_SUBGROUP_GENERATED]);;

(* the empty complex is a vertex complex *)
let VERTEX_COMPLEX_EMPTY = prove
 (`vertex_complex {}`,
  REWRITE_TAC[vertex_complex; FINITE_EMPTY; NOT_IN_EMPTY]);;

(* the chains of the empty complex are the zero subcomplex *)
let VERTEX_SUBCOMPLEX_EMPTY = prove
 (`!K. vertex_subcomplex {} = zero_subcomplex (FST (vertex_chains K))`,
  REWRITE_TAC[FUN_EQ_THM; vertex_subcomplex; zero_subcomplex;
              vertex_chains; FREE_ABELIAN_GROUP; vertex_generators;
              NOT_IN_EMPTY; EXTENSION; IN_ELIM_THM; IN_SING] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; GSYM FRAG_SUPPORT_EQ_EMPTY;
              NOT_IN_EMPTY] THEN
  SET_TAC[]);;

(* the absolute comparison *)
let ABSOLUTE_COMPARISON = prove
 (`!K n. vertex_complex K
         ==> group_homomorphism
               (complex_homology (vertex_chains K) n,
                homology_group (n,realization_topology K))
               (relative_comparison K {} n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`K:(int list)->bool`; `{}:(int list)->bool`; `n:int`]
    RELATIVE_COMPARISON) THEN
  ASM_REWRITE_TAC[VERTEX_COMPLEX_EMPTY; EMPTY_SUBSET; REALIZATION_EMPTY;
                  GSYM homology_group] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`FST (vertex_chains K)`; `SND (vertex_chains K)`;
                 `n:int`] RELATIVE_HOMOLOGY_ZERO) THEN
  ASM_SIMP_TAC[PAIR; GROUP_COMPLEX_VERTEX_CHAINS;
               GSYM VERTEX_SUBCOMPLEX_EMPTY]);;

(* the classes of relative homology are the cosets of the relative
   cycles *)
let RELATIVE_HOMOLOGY_CARRIER = prove
 (`!(C:int->A group) d D n.
     group_complex (C,d) /\ group_subcomplex (C,d) D
     ==> group_carrier (relative_complex_homology (C,d) D n) =
         {right_coset (C n) (relative_boundaries (C,d) D n) z |z|
          z IN relative_cycles (C,d) D n}`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`C:int->A group`; `d:int->A->A`; `D:int->A->bool`;
                 `n:int`] RELATIVE_BOUNDARIES_NORMAL_CYCLES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[relative_complex_homology; QUOTIENT_GROUP;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               RIGHT_COSET_SUBGROUP_GENERATED]);;

(* the inclusion of complexes is a relative chain map *)
let RELATIVE_CHAIN_MAP_INCLUSION = prove
 (`!K L K' L'.
     vertex_complex K /\ vertex_complex L /\ vertex_complex K' /\
     vertex_complex L' /\ L SUBSET K /\ L' SUBSET K' /\ K' SUBSET K /\
     L' SUBSET L
     ==> relative_chain_map (vertex_chains K') (vertex_subcomplex L')
           (vertex_chains K) (vertex_subcomplex L) (\n x. x)`,
  REPEAT STRIP_TAC THEN
  MAP_EVERY (fun t -> SUBST1_TAC(ISPEC t (GSYM PAIR)))
   [`vertex_chains K'`; `vertex_chains K`] THEN
  REWRITE_TAC[relative_chain_map; complex_chain_map; PAIR] THEN
  ASM_SIMP_TAC[GROUP_COMPLEX_VERTEX_CHAINS;
    GROUP_SUBCOMPLEX_VERTEX] THEN
  MP_TAC(SPECL [`K:(int list)->bool`; `K':(int list)->bool`]
    VERTEX_CHAINS_SUBCOMPLEX) THEN
  MP_TAC(SPECL [`L:(int list)->bool`; `L':(int list)->bool`]
    VERTEX_CHAINS_SUBCOMPLEX) THEN
  ASM_SIMP_TAC[vertex_subcomplex; SUBSET] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[] THEN
  REWRITE_TAC[vertex_chains; FREE_ABELIAN_GROUP]);;

(* (d) inclusions *)
let COMPARISON_INCLUSION = prove
 (`!K L K' L' n x.
     vertex_complex K /\ vertex_complex L /\ vertex_complex K' /\
     vertex_complex L' /\ L SUBSET K /\ L' SUBSET K' /\ K' SUBSET K /\
     L' SUBSET L /\
     x IN group_carrier (relative_complex_homology (vertex_chains K')
                           (vertex_subcomplex L') n)
     ==> relative_comparison K L n
           (relative_complex_induced (vertex_chains K')
             (vertex_subcomplex L')
              (vertex_chains K) (vertex_subcomplex L) (\n x. x) n x) =
         hom_induced n (realization_topology K',realization L')
           (realization_topology K,realization L) (\x. x)
           (relative_comparison K' L' n x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `&0 <= n:int` THENL
   [ALL_TAC;
    REWRITE_TAC[relative_comparison] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`n:int`; `realization_topology K'`; `realization L'`;
                   `realization_topology K`; `\x:num->real. x`;
                   `realization L`;
                   `group_id (relative_homology_group
                     (n,realization_topology K',realization L'))`]
      HOM_INDUCED) THEN
    ASM_REWRITE_TAC[relative_homology_group; GSYM INT_NOT_LE] THEN
    REWRITE_TAC[SINGLETON_GROUP; IN_SING] THEN MESON_TAC[]] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `p:num` SUBST_ALL_TAC o
    GEN_REWRITE_RULE I [GSYM INT_OF_NUM_EXISTS]) THEN
  SUBGOAL_THEN
   `?z. z IN relative_cycles (vertex_chains K')
     (vertex_subcomplex L') (&p)
        /\ x = right_coset (FST (vertex_chains K') (&p))
                 (relative_boundaries (vertex_chains K')
                    (vertex_subcomplex L') (&p)) z`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`FST (vertex_chains K')`; `SND (vertex_chains K')`;
                   `vertex_subcomplex L'`; `&p:int`]
      RELATIVE_HOMOLOGY_CARRIER) THEN
    ASM_SIMP_TAC[PAIR; GROUP_COMPLEX_VERTEX_CHAINS;
                 GROUP_SUBCOMPLEX_VERTEX] THEN
    DISCH_THEN(fun th -> UNDISCH_TAC
     `x IN group_carrier (relative_complex_homology (vertex_chains K')
                            (vertex_subcomplex L') (&p))` THEN
      REWRITE_TAC[th]) THEN
    SET_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  MP_TAC(SPECL [`K:(int list)->bool`; `L:(int list)->bool`;
                `K':(int list)->bool`; `L':(int list)->bool`]
    RELATIVE_CHAIN_MAP_INCLUSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`FST (vertex_chains K')`; `SND (vertex_chains K')`;
                 `vertex_subcomplex L'`;
                 `FST (vertex_chains K)`; `SND (vertex_chains K)`;
                 `vertex_subcomplex L`; `\n:int x:generator frag. x`;
                 `&p:int`] RELATIVE_COMPLEX_INDUCED) THEN
  ASM_REWRITE_TAC[PAIR] THEN
  DISCH_THEN(MP_TAC o SPEC `z:generator frag` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `z IN relative_cycles (vertex_chains K) (vertex_subcomplex L) (&p)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `z IN relative_cycles (vertex_chains K')
                   (vertex_subcomplex L') (&p)` THEN
    REWRITE_TAC[RELATIVE_CYCLES_PAIR; IN_ELIM_THM;
      vertex_subcomplex] THEN
    MP_TAC(SPECL [`K:(int list)->bool`; `K':(int list)->bool`]
      VERTEX_CHAINS_SUBCOMPLEX) THEN
    MP_TAC(SPECL [`L:(int list)->bool`; `L':(int list)->bool`]
      VERTEX_CHAINS_SUBCOMPLEX) THEN
    ASM_SIMP_TAC[SUBSET];
    ALL_TAC] THEN
  MP_TAC(SPECL [`K:(int list)->bool`; `L:(int list)->bool`; `&p:int`]
    RELATIVE_COMPARISON) THEN
  MP_TAC(SPECL [`K':(int list)->bool`; `L':(int list)->bool`; `&p:int`]
    RELATIVE_COMPARISON) THEN
  ASM_SIMP_TAC[INT_POS; NUM_OF_INT_OF_NUM] THEN REPEAT DISCH_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) HOM_INDUCED_CHAIN_MAP o
    rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REALIZATION_MONO; IMAGE_ID] THEN CONJ_TAC THENL
     [MP_TAC(SPECL [`K:(int list)->bool`; `K':(int list)->bool`]
        REALIZATION_SUBTOPOLOGY) THEN
      ASM_REWRITE_TAC[] THEN
        DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
      MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
      REWRITE_TAC[CONTINUOUS_MAP_ID];
      MP_TAC(SPECL [`K':(int list)->bool`; `L':(int list)->bool`;
                    `&p:int`; `z:generator frag`]
                      COMPARISON_RELCYCLE) THEN
      ASM_REWRITE_TAC[INT_POS; NUM_OF_INT_OF_NUM]];
    DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC CHAIN_MAP_ID THEN
  EXISTS_TAC `realization_topology K'` THEN
  MP_TAC(SPECL [`K':(int list)->bool`; `&p:int`; `z:generator frag`]
    COMPARISON_CHAIN_SINGULAR) THEN
  ASM_REWRITE_TAC[INT_POS; NUM_OF_INT_OF_NUM] THEN
    DISCH_THEN MATCH_MP_TAC
  THEN UNDISCH_TAC `z IN relative_cycles (vertex_chains K')
                      (vertex_subcomplex L') (&p)` THEN
  SIMP_TAC[RELATIVE_CYCLES_PAIR; IN_ELIM_THM]);;

(* the image of the boundary of a subcomplex is a coset of the
   boundaries of the subcomplex as a complex of its own *)
let CONNECTING_COSET_VERTEX = prove
 (`!K L n w.
     vertex_complex K /\ vertex_complex L /\ L SUBSET K
     ==> right_coset (FST (vertex_chains K) (n - &1))
           (group_image
              (subgroup_generated (FST (vertex_chains K) n)
                 (vertex_subcomplex L n),
               subgroup_generated (FST (vertex_chains K) (n - &1))
                 (vertex_subcomplex L (n - &1)))
              (SND (vertex_chains K) n)) w =
         right_coset (FST (vertex_chains L) (n - &1))
           (relative_boundaries (vertex_chains L) (vertex_subcomplex {})
              (n - &1)) w`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!s. right_coset (FST (vertex_chains K) (n - &1)) s w =
                    right_coset (FST (vertex_chains L) (n - &1)) s w`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[right_coset; group_setmul; vertex_chains;
                FREE_ABELIAN_GROUP];
    AP_THM_TAC THEN AP_TERM_TAC] THEN
  MP_TAC(SPECL [`K:(int list)->bool`; `L:(int list)->bool`]
    GROUP_SUBCOMPLEX_VERTEX) THEN
  ASM_REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[GSYM PAIR] THEN REWRITE_TAC[group_subcomplex] THEN
  DISCH_THEN(MP_TAC o SPEC `n:int` o CONJUNCT1) THEN
  REWRITE_TAC[PAIR] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[group_image; CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  REWRITE_TAC[RELATIVE_BOUNDARIES_PAIR;
              INT_ARITH `(n - &1) + &1:int = n`] THEN
  MP_TAC(SPECL [`K:(int list)->bool`; `L:(int list)->bool`]
    VERTEX_CHAINS_SUBCOMPLEX) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
  REWRITE_TAC[VERTEX_SUBCOMPLEX_EMPTY; zero_subcomplex;
    vertex_subcomplex;
              vertex_chains; FREE_ABELIAN_GROUP; IN_SING] THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
  REWRITE_TAC[RIGHT_EXISTS_AND_THM; UNWIND_THM2;
              FRAG_MODULE `frag_add a frag_0 = a:generator frag`] THEN
  MESON_TAC[]);;

(* (e) connecting maps *)
let COMPARISON_CONNECTING = prove
 (`!K L n x.
     vertex_complex K /\ vertex_complex L /\ L SUBSET K /\
     x IN group_carrier (relative_complex_homology (vertex_chains K)
                           (vertex_subcomplex L) n)
     ==> relative_comparison L {} (n - &1)
           (relative_connecting (vertex_chains K)
             (vertex_subcomplex L) n x) =
         hom_boundary n (realization_topology K,realization L)
           (relative_comparison K L n x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `&1 <= n:int` THENL
   [ALL_TAC;
    ASM_SIMP_TAC[HOM_BOUNDARY_TRIVIAL; relative_comparison;
                 INT_ARITH `~(&1 <= n) ==> n <= &0 /\ ~(&0 <= n - &1)`;
                 relative_homology_group;
                 INT_ARITH `~(&1 <= n) ==> n - &1 < &0`] THEN
    REWRITE_TAC[SINGLETON_GROUP]] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP (INT_ARITH `&1 <= n ==> &0 <= n`)) THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` SUBST_ALL_TAC o
    GEN_REWRITE_RULE I [GSYM INT_OF_NUM_EXISTS]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_OF_NUM_LE]) THEN
  SUBGOAL_THEN
   `?z. z IN relative_cycles (vertex_chains K)
     (vertex_subcomplex L) (&p)
        /\ x = right_coset (FST (vertex_chains K) (&p))
                 (relative_boundaries (vertex_chains K)
                    (vertex_subcomplex L) (&p)) z`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`FST (vertex_chains K)`; `SND (vertex_chains K)`;
                   `vertex_subcomplex L`; `&p:int`]
      RELATIVE_HOMOLOGY_CARRIER) THEN
    ASM_SIMP_TAC[PAIR; GROUP_COMPLEX_VERTEX_CHAINS;
                 GROUP_SUBCOMPLEX_VERTEX] THEN
    DISCH_THEN(fun th -> UNDISCH_TAC
     `x IN group_carrier (relative_complex_homology (vertex_chains K)
                            (vertex_subcomplex L) (&p))` THEN
      REWRITE_TAC[th]) THEN
    SET_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  FIRST_ASSUM(MP_TAC o
    REWRITE_RULE[RELATIVE_CYCLES_PAIR; IN_ELIM_THM;
      vertex_subcomplex]) THEN
  STRIP_TAC THEN
  (* the right side *)
  MP_TAC(SPECL [`K:(int list)->bool`; `L:(int list)->bool`; `&p:int`]
    RELATIVE_COMPARISON) THEN
  ASM_REWRITE_TAC[INT_POS] THEN
  DISCH_THEN(MP_TAC o SPEC `z:generator frag` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[NUM_OF_INT_OF_NUM] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`K:(int list)->bool`; `L:(int list)->bool`; `&p:int`;
                `z:generator frag`] COMPARISON_RELCYCLE) THEN
  ASM_REWRITE_TAC[INT_POS; NUM_OF_INT_OF_NUM] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[HOM_BOUNDARY_CHAIN_BOUNDARY;
    REALIZATION_SUBTOPOLOGY] THEN
  MP_TAC(SPECL [`K:(int list)->bool`; `&p:int`; `z:generator frag`]
    COMPARISON_CHAIN_BOUNDARY) THEN
  ASM_REWRITE_TAC[INT_POS; NUM_OF_INT_OF_NUM] THEN
    DISCH_THEN SUBST1_TAC THEN
  (* the left side *)
  MP_TAC(ISPECL [`FST (vertex_chains K)`; `SND (vertex_chains K)`;
                 `vertex_subcomplex L`;
                   `&p:int`] RELATIVE_CONNECTING) THEN
  ASM_SIMP_TAC[PAIR; GROUP_COMPLEX_VERTEX_CHAINS;
    GROUP_SUBCOMPLEX_VERTEX]
  THEN DISCH_THEN(MP_TAC o SPEC `z:generator frag` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[CONNECTING_COSET_VERTEX] THEN
  SUBGOAL_THEN
   `SND (vertex_chains K) (&p) z IN
    relative_cycles (vertex_chains L) (vertex_subcomplex {}) (&p - &1)`
  ASSUME_TAC THENL
   [REWRITE_TAC[RELATIVE_CYCLES_PAIR; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[VERTEX_SUBCOMPLEX_EMPTY; zero_subcomplex;
      IN_SING] THEN
    MP_TAC(SPECL [`K:(int list)->bool`; `L:(int list)->bool`]
      VERTEX_CHAINS_SUBCOMPLEX) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
    MP_TAC(SPEC `K:(int list)->bool` GROUP_COMPLEX_VERTEX_CHAINS) THEN
    ONCE_REWRITE_TAC[GSYM PAIR] THEN
    ASM_REWRITE_TAC[group_complex; PAIR] THEN
    DISCH_THEN(MP_TAC o SPECL [`&p:int`; `z:generator frag`] o
      CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[INT_ARITH `&p - &1 - &1:int = &p - &2`] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[vertex_chains; FREE_ABELIAN_GROUP];
    ALL_TAC] THEN
  MP_TAC(SPECL [`L:(int list)->bool`; `{}:(int list)->bool`;
                `&p - &1:int`] RELATIVE_COMPARISON) THEN
  ASM_REWRITE_TAC[VERTEX_COMPLEX_EMPTY; EMPTY_SUBSET] THEN
  DISCH_THEN(MP_TAC o SPEC `SND (vertex_chains K) (&p)
    z` o CONJUNCT2) THEN
  ASM_SIMP_TAC[INT_SUB_LE; INT_OF_NUM_LE] THEN
    DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[INT_OF_NUM_SUB; NUM_OF_INT_OF_NUM; REALIZATION_EMPTY]);;
