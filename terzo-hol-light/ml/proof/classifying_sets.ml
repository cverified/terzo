(* ========================================================================= *)
(* The classifying space W-bar G of a simplicial group (blueprint, section   *)
(* "Classifying spaces and Eilenberg-MacLane spaces", subsection "The        *)
(* classifying space"): the lists of W-bar G, the normalization, W-bar G as  *)
(* a valid simplicial set and, for an abelian G, as a valid abelian          *)
(* simplicial group, the universal twisting and the cone (a; b).             *)
(* ========================================================================= *)

needs "proof/nerves.ml";;

(* ------------------------------------------------------------------------- *)
(* Definition "Lists of W-bar G".                                            *)
(* ------------------------------------------------------------------------- *)

(* the set L_n: the lists [g_(n-1); ...; g_0] of n abstract simplices
   where g_i, the element at position i, is an abstract member of the
   simplicial set of G of dimension i *)
let gbar_lists = new_definition
  `gbar_lists g n l <=>
     list_length l = n /\
     ALL (\(i,a). abstract_member (group_simplicial_set g) i a)
       (list_mapi (\k a. (n - &1 - k,a)) l)`;;

(* D_i l for l in L_n: the tail for i = n, and gbar_face_list otherwise *)
let gbar_face = new_definition
  `gbar_face g i n l =
     if i = n then TL l else gbar_face_list g i (n - &1) l`;;

(* S_j l for l in L_n: e_n :: l for j = n, and s_j a :: S_j l' for
   l = a :: l' and j < n *)
let gbar_degeneracy = new_recursive_definition list_RECURSION
  `(gbar_degeneracy g j n [] =
      if j = n then [simplicial_unit g n] else []) /\
   (gbar_degeneracy g j n (CONS a l) =
      if j = n then CONS (simplicial_unit g n) (CONS a l)
      else CONS (degenerate_once j a) (gbar_degeneracy g j
        (n - &1) l))`;;

(* K(l): the decreasing list of the degenerate positions of l in L_n, the
   i with g_i = e_i and i in the degeneracy of g_k for every k > i *)
let gbar_positions = new_definition
  `gbar_positions g n l =
     FILTER (\i. list_nth l (n - &1 - i) = simplicial_unit g i /\
                 (!k. i < k /\ k < n
                      ==> MEM i (degeneracy_indices
                                   (absm_degeneracy
                                      (list_nth l (n - &1 - k))))))
       (list_init n (\k. n - &1 - k))`;;

(* list_mapi_from k f is list_mapi_from 0 with the index shifted by k *)
let LIST_MAPI_FROM_SHIFT = prove
 (`!l k (f:int->A->B).
     list_mapi_from k f l = list_mapi_from (&0) (\j. f (k + j)) l`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[list_mapi_from] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[INT_ADD_RID; CONS_11] THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV)
    [th]) THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (RAND_CONV o ONCE_DEPTH_CONV)
    [th]) THEN
  REWRITE_TAC[INT_ADD_ASSOC; INT_ADD_LID; INT_ADD_RID]);;

(* the elements of a list_mapi_from with the indices n - j *)
let ALL_LIST_MAPI_FROM_DOWN = prove
 (`!l k n (P:int->A->bool).
     ALL (\(i,a). P i a) (list_mapi_from k (\j a. (n - j,a)) l) <=>
     !t. t < LENGTH l ==> P (n - (k + &t)) (EL t l)`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[list_mapi_from; ALL; LENGTH; LT] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM LT] THEN
  ASM_REWRITE_TAC[MESON[num_CASES; LT_SUC; LT_0]
   `(!t. t < SUC n ==> Q t) <=> Q 0 /\ (!t. t < n ==> Q (SUC t))`] THEN
  REWRITE_TAC[EL; HD; TL; INT_ADD_RID; GSYM INT_OF_NUM_SUC] THEN
  REWRITE_TAC[INT_ADD_AC]);;

(* a filter of a filter is the filter of the conjunction *)
let FILTER_FILTER_CONJ = prove
 (`!P Q (l:A list). FILTER P (FILTER Q l) = FILTER (\x. Q x /\ P x) l`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[FILTER] THEN
  ASM_CASES_TAC `(Q:A->bool) h` THEN ASM_REWRITE_TAC[FILTER]);;

(* filters by predicates that agree on the members are equal *)
let FILTER_CONG_MEM = prove
 (`!P Q (l:A list).
     (!x. MEM x l ==> (P x <=> Q x)) ==> FILTER P l = FILTER Q l`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[FILTER; MEM] THEN DISCH_TAC THEN
  SUBGOAL_THEN `FILTER P t = FILTER (Q:A->bool) t` SUBST1_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_MESON_TAC[]);;

(* in a strictly decreasing list, the elements >= i that satisfy P are
   those > i, followed by i if it is one of them *)
let FILTER_DECREASING_SPLIT = prove
 (`!K i P.
     PAIRWISE (\a b. b < a) K
     ==> FILTER (\c. i <= c /\ P c) K =
         APPEND (FILTER (\c. i < c /\ P c) K)
           (if MEM i K /\ P i then [i] else [])`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[FILTER; MEM; APPEND] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[PAIRWISE; GSYM ALL_MEM] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(fun th ->
    MP_TAC(SPECL [`i:int`; `P:int->bool`] th)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_CASES_TAC `i:int < h` THENL
   [ASM_SIMP_TAC[INT_LT_IMP_LE; INT_LT_IMP_NE] THEN
    COND_CASES_TAC THEN REWRITE_TAC[APPEND] THEN
    ASM_MESON_TAC[INT_LT_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `FILTER (\c. i < c /\ P c) t = [] /\
                FILTER (\c. i <= c /\ P c) t = [] /\
                ~MEM (i:int) t \/ i = h`
    MP_TAC THENL
   [ASM_CASES_TAC `i:int = h` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[FILTER_EQ_NIL_ALL; GSYM ALL_MEM] THEN
    ASM_MESON_TAC[INT_LT_TRANS; INT_LET_TRANS; INT_LT_REFL; INT_NOT_LT;
      INT_LT_TOTAL];
    ALL_TAC] THEN
  STRIP_TAC THENL
   [ASM_REWRITE_TAC[APPEND] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[INT_LT_TOTAL; INT_NOT_LE];
    FIRST_X_ASSUM SUBST_ALL_TAC] THEN
  REWRITE_TAC[INT_LE_REFL; INT_LT_REFL] THEN
  SUBGOAL_THEN `FILTER (\c. h < c /\ P c) t = [] /\
                FILTER (\c. h <= c /\ P c) t = []`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
   [REWRITE_TAC[FILTER_EQ_NIL_ALL; GSYM ALL_MEM] THEN
    ASM_MESON_TAC[INT_NOT_LT; INT_NOT_LE; INT_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `~MEM (h:int) t` ASSUME_TAC THENL
   [ASM_MESON_TAC[INT_LT_REFL]; ALL_TAC] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[APPEND]);;

(* L_n by the elements: the element with index t is at position
   n - 1 - t *)
let GBAR_LISTS_EL = prove
 (`!g n l.
     gbar_lists g n l <=>
     list_length l = n /\
     !t. t < LENGTH l
         ==> abstract_member (group_simplicial_set g) (n - &1 - &t)
               (EL t l)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[gbar_lists; list_mapi] THEN
  MP_TAC(ISPECL [`l:abstract_simplex list`; `&0`; `n - &1`;
    `abstract_member (group_simplicial_set g)`]
      ALL_LIST_MAPI_FROM_DOWN) THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[INT_ADD_LID]);;

(* L_0 is the empty list alone, and L_n consists of the a :: l with a
   an abstract member of dimension n - 1 and l in L_(n-1) *)
let GBAR_LISTS_CONS = prove
 (`!g. (!n. gbar_lists g n [] <=> n = &0) /\
       (!n a l. gbar_lists g n (CONS a l) <=>
                &1 <= n /\
                abstract_member (group_simplicial_set g) (n - &1) a /\
                gbar_lists g (n - &1) l)`,
  GEN_TAC THEN REWRITE_TAC[GBAR_LISTS_EL; LENGTH; LT; list_length] THEN
  CONJ_TAC THENL [MESON_TAC[]; ALL_TAC] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM LT] THEN
  REWRITE_TAC[MESON[num_CASES; LT_SUC; LT_0]
   `(!t. t < SUC n ==> Q t) <=> Q 0 /\ (!t. t < n ==> Q (SUC t))`] THEN
  REWRITE_TAC[EL; HD; TL; INT_SUB_RZERO; GSYM INT_OF_NUM_SUC] THEN
  REWRITE_TAC[INT_ARITH `n - &1 - (t + &1):int = (n - &1) -
    &1 - t`] THEN
  EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT(POP_ASSUM MP_TAC) THEN INT_ARITH_TAC);;

(* a list in L_n has length n, and n >= 0 *)
let GBAR_LISTS_LENGTH = prove
 (`!g n l. gbar_lists g n l ==> list_length l = n /\ &0 <= n`,
  REWRITE_TAC[gbar_lists; list_length] THEN MESON_TAC[INT_POS]);;

(* L_n by the positions: the element at position p is list_nth l
   (n - 1 - p) *)
let GBAR_LISTS_NTH = prove
 (`!g n l.
     gbar_lists g n l <=>
     list_length l = n /\
     !p. &0 <= p /\ p < n
         ==> abstract_member (group_simplicial_set g) p
               (list_nth l (n - &1 - p))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GBAR_LISTS_EL] THEN
  ASM_CASES_TAC `list_length (l:abstract_simplex list) = n` THEN
  ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  REWRITE_TAC[list_length; INT_OF_NUM_LT] THEN EQ_TAC THEN
  DISCH_TAC THENL
   [X_GEN_TAC `p:int` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `num_of_int (&(LENGTH
      (l:abstract_simplex
      list)) - &1 - p)`) THEN
    SUBGOAL_THEN `&(num_of_int (&(LENGTH (l:abstract_simplex
      list)) - &1 -
      p)) = &(LENGTH l) - &1 - p` ASSUME_TAC THENL
     [MATCH_MP_TAC INT_OF_NUM_OF_INT THEN ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN ASM_REWRITE_TAC[list_nth] THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[INT_ARITH `n - &1 - (n - &1 - p):int = p`];
    X_GEN_TAC `t:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `&(LENGTH (l:abstract_simplex list)) -
      &1 - &t`) THEN
    REWRITE_TAC[INT_ARITH `n - &1 - (n - &1 - p):int = p`;
      list_nth; NUM_OF_INT_OF_NUM] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    POP_ASSUM MP_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN
    INT_ARITH_TAC]);;

(* the positions [n - 1; ...; 0] of a list of L_n: the list of n + 1
   positions is n followed by those of n *)
let DOWN_POSITIONS_SUC = prove
 (`!n. &0 <= n
       ==> list_init (n + &1) (\k. (n + &1) - &1 - k) =
           CONS n (list_init n (\k. n - &1 - k))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[LIST_INIT_CONS] THEN
  REWRITE_TAC[CONS_11] THEN CONJ_TAC THENL [INT_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC LIST_INIT_EQ THEN INT_ARITH_TAC);;

(* the positions of a list of L_n are strictly decreasing, and they are
   the integers of [0, n) *)
let DOWN_POSITIONS = prove
 (`!n. list_init (&0) (\k. &0 - &1 - k) = [] /\
       PAIRWISE (\a b. b < a) (list_init n (\k. n - &1 - k)) /\
       (!x. MEM x (list_init n (\k. n - &1 - k)) <=> &0 <= x /\ x < n)`,
  GEN_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[LIST_INIT_OF_NUM; list_init_num]; ALL_TAC] THEN
  ASM_CASES_TAC `n:int < &0` THENL
   [ASM_REWRITE_TAC[list_init; PAIRWISE; MEM] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `?N. n = &N` (CHOOSE_THEN SUBST1_TAC) THENL
   [ASM_MESON_TAC[INT_OF_NUM_EXISTS; INT_NOT_LT]; ALL_TAC] THEN
  SPEC_TAC(`N:num`,`N:num`) THEN INDUCT_TAC THENL
   [REWRITE_TAC[LIST_INIT_OF_NUM; list_init_num; PAIRWISE; MEM] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN
  SIMP_TAC[DOWN_POSITIONS_SUC; INT_POS] THEN
  ASM_REWRITE_TAC[PAIRWISE; MEM; GSYM ALL_MEM] THEN
  ASM_MESON_TAC[INT_ARITH `x < &N ==> x < &N + &1`;
    INT_ARITH `x < &N + &1 <=> x = &N \/ x < &N`; INT_POS]);;

(* s_j a is an abstract member of dimension n + 1 *)
let DEGENERATE_ONCE_MEMBER = prove
 (`!X n a j.
     valid_simplicial_set X /\ abstract_member X n a /\
     &0 <= j /\ j <= n
     ==> abstract_member X (n + &1) (degenerate_once j a)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `a:abstract_simplex`]
    ACTION_ELEMENTARY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `j:int` o CONJUNCT1 o CONJUNCT2 o
    CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(SPECL [`n:int`; `j:int`] DEGENERACY_MONOTONE_LIST) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `a:abstract_simplex`;
    `degeneracy_monotone n j`] ACTION_MEMBER) THEN
  ASM_REWRITE_TAC[INT_ARITH `(n + &2) - &1 = n + &1`]);;

(* the faces and the degeneracies of a unit are units *)
let SIMPLICIAL_UNIT_FACE_DEGENERATE = prove
 (`!g n.
     valid_simplicial_group g /\ &0 <= n
     ==> (!i. &1 <= n /\ &0 <= i /\ i <= n
              ==> abstract_face (group_simplicial_set g) i n
                    (simplicial_unit g n) =
                  simplicial_unit g (n - &1)) /\
         (!j. &0 <= j /\ j <= n
              ==> degenerate_once j (simplicial_unit g n) =
                  simplicial_unit g (n + &1))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP
    VALID_SIMPLICIAL_GROUP_LAWS) THEN
  MP_TAC(SPECL [`g:simplicial_group`;
    `n:int`] SIMPLICIAL_UNIT_MEMBER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THENL
   [MP_TAC(SPECL [`g:simplicial_group`; `n:int`; `simplicial_unit g n`;
      `simplicial_unit g n`] SIMPLICIAL_GROUP_FACES_DEGENERACIES) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`group_simplicial_set g`; `n:int`;
    `simplicial_unit g n`]
    ACTION_ELEMENTARY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `j:int` o CONJUNCT1 o CONJUNCT2 o
    CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(SPECL [`n:int`; `j:int`] DEGENERACY_MONOTONE_LIST) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`g:simplicial_group`; `n:int`; `simplicial_unit g n`;
    `simplicial_unit g n`; `degeneracy_monotone n j`]
    SIMPLICIAL_GROUP_ACTION) THEN
  ASM_SIMP_TAC[INT_ARITH `(n + &2) - &1 = n + &1`]);;

(* the equations (eq:gbarface), (eq:gbardeg) and (eq:gbarpos): for an
   abstract member a of dimension n and l in L_n *)
let GBAR_LIST_CLAUSES = prove
 (`!g n a l.
     valid_simplicial_group g /\ &0 <= n /\
     abstract_member (group_simplicial_set g) n a /\ gbar_lists g n l
     ==> gbar_face g (n + &1) (n + &1) (CONS a l) = l /\
         (!i. &0 <= i /\ i < n
              ==> gbar_face g i (n + &1) (CONS a l) =
                  CONS (abstract_face (group_simplicial_set g) i n a)
                    (gbar_face g i n l)) /\
         (!b l'. l = CONS b l'
                 ==> gbar_face g n (n + &1) (CONS a l) =
                     CONS (simplicial_product g (n - &1) b
                             (abstract_face
                               (group_simplicial_set g) n n a))
                       l') /\
         (n = &0 ==> gbar_face g (&0) (&1) [a] = []) /\
         gbar_degeneracy g (n + &1) (n + &1) (CONS a l) =
         CONS (simplicial_unit g (n + &1)) (CONS a l) /\
         (!j. &0 <= j /\ j <= n
              ==> gbar_degeneracy g j (n + &1) (CONS a l) =
                  CONS (degenerate_once j a) (gbar_degeneracy
                    g j n l)) /\
         gbar_positions g (n + &1) (CONS a l) =
         APPEND (if a = simplicial_unit g n then [n] else [])
           (FILTER (\i. MEM i (degeneracy_indices (absm_degeneracy a)))
              (gbar_positions g n l))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GBAR_LISTS_LENGTH) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[gbar_face; TL];
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[gbar_face; INT_ARITH `i < n ==> ~(i = n + &1)`;
      INT_ARITH `i < n
        ==> ~(i = n)`; INT_ARITH `(n + &1) - &1 = n`] THEN
    ASM_SIMP_TAC[gbar_face_list; INT_ARITH `i < n ==> n > i`];
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN `~(n = &0)` ASSUME_TAC THENL
     [UNDISCH_TAC `list_length (CONS (b:abstract_simplex) l') = n` THEN
      REWRITE_TAC[list_length; LENGTH; GSYM INT_OF_NUM_SUC] THEN
      INT_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[gbar_face; INT_ARITH `~(n = n + &1)`;
      INT_ARITH `(n + &1) - &1 = n`; gbar_face_list; INT_GT;
      INT_LT_REFL] THEN
    CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN REWRITE_TAC[];
    DISCH_THEN SUBST_ALL_TAC THEN
    REWRITE_TAC[gbar_face; INT_ARITH `~(&0 = &1)`; INT_SUB_REFL;
      gbar_face_list; INT_GT; INT_LT_REFL];
    REWRITE_TAC[gbar_degeneracy];
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[gbar_degeneracy; INT_ARITH `j <= n ==> ~(j = n + &1)`;
      INT_ARITH `(n + &1) - &1 = n`];
    ALL_TAC] THEN
  REWRITE_TAC[gbar_positions] THEN ASM_SIMP_TAC[DOWN_POSITIONS_SUC] THEN
  REWRITE_TAC[FILTER] THEN BETA_TAC THEN
  REWRITE_TAC[INT_ARITH `(n + &1) - &1 - n:int = &0`;
    LIST_NTH_CONS] THEN
  REWRITE_TAC[INT_ARITH `~(n < k /\ k < n + &1:int)`] THEN
  SUBGOAL_THEN
   `FILTER
      (\i. list_nth (CONS a l) ((n + &1) - &1 - i) = simplicial_unit g i
        /\
           (!k. i < k /\ k < n + &1
                ==> MEM i (degeneracy_indices
                             (absm_degeneracy
                                (list_nth (CONS a l)
                                  ((n + &1) - &1 - k))))))
      (list_init n (\k. n - &1 - k)) =
    FILTER (\i. MEM i (degeneracy_indices (absm_degeneracy a)))
      (gbar_positions g n l)`
    SUBST1_TAC THENL
   [REWRITE_TAC[gbar_positions; FILTER_FILTER_CONJ] THEN
    MATCH_MP_TAC FILTER_CONG_MEM THEN
    REWRITE_TAC[DOWN_POSITIONS] THEN X_GEN_TAC `i:int` THEN
      STRIP_TAC THEN
    BETA_TAC THEN
    SUBGOAL_THEN `!k. i <= k /\ k < n
                      ==> list_nth (CONS (a:abstract_simplex) l)
                            ((n + &1) - &1 - k) =
                          list_nth l (n - &1 - k)`
      ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      REWRITE_TAC[INT_ARITH `(n + &1) - &1 - k:int = (n - &1 - k)
        + &1`] THEN
      MATCH_MP_TAC(CONJUNCT2(SPEC_ALL LIST_NTH_CONS)) THEN
        ASM_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[INT_LE_REFL] THEN
    REWRITE_TAC[GSYM CONJ_ASSOC] THEN AP_TERM_TAC THEN EQ_TAC THENL
     [DISCH_TAC THEN CONJ_TAC THENL
       [X_GEN_TAC `k:int` THEN STRIP_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `k:int`) THEN
        ASM_SIMP_TAC[INT_ARITH `k < n ==> k < n + &1:int`;
          INT_LT_IMP_LE];
        FIRST_X_ASSUM(MP_TAC o SPEC `n:int`) THEN
        ASM_REWRITE_TAC[INT_ARITH `n < n + &1:int`;
          INT_ARITH `(n + &1) - &1 - n:int = &0`; LIST_NTH_CONS]];
      STRIP_TAC THEN X_GEN_TAC `k:int` THEN STRIP_TAC THEN
      ASM_CASES_TAC `k:int = n` THENL
       [ASM_REWRITE_TAC[INT_ARITH `(n + &1) - &1 - n:int = &0`;
          LIST_NTH_CONS];
        ALL_TAC] THEN
      SUBGOAL_THEN `k:int < n` ASSUME_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[INT_LT_IMP_LE]];
    ALL_TAC] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[APPEND; gbar_positions]);;

(* a face of an abstract member is an abstract member *)
let ABSTRACT_FACE_MEMBER = prove
 (`!X n a i.
     valid_simplicial_set X /\ abstract_member X n a /\
     &1 <= n /\ &0 <= i /\ i <= n
     ==> abstract_member X (n - &1) (abstract_face X i n a)`,
  MESON_TAC[ABSTRACT_FACE_AS_ACTION]);;

(* ------------------------------------------------------------------------- *)
(* Lemma "Lists of W-bar G".                                                 *)
(* ------------------------------------------------------------------------- *)

(* (a) D_i l is in L_(n-1) and S_j l in L_(n+1) *)
let GBAR_LISTS_CLOSED = prove
 (`!g n l.
     valid_simplicial_group g /\ gbar_lists g n l
     ==> (!i. &1 <= n /\ &0 <= i /\ i <= n
              ==> gbar_lists g (n - &1) (gbar_face g i n l)) /\
         (!j. &0 <= j /\ j <= n
              ==> gbar_lists g (n + &1) (gbar_degeneracy g j n l))`,
  GEN_TAC THEN ASM_CASES_TAC `valid_simplicial_group g` THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    VALID_SIMPLICIAL_GROUP_LAWS) THEN
  ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[GBAR_LISTS_CONS] THEN GEN_TAC THEN
     DISCH_THEN SUBST1_TAC THEN
    CONJ_TAC THENL [INT_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `j:int` THEN STRIP_TAC THEN
    SUBGOAL_THEN `j:int = &0` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[gbar_degeneracy; GBAR_LISTS_CONS;
      INT_ARITH `(&0 + &1) - &1 = &0`] THEN
    ASM_SIMP_TAC[SIMPLICIAL_UNIT_MEMBER; INT_LE_REFL] THEN
      INT_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `n:int` THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [GBAR_LISTS_CONS] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `?m. n = m + &1` (CHOOSE_THEN SUBST_ALL_TAC) THENL
   [EXISTS_TAC `n - &1` THEN INT_ARITH_TAC; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_ARITH `(m + &1) - &1 = m`]) THEN
  REWRITE_TAC[INT_ARITH `(m + &1) - &1 = m`] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GBAR_LISTS_LENGTH) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `m:int`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`g:simplicial_group`; `m:int`; `h:abstract_simplex`;
    `t:abstract_simplex list`] GBAR_LIST_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THEN
  X_GEN_TAC `i:int` THEN STRIP_TAC THENL
   [ASM_CASES_TAC `i:int = m + &1` THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `i:int < m` THENL
     [ASM_SIMP_TAC[GBAR_LISTS_CONS] THEN
      REPEAT CONJ_TAC THENL
       [ASM_ARITH_TAC;
        MATCH_MP_TAC ABSTRACT_FACE_MEMBER THEN
        ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `i:int = m` SUBST_ALL_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_CASES_TAC `m:int = &0` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      UNDISCH_TAC `gbar_lists g (&0) t` THEN
      SPEC_TAC(`t:abstract_simplex list`,`t:abstract_simplex list`) THEN
      LIST_INDUCT_TAC THEN REWRITE_TAC[GBAR_LISTS_CONS] THENL
       [ALL_TAC; INT_ARITH_TAC] THEN
      ASM_SIMP_TAC[INT_ADD_LID; GBAR_LISTS_CONS];
      ALL_TAC] THEN
    UNDISCH_TAC `gbar_lists g m t` THEN
    UNDISCH_TAC `!b l'. t = CONS b l'
       ==> gbar_face g m (m + &1) (CONS h t) =
           CONS (simplicial_product g (m - &1) b
                   (abstract_face (group_simplicial_set g) m m
                     h)) l'` THEN
    SPEC_TAC(`t:abstract_simplex list`,`t:abstract_simplex list`) THEN
    LIST_INDUCT_TAC THEN REWRITE_TAC[GBAR_LISTS_CONS] THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`h':abstract_simplex`;
      `t':abstract_simplex list`]) THEN
    REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[GBAR_LISTS_CONS] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC ABSTRACT_FACE_MEMBER THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ASM_CASES_TAC `i:int = m + &1` THENL
     [ASM_REWRITE_TAC[GBAR_LISTS_CONS] THEN
      ASM_REWRITE_TAC[INT_ARITH `(m + &1 + &1) - &1 = m + &1`;
        INT_ARITH `(m + &1) - &1 = m`] THEN
      REPEAT CONJ_TAC THEN TRY(ASM_ARITH_TAC) THEN
      MATCH_MP_TAC SIMPLICIAL_UNIT_MEMBER THEN ASM_REWRITE_TAC[] THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `i:int <= m` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[GBAR_LISTS_CONS] THEN
    REWRITE_TAC[INT_ARITH `(m + &1 + &1) - &1 = m + &1`;
      INT_ARITH `(m + &1) - &1 = m`] THEN
    REPEAT CONJ_TAC THENL
     [ASM_ARITH_TAC;
      MATCH_MP_TAC DEGENERATE_ONCE_MEMBER THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]);;

(* INT_ARITH_TAC with the assumptions that are linear arithmetic on
   integer variables (INT_ASM_ARITH_TAC is slow among many others) *)
let INT_ASM_ARITH_TAC =
  let rec is_int_term t =
    (is_var t && type_of t = `:int`) ||
    (try let f,x = dest_comb t in
         (f = `int_of_num` && is_numeral x) ||
         (f = `int_neg` && is_int_term x) ||
         (let g,y = dest_comb f in
          mem (fst(dest_const g)) ["int_add"; "int_sub"; "int_mul"] &&
          is_int_term y && is_int_term x)
     with Failure _ -> false) in
  let rec is_int_formula t =
    (try let f,x = dest_comb t in
         (f = `(~)` && is_int_formula x) ||
         (let g,y = dest_comb f in
          let n = fst(dest_const g) in
          (mem n ["/\\"; "\\/"; "==>"] &&
           is_int_formula y && is_int_formula x) ||
          (mem n ["int_lt"; "int_le"; "int_gt"; "int_ge"] &&
           is_int_term y && is_int_term x) ||
          (n = "=" && type_of y = `:int` &&
           is_int_term y && is_int_term x))
     with Failure _ -> false) in
  ASSUM_LIST(fun ths ->
    MAP_EVERY MP_TAC (filter (is_int_formula o concl) ths)) THEN
  INT_ARITH_TAC;;

(* the equations of GBAR_LIST_CLAUSES for a, l in dimension n, as
   assumptions, after the conditions are proved from the assumptions *)
let GBAR_CLAUSES_TAC n a l =
  MP_TAC(SPECL [`g:simplicial_group`; n; a; l] GBAR_LIST_CLAUSES) THEN
  REWRITE_TAC[INT_ARITH `m - &1 + &1 = m`] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN INT_ASM_ARITH_TAC; STRIP_TAC];;

(* the assumption !b' l'. b :: l = b' :: l' ==> P b' l', specialized
   to P b l *)
let SPEC_CONS_CLAUSE_TAC b l =
  FIRST_X_ASSUM(fun th ->
    let th' = SPECL [b; l] th in
    let a,_ = dest_imp(concl th') in
    let l1,r1 = dest_eq a in
    if l1 = r1 then ASSUME_TAC(MP th' (REFL l1)) else failwith "");;

(* the step of an induction on a list of L_n: n = m + 1, the list is
   h :: t, with the equations of GBAR_LIST_CLAUSES for h and t and the
   induction hypothesis for t in dimension m *)
let GBAR_STEP_TAC =
  X_GEN_TAC `n:int` THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [GBAR_LISTS_CONS] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `?m. n = m + &1` (CHOOSE_THEN SUBST_ALL_TAC) THENL
   [EXISTS_TAC `n - &1` THEN INT_ARITH_TAC; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_ARITH `(m + &1) - &1 = m`]) THEN
  REWRITE_TAC[INT_ARITH `(m + &1) - &1 = m`] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GBAR_LISTS_LENGTH) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `m:int`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`g:simplicial_group`; `m:int`; `h:abstract_simplex`;
    `t:abstract_simplex list`] GBAR_LIST_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC;;

(* the abstract members that are built from abstract members by faces,
   products, degeneracies and units, with the arithmetic from the
   assumptions *)
let GBAR_MEMBER_TAC =
  REPEAT CONJ_TAC THEN
  REPEAT((MATCH_MP_TAC ABSTRACT_FACE_MEMBER ORELSE
          MATCH_MP_TAC SIMPLICIAL_PRODUCT_MEMBER ORELSE
          MATCH_MP_TAC DEGENERATE_ONCE_MEMBER ORELSE
          MATCH_MP_TAC SIMPLICIAL_UNIT_MEMBER) THEN
         ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC) THEN
  ASM_REWRITE_TAC[] THEN INT_ASM_ARITH_TAC;;

(* a list of L_n with n >= 1 is b :: l' with b of dimension n - 1 and
   l' in L_(n-1) *)
let GBAR_LISTS_CONS_CASES = prove
 (`!g n l.
     gbar_lists g n l /\ &1 <= n
     ==> ?b l'. l = CONS b l' /\
                abstract_member (group_simplicial_set g) (n - &1) b /\
                gbar_lists g (n - &1) l'`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[GBAR_LISTS_CONS] THENL [INT_ARITH_TAC; MESON_TAC[]]);;

(* (b), first part: D_i D_j l = D_(j-1) D_i l *)
let GBAR_FACE_FACE = prove
 (`!g n l.
     valid_simplicial_group g /\ gbar_lists g n l
     ==> !i j. &2 <= n /\ &0 <= i /\ i < j /\ j <= n
               ==> gbar_face g i (n - &1) (gbar_face g j n l) =
                   gbar_face g (j - &1) (n - &1) (gbar_face g i n l)`,
  GEN_TAC THEN ASM_CASES_TAC `valid_simplicial_group g` THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP
    VALID_SIMPLICIAL_GROUP_LAWS) THEN
  ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[GBAR_LISTS_CONS] THEN INT_ARITH_TAC; ALL_TAC] THEN
  GBAR_STEP_TAC THEN
  MAP_EVERY X_GEN_TAC [`i:int`; `j:int`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= m` ASSUME_TAC THENL
    [INT_ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `j:int < m` THENL
   [(* j < m: the induction hypothesis *)
    SUBGOAL_THEN `&2 <= m /\ &0 <= j /\ j <= m /\ i < m /\ i < m - &1 /\
                  &0 <= j - &1 /\ j - &1 < m - &1 /\ &0 <= m - &1`
      STRIP_ASSUME_TAC THENL [INT_ASM_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`i:int`; `j:int`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`g:simplicial_group`; `m:int`;
      `t:abstract_simplex list`]
      GBAR_LISTS_CLOSED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    SUBGOAL_THEN
     `abstract_member (group_simplicial_set g) (m - &1)
        (abstract_face (group_simplicial_set g) j m h) /\
      abstract_member (group_simplicial_set g) (m - &1)
        (abstract_face (group_simplicial_set g) i m h) /\
      gbar_lists g (m - &1) (gbar_face g j m t) /\
      gbar_lists g (m - &1) (gbar_face g i m t)`
      STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [GBAR_MEMBER_TAC; GBAR_MEMBER_TAC;
        FIRST_X_ASSUM MATCH_MP_TAC THEN INT_ASM_ARITH_TAC;
        FIRST_X_ASSUM MATCH_MP_TAC THEN INT_ASM_ARITH_TAC];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    GBAR_CLAUSES_TAC `m - &1` `abstract_face
      (group_simplicial_set g) j m h`
      `gbar_face g j m t` THEN
    GBAR_CLAUSES_TAC `m - &1` `abstract_face
      (group_simplicial_set g) i m h`
      `gbar_face g i m t` THEN
    ASM_SIMP_TAC[CONS_11] THEN
    MATCH_MP_TAC ABSTRACT_FACE_FACE_IDENTITY THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`g:simplicial_group`; `m:int`;
    `t:abstract_simplex list`]
    GBAR_LISTS_CONS_CASES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `b:abstract_simplex`
    (X_CHOOSE_THEN `t':abstract_simplex list` STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  GBAR_CLAUSES_TAC `m - &1` `b:abstract_simplex`
    `t':abstract_simplex list`
  THEN
    SPEC_CONS_CLAUSE_TAC `b:abstract_simplex` `t':abstract_simplex list`
  THEN
  SUBGOAL_THEN
   `abstract_member (group_simplicial_set g) (m - &1)
      (simplicial_product g (m - &1) b
         (abstract_face (group_simplicial_set g) m m h))`
    ASSUME_TAC THENL [GBAR_MEMBER_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `j:int = m + &1` THENL
   [(* j = n *)
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    ASM_REWRITE_TAC[INT_ARITH `(m + &1) - &1 = m`] THEN
    ASM_CASES_TAC `i:int < m` THENL
     [SUBGOAL_THEN `abstract_member (group_simplicial_set g) (m - &1)
                      (abstract_face (group_simplicial_set g) i m h) /\
                    gbar_lists g (m - &1) (gbar_face g i m (CONS b t'))`
        STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [GBAR_MEMBER_TAC;
          MP_TAC(SPECL [`g:simplicial_group`; `m:int`;
            `CONS (b:abstract_simplex) t'`] GBAR_LISTS_CLOSED) THEN
          ASM_REWRITE_TAC[] THEN
            DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
          INT_ASM_ARITH_TAC];
        ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN
      GBAR_CLAUSES_TAC `m - &1`
        `abstract_face (group_simplicial_set g) i m h`
        `gbar_face g i m (CONS b t')` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `i:int = m` SUBST_ALL_TAC THENL
     [INT_ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[gbar_face; TL];
    ALL_TAC] THEN
  SUBGOAL_THEN `j:int = m` SUBST_ALL_TAC THENL
   [INT_ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `i:int = m - &1` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    ASM_CASES_TAC `m:int = &1` THENL
     [(* j = n - 1 = 1, i = 0 *)
      FIRST_X_ASSUM SUBST_ALL_TAC THEN
      RULE_ASSUM_TAC(REWRITE_RULE[INT_SUB_REFL]) THEN
      REWRITE_TAC[INT_SUB_REFL] THEN
      SUBGOAL_THEN `t':abstract_simplex list = []` SUBST_ALL_TAC THENL
       [UNDISCH_TAC `gbar_lists g (&0) t'` THEN
        STRUCT_CASES_TAC(ISPEC `t':abstract_simplex list`
          list_CASES) THEN
        REWRITE_TAC[GBAR_LISTS_CONS] THEN INT_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `abstract_member (group_simplicial_set g) (&0)
                      (abstract_face (group_simplicial_set g)
                        (&0) (&1) h)`
        ASSUME_TAC THENL
       [MP_TAC(SPECL [`group_simplicial_set g`; `&1`;
         `h:abstract_simplex`;
          `&0`] ABSTRACT_FACE_MEMBER) THEN
        ASM_REWRITE_TAC[INT_SUB_REFL] THEN DISCH_THEN MATCH_MP_TAC THEN
        INT_ARITH_TAC;
        ALL_TAC] THEN
      MP_TAC(SPECL [`g:simplicial_group`; `&0`;
        `abstract_face (group_simplicial_set g) (&0) (&1) h`;
        `[]:abstract_simplex list`] GBAR_LIST_CLAUSES) THEN
      MP_TAC(SPECL [`g:simplicial_group`; `&0`;
        `simplicial_product g (&0) b
           (abstract_face (group_simplicial_set g) (&1) (&1) h)`;
        `[]:abstract_simplex list`] GBAR_LIST_CLAUSES) THEN
      ASM_REWRITE_TAC[GBAR_LISTS_CONS; INT_LE_REFL] THEN
      REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[INT_LE_REFL; INT_ARITH `&0 < &1`];
      ALL_TAC] THEN
    (* j = n - 1, i = n - 2, n >= 3 *)
    SUBGOAL_THEN `&2 <= m /\ &1 <= m - &1 /\ &0 <= m - &1 /\ m - &1 < m`
      STRIP_ASSUME_TAC THENL [INT_ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`g:simplicial_group`; `m - &1`;
      `t':abstract_simplex list`]
      GBAR_LISTS_CONS_CASES) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `c:abstract_simplex`
      (X_CHOOSE_THEN `t'':abstract_simplex list` STRIP_ASSUME_TAC)) THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SPEC_CONS_CLAUSE_TAC `c:abstract_simplex`
      `t'':abstract_simplex list`
    THEN
    SUBGOAL_THEN
     `abstract_member (group_simplicial_set g) (m - &1)
        (abstract_face (group_simplicial_set g) (m - &1) m h) /\
      abstract_member (group_simplicial_set g) (m - &1 - &1)
        (simplicial_product g (m - &1 - &1) c
          (abstract_face (group_simplicial_set g) (m - &1) (m - &1) b))
            /\
      gbar_lists g (m - &1)
        (CONS (simplicial_product g (m - &1 - &1) c
                (abstract_face (group_simplicial_set g)
                  (m - &1) (m - &1)
                   b)) t'')`
      STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [GBAR_MEMBER_TAC; ALL_TAC] THEN
      CONJ_TAC THENL [GBAR_MEMBER_TAC; ALL_TAC] THEN
      ASM_REWRITE_TAC[GBAR_LISTS_CONS] THEN GBAR_MEMBER_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    GBAR_CLAUSES_TAC `m - &1`
      `simplicial_product g (m - &1) b
         (abstract_face (group_simplicial_set g) m m h)`
      `CONS (c:abstract_simplex) t''` THEN
    SPEC_CONS_CLAUSE_TAC `c:abstract_simplex`
      `t'':abstract_simplex list`
    THEN
    GBAR_CLAUSES_TAC `m - &1`
      `abstract_face (group_simplicial_set g) (m - &1) m h`
      `CONS (simplicial_product g (m - &1 - &1) c
              (abstract_face (group_simplicial_set g) (m - &1) (m - &1)
                 b)) t''` THEN
    SPEC_CONS_CLAUSE_TAC
      `simplicial_product g (m - &1 - &1) c
         (abstract_face (group_simplicial_set g) (m - &1) (m - &1) b)`
      `t'':abstract_simplex list` THEN
    ASM_REWRITE_TAC[CONS_11] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
      VALID_SIMPLICIAL_GROUP_LAWS) THEN
    SUBGOAL_THEN
     `abstract_member (group_simplicial_set g) (m - &1)
        (abstract_face (group_simplicial_set g) m m h) /\
      abstract_member (group_simplicial_set g) (m - &1 - &1)
        (abstract_face (group_simplicial_set g) (m - &1) (m - &1) b) /\
      abstract_member (group_simplicial_set g) (m - &1 - &1)
        (abstract_face (group_simplicial_set g) (m - &1) (m - &1)
           (abstract_face (group_simplicial_set g) (m - &1) m h))`
      STRIP_ASSUME_TAC THENL [GBAR_MEMBER_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[INT_LE_REFL] THEN
    MP_TAC(SPECL [`group_simplicial_set g`; `m:int`;
      `h:abstract_simplex`;
      `m - &1`; `m:int`] ABSTRACT_FACE_FACE_IDENTITY) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN
      INT_ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* j = n - 1, i < n - 2 *)
  SUBGOAL_THEN `&2 <= m /\ &1 <= m - &1 /\ i < m - &1 /\ i < m`
    STRIP_ASSUME_TAC THENL [INT_ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `abstract_member (group_simplicial_set g) (m - &1)
      (abstract_face (group_simplicial_set g) i m h) /\
    abstract_member (group_simplicial_set g) (m - &1 - &1)
      (abstract_face (group_simplicial_set g) i (m - &1) b) /\
    gbar_lists g (m - &1 - &1) (gbar_face g i (m - &1) t')`
    STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [GBAR_MEMBER_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [GBAR_MEMBER_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`g:simplicial_group`; `m - &1`;
      `t':abstract_simplex list`]
      GBAR_LISTS_CLOSED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
    INT_ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `gbar_lists g (m - &1)
      (CONS (abstract_face (group_simplicial_set g) i (m - &1) b)
         (gbar_face g i (m - &1) t'))`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[GBAR_LISTS_CONS]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  GBAR_CLAUSES_TAC `m - &1`
    `simplicial_product g (m - &1) b
       (abstract_face (group_simplicial_set g) m m h)`
    `t':abstract_simplex list` THEN
  GBAR_CLAUSES_TAC `m - &1`
    `abstract_face (group_simplicial_set g) i m h`
    `CONS (abstract_face (group_simplicial_set g) i (m - &1) b)
       (gbar_face g i (m - &1) t')` THEN
  SPEC_CONS_CLAUSE_TAC
    `abstract_face (group_simplicial_set g) i (m - &1) b`
    `gbar_face g i (m - &1) t'` THEN
  ASM_SIMP_TAC[CONS_11] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    VALID_SIMPLICIAL_GROUP_LAWS) THEN
  SUBGOAL_THEN
   `abstract_member (group_simplicial_set g) (m - &1)
      (abstract_face (group_simplicial_set g) m m h)`
    ASSUME_TAC THENL [GBAR_MEMBER_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[INT_LT_IMP_LE] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC ABSTRACT_FACE_FACE_IDENTITY THEN ASM_REWRITE_TAC[] THEN
  INT_ASM_ARITH_TAC);;

(* FACES_OF_DEGENERACY in a valid simplicial set *)
let FACES_OF_DEGENERACY_VALID = prove
 (`!X n a i j.
     valid_simplicial_set X /\ abstract_member X n a /\
     &0 <= j /\ j <= n /\ &0 <= i /\ i <= n + &1
     ==> abstract_face X i (n + &1) (degenerate_once j a) =
         (if i < j then degenerate_once (j - &1) (abstract_face X i n a)
          else if i = j \/ i = j + &1 then a
          else degenerate_once j (abstract_face X (i - &1) n a))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FACES_OF_DEGENERACY THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[VALID_SIMPLICIAL_SET_ALT]);;

(* S_n l = e_n :: l for every list l *)
let GBAR_DEGENERACY_TOP = prove
 (`!g n l. gbar_degeneracy g n n l = CONS (simplicial_unit g n) l`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[gbar_degeneracy]);;

(* the assumption !b' l'. x = b' :: l' ==> P b' l', specialized to
   P b l, where x = b :: l by ASM_SIMP_TAC *)
let SPEC_CONS_CLAUSE_ASM_TAC b l =
  FIRST_X_ASSUM(fun th ->
    let th' = SPECL [b; l] th in
    let a,_ = dest_imp(concl th') in
    let _ = dest_eq a in
    MP_TAC th' THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN NO_TAC; DISCH_TAC]);;

(* (b), second part: the faces of S_j l *)
let GBAR_FACE_DEGENERACY = prove
 (`!g n l.
     valid_simplicial_group g /\ gbar_lists g n l
     ==> !i j. &0 <= j /\ j <= n /\ &0 <= i /\ i <= n + &1
               ==> gbar_face g i (n + &1) (gbar_degeneracy g j n l) =
                   (if i < j
                    then gbar_degeneracy g (j - &1) (n - &1)
                           (gbar_face g i n l)
                    else if i = j \/ i = j + &1 then l
                    else gbar_degeneracy g j (n - &1)
                           (gbar_face g (i - &1) n l))`,
  GEN_TAC THEN ASM_CASES_TAC `valid_simplicial_group g` THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP
    VALID_SIMPLICIAL_GROUP_LAWS) THEN
  ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[GBAR_LISTS_CONS] THEN GEN_TAC THEN
    DISCH_THEN SUBST1_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `j:int = &0 /\ ~(i < &0)`
      STRIP_ASSUME_TAC THENL [INT_ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `i:int = &0 \/ i = &0 + &1`
      ASSUME_TAC THENL [INT_ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[GBAR_DEGENERACY_TOP] THEN
    SUBGOAL_THEN `abstract_member (group_simplicial_set g) (&0)
                    (simplicial_unit g (&0))` ASSUME_TAC THENL
     [MATCH_MP_TAC SIMPLICIAL_UNIT_MEMBER THEN
       ASM_REWRITE_TAC[INT_LE_REFL];
      ALL_TAC] THEN
    MP_TAC(SPECL [`g:simplicial_group`; `&0`; `simplicial_unit g (&0)`;
      `[]:abstract_simplex list`] GBAR_LIST_CLAUSES) THEN
    ASM_REWRITE_TAC[GBAR_LISTS_CONS; INT_LE_REFL; INT_ADD_LID] THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THEN
    ASM_REWRITE_TAC[INT_ADD_LID];
    ALL_TAC] THEN
  GBAR_STEP_TAC THEN
  MAP_EVERY X_GEN_TAC [`i:int`; `j:int`] THEN STRIP_TAC THEN
  REWRITE_TAC[INT_ARITH `((m + &1) + &1) - &1 = m + &1`] THEN
  SUBGOAL_THEN `gbar_lists g (m + &1) (CONS h t)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GBAR_LISTS_CONS; INT_ARITH `(m + &1) - &1 = m`] THEN
    INT_ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `j:int = m + &1` THENL
   [(* S_n l = e_n :: l *)
    FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `abstract_member (group_simplicial_set g) (m + &1)
                    (simplicial_unit g (m + &1))` ASSUME_TAC THENL
     [GBAR_MEMBER_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`g:simplicial_group`; `m + &1`;
      `simplicial_unit g (m + &1)`; `CONS (h:abstract_simplex) t`]
      GBAR_LIST_CLAUSES) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN INT_ASM_ARITH_TAC; STRIP_TAC] THEN
    SPEC_CONS_CLAUSE_TAC `h:abstract_simplex` `t:abstract_simplex list`
    THEN
    ASM_CASES_TAC `i:int = (m + &1) + &1` THENL
     [ASM_REWRITE_TAC[INT_ARITH `~((m + &1) + &1 < m + &1)`];
      ALL_TAC] THEN
    ASM_CASES_TAC `i:int = m + &1` THENL
     [ASM_REWRITE_TAC[INT_LT_REFL; CONS_11;
       INT_ARITH `(m + &1) - &1 = m`]
      THEN
      MP_TAC(SPECL [`g:simplicial_group`; `m + &1`]
        SIMPLICIAL_UNIT_FACE_DEGENERATE) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN INT_ASM_ARITH_TAC; ALL_TAC]
      THEN DISCH_THEN(MP_TAC o SPEC `m + &1` o CONJUNCT1) THEN
      ANTS_TAC THENL [INT_ASM_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[INT_ARITH `(m + &1) - &1 = m`] THEN
      DISCH_THEN SUBST1_TAC THEN
      MP_TAC(SPECL [`g:simplicial_group`; `m:int`; `h:abstract_simplex`]
        SIMPLICIAL_GROUP_UNIT_INVERSE) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `i < m + &1 /\ &0 <= i` STRIP_ASSUME_TAC THENL
     [INT_ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[GBAR_DEGENERACY_TOP;
      INT_ARITH `(m + &1) - &1 = m`] THEN
    MP_TAC(SPECL [`g:simplicial_group`; `m + &1`]
      SIMPLICIAL_UNIT_FACE_DEGENERATE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN INT_ASM_ARITH_TAC; ALL_TAC]
    THEN DISCH_THEN(MP_TAC o SPEC `i:int` o CONJUNCT1) THEN
    ANTS_TAC THENL [INT_ASM_ARITH_TAC; ALL_TAC] THEN
    SIMP_TAC[INT_ARITH `(m + &1) - &1 = m`];
    ALL_TAC] THEN
  (* S_j (h :: t) = s_j h :: S_j t *)
  SUBGOAL_THEN `j <= m` ASSUME_TAC THENL
    [INT_ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(SPECL [`g:simplicial_group`; `m:int`;
    `t:abstract_simplex list`]
    GBAR_LISTS_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `abstract_member (group_simplicial_set g) (m + &1)
      (degenerate_once j h) /\
    gbar_lists g (m + &1) (gbar_degeneracy g j m t)`
    STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [GBAR_MEMBER_TAC; ASM_SIMP_TAC[]]; ALL_TAC] THEN
  MP_TAC(SPECL [`g:simplicial_group`; `m + &1`; `degenerate_once j h`;
    `gbar_degeneracy g j m t`] GBAR_LIST_CLAUSES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN INT_ASM_ARITH_TAC; STRIP_TAC] THEN
  ASM_CASES_TAC `i:int = (m + &1) + &1` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN `~((m + &1) + &1 < j) /\
                  ~((m + &1) + &1 = j \/ (m + &1) + &1 = j + &1)`
      STRIP_ASSUME_TAC THENL [INT_ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[INT_ARITH `((m + &1) + &1) - &1 = m + &1`];
    ALL_TAC] THEN
  ASM_CASES_TAC `i:int = m + &1` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN `~(m + &1 < j)` ASSUME_TAC THENL
     [INT_ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `j:int = m` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      REWRITE_TAC[GBAR_DEGENERACY_TOP] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`simplicial_unit g m`;
        `t:abstract_simplex list`] o check (fun th ->
          can (SPECL [`simplicial_unit g m`;
            `t:abstract_simplex list`]) th
          && is_imp(concl(SPECL [`simplicial_unit g m`;
               `t:abstract_simplex list`] th)))) THEN
      REWRITE_TAC[GBAR_DEGENERACY_TOP] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[CONS_11] THEN
      MP_TAC(SPECL [`group_simplicial_set g`; `m:int`;
        `h:abstract_simplex`;
        `m + &1`; `m:int`] FACES_OF_DEGENERACY_VALID) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN
        INT_ASM_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[INT_LT_REFL; INT_ARITH `~(m + &1 < m)`] THEN
      DISCH_THEN SUBST1_TAC THEN
      MP_TAC(SPECL [`g:simplicial_group`; `m:int`; `h:abstract_simplex`]
        SIMPLICIAL_GROUP_UNIT_INVERSE) THEN
      ASM_SIMP_TAC[INT_ARITH `(m + &1) - &1 = m`];
      ALL_TAC] THEN
    (* j < m: h :: b :: t' *)
    SUBGOAL_THEN `j < m /\ &1 <= m /\ j <= m - &1 /\
                  ~(m + &1 = j \/ m + &1 = j + &1)`
      STRIP_ASSUME_TAC THENL [INT_ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`g:simplicial_group`; `m:int`;
      `t:abstract_simplex list`]
      GBAR_LISTS_CONS_CASES) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `b:abstract_simplex`
      (X_CHOOSE_THEN `t':abstract_simplex list` STRIP_ASSUME_TAC)) THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SPEC_CONS_CLAUSE_TAC `b:abstract_simplex` `t':abstract_simplex list`
    THEN
    GBAR_CLAUSES_TAC `m - &1` `b:abstract_simplex`
      `t':abstract_simplex list` THEN
    REWRITE_TAC[INT_ARITH `(m + &1) - &1 = m`] THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `abstract_member (group_simplicial_set g) (m - &1)
        (simplicial_product g (m - &1) b
           (abstract_face (group_simplicial_set g) m m h))`
      ASSUME_TAC THENL [GBAR_MEMBER_TAC; ALL_TAC] THEN
    GBAR_CLAUSES_TAC `m - &1`
      `simplicial_product g (m - &1) b
         (abstract_face (group_simplicial_set g) m m h)`
      `t':abstract_simplex list` THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `gbar_degeneracy g j m (CONS b t') =
      CONS (degenerate_once j b) (gbar_degeneracy g j (m - &1) t')`
      (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th])
    THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SPEC_CONS_CLAUSE_TAC `degenerate_once j b`
      `gbar_degeneracy g j (m - &1) t'` THEN
    SUBGOAL_THEN `~(m + &1 = j + &1)` ASSUME_TAC THENL
     [INT_ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[CONS_11; INT_ARITH `(m + &1) - &1 = m`] THEN
    MP_TAC(SPECL [`group_simplicial_set g`; `m:int`;
      `h:abstract_simplex`;
      `m + &1`; `j:int`] FACES_OF_DEGENERACY_VALID) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN
      INT_ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[INT_ARITH `(m + &1) - &1 = m`] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(SPECL [`g:simplicial_group`]
      VALID_SIMPLICIAL_GROUP_LAWS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`m - &1`; `b:abstract_simplex`;
      `abstract_face (group_simplicial_set g) m m h`; `j:int`] o
      last o CONJUNCTS) THEN
    REWRITE_TAC[INT_ARITH `m - &1 + &1 = m`] THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN GBAR_MEMBER_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  (* the faces i <= n - 1 *)
  SUBGOAL_THEN `i < m + &1 /\ i <= m` STRIP_ASSUME_TAC THENL
   [INT_ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i:int`; `j:int`]) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [INT_ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPECL [`group_simplicial_set g`; `m:int`; `h:abstract_simplex`;
    `i:int`; `j:int`] FACES_OF_DEGENERACY_VALID) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN
    INT_ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_CASES_TAC `i:int < j` THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `i < m /\ &1 <= m /\ &0 <= j - &1 /\ j - &1 <= m - &1`
      STRIP_ASSUME_TAC THENL [INT_ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `abstract_member (group_simplicial_set g) (m - &1)
        (abstract_face (group_simplicial_set g) i m h) /\
      gbar_lists g (m - &1) (gbar_face g i m t)`
      STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [GBAR_MEMBER_TAC; FIRST_X_ASSUM MATCH_MP_TAC THEN
         INT_ASM_ARITH_TAC];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    GBAR_CLAUSES_TAC `m - &1` `abstract_face
      (group_simplicial_set g) i m h`
      `gbar_face g i m t` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `i:int = j \/ i = j + &1` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `i - &1 < m /\ &1 <= m /\ &0 <= i - &1 /\ j <= m - &1`
    STRIP_ASSUME_TAC THENL [INT_ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `abstract_member (group_simplicial_set g) (m - &1)
      (abstract_face (group_simplicial_set g) (i - &1) m h) /\
    gbar_lists g (m - &1) (gbar_face g (i - &1) m t)`
    STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [GBAR_MEMBER_TAC; FIRST_X_ASSUM MATCH_MP_TAC THEN
       INT_ASM_ARITH_TAC];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  GBAR_CLAUSES_TAC `m - &1`
    `abstract_face (group_simplicial_set g) (i - &1) m h`
    `gbar_face g (i - &1) m t` THEN
  ASM_SIMP_TAC[]);;

(* (b), third part: S_i S_j l = S_(j+1) S_i l *)
let GBAR_DEGENERACY_DEGENERACY = prove
 (`!g n l.
     valid_simplicial_group g /\ gbar_lists g n l
     ==> !i j. &0 <= i /\ i <= j /\ j <= n
               ==> gbar_degeneracy g i (n + &1)
                     (gbar_degeneracy g j n l) =
                   gbar_degeneracy g (j + &1) (n + &1)
                     (gbar_degeneracy g i n l)`,
  GEN_TAC THEN ASM_CASES_TAC `valid_simplicial_group g` THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP
    VALID_SIMPLICIAL_GROUP_LAWS) THEN
  ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[GBAR_LISTS_CONS] THEN GEN_TAC THEN
    DISCH_THEN SUBST1_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `i:int = &0 /\ j:int = &0` (CONJUNCTS_THEN
      SUBST_ALL_TAC)
    THENL [INT_ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[GBAR_DEGENERACY_TOP; INT_ADD_LID] THEN
    SUBGOAL_THEN `abstract_member (group_simplicial_set g) (&0)
                    (simplicial_unit g (&0))` ASSUME_TAC THENL
     [MATCH_MP_TAC SIMPLICIAL_UNIT_MEMBER THEN
       ASM_REWRITE_TAC[INT_LE_REFL];
      ALL_TAC] THEN
    MP_TAC(SPECL [`g:simplicial_group`; `&0`; `simplicial_unit g (&0)`;
      `[]:abstract_simplex list`] GBAR_LIST_CLAUSES) THEN
    ASM_REWRITE_TAC[GBAR_LISTS_CONS; INT_LE_REFL; INT_ADD_LID] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[INT_LE_REFL; GBAR_DEGENERACY_TOP] THEN
    MP_TAC(SPECL [`g:simplicial_group`; `&0`]
      SIMPLICIAL_UNIT_FACE_DEGENERATE) THEN
    ASM_SIMP_TAC[INT_LE_REFL; INT_ADD_LID];
    ALL_TAC] THEN
  GBAR_STEP_TAC THEN
  MAP_EVERY X_GEN_TAC [`i:int`; `j:int`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `gbar_lists g (m + &1) (CONS h t)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GBAR_LISTS_CONS; INT_ARITH `(m + &1) - &1 = m`] THEN
    INT_ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `j:int = m + &1` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    REWRITE_TAC[GBAR_DEGENERACY_TOP] THEN
    SUBGOAL_THEN `abstract_member (group_simplicial_set g) (m + &1)
                    (simplicial_unit g (m + &1))` ASSUME_TAC THENL
     [GBAR_MEMBER_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`g:simplicial_group`; `m + &1`;
      `simplicial_unit g (m + &1)`; `CONS (h:abstract_simplex) t`]
      GBAR_LIST_CLAUSES) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN INT_ASM_ARITH_TAC; STRIP_TAC] THEN
    ASM_SIMP_TAC[CONS_11] THEN
    MP_TAC(SPECL [`g:simplicial_group`; `m + &1`]
      SIMPLICIAL_UNIT_FACE_DEGENERATE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN
      INT_ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN INT_ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `j <= m /\ i <= m /\ j + &1 <= m + &1 /\ &0 <= j`
    STRIP_ASSUME_TAC
  THENL [INT_ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(SPECL [`g:simplicial_group`; `m:int`;
    `t:abstract_simplex list`]
    GBAR_LISTS_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `abstract_member (group_simplicial_set g) (m + &1)
      (degenerate_once j h) /\
    gbar_lists g (m + &1) (gbar_degeneracy g j m t) /\
    abstract_member (group_simplicial_set g) (m + &1)
      (degenerate_once i h) /\
    gbar_lists g (m + &1) (gbar_degeneracy g i m t)`
    STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    TRY(FIRST_X_ASSUM MATCH_MP_TAC THEN INT_ASM_ARITH_TAC) THEN
    GBAR_MEMBER_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`g:simplicial_group`; `m + &1`; `degenerate_once j h`;
    `gbar_degeneracy g j m t`] GBAR_LIST_CLAUSES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN INT_ASM_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`g:simplicial_group`; `m + &1`; `degenerate_once i h`;
    `gbar_degeneracy g i m t`] GBAR_LIST_CLAUSES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN INT_ASM_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `i <= m + &1 /\ &0 <= j + &1` STRIP_ASSUME_TAC THENL
   [INT_ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[CONS_11] THEN
  MATCH_MP_TAC DEGENERACIES_COMMUTE THEN
  EXISTS_TAC `group_simplicial_set g` THEN EXISTS_TAC `m:int` THEN
  ASM_REWRITE_TAC[]);;

(* (b) the identities (7) and (8) of PRESENTATION, and
   S_i S_j l = S_(j+1) S_i l for 0 <= i <= j <= n *)
let GBAR_LISTS_IDENTITIES = prove
 (`!g n l.
     valid_simplicial_group g /\ gbar_lists g n l
     ==> (!i j. &2 <= n /\ &0 <= i /\ i < j /\ j <= n
                ==> gbar_face g i (n - &1) (gbar_face g j n l) =
                    gbar_face g (j - &1) (n - &1) (gbar_face
                      g i n l)) /\
         (!i j. &0 <= j /\ j <= n /\ &0 <= i /\ i <= n + &1
                ==> gbar_face g i (n + &1) (gbar_degeneracy g j n l) =
                    (if i < j
                     then gbar_degeneracy g (j - &1) (n - &1)
                            (gbar_face g i n l)
                     else if i = j \/ i = j + &1 then l
                     else gbar_degeneracy g j (n - &1)
                            (gbar_face g (i - &1) n l))) /\
         (!i j. &0 <= i /\ i <= j /\ j <= n
                ==> gbar_degeneracy g i (n + &1)
                      (gbar_degeneracy g j n l) =
                    gbar_degeneracy g (j + &1) (n + &1)
                      (gbar_degeneracy g i n l))`,
  SIMP_TAC[GBAR_FACE_FACE; GBAR_FACE_DEGENERACY;
    GBAR_DEGENERACY_DEGENERACY]);;

(* insert_index j commutes with the intersection of strictly decreasing
   lists *)
let INSERT_INDEX_FILTER_MEM = prove
 (`!D K j.
     PAIRWISE (\a b. b < a) D /\ PAIRWISE (\a b. b < a) K
     ==> FILTER (\i. MEM i (insert_index j D)) (insert_index j K) =
         insert_index j (FILTER (\i. MEM i D) K)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN GEN_TAC THEN STRIP_TAC THENL
   [ASM_SIMP_TAC[insert_index; FILTER; MEM_INSERT_INDEX]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[PAIRWISE; GSYM ALL_MEM]) THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[insert_index] THEN
  ASM_CASES_TAC `j > (h:int)` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `!l. ALL (\x. x < j) l
                      ==> FILTER (\i. MEM i (insert_index j D)) l =
                          FILTER (\i. MEM i D) l`
      ASSUME_TAC THENL
     [LIST_INDUCT_TAC THEN REWRITE_TAC[FILTER; ALL] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[MEM_INSERT_INDEX] THEN
      ASM_SIMP_TAC[INT_LT_IMP_NE; INT_ARITH `h < j ==> ~(j < h:int)`];
      ALL_TAC] THEN
    GEN_REWRITE_TAC LAND_CONV [CONJUNCT2 FILTER] THEN
    SUBGOAL_THEN `MEM (j:int) (insert_index j D)` (fun th ->
      REWRITE_TAC[th]) THENL
        [ASM_SIMP_TAC[MEM_INSERT_INDEX]; ALL_TAC] THEN
    SUBGOAL_THEN `ALL (\x. x < j) (CONS h t)` ASSUME_TAC THENL
     [REWRITE_TAC[ALL; GSYM ALL_MEM] THEN
      ASM_MESON_TAC[INT_GT; INT_LT_TRANS];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPEC `CONS (h:int) t`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC INSERT_INDEX_HEAD THEN
    REWRITE_TAC[GSYM FILTER; ALL_FILTER] THEN
    UNDISCH_TAC `ALL (\x. x < j) (CONS (h:int) t)` THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[FILTER] THEN ASM_SIMP_TAC[MEM_INSERT_INDEX] THEN
  SUBGOAL_THEN `~(h + &1 = j) /\ ~(h + &1 < j) /\ j < h + &1 /\
                (h + &1) - &1 = h`
    STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~(j > (h:int))` THEN INT_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `MEM (h:int) D` THEN ASM_REWRITE_TAC[insert_index]);;

(* the indices of s_j a are insert_index j of those of a *)
let DEGENERATE_ONCE_INDICES = prove
 (`!j a. degeneracy_indices (absm_degeneracy (degenerate_once j a)) =
         insert_index j (degeneracy_indices (absm_degeneracy a))`,
  GEN_TAC THEN GEN_TAC THEN
  STRUCT_CASES_TAC(SPEC `a:abstract_simplex` ABSM_CASES) THEN
  STRUCT_CASES_TAC(SPEC `d:degeneracy` DGOP_CASES) THEN
  REWRITE_TAC[degenerate_once; absm_degeneracy; insert_degeneracy;
    degeneracy_indices]);;

(* e_n is the base point with the degeneracy [n - 1; ...; 0] *)
let SIMPLICIAL_UNIT_ABSM = prove
 (`!g n. simplicial_unit g n =
         Absm (Dgop (list_init n (\k. n - &1 - k)))
           (base_point (group_simplicial_set g))`,
  MATCH_MP_TAC simplicial_group_INDUCT THEN
  REWRITE_TAC[simplicial_unit; group_simplicial_set;
    degenerate_base_point]);;

(* the indices of the degeneracy of an abstract member of dimension n
   are strictly decreasing, in [0, n) *)
let ABSTRACT_MEMBER_INDICES = prove
 (`!X n a.
     abstract_member X n a
     ==> PAIRWISE (\a b. b < a) (degeneracy_indices (absm_degeneracy a))
       /\
         ALL (\x. &0 <= x /\ x < n)
           (degeneracy_indices (absm_degeneracy a))`,
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(SPEC `a:abstract_simplex` ABSM_CASES) THEN
  STRUCT_CASES_TAC(SPEC `d:degeneracy` DGOP_CASES) THEN
  SIMP_TAC[ABSTRACT_MEMBER_ABSM; DEGENERACY_VALID_PAIRWISE;
    absm_degeneracy; degeneracy_indices]);;

(* s_j a = e_(n+1) exactly when a = e_n *)
let DEGENERATE_ONCE_UNIT = prove
 (`!g n a j.
     valid_simplicial_group g /\
     abstract_member (group_simplicial_set g) n a /\ &0 <= j /\ j <= n
     ==> (degenerate_once j a = simplicial_unit g (n + &1) <=>
          a = simplicial_unit g n)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP
    VALID_SIMPLICIAL_GROUP_LAWS) THEN
  SUBGOAL_THEN `&0 <= n` ASSUME_TAC THENL
    [INT_ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`g:simplicial_group`; `n:int`]
    SIMPLICIAL_UNIT_FACE_DEGENERATE) THEN
  ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `j:int` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  EQ_TAC THEN SIMP_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC DEGENERATE_ONCE_INJECTIVE THEN
  MAP_EVERY EXISTS_TAC [`group_simplicial_set g`; `n:int`; `j:int`] THEN
  ASM_SIMP_TAC[SIMPLICIAL_UNIT_MEMBER]);;

(* (c) K(l) is valid in dimension n, and K(S_j l) is insert_index j of
   K(l) *)
let GBAR_POSITIONS_DEGENERACY = prove
 (`!g n l.
     valid_simplicial_group g /\ gbar_lists g n l
     ==> degeneracy_valid n (Dgop (gbar_positions g n l)) /\
         (!j. &0 <= j /\ j <= n
              ==> gbar_positions g (n + &1) (gbar_degeneracy g j n l) =
                  insert_index j (gbar_positions g n l))`,
  SUBGOAL_THEN
   `!g n l. degeneracy_valid n (Dgop (gbar_positions g n l))`
    ASSUME_TAC THENL
   [REWRITE_TAC[DEGENERACY_VALID_PAIRWISE; gbar_positions] THEN
    SIMP_TAC[PAIRWISE_DECREASING_FILTER; DOWN_POSITIONS] THEN
    REWRITE_TAC[ALL_FILTER; GSYM ALL_MEM; DOWN_POSITIONS] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!g n l. valid_simplicial_group g /\ gbar_lists g n l
            ==> gbar_positions g (n + &1) (gbar_degeneracy g n n l) =
                insert_index n (gbar_positions g n l)`
    ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GBAR_LISTS_LENGTH) THEN
    MP_TAC(SPECL [`g:simplicial_group`; `n:int`; `simplicial_unit g n`;
      `l:abstract_simplex list`] GBAR_LIST_CLAUSES) THEN
    ASM_SIMP_TAC[SIMPLICIAL_UNIT_MEMBER] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[GBAR_DEGENERACY_TOP; APPEND] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`g:simplicial_group`; `n:int`;
      `l:abstract_simplex list`]) THEN
    REWRITE_TAC[DEGENERACY_VALID_PAIRWISE] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[FILTER_ALL_EQ; SIMPLICIAL_UNIT_ABSM; absm_degeneracy;
      degeneracy_indices; DOWN_POSITIONS] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC INSERT_INDEX_HEAD THEN
    UNDISCH_TAC `ALL (\x. &0 <= x /\ x < n) (gbar_positions g n l)` THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[];
    ALL_TAC] THEN
  GEN_TAC THEN ASM_CASES_TAC `valid_simplicial_group g` THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP
    VALID_SIMPLICIAL_GROUP_LAWS) THEN
  ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN LIST_INDUCT_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `j:int` THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GBAR_LISTS_LENGTH) THEN
    SUBGOAL_THEN `j:int = n` SUBST1_TAC THENL
     [UNDISCH_TAC `list_length ([]:abstract_simplex list) = n` THEN
      REWRITE_TAC[list_length; LENGTH] THEN INT_ASM_ARITH_TAC;
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  GBAR_STEP_TAC THEN X_GEN_TAC `j:int` THEN STRIP_TAC THEN
  ASM_CASES_TAC `j:int = m + &1` THENL
   [FIRST_X_ASSUM SUBST1_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[GBAR_LISTS_CONS; INT_ARITH `(m + &1) - &1 = m`] THEN
    INT_ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `j <= m` ASSUME_TAC THENL
    [INT_ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(SPECL [`g:simplicial_group`; `m:int`;
    `t:abstract_simplex list`]
    GBAR_LISTS_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `j:int` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `abstract_member (group_simplicial_set g) (m + &1)
                  (degenerate_once j h)` ASSUME_TAC THENL
   [GBAR_MEMBER_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`g:simplicial_group`; `m + &1`; `degenerate_once j h`;
    `gbar_degeneracy g j m t`] GBAR_LIST_CLAUSES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN INT_ASM_ARITH_TAC;
    DISCH_THEN(fun th -> REWRITE_TAC[last(CONJUNCTS th)])] THEN
  MP_TAC(SPECL [`g:simplicial_group`; `m:int`; `h:abstract_simplex`;
    `j:int`] DEGENERATE_ONCE_UNIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[DEGENERATE_ONCE_INDICES] THEN ASM_SIMP_TAC[] THEN
  MP_TAC(SPECL [`degeneracy_indices (absm_degeneracy
    (h:abstract_simplex))`;
    `gbar_positions g m t`; `j:int`] INSERT_INDEX_FILTER_MEM) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_MESON_TAC[ABSTRACT_MEMBER_INDICES];
      ASM_MESON_TAC[DEGENERACY_VALID_PAIRWISE]];
    DISCH_THEN SUBST1_TAC] THEN
  COND_CASES_TAC THEN REWRITE_TAC[APPEND; insert_index] THEN
  ASM_SIMP_TAC[INT_GT; INT_ARITH `j <= m ==> ~(m < j:int)`]);;

(* (d) a degenerate position k gives l = S_k D_k l *)
let GBAR_POSITIONS_SPLIT = prove
 (`!g n l k.
     valid_simplicial_group g /\ gbar_lists g n l /\
     MEM k (gbar_positions g n l)
     ==> l = gbar_degeneracy g k (n - &1) (gbar_face g k n l)`,
  GEN_TAC THEN ASM_CASES_TAC `valid_simplicial_group g` THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP
    VALID_SIMPLICIAL_GROUP_LAWS) THEN
  ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[GBAR_LISTS_CONS; IMP_CONJ] THEN REPEAT GEN_TAC THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[gbar_positions; DOWN_POSITIONS; FILTER; MEM];
    ALL_TAC] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  GBAR_STEP_TAC THEN X_GEN_TAC `k:int` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[INT_ARITH `(m + &1) - &1 = m`] THEN
  REWRITE_TAC[MEM_APPEND; MEM_FILTER] THEN
  MP_TAC(SPECL [`g:simplicial_group`; `m:int`;
    `t:abstract_simplex list`]
    GBAR_POSITIONS_DEGENERACY) THEN
  ASM_REWRITE_TAC[DEGENERACY_VALID_PAIRWISE; GSYM ALL_MEM] THEN
  STRIP_TAC THEN
  DISCH_THEN(DISJ_CASES_THEN MP_TAC) THENL
   [(* k = m and h = e_m *)
    COND_CASES_TAC THEN REWRITE_TAC[MEM] THEN
      DISCH_THEN SUBST_ALL_TAC THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    REWRITE_TAC[GBAR_DEGENERACY_TOP; CONS_11] THEN
    ASM_CASES_TAC `m:int = &0` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      SUBGOAL_THEN `t:abstract_simplex list = []` SUBST_ALL_TAC THENL
       [UNDISCH_TAC `gbar_lists g (&0) t` THEN
        STRUCT_CASES_TAC(ISPEC `t:abstract_simplex list`
          list_CASES) THEN
        REWRITE_TAC[GBAR_LISTS_CONS] THEN INT_ARITH_TAC;
        ALL_TAC] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[INT_ADD_LID]) THEN
      ASM_REWRITE_TAC[INT_ADD_LID];
      ALL_TAC] THEN
    MP_TAC(SPECL [`g:simplicial_group`; `m:int`;
      `t:abstract_simplex list`]
      GBAR_LISTS_CONS_CASES) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN
      INT_ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:abstract_simplex`
      (X_CHOOSE_THEN `t':abstract_simplex list` STRIP_ASSUME_TAC)) THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SPEC_CONS_CLAUSE_TAC `b:abstract_simplex` `t':abstract_simplex list`
    THEN ASM_REWRITE_TAC[CONS_11] THEN
    MP_TAC(SPECL [`g:simplicial_group`; `m:int`]
      SIMPLICIAL_UNIT_FACE_DEGENERATE) THEN
    ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `m:int` o CONJUNCT1) THEN
    ANTS_TAC THENL [INT_ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(SPECL [`g:simplicial_group`; `m - &1`; `b:abstract_simplex`]
      SIMPLICIAL_GROUP_UNIT_INVERSE) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* k < m, k in the degeneracy of h and in K(t) *)
  STRIP_TAC THEN SUBGOAL_THEN `&0 <= k /\ k < m /\ &1 <= m
    /\ k <= m - &1`
    STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 <= k /\ k < m` MP_TAC THENL
     [ASM_MESON_TAC[]; INT_ARITH_TAC];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(SPECL [`g:simplicial_group`; `m:int`;
    `t:abstract_simplex list`]
    GBAR_LISTS_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `k:int` o CONJUNCT1) THEN
  ANTS_TAC THENL [INT_ASM_ARITH_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN `abstract_member (group_simplicial_set g) (m - &1)
                  (abstract_face (group_simplicial_set g) k m h)`
    ASSUME_TAC THENL [GBAR_MEMBER_TAC; ALL_TAC] THEN
  GBAR_CLAUSES_TAC `m - &1` `abstract_face
    (group_simplicial_set g) k m h`
    `gbar_face g k m t` THEN
  ASM_SIMP_TAC[CONS_11] THEN
  MP_TAC(SPECL [`group_simplicial_set g`; `m:int`; `h:abstract_simplex`;
    `k:int`] FACE_OF_DEGENERACY_INDEX) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* K(l) is strictly decreasing, with its elements in [0, n) *)
let GBAR_POSITIONS_DECREASING = prove
 (`!g n l. PAIRWISE (\a b. b < a) (gbar_positions g n l) /\
           (!x. MEM x (gbar_positions g n l) ==> &0 <= x /\ x < n)`,
  REWRITE_TAC[gbar_positions; MEM_FILTER] THEN
  SIMP_TAC[PAIRWISE_DECREASING_FILTER; DOWN_POSITIONS]);;

(* a clause of normalize_gbar_loop without the match on the head *)
let NORMALIZE_GBAR_LOOP_CONS = prove
 (`!g i a rest common found above.
     normalize_gbar_loop g i (CONS a rest) common found above =
     (if MEM i common /\ a = simplicial_unit g i
      then normalize_gbar_loop g (i - &1) rest
             (FILTER (\y. MEM y (degeneracy_indices
               (absm_degeneracy a)))
                common)
             (CONS i found) (MAP (remove_degeneracy_index i) above)
      else normalize_gbar_loop g (i - &1) rest
             (FILTER (\y. MEM y (degeneracy_indices
               (absm_degeneracy a)))
                common)
             found (CONS a above))`,
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(SPEC `a:abstract_simplex` ABSM_CASES) THEN
  STRUCT_CASES_TAC(SPEC `d:degeneracy` DGOP_CASES) THEN
  REWRITE_TAC[normalize_gbar_loop; is_group_unit; EQUAL_DATA;
    absm_degeneracy; degeneracy_indices] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[]);;

(* the element of APPEND pre (CONS a rest) at the length of pre *)
let LIST_NTH_APPEND_CONS = prove
 (`!pre (a:A) rest.
     list_nth (APPEND pre (CONS a rest)) (list_length pre) = a`,
  REWRITE_TAC[list_nth; list_length; NUM_OF_INT_OF_NUM; EL_APPEND] THEN
  REWRITE_TAC[LT_REFL; SUB_REFL; EL; HD]);;

(* the invariant of normalize_gbar_loop, in the call for the position i
   of l = [g_(n-1); ...; g_0] (rest = [g_i; ...; g_0]): common lists
   the c in [0, n - 1] that are in the degeneracy of every g_k with
   k > i, found the elements of K = K(l) above i (increasing), and
   above the g_j with j > i not in K, from position i + 1 upward,
   each without the elements of K between i and j, the largest
   removed first *)
let NORMALIZE_GBAR_LOOP = prove
 (`!g n l rest pre i common found above.
     list_length l = n /\ l = APPEND pre rest /\
     list_length rest = i + &1 /\
     common =
     FILTER (\c. !k. i < k /\ k < n
                     ==> MEM c (degeneracy_indices
                                  (absm_degeneracy
                                     (list_nth l (n - &1 - k)))))
       (list_init n (\k. n - &1 - k)) /\
     found = REVERSE (FILTER (\c. i < c) (gbar_positions g n l)) /\
     above =
     REVERSE
       (MAP (\j. ITLIST remove_degeneracy_index
                   (REVERSE (FILTER (\k. i < k /\ k < j)
                               (gbar_positions g n l)))
                   (list_nth l (n - &1 - j)))
          (FILTER (\j. i < j /\ ~MEM j (gbar_positions g n l))
             (list_init n (\k. n - &1 - k))))
     ==> normalize_gbar_loop g i rest common found above =
         Absm (Dgop (gbar_positions g n l))
           (Gbar (MAP (\j. ITLIST remove_degeneracy_index
                             (REVERSE (FILTER (\k. k < j)
                                         (gbar_positions g n l)))
                             (list_nth l (n - &1 - j)))
                    (FILTER (\j. ~MEM j (gbar_positions g n l))
                       (list_init n (\k. n - &1 - k)))))`,
  REPEAT GEN_TAC THEN
  MAP_EVERY (fun t -> SPEC_TAC(t,t))
   [`above:abstract_simplex list`; `found:int list`;
    `common:int list`; `i:int`; `pre:abstract_simplex list`;
    `rest:abstract_simplex list`] THEN
  MP_TAC(SPECL [`g:simplicial_group`; `n:int`;
    `l:abstract_simplex list`]
    GBAR_POSITIONS_DECREASING) THEN
  ABBREV_TAC `K = gbar_positions g n l` THEN STRIP_TAC THEN
  MP_TAC(SPEC `n:int` DOWN_POSITIONS) THEN
  ABBREV_TAC `P = list_init n (\k. n - &1 - k)` THEN STRIP_TAC THEN
  LIST_INDUCT_TAC THENL
   [(* the end: i = -1 *)
    REPEAT GEN_TAC THEN
    REWRITE_TAC[list_length; LENGTH; normalize_gbar_loop] THEN
    REWRITE_TAC[INT_ARITH `&0 = i + &1 <=> i = -- &1`] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    ASM_REWRITE_TAC[REVERSE_REVERSE; injectivity "abstract_simplex";
      injectivity "degeneracy"; injectivity "simplex"] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FILTER_ALL_EQ THEN REWRITE_TAC[GSYM ALL_MEM] THEN
      ASM_MESON_TAC[INT_ARITH `&0 <= x ==> -- &1 < x`];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `FILTER (\j. -- &1 < j /\ ~MEM j K) P = FILTER (\j. ~MEM j K) P`
      SUBST1_TAC THENL
     [MATCH_MP_TAC FILTER_CONG_MEM THEN
      ASM_MESON_TAC[INT_ARITH `&0 <= x ==> -- &1 < x`];
      ALL_TAC] THEN
    MATCH_MP_TAC MAP_EQ THEN REWRITE_TAC[GSYM ALL_MEM] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC FILTER_CONG_MEM THEN
    ASM_MESON_TAC[INT_ARITH `&0 <= x ==> -- &1 < x`];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[NORMALIZE_GBAR_LOOP_CONS] THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)) &&
    mem (fst(dest_var(lhs(concl th)))) ["found"; "above"]))) THEN
  (* the facts on the position i *)
  SUBGOAL_THEN `list_nth l (n - &1 - i) = h:abstract_simplex`
    ASSUME_TAC THENL
   [SUBGOAL_THEN `n - &1 - i = list_length (pre:abstract_simplex list)`
      SUBST1_TAC THENL
     [UNDISCH_TAC `list_length (l:abstract_simplex list) = n` THEN
      UNDISCH_TAC `list_length (CONS (h:abstract_simplex)
        t) = i + &1` THEN
      ASM_REWRITE_TAC[list_length; LENGTH_APPEND;
        GSYM INT_OF_NUM_ADD] THEN
      INT_ARITH_TAC;
      ASM_REWRITE_TAC[LIST_NTH_APPEND_CONS]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= i /\ i < n` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `list_length (l:abstract_simplex list) = n` THEN
    UNDISCH_TAC `list_length (CONS (h:abstract_simplex)
      t) = i + &1` THEN
    ASM_REWRITE_TAC[list_length; LENGTH_APPEND; GSYM INT_OF_NUM_ADD;
      LENGTH; GSYM INT_OF_NUM_SUC] THEN
    MP_TAC(SPEC `LENGTH (pre:abstract_simplex list)` INT_POS) THEN
    MP_TAC(SPEC `LENGTH (t:abstract_simplex list)` INT_POS) THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(MEM i common /\ h = simplicial_unit g i) <=> MEM i K`
    SUBST1_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `common:int list`)) THEN
    EXPAND_TAC "K" THEN EXPAND_TAC "P" THEN
    REWRITE_TAC[gbar_positions; MEM_FILTER] THEN
    REWRITE_TAC[ASSUME `list_nth l
      (n - &1 - i) = h:abstract_simplex`] THEN
    CONV_TAC TAUT;
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `common:int list`)) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`APPEND pre [h:abstract_simplex]`;
    `i - &1`]) THEN
  DISCH_THEN(fun th -> COND_CASES_TAC THEN MATCH_MP_TAC th) THEN
  REWRITE_TAC[INT_ARITH `i - &1 < k <=> i <= k`;
    INT_ARITH `(i - &1) + &1 = i`] THEN
  ASM_REWRITE_TAC[GSYM APPEND_ASSOC; APPEND] THEN
  (SUBGOAL_THEN `list_length (t:abstract_simplex list) = i` ASSUME_TAC
   THENL
    [UNDISCH_TAC `list_length (CONS (h:abstract_simplex)
      t) = i + &1` THEN
     REWRITE_TAC[list_length; LENGTH; GSYM INT_OF_NUM_SUC] THEN
     INT_ARITH_TAC;
     ASM_REWRITE_TAC[]]) THEN
  (CONJ_TAC THENL
    [(* common *)
     ASM_REWRITE_TAC[FILTER_FILTER_CONJ] THEN
     MATCH_MP_TAC FILTER_CONG_MEM THEN X_GEN_TAC `c:int` THEN
     DISCH_TAC THEN REWRITE_TAC[INT_ARITH `i <= k <=> k = i
       \/ i < k`] THEN
     ASM_MESON_TAC[];
     ALL_TAC]) THEN
  REWRITE_TAC[GSYM(ASSUME `l = APPEND pre (CONS
    (h:abstract_simplex) t)`)]
  THEN
  MP_TAC(BETA_RULE(ISPECL [`K:int list`; `i:int`; `\c:int. T`]
    FILTER_DECREASING_SPLIT)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(BETA_RULE(ISPECL [`P:int list`; `i:int`; `\j:int. ~MEM j K`]
    FILTER_DECREASING_SPLIT)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  (SUBGOAL_THEN
   `!j. FILTER (\k. i <= k /\ k < j) K =
        APPEND (FILTER (\k. i < k /\ k < j) K)
          (if MEM i K /\ i < j then [i] else [])`
    (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN MP_TAC(BETA_RULE(ISPECL [`K:int list`; `i:int`;
      `\k:int. k < j`] FILTER_DECREASING_SPLIT)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC]) THEN
  ASM_REWRITE_TAC[APPEND_NIL; REVERSE_APPEND; REVERSE; APPEND] THEN
  (fun (asl,_ as gl) ->
    if exists (fun (_,th) -> concl th = `MEM (i:int) K`) asl
    then ((* i in K *)
    REWRITE_TAC[MAP_REVERSE; GSYM MAP_o] THEN
    MATCH_MP_TAC MAP_EQ THEN
    REWRITE_TAC[GSYM ALL_MEM; MEM_REVERSE; MEM_FILTER; o_THM] THEN
    SIMP_TAC[APPEND_NIL; REVERSE_APPEND; REVERSE; APPEND; ITLIST]) gl
    else ((* i not in K *)
  REWRITE_TAC[MAP_APPEND; REVERSE_APPEND; MAP; REVERSE; APPEND] THEN
  REWRITE_TAC[CONS_11] THEN
   (SUBGOAL_THEN `FILTER (\k. i < k /\ k < i) K = []` SUBST1_TAC THENL
     [REWRITE_TAC[FILTER_EQ_NIL_ALL; GSYM ALL_MEM] THEN INT_ARITH_TAC;
      REWRITE_TAC[REVERSE; ITLIST] THEN
      REWRITE_TAC[GSYM(ASSUME
        `l = APPEND pre (CONS (h:abstract_simplex) t)`)] THEN
      ASM_REWRITE_TAC[]])) gl));;

(* removing the index r keeps the indices below r *)
let REMOVE_INDEX_KEEPS_BELOW = prove
 (`!a r s.
     MEM s (degeneracy_indices (absm_degeneracy a)) /\ s < r
     ==> MEM s (degeneracy_indices
                  (absm_degeneracy (remove_degeneracy_index r a)))`,
  GEN_TAC THEN
  STRUCT_CASES_TAC(SPEC `a:abstract_simplex` ABSM_CASES) THEN
  STRUCT_CASES_TAC(SPEC `d:degeneracy` DGOP_CASES) THEN
  REWRITE_TAC[remove_degeneracy_index; absm_degeneracy;
    degeneracy_indices; MEM_LIST_FILTER_MAP] THEN
  REPEAT STRIP_TAC THEN EXISTS_TAC `s:int` THEN
  ASM_SIMP_TAC[INT_LT_IMP_NE; INT_ARITH `s < r ==> ~(s > r:int)`]);;

(* removing the indices of a strictly decreasing list R of indices of
   the degeneracy of an abstract member of dimension m, the largest
   first, gives an abstract member of dimension m - |R| (each removal is
   a face, Lemma simpid2(b)) *)
let REMOVE_INDICES_MEMBER = prove
 (`!X R m a.
     valid_simplicial_set X /\ abstract_member X m a /\
     PAIRWISE (\a b. b < a) R /\
     (!r. MEM r R ==> MEM r (degeneracy_indices (absm_degeneracy a)))
     ==> abstract_member X (m - list_length R)
           (ITLIST remove_degeneracy_index (REVERSE R) a)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[list_length; LENGTH; REVERSE; ITLIST; INT_SUB_RZERO] THEN
  SIMP_TAC[] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[PAIRWISE; MEM; GSYM ALL_MEM] THEN STRIP_TAC THEN
  REWRITE_TAC[ITLIST_APPEND; ITLIST; GSYM INT_OF_NUM_SUC] THEN
  REWRITE_TAC[INT_ARITH `m - (x + &1) = (m - &1) - x`] THEN
  REWRITE_TAC[GSYM list_length] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `MEM (h:int) (degeneracy_indices (absm_degeneracy a))`
    ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`X:simplicial_set`; `m:int`; `a:abstract_simplex`;
    `h:int`] FACE_OF_DEGENERACY_INDEX) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN CONJ_TAC THENL
   [MATCH_MP_TAC ABSTRACT_FACE_MEMBER THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT2 o MATCH_MP
      ABSTRACT_MEMBER_INDICES) THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN
    DISCH_THEN(MP_TAC o SPEC `h:int`) THEN ASM_REWRITE_TAC[] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`X:simplicial_set`; `m:int`; `a:abstract_simplex`;
    `h:int`] FACE_OF_DEGENERACY_INDEX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REMOVE_INDEX_KEEPS_BELOW THEN
  ASM_MESON_TAC[]);;

(* the list MAP f N over a strictly decreasing list N is in L_|N| when
   f j is an abstract member whose dimension is the number of elements
   of N below j (its position in the list) *)
let GBAR_LISTS_MAP_DECREASING = prove
 (`!g f N.
     PAIRWISE (\a b. b < a) N /\
     (!j. MEM j N
          ==> abstract_member (group_simplicial_set g)
                (list_length (FILTER (\k. k < j) N)) (f j))
     ==> gbar_lists g (list_length N) (MAP f N)`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[MAP; GBAR_LISTS_CONS; list_length; LENGTH] THEN
  REWRITE_TAC[PAIRWISE; MEM; GSYM ALL_MEM] THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM INT_OF_NUM_SUC; INT_ARITH `(x + &1) - &1 = x`] THEN
  REWRITE_TAC[GSYM list_length] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(SPEC `LENGTH (t:int list)` INT_POS) THEN
    REWRITE_TAC[list_length] THEN INT_ARITH_TAC;
    FIRST_X_ASSUM(MP_TAC o SPEC `h:int`) THEN
    REWRITE_TAC[FILTER; INT_LT_REFL] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[list_length] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC FILTER_ALL_EQ THEN
    ASM_REWRITE_TAC[GSYM ALL_MEM];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `j:int` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:int`) THEN
      ASM_REWRITE_TAC[FILTER] THEN
    SUBGOAL_THEN `~(h < j:int)` (fun th -> REWRITE_TAC[th; list_length])
    THEN ASM_MESON_TAC[INT_LT_ANTISYM]]);;

(* a list and its complement split the length *)
let LENGTH_FILTER_COMPLEMENT = prove
 (`!Q l:A list.
     LENGTH (FILTER Q l) + LENGTH (FILTER (\x. ~Q x) l) = LENGTH l`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[FILTER; LENGTH] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[LENGTH] THEN ASM_ARITH_TAC);;

(* the positions below j, for 0 <= j <= n, are j many *)
let DOWN_POSITIONS_BELOW = prove
 (`!n j. &0 <= j /\ j <= n
         ==> list_length (FILTER (\k. k < j)
                            (list_init n (\k. n - &1 - k))) = j`,
  GEN_TAC THEN MP_TAC(SPEC `n:int` DOWN_POSITIONS) THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!m. &m <= n
        ==> LENGTH (FILTER (\k. k < &m) (list_init n (\k.
          n - &1 - k))) =
            m`
    ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [REWRITE_TAC[LENGTH_EQ_NIL; FILTER_EQ_NIL_ALL; GSYM ALL_MEM] THEN
      ASM_SIMP_TAC[INT_NOT_LT];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[LENGTH_FILTER_LT_SUC] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN `&0 <= &m /\ &m < n` (fun th -> REWRITE_TAC[th; ADD1])
    THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `m:num` SUBST_ALL_TAC o
    REWRITE_RULE[GSYM INT_OF_NUM_EXISTS] o check (fun th ->
      concl th = `&0 <= j:int`)) THEN
  ASM_SIMP_TAC[list_length]);;

(* the elements of K(l) below j and the other positions below j are j
   many, for 0 <= j <= n *)
let GBAR_POSITIONS_COUNT = prove
 (`!g n l j.
     &0 <= j /\ j <= n
     ==> list_length (FILTER (\k. k < j) (gbar_positions g n l)) +
         list_length (FILTER (\k. k < j)
                        (FILTER (\j. ~MEM j (gbar_positions g n l))
                           (list_init n (\k. n - &1 - k)))) = j`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP DOWN_POSITIONS_BELOW o CONJ
    (ASSUME `&0 <= j`)) THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
  REWRITE_TAC[list_length; INT_OF_NUM_ADD; INT_OF_NUM_EQ] THEN
  ABBREV_TAC `P = list_init n (\k. n - &1 - k)` THEN
  REWRITE_TAC[gbar_positions] THEN
  ABBREV_TAC `Q = \i. list_nth l (n - &1 - i) = simplicial_unit g i /\
    (!k. i < k /\ k < n
         ==> MEM i (degeneracy_indices
                      (absm_degeneracy (list_nth l
                        (n - &1 - k)))))` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `FILTER (\j. ~MEM j (FILTER Q P)) P =
                FILTER (\j. ~Q j) (P:int list)` SUBST1_TAC THENL
   [MATCH_MP_TAC FILTER_CONG_MEM THEN
     SIMP_TAC[MEM_FILTER]; ALL_TAC] THEN
  REWRITE_TAC[FILTER_FILTER_CONJ] THEN
  MP_TAC(ISPECL [`Q:int->bool`; `FILTER (\k. k < j) P`]
    LENGTH_FILTER_COMPLEMENT) THEN
  REWRITE_TAC[FILTER_FILTER_CONJ] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[CONJ_SYM] THEN REWRITE_TAC[ETA_AX]);;

(* ------------------------------------------------------------------------- *)
(* Lemma "Normalization".                                                    *)
(* ------------------------------------------------------------------------- *)

(* (a) normalize_gbar l is Absm (Dgop K) (Gbar l0), K = K(l), where l0
   lists the g_j with j not in K, in the order of l, each without the
   indices of K below j (the largest removed first); l0 is in
   L_(n - |K|) *)
let NORMALIZE_GBAR = prove
 (`!g n l.
     valid_simplicial_group g /\ gbar_lists g n l
     ==> normalize_gbar g l =
         Absm (Dgop (gbar_positions g n l))
           (Gbar (MAP (\j. ITLIST remove_degeneracy_index
                             (REVERSE (FILTER (\k. k < j)
                                         (gbar_positions g n l)))
                             (list_nth l (n - &1 - j)))
                    (FILTER (\j. ~MEM j (gbar_positions g n l))
                       (list_init n (\k. n - &1 - k))))) /\
         gbar_lists g (n - list_length (gbar_positions g n l))
           (MAP (\j. ITLIST remove_degeneracy_index
                       (REVERSE (FILTER (\k. k < j)
                                   (gbar_positions g n l)))
                       (list_nth l (n - &1 - j)))
              (FILTER (\j. ~MEM j (gbar_positions g n l))
                 (list_init n (\k. n - &1 - k)))) /\
         (gbar_positions g n l = []
          ==> normalize_gbar g l = Absm (Dgop []) (Gbar l))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP
    VALID_SIMPLICIAL_GROUP_LAWS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GBAR_LISTS_LENGTH) THEN
  MP_TAC(SPECL [`g:simplicial_group`; `n:int`;
    `l:abstract_simplex list`]
    GBAR_POSITIONS_DECREASING) THEN
  MP_TAC(SPEC `n:int` DOWN_POSITIONS) THEN
  ABBREV_TAC `P = list_init n (\k. n - &1 - k)` THEN
  ABBREV_TAC `K = gbar_positions g n l` THEN
  REPEAT(DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
  (* (a): the invariant of the loop, in the first call *)
  SUBGOAL_THEN
   `normalize_gbar g l =
    Absm (Dgop K)
      (Gbar (MAP (\j. ITLIST remove_degeneracy_index
                        (REVERSE (FILTER (\k. k < j) K))
                        (list_nth l (n - &1 - j)))
               (FILTER (\j. ~MEM j K) P)))`
    ASSUME_TAC THENL
   [REWRITE_TAC[normalize_gbar] THEN
     CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "K" THEN EXPAND_TAC "P" THEN
    MATCH_MP_TAC NORMALIZE_GBAR_LOOP THEN
    EXISTS_TAC `[]:abstract_simplex list` THEN
    ASM_REWRITE_TAC[APPEND; INT_ARITH `(n - &1) + &1 = n`] THEN
    REWRITE_TAC[INT_ARITH `~(n - &1 < k /\ k < n)`] THEN
    REPEAT CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC FILTER_ALL_EQ THEN
      REWRITE_TAC[GSYM ALL_MEM];
      SUBGOAL_THEN `FILTER (\c. n - &1 < c) K = []`
        (fun th -> REWRITE_TAC[th; REVERSE]) THEN
      REWRITE_TAC[FILTER_EQ_NIL_ALL; GSYM ALL_MEM] THEN
      ASM_MESON_TAC[INT_ARITH `x < n ==> ~(n - &1 < x)`];
      SUBGOAL_THEN `FILTER (\j. n - &1 < j /\ ~MEM j K) P = []`
        (fun th -> REWRITE_TAC[th; MAP; REVERSE]) THEN
      REWRITE_TAC[FILTER_EQ_NIL_ALL; GSYM ALL_MEM] THEN
      ASM_MESON_TAC[INT_ARITH `x < n ==> ~(n - &1 < x)`]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [(* l0 is in L_(n - |K|): each element of l0 is an abstract member
       whose dimension is its position in l0 *)
    SUBGOAL_THEN `n - list_length (K:int list) =
                  list_length (FILTER (\j. ~MEM j K) P)`
      SUBST1_TAC THENL
     [MP_TAC(SPECL [`g:simplicial_group`; `n:int`;
        `l:abstract_simplex list`; `n:int`] GBAR_POSITIONS_COUNT) THEN
      ASM_REWRITE_TAC[INT_LE_REFL] THEN
      SUBGOAL_THEN
       `FILTER (\k. k < n) K = K /\
        FILTER (\k. k < n) (FILTER (\j. ~MEM j K) P) =
        FILTER (\j. ~MEM j K) P`
        (fun th -> REWRITE_TAC[th]) THENL
       [CONJ_TAC THEN MATCH_MP_TAC FILTER_ALL_EQ THEN
        REWRITE_TAC[GSYM ALL_MEM; MEM_FILTER] THEN ASM_MESON_TAC[];
        INT_ARITH_TAC];
      ALL_TAC] THEN
    MATCH_MP_TAC GBAR_LISTS_MAP_DECREASING THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[PAIRWISE_DECREASING_FILTER]; ALL_TAC] THEN
    REWRITE_TAC[MEM_FILTER] THEN X_GEN_TAC `j:int` THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 <= j /\ j < n` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    MP_TAC(SPECL [`g:simplicial_group`; `n:int`;
      `l:abstract_simplex list`; `j:int`] GBAR_POSITIONS_COUNT) THEN
    ASM_SIMP_TAC[INT_LT_IMP_LE] THEN
    DISCH_THEN(SUBST1_TAC o MATCH_MP (INT_ARITH
      `a + b = j:int ==> b = j - a`)) THEN
    MATCH_MP_TAC REMOVE_INDICES_MEMBER THEN
    ASM_SIMP_TAC[PAIRWISE_DECREASING_FILTER] THEN CONJ_TAC THENL
     [UNDISCH_TAC `gbar_lists g n l` THEN
       REWRITE_TAC[GBAR_LISTS_NTH] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    EXPAND_TAC "K" THEN REWRITE_TAC[MEM_FILTER; gbar_positions] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  (* K(l) = [] *)
  DISCH_THEN SUBST_ALL_TAC THEN
  ASM_REWRITE_TAC[MEM; FILTER; REVERSE; ITLIST] THEN
  SUBGOAL_THEN `FILTER (\j:int. T) P = P` SUBST1_TAC THENL
   [MATCH_MP_TAC FILTER_ALL_EQ THEN
     REWRITE_TAC[GSYM ALL_MEM]; ALL_TAC] THEN
  EXPAND_TAC "P" THEN
  REWRITE_TAC[MAP_LIST_INIT;
    INT_ARITH `n - &1 - (n - &1 - k) = k:int`] THEN
  GEN_REWRITE_TAC (RAND_CONV o RAND_CONV o RAND_CONV)
    [GSYM LIST_INIT_LIST_NTH] THEN
  ASM_REWRITE_TAC[]);;

(* the element of list_init n f at the position k is f k *)
let LIST_NTH_LIST_INIT = prove
 (`!n (f:int->A) k. &0 <= k /\ k < n
   ==> list_nth (list_init n f) k = f k`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `i:num` SUBST_ALL_TAC o
    REWRITE_RULE[GSYM INT_OF_NUM_EXISTS]) THEN
  MP_TAC(ISPECL [`n:int`; `f:int->A`] LIST_INIT_EL) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[list_nth; NUM_OF_INT_OF_NUM] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN
  SUBGOAL_THEN `&0 <= n` (fun th -> ASM_SIMP_TAC[th; INT_OF_NUM_OF_INT])
  THEN MP_TAC(SPEC `i:num` INT_POS) THEN ASM_ARITH_TAC);;

(* the element of REVERSE l at the index k is the element of l at the
   index LENGTH l - 1 - k *)
let EL_REVERSE_INDEX = prove
 (`!l:A list k. k < LENGTH l
                ==> EL k (REVERSE l) = EL (LENGTH l - 1 - k) l`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; LT] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[REVERSE; EL_APPEND; LENGTH_REVERSE]
  THENL
   [ASM_REWRITE_TAC[LT_REFL; SUB_REFL; EL; HD] THEN
    REWRITE_TAC[ARITH_RULE `SUC k - 1 - k = 0`; EL; HD];
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `SUC (LENGTH (t:A list)) - 1 - k =
                  SUC (LENGTH t - 1 - k)` SUBST1_TAC THENL
     [ASM_ARITH_TAC; REWRITE_TAC[EL; TL]]]);;

(* the indices of insert_index j J below p, for J strictly decreasing:
   those of J for p <= j, and insert_index j of those of J below p - 1
   for j < p *)
let FILTER_BELOW_INSERT_INDEX = prove
 (`!J j p.
     PAIRWISE (\a b. b < a) J
     ==> (p <= j ==> FILTER (\i. i < p) (insert_index j J) =
                     FILTER (\i. i < p) J) /\
         (j < p ==> FILTER (\i. i < p) (insert_index j J) =
                    insert_index j (FILTER (\i. i < p - &1) J))`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[insert_index; FILTER] THENL
   [REPEAT STRIP_TAC THEN
     ASM_SIMP_TAC[GSYM INT_NOT_LE; insert_index] THEN
    ASM_SIMP_TAC[INT_NOT_LE];
    ALL_TAC] THEN
  REWRITE_TAC[PAIRWISE; GSYM ALL_MEM] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`j:int`; `p:int`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_CASES_TAC `j > (h:int)` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN DISCH_TAC THEN REWRITE_TAC[FILTER] THENL
   [SUBGOAL_THEN `~(j < p:int)` (fun th -> ASM_SIMP_TAC[th]) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[INT_GT]) THEN ASM_ARITH_TAC;
    SUBGOAL_THEN `j < p /\ h < p /\ h < p - &1 /\
                  FILTER (\i. i < p) t = t /\
                  FILTER (\i. i < p - &1) t = t`
      STRIP_ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[INT_GT]) THEN
      REPEAT CONJ_TAC THEN TRY ASM_ARITH_TAC THEN
      MATCH_MP_TAC FILTER_ALL_EQ THEN REWRITE_TAC[GSYM ALL_MEM] THEN
      ASM_MESON_TAC[INT_ARITH `x < h /\ h < j /\ j < p ==> x < p /\
        x < p - &1`];
      ASM_REWRITE_TAC[insert_index]];
    SUBGOAL_THEN `~(h + &1 < p) /\ ~(h < p:int)`
      (fun th -> ASM_SIMP_TAC[th]) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[INT_GT]) THEN ASM_ARITH_TAC;
    SUBGOAL_THEN `(h + &1 < p <=> h < p - &1)` SUBST1_TAC THENL
     [INT_ARITH_TAC; ALL_TAC] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[insert_index]]);;

(* insert_index j of a degeneracy valid in dimension n, 0 <= j <= n, is
   valid in dimension n + 1, with one index more *)
let DEGENERACY_VALID_INSERT_INDEX = prove
 (`!n J j.
     degeneracy_valid n (Dgop J) /\ &0 <= j /\ j <= n
     ==> degeneracy_valid (n + &1) (Dgop (insert_index j J)) /\
         list_length (insert_index j J) = list_length J + &1`,
  REWRITE_TAC[DEGENERACY_VALID_PAIRWISE; GSYM ALL_MEM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[PAIRWISE_INSERT_INDEX; MEM_INSERT_INDEX] THEN
  REWRITE_TAC[list_length; LENGTH_INSERT_INDEX;
    GSYM INT_OF_NUM_SUC] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x - &1` o check (is_forall o concl)) THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

(* the identity degeneracy *)
let DEGENERATE_DGOP_NIL = prove
 (`!a. degenerate (Dgop []) a = a`,
  GEN_TAC THEN
    STRUCT_CASES_TAC(SPEC `a:abstract_simplex` ABSM_CASES) THEN
  REWRITE_TAC[degenerate; compose_degeneracies; ITLIST]);;

(* degenerate by insert_index j R is s_j after degenerate by R (Lemma
   monotone(h)), for an abstract member x of dimension m - 1 - |R|, R
   valid in dimension m - 1 and 0 <= j < m *)
let DEGENERATE_INSERT_INDEX = prove
 (`!X m j R x.
     &0 <= j /\ j < m /\ degeneracy_valid (m - &1) (Dgop R) /\
     abstract_member X ((m - &1) - list_length R) x
     ==> degenerate (Dgop (insert_index j R)) x =
         degenerate_once j (degenerate (Dgop R) x)`,
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(SPEC `x:abstract_simplex` ABSM_CASES) THEN
  REWRITE_TAC[ABSTRACT_MEMBER_ABSM] THEN STRIP_TAC THEN
  REWRITE_TAC[degenerate; degenerate_once;
    injectivity "abstract_simplex"]
  THEN
  SUBGOAL_THEN
   `(!D. insert_degeneracy j D = compose_degeneracies (Dgop [j]) D) /\
    Dgop (insert_index j R) = compose_degeneracies (Dgop [j]) (Dgop R)`
    (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[compose_degeneracies; ITLIST; insert_degeneracy];
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC COMPOSE_DEGENERACIES_ASSOC THEN EXISTS_TAC `m:int` THEN
  ASM_REWRITE_TAC[degeneracy_length; list_length; LENGTH] THEN
  REWRITE_TAC[DEGENERACY_VALID_PAIRWISE; PAIRWISE; ALL] THEN
  REWRITE_TAC[GSYM list_length] THEN
  REWRITE_TAC[ARITH_RULE `SUC 0 = 1`] THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[DEGENERACY_VALID_PAIRWISE] o
    check (fun th -> concl th = `degeneracy_valid (m - &1)
      (Dgop R)`)) THEN
  SIMP_TAC[] THEN ASM_ARITH_TAC);;

(* the elements of S_j L by position: below j those of L, at j the unit
   e_j, and above j s_j of the element of L one position lower *)
let GBAR_DEGENERACY_NTH = prove
 (`!g L n j p.
     list_length L = n /\ &0 <= j /\ j <= n /\ &0 <= p /\ p <= n
     ==> list_nth (gbar_degeneracy g j n L) (n - p) =
         (if p < j then list_nth L (n - &1 - p)
          else if p = j then simplicial_unit g j
          else degenerate_once j (list_nth L (n - p)))`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[list_length; LENGTH; gbar_degeneracy] THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `j:int = n /\ p:int = n` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[INT_SUB_REFL; INT_LT_REFL; LIST_NTH_CONS] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `&0 = n:int`)) THEN
    REWRITE_TAC[LIST_NTH_CONS];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_SUC; GSYM list_length] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `LENGTH (t:abstract_simplex list)` INT_POS) THEN
  REWRITE_TAC[GSYM list_length] THEN DISCH_TAC THEN
  ASM_CASES_TAC `p:int = n` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    REWRITE_TAC[INT_SUB_REFL] THEN
    SUBGOAL_THEN `~(n < j:int)` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[LIST_NTH_CONS] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `n - p = (n - &1 - p) + &1 /\ &0 <= n - &1 - p`
    (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[LIST_NTH_CONS] THENL
   [SUBGOAL_THEN `p < j:int` (fun th -> REWRITE_TAC[th]) THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`n - &1`; `j:int`; `p:int`]) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  COND_CASES_TAC THENL
   [SUBGOAL_THEN `n - &1 - p = (n - &1 - &1 - p) + &1 /\
                  &0 <= n - &1 - &1 - p`
      (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THENL
     [ASM_ARITH_TAC; ASM_SIMP_TAC[LIST_NTH_CONS]];
    ALL_TAC] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  AP_TERM_TAC THEN ASM_SIMP_TAC[LIST_NTH_CONS]);;

(* renames the bound variables of the abstractions over int to i, so
   that FILTER (\j. j < x) J and FILTER (\i. i < x) J are the same
   atom for the arithmetic *)
let BOUND_INT_TO_I_RULE =
  CONV_RULE(DEPTH_CONV(fun t ->
    if is_abs t && type_of(bndvar t) = `:int` &&
       not(vfree_in `i:int` (body t))
    then ALPHA_CONV `i:int` t else NO_CONV t));;

(* the invariant of gbar_list_loop for Absm (Dgop J) (Gbar l), by
   induction on n - j: in the call for the position j, acc is the list
   of the positions below j as described by V, the highest first, and
   the elements E are those of l not used yet, from the bottom (the
   ones used are the U, as many as the positions below j not in J) *)
let GBAR_LIST_LOOP = prove
 (`!g n J l V.
     degeneracy_valid n (Dgop J) /\ list_length l = n - list_length J /\
     (!p. V p =
          (if MEM p J then simplicial_unit g p
           else degenerate (Dgop (FILTER (\i. i < p) J))
                  (list_nth l ((n - list_length J) - &1 -
                               (p - list_length
                                      (FILTER (\i. i < p) J))))))
     ==> !d j E acc.
           n - j = &d /\ &0 <= j /\
           (?U. REVERSE l = APPEND U E /\
                list_length U = j - list_length (FILTER (\i. i < j) J))
                  /\
           acc = list_init j (\k. V (j - &1 - k))
           ==> gbar_list_loop g n J j E acc =
               list_init n (\k. V (n - &1 - k))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (fun vth ->
  RULE_ASSUM_TAC(REWRITE_RULE[DEGENERACY_VALID_PAIRWISE; GSYM ALL_MEM])
  THEN FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC o check (fun th ->
    is_conj(concl th))) THEN
  INDUCT_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `U:abstract_simplex list`
    STRIP_ASSUME_TAC)
  THEN ONCE_REWRITE_TAC[gbar_list_loop] THENL
   [SUBGOAL_THEN `j:int = n` SUBST_ALL_TAC THENL
     [ASM_ARITH_TAC; ASM_REWRITE_TAC[INT_GE; INT_LE_REFL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(j >= n:int)` (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[INT_GE] THEN
    UNDISCH_TAC `n - j = &(SUC d)` THEN
    REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN
    MP_TAC(SPEC `d:num` INT_POS) THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `j < n:int` ASSUME_TAC THENL
   [UNDISCH_TAC `n - j = &(SUC d)` THEN
    REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN
    MP_TAC(SPEC `d:num` INT_POS) THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `n - (j + &1) = &d
    /\ &0 <= j + &1` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `n - j = &(SUC d)` THEN
    REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(BOUND_INT_TO_I_RULE
    (SPECL [`J:int list`; `j:int`] COUNT_BELOW_STEP)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!x. CONS x (list_init j (\k. (V:int->abstract_simplex)
     (j - &1 - k))) =
        list_init (j + &1) (\k. V ((j + &1) - &1 - k)) <=> x = V j`
    ASSUME_TAC THENL
   [ASM_SIMP_TAC[LIST_INIT_CONS] THEN
    REWRITE_TAC[INT_ARITH `(j + &1) - &1 - (k + &1) = j - &1 - k`;
      INT_ARITH `(j + &1) - &1 - &0 = j`; CONS_11];
    ALL_TAC] THEN
  COND_CASES_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [EXISTS_TAC `U:abstract_simplex list` THEN ASM_REWRITE_TAC[] THEN
      INT_ARITH_TAC;
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[vth] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* a position not in J: the next element of l *)
  SUBGOAL_THEN `LENGTH (U:abstract_simplex list) <
                LENGTH (l:abstract_simplex list)` ASSUME_TAC THENL
   [MP_TAC(BOUND_INT_TO_I_RULE
      (SPECL [`J:int list`; `j:int`; `n:int`] COUNT_BELOW_STRICT)) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `FILTER (\i. i < n) J = J` SUBST1_TAC THENL
     [MATCH_MP_TAC FILTER_ALL_EQ THEN REWRITE_TAC[GSYM ALL_MEM] THEN
      ASM_MESON_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC `list_length (U:abstract_simplex list) =
                 j - list_length (FILTER (\i. i < j) J)` THEN
    UNDISCH_TAC `list_length (l:abstract_simplex list) =
                 n - list_length (J:int list)` THEN
    REWRITE_TAC[list_length; GSYM INT_OF_NUM_LT] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `?a E'. E = CONS (a:abstract_simplex) E'`
    (X_CHOOSE_THEN `a:abstract_simplex`
      (X_CHOOSE_THEN `E':abstract_simplex list` SUBST_ALL_TAC)) THENL
   [STRIP_ASSUME_TAC(ISPEC `E:abstract_simplex list` list_CASES) THENL
     [UNDISCH_TAC `REVERSE l = APPEND U (E:abstract_simplex list)` THEN
      ASM_REWRITE_TAC[APPEND_NIL] THEN DISCH_THEN(MP_TAC o AP_TERM
        `LENGTH:abstract_simplex list -> num`) THEN
      REWRITE_TAC[LENGTH_REVERSE] THEN ASM_ARITH_TAC;
      ASM_MESON_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [EXISTS_TAC `APPEND U [a:abstract_simplex]` THEN
    ASM_REWRITE_TAC[GSYM APPEND_ASSOC; APPEND] THEN
    UNDISCH_TAC `list_length (U:abstract_simplex list) =
                 j - list_length (FILTER (\i. i < j) J)` THEN
    REWRITE_TAC[list_length; LENGTH_APPEND; LENGTH; GSYM INT_OF_NUM_ADD;
      ARITH_RULE `SUC 0 = 1`] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[vth] THEN ASM_REWRITE_TAC[] THEN
  AP_TERM_TAC THEN
  (* a is the element of l at the position j - |J below j| *)
  FIRST_ASSUM(MP_TAC o AP_TERM
    `EL (LENGTH (U:abstract_simplex list)):abstract_simplex
      list->abstract_simplex`) THEN
  ASM_SIMP_TAC[EL_REVERSE_INDEX; EL_APPEND; LT_REFL; SUB_REFL;
    EL; HD] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `k:num` ASSUME_TAC o
    REWRITE_RULE[LT_EXISTS] o check (fun th ->
      concl th = `LENGTH (U:abstract_simplex list) <
                  LENGTH (l:abstract_simplex list)`)) THEN
  SUBGOAL_THEN `(n - list_length J) - &1 -
                (j - list_length (FILTER (\i. i < j) J)) = &k`
    SUBST1_TAC THENL
   [UNDISCH_TAC `list_length (U:abstract_simplex list) =
                 j - list_length (FILTER (\i. i < j) J)` THEN
    UNDISCH_TAC `list_length (l:abstract_simplex list) =
                 n - list_length (J:int list)` THEN
    ASM_REWRITE_TAC[list_length] THEN
    ASM_REWRITE_TAC[GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_SUC] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[LIST_NTH_OF_NUM] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ARITH_TAC))));;

(* the list of Absm (Dgop J) (Gbar l) has n elements, and at the
   position p the unit e_p if p is in J, and otherwise the element of l
   at the position p - |J below p|, degenerated by the indices of J
   below p (the invariant of gbar_list_loop in its first call) *)
let GBAR_LIST_ABSM_NTH = prove
 (`!g n J l.
     degeneracy_valid n (Dgop J) /\ list_length l = n - list_length J
     ==> list_length (gbar_list g n (Absm (Dgop J) (Gbar l))) = n /\
         (!p. &0 <= p /\ p < n
              ==> list_nth (gbar_list g n (Absm (Dgop J) (Gbar l)))
                    (n - &1 - p) =
                  (if MEM p J then simplicial_unit g p
                   else degenerate (Dgop (FILTER (\i. i < p) J))
                          (list_nth l
                             ((n - list_length J) - &1 -
                              (p - list_length (FILTER (\i.
                                i < p) J))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= n` ASSUME_TAC THENL
   [UNDISCH_TAC `list_length (l:abstract_simplex list) =
                 n - list_length (J:int list)` THEN
    REWRITE_TAC[list_length] THEN
    MP_TAC(SPEC `LENGTH (l:abstract_simplex list)` INT_POS) THEN
    MP_TAC(SPEC `LENGTH (J:int list)` INT_POS) THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`g:simplicial_group`; `n:int`; `J:int list`;
    `l:abstract_simplex list`;
    `\p. if MEM p J then simplicial_unit g p
         else degenerate (Dgop (FILTER (\i. i < p) J))
                (list_nth l ((n - list_length J) - &1 -
                             (p - list_length (FILTER (\i.
                               i < p) J))))`]
    GBAR_LIST_LOOP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`num_of_int n`; `&0`;
    `REVERSE l:abstract_simplex list`; `[]:abstract_simplex list`]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_SUB_RZERO; INT_LE_REFL] THEN
    CONJ_TAC THENL
     [EXISTS_TAC `[]:abstract_simplex list` THEN
      SUBGOAL_THEN `FILTER (\i. i < &0) J = []` SUBST1_TAC THENL
       [REWRITE_TAC[FILTER_EQ_NIL_ALL; GSYM ALL_MEM] THEN
        UNDISCH_TAC `degeneracy_valid n (Dgop J)` THEN
        REWRITE_TAC[DEGENERACY_VALID_PAIRWISE; GSYM ALL_MEM] THEN
        MESON_TAC[INT_NOT_LT];
        REWRITE_TAC[APPEND; list_length; LENGTH] THEN INT_ARITH_TAC];
      REWRITE_TAC[LIST_INIT_OF_NUM; list_init_num]];
    ALL_TAC] THEN
  REWRITE_TAC[gbar_list] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[LIST_LENGTH_LIST_INIT] THEN REPEAT STRIP_TAC THEN
  W(fun (_,w) -> MP_TAC(ISPECL [`n:int`; rand(rand(rator(lhand w)));
    `n - &1 - p`] LIST_NTH_LIST_INIT)) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  BETA_TAC THEN
    REWRITE_TAC[INT_ARITH `n - &1 - (n - &1 - p) = p:int`]);;

(* an element of l that the list of Absm (Dgop J) (Gbar l) uses, at the
   position p not in J, is an abstract member of the dimension
   p - |J below p| *)
let GBAR_LIST_ABSM_ELEMENT = prove
 (`!g n J l p.
     degeneracy_valid n (Dgop J)
       /\ gbar_lists g (n - list_length J) l /\
     &0 <= p /\ p < n /\ ~MEM p J
     ==> abstract_member (group_simplicial_set g)
           (p - list_length (FILTER (\i. i < p) J))
           (list_nth l ((n - list_length J) - &1 -
                        (p - list_length (FILTER (\i. i < p) J))))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GBAR_LISTS_NTH] THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[DEGENERACY_VALID_PAIRWISE;
    GSYM ALL_MEM]) THEN
  MP_TAC(BOUND_INT_TO_I_RULE
    (SPECL [`J:int list`; `&0`; `p:int`] COUNT_BELOW_MONO)) THEN
  MP_TAC(BOUND_INT_TO_I_RULE
    (SPECL [`J:int list`; `p:int`; `n:int`] COUNT_BELOW_STRICT)) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `FILTER (\i. i < n) J = J /\ FILTER (\i. i < &0) J = []`
    (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[FILTER_EQ_NIL_ALL] THEN CONJ_TAC THENL
     [MATCH_MP_TAC FILTER_ALL_EQ; ALL_TAC] THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[INT_NOT_LT];
    ALL_TAC] THEN
  REWRITE_TAC[list_length; LENGTH] THEN INT_ARITH_TAC);;

(* (b) the list of Absm (Dgop J) (Gbar l): at position p the unit e_p if
   p is in J, and otherwise the element of l at position p minus the
   number of the indices of J below p, degenerated by those indices; it
   is in L_n, the list of s_j a is S_j of the list of a, and the list of
   Absm (Dgop []) (Gbar l) is l *)
let GBAR_LIST_ABSM = prove
 (`!g n J l.
     valid_simplicial_group g /\ degeneracy_valid n (Dgop J) /\
     gbar_lists g (n - list_length J) l
     ==> (!p. &0 <= p /\ p < n
              ==> list_nth (gbar_list g n (Absm (Dgop J) (Gbar l)))
                    (n - &1 - p) =
                  (if MEM p J then simplicial_unit g p
                   else degenerate (Dgop (FILTER (\i. i < p) J))
                          (list_nth l
                             ((n - list_length J) - &1 -
                              (p - list_length (FILTER (\i.
                                i < p) J)))))) /\
         gbar_lists g n (gbar_list g n (Absm (Dgop J) (Gbar l))) /\
         (!j. &0 <= j /\ j <= n
              ==> gbar_list g (n + &1)
                    (degenerate_once j (Absm (Dgop J) (Gbar l))) =
                  gbar_degeneracy g j n
                    (gbar_list g n (Absm (Dgop J) (Gbar l)))) /\
         (J = [] ==> gbar_list g n (Absm (Dgop J) (Gbar l)) = l)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP
    VALID_SIMPLICIAL_GROUP_LAWS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GBAR_LISTS_LENGTH) THEN
  MP_TAC(SPECL [`g:simplicial_group`; `n:int`; `J:int list`;
    `l:abstract_simplex list`] GBAR_LIST_ABSM_NTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DEGENERACY_VALID_PAIRWISE;
    GSYM ALL_MEM] o check (fun th ->
      concl th = `degeneracy_valid n (Dgop J)`)) THEN
  SUBGOAL_THEN `&0 <= n` ASSUME_TAC THENL
   [MP_TAC(SPEC `LENGTH (J:int list)` INT_POS) THEN
    REWRITE_TAC[GSYM list_length] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  (* (b), membership *)
  SUBGOAL_THEN `gbar_lists g n (gbar_list g n (Absm (Dgop J) (Gbar l)))`
    ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GBAR_LISTS_NTH] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN COND_CASES_TAC THENL
     [MATCH_MP_TAC SIMPLICIAL_UNIT_MEMBER THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC DEGENERATE_ACTION_MEMBER THEN
    ASM_REWRITE_TAC[degeneracy_length] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[DEGENERACY_VALID_PAIRWISE;
       PAIRWISE_DECREASING_FILTER]
      THEN REWRITE_TAC[GSYM ALL_MEM; MEM_FILTER] THEN ASM_MESON_TAC[];
      MATCH_MP_TAC GBAR_LIST_ABSM_ELEMENT THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [(* (b), s_j a: position by position *)
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`n:int`; `J:int list`; `j:int`]
      DEGENERACY_VALID_INSERT_INDEX) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REWRITE_TAC[degenerate_once; insert_degeneracy] THEN
    MP_TAC(SPECL [`g:simplicial_group`; `n + &1`; `insert_index j J`;
      `l:abstract_simplex list`] GBAR_LIST_ABSM_NTH) THEN
    ASM_REWRITE_TAC[INT_ARITH `(n + &1) - (x + &1) = n - x`;
      INT_ARITH `(n + &1) - &1 - p = n - p`] THEN
    STRIP_TAC THEN
    MP_TAC(SPECL [`g:simplicial_group`; `n:int`;
      `gbar_list g n (Absm (Dgop J) (Gbar l))`] GBAR_LISTS_CLOSED) THEN
    ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `j:int` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP GBAR_LISTS_LENGTH) THEN
    ASM_REWRITE_TAC[LIST_EQ_INT] THEN X_GEN_TAC `i:int` THEN
      STRIP_TAC THEN
    SUBGOAL_THEN `?p. &0 <= p /\ p <= n /\ i = n - p` STRIP_ASSUME_TAC
    THENL [EXISTS_TAC `n - i:int` THEN ASM_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MP_TAC(SPECL [`g:simplicial_group`;
      `gbar_list g n (Absm (Dgop J) (Gbar l))`; `n:int`;
        `j:int`; `p:int`]
      GBAR_DEGENERACY_NTH) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `p < n + &1` (fun th -> ASM_SIMP_TAC[th]) THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[MEM_INSERT_INDEX] THEN
    ASM_CASES_TAC `p < j:int` THEN ASM_REWRITE_TAC[] THENL
     [(* below j *)
      SUBGOAL_THEN `~(p = j:int) /\ ~(j < p:int) /\ p < n`
        STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[FILTER_BELOW_INSERT_INDEX; INT_LT_IMP_LE];
      ALL_TAC] THEN
    ASM_CASES_TAC `p:int = j` THEN ASM_REWRITE_TAC[] THEN
    (* above j: the element one position lower *)
    SUBGOAL_THEN `j < p /\ &0 <= p - &1 /\ p - &1 < n /\
                  n - p = n - &1 - (p - &1) /\ j <= p - &1`
      STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[FILTER_BELOW_INSERT_INDEX] THEN
    COND_CASES_TAC THENL
     [MP_TAC(SPECL [`g:simplicial_group`; `p - &1`]
        SIMPLICIAL_UNIT_FACE_DEGENERATE) THEN
      ASM_REWRITE_TAC[INT_ARITH `(p - &1) + &1 = p`] THEN
      DISCH_THEN(MP_TAC o SPEC `j:int` o CONJUNCT2) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[list_length; LENGTH_INSERT_INDEX;
      GSYM INT_OF_NUM_SUC] THEN
    REWRITE_TAC[GSYM list_length;
      INT_ARITH `p - (x + &1) = (p - &1) - x`] THEN
    MATCH_MP_TAC DEGENERATE_INSERT_INDEX THEN
    MAP_EVERY EXISTS_TAC [`group_simplicial_set g`; `p:int`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[DEGENERACY_VALID_PAIRWISE;
       PAIRWISE_DECREASING_FILTER]
      THEN REWRITE_TAC[GSYM ALL_MEM; MEM_FILTER] THEN ASM_MESON_TAC[];
      MATCH_MP_TAC GBAR_LIST_ABSM_ELEMENT THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* J = [] *)
  DISCH_THEN SUBST_ALL_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[list_length; LENGTH; INT_SUB_RZERO]) THEN
  ASM_REWRITE_TAC[LIST_EQ_INT; list_length; LENGTH; INT_SUB_RZERO] THEN
  X_GEN_TAC `i:int` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n - &1 - i:int` o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun t -> t = `list_nth:abstract_simplex list->int->
      abstract_simplex`)) (concl th)))
  THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[INT_ARITH `n - &1 - (n - &1 - i) = i:int`; MEM; FILTER;
    LENGTH; INT_SUB_RZERO; DEGENERATE_DGOP_NIL]);;

(* degenerate by r :: R is s_r after degenerate by R *)
let DEGENERATE_DGOP_CONS = prove
 (`!r R b. degenerate (Dgop (CONS r R)) b =
           degenerate_once r (degenerate (Dgop R) b)`,
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(SPEC `b:abstract_simplex` ABSM_CASES) THEN
  REWRITE_TAC[degenerate; degenerate_once;
    compose_degeneracies; ITLIST]);;

(* degenerating by R what is left when the indices of R are removed, the
   largest first, gives the abstract member back (Lemma simpid2(b) for
   each of them) *)
let DEGENERATE_REMOVE_INDICES = prove
 (`!X R m a.
     valid_simplicial_set X /\ abstract_member X m a /\
     PAIRWISE (\a b. b < a) R /\
     (!r. MEM r R ==> MEM r (degeneracy_indices (absm_degeneracy a)))
     ==> degenerate (Dgop R)
           (ITLIST remove_degeneracy_index (REVERSE R) a) = a`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[REVERSE; ITLIST; DEGENERATE_DGOP_NIL] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[PAIRWISE; MEM; GSYM ALL_MEM] THEN STRIP_TAC THEN
  REWRITE_TAC[ITLIST_APPEND; ITLIST; DEGENERATE_DGOP_CONS] THEN
  SUBGOAL_THEN `MEM (h:int) (degeneracy_indices (absm_degeneracy a))`
    ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`X:simplicial_set`; `m:int`; `a:abstract_simplex`;
    `h:int`] FACE_OF_DEGENERACY_INDEX) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (fun th -> GEN_REWRITE_TAC RAND_CONV [th])
    ASSUME_TAC) THEN
  AP_TERM_TAC THEN FIRST_ASSUM(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `m - &1` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM(ASSUME
      `abstract_face X h m a = remove_degeneracy_index h a`)] THEN
    MATCH_MP_TAC ABSTRACT_FACE_MEMBER THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT2 o MATCH_MP
      ABSTRACT_MEMBER_INDICES) THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN
    DISCH_THEN(MP_TAC o SPEC `h:int`) THEN ASM_REWRITE_TAC[] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REMOVE_INDEX_KEEPS_BELOW THEN ASM_MESON_TAC[]);;

(* in a strictly decreasing list N, the element p is at the index
   |N| - 1 - |N below p| *)
let LIST_NTH_DECREASING_POSITION = prove
 (`!N p.
     PAIRWISE (\a b. b < a) N /\ MEM p N
     ==> &0 <= list_length N - &1 - list_length (FILTER (\k.
       k < p) N) /\
         list_length N - &1 - list_length (FILTER (\k. k < p) N) <
         list_length N /\
         list_nth N (list_length N - &1 -
                     list_length (FILTER (\k. k < p) N)) = p`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MEM; PAIRWISE; GSYM ALL_MEM] THEN
  GEN_TAC THEN STRIP_TAC THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    REWRITE_TAC[FILTER; INT_LT_REFL] THEN
    SUBGOAL_THEN `FILTER (\k. k < h) t = t:int list` SUBST1_TAC THENL
     [MATCH_MP_TAC FILTER_ALL_EQ THEN ASM_REWRITE_TAC[GSYM ALL_MEM];
      ALL_TAC] THEN
    REWRITE_TAC[list_length; LENGTH; GSYM INT_OF_NUM_SUC] THEN
    REWRITE_TAC[INT_ARITH `(x + &1) - &1 - x = &0`; LIST_NTH_CONS] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `p:int` o check (fun th ->
    is_forall(concl th) && is_conj(lhand(snd(dest_forall(concl th))))))
  THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(h < p:int)` ASSUME_TAC THENL
   [ASM_MESON_TAC[INT_LT_ANTISYM]; ALL_TAC] THEN
  ASM_REWRITE_TAC[FILTER] THEN
  REWRITE_TAC[list_length; LENGTH; GSYM INT_OF_NUM_SUC] THEN
  REWRITE_TAC[GSYM list_length] THEN STRIP_TAC THEN
  REWRITE_TAC[INT_ARITH `(x + &1) - &1 - c = (x - &1 - c) + &1`] THEN
  ASM_SIMP_TAC[LIST_NTH_CONS] THEN ASM_ARITH_TAC);;

(* (c) the list of normalize_gbar l is l *)
let GBAR_LIST_NORMALIZE = prove
 (`!g n l.
     valid_simplicial_group g /\ gbar_lists g n l
     ==> gbar_list g n (normalize_gbar g l) = l`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP
    VALID_SIMPLICIAL_GROUP_LAWS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GBAR_LISTS_LENGTH) THEN
  MP_TAC(SPECL [`g:simplicial_group`; `n:int`;
    `l:abstract_simplex list`]
    GBAR_POSITIONS_DEGENERACY) THEN
  MP_TAC(SPECL [`g:simplicial_group`; `n:int`;
    `l:abstract_simplex list`]
    NORMALIZE_GBAR) THEN
  MP_TAC(SPECL [`g:simplicial_group`; `n:int`;
    `l:abstract_simplex list`]
    GBAR_POSITIONS_DECREASING) THEN
  MP_TAC(SPEC `n:int` DOWN_POSITIONS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `K = gbar_positions g n l` THEN
  ABBREV_TAC `P = list_init n (\k. n - &1 - k)` THEN
  ABBREV_TAC `N = FILTER (\j. ~MEM j K) (P:int list)` THEN
  REPEAT(DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`g:simplicial_group`; `n:int`; `K:int list`;
    `MAP (\j. ITLIST remove_degeneracy_index
                (REVERSE (FILTER (\k. k < j) K))
                (list_nth l (n - &1 - j))) N`] GBAR_LIST_ABSM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GBAR_LISTS_LENGTH o check
    (fun th -> can (find_term ((=) `gbar_list:simplicial_group->int->
       abstract_simplex->abstract_simplex list`)) (concl th) &&
       not(is_forall(concl th)) && not(is_imp(concl th)))) THEN
  ASM_REWRITE_TAC[LIST_EQ_INT] THEN X_GEN_TAC `i:int` THEN
    STRIP_TAC THEN
  SUBGOAL_THEN `?p. &0 <= p /\ p < n /\ i = n - &1 - p` STRIP_ASSUME_TAC
  THENL [EXISTS_TAC `n - &1 - i:int` THEN ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_SIMP_TAC[] THEN
  COND_CASES_TAC THENL
   [UNDISCH_TAC `MEM (p:int) K` THEN EXPAND_TAC "K" THEN
    REWRITE_TAC[gbar_positions; MEM_FILTER] THEN MESON_TAC[];
    ALL_TAC] THEN
  (* p not in K: the element of l0 that g_p gives *)
  SUBGOAL_THEN `MEM (p:int) N` ASSUME_TAC THENL
   [EXPAND_TAC "N" THEN ASM_REWRITE_TAC[MEM_FILTER]; ALL_TAC] THEN
  MP_TAC(BOUND_INT_TO_I_RULE(SPECL [`g:simplicial_group`; `n:int`;
    `l:abstract_simplex list`; `n:int`] GBAR_POSITIONS_COUNT)) THEN
  MP_TAC(BOUND_INT_TO_I_RULE(SPECL [`g:simplicial_group`; `n:int`;
    `l:abstract_simplex list`; `p:int`] GBAR_POSITIONS_COUNT)) THEN
  ASM_SIMP_TAC[INT_LE_REFL; INT_LT_IMP_LE] THEN
  SUBGOAL_THEN `FILTER (\i. i < n) K = K /\ FILTER (\i. i < n) N = N`
    (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN MATCH_MP_TAC FILTER_ALL_EQ THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN EXPAND_TAC "N" THEN
    REWRITE_TAC[MEM_FILTER] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `(n - list_length K) - &1 -
    (p - list_length (FILTER (\i. i < p) K)) =
    list_length N - &1 - list_length (FILTER (\i. i < p) N)`
    SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(BOUND_INT_TO_I_RULE
    (SPECL [`N:int list`; `p:int`] LIST_NTH_DECREASING_POSITION)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "N" THEN
    ASM_SIMP_TAC[PAIRWISE_DECREASING_FILTER];
    STRIP_TAC] THEN
  ASM_SIMP_TAC[LIST_NTH_MAP] THEN
  MATCH_MP_TAC DEGENERATE_REMOVE_INDICES THEN
  MAP_EVERY EXISTS_TAC [`group_simplicial_set g`; `p:int`] THEN
  ASM_SIMP_TAC[PAIRWISE_DECREASING_FILTER] THEN CONJ_TAC THENL
   [UNDISCH_TAC `gbar_lists g n l` THEN REWRITE_TAC[GBAR_LISTS_NTH] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  EXPAND_TAC "K" THEN REWRITE_TAC[MEM_FILTER; gbar_positions] THEN
  ASM_MESON_TAC[]);;

(* W-bar G is a simplicial set given by its members, the base point
   Gbar [] and its faces *)
let CLASSIFYING_SET_SMST = prove
 (`!g. ?mem fc. classifying_simplicial_set g = Smst mem (Gbar []) fc`,
  GEN_TAC THEN REWRITE_TAC[classifying_simplicial_set;
    simplicial_set] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN MESON_TAC[]);;

(* the members of W-bar G: the Gbar l with l in L_n whose normalization
   has no degeneracy (the definition of the membership) *)
let CLASSIFYING_SET_MEMBER = prove
 (`!g n x.
     simplicial_member (classifying_simplicial_set g) n x <=>
     ?l. x = Gbar l /\ gbar_lists g n l /\
         absm_degeneracy (normalize_gbar g l) = Dgop []`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[classifying_simplicial_set; simplicial_set;
    simplicial_member] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    REWRITE_TAC[simplicial_member] THEN
  STRUCT_CASES_TAC(SPEC `x:simplex` (CONJUNCT1(cases "simplex"))) THEN
  REWRITE_TAC[distinctness "simplex"; injectivity "simplex"] THEN
  REWRITE_TAC[UNWIND_THM1; GSYM gbar_lists] THEN
  STRUCT_CASES_TAC(SPEC `normalize_gbar g a` ABSM_CASES) THEN
  STRUCT_CASES_TAC(SPEC `d:degeneracy` DGOP_CASES) THEN
  STRUCT_CASES_TAC(ISPEC `l:int list` list_CASES) THEN
  REWRITE_TAC[absm_degeneracy; injectivity "degeneracy";
    NOT_CONS_NIL] THEN
  REWRITE_TAC[gbar_lists]);;

(* the faces of the members of W-bar G *)
let CLASSIFYING_SET_FACE = prove
 (`!g i n l.
     face (classifying_simplicial_set g) i n (Gbar l) =
     normalize_gbar g (gbar_face g i n l)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[classifying_simplicial_set; simplicial_set; face] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[face] THEN
  REWRITE_TAC[gbar_face] THEN COND_CASES_TAC THEN REWRITE_TAC[]);;

(* the degenerate positions of the list of Absm (Dgop J) (Gbar l) are
   compose_degeneracies J of those of l: the list is S_J l (Lemma
   Normalization (b), with Lemma "Lists of W-bar G" (c)) *)
let GBAR_LIST_ABSM_POSITIONS = prove
 (`!g J n l.
     valid_simplicial_group g /\ degeneracy_valid n (Dgop J) /\
     gbar_lists g (n - list_length J) l
     ==> Dgop (gbar_positions g n (gbar_list g n (Absm (Dgop J)
       (Gbar l)))) =
         compose_degeneracies (Dgop J)
           (Dgop (gbar_positions g (n - list_length J) l))`,
  GEN_TAC THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[list_length; LENGTH; INT_SUB_RZERO;
     COMPOSE_DEGENERACIES]
    THEN REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`g:simplicial_group`; `n:int`; `[]:int list`;
      `l:abstract_simplex list`] GBAR_LIST_ABSM) THEN
    ASM_REWRITE_TAC[list_length; LENGTH; INT_SUB_RZERO] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[DEGENERACY_VALID_PAIRWISE; PAIRWISE; ALL;
    GSYM ALL_MEM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `degeneracy_valid (n - &1) (Dgop t) /\ &0 <= h /\
                h <= n - &1 /\ n = (n - &1) + &1 /\
                n - list_length (CONS h t) = (n - &1) - list_length t`
    STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[DEGENERACY_VALID_PAIRWISE; GSYM ALL_MEM;
      list_length; LENGTH; GSYM INT_OF_NUM_SUC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
      TRY INT_ASM_ARITH_TAC THEN
    ASM_MESON_TAC[INT_ARITH `x < h /\ h < n ==> x < n - &1`];
    ALL_TAC] THEN
  SUBGOAL_THEN `Absm (Dgop (CONS h t)) (Gbar l) =
                degenerate_once h (Absm (Dgop t) (Gbar l))`
    SUBST1_TAC THENL
   [REWRITE_TAC[degenerate_once; insert_degeneracy] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC INSERT_INDEX_HEAD THEN
    ASM_REWRITE_TAC[GSYM ALL_MEM];
    ALL_TAC] THEN
  REWRITE_TAC[ASSUME
    `n - list_length (CONS (h:int) t) = (n - &1) - list_length t`] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME
    `n - list_length (CONS (h:int) t) = (n - &1) - list_length t`]) THEN
  MP_TAC(SPECL [`g:simplicial_group`; `n - &1`; `t:int list`;
    `l:abstract_simplex list`] GBAR_LIST_ABSM) THEN
  ASM_REWRITE_TAC[INT_ARITH `(n - &1) + &1 = n`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(SPECL [`g:simplicial_group`; `n - &1`;
    `gbar_list g (n - &1) (Absm (Dgop t) (Gbar l))`]
    GBAR_POSITIONS_DEGENERACY) THEN
  ASM_SIMP_TAC[INT_ARITH `(n - &1) + &1 = n`] THEN
    DISCH_THEN(K ALL_TAC) THEN
  REWRITE_TAC[compose_degeneracies; ITLIST] THEN
  REWRITE_TAC[GSYM compose_degeneracies] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`n - &1`; `l:abstract_simplex
    list`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[insert_degeneracy]);;

(* S_J is injective on the lists, since D_j S_j is the identity *)
let GBAR_LIST_ABSM_INJECTIVE = prove
 (`!g J n l l'.
     valid_simplicial_group g /\ degeneracy_valid n (Dgop J) /\
     gbar_lists g (n - list_length J) l /\
     gbar_lists g (n - list_length J) l' /\
     gbar_list g n (Absm (Dgop J) (Gbar l)) =
     gbar_list g n (Absm (Dgop J) (Gbar l'))
     ==> l = l'`,
  GEN_TAC THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[list_length; LENGTH; INT_SUB_RZERO] THEN
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`g:simplicial_group`; `n:int`; `[]:int list`;
      `l:abstract_simplex list`] GBAR_LIST_ABSM) THEN
    MP_TAC(SPECL [`g:simplicial_group`; `n:int`; `[]:int list`;
      `l':abstract_simplex list`] GBAR_LIST_ABSM) THEN
    ASM_REWRITE_TAC[list_length; LENGTH; INT_SUB_RZERO] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[DEGENERACY_VALID_PAIRWISE; PAIRWISE; ALL;
    GSYM ALL_MEM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `degeneracy_valid (n - &1) (Dgop t) /\ &0 <= h /\
                h <= n - &1 /\ n = (n - &1) + &1 /\
                n - list_length (CONS h t) = (n - &1) - list_length t`
    STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[DEGENERACY_VALID_PAIRWISE; GSYM ALL_MEM;
      list_length; LENGTH; GSYM INT_OF_NUM_SUC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
      TRY INT_ASM_ARITH_TAC THEN
    ASM_MESON_TAC[INT_ARITH `x < h /\ h < n ==> x < n - &1`];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. Absm (Dgop (CONS h t)) x =
                    degenerate_once h (Absm (Dgop t) x)`
    (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [REWRITE_TAC[degenerate_once; insert_degeneracy] THEN
    GEN_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC INSERT_INDEX_HEAD THEN
    ASM_REWRITE_TAC[GSYM ALL_MEM];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME
    `n - list_length (CONS (h:int) t) = (n - &1) - list_length t`]) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `n - &1` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`g:simplicial_group`; `n - &1`; `t:int list`;
    `l:abstract_simplex list`] GBAR_LIST_ABSM) THEN
  MP_TAC(SPECL [`g:simplicial_group`; `n - &1`; `t:int list`;
    `l':abstract_simplex list`] GBAR_LIST_ABSM) THEN
  ASM_REWRITE_TAC[INT_ARITH `(n - &1) + &1 = n`] THEN
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC `gbar_list g n (degenerate_once h (Absm (Dgop t)
    (Gbar l))) =
               gbar_list g n (degenerate_once h (Absm (Dgop t)
                 (Gbar l')))`
  THEN ASM_SIMP_TAC[] THEN
  DISCH_THEN(MP_TAC o AP_TERM `gbar_face g h n`) THEN
  SUBGOAL_THEN `h <= n:int` ASSUME_TAC THENL
   [INT_ASM_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY (fun t ->
    MP_TAC(SPECL [`g:simplicial_group`; `n - &1`; t]
      GBAR_FACE_DEGENERACY) THEN
    ASM_REWRITE_TAC[INT_ARITH `(n - &1) + &1 = n`] THEN
    DISCH_THEN(MP_TAC o SPECL [`h:int`; `h:int`]) THEN
    ASM_REWRITE_TAC[INT_LT_REFL] THEN DISCH_THEN SUBST1_TAC)
   [`gbar_list g (n - &1) (Absm (Dgop t) (Gbar l))`;
    `gbar_list g (n - &1) (Absm (Dgop t) (Gbar l'))`] THEN
  REWRITE_TAC[]);;

(* (d) the members of W-bar G are the Gbar l with l in L_n without
   degenerate positions; normalize_gbar l is an abstract member; and an
   abstract member a has its list in L_n, with K of it the degeneracy of
   a, and is normalize_gbar of its list *)
let CLASSIFYING_MEMBERS = prove
 (`!g. valid_simplicial_group g
       ==> (!n l. simplicial_member (classifying_simplicial_set g) n
                    (Gbar l) <=>
                  gbar_lists g n l /\ gbar_positions g n l = []) /\
           (!n l. gbar_lists g n l
                  ==> abstract_member (classifying_simplicial_set g) n
                        (normalize_gbar g l)) /\
           (!n a. abstract_member (classifying_simplicial_set g) n a
                  ==> gbar_lists g n (gbar_list g n a) /\
                      gbar_positions g n (gbar_list g n a) =
                      degeneracy_indices (absm_degeneracy a) /\
                      normalize_gbar g (gbar_list g n a) = a)`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP
    VALID_SIMPLICIAL_GROUP_LAWS) THEN
  (* the first claim: the definition of the membership, with (a) *)
  SUBGOAL_THEN
   `!n l. simplicial_member (classifying_simplicial_set g) n
     (Gbar l) <=>
          gbar_lists g n l /\ gbar_positions g n l = []`
    ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    REWRITE_TAC[CLASSIFYING_SET_MEMBER; injectivity "simplex";
      UNWIND_THM1] THEN
    ASM_CASES_TAC `gbar_lists g n l` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`g:simplicial_group`; `n:int`;
      `l:abstract_simplex list`]
      NORMALIZE_GBAR) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    REWRITE_TAC[absm_degeneracy; injectivity "degeneracy"];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  (* gen l is an abstract member: S_K l0 = l, and counting the indices
     of K(l) = K(S_K l0) gives K(l0) = [] *)
  SUBGOAL_THEN
   `!n l. gbar_lists g n l
          ==> abstract_member (classifying_simplicial_set g) n
                (normalize_gbar g l)`
    ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`g:simplicial_group`; `n:int`;
      `l:abstract_simplex list`]
      NORMALIZE_GBAR) THEN
    MP_TAC(SPECL [`g:simplicial_group`; `n:int`;
      `l:abstract_simplex list`]
      GBAR_LIST_NORMALIZE) THEN
    MP_TAC(SPECL [`g:simplicial_group`; `n:int`;
      `l:abstract_simplex list`]
      GBAR_POSITIONS_DEGENERACY) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `K = gbar_positions g n l` THEN
    ABBREV_TAC `l0 = MAP (\j. ITLIST remove_degeneracy_index
                               (REVERSE (FILTER (\k. k < j) K))
                               (list_nth l (n - &1 - j)))
                       (FILTER (\j. ~MEM j K)
                          (list_init n (\k. n - &1 - k)))` THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[ABSTRACT_MEMBER_ABSM] THEN
    REWRITE_TAC[degeneracy_length] THEN
    MP_TAC(SPECL [`g:simplicial_group`; `K:int list`; `n:int`;
      `l0:abstract_simplex list`] GBAR_LIST_ABSM_POSITIONS) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `gbar_list g n (normalize_gbar g l) = l` THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o AP_TERM `degeneracy_length`) THEN
    REWRITE_TAC[COMPOSE_DEGENERACIES; degeneracy_length] THEN
    REWRITE_TAC[INT_ARITH `x = x + y <=> y = &0`; list_length;
      INT_OF_NUM_EQ; LENGTH_EQ_NIL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  (* an abstract member a = Absm J (Gbar l) has the list S_J l *)
  REPEAT GEN_TAC THEN
  MP_TAC(SPEC `a:abstract_simplex` ABSM_CASES) THEN
  DISCH_THEN(X_CHOOSE_THEN `d:degeneracy` (X_CHOOSE_THEN `y:simplex`
    SUBST1_TAC)) THEN
  MP_TAC(SPEC `d:degeneracy` DGOP_CASES) THEN
  DISCH_THEN(X_CHOOSE_THEN `l':int list` SUBST1_TAC) THEN
  REWRITE_TAC[ABSTRACT_MEMBER_ABSM; degeneracy_length] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  MP_TAC(SPEC `y:simplex` (CONJUNCT1(cases "simplex"))) THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[] THEN
  TRY(REWRITE_TAC[CLASSIFYING_SET_MEMBER; distinctness "simplex"] THEN
      NO_TAC) THEN
  SPEC_TAC(`a:abstract_simplex list`,`l:abstract_simplex list`) THEN
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`g:simplicial_group`; `n:int`; `l':int list`;
    `l:abstract_simplex list`] GBAR_LIST_ABSM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[absm_degeneracy; degeneracy_indices] THEN
  (* K of the list is l' *)
  SUBGOAL_THEN
   `gbar_positions g n (gbar_list g n (Absm (Dgop l') (Gbar l))) = l'`
    ASSUME_TAC THENL
   [MP_TAC(SPECL [`g:simplicial_group`; `l':int list`; `n:int`;
      `l:abstract_simplex list`] GBAR_LIST_ABSM_POSITIONS) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`n:int`; `Dgop l'`]
      COMPOSE_DEGENERACIES_RIGHT_IDENTITY) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `gbar_lists g (n - list_length (l':int list)) l` THEN
      DISCH_THEN(MP_TAC o MATCH_MP GBAR_LISTS_LENGTH) THEN
      MP_TAC(SPEC `LENGTH (l':int list)` INT_POS) THEN
      REWRITE_TAC[list_length] THEN INT_ARITH_TAC;
      DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[injectivity "degeneracy"]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  (* gen of the list: the same degeneracy, and l by injectivity *)
  MP_TAC(SPECL [`g:simplicial_group`; `n:int`;
    `gbar_list g n (Absm (Dgop l') (Gbar l))`] NORMALIZE_GBAR) THEN
  MP_TAC(SPECL [`g:simplicial_group`; `n:int`;
    `gbar_list g n (Absm (Dgop l') (Gbar l))`] GBAR_LIST_NORMALIZE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `l1 = MAP (\j. ITLIST remove_degeneracy_index
                              (REVERSE (FILTER (\k. k < j) l'))
                              (list_nth (gbar_list g n
                                 (Absm (Dgop l') (Gbar l)))
                                   (n - &1 - j)))
                     (FILTER (\j. ~MEM j l')
                        (list_init n (\k. n - &1 - k)))` THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[injectivity "abstract_simplex";
    injectivity "simplex"] THEN
  MATCH_MP_TAC GBAR_LIST_ABSM_INJECTIVE THEN
  MAP_EVERY EXISTS_TAC [`g:simplicial_group`; `l':int list`;
    `n:int`] THEN
  ASM_MESON_TAC[]);;

(* the normalization of l in L_n is Absm (Dgop K(l)) (Gbar l0) for some
   l0 in L_(n - |K(l)|) (Lemma Normalization (a)) *)
let NORMALIZE_GBAR_EXISTS = prove
 (`!g n l.
     valid_simplicial_group g /\ gbar_lists g n l
     ==> ?l0. normalize_gbar g l =
              Absm (Dgop (gbar_positions g n l)) (Gbar l0) /\
              gbar_lists g (n - list_length (gbar_positions g n l)) l0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`g:simplicial_group`; `n:int`;
    `l:abstract_simplex list`]
    NORMALIZE_GBAR) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

(* (e) normalize_gbar (S_j l) = s_j (normalize_gbar l) *)
let NORMALIZE_GBAR_DEGENERACY = prove
 (`!g n l j.
     valid_simplicial_group g /\ gbar_lists g n l /\ &0 <= j /\ j <= n
     ==> normalize_gbar g (gbar_degeneracy g j n l) =
         degenerate_once j (normalize_gbar g l)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP
    VALID_SIMPLICIAL_GROUP_LAWS) THEN
  MP_TAC(SPECL [`g:simplicial_group`; `n:int`;
    `l:abstract_simplex list`]
    GBAR_LISTS_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `j:int` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`g:simplicial_group`; `n:int`;
    `l:abstract_simplex list`]
    GBAR_POSITIONS_DEGENERACY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (MP_TAC o SPEC `j:int`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`g:simplicial_group`; `n:int`;
    `l:abstract_simplex list`]
    NORMALIZE_GBAR_EXISTS) THEN
  MP_TAC(SPECL [`g:simplicial_group`; `n + &1`;
    `gbar_degeneracy g j n l`] NORMALIZE_GBAR_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `l1:abstract_simplex list`
    STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `l0:abstract_simplex list`
    STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`n:int`; `gbar_positions g n l`; `j:int`]
    DEGENERACY_VALID_INSERT_INDEX) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME
    `list_length (insert_index j (gbar_positions g n l)) =
     list_length (gbar_positions g n l) + &1`;
    INT_ARITH `(n + &1) - (x + &1) = n - x`]) THEN
  ASM_REWRITE_TAC[degenerate_once; insert_degeneracy;
    injectivity "abstract_simplex"; injectivity "simplex"] THEN
  MATCH_MP_TAC GBAR_LIST_ABSM_INJECTIVE THEN
  MAP_EVERY EXISTS_TAC [`g:simplicial_group`;
    `insert_index j (gbar_positions g n l)`; `n + &1`] THEN
  MP_TAC(SPECL [`n:int`; `gbar_positions g n l`; `j:int`]
    DEGENERACY_VALID_INSERT_INDEX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  ASM_REWRITE_TAC[INT_ARITH `(n + &1) - (x + &1) = n - x`] THEN
  (* both lists are S_j l: by (c), and by (b) and (c) *)
  MP_TAC(SPECL [`g:simplicial_group`; `n + &1`;
    `gbar_degeneracy g j n l`] GBAR_LIST_NORMALIZE) THEN
  MP_TAC(SPECL [`g:simplicial_group`; `n:int`;
    `l:abstract_simplex list`]
    GBAR_LIST_NORMALIZE) THEN
  MP_TAC(SPECL [`g:simplicial_group`; `n:int`; `gbar_positions g n l`;
    `l0:abstract_simplex list`] GBAR_LIST_ABSM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `j:int` o CONJUNCT1 o CONJUNCT2 o
    CONJUNCT2) THEN
  ASM_REWRITE_TAC[degenerate_once; insert_degeneracy] THEN
  REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[]);;

(* the conditions of Lemma Presentations for W-bar G, presented by the
   lists L_n with the faces D_i, the degeneracies S_j and gen (Theorem
   "W-bar G", first part of the proof) *)
let CLASSIFYING_SET_PRESENTATION = prove
 (`!g mem fc.
     valid_simplicial_group g /\
     classifying_simplicial_set g = Smst mem (Gbar []) fc
     ==> (!n x. mem n x ==> &0 <= n) /\ mem (&0) (Gbar []) /\
         (!n l. gbar_lists g n l
                ==> abstract_member (Smst mem (Gbar []) fc) n
                      (normalize_gbar g l)) /\
         (!n l i. gbar_lists g n l /\ &1 <= n /\ &0 <= i /\ i <= n
                  ==> gbar_lists g (n - &1) (gbar_face g i n l)) /\
         (!n x. mem n x
                ==> ?l. gbar_lists g n l /\
                        normalize_gbar g l = Absm (Dgop []) x) /\
         (!n l x i. gbar_lists g n l /\
                    normalize_gbar g l = Absm (Dgop []) x /\
                    &1 <= n /\ &0 <= i /\ i <= n
                    ==> fc i n x = normalize_gbar g (gbar_face
                      g i n l)) /\
         (!n l k. gbar_lists g n l /\
                  MEM k (degeneracy_indices
                           (absm_degeneracy (normalize_gbar g l)))
                  ==> l = gbar_degeneracy g k (n - &1) (gbar_face
                    g k n l)) /\
         (!n l j. gbar_lists g n l /\ &0 <= j /\ j <= n
                  ==> normalize_gbar g (gbar_degeneracy g j n l) =
                      degenerate_once j (normalize_gbar g l)) /\
         (!n l i j. gbar_lists g n l /\ &2 <= n /\ &0 <= i /\ i < j /\
                    j <= n
                    ==> gbar_face g i (n - &1) (gbar_face g j n l) =
                        gbar_face g (j - &1) (n - &1) (gbar_face
                          g i n l)) /\
         (!n l i j. gbar_lists g n l /\ &0 <= j /\ j <= n /\ &0 <= i /\
                    i <= n + &1
                    ==> gbar_face g i (n + &1)
                      (gbar_degeneracy g j n l) =
                        (if i < j
                         then gbar_degeneracy g (j - &1) (n - &1)
                                (gbar_face g i n l)
                         else if i = j \/ i = j + &1 then l
                         else gbar_degeneracy g j (n - &1)
                                (gbar_face g (i - &1) n l)))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP
    VALID_SIMPLICIAL_GROUP_LAWS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CLASSIFYING_MEMBERS) THEN
  SUBGOAL_THEN `gbar_positions g (&0) [] = []` ASSUME_TAC THENL
   [REWRITE_TAC[gbar_positions; DOWN_POSITIONS; FILTER]; ALL_TAC] THEN
  (* the members are the Gbar l with K(l) = [], of length n *)
  SUBGOAL_THEN
   `!n x. simplicial_member (classifying_simplicial_set g) n x <=>
          ?l. x = Gbar l /\ gbar_lists g n l
            /\ gbar_positions g n l = []`
    ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    MP_TAC(SPEC `x:simplex` (CONJUNCT1(cases "simplex"))) THEN
    STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
    ASM_REWRITE_TAC[CLASSIFYING_SET_MEMBER; distinctness "simplex";
      injectivity "simplex"] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  ASSUME_TAC(SPEC `g:simplicial_group` CLASSIFYING_SET_FACE) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl
      th) = `classifying_simplicial_set g`)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[simplicial_member; face]) THEN
  REPEAT CONJ_TAC THENL
   [(* members have dimension >= 0 *)
    ASM_MESON_TAC[GBAR_LISTS_LENGTH];
    (* Gbar [] is a member of dimension 0 *)
    ASM_REWRITE_TAC[GBAR_LISTS_CONS];
    ASM_REWRITE_TAC[];
    MESON_TAC[GBAR_LISTS_CLOSED; ASSUME `valid_simplicial_group g`];
    (* a member Gbar l is gen l *)
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    EXISTS_TAC `l:abstract_simplex list` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`g:simplicial_group`; `n:int`;
      `l:abstract_simplex list`] NORMALIZE_GBAR) THEN
    ASM_SIMP_TAC[];
    (* the faces of a member *)
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`g:simplicial_group`; `n:int`;
      `l:abstract_simplex list`] NORMALIZE_GBAR) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `gbar_positions g n l = []` ASSUME_TAC THENL
     [ASM_MESON_TAC[injectivity "abstract_simplex";
        injectivity "degeneracy"];
      ALL_TAC] THEN
    SUBGOAL_THEN `x = Gbar l` SUBST1_TAC THENL
     [ASM_MESON_TAC[injectivity "abstract_simplex"]; ASM_REWRITE_TAC[]];
    (* (5): the degeneracy of gen l is K(l) *)
    REPEAT STRIP_TAC THEN MATCH_MP_TAC GBAR_POSITIONS_SPLIT THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`g:simplicial_group`; `n:int`;
      `l:abstract_simplex list`] NORMALIZE_GBAR) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
      UNDISCH_TAC `MEM k (degeneracy_indices
                     (absm_degeneracy (normalize_gbar g l)))` THEN
      REWRITE_TAC[CONJUNCT1 th; absm_degeneracy; degeneracy_indices]);
    ASM_MESON_TAC[NORMALIZE_GBAR_DEGENERACY];
    ASM_MESON_TAC[GBAR_LISTS_IDENTITIES];
    ASM_MESON_TAC[GBAR_LISTS_IDENTITIES]]);;

(* ------------------------------------------------------------------------- *)
(* Theorem "VALID_CLASSIFYING_SET".                                          *)
(* ------------------------------------------------------------------------- *)

(* W-bar G is a valid simplicial set, it is reduced, its faces are those
   of the lists, and it has no members of dimension 1 if G is reduced *)
let VALID_CLASSIFYING_SET = prove
 (`!g. valid_simplicial_group g
       ==> valid_simplicial_set (classifying_simplicial_set g) /\
           reduced_simplicial_set (classifying_simplicial_set g) /\
           (!n l i. gbar_lists g n l /\ &1 <= n /\ &0 <= i /\ i <= n
                    ==> abstract_face (classifying_simplicial_set g) i n
                          (normalize_gbar g l) =
                        normalize_gbar g (gbar_face g i n l)) /\
           (reduced_simplicial_set (group_simplicial_set g)
            ==> !x. ~simplicial_member (classifying_simplicial_set g)
                       (&1) x)`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP
    VALID_SIMPLICIAL_GROUP_LAWS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CLASSIFYING_MEMBERS) THEN
  SUBGOAL_THEN `gbar_positions g (&0) [] = []` ASSUME_TAC THENL
   [REWRITE_TAC[gbar_positions; DOWN_POSITIONS; FILTER]; ALL_TAC] THEN
  (* the members are the Gbar l with K(l) = [], of length n *)
  SUBGOAL_THEN
   `!n x. simplicial_member (classifying_simplicial_set g) n x <=>
          ?l. x = Gbar l /\ gbar_lists g n l
            /\ gbar_positions g n l = []`
    ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    MP_TAC(SPEC `x:simplex` (CONJUNCT1(cases "simplex"))) THEN
    STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
    ASM_REWRITE_TAC[CLASSIFYING_SET_MEMBER; distinctness "simplex";
      injectivity "simplex"] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  ASSUME_TAC(SPEC `g:simplicial_group` CLASSIFYING_SET_FACE) THEN
  MP_TAC(SPEC `g:simplicial_group` CLASSIFYING_SET_SMST) THEN
  DISCH_THEN(X_CHOOSE_THEN `mem:int->simplex->bool`
    (X_CHOOSE_THEN `fc:int->int->simplex->abstract_simplex`
      ASSUME_TAC)) THEN
  MP_TAC(SPECL [`g:simplicial_group`; `mem:int->simplex->bool`;
    `fc:int->int->simplex->abstract_simplex`]
    CLASSIFYING_SET_PRESENTATION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl
      th) = `classifying_simplicial_set g`)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[simplicial_member; face]) THEN
  REWRITE_TAC[simplicial_member] THEN
  (* Lemma Presentation with N l = gen l *)
  MP_TAC(ISPECL [`mem:int->simplex->bool`; `Gbar []`;
    `fc:int->int->simplex->abstract_simplex`; `gbar_lists g`;
    `gbar_face g`; `gbar_degeneracy g`; `normalize_gbar g`]
    PRESENTATION) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [(* the only member of dimension 0 is Gbar [] *)
    REWRITE_TAC[reduced_simplicial_set; simplicial_member;
      base_point] THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[injectivity "simplex"] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP GBAR_LISTS_LENGTH) THEN
    REWRITE_TAC[list_length; INT_OF_NUM_EQ; LENGTH_EQ_NIL];
    ALL_TAC] THEN
  (* if F is reduced, a list of L_1 is [e_0], with the degenerate
     position 0 *)
  DISCH_TAC THEN ASM_REWRITE_TAC[NOT_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:simplex`; `l:abstract_simplex list`] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`g:simplicial_group`; `&1`; `l:abstract_simplex list`]
    GBAR_LISTS_CONS_CASES) THEN
  ASM_REWRITE_TAC[INT_LE_REFL; INT_SUB_REFL] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:abstract_simplex` (X_CHOOSE_THEN
    `l':abstract_simplex list` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `l':abstract_simplex list = []` SUBST_ALL_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP GBAR_LISTS_LENGTH) THEN
    REWRITE_TAC[list_length; INT_OF_NUM_EQ; LENGTH_EQ_NIL];
    ALL_TAC] THEN
  SUBGOAL_THEN `b = simplicial_unit g (&0)` SUBST_ALL_TAC THENL
   [MP_TAC(SPEC `group_simplicial_set g` REDUCED_SIMPLICIAL_SET) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `b:abstract_simplex` o CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[SIMPLICIAL_UNIT_ABSM; LIST_INIT_OF_NUM; list_init_num];
    ALL_TAC] THEN
  MP_TAC(SPECL [`g:simplicial_group`; `&0`; `simplicial_unit g (&0)`;
    `[]:abstract_simplex list`] GBAR_LIST_CLAUSES) THEN
  ASM_REWRITE_TAC[INT_LE_REFL; INT_ADD_LID] THEN
  DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN
  UNDISCH_TAC `gbar_positions g (&1) l = []` THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[APPEND; GSYM NOT_CONS_NIL]);;

(* the componentwise product of two lists of W-bar G of length n: the
   product of the heads in dimension n - 1, then the product of the
   tails as lists of length n - 1 *)
let GBAR_PRODUCT_CONS = prove
 (`(!g n. list_mapi (\k (x,y). simplicial_product g (n - &1 - k) x y)
            (ZIP [] []) = []) /\
   (!g n a a' l l'.
      list_mapi (\k (x,y). simplicial_product g (n - &1 - k) x y)
        (ZIP (CONS a l) (CONS a' l')) =
      CONS (simplicial_product g (n - &1) a a')
        (list_mapi (\k (x,y). simplicial_product g ((n - &1) - &1 - k)
                                x y)
           (ZIP l l')))`,
  REWRITE_TAC[list_mapi; ZIP; list_mapi_from] THEN REPEAT GEN_TAC THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  REWRITE_TAC[INT_SUB_RZERO; CONS_11; INT_ADD_LID] THEN
  GEN_REWRITE_TAC LAND_CONV [LIST_MAPI_FROM_SHIFT] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN BETA_TAC THEN
  REWRITE_TAC[INT_ARITH `n - &1 - (&1 + j) = (n - &1) - &1 - j`]);;

(* the componentwise inverse of a list of W-bar G of length n, likewise *)
let GBAR_INVERSE_CONS = prove
 (`(!g n. list_mapi (\k x. simplicial_inverse g (n - &1 - k) x) [] =
          []) /\
   (!g n a l.
      list_mapi (\k x. simplicial_inverse g (n - &1 - k) x) (CONS a l) =
      CONS (simplicial_inverse g (n - &1) a)
        (list_mapi (\k x. simplicial_inverse g ((n - &1) - &1 - k) x)
           l))`,
  REWRITE_TAC[list_mapi; list_mapi_from] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[INT_SUB_RZERO; CONS_11; INT_ADD_LID] THEN
  GEN_REWRITE_TAC LAND_CONV [LIST_MAPI_FROM_SHIFT] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN BETA_TAC THEN
  REWRITE_TAC[INT_ARITH `n - &1 - (&1 + j) = (n - &1) - &1 - j`]);;

(* the list of the units [e_(n-1); ...; e_0] *)
let GBAR_UNITS_CONS = prove
 (`(!g. list_init (&0) (\k. simplicial_unit g (&0 - &1 - k)) = []) /\
   (!g n. &1 <= n
          ==> list_init n (\k. simplicial_unit g (n - &1 - k)) =
              CONS (simplicial_unit g (n - &1))
                (list_init (n - &1)
                   (\k. simplicial_unit g ((n - &1) - &1 - k))))`,
  REWRITE_TAC[LIST_INIT_OF_NUM; list_init_num] THEN
    REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`n - &1`; `\k. simplicial_unit g (n - &1 - k)`]
    LIST_INIT_CONS) THEN
  ASM_REWRITE_TAC[INT_ARITH `&1 <= n ==> &0 <= n - &1`;
    INT_ARITH `(n - &1) + &1 = n`] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[INT_SUB_RZERO;
    INT_ARITH `n - &1 - (k + &1) = (n - &1) - &1 - k`]);;

(* splits the lists of W-bar G of the goal into [] and a :: l, and
   rules out the cases where the lengths differ *)
let GBAR_LIST_CASES_TAC vs =
  MAP_EVERY (fun v ->
    STRIP_ASSUME_TAC(ISPEC v list_CASES) THEN
    FIRST_X_ASSUM SUBST_ALL_TAC) vs THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GBAR_LISTS_CONS]) THEN
  REWRITE_TAC[GBAR_LISTS_CONS; GBAR_PRODUCT_CONS;
    GBAR_INVERSE_CONS] THEN
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC o check
    (is_conj o concl))) THEN
  TRY(MATCH_MP_TAC(TAUT `F ==> p`) THEN ASM_ARITH_TAC);;

(* the lists of W-bar G of length n are closed under the componentwise
   products and inverses *)
let GBAR_PRODUCT_LISTS = prove
 (`!g. valid_simplicial_group g
       ==> !l n.
             gbar_lists g n l
             ==> (!l'. gbar_lists g n l'
                       ==> gbar_lists g n
                             (list_mapi (\k (x,y). simplicial_product g
                                                     (n - &1 - k) x y)
                                (ZIP l l'))) /\
                 gbar_lists g n
                   (list_mapi (\k x. simplicial_inverse g
                     (n - &1 - k) x)
                      l)`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    VALID_SIMPLICIAL_GROUP_LAWS) THEN
  LIST_INDUCT_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  (CONJ_TAC THENL [GEN_TAC THEN DISCH_TAC; ALL_TAC]) THEN
  TRY(GBAR_LIST_CASES_TAC [`l':abstract_simplex list`] THEN
      ASM_SIMP_TAC[] THEN NO_TAC) THEN
  GBAR_LIST_CASES_TAC [] THEN ASM_SIMP_TAC[]);;

(* the componentwise product is associative *)
let GBAR_PRODUCT_ASSOC = prove
 (`!g. valid_simplicial_group g
       ==> !l n l' l''.
             gbar_lists g n l /\ gbar_lists g n l' /\ gbar_lists g n l''
             ==> list_mapi (\k (x,
               y). simplicial_product g (n - &1 - k) x y)
                   (ZIP (list_mapi (\k (x,y). simplicial_product g
                                                (n - &1 - k) x y)
                           (ZIP l l')) l'') =
                 list_mapi (\k (x,
                   y). simplicial_product g (n - &1 - k) x y)
                   (ZIP l (list_mapi (\k (x,y). simplicial_product g
                                                  (n - &1 - k) x y)
                             (ZIP l' l'')))`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    VALID_SIMPLICIAL_GROUP_LAWS) THEN
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  GBAR_LIST_CASES_TAC [`l':abstract_simplex list`;
    `l'':abstract_simplex list`] THEN
  ASM_SIMP_TAC[GBAR_PRODUCT_CONS; CONS_11]);;

(* the list of the units is a unit for the componentwise product, and
   the componentwise inverse an inverse *)
let GBAR_PRODUCT_UNIT = prove
 (`!g. valid_simplicial_group g
       ==> !l n.
             gbar_lists g n l
             ==> list_mapi (\k (x,
               y). simplicial_product g (n - &1 - k) x y)
                   (ZIP (list_init n (\k. simplicial_unit g
                     (n - &1 - k)))
                      l) = l /\
                 list_mapi (\k (x,
                   y). simplicial_product g (n - &1 - k) x y)
                   (ZIP (list_mapi (\k x. simplicial_inverse g
                                            (n - &1 - k) x) l) l) =
                 list_init n (\k. simplicial_unit g (n - &1 - k))`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    VALID_SIMPLICIAL_GROUP_LAWS) THEN
  LIST_INDUCT_TAC THEN GEN_TAC THEN REWRITE_TAC[GBAR_LISTS_CONS] THENL
   [DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[GBAR_UNITS_CONS; GBAR_PRODUCT_CONS; GBAR_INVERSE_CONS];
    ALL_TAC] THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[GBAR_UNITS_CONS; GBAR_PRODUCT_CONS; GBAR_INVERSE_CONS]);;

(* the componentwise product is commutative if G is abelian *)
let GBAR_PRODUCT_COMM = prove
 (`!g. valid_simplicial_group g /\
       (!n a b. abstract_member (group_simplicial_set g) n a /\
                abstract_member (group_simplicial_set g) n b
                ==> simplicial_product g n a
                  b = simplicial_product g n b a)
       ==> !l n l'.
             gbar_lists g n l /\ gbar_lists g n l'
             ==> list_mapi (\k (x,
               y). simplicial_product g (n - &1 - k) x y)
                   (ZIP l l') =
                 list_mapi (\k (x,
                   y). simplicial_product g (n - &1 - k) x y)
                   (ZIP l' l)`,
  GEN_TAC THEN STRIP_TAC THEN
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  GBAR_LIST_CASES_TAC [`l':abstract_simplex list`] THEN
  REWRITE_TAC[CONS_11] THEN ASM_MESON_TAC[]);;

(* in an abelian group, (b b') (c c') = (b c) (b' c') *)
let SIMPLICIAL_PRODUCT_INTERCHANGE = prove
 (`!g n b b' c c'.
     valid_simplicial_group g /\
     (!n a b. abstract_member (group_simplicial_set g) n a /\
              abstract_member (group_simplicial_set g) n b
              ==> simplicial_product g n a b = simplicial_product
                g n b a) /\
     abstract_member (group_simplicial_set g) n b /\
     abstract_member (group_simplicial_set g) n b' /\
     abstract_member (group_simplicial_set g) n c /\
     abstract_member (group_simplicial_set g) n c'
     ==> simplicial_product g n (simplicial_product g n b b')
           (simplicial_product g n c c') =
         simplicial_product g n (simplicial_product g n b c)
           (simplicial_product g n b' c')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    VALID_SIMPLICIAL_GROUP_LAWS) THEN
  ASM_SIMP_TAC[] THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `simplicial_product g n b' (simplicial_product g n c c') =
    simplicial_product g n (simplicial_product g n b' c) c' /\
    simplicial_product g n c (simplicial_product g n b' c') =
    simplicial_product g n (simplicial_product g n c b') c'`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
   [ASM_SIMP_TAC[]; ASM_MESON_TAC[]]);;

(* the faces of the lists of W-bar G are homomorphisms for the
   componentwise products if G is abelian (at the position i - 1 the
   interchange law) *)
let GBAR_FACE_PRODUCT = prove
 (`!g. valid_simplicial_group g /\
       (!n a b. abstract_member (group_simplicial_set g) n a /\
                abstract_member (group_simplicial_set g) n b
                ==> simplicial_product g n a
                  b = simplicial_product g n b a)
       ==> !l n l' i.
             gbar_lists g n l /\ gbar_lists g n l' /\
             &1 <= n /\ &0 <= i /\ i <= n
             ==> gbar_face g i n
                   (list_mapi (\k (x,
                     y). simplicial_product g (n - &1 - k)
                                           x y)
                      (ZIP l l')) =
                 list_mapi (\k (x,y). simplicial_product g
                                        ((n - &1) - &1 - k) x y)
                   (ZIP (gbar_face g i n l) (gbar_face g i n l'))`,
  GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    VALID_SIMPLICIAL_GROUP_LAWS) THEN
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  GBAR_LIST_CASES_TAC [`l':abstract_simplex list`] THEN
  SUBGOAL_THEN
   `abstract_member (group_simplicial_set g) (n - &1)
      (simplicial_product g (n - &1) h h') /\
    gbar_lists g (n - &1)
      (list_mapi (\k (x,
        y). simplicial_product g ((n - &1) - &1 - k) x y)
         (ZIP t t'))`
    STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN ASM_MESON_TAC[GBAR_PRODUCT_LISTS]; ALL_TAC] THEN
  MAP_EVERY (fun (x,l) ->
    MP_TAC(SPECL [`g:simplicial_group`; `n - &1`; x; l]
      GBAR_LIST_CLAUSES) THEN
    REWRITE_TAC[INT_ARITH `(n - &1) + &1 = n`] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN
      INT_ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[INT_SUB_REFL]))
   [`h:abstract_simplex`, `t:abstract_simplex list`;
    `h':abstract_simplex`, `t':abstract_simplex list`;
    `simplicial_product g (n - &1) h h'`,
    `list_mapi (\k (x,y). simplicial_product g ((n - &1) - &1 - k) x y)
       (ZIP t t')`] THEN
  ASM_CASES_TAC `i:int = n` THENL
   [(* the last face: the tails *)
    FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `i < n - &1` THENL
   [(* the faces below n - 1: d_i of the heads, and induction *)
    SUBGOAL_THEN `&1 <= n - &1 /\ i <= n - &1` STRIP_ASSUME_TAC THENL
     [INT_ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[GBAR_PRODUCT_CONS];
    ALL_TAC] THEN
  (* the face n - 1 *)
  SUBGOAL_THEN `i = n - &1` SUBST_ALL_TAC THENL
   [INT_ASM_ARITH_TAC; ALL_TAC] THEN
  STRIP_ASSUME_TAC(ISPEC `t:abstract_simplex list` list_CASES) THEN
  STRIP_ASSUME_TAC(ISPEC `t':abstract_simplex list` list_CASES) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GBAR_LISTS_CONS]) THEN
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC o check
    (is_conj o concl))) THEN
  TRY(MATCH_MP_TAC(TAUT `F ==> p`) THEN INT_ASM_ARITH_TAC) THENL
   [(* n = 1: all lists have length 1 *)
    SUBGOAL_THEN `n = &1` SUBST_ALL_TAC THENL
     [INT_ASM_ARITH_TAC; ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[INT_SUB_REFL; GBAR_PRODUCT_CONS]) THEN
    ASM_REWRITE_TAC[INT_SUB_REFL; GBAR_PRODUCT_CONS];
    ALL_TAC] THEN
  (* n >= 2: (b b') d(h h') = (b d h) (b' d h') *)
  RULE_ASSUM_TAC(REWRITE_RULE[GBAR_PRODUCT_CONS; CONS_11; IMP_CONJ;
    RIGHT_FORALL_IMP_THM; FORALL_UNWIND_THM1]) THEN
  ASM_SIMP_TAC[GBAR_PRODUCT_CONS; CONS_11] THEN
  SUBGOAL_THEN `&1 <= n - &1 /\ &0 <= n - &1` STRIP_ASSUME_TAC THENL
   [INT_ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[INT_LE_REFL] THEN
  MATCH_MP_TAC SIMPLICIAL_PRODUCT_INTERCHANGE THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  TRY(REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
      FIRST_ASSUM ACCEPT_TAC) THEN
  MATCH_MP_TAC ABSTRACT_FACE_MEMBER THEN ASM_REWRITE_TAC[INT_LE_REFL]);;

(* the degeneracies of the lists of W-bar G are homomorphisms for the
   componentwise products (s_j is one, and e_j e_j = e_j) *)
let GBAR_DEGENERACY_PRODUCT = prove
 (`!g. valid_simplicial_group g
       ==> !l n l' j.
             gbar_lists g n l /\ gbar_lists g n l' /\ &0 <= j /\ j <= n
             ==> gbar_degeneracy g j n
                   (list_mapi (\k (x,
                     y). simplicial_product g (n - &1 - k)
                                           x y)
                      (ZIP l l')) =
                 list_mapi (\k (x,y). simplicial_product g
                                        ((n + &1) - &1 - k) x y)
                   (ZIP (gbar_degeneracy g j n l)
                      (gbar_degeneracy g j n l'))`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    VALID_SIMPLICIAL_GROUP_LAWS) THEN
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  (ASM_CASES_TAC `j:int = n` THENL
   [(* S_n puts the unit e_n in front *)
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    REWRITE_TAC[GBAR_DEGENERACY_TOP; GBAR_PRODUCT_CONS] THEN
    REWRITE_TAC[INT_ARITH `(n + &1) - &1 = n`; CONS_11] THEN
    MP_TAC(SPECL [`g:simplicial_group`;
      `n:int`] SIMPLICIAL_UNIT_MEMBER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`g:simplicial_group`; `n:int`; `simplicial_unit g n`]
      SIMPLICIAL_GROUP_UNIT_INVERSE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
      REWRITE_TAC[CONJUNCT1 th]);
    ALL_TAC]) THEN
  GBAR_LIST_CASES_TAC [`l':abstract_simplex list`] THEN
  (* below n: s_j of the heads, and induction *)
  SUBGOAL_THEN `j <= n - &1` ASSUME_TAC THENL
   [INT_ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[gbar_degeneracy; GBAR_PRODUCT_CONS] THEN
  ASM_SIMP_TAC[CONS_11; INT_ARITH `(n + &1) - &1 = n`;
    INT_ARITH `(n - &1) + &1 = n`]);;

(* the list of the degenerate base point of W-bar G is the list of the
   units (Lemma Normalization (b)) *)
let GBAR_LIST_BASE_POINT = prove
 (`!g n. &0 <= n
         ==> gbar_list g n
               (degenerate_base_point
                 (classifying_simplicial_set g) n) =
             list_init n (\k. simplicial_unit g (n - &1 - k))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `g:simplicial_group` CLASSIFYING_SET_SMST) THEN
  DISCH_THEN(X_CHOOSE_THEN `mem:int->simplex->bool`
    (X_CHOOSE_THEN `fc:int->int->simplex->abstract_simplex`
      SUBST1_TAC)) THEN
  REWRITE_TAC[degenerate_base_point; base_point] THEN
  SUBGOAL_THEN `degeneracy_valid n (Dgop (list_init n (\k.
    n - &1 - k)))`
    ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o MATCH_MP INT_OF_NUM_OF_INT) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[DOWN_LIST_VALID];
    ALL_TAC] THEN
  MP_TAC(SPECL [`g:simplicial_group`; `n:int`;
    `list_init n (\k. n - &1 - k)`; `[]:abstract_simplex list`]
    GBAR_LIST_ABSM_NTH) THEN
  ASM_SIMP_TAC[LIST_LENGTH_LIST_INIT; INT_SUB_REFL; MEM_DOWN_LIST] THEN
  ANTS_TAC THENL [REWRITE_TAC[list_length; LENGTH]; STRIP_TAC] THEN
  ONCE_REWRITE_TAC[LIST_EQ_INT] THEN
  ASM_SIMP_TAC[LIST_LENGTH_LIST_INIT; LIST_NTH_LIST_INIT] THEN
  X_GEN_TAC `i:int` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n - &1 - i`) THEN
  ANTS_TAC THENL [INT_ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[INT_ARITH `n - &1 - (n - &1 - i) = i:int`] THEN
  DISCH_THEN SUBST1_TAC THEN REFL_TAC);;

(* ------------------------------------------------------------------------- *)
(* Theorem "VALID_CLASSIFYING_GROUP".                                        *)
(* ------------------------------------------------------------------------- *)

(* for an abelian G, W-bar G is a valid abelian simplicial group *)
let VALID_CLASSIFYING_GROUP = prove
 (`!g. valid_abelian_simplicial_group (Sab g)
       ==> valid_abelian_simplicial_group (classifying_group (Sab g)) /\
           group_simplicial_set
             (abelian_group_of (classifying_group (Sab g))) =
           classifying_simplicial_set g`,
  GEN_TAC THEN REWRITE_TAC[valid_abelian_simplicial_group] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    VALID_SIMPLICIAL_GROUP_LAWS) THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o CONJUNCT2 o MATCH_MP
    CLASSIFYING_MEMBERS) THEN
  MP_TAC(SPEC `g:simplicial_group` GBAR_LIST_BASE_POINT) THEN
  MP_TAC(SPEC `g:simplicial_group` CLASSIFYING_SET_SMST) THEN
  DISCH_THEN(X_CHOOSE_THEN `mem:int->simplex->bool`
    (X_CHOOSE_THEN `fc:int->int->simplex->abstract_simplex`
      ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(SPECL [`g:simplicial_group`; `mem:int->simplex->bool`;
    `fc:int->int->simplex->abstract_simplex`]
    CLASSIFYING_SET_PRESENTATION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* the group of W-bar G is presented by the lists, with the
     componentwise products and inverses *)
  SUBGOAL_THEN
   `classifying_group (Sab g) =
    Sab (Smgr (Smst mem (Gbar []) fc)
           (\n a b. normalize_gbar g
                      ((\n l l'. list_mapi
                          (\k (x,
                            y). simplicial_product g (n - &1 - k) x y)
                          (ZIP l l')) n (gbar_list g n a)
                         (gbar_list g n b)))
           (\n a. normalize_gbar g
                    ((\n l. list_mapi
                        (\k x. simplicial_inverse g (n - &1 - k) x) l)
                       n (gbar_list g n a))))`
    SUBST1_TAC THENL
   [REWRITE_TAC[classifying_group; simplicial_group] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[abelian_group_of; group_simplicial_set] THEN
  (* Lemma "Groups presented by lists" *)
  MP_TAC(ISPECL [`mem:int->simplex->bool`; `Gbar []`;
    `fc:int->int->simplex->abstract_simplex`; `gbar_lists g`;
    `gbar_face g`; `gbar_degeneracy g`; `normalize_gbar g`;
    `gbar_list g`;
    `\n l l'. list_mapi
       (\k (x,y). simplicial_product g (n - &1 - k) x y) (ZIP l l')`;
    `\n l. list_mapi (\k x. simplicial_inverse g (n - &1 - k) x) l`]
    PRESENTATION_GROUP) THEN
  ANTS_TAC THENL
   [CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [(* S_j maps L_n to L_(n+1) *)
      ASM_MESON_TAC[GBAR_LISTS_CLOSED];
      (* the list of gen l is l *)
      ASM_MESON_TAC[GBAR_LIST_NORMALIZE];
      (* an abstract member is gen of its list (Lemma Normalization
         (d)) *)
      ASM_MESON_TAC[];
      (* products and inverses of lists are lists *)
      ASM_MESON_TAC[GBAR_PRODUCT_LISTS];
      ASM_MESON_TAC[GBAR_PRODUCT_LISTS];
      (* associativity *)
      ASM_MESON_TAC[GBAR_PRODUCT_ASSOC];
      (* the unit, the list of the units *)
      REPEAT GEN_TAC THEN DISCH_TAC THEN
      FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o MATCH_MP
        GBAR_LISTS_LENGTH) THEN
      ASM_SIMP_TAC[] THEN
      MP_TAC(SPEC `g:simplicial_group` GBAR_PRODUCT_UNIT) THEN
      ASM_SIMP_TAC[];
      (* the faces are homomorphisms, since G is abelian *)
      MP_TAC(SPEC `g:simplicial_group` GBAR_FACE_PRODUCT) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      (* the degeneracies are homomorphisms *)
      MP_TAC(SPEC `g:simplicial_group` GBAR_DEGENERACY_PRODUCT) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(SPEC `g:simplicial_group` GBAR_PRODUCT_COMM) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

(* the twisting of gen l, l in L_n with n >= 1, is the head of l
   (Theorem "The universal twisting", the first part of its proof) *)
let UNIVERSAL_TWISTING_HEAD = prove
 (`!g n l.
     valid_simplicial_group g /\ gbar_lists g n l /\ &1 <= n
     ==> twist (universal_twisting g (classifying_simplicial_set g)) n
           (normalize_gbar g l) = HD l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    VALID_SIMPLICIAL_GROUP_LAWS) THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`g:simplicial_group`; `n:int`;
    `l:abstract_simplex list`]
    NORMALIZE_GBAR_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `l0:abstract_simplex list`
    STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`g:simplicial_group`; `n:int`;
    `l:abstract_simplex list`]
    GBAR_POSITIONS_DEGENERACY) THEN
  ASM_REWRITE_TAC[DEGENERACY_VALID_PAIRWISE; GSYM ALL_MEM] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GBAR_LISTS_LENGTH o check
    (fun th -> concl th = `gbar_lists g n l`)) THEN
  SUBGOAL_THEN `HD l = list_nth (l:abstract_simplex list)
    (n - &1 - (n - &1))`
    SUBST1_TAC THENL
   [REWRITE_TAC[INT_SUB_REFL; list_nth; NUM_OF_INT_OF_NUM; EL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[universal_twisting; TWIST_ABSM; degeneracy_indices;
    degeneracy_length] THEN
  COND_CASES_TAC THENL
   [(* n - 1 in K: g_(n-1) is the unit *)
    UNDISCH_TAC `MEM (n - &1) (gbar_positions g n l)` THEN
    REWRITE_TAC[gbar_positions; MEM_FILTER] THEN MESON_TAC[];
    ALL_TAC] THEN
  (* otherwise degenerate K of the head of l0, the element at the
     position n - 1 of the list of gen l, which is l *)
  MP_TAC(SPECL [`g:simplicial_group`; `n:int`;
    `l:abstract_simplex list`]
    GBAR_LIST_NORMALIZE) THEN
  MP_TAC(SPECL [`g:simplicial_group`; `n:int`; `gbar_positions g n l`;
    `l0:abstract_simplex list`] GBAR_LIST_ABSM) THEN
  ASM_REWRITE_TAC[DEGENERACY_VALID_PAIRWISE; GSYM ALL_MEM] THEN
  DISCH_THEN(MP_TAC o SPEC `n - &1` o CONJUNCT1) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC
    (RAND_CONV o LAND_CONV) [GSYM th])
  THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `FILTER (\i. i < n - &1) (gbar_positions g n l) =
                gbar_positions g n l`
    SUBST1_TAC THENL
   [MATCH_MP_TAC FILTER_ALL_EQ THEN REWRITE_TAC[GSYM ALL_MEM] THEN
    X_GEN_TAC `i:int` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(i = n - &1)` MP_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `i < n:int` MP_TAC THENL
      [ASM_MESON_TAC[]; INT_ARITH_TAC];
    ALL_TAC] THEN
  AP_TERM_TAC THEN
  (* l0 is not empty: K has at most n - 1 elements *)
  MP_TAC(BOUND_INT_TO_I_RULE(SPECL [`gbar_positions g n l`; `&0`;
    `n - &1`] COUNT_BELOW_MONO)) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `FILTER (\i. i < &0) (gbar_positions g n l) = [] /\
                FILTER (\i. i < n - &1) (gbar_positions g n l) =
                gbar_positions g n l`
    (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[FILTER_EQ_NIL_ALL; GSYM ALL_MEM] THEN
      ASM_MESON_TAC[INT_NOT_LT];
      MATCH_MP_TAC FILTER_ALL_EQ THEN REWRITE_TAC[GSYM ALL_MEM] THEN
      X_GEN_TAC `i:int` THEN DISCH_TAC THEN
      SUBGOAL_THEN `~(i = n - &1)` MP_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `i < n:int` MP_TAC THENL
      [ASM_MESON_TAC[]; INT_ARITH_TAC]];
    ALL_TAC] THEN
  REWRITE_TAC[list_length; LENGTH; INT_SUB_REFL; INT_SUB_LZERO] THEN
  REWRITE_TAC[GSYM list_length] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP GBAR_LISTS_LENGTH o check
    (fun th -> concl th = `gbar_lists g
                 (n - list_length (gbar_positions g n l)) l0`)) THEN
  STRUCT_CASES_TAC(ISPEC `l0:abstract_simplex list` list_CASES) THEN
  REWRITE_TAC[list_length; LENGTH] THENL
   [DISCH_TAC THEN MATCH_MP_TAC(TAUT `F ==> p`) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[list_length]) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_TAC THEN REWRITE_TAC[GSYM list_length] THEN
  ASM_REWRITE_TAC[INT_ARITH `(n - k) - &1 - (n - &1 - k) = &0:int`] THEN
  REWRITE_TAC[LIST_NTH_CONS]);;

(* the twisting of the faces of a member Gbar l of W-bar G of dimension
   n >= 2 are the heads of the lists D_i l (Theorem "W-bar G" and
   Theorem "The universal twisting") *)
let UNIVERSAL_TWISTING_FACE = prove
 (`!g n l i.
     valid_simplicial_group g /\ gbar_lists g n l /\ &2 <= n /\
     &0 <= i /\ i <= n
     ==> twist (universal_twisting g (classifying_simplicial_set g))
           (n - &1) (face (classifying_simplicial_set g) i n (Gbar l)) =
         HD (gbar_face g i n l)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CLASSIFYING_SET_FACE] THEN
  MATCH_MP_TAC UNIVERSAL_TWISTING_HEAD THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ALL_TAC; ASM_ARITH_TAC] THEN
  MP_TAC(SPECL [`g:simplicial_group`; `n:int`;
    `l:abstract_simplex list`]
    GBAR_LISTS_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `i:int` o CONJUNCT1) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Theorem "The universal twisting".                                         *)
(* ------------------------------------------------------------------------- *)

(* the universal twisting is valid, the twisting of an abstract simplex
   is the head of its list, and it is trivial on 1-simplices if G is
   reduced *)
let UNIVERSAL_TWISTING = prove
 (`!g. valid_simplicial_group g
       ==> valid_twisting_operator
             (universal_twisting g (classifying_simplicial_set g)) /\
           (!n l. gbar_lists g n l /\ &1 <= n
                  ==> twist (universal_twisting g
                               (classifying_simplicial_set g)) n
                        (normalize_gbar g l) = HD l) /\
           (reduced_simplicial_set (group_simplicial_set g)
            ==>
              !a. abstract_member (classifying_simplicial_set g) (&1) a
                    ==> twist (universal_twisting g
                                 (classifying_simplicial_set
                                   g)) (&1) a =
                        simplicial_unit g (&0))`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    VALID_SIMPLICIAL_GROUP_LAWS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP VALID_CLASSIFYING_SET) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CLASSIFYING_MEMBERS) THEN
  ASM_SIMP_TAC[UNIVERSAL_TWISTING_HEAD] THEN
  (* the clauses of a valid twisting, for a member Gbar (a :: l') *)
  SUBGOAL_THEN `valid_twisting_operator
                 (universal_twisting g (classifying_simplicial_set g))`
    ASSUME_TAC THENL
   [REWRITE_TAC[universal_twisting; valid_twisting_operator] THEN
    REWRITE_TAC[GSYM universal_twisting] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[CLASSIFYING_SET_MEMBER; LEFT_AND_EXISTS_THM;
      LEFT_IMP_EXISTS_THM] THEN
    REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MP_TAC(SPECL [`g:simplicial_group`; `n:int`;
      `l:abstract_simplex list`]
      GBAR_LISTS_CONS_CASES) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN
      ASM_ARITH_TAC; ALL_TAC]) THEN
    DISCH_THEN(X_CHOOSE_THEN `a:abstract_simplex` (X_CHOOSE_THEN
      `l':abstract_simplex list` STRIP_ASSUME_TAC)) THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[] THENL
     [ASM_REWRITE_TAC[];
      (* the faces d_i, i <= n - 2 *)
      ASM_SIMP_TAC[UNIVERSAL_TWISTING_FACE; INT_ARITH
        `i <= n - &2 ==> i <= n:int`] THEN
      MP_TAC(SPECL [`g:simplicial_group`; `n - &1`;
        `a:abstract_simplex`;
        `l':abstract_simplex list`] GBAR_LIST_CLAUSES) THEN
      ASM_REWRITE_TAC[INT_ARITH `(n - &1) + &1 = n`] THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `i:int` o CONJUNCT1 o CONJUNCT2) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[HD];
      ALL_TAC] THEN
    (* the last face: d_(n-1) g_(n-1) = g_(n-2)^-1 (g_(n-2) d_(n-1) g_(n-1)) *)
    ASM_SIMP_TAC[UNIVERSAL_TWISTING_FACE; INT_LE_REFL; INT_ARITH
      `&2 <= n ==> &0 <= n /\ &0 <= n - &1 /\ n - &1 <= n:int`] THEN
    MP_TAC(SPECL [`g:simplicial_group`; `n - &1`;
      `l':abstract_simplex list`] GBAR_LISTS_CONS_CASES) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN
      ASM_ARITH_TAC; ALL_TAC]) THEN
    DISCH_THEN(X_CHOOSE_THEN `b:abstract_simplex` (X_CHOOSE_THEN
      `l'':abstract_simplex list` STRIP_ASSUME_TAC)) THEN
    MP_TAC(SPECL [`g:simplicial_group`; `n - &1`; `a:abstract_simplex`;
      `l':abstract_simplex list`] GBAR_LIST_CLAUSES) THEN
    ASM_REWRITE_TAC[INT_ARITH `(n - &1) + &1 = n`] THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th] THEN
      MP_TAC(SPECL [`b:abstract_simplex`; `l'':abstract_simplex list`]
        (CONJUNCT1(CONJUNCT2(CONJUNCT2 th))))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[HD; INT_ARITH `(n - &1) - &1 = n - &2`] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[INT_ARITH
      `(n - &1) - &1 = n - &2`]) THEN
    SUBGOAL_THEN `abstract_member (group_simplicial_set g) (n - &2)
                    (abstract_face (group_simplicial_set g) (n - &1)
                       (n - &1) a)`
      ASSUME_TAC THENL
     [SUBGOAL_THEN `n - &2 = (n - &1) - &1` SUBST1_TAC THENL
       [INT_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC ABSTRACT_FACE_MEMBER THEN ASM_REWRITE_TAC[] THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPECL [`g:simplicial_group`; `n - &2`; `b:abstract_simplex`]
      SIMPLICIAL_GROUP_UNIT_INVERSE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`g:simplicial_group`; `n - &2`;
      `abstract_face (group_simplicial_set g) (n - &1) (n - &1) a`]
      SIMPLICIAL_GROUP_UNIT_INVERSE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
    ASSUME_TAC(MATCH_MP (SPECL [`n - &2`; `b:abstract_simplex`]
      (CONJUNCT1(CONJUNCT2(CONJUNCT2(MATCH_MP
        VALID_SIMPLICIAL_GROUP_LAWS
        (ASSUME `valid_simplicial_group g`))))))
      (ASSUME `abstract_member (group_simplicial_set g)
        (n - &2) b`)) THEN
    MP_TAC(SPECL [`n - &2`; `simplicial_inverse g (n - &2) b`;
      `b:abstract_simplex`;
      `abstract_face (group_simplicial_set g) (n - &1) (n - &1) a`]
      (CONJUNCT1(CONJUNCT2(CONJUNCT2(CONJUNCT2(MATCH_MP
        VALID_SIMPLICIAL_GROUP_LAWS
        (ASSUME `valid_simplicial_group g`))))))) THEN
    ANTS_TAC THENL
      [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]] THEN
  (* if F is reduced, tau_1 of a 1-simplex is a 0-simplex, so e_0 *)
  DISCH_TAC THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `group_simplicial_set g` REDUCED_SIMPLICIAL_SET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[SIMPLICIAL_UNIT_ABSM;
    LIST_INIT_OF_NUM;
    list_init_num; GSYM th]) THEN
  UNDISCH_TAC `valid_twisting_operator
                 (universal_twisting g
                   (classifying_simplicial_set g))` THEN
  REWRITE_TAC[universal_twisting] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`classifying_simplicial_set g`; `g:simplicial_group`;
    `\(n:int) s. match s with
       Gbar (CONS a l) -> a | _ -> Absm (Dgop []) s`;
    `&1`; `a:abstract_simplex`] TWIST_MEMBER) THEN
  ASM_REWRITE_TAC[INT_SUB_REFL; INT_LE_REFL]);;

(* ------------------------------------------------------------------------- *)
(* Lemma "The cone".                                                         *)
(* ------------------------------------------------------------------------- *)

(* (a; b): the cone on the abstract simplex b of W-bar G with the new
   element a, normalize_gbar of a :: (the list of b) *)
let gbar_cone = new_definition
  `gbar_cone g n a b = normalize_gbar g (CONS a (gbar_list g n b))`;;

(* the cone is an abstract member of dimension n + 1, and (a) its faces
   and twisting, (b) its degeneracies and the cone with the unit, (c) it
   is non-degenerate when a is not the unit and a and b have no
   degeneracy index in common *)
let GBAR_CONE = prove
 (`!g n a b.
     valid_simplicial_group g /\ &0 <= n /\
     abstract_member (group_simplicial_set g) n a /\
     abstract_member (classifying_simplicial_set g) n b
     ==> abstract_member (classifying_simplicial_set g) (n + &1)
           (gbar_cone g n a b) /\
         abstract_face (classifying_simplicial_set g) (n + &1) (n + &1)
           (gbar_cone g n a b) = b /\
         twist (universal_twisting g (classifying_simplicial_set g))
           (n + &1) (gbar_cone g n a b) = a /\
         (!i. &0 <= i /\ i < n
              ==> abstract_face (classifying_simplicial_set
                g) i (n + &1)
                    (gbar_cone g n a b) =
                  gbar_cone g (n - &1)
                    (abstract_face (group_simplicial_set g) i n a)
                    (abstract_face (classifying_simplicial_set
                      g) i n b)) /\
         (&1 <= n
          ==> abstract_face (classifying_simplicial_set g) n (n + &1)
                (gbar_cone g n a b) =
              gbar_cone g (n - &1)
                (simplicial_product g (n - &1)
                   (twist (universal_twisting g
                             (classifying_simplicial_set g)) n b)
                   (abstract_face (group_simplicial_set g) n n a))
                (abstract_face (classifying_simplicial_set g) n n b)) /\
         gbar_cone g n (simplicial_unit g n) b = degenerate_once n b /\
         (!j. &0 <= j /\ j <= n
              ==> degenerate_once j (gbar_cone g n a b) =
                  gbar_cone g (n + &1) (degenerate_once j a)
                    (degenerate_once j b)) /\
         (~(a = simplicial_unit g n) /\
          (!i. ~(MEM i (degeneracy_indices (absm_degeneracy a)) /\
                 MEM i (degeneracy_indices (absm_degeneracy b))))
          ==> gbar_cone g n a b =
              Absm (Dgop []) (Gbar (CONS a (gbar_list g n b))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CLASSIFYING_MEMBERS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP VALID_CLASSIFYING_SET) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP UNIVERSAL_TWISTING) THEN
  (* the list of b: in L_n, with K the degeneracy of b, and gen of it
     is b *)
  FIRST_X_ASSUM(MP_TAC o SPECL [`n:int`; `b:abstract_simplex`] o check
    (fun th -> can (find_term ((=) `gbar_list`)) (concl th) &&
               is_forall(concl th) &&
               length(fst(strip_forall(concl th))) = 2)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `lb = gbar_list g n b` THEN
  SUBGOAL_THEN `gbar_lists g (n + &1) (CONS a lb)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GBAR_LISTS_CONS; INT_ARITH `(n + &1) - &1 = n`] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`g:simplicial_group`; `n:int`; `a:abstract_simplex`;
    `lb:abstract_simplex list`] GBAR_LIST_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  (* the faces of b are gen of the faces of its list (Theorem "W-bar G",
     with Lemma Normalization (c)) *)
  SUBGOAL_THEN
   `!i. &1 <= n /\ &0 <= i /\ i <= n
        ==> gbar_list g (n - &1)
              (abstract_face (classifying_simplicial_set g) i n b) =
            gbar_face g i n lb`
    ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV)
      [GSYM(ASSUME `normalize_gbar g lb = b`)] THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC GBAR_LIST_NORMALIZE THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`g:simplicial_group`; `n:int`;
      `lb:abstract_simplex list`]
      GBAR_LISTS_CLOSED) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* the degeneracies of b likewise (Lemma Normalization (c), (e)) *)
  SUBGOAL_THEN
   `!j. &0 <= j /\ j <= n
        ==> gbar_list g (n + &1) (degenerate_once j b) =
            gbar_degeneracy g j n lb`
    ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV)
      [GSYM(ASSUME `normalize_gbar g lb = b`)] THEN
    ASM_SIMP_TAC[GSYM NORMALIZE_GBAR_DEGENERACY] THEN
    MATCH_MP_TAC GBAR_LIST_NORMALIZE THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`g:simplicial_group`; `n:int`;
      `lb:abstract_simplex list`]
      GBAR_LISTS_CLOSED) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[gbar_cone] THEN
  (* the faces of the cone are gen of the faces of a :: lb *)
  SUBGOAL_THEN
   `!i. &0 <= i /\ i <= n + &1
        ==> abstract_face (classifying_simplicial_set g) i (n + &1)
              (normalize_gbar g (CONS a lb)) =
            normalize_gbar g (gbar_face g i (n + &1) (CONS a lb))`
    ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [(* a member *)
    ASM_SIMP_TAC[];
    (* the last face *)
    ASM_SIMP_TAC[INT_LE_REFL; INT_ARITH `&0 <= n ==> &0 <= n + &1`];
    (* the twisting *)
    ASM_SIMP_TAC[INT_ARITH `&0 <= n ==> &1 <= n + &1`; HD];
    (* the faces d_i, i < n *)
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `&1 <= n /\ i <= n
      /\ i <= n + &1` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ASM_SIMP_TAC[]];
    (* the face d_n *)
    DISCH_TAC THEN
    ASM_SIMP_TAC[INT_LE_REFL; INT_ARITH `n <= n + &1`;
      INT_ARITH `&1 <= n ==> &0 <= n`] THEN
    MP_TAC(SPECL [`g:simplicial_group`; `n:int`;
      `lb:abstract_simplex list`]
      GBAR_LISTS_CONS_CASES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:abstract_simplex` (X_CHOOSE_THEN
      `lb':abstract_simplex list` STRIP_ASSUME_TAC)) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`c:abstract_simplex`;
      `lb':abstract_simplex list`] o check (fun th ->
        is_forall(concl th) &&
        length(fst(strip_forall(concl th))) = 2 &&
        can (find_term ((=) `simplicial_product`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    (* the twisting of b is the head c of its list *)
    REWRITE_TAC[GSYM(ASSUME `normalize_gbar g lb = b`)] THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[HD] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN
    MP_TAC(SPECL [`g:simplicial_group`; `n - &1`; `c:abstract_simplex`;
      `lb':abstract_simplex list`] GBAR_LIST_CLAUSES) THEN
    REWRITE_TAC[INT_ARITH `(n - &1) + &1 = n`] THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th])];
    (* the cone with the unit: S_n of the list of b *)
    REWRITE_TAC[GSYM GBAR_DEGENERACY_TOP] THEN
    GEN_REWRITE_TAC (RAND_CONV o RAND_CONV)
      [GSYM(ASSUME `normalize_gbar g lb = b`)] THEN
    MATCH_MP_TAC NORMALIZE_GBAR_DEGENERACY THEN
      ASM_REWRITE_TAC[INT_LE_REFL];
    (* the degeneracies *)
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    MP_TAC(SPECL [`g:simplicial_group`; `n + &1`;
      `CONS a lb:abstract_simplex list`; `j:int`]
      NORMALIZE_GBAR_DEGENERACY) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[]];
    (* no degenerate position *)
    STRIP_TAC THEN
    MP_TAC(SPECL [`g:simplicial_group`; `n + &1`;
      `CONS a lb:abstract_simplex list`] NORMALIZE_GBAR) THEN
    ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MATCH_MP_TAC o last o CONJUNCTS) THEN
    ASM_REWRITE_TAC[APPEND; FILTER_EQ_NIL_ALL; GSYM ALL_MEM] THEN
    ASM_MESON_TAC[]]);;
