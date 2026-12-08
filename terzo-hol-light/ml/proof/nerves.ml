(* ========================================================================= *)
(* The nerve of a cyclic group (blueprint, section "Classifying spaces and   *)
(* Eilenberg-MacLane spaces", subsection "The nerve of a cyclic group"): the *)
(* lists of the nerve, the nerve as a valid abelian simplicial group,        *)
(* reduced simplicial sets, the reduction of C(K(Z, 1)) to the chains of the *)
(* circle, and the space of the nerve.                                       *)
(* ========================================================================= *)

needs "proof/presentations.ml";;

(* ------------------------------------------------------------------------- *)
(* Definition "Lists of the nerve".                                          *)
(* ------------------------------------------------------------------------- *)

(* the set L_n of the nerve of the cyclic group Z/m (Z for m = 0): the
   lists of n elements of the group, the integers of [0, m) for m > 0 *)
let cyclic_lists = new_definition
  `cyclic_lists m n l <=>
     list_length l = n /\
     ALL (\a. m = &0 \/ (&0 <= a /\ a < m)) l`;;

(* S_j l: the list l with a 0 inserted at position j *)
let nerve_degeneracy = new_recursive_definition list_RECURSION
  `(nerve_degeneracy j [] = [&0]) /\
   (nerve_degeneracy j (CONS a l) =
      if j = &0 then CONS (&0) (CONS a l)
      else CONS a (nerve_degeneracy (j - &1) l))`;;

(* D_i l for l in L_n: the tail for i = 0, l without its last element
   for i = n, and otherwise the elements at the positions i - 1 and i
   replaced by their sum in the group *)
let nerve_face = new_definition
  `nerve_face m i n l =
     if i = &0 then TL l
     else if i = n then list_filteri (\j y. j < n - &1) l
     else nerve_merge m i (&0) l`;;

(* reduce_modulo for m > 0 is the remainder of HOL Light's Euclidean
   division *)
let REDUCE_MODULO_REM = prove
 (`!m a. &0 < m ==> reduce_modulo m a = a rem m`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[reduce_modulo; remainder_int; quotient_int; LET_DEF;
    LET_END_DEF; add_int] THEN
  ASM_SIMP_TAC[INT_ARITH `&0 < m ==> ~(m = &0) /\ ~(m = -- &1) /\
    ~(m < &0) /\ abs m = m`] THEN
  MP_TAC(SPECL [`abs a`; `m:int`] INT_DIVISION) THEN
  ASM_SIMP_TAC[INT_ARITH `&0 < m ==> ~(m = &0) /\ abs m = m`] THEN
  ABBREV_TAC `q = abs a div m` THEN ABBREV_TAC `r = abs a rem m` THEN
  STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  ASM_CASES_TAC `a:int < &0` THEN ASM_REWRITE_TAC[] THENL
   [COND_CASES_TAC THEN MATCH_MP_TAC INT_REM_UNIQ THENL
     [EXISTS_TAC `--q - &1`; EXISTS_TAC `--q`] THEN
    ASM_SIMP_TAC[INT_ARITH `&0 < m ==> abs m = m`] THEN
    POP_ASSUM MP_TAC THEN
    UNDISCH_TAC `abs a = q * m + r` THEN
    UNDISCH_TAC `a:int < &0` THEN
    UNDISCH_TAC `&0 <= r` THEN UNDISCH_TAC `r:int < m` THEN
    INT_ARITH_TAC;
    COND_CASES_TAC THENL [ALL_TAC; MATCH_MP_TAC INT_REM_UNIQ THEN
      EXISTS_TAC `q:int`] THEN
    ASM_SIMP_TAC[INT_ARITH `&0 < m ==> abs m = m`] THEN
    POP_ASSUM MP_TAC THEN
    UNDISCH_TAC `abs a = q * m + r` THEN
    UNDISCH_TAC `~(a:int < &0)` THEN
    UNDISCH_TAC `&0 <= r` THEN UNDISCH_TAC `r:int < m` THEN
    INT_ARITH_TAC]);;

(* the properties of reduce_modulo that the group of the nerve uses:
   its values are in [0, m) (m > 0), it fixes the elements of the
   group, it is compatible with the sum, and it fixes 0 *)
let REDUCE_MODULO_PROPERTIES = prove
 (`!m a b.
     &0 <= m
     ==> (m = &0 \/ &0 <= reduce_modulo m a /\ reduce_modulo m a < m) /\
         ((m = &0 \/ &0 <= a /\ a < m) ==> reduce_modulo m a = a) /\
         reduce_modulo m (reduce_modulo m a + b) =
         reduce_modulo m (a + b) /\
         reduce_modulo m (a + reduce_modulo m b) =
         reduce_modulo m (a + b) /\
         reduce_modulo m (&0) = &0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_CASES_TAC `m:int = &0` THENL
   [ASM_REWRITE_TAC[reduce_modulo]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < m` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REDUCE_MODULO_REM] THEN
  ASM_SIMP_TAC[INT_REM_POS; INT_REM_EQ_SELF; INT_REM_EQ; INT_REM_ZERO;
    INT_ARITH `&0 < m ==> abs m = m`] THEN
  MP_TAC(SPECL [`a:int`; `m:int`] INT_DIVISION) THEN
  MP_TAC(SPECL [`b:int`; `m:int`] INT_DIVISION) THEN
  ASM_SIMP_TAC[INT_ARITH `&0 < m ==> ~(m = &0) /\ abs m = m`] THEN
  REPEAT STRIP_TAC THEN TRY ASM_ARITH_TAC THEN
  MP_TAC(SPECL [`a:int`; `m:int`] INT_REM_MOD_SELF) THEN
  MP_TAC(SPECL [`b:int`; `m:int`] INT_REM_MOD_SELF) THEN
  CONV_TAC INTEGER_RULE);;

(* reduce_modulo m a is congruent to a modulo m *)
let REDUCE_MODULO_CONG = prove
 (`!m a. &0 <= m ==> (reduce_modulo m a == a) (mod m)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `m:int = &0` THENL
   [ASM_REWRITE_TAC[reduce_modulo] THEN INTEGER_TAC;
    ASM_SIMP_TAC[REDUCE_MODULO_REM; INT_REM_MOD_SELF;
      INT_ARITH `&0 <= m /\ ~(m = &0) ==> &0 < m`]]);;

(* ------------------------------------------------------------------------- *)
(* The lists of the nerve, element by element.                               *)
(* ------------------------------------------------------------------------- *)

(* list_nth on CONS at any position *)
let LIST_NTH_CONS_CASES = prove
 (`!(h:A) t p.
     &0 <= p
     ==> list_nth (CONS h t) p =
         if p = &0 then h else list_nth t (p - &1)`,
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[LIST_NTH_CONS] THEN
  MP_TAC(SPECL [`h:A`; `t:A list`; `p - &1`] LIST_NTH_CONS) THEN
  REWRITE_TAC[INT_SUB_ADD] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
  ASM_ARITH_TAC);;

(* the length of CONS *)
let LIST_LENGTH_CONS = prove
 (`!(h:A) t. list_length (CONS h t) = list_length t + &1`,
  REWRITE_TAC[list_length; LENGTH; GSYM INT_OF_NUM_SUC]);;

(* the length of a list is nonnegative *)
let LIST_LENGTH_POS = prove
 (`!l:A list. &0 <= list_length l`,
  REWRITE_TAC[list_length; INT_POS]);;

(* MAP2 element by element *)
let MAP2_EL_INT = prove
 (`!(f:A->B->C) l l'.
     list_length l = list_length l'
     ==> list_length (MAP2 f l l') = list_length l /\
         !p. &0 <= p /\ p < list_length l
             ==> list_nth (MAP2 f l l') p =
                 f (list_nth l p) (list_nth l' p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[list_length; INT_OF_NUM_EQ] THEN
  DISCH_TAC THEN ASM_SIMP_TAC[LENGTH_MAP2] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_EXISTS; IMP_CONJ] THEN
  GEN_TAC THEN REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `q:num` THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[INT_OF_NUM_LT; LIST_NTH_OF_NUM] THEN
  DISCH_TAC THEN MATCH_MP_TAC EL_MAP2 THEN ASM_ARITH_TAC);;

(* S_j l element by element: a zero at position j *)
let NERVE_DEGENERACY_EL = prove
 (`!l j.
     &0 <= j /\ j <= list_length l
     ==> list_length (nerve_degeneracy j l) = list_length l + &1 /\
         !p. &0 <= p /\ p <= list_length l
             ==> list_nth (nerve_degeneracy j l) p =
                 if p < j then list_nth l p
                 else if p = j then &0 else list_nth l (p - &1)`,
  LIST_INDUCT_TAC THEN
    REWRITE_TAC[nerve_degeneracy; LIST_LENGTH_CONS] THENL
   [REWRITE_TAC[list_length; LENGTH] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[LENGTH] THEN
    SUBGOAL_THEN `j = &0 /\ p = &0` (CONJUNCTS_THEN SUBST1_TAC) THENL
     [ASM_ARITH_TAC; REWRITE_TAC[LIST_NTH_CONS; INT_LT_REFL]];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN COND_CASES_TAC THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    REWRITE_TAC[LIST_LENGTH_CONS] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[LIST_NTH_CONS_CASES; INT_ARITH `&0 <= p ==> ~(p < &0)`]
    THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[LIST_NTH_CONS_CASES; INT_ARITH
      `&0 <= p /\ ~(p = &0) ==> &0 <= p - &1`];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j - &1`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  ASM_REWRITE_TAC[LIST_LENGTH_CONS] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[LIST_NTH_CONS_CASES] THEN
  ASM_CASES_TAC `p:int = &0` THEN ASM_REWRITE_TAC[] THENL
   [COND_CASES_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `p - &1`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[INT_ARITH `p - &1 < j - &1 <=> p < j`;
    INT_ARITH `p - &1 = j - &1 <=> p = j`] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  ASM_SIMP_TAC[LIST_NTH_CONS_CASES; INT_ARITH
    `&0 <= p /\ ~(p = &0) ==> &0 <= p - &1`] THEN
  ASM_ARITH_TAC);;

(* nerve_merge element by element: the elements at the positions
   i - 1 - j and i - j of l (which starts at position j) are replaced by
   their sum in the group *)
let NERVE_MERGE_EL = prove
 (`!l m i j.
     j <= i - &1 /\ i - j < list_length l
     ==> list_length (nerve_merge m i j l) = list_length l - &1 /\
         !p. &0 <= p /\ p < list_length l - &1
             ==> list_nth (nerve_merge m i j l) p =
                 if p < i - &1 - j then list_nth l p
                 else if p = i - &1 - j
                 then reduce_modulo m (list_nth l p + list_nth
                   l (p + &1))
                 else list_nth l (p + &1)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[nerve_merge; add_int] THENL
   [REWRITE_TAC[list_length; LENGTH] THEN INT_ARITH_TAC; ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  MP_TAC(ISPEC `t:int list` list_CASES) THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  CONV_TAC(ONCE_DEPTH_CONV MATCH_CONV) THEN
  REWRITE_TAC[LIST_LENGTH_CONS] THENL
   [REWRITE_TAC[list_length; LENGTH] THEN INT_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN COND_CASES_TAC THENL
   [ASM_REWRITE_TAC[LIST_LENGTH_CONS; INT_ARITH `(x + &1) - &1 = x`;
      INT_SUB_REFL] THEN
    REPEAT STRIP_TAC THEN ASM_CASES_TAC `p:int = &0` THENL
     [ASM_SIMP_TAC[LIST_NTH_CONS; INT_LE_REFL; INT_LT_REFL];
       ALL_TAC] THEN
    SUBGOAL_THEN `~(p:int < &0) /\ ~(p + &1 = &0)` STRIP_ASSUME_TAC
    THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[LIST_NTH_CONS; LIST_NTH_CONS_CASES; INT_ADD_SUB];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`m:int`; `i:int`; `j + &1`]) THEN
  REWRITE_TAC[LIST_LENGTH_CONS] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  ASM_REWRITE_TAC[LIST_LENGTH_CONS] THEN
  CONJ_TAC THENL [INT_ARITH_TAC; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ISPECL [`h:int`; `nerve_merge m i (j + &1) (CONS h' t')`]
    LIST_NTH_CONS_CASES] THEN
  ASM_CASES_TAC `p:int = &0` THEN ASM_REWRITE_TAC[] THENL
   [COND_CASES_TAC THENL [REWRITE_TAC[LIST_NTH_CONS]; ASM_ARITH_TAC];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `p - &1`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[INT_ARITH `p - &1 < i - &1 - (j + &1) <=> p < i - &1 - j`;
    INT_ARITH `p - &1 = i - &1 - (j + &1) <=> p = i - &1 - j`;
    INT_ARITH `p - &1 + &1 = p`] THEN
  MP_TAC(ISPECL [`h:int`; `CONS (h':int) t'`; `p:int`]
    LIST_NTH_CONS_CASES) THEN
  MP_TAC(ISPECL [`h:int`; `CONS (h':int) t'`; `p + &1`]
    LIST_NTH_CONS_CASES) THEN
  ASM_SIMP_TAC[INT_ARITH `&0 <= p ==> &0 <= p + &1`;
    INT_ARITH `&0 <= p ==> ~(p + &1 = &0)`] THEN
  REWRITE_TAC[INT_ARITH `(p + &1) - &1 = p`] THEN
  REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `p < i - &1 - j` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `p = i - &1 - j` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
  ASM_REWRITE_TAC[]);;

(* list_filteri_from with the test j < k + |l| - 1 drops the last
   element of a nonempty l *)
let LIST_FILTERI_FROM_BUTLAST = prove
 (`!l:A list k.
     ~(l = [])
     ==> list_length (list_filteri_from k
                        (\j y. j < k + list_length l - &1) l) =
         list_length l - &1 /\
         !p. &0 <= p /\ p < list_length l - &1
             ==> list_nth (list_filteri_from k
                             (\j y. j < k + list_length l - &1) l) p =
                 list_nth l p`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[NOT_CONS_NIL] THEN GEN_TAC THEN
  MP_TAC(ISPEC `t:A list` list_CASES) THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THENL
   [REWRITE_TAC[list_filteri_from; LIST_LENGTH_CONS] THEN
    REWRITE_TAC[list_length; LENGTH; INT_ARITH `k < k + (&0 + &1) - &1
      <=> F`; INT_ARITH `(&0 + &1) - &1 = &0`] THEN
    REWRITE_TAC[INT_ADD_RID; INT_LT_REFL; LENGTH] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `k + &1`) THEN
  REWRITE_TAC[NOT_CONS_NIL; list_filteri_from; LIST_LENGTH_CONS] THEN
  REWRITE_TAC[INT_ARITH `k < k + ((x + &1) + &1) - &1 <=> &0 <= x`;
    INT_ARITH `k + ((x + &1) + &1) - &1 = (k + &1) + (x + &1) - &1`;
    LIST_LENGTH_POS] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[LIST_LENGTH_CONS] THEN
  CONJ_TAC THENL [INT_ARITH_TAC; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[LIST_NTH_CONS_CASES] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_ARITH_TAC);;

(* the tail element by element *)
let TL_EL_INT = prove
 (`!l:A list.
     ~(l = [])
     ==> list_length (TL l) = list_length l - &1 /\
         !p. &0 <= p ==> list_nth (TL l) p = list_nth l (p + &1)`,
  LIST_INDUCT_TAC THEN
  SIMP_TAC[NOT_CONS_NIL; TL; LIST_LENGTH_CONS; LIST_NTH_CONS] THEN
  INT_ARITH_TAC);;

(* D_i l element by element, for the three kinds of faces at once *)
let NERVE_FACE_EL = prove
 (`!m i n l.
     list_length l = n /\ &1 <= n /\ &0 <= i /\ i <= n
     ==> list_length (nerve_face m i n l) = n - &1 /\
         !p. &0 <= p /\ p < n - &1
             ==> list_nth (nerve_face m i n l) p =
                 if p < i - &1 then list_nth l p
                 else if p = i - &1
                 then reduce_modulo m (list_nth l p + list_nth
                   l (p + &1))
                 else list_nth l (p + &1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(l:int list = [])` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[list_length; LENGTH]) THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[nerve_face] THEN
  COND_CASES_TAC THENL
   [ASM_SIMP_TAC[TL_EL_INT] THEN REPEAT STRIP_TAC THEN
    COND_CASES_TAC THEN TRY COND_CASES_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  COND_CASES_TAC THENL
   [MP_TAC(ISPECL [`l:int list`; `&0`] LIST_FILTERI_FROM_BUTLAST) THEN
    ASM_REWRITE_TAC[list_filteri; INT_ADD_LID] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN COND_CASES_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`l:int list`; `m:int`; `i:int`;
    `&0`] NERVE_MERGE_EL) THEN
  ASM_REWRITE_TAC[INT_SUB_RZERO] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[]]);;

(* the positions of the zeros of a list that starts at position k, as
   nerve_simplex finds them: increasing, and as many as the list has
   zeros *)
let NERVE_ZEROS_FROM = prove
 (`!l k.
     (!p. MEM p (list_filter_map
                   (\(j,a). if a = &0 then SOME j else NONE)
                   (list_mapi_from k (\j a. j,a) l)) <=>
          k <= p /\ p < k + list_length l /\ list_nth l (p - k) = &0) /\
     PAIRWISE (<) (list_filter_map
                     (\(j,a). if a = &0 then SOME j else NONE)
                     (list_mapi_from k (\j a. j,a) l)) /\
     LENGTH (list_filter_map
               (\(j,a). if a = &0 then SOME j else NONE)
               (list_mapi_from k (\j a. j,a) l)) +
     LENGTH (FILTER (\a. ~(a = &0)) l) = LENGTH l`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[list_mapi_from; list_filter_map; MEM; PAIRWISE; LENGTH;
    FILTER; list_length; ADD_CLAUSES] THENL
   [INT_ARITH_TAC; ALL_TAC] THEN
  GEN_TAC THEN CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o SPEC `k + &1`) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[list_length]) THEN
  SUBGOAL_THEN
   `!p. k <= p /\ p < k + &(SUC (LENGTH (t:int list))) /\
        list_nth (CONS h t) (p - k) = &0 <=>
        p = k /\ h = &0 \/
        k + &1 <= p /\ p < (k + &1) + &(LENGTH t) /\
        list_nth t (p - (k + &1)) = &0`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN
    ASM_CASES_TAC `p:int = k` THEN
    ASM_REWRITE_TAC[INT_SUB_REFL; LIST_NTH_CONS; INT_LE_REFL] THENL
     [REWRITE_TAC[INT_ARITH `k < k + x + &1 <=> &0 <= x`; INT_POS] THEN
      INT_ARITH_TAC;
      ALL_TAC] THEN
    ASM_CASES_TAC `k:int <= p` THEN ASM_REWRITE_TAC[] THENL
     [ALL_TAC; ASM_ARITH_TAC] THEN
    ASM_SIMP_TAC[LIST_NTH_CONS_CASES; INT_ARITH `k <= p
      ==> &0 <= p - k`;
      INT_ARITH `~(p = k) ==> ~(p - k = &0)`;
      INT_ARITH `p - k - &1 = p - (k + &1)`] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  COND_CASES_TAC THEN CONV_TAC(ONCE_DEPTH_CONV MATCH_CONV) THEN
  ASM_REWRITE_TAC[MEM; PAIRWISE; LENGTH; ADD_CLAUSES] THEN
  REPEAT CONJ_TAC THEN TRY(GEN_TAC THEN INT_ARITH_TAC) THEN
  ASM_REWRITE_TAC[GSYM ALL_MEM] THEN INT_ARITH_TAC);;

(* nerve_simplex l: the degeneracy lists the positions of the zeros,
   decreasing, and the simplex the other elements *)
let NERVE_SIMPLEX_PARTS = prove
 (`!l. ?z. nerve_simplex l =
           Absm (Dgop z) (Nerve (FILTER (\a. ~(a = &0)) l)) /\
           PAIRWISE (\a b. b < a) z /\
           (!p. MEM p z <=>
                &0 <= p /\ p < list_length l /\ list_nth l p = &0) /\
           list_length z + list_length (FILTER (\a. ~(a = &0)) l) =
           list_length l`,
  GEN_TAC THEN REWRITE_TAC[nerve_simplex; LET_DEF; LET_END_DEF;
    list_mapi] THEN
  MP_TAC(SPECL [`l:int list`; `&0`] NERVE_ZEROS_FROM) THEN
  REWRITE_TAC[INT_ADD_LID; INT_SUB_RZERO] THEN STRIP_TAC THEN
  EXISTS_TAC `REVERSE (list_filter_map
    (\(j,a). if a = &0 then SOME j else NONE)
    (list_mapi_from (&0) (\j a. j,a) l))` THEN
  ASM_REWRITE_TAC[PAIRWISE_REVERSE_LT; MEM_REVERSE] THEN
  ASM_REWRITE_TAC[list_length; LENGTH_REVERSE; INT_OF_NUM_ADD]);;

(* the loop of nerve_list puts back the zeros at the positions of k *)
let NERVE_LIST_LOOP_ZEROS = prove
 (`!l j k.
     (!p. j <= p /\ p < j + list_length l
          ==> (MEM p k <=> list_nth l (p - j) = &0))
     ==> nerve_list_loop (j + list_length l) k j
           (FILTER (\a. ~(a = &0)) l) = l`,
  LIST_INDUCT_TAC THEN ONCE_REWRITE_TAC[nerve_list_loop] THEN
  REWRITE_TAC[LIST_LENGTH_CONS; INT_ADD_RID; list_length; LENGTH;
    INT_ARITH `j >= j`] THEN
  REWRITE_TAC[GSYM list_length] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[INT_ARITH `~(j >= j + x + &1) <=> &0 <= x`;
    LIST_LENGTH_POS] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`j + &1`; `k:int list`]) THEN
  ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `p:int`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[LIST_NTH_CONS_CASES; INT_ARITH
      `j + &1 <= p ==> &0 <= p - j /\ ~(p - j = &0)`] THEN
    REWRITE_TAC[INT_ARITH `p - j - &1 = p - (j + &1)`];
    ALL_TAC] THEN
  REWRITE_TAC[INT_ARITH `(j + &1) + x = j + x + &1`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j:int`) THEN
  REWRITE_TAC[INT_LE_REFL; INT_SUB_REFL; LIST_NTH_CONS;
    INT_ARITH `j < j + x + &1 <=> &0 <= x`; LIST_LENGTH_POS] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[FILTER] THEN
  ASM_CASES_TAC `h = &0` THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(ONCE_DEPTH_CONV MATCH_CONV) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[INT_ARITH `j >= j + x + &1 <=> x < &0`;
    GSYM INT_NOT_LE; LIST_LENGTH_POS]);;

(* a strictly decreasing list in [a, b) has at most b - a elements *)
let PAIRWISE_DECREASING_LENGTH_BOUND = prove
 (`!k a b.
     a <= b /\ PAIRWISE (\x y. y < x) k /\ ALL (\p. a <= p /\ p < b) k
     ==> list_length k <= b - a`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[list_length; LENGTH; PAIRWISE; ALL; GSYM INT_OF_NUM_SUC]
  THENL [INT_ARITH_TAC; REWRITE_TAC[GSYM list_length]] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`a:int`; `h:int`]) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT(POP_ASSUM MP_TAC) THEN REWRITE_TAC[GSYM ALL_MEM] THEN
    MESON_TAC[];
    ASM_ARITH_TAC]);;

(* the indices of a strictly decreasing list from j on are those from
   j + 1 on, and j if it is one *)
let LENGTH_FILTER_FROM_STEP = prove
 (`!k j.
     PAIRWISE (\x y. y < x) k
     ==> LENGTH (FILTER (\p. j <= p) k) =
         LENGTH (FILTER (\p. j + &1 <= p) k) + (if MEM j k then
           1 else 0)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[FILTER; MEM; LENGTH; PAIRWISE] THENL
   [ARITH_TAC; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `j:int`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_CASES_TAC `h:int = j` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN `~MEM (j:int) t` ASSUME_TAC THENL
     [UNDISCH_TAC `ALL (\y:int. y < j) t` THEN
      REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[INT_LT_REFL];
      ALL_TAC] THEN
    SUBGOAL_THEN `FILTER (\p. j <= p) t = [] /\
                  FILTER (\p. j + &1 <= p) t = []`
      (fun th -> REWRITE_TAC[th; LENGTH]) THENL
     [REWRITE_TAC[FILTER_EQ_NIL_ALL] THEN CONJ_TAC THEN
      UNDISCH_TAC `ALL (\y:int. y < j) t` THEN
        MATCH_MP_TAC MONO_ALL THEN
      REWRITE_TAC[] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[INT_LE_REFL; INT_ARITH `~(j + &1 <= j)`;
      LENGTH] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[INT_ARITH `~(h = j) ==> (j <= h
    <=> j + &1 <= h)`] THEN
  ASM_SIMP_TAC[INT_ARITH `~(h = j) ==> (j <= h <=> j + &1 <= h)`] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[LENGTH] THEN ARITH_TAC);;

(* the loop of nerve_list on a strictly decreasing k below n and a list
   l0 without zeros of the right length: a list of n - j elements with
   zeros exactly at the positions of k and the elements of l0 elsewhere;
   by induction on n - j *)
let NERVE_LIST_LOOP_ABSM = prove
 (`!d n j k l0.
     n - j = &d /\ PAIRWISE (\a b. b < a) k /\ ALL (\p. p < n) k /\
     ALL (\a. ~(a = &0)) l0 /\
     list_length l0 + &(LENGTH (FILTER (\p. j <= p) k)) = n - j
     ==> list_length (nerve_list_loop n k j l0) = n - j /\
         FILTER (\a. ~(a = &0)) (nerve_list_loop n k j l0) = l0 /\
         (!p. j <= p /\ p < n
              ==> (list_nth (nerve_list_loop n k j l0) (p - j) = &0 <=>
                   MEM p k)) /\
         (!P. P (&0) /\ ALL P l0 ==> ALL P (nerve_list_loop n k j l0))`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ONCE_REWRITE_TAC[nerve_list_loop] THENL
   [ASM_REWRITE_TAC[INT_ARITH `j >= n <=> n - j <= &0`;
     INT_LE_REFL] THEN
    SUBGOAL_THEN `l0:int list = []` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM LENGTH_EQ_NIL] THEN
      UNDISCH_TAC `list_length (l0:int list) + &(LENGTH (FILTER (\p.
        j <= p) k)) =
                   n - j` THEN
      ASM_REWRITE_TAC[list_length] THEN
      REWRITE_TAC[INT_OF_NUM_ADD; INT_OF_NUM_EQ] THEN ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[list_length; LENGTH; FILTER; ALL] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[INT_ARITH `j >= n <=> n - j <= &0`] THEN
  REWRITE_TAC[INT_ARITH `~(&(SUC d) <= &0)`] THEN
  MP_TAC(SPECL [`k:int list`; `j:int`] LENGTH_FILTER_FROM_STEP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`n:int`; `j + &1`; `k:int list`]) THEN
  ASM_REWRITE_TAC[INT_ARITH `n - (j + &1) = n - j - &1`;
    GSYM INT_OF_NUM_SUC; INT_ARITH `(x + &1) - &1 = x`] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `j < n` ASSUME_TAC THENL
   [UNDISCH_TAC `n - j = &(SUC d)` THEN
    REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  COND_CASES_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `l0:int list`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `list_length (l0:int list) + &(LENGTH (FILTER (\p.
        j <= p) k)) =
                   n - j` THEN
      ASM_REWRITE_TAC[GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_SUC] THEN
      INT_ARITH_TAC;
      STRIP_TAC] THEN
    ASM_REWRITE_TAC[LIST_LENGTH_CONS; FILTER; ALL] THEN
    REPEAT CONJ_TAC THEN TRY ASM_ARITH_TAC THEN
    TRY(REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[LIST_NTH_CONS_CASES; INT_ARITH
      `j <= p ==> &0 <= p - j`] THEN
    ASM_CASES_TAC `p:int = j` THEN ASM_REWRITE_TAC[INT_SUB_REFL] THEN
    ASM_SIMP_TAC[INT_ARITH `~(p = j) ==> ~(p - j = &0)`] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPEC `l0:int list` list_CASES) THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THENL
   [MP_TAC(SPECL [`FILTER (\p. j + &1 <= p) k`; `j + &1`; `n:int`]
      PAIRWISE_DECREASING_LENGTH_BOUND) THEN
    ASM_SIMP_TAC[PAIRWISE_DECREASING_FILTER] THEN
    REWRITE_TAC[GSYM ALL_MEM; MEM_FILTER] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM ALL_MEM]) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[INT_ARITH `j < n ==> j + &1 <= n`];
      ALL_TAC] THEN
    UNDISCH_TAC `list_length ([]:int list) + &(LENGTH (FILTER (\p.
      j <= p) k)) =
                 n - j` THEN
    ASM_REWRITE_TAC[list_length; LENGTH; ADD_CLAUSES] THEN
    UNDISCH_TAC `n - j = &(SUC d)` THEN
    REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  CONV_TAC(ONCE_DEPTH_CONV MATCH_CONV) THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:int list`) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ALL]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `list_length (CONS (h:int) t) +
                 &(LENGTH (FILTER (\p. j <= p) k)) = n - j` THEN
    ASM_REWRITE_TAC[LIST_LENGTH_CONS; ADD_CLAUSES; GSYM INT_OF_NUM_SUC]
    THEN INT_ARITH_TAC;
    STRIP_TAC] THEN
  ASM_REWRITE_TAC[LIST_LENGTH_CONS; FILTER; ALL] THEN
  REPEAT CONJ_TAC THEN TRY ASM_ARITH_TAC THEN
  TRY(REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[LIST_NTH_CONS_CASES; INT_ARITH
    `j <= p ==> &0 <= p - j`] THEN
  ASM_CASES_TAC `p:int = j` THEN ASM_REWRITE_TAC[INT_SUB_REFL] THEN
  ASM_SIMP_TAC[INT_ARITH `~(p = j) ==> ~(p - j = &0)`] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_ARITH_TAC);;

(* nerve_group m with its parts written out *)
let NERVE_GROUP_PARTS = prove
 (`!m. nerve_group m =
       Sab (Smgr
         (Smst (\n x. match x with
                        Nerve l ->
                          list_length l = n /\
                          ALL (\a. ~(a = &0) /\
                                   (m = &0 \/ &0 < a /\ a < m)) l
                      | _ -> F)
               (Nerve [])
               (\i n x. match x with
                          Nerve l ->
                            if i = &0 then nerve_simplex (TL l)
                            else if i = n then
                              nerve_simplex
                                (list_filteri (\j y. j < n - &1) l)
                            else nerve_simplex (nerve_merge m i (&0) l)
                        | _ -> Absm (Dgop []) x))
         (\n a b. nerve_simplex
                    (MAP2 (\u v. reduce_modulo m (add_int u v))
                       (nerve_list n a) (nerve_list n b)))
         (\n a. nerve_simplex
                  (MAP (\u. reduce_modulo m (negate_int u))
                     (nerve_list n a))))`,
  REWRITE_TAC[nerve_group; LET_DEF; LET_END_DEF; simplicial_set;
    simplicial_group]);;

(* the members of the nerve: the lists without zeros of elements of the
   group *)
let NERVE_MEMBER = prove
 (`!m n x.
     simplicial_member
       (group_simplicial_set (abelian_group_of (nerve_group m))) n x <=>
     ?l. x = Nerve l /\ list_length l = n /\
         ALL (\a. ~(a = &0) /\ (m = &0 \/ &0 < a /\ a < m)) l`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[NERVE_GROUP_PARTS; abelian_group_of; group_simplicial_set;
    simplicial_member] THEN
  MP_TAC(SPEC `x:simplex` (CONJUNCT1 (cases "simplex"))) THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN
  CONV_TAC(ONCE_DEPTH_CONV MATCH_CONV) THEN
  REWRITE_TAC[distinctness "simplex"; injectivity "simplex"] THEN
  MESON_TAC[]);;

(* nerve_list of an abstract simplex of the nerve *)
let NERVE_LIST_NERVE = prove
 (`!n k l. nerve_list n (Absm (Dgop k) (Nerve l)) =
           nerve_list_loop n k (&0) l`,
  REWRITE_TAC[nerve_list] THEN CONV_TAC(ONCE_DEPTH_CONV MATCH_CONV) THEN
  REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Lemma "Lists of the nerve".                                               *)
(* ------------------------------------------------------------------------- *)

(* (a) nerve_simplex (whose degeneracy lists the positions of the zeros,
   decreasing, and whose simplex lists the other elements) and
   nerve_list are inverse bijections between L_n and the abstract members
   of dimension n *)
let NERVE_LISTS_SIMPLICES = prove
 (`!m. &0 <= m
       ==> (!n l. cyclic_lists m n l
                  ==> abstract_member
                        (group_simplicial_set
                           (abelian_group_of (nerve_group m))) n
                        (nerve_simplex l) /\
                      nerve_list n (nerve_simplex l) = l) /\
           (!n a. abstract_member
                    (group_simplicial_set
                       (abelian_group_of (nerve_group m))) n a
                  ==> cyclic_lists m n (nerve_list n a) /\
                      nerve_simplex (nerve_list n a) = a)`,
  GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[cyclic_lists] THEN STRIP_TAC THEN
    MP_TAC(SPEC `l:int list` NERVE_SIMPLEX_PARTS) THEN
    DISCH_THEN(X_CHOOSE_THEN `z:int list` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[ABSTRACT_MEMBER_ABSM; NERVE_MEMBER;
      NERVE_LIST_NERVE;
      degeneracy_length; injectivity "simplex"; UNWIND_THM1] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[DEGENERACY_VALID_PAIRWISE; GSYM ALL_MEM] THEN
      ASM_MESON_TAC[];
      ASM_ARITH_TAC;
      UNDISCH_TAC `ALL (\a. m = &0 \/ &0 <= a /\ a < m) l` THEN
      REWRITE_TAC[GSYM ALL_MEM; MEM_FILTER] THEN
      MESON_TAC[INT_ARITH `&0 <= a /\ ~(a = &0) ==> &0 < a`];
      MP_TAC(SPECL [`l:int list`; `&0`; `z:int list`]
        NERVE_LIST_LOOP_ZEROS) THEN
      ASM_REWRITE_TAC[INT_ADD_LID; INT_SUB_RZERO] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[]];
    ALL_TAC] THEN
  MP_TAC(SPEC `a:abstract_simplex` ABSM_CASES) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`d:degeneracy`; `x:simplex`] THEN
  MP_TAC(SPEC `d:degeneracy` DGOP_CASES) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN X_GEN_TAC `k:int list` THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ABSTRACT_MEMBER_ABSM; NERVE_MEMBER;
    degeneracy_length] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `l0:int list` STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[NERVE_LIST_NERVE] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[DEGENERACY_VALID_PAIRWISE]) THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC o check (fun th ->
    is_conj(concl th) && is_comb(lhand(concl th)) &&
    fst(strip_comb(lhand(concl th))) = `PAIRWISE:(int->int->bool)->int
      list->bool`)) THEN
  SUBGOAL_THEN `&0 <= n` ASSUME_TAC THENL
   [MP_TAC(ISPEC `l0:int list` LIST_LENGTH_POS) THEN
    MP_TAC(ISPEC `k:int list` LIST_LENGTH_POS) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`num_of_int n`; `n:int`; `&0`; `k:int list`;
    `l0:int list`] NERVE_LIST_LOOP_ABSM) THEN
  SUBGOAL_THEN `FILTER (\p. &0 <= p) k = k` SUBST1_TAC THENL
   [MATCH_MP_TAC FILTER_ALL_EQ THEN
    UNDISCH_TAC `ALL (\x. &0 <= x /\ x < n) k` THEN
    MATCH_MP_TAC MONO_ALL THEN SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_SUB_RZERO; GSYM list_length] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `ALL (\x. &0 <= x /\ x < n) k` THEN
      MATCH_MP_TAC MONO_ALL THEN SIMP_TAC[];
      UNDISCH_TAC
       `ALL (\a. ~(a = &0) /\ (m = &0 \/ &0 < a /\ a < m)) l0` THEN
      MATCH_MP_TAC MONO_ALL THEN SIMP_TAC[];
      ASM_ARITH_TAC];
    STRIP_TAC] THEN
  REWRITE_TAC[cyclic_lists] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC
     `ALL (\a. ~(a = &0) /\ (m = &0 \/ &0 < a /\ a < m)) l0` THEN
    MATCH_MP_TAC MONO_ALL THEN REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `nerve_list_loop n k (&0) l0` NERVE_SIMPLEX_PARTS) THEN
  DISCH_THEN(X_CHOOSE_THEN `z:int list` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[injectivity "simplex"; injectivity "degeneracy"] THEN
  MATCH_MP_TAC PAIRWISE_DECREASING_MEM_EQ THEN ASM_REWRITE_TAC[] THEN
  GEN_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_SUB_RZERO]) THEN
  ASM_MESON_TAC[GSYM ALL_MEM; INT_LE_REFL]);;

(* S_j adds only a zero *)
let NERVE_DEGENERACY_FILTER = prove
 (`!l j. FILTER (\a. ~(a = &0)) (nerve_degeneracy j l) =
         FILTER (\a. ~(a = &0)) l`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[nerve_degeneracy; FILTER] THEN
  GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[FILTER]);;

(* (b) nerve_simplex (S_j l) = s_j (nerve_simplex l), and a zero at
   position k gives l = S_k D_k l *)
let NERVE_LISTS_DEGENERACIES = prove
 (`!m n l.
     &0 <= m /\ cyclic_lists m n l
     ==> (!j. &0 <= j /\ j <= n
              ==> nerve_simplex (nerve_degeneracy j l) =
                  degenerate_once j (nerve_simplex l)) /\
         (!k. &0 <= k /\ k < n /\ list_nth l k = &0
              ==> l = nerve_degeneracy k (nerve_face m k n l))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cyclic_lists] THEN STRIP_TAC THEN
  CONJ_TAC THEN X_GEN_TAC `j:int` THEN STRIP_TAC THENL
   [MP_TAC(SPECL [`l:int list`; `j:int`] NERVE_DEGENERACY_EL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPEC `l:int list` NERVE_SIMPLEX_PARTS) THEN
    DISCH_THEN(X_CHOOSE_THEN `z:int list` STRIP_ASSUME_TAC) THEN
    MP_TAC(SPEC `nerve_degeneracy j l` NERVE_SIMPLEX_PARTS) THEN
    DISCH_THEN(X_CHOOSE_THEN `z':int list` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[degenerate_once; insert_degeneracy;
      injectivity "simplex"; injectivity "degeneracy";
      NERVE_DEGENERACY_FILTER] THEN
    MATCH_MP_TAC PAIRWISE_DECREASING_MEM_EQ THEN
    ASM_SIMP_TAC[PAIRWISE_INSERT_INDEX; MEM_INSERT_INDEX] THEN
    X_GEN_TAC `p:int` THEN
    ASM_CASES_TAC `&0 <= p /\ p <= n` THENL
     [FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
      ASM_SIMP_TAC[INT_ARITH `p <= n ==> p < n + &1`] THEN
      ASM_CASES_TAC `p:int < j` THEN ASM_REWRITE_TAC[] THENL
       [ASM_SIMP_TAC[INT_ARITH `p < j ==> ~(p = j) /\ ~(j < p)`] THEN
        ASM_ARITH_TAC;
        ALL_TAC] THEN
      ASM_CASES_TAC `p:int = j` THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[INT_ARITH `~(p < j) /\ ~(p = j) ==> j < p`] THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC [`~(&0 <= p /\ p <= n)`; `&0 <= j`; `j <= n`]
    THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`m:int`; `j:int`; `n:int`; `l:int list`]
    NERVE_FACE_EL) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`nerve_face m j n l`; `j:int`] NERVE_DEGENERACY_EL) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  REWRITE_TAC[LIST_EQ_INT] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [INT_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `p:int` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `p:int`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  ASM_CASES_TAC `p:int < j` THEN ASM_REWRITE_TAC[] THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `p:int`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    ASM_CASES_TAC `p:int < j - &1` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `j = p + &1` SUBST_ALL_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[INT_ARITH `(p + &1) - &1 = p`; INT_ADD_RID] THEN
    MP_TAC(SPECL [`m:int`; `list_nth (l:int list) p`; `&0`]
      REDUCE_MODULO_PROPERTIES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
    MATCH_MP_TAC(TAUT `a /\ (b ==> c) ==> (a ==> b) ==> c`) THEN
    CONJ_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    UNDISCH_TAC `ALL (\a. m = &0 \/ &0 <= a /\ a < m) l` THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC LIST_NTH_MEM THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `p:int = j` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `p - &1`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[INT_ARITH `~(p < j) /\ ~(p = j) ==>
    ~(p - &1 < j - &1) /\ ~(p - &1 = j - &1)`; INT_SUB_ADD]);;

(* the elements of a list satisfy P when every list_nth does *)
let ALL_LIST_NTH_INT = prove
 (`!P (l:A list).
     ALL P l <=> !p. &0 <= p /\ p < list_length l ==> P (list_nth l p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM ALL_EL; list_length] THEN
  EQ_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP INT_OF_NUM_OF_INT) THEN
    DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
    REWRITE_TAC[LIST_NTH_OF_NUM] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_MESON_TAC[INT_OF_NUM_LT];
    DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `&i:int`) THEN
    ASM_REWRITE_TAC[INT_POS; INT_OF_NUM_LT; LIST_NTH_OF_NUM]]);;

(* rewrite the subterms of the goal with the conditional equations ths
   (of the form !x. A ==> l = r, such as the element by element
   descriptions of lists), the conditions A proved by ASM_ARITH_TAC *)
let COND_REWRITE_ARITH_TAC ths =
  let step (asl,w) =
    let cands = find_terms (fun t -> not (is_var t) && not (is_const t))
                  w in
    let rec try_all cs =
      match cs with
        [] -> failwith "COND_REWRITE_ARITH_TAC"
      | c::cs' ->
          (try tryfind (fun th ->
                 let th' = PART_MATCH (lhs o rand) th c in
                 (MP_TAC th' THEN ANTS_TAC THENL
                   [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC]) (asl,w)) ths
           with Failure _ -> try_all cs') in
    try_all cands in
  REPEAT step THEN REWRITE_TAC[];;

(* the same with the universally quantified assumptions *)
let ASM_COND_REWRITE_ARITH_TAC =
  W(fun (asl,_) -> COND_REWRITE_ARITH_TAC
      (filter (fun th -> is_forall(concl th)) (map snd asl)));;

(* decide the conditions of the goal (free of bound variables) one by
   one: by ASM_ARITH_TAC when the assumptions decide them, otherwise by a
   case split; finish each case by rewriting with ths *)
let COND_ARITH_CASES_TAC ths =
  let step (asl,w) =
    let t = find_term (fun t -> is_cond t &&
              subset (frees (rand(rator(rator t)))) (frees w)) w in
    let c = rand(rator(rator t)) in
    ((SUBGOAL_THEN c (fun th -> REWRITE_TAC[th]) THENL
       [ASM_ARITH_TAC; ALL_TAC]) ORELSE
     (SUBGOAL_THEN (mk_neg c) (fun th -> REWRITE_TAC[th]) THENL
       [ASM_ARITH_TAC; ALL_TAC]) ORELSE
     (ASM_CASES_TAC c THEN ASM_REWRITE_TAC[] THEN
      TRY(MATCH_MP_TAC(TAUT `F ==> q`) THEN ASM_ARITH_TAC))) (asl,w) in
  REPEAT(CHANGED_TAC step) THEN ASM_REWRITE_TAC ths;;

(* both, until nothing changes: the element by element computation of
   lists given by conditional formulas *)
let ELEMENT_CASES_TAC ths =
  REPEAT(CHANGED_TAC(ASM_COND_REWRITE_ARITH_TAC THEN
                     COND_ARITH_CASES_TAC ths));;

(* (c) D_i l is in L_(n-1), S_j l in L_(n+1), and the identities (7)
   and (8) of PRESENTATION hold *)
let NERVE_LISTS_FACES = prove
 (`!m n l.
     &0 <= m /\ cyclic_lists m n l
     ==> (!i. &1 <= n /\ &0 <= i /\ i <= n
              ==> cyclic_lists m (n - &1) (nerve_face m i n l)) /\
         (!j. &0 <= j /\ j <= n
              ==> cyclic_lists m (n + &1) (nerve_degeneracy j l)) /\
         (!i j. &2 <= n /\ &0 <= i /\ i < j /\ j <= n
                ==> nerve_face m i (n - &1) (nerve_face m j n l) =
                    nerve_face m (j - &1) (n - &1) (nerve_face m i n l))
         /\
         (!i j. &0 <= j /\ j <= n /\ &0 <= i /\ i <= n + &1
                ==> nerve_face m i (n + &1) (nerve_degeneracy j l) =
                    (if i < j
                     then nerve_degeneracy (j - &1) (nerve_face m i n l)
                     else if i = j \/ i = j + &1 then l
                     else nerve_degeneracy j
                            (nerve_face m (i - &1) n l)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cyclic_lists] THEN STRIP_TAC THEN
  MP_TAC(SPEC `m:int` REDUCE_MODULO_PROPERTIES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(!a b. reduce_modulo m (reduce_modulo m a + b) =
           reduce_modulo m (a + b)) /\
    (!a b. reduce_modulo m (a + reduce_modulo m b) =
           reduce_modulo m (a + b)) /\
    (!a. m = &0 \/ &0 <= reduce_modulo m a /\ reduce_modulo m a < m) /\
    (!q. &0 <= q /\ q < n
         ==> (m = &0 \/ &0 <= list_nth l q /\ list_nth l q < m)) /\
    (!q. &0 <= q /\ q < n
         ==> reduce_modulo m (list_nth l q) = list_nth l q)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ALL (\a. m = &0 \/ &0 <= a /\ a < m) l` THEN
    ASM_REWRITE_TAC[ALL_LIST_NTH_INT] THEN ASM_MESON_TAC[];
    FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      is_forall(concl th) && is_conj(snd(strip_forall(concl
        th)))))] THEN
  REPEAT CONJ_TAC THENL
   [(* D_i l is in L_(n-1) *)
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`m:int`; `i:int`; `n:int`; `l:int list`]
      NERVE_FACE_EL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[ALL_LIST_NTH_INT] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN
    REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    (* S_j l is in L_(n+1) *)
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`l:int list`; `j:int`] NERVE_DEGENERACY_EL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[ALL_LIST_NTH_INT] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[INT_ARITH `p < n + &1 ==> p <= n`] THEN
    REPEAT COND_CASES_TAC THEN TRY ASM_ARITH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    (* (7) *)
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`m:int`; `j:int`; `n:int`; `l:int list`]
      NERVE_FACE_EL) THEN
    MP_TAC(SPECL [`m:int`; `i:int`; `n:int`; `l:int list`]
      NERVE_FACE_EL) THEN
    ASM_REWRITE_TAC[] THEN
    (ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC]) THEN
    (ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC]) THEN
    MP_TAC(SPECL [`m:int`; `i:int`; `n - &1`; `nerve_face m j n l`]
      NERVE_FACE_EL) THEN
    MP_TAC(SPECL [`m:int`; `j - &1`; `n - &1`; `nerve_face m i n l`]
      NERVE_FACE_EL) THEN
    ASM_REWRITE_TAC[] THEN
    (ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC]) THEN
    (ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC]) THEN
    ASM_REWRITE_TAC[LIST_EQ_INT] THEN X_GEN_TAC `p:int` THEN
      STRIP_TAC THEN
    ELEMENT_CASES_TAC[INT_ADD_ASSOC];
    (* (8) *)
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`l:int list`; `j:int`] NERVE_DEGENERACY_EL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`m:int`; `i:int`; `n + &1`; `nerve_degeneracy j l`]
      NERVE_FACE_EL) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
    ASM_CASES_TAC `i:int < j` THEN ASM_REWRITE_TAC[] THENL
     [ALL_TAC; ASM_CASES_TAC `i = j \/ i = j + &1` THEN
      ASM_REWRITE_TAC[]] THENL
     [MP_TAC(SPECL [`m:int`; `i:int`; `n:int`; `l:int list`]
        NERVE_FACE_EL) THEN
      ASM_REWRITE_TAC[] THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
      MP_TAC(SPECL [`nerve_face m i n l`; `j - &1`]
        NERVE_DEGENERACY_EL) THEN
      ASM_REWRITE_TAC[] THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC];
      ALL_TAC;
      MP_TAC(SPECL [`m:int`; `i - &1`; `n:int`; `l:int list`]
        NERVE_FACE_EL) THEN
      ASM_REWRITE_TAC[] THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
      MP_TAC(SPECL [`nerve_face m (i - &1) n l`; `j:int`]
        NERVE_DEGENERACY_EL) THEN
      ASM_REWRITE_TAC[] THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC]] THEN
    ASM_REWRITE_TAC[LIST_EQ_INT] THEN
    (CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC]) THEN
    X_GEN_TAC `p:int` THEN STRIP_TAC THEN
    ELEMENT_CASES_TAC[INT_ADD_RID; INT_ADD_LID;
      INT_ARITH `(p + &1) - &1 = p /\ p - &1 + &1 = p`]]);;

(* the length of an element by element sum of two lists *)
let CYCLIC_SUM_LENGTH = prove
 (`!m (l:int list) l'.
     list_length l' = list_length l
     ==> list_length (MAP2 (\u v. reduce_modulo m (add_int u v)) l l') =
         list_length l`,
  MESON_TAC[MAP2_EL_INT]);;

(* the elements of an element by element sum of two lists *)
let CYCLIC_SUM_NTH = prove
 (`!m (l:int list) l' p.
     list_length l' = list_length l /\ &0 <= p /\ p < list_length l
     ==> list_nth (MAP2 (\u v. reduce_modulo m (add_int u v)) l l') p =
         reduce_modulo m (list_nth l p + list_nth l' p)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\u v. reduce_modulo m (add_int u v)`; `l:int list`;
    `l':int list`] MAP2_EL_INT) THEN
  ASM_SIMP_TAC[add_int]);;

(* (d) with the sum and the inverse element by element, L_n is an
   abelian group whose unit is the list of n zeros, and D_i and S_j are
   homomorphisms *)
let NERVE_LISTS_GROUPS = prove
 (`!m n l l' l''.
     &0 <= m /\ cyclic_lists m n l /\ cyclic_lists m n l' /\
     cyclic_lists m n l''
     ==> cyclic_lists m n
           (MAP2 (\u v. reduce_modulo m (add_int u v)) l l') /\
         cyclic_lists m n (MAP (\u. reduce_modulo m (negate_int u)) l)
           /\
         MAP2 (\u v. reduce_modulo m (add_int u v))
           (MAP2 (\u v. reduce_modulo m (add_int u v)) l l') l'' =
         MAP2 (\u v. reduce_modulo m (add_int u v)) l
           (MAP2 (\u v. reduce_modulo m (add_int u v)) l' l'') /\
         MAP2 (\u v. reduce_modulo m (add_int u v))
           (list_init n (\k. &0)) l = l /\
         MAP2 (\u v. reduce_modulo m (add_int u v))
           (MAP (\u. reduce_modulo m (negate_int u)) l) l =
         list_init n (\k. &0) /\
         MAP2 (\u v. reduce_modulo m (add_int u v)) l l' =
         MAP2 (\u v. reduce_modulo m (add_int u v)) l' l /\
         (!i. &1 <= n /\ &0 <= i /\ i <= n
              ==> nerve_face m i n
                    (MAP2 (\u v. reduce_modulo m (add_int u v)) l l') =
                  MAP2 (\u v. reduce_modulo m (add_int u v))
                    (nerve_face m i n l) (nerve_face m i n l')) /\
         (!j. &0 <= j /\ j <= n
              ==> nerve_degeneracy j
                    (MAP2 (\u v. reduce_modulo m (add_int u v)) l l') =
                  MAP2 (\u v. reduce_modulo m (add_int u v))
                    (nerve_degeneracy j l) (nerve_degeneracy j l'))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cyclic_lists] THEN STRIP_TAC THEN
  MP_TAC(SPEC `m:int` REDUCE_MODULO_PROPERTIES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(!a b. reduce_modulo m (reduce_modulo m a + b) =
           reduce_modulo m (a + b)) /\
    (!a b. reduce_modulo m (a + reduce_modulo m b) =
           reduce_modulo m (a + b)) /\
    reduce_modulo m (&0) = &0 /\
    (!a. m = &0 \/ &0 <= reduce_modulo m a /\ reduce_modulo m a < m) /\
    (!q. &0 <= q /\ q < n
         ==> reduce_modulo m (list_nth l q) = list_nth l q) /\
    (!q. &0 <= q /\ q < n
         ==> reduce_modulo m (list_nth l' q) = list_nth l' q)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC
     [`ALL (\a. m = &0 \/ &0 <= a /\ a < m) l`;
      `ALL (\a. m = &0 \/ &0 <= a /\ a < m) l'`] THEN
    ASM_REWRITE_TAC[ALL_LIST_NTH_INT] THEN ASM_MESON_TAC[];
    FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      is_forall(concl th) && is_conj(snd(strip_forall(concl
        th)))))] THEN
  MAP_EVERY ASSUME_TAC
   [CYCLIC_SUM_NTH; ISPEC `\u. reduce_modulo m (negate_int u)`
     LIST_NTH_MAP;
    GEN_ALL(CONJUNCT1(CONJUNCT2(SPEC_ALL LIST_INIT_PROPERTIES)))] THEN
  SUBGOAL_THEN
   `!l0 l1:int list.
      list_length l0 = n /\ list_length l1 = n
      ==> list_length (MAP2 (\u v. reduce_modulo m (add_int u
        v)) l0 l1) =
          n`
  ASSUME_TAC THENL [MESON_TAC[CYCLIC_SUM_LENGTH]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= n` ASSUME_TAC THENL
   [ASM_MESON_TAC[LIST_LENGTH_POS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `list_length (MAP2 (\u v. reduce_modulo m (add_int u v)) l l') = n /\
    list_length (MAP2 (\u v. reduce_modulo m (add_int u v)) l' l) = n /\
    list_length (MAP2 (\u v. reduce_modulo m (add_int u v)) l'
      l'') = n /\
    list_length (MAP (\u. reduce_modulo m (negate_int u)) l) = n /\
    list_length (list_init n (\k. &0)) = n`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[LIST_LENGTH_MAP; LIST_INIT_PROPERTIES]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[ALL_LIST_NTH_INT] THEN REPEAT STRIP_TAC THEN
    ELEMENT_CASES_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[ALL_LIST_NTH_INT] THEN REPEAT STRIP_TAC THEN
    ELEMENT_CASES_TAC[];
    ASM_SIMP_TAC[LIST_EQ_INT] THEN REPEAT STRIP_TAC THEN
    ELEMENT_CASES_TAC[] THEN REWRITE_TAC[add_int; INT_ADD_ASSOC];
    ASM_SIMP_TAC[LIST_EQ_INT] THEN REPEAT STRIP_TAC THEN
    ELEMENT_CASES_TAC[] THEN ASM_REWRITE_TAC[add_int; INT_ADD_LID] THEN
    ASM_COND_REWRITE_ARITH_TAC;
    ASM_SIMP_TAC[LIST_EQ_INT] THEN REPEAT STRIP_TAC THEN
    ELEMENT_CASES_TAC[] THEN
    ASM_REWRITE_TAC[add_int; negate_int; INT_ADD_LINV];
    ASM_SIMP_TAC[LIST_EQ_INT] THEN REPEAT STRIP_TAC THEN
    ELEMENT_CASES_TAC[] THEN REWRITE_TAC[add_int; INT_ADD_SYM];
    REPEAT STRIP_TAC THEN
    MAP_EVERY (fun t ->
      MP_TAC(SPECL [`m:int`; `i:int`; `n:int`; t] NERVE_FACE_EL) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC)
     [`l:int list`; `l':int list`;
      `MAP2 (\u v. reduce_modulo m (add_int u v)) l l'`] THEN
    ASM_SIMP_TAC[LIST_EQ_INT; CYCLIC_SUM_LENGTH] THEN
      REPEAT STRIP_TAC THEN
    ELEMENT_CASES_TAC[] THEN
    ASM_REWRITE_TAC[add_int] THEN TRY(AP_TERM_TAC THEN
      INT_ARITH_TAC) THEN
    ASM_COND_REWRITE_ARITH_TAC;
    REPEAT STRIP_TAC THEN
    MAP_EVERY (fun t ->
      MP_TAC(SPECL [t; `j:int`] NERVE_DEGENERACY_EL) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC)
     [`l:int list`; `l':int list`;
      `MAP2 (\u v. reduce_modulo m (add_int u v)) l l'`] THEN
    ASM_SIMP_TAC[LIST_EQ_INT; CYCLIC_SUM_LENGTH] THEN
      REPEAT STRIP_TAC THEN
    ELEMENT_CASES_TAC[] THEN ASM_REWRITE_TAC[add_int; INT_ADD_LID]]);;

(* ------------------------------------------------------------------------- *)
(* Theorem "VALID_NERVE_GROUP".                                              *)
(* ------------------------------------------------------------------------- *)

(* the simplicial sets with one vertex, the base point *)
let reduced_simplicial_set = new_definition
  `reduced_simplicial_set X <=>
     !x. simplicial_member X (&0) x ==> x = base_point X`;;

(* nerve_simplex l is non-degenerate exactly when l has no zeros, and
   then it is Nerve l *)
let NERVE_SIMPLEX_NONDEGENERATE = prove
 (`!l x. nerve_simplex l = Absm (Dgop []) x <=>
         ALL (\a. ~(a = &0)) l /\ x = Nerve l`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPEC `l:int list` NERVE_SIMPLEX_PARTS) THEN
  DISCH_THEN(X_CHOOSE_THEN `z:int list` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[injectivity "abstract_simplex";
    injectivity "degeneracy"]
  THEN
  SUBGOAL_THEN `z:int list = []
    <=> ALL (\a. ~(a = &0)) l` SUBST1_TAC THENL
   [REWRITE_TAC[ALL_LIST_NTH_INT] THEN EQ_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN ASM_MESON_TAC[MEM];
      DISCH_TAC THEN
      MP_TAC(ISPEC `z:int list` list_CASES) THEN STRIP_TAC THEN
      ASM_MESON_TAC[MEM]];
    ALL_TAC] THEN
  ASM_CASES_TAC `ALL (\a. ~(a = &0)) l` THEN
  ASM_SIMP_TAC[FILTER_ALL_EQ] THEN MESON_TAC[]);;

(* the nerve_list of the degenerate base point is the list of zeros *)
let NERVE_LIST_BASE_POINT = prove
 (`!X n. &0 <= n /\ base_point X = Nerve []
         ==> nerve_list n (degenerate_base_point X n) = list_init
           n (\k. &0)`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[degenerate_base_point; NERVE_LIST_NERVE] THEN
  MP_TAC(SPECL [`list_init n (\k:int. &0)`; `&0`;
    `list_init n (\k. n - &1 - k)`] NERVE_LIST_LOOP_ZEROS) THEN
  ASM_SIMP_TAC[LIST_INIT_PROPERTIES; INT_ADD_LID; INT_SUB_RZERO] THEN
  SUBGOAL_THEN `FILTER (\a. ~(a = &0)) (list_init n (\k:int. &0)) = []`
  SUBST1_TAC THENL
   [REWRITE_TAC[FILTER_EQ_NIL_ALL; GSYM ALL_MEM] THEN
    ASM_SIMP_TAC[LIST_INIT_PROPERTIES] THEN MESON_TAC[];
    ALL_TAC] THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[LIST_INIT_PROPERTIES] THEN
  EXISTS_TAC `n - &1 - p` THEN ASM_ARITH_TAC);;

(* the nerve of Z/m (Z for m = 0) is a valid abelian simplicial group,
   its simplicial set is reduced, and the faces of nerve_simplex l are
   those of the lists *)
let VALID_NERVE_GROUP = prove
 (`!m. &0 <= m
       ==> valid_abelian_simplicial_group (nerve_group m) /\
           reduced_simplicial_set
             (group_simplicial_set (abelian_group_of (nerve_group m)))
               /\
           (!n l i. cyclic_lists m n l /\ &1 <= n /\ &0 <= i /\ i <= n
                    ==> abstract_face
                          (group_simplicial_set
                             (abelian_group_of (nerve_group m))) i n
                          (nerve_simplex l) =
                        nerve_simplex (nerve_face m i n l))`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `m:int` NERVE_LISTS_SIMPLICES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC `m:int` NERVE_LISTS_DEGENERACIES) THEN
  MP_TAC(SPEC `m:int` NERVE_LISTS_FACES) THEN
  MP_TAC(SPEC `m:int` NERVE_LISTS_GROUPS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `!n x. simplicial_member
            (group_simplicial_set (abelian_group_of
              (nerve_group m))) n x
          ==> ?l. cyclic_lists m n l /\
                  nerve_simplex l = Absm (Dgop []) x`
  ASSUME_TAC THENL
   [REWRITE_TAC[NERVE_MEMBER; NERVE_SIMPLEX_NONDEGENERATE] THEN
    REPEAT STRIP_TAC THEN EXISTS_TAC `l:int list` THEN
    ASM_REWRITE_TAC[cyclic_lists] THEN
    UNDISCH_TAC
     `ALL (\a. ~(a = &0) /\ (m = &0 \/ &0 < a /\ a < m)) l` THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[INT_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n l x i. cyclic_lists m n l
     /\ nerve_simplex l = Absm (Dgop []) x /\
              &1 <= n /\ &0 <= i /\ i <= n
              ==> face (group_simplicial_set
                          (abelian_group_of (nerve_group m))) i n x =
                  nerve_simplex (nerve_face m i n l)`
  ASSUME_TAC THENL
   [REWRITE_TAC[NERVE_SIMPLEX_NONDEGENERATE] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[NERVE_GROUP_PARTS; abelian_group_of;
      group_simplicial_set; face; nerve_face] THEN
    CONV_TAC(ONCE_DEPTH_CONV MATCH_CONV) THEN REWRITE_TAC[] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    COND_CASES_TAC THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n l k. cyclic_lists m n l /\
            MEM k (degeneracy_indices (absm_degeneracy
              (nerve_simplex l)))
            ==> l = nerve_degeneracy k (nerve_face m k n l)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPEC `l:int list` NERVE_SIMPLEX_PARTS) THEN
    DISCH_THEN(X_CHOOSE_THEN `z:int list` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC
     `MEM k (degeneracy_indices (absm_degeneracy
       (nerve_simplex l)))` THEN
    ASM_REWRITE_TAC[degeneracy_indices; absm_degeneracy] THEN
    STRIP_TAC THEN
    MP_TAC(SPECL [`m:int`; `n:int`; `l:int list`]
      NERVE_LISTS_DEGENERACIES) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[cyclic_lists]) THEN
    ASM_REWRITE_TAC[cyclic_lists] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n x. simplicial_member
            (group_simplicial_set (abelian_group_of
              (nerve_group m))) n x
          ==> &0 <= n`
  ASSUME_TAC THENL
   [REWRITE_TAC[NERVE_MEMBER] THEN MESON_TAC[LIST_LENGTH_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `simplicial_member
      (group_simplicial_set (abelian_group_of (nerve_group m))) (&0)
      (Nerve [])`
  ASSUME_TAC THENL
   [REWRITE_TAC[NERVE_MEMBER; injectivity "simplex"; UNWIND_THM1] THEN
    REWRITE_TAC[list_length; LENGTH; ALL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. &0 <= n
        ==> nerve_list n
              (degenerate_base_point
                 (group_simplicial_set (abelian_group_of
                   (nerve_group m)))
                 n) =
            list_init n (\k. &0)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NERVE_LIST_BASE_POINT THEN
    ASM_REWRITE_TAC[NERVE_GROUP_PARTS; abelian_group_of;
      group_simplicial_set; base_point];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. simplicial_member
          (group_simplicial_set (abelian_group_of (nerve_group
            m))) (&0) x
        ==> x = base_point
                  (group_simplicial_set (abelian_group_of
                    (nerve_group m)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[NERVE_MEMBER] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[NERVE_GROUP_PARTS; abelian_group_of;
      group_simplicial_set; base_point; injectivity "simplex"] THEN
    REWRITE_TAC[GSYM LENGTH_EQ_NIL; GSYM INT_OF_NUM_EQ] THEN
    ASM_REWRITE_TAC[GSYM list_length];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[reduced_simplicial_set] THEN
  MP_TAC(ISPECL
   [`\n x. match x with
             Nerve l ->
               list_length l = n /\
               ALL (\a. ~(a = &0) /\ (m = &0 \/ &0 < a /\ a < m)) l
           | _ -> F`;
    `Nerve []`;
    `\i n x. match x with
               Nerve l ->
                 if i = &0 then nerve_simplex (TL l)
                 else if i = n then
                   nerve_simplex (list_filteri (\j y. j < n - &1) l)
                 else nerve_simplex (nerve_merge m i (&0) l)
             | _ -> Absm (Dgop []) x`;
    `cyclic_lists m`; `nerve_face m`;
    `\j (n:int) l. nerve_degeneracy j l`; `nerve_simplex`; `nerve_list`;
    `\(n:int) l l'. MAP2 (\u v. reduce_modulo m (add_int u v)) l l'`;
    `\(n:int) l. MAP (\u. reduce_modulo m (negate_int u)) l`]
   PRESENTATION_GROUP) THEN
  MP_TAC(ISPECL
   [`\n x. match x with
             Nerve l ->
               list_length l = n /\
               ALL (\a. ~(a = &0) /\ (m = &0 \/ &0 < a /\ a < m)) l
           | _ -> F`;
    `Nerve []`;
    `\i n x. match x with
               Nerve l ->
                 if i = &0 then nerve_simplex (TL l)
                 else if i = n then
                   nerve_simplex (list_filteri (\j y. j < n - &1) l)
                 else nerve_simplex (nerve_merge m i (&0) l)
             | _ -> Absm (Dgop []) x`;
    `cyclic_lists m`; `nerve_face m`;
    `\j (n:int) l. nerve_degeneracy j l`; `nerve_simplex`]
   PRESENTATION) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[NERVE_GROUP_PARTS; abelian_group_of;
    group_simplicial_set; simplicial_member; face; base_point]) THEN
  REWRITE_TAC[NERVE_GROUP_PARTS; abelian_group_of; group_simplicial_set;
    simplicial_member; face; base_point] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP;
    TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p
      ==> r)`; FORALL_AND_THM]) THEN
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC o check
    (is_conj o concl)))
  THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM MATCH_ACCEPT_TAC; ASM_MESON_TAC[]];
    STRIP_TAC] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM MATCH_ACCEPT_TAC;
      REPEAT GEN_TAC THEN DISCH_TAC THEN
      SUBGOAL_THEN `&0 <= n` ASSUME_TAC THENL
       [ASM_MESON_TAC[cyclic_lists; LIST_LENGTH_POS]; ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN ASM_MESON_TAC[];
      ASM_MESON_TAC[]];
    STRIP_TAC] THEN
  REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM MATCH_ACCEPT_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Lemma "Reduced simplicial sets".                                          *)
(* ------------------------------------------------------------------------- *)

(* the complexes whose differential vanishes in degree 1 *)
let degree_one_cycles = new_definition
  `degree_one_cycles c <=>
     !x. complex_member c (&1) x
         ==> chain_of (differential c (&1) x) = frag_0`;;

(* the face indices of dimension 1 *)
let LIST_INIT_ONE_ID = prove
 (`list_init (&1 + &1) (\i:int. i) = [&0; &1]`,
  REWRITE_TAC[INT_OF_NUM_ADD; LIST_INIT_OF_NUM;
    ARITH_RULE `1 + 1 = SUC (SUC 0)`; LIST_INIT_NUM_CONS;
    CONJUNCT1 list_init_num] THEN
  REWRITE_TAC[INT_ADD_LID; ADD_CLAUSES]);;

(* the simplicial set of a valid abelian simplicial group is valid *)
let VALID_ABELIAN_GROUP_SET = prove
 (`!G. valid_abelian_simplicial_group G
       ==> valid_simplicial_set (group_simplicial_set
         (abelian_group_of G))`,
  GEN_TAC THEN
  MP_TAC(SPEC `G:abelian_simplicial_group`
    (cases "abelian_simplicial_group")) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[valid_abelian_simplicial_group;
    abelian_group_of] THEN
  MESON_TAC[VALID_SIMPLICIAL_GROUP_LAWS]);;

(* in a valid reduced simplicial set the only abstract member of
   dimension 0 is the base point, the only generator of degree 0 of the
   chains is the base point, and the differential of the chains vanishes
   in degree 1 *)
let REDUCED_SIMPLICIAL_SET = prove
 (`!X. valid_simplicial_set X /\ reduced_simplicial_set X
       ==> (!a. abstract_member X (&0) a <=>
                a = Absm (Dgop []) (base_point X)) /\
           (!x. complex_member (chains X) (&0) x <=>
                x = Gmsm (base_point X)) /\
           degree_one_cycles (chains X)`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `X:simplicial_set` VALID_SIMPLICIAL_SET_ALT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!a. abstract_member X (&0) a <=> a = Absm (Dgop []) (base_point X)`
  ASSUME_TAC THENL
   [GEN_TAC THEN EQ_TAC THENL
     [MP_TAC(SPEC `a:abstract_simplex` ABSM_CASES) THEN
      REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`d:degeneracy`; `x:simplex`] THEN
      MP_TAC(SPEC `d:degeneracy` DGOP_CASES) THEN
      REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN X_GEN_TAC `k:int list` THEN
      DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[ABSTRACT_MEMBER_ABSM; DEGENERACY_VALID_PAIRWISE;
        degeneracy_length] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `k:int list = []` SUBST_ALL_TAC THENL
       [MP_TAC(ISPEC `k:int list` list_CASES) THEN STRIP_TAC THEN
        ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `ALL (\x. &0 <= x /\ x < &0) k` THEN
        ASM_REWRITE_TAC[ALL] THEN INT_ARITH_TAC;
        ALL_TAC] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[list_length; LENGTH;
        INT_SUB_RZERO]) THEN
      REWRITE_TAC[injectivity "abstract_simplex"] THEN
      ASM_MESON_TAC[reduced_simplicial_set];
      DISCH_THEN SUBST1_TAC THEN
      ASM_REWRITE_TAC[ABSTRACT_MEMBER_ABSM; DEGENERACY_VALID_PAIRWISE;
        degeneracy_length; PAIRWISE; ALL; list_length; LENGTH;
        INT_SUB_RZERO]];
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN CONJ_TAC THENL
   [REWRITE_TAC[CHAINS_MEMBER] THEN
    ASM_MESON_TAC[reduced_simplicial_set];
    ALL_TAC] THEN
  REWRITE_TAC[degree_one_cycles; CHAINS_MEMBER] THEN GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `y:simplex` STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[CHAINS_DIFFERENTIAL] THEN
  REWRITE_TAC[face_sum; INT_LT_REFL; LIST_INIT_ONE_ID; ITLIST;
    ABSTRACT_FACE_NONDEGENERATE] THEN
  SUBGOAL_THEN
   `!i. &0 <= i /\ i <= &1
        ==> face X i (&1) y = Absm (Dgop []) (base_point X)`
  (fun th -> SIMP_TAC[th; INT_POS; INT_LE_REFL]) THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `abstract_member X (&1 - &1) (face X i (&1) y)` MP_TAC
    THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[INT_LE_REFL];
      ASM_REWRITE_TAC[INT_SUB_REFL]];
    ALL_TAC] THEN
  REWRITE_TAC[SIGN_POWER_VALUES] THEN
  W(fun (_,w) -> ACCEPT_TAC(FRAG_MODULE w)));;

(* (eq:nerved) for m = 0 and every list l of length n >= 1, also one with
   zeros, d [l] = sum_i (-1)^i [D_i l] in the chains of K(Z, 1) *)
let NERVE_DIFFERENTIAL = prove
 (`!n l.
     &1 <= n /\ list_length l = n
     ==> SND (complex_of
               (chains (group_simplicial_set
                  (abelian_group_of (nerve_group (&0)))))) n
           (abstract_frag (nerve_simplex l)) =
         ITLIST (\i c. frag_add
                         (frag_cmul (sign_power i)
                            (abstract_frag
                               (nerve_simplex (nerve_face (&0) i n l))))
                         c)
           (list_init (n + &1) (\i. i)) frag_0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `&0` VALID_NERVE_GROUP) THEN
  MP_TAC(SPEC `&0` NERVE_LISTS_SIMPLICES) THEN
  REWRITE_TAC[INT_LE_REFL] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `cyclic_lists (&0) n l` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[cyclic_lists; GSYM ALL_MEM]; ALL_TAC] THEN
  REWRITE_TAC[SND_COMPLEX_OF] THEN
  ASM_SIMP_TAC[FRAG_EXTEND_ABSTRACT_FRAG; VALID_ABELIAN_GROUP_SET] THEN
  ASM_SIMP_TAC[face_sum; INT_ARITH `&1 <= n ==> ~(n < &1)`] THEN
  MATCH_MP_TAC ITLIST_FRAG_SUM_EQ THEN
  ASM_SIMP_TAC[LIST_INIT_PROPERTIES; INT_ARITH `&1 <= n
    ==> &0 <= n + &1`]
  THEN REPEAT STRIP_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The formal sums sigma(k) of the proof of Theorem "The circle".           *)
(* ------------------------------------------------------------------------- *)

(* induction on the integers in both directions *)
let INT_INDUCT_BOTH_WAYS = prove
 (`!P. P (&0) /\ (!k. P k <=> P (k + &1)) ==> !k. P k`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!n. P (&n) /\ P (-- &n)` ASSUME_TAC THENL
   [INDUCT_TAC THEN REWRITE_TAC[INT_NEG_0; GSYM INT_OF_NUM_SUC] THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_MESON_TAC[INT_ARITH `--(x + &1) + &1 = --x`];
    GEN_TAC THEN DISJ_CASES_TAC(SPEC `k:int` INT_IMAGE) THEN
    ASM_MESON_TAC[]]);;

(* a sum sigma(k) of P(i) for i in [0, k) (counted negatively for k < 0)
   is determined by sigma(0) = 0 and sigma(k + 1) = sigma(k) + P(k) *)
let SIGMA_UNIQUE = prove
 (`!sig:(int->A frag)->int->A frag.
     (!P. sig P (&0) = frag_0) /\
     (!P k. sig P (k + &1) = frag_add (sig P k) (P k))
     ==> !P R. R (&0) = frag_0 /\
               (!k. R (k + &1) = frag_add (R k) (P k))
               ==> !k. sig P k = R k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC INT_INDUCT_BOTH_WAYS THEN ASM_REWRITE_TAC[] THEN
  GEN_TAC THEN EQ_TAC THEN SIMP_TAC[] THEN
  DISCH_THEN(MP_TAC o AP_TERM `\x:A frag. frag_sub x (P (k:int))`) THEN
  REWRITE_TAC[FRAG_MODULE `frag_sub (frag_add (x:A frag) y) y = x`]);;

(* list_init with one more element at the end *)
let LIST_INIT_SNOC = prove
 (`!m (f:int->A).
     &0 <= m ==> list_init (m + &1) f = APPEND (list_init m f) [f m]`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` SUBST1_TAC o
    REWRITE_RULE[GSYM INT_OF_NUM_EXISTS]) THEN
  REWRITE_TAC[INT_OF_NUM_ADD; LIST_INIT_OF_NUM; GSYM ADD1;
    list_init_num]);;

(* list_init of length 0 *)
let LIST_INIT_ZERO = prove
 (`!f:int->A. list_init (&0) f = []`,
  REWRITE_TAC[LIST_INIT_OF_NUM; list_init_num]);;

(* a sum ITLIST frag_add with an accumulator *)
let ITLIST_FRAG_ADD_ACCUMULATOR = prove
 (`!l a:A frag. ITLIST frag_add l a = frag_add (ITLIST frag_add l
   frag_0) a`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ITLIST] THENL
   [CONV_TAC FRAG_MODULE; ALL_TAC] THEN
  GEN_TAC THEN ONCE_ASM_REWRITE_TAC[] THEN CONV_TAC FRAG_MODULE);;

(* the sums sigma(k) exist: the sum of P(0), ..., P(k - 1) for k >= 0,
   and minus the sum of P(k), ..., P(-1) for k < 0 *)
let CIRCLE_SIGMA_EXISTS = prove
 (`?sig:(int->A frag)->int->A frag.
     (!P. sig P (&0) = frag_0) /\
     (!P k. sig P (k + &1) = frag_add (sig P k) (P k)) /\
     (!P k. &0 <= k ==> sig P k = ITLIST frag_add (list_init k
       P) frag_0) /\
     (!P k. k <= &0
            ==> sig P k =
                frag_neg (ITLIST frag_add (list_init (--k) (\j.
                  P (k + j)))
                            frag_0))`,
  EXISTS_TAC
   `\(P:int->A frag) k.
      if &0 <= k then ITLIST frag_add (list_init k P) frag_0
      else frag_neg (ITLIST frag_add (list_init (--k) (\j. P (k + j)))
                       frag_0)` THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!(P:int->A frag) k.
      k <= &0
      ==> (if &0 <= k then ITLIST frag_add (list_init k P) frag_0
           else frag_neg (ITLIST frag_add (list_init (--k) (\j.
             P (k + j)))
                            frag_0)) =
          frag_neg (ITLIST frag_add (list_init (--k) (\j. P (k + j)))
                      frag_0)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `k = &0` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[INT_NEG_0; LIST_INIT_ZERO; ITLIST] THEN
    CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  REWRITE_TAC[INT_LE_REFL; LIST_INIT_ZERO; ITLIST] THEN
  REPEAT GEN_TAC THEN ASM_CASES_TAC `&0 <= k` THENL
   [ASM_SIMP_TAC[INT_ARITH `&0 <= k ==> &0 <= k + &1`; LIST_INIT_SNOC;
      ITLIST_APPEND; ITLIST] THEN
    ONCE_REWRITE_TAC[ITLIST_FRAG_ADD_ACCUMULATOR] THEN
      CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  ASM_SIMP_TAC[INT_ARITH `~(&0 <= k) ==> k + &1 <= &0`;
    INT_ARITH `~(&0 <= k) ==> k <= &0`] THEN
  SUBGOAL_THEN `--k = (--(k + &1)) + &1` SUBST1_TAC THENL
   [INT_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[LIST_INIT_CONS; INT_ARITH `~(&0 <= k)
    ==> &0 <= --(k + &1)`;
    ITLIST; INT_ADD_RID; INT_ARITH `k + j + &1 = (k + &1) + j`] THEN
  CONV_TAC FRAG_MODULE);;

(* the properties of the sums sigma(k) used in the proof: they are
   additive in P, commute with additive maps, telescope, count, and
   split at a: sigma(a + k) = sigma(a) + (a + sigma(k)) *)
let SIGMA_PROPERTIES = prove
 (`!sig:(int->A frag)->int->A frag.
     (!P. sig P (&0) = frag_0) /\
     (!P k. sig P (k + &1) = frag_add (sig P k) (P k))
     ==> (!P Q k. sig (\i. frag_add (P i) (Q i)) k =
                  frag_add (sig P k) (sig Q k)) /\
         (!P Q k. sig (\i. frag_sub (P i) (Q i)) k =
                  frag_sub (sig P k) (sig Q k)) /\
         (!P c k. sig (\i. frag_cmul c (P i)) k = frag_cmul c (sig P k))
           /\
         (!P k. sig (\i. frag_neg (P i)) k = frag_neg (sig P k)) /\
         (!k. sig (\i. frag_0) k = frag_0) /\
         (!c k. sig (\i. c) k = frag_cmul k c) /\
         (!Q k. sig (\i. frag_sub (Q i) (Q (i + &1))) k =
                frag_sub (Q (&0)) (Q k)) /\
         (!P a k. sig P (a + k) = frag_add (sig P a) (sig (\i. P
           (a + i)) k))`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SIGMA_UNIQUE) THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!P a k. (sig:(int->A frag)->int->A frag) (\i. P (a + i)) k =
            frag_sub (sig P (a + k)) (sig P a)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN SPEC_TAC(`k:int`,`k:int`) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[INT_ADD_RID; INT_ADD_ASSOC] THEN
      CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  TRY(ASM_REWRITE_TAC[] THEN CONV_TAC FRAG_MODULE THEN NO_TAC) THEN
  SPEC_TAC(`k:int`,`k:int`) THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[INT_SUB_REFL] THEN TRY GEN_TAC THEN
  CONV_TAC FRAG_MODULE);;

(* the chain [l] of a list: the generator of Nerve l if l has no zeros,
   and 0 otherwise *)
let NERVE_SIMPLEX_FRAG = prove
 (`!l. abstract_frag (nerve_simplex l) =
       if ALL (\a. ~(a = &0)) l then frag_of (Gmsm (Nerve l))
         else frag_0`,
  GEN_TAC THEN ASM_CASES_TAC `ALL (\a. ~(a = &0)) l` THEN
  ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `nerve_simplex l = Absm (Dgop []) (Nerve l)` SUBST1_TAC
    THENL [ASM_REWRITE_TAC[NERVE_SIMPLEX_NONDEGENERATE]; ALL_TAC] THEN
    REWRITE_TAC[abstract_frag; degeneracy_is_identity];
    MP_TAC(SPEC `l:int list` NERVE_SIMPLEX_PARTS) THEN
    DISCH_THEN(X_CHOOSE_THEN `z:int list` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[abstract_frag; degeneracy_is_identity] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    UNDISCH_TAC `~ALL (\a. ~(a = &0)) l` THEN
    REWRITE_TAC[ALL_LIST_NTH_INT] THEN ASM_MESON_TAC[MEM]]);;

(* the chain of a list of terms given by list_init *)
let TERMS_CHAIN_LIST_INIT = prove
 (`!m f. terms_chain (list_init m f) =
         ITLIST frag_add
           (list_init m (\j. frag_cmul (FST (f j)) (frag_of
             (SND (f j)))))
           frag_0`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[LIST_INIT_AS_MAP] THEN
  SPEC_TAC(`list_init m (\i:int. i)`,`l:int list`) THEN
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[MAP; terms_chain; ITLIST]);;

(* minus a sum given by list_init, term by term *)
let ITLIST_LIST_INIT_NEG = prove
 (`!m (Fs:int->A frag) Gs.
     (!j. &0 <= j /\ j < m ==> Fs j = frag_neg (Gs j))
     ==> ITLIST frag_add (list_init m Fs) frag_0 =
         frag_neg (ITLIST frag_add (list_init m Gs) frag_0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `list_init m (Fs:int->A frag) = list_init m (\j.
    frag_neg (Gs j))`
  SUBST1_TAC THENL [MATCH_MP_TAC LIST_INIT_EQ THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[LIST_INIT_AS_MAP] THEN
  SPEC_TAC(`list_init m (\i:int. i)`,`l:int list`) THEN
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[MAP; ITLIST] THEN
  CONV_TAC FRAG_MODULE);;

(* sums sigma commute with additive maps, and with finite sums *)
let SIGMA_LINEAR = prove
 (`!sig:(int->A frag)->int->A frag.
     (!P. sig P (&0) = frag_0) /\
     (!P k. sig P (k + &1) = frag_add (sig P k) (P k))
     ==> (!f:A->A frag P k.
            frag_extend f (sig P k) = sig (\i. frag_extend f
              (P i)) k) /\
         (!Fs (J:B list) k.
            sig (\i. ITLIST (\j c. frag_add (Fs i j) c) J frag_0) k =
            ITLIST (\j c. frag_add (sig (\i. Fs i j) k) c) J frag_0)`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SIGMA_UNIQUE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SIGMA_PROPERTIES) THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN CONV_TAC SYM_CONV THEN
     SPEC_TAC(`k:int`,`k:int`) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[FRAG_EXTEND_0; FRAG_EXTEND_ADD];
    GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ITLIST] THEN
    ASM_REWRITE_TAC[]]);;

(* the name of the 1-simplex of the circle *)
let SPHERE_ONE_NAME = prove
 (`APPEND "s" (string_of_int (&1)) = "s1"`,
  REWRITE_TAC[string_of_int; INT_ARITH `~(&1:int = &0)
    /\ ~(&1:int < &0)`;
    NUM_OF_INT_OF_NUM] THEN
  ONCE_REWRITE_TAC[digits_of_num] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ONCE_REWRITE_TAC[digits_of_num] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[num_CONV `1`; EL; HD; TL; APPEND]);;

(* the complex of the circle (Theorem "The finite simplicial sets"): it
   is valid, its generators are * in degree 0 and s1 in degree 1, and
   its differential is 0 *)
let SPHERE_ONE_CHAINS = prove
 (`valid_complex (space_chains (sphere (&1))) /\
   (!n g. complex_member (space_chains (sphere (&1))) n g <=>
          n = &0 /\ g = Gmsm (Cell "*") \/
          n = &1 /\ g = Gmsm (Cell "s1")) /\
   (!n x. x IN group_carrier (FST (complex_of (space_chains
     (sphere (&1))))
                                 n)
          ==> SND (complex_of (space_chains (sphere (&1)))) n
            x = frag_0)`,
  MP_TAC(SPEC `&1` IS_SPACE_SPHERE) THEN
  REWRITE_TAC[INT_LE_REFL; sphere; finite_space; effective_space;
    is_space; space_chains; effective_homology_of_effective;
      efhm_complex;
    equivalence_left; trivial_equivalence; trivial_reduction;
    reduction_bottom; effective_chains; effective_chain_complex;
    effective_complex; SPHERE_ONE_NAME] THEN
  REWRITE_TAC[LIST_INIT_ONE_ID; ONCE_REWRITE_RULE[LIST_INIT_AS_MAP]
    LIST_INIT_ONE_ID] THEN
  ONCE_REWRITE_TAC[LIST_INIT_AS_MAP] THEN
    REWRITE_TAC[LIST_INIT_ONE_ID; MAP]
  THEN
  ABBREV_TAC `tb = [&0,"*",[]; &1,"s1",
    [degenerate_vertex (&1 - &1) "*"; degenerate_vertex (&1 - &1)
      "*"]]` THEN
  STRIP_TAC THEN ASM_SIMP_TAC[VALID_CHAINS] THEN
  SUBGOAL_THEN
   `!n x. simplicial_member (finite_simplicial_set
            (tb:(int#(char)list#(abstract_simplex)list)list)) n x <=>
          n = &0 /\ x = Cell "*" \/ n = &1 /\ x = Cell "s1"`
  ASSUME_TAC THENL
   [EXPAND_TAC "tb" THEN REWRITE_TAC[FINITE_SIMPLICIAL_SET_MEMBER; MEM;
      PAIR_EQ] THEN MESON_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[CHAINS_MEMBER] THEN MESON_TAC[];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[SND_COMPLEX_OF] THEN
  MATCH_MP_TAC FRAG_EXTEND_EQ_0 THEN
  UNDISCH_TAC `x IN group_carrier (FST (complex_of
    (chains (finite_simplicial_set
      (tb:(int#(char)list#(abstract_simplex)list)list)))) n)` THEN
  REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM; SUBSET] THEN
  DISCH_TAC THEN X_GEN_TAC `g:generator` THEN
  DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o C MATCH_MP th)) THEN
  ASM_REWRITE_TAC[CHAINS_MEMBER] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[CHAINS_DIFFERENTIAL] THEN
  ASM_REWRITE_TAC[face_sum] THEN
  REWRITE_TAC[INT_LT_REFL; INT_ARITH `&0 < &1`;
    LIST_INIT_ONE_ID; ITLIST;
    ABSTRACT_FACE_NONDEGENERATE] THEN
  SUBGOAL_THEN
   `PAIRWISE (\e e'. ~(FST e = FST e' /\ FST (SND e) = FST (SND e')))
     (tb:(int#(char)list#(abstract_simplex)list)list)`
  ASSUME_TAC THENL
   [EXPAND_TAC "tb" THEN REWRITE_TAC[PAIRWISE; ALL] THEN
    CONV_TAC(DEPTH_CONV INT_RED_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `MEM (&1,"s1",[degenerate_vertex (&1 - &1) "*";
    degenerate_vertex (&1 - &1) "*"])
      (tb:(int#(char)list#(abstract_simplex)list)list)` ASSUME_TAC THENL
   [EXPAND_TAC "tb" THEN REWRITE_TAC[MEM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`tb:(int#(char)list#(abstract_simplex)list)list`; `&1`;
    `"s1"`; `[degenerate_vertex (&1 - &1) "*";
              degenerate_vertex (&1 - &1) "*"]`]
    FINITE_SIMPLICIAL_SET_FACE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[LENGTH; ARITH_RULE `SUC (SUC 0) = 2`;
    NUM_OF_INT_OF_NUM] THEN
  CONV_TAC(DEPTH_CONV INT_RED_CONV) THEN
  REWRITE_TAC[prove(`EL 0 [a:A; b] = a /\ EL 1 [a; b] = b`,
    REWRITE_TAC[EL; HD; TL; ONE]); SIGN_POWER_VALUES] THEN
  CONV_TAC FRAG_MODULE);;

(* identities on the carrier of a degree of a complex: on the generators,
   for 0 and for differences *)
let COMPLEX_CARRIER_INDUCT = prove
 (`!c n P. P frag_0 /\ (!g. complex_member c n g ==> P (frag_of g)) /\
           (!x y. P x /\ P y ==> P (frag_sub x y))
           ==> !x. x IN group_carrier (FST (complex_of c) n) ==> P x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM] THEN
  MATCH_MP_TAC FRAG_INDUCTION THEN ASM_REWRITE_TAC[IN_ELIM_THM]);;

(* the generators of the chains of the nerve of Z *)
let CIRCLE_NERVE_MEMBER = prove
 (`!n g. complex_member
           (chains (group_simplicial_set (abelian_group_of
             (nerve_group (&0)))))
           n g <=>
         ?l. g = Gmsm (Nerve l) /\ list_length l = n /\
             ALL (\a. ~(a = &0)) l`,
  REWRITE_TAC[CHAINS_MEMBER; NERVE_MEMBER] THEN MESON_TAC[]);;

(* additive maps and finite sums *)
let FRAG_EXTEND_ITLIST_ADD = prove
 (`!f:A->B frag (G:C->A frag) J.
     frag_extend f (ITLIST (\j c. frag_add (G j) c) J frag_0) =
     ITLIST (\j c. frag_add (frag_extend f (G j)) c) J frag_0`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[ITLIST; FRAG_EXTEND_0; FRAG_EXTEND_ADD]);;

(* a sum over list_init m g as a sum over the indices *)
let ITLIST_LIST_INIT_SHIFT = prove
 (`!m g (G:int->A frag).
     ITLIST (\i c. frag_add (G i) c) (list_init m g) frag_0 =
     ITLIST (\i c. frag_add (G (g i)) c) (list_init m (\i. i)) frag_0`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[LIST_INIT_AS_MAP] THEN
  REWRITE_TAC[MAP_ID; ETA_AX] THEN
  SPEC_TAC(`list_init m (\i:int. i)`,`l:int list`) THEN
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[MAP; ITLIST]);;

(* sums over the indices of list_init m, term by term *)
let ITLIST_LIST_INIT_EQ = prove
 (`!m (G:int->A frag) H.
     (!j. &0 <= j /\ j < m ==> G j = H j)
     ==> ITLIST (\i c. frag_add (G i) c) (list_init m (\i. i)) frag_0 =
         ITLIST (\i c. frag_add (H i) c) (list_init m (\i. i)) frag_0`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ITLIST_FRAG_SUM_EQ THEN
  REWRITE_TAC[LIST_INIT_PROPERTIES] THEN ASM_MESON_TAC[]);;

(* the faces D_(j+1) (j >= 1) and D_1 of a list a :: t *)
let NERVE_FACE_CONS = prove
 (`(!m a t p j.
      list_length t = p /\ &1 <= p /\ &1 <= j /\ j <= p
      ==> nerve_face m (j + &1) (p + &1) (CONS a t) =
          CONS a (nerve_face m j p t)) /\
   (!m a b w p.
      list_length w = p /\ &0 <= p
      ==> nerve_face m (&1) (p + &2) (CONS a (CONS b w)) =
          CONS (reduce_modulo m (a + b)) w) /\
   (!m a t n. nerve_face m (&0) n (CONS a t) = t) /\
   (!m b. nerve_face m (&1) (&1) [b] = [])`,
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
   [STRIP_TAC THEN
    MP_TAC(SPECL [`m:int`; `j:int`; `p:int`; `t:int list`]
      NERVE_FACE_EL) THEN
    MP_TAC(SPECL [`m:int`; `j + &1`; `p + &1`; `CONS (a:int) t`]
      NERVE_FACE_EL) THEN
    ASM_REWRITE_TAC[LIST_LENGTH_CONS] THEN
    (ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC]) THEN
    (ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC]) THEN
    ASM_REWRITE_TAC[LIST_EQ_INT; LIST_LENGTH_CONS] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `q:int` THEN STRIP_TAC THEN
    ASSUME_TAC(INST_TYPE [`:int`,`:A`] LIST_NTH_CONS_CASES) THEN
    ELEMENT_CASES_TAC[INT_ARITH `(q - &1) + &1 = q
      /\ (q + &1) - &1 = q`];
    STRIP_TAC THEN
    MP_TAC(SPECL [`m:int`; `&1`; `p + &2`; `CONS (a:int) (CONS b w)`]
      NERVE_FACE_EL) THEN
    ASM_REWRITE_TAC[LIST_LENGTH_CONS] THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
    ASM_REWRITE_TAC[LIST_EQ_INT; LIST_LENGTH_CONS] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `q:int` THEN STRIP_TAC THEN
    ASSUME_TAC(INST_TYPE [`:int`,`:A`] LIST_NTH_CONS_CASES) THEN
    ELEMENT_CASES_TAC[INT_ARITH `(q - &1) + &1 = q
      /\ (q + &1) - &1 = q`;
      INT_ARITH `&0 + &1 = &1`];
    REWRITE_TAC[nerve_face; TL];
    MP_TAC(SPECL [`m:int`; `&1`; `&1`; `[b:int]`] NERVE_FACE_EL) THEN
    REWRITE_TAC[LIST_LENGTH_CONS; list_length; LENGTH; INT_ADD_LID;
      INT_LE_REFL; INT_POS; INT_SUB_REFL; GSYM LENGTH_EQ_NIL;
      INT_OF_NUM_EQ] THEN
    MESON_TAC[]]);;

(* minus a finite sum, term by term *)
let ITLIST_FRAG_NEG = prove
 (`!(G:B->A frag) l.
     ITLIST (\i c. frag_add (frag_neg (G i)) c) l frag_0 =
     frag_neg (ITLIST (\i c. frag_add (G i) c) l frag_0)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[ITLIST] THEN
  CONV_TAC FRAG_MODULE);;

(* the alternating sums of faces of (eq:nerved) for m = 0, written with
   the faces of the tail: for l = a :: t of length p + 1 >= 2,
   sum_i (-1)^i [D_i l] = [t] - [D_1 l] - sum_(j >= 1) (-1)^j [a :: D_j t],
   and the same for the sums sum_(j >= 1) (-1)^j [pre ++ D_j t] *)
let FACE_SUM_CONS = prove
 (`(!a t p.
      list_length t = p /\ &1 <= p
      ==> ITLIST (\i c. frag_add (frag_cmul (sign_power i)
                   (abstract_frag (nerve_simplex
                     (nerve_face (&0) i (p + &1) (CONS a t))))) c)
            (list_init ((p + &1) + &1) (\i. i)) frag_0 =
          frag_sub
            (frag_sub (abstract_frag (nerve_simplex t))
               (abstract_frag (nerve_simplex
                  (nerve_face (&0) (&1) (p + &1) (CONS a t)))))
            (ITLIST (\j c. frag_add (frag_cmul (sign_power (j + &1))
                       (abstract_frag (nerve_simplex
                         (APPEND [a] (nerve_face (&0) (j + &1)
                           p t))))) c)
               (list_init p (\j. j)) frag_0)) /\
   (!pre b t p.
      list_length t = p /\ &1 <= p
      ==> ITLIST (\j c. frag_add (frag_cmul (sign_power (j + &1))
                   (abstract_frag (nerve_simplex
                     (APPEND pre (nerve_face (&0) (j + &1) (p + &1)
                                    (CONS b t)))))) c)
            (list_init (p + &1) (\j. j)) frag_0 =
          frag_sub
            (frag_neg (abstract_frag (nerve_simplex
               (APPEND pre (nerve_face (&0) (&1) (p + &1)
                 (CONS b t))))))
            (ITLIST (\j c. frag_add (frag_cmul (sign_power (j + &1))
                       (abstract_frag (nerve_simplex
                         (APPEND (APPEND pre [b])
                            (nerve_face (&0) (j + &1) p t))))) c)
               (list_init p (\j. j)) frag_0)) /\
   (!pre b.
      ITLIST (\j c. frag_add (frag_cmul (sign_power (j + &1))
                (abstract_frag (nerve_simplex
                  (APPEND pre (nerve_face (&0) (j + &1) (&1) [b]))))) c)
        (list_init (&1) (\j. j)) frag_0 =
      frag_neg (abstract_frag (nerve_simplex pre)))`,
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
   [STRIP_TAC THEN
    ASM_SIMP_TAC[LIST_INIT_CONS; INT_ARITH `&1 <= p ==> &0 <= p + &1`;
      INT_ARITH `&1 <= p ==> &0 <= p`; ITLIST] THEN
    ONCE_REWRITE_TAC[ITLIST_LIST_INIT_SHIFT] THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`p:int`;
      `\j. frag_cmul (sign_power ((j + &1) + &1))
             (abstract_frag (nerve_simplex
               (nerve_face (&0) ((j + &1) + &1) (p + &1) (CONS a t))))`;
      `\j. frag_neg (frag_cmul (sign_power (j + &1))
             (abstract_frag (nerve_simplex
               (APPEND [a] (nerve_face (&0) (j + &1) p t)))))`]
      ITLIST_LIST_INIT_EQ) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[NERVE_FACE_CONS; SIGN_POWER_SUC;
        INT_ARITH `&0 <= j ==> &1 <= j + &1`;
        INT_ARITH `j < p ==> j + &1 <= p`;
        INT_ARITH `&0 <= j ==> &0 <= j + &1`] THEN
      REWRITE_TAC[APPEND] THEN CONV_TAC FRAG_MODULE;
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[ITLIST_FRAG_NEG; INT_ADD_LID; SIGN_POWER_VALUES;
      NERVE_FACE_CONS] THEN
    CONV_TAC FRAG_MODULE;
    STRIP_TAC THEN
    ASM_SIMP_TAC[LIST_INIT_CONS; INT_ARITH `&1 <= p
      ==> &0 <= p`; ITLIST]
    THEN
    ONCE_REWRITE_TAC[ITLIST_LIST_INIT_SHIFT] THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`p:int`;
      `\j. frag_cmul (sign_power ((j + &1) + &1))
             (abstract_frag (nerve_simplex (APPEND pre
               (nerve_face (&0) ((j + &1) + &1) (p + &1)
                 (CONS b t)))))`;
      `\j. frag_neg (frag_cmul (sign_power (j + &1))
             (abstract_frag (nerve_simplex
               (APPEND (APPEND pre [b]) (nerve_face (&0)
                 (j + &1) p t)))))`]
      ITLIST_LIST_INIT_EQ) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[NERVE_FACE_CONS; SIGN_POWER_SUC;
        INT_ARITH `&0 <= j ==> &1 <= j + &1`;
        INT_ARITH `j < p ==> j + &1 <= p`;
        INT_ARITH `&0 <= j ==> &0 <= j + &1`] THEN
      REWRITE_TAC[GSYM APPEND_ASSOC; APPEND] THEN CONV_TAC FRAG_MODULE;
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[ITLIST_FRAG_NEG; INT_ADD_LID; SIGN_POWER_VALUES] THEN
    CONV_TAC FRAG_MODULE;
    REWRITE_TAC[LIST_INIT_OF_NUM; num_CONV `1`; list_init_num;
      APPEND] THEN
    REWRITE_TAC[GSYM(num_CONV `1`)] THEN
    REWRITE_TAC[ITLIST; INT_ADD_LID; NERVE_FACE_CONS; APPEND_NIL] THEN
    REWRITE_TAC[GSYM(num_CONV `1`); SIGN_POWER_VALUES] THEN
    CONV_TAC FRAG_MODULE]);;

(* D_1 of a list of length n >= 2 *)
let NERVE_FACE_ONE = prove
 (`!m a b w n. list_length w + &2 = n
               ==> nerve_face m (&1) n (CONS a (CONS b w)) =
                   CONS (reduce_modulo m (a + b)) w`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC(CONJUNCT1(CONJUNCT2 NERVE_FACE_CONS)) THEN
  REWRITE_TAC[LIST_LENGTH_POS]);;

(* the chain of combination_of_terms *)
let CHAIN_OF_COMBINATION_OF_TERMS = prove
 (`!n l. chain_of (combination_of_terms n l) = terms_chain l`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`\(n:int) (g:generator). T`; `n:int`;
    `l:(int#generator)list`]
    COMBINATION_OF_TERMS) THEN
  SIMP_TAC[]);;

(* the lists of length 0, 1 and 2 *)
let LIST_LENGTH_SMALL = prove
 (`!l:A list.
     (list_length l = &0 <=> l = []) /\
     (list_length l = &1 <=> ?a. l = [a]) /\
     (list_length l = &1 + &1 <=> ?a b. l = [a; b])`,
  GEN_TAC THEN REWRITE_TAC[list_length; INT_OF_NUM_ADD; INT_OF_NUM_EQ;
    ARITH_RULE `1 + 1 = 2`; LENGTH_EQ_NIL] THEN
  REWRITE_TAC[LENGTH_EQ_CONS; LENGTH_EQ_NIL; ARITH_RULE `1 = SUC 0`;
    ARITH_RULE `2 = SUC (SUC 0)`] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Theorem "The circle".                                                     *)
(* ------------------------------------------------------------------------- *)

(* the reduction of C(K(Z, 1)) to the chains of the circle is valid *)
let VALID_CIRCLE_REDUCTION = prove
 (`valid_reduction
     (circle_reduction
        (chains (group_simplicial_set (abelian_group_of
          (nerve_group (&0)))))
        (space_chains (sphere (&1))))`,
  REWRITE_TAC[circle_reduction; LET_DEF; LET_END_DEF; reduction] THEN
  ABBREV_TAC
   `K0 = group_simplicial_set (abelian_group_of (nerve_group
     (&0)))` THEN
  ABBREV_TAC `C = chains K0` THEN
  ABBREV_TAC `S = space_chains (sphere (&1))` THEN
  W(fun (_,w) ->
    let ts = find_terms (fun t ->
      match strip_comb t with
        (c,[_;_;_;_]) -> is_const c &&
                         fst(dest_const c) = "map_on_generators"
      | _ -> false) w in
    let pick s k = find (fun t -> match snd(strip_comb t) with
        [a;_;d;_] -> a = s && d = k | _ -> false) ts in
    ABBREV_TAC (mk_eq(`f:linear_map`, pick `C:chain_complex` `&0`)) THEN
    ABBREV_TAC (mk_eq(`g:linear_map`, pick `S:chain_complex` `&0`)) THEN
    ABBREV_TAC (mk_eq(`h:linear_map`,
      pick `C:chain_complex` `&1`))) THEN
  REWRITE_TAC[valid_reduction] THEN
  (* the sums sigma *)
  X_CHOOSE_THEN `sig:(int->generator frag)->int->generator frag`
    STRIP_ASSUME_TAC (INST_TYPE [`:generator`,
      `:A`] CIRCLE_SIGMA_EXISTS) THEN
  MP_TAC(ISPEC `sig:(int->generator frag)->int->generator frag`
    SIGMA_PROPERTIES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(INST_TYPE [`:int`,`:B`]
    (ISPEC `sig:(int->generator frag)->int->generator frag`
      SIGMA_LINEAR))
  THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  (* the complexes *)
  MP_TAC(SPEC `&0` VALID_NERVE_GROUP) THEN REWRITE_TAC[INT_LE_REFL] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  SUBGOAL_THEN `valid_simplicial_set K0` ASSUME_TAC THENL
   [EXPAND_TAC "K0" THEN MATCH_MP_TAC VALID_ABELIAN_GROUP_SET THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `valid_complex C` ASSUME_TAC THENL
   [EXPAND_TAC "C" THEN ASM_SIMP_TAC[VALID_CHAINS]; ALL_TAC] THEN
  MP_TAC SPHERE_ONE_CHAINS THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN
  SUBGOAL_THEN
   `!n g. complex_member C n g <=>
          ?l. g = Gmsm (Nerve l) /\ list_length l = n /\
              ALL (\a. ~(a = &0)) l`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["C"; "K0"] THEN
     REWRITE_TAC[CIRCLE_NERVE_MEMBER];
    ALL_TAC] THEN
  (* the maps on generators *)
  MAP_EVERY (fun v -> FIRST_ASSUM(fun th ->
    if is_eq(concl th) && rhs(concl th) = v then
      let s,t,k,fn = match snd(strip_comb(lhs(concl th))) with
          [s;t;k;fn] -> s,t,k,fn | _ -> failwith "" in
      STRIP_ASSUME_TAC(REWRITE_RULE[th; FORALL_AND_THM]
        (GEN `n:int` (ISPECL [s;t;k;fn;`n:int`]
          MAP_ON_GENERATORS_PARTS)))
    else failwith ""))
   [`f:linear_map`; `g:linear_map`; `h:linear_map`] THEN
  SUBGOAL_THEN `valid_map f /\ valid_map g
    /\ valid_map h` STRIP_ASSUME_TAC
  THENL
   [MAP_EVERY EXPAND_TAC ["f"; "g"; "h"] THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC VALID_MAP_ON_GENERATORS THEN ASM_REWRITE_TAC[] THEN
    REPEAT GEN_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `l:int list` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[INT_ADD_RID] THEN
      ASM_CASES_TAC `n:int = &0` THEN ASM_REWRITE_TAC[] THENL
       [ASM_SIMP_TAC[COMBINATION_GENERATOR];
        ALL_TAC] THEN
      ASM_CASES_TAC `n:int = &1` THEN
        ASM_REWRITE_TAC[COMBINATION_ZERO] THEN
      SUBGOAL_THEN `?a. l = [a:int]` (X_CHOOSE_THEN `a:int`
        SUBST_ALL_TAC)
      THENL
       [MP_TAC(ISPEC `l:int list` list_CASES) THEN STRIP_TAC THEN
        UNDISCH_TAC `list_length (l:int list) = n` THEN
        ASM_REWRITE_TAC[list_length; LENGTH; INT_OF_NUM_EQ] THENL
         [ARITH_TAC; ALL_TAC] THEN
        REWRITE_TAC[ARITH_RULE `SUC n = 1
          <=> n = 0`; LENGTH_EQ_NIL] THEN
        ASM_MESON_TAC[];
        ALL_TAC] THEN
      CONV_TAC(ONCE_DEPTH_CONV MATCH_CONV) THEN REWRITE_TAC[] THEN
      ASM_SIMP_TAC[COMBINATION_SCALE; COMBINATION_GENERATOR];
      STRIP_TAC THEN ASM_REWRITE_TAC[INT_ADD_RID] THEN
      CONV_TAC(DEPTH_CONV INT_RED_CONV) THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC(MESON[COMBINATION_GENERATOR]
       `!m n g. m n g
         ==> combination_in m n (generator_combination n g)`)
      THEN ASM_REWRITE_TAC[injectivity "generator";
        injectivity "simplex"; UNWIND_THM1; UNWIND_THM2; list_length;
        LENGTH; ALL; GSYM ONE; INT_OF_NUM_EQ; ARITH_EQ];
      DISCH_THEN(X_CHOOSE_THEN `l:int list` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPEC `l:int list` list_CASES) THEN
      DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
        (X_CHOOSE_THEN `k:int` (X_CHOOSE_THEN `w:int list`
          SUBST_ALL_TAC))) THEN
      CONV_TAC(ONCE_DEPTH_CONV MATCH_CONV) THEN
      REWRITE_TAC[COMBINATION_ZERO] THEN
      MATCH_MP_TAC(MESON[COMBINATION_OF_TERMS]
       `!m n l. (!a g. MEM (a,g) l ==> m n g)
                ==> combination_in m n (combination_of_terms n l)`) THEN
      RULE_ASSUM_TAC(REWRITE_RULE[ALL; LIST_LENGTH_CONS]) THEN
      ASM_REWRITE_TAC[injectivity "generator"; injectivity "simplex";
        UNWIND_THM1; ALL; LIST_LENGTH_CONS] THEN
      REPEAT GEN_TAC THEN COND_CASES_TAC THEN
      REWRITE_TAC[LIST_INIT_PROPERTIES; PAIR_EQ] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[injectivity "generator"; injectivity "simplex";
        UNWIND_THM1; ALL; LIST_LENGTH_CONS] THEN
      REPEAT CONJ_TAC THEN TRY ASM_ARITH_TAC THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  (* the maps on the generators *)
  SUBGOAL_THEN
   `(!x. map_frag f (&0) (frag_of x) = frag_of (Gmsm (Cell "*"))) /\
    (!a. map_frag f (&1) (abstract_frag (nerve_simplex [a])) =
         frag_cmul a (frag_of (Gmsm (Cell "s1")))) /\
    (!n x. ~(n = &0) /\ ~(n = &1) ==> map_frag f n x = frag_0) /\
    map_frag g (&0) (frag_of (Gmsm (Cell "*"))) =
    abstract_frag (nerve_simplex []) /\
    map_frag g (&1) (frag_of (Gmsm (Cell "s1"))) =
    abstract_frag (nerve_simplex [&1]) /\
    (!n x. ~(n = &0) /\ ~(n = &1) ==> map_frag g n x = frag_0) /\
    (!n. map_frag h n (abstract_frag (nerve_simplex [])) = frag_0)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FRAG_EXTEND_OF; NERVE_SIMPLEX_FRAG; ALL] THEN
    CONV_TAC(DEPTH_CONV INT_RED_CONV) THEN REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
    TRY(DISCH_THEN(fun th -> REWRITE_TAC[th] THEN
      MATCH_MP_TAC FRAG_EXTEND_EQ_0 THEN
      REWRITE_TAC[COMBINATION_ZERO] THEN NO_TAC)) THEN
    TRY COND_CASES_TAC THEN REWRITE_TAC[FRAG_EXTEND_OF] THEN
    CONV_TAC(DEPTH_CONV INT_RED_CONV) THEN REWRITE_TAC[] THEN
    CONV_TAC(ONCE_DEPTH_CONV MATCH_CONV) THEN
    REWRITE_TAC[CHAIN_OF_GENERATOR_COMBINATION;
      CHAIN_OF_SCALE_COMBINATION;
      COMBINATION_ZERO; FRAG_EXTEND_0] THEN
    TRY(FIRST_X_ASSUM SUBST1_TAC) THEN CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n k v. map_frag h n (abstract_frag (nerve_simplex (CONS k v))) =
            frag_neg (sig (\i. abstract_frag (nerve_simplex
                                 (CONS (&1) (CONS i v)))) k)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[NERVE_SIMPLEX_FRAG; ALL] THEN
    REWRITE_TAC[INT_ARITH `~(&1 = &0)`] THEN
    ASM_CASES_TAC `ALL (\a. ~(a = &0)) v` THEN ASM_REWRITE_TAC[] THENL
     [ALL_TAC;
      ASM_REWRITE_TAC[ETA_AX; FRAG_EXTEND_0] THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC FRAG_MODULE] THEN
    ASM_CASES_TAC `k = &0` THEN
    ASM_REWRITE_TAC[FRAG_EXTEND_0; INT_LE_REFL] THENL
     [CONV_TAC FRAG_MODULE; ALL_TAC] THEN
    REWRITE_TAC[FRAG_EXTEND_OF] THEN
    CONV_TAC(ONCE_DEPTH_CONV MATCH_CONV) THEN
    REWRITE_TAC[CHAIN_OF_COMBINATION_OF_TERMS; INT_GT] THEN
    COND_CASES_TAC THEN REWRITE_TAC[TERMS_CHAIN_LIST_INIT] THENL
     [MP_TAC(ISPECL [`k - &1`; `\i. if ~(i = &0)
        then frag_of (Gmsm (Nerve (CONS (&1) (CONS i v)))) else frag_0`]
        LIST_INIT_CONS) THEN
      ASM_SIMP_TAC[INT_SUB_ADD; INT_ARITH `&0 < k ==> &0 <= k - &1`;
        INT_LT_IMP_LE; ITLIST] THEN
      DISCH_THEN(K ALL_TAC) THEN REWRITE_TAC[FRAG_MODULE
        `frag_add frag_0 x = (x:generator frag)`] THEN
      MATCH_MP_TAC ITLIST_LIST_INIT_NEG THEN
      SIMP_TAC[INT_ARITH `&0 <= j ==> ~(j + &1 = &0)`] THEN
      REPEAT STRIP_TAC THEN CONV_TAC FRAG_MODULE;
      ASM_SIMP_TAC[INT_ARITH `~(&0 < k) ==> k <= &0`] THEN
      REWRITE_TAC[FRAG_MODULE `frag_neg (frag_neg
        x) = (x:generator frag)`]
      THEN AP_THM_TAC THEN AP_TERM_TAC THEN
        MATCH_MP_TAC LIST_INIT_EQ THEN
      REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
      COND_CASES_TAC THENL [CONV_TAC FRAG_MODULE; ASM_ARITH_TAC]];
    ALL_TAC] THEN
  (* the differential of the nerve *)
  SUBGOAL_THEN
   `(!P. sig P (&1) = P (&0)) /\
    (!w. abstract_frag (nerve_simplex (CONS (&0) w)) = frag_0) /\
    (!x. reduce_modulo (&0) x = x) /\
    (!n P k. map_frag h n (sig P k) = sig (\i. map_frag h n (P i)) k) /\
    (!n P k. SND (complex_of C) n (sig P k) =
             sig (\i. SND (complex_of C) n (P i)) k) /\
    (!n (G:int->generator frag) J.
       map_frag h n (ITLIST (\j c. frag_add (G j) c) J frag_0) =
       ITLIST (\j c. frag_add (map_frag h n (G j)) c) J frag_0) /\
    (!n x y. SND (complex_of C) n (frag_sub x y) =
             frag_sub (SND (complex_of C) n x) (SND (complex_of
               C) n y)) /\
    (!n. SND (complex_of C) n frag_0 = frag_0) /\
    (!n x. SND (complex_of C) n (frag_neg x) =
           frag_neg (SND (complex_of C) n x)) /\
    list_length ([]:int list) = &0`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SND_COMPLEX_OF; FRAG_EXTEND_ITLIST_ADD;
     FRAG_EXTEND_SUB;
      FRAG_EXTEND_0; FRAG_EXTEND_NEG; reduce_modulo; list_length;
      LENGTH] THEN
    REWRITE_TAC[NERVE_SIMPLEX_FRAG; ALL] THEN
    GEN_TAC THEN
    MP_TAC(SPECL [`P:int->generator frag`; `&0`] (ASSUME
     `!P k. sig P (k + &1) = frag_add (sig P k) ((P:int->generator
       frag) k)`))
    THEN REWRITE_TAC[INT_ADD_LID] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n l. &1 <= n /\ list_length l = n
          ==> SND (complex_of C) n (abstract_frag (nerve_simplex l)) =
              ITLIST (\i c. frag_add
                (frag_cmul (sign_power i)
                   (abstract_frag (nerve_simplex (nerve_face
                     (&0) i n l))))
                c) (list_init (n + &1) (\i. i)) frag_0`
  ASSUME_TAC THENL
   [MP_TAC NERVE_DIFFERENTIAL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `SND (complex_of C) (&0) (abstract_frag (nerve_simplex [])) = frag_0
     /\
    !k. SND (complex_of C) (&1) (abstract_frag (nerve_simplex [k])) =
        frag_0`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[NERVE_SIMPLEX_FRAG; ALL; SND_COMPLEX_OF;
       FRAG_EXTEND_OF]
      THEN EXPAND_TAC "C" THEN
      W(fun (_,w) -> MP_TAC(ISPECL [`K0:simplicial_set`; `&0`;
        `Nerve []`] CHAINS_DIFFERENTIAL)) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [MAP_EVERY EXPAND_TAC ["K0"] THEN
        REWRITE_TAC[NERVE_MEMBER; injectivity "simplex";
          UNWIND_THM1] THEN
        REWRITE_TAC[list_length; LENGTH; ALL];
        SIMP_TAC[face_sum; INT_ARITH `&0 < &1`]];
      GEN_TAC THEN ASM_SIMP_TAC[LIST_LENGTH_CONS; list_length; LENGTH;
        INT_LE_REFL; INT_ADD_LID] THEN
      REWRITE_TAC[LIST_INIT_ONE_ID; ITLIST; NERVE_FACE_CONS;
        SIGN_POWER_VALUES] THEN
      CONV_TAC FRAG_MODULE];
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    let t = snd(strip_forall(concl th)) in
    is_eq t && is_comb(lhs t) &&
    (match strip_comb(lhs t) with
       (c,[_;_]) -> c = `map_frag` | _ -> false)))) THEN
  (* the clauses of valid_reduction *)
  ASM_REWRITE_TAC[VALID_CHAIN_MAP_ALT; INT_ADD_RID] THEN
  REPEAT CONJ_TAC THENL
   [(* f is a chain map *)
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `map_frag f n x IN group_carrier (FST
      (complex_of S) n)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`f:linear_map`; `n:int`; `x:generator frag`]
        MAP_FRAG_IN_CARRIER) THEN ASM_REWRITE_TAC[INT_ADD_RID];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN CONV_TAC SYM_CONV THEN
    UNDISCH_TAC `x IN group_carrier (FST (complex_of C) n)` THEN
    SPEC_TAC(`x:generator frag`,`x:generator frag`) THEN
    MATCH_MP_TAC COMPLEX_CARRIER_INDUCT THEN REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[MAP_FRAG_CLAUSES] THEN CONV_TAC FRAG_MODULE;
      ALL_TAC;
      REPEAT GEN_TAC THEN ASM_REWRITE_TAC[MAP_FRAG_CLAUSES] THEN
      SIMP_TAC[] THEN CONV_TAC FRAG_MODULE] THEN
    ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y:generator` THEN
    DISCH_THEN(X_CHOOSE_THEN `l:int list` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `frag_of y = abstract_frag (nerve_simplex l)`
    SUBST1_TAC THENL [ASM_REWRITE_TAC[NERVE_SIMPLEX_FRAG]; ALL_TAC] THEN
    ASM_CASES_TAC `n = &1` THENL
     [UNDISCH_TAC `list_length (l:int list) = n` THEN
      ASM_REWRITE_TAC[LIST_LENGTH_SMALL] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[MAP_FRAG_CLAUSES];
      ALL_TAC] THEN
    ASM_CASES_TAC `n = &1 + &1` THENL
     [UNDISCH_TAC `list_length (l:int list) = n` THEN
      ASM_REWRITE_TAC[LIST_LENGTH_SMALL] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[LIST_LENGTH_CONS; list_length; LENGTH;
        INT_ARITH `&1 <= &1 + &1`; INT_ADD_LID] THEN
      REWRITE_TAC[GSYM list_length] THEN
      SIMP_TAC[FACE_SUM_CONS; LIST_LENGTH_CONS; list_length; LENGTH;
        INT_LE_REFL; INT_ADD_LID] THEN
      SIMP_TAC[NERVE_FACE_ONE; list_length; LENGTH;
        INT_ARITH `&0 + &2 = &1 + &1`] THEN
      ASM_REWRITE_TAC[INT_ARITH `(&1 + &1) - &1 = &1`; MAP_FRAG_CLAUSES]
      THEN CONV_TAC FRAG_MODULE;
      ALL_TAC] THEN
    MATCH_MP_TAC(ASSUME `!n x. ~(n = &0) /\ ~(n = &1)
                              ==> map_frag f n x = frag_0`) THEN
    ASM_ARITH_TAC;
    (* g is a chain map *)
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[MAP_FRAG_CLAUSES] THEN
    UNDISCH_TAC `x IN group_carrier (FST (complex_of S) n)` THEN
    SPEC_TAC(`x:generator frag`,`x:generator frag`) THEN
    MATCH_MP_TAC COMPLEX_CARRIER_INDUCT THEN REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[MAP_FRAG_CLAUSES] THEN CONV_TAC FRAG_MODULE;
      ALL_TAC;
      REPEAT GEN_TAC THEN ASM_REWRITE_TAC[MAP_FRAG_CLAUSES] THEN
      SIMP_TAC[] THEN CONV_TAC FRAG_MODULE] THEN
    ASM_REWRITE_TAC[] THEN
    GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    (* f g = 1 *)
    REPEAT STRIP_TAC THEN
    UNDISCH_TAC `x IN group_carrier (FST (complex_of S) n)` THEN
    SPEC_TAC(`x:generator frag`,`x:generator frag`) THEN
    MATCH_MP_TAC COMPLEX_CARRIER_INDUCT THEN REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[MAP_FRAG_CLAUSES] THEN CONV_TAC FRAG_MODULE;
      ALL_TAC;
      REPEAT GEN_TAC THEN ASM_REWRITE_TAC[MAP_FRAG_CLAUSES] THEN
      SIMP_TAC[] THEN CONV_TAC FRAG_MODULE] THEN
    ASM_REWRITE_TAC[] THEN
    GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
     [REWRITE_TAC[NERVE_SIMPLEX_FRAG; ALL] THEN ASM_REWRITE_TAC[];
      CONV_TAC FRAG_MODULE];
    (* d h + h d = 1 - g f *)
    REPEAT STRIP_TAC THEN
    UNDISCH_TAC `x IN group_carrier (FST (complex_of C) n)` THEN
    SPEC_TAC(`x:generator frag`,`x:generator frag`) THEN
    MATCH_MP_TAC COMPLEX_CARRIER_INDUCT THEN REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[MAP_FRAG_CLAUSES] THEN CONV_TAC FRAG_MODULE;
      ALL_TAC;
      REPEAT GEN_TAC THEN ASM_REWRITE_TAC[MAP_FRAG_CLAUSES] THEN
      SIMP_TAC[] THEN CONV_TAC FRAG_MODULE] THEN
    ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y:generator` THEN
    DISCH_THEN(X_CHOOSE_THEN `l:int list` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `frag_of y = abstract_frag (nerve_simplex l)`
    SUBST1_TAC THENL [ASM_REWRITE_TAC[NERVE_SIMPLEX_FRAG]; ALL_TAC] THEN
    ASM_CASES_TAC `n = &0` THENL
     [UNDISCH_TAC `list_length (l:int list) = n` THEN
      ASM_REWRITE_TAC[LIST_LENGTH_SMALL] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_REWRITE_TAC[MAP_FRAG_CLAUSES] THEN
      REWRITE_TAC[NERVE_SIMPLEX_FRAG; ALL] THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[NERVE_SIMPLEX_FRAG; ALL] THEN CONV_TAC FRAG_MODULE;
      ALL_TAC] THEN
    ASM_CASES_TAC `n = &1` THENL
     [UNDISCH_TAC `list_length (l:int list) = n` THEN
      ASM_REWRITE_TAC[LIST_LENGTH_SMALL] THEN
      DISCH_THEN(X_CHOOSE_THEN `k:int` SUBST1_TAC) THEN
      REWRITE_TAC[ASSUME `!k. SND (complex_of C) (&1)
        (abstract_frag (nerve_simplex [k])) = frag_0`; MAP_FRAG_CLAUSES;
        ASSUME `!n k v. map_frag h n (abstract_frag (nerve_simplex
          (CONS k v))) =
            frag_neg ((sig:(int->generator frag)->int->generator frag)
              (\i. abstract_frag (nerve_simplex
                                 (CONS (&1) (CONS i v)))) k)`;
                                   ASSUME `!n P k. SND (complex_of C) n
                                   ((sig:(int->generator
                                   frag)->int->generator frag) P k) =
             sig (\i. SND (complex_of C) n ((P:int->generator frag) i))
               k`; ASSUME `!n x. SND (complex_of C) n (frag_neg x) =
           frag_neg (SND (complex_of C) n x)`] THEN
      SIMP_TAC[ASSUME `!n l. &1 <= n /\ list_length l = n
          ==> SND (complex_of C) n (abstract_frag (nerve_simplex l)) =
              ITLIST (\i c. frag_add
                (frag_cmul (sign_power i)
                   (abstract_frag (nerve_simplex (nerve_face
                     (&0) i n l))))
                c) (list_init (n + &1) (\i. i)) frag_0`;
                  LIST_LENGTH_CONS; INT_ADD_LID; ASSUME `list_length
                  ([]:int list) = &0`;
        INT_ARITH `&1 <= &1 + &1`] THEN
      SIMP_TAC[FACE_SUM_CONS; LIST_LENGTH_CONS; INT_ADD_LID;
        INT_LE_REFL;
        ASSUME `list_length ([]:int list) = &0`] THEN
      SIMP_TAC[NERVE_FACE_ONE; ASSUME `list_length ([]:int list) = &0`;
        INT_ARITH `&0 + &2 = &1 + &1`] THEN
      REWRITE_TAC[APPEND; ASSUME `!x. reduce_modulo (&0) x = x`;
        INT_ARITH `!i. &1 + i = i + &1`] THEN
      REWRITE_TAC[ASSUME `!P Q k. (sig:(int->generator
        frag)->int->generator frag) (\i. frag_sub (P i) (Q i)) k =
                  frag_sub (sig P k) (sig (Q:int->generator frag) k)`;
                    ASSUME `!P k. (sig:(int->generator
                    frag)->int->generator frag) (\i. frag_neg (P i)) k =
                frag_neg (sig (P:int->generator frag) k)`;
                  ASSUME `!c k. (sig:(int->generator
                  frag)->int->generator frag) (\i:int. c) k = frag_cmul
                  k (c:generator frag)`] THEN
      MP_TAC(BETA_RULE(SPECL
       [`\i. abstract_frag (nerve_simplex [i])`; `k:int`] (ASSUME `!Q k.
         (sig:(int->generator frag)->int->generator frag) (\i. frag_sub
         (Q i) (Q (i + &1))) k =
                      frag_sub ((Q:int->generator frag) (&0)) (Q
                        k)`))) THEN
      DISCH_THEN(MP_TAC o REWRITE_RULE[ASSUME `!P Q k.
        (sig:(int->generator frag)->int->generator frag)
        (\i. frag_sub (P i) (Q i)) k = frag_sub (sig P k) (sig
          Q k)`]) THEN
      DISCH_THEN(SUBST1_TAC o MATCH_MP (prove
       (`!a b c:generator frag. frag_sub a b = c ==> b = frag_sub a c`,
        REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
        CONV_TAC FRAG_MODULE))) THEN
      ASM_REWRITE_TAC[MAP_FRAG_CLAUSES] THEN
      CONV_TAC FRAG_MODULE;
      ALL_TAC] THEN
    (* degree n >= 2: l = k::b::w' *)
    MP_TAC(ISPEC `l:int list` list_CASES) THEN
    DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
      (X_CHOOSE_THEN `k:int` (X_CHOOSE_THEN `w:int list`
        SUBST_ALL_TAC))) THENL
     [ASM_MESON_TAC[LIST_LENGTH_SMALL]; ALL_TAC] THEN
    MP_TAC(ISPEC `w:int list` list_CASES) THEN
    DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
      (X_CHOOSE_THEN `b:int` (X_CHOOSE_THEN `w':int list`
        SUBST_ALL_TAC))) THENL
     [ASM_MESON_TAC[LIST_LENGTH_SMALL]; ALL_TAC] THEN
    MP_TAC(ISPEC `w':int list` LIST_LENGTH_POS) THEN
    ABBREV_TAC `q = list_length (w':int list)` THEN DISCH_TAC THEN
    UNDISCH_TAC `list_length (CONS (k:int) (CONS b w')) = n` THEN
    ASM_REWRITE_TAC[LIST_LENGTH_CONS] THEN
    DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
    REWRITE_TAC[INT_ARITH `((q + &1) + &1) - &1 = q + &1`] THEN
    SUBGOAL_THEN `!x. map_frag f ((q + &1) + &1) x = frag_0`
    (fun th -> REWRITE_TAC[th; MAP_FRAG_CLAUSES]) THENL
     [GEN_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    SIMP_TAC[ASSUME `!n l. &1 <= n /\ list_length l = n
          ==> SND (complex_of C) n (abstract_frag (nerve_simplex l)) =
              ITLIST (\i c. frag_add
                (frag_cmul (sign_power i)
                   (abstract_frag (nerve_simplex (nerve_face
                     (&0) i n l))))
                c) (list_init (n + &1) (\i. i)) frag_0`;
                  LIST_LENGTH_CONS; ASSUME `list_length (w':int
                  list) = q`;
      INT_ARITH `&0 <= q ==> &1 <= ((q + &1) + &1) + &1`;
      INT_ARITH `&0 <= q ==> &1 <= (q + &1) + &1`;
      ASSUME `&0 <= q`] THEN
    SIMP_TAC[FACE_SUM_CONS; LIST_LENGTH_CONS;
      ASSUME `list_length (w':int list) = q`;
      INT_ARITH `&0 <= q ==> &1 <= (q + &1) + &1`;
      INT_ARITH `&0 <= q ==> &1 <= q + &1`; ASSUME `&0 <= q`] THEN
    SIMP_TAC[NERVE_FACE_ONE; LIST_LENGTH_CONS;
      ASSUME `list_length (w':int list) = q`;
      INT_ARITH `(q + &1) + &2 = ((q + &1) + &1) + &1`;
      INT_ARITH `q + &2 = (q + &1) + &1`] THEN
    REWRITE_TAC[APPEND; ASSUME `!x. reduce_modulo (&0) x = x`;
      MAP_FRAG_CLAUSES; ASSUME `!n (G:int->generator frag) J.
       map_frag h n (ITLIST (\j c. frag_add (G j) c) J frag_0) =
       ITLIST (\j c. frag_add (map_frag h n (G j)) c) J frag_0`;
         ASSUME `!n k v. map_frag h n (abstract_frag (nerve_simplex
         (CONS k v))) =
            frag_neg ((sig:(int->generator frag)->int->generator frag)
              (\i. abstract_frag (nerve_simplex
                                 (CONS (&1) (CONS i v)))) k)`] THEN
    REWRITE_TAC[ASSUME `!P Q k. (sig:(int->generator
      frag)->int->generator frag) (\i. frag_sub (P i) (Q i)) k =
                  frag_sub (sig P k) (sig Q k)`;
                    ASSUME `!P k. (sig:(int->generator
                    frag)->int->generator frag) (\i. frag_neg (P i))
                    k = frag_neg (sig P k)`; ASSUME `!P c k.
                    (sig:(int->generator frag)->int->generator frag)
                    (\i. frag_cmul c (P i)) k =
                  frag_cmul c (sig P k)`; ASSUME `!Fs J k.
                    (sig:(int->generator frag)->int->generator frag)
                    (\i. ITLIST (\j c. frag_add (Fs i (j:int)) c) J
                    frag_0) k =
                ITLIST (\j c. frag_add (sig (\i. Fs i j) k) c) J
                  frag_0`] THEN
    REWRITE_TAC[INT_ARITH `!i. &1 + i = i + &1`] THEN
    MP_TAC(REWRITE_RULE[ASSUME `!P Q k. (sig:(int->generator
      frag)->int->generator frag) (\i. frag_sub (P i) (Q i)) k =
                  frag_sub (sig P k) (sig Q k)`] (BETA_RULE(SPECL
     [`\i. abstract_frag (nerve_simplex (CONS i (CONS b w')))`; `k:int`]
     (ASSUME `!Q k. (sig:(int->generator frag)->int->generator frag)
       (\i. frag_sub (Q i) (Q (i + &1))) k =
                      frag_sub (Q (&0)) (Q k)`)))) THEN
    DISCH_THEN(SUBST1_TAC o MATCH_MP (prove
     (`!a b c:generator frag. frag_sub a b = c ==> b = frag_sub a c`,
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      CONV_TAC FRAG_MODULE))) THEN
    SUBGOAL_THEN
     `(sig:(int->generator frag)->int->generator frag) (\i.
       abstract_frag (nerve_simplex (CONS (&1) (CONS i w'))))
          (k + b) =
      frag_add (sig (\i. abstract_frag (nerve_simplex
                           (CONS (&1) (CONS i w')))) b)
               (sig (\i. abstract_frag (nerve_simplex
                           (CONS (&1) (CONS (i + b) w')))) k)`
    SUBST1_TAC THENL
     [ONCE_REWRITE_TAC[INT_ADD_SYM] THEN
      MATCH_ACCEPT_TAC(BETA_RULE(SPECL
       [`\i. abstract_frag (nerve_simplex (CONS (&1) (CONS i w')))`;
        `b:int`; `k:int`] (ASSUME `!P a k. (sig:(int->generator
          frag)->int->generator frag) P (a + k) =
                 frag_add (sig P a) (sig (\i. P (a + i)) k)`)));
      ALL_TAC] THEN
    REWRITE_TAC[FRAG_MODULE `!c x. frag_cmul c (frag_neg x) =
                                   frag_neg (frag_cmul c
                                     x):generator frag`;
      ITLIST_FRAG_NEG; ASSUME `!w. abstract_frag (nerve_simplex (CONS
        (&0) w)) = frag_0`] THEN
    CONV_TAC FRAG_MODULE;
    (* f h = 0 *)
    REPEAT STRIP_TAC THEN
    UNDISCH_TAC `x IN group_carrier (FST (complex_of C) n)` THEN
    SPEC_TAC(`x:generator frag`,`x:generator frag`) THEN
    MATCH_MP_TAC COMPLEX_CARRIER_INDUCT THEN REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[MAP_FRAG_CLAUSES] THEN CONV_TAC FRAG_MODULE;
      ALL_TAC;
      REPEAT GEN_TAC THEN ASM_REWRITE_TAC[MAP_FRAG_CLAUSES] THEN
      SIMP_TAC[] THEN CONV_TAC FRAG_MODULE] THEN
    ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y:generator` THEN
    DISCH_THEN(X_CHOOSE_THEN `l:int list` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `frag_of y = abstract_frag (nerve_simplex l)`
    SUBST1_TAC THENL [ASM_REWRITE_TAC[NERVE_SIMPLEX_FRAG]; ALL_TAC] THEN
    MP_TAC(ISPEC `l:int list` list_CASES) THEN
    DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
      (X_CHOOSE_THEN `k:int` (X_CHOOSE_THEN `v:int list`
        SUBST_ALL_TAC))) THENL
     [ASM_REWRITE_TAC[MAP_FRAG_CLAUSES]; ALL_TAC] THEN
    MATCH_MP_TAC(ASSUME `!n x. ~(n = &0) /\ ~(n = &1)
                              ==> map_frag f n x = frag_0`) THEN
    MP_TAC(ISPEC `v:int list` LIST_LENGTH_POS) THEN
    UNDISCH_TAC `list_length (CONS (k:int) v) = n` THEN
    REWRITE_TAC[LIST_LENGTH_CONS] THEN ARITH_TAC;
    (* h g = 0 *)
    REPEAT STRIP_TAC THEN
    UNDISCH_TAC `x IN group_carrier (FST (complex_of S) n)` THEN
    SPEC_TAC(`x:generator frag`,`x:generator frag`) THEN
    MATCH_MP_TAC COMPLEX_CARRIER_INDUCT THEN REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[MAP_FRAG_CLAUSES] THEN CONV_TAC FRAG_MODULE;
      ALL_TAC;
      REPEAT GEN_TAC THEN ASM_REWRITE_TAC[MAP_FRAG_CLAUSES] THEN
      SIMP_TAC[] THEN CONV_TAC FRAG_MODULE] THEN
    ASM_REWRITE_TAC[] THEN
    GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[NERVE_SIMPLEX_FRAG; ALL; INT_ARITH `~(&1 = &0)`] THEN
    REWRITE_TAC[FRAG_MODULE `frag_neg frag_0 = frag_0:generator frag`];
    (* h h = 0 *)
    REPEAT STRIP_TAC THEN
    UNDISCH_TAC `x IN group_carrier (FST (complex_of C) n)` THEN
    SPEC_TAC(`x:generator frag`,`x:generator frag`) THEN
    MATCH_MP_TAC COMPLEX_CARRIER_INDUCT THEN REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[MAP_FRAG_CLAUSES] THEN CONV_TAC FRAG_MODULE;
      ALL_TAC;
      REPEAT GEN_TAC THEN ASM_REWRITE_TAC[MAP_FRAG_CLAUSES] THEN
      SIMP_TAC[] THEN CONV_TAC FRAG_MODULE] THEN
    ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y:generator` THEN
    DISCH_THEN(X_CHOOSE_THEN `l:int list` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `frag_of y = abstract_frag (nerve_simplex l)`
    SUBST1_TAC THENL [ASM_REWRITE_TAC[NERVE_SIMPLEX_FRAG]; ALL_TAC] THEN
    MP_TAC(ISPEC `l:int list` list_CASES) THEN
    DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
      (X_CHOOSE_THEN `k:int` (X_CHOOSE_THEN `v:int list`
        SUBST_ALL_TAC))) THEN
    ASM_REWRITE_TAC[MAP_FRAG_CLAUSES] THEN
    REWRITE_TAC[NERVE_SIMPLEX_FRAG; ALL; INT_ARITH `~(&1 = &0)`] THEN
    REWRITE_TAC[FRAG_MODULE `frag_neg frag_0 = frag_0:generator
      frag`] THEN
    ASM_REWRITE_TAC[FRAG_MODULE `frag_neg
      frag_0 = frag_0:generator frag`]
    ]);;

(* ------------------------------------------------------------------------- *)
(* Theorem "The space of the nerve".                                         *)
(* ------------------------------------------------------------------------- *)

(* the top complex of the equivalence of a space *)
let space_top = new_definition
  `space_top s = equivalence_top (efhm_equivalence (space_efhm s))`;;

(* the members of nerve_lists m n for n >= 0: the lists of n elements
   of [1, m - 1], by induction on n *)
let NERVE_LISTS_MEMBERS = prove
 (`!m n l. &0 <= n
           ==> (MEM l (nerve_lists m n) <=>
                list_length l = n /\ ALL (\a. &0 < a /\ a < m) l)`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `!N l. MEM l (nerve_lists m (&N)) <=>
          list_length l = &N /\ ALL (\a. &0 < a /\ a < m) l`
  (fun th -> MESON_TAC[th; INT_OF_NUM_OF_INT]) THEN
  INDUCT_TAC THEN ONCE_REWRITE_TAC[nerve_lists] THEN
  REWRITE_TAC[INT_LE_REFL; INT_OF_NUM_LE; LE_REFL;
    ARITH_RULE `~(SUC N <= 0)`]
  THENL
   [REWRITE_TAC[MEM] THEN GEN_TAC THEN
    MP_TAC(ISPEC `l:int list` list_CASES) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[list_length; LENGTH; ALL;
      NOT_CONS_NIL;
      INT_OF_NUM_EQ; NOT_SUC];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_SUC; INT_ARITH `(x + &1) - &1 = x`] THEN
  ASM_REWRITE_TAC[MEM_LIST_CONCAT_MAP; LIST_INIT_PROPERTIES] THEN
  GEN_TAC THEN MP_TAC(ISPEC `l:int list` list_CASES) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[NOT_CONS_NIL; CONS_11] THENL
   [REWRITE_TAC[list_length; LENGTH] THEN INT_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[LIST_LENGTH_CONS; INT_EQ_ADD_RCANCEL; ALL] THEN
  EQ_TAC THENL
   [STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    STRIP_TAC THEN EXISTS_TAC `t:int list` THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `h - &1` THEN ASM_ARITH_TAC]);;

(* nerve_space m is the nerve with a space s whose simplicial set is the
   nerve, which is reduced, and whose top complex has no differential in
   degree 1 *)
let NERVE_SPACE = prove
 (`!m. &0 <= m
       ==> FST (nerve_space m) = nerve_group m /\
           is_space (SND (nerve_space m)) /\
           space_simplicial_set (SND (nerve_space m)) =
           group_simplicial_set (abelian_group_of (nerve_group m)) /\
           reduced_simplicial_set
             (group_simplicial_set (abelian_group_of (nerve_group m)))
               /\
           degree_one_cycles (space_top (SND (nerve_space m)))`,
  GEN_TAC THEN DISCH_TAC THEN
  ABBREV_TAC
   `K = group_simplicial_set (abelian_group_of (nerve_group m))` THEN
  SUBGOAL_THEN
   `nerve_space m =
    (nerve_group m,
     if m = &0 then
       Space K (Efhm (equivalence_of_reduction
                        (circle_reduction (chains K)
                           (space_chains (sphere (&1)))))
                     (efhm_effective (space_efhm (sphere (&1)))))
     else
       effective_space K (\n.
         if n < &0 then []
         else sort_simplices (MAP (\l. Nerve l) (nerve_lists m n))))`
  SUBST1_TAC THENL
   [EXPAND_TAC "K" THEN REWRITE_TAC[nerve_space; LET_DEF; LET_END_DEF]
    THEN
    MP_TAC(ISPEC `nerve_group m` (cases
      "abelian_simplicial_group")) THEN
    DISCH_THEN(X_CHOOSE_THEN `g:simplicial_group` SUBST1_TAC) THEN
    CONV_TAC(ONCE_DEPTH_CONV MATCH_CONV) THEN
    REWRITE_TAC[abelian_group_of] THEN COND_CASES_TAC THEN
      REWRITE_TAC[];
    ALL_TAC] THEN
  (* K is valid and reduced (Theorem nerve, Lemma reduced) *)
  MP_TAC(SPEC `m:int` VALID_NERVE_GROUP) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `valid_simplicial_set K` ASSUME_TAC THENL
   [EXPAND_TAC "K" THEN MATCH_MP_TAC VALID_ABELIAN_GROUP_SET THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC `K:simplicial_set` REDUCED_SIMPLICIAL_SET) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[space_top] THEN
  COND_CASES_TAC THEN
  ASM_REWRITE_TAC[space_simplicial_set; space_efhm; efhm_equivalence;
    effective_space; effective_homology_of_effective] THENL
   [(* m = 0: the equivalence of the reduction of Theorem circle *)
    MP_TAC VALID_CIRCLE_REDUCTION THEN
    UNDISCH_TAC
     `group_simplicial_set (abelian_group_of (nerve_group m)) = K` THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN(ASSUME_TAC o MATCH_MP
      VALID_EQUIVALENCE_OF_REDUCTION) THEN
    SUBGOAL_THEN
     `reduction_top (circle_reduction (chains K)
                       (space_chains (sphere (&1)))) = chains K /\
      reduction_bottom (circle_reduction (chains K)
                       (space_chains (sphere (&1)))) =
      space_chains (sphere (&1))`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[circle_reduction; LET_DEF; LET_END_DEF; reduction;
        reduction_top; reduction_bottom];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[equivalence_top; equivalence_of_reduction;
      trivial_reduction; reduction_top; is_space; valid_efhm;
      efhm_complex; efhm_effective; equivalence_left; equivalence_right;
      reduction_bottom] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[equivalence_of_reduction;
      trivial_reduction; reduction_top]) THEN
    ASM_REWRITE_TAC[] THEN
    (* the circle is an effective space (Theorem space) *)
    SUBGOAL_THEN `?X1 b1. sphere (&1) = effective_space X1 b1`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[sphere; finite_space] THEN
      W(fun (_,w) ->
        let l = lhs(snd(strip_exists w)) in
        MAP_EVERY EXISTS_TAC (snd(strip_comb l))) THEN
      REFL_TAC;
      ALL_TAC] THEN
    MP_TAC(SPEC `&1` IS_SPACE_SPHERE) THEN
    ASM_REWRITE_TAC[INT_LE_REFL; effective_space;
      effective_homology_of_effective; is_space; valid_efhm;
      space_chains; space_efhm; efhm_complex; efhm_effective;
      trivial_equivalence; equivalence_left; trivial_reduction;
      reduction_bottom] THEN
    MESON_TAC[];
    (* m > 0: an effective space *)
    REWRITE_TAC[GSYM effective_homology_of_effective;
      GSYM effective_space] THEN
    REWRITE_TAC[effective_homology_of_effective; trivial_equivalence;
      equivalence_top; trivial_reduction; reduction_top;
        effective_chains;
      effective_chain_complex; effective_complex] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IS_SPACE_EFFECTIVE_SPACE THEN
    ASM_REWRITE_TAC[] THEN
      MAP_EVERY X_GEN_TAC [`k:int`; `y:simplex`] THEN
    EXPAND_TAC "K" THEN REWRITE_TAC[NERVE_MEMBER] THEN
    COND_CASES_TAC THEN REWRITE_TAC[MEM] THENL
     [ASM_MESON_TAC[LIST_LENGTH_POS; INT_ARITH `~(&0 <= k /\ k < &0)`];
      ALL_TAC] THEN
    REWRITE_TAC[sort_simplices] THEN
    SIMP_TAC[LIST_SORT_UNIQ; TOTAL_ORDER_COMPARE_SIMPLEX] THEN
    ASM_SIMP_TAC[MEM_MAP; NERVE_LISTS_MEMBERS;
      INT_ARITH `~(k < &0) ==> &0 <= k`] THEN
    REWRITE_TAC[INT_ARITH `~(a = &0) /\ &0 < a /\ a < m <=>
                           &0 < a /\ a < m`] THEN
    MESON_TAC[]]);;
