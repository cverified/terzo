(* ========================================================================= *)
(* The integers, the canonical orders and sorting (blueprint: Lemma         *)
(* "Division", Lemma "The canonical orders are total orders", Remark        *)
(* "Sorting").                                                               *)
(* ========================================================================= *)

needs "port/simplicial_complexes.ml";;

type_invention_error := true;;
prioritize_int ();;

(* the remainder is the remainder of the absolute values, with the sign
   of a *)
let REMAINDER_INT_ABS = prove
 (`!a b. ~(b = &0)
         ==> a - quotient_int a b * b =
             (if &0 <= a then abs a rem abs b else --(abs a
               rem abs b))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[quotient_int] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`abs a:int`; `abs b:int`] INT_DIVISION) THEN
  ASM_REWRITE_TAC[INT_ABS_ZERO] THEN
  SPEC_TAC(`abs a div abs b`,`q:int`) THEN
  SPEC_TAC(`abs a rem abs b`,`r:int`) THEN
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `&0 <= a` THEN ASM_CASES_TAC `&0 <= b` THEN
  ASM_REWRITE_TAC[INT_ABS; INT_NOT_LT; GSYM INT_NOT_LE] THEN
  ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Division (Lemma "Division").                                              *)
(* ------------------------------------------------------------------------- *)

(* truncated division: a = q b + r, |r| < |b|, r = 0 or r has the sign
   of a *)
let QUOTIENT_REMAINDER_INT = prove
 (`!a b. ~(b = &0)
         ==> a = quotient_int a b * b + remainder_int a b /\
             abs (remainder_int a b) < abs b /\
             (remainder_int a b = &0 \/
              (&0 < a <=> &0 < remainder_int a b))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `remainder_int a b = a - quotient_int a b * b`
  SUBST1_TAC THENL
   [REWRITE_TAC[remainder_int] THEN ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    ASM_SIMP_TAC[REMAINDER_INT_ABS] THEN
    ASM_REWRITE_TAC[INT_ABS_NEG; INT_ABS_NUM; INT_REM_1] THEN
    REWRITE_TAC[INT_NEG_0; COND_ID];
    CONJ_TAC THENL [INT_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REMAINDER_INT_ABS] THEN
    MP_TAC(SPECL [`abs a:int`; `abs b:int`] INT_DIVISION) THEN
    ASM_REWRITE_TAC[INT_ABS_ZERO] THEN
    ASM_CASES_TAC `a = &0` THEN
    ASM_REWRITE_TAC[INT_ABS_NUM; INT_REM_ZERO; INT_LE_REFL] THENL
     [INT_ARITH_TAC; COND_CASES_TAC THEN ASM_ARITH_TAC]]);;

(* gcd_int a b is a nonnegative greatest common divisor, zero only for
   a = b = 0 *)
let GCD_INT = prove
 (`!a b. &0 <= gcd_int a b /\
         gcd_int a b divides a /\ gcd_int a b divides b /\
         (!d. d divides a /\ d divides b ==> d divides gcd_int a b) /\
         (gcd_int a b = &0 <=> a = &0 /\ b = &0)`,
  SUBGOAL_THEN
   `!n a b. num_of_int (abs b) = n
            ==> &0 <= gcd_int a b /\
                gcd_int a b divides a /\ gcd_int a b divides b /\
                (!d. d divides a /\ d divides b
                  ==> d divides gcd_int a b)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    ONCE_REWRITE_TAC[gcd_int] THEN
    ASM_CASES_TAC `b = &0` THEN ASM_REWRITE_TAC[] THENL
     [REWRITE_TAC[absolute_int; negate_int] THEN
      COND_CASES_TAC THEN
      (CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC]) THEN
      INTEGER_TAC;
      ALL_TAC] THEN
    MP_TAC(SPECL [`a:int`; `b:int`] QUOTIENT_REMAINDER_INT) THEN
    ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`remainder_int a b`,`r:int`) THEN
    SPEC_TAC(`quotient_int a b`,`q:int`) THEN
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1 th) THEN
      ASSUME_TAC(CONJUNCT1(CONJUNCT2 th))) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `num_of_int (abs r)`) THEN
    ANTS_TAC THENL
     [EXPAND_TAC "n" THEN MATCH_MP_TAC NUM_OF_INT_LT THEN
      ASM_REWRITE_TAC[INT_ABS_POS];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`b:int`; `r:int`]) THEN
    REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (is_var o lhs o concl)) THEN
    SPEC_TAC(`gcd_int b r`,`g:int`) THEN GEN_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`g divides b`; `g divides r`] THEN
      INTEGER_TAC;
      X_GEN_TAC `d:int` THEN STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MAP_EVERY UNDISCH_TAC [`d divides b`; `d divides q * b + r`] THEN
      INTEGER_TAC];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`num_of_int (abs b)`; `a:int`;
    `b:int`]) THEN
  REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `gcd_int a b divides a` THEN
    UNDISCH_TAC `gcd_int a b divides b` THEN
    ASM_REWRITE_TAC[] THEN INTEGER_TAC;
    STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `&0:int`) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[int_divides; INT_MUL_LZERO] THEN MESON_TAC[]]);;

(* sign_power k is (-1)^k *)
let SIGN_POWER = prove
 (`!k. &0 <= k ==> sign_power k = (-- &1) pow (num_of_int k)`,
  REWRITE_TAC[GSYM INT_FORALL_POS; NUM_OF_INT_OF_NUM] THEN
  X_GEN_TAC `n:num` THEN REWRITE_TAC[sign_power] THEN
  SUBGOAL_THEN `remainder_int (&n) (&2) = &(n MOD 2)` SUBST1_TAC THENL
   [MP_TAC(SPECL [`&n:int`; `&2:int`] REMAINDER_INT_ABS) THEN
    REWRITE_TAC[remainder_int; INT_ABS_NUM; INT_POS;
      INT_OF_NUM_REM] THEN
    CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[];
    REWRITE_TAC[INT_POW_NEG; INT_POW_ONE; INT_OF_NUM_EQ] THEN
    REWRITE_TAC[GSYM EVEN_MOD]]);;

(* ------------------------------------------------------------------------- *)
(* Comparisons and sorted lists.                                             *)
(* ------------------------------------------------------------------------- *)

(* a comparison that is a total order: zero exactly on equal arguments,
   antisymmetric in sign, and transitive *)
let total_order_by = new_definition
  `total_order_by (cmp:A->A->int) <=>
     (!x y. cmp x y = &0 <=> x = y) /\
     (!x y. cmp x y < &0 <=> cmp y x > &0) /\
     (!x y z. cmp x y < &0 /\ cmp y z < &0 ==> cmp x z < &0)`;;

(* a comparison that is a total preorder: antisymmetric in sign, and
   "at most" (cmp x y <= 0) is transitive *)
let total_preorder_by = new_definition
  `total_preorder_by (cmp:A->A->int) <=>
     (!x y. cmp x y < &0 <=> cmp y x > &0) /\
     (!x y z. cmp x y <= &0 /\ cmp y z <= &0 ==> cmp x z <= &0)`;;

(* a list is sorted by cmp: consecutive elements are in order *)
let sorted_by = new_definition
  `sorted_by (cmp:A->A->int) l <=>
     !i. i + 1 < LENGTH l ==> cmp (EL i l) (EL (i + 1) l) <= &0`;;

(* a list is strictly increasing for cmp *)
let strictly_sorted_by = new_definition
  `strictly_sorted_by (cmp:A->A->int) l <=>
     !i. i + 1 < LENGTH l ==> cmp (EL i l) (EL (i + 1) l) < &0`;;

(* two lists are permutations of each other: every element occurs
   equally often *)
let list_permutation = new_definition
  `list_permutation (l:A list) m <=>
     !x. LENGTH (FILTER (\y. y = x) l) = LENGTH (FILTER (\y.
       y = x) m)`;;

(* a total order is a total preorder *)
let TOTAL_ORDER_IMP_PREORDER = prove
 (`!cmp:A->A->int. total_order_by cmp ==> total_preorder_by cmp`,
  REWRITE_TAC[total_order_by; total_preorder_by] THEN GEN_TAC THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[INT_LE_LT] THEN REPEAT GEN_TAC THEN
  ASM_CASES_TAC `x:A = y` THEN ASM_CASES_TAC `y:A = z` THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

(* the sign of compare_int is the order of the integers *)
let COMPARE_INT_SIGN = prove
 (`!a b. (compare_int a b = &0 <=> a = b) /\
         (compare_int a b < &0 <=> a < b) /\
         (compare_int a b > &0 <=> b < a)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[compare_int; int_compare] THEN
  REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The canonical orders are total orders (Lemma "The canonical orders").     *)
(* ------------------------------------------------------------------------- *)

let TOTAL_ORDER_COMPARE_INT = prove
 (`total_order_by compare_int`,
  REWRITE_TAC[total_order_by; COMPARE_INT_SIGN] THEN INT_ARITH_TAC);;

(* the conditions of a total order, other than the one on equality, at
   a first argument x *)
let total_order_at = new_definition
  `total_order_at (cmp:A->A->int) x <=>
     (!y. cmp x y < &0 <=> cmp y x > &0) /\
     (!y. cmp x y > &0 <=> cmp y x < &0) /\
     (!y z. cmp x y < &0 /\ cmp y z < &0 ==> cmp x z < &0)`;;

(* a total order is one that is zero exactly on equal arguments and
   satisfies the other conditions at every argument *)
let TOTAL_ORDER_BY_AT = prove
 (`!cmp:A->A->int.
     total_order_by cmp <=>
     (!x y. cmp x y = &0 <=> x = y) /\ (!x. total_order_at cmp x)`,
  REWRITE_TAC[total_order_by; total_order_at] THEN MESON_TAC[]);;

(* the lexicographic order of pairs is zero at (a,b) exactly on (a,b) if
   the two orders are so at a and at b *)
let EQUAL_AT_PAIR = prove
 (`!(cmp1:A->A->int) (cmp2:B->B->int) a b.
     (!y. cmp1 a y = &0 <=> a = y) /\ (!y. cmp2 b y = &0 <=> b = y)
     ==> (!y. compare_pair cmp1 cmp2 (a,b) y = &0 <=> (a,b) = y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[FORALL_PAIR_THM; compare_pair; PAIR_EQ] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REPEAT GEN_TAC THEN
  ASM_CASES_TAC `a:A = p1` THEN ASM_REWRITE_TAC[]);;

(* the lexicographic order of pairs of total orders satisfies the
   conditions at (a,b) if the two orders do so at a and at b *)
let TOTAL_ORDER_AT_PAIR = prove
 (`!(cmp1:A->A->int) (cmp2:B->B->int) a b.
     (!x y. cmp1 x y = &0 <=> x = y) /\ (!x y. cmp2 x y = &0
       <=> x = y) /\
     total_order_at cmp1 a /\ total_order_at cmp2 b
     ==> total_order_at (compare_pair cmp1 cmp2) (a,b)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[total_order_at] THEN STRIP_TAC THEN
  REWRITE_TAC[FORALL_PAIR_THM; compare_pair] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
   [ASM_CASES_TAC `a:A = p1` THENL
     [FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM(ASSUME_TAC o GSYM) THEN ASM_REWRITE_TAC[]];
    ASM_CASES_TAC `a:A = p1` THENL
     [FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM(ASSUME_TAC o GSYM) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_CASES_TAC `a:A = p1` THENL
   [FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `a:A = p1'` THENL
     [FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[];
      ASM_REWRITE_TAC[] THEN MESON_TAC[]];
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `p1:A = p1'` THENL
     [FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
      MESON_TAC[];
      ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `a:A = p1'` THENL
       [FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
        ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[INT_LT_ANTISYM; INT_GT];
        ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]]]);;

(* a comparison that compares the constructor indices idx of arguments
   with different constructors is zero at C u exactly on C u, if C is
   injective, its image is the arguments with the index of C u, and the
   comparison on the image of C, a comparison cmp' of the arguments of
   C, is zero at u exactly on u *)
let EQUAL_AT_CONSTRUCTOR = prove
 (`!(idx:A->int) (cmp:A->A->int) (C:B->A) (cmp':B->B->int) u.
     (!x y. ~(idx x = idx y) ==> cmp x y = compare_int (idx x)
       (idx y)) /\
     (!y. idx y = idx (C u) ==> ?v. y = C v) /\
     (!v w. C v = C w ==> v = w) /\
     (!v w. cmp (C v) (C w) = cmp' v w) /\
     (!w. cmp' u w = &0 <=> u = w)
     ==> (!y. cmp (C u) y = &0 <=> C u = y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `y:A` THEN
  ASM_CASES_TAC `idx (y:A) = idx ((C:B->A) u):int` THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `y:A`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `v:B` SUBST1_TAC) THEN
    ASM_MESON_TAC[];
    SUBGOAL_THEN `~((C:B->A) u = y)` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`(C:B->A) u`; `y:A`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_MESON_TAC[COMPARE_INT_SIGN]]);;

(* the same for the other conditions of a total order *)
let TOTAL_ORDER_AT_CONSTRUCTOR = prove
 (`!(idx:A->int) (cmp:A->A->int) (C:B->A) (cmp':B->B->int) u.
     (!x y. ~(idx x = idx y) ==> cmp x y = compare_int (idx x)
       (idx y)) /\
     (!y. idx y = idx (C u) ==> ?v. y = C v) /\
     (!v w. cmp (C v) (C w) = cmp' v w) /\
     total_order_at cmp' u
     ==> total_order_at cmp (C u)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[total_order_at] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `y:A` THEN
    ASM_CASES_TAC `idx (y:A) = idx ((C:B->A) u):int` THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `y:A`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `v:B` SUBST1_TAC) THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM(fun th ->
        REWRITE_TAC[MATCH_MP th (ASSUME `~(idx (y:A) = idx ((C:B->A)
          u):int)`)]) THEN
      FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP th (GSYM(ASSUME
        `~(idx (y:A) = idx ((C:B->A) u):int)`))]) THEN
      REWRITE_TAC[COMPARE_INT_SIGN]];
    X_GEN_TAC `y:A` THEN
    ASM_CASES_TAC `idx (y:A) = idx ((C:B->A) u):int` THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `y:A`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `v:B` SUBST1_TAC) THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM(fun th ->
        REWRITE_TAC[MATCH_MP th (ASSUME `~(idx (y:A) = idx ((C:B->A)
          u):int)`)]) THEN
      FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP th (GSYM(ASSUME
        `~(idx (y:A) = idx ((C:B->A) u):int)`))]) THEN
      REWRITE_TAC[COMPARE_INT_SIGN]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`y:A`; `z:A`] THEN
  ASM_CASES_TAC `idx (y:A) = idx ((C:B->A) u):int` THEN
  ASM_CASES_TAC `idx (z:A) = idx (y:A):int` THENL
   [SUBGOAL_THEN `?v w. y = (C:B->A) v
     /\ z = C w` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    SUBGOAL_THEN `?v. y = (C:B->A) v` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `~(idx (z:A) = idx ((C:B->A) u):int)` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
    ASM_SIMP_TAC[COMPARE_INT_SIGN] THEN ASM_MESON_TAC[];
    SUBGOAL_THEN `~(idx (z:A) = idx ((C:B->A) u):int)` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[COMPARE_INT_SIGN] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[COMPARE_INT_SIGN] THEN
  ASM_CASES_TAC `idx (z:A) = idx ((C:B->A) u):int` THEN
  ASM_SIMP_TAC[COMPARE_INT_SIGN] THEN ASM_ARITH_TAC);;

(* compare_list compares the empty and nonempty lists by an index *)
let COMPARE_LIST_INDEX = prove
 (`!cmp:A->A->int l m.
     ~((if l = [] then &0 else &1) = (if m = [] then &0 else &1):int)
     ==> compare_list cmp l m =
         compare_int (if l = [] then &0 else &1)
                     (if m = [] then &0 else &1)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[COMPARE_LIST; NOT_CONS_NIL; compare_int; int_compare] THEN
  CONV_TAC INT_REDUCE_CONV);;

(* the conditions of a total order hold at the empty list *)
let EQUAL_AT_LIST_NIL = prove
 (`!cmp:A->A->int y. compare_list cmp [] y = &0 <=> [] = y`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[COMPARE_LIST; NOT_CONS_NIL] THEN
    CONV_TAC INT_REDUCE_CONV);;

let TOTAL_ORDER_AT_LIST_NIL = prove
 (`!cmp:A->A->int. total_order_at (compare_list cmp) []`,
  GEN_TAC THEN REWRITE_TAC[total_order_at] THEN
  REPEAT CONJ_TAC THEN REPEAT LIST_INDUCT_TAC THEN
  REWRITE_TAC[COMPARE_LIST] THEN CONV_TAC INT_REDUCE_CONV);;

(* compare_list on nonempty lists is the lexicographic order of pairs *)
let COMPARE_LIST_CONS_PAIR = prove
 (`!(cmp:A->A->int) x l y m.
     compare_list cmp (CONS x l) (CONS y m) =
     compare_pair cmp (compare_list cmp) (x,l) (y,m)`,
  REWRITE_TAC[COMPARE_LIST; compare_pair]);;

(* a nonempty list is a CONS *)
let LIST_INDEX_CONS = prove
 (`!(l:A list) (x:A) m.
     (if l = [] then &0 else &1:int) =
     (if CONS x m = [] then &0 else &1)
     ==> ?p. l = CONS (FST p) (SND p)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[NOT_CONS_NIL; EXISTS_PAIR_THM] THEN
  CONV_TAC INT_REDUCE_CONV THEN MESON_TAC[]);;

(* the conditions of a total order hold at CONS x l if they hold at x
   and l *)
let EQUAL_AT_LIST_CONS = prove
 (`!(cmp:A->A->int) x l.
     (!y. cmp x y = &0 <=> x = y) /\
     (!y. compare_list cmp l y = &0 <=> l = y)
     ==> (!y. compare_list cmp (CONS x l) y = &0 <=> CONS x l = y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[FST; SND] (ISPECL
    [`\l:A list. if l = [] then &0 else &1:int`;
     `compare_list (cmp:A->A->int)`; `\p:A#A list. CONS (FST
       p) (SND p)`;
     `compare_pair (cmp:A->A->int) (compare_list cmp)`;
     `(x:A,l:A list)`] EQUAL_AT_CONSTRUCTOR)) THEN
  ASM_SIMP_TAC[COMPARE_LIST_INDEX; FORALL_PAIR_THM; PAIR_EQ; CONS_11;
    COMPARE_LIST_CONS_PAIR; EQUAL_AT_PAIR] THEN
  MESON_TAC[LIST_INDEX_CONS]);;

let TOTAL_ORDER_AT_LIST_CONS = prove
 (`!(cmp:A->A->int) x l.
     (!x y. cmp x y = &0 <=> x = y) /\
     (!x y. compare_list cmp x y = &0 <=> x = y) /\
     total_order_at cmp x /\ total_order_at (compare_list cmp) l
     ==> total_order_at (compare_list cmp) (CONS x l)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[FST; SND] (ISPECL
    [`\l:A list. if l = [] then &0 else &1:int`;
     `compare_list (cmp:A->A->int)`; `\p:A#A list. CONS (FST
       p) (SND p)`;
     `compare_pair (cmp:A->A->int) (compare_list cmp)`;
     `(x:A,l:A list)`] TOTAL_ORDER_AT_CONSTRUCTOR)) THEN
  ASM_SIMP_TAC[COMPARE_LIST_INDEX; FORALL_PAIR_THM;
    COMPARE_LIST_CONS_PAIR; TOTAL_ORDER_AT_PAIR] THEN
  MESON_TAC[LIST_INDEX_CONS]);;

(* the lexicographic extension of a total order is one (proved before
   TOTAL_ORDER_COMPARE_STRING, which uses it) *)
let COMPARE_LIST_TOTAL_ORDER = prove
 (`!cmp:A->A->int. total_order_by cmp
   ==> total_order_by (compare_list cmp)`,
  GEN_TAC THEN REWRITE_TAC[TOTAL_ORDER_BY_AT] THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [LIST_INDUCT_TAC THEN
     ASM_SIMP_TAC[EQUAL_AT_LIST_NIL; EQUAL_AT_LIST_CONS];
    DISCH_TAC THEN LIST_INDUCT_TAC THEN
    ASM_SIMP_TAC[TOTAL_ORDER_AT_LIST_NIL; TOTAL_ORDER_AT_LIST_CONS]]);;

(* a term (if b then &k else &0) lies between 0 and k *)
let COND_NUM_BOUNDS = prove
 (`!b k. &0 <= (if b then &k else &0:int) /\
         (if b then &k else &0:int) <= &k`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN INT_ARITH_TAC);;

(* a bound on a sum of terms (if b then &k else &0) *)
let COND_SUM_BOUND_TAC =
  W(fun (_,w) ->
    let cs = setify (find_terms (fun t -> is_cond t &&
      type_of t = `:int`) w) in
    MAP_EVERY (fun c -> let b,(k,_) = dest_cond c in
      MP_TAC(SPECL [b; rand k] COND_NUM_BOUNDS)) cs) THEN
  INT_ARITH_TAC;;

(* a bit of weight k in front of a value below k: the bits and the
   values are equal if the sums are *)
let COND_SUM_SPLIT = prove
 (`!p q x y k R.
     &0 <= x /\ x < k /\ &0 <= y /\ y < k /\ (x = y ==> R)
     ==> ((if p then k else &0) + x = (if q then k else &0) + y
          ==> (p <=> q) /\ R)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY BOOL_CASES_TAC [`p:bool`; `q:bool`] THEN
  REWRITE_TAC[] THEN ASM_SIMP_TAC[INT_EQ_ADD_LCANCEL] THEN
  ASM_ARITH_TAC);;

(* the last bit *)
let COND_LAST_BIT = prove
 (`!p q. (if p then &1 else &0:int) = (if q then &1 else &0)
   ==> (p <=> q)`,
  REPEAT GEN_TAC THEN MAP_EVERY BOOL_CASES_TAC [`p:bool`; `q:bool`] THEN
  CONV_TAC INT_REDUCE_CONV);;

(* char_code is injective *)
let CHAR_CODE_INJECTIVE = prove
 (`!c d. char_code c = char_code d <=> c = d`,
  REPEAT GEN_TAC THEN EQ_TAC THEN SIMP_TAC[] THEN
  MAP_EVERY (fun v -> STRUCT_CASES_TAC (SPEC v (cases "char")))
    [`c:char`; `d:char`] THEN
  REWRITE_TAC[char_code; injectivity "char"] THEN
  REPEAT(MATCH_MP_TAC COND_SUM_SPLIT THEN
         REPEAT CONJ_TAC THENL
          [COND_SUM_BOUND_TAC; COND_SUM_BOUND_TAC; COND_SUM_BOUND_TAC;
           COND_SUM_BOUND_TAC; ALL_TAC]) THEN
  MATCH_ACCEPT_TAC COND_LAST_BIT);;

(* comparing the values of an injective function to the integers is a
   total order *)
let TOTAL_ORDER_COMPARE_INT_KEY = prove
 (`!f:A->int. (!x y. f x = f y ==> x = y)
              ==> total_order_by (\x y. compare_int (f x) (f y))`,
  REWRITE_TAC[total_order_by; COMPARE_INT_SIGN] THEN
    REPEAT STRIP_TAC THENL
   [ASM_MESON_TAC[]; ASM_MESON_TAC[INT_LT_TRANS]]);;

(* string_compare is the lexicographic order of the character codes *)
let STRING_COMPARE_LIST = prove
 (`string_compare =
   compare_list (\c d. compare_int (char_code c) (char_code d))`,
  REWRITE_TAC[FUN_EQ_THM] THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[string_compare; compare_list_def; compare_int]);;

let TOTAL_ORDER_COMPARE_STRING = prove
 (`total_order_by compare_string`,
  SUBGOAL_THEN `compare_string = string_compare` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; compare_string]; ALL_TAC] THEN
  REWRITE_TAC[STRING_COMPARE_LIST] THEN
  MATCH_MP_TAC COMPARE_LIST_TOTAL_ORDER THEN
  MATCH_MP_TAC TOTAL_ORDER_COMPARE_INT_KEY THEN
  REWRITE_TAC[CHAR_CODE_INJECTIVE]);;

(* the lexicographic extension of a total order is one *)
let TOTAL_ORDER_COMPARE_LIST = prove
 (`!cmp:A->A->int. total_order_by cmp
   ==> total_order_by (compare_list cmp)`,
  MATCH_ACCEPT_TAC COMPARE_LIST_TOTAL_ORDER);;

(* the lexicographic order of pairs of total orders is one *)
let TOTAL_ORDER_COMPARE_PAIR = prove
 (`!(cmp1:A->A->int) (cmp2:B->B->int).
     total_order_by cmp1 /\ total_order_by cmp2
     ==> total_order_by (compare_pair cmp1 cmp2)`,
  REWRITE_TAC[TOTAL_ORDER_BY_AT] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  ASM_SIMP_TAC[EQUAL_AT_PAIR; TOTAL_ORDER_AT_PAIR]);;

(* comparing the images under an injective function by a total order is
   a total order *)
let TOTAL_ORDER_INJECTIVE_IMAGE = prove
 (`!(cmp:B->B->int) (f:A->B).
     total_order_by cmp /\ (!x y. f x = f y ==> x = y)
     ==> total_order_by (\x y. cmp (f x) (f y))`,
  REWRITE_TAC[total_order_by] THEN MESON_TAC[]);;

let TOTAL_ORDER_COMPARE_DEGENERACY = prove
 (`total_order_by compare_degeneracy`,
  SUBGOAL_THEN
   `compare_degeneracy =
    \d e. compare_list compare_int ((\d. match d with Dgop m -> m) d)
                                   ((\d. match d with Dgop m -> m) e)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN REPEAT GEN_TAC THEN
    MAP_EVERY (fun v -> STRUCT_CASES_TAC (SPEC v (cases "degeneracy")))
      [`x:degeneracy`; `x':degeneracy`] THEN
    REWRITE_TAC[compare_degeneracy];
    MATCH_MP_TAC TOTAL_ORDER_INJECTIVE_IMAGE THEN
    REWRITE_TAC[ETA_AX] THEN
    SIMP_TAC[COMPARE_LIST_TOTAL_ORDER; TOTAL_ORDER_COMPARE_INT] THEN
    MAP_EVERY X_GEN_TAC [`d:degeneracy`; `e:degeneracy`] THEN
    MAP_EVERY (fun v -> STRUCT_CASES_TAC (SPEC v (cases "degeneracy")))
      [`d:degeneracy`; `e:degeneracy`] THEN
    REWRITE_TAC[injectivity "degeneracy"]]);;

(* the simplices with a given constructor index *)
let SIMPLEX_INDEX_CASES = prove
 (`!y. (simplex_constructor_index y = &0 <=> ?s. y = Cell s) /\
       (simplex_constructor_index y = &1 <=> ?l. y = Vertices l) /\
       (simplex_constructor_index y = &2 <=> ?l. y = Nerve l) /\
       (simplex_constructor_index y = &3 <=> ?a b. y = Crpr a b) /\
       (simplex_constructor_index y = &4 <=> ?w. y = Loop w) /\
       (simplex_constructor_index y = &5 <=> ?g. y = Gbar g)`,
  GEN_TAC THEN
  STRUCT_CASES_TAC (SPEC `y:simplex` (CONJUNCT1 simplex_CASES)) THEN
  REWRITE_TAC[simplex_constructor_index; distinctness "simplex";
    injectivity "simplex"] THEN
  CONV_TAC INT_REDUCE_CONV THEN MESON_TAC[]);;

(* the tactic for the cases of the constructors in the proofs that the
   comparisons of a datatype are total orders: cmp_th gives the
   comparison on the constructors (its last conjunct the one for
   different constructors), eq_ths the comparison of the second type of
   the datatype, then the injectivity of the constructors, the
   definition of the constructor index, the theorem on the arguments
   with a given index and the cases of the datatype; th is
   EQUAL_AT_CONSTRUCTOR or TOTAL_ORDER_AT_CONSTRUCTOR, insts its
   instance, h5 the tactic for the condition at the arguments of the
   constructor *)
let DATATYPE_CONSTRUCTOR_TAC (cmp_th,eq_ths,inj,idx_def,idx_cases,cases)
    th insts h5 =
  let cs = CONJUNCTS cmp_th in
  let idx_th = last cs and eqs = butlast cs in
  MATCH_MP_TAC(REWRITE_RULE[FST; SND] (ISPECL insts th)) THEN
  REPEAT CONJ_TAC THEN
  FIRST [h5 THEN NO_TAC;
         MATCH_ACCEPT_TAC idx_th;
         REWRITE_TAC([FORALL_PAIR_THM; compare_pair] @ eq_ths
           @ eqs) THEN
         NO_TAC;
         REWRITE_TAC[FORALL_PAIR_THM; EXISTS_PAIR_THM; PAIR_EQ; inj;
           idx_def; idx_cases] THEN
         MESON_TAC[cases]];;

(* its data for simplices *)
let SIMPLEX_CONSTRUCTOR_TAC = DATATYPE_CONSTRUCTOR_TAC
  (COMPARE_SIMPLEX,[COMPARE_ABSTRACT_SIMPLEX],injectivity "simplex",
   simplex_constructor_index,SIMPLEX_INDEX_CASES,simplex_CASES);;

(* the comparisons of simplices, abstract simplices and their lists and
   letters are zero exactly on equal arguments *)
let EQUAL_COMPARE_SIMPLEX = prove
 (`(!x y. compare_simplex x y = &0 <=> x = y) /\
   (!x y. compare_abstract_simplex x y = &0 <=> x = y) /\
   (!x y. compare_list compare_abstract_simplex x y = &0 <=> x = y) /\
   (!x y. compare_list (compare_pair compare_abstract_simplex
     compare_int)
            x y = &0 <=> x = y) /\
   (!x y. compare_pair compare_abstract_simplex compare_int x y = &0
          <=> x = y)`,
  let eqs = map (CONJUNCT1 o REWRITE_RULE[total_order_by])
    [TOTAL_ORDER_COMPARE_STRING; TOTAL_ORDER_COMPARE_INT;
     TOTAL_ORDER_COMPARE_DEGENERACY;
     MATCH_MP COMPARE_LIST_TOTAL_ORDER TOTAL_ORDER_COMPARE_INT] in
  let h5 = ASM_SIMP_TAC(eqs @ [EQUAL_AT_PAIR; EQUAL_AT_LIST_NIL;
    EQUAL_AT_LIST_CONS]) in
  let sc = `simplex_constructor_index` and cs = `compare_simplex` in
  let tac insts = SIMPLEX_CONSTRUCTOR_TAC EQUAL_AT_CONSTRUCTOR
    insts h5 in
  MATCH_MP_TAC simplex_INDUCT THEN REPEAT CONJ_TAC THEN
  REPEAT GEN_TAC THEN BETA_TAC THEN TRY DISCH_TAC THEN
  TRY(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC)) THEN
  W(fun (_,w) -> if is_forall w then ALL_TAC
                 else let y = rand(lhand(lhand w)) in SPEC_TAC(y,
                   y)) THENL
   [tac [sc; cs; `Cell`; `compare_string`; `a:string`];
    tac [sc; cs; `Vertices`; `compare_list compare_int`; `a:int list`];
    tac [sc; cs; `Nerve`; `compare_list compare_int`; `a:int list`];
    tac [sc; cs; `\p. Crpr (FST p) (SND p)`;
         `compare_pair compare_abstract_simplex
           compare_abstract_simplex`;
         `(a0:abstract_simplex,a1:abstract_simplex)`];
    tac [sc; cs; `Loop`;
         `compare_list (compare_pair compare_abstract_simplex
            compare_int)`; `a:(abstract_simplex#int)list`];
    tac [sc; cs; `Gbar`; `compare_list compare_abstract_simplex`;
         `a:abstract_simplex list`];
    tac [`\x:abstract_simplex. &0:int`; `compare_abstract_simplex`;
         `\p. Absm (FST p) (SND p)`;
         `compare_pair compare_degeneracy compare_simplex`;
         `(a0:degeneracy,a1:simplex)`];
    h5; h5; h5; h5; h5]);;

(* simplices and abstract simplices, by the mutual induction *)
let TOTAL_ORDER_COMPARE_SIMPLEX = prove
 (`total_order_by compare_simplex /\
   total_order_by compare_abstract_simplex`,
  let tos = [TOTAL_ORDER_COMPARE_STRING; TOTAL_ORDER_COMPARE_INT;
     TOTAL_ORDER_COMPARE_DEGENERACY;
     MATCH_MP COMPARE_LIST_TOTAL_ORDER TOTAL_ORDER_COMPARE_INT] in
  let eqs = map (CONJUNCT1 o REWRITE_RULE[TOTAL_ORDER_BY_AT]) tos @
    CONJUNCTS EQUAL_COMPARE_SIMPLEX
  and ats = map (CONJUNCT2 o REWRITE_RULE[TOTAL_ORDER_BY_AT]) tos in
  let h5 = ASM_SIMP_TAC(eqs @ ats @ [TOTAL_ORDER_AT_PAIR;
    TOTAL_ORDER_AT_LIST_NIL; TOTAL_ORDER_AT_LIST_CONS]) in
  let sc = `simplex_constructor_index` and cs = `compare_simplex` in
  let tac insts =
    SIMPLEX_CONSTRUCTOR_TAC TOTAL_ORDER_AT_CONSTRUCTOR insts h5 in
  SUBGOAL_THEN
   `(!x. total_order_at compare_simplex x) /\
    (!x. total_order_at compare_abstract_simplex x) /\
    (!x. total_order_at (compare_list compare_abstract_simplex) x) /\
    (!x. total_order_at (compare_list (compare_pair
           compare_abstract_simplex compare_int)) x) /\
    (!x. total_order_at (compare_pair compare_abstract_simplex
           compare_int) x)`
   (fun th -> REWRITE_TAC[TOTAL_ORDER_BY_AT; th;
     EQUAL_COMPARE_SIMPLEX]) THEN
  MATCH_MP_TAC simplex_INDUCT THEN REPEAT CONJ_TAC THEN
  REPEAT GEN_TAC THEN BETA_TAC THEN TRY DISCH_TAC THEN
  TRY(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC)) THENL
   [tac [sc; cs; `Cell`; `compare_string`; `a:string`];
    tac [sc; cs; `Vertices`; `compare_list compare_int`; `a:int list`];
    tac [sc; cs; `Nerve`; `compare_list compare_int`; `a:int list`];
    tac [sc; cs; `\p. Crpr (FST p) (SND p)`;
         `compare_pair compare_abstract_simplex
           compare_abstract_simplex`;
         `(a0:abstract_simplex,a1:abstract_simplex)`];
    tac [sc; cs; `Loop`;
         `compare_list (compare_pair compare_abstract_simplex
            compare_int)`; `a:(abstract_simplex#int)list`];
    tac [sc; cs; `Gbar`; `compare_list compare_abstract_simplex`;
         `a:abstract_simplex list`];
    tac [`\x:abstract_simplex. &0:int`; `compare_abstract_simplex`;
         `\p. Absm (FST p) (SND p)`;
         `compare_pair compare_degeneracy compare_simplex`;
         `(a0:degeneracy,a1:simplex)`];
    h5; h5; h5; h5; h5]);;

(* the generators with a given constructor index *)
let GENERATOR_INDEX_CASES = prove
 (`!y. (generator_constructor_index y = &0 <=> ?s. y = Symbol s) /\
       (generator_constructor_index y = &1 <=> ?x. y = Gmsm x) /\
       (generator_constructor_index y = &2 <=> ?a b. y = Tnpr a b) /\
       (generator_constructor_index y = &3 <=> ?g. y = Con0 g) /\
       (generator_constructor_index y = &4 <=> ?g. y = Con1 g) /\
       (generator_constructor_index y = &5 <=> ?g. y = Bcnb g) /\
       (generator_constructor_index y = &6 <=> ?g. y = Bcnc g) /\
       (generator_constructor_index y = &7 <=> ?g. y = Bcnd g) /\
       (generator_constructor_index y = &8 <=> ?l. y = Abar l) /\
       (generator_constructor_index y = &9 <=> ?l. y = Allp l)`,
  GEN_TAC THEN
  STRUCT_CASES_TAC (SPEC `y:generator` (CONJUNCT1 generator_CASES)) THEN
  REWRITE_TAC[generator_constructor_index; distinctness "generator";
    injectivity "generator"] THEN
  CONV_TAC INT_REDUCE_CONV THEN MESON_TAC[]);;

(* the data of DATATYPE_CONSTRUCTOR_TAC for generators *)
let GENERATOR_CONSTRUCTOR_TAC = DATATYPE_CONSTRUCTOR_TAC
  (COMPARE_GENERATOR,[COMPARE_GRADED_GENERATOR],injectivity "generator",
   generator_constructor_index,GENERATOR_INDEX_CASES,generator_CASES);;

(* the comparisons of generators, graded generators and their lists are
   zero exactly on equal arguments *)
let EQUAL_COMPARE_GENERATOR = prove
 (`(!x y. compare_generator x y = &0 <=> x = y) /\
   (!x y. compare_graded_generator x y = &0 <=> x = y) /\
   (!x y. compare_list compare_graded_generator x y = &0 <=> x = y)`,
  let eqs = map (CONJUNCT1 o REWRITE_RULE[total_order_by])
    [TOTAL_ORDER_COMPARE_STRING; TOTAL_ORDER_COMPARE_INT] @
    [CONJUNCT1 EQUAL_COMPARE_SIMPLEX] in
  let h5 = ASM_SIMP_TAC(eqs @ [EQUAL_AT_PAIR; EQUAL_AT_LIST_NIL;
    EQUAL_AT_LIST_CONS]) in
  let gc = `generator_constructor_index` and cg = `compare_generator` in
  let tac insts =
    GENERATOR_CONSTRUCTOR_TAC EQUAL_AT_CONSTRUCTOR insts h5 in
  let cgl = `compare_list compare_graded_generator` in
  MATCH_MP_TAC generator_INDUCT THEN REPEAT CONJ_TAC THEN
  REPEAT GEN_TAC THEN BETA_TAC THEN TRY DISCH_TAC THEN
  TRY(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC)) THEN
  W(fun (_,w) -> if is_forall w then ALL_TAC
                 else let y = rand(lhand(lhand w)) in SPEC_TAC(y,
                   y)) THENL
   [tac [gc; cg; `Symbol`; `compare_string`; `a:string`];
    tac [gc; cg; `Gmsm`; `compare_simplex`; `a:simplex`];
    tac [gc; cg; `\p. Tnpr (FST p) (SND p)`;
         `compare_pair compare_graded_generator
           compare_graded_generator`;
         `(a0:graded_generator,a1:graded_generator)`];
    tac [gc; cg; `Con0`; cg; `a:generator`];
    tac [gc; cg; `Con1`; cg; `a:generator`];
    tac [gc; cg; `Bcnb`; cg; `a:generator`];
    tac [gc; cg; `Bcnc`; cg; `a:generator`];
    tac [gc; cg; `Bcnd`; cg; `a:generator`];
    tac [gc; cg; `Abar`; cgl; `a:graded_generator list`];
    tac [gc; cg; `Allp`; cgl; `a:graded_generator list`];
    tac [`\x:graded_generator. &0:int`; `compare_graded_generator`;
         `\p. Deg (FST p) (SND p)`;
         `compare_pair compare_int compare_generator`;
         `(a0:int,a1:generator)`];
    h5; h5]);;

(* generators and graded generators, by the mutual induction *)
let TOTAL_ORDER_COMPARE_GENERATOR = prove
 (`total_order_by compare_generator /\
   total_order_by compare_graded_generator`,
  let tos = [TOTAL_ORDER_COMPARE_STRING; TOTAL_ORDER_COMPARE_INT;
     CONJUNCT1 TOTAL_ORDER_COMPARE_SIMPLEX] in
  let eqs = map (CONJUNCT1 o REWRITE_RULE[TOTAL_ORDER_BY_AT]) tos @
    CONJUNCTS EQUAL_COMPARE_GENERATOR
  and ats = map (CONJUNCT2 o REWRITE_RULE[TOTAL_ORDER_BY_AT]) tos in
  let h5 = ASM_SIMP_TAC(eqs @ ats @ [TOTAL_ORDER_AT_PAIR;
    TOTAL_ORDER_AT_LIST_NIL; TOTAL_ORDER_AT_LIST_CONS]) in
  let gc = `generator_constructor_index` and cg = `compare_generator` in
  let tac insts =
    GENERATOR_CONSTRUCTOR_TAC TOTAL_ORDER_AT_CONSTRUCTOR insts h5 in
  let cgl = `compare_list compare_graded_generator` in
  SUBGOAL_THEN
   `(!x. total_order_at compare_generator x) /\
    (!x. total_order_at compare_graded_generator x) /\
    (!x. total_order_at (compare_list compare_graded_generator) x)`
   (fun th -> REWRITE_TAC[TOTAL_ORDER_BY_AT; th;
     EQUAL_COMPARE_GENERATOR]) THEN
  MATCH_MP_TAC generator_INDUCT THEN REPEAT CONJ_TAC THEN
  REPEAT GEN_TAC THEN BETA_TAC THEN TRY DISCH_TAC THEN
  TRY(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC)) THENL
   [tac [gc; cg; `Symbol`; `compare_string`; `a:string`];
    tac [gc; cg; `Gmsm`; `compare_simplex`; `a:simplex`];
    tac [gc; cg; `\p. Tnpr (FST p) (SND p)`;
         `compare_pair compare_graded_generator
           compare_graded_generator`;
         `(a0:graded_generator,a1:graded_generator)`];
    tac [gc; cg; `Con0`; cg; `a:generator`];
    tac [gc; cg; `Con1`; cg; `a:generator`];
    tac [gc; cg; `Bcnb`; cg; `a:generator`];
    tac [gc; cg; `Bcnc`; cg; `a:generator`];
    tac [gc; cg; `Bcnd`; cg; `a:generator`];
    tac [gc; cg; `Abar`; cgl; `a:graded_generator list`];
    tac [gc; cg; `Allp`; cgl; `a:graded_generator list`];
    tac [`\x:graded_generator. &0:int`; `compare_graded_generator`;
         `\p. Deg (FST p) (SND p)`;
         `compare_pair compare_int compare_generator`;
         `(a0:int,a1:generator)`];
    h5; h5]);;

let TOTAL_ORDER_COMPARE_COMBINATION = prove
 (`total_order_by compare_combination`,
  ABBREV_TAC `tc = \(a:int,g) (b,h).
    let c = compare_generator g h in if ~(c = &0) then c
    else compare_int a b` THEN
  SUBGOAL_THEN `total_order_by (tc:int#generator->int#generator->int)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `tc = \x y. compare_pair compare_generator compare_int
                   ((\(a:int,g:generator). (g,a)) x)
                   ((\(a:int,g:generator). (g,a)) y)`
    SUBST1_TAC THENL
     [EXPAND_TAC "tc" THEN
      REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; compare_pair];
      MATCH_MP_TAC(ISPECL
        [`compare_pair compare_generator compare_int`;
         `\(a:int,g:generator). (g,
           a)`] TOTAL_ORDER_INJECTIVE_IMAGE) THEN
      SIMP_TAC[TOTAL_ORDER_COMPARE_PAIR; TOTAL_ORDER_COMPARE_GENERATOR;
        TOTAL_ORDER_COMPARE_INT] THEN
      REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `compare_combination =
    \x y. compare_pair compare_int (compare_list tc)
            ((\x. match x with Cmbn n l -> (n,l)) x)
            ((\x. match x with Cmbn n l -> (n,l)) y)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN REPEAT GEN_TAC THEN
    MAP_EVERY (fun v -> STRUCT_CASES_TAC (SPEC v (cases "combination")))
      [`x:combination`; `x':combination`] THEN
    EXPAND_TAC "tc" THEN REWRITE_TAC[compare_combination; compare_pair];
    MATCH_MP_TAC(ISPECL
      [`compare_pair compare_int
          (compare_list (tc:int#generator->int#generator->int))`;
       `\x. match x with Cmbn n l -> (n,l)`]
       TOTAL_ORDER_INJECTIVE_IMAGE) THEN
    ASM_SIMP_TAC[TOTAL_ORDER_COMPARE_PAIR; COMPARE_LIST_TOTAL_ORDER;
      TOTAL_ORDER_COMPARE_INT] THEN
    MAP_EVERY X_GEN_TAC [`x:combination`; `y:combination`] THEN
    MAP_EVERY (fun v -> STRUCT_CASES_TAC (SPEC v (cases "combination")))
      [`x:combination`; `y:combination`] THEN
    REWRITE_TAC[injectivity "combination"; PAIR_EQ]]);;

(* the equalities of order.ml are equality *)
let EQUAL_DATA = prove
 (`(!x y. equal_simplex x y <=> x = y) /\
   (!x y. equal_abstract_simplex x y <=> x = y) /\
   (!d e. equal_degeneracy d e <=> d = e) /\
   (!g h. equal_generator g h <=> g = h) /\
   (!a b. equal_combination a b <=> a = b) /\
   (!a b. equal_abelian_group a b <=> a = b)`,
  let eq th = CONJUNCT1 (REWRITE_RULE[total_order_by] th) in
  REWRITE_TAC[equal_simplex; equal_abstract_simplex; equal_degeneracy;
    equal_generator; equal_combination] THEN
  REWRITE_TAC(map eq (CONJUNCTS TOTAL_ORDER_COMPARE_SIMPLEX @
    CONJUNCTS TOTAL_ORDER_COMPARE_GENERATOR @
    [TOTAL_ORDER_COMPARE_DEGENERACY; TOTAL_ORDER_COMPARE_COMBINATION;
     MATCH_MP COMPARE_LIST_TOTAL_ORDER TOTAL_ORDER_COMPARE_INT])) THEN
  REPEAT GEN_TAC THEN
  MAP_EVERY (fun v -> STRUCT_CASES_TAC (SPEC v (cases "abelian_group")))
    [`a:abelian_group`; `b:abelian_group`] THEN
  REWRITE_TAC[equal_abelian_group; injectivity "abelian_group";
    eq (MATCH_MP COMPARE_LIST_TOTAL_ORDER TOTAL_ORDER_COMPARE_INT)]);;

(* a relation between consecutive elements of CONS x l *)
let ADJACENT_EL_CONS = prove
 (`!(R:A->A->bool) x l.
     (!i. i + 1 < LENGTH (CONS x l)
          ==> R (EL i (CONS x l)) (EL (i + 1) (CONS x l))) <=>
     (l = [] \/ R x (HD l)) /\
     (!i. i + 1 < LENGTH l ==> R (EL i l) (EL (i + 1) l))`,
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `l:A list` list_CASES) THEN
  REWRITE_TAC[LENGTH; NOT_CONS_NIL; HD] THENL
   [ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!P. (!i. P i) <=> P 0 /\ (!i. P (SUC i))`
    (fun th -> GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [th])
  THENL [MESON_TAC[num_CASES]; ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `SUC i + 1 = SUC (i + 1)`; EL; HD; TL;
    ARITH_RULE `0 + 1 = SUC 0`; LT_SUC; LT_0]);;

(* sorted_by and strictly_sorted_by by recursion on the list *)
let SORTED_BY_CLAUSES = prove
 (`(!cmp:A->A->int. sorted_by cmp []) /\
   (!cmp x l:A list.
      sorted_by cmp (CONS x l) <=>
      (l = [] \/ cmp x (HD l) <= &0) /\ sorted_by cmp l)`,
  REWRITE_TAC[sorted_by] THEN CONJ_TAC THENL
   [REWRITE_TAC[LENGTH] THEN ARITH_TAC;
    REPEAT GEN_TAC THEN
    MP_TAC(ISPECL [`\a b. (cmp:A->A->int) a b <= &0`; `x:A`; `l:A list`]
      ADJACENT_EL_CONS) THEN
    REWRITE_TAC[]]);;

let STRICTLY_SORTED_BY_CLAUSES = prove
 (`(!cmp:A->A->int. strictly_sorted_by cmp []) /\
   (!cmp x l:A list.
      strictly_sorted_by cmp (CONS x l) <=>
      (l = [] \/ cmp x (HD l) < &0) /\ strictly_sorted_by cmp l)`,
  REWRITE_TAC[strictly_sorted_by] THEN CONJ_TAC THENL
   [REWRITE_TAC[LENGTH] THEN ARITH_TAC;
    REPEAT GEN_TAC THEN
    MP_TAC(ISPECL [`\a b. (cmp:A->A->int) a b < &0`; `x:A`; `l:A list`]
      ADJACENT_EL_CONS) THEN
    REWRITE_TAC[]]);;

(* the head of insert_sorted cmp x l is x or the head of l *)
let INSERT_SORTED_HD = prove
 (`!P (cmp:A->A->int) x l.
     P x /\ (~(l = []) ==> P (HD l))
       ==> P (HD (insert_sorted cmp x l))`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[insert_sorted; HD; NOT_CONS_NIL] THEN
  COND_CASES_TAC THEN SIMP_TAC[HD]);;

(* insertion into a sorted list, for a total preorder, is sorted *)
let INSERT_SORTED_SORTED = prove
 (`!(cmp:A->A->int) x l.
     total_preorder_by cmp /\ sorted_by cmp l
     ==> sorted_by cmp (insert_sorted cmp x l)`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[total_preorder_by] THEN
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[insert_sorted; SORTED_BY_CLAUSES] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (CONJUNCTS_THEN ASSUME_TAC)) THEN
  COND_CASES_TAC THEN
  ASM_REWRITE_TAC[SORTED_BY_CLAUSES; HD; NOT_CONS_NIL] THEN
  ASM_SIMP_TAC[INT_LT_IMP_LE] THEN CONJ_TAC THENL
   [DISJ2_TAC THEN
    MATCH_MP_TAC(BETA_RULE (ISPEC `\z. (cmp:A->A->int) h z <= &0`
      INSERT_SORTED_HD)) THEN
    CONJ_TAC THENL
     [ASM_MESON_TAC[INT_NOT_LT; INT_GT];
      ASM_MESON_TAC[]];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* insertion adds one occurrence of x *)
let INSERT_SORTED_COUNT = prove
 (`!(cmp:A->A->int) x l a.
     LENGTH (FILTER (\y. y = a) (insert_sorted cmp x l)) =
     LENGTH (FILTER (\y. y = a) (CONS x l))`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[insert_sorted] THEN GEN_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[FILTER] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[LENGTH; FILTER]));;

(* the fold of insert_sorted adds the elements of l to s *)
let FOLD_INSERT_SORTED = prove
 (`!(cmp:A->A->int) l s.
     (!a. LENGTH (FILTER (\y. y = a)
             (list_fold_left (\s x. insert_sorted cmp x s) s l)) =
          LENGTH (FILTER (\y. y = a) (APPEND s l))) /\
     (total_preorder_by cmp /\ sorted_by cmp s
      ==> sorted_by cmp
            (list_fold_left (\s x. insert_sorted cmp x s) s l))`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_SIMP_TAC[list_fold_left; APPEND_NIL; INSERT_SORTED_SORTED] THEN
  REWRITE_TAC[FILTER_APPEND; LENGTH_APPEND; INSERT_SORTED_COUNT] THEN
  REWRITE_TAC[FILTER] THEN REPEAT GEN_TAC THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[LENGTH]) THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Sorting (Remark "Sorting").                                               *)
(* ------------------------------------------------------------------------- *)

(* the stable sort is a permutation, and sorted for a total preorder *)
let LIST_STABLE_SORT = prove
 (`!(cmp:A->A->int) l.
     list_permutation (list_stable_sort cmp l) l /\
     (total_preorder_by cmp
       ==> sorted_by cmp (list_stable_sort cmp l))`,
  REWRITE_TAC[list_permutation; list_stable_sort] THEN
  SIMP_TAC[FOLD_INSERT_SORTED; SORTED_BY_CLAUSES; APPEND]);;

(* membership is a nonzero number of occurrences *)
let MEM_FILTER_LENGTH = prove
 (`!(x:A) l. MEM x l <=> ~(LENGTH (FILTER (\y. y = x) l) = 0)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
    REWRITE_TAC[MEM; FILTER; LENGTH] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[LENGTH; NOT_SUC]);;

(* in a sorted list for a total preorder, the first element is at most
   the others *)
let SORTED_BY_MEM = prove
 (`!(cmp:A->A->int) x l.
     total_preorder_by cmp /\ sorted_by cmp (CONS x l)
     ==> !y. MEM y l ==> cmp x y <= &0`,
  GEN_TAC THEN ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN
  REWRITE_TAC[total_preorder_by] THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[MEM] THEN GEN_TAC THEN
  ONCE_REWRITE_TAC[SORTED_BY_CLAUSES] THEN
  REWRITE_TAC[HD; NOT_CONS_NIL] THEN STRIP_TAC THEN
  X_GEN_TAC `y:A` THEN DISCH_THEN DISJ_CASES_TAC THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `h:A` o
    check (is_imp o snd o dest_forall o concl)) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

(* in a strictly sorted list for a total order, the first element is
   below the others *)
let STRICTLY_SORTED_BY_MEM = prove
 (`!(cmp:A->A->int) x l.
     total_order_by cmp /\ strictly_sorted_by cmp (CONS x l)
     ==> !y. MEM y l ==> cmp x y < &0`,
  GEN_TAC THEN ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN
  REWRITE_TAC[total_order_by] THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[MEM] THEN GEN_TAC THEN
  ONCE_REWRITE_TAC[STRICTLY_SORTED_BY_CLAUSES] THEN
  REWRITE_TAC[HD; NOT_CONS_NIL] THEN STRIP_TAC THEN
  X_GEN_TAC `y:A` THEN DISCH_THEN DISJ_CASES_TAC THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `h:A` o
    check (is_imp o snd o dest_forall o concl)) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

(* remove_adjacent keeps the elements, for a total order *)
let REMOVE_ADJACENT_MEM = prove
 (`!(cmp:A->A->int) l y.
     total_order_by cmp
     ==> (MEM y (remove_adjacent cmp l) <=> MEM y l)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[remove_adjacent; MEM] THEN REPEAT STRIP_TAC THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[MEM] THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 MP_TAC MP_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[total_order_by]) THEN
  ASM_REWRITE_TAC[] THEN
  STRUCT_CASES_TAC(ISPEC `t:A list` list_CASES) THEN
  REWRITE_TAC[NOT_CONS_NIL; HD; MEM] THEN MESON_TAC[]);;

(* remove_adjacent of a sorted list, for a total order, is strictly
   sorted *)
let REMOVE_ADJACENT_STRICTLY_SORTED = prove
 (`!(cmp:A->A->int) l.
     total_order_by cmp /\ sorted_by cmp l
     ==> strictly_sorted_by cmp (remove_adjacent cmp l)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[remove_adjacent; STRICTLY_SORTED_BY_CLAUSES] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `sorted_by cmp (t:A list)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SORTED_BY_CLAUSES]; ALL_TAC] THEN
  SUBGOAL_THEN `strictly_sorted_by cmp (remove_adjacent cmp (t:A list))`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[STRICTLY_SORTED_BY_CLAUSES] THEN
  ASM_CASES_TAC `t:A list = []` THENL
   [ASM_REWRITE_TAC[remove_adjacent]; ALL_TAC] THEN
  SUBGOAL_THEN `!y. MEM y t
    ==> (cmp:A->A->int) h y < &0` ASSUME_TAC THENL
   [FIRST_ASSUM(ASSUME_TAC o MATCH_MP TOTAL_ORDER_IMP_PREORDER) THEN
    UNDISCH_TAC `sorted_by cmp (CONS (h:A) t)` THEN
    UNDISCH_TAC `~(~(t:A list = [])
      /\ (cmp:A->A->int) h (HD t) = &0)` THEN
    DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN `u:A`
      (X_CHOOSE_THEN `s:A list` SUBST_ALL_TAC))
      (ISPEC `t:A list` list_CASES) THEN
    REWRITE_TAC[NOT_CONS_NIL; HD; MEM; SORTED_BY_CLAUSES] THEN
    REPEAT STRIP_TAC THEN
    (SUBGOAL_THEN `(cmp:A->A->int) h u < &0` ASSUME_TAC THENL
      [ASM_REWRITE_TAC[INT_LT_LE]; ALL_TAC] THEN
     ASM_CASES_TAC `y:A = u` THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
     SUBGOAL_THEN `MEM (y:A) s` ASSUME_TAC THENL
      [ASM_MESON_TAC[]; ALL_TAC] THEN
     MP_TAC(ISPECL [`cmp:A->A->int`; `u:A`; `s:A list`]
       SORTED_BY_MEM) THEN
     ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `y:A`) THEN
     ASM_REWRITE_TAC[] THEN
     UNDISCH_TAC `total_order_by (cmp:A->A->int)` THEN
     REWRITE_TAC[total_order_by; INT_LE_LT] THEN
     ASM_MESON_TAC[INT_LT_LE]);
    ALL_TAC] THEN
  ASM_CASES_TAC `remove_adjacent cmp (t:A list) = []` THEN
  ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`cmp:A->A->int`; `t:A list`;
    `HD (remove_adjacent cmp (t:A list))`] REMOVE_ADJACENT_MEM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  UNDISCH_TAC `~(remove_adjacent cmp (t:A list) = [])` THEN
  SPEC_TAC(`remove_adjacent cmp (t:A list)`,`r:A list`) THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[HD; MEM; NOT_CONS_NIL]);;

(* sort_uniq for a total order: the strictly increasing list of the
   elements *)
let LIST_SORT_UNIQ = prove
 (`!(cmp:A->A->int) l.
     total_order_by cmp
     ==> strictly_sorted_by cmp (list_sort_uniq cmp l) /\
         (!x. MEM x (list_sort_uniq cmp l) <=> MEM x l)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[list_sort_uniq] THEN
  ASM_SIMP_TAC[REMOVE_ADJACENT_STRICTLY_SORTED; REMOVE_ADJACENT_MEM;
    LIST_STABLE_SORT; TOTAL_ORDER_IMP_PREORDER] THEN
  MP_TAC(ISPECL [`cmp:A->A->int`; `l:A list`] LIST_STABLE_SORT) THEN
  SIMP_TAC[list_permutation; MEM_FILTER_LENGTH]);;

(* a strictly sorted list for a total order is determined by its
   elements *)
let STRICTLY_SORTED_UNIQUE = prove
 (`!(cmp:A->A->int) l m.
     total_order_by cmp /\ strictly_sorted_by cmp l /\
     strictly_sorted_by cmp m /\ (!x. MEM x l <=> MEM x m)
     ==> l = m`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[MEM; NOT_CONS_NIL] THENL
   [MESON_TAC[]; MESON_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`cmp:A->A->int`; `h:A`; `t:A list`]
    STRICTLY_SORTED_BY_MEM) THEN
  MP_TAC(ISPECL [`cmp:A->A->int`; `h':A`; `t':A list`]
    STRICTLY_SORTED_BY_MEM) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `h:A = h'` SUBST_ALL_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[total_order_by]) THEN
    ASM_MESON_TAC[INT_LT_ANTISYM; INT_GT];
    ALL_TAC] THEN
  REWRITE_TAC[CONS_11] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[STRICTLY_SORTED_BY_CLAUSES]) THEN
  ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[total_order_by]) THEN
  ASM_MESON_TAC[INT_LT_REFL]);;

(* for_all_pairs is PAIRWISE *)
let FOR_ALL_PAIRS = prove
 (`!(r:A->A->bool) l. for_all_pairs r l <=> PAIRWISE r l`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[for_all_pairs; PAIRWISE]);;
