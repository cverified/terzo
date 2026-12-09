(* ========================================================================= *)
(* The finite simplicial sets of Terzo (blueprint: Lemma "Degenerate        *)
(* vertices", Definition "Valid tables", Theorem "The finite simplicial      *)
(* sets").                                                                   *)
(* ========================================================================= *)

needs "proof/simplicial.ml";;

type_invention_error := true;;
prioritize_int ();;

(* list_init_num by its first element *)
let LIST_INIT_NUM_CONS = prove
 (`!k (f:int->A). list_init_num (SUC k) f =
                  CONS (f (&0)) (list_init_num k (\j. f (j + &1)))`,
  INDUCT_TAC THEN ONCE_REWRITE_TAC[list_init_num] THEN
  ASM_REWRITE_TAC[list_init_num; APPEND; GSYM INT_OF_NUM_SUC]);;

(* the decreasing list [m - 1; ...; 0] of length m + 1 by its head *)
let DOWN_LIST_SUC = prove
 (`!m. &0 <= m
       ==> list_init (m + &1) (\k. (m + &1) - &1 - k) =
           CONS m (list_init m (\k. m - &1 - k))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(m + &1 < &0) /\ ~(m < &0)` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ASM_REWRITE_TAC[list_init]] THEN
  SUBGOAL_THEN `num_of_int (m + &1) = SUC (num_of_int m)`
    SUBST1_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_SUC] THEN
    ASM_SIMP_TAC[INT_OF_NUM_OF_INT;
      INT_ARITH `&0 <= m ==> &0 <= m + &1`];
    ALL_TAC] THEN
  REWRITE_TAC[LIST_INIT_NUM_CONS; CONS_11] THEN
  CONJ_TAC THENL [INT_ARITH_TAC; AP_TERM_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN INT_ARITH_TAC);;

(* the elements of [m - 1; ...; 0] *)
let MEM_DOWN_LIST = prove
 (`!m x. MEM x (list_init m (\k. m - &1 - k)) <=> &0 <= x /\ x < m`,
  GEN_TAC THEN ASM_CASES_TAC `m:int < &0` THENL
   [ASM_REWRITE_TAC[list_init; MEM] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP INT_OF_NUM_OF_INT o
    REWRITE_RULE[INT_NOT_LT]) THEN
  SPEC_TAC(`num_of_int m`,`k:num`) THEN GEN_TAC THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN SPEC_TAC(`k:num`,`k:num`) THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[list_init; INT_LT_REFL; NUM_OF_INT_OF_NUM;
     list_init_num;
      MEM] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN
  SIMP_TAC[DOWN_LIST_SUC; INT_POS; MEM] THEN ASM_REWRITE_TAC[] THEN
  INT_ARITH_TAC);;

(* removing c from [m - 1; ...; 0] and lowering the indices above it
   gives [m - 2; ...; 0] *)
let LOWER_DOWN_LIST = prove
 (`!m c. &0 <= c /\ c < m
         ==> list_filter_map
               (\x. if x = c then NONE
                    else if x > c then SOME (x - &1) else SOME x)
               (list_init m (\k. m - &1 - k)) =
             list_init (m - &1) (\k. (m - &1) - &1 - k)`,
  SUBGOAL_THEN
   `!k c. &0 <= c /\ c < &k + &1
          ==> list_filter_map
                (\x. if x = c then NONE
                     else if x > c then SOME (x - &1) else SOME x)
                (list_init (&k + &1) (\j. (&k + &1) - &1 - j)) =
              list_init (&k) (\j. &k - &1 - j)`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN REPEAT STRIP_TAC THEN
    SIMP_TAC[DOWN_LIST_SUC; INT_POS] THENL
     [SUBGOAL_THEN `c = &0` SUBST_ALL_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[list_init; INT_LT_REFL; NUM_OF_INT_OF_NUM;
        list_init_num; list_filter_map] THEN
      CONV_TAC(ONCE_DEPTH_CONV MATCH_CONV) THEN REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_CASES_TAC `c = &(SUC k)` THENL
     [ASM_REWRITE_TAC[list_filter_map] THEN
      CONV_TAC(ONCE_DEPTH_CONV MATCH_CONV) THEN
      MATCH_MP_TAC LOWER_ABOVE_BELOW THEN
      REWRITE_TAC[GSYM ALL_MEM; MEM_DOWN_LIST] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&(SUC k) > c` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN
      UNDISCH_TAC `c < &(SUC k) + &1` THEN
      UNDISCH_TAC `~(c = &(SUC k))` THEN
      REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[list_filter_map] THEN
    CONV_TAC(ONCE_DEPTH_CONV MATCH_CONV) THEN
    REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `c:int`) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `&(SUC k) > c` THEN UNDISCH_TAC `&0 <= c` THEN
      REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    SIMP_TAC[DOWN_LIST_SUC; INT_POS] THEN
    REWRITE_TAC[CONS_11] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`num_of_int (m - &1)`; `c:int`]) THEN
  SUBGOAL_THEN `&(num_of_int (m - &1)) = m - &1` SUBST1_TAC THENL
   [MATCH_MP_TAC INT_OF_NUM_OF_INT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[INT_ARITH `(m - &1) + &1 = m`] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* every face of s_(m-1) ... s_0 y is s_(m-2) ... s_0 y *)
let DOWN_LIST_FACE = prove
 (`!X m i y.
     &1 <= m /\ &0 <= i /\ i <= m
     ==> abstract_face X i m
           (Absm (Dgop (list_init m (\k. m - &1 - k))) y) =
         Absm (Dgop (list_init (m - &1) (\k. (m - &1) - &1 - k))) y`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ABSTRACT_FACE_ABSORBED THEN
  REWRITE_TAC[FACE_OF_DEGENERACY_ALT; MEM_DOWN_LIST] THEN
  ASM_CASES_TAC `i:int < m` THENL
   [ASM_SIMP_TAC[LOWER_DOWN_LIST; PAIR_EQ];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `i > &0 /\ &0 <= i - &1 /\ i - &1 < m`
    STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ASM_SIMP_TAC[LOWER_DOWN_LIST; PAIR_EQ]]);;

(* ------------------------------------------------------------------------- *)
(* Lemma "Degenerate vertices".                                              *)
(* ------------------------------------------------------------------------- *)

let DEGENERATE_VERTEX_FACE = prove
 (`!X m i v. &1 <= m /\ &0 <= i /\ i <= m
             ==> abstract_face X i m (degenerate_vertex m v) =
                 degenerate_vertex (m - &1) v`,
  SIMP_TAC[degenerate_vertex; DOWN_LIST_FACE]);;

(* the length of list_init_num *)
let LENGTH_LIST_INIT_NUM = prove
 (`!k (f:int->A). LENGTH (list_init_num k f) = k`,
  INDUCT_TAC THEN
  ASM_REWRITE_TAC[list_init_num; LENGTH; LENGTH_APPEND] THEN
    ARITH_TAC);;

(* a nonnegative head above the rest keeps a list decreasing *)
let DECREASING_NONNEGATIVE_INTRO = prove
 (`!l a. decreasing_nonnegative l /\ ALL (\x. x < a) l /\ &0 <= a
         ==> decreasing_nonnegative (CONS a l)`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[decreasing_nonnegative; ALL] THEN
  MESON_TAC[INT_ARITH `h < a ==> a > h`;
            INT_ARITH `&0 <= a ==> a >= &0`]);;

(* s_(k-1) ... s_0 is a degeneracy operator in dimension k *)
let DOWN_LIST_VALID = prove
 (`!k. degeneracy_valid (&k) (Dgop (list_init (&k) (\j. &k - &1 - j)))`,
  INDUCT_TAC THENL
   [REWRITE_TAC[list_init; INT_LT_REFL; NUM_OF_INT_OF_NUM;
     list_init_num;
      degeneracy_valid; decreasing_nonnegative];
    ALL_TAC] THEN
  POP_ASSUM MP_TAC THEN
  REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN
  SIMP_TAC[DOWN_LIST_SUC; INT_POS; degeneracy_valid; HD;
    NOT_CONS_NIL] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  CONJ_TAC THENL [ALL_TAC; INT_ARITH_TAC] THEN
  MATCH_MP_TAC DECREASING_NONNEGATIVE_INTRO THEN
  ASM_REWRITE_TAC[INT_POS; GSYM ALL_MEM; MEM_DOWN_LIST] THEN
  INT_ARITH_TAC);;

(* s_(m-1) ... s_0 y is an abstract member when y is a vertex *)
let DOWN_LIST_MEMBER = prove
 (`!X m y. &0 <= m /\ simplicial_member X (&0) y
           ==> abstract_member X m
                 (Absm (Dgop (list_init m (\k. m - &1 - k))) y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  REWRITE_TAC[ABSTRACT_MEMBER_ABSM] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP INT_OF_NUM_OF_INT) THEN
  SPEC_TAC(`num_of_int m`,`k:num`) THEN GEN_TAC THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[DOWN_LIST_VALID; degeneracy_length;
    list_length; list_init;
    INT_ARITH `~(&k < &0)`; NUM_OF_INT_OF_NUM; LENGTH_LIST_INIT_NUM;
    INT_SUB_REFL]);;

let DEGENERATE_VERTEX_MEMBER = prove
 (`!X m v. &0 <= m /\ simplicial_member X (&0) (Cell v)
           ==> abstract_member X m (degenerate_vertex m v)`,
  SIMP_TAC[degenerate_vertex; DOWN_LIST_MEMBER]);;

let DEGENERATE_BASE_POINT = prove
 (`(!X m i. &1 <= m /\ &0 <= i /\ i <= m
           ==> abstract_face X i m (degenerate_base_point X m) =
               degenerate_base_point X (m - &1)) /\
   (!X m. &0 <= m /\ simplicial_member X (&0) (base_point X)
          ==> abstract_member X m (degenerate_base_point X m))`,
  SIMP_TAC[degenerate_base_point; DOWN_LIST_FACE; DOWN_LIST_MEMBER]);;

(* ------------------------------------------------------------------------- *)
(* Valid tables.                                                             *)
(* ------------------------------------------------------------------------- *)

(* valid_table (port/finite_simplicial_sets.ml), the test of a table that
   finite_space makes, in the form that the theorems use: a table of
   entries (n, name, faces) that gives a simplicial set *)
let VALID_TABLE = prove
 (`!t:(int#string#abstract_simplex list)list.
     valid_table t <=>
     ALL (\e. &0 <= FST e) t /\
     PAIRWISE (\e e'. ~(FST e = FST e'
       /\ FST (SND e) = FST (SND e'))) t /\
     EX (\e. FST e = &0) t /\
     ALL (\e. if FST e = &0 then SND (SND e) = []
              else list_length (SND (SND e)) = FST e + &1) t /\
     ALL (\e. ALL (abstract_member (finite_simplicial_set t)
       (FST e - &1))
                  (SND (SND e))) t /\
     (!n c faces i j.
        MEM (n,c,faces) t /\ &2 <= n /\ &0 <= i /\ i < j /\ j <= n
        ==> abstract_face (finite_simplicial_set t) i (n - &1)
              (list_nth faces j) =
            abstract_face (finite_simplicial_set t) (j - &1) (n - &1)
              (list_nth faces i))`,
  GEN_TAC THEN REWRITE_TAC[valid_table; FOR_ALL_PAIRS] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  SUBGOAL_THEN
   `(\(m:int,c,u:abstract_simplex list) (n,d,v:abstract_simplex list).
       ~(m = n /\ compare_string c d = &0)) =
    (\(e:int#string#abstract_simplex list) e'.
       ~(FST e = FST e' /\ FST (SND e) = FST (SND e')))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM] THEN
    CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
    MESON_TAC[TOTAL_ORDER_COMPARE_STRING; total_order_by];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM ALL_MEM; GSYM EX_MEM; FORALL_PAIR_THM;
    EXISTS_PAIR_THM; EQUAL_DATA; MEM_LIST_INIT_ID] THEN
  CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[FST; SND] THEN
  MATCH_MP_TAC(TAUT
   `(a /\ e ==> (f <=> f')) ==> (a /\ e /\ p /\ l /\ m /\ f <=>
                                a /\ p /\ e /\ l /\ m /\ f')`) THEN
  DISCH_TAC THEN
  REWRITE_TAC[INT_ARITH `n < &2 <=> ~(&2 <= n)`;
    INT_ARITH `j < n + &1 <=> j <= n`] THEN
  EQ_TAC THEN REPEAT STRIP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`n:int`; `c:string`;
      `faces:abstract_simplex list`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `j:int`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN MATCH_MP_TAC] THEN
    ASM_REWRITE_TAC[];
    ASM_CASES_TAC `&2 <= p1` THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_MESON_TAC[]]);;

(* a match that tests for SOME *)
let MATCH_SOME_TRUE = prove
 (`!(p:A option).
     (match p with SOME e -> T | NONE -> F) <=> ~(p = NONE)`,
  GEN_TAC THEN MP_TAC(ISPEC `p:A option` (cases "option")) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[option_DISTINCT] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN REWRITE_TAC[]);;

(* a match on a Cell *)
let MATCH_CELL = prove
 (`!c (f:string->B option).
     (match Cell c with Cell d -> f d | _ -> NONE) = f c`,
  REPEAT GEN_TAC THEN CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  REWRITE_TAC[]);;

(* list_find_opt finds nothing iff no element satisfies the test *)
let LIST_FIND_OPT_NONE = prove
 (`!(p:A->bool) l. list_find_opt p l = NONE <=> ~(?x. MEM x l /\ p x)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
    ASM_REWRITE_TAC[list_find_opt; MEM] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[option_DISTINCT] THEN
  ASM_MESON_TAC[]);;

(* list_find_opt finds the only element that satisfies the test *)
let LIST_FIND_OPT_UNIQUE = prove
 (`!(p:A->bool) l x.
     MEM x l /\ p x /\ (!y. MEM y l /\ p y ==> y = x)
     ==> list_find_opt p l = SOME x`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[list_find_opt; MEM] THEN
  GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[option_INJ] THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  STRIP_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[]);;

(* in a table without repeated keys an entry is given by its key *)
let TABLE_KEYS_UNIQUE = prove
 (`!(t:(A#B#C)list) n c f f'.
     PAIRWISE (\e e'. ~(FST e = FST e' /\ FST (SND e) = FST (SND e')))
       t /\
     MEM (n,c,f) t /\ MEM (n,c,f') t
     ==> f = f'`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MEM; PAIRWISE; GSYM ALL_MEM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o
    check (is_var o rhs o concl))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[PAIR_EQ; FST; SND]) THEN
  ASM_REWRITE_TAC[] THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `(n,c,f'):A#B#C`);
    FIRST_X_ASSUM(MP_TAC o SPEC `(n,c,f):A#B#C`);
    FIRST_X_ASSUM(MATCH_MP_TAC o check (is_forall o concl)) THEN
    MAP_EVERY EXISTS_TAC [`n:A`; `c:B`]] THEN
  ASM_REWRITE_TAC[]);;

(* the non-degenerate simplices of a table *)
let FINITE_SIMPLICIAL_SET_MEMBER = prove
 (`!t n x. simplicial_member (finite_simplicial_set t) n x <=>
           ?c faces. x = Cell c /\ MEM (n,c,faces) t`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[finite_simplicial_set; LET_DEF; LET_END_DEF;
    simplicial_set;
    simplicial_member; MATCH_SOME_TRUE] THEN
  MP_TAC(SPEC `x:simplex` (CONJUNCT1(cases "simplex"))) THEN
  STRIP_TAC THEN
  ASM_REWRITE_TAC[distinctness "simplex"; injectivity "simplex";
    MATCH_CELL] THEN
  TRY(CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN NO_TAC) THEN
  REWRITE_TAC[LIST_FIND_OPT_NONE; EXISTS_PAIR_THM] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  REWRITE_TAC[REWRITE_RULE[total_order_by]
    TOTAL_ORDER_COMPARE_STRING] THEN
  MESON_TAC[]);;

(* the faces of a simplex of a table without repeated keys *)
let FINITE_SIMPLICIAL_SET_FACE = prove
 (`!t n c faces i.
     PAIRWISE (\e e'. ~(FST e = FST e' /\ FST (SND e) = FST (SND e')))
       t /\
     MEM (n,c,faces) t
     ==> face (finite_simplicial_set t) i n (Cell c) =
         if &0 <= i /\ i < &(LENGTH faces)
         then EL (num_of_int i) faces else Absm (Dgop []) (Cell c)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[finite_simplicial_set; LET_DEF; LET_END_DEF;
    simplicial_set;
    face; MATCH_CELL] THEN
  SUBGOAL_THEN
   `list_find_opt (\(m:int,d,faces:abstract_simplex list).
      m = n /\ compare_string c d = &0) t =
    SOME (n,c,faces)` SUBST1_TAC THENL
   [MATCH_MP_TAC LIST_FIND_OPT_UNIQUE THEN
    ASM_REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ] THEN
    CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
    REWRITE_TAC[REWRITE_RULE[total_order_by]
      TOTAL_ORDER_COMPARE_STRING] THEN
    ASM_MESON_TAC[TABLE_KEYS_UNIQUE];
    ALL_TAC] THEN
  REWRITE_TAC[MATCH_OPTION_TRIPLE; list_nth_opt] THEN
  COND_CASES_TAC THEN CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  REWRITE_TAC[]);;

(* the base point of a table with a vertex *)
let FINITE_SIMPLICIAL_SET_BASE = prove
 (`!t. EX (\e. FST e = &0) t
       ==> ?v faces. base_point (finite_simplicial_set t) = Cell v /\
                     MEM (&0,v,faces) t`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[finite_simplicial_set; LET_DEF; LET_END_DEF;
    simplicial_set;
    base_point] THEN
  MP_TAC(ISPECL
   [`\(n:int,v:string,faces:abstract_simplex list). n = &0`;
    `t:(int#string#abstract_simplex list)list`] LIST_FIND_OPT_NONE) THEN
  MP_TAC(ISPECL
   [`\(n:int,v:string,faces:abstract_simplex list). n = &0`;
    `t:(int#string#abstract_simplex list)list`] LIST_FIND_OPT_SOME) THEN
  MP_TAC(ISPEC
   `list_find_opt
      (\(n:int,v:string,faces:abstract_simplex list). n = &0) t`
   (cases "option")) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[option_DISTINCT] THENL
   [UNDISCH_TAC
     `EX (\e. FST (e:int#string#abstract_simplex list) = &0) t` THEN
    REWRITE_TAC[GSYM EX_MEM; EXISTS_PAIR_THM; FORALL_PAIR_THM] THEN
    CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN MESON_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `a:int#string#abstract_simplex list`) THEN
  REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_THEN(K ALL_TAC) THEN
  POP_ASSUM MP_TAC THEN
  SPEC_TAC(`a:int#string#abstract_simplex list`,
    `a:int#string#abstract_simplex list`) THEN
  REWRITE_TAC[FORALL_PAIR_THM; MATCH_OPTION_TRIPLE] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  REWRITE_TAC[injectivity "simplex"] THEN MESON_TAC[]);;

(* the entries of a valid table: nonnegative dimension, n + 1 faces in
   dimension n >= 1, which are abstract members of dimension n - 1 *)
let VALID_TABLE_ENTRY = prove
 (`!t n c faces.
     valid_table t /\ MEM (n,c,faces) t
     ==> &0 <= n /\
         (&1 <= n ==> &(LENGTH faces) = n + &1) /\
         ALL (abstract_member (finite_simplicial_set t) (n - &1))
             faces`,
  REWRITE_TAC[VALID_TABLE; GSYM ALL_MEM] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o
    SPEC `(n,c,faces):int#string#abstract_simplex list`)) THEN
  ASM_REWRITE_TAC[list_length; GSYM ALL_MEM] THEN
  REPEAT STRIP_TAC THEN TRY(FIRST_X_ASSUM MATCH_MP_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_cond o concl)) THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

(* (a) *)
let FINITE_SIMPLICIAL_SET = prove
 (`!t. valid_table t
       ==> valid_simplicial_set (finite_simplicial_set t) /\
           !n x. MEM x (table_basis t n) <=>
                 simplicial_member (finite_simplicial_set t) n x`,
  GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[table_basis; sort_simplices;
      FINITE_SIMPLICIAL_SET_MEMBER] THEN
    SIMP_TAC[LIST_SORT_UNIQ; TOTAL_ORDER_COMPARE_SIMPLEX] THEN
    REWRITE_TAC[MEM_LIST_FILTER_MAP; EXISTS_PAIR_THM] THEN
    CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[COND_RAND; COND_RATOR; option_DISTINCT; option_INJ] THEN
    MESON_TAC[]] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[VALID_TABLE]) THEN
  REWRITE_TAC[VALID_SIMPLICIAL_SET_ALT;
    FINITE_SIMPLICIAL_SET_MEMBER] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_MESON_TAC[VALID_TABLE_ENTRY];
    ASM_MESON_TAC[FINITE_SIMPLICIAL_SET_BASE];
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `c:string` (X_CHOOSE_THEN
      `faces:abstract_simplex list` STRIP_ASSUME_TAC))
        STRIP_ASSUME_TAC) THEN
    MP_TAC(SPECL [`t:(int#string#abstract_simplex list)list`; `n:int`;
      `c:string`; `faces:abstract_simplex list`] VALID_TABLE_ENTRY) THEN
    ASM_SIMP_TAC[FINITE_SIMPLICIAL_SET_FACE] THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN REPEAT STRIP_TAC THEN
    COND_CASES_TAC THENL [ALL_TAC; ASM_ARITH_TAC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC MEM_EL THEN
    REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN
    ASM_SIMP_TAC[INT_OF_NUM_OF_INT];
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `c:string` (X_CHOOSE_THEN
      `faces:abstract_simplex list` STRIP_ASSUME_TAC))
        STRIP_ASSUME_TAC) THEN
    MP_TAC(SPECL [`t:(int#string#abstract_simplex list)list`; `n:int`;
      `c:string`; `faces:abstract_simplex list`] VALID_TABLE_ENTRY) THEN
    ASM_SIMP_TAC[FINITE_SIMPLICIAL_SET_FACE] THEN STRIP_TAC THEN
    SUBGOAL_THEN `&(LENGTH (faces:abstract_simplex list)) = n + &1`
      ASSUME_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&0 <= j /\ j < n + &1 /\ &0 <= i /\ i < n + &1`
      STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ASM_REWRITE_TAC[]] THEN
    REWRITE_TAC[GSYM list_nth] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `c:string` THEN
    ASM_REWRITE_TAC[]]);;

(* the elements of list_init_num *)
let EL_LIST_INIT_NUM = prove
 (`!k (f:int->A) i. i < k ==> EL i (list_init_num k f) = f (&i)`,
  INDUCT_TAC THEN REWRITE_TAC[LT; list_init_num] THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[EL_APPEND; LENGTH_LIST_INIT_NUM; LT_REFL; SUB_REFL] THEN
  ASM_REWRITE_TAC[EL; HD] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN ASM_ARITH_TAC);;

(* the length, the elements and the members of list_init *)
let LIST_INIT_PROPERTIES = prove
 (`!m (f:int->A).
     (&0 <= m ==> list_length (list_init m f) = m) /\
     (!i. &0 <= i /\ i < m ==> list_nth (list_init m f) i = f i) /\
     (!x. MEM x (list_init m f) <=> ?i. &0 <= i /\ i < m /\ x = f i)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[list_init; list_length; list_nth] THEN
  COND_CASES_TAC THENL
   [ASM_REWRITE_TAC[MEM] THEN REPEAT CONJ_TAC THEN
     TRY ASM_ARITH_TAC THEN
    GEN_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP INT_OF_NUM_OF_INT o
    REWRITE_RULE[INT_NOT_LT]) THEN
  SPEC_TAC(`num_of_int m`,`k:num`) THEN GEN_TAC THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[NUM_OF_INT_OF_NUM; LENGTH_LIST_INIT_NUM; INT_POS] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP INT_OF_NUM_OF_INT) THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV)
      [GSYM th]) THEN
    MATCH_MP_TAC EL_LIST_INIT_NUM THEN
    REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN
      ASM_SIMP_TAC[INT_OF_NUM_OF_INT];
    ALL_TAC] THEN
  GEN_TAC THEN REWRITE_TAC[MEM_EXISTS_EL; LENGTH_LIST_INIT_NUM] THEN
  EQ_TAC THEN STRIP_TAC THENL
   [EXISTS_TAC `&i:int` THEN
     ASM_SIMP_TAC[EL_LIST_INIT_NUM; INT_POS] THEN
    ASM_REWRITE_TAC[INT_OF_NUM_LT];
    EXISTS_TAC `num_of_int i` THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP INT_OF_NUM_OF_INT) THEN
    REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN
    ASM_SIMP_TAC[EL_LIST_INIT_NUM; GSYM INT_OF_NUM_LT]]);;

(* (b) *)
let SPHERE_TABLE = prove
 (`!n. &1 <= n ==> ?t. valid_table t /\ sphere n = finite_space t`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sphere] THEN
  ABBREV_TAC `c = APPEND "s" (string_of_int n)` THEN
  ABBREV_TAC `t = [(&0,"*",[]:abstract_simplex list);
                   (n,c,list_init (n + &1)
                          (\i. degenerate_vertex (n - &1) "*"))]` THEN
  EXISTS_TAC `t:(int#string#abstract_simplex list)list` THEN
  REWRITE_TAC[VALID_TABLE] THEN
  SUBGOAL_THEN
   `simplicial_member (finite_simplicial_set t) (&0) (Cell "*")`
    ASSUME_TAC THENL
   [REWRITE_TAC[FINITE_SIMPLICIAL_SET_MEMBER] THEN EXPAND_TAC "t" THEN
    REWRITE_TAC[MEM; PAIR_EQ; injectivity "simplex"] THEN MESON_TAC[];
    ALL_TAC] THEN
  EXPAND_TAC "t" THEN
  REWRITE_TAC[ALL; PAIRWISE; EX; MEM; PAIR_EQ; FST; SND] THEN
  ASM_SIMP_TAC[
    INT_ARITH `&1 <= n ==> &0 <= n /\ ~(&0 = n) /\ ~(n = &0)`;
    INT_LE_REFL; LIST_INIT_PROPERTIES;
    INT_ARITH `&1 <= n ==> &0 <= n + &1`;
    GSYM ALL_MEM] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC DEGENERATE_VERTEX_MEMBER THEN
    EXPAND_TAC "t" THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  STRIP_TAC THEN REPEAT(FIRST_X_ASSUM SUBST_ALL_TAC) THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= i /\ i < n + &1 /\ &0 <= j /\ j < n + &1 /\
                &1 <= n - &1 /\ i <= n - &1 /\ &0 <= j - &1 /\
                j - &1 <= n - &1` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[LIST_INIT_PROPERTIES; DEGENERATE_VERTEX_FACE]);;

(* an element of list_init is a member of it *)
let MEM_LIST_NTH_LIST_INIT = prove
 (`!m (f:int->A) j. &0 <= j /\ j < m
                    ==> MEM (list_nth (list_init m f) j)
                            (list_init m f)`,
  SIMP_TAC[LIST_INIT_PROPERTIES] THEN MESON_TAC[]);;

let MOORE_TABLE = prove
 (`!m n. &2 <= n /\ &1 <= m /\ &2 * m <= n + &2
         ==> ?t. valid_table t /\ moore m n = finite_space t`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[moore; LET_DEF; LET_END_DEF] THEN
  ABBREV_TAC `c = APPEND "m" (string_of_int n)` THEN
  ABBREV_TAC `d = APPEND "n" (string_of_int (n + &1))` THEN
  ABBREV_TAC `t = [(&0,"*",[]:abstract_simplex list);
                   (n,c,list_init (n + &1)
                          (\i. degenerate_vertex (n - &1) "*"));
                   (n + &1,d,
                    list_init (n + &2) (\i.
                      if remainder_int i (&2) = &0 /\ i < &2 * m
                      then Absm (Dgop []) (Cell c)
                      else degenerate_vertex n "*"))]` THEN
  EXISTS_TAC `t:(int#string#abstract_simplex list)list` THEN
  REWRITE_TAC[VALID_TABLE] THEN
  SUBGOAL_THEN
   `simplicial_member (finite_simplicial_set t) (&0) (Cell "*") /\
    simplicial_member (finite_simplicial_set t) n (Cell c)`
    STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[FINITE_SIMPLICIAL_SET_MEMBER] THEN EXPAND_TAC "t" THEN
    REWRITE_TAC[MEM; PAIR_EQ; injectivity "simplex"] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `PAIRWISE (\e e'. ~(FST e = FST e' /\ FST (SND e) = FST (SND e')))
      (t:(int#string#abstract_simplex list)list)`
    ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN REWRITE_TAC[PAIRWISE; ALL] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  (* the faces of the faces of the (n+1)-simplex *)
  SUBGOAL_THEN
   `!a i. MEM a (list_init (n + &2) (\i.
             if remainder_int i (&2) = &0 /\ i < &2 * m
             then Absm (Dgop []) (Cell c)
             else degenerate_vertex n "*")) /\ &0 <= i /\ i <= n
          ==> abstract_face (finite_simplicial_set t) i n a =
              degenerate_vertex (n - &1) "*"`
  ASSUME_TAC THENL
   [REWRITE_TAC[LIST_INIT_PROPERTIES] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN COND_CASES_TAC THENL
     [REWRITE_TAC[ABSTRACT_FACE_NONDEGENERATE] THEN
      MP_TAC(SPECL [`t:(int#string#abstract_simplex list)list`; `n:int`;
        `c:string`; `list_init (n + &1)
          (\i. degenerate_vertex (n - &1) "*")`; `i:int`]
        FINITE_SIMPLICIAL_SET_FACE) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN EXPAND_TAC "t" THEN REWRITE_TAC[MEM];
        DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[GSYM list_nth; GSYM list_length] THEN
      SUBGOAL_THEN `&0 <= n + &1 /\ i < n + &1` STRIP_ASSUME_TAC THENL
       [ASM_ARITH_TAC; ASM_SIMP_TAC[LIST_INIT_PROPERTIES]];
      MATCH_MP_TAC DEGENERATE_VERTEX_FACE THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. MEM x t <=>
        x = (&0,"*",[]) \/
        x = (n,c,
             list_init (n + &1) (\i. degenerate_vertex (n - &1) "*")) \/
        x = (n + &1,d,
             list_init (n + &2) (\i.
               if remainder_int i (&2) = &0 /\ i < &2 * m
               then Absm (Dgop []) (Cell c)
               else degenerate_vertex n "*"))`
  ASSUME_TAC THENL [EXPAND_TAC "t" THEN REWRITE_TAC[MEM]; ALL_TAC] THEN
  ASM_REWRITE_TAC[GSYM ALL_MEM; GSYM EX_MEM] THEN
  REWRITE_TAC[TAUT `(a \/ b ==> c) <=> (a ==> c) /\ (b ==> c)`;
    FORALL_AND_THM; FORALL_UNWIND_THM2; FST; SND; MEM] THEN
  SUBGOAL_THEN `~(n = &0) /\ ~(n + &1 = &0) /\ &0 <= n + &1 /\
                &0 <= n + &2 /\ (n + &1) - &1 = n /\
                (n + &1) + &1 = n + &2`
    STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ASM_REWRITE_TAC[]] THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [EXISTS_TAC `(&0,"*",[]):int#string#abstract_simplex list` THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[LIST_INIT_PROPERTIES]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[LIST_INIT_PROPERTIES] THEN CONJ_TAC THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
     [MATCH_MP_TAC DEGENERATE_VERTEX_MEMBER THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      COND_CASES_TAC THENL
       [ASM_REWRITE_TAC[ABSTRACT_MEMBER_ABSM; degeneracy_valid;
          decreasing_nonnegative; degeneracy_length; list_length;
          LENGTH; INT_SUB_RZERO];
        MATCH_MP_TAC DEGENERATE_VERTEX_MEMBER THEN
        ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[PAIR_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  STRIP_TAC THEN REPEAT(FIRST_X_ASSUM SUBST_ALL_TAC) THENL
   [ASM_ARITH_TAC;
    SUBGOAL_THEN `&0 <= i /\ i < n + &1 /\ &0 <= j /\ j < n + &1 /\
                  &1 <= n - &1 /\ i <= n - &1 /\ &0 <= j - &1 /\
                  j - &1 <= n - &1` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[LIST_INIT_PROPERTIES; DEGENERATE_VERTEX_FACE];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 <= i /\ i < n + &2 /\ &0 <= j /\ j < n + &2 /\
                i <= n /\ &0 <= j - &1 /\ j - &1 <= n`
    STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[MEM_LIST_NTH_LIST_INIT]);;

(* shifting the first index of list_filteri_from *)
let LIST_FILTERI_FROM_SHIFT = prove
 (`!l k d (p:int->A->bool).
     list_filteri_from (k + d) p l =
     list_filteri_from k (\j v. p (j + d) v) l`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[list_filteri_from] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[INT_ARITH `(k + d) + &1 = (k + &1) + d`] THEN
  ASM_REWRITE_TAC[]);;

(* list_filteri_from keeps everything when the test holds from k on *)
let LIST_FILTERI_FROM_ALL = prove
 (`!l k (p:int->A->bool).
     (!j v. k <= j ==> p j v) ==> list_filteri_from k p l = l`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[list_filteri_from] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[INT_LE_REFL; CONS_11] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

(* vertices_face by recursion on the list *)
let VERTICES_FACE_CLAUSES = prove
 (`(!i. vertices_face i [] = []) /\
   (!i h t. vertices_face i (CONS h t) =
            if i = &0 then t else CONS h (vertices_face (i - &1) t))`,
  REWRITE_TAC[vertices_face; list_filteri; list_filteri_from] THEN
  REPEAT GEN_TAC THEN
  ONCE_REWRITE_TAC[INT_ARITH `&1 = &0 + &1`] THEN
  REWRITE_TAC[LIST_FILTERI_FROM_SHIFT] THEN
  REWRITE_TAC[INT_ARITH `&0 + &1 = &1`;
    INT_ARITH `j + &1 = i <=> j = i - &1`;
    INT_ARITH `&0 = i <=> i = &0`] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[INT_SUB_LZERO] THEN
  MATCH_MP_TAC LIST_FILTERI_FROM_ALL THEN INT_ARITH_TAC);;

(* (c) list lemmas *)
let VERTICES_FACE_FACE = prove
 (`!l i j. &0 <= i /\ i < j /\ j < list_length l
           ==> vertices_face i (vertices_face j l) =
               vertices_face (j - &1) (vertices_face i l)`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[list_length; LENGTH; GSYM INT_OF_NUM_SUC] THENL
   [INT_ARITH_TAC; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(j = &0)` ASSUME_TAC THENL
    [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[VERTICES_FACE_CLAUSES] THEN
  ASM_CASES_TAC `i = &0` THEN
    ASM_REWRITE_TAC[VERTICES_FACE_CLAUSES] THEN
  SUBGOAL_THEN `~(j - &1 = &0)` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ASM_REWRITE_TAC[VERTICES_FACE_CLAUSES; CONS_11]] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[list_length] THEN
  ASM_ARITH_TAC);;

(* strictly sorted lists by their first two elements *)
let STRICTLY_SORTED_BASIC = prove
 (`!(cmp:A->A->int) a b l.
     strictly_sorted_by cmp [] /\ strictly_sorted_by cmp [a] /\
     (strictly_sorted_by cmp (CONS a (CONS b l)) <=>
      cmp a b < &0 /\ strictly_sorted_by cmp (CONS b l))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[strictly_sorted_by; LENGTH; GSYM ADD1; LT_SUC;
    CONJUNCT1 LT] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN
       REWRITE_TAC[EL; HD; TL; ONE] THEN
      REWRITE_TAC[LT_0];
      GEN_TAC THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `SUC i`) THEN
      ASM_REWRITE_TAC[EL; TL; LT_SUC]];
    STRIP_TAC THEN INDUCT_TAC THENL
     [ASM_REWRITE_TAC[EL; HD; TL; ONE]; ALL_TAC] THEN
    REWRITE_TAC[LT_SUC] THEN DISCH_TAC THEN
    ONCE_REWRITE_TAC[EL] THEN REWRITE_TAC[TL] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* a list strictly sorted by a transitive comparison: the head is below
   all the rest *)
let STRICTLY_SORTED_CONS = prove
 (`!(cmp:A->A->int) h t.
     (!x y z. cmp x y < &0 /\ cmp y z < &0 ==> cmp x z < &0)
     ==> (strictly_sorted_by cmp (CONS h t) <=>
          ALL (\x. cmp h x < &0) t /\ strictly_sorted_by cmp t)`,
  GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[STRICTLY_SORTED_BASIC; ALL] THEN
  GEN_TAC THEN EQ_TAC THEN SIMP_TAC[] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM ALL_MEM]) THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[]);;

(* compare_int is negative exactly below *)
let COMPARE_INT_NEG = prove
 (`!a b. compare_int a b < &0 <=> a < b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[compare_int; int_compare] THEN
  REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC);;

(* strictly increasing and strictly decreasing lists of integers *)
let SORTED_INT_CONS = prove
 (`!h t. (strictly_sorted_by compare_int (CONS h t) <=>
          ALL (\x. h < x) t /\ strictly_sorted_by compare_int t) /\
         (strictly_sorted_by (\a b. compare_int b a) (CONS h t) <=>
          ALL (\x. x < h) t /\
          strictly_sorted_by (\a b. compare_int b a) t)`,
  REPEAT GEN_TAC THEN CONJ_TAC THEN
  W(fun (_,w) -> MP_TAC(PART_MATCH (lhand o rand) STRICTLY_SORTED_CONS
    (lhand w))) THEN
  REWRITE_TAC[COMPARE_INT_NEG] THEN
  (ANTS_TAC THENL [INT_ARITH_TAC; SIMP_TAC[]]));;

(* a strictly decreasing nonempty list in [0, n) has at most n
   elements *)
let DECREASING_LENGTH_BOUND = prove
 (`!l n. strictly_sorted_by (\a b. compare_int b a) l /\
         ALL (\x. &0 <= x /\ x < n) l /\ ~(l = [])
         ==> &(LENGTH l) <= n`,
  LIST_INDUCT_TAC THEN
    REWRITE_TAC[NOT_CONS_NIL; SORTED_INT_CONS; ALL] THEN
  GEN_TAC THEN ASM_CASES_TAC `t:int list = []` THEN
  ASM_REWRITE_TAC[LENGTH; ALL; GSYM INT_OF_NUM_SUC] THENL
   [INT_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `h:int`) THEN
  ASM_REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN
  ANTS_TAC THENL [ALL_TAC; ASM_ARITH_TAC] THEN
  REPEAT(POP_ASSUM MP_TAC) THEN REWRITE_TAC[GSYM ALL_MEM] THEN
  MESON_TAC[]);;

let SUBSETS_OF_SIZE = prove
 (`!n k l. MEM l (subsets_of_size n k) <=>
           list_length l = k /\
           strictly_sorted_by (\a b. compare_int b a) l /\
           ALL (\x. &0 <= x /\ x < n) l`,
  SUBGOAL_THEN
   `!N n k l. n <= &N
              ==> (MEM l (subsets_of_size n k) <=>
                   list_length l = k /\
                   strictly_sorted_by (\a b. compare_int b a) l /\
                   ALL (\x. &0 <= x /\ x < n) l)`
   (fun th -> REPEAT GEN_TAC THEN MATCH_MP_TAC th THEN
              EXISTS_TAC `num_of_int (abs n)` THEN
              SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS] THEN
                INT_ARITH_TAC) THEN
  INDUCT_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[subsets_of_size] THEN
  (ASM_CASES_TAC `k = &0` THENL
   [ASM_REWRITE_TAC[MEM; list_length; INT_OF_NUM_EQ; LENGTH_EQ_NIL] THEN
    MESON_TAC[ALL; STRICTLY_SORTED_BASIC];
    ALL_TAC]) THEN
  (ASM_CASES_TAC `k < &0 \/ n < k` THENL
   [ASM_REWRITE_TAC[MEM; list_length] THEN
    ASM_CASES_TAC `l:int list = []` THENL
     [ASM_REWRITE_TAC[LENGTH] THEN ASM_ARITH_TAC; STRIP_TAC] THEN
    MP_TAC(SPECL [`l:int list`; `n:int`] DECREASING_LENGTH_BOUND) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC]) THEN
  ASM_REWRITE_TAC[] THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `n - &1 <= &N /\ &0 <= n - &1 /\ &1 <= k`
    STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `n <= &(SUC N)` THEN
     REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[MEM_APPEND; MEM_MAP] THEN
  FIRST_X_ASSUM(K ALL_TAC o SPECL [`n:int`; `k:int`; `l:int list`]) THEN
  MP_TAC(ISPEC `l:int list` list_CASES) THEN STRIP_TAC THENL
   [ASM_REWRITE_TAC[NOT_CONS_NIL; CONS_11; list_length; LENGTH] THEN
    ASM_ARITH_TAC;
    ASM_REWRITE_TAC[NOT_CONS_NIL; CONS_11; list_length; LENGTH]] THEN
  REWRITE_TAC[MESON[]
    `(?x:int list. P x /\ Q /\ t = x) <=> P t /\ Q`] THEN
  REWRITE_TAC[SORTED_INT_CONS; ALL; GSYM INT_OF_NUM_SUC;
    GSYM ALL_MEM] THEN
  ASM_CASES_TAC `h = n - &1` THEN ASM_REWRITE_TAC[INT_LT_REFL] THEN
  EQ_TAC THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  TRY ASM_ARITH_TAC THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `x:int`)) THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

(* sublists_of_length by recursion on the list *)
let SUBLISTS_OF_LENGTH_CLAUSES = prove
 (`(!k. sublists_of_length k [] = if k = &0 then [[]] else []) /\
   (!k v l. sublists_of_length k (CONS v l) =
            if k = &0 then [[]]
            else APPEND
                   (MAP (\s. CONS v s) (sublists_of_length (k - &1) l))
                   (sublists_of_length k l))`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [sublists_of_length] THEN
  CONV_TAC(ONCE_DEPTH_CONV MATCH_CONV) THEN REWRITE_TAC[]);;

let SUBLISTS_OF_LENGTH = prove
 (`!k l s. strictly_sorted_by compare_int l
           ==> (MEM s (sublists_of_length k l) <=>
                list_length s = k /\ strictly_sorted_by compare_int s /\
                ALL (\v. MEM v l) s)`,
  ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[SUBLISTS_OF_LENGTH_CLAUSES] THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[MEM; list_length; INT_OF_NUM_EQ;
      LENGTH_EQ_NIL] THENL
     [EQ_TAC THEN SIMP_TAC[STRICTLY_SORTED_BASIC; ALL];
      STRUCT_CASES_TAC(ISPEC `s:int list` list_CASES) THEN
      ASM_REWRITE_TAC[LENGTH; ALL] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SORTED_INT_CONS] THEN STRIP_TAC THEN
  COND_CASES_TAC THEN
  ASM_REWRITE_TAC[MEM; list_length; INT_OF_NUM_EQ; LENGTH_EQ_NIL] THENL
   [EQ_TAC THEN SIMP_TAC[STRICTLY_SORTED_BASIC; ALL]; ALL_TAC] THEN
  ASM_SIMP_TAC[MEM_APPEND; MEM_MAP; list_length] THEN
  STRUCT_CASES_TAC(ISPEC `s:int list` list_CASES) THENL
   [ASM_REWRITE_TAC[NOT_CONS_NIL; CONS_11; LENGTH] THEN ASM_ARITH_TAC;
    ASM_REWRITE_TAC[NOT_CONS_NIL; CONS_11; LENGTH]] THEN
  REWRITE_TAC[MESON[]
    `(?x:int list. P x /\ Q /\ t = x) <=> P t /\ Q`] THEN
  REWRITE_TAC[SORTED_INT_CONS; ALL; GSYM INT_OF_NUM_SUC; GSYM ALL_MEM;
    MEM] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM ALL_MEM]) THEN
  ASM_CASES_TAC `h':int = h` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `~MEM (h:int) t` ASSUME_TAC THENL
     [ASM_MESON_TAC[INT_LT_REFL]; ASM_REWRITE_TAC[]] THEN
    REWRITE_TAC[INT_ARITH `a = k - &1 <=> a + &1 = k`] THEN
    ASM_MESON_TAC[INT_LT_REFL];
    ASM_MESON_TAC[INT_LT_REFL; INT_LT_TRANS]]);;

(* a face of a list of vertices: a sublist, sorted if the list is, and
   one element shorter *)
let VERTICES_FACE_PROPERTIES = prove
 (`!l i. (!x. MEM x (vertices_face i l) ==> MEM x l) /\
         (strictly_sorted_by compare_int l
          ==> strictly_sorted_by compare_int (vertices_face i l)) /\
         (&0 <= i /\ i < &(LENGTH l)
          ==> &(LENGTH (vertices_face i l)) = &(LENGTH l) - &1)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[VERTICES_FACE_CLAUSES; MEM;
    LENGTH] THENL
   [INT_ARITH_TAC; ALL_TAC] THEN
  GEN_TAC THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[MEM; SORTED_INT_CONS; LENGTH; GSYM INT_OF_NUM_SUC] THENL
   [INT_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o SPEC `i - &1`) THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[];
    REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[];
    STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; INT_ARITH_TAC]]);;

(* increasing_bounded is sortedness with a bound *)
let INCREASING_BOUNDED_ALT = prove
 (`!l k. increasing_bounded k l <=>
         strictly_sorted_by compare_int l /\ ALL (\x. x <= k) l`,
  SUBGOAL_THEN
   `!l k a. increasing_bounded k (CONS a l) <=>
            strictly_sorted_by compare_int (CONS a l) /\
            ALL (\x. x <= k) (CONS a l)`
   (fun th -> LIST_INDUCT_TAC THEN
              REWRITE_TAC[th; increasing_bounded; STRICTLY_SORTED_BASIC;
                ALL]) THEN
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[increasing_bounded; STRICTLY_SORTED_BASIC; ALL;
    COMPARE_INT_NEG] THEN
  REPEAT GEN_TAC THEN EQ_TAC THEN SIMP_TAC[] THEN ARITH_TAC);;

(* increasing_vertices is sortedness with nonnegative elements below
   the bound *)
let INCREASING_VERTICES_ALT = prove
 (`!k l. increasing_vertices k l <=>
         strictly_sorted_by compare_int l /\
         ALL (\x. &0 <= x /\ x <= k) l`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[increasing_vertices; INCREASING_BOUNDED_ALT; ALL;
    NOT_CONS_NIL; HD; STRICTLY_SORTED_BASIC; SORTED_INT_CONS] THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN
  MESON_TAC[INT_ARITH `&0 <= h /\ h < x ==> &0 <= x`;
    INT_ARITH `h >= &0 <=> &0 <= h`]);;

(* a match on a simplex that tests for Vertices *)
let MATCH_VERTICES = prove
 (`!x (p:int list->bool).
     (match x with Vertices l -> p l | _ -> F) <=>
     ?l. x = Vertices l /\ p l`,
  GEN_TAC THEN
    MP_TAC(SPEC `x:simplex` (CONJUNCT1(cases "simplex"))) THEN
  STRIP_TAC THEN
  ASM_REWRITE_TAC[distinctness "simplex"; injectivity "simplex"] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN MESON_TAC[]);;

(* the parts of delta_set *)
let DELTA_SET_PARTS = prove
 (`!k. (!n x. simplicial_member (delta_set k) n x <=>
              ?l. x = Vertices l /\ n >= &0 /\ list_length l = n + &1 /\
                  increasing_vertices k l) /\
       base_point (delta_set k) = Vertices [&0] /\
       (!i n l. face (delta_set k) i n (Vertices l) =
                Absm (Dgop []) (Vertices (vertices_face i l)))`,
  REWRITE_TAC[delta_set; LET_DEF; LET_END_DEF; simplicial_set;
    simplicial_member; base_point; face; MATCH_VERTICES] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN REWRITE_TAC[]);;

(* a simplicial set of Vertices simplices with the faces of Delta, whose
   simplices are the lists of the right length with a property that
   faces keep, is valid *)
let VERTICES_SET_VALID = prove
 (`!X P. (!n x. simplicial_member X n x <=>
                ?l. x = Vertices l /\ n >= &0 /\
                    list_length l = n + &1 /\ P l) /\
         (!i n l. face X i n (Vertices l) =
                  Absm (Dgop []) (Vertices (vertices_face i l))) /\
         simplicial_member X (&0) (base_point X) /\
         (!l i. P l ==> P (vertices_face i l))
         ==> valid_simplicial_set X`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[VALID_SIMPLICIAL_SET_ALT] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
   [STRIP_TAC THEN ASM_ARITH_TAC;
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `l:int list`
      STRIP_ASSUME_TAC) STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[ABSTRACT_MEMBER_ABSM; degeneracy_valid;
      decreasing_nonnegative; degeneracy_length; list_length; LENGTH;
      INT_SUB_RZERO; injectivity "simplex"; UNWIND_THM1] THEN
    MP_TAC(SPECL [`l:int list`; `i:int`] VERTICES_FACE_PROPERTIES) THEN
    UNDISCH_TAC `list_length (l:int list) = n + &1` THEN
    REWRITE_TAC[list_length] THEN
    REPEAT STRIP_TAC THEN TRY(FIRST_X_ASSUM MATCH_MP_TAC) THEN
    ASM_REWRITE_TAC[] THEN TRY ASM_ARITH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ANTS_TAC THEN ASM_ARITH_TAC;
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `l:int list`
      STRIP_ASSUME_TAC) STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[ABSTRACT_FACE_NONDEGENERATE;
      injectivity "simplex"] THEN
    MATCH_MP_TAC VERTICES_FACE_FACE THEN ASM_ARITH_TAC]);;

(* the members of a reversed list *)
let MEM_REVERSE = prove
 (`!(l:A list) x. MEM x (REVERSE l) <=> MEM x l`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[REVERSE; MEM; MEM_APPEND] THEN
  MESON_TAC[]);;

(* sorted lists of integers as PAIRWISE *)
let SORTED_INT_PAIRWISE = prove
 (`!l. (strictly_sorted_by compare_int l <=> PAIRWISE (<) l) /\
       (strictly_sorted_by (\a b. compare_int b a) l <=>
        PAIRWISE (\a b. b < a) l)`,
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[STRICTLY_SORTED_BASIC; PAIRWISE; SORTED_INT_CONS] THEN
  REWRITE_TAC[ETA_AX]);;

(* the reverse of an increasing list is decreasing *)
let PAIRWISE_REVERSE_LT = prove
 (`!l. PAIRWISE (\a b. b < a) (REVERSE l) <=> PAIRWISE (<) l`,
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[REVERSE; PAIRWISE; PAIRWISE_APPEND; ALL; MEM;
    MEM_REVERSE; GSYM ALL_MEM] THEN
  MESON_TAC[]);;

(* the increasing vertex lists of Delta^k as reverses of the subsets *)
let DELTA_VERTEX_LISTS = prove
 (`!k n l. MEM (REVERSE l) (subsets_of_size (k + &1) (n + &1)) <=>
           list_length l = n + &1 /\ increasing_vertices k l`,
  REWRITE_TAC[SUBSETS_OF_SIZE; INCREASING_VERTICES_ALT; list_length;
    LENGTH_REVERSE; SORTED_INT_PAIRWISE; PAIRWISE_REVERSE_LT;
    GSYM ALL_MEM; MEM_REVERSE; INT_ARITH `x < k + &1 <=> x <= k`]);;

(* (c) the standard simplices and the simplicial complexes *)
let DELTA_SPACE = prove
 (`!k. &0 <= k
       ==> ?b. delta k = effective_space (delta_set k) b /\
               valid_simplicial_set (delta_set k) /\
               !n x. MEM x (b n) <=>
                     simplicial_member (delta_set k) n x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[delta] THEN
  EXISTS_TAC
   `\n. if n < &0 \/ n > k then []
        else sort_simplices (MAP (\l. Vertices l) (vertex_subsets k n))`
  THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC VERTICES_SET_VALID THEN
    EXISTS_TAC `increasing_vertices k` THEN
    REWRITE_TAC[DELTA_SET_PARTS; injectivity "simplex";
      UNWIND_THM1] THEN
    REWRITE_TAC[list_length; LENGTH; INCREASING_VERTICES_ALT; ALL;
      STRICTLY_SORTED_BASIC] THEN
    ASM_REWRITE_TAC[INT_LE_REFL; INT_ARITH `&0 >= &0`; INT_ADD_LID;
      INT_OF_NUM_EQ; ONE] THEN
    REPEAT GEN_TAC THEN
    MP_TAC(SPECL [`l:int list`; `i:int`] VERTICES_FACE_PROPERTIES) THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[DELTA_SET_PARTS] THEN
  COND_CASES_TAC THENL
   [REWRITE_TAC[MEM] THEN
    FIRST_X_ASSUM(DISJ_CASES_TAC) THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[GSYM DELTA_VERTEX_LISTS] THEN
    ONCE_REWRITE_TAC[subsets_of_size] THEN
    SUBGOAL_THEN `~(n + &1 = &0) /\ k + &1 < n + &1` STRIP_ASSUME_TAC
    THENL [ASM_ARITH_TAC; ASM_REWRITE_TAC[MEM]];
    ALL_TAC] THEN
  REWRITE_TAC[sort_simplices; vertex_subsets] THEN
  SIMP_TAC[LIST_SORT_UNIQ; TOTAL_ORDER_COMPARE_SIMPLEX] THEN
  REWRITE_TAC[MEM_MAP; GSYM DELTA_VERTEX_LISTS] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[DE_MORGAN_THM]) THEN
  ASM_REWRITE_TAC[INT_ARITH `n >= &0 <=> ~(n < &0)`] THEN
  MESON_TAC[REVERSE_REVERSE]);;

(* the parts of complex_set *)
let COMPLEX_SET_PARTS = prove
 (`!fs. (!n x. simplicial_member (complex_set fs) n x <=>
               ?l. x = Vertices l /\ n >= &0 /\
                   list_length l = n + &1 /\ complex_simplex fs l) /\

        (!v f gs. fs = CONS (CONS v f) gs
                  ==> base_point (complex_set fs) = Vertices [v]) /\
        (!i n l. face (complex_set fs) i n (Vertices l) =
                 Absm (Dgop []) (Vertices (vertices_face i l)))`,
  GEN_TAC THEN REWRITE_TAC[complex_set; LET_DEF; LET_END_DEF] THEN
  MP_TAC(ISPEC `fs:(int list)list` list_CASES) THEN STRIP_TAC THENL
   [ALL_TAC;
    MP_TAC(ISPEC `h:int list` list_CASES) THEN STRIP_TAC] THEN
  ASM_REWRITE_TAC[NOT_CONS_NIL; CONS_11] THEN
  REWRITE_TAC[simplicial_set; simplicial_member; base_point; face;
    MATCH_VERTICES] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN SIMP_TAC[]);;

(* a running maximum is at least its start and every element *)
let FOLD_MAX_BOUND = prove
 (`!l m. m <= list_fold_left int_max m l /\
         (!v. MEM v l ==> v <= list_fold_left int_max m l)`,
  LIST_INDUCT_TAC THEN
    REWRITE_TAC[list_fold_left; MEM; INT_LE_REFL] THEN
  GEN_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o SPEC `int_max m h`) THEN
  MP_TAC(SPECL [`m:int`; `h:int`] INT_MAX_MAX) THEN
  ASM_MESON_TAC[INT_LE_TRANS]);;

(* every vertex of a facet is at most largest_vertex *)
let LARGEST_VERTEX_BOUND = prove
 (`!fs f v. MEM f fs /\ MEM v f ==> v <= largest_vertex fs`,
  REWRITE_TAC[largest_vertex] THEN
  SUBGOAL_THEN
   `!fs m. m <= list_fold_left (\m f. list_fold_left int_max m f)
                  m fs /\
           (!f v. MEM f fs /\ MEM v f
                  ==> v <= list_fold_left
                             (\m f. list_fold_left int_max m f) m fs)`
   (fun th -> MESON_TAC[th]) THEN
  LIST_INDUCT_TAC THEN
    REWRITE_TAC[list_fold_left; MEM; INT_LE_REFL] THEN
  GEN_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    SPEC `list_fold_left int_max m h`) THEN
  MP_TAC(SPECL [`h:int list`; `m:int`] FOLD_MAX_BOUND) THEN
  ASM_MESON_TAC[INT_LE_TRANS]);;

(* the members of list_concat_map *)
let MEM_LIST_CONCAT_MAP = prove
 (`!(f:A->B list) l y.
     MEM y (list_concat_map f l) <=> ?x. MEM x l /\ MEM y (f x)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[list_concat_map; MEM; MEM_APPEND] THEN MESON_TAC[]);;

(* the facets of a valid list of facets are sorted lists of nonnegative
   vertices *)
let VALID_FACETS_FACET = prove
 (`!fs f. valid_facets fs /\ MEM f fs
          ==> strictly_sorted_by compare_int f /\ ALL (\v. &0 <= v) f`,
  REWRITE_TAC[valid_facets; INCREASING_VERTICES_ALT; GSYM ALL_MEM] THEN
  MESON_TAC[]);;

(* the faces of a simplex of a complex are simplices *)
let COMPLEX_SIMPLEX_FACE = prove
 (`!fs l i. complex_simplex fs l
            ==> complex_simplex fs (vertices_face i l)`,
  REWRITE_TAC[complex_simplex; INCREASING_VERTICES_ALT; GSYM ALL_MEM;
    GSYM EX_MEM] THEN
  MESON_TAC[VERTICES_FACE_PROPERTIES]);;

let COMPLEX_SPACE = prove
 (`!fs. valid_facets fs
        ==> complex_space fs = effective_space (complex_set fs)
              (\n. if n < &0 then []
                   else sort_simplices
                          (list_concat_map
                             (\f. MAP (\l. Vertices l)
                                    (sublists_of_length (n + &1) f))
                             fs)) /\
            valid_simplicial_set (complex_set fs) /\
            !n x. MEM x (if n < &0 then []
                         else sort_simplices
                                (list_concat_map
                                   (\f. MAP (\l. Vertices l)
                                      (sublists_of_length (n + &1) f))
                                   fs)) <=>
                  simplicial_member (complex_set fs) n x`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[complex_space] THEN
    CONJ_TAC THENL
   [MATCH_MP_TAC VERTICES_SET_VALID THEN
    EXISTS_TAC `complex_simplex fs` THEN
    REWRITE_TAC[COMPLEX_SET_PARTS; COMPLEX_SIMPLEX_FACE] THEN
    UNDISCH_TAC `valid_facets fs` THEN
    MP_TAC(ISPEC `fs:(int list)list` list_CASES) THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[valid_facets; NOT_CONS_NIL; ALL] THEN
    MP_TAC(ISPEC `h:int list` list_CASES) THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[NOT_CONS_NIL] THEN STRIP_TAC THEN
    SUBGOAL_THEN `base_point (complex_set (CONS (CONS h' t') t)) =
                  Vertices [h']` SUBST1_TAC THENL
     [MESON_TAC[COMPLEX_SET_PARTS]; ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_SET_PARTS; injectivity "simplex";
      UNWIND_THM1] THEN
    REWRITE_TAC[list_length; LENGTH; INT_OF_NUM_EQ; ONE;
      INT_ADD_LID] THEN
    REWRITE_TAC[INT_ARITH `&0 >= &0`; complex_simplex] THEN
    REWRITE_TAC[INCREASING_VERTICES_ALT; STRICTLY_SORTED_BASIC; ALL; EX;
      MEM] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[INCREASING_VERTICES_ALT; ALL]) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LARGEST_VERTEX_BOUND THEN
    EXISTS_TAC `CONS (h':int) t'` THEN REWRITE_TAC[MEM];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[COMPLEX_SET_PARTS] THEN
  COND_CASES_TAC THEN
  ASM_REWRITE_TAC[MEM; INT_ARITH `n >= &0 <=> ~(n < &0)`] THEN
  REWRITE_TAC[sort_simplices] THEN
  SIMP_TAC[LIST_SORT_UNIQ; TOTAL_ORDER_COMPARE_SIMPLEX] THEN
  REWRITE_TAC[MEM_LIST_CONCAT_MAP; MEM_MAP] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `f:int list` (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `s:int list` STRIP_ASSUME_TAC))) THEN
    EXISTS_TAC `s:int list` THEN
    MP_TAC(SPECL [`fs:(int list)list`; `f:int list`]
      VALID_FACETS_FACET) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`n + &1`; `f:int list`; `s:int list`]
      SUBLISTS_OF_LENGTH) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[complex_simplex; INCREASING_VERTICES_ALT] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM ALL_MEM]) THEN
    REWRITE_TAC[GSYM ALL_MEM; GSYM EX_MEM] THEN
    ASM_MESON_TAC[LARGEST_VERTEX_BOUND];
    DISCH_THEN(X_CHOOSE_THEN `l:int list` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC `complex_simplex fs l` THEN
    REWRITE_TAC[complex_simplex; INCREASING_VERTICES_ALT;
      GSYM EX_MEM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
      (X_CHOOSE_THEN `f:int list` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `f:int list` THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `l:int list` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`fs:(int list)list`; `f:int list`]
      VALID_FACETS_FACET) THEN
    ASM_SIMP_TAC[SUBLISTS_OF_LENGTH]]);;

(* the homology computed for a valid table *)
let FINITE_SPACE_HOMOLOGY = prove
 (`!t n. valid_table t
         ==> group_of (space_homology (finite_space t) n)
             isomorphic_group
             simplicial_homology (space_simplicial_set (finite_space t))
               n`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[finite_space; effective_space; space_simplicial_set] THEN
  REWRITE_TAC[GSYM effective_space] THEN
  MATCH_MP_TAC TERZO_EFFECTIVE_SPACE_HOMOLOGY THEN
  ASM_SIMP_TAC[FINITE_SIMPLICIAL_SET]);;

(* so the homology computed for these spaces is their simplicial
   homology *)
let TERZO_FINITE_SPACE_HOMOLOGY = prove
 (`(!t n. valid_table t
          ==> group_of (space_homology (finite_space t) n)
              isomorphic_group
              simplicial_homology (finite_simplicial_set t) n) /\
   (!k n. &1 <= k
          ==> group_of (space_homology (sphere k) n)
              isomorphic_group
              simplicial_homology (space_simplicial_set (sphere k))
                n) /\
   (!m k n. &2 <= k /\ &1 <= m /\ &2 * m <= k + &2
            ==> group_of (space_homology (moore m k) n)
                isomorphic_group
                simplicial_homology (space_simplicial_set (moore m k))
                  n) /\
   (!k n. &0 <= k
          ==> group_of (space_homology (delta k) n)
              isomorphic_group
              simplicial_homology (delta_set k) n) /\
   (!fs n. valid_facets fs
           ==> group_of (space_homology (complex_space fs) n)
               isomorphic_group
               simplicial_homology (complex_set fs) n)`,
  REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THENL
   [MP_TAC(SPECL [`t:(int#string#abstract_simplex list)list`; `n:int`]
      FINITE_SPACE_HOMOLOGY) THEN
    ASM_REWRITE_TAC[finite_space; effective_space;
      space_simplicial_set];
    FIRST_ASSUM(X_CHOOSE_THEN `t:(int#string#abstract_simplex list)list`
      STRIP_ASSUME_TAC o MATCH_MP SPHERE_TABLE) THEN
    ASM_SIMP_TAC[FINITE_SPACE_HOMOLOGY];
    MP_TAC(SPECL [`m:int`; `k:int`] MOORE_TABLE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[FINITE_SPACE_HOMOLOGY];
    FIRST_ASSUM(X_CHOOSE_THEN `b:int->simplex list`
      STRIP_ASSUME_TAC o MATCH_MP DELTA_SPACE) THEN
    ASM_SIMP_TAC[TERZO_EFFECTIVE_SPACE_HOMOLOGY];
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP COMPLEX_SPACE) THEN
    ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC TERZO_EFFECTIVE_SPACE_HOMOLOGY THEN
    ASM_REWRITE_TAC[]]);;
