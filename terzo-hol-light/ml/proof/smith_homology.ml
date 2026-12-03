(* ========================================================================= *)
(* The homology of an effective complex (blueprint: Definition "The group   *)
(* of an abelian_group", Lemmas "Positions in a basis", "The matrix of a    *)
(* differential", Theorem TERZO_COMPLEX_HOMOLOGY).                           *)
(* ========================================================================= *)

needs "proof/invariant.ml";;

type_invention_error := true;;
prioritize_int ();;

(* the group Z^r + Z/t1 + ... + Z/tk of Ab r [t1; ...; tk] *)
let group_of = new_recursive_definition abelian_group_RECURSION
  `group_of (Ab r ts) =
     product_group {i | i < num_of_int r + LENGTH ts}
       (\i. integer_mod_group
              (if i < num_of_int r then (0:num)
               else num_of_int (EL (i - num_of_int r) ts)))`;;

(* a value in normal form: r >= 0 and 1 < t1 | t2 | ... *)
let normal_abelian_group = new_recursive_definition
  abelian_group_RECURSION
  `normal_abelian_group (Ab r ts) <=> &0 <= r /\ divisor_chain ts`;;

(* the position of a generator in a list (the length if it does not
   occur) *)
let generator_position = new_recursive_definition list_RECURSION
  `(generator_position (g:generator) [] = &0) /\
   (generator_position g (CONS h bs) =
      if h = g then &0 else generator_position g bs + &1)`;;

(* the group of a normal value: Z^r times the cyclic factors *)
let GROUP_OF_PROD = prove
 (`!r ts. &0 <= r
          ==> group_of (Ab r ts) isomorphic_group
              prod_group (free_power (num_of_int r))
                (cyclic_product ts)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
    REWRITE_TAC[group_of; cyclic_product] THEN
  ABBREV_TAC `R = num_of_int r` THEN
  SUBGOAL_THEN
   `{i:num | i < R + LENGTH (ts:int list)} =
    {i | i < R} UNION IMAGE (\i. R + i) {i | i < LENGTH ts}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNION; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN EQ_TAC THENL
     [DISCH_TAC THEN ASM_CASES_TAC `i < R:num` THEN
      ASM_REWRITE_TAC[] THEN EXISTS_TAC `i - R:num` THEN ASM_ARITH_TAC;
      STRIP_TAC THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand)
    ISOMORPHIC_PRODUCT_GROUP_DISJOINT_UNION o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; IN_IMAGE; IN_ELIM_THM;
      NOT_IN_EMPTY] THEN ARITH_TAC;
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ] ISOMORPHIC_GROUP_TRANS))] THEN
  MATCH_MP_TAC ISOMORPHIC_GROUP_PROD_GROUPS THEN CONJ_TAC THENL
   [TRANS_TAC ISOMORPHIC_GROUP_TRANS
     `product_group {i | i < R} (\i:num. integer_group)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC PRODUCT_GROUP_CONG THEN
      SIMP_TAC[IN_ELIM_THM; integer_mod_group];
      ONCE_REWRITE_TAC[ISOMORPHIC_GROUP_SYM] THEN
      REWRITE_TAC[FREE_POWER_PRODUCT]];
    ALL_TAC] THEN
  TRANS_TAC ISOMORPHIC_GROUP_TRANS
    `product_group {i | i < LENGTH (ts:int list)}
       ((\i. integer_mod_group
              (if i < R then 0 else num_of_int (EL (i - R) ts))) o
        (\i. R + i))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PRODUCT_GROUP_REINDEX THEN
    REWRITE_TAC[BIJ; INJ; SURJ; IN_IMAGE; EQ_ADD_LCANCEL] THEN
      MESON_TAC[];
    MATCH_MP_TAC PRODUCT_GROUP_CONG THEN
    REWRITE_TAC[o_THM; ARITH_RULE `~(a + i < a:num)`; ADD_SUB2]]);;

(* renaming the generators along a bijection p : s -> t (with inverse
   q) is an isomorphism of the free abelian groups *)
let FRAG_RENAME_ISOMORPHISM = prove
 (`!(p:A->B) q s t.
     (!x. x IN s ==> p x IN t /\ q (p x) = x) /\
     (!y. y IN t ==> q y IN s /\ p (q y) = y)
     ==> group_isomorphism (free_abelian_group s,free_abelian_group t)
           (frag_extend (\x. frag_of (p x)))`,
  let supp = prove
   (`!(f:C->D frag) c u.
       (!x. x IN frag_support c ==> frag_support (f x) SUBSET u)
       ==> frag_support (frag_extend f c) SUBSET u`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`f:C->D frag`;
      `c:C frag`] FRAG_SUPPORT_FRAG_EXTEND) THEN
    REWRITE_TAC[UNIONS_GSPEC] THEN ASM SET_TAC[])
  and comp = prove
   (`!(f:D->E frag) (g:C->D) c.
       frag_extend f (frag_extend (\x. frag_of (g x)) c) =
       frag_extend (\x. f (g x)) c`,
    REPEAT GEN_TAC THEN
    MP_TAC(ISPECL [`f:D->E frag`; `g:C->D`; `c:C frag`]
      FRAG_EXTEND_COMPOSE) THEN
    REWRITE_TAC[o_DEF]) in
  REPEAT STRIP_TAC THEN REWRITE_TAC[group_isomorphism] THEN
  EXISTS_TAC `frag_extend (\y. frag_of ((q:B->A) y))` THEN
  REWRITE_TAC[group_isomorphisms; group_homomorphism;
    FREE_ABELIAN_GROUP;
    FRAG_EXTEND_0; FRAG_EXTEND_NEG; FRAG_EXTEND_ADD] THEN
  ONCE_REWRITE_TAC[SUBSET] THEN
  REWRITE_TAC[FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  FIRST
   [MATCH_MP_TAC supp THEN REWRITE_TAC[FRAG_SUPPORT_OF] THEN
     ASM SET_TAC[];
    REWRITE_TAC[comp] THEN
      GEN_REWRITE_TAC RAND_CONV [FRAG_EXPANSION] THEN
    MATCH_MP_TAC FRAG_EXTEND_EQ THEN ASM SET_TAC[]]);;

(* the head of a strictly increasing list of generators does not occur in
   its tail *)
let STRICTLY_INCREASING_NOT_MEM = prove
 (`!t x. strictly_increasing t /\
         (~(t = []) ==> compare_generator x (HD t) < &0)
         ==> ~MEM x t`,
  MP_TAC(REWRITE_RULE[total_order_by]
    (CONJUNCT1 TOTAL_ORDER_COMPARE_GENERATOR)) THEN STRIP_TAC THEN
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[MEM; NOT_CONS_NIL; HD; strictly_increasing;
    STRICTLY_SORTED_CONS_HD] THEN
  REPEAT STRIP_TAC THENL
   [ASM_MESON_TAC[INT_LT_REFL];
    FIRST_X_ASSUM(MP_TAC o SPEC `x:generator` o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `strictly_increasing`))
      (concl th))) THEN
    ASM_REWRITE_TAC[strictly_increasing] THEN ASM_MESON_TAC[]]);;

(* the position of a generator of a list is a valid index of it *)
let GENERATOR_POSITION_MEM = prove
 (`!bs g. MEM g bs
          ==> &0 <= generator_position g bs /\
              generator_position g bs < list_length bs /\
              EL (num_of_int (generator_position g bs)) bs = g`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MEM; generator_position; list_length;
    LENGTH] THEN
  GEN_TAC THEN ASM_CASES_TAC `h:generator = g` THEN
  ASM_REWRITE_TAC[NUM_OF_INT_OF_NUM; EL; HD; INT_LE_REFL; INT_OF_NUM_LT;
    LT_0] THEN
  DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `g:generator`) THEN
  ASM_REWRITE_TAC[list_length] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `k:num` SUBST_ALL_TAC o
    REWRITE_RULE[GSYM INT_OF_NUM_EXISTS]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[NUM_OF_INT_OF_NUM; INT_OF_NUM_LT]) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_ADD; NUM_OF_INT_OF_NUM; INT_OF_NUM_LT;
    INT_POS; GSYM ADD1; EL; TL; LT_SUC]);;

(* in a strictly increasing list, the element at index i has position i *)
let GENERATOR_POSITION_EL = prove
 (`!bs i. strictly_increasing bs /\ i < LENGTH bs
          ==> generator_position (EL i bs) bs = &i`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; CONJUNCT1 LT] THEN
  INDUCT_TAC THEN REWRITE_TAC[EL; HD; TL; generator_position;
    LT_SUC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `strictly_increasing t /\ ~MEM (h:generator) t`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `strictly_increasing (CONS h t)` THEN
    REWRITE_TAC[strictly_increasing; STRICTLY_SORTED_CONS_HD] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC STRICTLY_INCREASING_NOT_MEM THEN
    ASM_REWRITE_TAC[strictly_increasing];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(h = EL i (t:generator list))` (fun th ->
    REWRITE_TAC[th])
  THENL [ASM_MESON_TAC[MEM_EL]; ALL_TAC] THEN
  ASM_SIMP_TAC[INT_OF_NUM_ADD; ADD1]);;

(* Lemma "Positions in a basis" *)
let GENERATOR_POSITIONS = prove
 (`!bs. strictly_increasing bs
        ==> group_isomorphism
              (free_abelian_group (set_of_list bs),
               free_abelian_group {j | &0 <= j /\ j < list_length bs})
              (frag_extend (\g. frag_of (generator_position g bs)))`,
  GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC FRAG_RENAME_ISOMORPHISM THEN
  EXISTS_TAC `\j. EL (num_of_int j) (bs:generator list)` THEN
  REWRITE_TAC[IN_SET_OF_LIST; IN_ELIM_THM] THEN
  SIMP_TAC[GENERATOR_POSITION_MEM] THEN
  X_GEN_TAC `j:int` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `k:num` SUBST_ALL_TAC o
    REWRITE_RULE[GSYM INT_OF_NUM_EXISTS]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[list_length; INT_OF_NUM_LT]) THEN
  ASM_SIMP_TAC[NUM_OF_INT_OF_NUM; GENERATOR_POSITION_EL; MEM_EL]);;

(* for a total order, the head of a strictly sorted list is below all
   the other elements (as STRICTLY_SORTED_BY_MEM of proof/basics.ml,
   which the session pB does not have) *)
let SORTED_HEAD_BELOW = prove
 (`!(cmp:A->A->int) l x.
     total_order_by cmp /\ strictly_sorted_by cmp (CONS x l)
     ==> !y. MEM y l ==> cmp x y < &0`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[MEM; STRICTLY_SORTED_CONS_HD; NOT_CONS_NIL; HD] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!y. MEM y t
    ==> (cmp:A->A->int) h y < &0` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN
     ASM_REWRITE_TAC[STRICTLY_SORTED_CONS_HD];
    ALL_TAC] THEN
  GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[total_order_by]) THEN ASM_MESON_TAC[]);;

(* the row of a term list over a strictly increasing basis, from the
   position p on: a valid row with columns at least p, whose vector is
   the chain with each generator moved to p plus its position *)
let TERMS_ROW_GENERAL = prove
 (`!bs l p. strictly_increasing bs /\ valid_terms l /\
            ALL (\t. MEM (SND t) bs) l
            ==> valid_row (terms_row l bs p) /\
                ALL (\e. p <= FST e) (terms_row l bs p) /\
                row_frag (terms_row l bs p) =
                frag_extend (\g. frag_of (p + generator_position g bs))
                  (terms_chain l)`,
  MP_TAC(CONJUNCT1 TOTAL_ORDER_COMPARE_GENERATOR) THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[total_order_by]) THEN
  LIST_INDUCT_TAC THEN GEN_TAC THEN
  (MP_TAC(ISPEC `l:(int#generator)list` list_CASES) THEN
   STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
    [REWRITE_TAC[terms_row; terms_chain; FRAG_EXTEND_0;
      row_frag; ALL] THEN
     REWRITE_TAC[valid_row; MAP; strictly_sorted_by; LENGTH; ALL] THEN
     ARITH_TAC;
     ALL_TAC]) THEN
  MP_TAC(ISPEC `h':int#generator` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:int` (X_CHOOSE_THEN `g:generator`
    SUBST_ALL_TAC)) THEN
  X_GEN_TAC `p:int` THEN REWRITE_TAC[ALL; MEM; SND] THEN
  REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `strictly_increasing (t:generator list) /\
                (!y. MEM y t ==> compare_generator h y < &0)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `strictly_increasing (CONS h t)` THEN
    REWRITE_TAC[strictly_increasing] THEN
    MESON_TAC[SORTED_HEAD_BELOW; STRICTLY_SORTED_CONS_HD;
      TOTAL_ORDER_COMPARE_GENERATOR];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(a = &0) /\ valid_terms (t':(int#generator)list) /\
                (!y. MEM (y:generator) (MAP SND
                  (t':(int#generator)list))
                  ==> compare_generator g y < &0)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `valid_terms (CONS (a,g) t')` THEN
    REWRITE_TAC[valid_terms; MAP; ALL] THEN
    MESON_TAC[SORTED_HEAD_BELOW; STRICTLY_SORTED_CONS_HD;
      TOTAL_ORDER_COMPARE_GENERATOR];
    ALL_TAC] THEN
  MP_TAC(SPEC `t':(int#generator)list` VALID_TERMS_CHAIN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  REWRITE_TAC[terms_row; LET_DEF; LET_END_DEF] THEN
  REWRITE_TAC[terms_chain; FRAG_EXTEND_ADD; FRAG_EXTEND_CMUL;
    FRAG_EXTEND_OF] THEN
  SUBGOAL_THEN
   `!x. MEM (x:generator) (MAP SND (t':(int#generator)list)) /\ ~(x = h)
        ==> generator_position x (CONS h t) =
            generator_position x t + &1`
  ASSUME_TAC THENL
   [REWRITE_TAC[generator_position] THEN MESON_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `compare_generator g h = &0` THEN
    ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `g:generator = h` SUBST_ALL_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!x. MEM (x:generator) (MAP SND
      (t':(int#generator)list)) ==> ~(x = h)` ASSUME_TAC THENL
     [ASM_MESON_TAC[INT_LT_REFL]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`t':(int#generator)list`; `p + &1`] o
      check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `valid_terms`)) (concl th))) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `ALL (\t'. SND t' = h \/ MEM (SND t') t)
        (t':(int#generator)list)` THEN
      REWRITE_TAC[GSYM ALL_MEM] THEN
      UNDISCH_TAC `!x. MEM (x:generator) (MAP SND
        (t':(int#generator)list)) ==> ~(x = h)` THEN
      REWRITE_TAC[MEM_MAP] THEN MESON_TAC[];
      STRIP_TAC] THEN
    ASM_REWRITE_TAC[VALID_ROW_CONS; ALL; row_frag; INT_LE_REFL] THEN
    REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `ALL (\e. p + &1 <= FST e) (terms_row t' t (p + &1))`
      THEN MATCH_MP_TAC MONO_ALL THEN INT_ARITH_TAC;
      UNDISCH_TAC `ALL (\e. p + &1 <= FST e) (terms_row t' t (p + &1))`
      THEN MATCH_MP_TAC MONO_ALL THEN INT_ARITH_TAC;
      REWRITE_TAC[generator_position; INT_ADD_RID] THEN AP_TERM_TAC THEN
      MATCH_MP_TAC FRAG_EXTEND_EQ THEN
      ASM_SIMP_TAC[IN_SET_OF_LIST; INT_ADD_ASSOC] THEN
      REPEAT STRIP_TAC THEN AP_TERM_TAC THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  COND_CASES_TAC THENL
   [ALL_TAC;
    SUBGOAL_THEN `F` CONTR_TAC THEN
    SUBGOAL_THEN `~(g:generator = h)` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `MEM (g:generator) t` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_MESON_TAC[]] THEN
  SUBGOAL_THEN `compare_generator h g < &0` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(h:generator = g) /\
                (!x. MEM (x:generator) (MAP SND
                  (t':(int#generator)list))
                     ==> ~(x = h))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[INT_LT_REFL]; ALL_TAC] THEN
    X_GEN_TAC `x:generator` THEN DISCH_TAC THEN
    SUBGOAL_THEN `compare_generator h x < &0` MP_TAC THENL
     [ASM_MESON_TAC[]; ASM_MESON_TAC[INT_LT_REFL]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`CONS (a:int,g:generator) t'`;
    `p + &1`] o
    check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `valid_terms`)) (concl th))) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALL; SND] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `ALL (\t'. SND t' = h \/ MEM (SND t') t)
        (t':(int#generator)list)` THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN
    UNDISCH_TAC `!x. MEM (x:generator) (MAP SND
      (t':(int#generator)list))
                     ==> ~(x = h)` THEN
    REWRITE_TAC[MEM_MAP] THEN MESON_TAC[];
    STRIP_TAC] THEN
  ASM_REWRITE_TAC[terms_chain; FRAG_EXTEND_ADD; FRAG_EXTEND_CMUL;
    FRAG_EXTEND_OF] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `ALL (\e. p + &1 <= FST e)
      (terms_row (CONS (a,g) t') t (p + &1))` THEN
    MATCH_MP_TAC MONO_ALL THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  BINOP_TAC THENL
   [ASM_REWRITE_TAC[generator_position] THEN AP_TERM_TAC THEN
    AP_TERM_TAC THEN INT_ARITH_TAC;
    MATCH_MP_TAC FRAG_EXTEND_EQ THEN
    ASM_SIMP_TAC[IN_SET_OF_LIST] THEN
    REPEAT STRIP_TAC THEN AP_TERM_TAC THEN INT_ARITH_TAC]);;

let TERMS_ROW = prove
 (`!bs l. strictly_increasing bs /\ valid_terms l /\
          ALL (\t. MEM (SND t) bs) l
          ==> valid_row (terms_row l bs (&0)) /\
              row_frag (terms_row l bs (&0)) =
              frag_extend (\g. frag_of (generator_position g bs))
                (terms_chain l)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`bs:generator list`; `l:(int#generator)list`; `&0:int`]
    TERMS_ROW_GENERAL) THEN
  ASM_REWRITE_TAC[INT_ADD_LID] THEN MESON_TAC[]);;

(* the two parts of the group complex of a chain complex (as
   FST_COMPLEX_OF and SND_COMPLEX_OF of proof/complexes.ml, which the
   session pB does not have) *)
let COMPLEX_OF_PARTS = prove
 (`!c n. FST (complex_of c) n =
         free_abelian_group {g | complex_member c n g} /\
         SND (complex_of c) n =
         frag_extend (\g. chain_of (differential c n g))`,
  MATCH_MP_TAC chain_complex_INDUCT THEN
  REWRITE_TAC[complex_of; complex_member; differential] THEN
  REWRITE_TAC[ETA_AX]);;

(* a free abelian group is generated by its generators *)
let FREE_ABELIAN_GENERATED_CARRIER = prove
 (`!s:A->bool.
     group_carrier (subgroup_generated (free_abelian_group s)
                      (IMAGE frag_of s)) =
     group_carrier (free_abelian_group s)`,
  GEN_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
  REWRITE_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET] THEN
  REWRITE_TAC[SUBSET] THEN MATCH_MP_TAC FREE_ABELIAN_GROUP_INDUCT THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`free_abelian_group (s:A->bool)`; `IMAGE frag_of
      (s:A->bool)`] GROUP_ID_SUBGROUP) THEN
    REWRITE_TAC[FREE_ABELIAN_GROUP];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`subgroup_generated (free_abelian_group (s:A->bool))
      (IMAGE frag_of s)`; `x:A frag`; `y:A frag`] GROUP_DIV) THEN
    ASM_REWRITE_TAC[group_div; CONJUNCT2 SUBGROUP_GENERATED;
      FREE_ABELIAN_GROUP] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    CONV_TAC FRAG_MODULE;
    REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBGROUP_GENERATED_INC THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE;
      FRAG_OF_IN_FREE_ABELIAN_GROUP] THEN
    ASM SET_TAC[]]);;

(* the row of the differential of a basis element: a valid row over the
   positions of the basis of C_(n-1), whose vector is the image of the
   chain of the differential under the positions *)
let DIFFERENTIAL_ROW = prove
 (`!c b n g.
     valid_effective (Eff c b) /\ MEM g (b n)
     ==> valid_row (terms_row (combination_terms (differential c n g))
                      (b (n - &1)) (&0)) /\
         ALL (\e. FST e IN {j | &0 <= j
           /\ j < list_length (b (n - &1))})
           (terms_row (combination_terms (differential c n g))
              (b (n - &1)) (&0)) /\
         row_frag (terms_row (combination_terms (differential c n g))
                     (b (n - &1)) (&0)) =
         frag_extend (\g. frag_of (generator_position g (b (n - &1))))
           (chain_of (differential c n g)) /\
         chain_of (differential c n g) IN
         group_carrier (free_abelian_group (set_of_list (b (n - &1))))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[valid_effective] THEN STRIP_TAC THEN
  SUBGOAL_THEN `combination_in (complex_member c) (n - &1)
                  (differential c n g)` MP_TAC THENL
   [MP_TAC(ISPEC `c:chain_complex` (cases "chain_complex")) THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`m:int->generator->bool`;
      `d:int->generator->combination`] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[valid_complex; complex_member]) THEN
    SUBGOAL_THEN `complex_member (Chcm m d) = m` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; complex_member]; ALL_TAC] THEN
    REWRITE_TAC[differential] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `differential c n g` (cases "combination")) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`k:int`; `l:(int#generator)list`] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[combination_in; combination_terms; chain_of] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ALL (\t. MEM (SND t) ((b:int->generator list) (n - &1)))
                (l:(int#generator)list)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`(b:int->generator list) (n - &1)`;
    `l:(int#generator)list`] TERMS_ROW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `terms_chain l IN
    group_carrier (free_abelian_group (set_of_list
      ((b:int->generator list) (n - &1))))`
  ASSUME_TAC THENL
   [MP_TAC(SPEC `l:(int#generator)list` VALID_TERMS_CHAIN) THEN
    ASM_REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    UNDISCH_TAC `ALL (\t. MEM (SND t) ((b:int->generator
      list) (n - &1)))
                (l:(int#generator)list)` THEN
    REWRITE_TAC[SUBSET; IN_SET_OF_LIST; MEM_MAP; GSYM ALL_MEM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ROW_COLUMNS_SUPPORT THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `(b:int->generator list) (n - &1)`
    GENERATOR_POSITIONS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `terms_chain l` o CONJUNCT1 o
    REWRITE_RULE[group_homomorphism; SUBSET; FORALL_IN_IMAGE] o
    MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM]);;

(* Lemma "The matrix of a differential" *)
let DIFFERENTIAL_MATRIX = prove
 (`!c b n.
     valid_effective (Eff c b)
     ==> rows_over {j | &0 <= j /\ j < list_length (b (n - &1))}
           (matrix_rows (differential_matrix (Eff c b) n)) /\
         row_space (matrix_rows (differential_matrix (Eff c b) n)) =
         IMAGE (frag_extend (\g. frag_of (generator_position g
                                            (b (n - &1)))))
           (group_image (FST (complex_of c) n,FST (complex_of c) (n - &1))
              (SND (complex_of c) n))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[differential_matrix; LET_DEF; LET_END_DEF; basis;
    effective_complex; matrix_rows] THEN
  ABBREV_TAC `J = {j | &0 <= j /\ j < list_length
                      ((b:int->generator list) (n - &1))}` THEN
  ABBREV_TAC `phi = frag_extend (\g. frag_of (generator_position g
                      ((b:int->generator list) (n - &1))))` THEN
  ABBREV_TAC `rowf = \g. terms_row (combination_terms
    (differential c n g))
                      ((b:int->generator list) (n - &1)) (&0)` THEN
  SUBGOAL_THEN
   `!g. MEM g ((b:int->generator list) n)
        ==> valid_row (rowf g) /\ ALL (\e. FST e IN J) (rowf g) /\
            row_frag (rowf g) = phi (chain_of (differential c n g))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    MAP_EVERY EXPAND_TAC ["rowf"; "phi"; "J"] THEN
    ASM_SIMP_TAC[DIFFERENTIAL_ROW];
    ALL_TAC] THEN
  SUBGOAL_THEN `rows_over J (MAP (rowf:generator->(int#int)list)
                  ((b:int->generator list) n))` ASSUME_TAC THENL
   [REWRITE_TAC[rows_over; ALL_MAP; o_DEF] THEN
    ONCE_REWRITE_TAC[GSYM ALL_MEM] THEN REWRITE_TAC[] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`J:int->bool`;
    `MAP (rowf:generator->(int#int)list) ((b:int->generator list) n)`]
    ROW_SPACE_OVER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `!k. group_homomorphism
                  (FST (complex_of c) k,FST (complex_of c) (k - &1))
                  (SND (complex_of c) k)` MP_TAC THENL
   [MP_TAC(SPEC `c:chain_complex` GROUP_COMPLEX_COMPLEX_OF) THEN
    ANTS_TAC THENL
     [ASM_MESON_TAC[valid_effective]; ALL_TAC] THEN
    MP_TAC(ISPEC `complex_of c` PAIR_SURJECTIVE) THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`C:int->((generator)frag)group`;
      `d:int->generator frag->generator frag`] THEN
    DISCH_THEN SUBST1_TAC THEN SIMP_TAC[group_complex];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `n:int`) THEN
  SUBGOAL_THEN `!k. {g | complex_member c k g} =
                    set_of_list ((b:int->generator list) k)`
  (fun th -> REWRITE_TAC[COMPLEX_OF_PARTS; th; group_image]) THENL
   [UNDISCH_TAC `valid_effective (Eff c b)` THEN
    REWRITE_TAC[valid_effective; EXTENSION; IN_ELIM_THM;
      IN_SET_OF_LIST] THEN MESON_TAC[];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `group_homomorphism
    (free_abelian_group (set_of_list ((b:int->generator list)
      (n - &1))),
     free_abelian_group (J:int->bool))
    (phi:generator frag->int frag)` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["phi"; "J"] THEN
    MATCH_MP_TAC GROUP_ISOMORPHISM_IMP_HOMOMORPHISM THEN
    MATCH_MP_TAC GENERATOR_POSITIONS THEN
    ASM_MESON_TAC[valid_effective];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM IMAGE_o] THEN
  GEN_REWRITE_TAC (RAND_CONV o RAND_CONV)
    [GSYM FREE_ABELIAN_GENERATED_CARRIER] THEN
  W(fun (_,w) -> let f = lhand(rand w) in
    MP_TAC(ISPECL [`free_abelian_group (set_of_list
       ((b:int->generator list) n))`; `free_abelian_group
         (J:int->bool)`;
       f; `IMAGE frag_of (set_of_list ((b:int->generator list) n))`]
       SUBGROUP_GENERATED_BY_HOMOMORPHIC_IMAGE)) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN ASM_MESON_TAC[];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE;
        FRAG_OF_IN_FREE_ABELIAN_GROUP]];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM; MEM_MAP; IN_SET_OF_LIST;
    o_THM; FRAG_EXTEND_OF] THEN
  X_GEN_TAC `y:int frag` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `r:(int#int)list` (CONJUNCTS_THEN2
      (X_CHOOSE_THEN `x:generator` STRIP_ASSUME_TAC) SUBST1_TAC)) THEN
    EXISTS_TAC `frag_of (x:generator)` THEN
    ASM_SIMP_TAC[FRAG_EXTEND_OF] THEN
    EXISTS_TAC `x:generator` THEN ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `z:generator frag` (CONJUNCTS_THEN2
      SUBST1_TAC (X_CHOOSE_THEN `x:generator` STRIP_ASSUME_TAC))) THEN
    ASM_REWRITE_TAC[FRAG_EXTEND_OF] THEN
    EXISTS_TAC `(rowf:generator->(int#int)list) x` THEN
    ASM_SIMP_TAC[] THEN EXISTS_TAC `x:generator` THEN
      ASM_REWRITE_TAC[]]);;

(* for subgroups b of z of an abelian group G with G/z free,
   G/b is (z/b) times G/z *)
let QUOTIENT_SPLIT_FREE = prove
 (`!G (b:A->bool) z (s:B->bool).
     abelian_group G /\ b subgroup_of G /\ z subgroup_of G /\
     b SUBSET z /\
     quotient_group G z isomorphic_group free_abelian_group s
     ==> quotient_group G b isomorphic_group
         prod_group (quotient_group (subgroup_generated G z) b)
           (quotient_group G z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(b:A->bool) normal_subgroup_of G
    /\ z normal_subgroup_of G`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP]; ALL_TAC] THEN
  ABBREV_TAC `z' = IMAGE (right_coset G (b:A->bool)) z` THEN
  SUBGOAL_THEN `z' normal_subgroup_of quotient_group G (b:A->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "z'" THEN
    MATCH_MP_TAC NORMAL_SUBGROUP_OF_EPIMORPHIC_IMAGE THEN
    EXISTS_TAC `G:A group` THEN
      ASM_SIMP_TAC[GROUP_EPIMORPHISM_RIGHT_COSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `quotient_group G (z:A->bool) isomorphic_group
                quotient_group (quotient_group G b) z'` ASSUME_TAC THENL
   [MATCH_MP_TAC FIRST_GROUP_ISOMORPHISM_THEOREM_GEN THEN
    EXISTS_TAC `right_coset G (b:A->bool)` THEN
    ASM_SIMP_TAC[GROUP_EPIMORPHISM_RIGHT_COSET] THEN
    EXPAND_TAC "z'" THEN GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN
    X_GEN_TAC `x:A` THEN EQ_TAC THENL
     [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC)) THEN
      SUBGOAL_THEN `(y:A) IN group_carrier G` ASSUME_TAC THENL
       [ASM_MESON_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
      UNDISCH_TAC `right_coset G b (x:A) = right_coset G b y` THEN
      ASM_SIMP_TAC[RIGHT_COSET_EQ] THEN DISCH_TAC THEN
      SUBGOAL_THEN `x = group_mul G (group_div G x y) (y:A)`
        SUBST1_TAC THENL
       [ASM_SIMP_TAC[group_div; GSYM GROUP_MUL_ASSOC; GROUP_INV;
                     GROUP_MUL_LINV; GROUP_MUL_RID];
        ASM_MESON_TAC[subgroup_of; SUBSET]];
      ASM_MESON_TAC[subgroup_of; SUBSET]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\x:A->bool. x`;
                 `right_coset (quotient_group G (b:A->bool)) z'`;
                 `subgroup_generated (quotient_group G (b:A->bool)) z'`;
                 `quotient_group G (b:A->bool)`;
                 `quotient_group (quotient_group G (b:A->bool)) z'`;
                 `s:B->bool`]
    SPLITTING_LEMMA_FREE_ABELIAN_GROUP) THEN
  ASM_SIMP_TAC[SHORT_EXACT_SEQUENCE_NORMAL_SUBGROUP;
               ABELIAN_QUOTIENT_GROUP] THEN
  ANTS_TAC THENL
   [FIRST_ASSUM(MP_TAC o ONCE_REWRITE_RULE[ISOMORPHIC_GROUP_SYM]) THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
      ISOMORPHIC_GROUP_TRANS)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
    ISOMORPHIC_GROUP_TRANS)) THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP_SUBGROUP_GENERATED] THEN
  MATCH_MP_TAC ISOMORPHIC_GROUP_PROD_GROUPS THEN
  REWRITE_TAC[SIMPLE_IMAGE; ETA_AX] THEN
  ASM_REWRITE_TAC[ISOMORPHIC_GROUP_REFL] THEN
  ONCE_REWRITE_TAC[ISOMORPHIC_GROUP_SYM] THEN ASM_REWRITE_TAC[]);;

(* a product of cyclic groups Z/d with all d >= 1 is finite and
   abelian *)
let CYCLIC_PRODUCT_FINITE = prove
 (`!ds. ALL (\d. &1 <= d) ds
        ==> FINITE (group_carrier (cyclic_product ds)) /\
            abelian_group (cyclic_product ds)`,
  GEN_TAC THEN REWRITE_TAC[GSYM ALL_MEM] THEN DISCH_TAC THEN
  REWRITE_TAC[cyclic_product; FINITE_PRODUCT_GROUP;
    ABELIAN_PRODUCT_GROUP;
    ABELIAN_INTEGER_MOD_GROUP; FINITE_INTEGER_MOD_GROUP;
      IN_ELIM_THM] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{i | i < LENGTH
      (ds:int list)}` THEN REWRITE_TAC[FINITE_NUMSEG_LT] THEN SET_TAC[];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `EL i (ds:int list)`) THEN
    ASM_SIMP_TAC[MEM_EL] THEN
    DISCH_TAC THEN
    MP_TAC(SPEC `EL i (ds:int list)` INT_OF_NUM_OF_INT) THEN
    ASM_SIMP_TAC[INT_ARITH `&1 <= d ==> &0 <= d`] THEN
    UNDISCH_TAC `&1 <= EL i (ds:int list)` THEN
    SPEC_TAC(`num_of_int (EL i (ds:int list))`,`k:num`) THEN
    SPEC_TAC(`EL i (ds:int list)`,`d:int`) THEN
    REPEAT GEN_TAC THEN DISCH_TAC THEN
      DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
    POP_ASSUM MP_TAC THEN REWRITE_TAC[INT_OF_NUM_LE] THEN ARITH_TAC]);;

(* the integers 0, ..., k - 1 form a finite set of k elements *)
let INT_RANGE_CARD = prove
 (`!k. FINITE {j:int | &0 <= j /\ j < &k} /\
       CARD {j:int | &0 <= j /\ j < &k} = k`,
  GEN_TAC THEN
  SUBGOAL_THEN `{j:int | &0 <= j /\ j < &k} = IMAGE (&) {i | i < k}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `j:int` THEN EQ_TAC THENL
     [STRIP_TAC THEN
      FIRST_X_ASSUM(X_CHOOSE_THEN `i:num` SUBST_ALL_TAC o
        REWRITE_RULE[GSYM INT_OF_NUM_EXISTS]) THEN
      EXISTS_TAC `i:num` THEN ASM_MESON_TAC[INT_OF_NUM_LT];
      STRIP_TAC THEN ASM_REWRITE_TAC[INT_POS; INT_OF_NUM_LT]];
    SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT; CARD_IMAGE_INJ;
      INT_OF_NUM_EQ; CARD_NUMSEG_LT]]);;

(* the differentials of the group complex of a valid complex are
   homomorphisms *)
let COMPLEX_OF_HOMOMORPHISM = prove
 (`!c k. valid_complex c
         ==> group_homomorphism
               (FST (complex_of c) k,FST (complex_of c) (k - &1))
               (SND (complex_of c) k)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP GROUP_COMPLEX_COMPLEX_OF) THEN
  MP_TAC(ISPEC `complex_of c` PAIR_SURJECTIVE) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`C:int->((generator)frag)group`;
    `d:int->generator frag->generator frag`] THEN
  DISCH_THEN SUBST1_TAC THEN SIMP_TAC[group_complex]);;

(* the groups of the group complex of a valid effective complex are free
   on the bases *)
let EFFECTIVE_COMPLEX_GROUP = prove
 (`!c b n. valid_effective (Eff c b)
           ==> FST (complex_of c) n =
               free_abelian_group (set_of_list (b n))`,
  REWRITE_TAC[valid_effective; COMPLEX_OF_PARTS] THEN
  REPEAT STRIP_TAC THEN AP_TERM_TAC THEN
  ASM_REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SET_OF_LIST]);;

(* C_n modulo the boundaries is the product of the cyclic groups of
   the diagonal entries of d_(n+1) and a free group of the rest of the
   rank (DIAGONAL_ENTRIES through the positions of the basis) *)
let HOMOLOGY_BOUNDARY_QUOTIENT = prove
 (`!c b n.
     valid_effective (Eff c b)
     ==> ALL (\d. &1 <= d)
           (diagonal_entries (differential_matrix (Eff c b) (n + &1)))
             /\
         LENGTH (diagonal_entries
                   (differential_matrix (Eff c b) (n + &1)))
         <= LENGTH (b n) /\
         quotient_group (FST (complex_of c) n)
           (group_image (FST (complex_of c) (n + &1),
             FST (complex_of c) n)
              (SND (complex_of c) (n + &1)))
         isomorphic_group
         prod_group
           (cyclic_product (diagonal_entries
              (differential_matrix (Eff c b) (n + &1))))
           (free_power (LENGTH (b n) -
              LENGTH (diagonal_entries
                (differential_matrix (Eff c b) (n + &1)))))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`c:chain_complex`; `b:int->generator list`; `n + &1`]
    DIFFERENTIAL_MATRIX) THEN
  MP_TAC(SPECL [`c:chain_complex`;
    `n + &1`] COMPLEX_OF_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[INT_ARITH `(n + &1) - &1 = n`] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[valid_effective]; DISCH_TAC] THEN
  MP_TAC(ISPEC `differential_matrix (Eff c b) (n + &1)`
    (cases "matrix")) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`k:int`; `rows:((int#int)list)list`] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[matrix_rows; list_length] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`{j:int | &0 <= j /\ j < &(LENGTH
    ((b:int->generator list) n))}`; `k:int`; `rows:((int#int)list)list`]
    DIAGONAL_ENTRIES) THEN
  ASM_REWRITE_TAC[INT_RANGE_CARD] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT]
    ISOMORPHIC_GROUP_TRANS) o check (fun th ->
      can (find_term ((=) `quotient_group:(int frag)group->
        (int frag->bool)->(int frag->bool)group`)) (concl th))) THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    can (find_term ((=) `row_space`)) (lhs(concl th)))) THEN
  MP_TAC(ISPECL [`FST (complex_of c) n`;
    `free_abelian_group {j:int | &0 <= j /\ j < &(LENGTH
       ((b:int->generator list) n))}`;
    `frag_extend (\g. frag_of (generator_position g
       ((b:int->generator list) n)))`;
    `group_image (FST (complex_of c) (n + &1),FST (complex_of c) n)
       (SND (complex_of c) (n + &1))`] ISOMORPHISM_QUOTIENT_IMAGE) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_SIMP_TAC[EFFECTIVE_COMPLEX_GROUP] THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM list_length] THEN
     MATCH_MP_TAC GENERATOR_POSITIONS THEN
    ASM_MESON_TAC[valid_effective];
    SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP;
      ABELIAN_FREE_ABELIAN_GROUP] THEN
    MATCH_MP_TAC SUBGROUP_GROUP_IMAGE THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> can (fun t ->
      fst(dest_const(fst(strip_comb t))) = "group_homomorphism" ||
      failwith "") (concl th))) THEN
    ASM_SIMP_TAC[EFFECTIVE_COMPLEX_GROUP]]);;

(* C_n modulo the cycles is free of the rank of d_n, the number of
   its diagonal entries (first isomorphism theorem and
   DIAGONAL_ENTRIES) *)
let HOMOLOGY_CYCLE_QUOTIENT = prove
 (`!c b n.
     valid_effective (Eff c b)
     ==> quotient_group (FST (complex_of c) n)
           (group_kernel (FST (complex_of c) n,
             FST (complex_of c) (n - &1))
              (SND (complex_of c) n))
         isomorphic_group
         free_power (LENGTH (diagonal_entries
                               (differential_matrix (Eff c b) n)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`c:chain_complex`; `b:int->generator list`; `n:int`]
    DIFFERENTIAL_MATRIX) THEN
  MP_TAC(SPECL [`c:chain_complex`;
    `n:int`] COMPLEX_OF_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[valid_effective]; DISCH_TAC] THEN
  MP_TAC(ISPEC `differential_matrix (Eff c b) n` (cases "matrix")) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`k:int`; `rows:((int#int)list)list`] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[matrix_rows; list_length] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`{j:int | &0 <= j /\ j < &(LENGTH
    ((b:int->generator list) (n - &1)))}`; `k:int`;
    `rows:((int#int)list)list`] DIAGONAL_ENTRIES) THEN
  ASM_REWRITE_TAC[INT_RANGE_CARD] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT]
    ISOMORPHIC_GROUP_TRANS) o check (fun th ->
      can (find_term ((=) `subgroup_generated:(int frag)group->
        (int frag->bool)->(int frag)group`)) (concl th))) THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    can (find_term ((=) `row_space`)) (lhs(concl th)))) THEN
  FIRST_ASSUM(fun th -> MP_TAC(MATCH_MP FIRST_GROUP_ISOMORPHISM_THEOREM
    th)) THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
    ISOMORPHIC_GROUP_TRANS)) THEN
  MP_TAC(ISPECL [`FST (complex_of c) (n - &1)`;
    `free_abelian_group {j:int | &0 <= j /\ j < &(LENGTH
       ((b:int->generator list) (n - &1)))}`;
    `frag_extend (\g. frag_of (generator_position g
       ((b:int->generator list) (n - &1))))`;
    `group_image (FST (complex_of c) n,FST (complex_of c) (n - &1))
       (SND (complex_of c) n)`] ISOMORPHISM_QUOTIENT_IMAGE) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> can (fun t ->
    fst(dest_const(fst(strip_comb t))) = "group_homomorphism" ||
    failwith "") (concl th))) THEN
  ASM_SIMP_TAC[EFFECTIVE_COMPLEX_GROUP] THEN DISCH_TAC THEN
    CONJ_TAC THENL
   [REWRITE_TAC[GSYM list_length] THEN
     MATCH_MP_TAC GENERATOR_POSITIONS THEN
    ASM_MESON_TAC[valid_effective];
    SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP;
      ABELIAN_FREE_ABELIAN_GROUP] THEN
    MATCH_MP_TAC SUBGROUP_GROUP_IMAGE THEN ASM_REWRITE_TAC[]]);;

(* the free abelian group on a finite set is finitely generated *)
let FINITELY_GENERATED_FREE_ABELIAN = prove
 (`!s:A->bool. FINITE s
               ==> finitely_generated_group (free_abelian_group s)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FINITELY_GENERATED_GROUP] THEN
  EXISTS_TAC `IMAGE (frag_of:A->A frag) s` THEN
  ASM_SIMP_TAC[FINITE_IMAGE; SUBGROUP_GENERATED_EQ;
    FREE_ABELIAN_GENERATED_CARRIER] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FRAG_OF_IN_FREE_ABELIAN_GROUP]);;

(* the homology of a valid effective complex is a finitely
   generated abelian group *)
let HOMOLOGY_FINITELY_GENERATED = prove
 (`!c b n.
     valid_effective (Eff c b)
     ==> abelian_group (complex_homology (complex_of c) n) /\
         finitely_generated_group (complex_homology (complex_of c) n)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `c:chain_complex` GROUP_COMPLEX_COMPLEX_OF) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[valid_effective]; ALL_TAC] THEN
  SUBGOAL_THEN `!k. abelian_group (FST (complex_of c) k) /\
                    finitely_generated_group (FST (complex_of c) k)`
  MP_TAC THENL
   [ASM_SIMP_TAC[EFFECTIVE_COMPLEX_GROUP; ABELIAN_FREE_ABELIAN_GROUP;
      FINITELY_GENERATED_FREE_ABELIAN; FINITE_SET_OF_LIST];
    ALL_TAC] THEN
  MP_TAC(ISPEC `complex_of c` PAIR_SURJECTIVE) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`C:int->((generator)frag)group`;
    `d:int->generator frag->generator frag`] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[group_complex; complex_homology] THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `group_kernel ((C:int->((generator)frag)group) n,C (n - &1)) (d n)
    subgroup_of C n /\
    group_image (C (n + &1),C n) (d (n + &1)) subgroup_of
    subgroup_generated (C n) (group_kernel (C n,C (n - &1)) (d n))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_GROUP_KERNEL;
     SUBGROUP_OF_SUBGROUP_GENERATED_EQ;
      CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    FIRST_ASSUM(MP_TAC o SPEC `n + &1` o check (fun th ->
      can (find_term ((=) `group_homomorphism:(generator frag)group #
        (generator frag)group->(generator frag->generator frag)->bool`))
      (concl th))) THEN
    REWRITE_TAC[INT_ARITH `(n + &1) - &1 = n`] THEN
    SIMP_TAC[SUBGROUP_GROUP_IMAGE] THEN DISCH_TAC THEN
    REWRITE_TAC[group_image; group_kernel; SUBSET; FORALL_IN_IMAGE;
      IN_ELIM_THM] THEN
    X_GEN_TAC `y:generator frag` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`n + &1`; `y:generator frag`] o
      check (fun th -> can (find_term ((=)
        `group_id:(generator frag)group
        ->generator frag`)) (concl th))) THEN
    REWRITE_TAC[INT_ARITH `(n + &1) - &1 = n /\ (n + &1) - &2 = n - &1`]
    THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC `group_homomorphism ((C:int->((generator)frag)group)
      (n + &1),C n) (d (n + &1))` THEN
    ASM_SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ABELIAN_QUOTIENT_GROUP; ABELIAN_SUBGROUP_GENERATED] THEN
  MATCH_MP_TAC FINITELY_GENERATED_GROUP_QUOTIENT_GROUP THEN
  ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP;
    ABELIAN_SUBGROUP_GENERATED;
    FINITELY_GENERATED_ABELIAN_SUBGROUP]);;

(* Theorem TERZO_COMPLEX_HOMOLOGY: the group computed by the Smith normal
   form is the homology of the complex *)
let TERZO_COMPLEX_HOMOLOGY = prove
 (`!e n. valid_effective e
         ==> normal_abelian_group (smith_homology_group e n) /\
             group_of (smith_homology_group e n) isomorphic_group
             complex_homology (complex_of (effective_complex e)) n`,
  MATCH_MP_TAC effective_chain_complex_INDUCT THEN
  MAP_EVERY X_GEN_TAC [`c:chain_complex`; `b:int->generator list`] THEN
  X_GEN_TAC `n:int` THEN DISCH_TAC THEN
  REWRITE_TAC[effective_complex] THEN
  ABBREV_TAC `ds = diagonal_entries (differential_matrix (Eff c
    b) (n + &1))`
  THEN
  ABBREV_TAC `r = LENGTH (diagonal_entries (differential_matrix
    (Eff c b) n))`
  THEN
  ABBREV_TAC `N = LENGTH ((b:int->generator list) n)` THEN
  SUBGOAL_THEN `smith_homology_group (Eff c b) n =
                Ab (&N - &r - &(LENGTH (ds:int list)))
                   (invariant_factors ds)` SUBST1_TAC THENL
   [REWRITE_TAC[smith_homology_group; LET_DEF; LET_END_DEF; matrix_rank;
      list_length; basis] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:chain_complex`; `b:int->generator list`; `n:int`]
    HOMOLOGY_BOUNDARY_QUOTIENT) THEN
  MP_TAC(ISPECL [`c:chain_complex`; `b:int->generator list`; `n:int`]
    HOMOLOGY_CYCLE_QUOTIENT) THEN
  MP_TAC(ISPECL [`c:chain_complex`; `b:int->generator list`; `n:int`]
    HOMOLOGY_FINITELY_GENERATED) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `group_complex (complex_of c)` MP_TAC THENL
   [MATCH_MP_TAC GROUP_COMPLEX_COMPLEX_OF THEN
    ASM_MESON_TAC[valid_effective];
    ALL_TAC] THEN
  ABBREV_TAC `C = FST (complex_of c)` THEN
  ABBREV_TAC `d = SND (complex_of c)` THEN
  SUBGOAL_THEN `complex_of c = (C,d)` SUBST1_TAC THENL
   [MAP_EVERY EXPAND_TAC ["C"; "d"] THEN REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[group_complex; complex_homology] THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `Z = group_kernel ((C:int->(generator frag)group) n,
                                C (n - &1)) (d n)` THEN
  ABBREV_TAC `B = group_image ((C:int->(generator frag)group) (n + &1),
                               C n) (d (n + &1))` THEN
  ABBREV_TAC `H = quotient_group
                    (subgroup_generated ((C:int->(generator
                      frag)group) n)
                       Z) B` THEN
  SUBGOAL_THEN `(B:generator frag->bool) SUBSET Z` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["B"; "Z"] THEN
    REWRITE_TAC[group_image; group_kernel; SUBSET; FORALL_IN_IMAGE;
      IN_ELIM_THM] THEN
    X_GEN_TAC `y:generator frag` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`n + &1`; `y:generator frag`]) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `n + &1` o check (fun th ->
      can (find_term ((=) `group_homomorphism:(generator frag)group #
        (generator frag)group->(generator frag->generator frag)->bool`))
      (concl th))) THEN
    REWRITE_TAC[INT_ARITH `(n + &1) - &1 = n /\ (n + &1) - &2 = n - &1`]
    THEN ASM_SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `prod_group (H:(generator frag->bool)group) (free_power
    r) isomorphic_group
                prod_group (cyclic_product ds)
                  (free_power (N - LENGTH (ds:int list)))`
  ASSUME_TAC THENL
   [TRANS_TAC ISOMORPHIC_GROUP_TRANS
     `quotient_group ((C:int->(generator frag)group) n) B` THEN
    ASM_REWRITE_TAC[] THEN
    TRANS_TAC ISOMORPHIC_GROUP_TRANS
     `prod_group (H:(generator frag->bool)group) (quotient_group
       ((C:int->(generator frag)group) n) Z)`
    THEN CONJ_TAC THENL
     [MATCH_MP_TAC ISOMORPHIC_GROUP_PROD_GROUPS THEN
      ONCE_REWRITE_TAC[ISOMORPHIC_GROUP_SYM] THEN
      ASM_REWRITE_TAC[ISOMORPHIC_GROUP_REFL];
      ONCE_REWRITE_TAC[ISOMORPHIC_GROUP_SYM] THEN EXPAND_TAC "H" THEN
      MATCH_MP_TAC(INST_TYPE [`:num`,`:B`] QUOTIENT_SPLIT_FREE) THEN
      EXISTS_TAC `{i:num | i < r}` THEN
      ASM_REWRITE_TAC[GSYM free_power] THEN
      MAP_EVERY EXPAND_TAC ["B"; "Z"] THEN
      ASM_MESON_TAC[SUBGROUP_GROUP_IMAGE; SUBGROUP_GROUP_KERNEL;
        INT_ARITH `(n + &1) - &1 = n`]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`H:(generator frag->bool)group`; `cyclic_product ds`;
    `r:num`; `N - LENGTH (ds:int list)`] CANCEL_FREE_FACTORS) THEN
  ASM_SIMP_TAC[CYCLIC_PRODUCT_FINITE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&N - &r - &(LENGTH (ds:int list)):int =
                &(N - LENGTH ds - r)` SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB; ARITH_RULE
      `r <= N - l /\ l <= N ==> l <= N /\ r <= N - l`] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPEC `ds:int list` INVARIANT_FACTORS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[normal_abelian_group; INT_POS] THEN
  TRANS_TAC ISOMORPHIC_GROUP_TRANS
   `prod_group (free_power (N - LENGTH (ds:int list) - r))
      (cyclic_product (invariant_factors ds))` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`&(N - LENGTH (ds:int list) - r):int`;
      `invariant_factors ds`] GROUP_OF_PROD) THEN
    REWRITE_TAC[INT_POS; NUM_OF_INT_OF_NUM];
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[ISOMORPHIC_GROUP_PROD_GROUP_SWAP_LEFT] THEN
  ONCE_REWRITE_TAC[ISOMORPHIC_GROUP_SYM] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
    ISOMORPHIC_GROUP_TRANS) o check (fun th ->
    lhand(concl th) = `H:(generator frag->bool)group`)) THEN
  MATCH_MP_TAC ISOMORPHIC_GROUP_PROD_GROUPS THEN
  ONCE_REWRITE_TAC[ISOMORPHIC_GROUP_SYM] THEN
  ASM_REWRITE_TAC[ISOMORPHIC_GROUP_REFL]);;
