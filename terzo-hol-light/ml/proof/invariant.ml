(* ========================================================================= *)
(* Invariant factors and the cancellation of free factors (blueprint:       *)
(* Lemmas "Two cyclic groups", "invariant_factors", "Cancellation of free   *)
(* factors").                                                                *)
(* ========================================================================= *)

needs "proof/smith.ml";;

type_invention_error := true;;
prioritize_int ();;

(* a chain of invariant factors: 1 < t1 | t2 | ... *)
let divisor_chain = new_definition
  `divisor_chain ts <=>
     ALL (\t. &1 < t) ts /\
     !i. i + 1 < LENGTH ts ==> EL i ts divides EL (i + 1) ts`;;

(* Bezout for gcd_int: the gcd is an integer combination of a and b *)
let GCD_INT_BEZOUT = prove
 (`!a b. ?x y. gcd_int a b = a * x + b * y`,
  SUBGOAL_THEN `!n a b. num_of_int (abs b) = n
                        ==> ?x y. gcd_int a b = a * x + b * y`
  (fun th -> MESON_TAC[th]) THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[gcd_int] THEN
  ASM_CASES_TAC `b = &0` THEN ASM_REWRITE_TAC[] THENL
   [REWRITE_TAC[absolute_int; negate_int] THEN COND_CASES_TAC THENL
     [MAP_EVERY EXISTS_TAC [`-- &1:int`; `&0:int`];
      MAP_EVERY EXISTS_TAC [`&1:int`; `&0:int`]] THEN
    INT_ARITH_TAC;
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
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:int`; `y:int`] THEN DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC [`y:int`; `x - q * y:int`] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
    lhs(concl th) = `a:int`)) THEN
  CONV_TAC INT_RING);;

(* a quotient by an exact divisor *)
let QUOTIENT_INT_EXACT = prove
 (`!a b. ~(b = &0) /\ b divides a ==> quotient_int a b * b = a`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:int`; `b:int`] QUOTIENT_REMAINDER_INT) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`remainder_int a b`,`r:int`) THEN
  SPEC_TAC(`quotient_int a b`,`q:int`) THEN REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1 th) THEN
    ASSUME_TAC(CONJUNCT1(CONJUNCT2 th))) THEN
  SUBGOAL_THEN `(b:int) divides r` MP_TAC THENL
   [UNDISCH_TAC `(b:int) divides a` THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC INTEGER_RULE;
    DISCH_THEN(MP_TAC o MATCH_MP INT_DIVIDES_LE) THEN ASM_ARITH_TAC]);;

(* lcm_int is the least common multiple *)
let LCM_INT = prove
 (`!d t. &1 <= d /\ &1 <= t
         ==> &1 <= lcm_int d t /\ lcm_int d t * gcd_int d t = d * t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`d:int`; `t:int`] GCD_INT) THEN
  SUBGOAL_THEN `~(d = &0)` (fun th -> REWRITE_TAC[th]) THENL
   [ASM_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`d:int`; `gcd_int d t`] QUOTIENT_INT_EXACT) THEN
  ASM_REWRITE_TAC[lcm_int; multiply_int] THEN
  SPEC_TAC(`quotient_int d (gcd_int d t)`,`q:int`) THEN GEN_TAC THEN
  DISCH_TAC THEN CONJ_TAC THENL
   [SUBGOAL_THEN `&1 <= q` MP_TAC THENL
     [REWRITE_TAC[GSYM INT_NOT_LT] THEN DISCH_TAC THEN
      MP_TAC(SPECL [`--q:int`; `gcd_int d t`] INT_LE_MUL) THEN
      REWRITE_TAC[INT_MUL_LNEG] THEN ASM_ARITH_TAC;
      DISCH_TAC THEN
      MATCH_MP_TAC(INT_ARITH `&1 * &1 <= q * t ==> &1 <= q * t`) THEN
      MATCH_MP_TAC INT_LE_MUL2 THEN ASM_ARITH_TAC];
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (RAND_CONV o LAND_CONV)
      [SYM th]) THEN
    CONV_TAC INT_RING]);;

(* for positive a and b, aZ x bZ is a normal subgroup of Z^2 with
   quotient Z/a x Z/b *)
let MULTIPLES_CROSS_QUOTIENT = prove
 (`!a b. &1 <= a /\ &1 <= b
         ==> ({x:int | a divides x} CROSS {y:int | b divides y})
             normal_subgroup_of prod_group integer_group integer_group
               /\
             quotient_group (prod_group integer_group integer_group)
               ({x:int | a divides x} CROSS {y:int | b divides y})
             isomorphic_group
             prod_group (integer_mod_group (num_of_int a))
                        (integer_mod_group (num_of_int b))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `b:int` INTEGER_MULTIPLES_GROUPS) THEN
  MP_TAC(SPEC `a:int` INTEGER_MULTIPLES_GROUPS) THEN
  SUBGOAL_THEN `~(a:int = &0) /\ ~(b:int = &0) /\ abs a = a
    /\ abs b = b`
  (fun th -> REWRITE_TAC[th]) THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[CROSS_NORMAL_SUBGROUP_OF_PROD_GROUP] THEN
  TRANS_TAC ISOMORPHIC_GROUP_TRANS
    `prod_group (quotient_group integer_group {x:int | a divides x})
                (quotient_group integer_group {y:int |
                  b divides y})` THEN
  ASM_SIMP_TAC[ISOMORPHIC_QUOTIENT_PROD_GROUP;
    ISOMORPHIC_GROUP_PROD_GROUPS]);;

(* Z/d x Z/t is Z/gcd x Z/lcm *)
let TWO_CYCLIC_GROUPS = prove
 (`!d t. &1 <= d /\ &1 <= t
         ==> prod_group (integer_mod_group (num_of_int d))
                        (integer_mod_group (num_of_int t))
             isomorphic_group
             prod_group (integer_mod_group (num_of_int (gcd_int d t)))
                        (integer_mod_group (num_of_int (lcm_int d t)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`d:int`; `t:int`] LCM_INT) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`d:int`; `t:int`] GCD_INT) THEN
  SUBGOAL_THEN `~(d = &0)` (fun th -> REWRITE_TAC[th]) THENL
   [ASM_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`d:int`; `t:int`] GCD_INT_BEZOUT) THEN
  ABBREV_TAC `g = gcd_int d t` THEN ABBREV_TAC `m = lcm_int d t` THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:int`; `w:int`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `t1:int` o REWRITE_RULE[int_divides] o
    check (fun th -> concl th = `(g:int) divides t`)) THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `d1:int` o REWRITE_RULE[int_divides] o
    check (fun th -> concl th = `(g:int) divides d`)) THEN
  SUBGOAL_THEN `&1 <= g:int` ASSUME_TAC THENL
    [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `m:int = g * d1 * t1 /\ d1 * u + t1 * w = &1`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN
    MAP_EVERY UNDISCH_TAC
     [`m * g:int = d * t`; `d:int = g * d1`; `t:int = g * t1`;
      `g:int = d * u + t * w`; `~(g:int = &0)`] THEN
    CONV_TAC INT_RING;
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    concl th = `g:int = d * u + t * w`)) THEN
  MP_TAC(SPECL [`g:int`; `m:int`] MULTIPLES_CROSS_QUOTIENT) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`d:int`; `t:int`] MULTIPLES_CROSS_QUOTIENT) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  TRANS_TAC ISOMORPHIC_GROUP_TRANS
    `quotient_group (prod_group integer_group integer_group)
       ({x:int | d divides x} CROSS {y:int | t divides y})` THEN
  CONJ_TAC THENL
   [ONCE_REWRITE_TAC[ISOMORPHIC_GROUP_SYM] THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  TRANS_TAC ISOMORPHIC_GROUP_TRANS
    `quotient_group (prod_group integer_group integer_group)
       ({x:int | g divides x} CROSS {y:int | m divides y})` THEN
  CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
  ABBREV_TAC `A = \(x:int,y:int). u * x + w * y, --t1 * x + d1 * y` THEN
  SUBGOAL_THEN
   `group_isomorphism (prod_group integer_group integer_group,
                       prod_group integer_group integer_group)
                      (A:int#int->int#int)`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_isomorphism] THEN
    EXISTS_TAC `\(x:int,y:int). d1 * x - w * y, t1 * x + u * y` THEN
    EXPAND_TAC "A" THEN
    REWRITE_TAC[group_isomorphisms; group_homomorphism; PROD_GROUP;
      INTEGER_GROUP; CROSS_UNIV; SUBSET_UNIV; IN_UNIV; FORALL_PAIR_THM;
      PAIR_EQ] THEN
    REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
    UNDISCH_TAC `d1 * u + t1 * w:int = &1` THEN CONV_TAC INT_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (A:int#int->int#int)
      ({x:int | d divides x} CROSS {y:int | t divides y}) =
    {x:int | g divides x} CROSS {y:int | m divides y}`
  (fun th -> REWRITE_TAC[SYM th]) THENL
   [ALL_TAC;
    MP_TAC(ISPECL [`prod_group integer_group integer_group`;
      `prod_group integer_group integer_group`; `A:int#int->int#int`;
      `{x:int | d divides x} CROSS {y:int | t divides y}`]
      ISOMORPHISM_QUOTIENT_IMAGE) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]]]
  THEN
  EXPAND_TAC "A" THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; EXISTS_PAIR_THM; FORALL_PAIR_THM;
    IN_CROSS; IN_ELIM_THM; PAIR_EQ; int_divides] THEN
  MAP_EVERY X_GEN_TAC [`p:int`; `q:int`] THEN
  ASM_REWRITE_TAC[] THEN EQ_TAC THENL
   [REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`a:int`; `b:int`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (CONJUNCTS_THEN2
      (X_CHOOSE_TAC `k:int`) (X_CHOOSE_TAC `l:int`))) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [EXISTS_TAC `u * d1 * k + w * t1 * l:int`;
      EXISTS_TAC `l - k:int`] THEN
    CONV_TAC INT_RING;
    DISCH_THEN(CONJUNCTS_THEN2
      (X_CHOOSE_TAC `x:int`) (X_CHOOSE_TAC `y:int`)) THEN
    MAP_EVERY EXISTS_TAC
     [`g * d1 * (x - w * t1 * y):int`;
       `g * t1 * (x + u * d1 * y):int`] THEN
    REPEAT CONJ_TAC THENL
     [ALL_TAC; ALL_TAC; EXISTS_TAC `x - w * t1 * y:int`;
      EXISTS_TAC `x + u * d1 * y:int`] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `d1 * u + t1 * w:int = &1` THEN CONV_TAC INT_RING]);;

(* a chain with a first element a: a > 1, the rest is a chain, and a
   divides its first element *)
let DIVISOR_CHAIN_CONS = prove
 (`!a l. divisor_chain (CONS a l) <=>
         &1 < a /\ divisor_chain l /\ (~(l = []) ==> a divides HD l)`,
  let elc = prove
   (`(!n (h:int) t. EL (SUC n) (CONS h t) = EL n t) /\
     (!(h:int) t. EL 0 (CONS h t) = h)`, REWRITE_TAC[EL; HD; TL]) in
  REPEAT GEN_TAC THEN REWRITE_TAC[divisor_chain; ALL; LENGTH] THEN
  REWRITE_TAC[GSYM CONJ_ASSOC] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[GSYM ADD1; LT_SUC; elc] THEN EQ_TAC THENL
   [DISCH_TAC THEN CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `SUC i`) THEN
      ASM_REWRITE_TAC[elc];
      DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN
      REWRITE_TAC[elc] THEN
      SUBGOAL_THEN `EL 0 (l:int list) = HD l /\ 0 < LENGTH l`
        (fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[EL; LT_NZ; LENGTH_EQ_NIL] THEN ASM_REWRITE_TAC[]];
    STRIP_TAC THEN INDUCT_TAC THEN REWRITE_TAC[elc] THENL
     [DISCH_TAC THEN REWRITE_TAC[EL] THEN
       FIRST_X_ASSUM MATCH_MP_TAC THEN
      REWRITE_TAC[GSYM LENGTH_EQ_NIL] THEN ASM_ARITH_TAC;
      DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]]]);;

(* in a chain, a divisor of the first element divides every element *)
let DIVISOR_CHAIN_ALL = prove
 (`!l e. divisor_chain l /\ (~(l = []) ==> e divides HD l)
         ==> ALL (\t. e divides t) l`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL; DIVISOR_CHAIN_CONS;
    NOT_CONS_NIL;
    HD] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  UNDISCH_TAC `~(t:int list = []) ==> h divides HD t` THEN
  ASM_REWRITE_TAC[] THEN UNDISCH_TAC `(e:int) divides h` THEN
  CONV_TAC INTEGER_RULE);;

(* a common divisor of d and of a list divides every element of the
   list with d inserted *)
let INSERT_INVARIANT_FACTOR_DIVIDES = prove
 (`!ts d e. e divides d /\ ALL (\t. e divides t) ts
            ==> ALL (\t. e divides t) (insert_invariant_factor d ts)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[insert_invariant_factor; ALL] THENL
   [REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[ALL];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  SUBGOAL_THEN `(e:int) divides gcd_int d h /\ e divides lcm_int d h`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`d:int`; `h:int`] GCD_INT) THEN STRIP_TAC THEN
    ASM_SIMP_TAC[lcm_int; multiply_int] THEN
    UNDISCH_TAC `(e:int) divides h` THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[ALL]);;

(* inserting one factor into a chain *)
let INSERT_INVARIANT_FACTOR = prove
 (`!d ts. &1 <= d /\ divisor_chain ts
          ==> divisor_chain (insert_invariant_factor d ts) /\
              cyclic_product (insert_invariant_factor d ts)
              isomorphic_group
              prod_group (integer_mod_group (num_of_int d))
                         (cyclic_product ts)`,
  ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[insert_invariant_factor] THENL
   [GEN_TAC THEN STRIP_TAC THEN COND_CASES_TAC THENL
     [ASM_REWRITE_TAC[DIVISOR_CHAIN_CONS; NOT_CONS_NIL] THEN
      CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      TRANS_TAC ISOMORPHIC_GROUP_TRANS
        `integer_mod_group (num_of_int d)` THEN
      REWRITE_TAC[CYCLIC_PRODUCT_SING] THEN
      MATCH_MP_TAC(el 3 (CONJUNCTS ISOMORPHIC_PROD_TRIVIAL_GROUP)) THEN
      REWRITE_TAC[CYCLIC_PRODUCT_NIL];
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC ISOMORPHIC_TRIVIAL_GROUPS THEN
      REWRITE_TAC[CYCLIC_PRODUCT_NIL; TRIVIAL_PROD_GROUP;
        TRIVIAL_INTEGER_MOD_GROUP] THEN
      SUBGOAL_THEN `d = &1:int` SUBST1_TAC THENL
       [ASM_ARITH_TAC; REWRITE_TAC[NUM_OF_INT_OF_NUM]]];
    ALL_TAC] THEN
  X_GEN_TAC `d:int` THEN REWRITE_TAC[DIVISOR_CHAIN_CONS] THEN
    STRIP_TAC THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  MP_TAC(SPECL [`d:int`; `h:int`] LCM_INT) THEN
  MP_TAC(SPECL [`d:int`; `h:int`] TWO_CYCLIC_GROUPS) THEN
  MP_TAC(SPECL [`d:int`; `h:int`] GCD_INT) THEN
  SUBGOAL_THEN `&1 <= h /\ ~(d = &0)` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ASM_REWRITE_TAC[]] THEN
  ABBREV_TAC `g = gcd_int d h` THEN ABBREV_TAC `m = lcm_int d h` THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `m:int` o check (fun th ->
    can (find_term (fun t -> t = `divisor_chain`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `cyclic_product (insert_invariant_factor m t) isomorphic_group
    prod_group (integer_mod_group (num_of_int d)) (cyclic_product
      (CONS h t))
    <=>
    prod_group (integer_mod_group (num_of_int m)) (cyclic_product t)
    isomorphic_group
    prod_group (integer_mod_group (num_of_int d)) (cyclic_product
      (CONS h t))`
  ASSUME_TAC THENL
   [EQ_TAC THEN DISCH_TAC THENL
     [TRANS_TAC ISOMORPHIC_GROUP_TRANS
        `cyclic_product (insert_invariant_factor m t)` THEN
      ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[ISOMORPHIC_GROUP_SYM] THEN
      ASM_REWRITE_TAC[];
      TRANS_TAC ISOMORPHIC_GROUP_TRANS
        `prod_group (integer_mod_group (num_of_int m))
          (cyclic_product t)`
      THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `prod_group (integer_mod_group (num_of_int g))
      (prod_group (integer_mod_group (num_of_int m)) (cyclic_product t))
    isomorphic_group
    prod_group (integer_mod_group (num_of_int d)) (cyclic_product
      (CONS h t))`
  ASSUME_TAC THENL
   [TRANS_TAC ISOMORPHIC_GROUP_TRANS
     `prod_group (prod_group (integer_mod_group (num_of_int g))
                    (integer_mod_group (num_of_int m)))
                      (cyclic_product t)`
    THEN CONJ_TAC THENL
     [ONCE_REWRITE_TAC[ISOMORPHIC_GROUP_SYM] THEN
      REWRITE_TAC[PROD_GROUP_ASSOC_ISOMORPHIC];
      ALL_TAC] THEN
    TRANS_TAC ISOMORPHIC_GROUP_TRANS
     `prod_group (prod_group (integer_mod_group (num_of_int d))
                    (integer_mod_group (num_of_int h)))
                      (cyclic_product t)`
    THEN CONJ_TAC THENL
     [MATCH_MP_TAC ISOMORPHIC_GROUP_PROD_GROUPS THEN
      ASM_MESON_TAC[ISOMORPHIC_GROUP_SYM; ISOMORPHIC_GROUP_REFL];
      ALL_TAC] THEN
    TRANS_TAC ISOMORPHIC_GROUP_TRANS
     `prod_group (integer_mod_group (num_of_int d))
        (prod_group (integer_mod_group (num_of_int h))
          (cyclic_product t))`
    THEN REWRITE_TAC[PROD_GROUP_ASSOC_ISOMORPHIC] THEN
    MATCH_MP_TAC ISOMORPHIC_GROUP_PROD_GROUPS THEN
    REWRITE_TAC[ISOMORPHIC_GROUP_REFL] THEN
    ONCE_REWRITE_TAC[ISOMORPHIC_GROUP_SYM] THEN
    REWRITE_TAC[CYCLIC_PRODUCT_CONS];
    ALL_TAC] THEN
  COND_CASES_TAC THENL
   [ASM_REWRITE_TAC[DIVISOR_CHAIN_CONS; NOT_CONS_NIL] THEN
     CONJ_TAC THENL
     [CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC(prove
       (`!l e. ALL (\x:int. e divides x) l ==> ~(l = [])
         ==> e divides HD l`,
        LIST_INDUCT_TAC THEN SIMP_TAC[ALL; HD; NOT_CONS_NIL]))
      THEN MATCH_MP_TAC INSERT_INVARIANT_FACTOR_DIVIDES THEN
      CONJ_TAC THENL
       [EXPAND_TAC "m" THEN REWRITE_TAC[lcm_int; multiply_int] THEN
        UNDISCH_TAC `(g:int) divides h` THEN CONV_TAC INTEGER_RULE;
        MATCH_MP_TAC DIVISOR_CHAIN_ALL THEN ASM_REWRITE_TAC[] THEN
        DISCH_TAC THEN
        UNDISCH_TAC `~(t:int list = []) ==> h divides HD t` THEN
        ASM_REWRITE_TAC[] THEN UNDISCH_TAC `(g:int) divides h` THEN
        CONV_TAC INTEGER_RULE];
      TRANS_TAC ISOMORPHIC_GROUP_TRANS
       `prod_group (integer_mod_group (num_of_int g))
          (prod_group (integer_mod_group (num_of_int m))
             (cyclic_product t))` THEN
      ASM_REWRITE_TAC[] THEN
      TRANS_TAC ISOMORPHIC_GROUP_TRANS
       `prod_group (integer_mod_group (num_of_int g))
          (cyclic_product (insert_invariant_factor m t))` THEN
      ASM_SIMP_TAC[CYCLIC_PRODUCT_CONS; ISOMORPHIC_GROUP_PROD_GROUPS;
        ISOMORPHIC_GROUP_REFL]];
    ASM_REWRITE_TAC[] THEN
    TRANS_TAC ISOMORPHIC_GROUP_TRANS
     `prod_group (integer_mod_group (num_of_int g))
        (prod_group (integer_mod_group (num_of_int m))
           (cyclic_product t))` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(el 2 (CONJUNCTS ISOMORPHIC_PROD_TRIVIAL_GROUP)) THEN
    REWRITE_TAC[TRIVIAL_INTEGER_MOD_GROUP] THEN
    SUBGOAL_THEN `g = &1:int` SUBST1_TAC THENL
     [ASM_ARITH_TAC; REWRITE_TAC[NUM_OF_INT_OF_NUM]]]);;

(* inserting the elements of l one by one into a chain ts gives a chain
   whose product is that of l and ts *)
let INVARIANT_FACTORS_FOLD = prove
 (`!l ts. ALL (\d. &1 <= d) l /\ divisor_chain ts
          ==> divisor_chain
                (list_fold_left (\ts d. insert_invariant_factor d
                  ts) ts l) /\
              cyclic_product
                (list_fold_left (\ts d. insert_invariant_factor
                  d ts) ts l)
              isomorphic_group
              prod_group (cyclic_product l) (cyclic_product ts)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[list_fold_left; ALL] THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(el 2 (CONJUNCTS ISOMORPHIC_PROD_TRIVIAL_GROUP)) THEN
    REWRITE_TAC[CYCLIC_PRODUCT_NIL];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:int`; `ts:int list`] INSERT_INVARIANT_FACTOR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `insert_invariant_factor h ts` o
    check (is_forall o concl)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  TRANS_TAC ISOMORPHIC_GROUP_TRANS
   `prod_group (cyclic_product t)
      (cyclic_product (insert_invariant_factor h ts))` THEN
  ASM_REWRITE_TAC[] THEN
  TRANS_TAC ISOMORPHIC_GROUP_TRANS
   `prod_group (cyclic_product t)
      (prod_group (integer_mod_group (num_of_int h))
        (cyclic_product ts))`
  THEN ASM_SIMP_TAC[ISOMORPHIC_GROUP_PROD_GROUPS;
    ISOMORPHIC_GROUP_REFL] THEN
  TRANS_TAC ISOMORPHIC_GROUP_TRANS
   `prod_group (integer_mod_group (num_of_int h))
      (prod_group (cyclic_product t) (cyclic_product ts))` THEN
  REWRITE_TAC[PROD_GROUP_EXCHANGE] THEN
  TRANS_TAC ISOMORPHIC_GROUP_TRANS
   `prod_group (prod_group (integer_mod_group (num_of_int h))
      (cyclic_product t)) (cyclic_product ts)` THEN
  CONJ_TAC THENL
   [ONCE_REWRITE_TAC[ISOMORPHIC_GROUP_SYM] THEN
    REWRITE_TAC[PROD_GROUP_ASSOC_ISOMORPHIC];
    MATCH_MP_TAC ISOMORPHIC_GROUP_PROD_GROUPS THEN
    REWRITE_TAC[ISOMORPHIC_GROUP_REFL] THEN
    ONCE_REWRITE_TAC[ISOMORPHIC_GROUP_SYM] THEN
    REWRITE_TAC[CYCLIC_PRODUCT_CONS]]);;

(* Lemma "invariant_factors" *)
let INVARIANT_FACTORS = prove
 (`!l. ALL (\d. &1 <= d) l
       ==> divisor_chain (invariant_factors l) /\
           cyclic_product (invariant_factors l) isomorphic_group
           cyclic_product l`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`l:int list`;
    `[]:int list`] INVARIANT_FACTORS_FOLD) THEN
  ASM_REWRITE_TAC[invariant_factors] THEN
  SUBGOAL_THEN `divisor_chain []` (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[divisor_chain; ALL; LENGTH] THEN
     ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
    ISOMORPHIC_GROUP_TRANS)) THEN
  MATCH_MP_TAC(el 1 (CONJUNCTS ISOMORPHIC_PROD_TRIVIAL_GROUP)) THEN
  REWRITE_TAC[CYCLIC_PRODUCT_NIL]);;

(* an isomorphism maps the torsion elements onto the torsion
   elements *)
let ISOMORPHISM_TORSION_IMAGE = prove
 (`!G H (f:A->B).
     group_isomorphism (G,H) f
     ==> IMAGE f {x | x IN group_carrier G /\
                      ~(group_element_order G x = 0)} =
         {y | y IN group_carrier H /\ ~(group_element_order H y = 0)}`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM GROUP_MONOMORPHISM_EPIMORPHISM] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A->B`; `G:A group`; `H:B group`]
    GROUP_ELEMENT_ORDER_MONOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o
    GEN_REWRITE_RULE I [group_epimorphism]) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
  ASM_MESON_TAC[]);;

(* a nonzero element of a free abelian group has infinite order *)
let FREE_ABELIAN_ELEMENT_ORDER = prove
 (`!(s:A->bool) x.
     x IN group_carrier (free_abelian_group s) /\ ~(x = frag_0)
     ==> group_element_order (free_abelian_group s) x = 0`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GROUP_ELEMENT_ORDER_EQ_0] THEN
  REWRITE_TAC[FREE_ABELIAN_GROUP_POW; FREE_ABELIAN_GROUP] THEN
  REPEAT STRIP_TAC THEN UNDISCH_TAC `~(x:A frag = frag_0)` THEN
  POP_ASSUM MP_TAC THEN
  REWRITE_TAC[FRAG_EQ; DEST_FRAG_CMUL; DEST_FRAG_0; FUN_EQ_THM] THEN
  ASM_REWRITE_TAC[INT_ENTIRE; INT_OF_NUM_EQ]);;

(* the torsion of A times a free abelian group is the torsion of A
   times zero *)
let TORSION_PROD_FREE = prove
 (`!(A:A group) (s:B->bool).
     {z | z IN group_carrier (prod_group A (free_abelian_group s)) /\
          ~(group_element_order (prod_group A
            (free_abelian_group s)) z =
            0)} =
     {x | x IN group_carrier A /\ ~(group_element_order A x = 0)}
     CROSS {frag_0}`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_THM; IN_CROSS;
              PROD_GROUP; IN_SING] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `y:B frag`] THEN
  ASM_CASES_TAC `(a:A) IN group_carrier A` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `(y:B frag) IN group_carrier
    (free_abelian_group s)` THEN
  ASM_REWRITE_TAC[] THENL
   [ASM_SIMP_TAC[GROUP_ELEMENT_ORDER_PROD_GROUP; LCM_ZERO];
    ASM_MESON_TAC[GROUP_ID; FREE_ABELIAN_GROUP]] THEN
  ASM_CASES_TAC `y:B frag = frag_0` THEN
  ASM_SIMP_TAC[FREE_ABELIAN_ELEMENT_ORDER] THEN
  REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2 FREE_ABELIAN_GROUP));
              GROUP_ELEMENT_ORDER_ID] THEN ARITH_TAC);;

(* every element of a finite group is a torsion element *)
let TORSION_FINITE_GROUP = prove
 (`!U:A group.
     FINITE (group_carrier U)
     ==> {x | x IN group_carrier U /\ ~(group_element_order U x = 0)} =
         group_carrier U`,
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
  MESON_TAC[FINITE_GROUP_ELEMENT_ORDER_NONZERO]);;

(* a finitely generated abelian group modulo its torsion is free of
   finite rank *)
let QUOTIENT_TORSION_FREE_POWER = prove
 (`!A:A group.
     abelian_group A /\ finitely_generated_group A
     ==> ?c. quotient_group A
               {x | x IN group_carrier A
                 /\ ~(group_element_order A x = 0)}
             isomorphic_group free_power c`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `t = {x | x IN group_carrier A /\
             ~(group_element_order (A:A group) x = 0)}` THEN
  SUBGOAL_THEN `t subgroup_of (A:A group)` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN ASM_SIMP_TAC[SUBGROUP_OF_TORSION]; ALL_TAC] THEN
  MP_TAC(ISPEC `quotient_group (A:A group) t`
    FINITELY_GENERATED_ABELIAN_GROUP_AS_PRODUCT_OF_INTEGER_GROUPS) THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[FINITELY_GENERATED_GROUP_QUOTIENT_GROUP;
                 ABELIAN_QUOTIENT_GROUP;
                   ABELIAN_GROUP_NORMAL_SUBGROUP] THEN
    MATCH_MP_TAC TORSION_FREE_QUOTIENT_GROUP THEN
    EXISTS_TAC `A:A group` THEN ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN EXISTS_TAC `n:num` THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
      ISOMORPHIC_GROUP_TRANS)) THEN
    SIMP_TAC[GSYM SUM_GROUP_EQ_PRODUCT_GROUP; FINITE_NUMSEG] THEN
    MP_TAC(ISPEC `1..n` ISOMORPHIC_SUM_INTEGER_GROUP) THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
      ISOMORPHIC_GROUP_TRANS)) THEN
    REWRITE_TAC[free_power; ISOMORPHIC_FREE_ABELIAN_GROUPS] THEN
    SIMP_TAC[CARD_EQ_CARD; FINITE_NUMSEG_LT; CARD_NUMSEG_LT;
             FINITE_NUMSEG; CARD_NUMSEG_1]]);;

(* Z^a and Z^b are isomorphic only when a = b *)
let FREE_POWER_ISOMORPHIC = prove
 (`!a b. free_power a isomorphic_group free_power b <=> a = b`,
  REWRITE_TAC[free_power; ISOMORPHIC_FREE_ABELIAN_GROUPS] THEN
  SIMP_TAC[CARD_EQ_CARD; FINITE_NUMSEG_LT; CARD_NUMSEG_LT]);;

(* an abelian group whose quotient by the torsion is Z^c is the
   product of its torsion subgroup and Z^c *)
let TORSION_SPLIT = prove
 (`!(A:A group) c.
     abelian_group A /\
     quotient_group A
       {x | x IN group_carrier A /\ ~(group_element_order A x = 0)}
     isomorphic_group free_power c
     ==> A isomorphic_group
         prod_group
           (subgroup_generated A
              {x | x IN group_carrier A /\
                   ~(group_element_order A x = 0)})
           (free_power c)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `t = {x | x IN group_carrier A /\
             ~(group_element_order (A:A group) x = 0)}` THEN
  SUBGOAL_THEN `t normal_subgroup_of (A:A group)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP] THEN
    EXPAND_TAC "t" THEN ASM_SIMP_TAC[SUBGROUP_OF_TORSION];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\x:A. x`; `right_coset (A:A group) t`;
                 `subgroup_generated (A:A group) t`; `A:A group`;
                 `quotient_group (A:A group) t`; `{i:num | i < c}`]
    SPLITTING_LEMMA_FREE_ABELIAN_GROUP) THEN
  ASM_SIMP_TAC[SHORT_EXACT_SEQUENCE_NORMAL_SUBGROUP;
    GSYM free_power] THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
    ISOMORPHIC_GROUP_TRANS)) THEN
  MATCH_MP_TAC ISOMORPHIC_GROUP_PROD_GROUPS THEN
  ASM_REWRITE_TAC[ISOMORPHIC_GROUP_REFL]);;

(* Lemma "Cancellation of free factors" *)
let CANCEL_FREE_FACTORS = prove
 (`!(A:A group) (U:B group) a b.
     abelian_group A /\ finitely_generated_group A /\
     abelian_group U /\ FINITE (group_carrier U) /\
     prod_group A (free_power a) isomorphic_group
     prod_group U (free_power b)
     ==> a <= b /\ A isomorphic_group prod_group U
       (free_power (b - a))`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `!s:num->bool.
     {frag_0} subgroup_of free_abelian_group s /\
     {frag_0} normal_subgroup_of free_abelian_group s /\
     trivial_group (subgroup_generated (free_abelian_group s)
       {frag_0}) /\
     quotient_group (free_abelian_group s) {frag_0} isomorphic_group
     free_abelian_group s`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPEC `s:num->bool` (CONJUNCT1(CONJUNCT2
      FREE_ABELIAN_GROUP)))
    THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[TRIVIAL_SUBGROUP_OF; TRIVIAL_NORMAL_SUBGROUP_OF;
      QUOTIENT_GROUP_TRIVIAL] THEN
    MATCH_MP_TAC TRIVIAL_GROUP_SUBGROUP_GENERATED_TRIVIAL THEN
    REWRITE_TAC[SUBSET_REFL];
    ALL_TAC] THEN
  REWRITE_TAC[free_power] THEN STRIP_TAC THEN
  ABBREV_TAC `TA = {x | x IN group_carrier (A:A group) /\
                        ~(group_element_order A x = 0)}` THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `f:A#num frag->B#num frag` o
    REWRITE_RULE[isomorphic_group]) THEN
  SUBGOAL_THEN `IMAGE (f:A#num frag->B#num frag)
                  ((TA:A->bool) CROSS {frag_0}) =
                group_carrier U CROSS {frag_0}` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`A:A group`; `{i:num | i < a}`]
     TORSION_PROD_FREE) THEN
    MP_TAC(ISPECL [`U:B group`; `{i:num | i < b}`]
      TORSION_PROD_FREE) THEN
    ASM_SIMP_TAC[TORSION_FINITE_GROUP] THEN
    REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
    MATCH_MP_TAC ISOMORPHISM_TORSION_IMAGE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(TA:A->bool) subgroup_of A` ASSUME_TAC THENL
   [EXPAND_TAC "TA" THEN
     ASM_SIMP_TAC[SUBGROUP_OF_TORSION]; ALL_TAC] THEN
  SUBGOAL_THEN `((TA:A->bool) CROSS {frag_0:num frag})
    normal_subgroup_of
                prod_group A (free_abelian_group {i:num | i < a})`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[CROSS_NORMAL_SUBGROUP_OF_PROD_GROUP] THEN
    ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`prod_group (A:A group) (free_abelian_group {i:num
    | i < a})`;
    `prod_group (U:B group) (free_abelian_group {i:num | i < b})`;
    `f:A#num frag->B#num frag`; `(TA:A->bool) CROSS {frag_0:num frag}`]
    ISOMORPHISM_QUOTIENT_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `subgroup_generated (A:A group) TA isomorphic_group
    (U:B group)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`A:A group`; `free_abelian_group {i:num | i < a}`;
      `TA:A->bool`; `{frag_0:num frag}`]
        PROD_GROUP_SUBGROUP_GENERATED) THEN
    MP_TAC(ISPECL [`U:B group`; `free_abelian_group {i:num | i < b}`;
      `group_carrier U:B->bool`; `{frag_0:num frag}`]
      PROD_GROUP_SUBGROUP_GENERATED) THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF;
      SUBGROUP_GENERATED_GROUP_CARRIER] THEN
    REPEAT(DISCH_THEN(SUBST_ALL_TAC o SYM)) THEN
    TRANS_TAC ISOMORPHIC_GROUP_TRANS
     `prod_group (subgroup_generated (A:A group) TA)
      (subgroup_generated (free_abelian_group {i:num | i < a})
        {frag_0})` THEN
    ASM_SIMP_TAC[ISOMORPHIC_PROD_TRIVIAL_GROUP] THEN
    TRANS_TAC ISOMORPHIC_GROUP_TRANS
     `prod_group (U:B group)
      (subgroup_generated (free_abelian_group {i:num | i < b})
        {frag_0})` THEN
    ASM_SIMP_TAC[ISOMORPHIC_PROD_TRIVIAL_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `prod_group (quotient_group (A:A group) TA)
                  (free_abelian_group {i:num | i < a})
                isomorphic_group free_abelian_group {i:num | i < b}`
  ASSUME_TAC THENL
   [TRANS_TAC ISOMORPHIC_GROUP_TRANS
     `quotient_group (prod_group (A:A group)
        (free_abelian_group {i:num | i < a})) (TA CROSS {frag_0})` THEN
    CONJ_TAC THENL
     [ONCE_REWRITE_TAC[ISOMORPHIC_GROUP_SYM] THEN
      TRANS_TAC ISOMORPHIC_GROUP_TRANS
       `prod_group (quotient_group (A:A group) TA)
          (quotient_group (free_abelian_group {i:num |
            i < a}) {frag_0})`
      THEN CONJ_TAC THENL
       [MATCH_MP_TAC ISOMORPHIC_QUOTIENT_PROD_GROUP THEN
        ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP];
        MATCH_MP_TAC ISOMORPHIC_GROUP_PROD_GROUPS THEN
        ASM_REWRITE_TAC[ISOMORPHIC_GROUP_REFL]];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
      ISOMORPHIC_GROUP_TRANS) o check (fun th ->
      can (find_term ((=) `quotient_group:(A#num frag)group->
        (A#num frag->bool)->(A#num frag->bool)group`)) (concl th))) THEN
    TRANS_TAC ISOMORPHIC_GROUP_TRANS
     `prod_group (quotient_group (U:B group) (group_carrier U))
        (quotient_group (free_abelian_group {i:num | i < b}) {frag_0})`
    THEN CONJ_TAC THENL
     [MATCH_MP_TAC ISOMORPHIC_QUOTIENT_PROD_GROUP THEN
      ASM_REWRITE_TAC[CARRIER_NORMAL_SUBGROUP_OF];
      ALL_TAC] THEN
    TRANS_TAC ISOMORPHIC_GROUP_TRANS
     `quotient_group (free_abelian_group {i:num | i < b}) {frag_0}` THEN
    ASM_SIMP_TAC[ISOMORPHIC_PROD_TRIVIAL_GROUP;
      TRIVIAL_QUOTIENT_GROUP_SELF];
    ALL_TAC] THEN
  MP_TAC(ISPEC `A:A group` QUOTIENT_TORSION_FREE_POWER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `c:num`) THEN
  SUBGOAL_THEN `(c:num) + a = b` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM(SPECL [`c + a:num`;
     `b:num`] FREE_POWER_ISOMORPHIC)] THEN
    TRANS_TAC ISOMORPHIC_GROUP_TRANS
     `prod_group (free_power c) (free_power a)` THEN
    REWRITE_TAC[FREE_POWER_ADD] THEN
    TRANS_TAC ISOMORPHIC_GROUP_TRANS
     `prod_group (quotient_group (A:A group) TA)
        (free_abelian_group {i:num | i < a})` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ISOMORPHIC_GROUP_PROD_GROUPS THEN
      ONCE_REWRITE_TAC[ISOMORPHIC_GROUP_SYM] THEN
      ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[free_power; ISOMORPHIC_GROUP_REFL];
      ASM_REWRITE_TAC[free_power]];
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(b:num) - a = c` SUBST1_TAC THENL
    [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`A:A group`; `c:num`] TORSION_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
    ISOMORPHIC_GROUP_TRANS)) THEN
  REWRITE_TAC[GSYM free_power] THEN
  MATCH_MP_TAC ISOMORPHIC_GROUP_PROD_GROUPS THEN
  ASM_REWRITE_TAC[ISOMORPHIC_GROUP_REFL]);;
