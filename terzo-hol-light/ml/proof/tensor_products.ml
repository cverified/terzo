(* ========================================================================= *)
(* Tensor products (blueprint, section "Reductions, equivalences and the     *)
(* perturbation lemmas", subsection "Tensor products").                      *)
(* ========================================================================= *)

needs "proof/reductions.ml";;
needs "proof/cones.ml";;
needs "port/tensor_products.ml";;

(* ------------------------------------------------------------------------- *)
(* Definition "Tensors of chains".                                           *)
(* ------------------------------------------------------------------------- *)

(* the tensor u (x) v of chains u of degree p and v of degree q: the
   bilinear extension of the tensors of generators *)
let tensor_frag = new_definition
  `tensor_frag p q u v =
     frag_extend (\a. frag_extend (\b. frag_of (Tnpr (Deg p a)
       (Deg q b)))
                        v) u`;;

(* ------------------------------------------------------------------------- *)
(* Theorem "Tensor products".                                                *)
(* ------------------------------------------------------------------------- *)

(* sign_power k is 1 for even k and -1 for odd k *)
let SIGN_POWER_DIVIDES = prove
 (`!k. sign_power k = if &2 divides k then &1 else -- &1`,
  GEN_TAC THEN REWRITE_TAC[sign_power] THEN AP_THM_TAC THEN
    AP_THM_TAC THEN
  AP_TERM_TAC THEN
  MP_TAC(SPECL [`k:int`; `&2:int`] QUOTIENT_REMAINDER_INT) THEN
  CONV_TAC INT_REDUCE_CONV THEN
  SPEC_TAC(`quotient_int k (&2)`,`q:int`) THEN
  SPEC_TAC(`remainder_int k (&2)`,`r:int`) THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC
    (ASSUME_TAC o CONJUNCT1)) THEN
  REWRITE_TAC[int_divides] THEN EQ_TAC THENL
   [DISCH_THEN SUBST1_TAC THEN EXISTS_TAC `q:int` THEN INT_ARITH_TAC;
    DISCH_THEN(X_CHOOSE_TAC `m:int`) THEN
    SUBGOAL_THEN `r = &2 * (m - q)` SUBST_ALL_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN
    REWRITE_TAC[INT_ENTIRE; INT_ABS_MUL] THEN
    CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC]);;

(* the sign of a sum and of a difference *)
let SIGN_POWER_ADD = prove
 (`(!a b. sign_power (a + b) = sign_power a * sign_power b) /\
   (!a b. sign_power (a - b) = sign_power a * sign_power b)`,
  REWRITE_TAC[SIGN_POWER_DIVIDES; INT_2_DIVIDES_ADD;
    INT_2_DIVIDES_SUB] THEN
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `&2 divides a` THEN ASM_CASES_TAC `&2 divides b` THEN
  ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

(* the square of a sign, and the signs of 0 and 1 *)
let SIGN_POWER_VALUES = prove
 (`(!k. sign_power k * sign_power k = &1) /\
   sign_power (&0) = &1 /\ sign_power (&1) = -- &1`,
  REWRITE_TAC[SIGN_POWER_DIVIDES] THEN CONJ_TAC THENL
   [GEN_TAC THEN COND_CASES_TAC THEN INT_ARITH_TAC;
    REWRITE_TAC[GSYM(CONJUNCT1 INT_REM_2_DIVIDES)] THEN
    CONV_TAC INT_REDUCE_CONV]);;

(* the membership and the differential of a tensor product on its
   generators *)
let TENSOR_PRODUCT_CLAUSES = prove
 (`(!c d n p q x y.
      complex_member (tensor_product c d) n (Tnpr (Deg p x) (Deg q y))
        <=>
      p + q = n /\ complex_member c p x /\ complex_member d q y) /\
   (!c d n g.
      complex_member (tensor_product c d) n g
      ==> ?p q x y. g = Tnpr (Deg p x) (Deg q y)) /\
   (!c d n p q x y.
      differential (tensor_product c d) n (Tnpr (Deg p x) (Deg q y)) =
      if ~(p + q = n) then zero_combination (n - &1)
      else add_combinations
             (tensor_combinations (differential c p x)
                (generator_combination q y))
             (scale_combination (sign_power p)
                (tensor_combinations (generator_combination p x)
                   (differential d q y))))`,
  REWRITE_TAC[tensor_product; LET_DEF; LET_END_DEF; chain_complex;
    complex_member; differential] THEN
  REPEAT GEN_TAC THEN
    STRUCT_CASES_TAC(SPEC `g:generator` (CONJUNCT1
      generator_CASES)) THEN
    TRY(MAP_EVERY (fun v -> STRUCT_CASES_TAC(SPEC v
      (CONJUNCT1(CONJUNCT2 generator_CASES))))
      [`a0:graded_generator`; `a1:graded_generator`]) THEN
    CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
    REWRITE_TAC[injectivity "generator";
      injectivity "graded_generator"] THEN
    MESON_TAC[]);;

(* the order of tensors with the same degrees: lexicographic *)
let COMPARE_TENSOR_SAME_DEGREES = prove
 (`!p q x1 y1 x2 y2.
     compare_generator (Tnpr (Deg p x1) (Deg q y1))
       (Tnpr (Deg p x2) (Deg q y2)) =
     if ~(compare_generator x1 x2 = &0) then compare_generator x1 x2
     else compare_generator y1 y2`,
  REWRITE_TAC[COMPARE_GENERATOR; COMPARE_GRADED_GENERATOR; compare_int;
    int_compare; INT_LT_REFL; LET_DEF; LET_END_DEF]);;

(* the terms a x (x) m of tensor_combinations for one term (a,x): their
   chain, their generators, and their validity *)
let TENSOR_ROW_TERMS = prove
 (`!p q a x m.
     terms_chain (MAP (\(b,y). (multiply_int a b,
                                Tnpr (Deg p x) (Deg q y))) m) =
     frag_cmul a (frag_extend (\y. frag_of (Tnpr (Deg p x) (Deg q y)))
                   (terms_chain m)) /\
     MAP SND (MAP (\(b,y). (multiply_int a b,
                            Tnpr (Deg p x) (Deg q y))) m) =
     MAP (\y. Tnpr (Deg p x) (Deg q y)) (MAP SND m) /\
     (~(a = &0) /\ valid_terms m
      ==> valid_terms (MAP (\(b,y). (multiply_int a b,
                                    Tnpr (Deg p x) (Deg q y))) m))`,
  REPEAT GEN_TAC THEN SPEC_TAC(`m:(int#generator)list`,
    `m:(int#generator)list`) THEN
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[MAP; terms_chain; FRAG_EXTEND_0; VALID_TERMS_CLAUSES] THEN
  REWRITE_TAC[FRAG_MODULE `frag_cmul a frag_0:generator
    frag = frag_0`] THEN
  STRUCT_CASES_TAC(ISPEC `h:int#generator` PAIR_SURJECTIVE) THEN
  ASM_REWRITE_TAC[MAP; terms_chain; VALID_TERMS_CLAUSES;
    FRAG_EXTEND_ADD;
    FRAG_EXTEND_CMUL; FRAG_EXTEND_OF] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[multiply_int] THEN CONV_TAC FRAG_MODULE; ALL_TAC] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  REWRITE_TAC[multiply_int; INT_ENTIRE] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[MEM_MAP] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[COMPARE_TENSOR_SAME_DEGREES;
    COMPARE_GENERATOR_REFL] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[MEM_MAP] THEN
  ASM_MESON_TAC[]);;

(* the terms of tensor_combinations: their chain, their generators and
   their validity *)
let TENSOR_TERMS = prove
 (`!p q l m.
     terms_chain (list_concat_map (\(a,x).
       MAP (\(b,y). (multiply_int a b,Tnpr (Deg p x) (Deg q y))) m) l) =
     tensor_frag p q (terms_chain l) (terms_chain m) /\
     (!c g. MEM (c,g) (list_concat_map (\(a,x).
              MAP (\(b,y). (multiply_int a b,Tnpr (Deg p x) (Deg q y)))
                m) l)
            ==> ?a x b y. MEM (a,x) l /\ MEM (b,y) m /\
                          g = Tnpr (Deg p x) (Deg q y)) /\
     (valid_terms l /\ valid_terms m
      ==> valid_terms (list_concat_map (\(a,x).
            MAP (\(b,y). (multiply_int a b,Tnpr (Deg p x) (Deg q y)))
              m) l))`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN GEN_TAC THEN
  REWRITE_TAC[list_concat_map; terms_chain; tensor_frag; FRAG_EXTEND_0;
    MEM; VALID_TERMS_CLAUSES] THEN
  STRUCT_CASES_TAC(ISPEC `h:int#generator` PAIR_SURJECTIVE) THEN
  CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o SPEC `m:(int#generator)list`) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[tensor_frag]) THEN
  ASM_REWRITE_TAC[TERMS_CHAIN_APPEND; TENSOR_ROW_TERMS; terms_chain;
    FRAG_EXTEND_ADD; FRAG_EXTEND_CMUL; FRAG_EXTEND_OF; MEM_APPEND;
    VALID_TERMS_CLAUSES; VALID_TERMS_APPEND] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[MEM_MAP; EXISTS_PAIR_THM; PAIR_EQ] THEN ASM_MESON_TAC[];
    STRIP_TAC THEN ASM_SIMP_TAC[TENSOR_ROW_TERMS] THEN
    MAP_EVERY X_GEN_TAC [`g:generator`; `k:generator`] THEN
    REWRITE_TAC[GSYM MAP_o; o_DEF; MEM_MAP; EXISTS_PAIR_THM] THEN
    STRIP_TAC THEN
    FIRST_ASSUM(fun imp -> FIRST_ASSUM(fun th ->
      MP_TAC(MATCH_MP imp th)))
    THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[COMPARE_TENSOR_SAME_DEGREES] THEN
    SUBGOAL_THEN `compare_generator y x'' < &0` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN
       REWRITE_TAC[MEM_MAP; EXISTS_PAIR_THM]
      THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[INT_LT_IMP_NE]]);;

(* the chain of tensor_combinations x y, for any combinations *)
let CHAIN_OF_TENSOR_COMBINATIONS = prove
 (`!x y. chain_of (tensor_combinations x y) =
         tensor_frag (combination_degree x) (combination_degree y)
           (chain_of x) (chain_of y)`,
  REPEAT GEN_TAC THEN
  COMBINATION_CASES_TAC `x:combination` `p:int`
    `l:(int#generator)list` THEN
  COMBINATION_CASES_TAC `y:combination` `q:int`
    `m:(int#generator)list` THEN
  REWRITE_TAC[tensor_combinations] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  REWRITE_TAC[chain_of; combination_degree; TENSOR_TERMS]);;

(* ------------------------------------------------------------------------- *)
(* Theorem "Tensor products".                                                *)
(* ------------------------------------------------------------------------- *)

(* (a) tensor_combinations of valid combinations is valid, with chain the
   tensor of the chains *)
let TENSOR_COMBINATIONS = prove
 (`!c d p q x y.
     combination_in (complex_member c) p x /\
     combination_in (complex_member d) q y
     ==> combination_in (complex_member (tensor_product c d)) (p + q)
           (tensor_combinations x y) /\
         chain_of (tensor_combinations x y) =
         tensor_frag p q (chain_of x) (chain_of y)`,
  REPEAT GEN_TAC THEN
  COMBINATION_CASES_TAC `x:combination` `p':int`
    `l:(int#generator)list` THEN
  COMBINATION_CASES_TAC `y:combination` `q':int`
    `m:(int#generator)list` THEN
  REWRITE_TAC[tensor_combinations] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  REWRITE_TAC[combination_in; chain_of] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[TENSOR_TERMS] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    STRIP_ASSUME_TAC(MATCH_MP (CONJUNCT1(CONJUNCT2(SPEC_ALL
      TENSOR_TERMS)))
      th)) THEN
  ASM_REWRITE_TAC[TENSOR_PRODUCT_CLAUSES] THEN ASM_MESON_TAC[]);;

(* the order of a double linear extension does not matter *)
let FRAG_EXTEND_SWAP = prove
 (`!(k:A->B->C frag) u v.
     frag_extend (\a. frag_extend (\b. k a b) v) u =
     frag_extend (\b. frag_extend (\a. k a b) u) v`,
  REPEAT GEN_TAC THEN CONV_TAC SYM_CONV THEN
  MP_TAC(ISPEC `\u. frag_extend (\b. frag_extend (\a.
    (k:A->B->C frag) a b)
    u) (v:B frag)` FRAG_EXTEND_OF_LINEAR) THEN
  REWRITE_TAC[FRAG_EXTEND_0; FRAG_EXTEND_SUB; FRAG_EXTEND_POINTWISE;
    FRAG_EXTEND_OF] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC FRAG_EXTEND_EQ_0 THEN REWRITE_TAC[];
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REWRITE_TAC[ETA_AX]]);;

(* tensor_frag on generators, and its bilinearity *)
let TENSOR_FRAG_CLAUSES = prove
 (`(!p q a b. tensor_frag p q (frag_of a) (frag_of b) =
              frag_of (Tnpr (Deg p a) (Deg q b))) /\
   (!p q (f:A->generator frag) u v.
      tensor_frag p q (frag_extend f u) v =
                frag_extend (\a. tensor_frag p q (f a) v) u) /\
   (!p q (g:A->generator frag) u v.
      tensor_frag p q u (frag_extend g v) =
                frag_extend (\b. tensor_frag p q u (g b)) v) /\
   (!p q v. tensor_frag p q frag_0 v = frag_0) /\
   (!p q u. tensor_frag p q u frag_0 = frag_0) /\
   (!p q u1 u2 v. tensor_frag p q (frag_add u1 u2) v =
                  frag_add (tensor_frag p q u1 v) (tensor_frag p
                    q u2 v)) /\
   (!p q u1 u2 v. tensor_frag p q (frag_sub u1 u2) v =
                  frag_sub (tensor_frag p q u1 v) (tensor_frag p
                    q u2 v)) /\
   (!p q u v. tensor_frag p q (frag_neg u) v =
              frag_neg (tensor_frag p q u v)) /\
   (!p q k u v. tensor_frag p q (frag_cmul k u) v =
                frag_cmul k (tensor_frag p q u v)) /\
   (!p q u v1 v2. tensor_frag p q u (frag_add v1 v2) =
                  frag_add (tensor_frag p q u v1) (tensor_frag p
                    q u v2)) /\
   (!p q u v1 v2. tensor_frag p q u (frag_sub v1 v2) =
                  frag_sub (tensor_frag p q u v1) (tensor_frag p
                    q u v2)) /\
   (!p q u v. tensor_frag p q u (frag_neg v) =
              frag_neg (tensor_frag p q u v)) /\
   (!p q k u v. tensor_frag p q u (frag_cmul k v) =
                frag_cmul k (tensor_frag p q u v))`,
  REWRITE_TAC[tensor_frag; FRAG_EXTEND_OF; FRAG_EXTEND_FRAG_EXTEND;
    FRAG_EXTEND_0; FRAG_EXTEND_ADD; FRAG_EXTEND_SUB; FRAG_EXTEND_NEG;
    FRAG_EXTEND_CMUL; FRAG_EXTEND_POINTWISE] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[FRAG_EXTEND_SWAP];
    MATCH_MP_TAC FRAG_EXTEND_EQ_0 THEN REWRITE_TAC[]]);;

(* tensor_frag as the linear extension of its values on generators in
   each argument *)
let TENSOR_FRAG_GENERATORS = prove
 (`(!p q u v. tensor_frag p q u v =
              frag_extend (\a. tensor_frag p q (frag_of a) v) u) /\
   (!p q u v. tensor_frag p q u v =
              frag_extend (\b. tensor_frag p q u (frag_of b)) v)`,
  CONJ_TAC THEN REPEAT GEN_TAC THENL
   [GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [FRAG_EXPANSION];
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [FRAG_EXPANSION]] THEN
  REWRITE_TAC[TENSOR_FRAG_CLAUSES]);;

(* (b) the differential of the tensor product on tensors of chains:
   d (u (x) v) = d u (x) v + (-1)^p u (x) d v *)
let TENSOR_PRODUCT_DIFFERENTIAL = prove
 (`!c d p q u v.
     valid_complex c /\ valid_complex d /\
     u IN group_carrier (FST (complex_of c) p) /\
     v IN group_carrier (FST (complex_of d) q)
     ==> SND (complex_of (tensor_product c d)) (p + q)
       (tensor_frag p q u v) =
         frag_add (tensor_frag (p - &1) q (SND (complex_of c) p u) v)
           (frag_cmul (sign_power p)
              (tensor_frag p (q - &1) u (SND (complex_of d) q v)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM] THEN
  REWRITE_TAC[VALID_COMPLEX_DIFFERENTIAL] THEN STRIP_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [CONJUNCT1
    TENSOR_FRAG_GENERATORS]
  THEN
  GEN_REWRITE_TAC (RAND_CONV o RAND_CONV o RAND_CONV)
    [CONJUNCT1 TENSOR_FRAG_GENERATORS] THEN
  REWRITE_TAC[SND_COMPLEX_OF; TENSOR_FRAG_CLAUSES;
    FRAG_EXTEND_FRAG_EXTEND;
    GSYM FRAG_EXTEND_POINTWISE] THEN
  MATCH_MP_TAC FRAG_EXTEND_EQ THEN X_GEN_TAC `a:generator` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `complex_member c p a` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  BETA_TAC THEN
  MAP_EVERY (fun c -> GEN_REWRITE_TAC c [CONJUNCT2
    TENSOR_FRAG_GENERATORS])
    [LAND_CONV o RAND_CONV; RAND_CONV o LAND_CONV] THEN
  REWRITE_TAC[TENSOR_FRAG_CLAUSES; FRAG_EXTEND_FRAG_EXTEND;
    GSYM FRAG_EXTEND_POINTWISE] THEN
  MATCH_MP_TAC FRAG_EXTEND_EQ THEN X_GEN_TAC `b:generator` THEN
  DISCH_TAC THEN BETA_TAC THEN
  SUBGOAL_THEN `complex_member d q b` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[TENSOR_FRAG_CLAUSES; FRAG_EXTEND_OF;
    TENSOR_PRODUCT_CLAUSES] THEN
  MP_TAC(ISPECL [`c:chain_complex`; `d:chain_complex`;
    `p - &1`; `q:int`;
    `differential c p a`; `generator_combination q b`]
    TENSOR_COMBINATIONS) THEN
  MP_TAC(ISPECL [`c:chain_complex`; `d:chain_complex`;
    `p:int`; `q - &1`;
    `generator_combination p a`; `differential d q b`]
    TENSOR_COMBINATIONS) THEN
  ASM_SIMP_TAC[COMBINATION_GENERATOR;
    CHAIN_OF_GENERATOR_COMBINATION] THEN
  REWRITE_TAC[INT_ARITH `(p - &1) + q = (p + q) - &1`;
    INT_ARITH `p + (q - &1) = (p + q) - &1`] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`complex_member (tensor_product c d)`; `(p + q) - &1`;
    `sign_power p`; `tensor_combinations (generator_combination p a)
      (differential d q b)`] COMBINATION_SCALE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`complex_member (tensor_product c d)`; `(p + q) - &1`;
    `tensor_combinations (differential c p a)
      (generator_combination q b)`;
    `scale_combination (sign_power p) (tensor_combinations
      (generator_combination p a) (differential d q b))`]
    COMBINATION_ADD) THEN
  ASM_SIMP_TAC[]);;

(* (b) the tensor product of valid complexes is valid *)
let VALID_TENSOR_PRODUCT = prove
 (`!c d. valid_complex c /\ valid_complex d
         ==> valid_complex (tensor_product c d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  GEN_REWRITE_TAC I [VALID_COMPLEX_DIFFERENTIAL] THEN
  CONJ_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MP_TAC th THEN
    STRIP_ASSUME_TAC(MATCH_MP (CONJUNCT1(CONJUNCT2
      TENSOR_PRODUCT_CLAUSES))
      th)) THEN
  ASM_REWRITE_TAC[CONJUNCT1 TENSOR_PRODUCT_CLAUSES] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o GSYM) THEN ASM_REWRITE_TAC[] THENL
   [REWRITE_TAC[TENSOR_PRODUCT_CLAUSES] THEN
    MP_TAC(ISPECL [`c:chain_complex`; `d:chain_complex`;
      `p - &1`; `q:int`;
      `differential c p x`; `generator_combination q y`]
      TENSOR_COMBINATIONS) THEN
    MP_TAC(ISPECL [`c:chain_complex`; `d:chain_complex`;
      `p:int`; `q - &1`;
      `generator_combination p x`; `differential d q y`]
      TENSOR_COMBINATIONS) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[VALID_COMPLEX_DIFFERENTIAL]) THEN
    ASM_SIMP_TAC[COMBINATION_GENERATOR] THEN
    REWRITE_TAC[INT_ARITH `(p - &1) + q = (p + q) - &1`;
      INT_ARITH `p + (q - &1) = (p + q) - &1`] THEN
    MESON_TAC[COMBINATION_ADD; COMBINATION_SCALE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `chain_of (differential (tensor_product c d) (p + q)
      (Tnpr (Deg p x) (Deg q y))) =
    SND (complex_of (tensor_product c d)) (p + q)
      (tensor_frag p q (frag_of x) (frag_of y))`
  SUBST1_TAC THENL
   [REWRITE_TAC[SND_COMPLEX_OF; TENSOR_FRAG_CLAUSES; FRAG_EXTEND_OF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `frag_of x IN group_carrier (FST (complex_of c) p) /\
    frag_of y IN group_carrier (FST (complex_of d) q)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[CARRIER_CLAUSES]; ALL_TAC] THEN
  ASM_SIMP_TAC[TENSOR_PRODUCT_DIFFERENTIAL; SND_COMPLEX_OF_CLAUSES] THEN
  MP_TAC(ISPECL [`c:chain_complex`; `d:chain_complex`;
    `p - &1`; `q:int`;
    `SND (complex_of c) p (frag_of x)`; `frag_of (y:generator)`]
    TENSOR_PRODUCT_DIFFERENTIAL) THEN
  MP_TAC(ISPECL [`c:chain_complex`; `d:chain_complex`;
    `p:int`; `q - &1`;
    `frag_of (x:generator)`; `SND (complex_of d) q (frag_of y)`]
    TENSOR_PRODUCT_DIFFERENTIAL) THEN
  ASM_SIMP_TAC[COMPLEX_OF_CARRIER] THEN
  REWRITE_TAC[INT_ARITH `(p - &1) + q = (p + q) - &1`;
    INT_ARITH `p + (q - &1) = (p + q) - &1`] THEN
  REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `SND (complex_of c) (p - &1) (SND (complex_of c) p (frag_of x)) =
    frag_0 /\
    SND (complex_of d) (q - &1) (SND (complex_of d) q (frag_of y)) =
    frag_0`
  (fun th -> REWRITE_TAC[th]) THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[VALID_COMPLEX_DIFFERENTIAL]) THEN
    GEN_REWRITE_TAC (BINOP_CONV o LAND_CONV o RAND_CONV o RATOR_CONV)
      [SND_COMPLEX_OF]
    THEN REWRITE_TAC[FRAG_EXTEND_OF] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[TENSOR_FRAG_CLAUSES; SIGN_POWER_ADD;
    SIGN_POWER_VALUES] THEN
  CONV_TAC FRAG_MODULE);;

(* the meaning of a tensor product of maps does not depend on the
   degree: the value on a tensor only depends on the degrees of its
   factors *)
let MAP_FRAG_TENSOR_MAPS_DEGREE = prove
 (`!s t f g n m. map_frag (tensor_maps s t f g) n =
                 map_frag (tensor_maps s t f g) m`,
  REPEAT GEN_TAC THEN
    REWRITE_TAC[tensor_maps; LET_DEF; LET_END_DEF] THEN
  COND_CASES_TAC THEN
  ASM_SIMP_TAC[MAP_FRAG_IS_ZERO; ZERO_MAP_PARTS; FUN_EQ_THM] THEN
  REWRITE_TAC[MAP_ON_GENERATORS_PARTS] THEN GEN_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  X_GEN_TAC `x:generator` THEN
  STRUCT_CASES_TAC(SPEC `x:generator` (CONJUNCT1 generator_CASES)) THEN
  TRY(MAP_EVERY (fun v -> STRUCT_CASES_TAC(SPEC v
    (CONJUNCT1(CONJUNCT2 generator_CASES))))
    [`a0:graded_generator`; `a1:graded_generator`]) THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  REWRITE_TAC[COMBINATION_ZERO]);;

(* (c) the tensor product of valid maps is valid on the tensor products
   of their sources and targets, with the Koszul sign *)
let VALID_TENSOR_MAPS = prove
 (`!s t f g.
     valid_map f /\ valid_map g /\
     complex_member s =
     complex_member (tensor_product (map_source f) (map_source g)) /\
     complex_member t =
     complex_member (tensor_product (map_target f) (map_target g))
     ==> valid_map (tensor_maps s t f g) /\
         map_source (tensor_maps s t f g) = s /\
         map_target (tensor_maps s t f g) = t /\
         map_degree (tensor_maps s t f g) = map_degree f + map_degree g
           /\
         !p q u v.
           u IN group_carrier (FST (complex_of (map_source f)) p) /\
           v IN group_carrier (FST (complex_of (map_source g)) q)
           ==> map_frag (tensor_maps s t f g) (p + q)
             (tensor_frag p q u v) =
               frag_cmul (sign_power (map_degree g * p))
                 (tensor_frag (p + map_degree f) (q + map_degree g)
                    (map_frag f p u) (map_frag g q v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[tensor_maps; LET_DEF; LET_END_DEF] THEN
  COND_CASES_TAC THENL
   [REWRITE_TAC[VALID_ZERO_MAP; ZERO_MAP_PARTS] THEN
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[MAP_FRAG_IS_ZERO; ZERO_MAP_PARTS] THEN
    FIRST_X_ASSUM DISJ_CASES_TAC THEN
    ASM_SIMP_TAC[MAP_FRAG_IS_ZERO; TENSOR_FRAG_CLAUSES] THEN
    CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  REWRITE_TAC[MAP_ON_GENERATORS_PARTS] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[VALID_MAP_ALT]) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VALID_MAP_ON_GENERATORS THEN REPEAT GEN_TAC THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> MP_TAC th THEN STRIP_ASSUME_TAC(MATCH_MP
      (CONJUNCT1(CONJUNCT2 TENSOR_PRODUCT_CLAUSES)) th)) THEN
    ASM_REWRITE_TAC[TENSOR_PRODUCT_CLAUSES] THEN STRIP_TAC THEN
    CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
    MATCH_MP_TAC(MESON[COMBINATION_SCALE]
     `!m n c x. combination_in m n x
                ==> combination_in m n (scale_combination c x)`) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    SUBST1_TAC(INT_ARITH `(p + q) + map_degree f + map_degree g =
      (p + map_degree f) + (q + map_degree g)`) THEN
    MATCH_MP_TAC(MESON[TENSOR_COMBINATIONS]
     `!c d p q x y.
        combination_in (complex_member c) p x /\
        combination_in (complex_member d) q y
        ==> combination_in (complex_member (tensor_product c d)) (p + q)
              (tensor_combinations x y)`) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [tensor_frag] THEN
  REWRITE_TAC[FRAG_EXTEND_FRAG_EXTEND; FRAG_EXTEND_OF] THEN
  REWRITE_TAC[map_frag; TENSOR_FRAG_CLAUSES;
    GSYM FRAG_EXTEND_POINTWISE] THEN
  MATCH_MP_TAC FRAG_EXTEND_EQ THEN X_GEN_TAC `a:generator` THEN
  DISCH_TAC THEN BETA_TAC THEN
  REWRITE_TAC[GSYM FRAG_EXTEND_POINTWISE] THEN
  MATCH_MP_TAC FRAG_EXTEND_EQ THEN X_GEN_TAC `b:generator` THEN
  DISCH_TAC THEN BETA_TAC THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  REWRITE_TAC[CHAIN_OF_SCALE_COMBINATION;
    CHAIN_OF_TENSOR_COMBINATIONS] THEN
  SUBGOAL_THEN `complex_member (map_source f) p a /\
                complex_member (map_source g) q b`
                  STRIP_ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_MESON_TAC[COMBINATION_DEGREE]);;

(* the Koszul rule of VALID_TENSOR_MAPS, in any degree *)
let TENSOR_MAPS_FRAG = prove
 (`!s t f g n p q u v.
     valid_map f /\ valid_map g /\
     complex_member s =
     complex_member (tensor_product (map_source f) (map_source g)) /\
     complex_member t =
     complex_member (tensor_product (map_target f) (map_target g)) /\
     u IN group_carrier (FST (complex_of (map_source f)) p) /\
     v IN group_carrier (FST (complex_of (map_source g)) q)
     ==> map_frag (tensor_maps s t f g) n (tensor_frag p q u v) =
         frag_cmul (sign_power (map_degree g * p))
           (tensor_frag (p + map_degree f) (q + map_degree g)
              (map_frag f p u) (map_frag g q v))`,
  REPEAT STRIP_TAC THEN
  SUBST1_TAC(SPECL [`s:chain_complex`; `t:chain_complex`;
    `f:linear_map`;
    `g:linear_map`; `n:int`;
      `p + q:int`] MAP_FRAG_TENSOR_MAPS_DEGREE) THEN
  MP_TAC(SPECL [`s:chain_complex`; `t:chain_complex`; `f:linear_map`;
    `g:linear_map`] VALID_TENSOR_MAPS) THEN
  ASM_SIMP_TAC[]);;

(* proves an equation of chains with coefficients made of signs, by
   cases on the parities of the exponents *)
let SIGN_CASES_TAC =
  REWRITE_TAC[SIGN_POWER_DIVIDES; INT_2_DIVIDES_ADD; INT_2_DIVIDES_SUB;
    INT_2_DIVIDES_MUL] THEN
  REWRITE_TAC[GSYM(CONJUNCT1 INT_REM_2_DIVIDES)] THEN
  CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[INT_REM_2_DIVIDES] THEN
  W(fun (_,w) -> let ts = setify (find_terms (fun t ->
       try fst(dest_const(rator(rator t))) = "divides" with _
         -> false) w)
     in MAP_EVERY ASM_CASES_TAC ts) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC FRAG_MODULE;;

(* (c) (F (x) G)(F' (x) G') = (-1)^(|G| |F'|) F F' (x) G G' *)
let TENSOR_MAPS_COMPOSE = prove
 (`!s t w f g f' g'.
     valid_map f /\ valid_map g /\ valid_map f' /\ valid_map g' /\
     map_source f = map_target f' /\ map_source g = map_target g' /\
     s = tensor_product (map_source f') (map_source g') /\
     t = tensor_product (map_target f') (map_target g') /\
     w = tensor_product (map_target f) (map_target g)
     ==> !n x.
           x IN group_carrier (FST (complex_of s) n)
           ==> map_frag (tensor_maps t w f g)
                 (n + map_degree f' + map_degree g')
                 (map_frag (tensor_maps s t f' g') n x) =
               frag_cmul (sign_power (map_degree g * map_degree f'))
                 (map_frag (tensor_maps s w (compose_maps f f')
                              (compose_maps g g')) n x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN
  REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM] THEN
  MATCH_MP_TAC FRAG_INDUCTION THEN
  REWRITE_TAC[MAP_FRAG_CLAUSES; IN_ELIM_THM] THEN
  CONJ_TAC THENL [CONV_TAC FRAG_MODULE; ALL_TAC] THEN
  CONJ_TAC THENL [ALL_TAC; REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC FRAG_MODULE] THEN
  X_GEN_TAC `h:generator` THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MP_TAC th THEN STRIP_ASSUME_TAC(MATCH_MP
      (CONJUNCT1(CONJUNCT2 TENSOR_PRODUCT_CLAUSES)) th)) THEN
  ASM_REWRITE_TAC[TENSOR_PRODUCT_CLAUSES] THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM(CONJUNCT1 TENSOR_FRAG_CLAUSES)] THEN
  MP_TAC(SPECL [`f:linear_map`; `f':linear_map`]
    VALID_COMPOSE_MAPS) THEN
  MP_TAC(SPECL [`g:linear_map`; `g':linear_map`]
    VALID_COMPOSE_MAPS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `frag_of x IN group_carrier (FST (complex_of (map_source f')) p) /\
    frag_of y IN group_carrier (FST (complex_of (map_source g')) q)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[CARRIER_CLAUSES]; ALL_TAC] THEN
  MP_TAC(ISPECL [`s:chain_complex`; `w:chain_complex`;
    `compose_maps f f'`; `compose_maps g g'`; `n:int`; `p:int`; `q:int`;
    `frag_of (x:generator)`; `frag_of (y:generator)`]
      TENSOR_MAPS_FRAG) THEN
  MP_TAC(ISPECL [`s:chain_complex`; `t:chain_complex`;
    `f':linear_map`; `g':linear_map`; `n:int`; `p:int`; `q:int`;
    `frag_of (x:generator)`; `frag_of (y:generator)`]
      TENSOR_MAPS_FRAG) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`t:chain_complex`; `w:chain_complex`;
    `f:linear_map`; `g:linear_map`; `n + map_degree f' + map_degree g'`;
    `p + map_degree f'`; `q + map_degree g'`;
    `map_frag f' p (frag_of (x:generator))`;
    `map_frag g' q (frag_of (y:generator))`] TENSOR_MAPS_FRAG) THEN
  ASM_SIMP_TAC[MAP_FRAG_CARRIER] THEN
  REWRITE_TAC[MAP_FRAG_CLAUSES] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[INT_ADD_ASSOC; INT_ADD_LDISTRIB; INT_ADD_RDISTRIB] THEN
  SIGN_CASES_TAC);;

(* (c) d (F (x) G) - (-1)^(|F| + |G|) (F (x) G) d =
   (d F - (-1)^|F| F d) (x) G + (-1)^|F| F (x) (d G - (-1)^|G| G d),
   on tensors of chains *)
let TENSOR_MAPS_DIFFERENTIAL = prove
 (`!s t f g p q u v.
     valid_map f /\ valid_map g /\
     valid_complex (map_source f) /\ valid_complex (map_target f) /\
     valid_complex (map_source g) /\ valid_complex (map_target g) /\
     s = tensor_product (map_source f) (map_source g) /\
     t = tensor_product (map_target f) (map_target g) /\
     u IN group_carrier (FST (complex_of (map_source f)) p) /\
     v IN group_carrier (FST (complex_of (map_source g)) q)
     ==> frag_sub
           (SND (complex_of t) ((p + q) + map_degree f + map_degree g)
              (map_frag (tensor_maps s t f g) (p + q)
                (tensor_frag p q u v)))
           (frag_cmul (sign_power (map_degree f + map_degree g))
              (map_frag (tensor_maps s t f g) ((p + q) - &1)
                 (SND (complex_of s) (p + q) (tensor_frag p q u v)))) =
         frag_cmul (sign_power (map_degree g * p))
           (frag_add
              (tensor_frag ((p + map_degree f) - &1) (q + map_degree g)
                 (frag_sub
                    (SND (complex_of (map_target f)) (p + map_degree f)
                       (map_frag f p u))
                    (frag_cmul (sign_power (map_degree f))
                       (map_frag f (p - &1)
                          (SND (complex_of (map_source f)) p u))))
                 (map_frag g q v))
              (frag_cmul (sign_power (p + map_degree f))
                 (tensor_frag (p + map_degree f)
                   ((q + map_degree g) - &1)
                    (map_frag f p u)
                    (frag_sub
                       (SND (complex_of (map_target g))
                         (q + map_degree g)
                          (map_frag g q v))
                       (frag_cmul (sign_power (map_degree g))
                          (map_frag g (q - &1)
                             (SND (complex_of (map_source g))
                               q v)))))))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[TENSOR_MAPS_FRAG] THEN
  SUBST1_TAC(INT_ARITH `(p + q) + map_degree f + map_degree g =
    (p + map_degree f) + (q + map_degree g)`) THEN
  ASM_SIMP_TAC[TENSOR_PRODUCT_DIFFERENTIAL; SND_COMPLEX_OF_CLAUSES;
    MAP_FRAG_CARRIER; MAP_FRAG_CLAUSES] THEN
  ASM_SIMP_TAC[TENSOR_MAPS_FRAG; COMPLEX_OF_CARRIER] THEN
  REWRITE_TAC[INT_ARITH `(p - &1) + k = (p + k) - &1`] THEN
  REWRITE_TAC[TENSOR_FRAG_CLAUSES; INT_SUB_LDISTRIB; INT_MUL_RID] THEN
  SIGN_CASES_TAC);;

(* the tensor of chains of C_p and D_q is a chain of (C (x) D)_(p+q) *)
let TENSOR_FRAG_CARRIER = prove
 (`!c d p q u v.
     u IN group_carrier (FST (complex_of c) p) /\
     v IN group_carrier (FST (complex_of d) q)
     ==> tensor_frag p q u v IN
         group_carrier (FST (complex_of (tensor_product c d)) (p + q))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM] THEN
  STRIP_TAC THEN REWRITE_TAC[tensor_frag] THEN
  MATCH_MP_TAC FRAG_SUPPORT_FRAG_EXTEND_SUBSET THEN
  EXISTS_TAC `{g | complex_member c p g}` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC FRAG_SUPPORT_FRAG_EXTEND_SUBSET THEN
  EXISTS_TAC `{g | complex_member d q g}` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[IN_ELIM_THM; FRAG_SUPPORT_OF; SING_SUBSET;
    TENSOR_PRODUCT_CLAUSES] THEN
  ASM_SIMP_TAC[]);;

(* a property of the chains of (C (x) D)_n holds when it holds for 0,
   is closed under subtraction, and holds for the tensors of chains of
   C_p and D_q with p + q = n *)
let TENSOR_CARRIER_INDUCT = prove
 (`!c d n P.
     P frag_0 /\ (!x y. P x /\ P y ==> P (frag_sub x y)) /\
     (!p q u v. p + q = n /\
                u IN group_carrier (FST (complex_of c) p) /\
                v IN group_carrier (FST (complex_of d) q)
                ==> P (tensor_frag p q u v))
     ==> !x. x IN group_carrier (FST (complex_of
       (tensor_product c d)) n)
             ==> P x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM] THEN
  MATCH_MP_TAC FRAG_INDUCTION THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `h:generator` THEN
  DISCH_THEN(fun th -> MP_TAC th THEN STRIP_ASSUME_TAC(MATCH_MP
      (CONJUNCT1(CONJUNCT2 TENSOR_PRODUCT_CLAUSES)) th)) THEN
  ASM_REWRITE_TAC[TENSOR_PRODUCT_CLAUSES] THEN
  ASM_MESON_TAC[TENSOR_FRAG_CLAUSES; CARRIER_CLAUSES]);;

(* the tensor product of chain maps is a chain map *)
let VALID_CHAIN_MAP_TENSOR = prove
 (`!s t f g.
     valid_chain_map f /\ valid_chain_map g /\
     valid_complex (map_source f) /\ valid_complex (map_target f) /\
     valid_complex (map_source g) /\ valid_complex (map_target g) /\
     s = tensor_product (map_source f) (map_source g) /\
     t = tensor_product (map_target f) (map_target g)
     ==> valid_chain_map (tensor_maps s t f g)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[VALID_CHAIN_MAP_ALT] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`s:chain_complex`; `t:chain_complex`; `f:linear_map`;
    `g:linear_map`] VALID_TENSOR_MAPS) THEN
  ASM_REWRITE_TAC[INT_ADD_RID] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN GEN_TAC THEN
  MATCH_MP_TAC TENSOR_CARRIER_INDUCT THEN
  REWRITE_TAC[MAP_FRAG_CLAUSES; SND_COMPLEX_OF_CLAUSES] THEN
  SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  MP_TAC(SPECL [`s:chain_complex`; `t:chain_complex`; `f:linear_map`;
    `g:linear_map`; `p:int`; `q:int`; `u:generator frag`;
    `v:generator frag`] TENSOR_MAPS_DIFFERENTIAL) THEN
  ASM_SIMP_TAC[INT_ADD_RID; SIGN_POWER_VALUES;
    INT_MUL_LZERO] THEN
  REWRITE_TAC[FRAG_MODULE `frag_cmul (&1) x = x:generator frag`] THEN
  REWRITE_TAC[FRAG_MODULE `frag_sub x x = frag_0:generator frag`] THEN
  REWRITE_TAC[TENSOR_FRAG_CLAUSES;
    FRAG_MODULE `frag_add frag_0 (frag_cmul c frag_0) =
      frag_0:generator frag`] THEN
  MATCH_ACCEPT_TAC(MESON[FRAG_MODULE
    `frag_add (frag_sub x y) y = x:generator frag`;
    FRAG_MODULE `frag_add frag_0 y = y:generator frag`]
    `frag_sub x y = frag_0 ==> x:generator frag = y`));;

(* the identity map means the identity, from c to c in degree 0 *)
let MAP_FRAG_IDENTITY_MAP = prove
 (`!c n x. map_frag (identity_map c) n x = x /\
           map_source (identity_map c) = c /\
           map_target (identity_map c) = c /\
           map_degree (identity_map c) = &0`,
  REWRITE_TAC[map_frag; identity_map; APPLY_MAP_ACTION; map_source;
    map_target; map_degree] THEN
  REWRITE_TAC[CHAIN_OF_GENERATOR_COMBINATION; ETA_AX] THEN
  MP_TAC(ISPECL [`\c:generator frag. frag_extend frag_of c = c`;
    `(:generator)`] FRAG_INDUCTION) THEN
  REWRITE_TAC[SUBSET_UNIV; FRAG_EXTEND_0; FRAG_EXTEND_OF;
    FRAG_EXTEND_SUB] THEN
  SIMP_TAC[]);;

(* the maps of the tensor product of reductions r1 : c1 => d1 and
   r2 : c2 => d2: f = f1 (x) f2 and g = g1 (x) g2 are chain maps, h is
   a map of degree 1, and on tensors of chains f, g and
   h = h1 (x) g2 f2 + 1 (x) h2 are given by the Koszul rule *)
let TENSOR_REDUCTION_MAPS = prove
 (`!c1 d1 f1 g1 h1 c2 d2 f2 g2 h2 top bottom.
     valid_reduction (Rdct c1 d1 f1 g1 h1) /\
     valid_reduction (Rdct c2 d2 f2 g2 h2) /\
     top = tensor_product c1 c2 /\ bottom = tensor_product d1 d2
     ==> valid_chain_map (tensor_maps top bottom f1 f2) /\
         map_source (tensor_maps top bottom f1 f2) = top /\
         map_target (tensor_maps top bottom f1 f2) = bottom /\
         valid_chain_map (tensor_maps bottom top g1 g2) /\
         map_source (tensor_maps bottom top g1 g2) = bottom /\
         map_target (tensor_maps bottom top g1 g2) = top /\
         valid_map (memoize_map (add_maps
           (tensor_maps top top h1 (compose_maps g2 f2))
           (tensor_maps top top (identity_map c1) h2))) /\
         map_degree (memoize_map (add_maps
           (tensor_maps top top h1 (compose_maps g2 f2))
           (tensor_maps top top (identity_map c1) h2))) = &1 /\
         map_source (memoize_map (add_maps
           (tensor_maps top top h1 (compose_maps g2 f2))
           (tensor_maps top top (identity_map c1) h2))) = top /\
         map_target (memoize_map (add_maps
           (tensor_maps top top h1 (compose_maps g2 f2))
           (tensor_maps top top (identity_map c1) h2))) = top /\
         (!n p q u v.
            u IN group_carrier (FST (complex_of c1) p) /\
            v IN group_carrier (FST (complex_of c2) q)
            ==> map_frag (tensor_maps top bottom f1 f2) n
                  (tensor_frag p q u v) =
                tensor_frag p q (map_frag f1 p u) (map_frag f2 q v)) /\
         (!n p q u v.
            u IN group_carrier (FST (complex_of d1) p) /\
            v IN group_carrier (FST (complex_of d2) q)
            ==> map_frag (tensor_maps bottom top g1 g2) n
                  (tensor_frag p q u v) =
                tensor_frag p q (map_frag g1 p u) (map_frag g2 q v)) /\
         (!n p q u v.
            p + q = n /\
            u IN group_carrier (FST (complex_of c1) p) /\
            v IN group_carrier (FST (complex_of c2) q)
            ==> map_frag (memoize_map (add_maps
                  (tensor_maps top top h1 (compose_maps g2 f2))
                  (tensor_maps top top (identity_map c1) h2))) n
                  (tensor_frag p q u v) =
                frag_add
                  (tensor_frag (p + &1) q (map_frag h1 p u)
                     (map_frag g2 q (map_frag f2 q v)))
                  (frag_cmul (sign_power p)
                     (tensor_frag p (q + &1) u (map_frag h2 q v))))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[valid_reduction] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
  SUBGOAL_THEN `valid_map f1 /\ map_degree f1 = &0 /\
    valid_map g1 /\ map_degree g1 = &0 /\
    valid_map f2 /\ map_degree f2 = &0 /\
    valid_map g2 /\ map_degree g2 = &0` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[valid_chain_map]; ALL_TAC] THEN
  MP_TAC(SPECL [`tensor_product c1 c2`; `tensor_product d1 d2`;
    `f1:linear_map`; `f2:linear_map`] VALID_CHAIN_MAP_TENSOR) THEN
  MP_TAC(SPECL [`tensor_product d1 d2`; `tensor_product c1 c2`;
    `g1:linear_map`; `g2:linear_map`] VALID_CHAIN_MAP_TENSOR) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`g2:linear_map`; `f2:linear_map`]
    VALID_COMPOSE_MAPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`tensor_product c1 c2`; `tensor_product c1 c2`;
    `h1:linear_map`; `compose_maps g2 f2`] VALID_TENSOR_MAPS) THEN
  MP_TAC(SPECL [`tensor_product c1 c2`; `tensor_product c1 c2`;
    `identity_map c1`; `h2:linear_map`] VALID_TENSOR_MAPS) THEN
  MP_TAC(SPECL [`tensor_product c1 c2`; `tensor_product d1 d2`;
    `f1:linear_map`; `f2:linear_map`] VALID_TENSOR_MAPS) THEN
  MP_TAC(SPECL [`tensor_product d1 d2`; `tensor_product c1 c2`;
    `g1:linear_map`; `g2:linear_map`] VALID_TENSOR_MAPS) THEN
  ASM_REWRITE_TAC[MAP_FRAG_IDENTITY_MAP; VALID_IDENTITY_MAP] THEN
  REWRITE_TAC[INT_ADD_RID; INT_ADD_LID] THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`tensor_maps (tensor_product c1 c2)
    (tensor_product c1 c2)
      h1 (compose_maps g2 f2)`;
    `tensor_maps (tensor_product c1 c2) (tensor_product c1 c2)
      (identity_map c1) h2`] VALID_ADD_MAPS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  MP_TAC(ISPEC `add_maps
      (tensor_maps (tensor_product c1 c2) (tensor_product c1 c2)
        h1 (compose_maps g2 f2))
      (tensor_maps (tensor_product c1 c2) (tensor_product c1 c2)
        (identity_map c1) h2)` VALID_MEMOIZE_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  STRIP_TAC THENL
   [MP_TAC(ISPECL [`tensor_product c1 c2`; `tensor_product d1 d2`;
      `f1:linear_map`; `f2:linear_map`; `n:int`; `p:int`; `q:int`;
      `u:generator frag`; `v:generator frag`] TENSOR_MAPS_FRAG);
    MP_TAC(ISPECL [`tensor_product d1 d2`; `tensor_product c1 c2`;
      `g1:linear_map`; `g2:linear_map`; `n:int`; `p:int`; `q:int`;
      `u:generator frag`; `v:generator frag`] TENSOR_MAPS_FRAG);
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
    MP_TAC(ISPECL [`c1:chain_complex`; `c2:chain_complex`; `p:int`;
      `q:int`; `u:generator frag`; `v:generator frag`]
      TENSOR_FRAG_CARRIER) THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`tensor_product c1 c2`; `tensor_product c1 c2`;
      `identity_map c1`; `h2:linear_map`; `p + q:int`; `p:int`; `q:int`;
      `u:generator frag`; `v:generator frag`] TENSOR_MAPS_FRAG) THEN
    MP_TAC(ISPECL [`tensor_product c1 c2`; `tensor_product c1 c2`;
      `h1:linear_map`; `compose_maps g2 f2`; `p + q:int`; `p:int`;
      `q:int`; `u:generator frag`; `v:generator frag`]
      TENSOR_MAPS_FRAG) THEN
    ASM_REWRITE_TAC[MAP_FRAG_IDENTITY_MAP; VALID_IDENTITY_MAP] THEN
    ASM_SIMP_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC)] THEN
  ASM_REWRITE_TAC[MAP_FRAG_IDENTITY_MAP; INT_ADD_RID; INT_ADD_LID;
    INT_MUL_LZERO; INT_MUL_LID; SIGN_POWER_VALUES;
    FRAG_MODULE `frag_cmul (&1) x = x:generator frag`]);;

(* TENSOR_PRODUCT_DIFFERENTIAL in a degree n with p + q = n *)
let TENSOR_DIFFERENTIAL_AT = prove
 (`!c d n p q u v.
     valid_complex c /\ valid_complex d /\ p + q = n /\
     u IN group_carrier (FST (complex_of c) p) /\
     v IN group_carrier (FST (complex_of d) q)
     ==> SND (complex_of (tensor_product c d)) n (tensor_frag p q u v) =
         frag_add (tensor_frag (p - &1) q (SND (complex_of c) p u) v)
           (frag_cmul (sign_power p)
              (tensor_frag p (q - &1) u (SND (complex_of d) q v)))`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[TENSOR_PRODUCT_DIFFERENTIAL]);;

(* (d) the tensor product of valid reductions is a valid reduction between
   the tensor products of the tops and of the bottoms *)
let VALID_TENSOR_REDUCTIONS = prove
 (`!top bottom r1 r2.
     valid_reduction r1 /\ valid_reduction r2 /\
     top = tensor_product (reduction_top r1) (reduction_top r2) /\
     bottom = tensor_product (reduction_bottom r1) (reduction_bottom r2)
     ==> valid_reduction (tensor_reductions top bottom r1 r2)`,
  GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC reduction_INDUCT THEN
  MAP_EVERY X_GEN_TAC [`c1:chain_complex`; `d1:chain_complex`;
    `f1:linear_map`; `g1:linear_map`; `h1:linear_map`] THEN
  MATCH_MP_TAC reduction_INDUCT THEN
  MAP_EVERY X_GEN_TAC [`c2:chain_complex`; `d2:chain_complex`;
    `f2:linear_map`; `g2:linear_map`; `h2:linear_map`] THEN
  REWRITE_TAC[tensor_reductions; reduction_top; reduction_bottom] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `valid_complex c1 /\ valid_complex d1 /\
    valid_complex c2 /\ valid_complex d2` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[valid_reduction]; ALL_TAC] THEN
  MP_TAC(SPECL [`c1:chain_complex`; `d1:chain_complex`; `f1:linear_map`;
    `g1:linear_map`; `h1:linear_map`; `c2:chain_complex`;
    `d2:chain_complex`; `f2:linear_map`; `g2:linear_map`;
    `h2:linear_map`; `top:chain_complex`; `bottom:chain_complex`]
    TENSOR_REDUCTION_MAPS) THEN
  MP_TAC(SPECL [`c1:chain_complex`; `d1:chain_complex`; `f1:linear_map`;
    `g1:linear_map`; `h1:linear_map`] REDUCTION_REWRITES_CARRIER) THEN
  MP_TAC(SPECL [`c2:chain_complex`; `d2:chain_complex`; `f2:linear_map`;
    `g2:linear_map`; `h2:linear_map`] REDUCTION_REWRITES_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check
    (is_var o lhs o concl))) THEN
  REWRITE_TAC[valid_reduction] THEN
  ASM_SIMP_TAC[VALID_TENSOR_PRODUCT] THEN
  REPEAT CONJ_TAC THEN GEN_TAC THEN
  (MATCH_MP_TAC TENSOR_CARRIER_INDUCT THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[MAP_FRAG_CLAUSES; SND_COMPLEX_OF_CLAUSES] THEN
    CONV_TAC FRAG_MODULE;
    REWRITE_TAC[MAP_FRAG_CLAUSES; SND_COMPLEX_OF_CLAUSES] THEN
    SIMP_TAC[] THEN CONV_TAC FRAG_MODULE;
    ALL_TAC]) THEN
  MAP_EVERY X_GEN_TAC [`p:int`; `q:int`; `u:generator frag`;
    `v:generator frag`] THEN STRIP_TAC THEN
  (SUBGOAL_THEN `(p + &1) + q = n + &1 /\ p + q + &1 = n + &1 /\
    (p - &1) + q = n - &1 /\ p + q - &1 = n - &1` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `p + q:int = n` THEN INT_ARITH_TAC; ALL_TAC]) THEN
  ASM_SIMP_TAC[TENSOR_DIFFERENTIAL_AT; MAP_FRAG_CLAUSES;
    SND_COMPLEX_OF_CLAUSES; TENSOR_FRAG_CLAUSES;
    INT_ARITH `(p + &1) - &1 = p /\ (p - &1) + &1 = p`] THEN
  SIGN_CASES_TAC);;

(* the top and the bottom of tensor_reductions are the given ones *)
let TENSOR_REDUCTIONS_TOP_BOTTOM = prove
 (`!top bottom r1 r2.
     reduction_top (tensor_reductions top bottom r1 r2) = top /\
     reduction_bottom (tensor_reductions top bottom r1 r2) = bottom`,
  GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC reduction_INDUCT THEN
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `r2:reduction` (cases "reduction")) THEN
  REWRITE_TAC[tensor_reductions] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  REWRITE_TAC[reduction_top; reduction_bottom]);;

(* (e) the tensor product of valid equivalences is a valid equivalence
   between the tensor products of the left and of the right bottoms *)
let VALID_TENSOR_EQUIVALENCES = prove
 (`!left right e1 e2.
     valid_equivalence e1 /\ valid_equivalence e2 /\
     left = tensor_product (equivalence_left e1) (equivalence_left e2)
       /\
     right = tensor_product (equivalence_right e1)
       (equivalence_right e2)
     ==> valid_equivalence (tensor_equivalences left right e1 e2) /\
         equivalence_left (tensor_equivalences left right e1 e2) = left
           /\
         equivalence_right (tensor_equivalences left right e1
           e2) = right`,
  GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC equivalence_INDUCT THEN
  MAP_EVERY X_GEN_TAC [`l1:reduction`; `r1:reduction`] THEN
  MATCH_MP_TAC equivalence_INDUCT THEN
  MAP_EVERY X_GEN_TAC [`l2:reduction`; `r2:reduction`] THEN
  REWRITE_TAC[tensor_equivalences; LET_DEF; LET_END_DEF] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  REWRITE_TAC[valid_equivalence; equivalence_left; equivalence_right;
    TENSOR_REDUCTIONS_TOP_BOTTOM] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
  MATCH_MP_TAC VALID_TENSOR_REDUCTIONS THEN ASM_REWRITE_TAC[]);;

(* the members of list_concat ls are the members of the lists of ls *)
let MEM_LIST_CONCAT = prove
 (`!(ls:(A list)list) x.
     MEM x (list_concat ls) <=> ?l. MEM l ls /\ MEM x l`,
  LIST_INDUCT_TAC THEN
    ASM_REWRITE_TAC[list_concat; MEM; MEM_APPEND] THEN
  MESON_TAC[]);;

(* (e) the effective tensor product of valid effective complexes without
   generators in negative degrees is valid *)
let VALID_EFFECTIVE_TENSOR_PRODUCT = prove
 (`!e1 e2.
     valid_effective e1 /\ valid_effective e2 /\
     (!n g. complex_member (effective_complex e1) n g ==> &0 <= n) /\
     (!n g. complex_member (effective_complex e2) n g ==> &0 <= n)
     ==> valid_effective (effective_tensor_product e1 e2) /\
         effective_complex (effective_tensor_product e1 e2) =
         tensor_product (effective_complex e1) (effective_complex e2)`,
  MATCH_MP_TAC effective_chain_complex_INDUCT THEN
  MAP_EVERY X_GEN_TAC [`c1:chain_complex`; `b1:int->generator
    list`] THEN
  MATCH_MP_TAC effective_chain_complex_INDUCT THEN
  MAP_EVERY X_GEN_TAC [`c2:chain_complex`; `b2:int->generator
    list`] THEN
  REWRITE_TAC[effective_tensor_product; effective_complex; basis] THEN
  REWRITE_TAC[valid_effective] THEN STRIP_TAC THEN
  REWRITE_TAC[effective_chain_complex; effective_complex] THEN
  REWRITE_TAC[GSYM effective_chain_complex] THEN
  MATCH_MP_TAC VALID_EFFECTIVE_CHAIN_COMPLEX THEN
  ASM_SIMP_TAC[VALID_TENSOR_PRODUCT] THEN
  MAP_EVERY X_GEN_TAC [`n:int`; `g:generator`] THEN
  REWRITE_TAC[MEM_LIST_CONCAT; LIST_INIT_PROPERTIES;
    MEM_LIST_CONCAT_MAP;
    MEM_MAP] THEN
  EQ_TAC THENL
   [STRIP_TAC THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o
      REWRITE_RULE[MEM_LIST_CONCAT_MAP; MEM_MAP]) THEN
    ASM_REWRITE_TAC[TENSOR_PRODUCT_CLAUSES;
      INT_ARITH `i + n - i:int = n`] THEN
    ASM_MESON_TAC[];
    DISCH_THEN(fun th -> MP_TAC th THEN STRIP_ASSUME_TAC(MATCH_MP
      (CONJUNCT1(CONJUNCT2 TENSOR_PRODUCT_CLAUSES)) th)) THEN
    ASM_REWRITE_TAC[TENSOR_PRODUCT_CLAUSES] THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 <= p /\ &0 <= q` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `list_concat_map
      (\x. MAP (\y. Tnpr (Deg p x) (Deg (n - p) y)) (b2 (n - p)))
      (b1 p)` THEN
    CONJ_TAC THENL
     [EXISTS_TAC `p:int` THEN REWRITE_TAC[] THEN ASM_ARITH_TAC;
      REWRITE_TAC[MEM_LIST_CONCAT_MAP; MEM_MAP] THEN
      EXISTS_TAC `x:generator` THEN ASM_REWRITE_TAC[] THEN
      EXISTS_TAC `y:generator` THEN
      SUBGOAL_THEN `n - p:int = q` SUBST1_TAC THENL
       [ASM_ARITH_TAC; ASM_REWRITE_TAC[]]]]);;

(* (e) tensor_efhm of valid effective homologies, whose effective
   complexes have no generators in negative degrees, is a valid effective
   homology of the tensor product of their complexes *)
let VALID_TENSOR_EFHM = prove
 (`!cd q1 q2.
     valid_efhm q1 /\ valid_efhm q2 /\
     cd = tensor_product (efhm_complex q1) (efhm_complex q2) /\
     (!n g. complex_member (effective_complex (efhm_effective q1)) n g
            ==> &0 <= n) /\
     (!n g. complex_member (effective_complex (efhm_effective q2)) n g
            ==> &0 <= n)
     ==> valid_efhm (tensor_efhm cd q1 q2) /\
         efhm_complex (tensor_efhm cd q1 q2) = cd`,
  GEN_TAC THEN MATCH_MP_TAC effective_homology_INDUCT THEN
  MAP_EVERY X_GEN_TAC [`e1:equivalence`; `b1:effective_chain_complex`]
  THEN MATCH_MP_TAC effective_homology_INDUCT THEN
  MAP_EVERY X_GEN_TAC [`e2:equivalence`; `b2:effective_chain_complex`]
  THEN REWRITE_TAC[tensor_efhm; LET_DEF; LET_END_DEF] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  REWRITE_TAC[valid_efhm; efhm_complex; efhm_effective] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`b1:effective_chain_complex`;
    `b2:effective_chain_complex`]
    VALID_EFFECTIVE_TENSOR_PRODUCT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`cd:chain_complex`;
    `effective_complex (effective_tensor_product b1 b2)`;
    `e1:equivalence`; `e2:equivalence`] VALID_TENSOR_EQUIVALENCES) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;
