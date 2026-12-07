(* ========================================================================= *)
(* The effective homology of the classifying space (blueprint, section      *)
(* "M7", subsections "The contraction of the total space" and "The          *)
(* effective homology of the classifying space"): low degrees, the          *)
(* contraction of the total space, the twisting by the bar construction,    *)
(* the two reductions of classifying_space, and IS_SPACE_CLASSIFYING_SPACE. *)
(*                                                                           *)
(* Notation of the statements: g is a valid simplicial group whose          *)
(* simplicial set F is reduced, W is classifying_simplicial_set g, the      *)
(* universal twisting t = universal_twisting g W, M = tensor_product        *)
(* (chains W) (chains F), and twisted_eilenberg_zilber t M = (r,Pert dl     *)
(* bb), so that reduction_bottom r is M_t.                                   *)
(* ========================================================================= *)

needs "proof/bar.ml";;

(* a tensor product of valid complexes without members of negative
   degree, whose left factor has no members of degree 1 and whose right
   factor has no differential in degree 1, has no differential in degree
   1: a generator of degree 1 is b (x) x with b of degree 0, and its
   differential is d b (x) x + b (x) d x = 0 *)
let TENSOR_DEGREE_ONE_CYCLES = prove
 (`!c d.
     valid_complex c /\ valid_complex d /\
     (!n x. complex_member c n x ==> &0 <= n) /\
     (!n x. complex_member d n x ==> &0 <= n) /\
     (!x. ~complex_member c (&1) x) /\ degree_one_cycles d
     ==> degree_one_cycles (tensor_product c d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[degree_one_cycles] THEN X_GEN_TAC `y:generator` THEN
  DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP (CONJUNCT1(CONJUNCT2
    TENSOR_PRODUCT_CLAUSES))) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`p:int`; `q:int`; `b:generator`;
    `x:generator`] THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[TENSOR_PRODUCT_CLAUSES]) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `p = &0 /\ q = &1` STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`q:int`; `x:generator`] o check
      (can (term_match [] `!n x. complex_member d n x ==> &0 <= n`) o
      concl)) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`p:int`; `b:generator`] o check
      (can (term_match [] `!n x. complex_member c n x ==> &0 <= n`) o
      concl)) THEN
    SUBGOAL_THEN `~(p = &1)` MP_TAC THENL
     [ASM_MESON_TAC[]; ASM_REWRITE_TAC[]] THEN
    ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check
    (is_var o lhs o concl))) THEN
  REWRITE_TAC[GSYM(CONJUNCT1 SND_COMPLEX_OF_GENERATOR);
    GSYM(CONJUNCT1 TENSOR_FRAG_CLAUSES)] THEN
  SUBGOAL_THEN
   `frag_of b IN group_carrier (FST (complex_of c) (&0)) /\
    frag_of x IN group_carrier (FST (complex_of d) (&1))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM; FRAG_SUPPORT_OF;
      SING_SUBSET] THEN NO_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:chain_complex`; `d:chain_complex`; `&1`; `&0`; `&1`;
    `frag_of (b:generator)`; `frag_of (x:generator)`]
    TENSOR_DIFFERENTIAL_AT) THEN
  ASM_REWRITE_TAC[INT_ADD_LID] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `SND (complex_of c) (&0) (frag_of b) = frag_0 /\
    SND (complex_of d) (&1) (frag_of x) = frag_0`
  (fun th -> REWRITE_TAC[th; TENSOR_FRAG_CLAUSES] THEN
             CONV_TAC FRAG_MODULE) THEN
  CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[SND_COMPLEX_OF_GENERATOR] THEN
    ASM_MESON_TAC[degree_one_cycles]] THEN
  MP_TAC(ISPECL [`c:chain_complex`; `&0`; `frag_of (b:generator)`]
    DIFFERENTIAL_IN_CARRIER) THEN
  ASM_REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM] THEN
  REWRITE_TAC[GSYM FRAG_SUPPORT_EQ_EMPTY; SUBSET; IN_ELIM_THM;
    NOT_IN_EMPTY; EXTENSION] THEN
  ASM_MESON_TAC[INT_ARITH `~(&0 <= &0 - &1:int)`]);;

(* ------------------------------------------------------------------------- *)
(* Lemma "Low degrees".                                                      *)
(* ------------------------------------------------------------------------- *)

(* A has one generator e in degree 0 and no differential in degree 1;
   C(W) has one generator in degree 0 and none in degree 1; M and M_t
   have one generator u_0 in degree 0, none in negative degrees, and no
   differential in degree 1; chains T has one generator in degree 0 *)
let LOW_DEGREES = prove
 (`!g r dl bb.
     valid_simplicial_group g /\
     reduced_simplicial_set (group_simplicial_set g) /\
     twisted_eilenberg_zilber
       (universal_twisting g (classifying_simplicial_set g))
       (tensor_product (chains (classifying_simplicial_set g))
          (chains (group_simplicial_set g))) =
     (r,Pert dl bb)
     ==> (!x. complex_member (chains (group_simplicial_set g)) (&0) x
       <=>
              x = Gmsm (base_point (group_simplicial_set g))) /\
         degree_one_cycles (chains (group_simplicial_set g)) /\
         (!x. complex_member (chains
           (classifying_simplicial_set g)) (&0) x
              <=> x = Gmsm (Gbar [])) /\
         (!x. ~complex_member (chains
           (classifying_simplicial_set g)) (&1)
                 x) /\
         (!x. complex_member
                (tensor_product (chains (classifying_simplicial_set g))
                   (chains (group_simplicial_set g))) (&0) x <=>
              x = Tnpr (Deg (&0) (Gmsm (Gbar [])))
                    (Deg (&0) (Gmsm (base_point
                      (group_simplicial_set g)))))
         /\
         (!n x. complex_member
                  (tensor_product (chains
                    (classifying_simplicial_set g))
                     (chains (group_simplicial_set g))) n x
                ==> &0 <= n) /\
         degree_one_cycles
           (tensor_product (chains (classifying_simplicial_set g))
              (chains (group_simplicial_set g))) /\
         complex_member (reduction_bottom r) =
         complex_member
           (tensor_product (chains (classifying_simplicial_set g))
              (chains (group_simplicial_set g))) /\
         degree_one_cycles (reduction_bottom r) /\
         (!x. complex_member
                (chains (twisted_product
                   (universal_twisting g
                     (classifying_simplicial_set g))))
                (&0) x <=>
              x = Gmsm (base_point (twisted_product
                     (universal_twisting g
                       (classifying_simplicial_set g)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (* Lemma "Reduced simplicial sets" for F and for W (Theorem "W-bar G
     is a simplicial set") *)
  MP_TAC(SPEC `g:simplicial_group` VALID_SIMPLICIAL_GROUP_LAWS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(SPEC `g:simplicial_group` VALID_CLASSIFYING_SET) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC `group_simplicial_set g` REDUCED_SIMPLICIAL_SET) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC `classifying_simplicial_set g`
    REDUCED_SIMPLICIAL_SET) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `base_point (classifying_simplicial_set g) = Gbar []`
  ASSUME_TAC THENL
   [REWRITE_TAC[classifying_simplicial_set; LET_DEF; LET_END_DEF;
      simplicial_set; base_point];
    ALL_TAC] THEN
  ABBREV_TAC `W = classifying_simplicial_set g` THEN
  ABBREV_TAC `FF = group_simplicial_set g` THEN
  (* Theorem "Brown" *)
  MP_TAC(SPEC `g:simplicial_group` UNIVERSAL_TWISTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `twisting_base (universal_twisting g W) = W /\
    twisting_group (universal_twisting g W) = g`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[universal_twisting; twisting_base; twisting_group];
    ALL_TAC] THEN
  MP_TAC(SPEC `universal_twisting g W`
    VALID_TWISTED_EILENBERG_ZILBER) THEN
  ASM_REWRITE_TAC[PAIR_EQ; injectivity "perturbation"] THEN
  DISCH_THEN(X_CHOOSE_THEN `r':reduction` (X_CHOOSE_THEN
    `dl':linear_map` STRIP_ASSUME_TAC)) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) &&
    mem (lhs(concl th)) [`r:reduction`; `dl:linear_map`;
      `bb:int->generator->int`]))) THEN
  SUBGOAL_THEN `valid_complex (chains W) /\ valid_complex (chains FF)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[VALID_CHAINS]; ALL_TAC] THEN
  SUBGOAL_THEN `!x. ~complex_member (chains W) (&1) x` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[CHAINS_MEMBER] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n x. complex_member (tensor_product (chains W) (chains FF)) n x
          ==> &0 <= n`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
      MP_TAC th THEN
      STRIP_ASSUME_TAC(MATCH_MP (CONJUNCT1(CONJUNCT2
        TENSOR_PRODUCT_CLAUSES)) th)) THEN
    ASM_REWRITE_TAC[TENSOR_PRODUCT_CLAUSES] THEN
    MP_TAC(ISPEC `W:simplicial_set` CHAINS_MEMBER_NONNEG) THEN
    MP_TAC(ISPEC `FF:simplicial_set` CHAINS_MEMBER_NONNEG) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`p:int`; `x':generator`]) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`q:int`; `y:generator`]) THEN
    ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `degree_one_cycles (tensor_product (chains W)
    (chains FF))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC TENSOR_DEGREE_ONE_CYCLES THEN
    ASM_MESON_TAC[CHAINS_MEMBER_NONNEG];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`tensor_product (chains W) (chains FF)`;
    `dl':linear_map`]
    PERTURBED_COMPLEX_PARTS) THEN
  ASM_SIMP_TAC[VALID_TENSOR_PRODUCT] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!y p q b x.
      y = Tnpr (Deg p b) (Deg q x) /\
      complex_member (tensor_product (chains W) (chains FF)) (p + q) y
      ==> &0 <= p /\ &0 <= q /\ complex_member (chains W) p b /\
          complex_member (chains FF) q x`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
      MP_TAC(REWRITE_RULE[CONJUNCT1 th] (CONJUNCT2 th))) THEN
    REWRITE_TAC[TENSOR_PRODUCT_CLAUSES] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    MATCH_MP_TAC CHAINS_MEMBER_NONNEG THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [(* the generator u_0 *)
    X_GEN_TAC `y:generator` THEN EQ_TAC THENL
     [DISCH_TAC THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP (CONJUNCT1(CONJUNCT2
        TENSOR_PRODUCT_CLAUSES))) THEN
      FIRST_X_ASSUM(MP_TAC o check (can (term_match []
        `complex_member (tensor_product c d) n t`) o concl)) THEN
      ASM_REWRITE_TAC[TENSOR_PRODUCT_CLAUSES] THEN STRIP_TAC THEN
      SUBGOAL_THEN `p = &0 /\ q = &0` STRIP_ASSUME_TAC THENL
       [ASM_MESON_TAC[CHAINS_MEMBER_NONNEG;
          INT_ARITH `&0 <= p /\ &0 <= q /\ p + q = &0
                     ==> p = &0 /\ q = &0:int`];
        ALL_TAC] THEN
      REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
        is_eq(concl th) && mem (lhs(concl th)) [`p:int`;
          `q:int`]))) THEN
      REPEAT(FIRST_X_ASSUM(MP_TAC o check (can (term_match []
        `complex_member (chains A) (&0) z`) o concl))) THEN
      ASM_REWRITE_TAC[] THEN
      REPEAT(DISCH_THEN SUBST1_TAC) THEN REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN
      ASM_REWRITE_TAC[TENSOR_PRODUCT_CLAUSES] THEN INT_ARITH_TAC];
    (* M_t: dl of b (x) x with b of degree 0 lies in the left filtration
       -1, so it is 0 (Lemma "Filtrations" (c)) *)
    REWRITE_TAC[degree_one_cycles] THEN X_GEN_TAC `y:generator` THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `chain_of (differential (tensor_product (chains W)
      (chains FF)) (&1) y) = frag_0` SUBST1_TAC THENL
     [ASM_MESON_TAC[degree_one_cycles]; ALL_TAC] THEN
    REWRITE_TAC[FRAG_MODULE `frag_add frag_0 (x:generator frag) = x`;
      GSYM MAP_FRAG_GENERATOR] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP (CONJUNCT1(CONJUNCT2
      TENSOR_PRODUCT_CLAUSES))) THEN
    SUBGOAL_THEN `p:int = &0` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPECL [`y:generator`; `p:int`; `q:int`;
        `x:generator`; `y':generator`]) THEN
      UNDISCH_TAC `complex_member (tensor_product (chains W)
        (chains FF))
        (&1) y` THEN
      ASM_REWRITE_TAC[TENSOR_PRODUCT_CLAUSES] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[INT_ARITH `&0 <= p /\ &0 <= q /\ p + q = &1 /\
        ~(p = &1) ==> p = &0:int`];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `frag_of y IN group_carrier (FST (complex_of
        (tensor_product (chains W) (chains FF))) (&1)) /\
      frag_of y IN left_filtration (&0)`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM; FRAG_SUPPORT_OF;
        SING_SUBSET; left_filtration; IN_SING] THEN
      CONJ_TAC THENL [ASM_MESON_TAC[]; MESON_TAC[INT_LE_REFL]];
      ALL_TAC] THEN
    MATCH_MP_TAC(CONJUNCT2 FILTRATION_NEGATIVE) THEN
    MAP_EVERY EXISTS_TAC [`chains W`; `chains FF`; `&1 + -- &1`;
      `&0 - &1`] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[CHAINS_MEMBER_NONNEG]; ALL_TAC] THEN
    CONV_TAC(ONCE_DEPTH_CONV INT_REDUCE_CONV) THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`dl':linear_map`; `&1`; `frag_of (y:generator)`]
        MAP_FRAG_IN_CARRIER) THEN
      ASM_REWRITE_TAC[CARRIER_COMPLEX_OF] THEN
      CONV_TAC(ONCE_DEPTH_CONV INT_REDUCE_CONV) THEN
      DISCH_THEN MATCH_MP_TAC THEN
      UNDISCH_TAC `frag_of y IN group_carrier (FST (complex_of
        (tensor_product (chains W) (chains FF))) (&1))` THEN
      ASM_REWRITE_TAC[CARRIER_COMPLEX_OF];
      ALL_TAC] THEN
    REWRITE_TAC[INT_ARITH `-- &1:int = &0 - &1`] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (can (term_match []
      `!n k x. P n k x
        ==> map_frag dl' n x IN left_filtration (k - &1)`)
      o concl)) THEN
    ASM_REWRITE_TAC[];
    (* chains T: the product of the two base points *)
    ASM_REWRITE_TAC[CHAINS_MEMBER; universal_twisting;
      TWISTED_PRODUCT_PARTS; PRODUCT_SET_PARTS] THEN
    REWRITE_TAC[abstract_simplex] THEN
    CONV_TAC(TOP_DEPTH_CONV UNWIND_CONV) THEN
    REWRITE_TAC[absm_degeneracy; disjoint_degeneracies;
      degeneracy_indices; EX] THEN
    MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Helpers for Theorem "The contraction".                                    *)
(* ------------------------------------------------------------------------- *)

(* the contraction on the generator Gmsm (Crpr b a): 0 when a is the
   unit, and otherwise (-1)^(n+1) ((a :: list of b), e_(n+1)) *)
let UNIVERSAL_CONTRACTION_GENERATOR = prove
 (`!g c n b a.
     map_frag (universal_contraction g c) n (frag_of (Gmsm
       (Crpr b a))) =
     if a = simplicial_unit g n then frag_0
     else frag_cmul (sign_power (n + &1))
            (frag_of (Gmsm (Crpr (Absm (Dgop [])
                                    (Gbar (CONS a (gbar_list g n b))))
                                 (simplicial_unit g (n + &1)))))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[universal_contraction; MAP_ON_GENERATORS_PARTS;
    FRAG_EXTEND_OF] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  REWRITE_TAC[is_group_unit; EQUAL_DATA] THEN
  COND_CASES_TAC THEN
  REWRITE_TAC[COMBINATION_ZERO; CHAIN_OF_COMBINATION_OF_TERMS;
    terms_chain] THEN
  CONV_TAC FRAG_MODULE);;

(* e_(n+1) = s_j e_n (Lemma "The action on a simplicial group" (b)) *)
let SIMPLICIAL_UNIT_DEGENERATE_ONCE = prove
 (`!g n j.
     valid_simplicial_group g /\ &0 <= j /\ j <= n
     ==> degenerate_once j (simplicial_unit g n) =
         simplicial_unit g (n + &1)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    VALID_SIMPLICIAL_GROUP_LAWS) THEN
  SUBGOAL_THEN `abstract_member (group_simplicial_set g) n
                  (simplicial_unit g n)` ASSUME_TAC THENL
   [MATCH_MP_TAC SIMPLICIAL_UNIT_MEMBER THEN ASM_REWRITE_TAC[] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`group_simplicial_set g`; `n:int`;
    `simplicial_unit g n`] ACTION_ELEMENTARY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `j:int` o CONJUNCT1 o CONJUNCT2 o CONJUNCT2)
  THEN ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(SPECL [`n:int`; `n:int`;
    `j:int`] DEGENERACY_MONOTONE_FACTS) THEN
  ASM_REWRITE_TAC[INT_LE_REFL] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`g:simplicial_group`; `n:int`; `simplicial_unit g n`;
    `simplicial_unit g n`; `degeneracy_monotone n j`]
    SIMPLICIAL_GROUP_ACTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN
  AP_TERM_TAC THEN INT_ARITH_TAC);;

(* (a) of Theorem "The contraction": for abstract members b of W and a
   of F of dimension n, chi (pair_frag b a) = (-1)^(n+1) pair_frag (a; b)
   e_(n+1), on any chain complex given to universal_contraction *)
let UNIVERSAL_CONTRACTION_PAIR = prove
 (`!g c n b a.
     valid_simplicial_group g /\
     abstract_member (classifying_simplicial_set g) n b /\
     abstract_member (group_simplicial_set g) n a
     ==> map_frag (universal_contraction g c) n (pair_frag b a) =
         frag_cmul (sign_power (n + &1))
           (pair_frag (gbar_cone g n a b) (simplicial_unit g
             (n + &1)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    VALID_SIMPLICIAL_GROUP_LAWS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP VALID_CLASSIFYING_SET) THEN
  SUBGOAL_THEN `&0 <= n` ASSUME_TAC THENL
   [ASM_MESON_TAC[ABSTRACT_MEMBER_DIMENSION]; ALL_TAC] THEN
  SUBGOAL_THEN `abstract_member (group_simplicial_set g) n
                  (simplicial_unit g n)` ASSUME_TAC THENL
   [MATCH_MP_TAC SIMPLICIAL_UNIT_MEMBER THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `abstract_is_degenerate (product_simplex b a)` THENL
   [(* a common degeneracy: b = s_j b0, a = s_j a0 *)
    ASM_SIMP_TAC[pair_frag; ABSTRACT_FRAG_DEGENERATE; MAP_FRAG_ADDITIVE]
    THEN
    MP_TAC(SPECL [`classifying_simplicial_set g`;
      `group_simplicial_set g`; `n:int`; `b:abstract_simplex`;
      `a:abstract_simplex`] DEGENERATE_PAIR_ACTION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:int` (X_CHOOSE_THEN
      `b0:abstract_simplex`
      (X_CHOOSE_THEN `a0:abstract_simplex` STRIP_ASSUME_TAC))) THEN
    MP_TAC(SPECL [`classifying_simplicial_set g`; `n - &1`;
      `b0:abstract_simplex`] ACTION_ELEMENTARY) THEN
    MP_TAC(SPECL [`group_simplicial_set g`; `n - &1`;
      `a0:abstract_simplex`] ACTION_ELEMENTARY) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `j:int` o CONJUNCT1 o CONJUNCT2 o
      CONJUNCT2) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `j:int` o CONJUNCT1 o CONJUNCT2 o
      CONJUNCT2) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`g:simplicial_group`; `n - &1`; `a0:abstract_simplex`;
      `b0:abstract_simplex`] GBAR_CONE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN
      ASM_ARITH_TAC; STRIP_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:int`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[INT_SUB_ADD] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(SPECL [`g:simplicial_group`; `n:int`; `j:int`]
      SIMPLICIAL_UNIT_DEGENERATE_ONCE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(SPECL [`classifying_simplicial_set g`;
      `group_simplicial_set g`; `n + &1`; `j:int`;
      `gbar_cone g (n - &1) a0 b0`; `simplicial_unit g n`]
      PRODUCT_SIMPLEX_COMMON_REPEAT) THEN
    UNDISCH_TAC `abstract_member (classifying_simplicial_set g)
      ((n - &1) + &1) (gbar_cone g (n - &1) a0 b0)` THEN
    ASM_REWRITE_TAC[INT_SUB_ADD; INT_ARITH `(n + &1) - &1 = n`] THEN
    DISCH_TAC THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    SIMP_TAC[pair_frag] THEN DISCH_TAC THEN CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  MP_TAC(SPECL [`classifying_simplicial_set g`;
    `group_simplicial_set g`;
    `n:int`; `b:abstract_simplex`; `a:abstract_simplex`]
    NONDEGENERATE_PAIR_FRAG) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[UNIVERSAL_CONTRACTION_GENERATOR] THEN
  MP_TAC(SPECL [`g:simplicial_group`; `n:int`; `a:abstract_simplex`;
    `b:abstract_simplex`] GBAR_CONE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  COND_CASES_TAC THENL
   [(* a is the unit: (e_n; b) = s_n b and e_(n+1) = s_n e_n *)
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o rhs o concl)) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`g:simplicial_group`; `n:int`; `n:int`]
      SIMPLICIAL_UNIT_DEGENERATE_ONCE) THEN
    ASM_REWRITE_TAC[INT_LE_REFL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(SPECL [`classifying_simplicial_set g`;
      `group_simplicial_set g`; `n + &1`; `n:int`;
      `b:abstract_simplex`; `simplicial_unit g n`]
      PRODUCT_SIMPLEX_COMMON_REPEAT) THEN
    ASM_REWRITE_TAC[INT_ARITH `(n + &1) - &1 = n`] THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    SIMP_TAC[pair_frag] THEN DISCH_TAC THEN CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  (* otherwise (a; b) is the non-degenerate simplex of the definition *)
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `disjoint_degeneracies (absm_degeneracy b)
      (absm_degeneracy a)` THEN
    REWRITE_TAC[disjoint_degeneracies; GSYM EX_MEM] THEN MESON_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[pair_frag] THEN
  W(fun (_,w) -> MP_TAC(PART_MATCH (lhs o rand) PRODUCT_SIMPLEX_DISJOINT
    (rand(rand(rand w))))) THEN
  REWRITE_TAC[disjoint_degeneracies; absm_degeneracy;
    degeneracy_indices;
    EX] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[abstract_frag; degeneracy_is_identity]);;

(* the total space T of the universal twisting: a valid simplicial set
   with the members, abstract members and base point of the product
   W x F, and the faces of Lemma "Faces in the twisted product" (b), (c) *)
let UNIVERSAL_TWISTED_PRODUCT = prove
 (`!g. valid_simplicial_group g
       ==> valid_simplicial_set (twisted_product
             (universal_twisting g (classifying_simplicial_set g))) /\
           simplicial_member (twisted_product
             (universal_twisting g (classifying_simplicial_set g))) =
           simplicial_member (product_set (classifying_simplicial_set g)
             (group_simplicial_set g)) /\
           abstract_member (twisted_product
             (universal_twisting g (classifying_simplicial_set g))) =
           abstract_member (product_set (classifying_simplicial_set g)
             (group_simplicial_set g)) /\
           base_point (twisted_product
             (universal_twisting g (classifying_simplicial_set g))) =
           base_point (product_set (classifying_simplicial_set g)
             (group_simplicial_set g)) /\
           (!n u v.
              abstract_member (classifying_simplicial_set g) n u /\
              abstract_member (group_simplicial_set g) n v /\ &1 <= n
              ==> (!i. &0 <= i /\ i < n
                       ==> abstract_face (twisted_product
                             (universal_twisting g
                               (classifying_simplicial_set g))) i n
                             (product_simplex u v) =
                           product_simplex
                             (abstract_face
                               (classifying_simplicial_set g)
                                i n u)
                             (abstract_face (group_simplicial_set g) i n
                                v)) /\
                  abstract_face (twisted_product
                    (universal_twisting g
                      (classifying_simplicial_set g)))
                    n n (product_simplex u v) =
                  product_simplex
                    (abstract_face (classifying_simplicial_set g) n n u)
                    (simplicial_product g (n - &1)
                       (twist (universal_twisting g
                                 (classifying_simplicial_set g)) n u)
                       (abstract_face (group_simplicial_set
                         g) n n v)))`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP UNIVERSAL_TWISTING) THEN
  DISCH_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC VALID_TWISTED_PRODUCT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  POP_ASSUM MP_TAC THEN
  GEN_REWRITE_TAC (BINOP_CONV o ONCE_DEPTH_CONV)
    [universal_twisting] THEN
  DISCH_TAC THEN REWRITE_TAC[TWISTED_PRODUCT_PARTS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC TWISTED_PRODUCT_FACE THEN ASM_REWRITE_TAC[]);;

(* induction over the chains of T in degree n: on the pair_frag b a of
   the generators Gmsm (Crpr b a) *)
let UNIVERSAL_TOTAL_CARRIER_INDUCT = prove
 (`!g n P.
     valid_simplicial_group g /\ P frag_0 /\
     (!x y. P x /\ P y ==> P (frag_sub x y)) /\
     (!b a. abstract_member (classifying_simplicial_set g) n b /\
            abstract_member (group_simplicial_set g) n a /\
            complex_member (chains (twisted_product
              (universal_twisting g (classifying_simplicial_set g)))) n
              (Gmsm (Crpr b a)) /\
            frag_of (Gmsm (Crpr b a)) = pair_frag b a
            ==> P (pair_frag b a))
     ==> !x. x IN group_carrier (FST (complex_of (chains
       (twisted_product
               (universal_twisting g
                 (classifying_simplicial_set g))))) n)
             ==> P x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC COMPLEX_CARRIER_INDUCT THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    UNIVERSAL_TWISTED_PRODUCT) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    VALID_SIMPLICIAL_GROUP_LAWS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP VALID_CLASSIFYING_SET) THEN
  X_GEN_TAC `t:generator` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [CHAINS_MEMBER]) THEN
  ASM_REWRITE_TAC[PRODUCT_SET_PARTS] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:simplex` (CONJUNCTS_THEN2 SUBST_ALL_TAC
    (X_CHOOSE_THEN `b:abstract_simplex` (X_CHOOSE_THEN
      `a:abstract_simplex` STRIP_ASSUME_TAC)))) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  MP_TAC(SPECL [`classifying_simplicial_set g`;
    `group_simplicial_set g`;
    `n:int`; `b:abstract_simplex`; `a:abstract_simplex`]
    (CONJUNCT1 GENERATORS_AS_PAIRS)) THEN
  ASM_REWRITE_TAC[PRODUCT_SET_PARTS] THEN ANTS_TAC THENL
   [MAP_EVERY EXISTS_TAC [`b:abstract_simplex`;
     `a:abstract_simplex`] THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* Theorem "The normalized chain complex" for T: the differential of
   pair_frag u v is D_n of product_simplex u v in T *)
let UNIVERSAL_TOTAL_DIFFERENTIAL = prove
 (`!g m u v.
     valid_simplicial_group g /\
     abstract_member (classifying_simplicial_set g) m u /\
     abstract_member (group_simplicial_set g) m v
     ==> SND (complex_of (chains (twisted_product
               (universal_twisting g
                 (classifying_simplicial_set g))))) m
           (pair_frag u v) =
         face_sum (twisted_product
                     (universal_twisting g
                       (classifying_simplicial_set g)))
           m (product_simplex u v)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    UNIVERSAL_TWISTED_PRODUCT) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    VALID_SIMPLICIAL_GROUP_LAWS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP VALID_CLASSIFYING_SET) THEN
  REWRITE_TAC[SND_COMPLEX_OF; pair_frag] THEN
  MATCH_MP_TAC FRAG_EXTEND_ABSTRACT_FRAG THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`classifying_simplicial_set g`;
    `group_simplicial_set g`;
    `m:int`; `u:abstract_simplex`; `v:abstract_simplex`]
    PRODUCT_SIMPLEX_FACE) THEN
  ASM_SIMP_TAC[]);;

(* tau_n of an abstract member of W of dimension n >= 1 is an abstract
   member of F of dimension n - 1 *)
let UNIVERSAL_TWIST_MEMBER = prove
 (`!g n b.
     valid_simplicial_group g /\
     abstract_member (classifying_simplicial_set g) n b /\ &1 <= n
     ==> abstract_member (group_simplicial_set g) (n - &1)
           (twist (universal_twisting g (classifying_simplicial_set g))
              n b)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP UNIVERSAL_TWISTING) THEN
  REWRITE_TAC[universal_twisting] THEN DISCH_TAC THEN
  MATCH_MP_TAC TWIST_MEMBER THEN ASM_REWRITE_TAC[]);;

(* a linear map on a finite sum *)
let MAP_FRAG_ITERATE = prove
 (`!m n s (f:A->generator frag).
     FINITE s
     ==> map_frag m n (iterate frag_add s f) =
         iterate frag_add s (\i. map_frag m n (f i))`,
  SIMP_TAC[map_frag; FRAG_EXTEND_SUM; o_DEF]);;

(* the computation of (b) of Theorem "The contraction": for abstract
   members b of W and a of F of dimension n >= 1,
   d chi + chi d is the identity on pair_frag b a; the faces of
   ((a; b), e_(n+1)) are ((a_i; b_i), e_n) for i <= n, with (b_i, a_i)
   the face i of (b, a) in T, and (b, a) for i = n + 1 *)
let UNIVERSAL_CONTRACTION_HOMOTOPY_PAIR = prove
 (`!g c n b a.
     valid_simplicial_group g /\ &1 <= n /\
     abstract_member (classifying_simplicial_set g) n b /\
     abstract_member (group_simplicial_set g) n a
     ==> frag_add
           (SND (complex_of (chains (twisted_product
              (universal_twisting g (classifying_simplicial_set g)))))
              (n + &1)
              (map_frag (universal_contraction g c) n (pair_frag b a)))
           (map_frag (universal_contraction g c) (n - &1)
              (SND (complex_of (chains (twisted_product
                 (universal_twisting g
                   (classifying_simplicial_set g)))))
                 n (pair_frag b a))) =
         pair_frag b a`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    VALID_SIMPLICIAL_GROUP_LAWS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP VALID_CLASSIFYING_SET) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    UNIVERSAL_TWISTED_PRODUCT) THEN
  ABBREV_TAC `W = classifying_simplicial_set g` THEN
  ABBREV_TAC `F' = group_simplicial_set g` THEN
  ABBREV_TAC `TT = twisted_product (universal_twisting g W)` THEN
  ABBREV_TAC `chi = universal_contraction g c` THEN
  SUBGOAL_THEN `!k. &0 <= k
    ==> abstract_member F' k (simplicial_unit g k)`
    ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "F'" THEN
    MATCH_MP_TAC SIMPLICIAL_UNIT_MEMBER THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`g:simplicial_group`; `n:int`; `a:abstract_simplex`;
    `b:abstract_simplex`] GBAR_CONE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  (* chi in dimension n - 1 *)
  SUBGOAL_THEN
   `!u v. abstract_member W (n - &1) u /\ abstract_member F' (n - &1) v
          ==> pair_frag (gbar_cone g (n - &1) v u)
            (simplicial_unit g n) =
              frag_cmul (sign_power n) (map_frag chi (n - &1)
                (pair_frag u v))`
  (LABEL_TAC "chi") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "chi" THEN
    MP_TAC(SPECL [`g:simplicial_group`; `c:chain_complex`; `n - &1`;
      `u:abstract_simplex`; `v:abstract_simplex`]
      UNIVERSAL_CONTRACTION_PAIR) THEN
    ASM_REWRITE_TAC[INT_SUB_ADD] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[FRAG_MODULE `frag_cmul a (frag_cmul b x) =
                             frag_cmul (a * b) (x:generator frag)`;
      SIGN_POWER_VALUES] THEN
    CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  (* the faces *)
  SUBGOAL_THEN
   `!i. &0 <= i /\ i <= n
        ==> abstract_frag (abstract_face TT i (n + &1)
              (product_simplex (gbar_cone g n a b)
                 (simplicial_unit g (n + &1)))) =
            frag_cmul (sign_power n) (map_frag chi (n - &1)
              (abstract_frag (abstract_face TT i n
                 (product_simplex b a))))`
  (LABEL_TAC "faces") THENL
   [X_GEN_TAC `i:int` THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`n + &1`; `gbar_cone g n a b`;
      `simplicial_unit g (n + &1)`]) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[INT_ARITH `&1 <= n ==> &0 <= n + &1`] THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `i:int` o CONJUNCT1) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN `abstract_face F' i (n + &1) (simplicial_unit
      g (n + &1))
                  = simplicial_unit g n` SUBST1_TAC THENL
     [MP_TAC(SPECL [`g:simplicial_group`; `n + &1`;
        `simplicial_unit g (n + &1)`; `simplicial_unit g (n + &1)`]
        SIMPLICIAL_GROUP_FACES_DEGENERACIES) THEN
      ASM_SIMP_TAC[INT_ARITH `&1 <= n ==> &0 <= n + &1`] THEN
      DISCH_THEN(MP_TAC o SPEC `i:int` o CONJUNCT1) THEN
      ASM_REWRITE_TAC[INT_ARITH `(n + &1) - &1 = n`] THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM pair_frag] THEN
    ASM_CASES_TAC `i:int < n` THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `i:int` o check (fun th ->
        is_forall (concl th) &&
        can (find_term ((=) `gbar_cone g (n - &1)`)) (concl th) &&
        not (can (find_term ((=) `twist`)) (concl th)))) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      FIRST_ASSUM(MP_TAC o SPECL [`n:int`; `b:abstract_simplex`;
        `a:abstract_simplex`] o check (fun th ->
          can (find_term ((=) `product_simplex`)) (concl th) &&
          is_forall (concl th))) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `i:int` o CONJUNCT1) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[GSYM pair_frag] THEN
      USE_THEN "chi" MATCH_MP_TAC THEN
      ASM_MESON_TAC[ABSTRACT_FACE_AS_ACTION];
      ALL_TAC] THEN
    SUBGOAL_THEN `i:int = n` SUBST_ALL_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    FIRST_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq (concl th) &&
      lhs (concl th) = `abstract_face W n (n + &1) (gbar_cone
        g n a b)`))
    THEN
    FIRST_ASSUM(MP_TAC o SPECL [`n:int`; `b:abstract_simplex`;
      `a:abstract_simplex`] o check (fun th ->
        can (find_term ((=) `product_simplex`)) (concl th) &&
        is_forall (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    REWRITE_TAC[GSYM pair_frag] THEN
    USE_THEN "chi" MATCH_MP_TAC THEN
    CONJ_TAC THENL [ASM_MESON_TAC[ABSTRACT_FACE_AS_ACTION];
      ALL_TAC] THEN
    EXPAND_TAC "F'" THEN MATCH_MP_TAC SIMPLICIAL_PRODUCT_MEMBER THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MAP_EVERY EXPAND_TAC ["F'"; "W"] THEN
      MATCH_MP_TAC UNIVERSAL_TWIST_MEMBER THEN ASM_REWRITE_TAC[];
      ASM_MESON_TAC[ABSTRACT_FACE_AS_ACTION; INT_LE_REFL;
        INT_ARITH `&1 <= n ==> &0 <= n`]];
    ALL_TAC] THEN
  (* d chi and chi d *)
  SUBGOAL_THEN `abstract_member F' (n + &1) (simplicial_unit
    g (n + &1))`
    ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`g:simplicial_group`; `n + &1`; `gbar_cone g n a b`;
    `simplicial_unit g (n + &1)`] UNIVERSAL_TOTAL_DIFFERENTIAL) THEN
  MP_TAC(SPECL [`g:simplicial_group`; `n:int`; `b:abstract_simplex`;
    `a:abstract_simplex`] UNIVERSAL_TOTAL_DIFFERENTIAL) THEN
  MP_TAC(SPECL [`g:simplicial_group`; `c:chain_complex`; `n:int`;
    `b:abstract_simplex`; `a:abstract_simplex`]
    UNIVERSAL_CONTRACTION_PAIR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[SND_COMPLEX_OF_CLAUSES] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN REWRITE_TAC[FACE_SUM_ITERATE] THEN
  SUBGOAL_THEN `~(n < &1) /\ ~(n + &1 < &1)`
    (fun th -> REWRITE_TAC[th]) THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `{i | &0 <= i /\ i <= n + &1} =
                (n + &1) INSERT {i | &0 <= i
                  /\ i <= n}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INSERT; IN_ELIM_THM] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SIMP_TAC[MATCH_MP ITERATE_CLAUSES MONOIDAL_FRAG_ADD; FINITE_INT_SEG;
    MAP_FRAG_ITERATE; MAP_FRAG_FRAG_EXTEND] THEN
  REWRITE_TAC[IN_ELIM_THM; INT_ARITH `~(n + &1 <= n)`] THEN
  (* the last face is (b, a) *)
  SUBGOAL_THEN `abstract_face TT (n + &1) (n + &1)
                  (product_simplex (gbar_cone g n a b)
                     (simplicial_unit g (n + &1))) =
                product_simplex b a` SUBST1_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPECL [`n + &1`; `gbar_cone g n a b`;
      `simplicial_unit g (n + &1)`] o check (fun th ->
        can (find_term ((=) `product_simplex`)) (concl th) &&
        is_forall (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    ASM_REWRITE_TAC[INT_ARITH `(n + &1) - &1 = n`] THEN
    MP_TAC(SPECL [`g:simplicial_group`; `n + &1`;
      `simplicial_unit g (n + &1)`; `simplicial_unit g (n + &1)`]
      SIMPLICIAL_GROUP_FACES_DEGENERACIES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `n + &1` o CONJUNCT1) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[INT_ARITH `(n + &1) - &1 = n`] THEN
    MP_TAC(SPECL [`g:simplicial_group`; `n:int`; `a:abstract_simplex`]
      SIMPLICIAL_GROUP_UNIT_INVERSE) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM pair_frag] THEN
  SUBGOAL_THEN
   `iterate frag_add {i | &0 <= i /\ i <= n}
      (\i. frag_cmul (sign_power i)
             (abstract_frag (abstract_face TT i (n + &1)
                (product_simplex (gbar_cone g n a b)
                   (simplicial_unit g (n + &1)))))) =
    frag_cmul (sign_power n)
      (iterate frag_add {i | &0 <= i /\ i <= n}
         (\i. frag_cmul (sign_power i)
                (map_frag chi (n - &1)
                   (abstract_frag (abstract_face TT i n
                      (product_simplex b a))))))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FRAG_CMUL_SUM] THEN MATCH_MP_TAC FRAG_SUM_EQ THEN
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    USE_THEN "faces" (fun th -> ASM_SIMP_TAC[th]) THEN
    CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  ASM_SIMP_TAC[SIGN_POWER_SUC; INT_ARITH `&1 <= n ==> &0 <= n`] THEN
  SPEC_TAC(`pair_frag b a`,`p:generator frag`) THEN
  W(fun (_,w) -> let t = find_term (fun t -> is_comb t &&
      fst(strip_comb t) = `iterate:(generator frag->generator frag->
        generator frag)->(int->bool)->(int->generator frag)->
        generator frag`) w in
    SPEC_TAC(t,`q:generator frag`)) THEN
  DISJ_CASES_THEN SUBST1_TAC (SPEC `n:int` SIGN_POWER_CASES) THEN
  CONV_TAC FRAG_MODULE);;

(* (c) of Theorem "The contraction" for the Shih homotopy h: h of
   pair_frag (a; b) e_(n+1) is 0, since every Shih term (alpha, beta)
   of h_(n+1) has alpha repeating at some k - 1, so that both
   (a; b) . alpha and e_(n+1) . beta = e_(n+2) are s_(k-1) of members *)
let UNIVERSAL_SHIH_CONTRACTION_PAIR = prove
 (`!g n b a.
     valid_simplicial_group g /\
     abstract_member (classifying_simplicial_set g) n b /\
     abstract_member (group_simplicial_set g) n a
     ==> map_frag (shih_homotopy (classifying_simplicial_set g)
                     (group_simplicial_set g)
                     (chains (product_set (classifying_simplicial_set g)
                        (group_simplicial_set g)))) (n + &1)
           (pair_frag (gbar_cone g n a b) (simplicial_unit g
             (n + &1))) =
         frag_0`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    VALID_SIMPLICIAL_GROUP_LAWS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP VALID_CLASSIFYING_SET) THEN
  SUBGOAL_THEN `&0 <= n` ASSUME_TAC THENL
   [ASM_MESON_TAC[ABSTRACT_MEMBER_DIMENSION]; ALL_TAC] THEN
  MP_TAC(SPECL [`g:simplicial_group`; `n:int`; `a:abstract_simplex`;
    `b:abstract_simplex`] GBAR_CONE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!k. &0 <= k ==> abstract_member (group_simplicial_set g)
                                  k (simplicial_unit g k)`
    ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SIMPLICIAL_UNIT_MEMBER THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`classifying_simplicial_set g`;
    `group_simplicial_set g`;
    `n + &1`; `gbar_cone g n a b`; `simplicial_unit g (n + &1)`]
    SHIH_HOMOTOPY_EVAL) THEN
  ASM_SIMP_TAC[INT_ARITH `&0 <= n ==> &0 <= n + &1`] THEN
  DISCH_THEN(K ALL_TAC) THEN REWRITE_TAC[product_eval] THEN
  MATCH_MP_TAC FRAG_EXTEND_EQ_0 THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`alpha:int list`; `beta:int list`] THEN
  DISCH_THEN(MP_TAC o MATCH_MP SHIH_RECURSION_SUPPORT) THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` (X_CHOOSE_THEN `K:num`
    (X_CHOOSE_THEN `p:int` STRIP_ASSUME_TAC))) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    concl th = `n + &1 = &N`)) THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[shih_term;
    NUM_OF_INT_OF_NUM]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_OF_NUM_LE]) THEN
  (* alpha repeats at K - 1 *)
  SUBGOAL_THEN `repeats_at alpha (K - 1)` ASSUME_TAC THENL
   [REWRITE_TAC[repeats_at] THEN
    ASM_SIMP_TAC[ARITH_RULE `1 <= K ==> SUC (K - 1) = K`] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `K - 1` o check (fun th ->
      is_forall (concl th) &&
      can (find_term ((=) `EL:num->int list->int`)) (concl th) &&
      not (can (find_term ((=) `SUC`)) (concl th)))) THEN
    ASM_SIMP_TAC[ARITH_RULE `1 <= K ==> K - 1 < K`; GSYM INT_OF_NUM_SUB]
    THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`classifying_simplicial_set g`; `&N:int`;
    `gbar_cone g n a b`; `alpha:int list`; `K - 1`] ACTION_REPEATS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b0:abstract_simplex` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`g:simplicial_group`; `&N:int`;
    `simplicial_unit g (&N)`; `simplicial_unit g (&N)`; `beta:int list`]
    SIMPLICIAL_GROUP_ACTION) THEN
  ASM_SIMP_TAC[INT_POS] THEN DISCH_THEN(K ALL_TAC) THEN
  ASM_REWRITE_TAC[list_length; GSYM INT_OF_NUM_ADD] THEN
  REWRITE_TAC[INT_ARITH `(&N + &2) - &1 = &N + &1`] THEN
  MP_TAC(SPECL [`g:simplicial_group`; `&N:int`; `&(K - 1):int`]
    SIMPLICIAL_UNIT_DEGENERATE_ONCE) THEN
  ASM_SIMP_TAC[INT_POS; INT_OF_NUM_LE; ARITH_RULE
    `K <= N ==> K - 1 <= N`] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(SPECL [`classifying_simplicial_set g`;
    `group_simplicial_set g`;
    `&N + &1:int`; `&(K - 1):int`; `b0:abstract_simplex`;
    `simplicial_unit g (&N)`] PRODUCT_SIMPLEX_COMMON_REPEAT) THEN
  UNDISCH_TAC `abstract_member (classifying_simplicial_set g)
    (list_length (alpha:int list) - &2) b0` THEN
  ASM_SIMP_TAC[list_length; GSYM INT_OF_NUM_ADD; INT_POS;
    INT_ARITH `(&N + &2) - &2 = &N /\ (&N + &1) - &1 = &N`] THEN
  DISCH_TAC THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[INT_OF_NUM_ADD; INT_OF_NUM_LT] THEN ASM_ARITH_TAC;
    SIMP_TAC[pair_frag]]);;

(* Theorem "The basic perturbation lemma" for the twisted
   Eilenberg-Zilber reduction r: its homotopy is h' = h - h dl Phi h on
   the chains, so h' x = 0 when h x = 0 for the Shih homotopy h *)
let TWISTED_EILENBERG_ZILBER_HOMOTOPY_ZERO = prove
 (`!B G tau r dl bb n x.
     valid_twisting_operator (Twist B G tau) /\
     twisted_eilenberg_zilber (Twist B G tau)
       (tensor_product (chains B) (chains (group_simplicial_set G))) =
     (r,Pert dl bb) /\
     x IN group_carrier (FST (complex_of
       (chains (product_set B (group_simplicial_set G)))) n) /\
     map_frag (shih_homotopy B (group_simplicial_set G)
                 (chains (product_set B (group_simplicial_set
                   G)))) n x =
     frag_0
     ==> map_frag (reduction_h r) n x = frag_0`,
  let cp = `chains (product_set B (group_simplicial_set G))`
  and ct = `tensor_product (chains B) (chains (group_simplicial_set G))`
  and aw = `alexander_whitney B (group_simplicial_set G)
              (chains (product_set B (group_simplicial_set G)))
              (tensor_product (chains B)
                 (chains (group_simplicial_set G)))`
  and em = `eilenberg_maclane
              (tensor_product (chains B)
                 (chains (group_simplicial_set G)))
              (chains (product_set B (group_simplicial_set G)))`
  and sh = `shih_homotopy B (group_simplicial_set G)
              (chains (product_set B (group_simplicial_set G)))`
  and tp = `twisting_perturbation (Twist B G tau)
              (chains (product_set B (group_simplicial_set G)))` in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC
    STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP VALID_TWISTING_PARTS) THEN
  MP_TAC(SPECL [`B:simplicial_set`; `group_simplicial_set G`]
    VALID_EILENBERG_ZILBER) THEN
  ASM_REWRITE_TAC[eilenberg_zilber; reduction] THEN DISCH_TAC THEN
  MP_TAC(SPEC `Twist B G tau` VALID_TWISTING_PERTURBATION) THEN
  ASM_REWRITE_TAC[twisting_base; twisting_group; eilenberg_zilber;
    reduction] THEN DISCH_TAC THEN
  REWRITE_TAC[twisted_eilenberg_zilber; LET_DEF; LET_END_DEF;
    twisting_base; twisting_group; eilenberg_zilber; reduction] THEN
  MP_TAC(ISPECL [cp; ct; aw; em; sh; tp; `base_dimension_bound`;
    `chains (twisted_product (Twist B G tau))`; `left_degree_bound`]
    VALID_BASIC_PERTURBATION_LEMMA_WITH_TOP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC VALID_CHAINS THEN
       MATCH_MP_TAC VALID_TWISTED_PRODUCT THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[FUN_EQ_THM; CHAINS_MEMBER; TWISTED_PRODUCT_PARTS];
      REPEAT STRIP_TAC THEN
        MATCH_MP_TAC TWISTING_PERTURBATION_DIFFERENTIAL
      THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f':linear_map` (X_CHOOSE_THEN
    `g':linear_map`
    (X_CHOOSE_THEN `h':linear_map` (X_CHOOSE_THEN `dl':linear_map`
      STRIP_ASSUME_TAC)))) THEN
  ASM_REWRITE_TAC[PAIR_EQ] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
  ASM_SIMP_TAC[reduction_h; MAP_FRAG_ADDITIVE] THEN
  CONV_TAC FRAG_MODULE);;

(* the unit in dimension 0 is the base point *)
let SIMPLICIAL_UNIT_ZERO = prove
 (`!g. simplicial_unit g (&0) =
       abstract_simplex (base_point (group_simplicial_set g))`,
  MATCH_MP_TAC simplicial_group_INDUCT THEN
  REWRITE_TAC[simplicial_unit; group_simplicial_set;
    degenerate_base_point; abstract_simplex] THEN
  ONCE_REWRITE_TAC[list_init] THEN
  REWRITE_TAC[INT_LT_REFL; NUM_OF_INT_OF_NUM; list_init_num]);;

(* pair_frag (e_n; b) e_(n+1) = 0: (e_n; b) = s_n b (Lemma "The cone"
   (b)) and e_(n+1) = s_n e_n, so the pair has the common degeneracy
   s_n (Lemma "Product simplices" (d)) *)
let UNIT_CONE_PAIR_ZERO = prove
 (`!g n b.
     valid_simplicial_group g /\
     abstract_member (classifying_simplicial_set g) n b
     ==> pair_frag (gbar_cone g n (simplicial_unit g n) b)
           (simplicial_unit g (n + &1)) = frag_0`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    VALID_SIMPLICIAL_GROUP_LAWS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP VALID_CLASSIFYING_SET) THEN
  SUBGOAL_THEN `&0 <= n` ASSUME_TAC THENL
   [ASM_MESON_TAC[ABSTRACT_MEMBER_DIMENSION]; ALL_TAC] THEN
  SUBGOAL_THEN `abstract_member (group_simplicial_set g) n
                  (simplicial_unit g n)` ASSUME_TAC THENL
   [MATCH_MP_TAC SIMPLICIAL_UNIT_MEMBER THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`g:simplicial_group`; `n:int`; `simplicial_unit g n`;
    `b:abstract_simplex`] GBAR_CONE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`g:simplicial_group`; `n:int`; `n:int`]
    SIMPLICIAL_UNIT_DEGENERATE_ONCE) THEN
  ASM_REWRITE_TAC[INT_LE_REFL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(SPECL [`classifying_simplicial_set g`;
    `group_simplicial_set g`; `n + &1`; `n:int`;
    `b:abstract_simplex`; `simplicial_unit g n`]
    PRODUCT_SIMPLEX_COMMON_REPEAT) THEN
  ASM_REWRITE_TAC[INT_ARITH `(n + &1) - &1 = n`] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[pair_frag]]);;

(* Theorem "VALID_TWISTED_EILENBERG_ZILBER" for the universal twisting:
   the reduction r is valid, from the chains of T *)
let UNIVERSAL_TWISTED_REDUCTION = prove
 (`!g r dl bb.
     valid_simplicial_group g /\
     twisted_eilenberg_zilber
       (universal_twisting g (classifying_simplicial_set g))
       (tensor_product (chains (classifying_simplicial_set g))
          (chains (group_simplicial_set g))) =
     (r,Pert dl bb)
     ==> valid_reduction r /\
         reduction_top r = chains (twisted_product
           (universal_twisting g (classifying_simplicial_set g)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP UNIVERSAL_TWISTING) THEN
  SUBGOAL_THEN
   `twisting_base (universal_twisting g
     (classifying_simplicial_set g)) =
    classifying_simplicial_set g /\
    twisting_group (universal_twisting g
      (classifying_simplicial_set g)) =
    g` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[universal_twisting; twisting_base; twisting_group];
    ALL_TAC] THEN
  MP_TAC(ISPEC `universal_twisting g (classifying_simplicial_set g)`
    VALID_TWISTED_EILENBERG_ZILBER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r':reduction` (X_CHOOSE_THEN
    `dl':linear_map` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `r':reduction = r` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[PAIR_EQ]; ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Theorem "The contraction".                                                *)
(* ------------------------------------------------------------------------- *)

(* (a) chi = universal_contraction is a valid map of degree 1 on chains
   T, with chi (pair_frag b a) = (-1)^(n+1) pair_frag (a; b) e_(n+1);
   (b) d chi + chi d is the identity in degrees n >= 1, chi is 0 in
   degree 0, and chi chi = 0; (c) h chi = 0 for the Shih homotopy and
   h' chi = 0 for the homotopy of r *)
let UNIVERSAL_CONTRACTION = prove
 (`!g r dl bb.
     valid_simplicial_group g /\
     reduced_simplicial_set (group_simplicial_set g) /\
     twisted_eilenberg_zilber
       (universal_twisting g (classifying_simplicial_set g))
       (tensor_product (chains (classifying_simplicial_set g))
          (chains (group_simplicial_set g))) =
     (r,Pert dl bb)
     ==> valid_map (universal_contraction g (reduction_top r)) /\
         map_source (universal_contraction g (reduction_top r)) =
         reduction_top r /\
         map_target (universal_contraction g (reduction_top r)) =
         reduction_top r /\
         map_degree (universal_contraction g (reduction_top r)) = &1 /\
         (!n b a.
            abstract_member (classifying_simplicial_set g) n b /\
            abstract_member (group_simplicial_set g) n a
            ==> map_frag (universal_contraction g (reduction_top r)) n
                  (pair_frag b a) =
                frag_cmul (sign_power (n + &1))
                  (pair_frag (gbar_cone g n a b)
                     (simplicial_unit g (n + &1)))) /\
         (!n x.
            x IN group_carrier (FST (complex_of (reduction_top r)) n)
            ==> (&1 <= n
                 ==> frag_add
                       (SND (complex_of (reduction_top r)) (n + &1)
                          (map_frag (universal_contraction g
                             (reduction_top r)) n x))
                       (map_frag (universal_contraction g
                          (reduction_top r)) (n - &1)
                          (SND (complex_of (reduction_top r)) n
                            x)) = x) /\
                (n = &0
                 ==> map_frag (universal_contraction g
                   (reduction_top r))
                       n x = frag_0) /\
                map_frag (universal_contraction g (reduction_top r))
                  (n + &1)
                  (map_frag (universal_contraction g
                    (reduction_top r)) n
                     x) = frag_0 /\
                map_frag (shih_homotopy (classifying_simplicial_set g)
                            (group_simplicial_set g)
                            (chains (product_set
                               (classifying_simplicial_set g)
                               (group_simplicial_set g)))) (n + &1)
                  (map_frag (universal_contraction g
                    (reduction_top r)) n
                     x) = frag_0 /\
                map_frag (reduction_h r) (n + &1)
                  (map_frag (universal_contraction g
                    (reduction_top r)) n
                     x) = frag_0)`,
  let ct = `chains (twisted_product
              (universal_twisting g (classifying_simplicial_set g)))` in
  let chi = mk_comb(`universal_contraction g`, ct) in
  let tau0 = rand(rhs(concl(ISPECL [`classifying_simplicial_set g`;
               `g:simplicial_group`] universal_twisting))) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    VALID_SIMPLICIAL_GROUP_LAWS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP VALID_CLASSIFYING_SET) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    UNIVERSAL_TWISTED_PRODUCT) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP UNIVERSAL_TWISTING) THEN
  (* Theorem "VALID_TWISTED_EILENBERG_ZILBER" gives r *)
  SUBGOAL_THEN
   `twisting_base (universal_twisting g
     (classifying_simplicial_set g)) =
    classifying_simplicial_set g /\
    twisting_group (universal_twisting g
      (classifying_simplicial_set g)) =
    g` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[universal_twisting; twisting_base; twisting_group];
    ALL_TAC] THEN
  MP_TAC(ISPEC `universal_twisting g (classifying_simplicial_set g)`
    VALID_TWISTED_EILENBERG_ZILBER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r':reduction` (X_CHOOSE_THEN
    `dl':linear_map` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `r':reduction = r` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[PAIR_EQ]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  (* (a): chi is valid *)
  SUBGOAL_THEN
   `valid_map (universal_contraction g (chains (twisted_product
      (universal_twisting g (classifying_simplicial_set g))))) /\
    map_source (universal_contraction g (chains (twisted_product
      (universal_twisting g (classifying_simplicial_set g))))) =
    chains (twisted_product
      (universal_twisting g (classifying_simplicial_set g))) /\
    map_target (universal_contraction g (chains (twisted_product
      (universal_twisting g (classifying_simplicial_set g))))) =
    chains (twisted_product
      (universal_twisting g (classifying_simplicial_set g))) /\
    map_degree (universal_contraction g (chains (twisted_product
      (universal_twisting g (classifying_simplicial_set g))))) = &1`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[universal_contraction; MAP_ON_GENERATORS_PARTS] THEN
    MATCH_MP_TAC VALID_MAP_ON_GENERATORS THEN
    MAP_EVERY X_GEN_TAC [`n:int`; `t:generator`] THEN
    REWRITE_TAC[CHAINS_MEMBER] THEN
      ASM_REWRITE_TAC[PRODUCT_SET_PARTS] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:simplex` (CONJUNCTS_THEN2 SUBST1_TAC
      (X_CHOOSE_THEN `b:abstract_simplex` (X_CHOOSE_THEN
        `a:abstract_simplex` STRIP_ASSUME_TAC)))) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
    REWRITE_TAC[is_group_unit; EQUAL_DATA] THEN
    COND_CASES_TAC THEN REWRITE_TAC[COMBINATION_ZERO] THEN
    MATCH_MP_TAC COMBINATION_OF_TERMS_IN THEN
    REWRITE_TAC[MEM; PAIR_EQ] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[CHAINS_MEMBER; injectivity "generator"; UNWIND_THM1;
      PRODUCT_SET_PARTS] THEN
    MP_TAC(SPECL [`g:simplicial_group`; `n:int`; `a:abstract_simplex`;
      `b:abstract_simplex`] GBAR_CONE) THEN
    SUBGOAL_THEN `&0 <= n` ASSUME_TAC THENL
     [ASM_MESON_TAC[ABSTRACT_MEMBER_DIMENSION]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `disjoint_degeneracies (absm_degeneracy b)
        (absm_degeneracy a)` THEN
      REWRITE_TAC[disjoint_degeneracies; GSYM EX_MEM] THEN MESON_TAC[];
      DISCH_THEN(fun th -> REWRITE_TAC[SYM th] THEN ASSUME_TAC th)] THEN
    MAP_EVERY EXISTS_TAC [`gbar_cone g n a b`;
      `simplicial_unit g (n + &1)`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
        is_eq (concl th) && lhs (concl th) = `gbar_cone g n a b`)) THEN
      REWRITE_TAC[disjoint_degeneracies; absm_degeneracy;
        degeneracy_indices; EX];
      MATCH_MP_TAC SIMPLICIAL_UNIT_MEMBER THEN ASM_REWRITE_TAC[] THEN
      ASM_ARITH_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC UNIVERSAL_CONTRACTION_PAIR THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n b a. abstract_member (classifying_simplicial_set g) n b /\
            abstract_member (group_simplicial_set g) n a
            ==> abstract_member (classifying_simplicial_set g) (n + &1)
                  (gbar_cone g n a b) /\
                abstract_member (group_simplicial_set g) (n + &1)
                  (simplicial_unit g (n + &1))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 <= n` ASSUME_TAC THENL
     [ASM_MESON_TAC[ABSTRACT_MEMBER_DIMENSION]; ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(SPECL [`g:simplicial_group`; `n:int`; `a:abstract_simplex`;
        `b:abstract_simplex`] GBAR_CONE) THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC SIMPLICIAL_UNIT_MEMBER THEN ASM_REWRITE_TAC[] THEN
      ASM_ARITH_TAC];
    ALL_TAC] THEN
  (* (b): chi chi = 0 *)
  SUBGOAL_THEN (subst [ct,`ct:chain_complex`; chi,`chi:linear_map`]
   `!n x. x IN group_carrier (FST (complex_of ct) n)
          ==> map_frag chi (n + &1) (map_frag chi n x) = frag_0`)
  (LABEL_TAC "cc") THENL
   [GEN_TAC THEN MATCH_MP_TAC UNIVERSAL_TOTAL_CARRIER_INDUCT THEN
    ASM_REWRITE_TAC[MAP_FRAG_ADDITIVE] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC FRAG_MODULE;
      ALL_TAC] THEN
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`n:int`; `b:abstract_simplex`;
      `a:abstract_simplex`] o check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[UNIVERSAL_CONTRACTION_PAIR; MAP_FRAG_FRAG_EXTEND;
      UNIT_CONE_PAIR_ZERO] THEN
    CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  (* (c): h chi = 0 *)
  SUBGOAL_THEN (subst [ct,`ct:chain_complex`; chi,`chi:linear_map`]
   `!n x. x IN group_carrier (FST (complex_of ct) n)
          ==> map_frag (shih_homotopy (classifying_simplicial_set g)
                 (group_simplicial_set g)
                 (chains (product_set (classifying_simplicial_set g)
                    (group_simplicial_set g)))) (n + &1)
                (map_frag chi n x) = frag_0`)
  (LABEL_TAC "hc") THENL
   [GEN_TAC THEN MATCH_MP_TAC UNIVERSAL_TOTAL_CARRIER_INDUCT THEN
    ASM_REWRITE_TAC[MAP_FRAG_ADDITIVE] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC FRAG_MODULE;
      ALL_TAC] THEN
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[UNIVERSAL_CONTRACTION_PAIR; MAP_FRAG_FRAG_EXTEND;
      UNIVERSAL_SHIH_CONTRACTION_PAIR] THEN
    CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  (* (b): chi is 0 in degree 0, where the one generator has a = e_0 *)
  SUBGOAL_THEN (subst [ct,`ct:chain_complex`; chi,`chi:linear_map`]
   `!x. x IN group_carrier (FST (complex_of ct) (&0))
        ==> map_frag chi (&0) x = frag_0`)
  (LABEL_TAC "z") THENL
   [MATCH_MP_TAC UNIVERSAL_TOTAL_CARRIER_INDUCT THEN
    ASM_REWRITE_TAC[MAP_FRAG_ADDITIVE] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC FRAG_MODULE;
      ALL_TAC] THEN
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq (concl th) && rhs (concl th) = `pair_frag b a`)) THEN
    REWRITE_TAC[UNIVERSAL_CONTRACTION_GENERATOR] THEN
    MP_TAC(SPECL [`g:simplicial_group`; `r:reduction`; `dl:linear_map`;
      `bb:int->generator->int`] LOW_DEGREES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `Gmsm (Crpr b a)` o last o CONJUNCTS) THEN
    ASM_REWRITE_TAC[PRODUCT_SET_PARTS; injectivity "generator";
      injectivity "simplex"] THEN
    SIMP_TAC[SIMPLICIAL_UNIT_ZERO];
    ALL_TAC] THEN
  (* (b): d chi + chi d is the identity in the degrees n >= 1 *)
  SUBGOAL_THEN (subst [ct,`ct:chain_complex`; chi,`chi:linear_map`]
   `!n x. &1 <= n /\ x IN group_carrier (FST (complex_of ct) n)
          ==> frag_add (SND (complex_of ct) (n + &1) (map_frag chi n x))
                (map_frag chi (n - &1) (SND (complex_of ct) n x)) = x`)
  (LABEL_TAC "id") THENL
   [GEN_TAC THEN ASM_CASES_TAC `&1 <= n` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC UNIVERSAL_TOTAL_CARRIER_INDUCT THEN
    ASM_REWRITE_TAC[MAP_FRAG_ADDITIVE; SND_COMPLEX_OF_CLAUSES] THEN
    REPEAT CONJ_TAC THENL
     [CONV_TAC FRAG_MODULE;
      REPEAT GEN_TAC THEN DISCH_THEN(ACCEPT_TAC o MATCH_MP(prove
       (`!a b c d x y:generator frag.
           frag_add a b = x /\ frag_add c d = y
           ==> frag_add (frag_sub a c) (frag_sub b d) = frag_sub x y`,
        REPEAT STRIP_TAC THEN
          REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM)) THEN
        CONV_TAC FRAG_MODULE)));
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC UNIVERSAL_CONTRACTION_HOMOTOPY_PAIR THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [DISCH_TAC THEN USE_THEN "id" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST_ALL_TAC THEN USE_THEN "z" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    USE_THEN "cc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    USE_THEN "hc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* (c): h' chi = 0, by Theorem "The basic perturbation lemma" *)
  MP_TAC(REWRITE_RULE[GSYM universal_twisting]
    (SPECL [`classifying_simplicial_set g`; `g:simplicial_group`; tau0]
      TWISTED_EILENBERG_ZILBER_HOMOTOPY_ZERO)) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MAP_EVERY EXISTS_TAC [`dl:linear_map`; `bb:int->generator->int`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ALL_TAC; USE_THEN "hc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `!k. group_carrier (FST (complex_of (chains (product_set
      (classifying_simplicial_set g) (group_simplicial_set g)))) k) =
    group_carrier (FST (complex_of (chains (twisted_product
      (universal_twisting g (classifying_simplicial_set g))))) k)`
    (fun th -> REWRITE_TAC[th]) THENL
   [ASM_REWRITE_TAC[CARRIER_COMPLEX_OF; CHAINS_MEMBER]; ALL_TAC] THEN
  MP_TAC(ISPECL [chi; `n:int`; `x:generator frag`] MAP_FRAG_IN_CARRIER)
  THEN ASM_REWRITE_TAC[]);;

(* (d) chi' = f' chi g' (tensor_contraction of classifying_space) is a
   valid map of degree 1 on M_t, D chi' + chi' D is the identity in
   degrees n >= 1, chi' is 0 in degree 0, and chi' chi' = 0 *)
let TENSOR_CONTRACTION = prove
 (`!g r dl bb.
     valid_simplicial_group g /\
     reduced_simplicial_set (group_simplicial_set g) /\
     twisted_eilenberg_zilber
       (universal_twisting g (classifying_simplicial_set g))
       (tensor_product (chains (classifying_simplicial_set g))
          (chains (group_simplicial_set g))) =
     (r,Pert dl bb)
     ==> valid_map (compose_maps_memoized (reduction_f r)
                      (compose_maps (universal_contraction g
                         (reduction_top r)) (reduction_g r))) /\
         map_source (compose_maps_memoized (reduction_f r)
                       (compose_maps (universal_contraction g
                          (reduction_top r)) (reduction_g r))) =
         reduction_bottom r /\
         map_target (compose_maps_memoized (reduction_f r)
                       (compose_maps (universal_contraction g
                          (reduction_top r)) (reduction_g r))) =
         reduction_bottom r /\
         map_degree (compose_maps_memoized (reduction_f r)
                       (compose_maps (universal_contraction g
                          (reduction_top r)) (reduction_g r))) = &1 /\
         (!n x.
            x IN group_carrier (FST (complex_of (reduction_bottom r)) n)
            ==> (&1 <= n
                 ==> frag_add
                       (SND (complex_of (reduction_bottom r)) (n + &1)
                          (map_frag (compose_maps_memoized
                            (reduction_f r)
                             (compose_maps (universal_contraction g
                                (reduction_top r))
                                  (reduction_g r))) n x))
                       (map_frag (compose_maps_memoized (reduction_f r)
                          (compose_maps (universal_contraction g
                             (reduction_top r)) (reduction_g
                               r))) (n - &1)
                          (SND (complex_of (reduction_bottom r)) n x)) =
                     x) /\
                (n = &0
                 ==> map_frag (compose_maps_memoized (reduction_f r)
                       (compose_maps (universal_contraction g
                          (reduction_top r)) (reduction_g r))) n x =
                     frag_0) /\
                map_frag (compose_maps_memoized (reduction_f r)
                  (compose_maps (universal_contraction g
                     (reduction_top r)) (reduction_g r))) (n + &1)
                  (map_frag (compose_maps_memoized (reduction_f r)
                     (compose_maps (universal_contraction g
                        (reduction_top r)) (reduction_g r))) n x) =
                frag_0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`g:simplicial_group`; `r:reduction`; `dl:linear_map`;
    `bb:int->generator->int`] UNIVERSAL_CONTRACTION) THEN
  MP_TAC(SPECL [`g:simplicial_group`; `r:reduction`; `dl:linear_map`;
    `bb:int->generator->int`] UNIVERSAL_TWISTED_REDUCTION) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `r:reduction` (cases "reduction")) THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:chain_complex` (X_CHOOSE_THEN
    `d:chain_complex` (X_CHOOSE_THEN `f1:linear_map` (X_CHOOSE_THEN
      `g1:linear_map` (X_CHOOSE_THEN `h1:linear_map`
        SUBST_ALL_TAC))))) THEN
  REWRITE_TAC[reduction_top; reduction_bottom; reduction_f; reduction_g;
    reduction_h] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC) THEN
  STRIP_TAC THEN
  ABBREV_TAC `chi = universal_contraction g (chains (twisted_product
    (universal_twisting g (classifying_simplicial_set g))))` THEN
  FIRST_X_ASSUM(LABEL_TAC "uc" o check (fun th ->
    can (find_term ((=) `shih_homotopy`)) (concl th))) THEN
  ABBREV_TAC `c = chains (twisted_product
    (universal_twisting g (classifying_simplicial_set g)))` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[valid_reduction] o
    check (fun th -> concl th = `valid_reduction (Rdct c d f1 g1 h1)`))
  THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP REDUCTION_CARRIERS) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fc") (CONJUNCTS_THEN2
    (LABEL_TAC "gc") (CONJUNCTS_THEN2 (LABEL_TAC "hc") (CONJUNCTS_THEN2
      (LABEL_TAC "dc") (LABEL_TAC "dd" o CONJUNCT1))))) THEN
  SUBGOAL_THEN
   `(!n x. x IN group_carrier (FST (complex_of c) n)
           ==> SND (complex_of d) n (map_frag f1 n x) =
               map_frag f1 (n - &1) (SND (complex_of c) n x)) /\
    (!n x. x IN group_carrier (FST (complex_of d) n)
           ==> SND (complex_of c) n (map_frag g1 n x) =
               map_frag g1 (n - &1) (SND (complex_of d) n x))`
  (CONJUNCTS_THEN2 (LABEL_TAC "fd") (LABEL_TAC "gd")) THENL
   [MP_TAC(SPEC `f1:linear_map` VALID_CHAIN_MAP_ALT) THEN
    MP_TAC(SPEC `g1:linear_map` VALID_CHAIN_MAP_ALT) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  (* (d): chi' is a valid map, as a composite (Lemma "Operations on
     maps") *)
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[valid_chain_map] o
    check (fun th -> concl th = `valid_chain_map f1`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[valid_chain_map] o
    check (fun th -> concl th = `valid_chain_map g1`)) THEN
  MP_TAC(ISPECL [`chi:linear_map`; `g1:linear_map`] VALID_COMPOSE_MAPS)
  THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f1:linear_map`; `compose_maps chi g1`]
    VALID_COMPOSE_MAPS_MEMOIZED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[INT_ADD_LID; INT_ADD_RID] THEN
  SUBGOAL_THEN
   `!n x. x IN group_carrier (FST (complex_of d) n)
          ==> map_frag (compose_maps_memoized f1 (compose_maps
            chi g1)) n x
              = map_frag f1 (n + &1) (map_frag chi n (map_frag
                g1 n x)) /\
              map_frag g1 n x IN group_carrier (FST (complex_of c) n) /\
              map_frag chi n (map_frag g1 n x) IN
              group_carrier (FST (complex_of c) (n + &1))`
  (LABEL_TAC "X") THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`chi:linear_map`; `n:int`; `map_frag g1 n x`]
      MAP_FRAG_IN_CARRIER) THEN
    USE_THEN "gc" (MP_TAC o SPECL [`n:int`; `x:generator frag`]) THEN
    ASM_SIMP_TAC[INT_ADD_LID; INT_ADD_RID];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  USE_THEN "X" (MP_TAC o SPECL [`n:int`; `x:generator frag`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `z = map_frag g1 n x` THEN
  USE_THEN "uc" (MP_TAC o SPECL [`n:int`; `z:generator frag`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "zid") (CONJUNCTS_THEN2
    (LABEL_TAC "z0") STRIP_ASSUME_TAC)) THEN
  REPEAT CONJ_TAC THENL
   [(* D chi' + chi' D = f' (d chi + chi d) g' = f' g' = 1 *)
    DISCH_TAC THEN
    USE_THEN "X" (MP_TAC o SPECL [`n - &1`; `SND (complex_of d)
      n x`]) THEN
    ANTS_TAC THENL
     [USE_THEN "dd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
      REWRITE_TAC[INT_SUB_ADD] THEN
    USE_THEN "gd" (MP_TAC o SPECL [`n:int`; `x:generator frag`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "fd" (MP_TAC o SPECL [`n + &1`; `map_frag chi n z`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[INT_ARITH `(n + &1) - &1 = n`;
      GSYM(CONJUNCT1(CONJUNCT2(SPEC_ALL MAP_FRAG_ADDITIVE)))] THEN
    USE_THEN "zid" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `&1 <= n`)]) THEN
    EXPAND_TAC "z" THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      can (term_match [] `map_frag f1 n (map_frag g1 n x) = x`)
        (snd(dest_imp(snd(strip_forall(concl th))))))) THEN
    ASM_REWRITE_TAC[];
    (* chi' is 0 in degree 0, where chi is 0 *)
    DISCH_TAC THEN
    USE_THEN "z0" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `n = &0`)]) THEN
    REWRITE_TAC[MAP_FRAG_ADDITIVE];
    ALL_TAC] THEN
  (* chi' chi' = f' chi (1 - d h' - h' d) chi g' = 0 *)
  USE_THEN "X" (MP_TAC o SPECL [`n + &1`;
    `map_frag f1 (n + &1) (map_frag chi n z)`]) THEN
  ANTS_TAC THENL
   [USE_THEN "fc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  (* h' d chi g' = 0 *)
  SUBGOAL_THEN
   `map_frag h1 n (SND (complex_of c) (n + &1) (map_frag chi n z)) =
    frag_0`
  ASSUME_TAC THENL
   [ASM_CASES_TAC `&1 <= n` THENL
     [USE_THEN "zid" (MP_TAC o C MATCH_MP (ASSUME `&1 <= n`)) THEN
      DISCH_THEN(SUBST1_TAC o MATCH_MP (FRAG_MODULE
        `frag_add a b = (z:generator frag) ==> a = frag_sub z b`)) THEN
      REWRITE_TAC[MAP_FRAG_ADDITIVE] THEN
      USE_THEN "uc" (MP_TAC o SPECL [`n - &1`;
        `SND (complex_of c) n z`]) THEN
      ANTS_TAC THENL
       [USE_THEN "dc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN
      REWRITE_TAC[INT_SUB_ADD] THEN DISCH_THEN SUBST1_TAC THEN
      EXPAND_TAC "z" THEN
      FIRST_X_ASSUM(fun th -> REWRITE_TAC[MATCH_MP (check (fun th ->
        can (term_match [] `map_frag h1 n (map_frag g1 n x) = frag_0`)
          (snd(dest_imp(snd(strip_forall(concl th)))))) th)
        (ASSUME `x IN group_carrier (FST (complex_of d) n)`)]) THEN
      CONV_TAC FRAG_MODULE;
      ALL_TAC] THEN
    ASM_CASES_TAC `n:int = &0` THENL
     [USE_THEN "z0" (fun th -> REWRITE_TAC[MATCH_MP th
        (ASSUME `n = &0`)]) THEN
      REWRITE_TAC[MAP_FRAG_ADDITIVE; SND_COMPLEX_OF_CLAUSES];
      ALL_TAC] THEN
    (* in negative degrees the chains of T are 0 *)
    SUBGOAL_THEN `z:generator frag = frag_0` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM FRAG_SUPPORT_EQ_EMPTY; EXTENSION;
       NOT_IN_EMPTY] THEN
      X_GEN_TAC `t:generator` THEN DISCH_TAC THEN
      UNDISCH_TAC `z IN group_carrier (FST (complex_of c) n)` THEN
      REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM; SUBSET] THEN
      DISCH_THEN(MP_TAC o SPEC `t:generator`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`twisted_product (universal_twisting g
          (classifying_simplicial_set g))`; `n:int`; `t:generator`]
        CHAINS_MEMBER_NONNEG) THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
        UNIVERSAL_TWISTED_PRODUCT o
        check (fun th -> concl th = `valid_simplicial_group g`)) THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      REWRITE_TAC[MAP_FRAG_ADDITIVE; SND_COMPLEX_OF_CLAUSES]];
    ALL_TAC] THEN
  (* so g' f' (chi z) = chi z, and chi chi z = 0 *)
  SUBGOAL_THEN
   `map_frag g1 (n + &1) (map_frag f1 (n + &1) (map_frag chi n z)) =
    map_frag chi n z`
  SUBST1_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPECL [`n + &1`; `map_frag chi n z`] o
      check (fun th -> can (find_term ((=) `frag_sub:generator frag->
        generator frag->generator frag`)) (concl th) &&
        can (find_term ((=) `h1:linear_map`)) (concl th) &&
        is_forall (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[SND_COMPLEX_OF_CLAUSES;
      INT_ARITH `(n + &1) - &1 = n`] THEN
    CONV_TAC FRAG_MODULE;
    ASM_REWRITE_TAC[MAP_FRAG_ADDITIVE]]);;

(* ------------------------------------------------------------------------- *)
(* Lemma "The twisting by the bar construction".                             *)
(* ------------------------------------------------------------------------- *)

(* the chains of a tensor product (N (x) Bar) whose support consists of
   generators (b (x) x) (x) v with |b| <= k *)
let left_left_filtration = new_definition
  `left_left_filtration k =
     {c:generator frag |
        !t. t IN frag_support c
            ==> ?q p b y r v. t = Tnpr (Deg q (Tnpr (Deg p b)
              y)) (Deg r v)
                              /\ p <= k}`;;

(* the chains whose support consists of generators z (x) [a_1 | ... | a_j]
   with j <= k *)
let bar_length_filtration = new_definition
  `bar_length_filtration k =
     {c:generator frag |
        !t. t IN frag_support c
            ==> ?q z r l. t = Tnpr (Deg q z) (Deg r (Abar l)) /\
                          &(LENGTH l) <= k}`;;

(* (a) for a valid complex N with the members of M whose differential is
   a derivation for the action R, the twisting delta of tensor_product N
   Bar is a valid map of degree -1, with delta (z (x) []) = 0 and delta (z
   (x) [x | v]) = (-1)^k R (z (x) x) (x) v, lowering the bar length by
   one; (b) the perturbed complex is valid *)
let BAR_TWISTING_PERTURBATION = prove
 (`!g N.
     valid_simplicial_group g /\
     reduced_simplicial_set (group_simplicial_set g) /\
     valid_complex N /\
     complex_member N =
     complex_member (tensor_product (chains
       (classifying_simplicial_set g))
                       (chains (group_simplicial_set g))) /\
     (!k q z y.
        z IN group_carrier (FST (complex_of N) k) /\
        y IN group_carrier
               (FST (complex_of (chains (group_simplicial_set g))) q)
        ==> SND (complex_of N) (k + q)
              (module_action g (tensor_frag k q z y)) =
            frag_add
              (module_action g
                 (tensor_frag (k - &1) q (SND (complex_of N) k z) y))
              (frag_cmul (sign_power k)
                 (module_action g
                    (tensor_frag k (q - &1) z
                       (SND (complex_of (chains
                         (group_simplicial_set g)))
                          q y)))))
     ==> valid_map (bar_twisting_perturbation
                      (simplicial_group_algebra g
                         (chains (group_simplicial_set g)))
                      (tensor_product N (bar (simplicial_group_algebra g
                         (chains (group_simplicial_set g)))))) /\
         map_degree (bar_twisting_perturbation
                       (simplicial_group_algebra g
                          (chains (group_simplicial_set g)))
                       (tensor_product N (bar
                         (simplicial_group_algebra g
                          (chains (group_simplicial_set g)))))) = -- &1
                            /\
         map_source (bar_twisting_perturbation
                       (simplicial_group_algebra g
                          (chains (group_simplicial_set g)))
                       (tensor_product N (bar
                         (simplicial_group_algebra g
                          (chains (group_simplicial_set g)))))) =
         tensor_product N (bar (simplicial_group_algebra g
                                  (chains (group_simplicial_set g)))) /\
         map_target (bar_twisting_perturbation
                       (simplicial_group_algebra g
                          (chains (group_simplicial_set g)))
                       (tensor_product N (bar
                         (simplicial_group_algebra g
                          (chains (group_simplicial_set g)))))) =
         tensor_product N (bar (simplicial_group_algebra g
                                  (chains (group_simplicial_set g)))) /\
         (!k z.
            z IN group_carrier (FST (complex_of N) k)
            ==> map_frag (bar_twisting_perturbation
                            (simplicial_group_algebra g
                               (chains (group_simplicial_set g)))
                            (tensor_product N
                               (bar (simplicial_group_algebra g
                                  (chains (group_simplicial_set g))))))
                  (k + &0) (tensor_frag k (&0) z (frag_of (Abar []))) =
                frag_0) /\
         (!k d m z x v.
            &1 <= d /\
            z IN group_carrier (FST (complex_of N) k) /\
            x IN group_carrier
                   (FST (complex_of (chains
                     (group_simplicial_set g))) d) /\
            v IN group_carrier
                   (FST (complex_of (bar (simplicial_group_algebra g
                      (chains (group_simplicial_set g))))) m)
            ==> map_frag (bar_twisting_perturbation
                            (simplicial_group_algebra g
                               (chains (group_simplicial_set g)))
                            (tensor_product N
                               (bar (simplicial_group_algebra g
                                  (chains (group_simplicial_set g))))))
                  (k + (d + &1 + m))
                  (tensor_frag k (d + &1 + m) z
                    (bar_prefix_frag d x v)) =
                frag_cmul (sign_power k)
                  (tensor_frag (k + d) m
                     (module_action g (tensor_frag k d z x)) v)) /\
         (!n j x.
            x IN group_carrier
                   (FST (complex_of (tensor_product N
                      (bar (simplicial_group_algebra g
                         (chains (group_simplicial_set g)))))) n) /\
            x IN bar_length_filtration j
            ==> map_frag (bar_twisting_perturbation
                            (simplicial_group_algebra g
                               (chains (group_simplicial_set g)))
                            (tensor_product N
                               (bar (simplicial_group_algebra g
                                  (chains (group_simplicial_set g))))))
                  n x IN bar_length_filtration (j - &1)) /\
         valid_complex
           (perturbed_complex
              (tensor_product N (bar (simplicial_group_algebra g
                 (chains (group_simplicial_set g)))))
              (bar_twisting_perturbation
                 (simplicial_group_algebra g
                    (chains (group_simplicial_set g)))
                 (tensor_product N (bar (simplicial_group_algebra g
                    (chains (group_simplicial_set g)))))))`,
  HOLE_TAC);;

(* (c) M and M_t satisfy the hypotheses of (a): they are valid
   complexes with the members of M whose differential is a derivation
   for the action R; so ut and hat of classifying_space are valid
   complexes with the same members *)
let BAR_TWISTED_COMPLEXES = prove
 (`!g r dl bb.
     valid_simplicial_group g /\
     reduced_simplicial_set (group_simplicial_set g) /\
     twisted_eilenberg_zilber
       (universal_twisting g (classifying_simplicial_set g))
       (tensor_product (chains (classifying_simplicial_set g))
          (chains (group_simplicial_set g))) =
     (r,Pert dl bb)
     ==> (!N. N = tensor_product (chains (classifying_simplicial_set g))
                    (chains (group_simplicial_set g)) \/
              N = reduction_bottom r
              ==> valid_complex N /\
                  complex_member N =
                  complex_member
                    (tensor_product (chains
                      (classifying_simplicial_set g))
                       (chains (group_simplicial_set g))) /\
                  (!k q z y.
                     z IN group_carrier (FST (complex_of N) k) /\
                     y IN group_carrier
                            (FST (complex_of
                               (chains (group_simplicial_set g))) q)
                     ==> SND (complex_of N) (k + q)
                           (module_action g (tensor_frag k q z y)) =
                         frag_add
                           (module_action g
                              (tensor_frag (k - &1) q
                                 (SND (complex_of N) k z) y))
                           (frag_cmul (sign_power k)
                              (module_action g
                                 (tensor_frag k (q - &1) z
                                    (SND (complex_of (chains
                                       (group_simplicial_set g))) q
                                       y)))))) /\
         valid_complex
           (perturbed_complex
              (tensor_product
                 (tensor_product (chains (classifying_simplicial_set g))
                    (chains (group_simplicial_set g)))
                 (bar (simplicial_group_algebra g
                    (chains (group_simplicial_set g)))))
              (bar_twisting_perturbation
                 (simplicial_group_algebra g
                    (chains (group_simplicial_set g)))
                 (tensor_product
                    (tensor_product (chains
                      (classifying_simplicial_set g))
                       (chains (group_simplicial_set g)))
                    (bar (simplicial_group_algebra g
                       (chains (group_simplicial_set g))))))) /\
         valid_complex
           (perturbed_complex
              (tensor_product (reduction_bottom r)
                 (bar (simplicial_group_algebra g
                    (chains (group_simplicial_set g)))))
              (bar_twisting_perturbation
                 (simplicial_group_algebra g
                    (chains (group_simplicial_set g)))
                 (tensor_product (reduction_bottom r)
                    (bar (simplicial_group_algebra g
                       (chains (group_simplicial_set g))))))) /\
         complex_member
           (perturbed_complex
              (tensor_product (reduction_bottom r)
                 (bar (simplicial_group_algebra g
                    (chains (group_simplicial_set g)))))
              (bar_twisting_perturbation
                 (simplicial_group_algebra g
                    (chains (group_simplicial_set g)))
                 (tensor_product (reduction_bottom r)
                    (bar (simplicial_group_algebra g
                       (chains (group_simplicial_set g))))))) =
         complex_member
           (perturbed_complex
              (tensor_product
                 (tensor_product (chains (classifying_simplicial_set g))
                    (chains (group_simplicial_set g)))
                 (bar (simplicial_group_algebra g
                    (chains (group_simplicial_set g)))))
              (bar_twisting_perturbation
                 (simplicial_group_algebra g
                    (chains (group_simplicial_set g)))
                 (tensor_product
                    (tensor_product (chains
                      (classifying_simplicial_set g))
                       (chains (group_simplicial_set g)))
                    (bar (simplicial_group_algebra g
                       (chains (group_simplicial_set g)))))))`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Lemma "The left reduction".                                               *)
(* ------------------------------------------------------------------------- *)

(* red_a of classifying_space is a valid reduction from hat to chains W
   (the objects ut, hat, f_a, g_a, h_a as classifying_space defines
   them) *)
let CLASSIFYING_LEFT_REDUCTION = prove
 (`!g r dl bb ut hat fa ga ha.
     valid_simplicial_group g /\
     reduced_simplicial_set (group_simplicial_set g) /\
     twisted_eilenberg_zilber
       (universal_twisting g (classifying_simplicial_set g))
       (tensor_product (chains (classifying_simplicial_set g))
          (chains (group_simplicial_set g))) =
     (r,Pert dl bb) /\
     ut = perturbed_complex
            (tensor_product
               (tensor_product (chains (classifying_simplicial_set g))
                  (chains (group_simplicial_set g)))
               (bar (simplicial_group_algebra g
                  (chains (group_simplicial_set g)))))
            (bar_twisting_perturbation
               (simplicial_group_algebra g (chains
                 (group_simplicial_set g)))
               (tensor_product
                  (tensor_product (chains
                    (classifying_simplicial_set g))
                     (chains (group_simplicial_set g)))
                  (bar (simplicial_group_algebra g
                     (chains (group_simplicial_set g)))))) /\
     hat = perturbed_complex
             (tensor_product (reduction_bottom r)
                (bar (simplicial_group_algebra g
                   (chains (group_simplicial_set g)))))
             (bar_twisting_perturbation
                (simplicial_group_algebra g
                   (chains (group_simplicial_set g)))
                (tensor_product (reduction_bottom r)
                   (bar (simplicial_group_algebra g
                      (chains (group_simplicial_set g)))))) /\
     fa = map_on_generators ut (chains
       (classifying_simplicial_set g)) (&0)
            (\n t.
               match t with
                 Tnpr (Deg q (Tnpr (Deg p b) (Deg s y))) (Deg rr v) ->
                   if s = &0 /\ rr = &0 then generator_combination n b
                   else zero_combination n
               | _ -> zero_combination n) /\
     ga = map_on_generators (chains (classifying_simplicial_set
       g)) ut (&0)
            (\n b.
               generator_combination n
                 (Tnpr (Deg n (Tnpr (Deg n b)
                         (Deg (&0) (Gmsm (base_point
                            (group_simplicial_set g))))))
                    (Deg (&0) (Abar [])))) /\
     ha = map_on_generators ut ut (&1)
            (\n t.
               match t with
                 Tnpr (Deg q (Tnpr (Deg d11 b) (Deg d12 x)))
                      (Deg d2 (Abar l)) ->
                   if d12 > &0 then
                     combination_of_terms (n + &1)
                       [(sign_power d11,
                         Tnpr (Deg d11 (Tnpr (Deg d11 b)
                                 (Deg (&0) (Gmsm (base_point
                                    (group_simplicial_set g))))))
                           (Deg (&1 + d12 + d2)
                              (Abar (CONS (Deg d12 x) l))))]
                   else zero_combination (n + &1)
               | _ -> zero_combination (n + &1))
     ==> valid_reduction
           (special_perturbation_lemma_2
              (Rdct ut (chains (classifying_simplicial_set g)) fa ga ha)
              (Pert (tensor_maps ut ut dl
                       (identity_map (bar (simplicial_group_algebra g
                          (chains (group_simplicial_set g))))))
                 left_left_degree_bound)
              hat) /\
         reduction_top
           (special_perturbation_lemma_2
              (Rdct ut (chains (classifying_simplicial_set g)) fa ga ha)
              (Pert (tensor_maps ut ut dl
                       (identity_map (bar (simplicial_group_algebra g
                          (chains (group_simplicial_set g))))))
                 left_left_degree_bound)
              hat) = hat /\
         reduction_bottom
           (special_perturbation_lemma_2
              (Rdct ut (chains (classifying_simplicial_set g)) fa ga ha)
              (Pert (tensor_maps ut ut dl
                       (identity_map (bar (simplicial_group_algebra g
                          (chains (group_simplicial_set g))))))
                 left_left_degree_bound)
              hat) = chains (classifying_simplicial_set g)`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Lemma "The right reduction".                                              *)
(* ------------------------------------------------------------------------- *)

(* red_b of classifying_space is a valid reduction from hat to Bar, and
   the chain of its map f on a generator is that of f_b (the objects tu,
   hat, f_b, g_b, h_b as classifying_space defines them) *)
let CLASSIFYING_RIGHT_REDUCTION = prove
 (`!g r dl bb tu hat fb gb hb.
     valid_simplicial_group g /\
     reduced_simplicial_set (group_simplicial_set g) /\
     twisted_eilenberg_zilber
       (universal_twisting g (classifying_simplicial_set g))
       (tensor_product (chains (classifying_simplicial_set g))
          (chains (group_simplicial_set g))) =
     (r,Pert dl bb) /\
     tu = tensor_product (reduction_bottom r)
            (bar (simplicial_group_algebra g
               (chains (group_simplicial_set g)))) /\
     hat = perturbed_complex tu
             (bar_twisting_perturbation
                (simplicial_group_algebra g
                   (chains (group_simplicial_set g))) tu) /\
     fb = map_on_generators tu
            (bar (simplicial_group_algebra g
               (chains (group_simplicial_set g)))) (&0)
            (\n t.
               match t with
                 Tnpr (Deg p z) (Deg q v) ->
                   if p = &0 then generator_combination n v
                   else zero_combination n
               | _ -> zero_combination n) /\
     gb = map_on_generators
            (bar (simplicial_group_algebra g
               (chains (group_simplicial_set g)))) tu (&0)
            (\n v.
               generator_combination n
                 (Tnpr (Deg (&0) (Tnpr (Deg (&0) (Gmsm (Gbar [])))
                          (Deg (&0) (Gmsm (base_point
                             (group_simplicial_set g))))))
                    (Deg n v))) /\
     hb = tensor_maps tu tu
            (compose_maps_memoized (reduction_f r)
               (compose_maps (universal_contraction g (reduction_top r))
                  (reduction_g r)))
            (identity_map (bar (simplicial_group_algebra g
               (chains (group_simplicial_set g)))))
     ==> valid_reduction
           (special_perturbation_lemma_2
              (Rdct tu (bar (simplicial_group_algebra g
                          (chains (group_simplicial_set g)))) fb gb hb)
              (Pert (bar_twisting_perturbation
                       (simplicial_group_algebra g
                          (chains (group_simplicial_set g))) tu)
                 bar_length_bound)
              hat) /\
         reduction_top
           (special_perturbation_lemma_2
              (Rdct tu (bar (simplicial_group_algebra g
                          (chains (group_simplicial_set g)))) fb gb hb)
              (Pert (bar_twisting_perturbation
                       (simplicial_group_algebra g
                          (chains (group_simplicial_set g))) tu)
                 bar_length_bound)
              hat) = hat /\
         reduction_bottom
           (special_perturbation_lemma_2
              (Rdct tu (bar (simplicial_group_algebra g
                          (chains (group_simplicial_set g)))) fb gb hb)
              (Pert (bar_twisting_perturbation
                       (simplicial_group_algebra g
                          (chains (group_simplicial_set g))) tu)
                 bar_length_bound)
              hat) =
         bar (simplicial_group_algebra g (chains
           (group_simplicial_set g)))
         /\
         (!n x. complex_member hat n x
                ==> chain_of
                      (apply_map_generator
                         (reduction_f
                            (special_perturbation_lemma_2
                               (Rdct tu (bar (simplicial_group_algebra g
                                  (chains (group_simplicial_set g))))
                                  fb gb hb)
                               (Pert (bar_twisting_perturbation
                                        (simplicial_group_algebra g
                                           (chains (group_simplicial_set
                                              g))) tu)
                                  bar_length_bound)
                               hat)) n x) =
                    chain_of (apply_map_generator fb n x))`,
  HOLE_TAC);;

(* the bicone of two reductions has no differential in degree 1 when
   the top of the first has none there and its map f is 0 there, the
   common bottom has no differential in degree 2, and the top of the
   second has no members of degree 1 *)
let BICONE_DEGREE_ONE_CYCLES = prove
 (`!b c d f1 g1 h1 c' f2 g2 h2.
     (!y. complex_member b (&1) y
          ==> chain_of (differential b (&1) y) = frag_0 /\
              chain_of (apply_map_generator f1 (&1) y) = frag_0) /\
     (!y. complex_member c (&2) y
          ==> chain_of (differential c (&2) y) = frag_0) /\
     (!y. ~complex_member d (&1) y)
     ==> degree_one_cycles
           (bicone (Rdct b c f1 g1 h1) (Rdct d c' f2 g2 h2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[degree_one_cycles; BICONE_MEMBER] THEN GEN_TAC THEN
  ONCE_REWRITE_TAC[BICONE_MEMBER_CLAUSES] THEN
  CONV_TAC(ONCE_DEPTH_CONV INT_REDUCE_CONV) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[BICONE_DIFFERENTIAL; BICONE_COMBINATION_CHAIN;
    COMBINATION_ZERO; CHAIN_OF_SCALE_COMBINATION] THEN
  CONV_TAC(ONCE_DEPTH_CONV INT_REDUCE_CONV) THEN
  ASM_SIMP_TAC[FRAG_EXTEND_0; FRAG_MODULE `frag_neg frag_0:generator
    frag = frag_0`] THEN
  FIRST [CONV_TAC FRAG_MODULE; ASM_MESON_TAC[]]);;

(* the top of the composite of two equivalences is the bicone of the
   right reduction of the first and the left reduction of the second *)
let COMPOSE_EQUIVALENCES_TOP = prove
 (`!l1 b' c f2 g2 h2 d c' f3 g3 h3 r2.
     equivalence_top
       (compose_equivalences (Hmeq l1 (Rdct b' c f2 g2 h2))
          (Hmeq (Rdct d c' f3 g3 h3) r2)) =
     bicone (Rdct b' c f2 g2 h2) (Rdct d c' f3 g3 h3)`,
  REPEAT GEN_TAC THEN
  MAP_EVERY (fun (r,vs) ->
    MP_TAC(ISPEC r (cases "reduction")) THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC vs THEN DISCH_THEN SUBST1_TAC)
   [`l1:reduction`, [`b:chain_complex`; `ca:chain_complex`;
      `f1:linear_map`; `g1:linear_map`; `h1:linear_map`];
    `r2:reduction`, [`d':chain_complex`; `ce:chain_complex`;
      `f4:linear_map`; `g4:linear_map`; `h4:linear_map`]] THEN
  REWRITE_TAC[compose_equivalences] THEN
  CONV_TAC(TOP_DEPTH_CONV (MATCH_ON_CONSTRUCTOR_CONV [`Hmeq`])) THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[equivalence_top; reduction_top]);;

(* the twisting perturbation of the bar construction is 0 on a generator
   with the empty word (Lemma "The twisting by the bar construction" (a),
   from the definition) *)
let BAR_TWISTING_EMPTY_WORD = prove
 (`!alg c n p z q.
     apply_map_generator (bar_twisting_perturbation alg c) n
       (Tnpr (Deg p z) (Deg q (Abar []))) = zero_combination (n - &1)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[bar_twisting_perturbation; LET_DEF; LET_END_DEF;
    map_on_generators; apply_map_generator] THEN
  CONV_TAC(TOP_DEPTH_CONV (MATCH_ON_CONSTANTS_CONV
    ["On_generators"])) THEN
  REWRITE_TAC[] THEN
  STRUCT_CASES_TAC(SPEC `z:generator` (CONJUNCT1 generator_CASES)) THEN
  TRY(STRUCT_CASES_TAC(SPEC `a0:graded_generator`
    (CONJUNCT1(CONJUNCT2 generator_CASES))) THEN
      STRUCT_CASES_TAC(SPEC `a1:graded_generator`
    (CONJUNCT1(CONJUNCT2 generator_CASES)))) THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN REWRITE_TAC[]);;

(* a linear map on a generator, as a chain *)
let MAP_FRAG_GENERATOR = prove
 (`!m n g. map_frag m n (frag_of g) = chain_of
   (apply_map_generator m n g)`,
  REWRITE_TAC[map_frag; FRAG_EXTEND_OF]);;

(* the bar construction of a valid algebra whose complex has no
   differential in degree 1 has no differential in degree 2 either: a
   word of degree 2 is [x] with x of degree 1, and d_B [x] = - [d x] = 0
   (equation (dbar), Lemma "Bar words" (b)) *)
let BAR_DEGREE_TWO_CYCLES = prove
 (`!alg y.
     valid_algebra alg /\ degree_one_cycles (algebra_complex alg) /\
     complex_member (bar alg) (&2) y
     ==> chain_of (differential (bar alg) (&2) y) = frag_0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o CONJUNCT1 o MATCH_MP
    VALID_ALGEBRA_FACTS) THEN
  ABBREV_TAC `a = algebra_complex alg` THEN
  SUBGOAL_THEN `bar alg = perturbed_complex (vertical_bar a)
    (horizontal_bar_differential (vertical_bar a) alg)` SUBST_ALL_TAC
  THENL [EXPAND_TAC "a" THEN REWRITE_TAC[bar; bar_of_vertical];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`vertical_bar a`;
    `horizontal_bar_differential (vertical_bar a) alg`]
    PERTURBED_COMPLEX_PARTS) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  ASM_SIMP_TAC[VALID_BAR; HORIZONTAL_BAR_MAP;
    HORIZONTAL_BAR_CLAUSES] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (fun th ->
    RULE_ASSUM_TAC(REWRITE_RULE[th]))
    (MP_TAC o SPECL [`&2`; `y:generator`])) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  (* the word [x] *)
  FIRST_X_ASSUM(MP_TAC o check (can (term_match []
    `complex_member (vertical_bar a) n y`) o concl)) THEN
  REWRITE_TAC[VERTICAL_BAR_MEMBER] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:graded_generator list`
    STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BAR_WORD_DEGREE_LOWER) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `y:generator`)) THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN `h:graded_generator`
    (X_CHOOSE_THEN `t:graded_generator list` SUBST_ALL_TAC))
    (ISPEC `l:graded_generator list` list_CASES) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[BAR_WORD_DEGREE_CLAUSES]) THEN
  CONV_TAC(ONCE_DEPTH_CONV INT_REDUCE_CONV) THEN
  RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV INT_REDUCE_CONV)) THEN
  TRY(FIRST_ASSUM(CONTR_TAC o check ((=) `F` o concl))) THEN
  MP_TAC(ISPEC `h:graded_generator`
    (CONJUNCT1(CONJUNCT2 generator_CASES))) THEN
  DISCH_THEN(X_CHOOSE_THEN `d:int` (X_CHOOSE_THEN `x:generator`
    SUBST_ALL_TAC)) THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN `h':graded_generator`
    (X_CHOOSE_THEN `t':graded_generator list` SUBST_ALL_TAC))
    (ISPEC `t:graded_generator list` list_CASES) THEN
  REWRITE_TAC[LENGTH; GSYM INT_OF_NUM_SUC; BAR_WORD_DEGREE_CLAUSES] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ALL_BAR_LETTERS;
    BAR_WORD_DEGREE_CLAUSES]) THEN
  DISCH_TAC THENL
   [ALL_TAC;
    MP_TAC(SPEC `LENGTH (t':graded_generator list)` INT_POS) THEN
    ASM_INT_ARITH_TAC] THEN
  SUBGOAL_THEN `d = &1` SUBST_ALL_TAC THENL
   [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  (* equation (dbar) for [x] = [x | []] *)
  REWRITE_TAC[GSYM(CONJUNCT1 SND_COMPLEX_OF_GENERATOR)] THEN
  REWRITE_TAC[GSYM MAP_FRAG_GENERATOR] THEN
  REWRITE_TAC[GSYM(CONJUNCT1 BAR_PREFIX_FRAG_CLAUSES)] THEN
  SUBGOAL_THEN
   `frag_of (x:generator) IN group_carrier (FST (complex_of
     (algebra_complex alg)) (&1))
    /\ frag_of (Abar []) IN
       group_carrier (FST (complex_of (vertical_bar
         (algebra_complex alg)))
         (&0))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM; FRAG_SUPPORT_OF;
      SING_SUBSET] THEN
    ASM_SIMP_TAC[BAR_WORDS_MEMBERS];
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[INT_ARITH `&2:int = &1 + &1 + &0`] THEN
  MP_TAC(SPECL [`algebra_complex alg`; `&1`; `&0`;
    `frag_of (x:generator)`;
    `frag_of (Abar [])`] (el 0 (CONJUNCTS BAR_WORDS_MAPS))) THEN
  MP_TAC(SPECL [`alg:algebra`; `&1`; `&0`; `frag_of (x:generator)`;
    `frag_of (Abar [])`] (el 2 (CONJUNCTS BAR_WORDS_MAPS))) THEN
  ASM_REWRITE_TAC[INT_LE_REFL] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  REWRITE_TAC[BAR_WORDS_MAPS; BAR_MULTIPLY_CLAUSES;
    BAR_PREFIX_FRAG_CLAUSES; SND_COMPLEX_OF_GENERATOR] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:generator` o
    REWRITE_RULE[degree_one_cycles] o check (can (term_match []
    `degree_one_cycles a`) o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[BAR_PREFIX_FRAG_CLAUSES] THEN CONV_TAC FRAG_MODULE);;

(* for a valid complex N without members of negative degree and without
   differential in degree 1, the generators of degree 1 of the tensor
   product of N and the bar construction, twisted by
   bar_twisting_perturbation, are the z (x) [] with z of degree 1, and
   their differential is D z (x) [] = 0 (no word has degree 1, and the
   twisting is 0 on the empty word) *)
let BAR_TWISTED_DEGREE_ONE = prove
 (`!N alg y.
     valid_complex N /\ (!n x. complex_member N n x ==> &0 <= n) /\
     degree_one_cycles N /\ valid_algebra alg /\
     degree_one_cycles (algebra_complex alg) /\
     complex_member
       (perturbed_complex (tensor_product N (bar alg))
          (bar_twisting_perturbation alg (tensor_product N (bar alg))))
       (&1) y
     ==> (?z. y = Tnpr (Deg (&1) z) (Deg (&0) (Abar [])) /\
              complex_member N (&1) z) /\
         chain_of
           (differential
              (perturbed_complex (tensor_product N (bar alg))
                 (bar_twisting_perturbation alg
                    (tensor_product N (bar alg))))
              (&1) y) = frag_0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[PERTURBED_COMPLEX_PARTS] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o CONJUNCT1 o MATCH_MP
    VALID_ALGEBRA_FACTS) THEN
  SUBGOAL_THEN `valid_complex (bar alg)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[VALID_BAR]; ALL_TAC] THEN
  SUBGOAL_THEN `complex_member (bar alg) =
    complex_member (vertical_bar (algebra_complex alg))`
      ASSUME_TAC THENL
   [REWRITE_TAC[bar; bar_of_vertical; PERTURBED_COMPLEX_PARTS];
     ALL_TAC] THEN
  (* the shape of y *)
  FIRST_ASSUM(MP_TAC o MATCH_MP (CONJUNCT1(CONJUNCT2
    TENSOR_PRODUCT_CLAUSES))) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`p:int`; `q:int`; `z:generator`;
    `v:generator`] THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[TENSOR_PRODUCT_CLAUSES] o
    check (can (term_match [] `complex_member (tensor_product
      N B) n t`) o
    concl)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC `algebra_complex alg` BAR_WORDS_MEMBERS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `p = &1 /\ q = &0` STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`q:int`; `v:generator`]) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`p:int`; `z:generator`]) THEN
    ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check
    (is_var o lhs o concl))) THEN
  SUBGOAL_THEN `v = Abar []` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~map_is_zero (bar_twisting_perturbation alg
    (tensor_product N (bar alg)))` ASSUME_TAC THENL
   [REWRITE_TAC[bar_twisting_perturbation; LET_DEF; LET_END_DEF;
      map_on_generators; map_is_zero; distinctness "action"];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[perturbed_complex; complex_with_differential] THEN
  REWRITE_TAC[chain_complex; differential; BAR_TWISTING_EMPTY_WORD] THEN
  SUBGOAL_THEN `valid_complex (tensor_product N (bar alg))` ASSUME_TAC
  THENL [ASM_SIMP_TAC[VALID_TENSOR_PRODUCT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`complex_member (tensor_product N (bar
    alg))`; `&1 - &1`;
    `differential (tensor_product N (bar alg)) (&1)
       (Tnpr (Deg (&1) z) (Deg (&0) (Abar [])))`;
    `zero_combination (&1 - &1)`] COMBINATION_ADD) THEN
  ASM_SIMP_TAC[VALID_COMPLEX_FACTS; COMBINATION_ZERO;
    CONJUNCT1 TENSOR_PRODUCT_CLAUSES; INT_ADD_RID] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  (* D z (x) [] + (-1) z (x) d_B [] *)
  REWRITE_TAC[FRAG_MODULE `frag_add (x:generator frag) frag_0 = x`] THEN
  REWRITE_TAC[GSYM(CONJUNCT1 SND_COMPLEX_OF_GENERATOR);
    GSYM(CONJUNCT1 TENSOR_FRAG_CLAUSES)] THEN
  SUBGOAL_THEN
   `frag_of z IN group_carrier (FST (complex_of N) (&1)) /\
    frag_of (Abar []) IN group_carrier (FST (complex_of (bar
      alg)) (&0))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM; FRAG_SUPPORT_OF;
      SING_SUBSET] THEN NO_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`N:chain_complex`; `bar alg`; `&1`; `&1`; `&0`;
    `frag_of (z:generator)`; `frag_of (Abar [])`]
      TENSOR_DIFFERENTIAL_AT) THEN
  ASM_REWRITE_TAC[INT_ADD_RID] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `SND (complex_of N) (&1) (frag_of z) = frag_0 /\
    SND (complex_of (bar alg)) (&0) (frag_of (Abar [])) = frag_0`
  (fun th -> REWRITE_TAC[th; TENSOR_FRAG_CLAUSES] THEN
             CONV_TAC FRAG_MODULE) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SND_COMPLEX_OF_GENERATOR] THEN
    ASM_MESON_TAC[degree_one_cycles];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`bar alg`; `&0`; `frag_of (Abar [])`]
    DIFFERENTIAL_IN_CARRIER) THEN
  ASM_REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM] THEN
  REWRITE_TAC[GSYM FRAG_SUPPORT_EQ_EMPTY; SUBSET; IN_ELIM_THM;
    NOT_IN_EMPTY; EXTENSION] THEN
  ASM_MESON_TAC[INT_ARITH `~(&0 <= &0 - &1:int)`]);;

(* assume a theorem whose first conjunct is P x for a reduction x, and
   abbreviate x by the given name *)
let ABBREV_REDUCTION_TAC name th =
  let x = rand(hd(conjuncts(concl th))) in
  ASSUME_TAC th THEN ABBREV_TAC (mk_eq(mk_var(name,type_of x),x));;

(* ------------------------------------------------------------------------- *)
(* Theorem "IS_SPACE_CLASSIFYING_SPACE".                                     *)
(* ------------------------------------------------------------------------- *)

(* the classifying space of a valid simplicial group with a reduced
   simplicial set F, from a space with the simplicial set F whose top
   complex has no differential in degree 1, is a space with the
   simplicial set W, which is reduced, and whose top complex has no
   differential in degree 1 *)
let IS_SPACE_CLASSIFYING_SPACE = prove
 (`!g sg.
     valid_simplicial_group g /\ is_space sg /\
     space_simplicial_set sg = group_simplicial_set g /\
     reduced_simplicial_set (group_simplicial_set g) /\
     degree_one_cycles (space_top sg)
     ==> is_space (classifying_space g sg) /\
         space_simplicial_set (classifying_space g sg) =
         classifying_simplicial_set g /\
         reduced_simplicial_set (classifying_simplicial_set g) /\
         degree_one_cycles (space_top (classifying_space g sg))`,
  GEN_TAC THEN MATCH_MP_TAC space_INDUCT THEN
  MAP_EVERY X_GEN_TAC [`X:simplicial_set`; `eg:effective_homology`] THEN
  REWRITE_TAC[is_space; space_simplicial_set; space_top;
    space_efhm] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
  SUBGOAL_THEN `valid_complex (equivalence_top (efhm_equivalence eg))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `valid_efhm eg` THEN
    MP_TAC(ISPEC `eg:effective_homology` (cases
      "effective_homology")) THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`e:equivalence`;
      `b:effective_chain_complex`] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPEC `e:equivalence` (cases "equivalence")) THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`l:reduction`; `rr:reduction`] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[valid_efhm; valid_equivalence; efhm_equivalence;
      equivalence_top] THEN
    MESON_TAC[VALID_REDUCTION_COMPLEXES];
    ALL_TAC] THEN
  (* Theorem "W-bar G is a simplicial set" *)
  MP_TAC(SPEC `g:simplicial_group` VALID_CLASSIFYING_SET) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `W = classifying_simplicial_set g` THEN
  ABBREV_TAC `FF = group_simplicial_set g` THEN
  (* Theorem "The universal twisting" *)
  MP_TAC(SPEC `g:simplicial_group` UNIVERSAL_TWISTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `twisting_base (universal_twisting g W) = W /\
    twisting_group (universal_twisting g W) = g`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[universal_twisting; twisting_base; twisting_group];
    ALL_TAC] THEN
  (* Theorem "Brown" *)
  MP_TAC(SPEC `universal_twisting g W`
    VALID_TWISTED_EILENBERG_ZILBER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:reduction` (X_CHOOSE_THEN
    `dl:linear_map` STRIP_ASSUME_TAC)) THEN
  REWRITE_TAC[classifying_space] THEN
  CONV_TAC(TOP_DEPTH_CONV (MATCH_ON_CONSTANTS_CONV ["Space"])) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  ASM_REWRITE_TAC[] THEN
  CONV_TAC(TOP_DEPTH_CONV (MATCH_ON_CONSTANTS_CONV [","])) THEN
  REWRITE_TAC[PAIR_EQ; injectivity "perturbation"] THEN
  CONV_TAC(TOP_DEPTH_CONV UNWIND_CONV) THEN
  REWRITE_TAC[EXISTS_UNIQUE_REFL; SELECT_REFL] THEN
  (* Theorem "The algebra of a simplicial group" *)
  MP_TAC(SPEC `g:simplicial_group` VALID_SIMPLICIAL_GROUP_ALGEBRA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ABBREV_TAC `alg = simplicial_group_algebra g (chains FF)` THEN
  SUBGOAL_THEN `algebra_complex alg = chains FF` ASSUME_TAC THENL
   [EXPAND_TAC "alg" THEN
    REWRITE_TAC[simplicial_group_algebra; LET_DEF; LET_END_DEF;
      algebra_complex];
    ALL_TAC] THEN
  (* Lemma "Low degrees" *)
  MP_TAC(SPECL [`g:simplicial_group`; `r:reduction`; `dl:linear_map`;
    `left_degree_bound`] LOW_DEGREES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* Theorem "The effective homology of the bar construction" *)
  MP_TAC(SPECL [`alg:algebra`; `eg:effective_homology`]
    VALID_BAR_EFHM) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `bar_efhm alg (bar alg) eg` (cases
    "effective_homology")) THEN
  DISCH_THEN(X_CHOOSE_THEN `be:equivalence` (X_CHOOSE_THEN
    `bb:effective_chain_complex` SUBST1_TAC)) THEN
  REWRITE_TAC[valid_efhm; efhm_complex; efhm_effective;
    efhm_equivalence] THEN
  STRIP_TAC THEN
  CONV_TAC(TOP_DEPTH_CONV (MATCH_ON_CONSTANTS_CONV ["Efhm"])) THEN
  REWRITE_TAC[EXISTS_UNIQUE_REFL; SELECT_REFL;
    injectivity "effective_homology"] THEN
  CONV_TAC(TOP_DEPTH_CONV UNWIND_CONV) THEN
  REWRITE_TAC[EXISTS_UNIQUE_REFL; SELECT_REFL] THEN
  (* Lemma "The left reduction" *)
  MP_TAC(SPECL [`g:simplicial_group`; `r:reduction`; `dl:linear_map`;
    `left_degree_bound`] CLASSIFYING_LEFT_REDUCTION) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_UNWIND_THM2] THEN
  DISCH_THEN(ABBREV_REDUCTION_TAC "ra") THEN REPEAT DISCH_TAC THEN
  (* Lemma "The right reduction" *)
  MP_TAC(SPECL [`g:simplicial_group`; `r:reduction`; `dl:linear_map`;
    `left_degree_bound`] CLASSIFYING_RIGHT_REDUCTION) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_UNWIND_THM2] THEN
  DISCH_THEN(ABBREV_REDUCTION_TAC "rb") THEN REPEAT DISCH_TAC THEN
  (* the composite equivalence (Theorem "Bicones") *)
  MP_TAC(SPECL [`Hmeq ra rb`; `be:equivalence`]
    VALID_COMPOSE_EQUIVALENCES) THEN
  ASM_REWRITE_TAC[valid_equivalence; equivalence_left;
    equivalence_right] THEN
  STRIP_TAC THEN
  ASM_REWRITE_TAC[is_space; space_simplicial_set; space_efhm;
    efhm_equivalence; valid_efhm; efhm_complex; efhm_effective;
    equivalence_left] THEN
  (* its top: the bicone of red_b and the left reduction of be *)
  MP_TAC(ISPEC `rb:reduction` (cases "reduction")) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`b':chain_complex`; `c:chain_complex`;
    `f2:linear_map`; `g2:linear_map`; `h2:linear_map`] THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  MP_TAC(ISPEC `be:equivalence` (cases "equivalence")) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`l2:reduction`; `r2:reduction`] THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  MP_TAC(ISPEC `l2:reduction` (cases "reduction")) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`d:chain_complex`; `c':chain_complex`;
    `f3:linear_map`; `g3:linear_map`; `h3:linear_map`] THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[reduction_top; reduction_bottom;
    reduction_f; equivalence_top; equivalence_left]) THEN
  REWRITE_TAC[COMPOSE_EQUIVALENCES_TOP] THEN
  MATCH_MP_TAC BICONE_DEGREE_ONE_CYCLES THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) &&
    mem (lhs(concl th)) [`b':chain_complex`; `c:chain_complex`]))) THEN
  REPEAT CONJ_TAC THENL
   [(* Bcnb y: y = z (x) [] in hat, with D z = 0 and f_b y = 0 *)
    X_GEN_TAC `y:generator` THEN DISCH_TAC THEN
    MP_TAC(SPECL
     [`perturbed_complex (tensor_product (chains W) (chains FF)) dl`;
      `alg:algebra`; `y:generator`] BAR_TWISTED_DEGREE_ONE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
      ASM_MESON_TAC[VALID_REDUCTION_COMPLEXES];
      ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `z:generator`
      STRIP_ASSUME_TAC) ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `y:generator`)) THEN
    ASM_SIMP_TAC[] THEN
    REWRITE_TAC[map_on_generators; apply_map_generator] THEN
    CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
    REWRITE_TAC[injectivity "generator";
      injectivity "graded_generator"] THEN
    CONV_TAC(TOP_DEPTH_CONV UNWIND_CONV) THEN
    REWRITE_TAC[EXISTS_UNIQUE_REFL; SELECT_REFL] THEN
    CONV_TAC(ONCE_DEPTH_CONV INT_REDUCE_CONV) THEN
    REWRITE_TAC[COMBINATION_ZERO];
    (* Bcnc y: a word of degree 2 *)
    X_GEN_TAC `y:generator` THEN DISCH_TAC THEN
    MATCH_MP_TAC BAR_DEGREE_TWO_CYCLES THEN ASM_REWRITE_TAC[];
    (* Bcnd y: no word has degree 1 *)
    MP_TAC(SPEC `equivalence_top (efhm_equivalence eg)`
      BAR_WORDS_MEMBERS) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;
