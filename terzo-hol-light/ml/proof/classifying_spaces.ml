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

(* a linear map on a generator, as a chain *)
let MAP_FRAG_GENERATOR = prove
 (`!m n g. map_frag m n (frag_of g) = chain_of
   (apply_map_generator m n g)`,
  REWRITE_TAC[map_frag; FRAG_EXTEND_OF]);;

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

(* a chain of a degree in which a complex has no members is 0 *)
let CARRIER_NEGATIVE_DEGREE = prove
 (`!c k x.
     (!n g. complex_member c n g ==> &0 <= n) /\ k < &0 /\
     x IN group_carrier (FST (complex_of c) k)
     ==> x = frag_0`,
  REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM; SUBSET] THEN
  REWRITE_TAC[GSYM FRAG_SUPPORT_EQ_EMPTY; EXTENSION; NOT_IN_EMPTY;
    IN_ELIM_THM] THEN
  MESON_TAC[INT_NOT_LT]);;

(* the projection of the chains of a complex on degree 0: a chain of
   degree n stays when n = 0 and goes to 0 otherwise (epsilon in the
   proof of Theorem "The contraction" (d)) *)
let degree_zero_projection = new_definition
  `degree_zero_projection (n:int) (x:generator frag) =
     if n = &0 then x else frag_0`;;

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
  (* epsilon, the projection of the chains of T on degree 0:
     d chi + chi d = 1 - epsilon, by (b), and epsilon chi = 0 *)
  SUBGOAL_THEN
   `!n x. x IN group_carrier (FST (complex_of c) n)
          ==> frag_add (SND (complex_of c) (n + &1) (map_frag chi n x))
                (map_frag chi (n - &1) (SND (complex_of c) n x)) =
              frag_sub x (degree_zero_projection n x) /\
              degree_zero_projection (n + &1) (map_frag chi n x) =
              frag_0`
  (LABEL_TAC "eps") THENL
   [SUBGOAL_THEN `!n t. complex_member c n t ==> &0 <= n` ASSUME_TAC
    THENL
     [SUBST1_TAC(SYM(ASSUME `chains (twisted_product (universal_twisting
        g (classifying_simplicial_set g))) = c`)) THEN
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC CHAINS_MEMBER_NONNEG THEN
      EXISTS_TAC `twisted_product (universal_twisting g
        (classifying_simplicial_set g))` THEN
      EXISTS_TAC `t:generator` THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
        UNIVERSAL_TWISTED_PRODUCT o
        check (fun th -> concl th = `valid_simplicial_group g`));
      ALL_TAC] THEN
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "uc" (MP_TAC o SPECL [`n:int`; `x:generator frag`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "xid") (CONJUNCTS_THEN2
      (LABEL_TAC "x0") (K ALL_TAC))) THEN
    REWRITE_TAC[degree_zero_projection] THEN
    ASM_CASES_TAC `n < &0` THENL
     [(* in negative degrees the chains of T are 0 *)
      SUBGOAL_THEN `x:generator frag = frag_0` SUBST1_TAC THENL
       [MATCH_MP_TAC CARRIER_NEGATIVE_DEGREE THEN
        EXISTS_TAC `c:chain_complex` THEN EXISTS_TAC `n:int` THEN
        ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[MAP_FRAG_ADDITIVE; COMPLEX_DIFFERENTIAL_ADDITIVE] THEN
      REPEAT COND_CASES_TAC THEN CONV_TAC FRAG_MODULE;
      ALL_TAC] THEN
    SUBGOAL_THEN `~(n + &1 = &0)` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_CASES_TAC `n = &0` THENL
     [(* in degree 0, chi is 0 and the differential lands in degree
         -1 *)
      FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
        concl th = `n:int = &0`)) THEN
      REWRITE_TAC[] THEN
      USE_THEN "x0" (fun th -> REWRITE_TAC[MATCH_MP th
        (REFL `&0`)]) THEN
      SUBGOAL_THEN `SND (complex_of c) (&0) x = frag_0` SUBST1_TAC THENL
       [MATCH_MP_TAC CARRIER_NEGATIVE_DEGREE THEN
        EXISTS_TAC `c:chain_complex` THEN EXISTS_TAC `&0 - &1` THEN
        ASM_SIMP_TAC[DIFFERENTIAL_IN_CARRIER] THEN
        CONJ_TAC THENL [ASM_MESON_TAC[]; ASM_ARITH_TAC];
        ALL_TAC] THEN
      REWRITE_TAC[MAP_FRAG_ADDITIVE; COMPLEX_DIFFERENTIAL_ADDITIVE] THEN
      CONV_TAC FRAG_MODULE;
      (* in the degrees n >= 1, (b) *)
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `&1 <= n` ASSUME_TAC THENL
        [ASM_ARITH_TAC; ALL_TAC] THEN
      USE_THEN "xid" (fun th -> REWRITE_TAC[MATCH_MP th
        (ASSUME `&1 <= n`)]) THEN
      CONV_TAC FRAG_MODULE];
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
   [(* D chi' + chi' D = f' (d chi + chi d) g' = 1 - f' epsilon g',
       which is the identity in the degrees n >= 1 *)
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
    USE_THEN "eps" (fun th -> REWRITE_TAC[CONJUNCT1(MATCH_MP th
      (ASSUME `z IN group_carrier (FST (complex_of c) n)`))]) THEN
    ASM_SIMP_TAC[degree_zero_projection; MAP_FRAG_ADDITIVE;
      INT_ARITH `&1 <= n ==> ~(n = &0)`;
      FRAG_MODULE `frag_sub (x:generator frag) frag_0 = x`] THEN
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
  (* chi' chi' = f' chi (1 - d h' - h' d) chi g' = - f' chi h' d chi g'
     = - f' chi h' (1 - epsilon - chi d) g' *)
  USE_THEN "X" (MP_TAC o SPECL [`n + &1`;
    `map_frag f1 (n + &1) (map_frag chi n z)`]) THEN
  ANTS_TAC THENL
   [USE_THEN "fc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `map_frag h1 (n + &1) (map_frag chi n z) = frag_0 /\
    map_frag chi (n + &1) (map_frag chi n z) = frag_0`
  STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `w = map_frag chi n z` THEN
  (* g' f' = 1 - d h' - h' d *)
  SUBGOAL_THEN
   `map_frag g1 (n + &1) (map_frag f1 (n + &1) w) =
    frag_sub w
      (frag_add (SND (complex_of c) ((n + &1) + &1)
                   (map_frag h1 (n + &1) w))
         (map_frag h1 ((n + &1) - &1) (SND (complex_of c) (n + &1) w)))`
  SUBST1_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPECL [`n + &1`; `w:generator frag`] o
      check (fun th -> can (find_term ((=) `frag_sub:generator frag->
        generator frag->generator frag`)) (concl th) &&
        can (find_term ((=) `h1:linear_map`)) (concl th) &&
        is_forall (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  REWRITE_TAC[ASSUME `map_frag h1 (n + &1) w = frag_0`;
    ASSUME `map_frag chi (n + &1) w = frag_0`; MAP_FRAG_ADDITIVE;
    COMPLEX_DIFFERENTIAL_ADDITIVE; INT_ARITH `(n + &1) - &1 = n`] THEN
  (* d chi g' = (1 - epsilon - chi d) g' *)
  USE_THEN "eps" (MP_TAC o CONJUNCT1 o C MATCH_MP
    (ASSUME `z IN group_carrier (FST (complex_of c) n)`)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP (FRAG_MODULE
    `frag_add a b = (y:generator frag) ==> a = frag_sub y b`)) THEN
  REWRITE_TAC[MAP_FRAG_ADDITIVE] THEN
  (* h' g' = 0 *)
  SUBGOAL_THEN `map_frag h1 n z = frag_0` ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN
    FIRST_X_ASSUM(fun th -> REWRITE_TAC[MATCH_MP (check (fun th ->
      can (term_match [] `map_frag h1 n (map_frag g1 n x) = frag_0`)
        (snd(dest_imp(snd(strip_forall(concl th)))))) th)
      (ASSUME `x IN group_carrier (FST (complex_of d) n)`)]);
    ALL_TAC] THEN
  (* h' chi = 0 again *)
  SUBGOAL_THEN
   `map_frag h1 n (map_frag chi (n - &1) (SND (complex_of c) n z)) =
    frag_0`
  ASSUME_TAC THENL
   [USE_THEN "uc" (MP_TAC o SPECL [`n - &1`;
      `SND (complex_of c) n z`]) THEN
    ANTS_TAC THENL
     [USE_THEN "dc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN
    REWRITE_TAC[INT_SUB_ADD];
    ALL_TAC] THEN
  (* h' epsilon g' is h' on g' of a chain of degree 0, again 0 by
     h' g' = 0 *)
  SUBGOAL_THEN `map_frag h1 n (degree_zero_projection n z) = frag_0`
  ASSUME_TAC THENL
   [REWRITE_TAC[degree_zero_projection] THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[MAP_FRAG_ADDITIVE];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[MAP_FRAG_ADDITIVE] THEN
  REWRITE_TAC[FRAG_MODULE
    `frag_sub frag_0 (frag_add frag_0 (frag_sub (frag_sub frag_0 frag_0)
       frag_0)) = frag_0:generator frag`;
    MAP_FRAG_ADDITIVE]);;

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

(* the source, target and degree of the twisting by the bar
   construction, and its meaning on C_n *)
let BAR_TWISTING_PARTS = prove
 (`!alg c n.
     map_source (bar_twisting_perturbation alg c) = c /\
     map_target (bar_twisting_perturbation alg c) = c /\
     map_degree (bar_twisting_perturbation alg c) = -- &1 /\
     map_frag (bar_twisting_perturbation alg c) n =
     frag_extend (\t. chain_of
       (apply_map_generator (bar_twisting_perturbation alg c) n t))`,
  REWRITE_TAC[bar_twisting_perturbation; LET_DEF; LET_END_DEF;
    MAP_ON_GENERATORS_PARTS; map_frag]);;

(* delta on a generator z (x) []: 0 *)
let BAR_TWISTING_EMPTY_GENERATOR = prove
 (`!alg c n k t q.
     map_frag (bar_twisting_perturbation alg c) n
       (frag_of (Tnpr (Deg k t) (Deg q (Abar [])))) = frag_0`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[BAR_TWISTING_PARTS; FRAG_EXTEND_OF] THEN
  REWRITE_TAC[bar_twisting_perturbation; LET_DEF; LET_END_DEF;
    map_on_generators; APPLY_MAP_ACTION] THEN
  STRUCT_CASES_TAC(SPEC `t:generator` (CONJUNCT1 generator_CASES)) THEN
  TRY(MAP_EVERY (fun v -> STRUCT_CASES_TAC(SPEC v
    (CONJUNCT1(CONJUNCT2 generator_CASES))))
    [`a0:graded_generator`; `a1:graded_generator`]) THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  REWRITE_TAC[zero_combination; chain_of; terms_chain]);;

(* the chain of the terms (a c, G y) for the terms (c, y) of l *)
let TERMS_CHAIN_SCALE_GENERATORS = prove
 (`!a (G:generator->generator) l.
     terms_chain (MAP (\(c,y). (multiply_int a c,G y)) l) =
     frag_cmul a (frag_extend (\y. frag_of (G y)) (terms_chain l))`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[MAP; terms_chain; FRAG_EXTEND_0; FRAG_EXTEND_ADD;
    FRAG_EXTEND_CMUL; FRAG_EXTEND_OF] THEN
  STRUCT_CASES_TAC(ISPEC `h:int#generator` PAIR_SURJECTIVE) THEN
  REWRITE_TAC[multiply_int] THEN CONV_TAC FRAG_MODULE);;

(* delta on a generator z (x) [a | ws]: (-1)^k R (z (x) a) (x) ws *)
let BAR_TWISTING_WORD_GENERATOR = prove
 (`!g c n k t q d a ws.
     map_frag (bar_twisting_perturbation
                 (simplicial_group_algebra g
                    (chains (group_simplicial_set g))) c) n
       (frag_of (Tnpr (Deg k t) (Deg q (Abar (CONS (Deg d a) ws))))) =
     frag_cmul (sign_power k)
       (tensor_frag (k + d) (q - d - &1)
          (module_action g (tensor_frag k d (frag_of t) (frag_of a)))
          (frag_of (Abar ws)))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[BAR_TWISTING_PARTS; FRAG_EXTEND_OF] THEN
  REWRITE_TAC[bar_twisting_perturbation; LET_DEF; LET_END_DEF;
    map_on_generators; APPLY_MAP_ACTION] THEN
  REWRITE_TAC[TENSOR_FRAG_CLAUSES; module_action; FRAG_EXTEND_OF] THEN
  STRUCT_CASES_TAC(SPEC `t:generator` (CONJUNCT1 generator_CASES)) THEN
  TRY(MAP_EVERY (fun v -> STRUCT_CASES_TAC(SPEC v
    (CONJUNCT1(CONJUNCT2 generator_CASES))))
    [`a0:graded_generator`; `a1:graded_generator`]) THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV
    ["Tnpr"; "Deg"; "CONS"; "NIL"; "Symbol"; "Gmsm"; "Con0"; "Con1";
     "Bcnb"; "Bcnc"; "Bcnd"; "Abar"; "Allp"])) THEN
  REWRITE_TAC[zero_combination; chain_of; terms_chain;
    TENSOR_FRAG_CLAUSES;
    FRAG_MODULE `frag_cmul k frag_0:generator frag = frag_0`] THEN
  REWRITE_TAC[map_frag; FRAG_EXTEND_OF] THEN
  W(fun (_,w) -> COMBINATION_CASES_TAC
    (find_term (fun t -> try fst(dest_const(fst(strip_comb t))) =
                  "apply_map_generator" with Failure _ -> false) w)
    `e:int` `terms:(int#generator)list`) THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  REWRITE_TAC[CHAIN_OF_COMBINATION_OF_TERMS; chain_of;
    TERMS_CHAIN_SCALE_GENERATORS] THEN
  AP_TERM_TAC THEN
  REWRITE_TAC[tensor_frag; FRAG_EXTEND_OF; FRAG_EXTEND_FRAG_EXTEND]);;

(* delta (z (x) []) = 0, on chains *)
let BAR_TWISTING_EMPTY = prove
 (`!alg c n k q z.
     map_frag (bar_twisting_perturbation alg c) n
       (tensor_frag k q z (frag_of (Abar []))) = frag_0`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
    [CONJUNCT1 TENSOR_FRAG_GENERATORS] THEN
  REWRITE_TAC[BAR_TWISTING_PARTS; FRAG_EXTEND_FRAG_EXTEND] THEN
  REWRITE_TAC[GSYM BAR_TWISTING_PARTS; TENSOR_FRAG_CLAUSES;
    BAR_TWISTING_EMPTY_GENERATOR] THEN
  MATCH_MP_TAC FRAG_EXTEND_EQ_0 THEN REWRITE_TAC[]);;

(* (a) of Lemma "The twisting by the bar construction" on chains:
   delta (z (x) [x | v]) = (-1)^k R (z (x) x) (x) v, for chains z, x and
   a chain v of words *)
let BAR_TWISTING_PREFIX = prove
 (`!g c n k q d z x v.
     frag_support v SUBSET {u | ?l. u = Abar l}
     ==> map_frag (bar_twisting_perturbation
                     (simplicial_group_algebra g
                        (chains (group_simplicial_set g))) c) n
           (tensor_frag k q z (bar_prefix_frag d x v)) =
         frag_cmul (sign_power k)
           (tensor_frag (k + d) (q - d - &1)
              (module_action g (tensor_frag k d z x)) v)`,
  let cmul_sub = FRAG_MODULE
    `!k a b. frag_cmul k (frag_sub a b):generator frag =
             frag_sub (frag_cmul k a) (frag_cmul k b)`
  and cmul_0 = FRAG_MODULE `!k. frag_cmul k frag_0:generator frag =
                                frag_0` in
  let ths = [TENSOR_FRAG_CLAUSES; MAP_FRAG_ADDITIVE;
    BAR_PREFIX_FRAG_CLAUSES; module_action; FRAG_EXTEND_SUB;
    FRAG_EXTEND_0; cmul_sub; cmul_0] in
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FRAG_LINEAR_IN_TAC `z:generator frag` ths THEN
  FRAG_LINEAR_IN_TAC `x:generator frag` ths THEN
  POP_ASSUM MP_TAC THEN SPEC_TAC(`v:generator frag`,`v:generator frag`)
  THEN MATCH_MP_TAC FRAG_INDUCTION THEN
  REWRITE_TAC[TENSOR_FRAG_CLAUSES; MAP_FRAG_ADDITIVE;
    BAR_PREFIX_FRAG_CLAUSES; cmul_sub; cmul_0] THEN
  SIMP_TAC[IN_ELIM_THM; LEFT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[BAR_PREFIX_FRAG_CLAUSES; TENSOR_FRAG_CLAUSES;
    BAR_TWISTING_WORD_GENERATOR]);;

(* bar_length_filtration k contains 0, is closed under sums,
   differences and multiples, grows with k, and contains frag_extend f c
   when f maps the support of c into it (the properties of Lemma "The
   filtrations" (a)) *)
let BAR_LENGTH_FILTRATION_CLOSED = prove
 (`(!k. frag_0 IN bar_length_filtration k) /\
   (!k x y. x IN bar_length_filtration k /\ y IN bar_length_filtration k
            ==> frag_add x y IN bar_length_filtration k /\
                frag_sub x y IN bar_length_filtration k) /\
   (!k c x. x IN bar_length_filtration k
            ==> frag_cmul c x IN bar_length_filtration k /\
                frag_neg x IN bar_length_filtration k) /\
   (!k k' x. k <= k' /\ x IN bar_length_filtration k
             ==> x IN bar_length_filtration k') /\
   (!k (f:A->generator frag) c.
      (!g. g IN frag_support c ==> f g IN bar_length_filtration k)
      ==> frag_extend f c IN bar_length_filtration k)`,
  REWRITE_TAC[bar_length_filtration; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[FRAG_SUPPORT_0; NOT_IN_EMPTY];
    MP_TAC(ISPEC `\t. ?q z r l. t = Tnpr (Deg q z) (Deg r (Abar l)) /\
                    &(LENGTH l) <= k`
      FRAG_SUPPORT_PREDICATE_CLOSED) THEN
    REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_ACCEPT_TAC o el 1 o CONJUNCTS);
    MP_TAC(ISPEC `\t. ?q z r l. t = Tnpr (Deg q z) (Deg r (Abar l)) /\
                    &(LENGTH l) <= k`
      FRAG_SUPPORT_PREDICATE_CLOSED) THEN
    REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_ACCEPT_TAC o el 2 o CONJUNCTS);
    MESON_TAC[INT_LE_TRANS];
    MP_TAC(ISPEC `\t. ?q z r l. t = Tnpr (Deg q z) (Deg r (Abar l)) /\
                    &(LENGTH l) <= k`
      FRAG_SUPPORT_PREDICATE_CLOSED) THEN
    REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_ACCEPT_TAC o el 3 o CONJUNCTS)]);;

(* delta maps bar_length_filtration j into bar_length_filtration (j - 1):
   a word [a | ws] becomes ws, and [] gives 0 *)
let BAR_TWISTING_FILTRATION = prove
 (`!g c n j x.
     x IN bar_length_filtration j
     ==> map_frag (bar_twisting_perturbation
                     (simplicial_group_algebra g
                        (chains (group_simplicial_set g))) c) n x IN
         bar_length_filtration (j - &1)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[MAP_FRAG_ON_GENERATORS] THEN
  MATCH_MP_TAC(el 4 (CONJUNCTS BAR_LENGTH_FILTRATION_CLOSED)) THEN
  X_GEN_TAC `t:generator` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:generator` o
    REWRITE_RULE[bar_length_filtration; IN_ELIM_THM]) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`q:int`; `z:generator`; `r:int`;
    `l:graded_generator list`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC MP_TAC) THEN
  STRUCT_CASES_TAC(ISPEC `l:graded_generator list`
    (CONJUNCT2(CONJUNCT2 generator_CASES))) THEN
  REWRITE_TAC[BAR_TWISTING_EMPTY_GENERATOR;
    BAR_LENGTH_FILTRATION_CLOSED] THEN
  STRUCT_CASES_TAC(ISPEC `a0:graded_generator`
    (CONJUNCT1(CONJUNCT2 generator_CASES))) THEN
  REWRITE_TAC[BAR_TWISTING_WORD_GENERATOR; LENGTH; GSYM INT_OF_NUM_SUC]
  THEN DISCH_TAC THEN
  MATCH_MP_TAC(MESON[BAR_LENGTH_FILTRATION_CLOSED]
   `x IN bar_length_filtration k
    ==> frag_cmul c x IN bar_length_filtration k`) THEN
  REWRITE_TAC[tensor_frag; FRAG_EXTEND_OF] THEN
  MATCH_MP_TAC(el 4 (CONJUNCTS BAR_LENGTH_FILTRATION_CLOSED)) THEN
  REWRITE_TAC[bar_length_filtration; IN_ELIM_THM; FRAG_SUPPORT_OF;
    IN_SING] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[injectivity "generator";
    injectivity "graded_generator"] THEN
  MAP_EVERY EXISTS_TAC [`q + a0':int`; `g':generator`;
    `r - a0' - &1:int`; `a1:graded_generator list`] THEN
  ASM_INT_ARITH_TAC);;

(* the complex of the algebra C(G) *)
let SIMPLICIAL_GROUP_ALGEBRA_COMPLEX = prove
 (`!g c. algebra_complex (simplicial_group_algebra g c) = c`,
  REWRITE_TAC[simplicial_group_algebra; LET_DEF; LET_END_DEF;
    algebra_complex]);;

(* (a) of Lemma "The twisting by the bar construction", validity: on a
   generator (w (x) x) (x) [a | v] the terms c y of x . a give the terms
   (-1)^d1 c of the generators (w (x) y) (x) [v], members of the right
   degree *)
let BAR_TWISTING_VALID_MAP = prove
 (`!g N.
     valid_simplicial_group g /\
     complex_member N =
     complex_member (tensor_product (chains
       (classifying_simplicial_set g))
                       (chains (group_simplicial_set g)))
     ==> valid_map (bar_twisting_perturbation
                      (simplicial_group_algebra g
                         (chains (group_simplicial_set g)))
                      (tensor_product N (bar (simplicial_group_algebra g
                         (chains (group_simplicial_set g))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP
    VALID_SIMPLICIAL_GROUP_ALGEBRA) THEN
  REWRITE_TAC[bar_twisting_perturbation; LET_DEF; LET_END_DEF] THEN
  MATCH_MP_TAC VALID_MAP_ON_GENERATORS THEN
  MAP_EVERY X_GEN_TAC [`n:int`; `t:generator`] THEN
  DISCH_THEN(fun th -> MP_TAC th THEN STRIP_ASSUME_TAC(MATCH_MP
    (CONJUNCT1(CONJUNCT2 TENSOR_PRODUCT_CLAUSES)) th)) THEN
  ASM_REWRITE_TAC[TENSOR_PRODUCT_CLAUSES] THEN
  REWRITE_TAC[bar; bar_of_vertical; PERTURBED_COMPLEX_PARTS;
    SIMPLICIAL_GROUP_ALGEBRA_COMPLEX] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(fun th -> MP_TAC th THEN STRIP_ASSUME_TAC(MATCH_MP
    (CONJUNCT1(CONJUNCT2 TENSOR_PRODUCT_CLAUSES)) th)) THEN
  ASM_REWRITE_TAC[TENSOR_PRODUCT_CLAUSES] THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `l:graded_generator list`
    (SUBST_ALL_TAC o CONJUNCT1) o
    REWRITE_RULE[VERTICAL_BAR_MEMBER]) THEN
  REWRITE_TAC[INT_ARITH `n + -- &1 = n - &1`] THEN
  UNDISCH_TAC `complex_member (vertical_bar (chains
    (group_simplicial_set g))) q (Abar l)` THEN
  STRUCT_CASES_TAC(ISPEC `l:graded_generator list`
    (CONJUNCT2(CONJUNCT2 generator_CASES))) THEN
  TRY(STRUCT_CASES_TAC(ISPEC `a0:graded_generator`
    (CONJUNCT1(CONJUNCT2 generator_CASES)))) THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV
    ["Tnpr"; "Deg"; "CONS"; "NIL"])) THEN
  REWRITE_TAC[COMBINATION_ZERO] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP VERTICAL_BAR_CONS) THEN
  MP_TAC(ISPECL [`simplicial_group_algebra g
    (chains (group_simplicial_set g))`; `q':int`; `a0':int`;
    `y':generator`; `a1':generator`] ALGEBRA_PRODUCT_LETTERS) THEN
  ASM_REWRITE_TAC[SIMPLICIAL_GROUP_ALGEBRA_COMPLEX] THEN
  W(fun (_,w) -> COMBINATION_CASES_TAC
    (find_term (fun t -> try fst(dest_const(fst(strip_comb t))) =
                  "apply_map_generator" with Failure _ -> false) w)
    `e:int` `terms:(int#generator)list`) THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  REWRITE_TAC[combination_in] THEN STRIP_TAC THEN
  MATCH_MP_TAC COMBINATION_OF_TERMS_IN THEN
  REWRITE_TAC[MEM_MAP; EXISTS_PAIR_THM; PAIR_EQ] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[TENSOR_PRODUCT_CLAUSES] THEN
  REWRITE_TAC[PERTURBED_COMPLEX_PARTS;
    INT_ARITH `(a + &1 + b) - a - &1:int = b`] THEN
  ASM_SIMP_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`p + q:int = n`; `p' + q':int = p`;
      `q:int = a0' + &1 + bar_word_degree a1`] THEN
    INT_ARITH_TAC;
    UNDISCH_TAC `p' + q':int = p` THEN INT_ARITH_TAC;
    ASM_MESON_TAC[]]);;

(* [x | w] of chains of C_d of a, d >= 1, and of the words of degree m
   is a chain of the words of degree d + 1 + m *)
let BAR_PREFIX_FRAG_CARRIER = prove
 (`!a d m x w.
     &1 <= d /\ x IN group_carrier (FST (complex_of a) d) /\
     w IN group_carrier (FST (complex_of (vertical_bar a)) m)
     ==> bar_prefix_frag d x w IN
         group_carrier (FST (complex_of (vertical_bar a))
           (d + &1 + m))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  ONCE_REWRITE_TAC[CONJUNCT1 BAR_PREFIX_FRAG_GENERATORS] THEN
  MATCH_MP_TAC FRAG_SUPPORT_FRAG_EXTEND_SUBSET THEN
  EXISTS_TAC `{g | complex_member a d g}` THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `c:generator` THEN
  DISCH_TAC THEN
  ONCE_REWRITE_TAC[CONJUNCT2 BAR_PREFIX_FRAG_GENERATORS] THEN
  MATCH_MP_TAC FRAG_SUPPORT_FRAG_EXTEND_SUBSET THEN
  EXISTS_TAC `{g | complex_member (vertical_bar a) m g}` THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `v:generator` THEN
  DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `l:graded_generator list`
    (STRIP_ASSUME_TAC) o REWRITE_RULE[VERTICAL_BAR_MEMBER]) THEN
  ASM_REWRITE_TAC[BAR_PREFIX_FRAG_CLAUSES; FRAG_SUPPORT_OF;
    SING_SUBSET; IN_ELIM_THM; VERTICAL_BAR_MEMBER;
    injectivity "generator"; UNWIND_THM1; ALL_BAR_LETTERS;
    BAR_WORD_DEGREE_CLAUSES] THEN
  ASM_INT_ARITH_TAC);;

(* the differential d_B = d_v + d_h of the bar construction on words:
   the chains of bar alg are those of the vertical bar complex,
   d_B [] = 0, and d_B [x | v] = - [d x | v] + eps_x [x | d_B v] +
   eps_x m(x, v) (equation dbar, from Lemma "Bar words" (b)) *)
let BAR_DIFFERENTIAL_WORDS = prove
 (`!alg. valid_algebra alg /\ degree_one_cycles (algebra_complex alg)
         ==> FST (complex_of (bar alg)) =
             FST (complex_of (vertical_bar (algebra_complex alg))) /\
             SND (complex_of (bar alg)) (&0) (frag_of (Abar [])) =
             frag_0 /\
             (!d m x w.
                &1 <= d /\
                x IN group_carrier
                       (FST (complex_of (algebra_complex alg)) d) /\
                w IN group_carrier (FST (complex_of (bar alg)) m)
                ==> SND (complex_of (bar alg)) (d + &1 + m)
                      (bar_prefix_frag d x w) =
                    frag_add
                      (frag_neg (bar_prefix_frag (d - &1)
                         (SND (complex_of (algebra_complex
                           alg)) d x) w))
                      (frag_cmul (sign_power (d + &1))
                         (frag_add
                            (bar_prefix_frag d x
                               (SND (complex_of (bar alg)) m w))
                            (bar_multiply (algebra_product alg) d x
                               w))))`,
  GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP VALID_ALGEBRA_FACTS) THEN
  MP_TAC(SPEC `alg:algebra` HORIZONTAL_BAR_MAP) THEN
  MP_TAC(SPEC `algebra_complex alg` VERTICAL_BAR_VALID) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`vertical_bar (algebra_complex alg)`;
    `horizontal_bar_differential (vertical_bar (algebra_complex
      alg)) alg`]
    PERTURBED_COMPLEX_PARTS) THEN
  ASM_REWRITE_TAC[HORIZONTAL_BAR_CLAUSES] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `FST (complex_of (bar alg)) =
    FST (complex_of (vertical_bar (algebra_complex alg)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FST_COMPLEX_OF_MEMBER THEN
    ASM_REWRITE_TAC[bar; bar_of_vertical];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n x. x IN group_carrier
             (FST (complex_of (vertical_bar (algebra_complex alg))) n)
          ==> SND (complex_of (bar alg)) n x =
              frag_add
                (SND (complex_of (vertical_bar (algebra_complex
                  alg))) n x)
                (map_frag (horizontal_bar_differential
                             (vertical_bar (algebra_complex
                               alg)) alg) n x)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[bar; bar_of_vertical] THEN
    MATCH_MP_TAC PERTURBED_DIFFERENTIAL THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) (ASSUME
      `!n x. x IN group_carrier
             (FST (complex_of (vertical_bar (algebra_complex alg))) n)
          ==> SND (complex_of (bar alg)) n x =
              frag_add
                (SND (complex_of (vertical_bar (algebra_complex
                  alg))) n x)
                (map_frag (horizontal_bar_differential
                             (vertical_bar (algebra_complex
                               alg)) alg) n x)`) o lhand o snd) THEN
    REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM; FRAG_SUPPORT_OF;
      SING_SUBSET; VERTICAL_BAR_MEMBER] THEN
    ANTS_TAC THENL
     [EXISTS_TAC `[]:graded_generator list` THEN
      REWRITE_TAC[ALL; BAR_WORD_DEGREE_CLAUSES];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[BAR_WORDS_MAPS] THEN CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`algebra_complex alg`; `d:int`; `m:int`;
    `x:generator frag`; `w:generator frag`]
      BAR_PREFIX_FRAG_CARRIER) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`vertical_bar (algebra_complex alg)`; `m:int`;
    `w:generator frag`] DIFFERENTIAL_IN_CARRIER) THEN
  MP_TAC(ISPECL [`horizontal_bar_differential (vertical_bar
    (algebra_complex alg)) alg`; `m:int`; `w:generator frag`]
    MAP_FRAG_IN_CARRIER) THEN
  ASM_SIMP_TAC[BAR_WORDS_MAPS; HORIZONTAL_BAR_CLAUSES] THEN
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[BAR_PREFIX_FRAG_CLAUSES] THEN CONV_TAC FRAG_MODULE);;

(* for a reduced simplicial group: C(G) has no differential in degree
   1 (Lemma "Low degrees"), so Bar C(G) is a valid complex (Theorem
   "VALID_BAR") *)
let BAR_GROUP_ALGEBRA_FACTS = prove
 (`!g. valid_simplicial_group g /\
       reduced_simplicial_set (group_simplicial_set g)
       ==> degree_one_cycles (chains (group_simplicial_set g)) /\
           valid_complex (bar (simplicial_group_algebra g
                                 (chains (group_simplicial_set g))))`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `degree_one_cycles (chains (group_simplicial_set g))`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `twisted_eilenberg_zilber
       (universal_twisting g (classifying_simplicial_set g))
       (tensor_product (chains (classifying_simplicial_set g))
          (chains (group_simplicial_set g)))` PAIR_SURJECTIVE) THEN
    DISCH_THEN(X_CHOOSE_THEN `r:reduction` (X_CHOOSE_THEN
      `p:perturbation` MP_TAC)) THEN
    MP_TAC(ISPEC `p:perturbation` (cases "perturbation")) THEN
    DISCH_THEN(X_CHOOSE_THEN `dl:linear_map` (X_CHOOSE_THEN
      `bb:int->generator->int` SUBST1_TAC)) THEN
    DISCH_TAC THEN
    MP_TAC(SPECL [`g:simplicial_group`; `r:reduction`; `dl:linear_map`;
      `bb:int->generator->int`] LOW_DEGREES) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(CONJUNCT2 VALID_BAR) THEN
  ASM_SIMP_TAC[VALID_SIMPLICIAL_GROUP_ALGEBRA;
    SIMPLICIAL_GROUP_ALGEBRA_COMPLEX]);;

(* the identity of (b) of Lemma "The twisting by the bar construction":
   D delta + delta D + delta delta = 0 on the chains of N (x) Bar, for
   the differential D of the tensor product *)
let BAR_TWISTING_SQUARE = prove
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
     ==> !n x.
           x IN group_carrier
                  (FST (complex_of (tensor_product N
                     (bar (simplicial_group_algebra g
                        (chains (group_simplicial_set g)))))) n)
           ==> frag_add
                 (SND (complex_of (tensor_product N
                    (bar (simplicial_group_algebra g
                       (chains (group_simplicial_set g)))))) (n - &1)
                    (map_frag (bar_twisting_perturbation
                       (simplicial_group_algebra g
                          (chains (group_simplicial_set g)))
                       (tensor_product N (bar
                         (simplicial_group_algebra g
                          (chains (group_simplicial_set g)))))) n x))
                 (frag_add
                    (map_frag (bar_twisting_perturbation
                       (simplicial_group_algebra g
                          (chains (group_simplicial_set g)))
                       (tensor_product N (bar
                         (simplicial_group_algebra g
                          (chains (group_simplicial_set g)))))) (n - &1)
                       (SND (complex_of (tensor_product N
                          (bar (simplicial_group_algebra g
                             (chains (group_simplicial_set g)))))) n x))
                    (map_frag (bar_twisting_perturbation
                       (simplicial_group_algebra g
                          (chains (group_simplicial_set g)))
                       (tensor_product N (bar
                         (simplicial_group_algebra g
                          (chains (group_simplicial_set g)))))) (n - &1)
                       (map_frag (bar_twisting_perturbation
                          (simplicial_group_algebra g
                             (chains (group_simplicial_set g)))
                          (tensor_product N (bar
                            (simplicial_group_algebra g
                             (chains (group_simplicial_set
                               g)))))) n x))) =
               frag_0`,
  let sub_zero = prove
   (`!a b c:generator frag.
       c = frag_sub a b /\ a = frag_0 /\ b = frag_0 ==> c = frag_0`,
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC FRAG_MODULE) in
  let SUB_CASE_TAC ths =
    DISCH_THEN(fun th ->
      let a,b = CONJ_PAIR th in
      MATCH_MP_TAC sub_zero THEN EXISTS_TAC (lhs(concl a)) THEN
      EXISTS_TAC (lhs(concl b)) THEN
      CONJ_TAC THENL [REWRITE_TAC ths THEN CONV_TAC FRAG_MODULE;
        REWRITE_TAC[a; b]]) in
  let lin = [MAP_FRAG_CLAUSES; SND_COMPLEX_OF_CLAUSES;
    TENSOR_FRAG_CLAUSES] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (* the facts about the complexes *)
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP
    VALID_SIMPLICIAL_GROUP_LAWS) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP
    VALID_CLASSIFYING_SET) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    VALID_SIMPLICIAL_GROUP_ALGEBRA) THEN
  MP_TAC(SPEC `g:simplicial_group` BAR_GROUP_ALGEBRA_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC `simplicial_group_algebra g (chains (group_simplicial_set
    g))` BAR_DIFFERENTIAL_WORDS) THEN
  ASM_REWRITE_TAC[SIMPLICIAL_GROUP_ALGEBRA_COMPLEX] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `valid_complex (chains (group_simplicial_set g))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[VALID_CHAINS]; ALL_TAC] THEN
  SUBGOAL_THEN `FST (complex_of N) =
    FST (complex_of (tensor_product (chains
      (classifying_simplicial_set g))
                       (chains (group_simplicial_set g))))` ASSUME_TAC
  THENL [MATCH_MP_TAC FST_COMPLEX_OF_MEMBER THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the abbreviations *)
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
    not (is_eq (concl th) && is_var (lhs (concl th)))))) THEN
  ABBREV_TAC `FG = group_simplicial_set g` THEN
  ABBREV_TAC `alg = simplicial_group_algebra g (chains FG)` THEN
  ABBREV_TAC `Bar = bar alg` THEN
  ABBREV_TAC `dlt = bar_twisting_perturbation alg
    (tensor_product N Bar)` THEN
  REPEAT DISCH_TAC THEN
  let abbs = map ASSUME [`group_simplicial_set g = FG`;
    `simplicial_group_algebra g (chains FG) = alg`; `bar alg = Bar`;
    `bar_twisting_perturbation alg (tensor_product N Bar) = dlt`] in
  GEN_TAC THEN MATCH_MP_TAC TENSOR_CARRIER_INDUCT THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC lin THEN CONV_TAC FRAG_MODULE;
    REPEAT GEN_TAC THEN SUB_CASE_TAC lin;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`p:int`; `q:int`; `u:generator frag`;
    `v:generator frag`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) STRIP_ASSUME_TAC) THEN
  UNDISCH_TAC `v IN group_carrier (FST (complex_of Bar) q)` THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`v:generator frag`,`v:generator frag`) THEN
  SPEC_TAC(`q:int`,`q:int`) THEN
  MATCH_MP_TAC VERTICAL_BAR_CARRIER_INDUCTION THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC lin THEN CONV_TAC FRAG_MODULE;
    REPEAT GEN_TAC THEN SUB_CASE_TAC lin;
    ALL_TAC] THEN
  let empty = GEN_ALL(REWRITE_RULE abbs (ISPECL [`alg:algebra`;
    `tensor_product N Bar`] BAR_TWISTING_EMPTY))
  and prefix = GEN_ALL(REWRITE_RULE abbs (ISPECL [`g:simplicial_group`;
    `tensor_product N Bar`] BAR_TWISTING_PREFIX)) in
  LIST_INDUCT_TAC THENL
   [(* the empty word *)
    X_GEN_TAC `q:int` THEN DISCH_TAC THEN
    FIRST_ASSUM(SUBST_ALL_TAC o MATCH_MP VERTICAL_BAR_NIL) THEN
    SUBGOAL_THEN `frag_of (Abar []) IN group_carrier
      (FST (complex_of Bar) (&0))` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN REWRITE_TAC[CARRIER_COMPLEX_OF;
        IN_ELIM_THM; FRAG_SUPPORT_OF; SING_SUBSET] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[TENSOR_PRODUCT_DIFFERENTIAL; empty] THEN
    REWRITE_TAC lin THEN REWRITE_TAC[empty] THEN CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  (* a word [a | t], with m the degree of t *)
  POP_ASSUM(K ALL_TAC) THEN
  STRUCT_CASES_TAC(ISPEC `h:graded_generator`
    (CONJUNCT1(CONJUNCT2 generator_CASES))) THEN
  MAP_EVERY (fun (v,v') -> SPEC_TAC(v,v')) [(`a0:int`,`d:int`);
    (`a1:generator`,`a:generator`)] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP VERTICAL_BAR_CONS) THEN
  ABBREV_TAC `m = bar_word_degree t` THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST1_TAC THEN
  SUBGOAL_THEN `frag_of (Abar (CONS (Deg d a) t)) =
    bar_prefix_frag d (frag_of a) (frag_of (Abar t))` SUBST1_TAC THENL
   [REWRITE_TAC[BAR_PREFIX_FRAG_CLAUSES]; ALL_TAC] THEN
  (* the chains that occur, and their degrees *)
  SUBGOAL_THEN `frag_of (Abar t) IN group_carrier
    (FST (complex_of Bar) m)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `bar_prefix_frag d (frag_of a) (frag_of (Abar t)) IN
    group_carrier (FST (complex_of Bar) (d + &1 + m))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC BAR_PREFIX_FRAG_CARRIER THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `module_action g (tensor_frag p d u (frag_of a)) IN
    group_carrier (FST (complex_of N) (p + d))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`g:simplicial_group`;
      `classifying_simplicial_set g`; `p:int`; `d:int`;
      `u:generator frag`; `frag_of (a:generator)`]
        MODULE_ACTION_CARRIER) THEN
    REWRITE_TAC abbs THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `SND (complex_of N) p u IN
    group_carrier (FST (complex_of N) (p - &1))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[DIFFERENTIAL_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `SND (complex_of Bar) m (frag_of (Abar t)) IN
    group_carrier (FST (complex_of Bar) (m - &1))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[DIFFERENTIAL_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `!m' w. w IN group_carrier (FST (complex_of Bar) m')
    ==> frag_support w SUBSET {u | ?l. u = Abar l}` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[CARRIER_COMPLEX_OF; SUBSET;
      IN_ELIM_THM; VERTICAL_BAR_MEMBER] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `frag_support (frag_of (Abar t)) SUBSET
      {u | ?l. u = Abar l} /\
    frag_support (SND (complex_of Bar) m (frag_of (Abar t))) SUBSET
      {u | ?l. u = Abar l}` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  (* delta (u (x) [x | v]) = (-1)^p R (u (x) x) (x) v, (a) *)
  ASM_SIMP_TAC[prefix; INT_ARITH `(d + &1 + m) - d - &1:int = m`] THEN
  REWRITE_TAC[MAP_FRAG_CLAUSES; SND_COMPLEX_OF_CLAUSES] THEN
  REWRITE_TAC[INT_ARITH `(p + d + &1 + m) - &1:int = (p + d) + m`] THEN
  (* the differential of the tensor product, and equation dbar *)
  ASM_SIMP_TAC[TENSOR_PRODUCT_DIFFERENTIAL] THEN
  REWRITE_TAC[MAP_FRAG_CLAUSES; TENSOR_FRAG_CLAUSES] THEN
  ASM_SIMP_TAC[prefix] THEN
  REWRITE_TAC[INT_ARITH `(d + &1 + m) - d - &1:int = m /\
    ((d + &1 + m) - &1) - (d - &1) - &1:int = m /\
    ((d + &1 + m) - &1) - d - &1:int = m - &1 /\
    (p - &1) + d:int = (p + d) - &1 /\
    p + (d - &1):int = (p + d) - &1`] THEN
  (* the rest: m(x, v) and delta (R (u (x) x) (x) v) *)
  let SIGNS_TAC =
    REWRITE_TAC[SIGN_POWER_ADD; SIGN_POWER_VALUES] THEN
    MAP_EVERY (fun t -> DISJ_CASES_THEN SUBST1_TAC
      (SPEC t SIGN_POWER_CASES)) [`p:int`; `d:int`] THEN
    CONV_TAC FRAG_MODULE in
  UNDISCH_TAC `complex_member (vertical_bar (chains FG)) m
    (Abar t)` THEN
  STRUCT_CASES_TAC(ISPEC `t:graded_generator list`
    (CONJUNCT2(CONJUNCT2 generator_CASES))) THENL
   [REWRITE_TAC[BAR_MULTIPLY_CLAUSES; empty; TENSOR_FRAG_CLAUSES;
      MAP_FRAG_CLAUSES] THEN
    DISCH_TAC THEN SIGNS_TAC;
    ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `a0:graded_generator`
    (CONJUNCT1(CONJUNCT2 generator_CASES))) THEN
  MAP_EVERY (fun (v,v') -> SPEC_TAC(v,v')) [(`a0':int`,`e:int`);
    (`a1':generator`,`b:generator`); (`a1:graded_generator list`,
     `w:graded_generator list`)] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC
    (CONJUNCTS(MATCH_MP VERTICAL_BAR_CONS th))) THEN
  REWRITE_TAC[BAR_MULTIPLY_CLAUSES] THEN
  SUBGOAL_THEN `frag_of (Abar (CONS (Deg e b) w)) =
    bar_prefix_frag e (frag_of b) (frag_of (Abar w))` SUBST1_TAC THENL
   [REWRITE_TAC[BAR_PREFIX_FRAG_CLAUSES]; ALL_TAC] THEN
  SUBGOAL_THEN `frag_support (frag_of (Abar w)) SUBSET
      {u | ?l. u = Abar l}` ASSUME_TAC THENL
   [REWRITE_TAC[FRAG_SUPPORT_OF; SING_SUBSET; IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SIMP_TAC[prefix; ASSUME `frag_support (frag_of (Abar w)) SUBSET
      {u | ?l. u = Abar l}`] THEN
  (* the associativity of the action, Theorem "The algebra of a
     simplicial group" *)
  SUBGOAL_THEN
   `module_action g (tensor_frag (p + d) e
      (module_action g (tensor_frag p d u (frag_of a))) (frag_of b)) =
    module_action g (tensor_frag p (d + e) u
      (map_frag (algebra_product alg) (d + e)
         (tensor_frag d e (frag_of a) (frag_of b))))`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      can (find_term ((=) `y':generator frag`)) (concl th))) THEN
    EXISTS_TAC `classifying_simplicial_set g` THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[INT_ARITH `(p + d) + e:int = p + d + e /\
    ((d + &1 + m) - &1) - (d + e) - &1:int = m - e - &1`] THEN
  SIGNS_TAC);;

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
    let ends = map (fun f -> GEN_ALL(f(SPEC_ALL BAR_TWISTING_PARTS)))
    [CONJUNCT1; CONJUNCT1 o CONJUNCT2;
      CONJUNCT1 o CONJUNCT2 o CONJUNCT2] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `g:simplicial_group` BAR_GROUP_ALGEBRA_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`g:simplicial_group`; `N:chain_complex`]
    BAR_TWISTING_VALID_MAP) THEN
  MP_TAC(SPECL [`g:simplicial_group`; `N:chain_complex`]
    BAR_TWISTING_SQUARE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  ASM_REWRITE_TAC(BAR_TWISTING_EMPTY :: ends) THEN
  REPEAT CONJ_TAC THENL
   [(* the value on z (x) [x | v], (a) *)
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `frag_support v SUBSET {u | ?l. u = Abar l}`
    ASSUME_TAC THENL
     [UNDISCH_TAC `v IN group_carrier (FST (complex_of
        (bar (simplicial_group_algebra g
           (chains (group_simplicial_set g))))) m)` THEN
      REWRITE_TAC[CARRIER_COMPLEX_OF; bar; bar_of_vertical;
        PERTURBED_COMPLEX_PARTS; SUBSET; IN_ELIM_THM;
        VERTICAL_BAR_MEMBER] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[BAR_TWISTING_PREFIX] THEN
    REWRITE_TAC[INT_ARITH `(d + &1 + m) - d - &1:int = m`];
    (* the bar length filtration *)
    SIMP_TAC[BAR_TWISTING_FILTRATION];
    ALL_TAC] THEN
  (* (b): (D + delta)^2 = D D + (D delta + delta D + delta delta) = 0 *)
  ABBREV_TAC `C = tensor_product N (bar (simplicial_group_algebra g
    (chains (group_simplicial_set g))))` THEN
  ABBREV_TAC `dlt = bar_twisting_perturbation
    (simplicial_group_algebra g (chains (group_simplicial_set
      g))) C` THEN
  SUBGOAL_THEN `valid_complex C` ASSUME_TAC THENL
   [EXPAND_TAC "C" THEN MATCH_MP_TAC VALID_TENSOR_PRODUCT THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `map_source dlt = C /\ map_target dlt = C /\
    map_degree dlt = -- &1` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "dlt" THEN REWRITE_TAC ends; ALL_TAC] THEN
  MATCH_MP_TAC VALID_PERTURBED_COMPLEX THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`C:chain_complex`; `dlt:linear_map`]
    PERTURBED_COMPLEX_PARTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!n x. x IN group_carrier (FST (complex_of C) n)
          ==> SND (complex_of (perturbed_complex C dlt)) n x =
              frag_add (SND (complex_of C) n x) (map_frag dlt n x)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC PERTURBED_DIFFERENTIAL THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `SND (complex_of C) n x IN group_carrier (FST (complex_of
     C) (n - &1))
    /\ map_frag dlt n x IN group_carrier (FST (complex_of C) (n - &1))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[DIFFERENTIAL_IN_CARRIER] THEN
    MP_TAC(ISPECL [`dlt:linear_map`; `n:int`; `x:generator frag`]
      MAP_FRAG_IN_CARRIER) THEN
    ASM_REWRITE_TAC[INT_ARITH `n + -- &1 = n - &1`];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CARRIER_COMPLEX_OF_CLOSED] THEN
  MP_TAC(ISPECL [`C:chain_complex`; `n:int`; `x:generator frag`]
    COMPLEX_DIFFERENTIAL_CARRIER) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[COMPLEX_DIFFERENTIAL_ADDITIVE; MAP_FRAG_ADDITIVE] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`n:int`; `x:generator frag`] o check
    (fun th -> can (find_term ((=) `frag_0:generator frag`))
                 (concl th) &&
               can (find_term ((=) `map_frag dlt`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC FRAG_MODULE);;

(* the tensor product depends on the membership of its first factor
   only through that membership *)
let TENSOR_PRODUCT_SAME_MEMBERS = prove
 (`!c c1 d. complex_member c1 = complex_member c
            ==> complex_member (tensor_product c1 d) =
                complex_member (tensor_product c d)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  MAP_EVERY X_GEN_TAC [`n:int`; `t:generator`] THEN
  EQ_TAC THEN
  DISCH_THEN(fun th -> MP_TAC th THEN STRIP_ASSUME_TAC(MATCH_MP
    (CONJUNCT1(CONJUNCT2 TENSOR_PRODUCT_CLAUSES)) th)) THEN
  ASM_REWRITE_TAC[TENSOR_PRODUCT_CLAUSES]);;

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
    let tau = rand(rhs(concl(ISPECL [`classifying_simplicial_set g`;
    `g:simplicial_group`] universal_twisting))) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP
    VALID_SIMPLICIAL_GROUP_LAWS) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP
    VALID_CLASSIFYING_SET) THEN
  SUBGOAL_THEN `valid_complex (tensor_product
    (chains (classifying_simplicial_set g))
    (chains (group_simplicial_set g)))` ASSUME_TAC THENL
   [MATCH_MP_TAC VALID_TENSOR_PRODUCT THEN ASM_SIMP_TAC[VALID_CHAINS];
    ALL_TAC] THEN
  (* the reduction of Brown, Theorem "VALID_TWISTED_EILENBERG_ZILBER" *)
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP UNIVERSAL_TWISTING) THEN
  MP_TAC(ISPEC `universal_twisting g (classifying_simplicial_set g)`
    VALID_TWISTED_EILENBERG_ZILBER) THEN
  ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[universal_twisting]) THEN
  REWRITE_TAC[universal_twisting; twisting_base; twisting_group] THEN
  DISCH_THEN(X_CHOOSE_THEN `r':reduction` (X_CHOOSE_THEN
    `dl':linear_map` (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[PAIR_EQ; injectivity "perturbation"] THEN
  DISCH_THEN(fun th -> match CONJUNCTS th with
      [a; b; c] -> SUBST_ALL_TAC(SYM a) THEN SUBST_ALL_TAC(SYM b) THEN
                   SUBST_ALL_TAC c
    | _ -> failwith "BAR_TWISTED_COMPLEXES") THEN
  (* (c): M and M_t satisfy the hypotheses of (a) *)
  SUBGOAL_THEN
   `!N. N = tensor_product (chains (classifying_simplicial_set g))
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
                                       y)))))`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THENL
     [(* M: Lemma "The product and the actions" (d) *)
      ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC MODULE_ACTION_DERIVATION THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    (* M_t, the bottom of the reduction of Brown, with the differential
       d + dl; Corollary "The reduction of Brown is linear" *)
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o MATCH_MP
      VALID_REDUCTION_COMPLEXES) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`tensor_product (chains
      (classifying_simplicial_set g))
      (chains (group_simplicial_set g))`; `dl:linear_map`]
      PERTURBED_COMPLEX_PARTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `FST (complex_of (perturbed_complex (tensor_product
        (chains (classifying_simplicial_set g))
        (chains (group_simplicial_set g))) dl)) =
      FST (complex_of (tensor_product
        (chains (classifying_simplicial_set g))
        (chains (group_simplicial_set g))))` SUBST1_TAC THENL
     [MATCH_MP_TAC FST_COMPLEX_OF_MEMBER THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!n x. x IN group_carrier (FST (complex_of (tensor_product
              (chains (classifying_simplicial_set g))
              (chains (group_simplicial_set g)))) n)
            ==> SND (complex_of (perturbed_complex (tensor_product
                  (chains (classifying_simplicial_set g))
                  (chains (group_simplicial_set g))) dl)) n x =
                frag_add
                  (SND (complex_of (tensor_product
                     (chains (classifying_simplicial_set g))
                     (chains (group_simplicial_set g)))) n x)
                  (map_frag dl n x)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC PERTURBED_DIFFERENTIAL THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`g:simplicial_group`; `classifying_simplicial_set g`;
      `k:int`; `q:int`; `z:generator frag`; `y:generator frag`]
      MODULE_ACTION_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`classifying_simplicial_set g`; `g:simplicial_group`;
      tau; `r:reduction`; `dl:linear_map`; `k:int`; `q:int`;
      `frag_0:generator frag`; `z:generator frag`; `y:generator frag`]
      BROWN_LINEAR) THEN
    ASM_REWRITE_TAC[CARRIER_COMPLEX_OF_CLOSED] THEN
    DISCH_TAC THEN
    ASM_SIMP_TAC[MODULE_ACTION_DERIVATION] THEN
    REWRITE_TAC[TENSOR_FRAG_CLAUSES; module_action;
      FRAG_EXTEND_ADD] THEN
    CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  (* (b) of Lemma "The twisting by the bar construction" for M and M_t *)
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MAP_EVERY (fun t ->
    FIRST_ASSUM(MP_TAC o SPEC t) THEN REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`g:simplicial_group`;
      t] BAR_TWISTING_PERTURBATION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o last o CONJUNCTS))
    [`tensor_product (chains (classifying_simplicial_set g))
        (chains (group_simplicial_set g))`; `reduction_bottom r`] THEN
  ASM_REWRITE_TAC[PERTURBED_COMPLEX_PARTS] THEN
  MATCH_MP_TAC TENSOR_PRODUCT_SAME_MEMBERS THEN
  ASM_REWRITE_TAC[PERTURBED_COMPLEX_PARTS]);;

(* ------------------------------------------------------------------------- *)
(* Lemma "The left reduction" (pf_reda.ml: its proof and its helpers).      *)
(* ------------------------------------------------------------------------- *)

(* FRAG_ZERO_IN_TAC v ths: for a goal l = frag_0 with l additive in the
   chain variable v, reduce it to the goal for v = frag_of a, with a new
   variable a; the additivity is shown by rewriting with ths *)
let FRAG_ZERO_IN_TAC v ths =
  fun (asl,w as gl) ->
    let l = lhs w in
    let a = genvar (hd(snd(dest_type(type_of v)))) in
    let th = BETA_RULE(ISPEC (mk_abs(v,l)) FRAG_EXTEND_OF_LINEAR) in
    let th' = SPEC v (MP th (prove(lhand(concl th),REWRITE_TAC ths))) in
    (GEN_REWRITE_TAC LAND_CONV [th'] THEN
     MATCH_MP_TAC FRAG_EXTEND_EQ_0 THEN X_GEN_TAC a THEN DISCH_TAC THEN
     BETA_TAC) gl;;

(* the map f_a of classifying_space on tensors of chains: 0 on
   (b (x) x) (x) u when the degree of x or of u is not 0, and b on
   (b (x) x) (x) u for generators x and u *)
let CLASSIFYING_LEFT_F_TENSOR = prove
 (`!S T n q m p k B X U x u.
     (~(k = &0 /\ m = &0)
      ==> map_frag (map_on_generators S T (&0) (\n t.
            match t with
              Tnpr (Deg q (Tnpr (Deg p b) (Deg s y))) (Deg rr v) ->
                if s = &0 /\ rr = &0 then generator_combination n b
                else zero_combination n
            | _ -> zero_combination n)) n
            (tensor_frag q m (tensor_frag p k B X) U) = frag_0) /\
     map_frag (map_on_generators S T (&0) (\n t.
       match t with
         Tnpr (Deg q (Tnpr (Deg p b) (Deg s y))) (Deg rr v) ->
           if s = &0 /\ rr = &0 then generator_combination n b
           else zero_combination n
       | _ -> zero_combination n)) n
       (tensor_frag q (&0) (tensor_frag p (&0) B (frag_of x))
          (frag_of u)) = B`,
  let ths = [MAP_ON_GENERATORS_PARTS; TENSOR_FRAG_CLAUSES;
    FRAG_EXTEND_0;
             FRAG_EXTEND_SUB; FRAG_MODULE
               `frag_sub frag_0 frag_0:generator frag = frag_0`] in
  REPEAT GEN_TAC THEN CONJ_TAC THENL
   [DISCH_TAC THEN
    FRAG_ZERO_IN_TAC `B:generator frag` ths THEN
    FRAG_ZERO_IN_TAC `X:generator frag` ths THEN
    FRAG_ZERO_IN_TAC `U:generator frag` ths THEN
    REWRITE_TAC[TENSOR_FRAG_CLAUSES; MAP_ON_GENERATORS_PARTS;
      FRAG_EXTEND_OF] THEN
    CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
    ASM_REWRITE_TAC[COMBINATION_ZERO];
    FRAG_LINEAR_IN_TAC `B:generator frag` ths THEN
    REWRITE_TAC[TENSOR_FRAG_CLAUSES; MAP_ON_GENERATORS_PARTS;
      FRAG_EXTEND_OF] THEN
    CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
    REWRITE_TAC[CHAIN_OF_GENERATOR_COMBINATION]]);;

(* the map g_a of classifying_space on chains: b goes to
   (b (x) e) (x) [] *)
let CLASSIFYING_LEFT_G_CHAIN = prove
 (`!S T e n B.
     map_frag (map_on_generators S T (&0) (\n b.
       generator_combination n
         (Tnpr (Deg n (Tnpr (Deg n b) (Deg (&0) e)))
            (Deg (&0) (Abar []))))) n B =
     tensor_frag n (&0) (tensor_frag n (&0) B (frag_of e))
       (frag_of (Abar []))`,
  let ths = [MAP_ON_GENERATORS_PARTS; TENSOR_FRAG_CLAUSES;
    FRAG_EXTEND_0;
             FRAG_EXTEND_SUB] in
  REPEAT GEN_TAC THEN
  FRAG_LINEAR_IN_TAC `B:generator frag` ths THEN
  REWRITE_TAC[TENSOR_FRAG_CLAUSES; MAP_ON_GENERATORS_PARTS;
    FRAG_EXTEND_OF; CHAIN_OF_GENERATOR_COMBINATION]);;

(* the map h_a of classifying_space on tensors of chains: 0 on
   (b (x) x) (x) u when x has degree 0, and (-1)^p (b (x) e) (x) [x | u]
   when x has a positive degree *)
let CLASSIFYING_LEFT_H_TENSOR = prove
 (`!S T e n q m p k B X U.
     (~(k > &0)
      ==> map_frag (map_on_generators S T (&1) (\n t.
            match t with
              Tnpr (Deg q (Tnpr (Deg d11 b) (Deg d12 x)))
                   (Deg d2 (Abar l)) ->
                if d12 > &0 then
                  combination_of_terms (n + &1)
                    [(sign_power d11,
                      Tnpr (Deg d11 (Tnpr (Deg d11 b) (Deg (&0) e)))
                        (Deg (&1 + d12 + d2)
                           (Abar (CONS (Deg d12 x) l))))]
                else zero_combination (n + &1)
            | _ -> zero_combination (n + &1))) n
            (tensor_frag q m (tensor_frag p k B X) U) = frag_0) /\
     (k > &0
      ==> map_frag (map_on_generators S T (&1) (\n t.
            match t with
              Tnpr (Deg q (Tnpr (Deg d11 b) (Deg d12 x)))
                   (Deg d2 (Abar l)) ->
                if d12 > &0 then
                  combination_of_terms (n + &1)
                    [(sign_power d11,
                      Tnpr (Deg d11 (Tnpr (Deg d11 b) (Deg (&0) e)))
                        (Deg (&1 + d12 + d2)
                           (Abar (CONS (Deg d12 x) l))))]
                else zero_combination (n + &1)
            | _ -> zero_combination (n + &1))) n
            (tensor_frag q m (tensor_frag p k B X) U) =
          frag_cmul (sign_power p)
            (tensor_frag p (&1 + k + m)
               (tensor_frag p (&0) B (frag_of e))
               (bar_prefix_frag k X U)))`,
  let ths = [MAP_ON_GENERATORS_PARTS; TENSOR_FRAG_CLAUSES;
    FRAG_EXTEND_0;
             FRAG_EXTEND_SUB; BAR_PREFIX_FRAG_CLAUSES; FRAG_MODULE
               `frag_sub frag_0 frag_0:generator frag = frag_0`;
             FRAG_MODULE `!x y:generator frag. frag_cmul c
               (frag_sub x y) =
               frag_sub (frag_cmul c x) (frag_cmul c y)`;
             FRAG_MODULE `frag_cmul c frag_0:generator
               frag = frag_0`] in
  REPEAT GEN_TAC THEN CONJ_TAC THEN DISCH_TAC THENL
   [FRAG_ZERO_IN_TAC `B:generator frag` ths THEN
    FRAG_ZERO_IN_TAC `X:generator frag` ths THEN
    FRAG_ZERO_IN_TAC `U:generator frag` ths;
    FRAG_LINEAR_IN_TAC `B:generator frag` ths THEN
    FRAG_LINEAR_IN_TAC `X:generator frag` ths THEN
    FRAG_LINEAR_IN_TAC `U:generator frag` ths] THEN
  W(fun (_,w) ->
    let t = find_term (fun t ->
      try fst(dest_const(fst(strip_comb t))) = "tensor_frag" &&
          length(snd(strip_comb t)) = 4
      with Failure _ -> false) w in
    STRUCT_CASES_TAC(SPEC (rand(rand t)) (CONJUNCT1
      generator_CASES))) THEN
  REWRITE_TAC[TENSOR_FRAG_CLAUSES; MAP_ON_GENERATORS_PARTS;
    FRAG_EXTEND_OF] THEN
  REWRITE_TAC[bar_prefix_frag; FRAG_EXTEND_OF] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  ASM_REWRITE_TAC[COMBINATION_ZERO; CHAIN_OF_COMBINATION_OF_TERMS;
    terms_chain; FRAG_EXTEND_0; TENSOR_FRAG_CLAUSES] THEN
  CONV_TAC FRAG_MODULE);;

(* equation (dbar) of the blueprint, on a word [a | l] of the bar
   construction: d_B [a | l] = -[d a | l] + e_a [a | d_B l] + e_a m(a, l)
   with e_a = (-1)^(d+1); and d_B [] = 0 *)
let BAR_WORD_DIFFERENTIAL = prove
 (`!alg n d a l.
     valid_algebra alg /\ degree_one_cycles (algebra_complex alg)
     ==> SND (complex_of (bar alg)) (&0) (frag_of (Abar [])) = frag_0 /\
         (complex_member (vertical_bar (algebra_complex alg)) n
            (Abar (CONS (Deg d a) l))
          ==> SND (complex_of (bar alg)) n
                (frag_of (Abar (CONS (Deg d a) l))) =
              frag_add
                (frag_neg (bar_prefix_frag (d - &1)
                   (SND (complex_of (algebra_complex alg)) d
                     (frag_of a))
                   (frag_of (Abar l))))
                (frag_add
                   (frag_cmul (sign_power (d + &1))
                      (bar_prefix_frag d (frag_of a)
                         (SND (complex_of (bar alg)) (bar_word_degree l)
                            (frag_of (Abar l)))))
                   (frag_cmul (sign_power (d + &1))
                      (bar_multiply (algebra_product alg) d (frag_of a)
                         (frag_of (Abar l))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP VALID_ALGEBRA_FACTS) THEN
  MP_TAC(SPEC `alg:algebra` HORIZONTAL_BAR_MAP) THEN
  MP_TAC(SPEC `algebra_complex alg` VERTICAL_BAR_VALID) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`vertical_bar (algebra_complex alg)`;
    `horizontal_bar_differential (vertical_bar (algebra_complex
      alg)) alg`]
    PERTURBED_COMPLEX_PARTS) THEN
  ASM_REWRITE_TAC[HORIZONTAL_BAR_CLAUSES] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!n x. x IN group_carrier
             (FST (complex_of (vertical_bar (algebra_complex alg))) n)
          ==> SND (complex_of (bar alg)) n x =
              frag_add
                (SND (complex_of (vertical_bar (algebra_complex
                  alg))) n x)
                (map_frag (horizontal_bar_differential
                             (vertical_bar (algebra_complex
                               alg)) alg) n x)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[bar; bar_of_vertical] THEN
    MATCH_MP_TAC PERTURBED_DIFFERENTIAL THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`&0`; `frag_of (Abar [])`]) THEN
    REWRITE_TAC[FRAG_OF_CARRIER; VERTICAL_BAR_MEMBER] THEN
    ANTS_TAC THENL
     [EXISTS_TAC `[]:graded_generator list` THEN
      REWRITE_TAC[ALL; BAR_WORD_DEGREE_CLAUSES];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[BAR_WORDS_MAPS] THEN CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP VERTICAL_BAR_CONS) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP th
    (ASSUME `frag_of (Abar l) IN group_carrier
       (FST (complex_of (vertical_bar (algebra_complex alg)))
          (bar_word_degree l))`)]) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP th
    (REWRITE_RULE[GSYM FRAG_OF_CARRIER] (ASSUME
      `complex_member (vertical_bar (algebra_complex alg))
         (d + &1 + bar_word_degree l) (Abar (CONS (Deg d a)
           l))`))]) THEN
  REWRITE_TAC[GSYM(CONJUNCT1 BAR_PREFIX_FRAG_CLAUSES)] THEN
  MP_TAC(ISPECL [`algebra_complex alg`; `d:int`; `bar_word_degree l`;
    `frag_of (a:generator)`; `frag_of (Abar l)`]
    (CONJUNCT1 BAR_WORDS_MAPS)) THEN
  MP_TAC(ISPECL [`alg:algebra`; `d:int`; `bar_word_degree l`;
    `frag_of (a:generator)`; `frag_of (Abar l)`]
    (el 2 (CONJUNCTS BAR_WORDS_MAPS))) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  REWRITE_TAC[BAR_PREFIX_FRAG_CLAUSES] THEN CONV_TAC FRAG_MODULE);;

(* the members of a tensor product depend only on the members of the
   factors *)
let TENSOR_MEMBER_EXTENSIONAL = prove
 (`!c d c' d'.
     complex_member c = complex_member c' /\
     complex_member d = complex_member d'
     ==> complex_member (tensor_product c d) =
         complex_member (tensor_product c' d')`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  MAP_EVERY X_GEN_TAC [`n:int`; `t:generator`] THEN
  EQ_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    (CONJUNCT1(CONJUNCT2 TENSOR_PRODUCT_CLAUSES))) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  POP_ASSUM MP_TAC THEN ASM_REWRITE_TAC[TENSOR_PRODUCT_CLAUSES]);;

(* a chain of a complex in a degree without members is 0 *)
let CARRIER_WITHOUT_MEMBERS = prove
 (`!c n x. (!g. ~complex_member c n g) /\
           x IN group_carrier (FST (complex_of c) n)
           ==> x = frag_0`,
  REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM; SUBSET] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM FRAG_SUPPORT_EQ_EMPTY] THEN
  ASM SET_TAC[]);;

(* left_left_filtration k is closed under the operations of chains,
   grows with k, and an extension that maps the support into it maps the
   chain into it (the properties of Lemma "The filtrations" (a)) *)
let LEFT_LEFT_FILTRATION_CLOSED = prove
 (`(!k. frag_0 IN left_left_filtration k) /\
   (!k x y. x IN left_left_filtration k /\ y IN left_left_filtration k
            ==> frag_add x y IN left_left_filtration k /\
                frag_sub x y IN left_left_filtration k) /\
   (!k c x. x IN left_left_filtration k
            ==> frag_cmul c x IN left_left_filtration k /\
                frag_neg x IN left_left_filtration k) /\
   (!k k' x. k <= k' /\ x IN left_left_filtration k
             ==> x IN left_left_filtration k') /\
   (!k (f:A->generator frag) c.
      (!g. g IN frag_support c ==> f g IN left_left_filtration k)
            ==> frag_extend f c IN left_left_filtration k)`,
  let pred = `\t. ?q p b y r v. t = Tnpr (Deg q (Tnpr (Deg p b) y))
                                        (Deg r v) /\ p <= k` in
  REWRITE_TAC[left_left_filtration; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[FRAG_SUPPORT_0; NOT_IN_EMPTY];
    MP_TAC(ISPEC pred FRAG_SUPPORT_PREDICATE_CLOSED) THEN
    REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_ACCEPT_TAC o el 1 o CONJUNCTS);
    MP_TAC(ISPEC pred FRAG_SUPPORT_PREDICATE_CLOSED) THEN
    REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_ACCEPT_TAC o el 2 o CONJUNCTS);
    MESON_TAC[INT_LE_TRANS];
    MP_TAC(ISPEC pred FRAG_SUPPORT_PREDICATE_CLOSED) THEN
    REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_ACCEPT_TAC o el 3 o CONJUNCTS)]);;

(* a tensor y (x) v with y in left_filtration k lies in
   left_left_filtration k *)
let TENSOR_FRAG_LEFT_LEFT_FILTRATION = prove
 (`!k m j y v. y IN left_filtration j
               ==> tensor_frag k m y v IN left_left_filtration j`,
  REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[CONJUNCT1 TENSOR_FRAG_GENERATORS] THEN
  MATCH_MP_TAC(el 4 (CONJUNCTS LEFT_LEFT_FILTRATION_CLOSED)) THEN
  X_GEN_TAC `a:generator` THEN DISCH_TAC THEN
  UNDISCH_TAC `(y:generator frag) IN left_filtration j` THEN
  REWRITE_TAC[left_filtration; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `a:generator`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[tensor_frag; FRAG_EXTEND_OF] THEN
  MATCH_MP_TAC(el 4 (CONJUNCTS LEFT_LEFT_FILTRATION_CLOSED)) THEN
  X_GEN_TAC `w:generator` THEN DISCH_TAC THEN
  REWRITE_TAC[left_left_filtration; IN_ELIM_THM; FRAG_SUPPORT_OF;
    IN_SING] THEN
  GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
  MAP_EVERY EXISTS_TAC [`k:int`; `p:int`; `a':generator`;
    `Deg q b`; `m:int`; `w:generator`] THEN
  ASM_REWRITE_TAC[]);;

(* a chain of a tensor product (C (x) D) (x) E, with no generators of C
   in negative degrees, that lies in left_left_filtration k with k < 0
   is 0 *)
let LEFT_LEFT_FILTRATION_NEGATIVE = prove
 (`!c d e n k x.
     (!m g. complex_member c m g ==> &0 <= m) /\
     x IN group_carrier (FST (complex_of
       (tensor_product (tensor_product c d) e)) n) /\
     x IN left_left_filtration k /\ k < &0
     ==> x = frag_0`,
  REWRITE_TAC[CARRIER_COMPLEX_OF; left_left_filtration; IN_ELIM_THM;
    SUBSET] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM FRAG_SUPPORT_EQ_EMPTY] THEN
  REWRITE_TAC[EXTENSION; NOT_IN_EMPTY] THEN X_GEN_TAC `t:generator` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `complex_member (tensor_product (tensor_product c d) e)
    n t` MP_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `?q p b y r v. t = Tnpr (Deg q (Tnpr (Deg p b) y))
    (Deg r v) /\ p <= k` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  STRUCT_CASES_TAC(SPEC `y:graded_generator`
    (CONJUNCT1(CONJUNCT2 generator_CASES))) THEN
  REWRITE_TAC[TENSOR_PRODUCT_CLAUSES] THEN
  ASM_MESON_TAC[INT_ARITH `p <= k /\ k < &0 ==> ~(&0 <= p)`]);;

(* a chain map, in terms of the chains of the generators *)
let VALID_CHAIN_MAP_GENERATORS = prove
 (`!f. valid_chain_map f <=>
       valid_map f /\ map_degree f = &0 /\
       (!n g. complex_member (map_source f) n g
              ==> map_frag f (n - &1)
                    (SND (complex_of (map_source f)) n (frag_of g)) =
                  SND (complex_of (map_target f)) n
                    (map_frag f n (frag_of g)))`,
  REWRITE_TAC[valid_chain_map; SND_COMPLEX_OF_GENERATOR] THEN
  REWRITE_TAC[map_frag; FRAG_EXTEND_OF; SND_COMPLEX_OF]);;

(* a letter of positive degree in front of a word of the vertical bar
   complex gives a word, of the degree d + 1 + n *)
let VERTICAL_BAR_CONS_MEMBER = prove
 (`!a n d c l.
     &1 <= d /\ complex_member a d c /\
     complex_member (vertical_bar a) n (Abar l)
     ==> complex_member (vertical_bar a) (d + &1 + n)
           (Abar (CONS (Deg d c) l))`,
  REWRITE_TAC[VERTICAL_BAR_MEMBER; injectivity "generator"; UNWIND_THM1;
    ALL; BAR_WORD_DEGREE_CLAUSES] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

(* normalizes every maximal subterm of type int that is not a variable
   or a numeral with INT_POLY_CONV, so that equal degrees and signs are
   written in the same way *)
let rec INT_SUBTERMS_POLY_CONV tm =
  if type_of tm = `:int` then
    if is_var tm || is_intconst tm then REFL tm else INT_POLY_CONV tm
  else SUB_CONV INT_SUBTERMS_POLY_CONV tm;;

(* the end of a computation with chains: the degrees written in the same
   way, and the signs by cases on the parities *)
let CLASSIFYING_LEFT_FINISH_TAC =
  CONV_TAC INT_SUBTERMS_POLY_CONV THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC)) THEN SIGN_CASES_TAC;;

(* after the setup: a member t of ut (or of UU) in the antecedent of the
   goal is (b (x) x) (x) u, with the facts about its parts *)
let CLASSIFYING_LEFT_MEMBER_TAC t =
  DISCH_THEN(MP_TAC o MATCH_MP (ASSUME
   `!n t. complex_member ut n t ==>
        ?q m p s b x u.
          t = Tnpr (Deg q (Tnpr (Deg p b) (Deg s x))) (Deg m u) /\
          q + m = n /\ p + s = q /\ complex_member CW p b /\
          complex_member A s x
            /\ complex_member (vertical_bar A) m u`) o
    REWRITE_RULE[GSYM(ASSUME `complex_member ut = complex_member UU`)])
  THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`q:int`; `m:int`; `p:int`; `s:int`;
    `b:generator`; `x:generator`; `u:generator`] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    lhs(concl th) = t));;

(* the setup of the proofs about red_a of classifying_space: the facts
   that the proofs use, with short names for the objects *)
let CLASSIFYING_LEFT_SETUP_TAC =
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    VALID_SIMPLICIAL_GROUP_LAWS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP VALID_CLASSIFYING_SET) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP UNIVERSAL_TWISTING) THEN
  MP_TAC(SPEC `universal_twisting g (classifying_simplicial_set g)`
    VALID_TWISTED_EILENBERG_ZILBER) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `twisting_base (universal_twisting g
     (classifying_simplicial_set g)) =
    classifying_simplicial_set g /\
    twisting_group (universal_twisting g
      (classifying_simplicial_set g)) =
    g` (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[universal_twisting; twisting_base; twisting_group];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `r':reduction` (X_CHOOSE_THEN
    `dl':linear_map`
    (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC))) THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV)
    [check (fun th -> can (term_match [] `twisted_eilenberg_zilber t c =
      (r,Pert dl bb)`) (concl th)) th]) THEN
  REWRITE_TAC[PAIR_EQ; injectivity "perturbation"] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (SUBST_ALL_TAC o SYM)
    (CONJUNCTS_THEN2 (SUBST_ALL_TAC o SYM) SUBST_ALL_TAC)) THEN
  FIRST_X_ASSUM(fun th -> FIRST_X_ASSUM(MP_TAC o C MP th) THEN
    ASSUME_TAC th) THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`g:simplicial_group`; `r:reduction`; `dl:linear_map`;
    `left_degree_bound`] LOW_DEGREES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    can (find_term ((=) `&2`)) (concl th))) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  MP_TAC(SPECL [`g:simplicial_group`; `r:reduction`; `dl:linear_map`;
    `left_degree_bound`] BAR_TWISTED_COMPLEXES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (fun th ->
    MP_TAC(SPEC `tensor_product (chains (classifying_simplicial_set g))
       (chains (group_simplicial_set g))` th) THEN
    MP_TAC(SPEC `reduction_bottom r` th)) STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MAP_EVERY (fun N ->
    MP_TAC(SPECL [`g:simplicial_group`;
      N] BAR_TWISTING_PERTURBATION) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM MATCH_ACCEPT_TAC) THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN STRIP_ASSUME_TAC])
   [`tensor_product (chains (classifying_simplicial_set g))
       (chains (group_simplicial_set g))`; `reduction_bottom r`] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    VALID_SIMPLICIAL_GROUP_ALGEBRA)
  THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_ALGEBRA_PRODUCT) THEN
  ASSUME_TAC(SPEC `g:simplicial_group` MODULE_ACTION_TENSOR) THEN
  SUBGOAL_THEN `algebra_complex (simplicial_group_algebra g
     (chains (group_simplicial_set g))) = chains
       (group_simplicial_set g)`
    ASSUME_TAC THENL
   [REWRITE_TAC[simplicial_group_algebra; LET_DEF; LET_END_DEF;
      algebra_complex];
    ALL_TAC] THEN
  MP_TAC(ISPEC `simplicial_group_algebra g
     (chains (group_simplicial_set g))` BAR_WORD_DIFFERENTIAL) THEN
  MP_TAC(ISPEC `simplicial_group_algebra g
     (chains (group_simplicial_set g))` (CONJUNCT2 VALID_BAR)) THEN
  MP_TAC(ISPEC `chains (group_simplicial_set g)` BAR_WORDS_MEMBERS) THEN
  ASM_SIMP_TAC[VALID_CHAINS] THEN
    REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `fset = group_simplicial_set g` THEN
  ABBREV_TAC `wset = classifying_simplicial_set g` THEN
  ABBREV_TAC `A = chains fset` THEN
  ABBREV_TAC `CW = chains wset` THEN
  ABBREV_TAC `M = tensor_product CW A` THEN
  ABBREV_TAC `Mt = perturbed_complex M dl` THEN
  ABBREV_TAC `alg = simplicial_group_algebra g A` THEN
  ABBREV_TAC `mu = algebra_product alg` THEN
  ABBREV_TAC `BB = bar alg` THEN
  ABBREV_TAC `UU = tensor_product M BB` THEN
  ABBREV_TAC `dU = bar_twisting_perturbation alg UU` THEN
  ABBREV_TAC `TU = tensor_product Mt BB` THEN
  ABBREV_TAC `e = Gmsm (base_point fset)` THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(fun th ->
      if concl th = t then RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN
        ASSUME_TAC th
      else NO_TAC))
   [`reduction_bottom r = Mt`; `tensor_product Mt BB = TU`] THEN
  ABBREV_TAC `dT = bar_twisting_perturbation alg TU` THEN
  MAP_EVERY (fun v -> FIRST_X_ASSUM(fun th ->
      if lhs(concl th) = v then
        SUBST_ALL_TAC(SYM th) THEN ASSUME_TAC(SYM th)
      else NO_TAC))
    [`ut:chain_complex`; `hat:chain_complex`;
     `fa:linear_map`; `ga:linear_map`; `ha:linear_map`];;

(* after the setup, for a generator (b (x) x) (x) u of ut: the degrees
   of b, x and u are not negative, that of u is not 1, and u is a word
   Abar l *)
let CLASSIFYING_LEFT_PARTS_TAC =
  MP_TAC(MATCH_MP (ASSUME `!p b. complex_member CW p b ==> &0 <= p`)
    (ASSUME `complex_member CW p b`)) THEN
  MP_TAC(MATCH_MP (ASSUME `!s x. complex_member A s x ==> &0 <= s`)
    (ASSUME `complex_member A s x`)) THEN
  MP_TAC(MATCH_MP (ASSUME `!n w. complex_member (vertical_bar A) n w
                                 ==> &0 <= n /\ ~(n = &1)`)
    (ASSUME `complex_member (vertical_bar A) m u`)) THEN
  MP_TAC(GEN_REWRITE_RULE I [VERTICAL_BAR_MEMBER]
    (ASSUME `complex_member (vertical_bar A) m u`)) THEN
  DISCH_THEN(X_CHOOSE_THEN `l:graded_generator list`
    (CONJUNCTS_THEN2 SUBST_ALL_TAC (ASSUME_TAC o CONJUNCT2))) THEN
  REPEAT STRIP_TAC;;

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
  let tfl = tl(tl(tl(CONJUNCTS TENSOR_FRAG_CLAUSES)))
  and bp1 = CONJUNCT1 BAR_PREFIX_FRAG_CLAUSES
  and bpl = tl(tl(tl(CONJUNCTS BAR_PREFIX_FRAG_CLAUSES))) in
  let fa0 = ASSUME
   `!n q m p k B X U.
      ~(k = &0 /\ m = &0)
      ==> map_frag fa n (tensor_frag q m (tensor_frag p k B X) U) =
          frag_0`
  and fa1 = ASSUME
   `!n q p B x u.
      map_frag fa n (tensor_frag q (&0) (tensor_frag p (&0) B
        (frag_of x))
        (frag_of u)) = B`
  and ha0 = ASSUME
   `!n q m p k B X U.
      ~(k > &0)
      ==> map_frag ha n (tensor_frag q m (tensor_frag p k B X) U) =
          frag_0`
  and ha1 = ASSUME
   `!n q m p k B X U.
      k > &0
      ==> map_frag ha n (tensor_frag q m (tensor_frag p k B X) U) =
          frag_cmul (sign_power p)
            (tensor_frag p (&1 + k + m)
               (tensor_frag p (&0) B (frag_of e))
               (bar_prefix_frag k X U))` in
  CLASSIFYING_LEFT_SETUP_TAC THEN
  (* the complexes and their members *)
  SUBGOAL_THEN `valid_complex CW /\ valid_complex A
    /\ valid_complex M /\
                valid_complex Mt /\ valid_complex UU`
    STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["CW"; "A"] THEN
     ASM_SIMP_TAC[VALID_CHAINS] THEN
    SUBGOAL_THEN `valid_complex M` ASSUME_TAC THENL
     [EXPAND_TAC "M" THEN MATCH_MP_TAC VALID_TENSOR_PRODUCT THEN
      MAP_EVERY EXPAND_TAC ["CW"; "A"] THEN ASM_SIMP_TAC[VALID_CHAINS];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "UU" THEN MATCH_MP_TAC VALID_TENSOR_PRODUCT THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `complex_member BB = complex_member (vertical_bar A) /\
                complex_member ut = complex_member UU`
    STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["BB"; "ut"] THEN
    REWRITE_TAC[bar; bar_of_vertical; PERTURBED_COMPLEX_PARTS] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n t. complex_member ut n t ==>
          ?q m p s b x u.
            t = Tnpr (Deg q (Tnpr (Deg p b) (Deg s x))) (Deg m u) /\
            q + m = n /\ p + s = q /\ complex_member CW p b /\
            complex_member A s x /\ complex_member (vertical_bar A) m u`
    ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY EXPAND_TAC ["UU"; "M"] THEN
     (DISCH_TAC THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
        (CONJUNCT1(CONJUNCT2 TENSOR_PRODUCT_CLAUSES))) THEN
      FIRST_X_ASSUM SUBST_ALL_TAC THEN POP_ASSUM MP_TAC THEN
      REWRITE_TAC[TENSOR_PRODUCT_CLAUSES] THEN STRIP_TAC THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
        (CONJUNCT1(CONJUNCT2 TENSOR_PRODUCT_CLAUSES))) THEN
      FIRST_X_ASSUM SUBST_ALL_TAC THEN
      RULE_ASSUM_TAC(REWRITE_RULE[TENSOR_PRODUCT_CLAUSES]) THEN
      MAP_EVERY EXISTS_TAC [`p:int`; `q:int`; `p':int`; `q':int`;
        `x':generator`; `y':generator`; `y:generator`] THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `complex_member BB q y` THEN ASM_REWRITE_TAC[]);
    ALL_TAC] THEN
  SUBGOAL_THEN `(!p b. complex_member CW p b ==> &0 <= p) /\
                (!s x. complex_member A s x ==> &0 <= s)`
    STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [MP_TAC(ISPECL [`wset:simplicial_set`; `p:int`; `b:generator`]
        CHAINS_MEMBER_NONNEG);
      MP_TAC(ISPECL [`fset:simplicial_set`; `s:int`; `x:generator`]
        CHAINS_MEMBER_NONNEG)] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the carriers of complexes with the same members *)
  SUBGOAL_THEN
   `!n. group_carrier (FST (complex_of BB) n) =
        group_carrier (FST (complex_of (vertical_bar A)) n) /\
        group_carrier (FST (complex_of ut) n) =
        group_carrier (FST (complex_of UU) n) /\
        group_carrier (FST (complex_of hat) n) =
        group_carrier (FST (complex_of UU) n) /\
        group_carrier (FST (complex_of Mt) n) =
        group_carrier (FST (complex_of M) n) /\
        group_carrier (FST (complex_of TU) n) =
        group_carrier (FST (complex_of UU) n)`
    (LABEL_TAC "cars") THENL
   [SUBGOAL_THEN `complex_member TU = complex_member UU`
     ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["TU"; "UU"] THEN
      MATCH_MP_TAC TENSOR_MEMBER_EXTENSIONAL THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[CARRIER_COMPLEX_OF]];
    ALL_TAC] THEN
  (* the differentials of the perturbed complexes *)
  SUBGOAL_THEN
   `(!n x. x IN group_carrier (FST (complex_of UU) n)
           ==> SND (complex_of ut) n x =
               frag_add (SND (complex_of UU) n x) (map_frag dU n x)) /\
    (!n x. x IN group_carrier (FST (complex_of UU) n)
           ==> SND (complex_of hat) n x =
               frag_add (SND (complex_of TU) n x) (map_frag dT n x)) /\
    (!n x. x IN group_carrier (FST (complex_of M) n)
           ==> SND (complex_of Mt) n x =
               frag_add (SND (complex_of M) n x) (map_frag dl n x))`
    (CONJUNCTS_THEN2 (LABEL_TAC "put") (CONJUNCTS_THEN2
      (LABEL_TAC "pht")
       (LABEL_TAC "pmt"))) THENL
   [SUBGOAL_THEN `valid_complex TU` ASSUME_TAC THENL
     [EXPAND_TAC "TU" THEN MATCH_MP_TAC VALID_TENSOR_PRODUCT THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC PERTURBED_DIFFERENTIAL THEN ASM_REWRITE_TAC[] THENL
     [MP_TAC(ISPECL [`UU:chain_complex`; `dU:linear_map`]
        PERTURBED_COMPLEX_PARTS);
      MP_TAC(ISPECL [`TU:chain_complex`; `dT:linear_map`]
        PERTURBED_COMPLEX_PARTS);
      MP_TAC(ISPECL [`M:chain_complex`; `dl:linear_map`]
        PERTURBED_COMPLEX_PARTS)] THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  (* the chains of the generators, and the differential of ut on them *)
  SUBGOAL_THEN
   `!q m p s b x u.
      complex_member CW p b /\ complex_member A s x /\
      complex_member (vertical_bar A) m u /\ p + s = q
      ==> frag_of b IN group_carrier (FST (complex_of CW) p) /\
          frag_of x IN group_carrier (FST (complex_of A) s) /\
          frag_of u IN group_carrier (FST (complex_of BB) m) /\
          tensor_frag p s (frag_of b) (frag_of x) IN
          group_carrier (FST (complex_of M) q) /\
          tensor_frag q m (tensor_frag p s (frag_of b) (frag_of x))
            (frag_of u) IN
          group_carrier (FST (complex_of UU) (q + m))`
    (LABEL_TAC "carr") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[FRAG_OF_CARRIER; TENSOR_FRAG_CLAUSES] THEN
    MAP_EVERY EXPAND_TAC ["UU"; "M"] THEN
    REWRITE_TAC[TENSOR_PRODUCT_CLAUSES] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n q m p s b x u.
      q + m = n /\ p + s = q /\ complex_member CW p b /\
      complex_member A s x /\ complex_member (vertical_bar A) m u
      ==> SND (complex_of ut) n
            (tensor_frag q m (tensor_frag p s (frag_of b) (frag_of x))
               (frag_of u)) =
          frag_add
            (tensor_frag (q - &1) m
               (tensor_frag (p - &1) s
                  (SND (complex_of CW) p (frag_of b)) (frag_of x))
               (frag_of u))
            (frag_add
               (frag_cmul (sign_power p)
                  (tensor_frag (q - &1) m
                     (tensor_frag p (s - &1) (frag_of b)
                        (SND (complex_of A) s (frag_of x)))
                     (frag_of u)))
               (frag_add
                  (frag_cmul (sign_power q)
                     (tensor_frag q (m - &1)
                        (tensor_frag p s (frag_of b) (frag_of x))
                        (SND (complex_of BB) m (frag_of u))))
                  (map_frag dU n
                     (tensor_frag q m
                        (tensor_frag p s (frag_of b) (frag_of x))
                        (frag_of u)))))`
    (LABEL_TAC "dut") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "carr" (MP_TAC o SPECL [`q:int`; `m:int`; `p:int`; `s:int`;
      `b:generator`; `x:generator`; `u:generator`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
      concl th = `q + m:int = n`)) THEN
    USE_THEN "put" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `tensor_frag q m (tensor_frag p s (frag_of b) (frag_of x))
         (frag_of u) IN group_carrier (FST (complex_of UU)
           (q + m))`)]) THEN
    MP_TAC(ISPECL [`M:chain_complex`; `BB:chain_complex`; `q + m:int`;
      `q:int`; `m:int`; `tensor_frag p s (frag_of b) (frag_of x)`;
      `frag_of (u:generator)`] TENSOR_DIFFERENTIAL_AT) THEN
    MP_TAC(ISPECL [`CW:chain_complex`; `A:chain_complex`; `q:int`;
      `p:int`; `s:int`; `frag_of (b:generator)`;
        `frag_of (x:generator)`]
      TENSOR_DIFFERENTIAL_AT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[TENSOR_FRAG_CLAUSES] THEN CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  (* the twisting dU on the generators, by Lemma "The twisting by the
     bar construction" (a) *)
  SUBGOAL_THEN
   `!n q m p s b x u.
      q + m = n /\ p + s = q /\ complex_member CW p b /\
      complex_member A s x /\ complex_member (vertical_bar A) m u
      ==> (u = Abar []
           ==> map_frag dU n
                 (tensor_frag q m (tensor_frag p s (frag_of b)
                   (frag_of x))
                    (frag_of u)) = frag_0) /\
          (!d a l.
             u = Abar (CONS (Deg d a) l)
             ==> map_frag dU n
                   (tensor_frag q m
                      (tensor_frag p s (frag_of b) (frag_of x))
                      (frag_of u)) =
                 frag_cmul (sign_power q)
                   (tensor_frag (q + d) (bar_word_degree l)
                      (tensor_frag p (s + d) (frag_of b)
                         (map_frag mu (s + d)
                            (tensor_frag s d (frag_of x) (frag_of a))))
                      (frag_of (Abar l))))`
    (LABEL_TAC "dU") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "carr" (MP_TAC o SPECL [`q:int`; `m:int`; `p:int`; `s:int`;
      `b:generator`; `x:generator`; `u:generator`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
      concl th = `q + m:int = n`)) THEN
    CONJ_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      FIRST_ASSUM(SUBST_ALL_TAC o MATCH_MP VERTICAL_BAR_NIL) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REPEAT GEN_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP VERTICAL_BAR_CONS) THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    REWRITE_TAC[GSYM(CONJUNCT1 BAR_PREFIX_FRAG_CLAUSES)] THEN
    FIRST_X_ASSUM(fun th -> MP_TAC(SPECL [`q:int`; `d:int`;
      `bar_word_degree l`; `tensor_frag p s (frag_of b) (frag_of x)`;
      `frag_of (a:generator)`; `frag_of (Abar l)`] th) THEN
      check (fun _ -> can (find_term ((=) `dU:linear_map`))
        (concl th) &&
        can (find_term ((=) `bar_prefix_frag`)) (concl th))
          ALL_TAC) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[INT_ADD_AC];
    ALL_TAC] THEN
  (* f_a, g_a and h_a on tensors of chains *)
  SUBGOAL_THEN
   `(!n q m p k B X U.
       ~(k = &0 /\ m = &0)
       ==> map_frag fa n (tensor_frag q m (tensor_frag p k B X) U) =
           frag_0) /\
    (!n q p B x u.
       map_frag fa n (tensor_frag q (&0) (tensor_frag p (&0) B
         (frag_of x))
         (frag_of u)) = B) /\
    (!n B. map_frag ga n B =
           tensor_frag n (&0) (tensor_frag n (&0) B (frag_of e))
             (frag_of (Abar []))) /\
    (!n q m p k B X U.
       ~(k > &0)
       ==> map_frag ha n (tensor_frag q m (tensor_frag p k B X) U) =
           frag_0) /\
    (!n q m p k B X U.
       k > &0
       ==> map_frag ha n (tensor_frag q m (tensor_frag p k B X) U) =
           frag_cmul (sign_power p)
             (tensor_frag p (&1 + k + m)
                (tensor_frag p (&0) B (frag_of e))
                (bar_prefix_frag k X U)))`
    STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["fa"; "ga"; "ha"] THEN
    SIMP_TAC[CLASSIFYING_LEFT_F_TENSOR; CLASSIFYING_LEFT_G_CHAIN;
      CLASSIFYING_LEFT_H_TENSOR];
    ALL_TAC] THEN
  (* the perturbation Delta_a = dl (x) 1, by Theorem "Tensor products"
     (c) *)
  SUBGOAL_THEN
   `complex_member ut =
    complex_member (tensor_product (map_source dl)
      (map_source (identity_map BB))) /\
    complex_member ut =
    complex_member (tensor_product (map_target dl)
      (map_target (identity_map BB)))`
    STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MAP_FRAG_IDENTITY_MAP] THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "UU" THEN CONJ_TAC THEN
    MATCH_MP_TAC TENSOR_MEMBER_EXTENSIONAL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ut:chain_complex`; `ut:chain_complex`;
    `dl:linear_map`;
    `identity_map BB`] VALID_TENSOR_MAPS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    REWRITE_TAC[VALID_IDENTITY_MAP];
    REWRITE_TAC[MAP_FRAG_IDENTITY_MAP; INT_ADD_RID] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC
      (butlast(CONJUNCTS th)))] THEN
  SUBGOAL_THEN
   `!n q m z w.
      z IN group_carrier (FST (complex_of M) q) /\
      w IN group_carrier (FST (complex_of BB) m)
      ==> map_frag (tensor_maps ut ut dl (identity_map BB)) n
            (tensor_frag q m z w) =
          tensor_frag (q - &1) m (map_frag dl q z) w`
    ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`ut:chain_complex`; `ut:chain_complex`;
      `dl:linear_map`;
      `identity_map BB`; `n:int`; `q:int`; `m:int`; `z:generator frag`;
      `w:generator frag`] TENSOR_MAPS_FRAG) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      REWRITE_TAC[VALID_IDENTITY_MAP; MAP_FRAG_IDENTITY_MAP] THEN
      TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      UNDISCH_TAC `z IN group_carrier (FST (complex_of M) q)` THEN
      ASM_REWRITE_TAC[CARRIER_COMPLEX_OF];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[MAP_FRAG_IDENTITY_MAP; INT_MUL_LZERO;
      SIGN_POWER_VALUES; INT_ADD_RID; INT_ARITH `q + --
        &1 = q - &1`] THEN
    CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  ABBREV_TAC `Da = tensor_maps ut ut dl (identity_map BB)` THEN
  (* the differentials of the generators e and [] of degree 0 *)
  SUBGOAL_THEN
   `SND (complex_of A) (&0) (frag_of e) = frag_0 /\
    SND (complex_of BB) (&0) (frag_of (Abar [])) = frag_0`
    STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC CARRIER_WITHOUT_MEMBERS THEN
      MAP_EVERY EXISTS_TAC [`A:chain_complex`; `&0 - &1`] THEN
      CONJ_TAC THENL
       [GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP (ASSUME
          `!s x. complex_member A s x ==> &0 <= s`)) THEN
        INT_ARITH_TAC;
        MP_TAC(ISPECL [`A:chain_complex`; `&0`; `frag_of (e:generator)`]
          COMPLEX_DIFFERENTIAL_CARRIER) THEN
        ASM_SIMP_TAC[FRAG_OF_CARRIER]];
      FIRST_ASSUM((fun th -> REWRITE_TAC[CONJUNCT1(SPEC_ALL
        th)]) o check
        (fun th -> can (find_term ((=) `bar_multiply`)) (concl th) &&
          can (find_term ((=) `BB:chain_complex`)) (concl th)))];
    ALL_TAC] THEN
  (* the generators of ut *)
  SUBGOAL_THEN
   `!P. (!n q m p s b x u.
           q + m = n /\ p + s = q /\ complex_member CW p b /\
           complex_member A s x /\ complex_member (vertical_bar A) m u
           ==> P n (tensor_frag q m (tensor_frag p s (frag_of b)
                      (frag_of x)) (frag_of u)))
        ==> !n t. complex_member UU n t ==> P n (frag_of t)`
    (LABEL_TAC "gens") THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP (ASSUME
     `!n t. complex_member ut n t ==>
          ?q m p s b x u.
            t = Tnpr (Deg q (Tnpr (Deg p b) (Deg s x))) (Deg m u) /\
            q + m = n /\ p + s = q /\ complex_member CW p b /\
            complex_member A s x
              /\ complex_member (vertical_bar A) m u`) o
      REWRITE_RULE[GSYM(ASSUME `complex_member
        ut = complex_member UU`)])
    THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`q:int`; `m:int`; `p:int`; `s:int`;
      `b:generator`; `y:generator`; `u:generator`] THEN
    STRIP_TAC THEN FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      lhs(concl th) = `t:generator`)) THEN
    REWRITE_TAC[GSYM(CONJUNCT1 TENSOR_FRAG_CLAUSES)] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `valid_reduction (Rdct ut CW fa ga ha)` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `map_source fa = ut /\ map_target fa = CW /\ map_degree fa = &0 /\
      map_source ga = CW /\ map_target ga = ut /\ map_degree ga = &0 /\
      map_source ha = ut /\ map_target ha = ut /\ map_degree ha = &1`
      STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["fa"; "ga"; "ha"] THEN
      REWRITE_TAC[MAP_ON_GENERATORS_PARTS];
      ALL_TAC] THEN
    SUBGOAL_THEN `valid_map fa /\ valid_map ga /\ valid_map ha`
      STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [EXPAND_TAC "fa" THEN MATCH_MP_TAC VALID_MAP_ON_GENERATORS THEN
        MAP_EVERY X_GEN_TAC [`n:int`; `t:generator`] THEN
        CLASSIFYING_LEFT_MEMBER_TAC `t:generator` THEN
        CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
        COND_CASES_TAC THEN
          REWRITE_TAC[COMBINATION_ZERO; INT_ADD_RID] THEN
        FIRST_X_ASSUM(CONJUNCTS_THEN SUBST_ALL_TAC) THEN
        RULE_ASSUM_TAC(REWRITE_RULE[INT_ADD_RID]) THEN
        REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
          is_var(rhs(concl th)) && type_of(rhs(concl
            th)) = `:int`))) THEN
        ASM_SIMP_TAC[COMBINATION_GENERATOR];
        EXPAND_TAC "ga" THEN MATCH_MP_TAC VALID_MAP_ON_GENERATORS THEN
        REPEAT STRIP_TAC THEN REWRITE_TAC[INT_ADD_RID] THEN
        MATCH_MP_TAC(GEN_ALL(DISCH_ALL(CONJUNCT1(UNDISCH(SPEC_ALL
          COMBINATION_GENERATOR)))))
        THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "UU" THEN
        REWRITE_TAC[TENSOR_PRODUCT_CLAUSES] THEN ASM_REWRITE_TAC[] THEN
        EXPAND_TAC "M" THEN
        REWRITE_TAC[TENSOR_PRODUCT_CLAUSES] THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[INT_ADD_RID];
        EXPAND_TAC "ha" THEN MATCH_MP_TAC VALID_MAP_ON_GENERATORS THEN
        MAP_EVERY X_GEN_TAC [`n:int`; `t:generator`] THEN
        CLASSIFYING_LEFT_MEMBER_TAC `t:generator` THEN
        FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [VERTICAL_BAR_MEMBER] o
          check (fun th -> concl th =
            `complex_member (vertical_bar A) m u`)) THEN
        DISCH_THEN(X_CHOOSE_THEN `l:graded_generator list`
          (SUBST_ALL_TAC o CONJUNCT1)) THEN
        CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
        COND_CASES_TAC THEN REWRITE_TAC[COMBINATION_ZERO] THEN
        MATCH_MP_TAC COMBINATION_OF_TERMS_IN
        THEN REWRITE_TAC[MEM; PAIR_EQ] THEN REPEAT STRIP_TAC THEN
        ASM_REWRITE_TAC[] THEN EXPAND_TAC "UU" THEN
        REWRITE_TAC[TENSOR_PRODUCT_CLAUSES] THEN ASM_REWRITE_TAC[] THEN
        EXPAND_TAC "M" THEN
        REWRITE_TAC[TENSOR_PRODUCT_CLAUSES] THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[INT_ADD_RID;
          INT_ARITH `&1 + s + m = s + &1 + m`] THEN
        CONJ_TAC THENL
         [MAP_EVERY UNDISCH_TAC [`q + m:int = n`; `p + s:int = q`] THEN
          INT_ARITH_TAC;
          MATCH_MP_TAC VERTICAL_BAR_CONS_MEMBER THEN
            ASM_REWRITE_TAC[] THEN
          UNDISCH_TAC `s > &0` THEN INT_ARITH_TAC]];
      ALL_TAC] THEN
    REWRITE_TAC[valid_reduction; VALID_CHAIN_MAP_GENERATORS] THEN
    ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [(* f_a D = d f_a *)
      USE_THEN "gens" (MATCH_MP_TAC o BETA_RULE o SPEC
        `\n y. map_frag fa (n - &1) (SND (complex_of ut) n y) =
               SND (complex_of CW) n (map_frag fa n y)`) THEN
      REPEAT STRIP_TAC THEN
      USE_THEN "dut" (MP_TAC o SPECL [`n:int`; `q:int`;
        `m:int`; `p:int`;
        `s:int`; `b:generator`; `x:generator`; `u:generator`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "dU" (MP_TAC o SPECL [`n:int`; `q:int`; `m:int`; `p:int`;
        `s:int`; `b:generator`; `x:generator`; `u:generator`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      CLASSIFYING_LEFT_PARTS_TAC THEN
      REWRITE_TAC[MAP_FRAG_CLAUSES] THEN
      ASM_CASES_TAC `s = &0 /\ m = &0` THENL
       [FIRST_X_ASSUM(CONJUNCTS_THEN SUBST_ALL_TAC) THEN
        FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th =
          `complex_member (vertical_bar A) (&0) (Abar l)`)) THEN
        FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th =
          `complex_member A (&0) x`)) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
        DISCH_THEN SUBST_ALL_TAC THEN
        FIRST_X_ASSUM(MP_TAC o check (fun th ->
          can (find_term ((=) `Abar [] = Abar []`)) (concl th))) THEN
        REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        RULE_ASSUM_TAC(REWRITE_RULE[INT_ADD_RID]) THEN
        FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
          concl th = `p:int = q`)) THEN
        FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
          concl th = `q:int = n`)) THEN
        SIMP_TAC[fa0; fa1; MAP_FRAG_CLAUSES;
          INT_ARITH `~(&0 - &1 = &0)`] THEN
        CONV_TAC FRAG_MODULE;
        ALL_TAC] THEN
      SUBGOAL_THEN
       `map_frag fa (n - &1) (map_frag dU n
          (tensor_frag q m (tensor_frag p s (frag_of b) (frag_of x))
             (frag_of (Abar l)))) = frag_0`
        SUBST1_TAC THENL
       [DISJ_CASES_THEN2 SUBST_ALL_TAC
         (X_CHOOSE_THEN `h:graded_generator` (X_CHOOSE_THEN
            `t:graded_generator list` SUBST_ALL_TAC))
         (ISPEC `l:graded_generator list` list_CASES) THENL
         [FIRST_X_ASSUM((fun th -> REWRITE_TAC[MP th (REFL `Abar []`)])
            o check (fun th -> is_imp(concl th) &&
              can (find_term ((=) `dU:linear_map`)) (concl th))) THEN
          REWRITE_TAC[MAP_FRAG_CLAUSES];
          ALL_TAC] THEN
        X_CHOOSE_THEN `d:int` (X_CHOOSE_THEN `a:generator`
          SUBST_ALL_TAC)
          (ISPEC `h:graded_generator`
             (CONJUNCT1(CONJUNCT2 generator_CASES))) THEN
        FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
          VERTICAL_BAR_CONS o check
          (fun th -> can (term_match [] `complex_member (vertical_bar A)
                            m (Abar (CONS (Deg d a) t))`)
                              (concl th))) THEN
        FIRST_X_ASSUM((fun th -> REWRITE_TAC[MATCH_MP th
          (REFL `Abar (CONS (Deg d a) t)`)]) o check (fun th ->
            is_forall(concl th) &&
            can (find_term ((=) `dU:linear_map`)) (concl th))) THEN
        REWRITE_TAC[MAP_FRAG_CMUL] THEN
        SUBGOAL_THEN `~(s + d = &0)` (fun th -> SIMP_TAC[fa0; th;
          FRAG_MODULE `frag_cmul c frag_0:generator
            frag = frag_0`]) THEN
        MAP_EVERY UNDISCH_TAC [`&1 <= d`; `&0 <= s`] THEN INT_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN
       `map_frag fa (n - &1) (tensor_frag (q - &1) m
          (tensor_frag p (s - &1) (frag_of b)
             (SND (complex_of A) s (frag_of x)))
          (frag_of (Abar l))) = frag_0`
        SUBST1_TAC THENL
       [ASM_CASES_TAC `s = &1 /\ m = &0` THENL
         [FIRST_X_ASSUM(CONJUNCTS_THEN SUBST_ALL_TAC) THEN
          MP_TAC(ISPECL [`A:chain_complex`; `frag_of (x:generator)`]
            DEGREE_ONE_CYCLES_CARRIER) THEN
          ASM_REWRITE_TAC[FRAG_OF_CARRIER] THEN
            DISCH_THEN SUBST1_TAC THEN
          REWRITE_TAC[TENSOR_FRAG_CLAUSES; MAP_FRAG_CLAUSES];
          MATCH_MP_TAC fa0 THEN
          UNDISCH_TAC `~(s = &1 /\ m = &0)` THEN INT_ARITH_TAC];
        ALL_TAC] THEN
      SUBGOAL_THEN `~(m - &1 = &0)` ASSUME_TAC THENL
       [UNDISCH_TAC `~(m = &1)` THEN INT_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[fa0; SND_COMPLEX_OF_CLAUSES] THEN
      CONV_TAC FRAG_MODULE;
      (* D g_a = g_a d *)
      MAP_EVERY X_GEN_TAC [`n:int`; `y:generator`] THEN DISCH_TAC THEN
      USE_THEN "dut" (MP_TAC o SPECL [`n:int`; `n:int`; `&0`; `n:int`;
        `&0`; `y:generator`; `e:generator`; `Abar []`]) THEN
      ANTS_TAC THENL
        [ASM_REWRITE_TAC[INT_ADD_RID]; DISCH_THEN SUBST1_TAC]
      THEN
      USE_THEN "dU" (MP_TAC o SPECL [`n:int`; `n:int`; `&0`; `n:int`;
        `&0`; `y:generator`; `e:generator`; `Abar []`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[INT_ADD_RID]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[] THEN
      DISCH_THEN SUBST1_TAC THEN
      ASM_REWRITE_TAC[TENSOR_FRAG_CLAUSES] THEN CONV_TAC FRAG_MODULE;
      (* D h_a + h_a D = 1 - g_a f_a *)
      SUBGOAL_THEN
       `!n t. complex_member UU n t
              ==> frag_add (SND (complex_of ut) (n + &1)
                             (map_frag ha n (frag_of t)))
                    (map_frag ha (n - &1)
                       (SND (complex_of ut) n (frag_of t))) =
                  frag_sub (frag_of t)
                    (tensor_frag n (&0)
                       (tensor_frag n (&0) (map_frag fa n (frag_of t))
                          (frag_of e))
                       (frag_of (Abar [])))`
        (LABEL_TAC "hgen") THENL
       [USE_THEN "gens" (MATCH_MP_TAC o BETA_RULE o SPEC
          `\n y. frag_add (SND (complex_of ut) (n + &1)
            (map_frag ha n y))
                   (map_frag ha (n - &1) (SND (complex_of ut) n y)) =
                 frag_sub y
                   (tensor_frag n (&0)
                      (tensor_frag n (&0) (map_frag fa n y) (frag_of e))
                      (frag_of (Abar [])))`) THEN
        REPEAT STRIP_TAC THEN
        USE_THEN "dut" (MP_TAC o SPECL [`n:int`; `q:int`;
          `m:int`; `p:int`;
          `s:int`; `b:generator`; `x:generator`; `u:generator`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
        USE_THEN "dU" (MP_TAC o SPECL [`n:int`; `q:int`;
          `m:int`; `p:int`;
          `s:int`; `b:generator`; `x:generator`; `u:generator`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
        CLASSIFYING_LEFT_PARTS_TAC THEN
        REWRITE_TAC[MAP_FRAG_CLAUSES] THEN
        ASM_CASES_TAC `s > &0` THENL
         [SUBGOAL_THEN `~(s = &0)` ASSUME_TAC THENL
           [UNDISCH_TAC `s > &0` THEN INT_ARITH_TAC; ALL_TAC] THEN
          SUBGOAL_THEN
           `complex_member (vertical_bar A) (&1 + s + m)
              (Abar (CONS (Deg s x) l))`
            ASSUME_TAC THENL
           [ONCE_REWRITE_TAC[INT_ARITH `&1 + s + m = s + &1 + m`] THEN
            MATCH_MP_TAC VERTICAL_BAR_CONS_MEMBER THEN
              ASM_REWRITE_TAC[] THEN
            UNDISCH_TAC `s > &0` THEN INT_ARITH_TAC;
            ALL_TAC] THEN
          SIMP_TAC([fa0; ha1; ASSUME `~(s = &0)`; ASSUME `s > &0`;
            SND_COMPLEX_OF_CLAUSES; bp1] @ tfl) THEN
          USE_THEN "dut" (MP_TAC o SPECL [`n + &1`; `p:int`;
            `&1 + s + m`;
            `p:int`; `&0`; `b:generator`; `e:generator`;
            `Abar (CONS (Deg s x) l)`]) THEN
          ANTS_TAC THENL
           [ASM_REWRITE_TAC[INT_ADD_RID] THEN
            MAP_EVERY UNDISCH_TAC [`q + m:int = n`;
              `p + s:int = q`] THEN
            INT_ARITH_TAC;
            DISCH_THEN SUBST1_TAC] THEN
          USE_THEN "dU" (MP_TAC o SPECL [`n + &1`; `p:int`;
            `&1 + s + m`;
            `p:int`; `&0`; `b:generator`; `e:generator`;
            `Abar (CONS (Deg s x) l)`]) THEN
          ANTS_TAC THENL
           [ASM_REWRITE_TAC[INT_ADD_RID] THEN
            MAP_EVERY UNDISCH_TAC [`q + m:int = n`;
              `p + s:int = q`] THEN
            INT_ARITH_TAC;
            DISCH_THEN(MP_TAC o SPECL [`s:int`; `x:generator`;
              `l:graded_generator list`] o CONJUNCT2) THEN
            REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC] THEN
          FIRST_ASSUM(MP_TAC o SPECL [`&1 + s + m`; `s:int`;
            `x:generator`;
            `l:graded_generator list`] o check (fun th ->
            can (find_term ((=) `bar_multiply`)) (concl th) &&
            can (find_term ((=) `BB:chain_complex`)) (concl th))) THEN
          DISCH_THEN(MP_TAC o CONJUNCT2) THEN
          REWRITE_TAC[ASSUME `complex_member (vertical_bar A)
            (&1 + s + m)
            (Abar (CONS (Deg s x) l))`] THEN
          DISCH_THEN SUBST1_TAC THEN
          FIRST_ASSUM(MP_TAC o SPECL [`s:int`;
            `frag_of (x:generator)`] o
            check (fun th -> can (find_term ((=) `mu:linear_map`))
              (concl th) && can (find_term ((=) `&0 + q`))
                (concl th))) THEN
          REWRITE_TAC[FRAG_OF_CARRIER; ASSUME `complex_member
            A s x`] THEN
          DISCH_THEN SUBST1_TAC THEN
          SUBGOAL_THEN
           `map_frag ha (n - &1) (tensor_frag (q - &1) m
              (tensor_frag p (s - &1) (frag_of b)
                 (SND (complex_of A) s (frag_of x)))
              (frag_of (Abar l))) =
            frag_cmul (sign_power p)
              (tensor_frag p (&1 + (s - &1) + m)
                 (tensor_frag p (&0) (frag_of b) (frag_of e))
                 (bar_prefix_frag (s - &1)
                    (SND (complex_of A) s (frag_of x))
                    (frag_of (Abar l))))`
            SUBST1_TAC THENL
           [ASM_CASES_TAC `s - &1 > &0` THENL
             [MATCH_MP_TAC ha1 THEN FIRST_ASSUM ACCEPT_TAC;
              SUBGOAL_THEN `s = &1` SUBST_ALL_TAC THENL
               [MAP_EVERY UNDISCH_TAC [`s > &0`; `~(s - &1 > &0)`] THEN
                INT_ARITH_TAC;
                ALL_TAC] THEN
              MP_TAC(ISPECL [`A:chain_complex`; `frag_of (x:generator)`]
                DEGREE_ONE_CYCLES_CARRIER) THEN
              ASM_REWRITE_TAC[FRAG_OF_CARRIER] THEN
                DISCH_THEN SUBST1_TAC
              THEN REWRITE_TAC(MAP_FRAG_CLAUSES :: tfl @ bpl) THEN
              CONV_TAC FRAG_MODULE];
            ALL_TAC] THEN
          ASM_REWRITE_TAC(tfl @ bpl) THEN
          DISJ_CASES_THEN2 SUBST_ALL_TAC
           (X_CHOOSE_THEN `h:graded_generator` (X_CHOOSE_THEN
              `t:graded_generator list` SUBST_ALL_TAC))
           (ISPEC `l:graded_generator list` list_CASES) THENL
           [FIRST_X_ASSUM((fun th -> REWRITE_TAC[MP th (REFL
             `Abar []`)])
              o check (fun th -> is_imp(concl th) &&
                can (find_term ((=) `dU:linear_map`)) (concl th))) THEN
            REWRITE_TAC(MAP_FRAG_CLAUSES ::
              BAR_MULTIPLY_CLAUSES :: tfl @
              bpl) THEN
            FIRST_X_ASSUM(MP_TAC o check (fun th ->
              concl th = `bar_word_degree [] = m`)) THEN
            REWRITE_TAC[BAR_WORD_DEGREE_CLAUSES] THEN
            DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
            REWRITE_TAC(ASSUME `SND (complex_of BB) (&0)
              (frag_of (Abar []))
              = frag_0` :: tfl @ bpl) THEN
            FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
              concl th = `p + s:int = q`)) THEN
            CLASSIFYING_LEFT_FINISH_TAC;
            X_CHOOSE_THEN `d:int` (X_CHOOSE_THEN `a:generator`
              SUBST_ALL_TAC) (ISPEC `h:graded_generator`
                (CONJUNCT1(CONJUNCT2 generator_CASES))) THEN
            FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP VERTICAL_BAR_CONS o
              check (fun th -> concl th = `complex_member
                (vertical_bar A)
                m (Abar (CONS (Deg d a) t))`)) THEN
            FIRST_X_ASSUM((fun th -> REWRITE_TAC[MATCH_MP th
              (REFL `Abar (CONS (Deg d a) t)`)]) o check (fun th ->
                is_forall(concl th) &&
                can (find_term ((=) `dU:linear_map`)) (concl th))) THEN
            SUBGOAL_THEN `s + d > &0` ASSUME_TAC THENL
             [MAP_EVERY UNDISCH_TAC [`&1 <= d`; `s > &0`] THEN
              INT_ARITH_TAC;
              ALL_TAC] THEN
            SIMP_TAC(ASSUME `s + d > &0` :: ha1 :: MAP_FRAG_CLAUSES ::
              BAR_MULTIPLY_CLAUSES :: tfl @ bpl) THEN
            FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
              concl th = `m = d + &1 + bar_word_degree t`)) THEN
            FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
              concl th = `p + s:int = q`)) THEN
            CLASSIFYING_LEFT_FINISH_TAC];
          SUBGOAL_THEN `s = &0` SUBST_ALL_TAC THENL
           [MAP_EVERY UNDISCH_TAC [`~(s > &0)`; `&0 <= s`] THEN
            INT_ARITH_TAC;
            ALL_TAC] THEN
          FIRST_X_ASSUM(MP_TAC o check (fun th ->
            concl th = `complex_member A (&0) x`)) THEN
          REWRITE_TAC[ASSUME `!x. complex_member A (&0) x
            <=> x = e`] THEN
          DISCH_THEN SUBST_ALL_TAC THEN
          SIMP_TAC([ha0; INT_ARITH `~(&0 > &0)`;
            INT_ARITH `~(&0 - &1 > &0)`; SND_COMPLEX_OF_CLAUSES;
            MAP_FRAG_CLAUSES] @ tfl) THEN
          FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
            concl th = `q + m:int = n`)) THEN
          FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
            concl th = `p + &0:int = q`)) THEN
          DISJ_CASES_THEN2 SUBST_ALL_TAC
           (X_CHOOSE_THEN `h:graded_generator` (X_CHOOSE_THEN
              `t:graded_generator list` SUBST_ALL_TAC))
           (ISPEC `l:graded_generator list` list_CASES) THENL
           [FIRST_X_ASSUM((fun th -> REWRITE_TAC[MP th (REFL
             `Abar []`)])
              o check (fun th -> is_imp(concl th) &&
                can (find_term ((=) `dU:linear_map`)) (concl th))) THEN
            FIRST_X_ASSUM(MP_TAC o check (fun th ->
              concl th = `bar_word_degree [] = m`)) THEN
            REWRITE_TAC[BAR_WORD_DEGREE_CLAUSES] THEN
            DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
            REWRITE_TAC([fa1; MAP_FRAG_CLAUSES;
              SND_COMPLEX_OF_CLAUSES] @
              tfl) THEN
            CLASSIFYING_LEFT_FINISH_TAC;
            X_CHOOSE_THEN `d:int` (X_CHOOSE_THEN `a:generator`
              SUBST_ALL_TAC) (ISPEC `h:graded_generator`
                (CONJUNCT1(CONJUNCT2 generator_CASES))) THEN
            FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP VERTICAL_BAR_CONS o
              check (fun th -> concl th = `complex_member
                (vertical_bar A)
                m (Abar (CONS (Deg d a) t))`)) THEN
            FIRST_X_ASSUM((fun th -> REWRITE_TAC[MATCH_MP th
              (REFL `Abar (CONS (Deg d a) t)`)]) o check (fun th ->
                is_forall(concl th) &&
                can (find_term ((=) `dU:linear_map`)) (concl th))) THEN
            FIRST_ASSUM(MP_TAC o SPECL [`d:int`;
              `frag_of (a:generator)`] o
              check (fun th -> can (find_term ((=) `mu:linear_map`))
                (concl th) && can (find_term ((=) `&0 + q`))
                  (concl th)))
            THEN
            REWRITE_TAC[ASSUME `frag_of a IN
              group_carrier (FST (complex_of A) d)`] THEN
            DISCH_THEN SUBST1_TAC THEN
            MP_TAC(MATCH_MP (ASSUME `!n w. complex_member
              (vertical_bar A) n w
                                 ==> &0 <= n /\ ~(n = &1)`)
              (ASSUME `complex_member (vertical_bar A)
                (bar_word_degree t)
                 (Abar t)`)) THEN
            STRIP_TAC THEN
            SUBGOAL_THEN `&0 + d > &0
              /\ ~(m = &0)` STRIP_ASSUME_TAC THENL
             [MAP_EVERY UNDISCH_TAC [`&1 <= d`;
               `&0 <= bar_word_degree t`;
                `m = d + &1 + bar_word_degree t`] THEN INT_ARITH_TAC;
              ALL_TAC] THEN
            SIMP_TAC([ASSUME `&0 + d > &0`;
              ASSUME `~(m = &0)`; ha1; fa0;
              MAP_FRAG_CLAUSES; SND_COMPLEX_OF_CLAUSES;
                bp1] @ tfl @ bpl)
            THEN
            FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
              concl th = `m = d + &1 + bar_word_degree t`)) THEN
            CLASSIFYING_LEFT_FINISH_TAC]];
        REPEAT STRIP_TAC THEN
        MP_TAC(ISPECL
         [`\x. frag_add (SND (complex_of ut) (n + &1) (map_frag ha n x))
                 (map_frag ha (n - &1) (SND (complex_of ut) n x))`;
          `\x. frag_sub x (tensor_frag n (&0)
                 (tensor_frag n (&0) (map_frag fa n x) (frag_of e))
                 (frag_of (Abar [])))`;
          `{g | complex_member UU n g}`; `x:generator frag`]
          FRAG_SUB_LINEAR_EQ) THEN
        BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN
        REWRITE_TAC(IN_ELIM_THM :: MAP_FRAG_CLAUSES ::
          SND_COMPLEX_OF_CLAUSES :: tfl) THEN
        REPEAT CONJ_TAC THENL
         [REPEAT GEN_TAC THEN CONV_TAC FRAG_MODULE;
          REPEAT GEN_TAC THEN CONV_TAC FRAG_MODULE;
          USE_THEN "hgen" (MATCH_ACCEPT_TAC o SPEC `n:int`);
          UNDISCH_TAC `x IN group_carrier (FST (complex_of UU) n)` THEN
          REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM]]];
      (* f_a h_a = 0 *)
      SUBGOAL_THEN
       `!n t. complex_member UU n t
              ==> map_frag fa (n + &1) (map_frag ha n (frag_of t)) =
                  frag_0`
        ASSUME_TAC THENL
       [USE_THEN "gens" (MATCH_MP_TAC o BETA_RULE o SPEC
          `\n y. map_frag fa (n + &1) (map_frag ha n y) = frag_0`) THEN
        REPEAT STRIP_TAC THEN CLASSIFYING_LEFT_PARTS_TAC THEN
        ASM_CASES_TAC `s > &0` THENL
         [SUBGOAL_THEN `~(&1 + s + m = &0)` ASSUME_TAC THENL
           [MAP_EVERY UNDISCH_TAC [`s > &0`; `&0 <= m`] THEN
            INT_ARITH_TAC;
            ALL_TAC] THEN
          ASM_SIMP_TAC[ha1; MAP_FRAG_CMUL; fa0] THEN
          CONV_TAC FRAG_MODULE;
          ASM_SIMP_TAC[ha0; MAP_FRAG_CLAUSES]];
        GEN_TAC THEN MATCH_MP_TAC COMPLEX_CARRIER_INDUCT THEN
        ASM_SIMP_TAC[MAP_FRAG_CLAUSES] THEN
        REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        CONV_TAC FRAG_MODULE];
      (* h_a g_a = 0 *)
      REPEAT STRIP_TAC THEN MATCH_MP_TAC ha0 THEN INT_ARITH_TAC;
      (* h_a h_a = 0 *)
      SUBGOAL_THEN
       `!n t. complex_member UU n t
              ==> map_frag ha (n + &1) (map_frag ha n (frag_of t)) =
                  frag_0`
        ASSUME_TAC THENL
       [USE_THEN "gens" (MATCH_MP_TAC o BETA_RULE o SPEC
          `\n y. map_frag ha (n + &1) (map_frag ha n y) = frag_0`) THEN
        REPEAT STRIP_TAC THEN CLASSIFYING_LEFT_PARTS_TAC THEN
        ASM_CASES_TAC `s > &0` THENL
         [ASM_SIMP_TAC[ha1; MAP_FRAG_CMUL; ha0; INT_ARITH `~(&0 > &0)`]
          THEN CONV_TAC FRAG_MODULE;
          ASM_SIMP_TAC[ha0; MAP_FRAG_CLAUSES]];
        GEN_TAC THEN MATCH_MP_TAC COMPLEX_CARRIER_INDUCT THEN
        ASM_SIMP_TAC[MAP_FRAG_CLAUSES] THEN
        REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        CONV_TAC FRAG_MODULE]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n x. complex_member ut n x
          ==> chain_of (differential hat n x) =
              frag_add (chain_of (differential ut n x))
                (chain_of (apply_map_generator Da n x))`
    ASSUME_TAC THENL
   [SUBGOAL_THEN `!n. map_frag dT n = map_frag dU n` ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["dT"; "dU"] THEN
      REWRITE_TAC[bar_twisting_perturbation; LET_DEF; LET_END_DEF;
        MAP_ON_GENERATORS_PARTS];
      ALL_TAC] THEN
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[GSYM SND_COMPLEX_OF_GENERATOR] THEN
    SUBGOAL_THEN `chain_of (apply_map_generator Da n x) =
                  map_frag Da n (frag_of x)` SUBST1_TAC THENL
     [REWRITE_TAC[map_frag; FRAG_EXTEND_OF]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP (ASSUME
     `!n t. complex_member ut n t ==>
          ?q m p s b x u.
            t = Tnpr (Deg q (Tnpr (Deg p b) (Deg s x))) (Deg m u) /\
            q + m = n /\ p + s = q /\ complex_member CW p b /\
            complex_member A s x
              /\ complex_member (vertical_bar A) m u`))
    THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`q:int`; `m:int`; `p:int`; `s:int`;
      `b:generator`; `y:generator`; `u:generator`] THEN
    STRIP_TAC THEN FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      lhs(concl th) = `x:generator`)) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
      concl th = `q + m:int = n`)) THEN
    REWRITE_TAC[GSYM(CONJUNCT1 TENSOR_FRAG_CLAUSES)] THEN
    USE_THEN "carr" (MP_TAC o SPECL [`q:int`; `m:int`; `p:int`; `s:int`;
      `b:generator`; `y:generator`; `u:generator`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MAP_EVERY (fun (l,
      t) -> USE_THEN l (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME t)]))
     ["put", `tensor_frag q m (tensor_frag p s (frag_of b) (frag_of y))
        (frag_of u) IN group_carrier (FST (complex_of UU) (q + m))`;
      "pht", `tensor_frag q m (tensor_frag p s (frag_of b) (frag_of y))
        (frag_of u) IN group_carrier (FST (complex_of UU)
          (q + m))`] THEN
    MAP_EVERY (fun (c,th) ->
      MP_TAC(ISPECL [c; `BB:chain_complex`; `q + m:int`;
        `q:int`; `m:int`; `tensor_frag p s (frag_of b) (frag_of y)`;
        `frag_of (u:generator)`] TENSOR_DIFFERENTIAL_AT) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
        USE_THEN "cars" (fun th -> REWRITE_TAC[th]) THEN
        FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[th] THEN DISCH_THEN SUBST1_TAC])
     [`M:chain_complex`, ASSUME `tensor_product M BB = UU`;
      `Mt:chain_complex`, ASSUME `tensor_product Mt BB = TU`] THEN
    USE_THEN "pmt" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME
      `tensor_frag p s (frag_of b) (frag_of y) IN
       group_carrier (FST (complex_of M) q)`)]) THEN
    FIRST_X_ASSUM((fun th -> REWRITE_TAC[MATCH_MP th (CONJ (ASSUME
      `tensor_frag p s (frag_of b) (frag_of y) IN
       group_carrier (FST (complex_of M) q)`) (ASSUME
      `frag_of u IN group_carrier (FST (complex_of BB) m)`))]) o check
      (fun th -> can (find_term ((=) `Da:linear_map`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[TENSOR_FRAG_CLAUSES] THEN CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  MATCH_MP_TAC VALID_SPECIAL_PERTURBATION_LEMMA_2 THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th =
      `valid_reduction (Rdct ut CW fa ga ha)`)) THEN
    REWRITE_TAC[valid_reduction] THEN STRIP_TAC THEN
    REWRITE_TAC[valid_perturbation] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [(* hat has the differential of the perturbed complex of ut and
         Delta_a, so that one is valid *)
      SUBGOAL_THEN
       `!n x. x IN group_carrier (FST (complex_of UU) n)
              ==> SND (complex_of (perturbed_complex ut Da)) n x =
                  SND (complex_of hat) n x`
        (LABEL_TAC "phd") THENL
       [REPEAT STRIP_TAC THEN
        SUBGOAL_THEN `x IN group_carrier (FST (complex_of ut) n)`
          ASSUME_TAC THENL
         [USE_THEN "cars" (fun th -> ASM_REWRITE_TAC[th]); ALL_TAC] THEN
        MP_TAC(ISPECL [`ut:chain_complex`; `hat:chain_complex`;
          `Da:linear_map`; `n:int`; `x:generator frag`]
          PERTURBED_DIFFERENTIAL) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
        MATCH_MP_TAC PERTURBED_DIFFERENTIAL THEN
        MP_TAC(ISPECL [`ut:chain_complex`; `Da:linear_map`]
          PERTURBED_COMPLEX_PARTS) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC VALID_PERTURBED_COMPLEX THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "cars" (fun th -> REWRITE_TAC[th]) THEN
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`hat:chain_complex`; `n:int`; `x:generator frag`]
        COMPLEX_DIFFERENTIAL_CARRIER) THEN
      USE_THEN "cars" (fun th -> REWRITE_TAC[th]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      USE_THEN "phd" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME
        `x IN group_carrier (FST (complex_of UU) n)`)] THEN
        REWRITE_TAC[MATCH_MP th (ASSUME
        `SND (complex_of hat) n x IN
         group_carrier (FST (complex_of UU) (n - &1))`)]) THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    (* the bound: Delta_a lowers the left left filtration by two and h_a
       keeps it *)
    SUBGOAL_THEN
     `!f k. (!n q m p s b x u.
               q + m = n /\ p + s = q /\ complex_member CW p b /\
               complex_member A s x
                 /\ complex_member (vertical_bar A) m u
               ==> map_frag f n (tensor_frag q m (tensor_frag p s
                     (frag_of b) (frag_of x)) (frag_of u)) IN
                   left_left_filtration (p + k))
            ==> !n j y. y IN group_carrier (FST (complex_of UU) n) /\
                        y IN left_left_filtration j
                        ==>
                          map_frag f n
                          y IN left_left_filtration (j + k)`
      (LABEL_TAC "llf") THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[map_frag] THEN
      MATCH_MP_TAC(el 4 (CONJUNCTS LEFT_LEFT_FILTRATION_CLOSED)) THEN
      X_GEN_TAC `t:generator` THEN DISCH_TAC THEN
      SUBGOAL_THEN `complex_member UU n t` ASSUME_TAC THENL
       [UNDISCH_TAC `y IN group_carrier (FST (complex_of UU) n)` THEN
        REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM; SUBSET] THEN
        DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `?q p b y r v. t = Tnpr (Deg q (Tnpr (Deg p b) y))
                      (Deg r v) /\ p <= j` MP_TAC THENL
       [UNDISCH_TAC `y IN left_left_filtration j` THEN
        REWRITE_TAC[left_left_filtration; IN_ELIM_THM] THEN
        DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o MATCH_MP (ASSUME
       `!n t. complex_member ut n t ==>
            ?q m p s b x u.
              t = Tnpr (Deg q (Tnpr (Deg p b) (Deg s x))) (Deg m u) /\
              q + m = n /\ p + s = q /\ complex_member CW p b /\
              complex_member A s x
                /\ complex_member (vertical_bar A) m u`) o
        REWRITE_RULE[GSYM(ASSUME `complex_member
          ut = complex_member UU`)])
      THEN
      REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`q:int`; `m:int`; `p:int`; `s:int`;
        `b:generator`; `x:generator`; `u:generator`] THEN
      STRIP_TAC THEN FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
        lhs(concl th) = `t:generator`)) THEN
      REWRITE_TAC[injectivity "generator";
        injectivity "graded_generator";
        LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`q1:int`; `p1:int`; `b1:generator`;
        `y1:graded_generator`; `r1:int`; `v1:generator`] THEN
      STRIP_TAC THEN
      FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
        concl th = `q + m:int = n`)) THEN
      REWRITE_TAC[GSYM MAP_FRAG_GENERATOR;
        GSYM(CONJUNCT1 TENSOR_FRAG_CLAUSES)] THEN
      MATCH_MP_TAC(el 3 (CONJUNCTS LEFT_LEFT_FILTRATION_CLOSED)) THEN
      EXISTS_TAC `p + k:int` THEN
      CONJ_TAC THENL
       [MAP_EVERY UNDISCH_TAC [`p:int = p1`; `p1:int <= j`] THEN
        INT_ARITH_TAC;
        ALL_TAC] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!n j y. y IN group_carrier (FST (complex_of UU) n) /\
              y IN left_left_filtration j
              ==> map_frag ha (n - &1) (map_frag Da n y) IN
                  left_left_filtration (j - &2) /\
                  map_frag ha (n - &1) (map_frag Da n y) IN
                  group_carrier (FST (complex_of UU) n)`
      ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `map_frag Da n y IN left_left_filtration (j + -- &2) /\
        map_frag Da n y IN group_carrier (FST (complex_of UU) (n - &1))`
        STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [USE_THEN "llf" (MP_TAC o SPECL [`Da:linear_map`;
           `-- &2`]) THEN
          MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p ==> q) ==> r`) THEN
          CONJ_TAC THENL
           [ALL_TAC; DISCH_THEN MATCH_MP_TAC THEN
             ASM_REWRITE_TAC[]] THEN
          REPEAT STRIP_TAC THEN
          USE_THEN "carr" (MP_TAC o SPECL [`q:int`; `m:int`; `p:int`;
            `s:int`; `b:generator`; `x:generator`; `u:generator`]) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
          FIRST_ASSUM((fun th -> REWRITE_TAC[MATCH_MP th (CONJ (ASSUME
            `tensor_frag p s (frag_of b) (frag_of x) IN
             group_carrier (FST (complex_of M) q)`) (ASSUME
            `frag_of u IN group_carrier (FST (complex_of BB) m)`))]) o
            check (fun th -> can (find_term ((=) `Da:linear_map`))
              (concl th) && is_forall(concl th))) THEN
          MATCH_MP_TAC TENSOR_FRAG_LEFT_LEFT_FILTRATION THEN
          REWRITE_TAC[INT_ARITH `p + -- &2 = p - &2`] THEN
          FIRST_X_ASSUM MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[TENSOR_FRAG_LEFT_FILTRATION];
          MP_TAC(ISPECL [`Da:linear_map`; `ut:chain_complex`;
            `ut:chain_complex`; `n:int`; `y:generator frag`]
            MAP_FRAG_CARRIER_ENDS) THEN
          USE_THEN "cars" (fun th -> ASM_REWRITE_TAC[th]) THEN
          REWRITE_TAC[INT_ARITH `n + -- &1 = n - &1`]];
        ALL_TAC] THEN
      CONJ_TAC THENL
       [REWRITE_TAC[INT_ARITH `j - &2 = (j + -- &2) + &0`] THEN
        USE_THEN "llf" (MP_TAC o SPECL [`ha:linear_map`; `&0`]) THEN
        MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p ==> q) ==> r`) THEN
        CONJ_TAC THENL
         [ALL_TAC; DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
        REPEAT STRIP_TAC THEN
        REWRITE_TAC[INT_ADD_RID] THEN
        ASM_CASES_TAC `s > &0` THEN ASM_SIMP_TAC[] THEN
        SIMP_TAC[LEFT_LEFT_FILTRATION_CLOSED;
          TENSOR_FRAG_LEFT_LEFT_FILTRATION;
            TENSOR_FRAG_LEFT_FILTRATION];
        MP_TAC(ISPECL [`ha:linear_map`; `ut:chain_complex`;
          `ut:chain_complex`; `n - &1`; `map_frag Da n y`]
          MAP_FRAG_CARRIER_ENDS) THEN
        USE_THEN "cars" (fun th -> ASM_REWRITE_TAC[th]) THEN
        REWRITE_TAC[INT_ARITH `n - &1 + &1 = n`]];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`n:int`; `t:generator`] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP (ASSUME
     `!n t. complex_member ut n t ==>
          ?q m p s b x u.
            t = Tnpr (Deg q (Tnpr (Deg p b) (Deg s x))) (Deg m u) /\
            q + m = n /\ p + s = q /\ complex_member CW p b /\
            complex_member A s x
              /\ complex_member (vertical_bar A) m u`) o
      REWRITE_RULE[GSYM(ASSUME `complex_member
        ut = complex_member UU`)])
    THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`q:int`; `m:int`; `p:int`; `s:int`;
      `b:generator`; `x:generator`; `u:generator`] THEN
    STRIP_TAC THEN FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      lhs(concl th) = `t:generator`)) THEN
    REWRITE_TAC[left_left_degree_bound] THEN CONV_TAC(TOP_DEPTH_CONV
      MATCH_CONV) THEN
    SUBGOAL_THEN `&0 <= p` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        concl th = `!p b. complex_member CW p b ==> &0 <= p`)) THEN
      EXISTS_TAC `b:generator` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ABBREV_TAC `y0 = frag_of (Tnpr (Deg q (Tnpr (Deg p b) (Deg s x)))
      (Deg m u))` THEN
    SUBGOAL_THEN
     `!k. ITER k (\y. map_frag ha (n - &1) (map_frag Da n y)) y0 IN
          group_carrier (FST (complex_of UU) n) /\
          ITER k (\y. map_frag ha (n - &1) (map_frag Da n y)) y0 IN
          left_left_filtration (p - &2 * &k)`
      ASSUME_TAC THENL
     [INDUCT_TAC THEN REWRITE_TAC[ITER] THENL
       [EXPAND_TAC "y0" THEN
        REWRITE_TAC[GSYM(CONJUNCT1 TENSOR_FRAG_CLAUSES)] THEN
        USE_THEN "carr" (MP_TAC o SPECL [`q:int`; `m:int`; `p:int`;
          `s:int`; `b:generator`; `x:generator`; `u:generator`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
        FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
          concl th = `q + m:int = n`)) THEN
        ASM_REWRITE_TAC[INT_MUL_RZERO; INT_SUB_RZERO] THEN
        REWRITE_TAC[CONJUNCT1 TENSOR_FRAG_CLAUSES] THEN
        REWRITE_TAC[left_left_filtration; IN_ELIM_THM; FRAG_SUPPORT_OF;
          IN_SING] THEN
        MESON_TAC[INT_LE_REFL];
        BETA_TAC THEN
        REWRITE_TAC[GSYM INT_OF_NUM_SUC; INT_ARITH
          `p - &2 * (k + &1) = (p - &2 * k) - &2`] THEN
        FIRST_ASSUM(MP_TAC o SPECL [`n:int`; `p - &2 * &k`;
          `ITER k (\y. map_frag ha (n - &1) (map_frag Da n y)) y0`] o
          check (fun th -> can (find_term ((=) `j - &2`))
            (concl th))) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]];
      ALL_TAC] THEN
    MATCH_MP_TAC LEFT_LEFT_FILTRATION_NEGATIVE THEN
    MAP_EVERY EXISTS_TAC [`CW:chain_complex`; `A:chain_complex`;
      `BB:chain_complex`; `n:int`;
      `p - &2 * &(num_of_int (p + &1))`] THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_ARITH
      `&0 <= p ==> &0 <= p + &1 /\ p - &2 * (p + &1) < &0`] THEN
    MAP_EVERY EXPAND_TAC ["UU"; "M"] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* f_a Delta_a = 0: the right factors of dl (b (x) x) have a positive
     degree, as dl lowers the left filtration by two *)
  SUBGOAL_THEN
   `!n t. complex_member UU n t
          ==> map_frag fa (n - &1) (map_frag Da n (frag_of t)) = frag_0`
    ASSUME_TAC THENL
   [ALL_TAC;
    GEN_TAC THEN MATCH_MP_TAC COMPLEX_CARRIER_INDUCT THEN
    ASM_SIMP_TAC[MAP_FRAG_CLAUSES] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC FRAG_MODULE] THEN
  USE_THEN "gens" (MATCH_MP_TAC o BETA_RULE o SPEC
    `\n x. map_frag fa (n - &1) (map_frag Da n x) = frag_0`) THEN
  REPEAT STRIP_TAC THEN
  USE_THEN "carr" (MP_TAC o SPECL [`q:int`; `m:int`; `p:int`; `s:int`;
    `b:generator`; `x:generator`; `u:generator`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_X_ASSUM((fun th -> REWRITE_TAC[MATCH_MP th (CONJ (ASSUME
    `tensor_frag p s (frag_of b) (frag_of x) IN
     group_carrier (FST (complex_of M) q)`) (ASSUME
    `frag_of u IN group_carrier (FST (complex_of BB) m)`))]) o check
    (fun th -> can (find_term ((=) `Da:linear_map`)) (concl th))) THEN
  ABBREV_TAC `Y = map_frag dl q (tensor_frag p s (frag_of b)
    (frag_of x))`
  THEN
  SUBGOAL_THEN `Y IN group_carrier (FST (complex_of M) (q - &1)) /\
                Y IN left_filtration (p - &2)`
    STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Y" THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`dl:linear_map`; `M:chain_complex`;
       `M:chain_complex`;
        `q:int`; `tensor_frag p s (frag_of b) (frag_of x)`]
        MAP_FRAG_CARRIER_ENDS) THEN
      ASM_REWRITE_TAC[INT_ARITH `q + -- &1 = q - &1`];
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[TENSOR_FRAG_LEFT_FILTRATION]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN frag_support Y
        ==> map_frag fa (n - &1) (tensor_frag (q - &1) m (frag_of a)
              (frag_of u)) = frag_0`
    ASSUME_TAC THENL
   [X_GEN_TAC `a:generator` THEN DISCH_TAC THEN
    SUBGOAL_THEN `complex_member M (q - &1) a` MP_TAC THENL
     [UNDISCH_TAC `Y IN group_carrier (FST (complex_of M)
       (q - &1))` THEN
      REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM; SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    UNDISCH_TAC `Y IN left_filtration (p - &2)` THEN
    REWRITE_TAC[left_filtration; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `a:generator`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "M" THEN
    REWRITE_TAC[TENSOR_PRODUCT_CLAUSES] THEN STRIP_TAC THEN
    REWRITE_TAC[GSYM(CONJUNCT1 TENSOR_FRAG_CLAUSES)] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`s:int`;
      `x:generator`] o check (fun th ->
      can (find_term ((=) `A:chain_complex`)) (concl th) &&
      can (find_term ((=) `&0 <= s`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC [`p' <= p - &2`; `p' + q' = q - &1`;
      `p + s:int = q`] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  FRAG_ZERO_IN_TAC `Y:generator frag` [MAP_FRAG_CLAUSES;
    TENSOR_FRAG_CLAUSES] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* f_b of classifying_space is 0 on a tensor whose left degree is not
   0 *)
let CLASSIFYING_RIGHT_F_TENSOR = prove
 (`!s t n k q u v.
     ~(k = &0)
     ==> map_frag
           (map_on_generators s t (&0)
              (\n t.
                 match t with
                   Tnpr (Deg p z) (Deg q v) ->
                     if p = &0 then generator_combination n v
                     else zero_combination n
                 | _ -> zero_combination n))
           n (tensor_frag k q u v) = frag_0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[MAP_ON_GENERATORS_PARTS] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
    [CONJUNCT1 TENSOR_FRAG_GENERATORS] THEN
  REWRITE_TAC[FRAG_EXTEND_FRAG_EXTEND] THEN
  MATCH_MP_TAC FRAG_EXTEND_EQ_0 THEN X_GEN_TAC `a:generator` THEN
  DISCH_TAC THEN BETA_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
    [CONJUNCT2 TENSOR_FRAG_GENERATORS] THEN
  REWRITE_TAC[FRAG_EXTEND_FRAG_EXTEND; TENSOR_FRAG_CLAUSES;
    FRAG_EXTEND_OF] THEN
  MATCH_MP_TAC FRAG_EXTEND_EQ_0 THEN X_GEN_TAC `b:generator` THEN
  DISCH_TAC THEN BETA_TAC THEN CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  REWRITE_TAC[injectivity "generator";
    injectivity "graded_generator"] THEN
  CONV_TAC(TOP_DEPTH_CONV UNWIND_CONV) THEN
  ASM_REWRITE_TAC[EXISTS_UNIQUE_REFL; SELECT_REFL; COMBINATION_ZERO]);;

(* a chain in a negative filtration by the length of the words is 0 *)
let BAR_LENGTH_FILTRATION_NEGATIVE = prove
 (`!k x. k < &0 /\ x IN bar_length_filtration k ==> x = frag_0`,
  REWRITE_TAC[bar_length_filtration; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM FRAG_SUPPORT_EQ_EMPTY] THEN
  REWRITE_TAC[EXTENSION; NOT_IN_EMPTY] THEN X_GEN_TAC `t:generator` THEN
  DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `t:generator`) THEN
  ASM_REWRITE_TAC[NOT_EXISTS_THM] THEN REPEAT GEN_TAC THEN
  MP_TAC(SPEC `LENGTH (l:graded_generator list)` INT_POS) THEN
  ASM_ARITH_TAC);;

(* a tensor with a word of at most k letters on the right lies in the
   filtration k *)
let TENSOR_FRAG_BAR_LENGTH = prove
 (`!p q u l k. &(LENGTH l) <= k
               ==> tensor_frag p q u (frag_of (Abar l)) IN
                   bar_length_filtration k`,
  REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[CONJUNCT1 TENSOR_FRAG_GENERATORS] THEN
  REWRITE_TAC[TENSOR_FRAG_CLAUSES] THEN
  MATCH_MP_TAC(last(CONJUNCTS BAR_LENGTH_FILTRATION_CLOSED)) THEN
  REWRITE_TAC[bar_length_filtration; IN_ELIM_THM; FRAG_SUPPORT_OF;
    IN_SING] THEN
  ASM_MESON_TAC[]);;

(* a map that lowers the filtration by the length of the words by one
   is nilpotent: (Lemma "The right reduction", the bound) *)
let BAR_LENGTH_FILTRATION_ITER = prove
 (`!U c n.
     (!k y. y IN group_carrier (FST (complex_of c) n) /\
            y IN bar_length_filtration k
            ==> U y IN group_carrier (FST (complex_of c) n) /\
                U y IN bar_length_filtration (k - &1)) /\
     (!y. y IN group_carrier (FST (complex_of c) n) /\
          y IN bar_length_filtration (&0)
          ==> U y = frag_0)
     ==> !m y. y IN group_carrier (FST (complex_of c) n) /\
               y IN bar_length_filtration (&m)
               ==> ITER (SUC m) U y = frag_0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[ITER_ALT] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[CONJUNCT2 ITER_ALT] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  SUBGOAL_THEN `&m:int = &(SUC m) - &1` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN INT_ARITH_TAC;
    ASM_MESON_TAC[]]);;

(* the map f of special_perturbation_lemma_2 is f with a new source *)
let SPECIAL_PERTURBATION_LEMMA_2_F = prove
 (`!c d f g h p new_c.
     reduction_f (special_perturbation_lemma_2 (Rdct c d f g h) p new_c)
     = retarget_map f new_c d`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPEC `p:perturbation` (cases "perturbation")) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`dl:linear_map`; `b:int->generator->int`] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[special_perturbation_lemma_2] THEN
  TRY(CONV_TAC(MATCH_ON_CONSTANTS_CONV ["Rdct"])) THEN
  TRY(CONV_TAC(MATCH_ON_CONSTANTS_CONV ["Pert"])) THEN
  COND_CASES_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF; reduction_f]);;

(* a map with a new source and target acts in the same way *)
let APPLY_MAP_GENERATOR_RETARGET = prove
 (`!m s t. apply_map_generator (retarget_map m s t) =
           apply_map_generator m`,
  MATCH_MP_TAC linear_map_INDUCT THEN
  REWRITE_TAC[retarget_map; apply_map_generator; FUN_EQ_THM]);;

(* identities on the carrier of a tensor product: for 0, for differences
   and on the tensors of two generators *)
let TENSOR_GENERATOR_INDUCT = prove
 (`!c d n P.
     P frag_0 /\ (!x y. P x /\ P y ==> P (frag_sub x y)) /\
     (!p q a b. p + q = n /\ complex_member c p a /\
                complex_member d q b
                ==> P (tensor_frag p q (frag_of a) (frag_of b)))
     ==> !x. x IN group_carrier
                (FST (complex_of (tensor_product c d)) n)
             ==> P x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC COMPLEX_CARRIER_INDUCT THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `t:generator` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP (CONJUNCT1(CONJUNCT2
    TENSOR_PRODUCT_CLAUSES))) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`p:int`; `q:int`; `a:generator`;
    `b:generator`] THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[TENSOR_PRODUCT_CLAUSES]) THEN
  REWRITE_TAC[GSYM(CONJUNCT1 TENSOR_FRAG_CLAUSES)] THEN
  ASM_MESON_TAC[]);;

(* the generators of the bar construction are the words *)
let BAR_COMPLEX_MEMBER = prove
 (`!alg. complex_member (bar alg) =
         complex_member (vertical_bar (algebra_complex alg))`,
  REWRITE_TAC[bar; bar_of_vertical; PERTURBED_COMPLEX_PARTS]);;

(* the first part of the proof of Lemma "The right reduction":
   (f_b, g_b, h_b) is a valid reduction from tu = M_t (x) Bar to Bar *)
let CLASSIFYING_RIGHT_BASE = prove
 (`!g r dl bb tu fb gb hb.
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
           (Rdct tu (bar (simplicial_group_algebra g
                       (chains (group_simplicial_set g)))) fb gb hb)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (* Lemma "Low degrees" and Theorem "The contraction" (d) *)
  MP_TAC(SPECL [`g:simplicial_group`; `r:reduction`; `dl:linear_map`;
    `bb:int->generator->int`] LOW_DEGREES) THEN
  MP_TAC(SPECL [`g:simplicial_group`; `r:reduction`; `dl:linear_map`;
    `bb:int->generator->int`] TENSOR_CONTRACTION) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  (* Theorem "Brown": r is a valid reduction *)
  SUBGOAL_THEN `valid_complex (reduction_bottom r)` ASSUME_TAC THENL
   [MP_TAC(SPEC `g:simplicial_group` UNIVERSAL_TWISTING) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    SUBGOAL_THEN
     `twisting_base (universal_twisting g
       (classifying_simplicial_set g)) =
      classifying_simplicial_set g /\
      twisting_group (universal_twisting g
        (classifying_simplicial_set g)) = g`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[universal_twisting; twisting_base; twisting_group];
      ALL_TAC] THEN
    MP_TAC(SPEC `universal_twisting g (classifying_simplicial_set g)`
      VALID_TWISTED_EILENBERG_ZILBER) THEN
    ASM_REWRITE_TAC[PAIR_EQ; injectivity "perturbation"] THEN
    MESON_TAC[VALID_REDUCTION_COMPLEXES];
    ALL_TAC] THEN
  ABBREV_TAC `N = reduction_bottom r` THEN
  MP_TAC(SPEC `g:simplicial_group` VALID_SIMPLICIAL_GROUP_ALGEBRA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ABBREV_TAC `alg = simplicial_group_algebra g
    (chains (group_simplicial_set g))` THEN
  SUBGOAL_THEN `algebra_complex alg = chains (group_simplicial_set g)`
  ASSUME_TAC THENL
   [EXPAND_TAC "alg" THEN
    REWRITE_TAC[simplicial_group_algebra; LET_DEF; LET_END_DEF;
      algebra_complex];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `valid_complex (bar alg) /\
    (!n x. complex_member (bar alg) n x ==> &0 <= n)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[VALID_BAR] THEN
    REWRITE_TAC[bar; bar_of_vertical; PERTURBED_COMPLEX_PARTS] THEN
    MP_TAC(SPEC `algebra_complex alg` BAR_WORDS_MEMBERS) THEN
    MP_TAC(SPEC `alg:algebra` VALID_ALGEBRA_FACTS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `B = bar alg` THEN
  ABBREV_TAC `X = compose_maps_memoized (reduction_f r)
    (compose_maps (universal_contraction g (reduction_top r))
       (reduction_g r))` THEN
  ABBREV_TAC `u0 = Tnpr (Deg (&0) (Gmsm (Gbar [])))
    (Deg (&0) (Gmsm (base_point (group_simplicial_set g))))` THEN
  ABBREV_TAC `fm = map_on_generators (tensor_product N B) B (&0)
    (\n t. match t with
             Tnpr (Deg p z) (Deg q v) ->
               if p = &0 then generator_combination n v
               else zero_combination n
           | _ -> zero_combination n)` THEN
  ABBREV_TAC `gm = map_on_generators B (tensor_product N B) (&0)
    (\n v. generator_combination n (Tnpr (Deg (&0) u0) (Deg n v)))` THEN
  ABBREV_TAC `hm = tensor_maps (tensor_product N B) (tensor_product N B)
    X (identity_map B)` THEN
  (* f_b, g_b and h_b on tensors *)
  SUBGOAL_THEN
   `!n k q u v. ~(k = &0)
                ==> map_frag fm n (tensor_frag k q u v) = frag_0`
  (LABEL_TAC "fz") THENL
   [EXPAND_TAC "fm" THEN REWRITE_TAC[CLASSIFYING_RIGHT_F_TENSOR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n q v. map_frag fm n (tensor_frag (&0) q (frag_of u0) v) = v`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN EXPAND_TAC "fm" THEN
    REWRITE_TAC[MAP_ON_GENERATORS_PARTS] THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
      [CONJUNCT2 TENSOR_FRAG_GENERATORS] THEN
    REWRITE_TAC[FRAG_EXTEND_FRAG_EXTEND; TENSOR_FRAG_CLAUSES;
      FRAG_EXTEND_OF] THEN
    CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
    REWRITE_TAC[injectivity "generator";
      injectivity "graded_generator"] THEN
    CONV_TAC(TOP_DEPTH_CONV UNWIND_CONV) THEN
    REWRITE_TAC[EXISTS_UNIQUE_REFL; SELECT_REFL;
      CHAIN_OF_GENERATOR_COMBINATION] THEN
    REWRITE_TAC[ETA_AX; GSYM FRAG_EXPANSION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n w. map_frag gm n w = tensor_frag (&0) n (frag_of u0) w`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN EXPAND_TAC "gm" THEN
    REWRITE_TAC[MAP_ON_GENERATORS_PARTS;
      CHAIN_OF_GENERATOR_COMBINATION] THEN
    REWRITE_TAC[GSYM(CONJUNCT1 TENSOR_FRAG_CLAUSES)] THEN
    REWRITE_TAC[GSYM(CONJUNCT2 TENSOR_FRAG_GENERATORS)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n p q u v.
      u IN group_carrier (FST (complex_of N) p) /\
      v IN group_carrier (FST (complex_of B) q)
      ==> map_frag hm n (tensor_frag p q u v) =
          tensor_frag (p + &1) q (map_frag X p u) v`
  (LABEL_TAC "hv") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN EXPAND_TAC "hm" THEN
    MP_TAC(ISPECL [`tensor_product N B`; `tensor_product N B`;
      `X:linear_map`; `identity_map B`; `n:int`; `p:int`; `q:int`;
      `u:generator frag`; `v:generator frag`] TENSOR_MAPS_FRAG) THEN
    ASM_REWRITE_TAC[VALID_IDENTITY_MAP; MAP_FRAG_IDENTITY_MAP] THEN
    REWRITE_TAC[INT_MUL_LZERO; INT_ADD_RID; SIGN_POWER_VALUES] THEN
    DISCH_THEN SUBST1_TAC THEN CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  (* facts about M_t, Bar and chi' *)
  SUBGOAL_THEN
   `(!n x. complex_member N n x ==> &0 <= n) /\
    (!x. complex_member N (&0) x <=> x = u0) /\
    degree_one_cycles N`
  STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `complex_member N = complex_member
    (tensor_product (chains (classifying_simplicial_set g))
       (chains (group_simplicial_set g)))` THEN
  DISCH_THEN(K ALL_TAC) THEN
  ASSUME_TAC FRAG_OF_CARRIER THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier (FST (complex_of N) (&0))
        ==> SND (complex_of N) (&0) x = frag_0`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CARRIER_NEGATIVE_DEGREE THEN
    EXISTS_TAC `N:chain_complex` THEN EXISTS_TAC `&0 - &1` THEN
    ASM_SIMP_TAC[DIFFERENTIAL_IN_CARRIER] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; INT_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. complex_member N (&1) g
        ==> SND (complex_of N) (&1) (frag_of g) = frag_0`
  ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[degree_one_cycles]) THEN
    ASM_SIMP_TAC[SND_COMPLEX_OF_GENERATOR];
    ALL_TAC] THEN
  SUBGOAL_THEN `valid_complex (tensor_product N B)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[VALID_TENSOR_PRODUCT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!p q a b. complex_member N p a /\ complex_member B q b
              ==> SND (complex_of (tensor_product N B)) (p + q)
                    (tensor_frag p q (frag_of a) (frag_of b)) =
                  frag_add
                    (tensor_frag (p - &1) q
                       (SND (complex_of N) p (frag_of a)) (frag_of b))
                    (frag_cmul (sign_power p)
                       (tensor_frag p (q - &1) (frag_of a)
                          (SND (complex_of B) q (frag_of b))))`
  (LABEL_TAC "tdiff") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC TENSOR_DIFFERENTIAL_AT THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the maps, their sources, targets and degrees *)
  SUBGOAL_THEN
   `map_source fm = tensor_product N B /\ map_target fm = B /\
    map_degree fm = &0 /\
    map_source gm = B /\ map_target gm = tensor_product N B /\
    map_degree gm = &0`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["fm"; "gm"] THEN
    REWRITE_TAC[MAP_ON_GENERATORS_PARTS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `valid_map hm /\ map_source hm = tensor_product N B /\
    map_target hm = tensor_product N B /\ map_degree hm = &1`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "hm" THEN
    MP_TAC(ISPECL [`tensor_product N B`; `tensor_product N B`;
      `X:linear_map`; `identity_map B`] VALID_TENSOR_MAPS) THEN
    ASM_REWRITE_TAC[VALID_IDENTITY_MAP; MAP_FRAG_IDENTITY_MAP] THEN
    SIMP_TAC[INT_ADD_RID];
    ALL_TAC] THEN
  REWRITE_TAC[valid_reduction] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!p x. x IN group_carrier (FST (complex_of N) p) /\ &1 <= p
          ==> frag_add (SND (complex_of N) (p + &1) (map_frag X p x))
                (map_frag X (p - &1) (SND (complex_of N) p x)) = x`
  (LABEL_TAC "chi1") THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!p q a b. complex_member N p a /\ complex_member B q b
              ==> frag_of a IN group_carrier (FST (complex_of N) p) /\
                  frag_of b IN group_carrier (FST (complex_of B) q) /\
                  map_frag X p (frag_of a) IN
                  group_carrier (FST (complex_of N) (p + &1)) /\
                  SND (complex_of N) p (frag_of a) IN
                  group_carrier (FST (complex_of N) (p - &1)) /\
                  SND (complex_of B) q (frag_of b) IN
                  group_carrier (FST (complex_of B) (q - &1)) /\
                  &0 <= p`
  (LABEL_TAC "car") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`X:linear_map`; `p:int`; `frag_of (a:generator)`]
        MAP_FRAG_IN_CARRIER) THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC DIFFERENTIAL_IN_CARRIER THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC DIFFERENTIAL_IN_CARRIER THEN ASM_REWRITE_TAC[];
      ASM_MESON_TAC[]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [(* f_b is a chain map *)
    REWRITE_TAC[VALID_CHAIN_MAP_ALT] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [EXPAND_TAC "fm" THEN MATCH_MP_TAC VALID_MAP_ON_GENERATORS THEN
      MAP_EVERY X_GEN_TAC [`n:int`; `t:generator`] THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP (CONJUNCT1(CONJUNCT2
        TENSOR_PRODUCT_CLAUSES))) THEN
      REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`p:int`; `q:int`; `a:generator`;
        `b:generator`] THEN
      DISCH_THEN SUBST_ALL_TAC THEN
      RULE_ASSUM_TAC(REWRITE_RULE[TENSOR_PRODUCT_CLAUSES]) THEN
      CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
      REWRITE_TAC[injectivity "generator";
        injectivity "graded_generator"] THEN
      CONV_TAC(TOP_DEPTH_CONV UNWIND_CONV) THEN
      REWRITE_TAC[EXISTS_UNIQUE_REFL; SELECT_REFL; INT_ADD_RID] THEN
      COND_CASES_TAC THEN REWRITE_TAC[COMBINATION_ZERO] THEN
      MATCH_MP_TAC(MESON[COMBINATION_GENERATOR]
        `!m n g. m n g
                 ==> combination_in m n (generator_combination
                   n g)`) THEN
      ASM_MESON_TAC[INT_ADD_LID];
      ALL_TAC] THEN
    GEN_TAC THEN MATCH_MP_TAC TENSOR_GENERATOR_INDUCT THEN
    BETA_TAC THEN
    REWRITE_TAC[MAP_FRAG_ADDITIVE; COMPLEX_DIFFERENTIAL_ADDITIVE;
      CONJUNCT2 TENSOR_FRAG_CLAUSES] THEN
    REPEAT CONJ_TAC THEN
    TRY(REPEAT GEN_TAC THEN CONV_TAC FRAG_MODULE THEN NO_TAC) THEN
    MAP_EVERY X_GEN_TAC [`p:int`; `q:int`; `a:generator`;
      `b:generator`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) STRIP_ASSUME_TAC) THEN
    USE_THEN "car" (MP_TAC o SPECL [`p:int`; `q:int`; `a:generator`;
      `b:generator`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "tdiff" (MP_TAC o SPECL [`p:int`; `q:int`; `a:generator`;
      `b:generator`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[MAP_FRAG_ADDITIVE; MAP_FRAG_FRAG_EXTEND] THEN
    ASM_CASES_TAC `p = &0` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      SUBGOAL_THEN `a:generator = u0` SUBST_ALL_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[CONJUNCT2 TENSOR_FRAG_CLAUSES; MAP_FRAG_ADDITIVE;
        SIGN_POWER_VALUES; INT_ADD_LID] THEN
      CONV_TAC FRAG_MODULE;
      ALL_TAC] THEN
    USE_THEN "fz" (fun th -> ASM_SIMP_TAC[th]) THEN
    REWRITE_TAC[COMPLEX_DIFFERENTIAL_ADDITIVE] THEN
    ASM_CASES_TAC `p = &1` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      ASM_SIMP_TAC[CONJUNCT2 TENSOR_FRAG_CLAUSES;
        MAP_FRAG_ADDITIVE] THEN
      CONV_TAC FRAG_MODULE;
      ALL_TAC] THEN
    USE_THEN "fz" (fun th -> ASM_SIMP_TAC[th;
      INT_ARITH `~(p = &1) ==> ~(p - &1 = &0)`]) THEN
    CONV_TAC FRAG_MODULE;
    (* g_b is a chain map *)
    REWRITE_TAC[VALID_CHAIN_MAP_ALT] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [EXPAND_TAC "gm" THEN MATCH_MP_TAC VALID_MAP_ON_GENERATORS THEN
      REPEAT STRIP_TAC THEN REWRITE_TAC[INT_ADD_RID] THEN
      MATCH_MP_TAC(MESON[COMBINATION_GENERATOR]
        `!m n g. m n g
                 ==> combination_in m n (generator_combination
                   n g)`) THEN
      ASM_REWRITE_TAC[TENSOR_PRODUCT_CLAUSES; INT_ADD_LID];
      ALL_TAC] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`N:chain_complex`; `B:chain_complex`; `n:int`;
      `&0`; `n:int`; `frag_of (u0:generator)`; `x:generator frag`]
      TENSOR_DIFFERENTIAL_AT) THEN
    ASM_REWRITE_TAC[INT_ADD_LID] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[CONJUNCT2 TENSOR_FRAG_CLAUSES; SIGN_POWER_VALUES] THEN
    CONV_TAC FRAG_MODULE;
    (* D h_b + h_b D = 1 - g_b f_b *)
    GEN_TAC THEN MATCH_MP_TAC TENSOR_GENERATOR_INDUCT THEN
    BETA_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[MAP_FRAG_ADDITIVE; COMPLEX_DIFFERENTIAL_ADDITIVE;
      CONJUNCT2 TENSOR_FRAG_CLAUSES] THEN
    REPEAT CONJ_TAC THEN
    TRY(REPEAT GEN_TAC THEN CONV_TAC FRAG_MODULE THEN NO_TAC) THEN
    MAP_EVERY X_GEN_TAC [`p:int`; `q:int`; `a:generator`;
      `b:generator`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) STRIP_ASSUME_TAC) THEN
    USE_THEN "car" (MP_TAC o SPECL [`p:int`; `q:int`; `a:generator`;
      `b:generator`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "tdiff" (MP_TAC o SPECL [`p:int`; `q:int`; `a:generator`;
      `b:generator`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "hv" (MP_TAC o SPECL [`p + q:int`; `p:int`; `q:int`;
      `frag_of (a:generator)`; `frag_of (b:generator)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`N:chain_complex`; `B:chain_complex`;
      `(p + q) + &1`; `p + &1`; `q:int`; `map_frag X p (frag_of a)`;
      `frag_of (b:generator)`] TENSOR_DIFFERENTIAL_AT) THEN
    ASM_REWRITE_TAC[INT_ARITH `(p + &1) + q = (p + q) + &1`] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[MAP_FRAG_ADDITIVE; MAP_FRAG_FRAG_EXTEND] THEN
    USE_THEN "hv" (fun th -> ASM_SIMP_TAC[th]) THEN
    REWRITE_TAC[INT_ARITH `(p + &1) - &1 = p /\ (p - &1) + &1 = p`;
      SIGN_POWER_ADD; SIGN_POWER_VALUES] THEN
    ASM_CASES_TAC `p = &0` THENL
     [ASM_SIMP_TAC[CONJUNCT2 TENSOR_FRAG_CLAUSES; MAP_FRAG_ADDITIVE;
        COMPLEX_DIFFERENTIAL_ADDITIVE] THEN
      FIRST_X_ASSUM SUBST_ALL_TAC THEN
      SUBGOAL_THEN `a:generator = u0` SUBST_ALL_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[CONJUNCT2 TENSOR_FRAG_CLAUSES; MAP_FRAG_ADDITIVE;
        INT_ADD_LID] THEN
      CONV_TAC FRAG_MODULE;
      ALL_TAC] THEN
    USE_THEN "fz" (fun th -> ASM_SIMP_TAC[th]) THEN
    USE_THEN "chi1" (MP_TAC o SPECL [`p:int`;
      `frag_of (a:generator)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o C AP_THM `frag_of (b:generator)` o
      AP_TERM `tensor_frag (p:int) (q:int)`) THEN
    REWRITE_TAC[CONJUNCT2 TENSOR_FRAG_CLAUSES] THEN
      CONV_TAC FRAG_MODULE;
    (* f_b h_b = 0 *)
    GEN_TAC THEN MATCH_MP_TAC TENSOR_GENERATOR_INDUCT THEN
    BETA_TAC THEN
    REWRITE_TAC[MAP_FRAG_ADDITIVE] THEN
    REPEAT CONJ_TAC THEN
    TRY(REPEAT GEN_TAC THEN CONV_TAC FRAG_MODULE THEN NO_TAC) THEN
    MAP_EVERY X_GEN_TAC [`p:int`; `q:int`; `a:generator`;
      `b:generator`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) STRIP_ASSUME_TAC) THEN
    USE_THEN "car" (MP_TAC o SPECL [`p:int`; `q:int`; `a:generator`;
      `b:generator`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "hv" (fun th -> ASM_SIMP_TAC[th]) THEN
    USE_THEN "fz" MATCH_MP_TAC THEN ASM_ARITH_TAC;
    (* h_b g_b = 0 *)
    REPEAT STRIP_TAC THEN
    USE_THEN "hv" (fun th -> ASM_SIMP_TAC[th]) THEN
    ASM_SIMP_TAC[CONJUNCT2 TENSOR_FRAG_CLAUSES];
    (* h_b h_b = 0 *)
    GEN_TAC THEN MATCH_MP_TAC TENSOR_GENERATOR_INDUCT THEN
    BETA_TAC THEN
    REWRITE_TAC[MAP_FRAG_ADDITIVE] THEN
    REPEAT CONJ_TAC THEN
    TRY(REPEAT GEN_TAC THEN CONV_TAC FRAG_MODULE THEN NO_TAC) THEN
    MAP_EVERY X_GEN_TAC [`p:int`; `q:int`; `a:generator`;
      `b:generator`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) STRIP_ASSUME_TAC) THEN
    USE_THEN "car" (MP_TAC o SPECL [`p:int`; `q:int`; `a:generator`;
      `b:generator`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "hv" (fun th -> ASM_SIMP_TAC[th]) THEN
    ASM_SIMP_TAC[CONJUNCT2 TENSOR_FRAG_CLAUSES]]);;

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
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (* the reduction (f_b, g_b, h_b) *)
  MP_TAC(SPECL [`g:simplicial_group`; `r:reduction`; `dl:linear_map`;
    `bb:int->generator->int`; `tu:chain_complex`; `fb:linear_map`;
    `gb:linear_map`; `hb:linear_map`] CLASSIFYING_RIGHT_BASE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  (* Lemma "The twisting perturbation" for N = M_t *)
  MP_TAC(SPECL [`g:simplicial_group`; `r:reduction`; `dl:linear_map`;
    `bb:int->generator->int`] BAR_TWISTED_COMPLEXES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `reduction_bottom r` o CONJUNCT1) THEN
  REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`g:simplicial_group`; `reduction_bottom r`]
    BAR_TWISTING_PERTURBATION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`g:simplicial_group`; `r:reduction`; `dl:linear_map`;
    `bb:int->generator->int`] LOW_DEGREES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`g:simplicial_group`; `r:reduction`; `dl:linear_map`;
    `bb:int->generator->int`] TENSOR_CONTRACTION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ABBREV_TAC `alg = simplicial_group_algebra g
    (chains (group_simplicial_set g))` THEN
  ABBREV_TAC `N = reduction_bottom r` THEN
  ABBREV_TAC `B = bar alg` THEN
  ABBREV_TAC `X = compose_maps_memoized (reduction_f r)
    (compose_maps (universal_contraction g (reduction_top r))
       (reduction_g r))` THEN
  UNDISCH_TAC `tu = tensor_product N B` THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[SYM th]) THEN
    ASSUME_TAC th) THEN
  ABBREV_TAC `dt = bar_twisting_perturbation alg tu` THEN
  (* the equations of tu, hat, f_b, g_b and h_b, turned around *)
  MAP_EVERY (fun v -> FIRST_X_ASSUM(fun th ->
      if is_eq(concl th) && lhs(concl th) = v then ASSUME_TAC(SYM th)
      else failwith "")) [`tu:chain_complex`; `hat:chain_complex`;
    `fb:linear_map`; `gb:linear_map`; `hb:linear_map`] THEN
  SUBGOAL_THEN `valid_complex tu` ASSUME_TAC THENL
   [ASM_MESON_TAC[valid_reduction]; ALL_TAC] THEN
  SUBGOAL_THEN `!n x. complex_member N n x ==> &0 <= n` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `complex_member N = complex_member
    (tensor_product (chains (classifying_simplicial_set g))
       (chains (group_simplicial_set g)))` THEN
  DISCH_THEN(K ALL_TAC) THEN
  (* h_b keeps the words *)
  SUBGOAL_THEN
   `!n k y. y IN group_carrier (FST (complex_of tu) n) /\
            y IN bar_length_filtration k
            ==> map_frag hb n y IN bar_length_filtration k`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[MAP_FRAG_ON_GENERATORS] THEN
    MATCH_MP_TAC(last(CONJUNCTS BAR_LENGTH_FILTRATION_CLOSED)) THEN
    X_GEN_TAC `t:generator` THEN DISCH_TAC THEN
    SUBGOAL_THEN `complex_member tu n t` MP_TAC THENL
     [UNDISCH_TAC `y IN group_carrier (FST (complex_of tu) n)` THEN
      REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM; SUBSET] THEN
      ASM_MESON_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC `y IN bar_length_filtration k` THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [bar_length_filtration] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `t:generator`) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`p:int`; `a:generator`; `q:int`;
      `l:graded_generator list`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
    SUBST1_TAC(SYM(ASSUME `tensor_product N B = tu`)) THEN
      REWRITE_TAC[TENSOR_PRODUCT_CLAUSES] THEN
    STRIP_TAC THEN
    REWRITE_TAC[GSYM(CONJUNCT1 TENSOR_FRAG_CLAUSES)] THEN
    EXPAND_TAC "hb" THEN
    MP_TAC(ISPECL [`tu:chain_complex`; `tu:chain_complex`;
      `X:linear_map`; `identity_map B`; `n:int`; `p:int`; `q:int`;
      `frag_of (a:generator)`;
      `frag_of (Abar l)`] TENSOR_MAPS_FRAG) THEN
    ASM_REWRITE_TAC[VALID_IDENTITY_MAP; MAP_FRAG_IDENTITY_MAP;
      FRAG_OF_CARRIER] THEN
    DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC(MESON[BAR_LENGTH_FILTRATION_CLOSED]
      `!k c x. x IN bar_length_filtration k
               ==> frag_cmul c x IN bar_length_filtration k`) THEN
    MATCH_MP_TAC TENSOR_FRAG_BAR_LENGTH THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`tu:chain_complex`; `B:chain_complex`; `fb:linear_map`;
    `gb:linear_map`; `hb:linear_map`; `dt:linear_map`;
    `bar_length_bound`; `hat:chain_complex`]
    VALID_SPECIAL_PERTURBATION_LEMMA_2) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[valid_perturbation; PERTURBED_COMPLEX_PARTS] THEN
    SUBGOAL_THEN
     `valid_map hb /\ map_source hb = tu /\ map_target hb = tu /\
      map_degree hb = &1`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `valid_reduction (Rdct tu B fb gb hb)` THEN
      REWRITE_TAC[valid_reduction] THEN SIMP_TAC[];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [(* the bound *)
      MAP_EVERY X_GEN_TAC [`n:int`; `t:generator`] THEN DISCH_TAC THEN
      SUBGOAL_THEN `?p q z l. t = Tnpr (Deg p z) (Deg q (Abar l))`
        (REPEAT_TCL CHOOSE_THEN SUBST_ALL_TAC) THENL
       [UNDISCH_TAC `complex_member tu n t` THEN
         SUBST1_TAC(SYM(ASSUME `tensor_product N B = tu`)) THEN
        DISCH_THEN(fun th -> MP_TAC th THEN MP_TAC(MATCH_MP
          (CONJUNCT1(CONJUNCT2 TENSOR_PRODUCT_CLAUSES)) th)) THEN
        DISCH_THEN(REPEAT_TCL CHOOSE_THEN SUBST1_TAC) THEN
        REWRITE_TAC[TENSOR_PRODUCT_CLAUSES; injectivity "generator";
          injectivity "graded_generator"] THEN
        EXPAND_TAC "B" THEN
        REWRITE_TAC[BAR_COMPLEX_MEMBER; VERTICAL_BAR_MEMBER] THEN
        MESON_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[bar_length_bound] THEN
      CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
      REWRITE_TAC[injectivity "generator";
        injectivity "graded_generator"] THEN
      CONV_TAC(TOP_DEPTH_CONV UNWIND_CONV) THEN
      REWRITE_TAC[EXISTS_UNIQUE_REFL; SELECT_REFL] THEN
      REWRITE_TAC[list_length; INT_OF_NUM_SUC; NUM_OF_INT_OF_NUM;
        INT_POS] THEN
      MP_TAC(ISPECL [`\y. map_frag hb (n - &1) (map_frag dt n y)`;
        `tu:chain_complex`; `n:int`] BAR_LENGTH_FILTRATION_ITER) THEN
      ANTS_TAC THENL
       [BETA_TAC THEN
        SUBGOAL_THEN
         `!k y. y IN group_carrier (FST (complex_of tu) n) /\
                y IN bar_length_filtration k
                ==> map_frag dt n y IN
                    group_carrier (FST (complex_of tu) (n - &1)) /\
                    map_frag dt n y IN bar_length_filtration (k - &1)`
        ASSUME_TAC THENL
         [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
          MP_TAC(ISPECL [`dt:linear_map`; `n:int`; `y:generator frag`]
            MAP_FRAG_IN_CARRIER) THEN
          ASM_REWRITE_TAC[INT_ARITH `n + -- &1 = n - &1`];
          ALL_TAC] THEN
        CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
         [FIRST_X_ASSUM(MP_TAC o SPECL [`k:int`;
           `y:generator frag`]) THEN
          ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
          MP_TAC(ISPECL [`hb:linear_map`; `n - &1`;
            `map_frag dt n y`] MAP_FRAG_IN_CARRIER) THEN
          ASM_REWRITE_TAC[INT_ARITH `n - &1 + &1 = n`];
          FIRST_X_ASSUM(MP_TAC o SPECL [`&0`; `y:generator frag`]) THEN
          ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
          SUBGOAL_THEN `map_frag dt n y = frag_0` SUBST1_TAC THENL
           [MATCH_MP_TAC BAR_LENGTH_FILTRATION_NEGATIVE THEN
            EXISTS_TAC `&0 - &1` THEN ASM_REWRITE_TAC[] THEN
            INT_ARITH_TAC;
            REWRITE_TAC[MAP_FRAG_ADDITIVE]]];
        ALL_TAC] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[FRAG_OF_CARRIER] THEN
      REWRITE_TAC[bar_length_filtration; IN_ELIM_THM; FRAG_SUPPORT_OF;
        IN_SING] THEN
      MESON_TAC[INT_LE_REFL];
      (* hat is valid *)
      EXPAND_TAC "hat" THEN FIRST_ASSUM ACCEPT_TAC;
      (* the members of hat *)
      EXPAND_TAC "hat" THEN REWRITE_TAC[PERTURBED_COMPLEX_PARTS];
      (* the differential of hat is d + delta *)
      MP_TAC(CONJUNCT2(ISPECL [`tu:chain_complex`; `dt:linear_map`]
        PERTURBED_COMPLEX_PARTS)) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      ALL_TAC] THEN
    (* f_b delta = 0 *)
    GEN_TAC THEN SUBST1_TAC(SYM(ASSUME `tensor_product N B = tu`)) THEN
    MATCH_MP_TAC TENSOR_GENERATOR_INDUCT THEN
    REWRITE_TAC[MAP_FRAG_ADDITIVE] THEN REPEAT CONJ_TAC THEN
    TRY(REPEAT GEN_TAC THEN CONV_TAC FRAG_MODULE THEN NO_TAC) THEN
    MAP_EVERY X_GEN_TAC [`p:int`; `q:int`; `a:generator`;
      `w:generator`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `complex_member B =
      complex_member (vertical_bar (chains (group_simplicial_set g)))`
    ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["B"; "alg"] THEN
      REWRITE_TAC[BAR_COMPLEX_MEMBER; SIMPLICIAL_GROUP_ALGEBRA_COMPLEX];
      ALL_TAC] THEN
    SUBGOAL_THEN `?l. w = Abar l`
      (X_CHOOSE_THEN `l:graded_generator list` SUBST_ALL_TAC) THENL
     [UNDISCH_TAC `complex_member B q w` THEN
      ASM_REWRITE_TAC[VERTICAL_BAR_MEMBER] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `frag_of (a:generator) IN
      group_carrier (FST (complex_of N) p) /\ &0 <= p`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[FRAG_OF_CARRIER] THEN
       ASM_MESON_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPEC `l:graded_generator list` list_CASES) THEN
    DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
      (X_CHOOSE_THEN `h:graded_generator` (X_CHOOSE_THEN
        `t:graded_generator list` SUBST_ALL_TAC))) THENL
     [(* the empty word: delta is 0 there *)
      UNDISCH_TAC `complex_member B q (Abar [])` THEN
      ASM_REWRITE_TAC[VERTICAL_BAR_MEMBER; injectivity "generator";
        UNWIND_THM1; ALL; BAR_WORD_DEGREE_CLAUSES] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[MAP_FRAG_ADDITIVE];
      ALL_TAC] THEN
    (* a word [x | v]: R(z (x) x) has the degree k + |x| >= 1 *)
    MP_TAC(ISPEC `h:graded_generator`
      (CONJUNCT1(CONJUNCT2 (cases "generator")))) THEN
    DISCH_THEN(X_CHOOSE_THEN `d:int` (X_CHOOSE_THEN `y:generator`
      SUBST_ALL_TAC)) THEN
    UNDISCH_TAC `complex_member B q (Abar (CONS (Deg d y) t))` THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP VERTICAL_BAR_CONS) THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      lhs(concl th) = `q:int`)) THEN
    REWRITE_TAC[GSYM(CONJUNCT1 BAR_PREFIX_FRAG_CLAUSES)] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`p:int`; `d:int`;
      `bar_word_degree t`; `frag_of (a:generator)`;
      `frag_of (y:generator)`; `frag_of (Abar t)`] o check (fun th ->
        can (find_term (fun u -> try fst(dest_const u) =
          "bar_prefix_frag" with Failure _ -> false)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[FRAG_OF_CARRIER]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[MAP_FRAG_FRAG_EXTEND] THEN EXPAND_TAC "fb" THEN
    SUBGOAL_THEN `~(p + d = &0)` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[CLASSIFYING_RIGHT_F_TENSOR] THEN CONV_TAC FRAG_MODULE;
    STRIP_TAC THEN
    ASM_REWRITE_TAC[SPECIAL_PERTURBATION_LEMMA_2_F;
      APPLY_MAP_GENERATOR_RETARGET]] THEN
  (fun (asl,w) -> print_term w; print_newline(); failwith "dbg"));;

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
