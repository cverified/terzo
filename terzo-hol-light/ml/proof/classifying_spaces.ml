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
  HOLE_TAC);;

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
  HOLE_TAC);;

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
