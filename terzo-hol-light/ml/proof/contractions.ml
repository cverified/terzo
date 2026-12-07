(* ========================================================================= *)
(* The contraction of the total space X x_tau G X (blueprint, section       *)
(* "M8", subsection "The contraction of the total space"): low degrees,     *)
(* the homotopy h_tilde of the decalage, the map h_hat of Kenzo, and the    *)
(* contraction chi of the chains of the twisted product and chi' of the     *)
(* twisted tensor product.                                                   *)
(*                                                                           *)
(* Notation of the statements: X is a valid simplicial set that is reduced  *)
(* and has no members of dimension 1 (the setting of the subsection), G is  *)
(* loop_group X with the simplicial set F = group_simplicial_set G, t is    *)
(* canonical_twisting X G, T = twisted_product t, C = chains X, A = chains  *)
(* F, M = tensor_product C A, and twisted_eilenberg_zilber t M =            *)
(* (r,Pert dl bb), so that reduction_bottom r is M_t and reduction_top r    *)
(* is chains T.  b_n is degenerate_base_point X n, and mu_i is the list     *)
(* 0, ..., i, n+1, ..., n+1 of length n + 2.                                *)
(* ========================================================================= *)

needs "proof/cobar.ml";;
needs "port/loop_spaces.ml";;

type_invention_error := true;;
prioritize_int ();;

(* the setting of the subsection "The contraction of the total space": for
   X valid, reduced and without members of dimension 1, G = loop_group X
   is a valid simplicial group whose simplicial set F is reduced, with the
   base point Loop [], the canonical twisting t is valid and trivial on
   1-simplices (Theorems loopgroup and canonical), and T =
   twisted_product t is a valid simplicial set with the members and
   abstract members of the product X x F *)
let LOOP_SETTING = prove
 (`!X. valid_simplicial_set X /\ reduced_simplicial_set X /\
       (!x. ~simplicial_member X (&1) x)
       ==> valid_simplicial_group (loop_group X) /\
           valid_simplicial_set (group_simplicial_set (loop_group X)) /\
           reduced_simplicial_set (group_simplicial_set (loop_group X))
             /\
           base_point (group_simplicial_set (loop_group X)) = Loop [] /\
           valid_twisting_operator (canonical_twisting X (loop_group X))
             /\
           twisting_base (canonical_twisting X (loop_group X)) = X /\
           twisting_group (canonical_twisting X (loop_group X)) =
           loop_group X /\
           (!a. abstract_member X (&1) a
                ==> twist (canonical_twisting X (loop_group X)) (&1) a =
                    simplicial_unit (loop_group X) (&0)) /\
           valid_simplicial_set
             (twisted_product (canonical_twisting X (loop_group X))) /\
           simplicial_member
             (twisted_product (canonical_twisting X (loop_group X))) =
           simplicial_member
             (product_set X (group_simplicial_set (loop_group X))) /\
           abstract_member
             (twisted_product (canonical_twisting X (loop_group X))) =
           abstract_member
             (product_set X (group_simplicial_set (loop_group X)))`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `X:simplicial_set` VALID_LOOP_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC `X:simplicial_set` VALID_CANONICAL_TWISTING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`X:simplicial_set`; `&1`] LOOP_GROUP_REDUCED) THEN
  ASM_REWRITE_TAC[INT_LE_REFL] THEN ANTS_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP (INT_ARITH
      `&1 <= n /\ n <= &1 ==> n = &1`)) THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    VALID_SIMPLICIAL_GROUP_LAWS) THEN
  ASM_SIMP_TAC[VALID_TWISTED_PRODUCT] THEN
  REWRITE_TAC[canonical_twisting; twisting_base; twisting_group;
    TWISTED_PRODUCT_PARTS] THEN
  REWRITE_TAC[loop_group; LET_DEF; LET_END_DEF; simplicial_group;
    group_simplicial_set; simplicial_set; base_point]);;

(* ------------------------------------------------------------------------- *)
(* Lemma "Low degrees".                                                      *)
(* ------------------------------------------------------------------------- *)

(* Lemma looplow, bp-m8.tex: C has the one generator * in degree 0 and
   none in degree 1; A has the one generator e in degree 0 and no
   differential in degree 1; M and M_t have the one generator u_0 = * (x)
   e in degree 0, none in negative degrees, and no differential in degree
   1; dl ( * (x) x) = 0 for every chain x of A (of degree n); and chains T
   has the one generator (b_0, e_0) in degree 0, the generator of the
   chain pair_frag b_0 e_0 *)
let LOOP_LOW_DEGREES = prove
 (`!X r dl bb.
     valid_simplicial_set X /\ reduced_simplicial_set X /\
     (!x. ~simplicial_member X (&1) x) /\
     twisted_eilenberg_zilber (canonical_twisting X (loop_group X))
       (tensor_product (chains X)
          (chains (group_simplicial_set (loop_group X)))) =
     (r,Pert dl bb)
     ==> (!x. complex_member (chains X) (&0) x <=>
              x = Gmsm (base_point X)) /\
         (!x. ~complex_member (chains X) (&1) x) /\
         (!x. complex_member (chains (group_simplicial_set
           (loop_group X)))
                (&0) x <=>
              x = Gmsm (Loop [])) /\
         degree_one_cycles (chains (group_simplicial_set
           (loop_group X))) /\
         (!x. complex_member
                (tensor_product (chains X)
                   (chains (group_simplicial_set (loop_group
                     X)))) (&0) x
              <=> x = Tnpr (Deg (&0) (Gmsm (base_point X)))
                        (Deg (&0) (Gmsm (Loop [])))) /\
         (!n x. complex_member
                  (tensor_product (chains X)
                     (chains (group_simplicial_set (loop_group X)))) n x
                ==> &0 <= n) /\
         degree_one_cycles
           (tensor_product (chains X)
              (chains (group_simplicial_set (loop_group X)))) /\
         (!x. complex_member (reduction_bottom r) (&0) x
              <=> x = Tnpr (Deg (&0) (Gmsm (base_point X)))
                        (Deg (&0) (Gmsm (Loop [])))) /\
         (!n x. complex_member (reduction_bottom r) n x ==> &0 <= n) /\
         degree_one_cycles (reduction_bottom r) /\
         (!n z. z IN group_carrier
                       (FST (complex_of (chains (group_simplicial_set
                                                   (loop_group X)))) n)
                ==> map_frag dl n
                      (tensor_frag (&0) n (frag_of (Gmsm
                        (base_point X)))
                         z) = frag_0) /\
         (!x. complex_member
                (chains (twisted_product
                           (canonical_twisting X (loop_group
                             X)))) (&0) x
              <=> frag_of x =
                  pair_frag (degenerate_base_point X (&0))
                    (simplicial_unit (loop_group X) (&0)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `X:simplicial_set` LOOP_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC `group_simplicial_set (loop_group X)`
    REDUCED_SIMPLICIAL_SET) THEN
  MP_TAC(SPEC `X:simplicial_set` REDUCED_SIMPLICIAL_SET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN
  ABBREV_TAC `FF = group_simplicial_set (loop_group X)` THEN
  (* Theorem "Brown" *)
  MP_TAC(SPEC `canonical_twisting X (loop_group X)`
    VALID_TWISTED_EILENBERG_ZILBER) THEN
  ASM_REWRITE_TAC[PAIR_EQ; injectivity "perturbation"] THEN
  DISCH_THEN(X_CHOOSE_THEN `r':reduction` (X_CHOOSE_THEN
    `dl':linear_map` STRIP_ASSUME_TAC)) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) &&
    mem (lhs(concl th)) [`r:reduction`; `dl:linear_map`;
      `bb:int->generator->int`]))) THEN
  SUBGOAL_THEN `valid_complex (chains X) /\ valid_complex (chains FF)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[VALID_CHAINS]; ALL_TAC] THEN
  SUBGOAL_THEN `!x. ~complex_member (chains X) (&1) x` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[CHAINS_MEMBER] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n x. complex_member (tensor_product (chains X) (chains FF)) n x
          ==> &0 <= n`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
      MP_TAC th THEN
      STRIP_ASSUME_TAC(MATCH_MP (CONJUNCT1(CONJUNCT2
        TENSOR_PRODUCT_CLAUSES)) th)) THEN
    ASM_REWRITE_TAC[TENSOR_PRODUCT_CLAUSES] THEN
    MP_TAC(ISPEC `X:simplicial_set` CHAINS_MEMBER_NONNEG) THEN
    MP_TAC(ISPEC `FF:simplicial_set` CHAINS_MEMBER_NONNEG) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`p:int`; `x':generator`]) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`q:int`; `y:generator`]) THEN
    ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `degree_one_cycles (tensor_product (chains X)
    (chains FF))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC TENSOR_DEGREE_ONE_CYCLES THEN
    ASM_MESON_TAC[CHAINS_MEMBER_NONNEG];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`tensor_product (chains X) (chains FF)`;
    `dl':linear_map`]
    PERTURBED_COMPLEX_PARTS) THEN
  ASM_SIMP_TAC[VALID_TENSOR_PRODUCT] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  (* dl of a tensor of degree 0 on the left lies in the left filtration
     -1, so it is 0 (Theorem "Brown", Lemma "Filtrations" (c)) *)
  SUBGOAL_THEN
   `!n z. z IN group_carrier (FST (complex_of (chains FF)) n)
          ==> map_frag dl' n
                (tensor_frag (&0) n (frag_of (Gmsm (base_point X))) z) =
              frag_0`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(CONJUNCT2 FILTRATION_NEGATIVE) THEN
    MAP_EVERY EXISTS_TAC [`chains X`; `chains FF`; `n + -- &1`;
      `&0 - &1`] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[CHAINS_MEMBER_NONNEG]; ALL_TAC] THEN
    CONV_TAC(ONCE_DEPTH_CONV INT_REDUCE_CONV) THEN
    SUBGOAL_THEN
     `tensor_frag (&0) n (frag_of (Gmsm (base_point X))) z IN
      group_carrier (FST (complex_of (tensor_product (chains X)
        (chains FF))) n)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`chains X`; `chains FF`; `&0`; `n:int`;
        `frag_of (Gmsm (base_point X))`; `z:generator frag`]
        TENSOR_FRAG_CARRIER) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM; FRAG_SUPPORT_OF;
          SING_SUBSET] THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[INT_ADD_LID]];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`dl':linear_map`; `n:int`;
        `tensor_frag (&0) n (frag_of (Gmsm (base_point X))) z`]
        MAP_FRAG_IN_CARRIER) THEN
      ASM_REWRITE_TAC[CARRIER_COMPLEX_OF] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      UNDISCH_TAC `tensor_frag (&0) n (frag_of (Gmsm (base_point X))) z
        IN group_carrier (FST (complex_of
          (tensor_product (chains X) (chains FF))) n)` THEN
      ASM_REWRITE_TAC[CARRIER_COMPLEX_OF];
      ALL_TAC] THEN
    REWRITE_TAC[INT_ARITH `-- &1:int = &0 - &1`] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (can (term_match []
      `!n k x. P n k x
        ==> map_frag dl' n x IN left_filtration (k - &1)`)
      o concl)) THEN
    ASM_REWRITE_TAC[TENSOR_FRAG_LEFT_FILTRATION];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!y. complex_member (tensor_product (chains X) (chains FF)) (&0) y
        <=> y = Tnpr (Deg (&0) (Gmsm (base_point X)))
                  (Deg (&0) (Gmsm (Loop [])))`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:generator` THEN EQ_TAC THENL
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
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [(* M_t: no differential in degree 1 *)
    REWRITE_TAC[degree_one_cycles] THEN X_GEN_TAC `y:generator` THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `chain_of (differential (tensor_product (chains X)
      (chains FF)) (&1) y) = frag_0` SUBST1_TAC THENL
     [ASM_MESON_TAC[degree_one_cycles]; ALL_TAC] THEN
    REWRITE_TAC[FRAG_MODULE `frag_add frag_0 (x:generator frag) = x`;
      GSYM MAP_FRAG_GENERATOR] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP (CONJUNCT1(CONJUNCT2
      TENSOR_PRODUCT_CLAUSES))) THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[TENSOR_PRODUCT_CLAUSES]) THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `p:int = &0 /\ q = &1` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[CHAINS_MEMBER_NONNEG; INT_ARITH `&0 <= p /\ &0 <= q
        /\ p + q = &1 /\ ~(p = &1) ==> p = &0 /\ q = &1:int`];
      ALL_TAC] THEN
    REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      is_eq(concl th) && mem (lhs(concl th)) [`p:int`; `q:int`]))) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (term_match [] `complex_member (chains X) (&0) z`)
        (concl th)))
    THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `frag_of (Tnpr (Deg (&0) (Gmsm (base_point X))) (Deg (&1) y')) =
      tensor_frag (&0) (&1) (frag_of (Gmsm (base_point X)))
        (frag_of y')`
    SUBST1_TAC THENL
     [REWRITE_TAC[TENSOR_FRAG_CLAUSES]; ALL_TAC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM; FRAG_SUPPORT_OF;
      SING_SUBSET];
    ALL_TAC] THEN
  (* chains T: the product of the two base points *)
  X_GEN_TAC `y:generator` THEN
  SUBGOAL_THEN
   `pair_frag (degenerate_base_point X (&0))
      (simplicial_unit (loop_group X) (&0)) =
    frag_of (Gmsm (Crpr (Absm (Dgop []) (base_point X))
                        (Absm (Dgop []) (Loop []))))`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[SIMPLICIAL_UNIT_ZERO; degenerate_base_point;
      abstract_simplex; list_init; INT_LT_REFL; NUM_OF_INT_OF_NUM;
      list_init_num; pair_frag] THEN
    W(fun (_,w) -> MP_TAC(PART_MATCH (lhs o rand)
      PRODUCT_SIMPLEX_DISJOINT
      (rand(lhs w)))) THEN
    REWRITE_TAC[disjoint_degeneracies; absm_degeneracy;
      degeneracy_indices; EX] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[abstract_frag; degeneracy_is_identity];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[FRAG_OF_EQ; CHAINS_MEMBER; PRODUCT_SET_PARTS] THEN
  EQ_TAC THENL
   [STRIP_TAC THEN ASM_REWRITE_TAC[injectivity "generator";
      injectivity "simplex"];
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[injectivity "generator"; UNWIND_THM1;
      injectivity "simplex"] THEN
    REWRITE_TAC[GSYM CONJ_ASSOC; UNWIND_THM1; RIGHT_EXISTS_AND_THM;
      EXISTS_REFL] THEN
    REWRITE_TAC[disjoint_degeneracies; absm_degeneracy;
      degeneracy_indices; EX]]);;

(* ------------------------------------------------------------------------- *)
(* Definition "The homotopy of the decalage".                                *)
(* ------------------------------------------------------------------------- *)

(* Definition tilde, bp-m8.tex: h_tilde (y, g) = sum_(i=0)^n (-1)^(i+1)
   (y . mu_i, s_i g) for abstract members y of X of dimension n + 1 and
   g of F of dimension n, a chain of degree n + 1 of chains T *)
let tilde_frag = new_definition
  `tilde_frag X n y g =
     ITLIST (\i c. frag_add
                     (frag_cmul (sign_power (i + &1))
                        (pair_frag
                           (abstract_action X (n + &1) y
                              (list_init (n + &2)
                                 (\k. if k <= i then k else n + &1)))
                           (degenerate_once i g)))
                     c)
            (list_init (n + &1) (\i. i)) frag_0`;;

(* Definition tilde, bp-m8.tex: the group generated by the tilde terms
   of dimension n + 1, the chains (y . mu_i, s_i g) for abstract members
   y of X of dimension n + 1 and g of F of dimension n and 0 <= i <= n:
   as the tilde terms are generators or 0, the chains whose support
   consists of tilde terms *)
let tilde_terms = new_definition
  `tilde_terms X n =
     {c:generator frag |
        !t. t IN frag_support c
            ==> ?y g i. abstract_member X (n + &1) y /\
                        abstract_member
                          (group_simplicial_set (loop_group X)) n g /\
                        &0 <= i /\ i <= n /\
                        frag_of t =
                        pair_frag
                          (abstract_action X (n + &1) y
                             (list_init (n + &2)
                                (\k. if k <= i then k else n + &1)))
                          (degenerate_once i g)}`;;

(* ------------------------------------------------------------------------- *)
(* Lemma "The homotopy h_tilde".                                             *)
(* ------------------------------------------------------------------------- *)

(* Lemma tilde (a), bp-m8.tex: contraction_tilde for y and g is a valid
   combination of chains T of degree n + 1 with the chain h_tilde (y,
   g) *)
let CONTRACTION_TILDE_FRAG = prove
 (`!X n y g.
     valid_simplicial_set X /\ reduced_simplicial_set X /\
     (!x. ~simplicial_member X (&1) x) /\
     abstract_member X (n + &1) y /\
     abstract_member (group_simplicial_set (loop_group X)) n g
     ==> combination_in
           (complex_member (chains (twisted_product
                                      (canonical_twisting X
                                         (loop_group X)))))
           (n + &1) (contraction_tilde X n y g) /\
         chain_of (contraction_tilde X n y g) = tilde_frag X n y g`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Helpers: degenerate base points, pairs, and the action in reduced sets.   *)
(* ------------------------------------------------------------------------- *)

(* s_j b_n = b_(n+1) for 0 <= j <= n, for the degenerate base point b_n
   of any simplicial set: s_j inserts j into [n - 1; ...; 0] *)
let DEGENERATE_BASE_POINT_ONCE = prove
 (`!S n j. &0 <= j /\ j <= n
           ==> degenerate_once j (degenerate_base_point S n) =
               degenerate_base_point S (n + &1)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[degenerate_base_point; degenerate_once; insert_degeneracy;
    injectivity "abstract_simplex"; injectivity "degeneracy"] THEN
  SUBGOAL_THEN
   `!N i. &0 <= i /\ i <= &N
          ==> insert_index i (list_init (&N) (\k. &N - &1 - k)) =
              list_init (&N + &1) (\k. (&N + &1) - &1 - k)`
  MP_TAC THENL
   [INDUCT_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `i:int = &0` SUBST1_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      SIMP_TAC[DOWN_LIST_SUC; INT_LE_REFL] THEN
      REWRITE_TAC[list_init; INT_LT_REFL; NUM_OF_INT_OF_NUM;
        list_init_num; insert_index];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN REPEAT STRIP_TAC THEN
    SIMP_TAC[DOWN_LIST_SUC; INT_POS; INT_ARITH
      `&0 <= &N ==> &0 <= &N + &1:int`] THEN
    REWRITE_TAC[insert_index] THEN COND_CASES_TAC THENL
     [AP_THM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:int`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    SIMP_TAC[DOWN_LIST_SUC; INT_POS];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`num_of_int n`; `j:int`]) THEN
  SUBGOAL_THEN `&(num_of_int n) = n` SUBST1_TAC THENL
   [MATCH_MP_TAC INT_OF_NUM_OF_INT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

(* the base point acting through a constant list: in a valid reduced X,
   an abstract member a of dimension m acted on by the constant list of
   length n + 1 with value v in [0, m] is b_n (a . [v] is a vertex, the
   base point, and b_n is the base point acted on by the list of zeros,
   the surjection of the degeneracy [n - 1; ...; 0]) *)
let REDUCED_CONSTANT_ACTION = prove
 (`!X m a n v.
     valid_simplicial_set X /\ reduced_simplicial_set X /\
     abstract_member X m a /\ &0 <= n /\ &0 <= v /\ v <= m
     ==> abstract_action X m a (list_init (n + &1) (\k. v)) =
         degenerate_base_point X n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `X:simplicial_set` REDUCED_SIMPLICIAL_SET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `monotone_list m [v:int] /\ list_length [v:int] = &1`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(MESON[] `(p ==> q) /\ p ==> p /\ q`) THEN
     CONJ_TAC THENL
     [SIMP_TAC[list_length; LENGTH; ONE]; ALL_TAC] THEN
    REWRITE_TAC[MONOTONE_LIST_EL; LENGTH; NOT_CONS_NIL] THEN
    REWRITE_TAC[ARITH_RULE `i < SUC 0 <=> i = 0`] THEN
    REWRITE_TAC[ARITH_RULE `i <= j /\ j = 0 <=> i = 0 /\ j = 0`] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[EL; HD; INT_LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `list_init (n + &1) (\k:int. v:int) =
    compose_monotone [v] (list_init (n + &1) (\k. &0))`
  SUBST1_TAC THENL
   [REWRITE_TAC[COMPOSE_WITH_LIST_INIT] THEN
    REWRITE_TAC[LIST_NTH_OF_NUM; GSYM(NUM_REDUCE_CONV `&0`); EL; HD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `monotone_list (&0) (list_init (n + &1) (\k:int. &0:int)) /\
    list_length (list_init (n + &1) (\k:int. &0:int)) = n + &1`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC MONOTONE_LIST_INIT_RANGE THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`X:simplicial_set`; `m:int`; `a:abstract_simplex`;
    `[v:int]`; `list_init (n + &1) (\k:int. &0:int)`]
      ACTION_COMPOSE) THEN
  ASM_REWRITE_TAC[INT_SUB_REFL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`X:simplicial_set`; `m:int`; `a:abstract_simplex`;
    `[v:int]`] ACTION_MEMBER) THEN
  ASM_REWRITE_TAC[INT_SUB_REFL] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`X:simplicial_set`; `&0`; `base_point X`;
    `list_init (n + &1) (\k:int. &0:int)`] ACTION_SURJECTION) THEN
  ASM_SIMP_TAC[VALID_SIMPLICIAL_SET_BASE_POINT;
    MONOTONE_LIST_NONPOS_SURJECTIVE; INT_LE_REFL; abstract_simplex] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[degenerate_base_point;
    injectivity "abstract_simplex"] THEN
  MP_TAC(ISPECL [`n:int`; `Dgop (list_init n (\k. n - &1 - k))`]
    DEGENERACY_SURJECTION_GENERAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `n = &(num_of_int n)` SUBST1_TAC THENL
     [ASM_SIMP_TAC[INT_OF_NUM_OF_INT]; REWRITE_TAC[DOWN_LIST_VALID]];
    ALL_TAC] THEN
  REWRITE_TAC[degeneracy_length; list_length] THEN
  ASM_SIMP_TAC[LENGTH_LIST_INIT; INT_SUB_REFL] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[LIST_EQ_INT] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[list_length]; ALL_TAC] THEN
  X_GEN_TAC `i:int` THEN STRIP_TAC THEN
  REWRITE_TAC[list_nth] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) EL_LIST_INIT o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[INT_OF_NUM_OF_INT]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GSYM list_nth] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [MONOTONE_LIST_INT] o
    check (can (term_match [] `monotone_list (&0) l`) o concl)) THEN
  DISCH_THEN(MP_TAC o SPEC `i:int` o CONJUNCT1 o CONJUNCT2) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[list_length]; INT_ARITH_TAC]);;

(* the chain of a pair of abstract members u, v of dimension n: the
   generator Gmsm (Crpr u v), a member of the product, when their
   degeneracies have no index in common, and 0 otherwise (Lemma "Product
   simplices" (a), (b)) *)
let PAIR_FRAG_CASES = prove
 (`!X Y n u v.
     valid_simplicial_set X /\ valid_simplicial_set Y /\
     abstract_member X n u /\ abstract_member Y n v
     ==> (disjoint_degeneracies (absm_degeneracy u) (absm_degeneracy v)
          ==> pair_frag u v = frag_of (Gmsm (Crpr u v)) /\
              simplicial_member (product_set X Y) n (Crpr u v)) /\
         (~disjoint_degeneracies (absm_degeneracy u) (absm_degeneracy v)
          ==> pair_frag u v = frag_0)`,
  REPEAT STRIP_TAC THENL
   [ASM_SIMP_TAC[pair_frag; PRODUCT_SIMPLEX_DISJOINT] THEN
    REWRITE_TAC[abstract_frag; degeneracy_is_identity];
    REWRITE_TAC[PRODUCT_SET_PARTS] THEN ASM_MESON_TAC[];
    REWRITE_TAC[pair_frag] THEN
      MATCH_MP_TAC ABSTRACT_FRAG_DEGENERATE THEN
    ASM_MESON_TAC[NONDEGENERATE_PAIR_FRAG]]);;

(* ------------------------------------------------------------------------- *)
(* Lemma "The homotopy h_tilde" (b).                                         *)
(* ------------------------------------------------------------------------- *)

(* Theorem "The normalized chain complex" for T = X x_tau G X: the
   differential of pair_frag u v is D_m of product_simplex u v in T *)
let LOOP_TOTAL_DIFFERENTIAL = prove
 (`!X m u v.
     valid_simplicial_set X /\ reduced_simplicial_set X /\
     (!x. ~simplicial_member X (&1) x) /\
     abstract_member X m u /\
     abstract_member (group_simplicial_set (loop_group X)) m v
     ==> SND (complex_of (chains (twisted_product
               (canonical_twisting X (loop_group X))))) m
           (pair_frag u v) =
         face_sum (twisted_product (canonical_twisting X
           (loop_group X)))
           m (product_simplex u v)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `X:simplicial_set` LOOP_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[SND_COMPLEX_OF; pair_frag] THEN
  MATCH_MP_TAC FRAG_EXTEND_ABSTRACT_FRAG THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`X:simplicial_set`;
    `group_simplicial_set (loop_group X)`;
    `m:int`; `u:abstract_simplex`; `v:abstract_simplex`]
    PRODUCT_SIMPLEX_FACE) THEN
  ASM_SIMP_TAC[]);;

(* a sum of zeros is 0 *)
let ITERATE_FRAG_ZERO = prove
 (`!s. iterate frag_add s (\i:B. frag_0:A frag) = frag_0`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`\i:B. frag_0:A frag`; `s:B->bool`]
    (MATCH_MP ITERATE_EQ_NEUTRAL MONOIDAL_FRAG_ADD)) THEN
  REWRITE_TAC[NEUTRAL_FRAG_ADD]);;

(* a sum over the integers a, ..., b split at k, a <= k <= b + 1, into
   the sums over a, ..., k - 1 and k, ..., b *)
let SEG_SPLIT_FRAG = prove
 (`!(h:int->A frag) a k b.
     a <= k /\ k <= b + &1
     ==> iterate frag_add {j | a <= j /\ j <= b} h =
         frag_add (iterate frag_add {j | a <= j /\ j <= k - &1} h)
           (iterate frag_add {j | k <= j /\ j <= b} h)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `{j:int | a <= j /\ j <= b} =
    {j | a <= j /\ j <= k - &1} UNION {j | k <= j /\ j <= b}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNION; IN_ELIM_THM] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(MATCH_MP ITERATE_UNION MONOIDAL_FRAG_ADD) THEN
  REWRITE_TAC[FINITE_INT_SEG; DISJOINT; EXTENSION; IN_INTER;
    NOT_IN_EMPTY; IN_ELIM_THM] THEN
  ARITH_TAC);;

(* a sum over a, ..., b shifted to a + 1, ..., b + 1 *)
let SEG_SHIFT_FRAG = prove
 (`!(h:int->A frag) a b.
     iterate frag_add {j | a <= j /\ j <= b} h =
     iterate frag_add {j | a + &1 <= j
       /\ j <= b + &1} (\j. h (j - &1))`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `{j:int | a + &1 <= j /\ j <= b + &1} =
    IMAGE (\j. j + &1) {j | a <= j /\ j <= b}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
    GEN_TAC THEN EQ_TAC THENL
     [DISCH_TAC THEN EXISTS_TAC `x - &1:int` THEN ASM_ARITH_TAC;
      STRIP_TAC THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand)
    (MATCH_MP ITERATE_IMAGE MONOIDAL_FRAG_ADD) o rand o snd) THEN
  ANTS_TAC THENL [INT_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[o_DEF; INT_ARITH `(j + &1) - &1 = j:int`; ETA_AX]);;

(* the sum over a, ..., a is the term a *)
let SEG_SING_FRAG = prove
 (`!(h:int->A frag) a. iterate frag_add {j | a <= j /\ j <= a} h = h a`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `{j:int | a <= j /\ j <= a} = {a}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_SING; IN_ELIM_THM] THEN ARITH_TAC;
    REWRITE_TAC[MATCH_MP ITERATE_SING MONOIDAL_FRAG_ADD]]);;

(* the sum over a, ..., b is 0 for b < a *)
let SEG_EMPTY_FRAG = prove
 (`!(h:int->A frag) a b.
     b < a ==> iterate frag_add {j | a <= j /\ j <= b} h = frag_0`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `{j:int | a <= j /\ j <= b} = {}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; IN_ELIM_THM] THEN
     ASM_ARITH_TAC;
    REWRITE_TAC[MATCH_MP ITERATE_CLAUSES MONOIDAL_FRAG_ADD;
      NEUTRAL_FRAG_ADD]]);;

(* the sign (-1)^a changes with every step: (-1)^(a+1) = -(-1)^a and
   (-1)^(a+2) = (-1)^a *)
let SIGN_POWER_SHIFTS = prove
 (`!a. sign_power (a + &1) = --sign_power a /\
       sign_power (a + &2) = sign_power a`,
  GEN_TAC THEN REWRITE_TAC[SIGN_POWER_ADD; SIGN_POWER_VALUES;
    INT_ARITH `&2:int = &1 + &1`] THEN
  INT_ARITH_TAC);;

(* multiples of multiples *)
let FRAG_CMUL_CMUL = prove
 (`!a b (x:A frag). frag_cmul a (frag_cmul b x) = frag_cmul (a * b) x`,
  CONV_TAC FRAG_MODULE);;

(* the alternating double sum of the proof of Lemma tilde (b): with the
   faces Z i j of the terms z_i of h_tilde (y, g) given by f, b and e
   as there, the pairs with j < i and with j >= i + 2 give the double sum
   of f, the pairs with j = i and j = i + 1 cancel down to - b (-1), and
   the face n + 1 of z_n is e *)
let TILDE_DOUBLE_SUM = prove
 (`!n (f:int->int->A frag) b e Z.
     &0 <= n /\
     (!i j. &0 <= i /\ i <= n /\ &0 <= j /\ j <= n + &1
            ==> Z i j =
                if j < i then f (i - &1) j
                else if j = i then b (i - &1)
                else if j = i + &1 /\ j <= n then b i
                else if j = n + &1 /\ i = n then e
                else f i (j - &1))
     ==> iterate frag_add {i | &0 <= i /\ i < n + &1}
           (\i. frag_cmul (sign_power (i + &1))
                  (iterate frag_add {j | &0 <= j /\ j <= n + &1}
                     (\j. frag_cmul (sign_power j) (Z i j)))) =
         frag_sub (frag_sub e (b (-- &1)))
           (iterate frag_add {m | &0 <= m /\ m < n + &1}
              (\m. frag_cmul (sign_power m)
                     (iterate frag_add {i | &0 <= i /\ i < n}
                        (\i. frag_cmul (sign_power (i + &1))
                          (f i m)))))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[INT_ARITH `i < n + &1 <=> i <= n:int`;
    INT_ARITH `i < n <=> i <= n - &1:int`] THEN
  (* the inner sums *)
  SUBGOAL_THEN
   `!i. &0 <= i /\ i <= n
        ==> iterate frag_add {j | &0 <= j /\ j <= n + &1}
              (\j. frag_cmul (sign_power j) ((Z:int->int->A
                frag) i j)) =
            frag_add
              (frag_add
                 (frag_add
                    (iterate frag_add {j | &0 <= j /\ j <= i - &1}
                       (\j. frag_cmul (sign_power j) (f (i - &1) j)))
                    (frag_cmul (sign_power i) (b (i - &1))))
                 (frag_cmul (sign_power (i + &1))
                    (if i < n then b i else e)))
              (iterate frag_add {m | i + &1 <= m /\ m <= n}
                 (\m. frag_cmul (sign_power (m + &1)) (f i m)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`\j. frag_cmul (sign_power j) ((Z:int->int->A
      frag) i j)`;
      `&0`; `i:int`; `n + &1`] SEG_SPLIT_FRAG) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`\j. frag_cmul (sign_power j) ((Z:int->int->A
      frag) i j)`;
      `i:int`; `i + &1`; `n + &1`] SEG_SPLIT_FRAG) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`\j. frag_cmul (sign_power j) ((Z:int->int->A
      frag) i j)`;
      `i + &1`; `i + &2`; `n + &1`] SEG_SPLIT_FRAG) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[INT_ARITH `(i + &1) - &1 = i:int`;
      INT_ARITH `(i + &2) - &1 = i + &1:int`; SEG_SING_FRAG] THEN
    MP_TAC(ISPECL [`\m. frag_cmul (sign_power (m + &1))
      ((f:int->int->A frag) i m)`; `i + &1`;
        `n:int`] SEG_SHIFT_FRAG) THEN
    REWRITE_TAC[INT_ARITH `(i + &1) + &1 = i + &2:int`;
      INT_ARITH `(j - &1) + &1 = j:int`] THEN
    DISCH_THEN SUBST1_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`i:int`; `i:int`]) THEN
    FIRST_ASSUM(MP_TAC o SPECL [`i:int`; `i + &1`]) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[INT_ARITH `~(i + &1 < i:int)`;
      INT_ARITH `~(i + &1 = i:int)`] THEN
    DISCH_THEN SUBST1_TAC THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[INT_LT_REFL] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `(if i + &1 <= n then b i
       else if i + &1 = n + &1 /\ i = n then e
       else (f:int->int->A frag) i ((i + &1) - &1)) =
      (if i < n then b i else e)`
    SUBST1_TAC THENL
     [ASM_CASES_TAC `i:int = n` THEN ASM_REWRITE_TAC[] THENL
       [REWRITE_TAC[INT_LT_REFL; INT_ARITH `~(n + &1 <= n:int)`];
        ASM_SIMP_TAC[INT_ARITH `i <= n /\ ~(i = n) ==> i < n /\
          i + &1 <= n:int`]];
      ALL_TAC] THEN
    MATCH_MP_TAC(FRAG_MODULE `!a a' p q c c':A frag.
      a = a' /\ c = c' ==> frag_add a (frag_add p (frag_add q c)) =
                           frag_add (frag_add (frag_add a' p)
                             q) c'`) THEN
    CONJ_TAC THEN
      MATCH_MP_TAC(MATCH_MP ITERATE_EQ MONOIDAL_FRAG_ADD) THEN
    X_GEN_TAC `j:int` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN AP_TERM_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`i:int`; `j:int`]) THEN
    (ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC]) THENL
     [ASM_SIMP_TAC[INT_ARITH `j <= i - &1 ==> j < i:int`];
      ASM_SIMP_TAC[INT_ARITH `i + &2 <= j ==> ~(j < i) /\ ~(j = i) /\
        ~(j = i + &1:int)`] THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  (* the outer sum in four parts *)
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `frag_add
      (frag_add
         (frag_add
            (iterate frag_add {i | &0 <= i /\ i <= n}
               (\i. frag_cmul (sign_power (i + &1))
                      (iterate frag_add {j | &0 <= j /\ j <= i - &1}
                         (\j. frag_cmul (sign_power j)
                                ((f:int->int->A frag) (i - &1) j)))))
            (iterate frag_add {i | &0 <= i /\ i <= n}
               (\i. frag_cmul (-- &1) (b (i - &1)))))
         (iterate frag_add {i | &0 <= i /\ i <= n}
            (\i. if i < n then b i else e)))
      (iterate frag_add {i | &0 <= i /\ i <= n}
         (\i. frag_cmul (sign_power (i + &1))
                (iterate frag_add {m | i + &1 <= m /\ m <= n}
                   (\m. frag_cmul (sign_power (m + &1)) (f i
                     m)))))` THEN
  CONJ_TAC THENL
   [SIMP_TAC[GSYM(MATCH_MP ITERATE_OP MONOIDAL_FRAG_ADD);
     FINITE_INT_SEG]
    THEN MATCH_MP_TAC(MATCH_MP ITERATE_EQ MONOIDAL_FRAG_ADD) THEN
    X_GEN_TAC `i:int` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[SIGN_POWER_SHIFTS] THEN
    MP_TAC(SPEC `i:int` (CONJUNCT1 SIGN_POWER_VALUES)) THEN
    REWRITE_TAC[FRAG_MODULE `!c x y:A frag.
      frag_cmul c (frag_add x y) = frag_add (frag_cmul c x)
        (frag_cmul c y)`; FRAG_CMUL_CMUL] THEN
    DISCH_TAC THEN
    ASM_REWRITE_TAC[INT_ARITH `--a * a = --(a * a):int`;
      INT_ARITH `--a * --a = a * a:int`] THEN
    CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  (* the parts of b: - b (-1) - sum b + sum b + e *)
  SUBGOAL_THEN
   `iterate frag_add {i | &0 <= i /\ i <= n}
      (\i. frag_cmul (-- &1) ((b:int->A frag) (i - &1))) =
    frag_cmul (-- &1)
      (frag_add (b (-- &1))
         (iterate frag_add {i | &0 <= i /\ i <= n - &1} b))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`\i. frag_cmul (-- &1) ((b:int->A frag) (i - &1))`;
      `&0`; `&1`; `n:int`] SEG_SPLIT_FRAG) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[INT_SUB_REFL; SEG_SING_FRAG] THEN
    MP_TAC(ISPECL [`b:int->A frag`; `&0`; `n - &1`] SEG_SHIFT_FRAG) THEN
    REWRITE_TAC[INT_ARITH `&0 + &1 = &1:int`;
      INT_ARITH `(n - &1) + &1 = n:int`] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[FRAG_MODULE `!c x y:A frag.
      frag_cmul c (frag_add x y) = frag_add (frag_cmul c x)
        (frag_cmul c y)`; FRAG_CMUL_SUM;
      INT_ARITH `&0 - &1 = -- &1:int`] THEN
    CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `iterate frag_add {i | &0 <= i /\ i <= n}
      (\i. if i < n then (b:int->A frag) i else e) =
    frag_add (iterate frag_add {i | &0 <= i /\ i <= n - &1} b) e`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`\i. if i < n then (b:int->A frag) i else e`;
      `&0`; `n:int`; `n:int`] SEG_SPLIT_FRAG) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[SEG_SING_FRAG; INT_LT_REFL] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC(MATCH_MP ITERATE_EQ MONOIDAL_FRAG_ADD) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  (* the parts of f, over the pairs (i, m) with 0 <= i <= n - 1 *)
  SUBGOAL_THEN
   `frag_add
      (iterate frag_add {i | &0 <= i /\ i <= n}
         (\i. frag_cmul (sign_power (i + &1))
                (iterate frag_add {j | &0 <= j /\ j <= i - &1}
                   (\j. frag_cmul (sign_power j)
                          ((f:int->int->A frag) (i - &1) j)))))
      (iterate frag_add {i | &0 <= i /\ i <= n}
         (\i. frag_cmul (sign_power (i + &1))
                (iterate frag_add {m | i + &1 <= m /\ m <= n}
                   (\m. frag_cmul (sign_power (m + &1)) (f i m))))) =
    iterate frag_add {i | &0 <= i /\ i <= n - &1}
      (\i. iterate frag_add {m | &0 <= m /\ m <= n}
             (\m. frag_cmul (sign_power (i + m)) (f i m)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\i. frag_cmul (sign_power (i + &1))
                (iterate frag_add {j | &0 <= j /\ j <= i - &1}
                   (\j. frag_cmul (sign_power j)
                          ((f:int->int->A frag) (i - &1) j)))`;
      `&0`; `&1`; `n:int`] SEG_SPLIT_FRAG) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[INT_SUB_REFL; SEG_SING_FRAG] THEN
    SIMP_TAC[SEG_EMPTY_FRAG; INT_ARITH `&0 - &1 < &0:int`] THEN
    MP_TAC(ISPECL [`\i. frag_cmul (sign_power (i + &2))
                (iterate frag_add {j | &0 <= j /\ j <= i}
                   (\j. frag_cmul (sign_power j)
                          ((f:int->int->A frag) i j)))`;
      `&0`; `n - &1`] SEG_SHIFT_FRAG) THEN
    REWRITE_TAC[INT_ARITH `&0 + &1 = &1:int`;
      INT_ARITH `(n - &1) + &1 = n:int`;
      INT_ARITH `(j - &1) + &2 = j + &1:int`] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`\i. frag_cmul (sign_power (i + &1))
                (iterate frag_add {m | i + &1 <= m /\ m <= n}
                   (\m. frag_cmul (sign_power (m + &1))
                          ((f:int->int->A frag) i m)))`;
      `&0`; `n:int`; `n:int`] SEG_SPLIT_FRAG) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[SEG_SING_FRAG] THEN
    SIMP_TAC[SEG_EMPTY_FRAG; INT_ARITH `n < n + &1:int`] THEN
    REWRITE_TAC[FRAG_MODULE `frag_cmul c (frag_0:A frag) = frag_0`;
      FRAG_MODULE `frag_add (frag_0:A frag) x = x`;
      FRAG_MODULE `frag_add x (frag_0:A frag) = x`] THEN
    SIMP_TAC[GSYM(MATCH_MP ITERATE_OP MONOIDAL_FRAG_ADD);
      FINITE_INT_SEG]
    THEN MATCH_MP_TAC(MATCH_MP ITERATE_EQ MONOIDAL_FRAG_ADD) THEN
    X_GEN_TAC `i:int` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`\m. frag_cmul (sign_power (i + m))
      ((f:int->int->A frag) i m)`; `&0`; `i + &1`; `n:int`]
      SEG_SPLIT_FRAG) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[INT_ARITH `(i + &1) - &1 = i:int`; FRAG_CMUL_SUM] THEN
    BINOP_TAC THEN
      MATCH_MP_TAC(MATCH_MP ITERATE_EQ MONOIDAL_FRAG_ADD) THEN
    REWRITE_TAC[FRAG_CMUL_CMUL] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[SIGN_POWER_SHIFTS; SIGN_POWER_ADD] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  (* the double sum of the right side, swapped *)
  SUBGOAL_THEN
   `iterate frag_add {m | &0 <= m /\ m <= n}
      (\m. frag_cmul (sign_power m)
             (iterate frag_add {i | &0 <= i /\ i <= n - &1}
                (\i. frag_cmul (sign_power (i + &1))
                       ((f:int->int->A frag) i m)))) =
    frag_cmul (-- &1)
      (iterate frag_add {i | &0 <= i /\ i <= n - &1}
         (\i. iterate frag_add {m | &0 <= m /\ m <= n}
                (\m. frag_cmul (sign_power (i + m)) (f i m))))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FRAG_CMUL_SUM; FRAG_CMUL_CMUL] THEN
    MP_TAC(ISPECL [`\m i. frag_cmul (sign_power m * sign_power (i + &1))
        ((f:int->int->A frag) i m)`;
      `{m:int | &0 <= m /\ m <= n}`; `{i:int | &0 <= i /\ i <= n - &1}`]
      (MATCH_MP ITERATE_SWAP MONOIDAL_FRAG_ADD)) THEN
    REWRITE_TAC[FINITE_INT_SEG] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC(MATCH_MP ITERATE_EQ MONOIDAL_FRAG_ADD) THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC(MATCH_MP ITERATE_EQ MONOIDAL_FRAG_ADD) THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[FRAG_CMUL_CMUL] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[SIGN_POWER_SHIFTS; SIGN_POWER_ADD] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> REWRITE_TAC[GSYM th]) THEN
  MATCH_ACCEPT_TAC(FRAG_MODULE `!p q c e d:A frag.
    frag_add (frag_add (frag_add p (frag_cmul (-- &1) (frag_add d c)))
      (frag_add c e)) q =
    frag_sub (frag_sub e d) (frag_cmul (-- &1) (frag_add p q))`));;

(* an action on a face d_j y is the action on y of delta^j composed with
   the list (Lemma "The action" (b), (c)) *)
let ACTION_THROUGH_FACE = prove
 (`!X n y j mu.
     valid_simplicial_set X /\ abstract_member X (n + &1) y /\
     &0 <= j /\ j <= n + &1 /\ monotone_list n mu
     ==> abstract_action X n (abstract_face X j (n + &1) y) mu =
         abstract_action X (n + &1) y
           (compose_monotone (face_monotone (n + &1) j) mu)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`n:int`; `mu:int list`] MONOTONE_LIST_RANGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`X:simplicial_set`; `n + &1`; `y:abstract_simplex`;
    `j:int`] ABSTRACT_FACE_AS_ACTION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  MP_TAC(SPECL [`n + &1`; `j:int`] FACE_MONOTONE_FACTS) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(ISPECL [`X:simplicial_set`; `n + &1`; `y:abstract_simplex`;
    `face_monotone (n + &1) j`; `mu:int list`] ACTION_COMPOSE) THEN
  ASM_REWRITE_TAC[INT_ARITH `(n + &1) - &1 = n`]);;

(* the faces of the term z_i = (y . mu_i, s_i g) of h_tilde (y, g) in T,
   for 0 <= i <= n and 0 <= j <= n + 1: (d_j y . mu'_(i-1), s_(i-1) d_j
   g) for j < i, (y . nu_(i-1), g) for j = i, (y . nu_i, g) for j = i +
   1 <= n, (d_(n+1) y, tau_(n+1) (y) * g) for j = n + 1 and i = n, and
   (d_(j-1) y . mu'_i, s_i d_(j-1) g) otherwise (proof of Lemma tilde
   (b)).  The proof takes about 10 s: no step takes a second, but
   there are about 110 calls of ASM_ARITH_TAC on the bounds of the
   indices, on goals with some 30 assumptions *)
let TILDE_TERM_FACES = prove
 (`!X n y g i j.
     valid_simplicial_set X /\ reduced_simplicial_set X /\
     (!x. ~simplicial_member X (&1) x) /\
     abstract_member X (n + &1) y /\
     abstract_member (group_simplicial_set (loop_group X)) n g /\
     &0 <= i /\ i <= n /\ &0 <= j /\ j <= n + &1
     ==> abstract_frag
           (abstract_face
              (twisted_product (canonical_twisting X (loop_group X)))
              j (n + &1)
              (product_simplex
                 (abstract_action X (n + &1) y
                    (list_init (n + &2) (\k. if k <= i then k
                      else n + &1)))
                 (degenerate_once i g))) =
         if j < i then
           pair_frag
             (abstract_action X n (abstract_face X j (n + &1) y)
                (list_init (n + &1) (\k. if k <= i - &1 then k else n)))
             (degenerate_once (i - &1)
                (abstract_face (group_simplicial_set (loop_group X))
                   j n g))
         else if j = i then
           pair_frag
             (abstract_action X (n + &1) y
                (list_init (n + &1)
                   (\k. if k <= i - &1 then k else n + &1)))
             g
         else if j = i + &1 /\ j <= n then
           pair_frag
             (abstract_action X (n + &1) y
                (list_init (n + &1) (\k. if k <= i then k else n + &1)))
             g
         else if j = n + &1 /\ i = n then
           pair_frag (abstract_face X (n + &1) (n + &1) y)
             (simplicial_product (loop_group X) n
                (twist (canonical_twisting X (loop_group X)) (n + &1) y)
                g)
         else
           pair_frag
             (abstract_action X n (abstract_face X (j - &1) (n + &1) y)
                (list_init (n + &1) (\k. if k <= i then k else n)))
             (degenerate_once i
                (abstract_face (group_simplicial_set (loop_group X))
                   (j - &1) n g))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `X:simplicial_set` LOOP_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`group_simplicial_set (loop_group X)`; `n:int`;
    `g:abstract_simplex`] ABSTRACT_MEMBER_DIMENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `GF = group_simplicial_set (loop_group X)` THEN
  (* the parts of the term *)
  MP_TAC(ISPECL [`n + &1`; `n + &2`;
    `\k:int. if k <= i then k else n + &1`]
      MONOTONE_LIST_INIT_RANGE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_ARITH_TAC;
      GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[] THEN
      COND_CASES_TAC THEN ASM_ARITH_TAC;
      GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[] THEN
      REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC];
    STRIP_TAC] THEN
  ABBREV_TAC `u = abstract_action X (n + &1) y
    (list_init (n + &2) (\k. if k <= i then k else n + &1))` THEN
  SUBGOAL_THEN `abstract_member X (n + &1) u /\
                abstract_member GF (n + &1) (degenerate_once i g)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [EXPAND_TAC "u" THEN
      MP_TAC(ISPECL [`X:simplicial_set`; `n + &1`; `y:abstract_simplex`;
        `list_init (n + &2) (\k:int. if k <= i then k else n + &1)`]
        ACTION_MEMBER) THEN
      ASM_REWRITE_TAC[INT_ARITH `(n + &2) - &1 = n + &1`];
      MATCH_MP_TAC DEGENERATE_ONCE_MEMBER THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "GF" THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  (* the face j of u is y on the list mu_i o delta^j *)
  SUBGOAL_THEN
   `abstract_face X j (n + &1) u =
    abstract_action X (n + &1) y
      (list_init (n + &1)
         (\k. if (if k < j then k else k + &1) <= i
              then (if k < j then k else k + &1) else n + &1))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`X:simplicial_set`; `n + &1`; `u:abstract_simplex`;
      `j:int`] ABSTRACT_FACE_AS_ACTION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    MP_TAC(SPECL [`n + &1`; `j:int`] FACE_MONOTONE_FACTS) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
    EXPAND_TAC "u" THEN
    MP_TAC(ISPECL [`X:simplicial_set`; `n + &1`; `y:abstract_simplex`;
      `list_init (n + &2) (\k:int. if k <= i then k else n + &1)`;
      `face_monotone (n + &1) j`] ACTION_COMPOSE) THEN
    ASM_REWRITE_TAC[INT_ARITH `(n + &2) - &1 = n + &1`] THEN
    DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[face_monotone] THEN
    W(MP_TAC o PART_MATCH (lhand o rand)
      COMPOSE_LIST_INIT o lhand o snd)
    THEN ANTS_TAC THENL
     [CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[] THEN
      COND_CASES_TAC THEN ASM_ARITH_TAC;
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]];
    ALL_TAC] THEN
  (* the faces of s_i g *)
  MP_TAC(ISPECL [`GF:simplicial_set`; `n:int`; `g:abstract_simplex`;
    `j:int`; `i:int`] FACES_OF_DEGENERACY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [VALID_SIMPLICIAL_SET_ALT] o
      check (fun th -> concl th = `valid_simplicial_set GF`)) THEN
    SIMP_TAC[];
    DISCH_TAC] THEN
  (* the lists of the cases *)
  SUBGOAL_THEN
   `!h j'. (!k. &0 <= k /\ k < n + &1 ==> &0 <= h k /\ h k <= n) /\
           (!k. &0 <= k /\ k + &1 < n + &1 ==> h k <= h (k + &1)) /\
           (!k. &0 <= k /\ k < n + &1
                ==> (if h k < j' then h k else h k + &1) =
                    (if (if k < j then k else k + &1) <= i
                     then (if k < j then k else k + &1) else n + &1)) /\
           &0 <= j' /\ j' <= n + &1
           ==> abstract_action X n (abstract_face X j' (n + &1) y)
                 (list_init (n + &1) h) =
               abstract_action X (n + &1) y
                 (list_init (n + &1)
                    (\k. if (if k < j then k else k + &1) <= i
                         then (if k < j then k else k + &1)
                         else n + &1))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`n:int`; `n + &1`; `h:int->int`]
      MONOTONE_LIST_INIT_RANGE) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[] THEN ASM_ARITH_TAC; STRIP_TAC] THEN
    ASM_SIMP_TAC[ACTION_THROUGH_FACE] THEN AP_TERM_TAC THEN
    MP_TAC(SPECL [`n + &1`; `j':int`] FACE_MONOTONE_FACTS) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
    REWRITE_TAC[LIST_EQ_INT] THEN
    ASM_REWRITE_TAC[COMPOSE_MONOTONE_INT] THEN
    ASM_SIMP_TAC[LIST_LENGTH_LIST_INIT;
      INT_ARITH `&0 <= n ==> &0 <= n + &1`] THEN
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[COMPOSE_MONOTONE_INT; LIST_NTH_LIST_INIT] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i':int` o check (fun th ->
      can (term_match [] `!k. &0 <= k /\ k < n + &1
        ==> &0 <= h k /\ h k <= n`) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(h:int->int) i'` o check (fun th ->
      can (term_match [] `!k. &0 <= k /\ k < n + &1 ==>
        list_nth (face_monotone (n + &1) j') k =
        (if k < j' then k else k + &1)`) (concl th))) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* the faces of the product *)
  MP_TAC(ISPECL [`X:simplicial_set`; `loop_group X`;
    `\n:int y. Absm (Dgop []) (Loop [(Absm (Dgop []) y,&1)])`; `n + &1`;
    `u:abstract_simplex`; `degenerate_once i g`]
      TWISTED_PRODUCT_FACE) THEN
  ASM_REWRITE_TAC[GSYM canonical_twisting; INT_ARITH `&1 <= n + &1 <=>
    &0 <= n`; INT_ARITH `(n + &1) - &1 = n`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  REWRITE_TAC[GSYM pair_frag] THEN
  ASM_CASES_TAC `j <= n` THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `j:int` o check
     (is_forall o concl)) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[GSYM pair_frag] THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `j < i` THEN ASM_REWRITE_TAC[] THENL
     [AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      REPEAT STRIP_TAC THEN REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    ASM_CASES_TAC `j:int = i` THEN ASM_REWRITE_TAC[] THENL
     [AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
      MATCH_MP_TAC LIST_INIT_EQ THEN REPEAT STRIP_TAC THEN
      REWRITE_TAC[] THEN REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    ASM_CASES_TAC `j:int = i + &1` THEN ASM_REWRITE_TAC[] THENL
     [AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
      MATCH_MP_TAC LIST_INIT_EQ THEN REPEAT STRIP_TAC THEN
      REWRITE_TAC[] THEN REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[INT_ARITH `j <= n ==> ~(j = n + &1)`] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
      COND_CASES_TAC THEN ASM_ARITH_TAC;
      REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
      REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC;
      REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
      REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC;
      ASM_ARITH_TAC; ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `j = n + &1` SUBST_ALL_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[INT_ARITH `~(n + &1 < i) <=> i <= n + &1`;
    INT_ARITH `n + &1 = i <=> i = n + &1`;
    INT_ARITH `n + &1 = i + &1 <=> i = n`;
    INT_ARITH `~(n + &1 <= n)`; INT_ARITH `(n + &1) - &1 = n`] THEN
  ASM_SIMP_TAC[INT_ARITH `i <= n ==> i <= n + &1 /\ ~(i = n + &1)`] THEN
  ASM_CASES_TAC `i:int = n` THEN ASM_REWRITE_TAC[] THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN `u:abstract_simplex = y` SUBST_ALL_TAC THENL
     [FIRST_X_ASSUM(fun th ->
        if is_eq(concl th) && rhs(concl th) = `u:abstract_simplex`
        then SUBST1_TAC(SYM th) else failwith "u") THEN
      MP_TAC(ISPECL [`X:simplicial_set`; `n + &1`; `y:abstract_simplex`]
        ACTION_ELEMENTARY) THEN
      ASM_REWRITE_TAC[identity_monotone] THEN
      DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV
        [GSYM(CONJUNCT1 th)])
      THEN AP_TERM_TAC THEN
      REWRITE_TAC[INT_ARITH `(n + &1) + &1 = n + &2`] THEN
      MATCH_MP_TAC LIST_INIT_EQ THEN REPEAT STRIP_TAC THEN
      REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[INT_ARITH `~(n + &1 < n)`; pair_frag] THEN
    AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`X:simplicial_set`; `n + &1`; `y:abstract_simplex`;
      `n + &1`] ABSTRACT_FACE_AS_ACTION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN AP_TERM_TAC THEN
    REWRITE_TAC[face_monotone] THEN MATCH_MP_TAC LIST_INIT_EQ THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  (* the last face for i < n: the twist of y . mu_i is e_n *)
  SUBGOAL_THEN `i < n` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[INT_ARITH `i < n ==> ~(n + &1 < i) /\ ~(n + &1 = i) /\
    ~(n + &1 = i + &1) /\ ~(i = n)`] THEN
  SUBGOAL_THEN `twist (canonical_twisting X (loop_group X)) (n + &1) u =
                simplicial_unit (loop_group X) n` SUBST1_TAC THENL
   [FIRST_X_ASSUM(fun th ->
      if is_eq(concl th) && rhs(concl th) = `u:abstract_simplex`
      then SUBST1_TAC(SYM th) else failwith "u") THEN
    REWRITE_TAC[canonical_twisting] THEN
    MP_TAC(ISPECL [`X:simplicial_set`; `loop_group X`;
      `\n:int y. Absm (Dgop []) (Loop [(Absm (Dgop []) y,&1)])`;
      `n + &1`; `n + &1`; `y:abstract_simplex`;
      `list_init (n + &2) (\k:int. if k <= i then k else n + &1)`]
      TWIST_REPEATS_INT) THEN
    ASM_REWRITE_TAC[GSYM canonical_twisting;
      INT_ARITH `(n + &1) - &1 = n`; INT_ARITH `(n + &1) + &1 = n + &2`]
    THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand)
      REPEATS_AT_LIST_INIT o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN
      ASM_SIMP_TAC[INT_OF_NUM_OF_INT] THEN ASM_ARITH_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[INT_OF_NUM_OF_INT] THEN
    REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`loop_group X`; `n:int`;
    `degenerate_once i (abstract_face GF n n g)`]
    SIMPLICIAL_GROUP_UNIT_INVERSE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`GF:simplicial_set`; `n - &1`;
      `abstract_face GF n n g`; `i:int`] DEGENERATE_ONCE_MEMBER) THEN
    REWRITE_TAC[INT_ARITH `n - &1 + &1 = n`] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ALL_TAC; ASM_ARITH_TAC] THEN
    MATCH_MP_TAC ABSTRACT_FACE_MEMBER THEN ASM_REWRITE_TAC[] THEN
    ASM_ARITH_TAC;
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2 th)])] THEN
  REWRITE_TAC[pair_frag] THEN AP_TERM_TAC THEN AP_THM_TAC THEN
  AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    COND_CASES_TAC THEN ASM_ARITH_TAC;
    REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC;
    REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC;
    ASM_ARITH_TAC; ASM_ARITH_TAC]);;

(* Lemma tilde (b), bp-m8.tex: d h_tilde (y, g) + sum_m (-1)^m h_tilde
   (d_m y, d_m g) = (d_(n+1) y, tau_(n+1) (y) * g) - (b_n, g), the sum
   absent for n = 0 *)
let TILDE_FRAG_BOUNDARY = prove
 (`!X n y g.
     valid_simplicial_set X /\ reduced_simplicial_set X /\
     (!x. ~simplicial_member X (&1) x) /\
     abstract_member X (n + &1) y /\
     abstract_member (group_simplicial_set (loop_group X)) n g
     ==> frag_add
           (SND (complex_of (chains (twisted_product
                                       (canonical_twisting X
                                          (loop_group X)))))
              (n + &1) (tilde_frag X n y g))
           (if n = &0 then frag_0
            else ITLIST (\m c. frag_add
                                 (frag_cmul (sign_power m)
                                    (tilde_frag X (n - &1)
                                       (abstract_face X m (n + &1) y)
                                       (abstract_face
                                          (group_simplicial_set
                                             (loop_group X)) m n g)))
                                 c)
                        (list_init (n + &1) (\m. m)) frag_0) =
         frag_sub
           (pair_frag (abstract_face X (n + &1) (n + &1) y)
              (simplicial_product (loop_group X) n
                 (twist (canonical_twisting X (loop_group X))
                   (n + &1) y)
                 g))
           (pair_frag (degenerate_base_point X n) g)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `X:simplicial_set` LOOP_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`group_simplicial_set (loop_group X)`; `n:int`;
    `g:abstract_simplex`] ABSTRACT_MEMBER_DIMENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  (* d of the terms z_i, by the faces in T *)
  SUBGOAL_THEN
   `SND (complex_of (chains (twisted_product
      (canonical_twisting X (loop_group X))))) (n + &1)
      (tilde_frag X n y g) =
    iterate frag_add {i | &0 <= i /\ i < n + &1}
      (\i. frag_cmul (sign_power (i + &1))
         (iterate frag_add {j | &0 <= j /\ j <= n + &1}
            (\j. frag_cmul (sign_power j)
               (abstract_frag
                  (abstract_face
                     (twisted_product (canonical_twisting X
                        (loop_group X)))
                     j (n + &1)
                     (product_simplex
                        (abstract_action X (n + &1) y
                           (list_init (n + &2) (\k. if k <= i then k
                             else n + &1)))
                        (degenerate_once i g)))))))`
  SUBST1_TAC THENL
   [REWRITE_TAC[tilde_frag; SND_COMPLEX_OF; FRAG_EXTEND_ITLIST_ADD;
      FRAG_EXTEND_CMUL] THEN
    REWRITE_TAC[GSYM SND_COMPLEX_OF; ITLIST_LIST_INIT] THEN
    MATCH_MP_TAC(MATCH_MP ITERATE_EQ MONOIDAL_FRAG_ADD) THEN
    X_GEN_TAC `i:int` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`n + &1`; `n + &2`;
      `\k:int. if k <= i then k else n + &1`] MONOTONE_LIST_INIT_RANGE)
    THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_ARITH_TAC;
        GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[] THEN
        COND_CASES_TAC THEN ASM_ARITH_TAC;
        GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[] THEN
        REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC];
      STRIP_TAC] THEN
    MP_TAC(ISPECL [`X:simplicial_set`; `n + &1`; `y:abstract_simplex`;
      `list_init (n + &2) (\k:int. if k <= i then k else n + &1)`]
      ACTION_MEMBER) THEN
    ASM_REWRITE_TAC[INT_ARITH `(n + &2) - &1 = n + &1`] THEN
      DISCH_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) LOOP_TOTAL_DIFFERENTIAL o
      lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC DEGENERATE_ONCE_MEMBER THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[FACE_SUM_ITERATE] THEN
    COND_CASES_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[]];
    ALL_TAC] THEN
  (* the double sum *)
  MP_TAC(ISPECL [`n:int`;
    `\i m. pair_frag
       (abstract_action X n (abstract_face X m (n + &1) y)
          (list_init (n + &1) (\k. if k <= i then k else n)))
       (degenerate_once i
          (abstract_face (group_simplicial_set (loop_group X)) m n g))`;
    `\k. pair_frag
       (abstract_action X (n + &1) y
          (list_init (n + &1) (\t. if t <= k then t else n + &1))) g`;
    `pair_frag (abstract_face X (n + &1) (n + &1) y)
       (simplicial_product (loop_group X) n
          (twist (canonical_twisting X (loop_group X)) (n + &1) y) g)`;
    `\i j. abstract_frag
       (abstract_face
          (twisted_product (canonical_twisting X (loop_group X)))
          j (n + &1)
          (product_simplex
             (abstract_action X (n + &1) y
                (list_init (n + &2) (\k. if k <= i then k else n + &1)))
             (degenerate_once i g)))`] TILDE_DOUBLE_SUM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `y:abstract_simplex`;
      `g:abstract_simplex`; `i:int`; `j:int`] TILDE_TERM_FACES) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC;
    DISCH_THEN(SUBST1_TAC o BETA_RULE)] THEN
  (* b (-1) = (b_n, g) *)
  SUBGOAL_THEN
   `abstract_action X (n + &1) y
      (list_init (n + &1) (\t. if t <= -- &1 then t else n + &1)) =
    degenerate_base_point X n`
  SUBST1_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `abstract_action X (n + &1) y
      (list_init (n + &1) (\t. n + &1))` THEN
    CONJ_TAC THENL
     [AP_TERM_TAC THEN MATCH_MP_TAC LIST_INIT_EQ THEN
      GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[] THEN
      COND_CASES_TAC THEN ASM_ARITH_TAC;
      MATCH_MP_TAC REDUCED_CONSTANT_ACTION THEN ASM_REWRITE_TAC[] THEN
      ASM_ARITH_TAC];
    ALL_TAC] THEN
  (* the sum of the h_tilde (d_m y, d_m g) *)
  ASM_CASES_TAC `n = &0` THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `{i:int | &0 <= i /\ i < &0} = {}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[MATCH_MP ITERATE_CLAUSES MONOIDAL_FRAG_ADD;
      NEUTRAL_FRAG_ADD; FRAG_MODULE `frag_cmul c (frag_0:A
        frag) = frag_0`]
    THEN REWRITE_TAC[ITERATE_FRAG_ZERO] THEN CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ITLIST_LIST_INIT; tilde_frag] THEN
  REWRITE_TAC[INT_ARITH `(n - &1) + &1 = n`;
    INT_ARITH `(n - &1) + &2 = n + &1`] THEN
  MATCH_MP_TAC(FRAG_MODULE `!e b s s':A frag.
    s = s' ==> frag_add (frag_sub (frag_sub e b) s)
      s' = frag_sub e b`) THEN
  REFL_TAC);;

(* ------------------------------------------------------------------------- *)
(* Helpers for Lemma "The homotopy h_tilde" (a): the loop of                 *)
(* contraction_tilde.                                                        *)
(* ------------------------------------------------------------------------- *)

(* the members of list_init m f are the f k for 0 <= k < m *)
let MEM_LIST_INIT_ANY = prove
 (`!m (f:int->A) x.
     MEM x (list_init m f) <=> ?k. &0 <= k /\ k < m /\ x = f k`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `list_init m (f:int->A) = MAP f (list_init m (\k. k))`
  SUBST1_TAC THENL [REWRITE_TAC[MAP_LIST_INIT] THEN
    REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
  REWRITE_TAC[MEM_MAP; MEM_LIST_INIT_ID] THEN MESON_TAC[]);;

(* the degeneracy [n; ...; i + 1] of contraction_tilde_loop is valid in
   dimension n + 1 and has the members i + 1, ..., n *)
let TILDE_DGOP_VALID = prove
 (`!n i. &0 <= i /\ i <= n
         ==> degeneracy_valid (n + &1) (Dgop (list_init (n - i)
               (\t. n - t))) /\
             (!x. MEM x (list_init (n - i) (\t. n - t)) <=>
                  i + &1 <= x /\ x <= n)`,
  REPEAT STRIP_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[MEM_LIST_INIT_ANY] THEN EQ_TAC THENL
     [STRIP_TAC THEN ASM_ARITH_TAC;
      STRIP_TAC THEN EXISTS_TAC `n - x:int` THEN ASM_ARITH_TAC]] THEN
  SUBGOAL_THEN
   `!N m. &N <= m + &1
          ==> decreasing_nonnegative (list_init (&N) (\t. m - t)) /\
              ALL (\x. x <= m) (list_init (&N) (\t. m - t))`
  MP_TAC THENL
   [INDUCT_TAC THEN
    REWRITE_TAC[LIST_INIT_ZERO; decreasing_nonnegative; ALL] THEN
    X_GEN_TAC `m:int` THEN REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN
    DISCH_TAC THEN SIMP_TAC[LIST_INIT_CONS; INT_POS] THEN
    REWRITE_TAC[INT_ARITH `m - (k + &1):int = (m - &1) - k`;
      INT_SUB_RZERO; ALL; INT_LE_REFL] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `m - &1`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN CONJ_TAC THENL
     [MATCH_MP_TAC DECREASING_NONNEGATIVE_INTRO THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
        [ALL_TAC; ASM_ARITH_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o check (is_comb o concl)) THEN
      MATCH_MP_TAC MONO_ALL THEN INT_ARITH_TAC;
      FIRST_X_ASSUM(MP_TAC o check (is_comb o concl)) THEN
      MATCH_MP_TAC MONO_ALL THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`num_of_int (n - i)`; `n:int`]) THEN
  SUBGOAL_THEN `&(num_of_int (n - i)) = n - i` SUBST1_TAC THENL
   [MATCH_MP_TAC INT_OF_NUM_OF_INT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  ASM_REWRITE_TAC[degeneracy_valid] THEN
  ASM_CASES_TAC `n - i:int = &0` THENL
   [ASM_REWRITE_TAC[LIST_INIT_ZERO]; ALL_TAC] THEN
  DISJ2_TAC THEN
  SUBGOAL_THEN `n - i = (n - i - &1) + &1` SUBST1_TAC THENL
   [INT_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[LIST_INIT_CONS; INT_ARITH
    `&0 <= i /\ i <= n /\ ~(n - i = &0) ==> &0 <= n - i - &1`] THEN
  REWRITE_TAC[HD] THEN INT_ARITH_TAC);;

(* whether two degeneracies have no common index, as in the loop of
   contraction_tilde and in the product *)
let DISJOINT_INDICES_DEGENERACIES = prove
 (`!d e. disjoint_indices d e <=> disjoint_degeneracies d e`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPEC `d:degeneracy` (cases "degeneracy")) THEN
  MP_TAC(ISPEC `e:degeneracy` (cases "degeneracy")) THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[disjoint_indices;
    disjoint_degeneracies; degeneracy_indices] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN REWRITE_TAC[]);;

(* the surjection of the degeneracy [n; ...; i + 1] is 0, ..., i + 1,
   i + 1, ..., i + 1 of length n + 2 (two monotone surjections with the
   same repeats are equal, Lemma "Monotone lists" (g)) *)
let TILDE_DOWN_SURJECTION = prove
 (`!n i. &0 <= i /\ i <= n
         ==> degeneracy_surjection (n + &1)
               (Dgop (list_init (n - i) (\t. n - t))) =
             list_init (n + &2) (\t. if t <= i + &1 then t
               else i + &1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:int`; `i:int`] TILDE_DGOP_VALID) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`n + &1`; `list_init (n - i) (\t:int. n - t)`]
    DEGENERACY_SURJECTION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `list_length (list_init (n - i) (\t:int. n - t)) = n - i`
  SUBST1_TAC THENL
   [REWRITE_TAC[list_length] THEN MATCH_MP_TAC LENGTH_LIST_INIT THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[INT_ARITH `(n + &1) - (n - i):int = i + &1`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`i + &1`; `n + &2`;
    `\t:int. if t <= i + &1 then t else i + &1`]
    MONOTONE_LIST_INIT_RANGE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_ARITH_TAC;
      GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[] THEN
      COND_CASES_TAC THEN ASM_ARITH_TAC;
      GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[] THEN
      REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC];
    STRIP_TAC] THEN
  MATCH_MP_TAC MONOTONE_SURJECTION_EQ THEN
  MAP_EVERY EXISTS_TAC [`i + &1`; `i + &1`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `surjective_onto (i + &1) (list_init (n + &2)
    (\t:int. if t <= i + &1 then t else i + &1))` ASSUME_TAC THENL
   [REWRITE_TAC[surjective_onto; MEM_LIST_INIT_ANY] THEN
    X_GEN_TAC `v:int` THEN STRIP_TAC THEN EXISTS_TAC `v:int` THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[GSYM INT_OF_NUM_EQ; GSYM list_length] THEN
  CONJ_TAC THENL [INT_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `t:num` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `&(SUC t) < n + &2` THENL
   [ASM_SIMP_TAC[REPEATS_AT_LIST_INIT] THEN
    REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[repeats_at] THEN
  SUBGOAL_THEN `LENGTH (list_init (n + &2) (\t:int. if
    t <= i + &1 then t
    else i + &1)) = num_of_int (n + &2)` SUBST1_TAC THENL
   [MP_TAC(ISPECL [`n + &2`; `\t:int. if t <= i + &1 then t
     else i + &1`]
      LIST_INIT_EL) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(SUC t < num_of_int (n + &2))` (fun th ->
    REWRITE_TAC[th])
  THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN
    SUBGOAL_THEN `&(num_of_int (n + &2)) = n + &2` SUBST1_TAC THENL
     [MATCH_MP_TAC INT_OF_NUM_OF_INT THEN
       ASM_ARITH_TAC; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM INT_OF_NUM_SUC]) THEN
    ASM_ARITH_TAC);;

(* one step of contraction_tilde_loop, at i with 0 <= i <= n, where del
   is y on the vertices 0, ..., i, n + 1: del is an abstract member of
   dimension i + 1, s_n ... s_(i+1) del is y . mu_i, d_i del is y on the
   vertices 0, ..., i - 1, n + 1, and the degeneracy [n; ...; i + 1]
   grows by i (Lemma "The action" (b), (c)) *)
let TILDE_LOOP_STEP = prove
 (`!X n y i.
     valid_simplicial_set X /\ abstract_member X (n + &1) y /\
     &0 <= i /\ i <= n
     ==> abstract_member X (i + &1)
           (abstract_action X (n + &1) y
              (list_init (i + &2) (\t. if t <= i then t else
                n + &1))) /\
         degenerate (Dgop (list_init (n - i) (\t. n - t)))
           (abstract_action X (n + &1) y
              (list_init (i + &2) (\t. if t <= i then t else n + &1))) =
         abstract_action X (n + &1) y
           (list_init (n + &2) (\t. if t <= i then t else n + &1)) /\
         abstract_face X i (i + &1)
           (abstract_action X (n + &1) y
              (list_init (i + &2) (\t. if t <= i then t else n + &1))) =
         abstract_action X (n + &1) y
           (list_init ((i - &1) + &2)
              (\t. if t <= i - &1 then t else n + &1)) /\
         APPEND (list_init (n - i) (\t. n - t)) [i] =
         list_init (n - (i - &1)) (\t. n - t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`n + &1`; `i + &2`;
    `\t:int. if t <= i then t else n + &1`]
      MONOTONE_LIST_INIT_RANGE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_ARITH_TAC;
      GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[] THEN
      COND_CASES_TAC THEN ASM_ARITH_TAC;
      GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[] THEN
      REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC];
    STRIP_TAC] THEN
  ABBREV_TAC `nu = list_init (i + &2) (\t:int. if t <= i then t
    else n + &1)` THEN
  MP_TAC(ISPECL [`X:simplicial_set`; `n + &1`; `y:abstract_simplex`;
    `nu:int list`] ACTION_MEMBER) THEN
  ASM_REWRITE_TAC[INT_ARITH `(i + &2) - &1 = i + &1`] THEN
    DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [(* s_n ... s_(i+1) del *)
    MP_TAC(SPECL [`n:int`; `i:int`] TILDE_DGOP_VALID) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`X:simplicial_set`; `i + &1`;
      `abstract_action X (n + &1) y nu`] ACTION_ELEMENTARY) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`n + &1`;
      `Dgop (list_init (n - i) (\t:int.
        n - t))`] o last o CONJUNCTS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[degeneracy_length; list_length] THEN
      ASM_SIMP_TAC[LENGTH_LIST_INIT; INT_ARITH
        `i <= n ==> &0 <= n - i:int`] THEN INT_ARITH_TAC;
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_SIMP_TAC[TILDE_DOWN_SURJECTION] THEN
    MP_TAC(ISPECL [`i + &1`; `n + &2`;
      `\t:int. if t <= i + &1 then t else i + &1`]
      MONOTONE_LIST_INIT_RANGE) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_ARITH_TAC;
        GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[] THEN
        COND_CASES_TAC THEN ASM_ARITH_TAC;
        GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[] THEN
        REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC];
      STRIP_TAC] THEN
    MP_TAC(ISPECL [`X:simplicial_set`; `n + &1`; `y:abstract_simplex`;
      `nu:int list`;
      `list_init (n + &2) (\t:int. if t <= i + &1 then t else i + &1)`]
      ACTION_COMPOSE) THEN
    ASM_REWRITE_TAC[INT_ARITH `(i + &2) - &1 = i + &1`] THEN
    DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN EXPAND_TAC "nu" THEN
    W(MP_TAC o PART_MATCH (lhand o rand)
      COMPOSE_LIST_INIT o lhand o snd)
    THEN ANTS_TAC THENL
     [CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[] THEN
      COND_CASES_TAC THEN ASM_ARITH_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC LIST_INIT_EQ THEN GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC;
    (* d_i del *)
    MP_TAC(ISPECL [`X:simplicial_set`; `i + &1`;
      `abstract_action X (n + &1) y nu`; `i:int`]
      ABSTRACT_FACE_AS_ACTION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    MP_TAC(SPECL [`i + &1`; `i:int`] FACE_MONOTONE_FACTS) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
    MP_TAC(ISPECL [`X:simplicial_set`; `n + &1`; `y:abstract_simplex`;
      `nu:int list`; `face_monotone (i + &1) i`] ACTION_COMPOSE) THEN
    ASM_REWRITE_TAC[INT_ARITH `(i + &2) - &1 = i + &1`] THEN
    DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN EXPAND_TAC "nu" THEN
    REWRITE_TAC[face_monotone; INT_ARITH `(i - &1) + &2 = i + &1`] THEN
    W(MP_TAC o PART_MATCH (lhand o rand)
      COMPOSE_LIST_INIT o lhand o snd)
    THEN ANTS_TAC THENL
     [CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[] THEN
      COND_CASES_TAC THEN ASM_ARITH_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC LIST_INIT_EQ THEN GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC;
    (* the degeneracy grows by i *)
    REWRITE_TAC[INT_ARITH `n - (i - &1):int = (n - i) + &1`] THEN
    ASM_SIMP_TAC[LIST_INIT_SNOC; INT_ARITH `i <= n ==> &0 <= n - i:int`]
    THEN REWRITE_TAC[INT_ARITH `n - (n - i):int = i`]]);;

(* a sum over 0, ..., m as the sum over 0, ..., m - 1 plus the last term *)
let ITLIST_LIST_INIT_LAST = prove
 (`!(G:int->A frag) m.
     &0 <= m
     ==> ITLIST (\j c. frag_add (G j) c) (list_init (m + &1) (\t. t))
           frag_0 =
         frag_add (ITLIST (\j c. frag_add (G j) c) (list_init m (\t. t))
                     frag_0)
           (G m)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ITLIST_LIST_INIT] THEN
  SUBGOAL_THEN `{t:int | &0 <= t /\ t < m + &1} =
                m INSERT {t | &0 <= t /\ t < m}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INSERT; IN_ELIM_THM] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SIMP_TAC[MATCH_MP ITERATE_CLAUSES MONOIDAL_FRAG_ADD; FINITE_INT_SEG;
    IN_ELIM_THM; INT_LT_REFL] THEN
  CONV_TAC FRAG_MODULE);;

(* the loop of contraction_tilde, for abstract members y of X of
   dimension n + 1 and g of Y of dimension n, run from i down to -1 with
   del = y on the vertices 0, ..., i, n + 1 and the degeneracy [n; ...;
   i + 1]: it adds to acc the terms (-1)^(j+1) (y . mu_j, s_j g) for
   0 <= j <= i, as combinations of a complex c that has the generators
   Gmsm s of the members s of X x Y; by induction on i + 1 *)
let TILDE_LOOP = prove
 (`!X Y c n y g.
     valid_simplicial_set X /\ valid_simplicial_set Y /\
     (!m s. simplicial_member (product_set X Y) m s
            ==> complex_member c m (Gmsm s)) /\
     abstract_member X (n + &1) y /\ abstract_member Y n g
     ==> !k i acc.
           i = &k - &1 /\ i <= n /\
           combination_in (complex_member c) (n + &1) acc
           ==> combination_in (complex_member c) (n + &1)
                 (contraction_tilde_loop X (n + &1) g i
                    (abstract_action X (n + &1) y
                       (list_init (i + &2)
                          (\t. if t <= i then t else n + &1)))
                    (list_init (n - i) (\t. n - t)) acc) /\
               chain_of
                 (contraction_tilde_loop X (n + &1) g i
                    (abstract_action X (n + &1) y
                       (list_init (i + &2)
                          (\t. if t <= i then t else n + &1)))
                    (list_init (n - i) (\t. n - t)) acc) =
               frag_add (chain_of acc)
                 (ITLIST (\j c. frag_add
                            (frag_cmul (sign_power (j + &1))
                               (pair_frag
                                  (abstract_action X (n + &1) y
                                     (list_init (n + &2)
                                        (\t. if t <= j then t
                                             else n + &1)))
                                  (degenerate_once j g)))
                            c)
                    (list_init (i + &1) (\t. t)) frag_0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    ONCE_REWRITE_TAC[contraction_tilde_loop] THEN
    ASM_REWRITE_TAC[INT_ARITH `&0 - &1 < &0:int`;
      INT_ARITH `(&0 - &1) + &1 = &0:int`; LIST_INIT_ZERO; ITLIST] THEN
    CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN
    STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq (concl th) && lhs (concl th) = `i:int`)) THEN
  REWRITE_TAC[INT_ARITH `(&k + &1) - &1 = &k:int`] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_ARITH `(&k + &1) - &1 = &k:int`]) THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `y:abstract_simplex`;
    `&k:int`] TILDE_LOOP_STEP) THEN
  ASM_REWRITE_TAC[INT_POS] THEN STRIP_TAC THEN
  ONCE_REWRITE_TAC[contraction_tilde_loop] THEN
  REWRITE_TAC[INT_ARITH `~(&k < &0:int)`] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `a1 = abstract_action X (n + &1) y
    (list_init (n + &2) (\t. if t <= &k then t else n + &1))` THEN
  ABBREV_TAC `a2 = degenerate_once (&k) g` THEN
  (* the members a1 and a2 *)
  SUBGOAL_THEN `abstract_member X (n + &1) a1 /\
                abstract_member Y (n + &1) a2`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["a1"; "a2"] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`n + &1`; `n + &2`;
        `\t:int. if t <= &k then t else n + &1`]
        MONOTONE_LIST_INIT_RANGE) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [ASM_ARITH_TAC;
          GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[] THEN
          COND_CASES_TAC THEN ASM_ARITH_TAC;
          GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[] THEN
          REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC];
        STRIP_TAC] THEN
      MP_TAC(ISPECL [`X:simplicial_set`; `n + &1`; `y:abstract_simplex`;
        `list_init (n + &2) (\t:int. if t <= &k then t else n + &1)`]
        ACTION_MEMBER) THEN
      ASM_REWRITE_TAC[INT_ARITH `(n + &2) - &1 = n + &1`];
      MP_TAC(ISPECL [`Y:simplicial_set`; `n:int`; `g:abstract_simplex`;
        `&k:int`] DEGENERATE_ONCE_AS_ACTION) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[INT_POS]; ALL_TAC] THEN
      DISCH_THEN(ACCEPT_TAC o CONJUNCT2)];
    ALL_TAC] THEN
  (* the accumulator *)
  SUBGOAL_THEN
   `combination_in (complex_member c) (n + &1)
      (match a1 with
         Absm d1 y1 -> (match a2 with
                          Absm d2 y2 -> (if disjoint_indices d1 d2
                                         then add_combinations acc
                                              (combination_of_terms
                                               (n + &1)
                                              [sign_power (&k + &1),
                                               Gmsm (Crpr a1 a2)])
                                         else acc))) /\
    chain_of
      (match a1 with
         Absm d1 y1 -> (match a2 with
                          Absm d2 y2 -> (if disjoint_indices d1 d2
                                         then add_combinations acc
                                              (combination_of_terms
                                               (n + &1)
                                              [sign_power (&k + &1),
                                               Gmsm (Crpr a1 a2)])
                                         else acc))) =
    frag_add (chain_of acc)
      (frag_cmul (sign_power (&k + &1)) (pair_frag a1 a2))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `a1:abstract_simplex` ABSM_CASES) THEN
    DISCH_THEN(X_CHOOSE_THEN `d1:degeneracy` (X_CHOOSE_THEN `x1:simplex`
      SUBST_ALL_TAC)) THEN
    MP_TAC(ISPEC `a2:abstract_simplex` ABSM_CASES) THEN
    DISCH_THEN(X_CHOOSE_THEN `d2:degeneracy` (X_CHOOSE_THEN `x2:simplex`
      SUBST_ALL_TAC)) THEN
    MP_TAC(ISPECL [`X:simplicial_set`; `Y:simplicial_set`; `n + &1`;
      `Absm d1 x1`; `Absm d2 x2`] PAIR_FRAG_CASES) THEN
    ASM_REWRITE_TAC[absm_degeneracy] THEN
    CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
    REWRITE_TAC[DISJOINT_INDICES_DEGENERACIES] THEN
    ASM_CASES_TAC `disjoint_degeneracies d1 d2` THEN
      ASM_REWRITE_TAC[] THENL
     [STRIP_TAC THEN
      MP_TAC(ISPECL [`complex_member c`; `n + &1`;
        `[sign_power (&k + &1),Gmsm (Crpr (Absm d1 x1) (Absm d2 x2))]`]
        COMBINATION_OF_TERMS) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[MEM; PAIR_EQ] THEN REPEAT STRIP_TAC THEN
        ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_MESON_TAC[];
        STRIP_TAC] THEN
      MP_TAC(ISPECL [`complex_member c`; `n + &1`; `acc:combination`;
        `combination_of_terms (n + &1)
           [sign_power (&k + &1),
             Gmsm (Crpr (Absm d1 x1) (Absm d2 x2))]`]
        COMBINATION_ADD) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[terms_chain]
      THEN CONV_TAC FRAG_MODULE;
      DISCH_THEN SUBST1_TAC THEN CONV_TAC FRAG_MODULE];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`&k - &1:int`;
    `match a1 with
       Absm d1 y1 -> (match a2 with
                        Absm d2 y2 -> (if disjoint_indices d1 d2
                                       then add_combinations acc
                                            (combination_of_terms
                                             (n + &1)
                                            [sign_power (&k + &1),
                                             Gmsm (Crpr a1 a2)])
                                       else acc))`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[INT_ARITH `(&k - &1) + &1 = &k:int`] THEN
  ASM_SIMP_TAC[ITLIST_LIST_INIT_LAST; INT_POS] THEN
  CONV_TAC FRAG_MODULE);;

(* ------------------------------------------------------------------------- *)
(* Lemma "The homotopy h_tilde" (c).                                         *)
(* ------------------------------------------------------------------------- *)

(* a pair (a . mu, s_t v) where mu repeats at t is 0: both are
   degeneracies s_t (Lemma "The action" (e), Lemma "Product simplices"
   (d)) *)
let PAIR_ACTION_COMMON_REPEAT = prove
 (`!X Y m a mu n v t.
     valid_simplicial_set X /\ valid_simplicial_set Y /\
     abstract_member X m a /\ monotone_list m mu /\
     list_length mu = n + &1 /\ repeats_at mu t /\
     abstract_member Y (n - &1) v
     ==> pair_frag (abstract_action X m a mu) (degenerate_once (&t) v) =
         frag_0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`X:simplicial_set`; `m:int`; `a:abstract_simplex`;
    `mu:int list`; `t:num`] ACTION_REPEATS) THEN
  ASM_REWRITE_TAC[INT_ARITH `(n + &1) - &2 = n - &1`] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:abstract_simplex` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[pair_frag] THEN
  MP_TAC(ISPECL [`X:simplicial_set`; `Y:simplicial_set`;
    `n:int`; `&t:int`;
    `b:abstract_simplex`; `v:abstract_simplex`]
    PRODUCT_SIMPLEX_COMMON_REPEAT) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_REWRITE_TAC[INT_POS] THEN
  UNDISCH_TAC `repeats_at mu t` THEN REWRITE_TAC[repeats_at] THEN
  UNDISCH_TAC `list_length (mu:int list) = n + &1` THEN
  REWRITE_TAC[list_length] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_LT; GSYM INT_OF_NUM_SUC] THEN
  INT_ARITH_TAC);;

(* the term i of h_tilde (s_j y0, s_j g0) is 0, for abstract members y0
   of dimension n and g0 of dimension n - 1, 0 <= j <= n - 1 and 0 <= i
   <= n: it is the pair of y0 . (sigma^j o mu_i) and s_i s_j g0, both
   degeneracies s_(j+1) for i <= j and s_j for i > j (proof of Lemma
   tilde (c)) *)
let TILDE_TERM_DEGENERATE_ONCE = prove
 (`!X Y n y0 g0 i j.
     valid_simplicial_set X /\ valid_simplicial_set Y /\
     abstract_member X n y0 /\ abstract_member Y (n - &1) g0 /\
     &0 <= j /\ j <= n - &1 /\ &0 <= i /\ i <= n
     ==> pair_frag
           (abstract_action X (n + &1) (degenerate_once j y0)
              (list_init (n + &2) (\k. if k <= i then k else n + &1)))
           (degenerate_once i (degenerate_once j g0)) = frag_0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`X:simplicial_set`; `n:int`; `y0:abstract_simplex`;
    `j:int`] DEGENERATE_ONCE_AS_ACTION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  MP_TAC(SPECL [`n:int`; `n:int`;
    `j:int`] DEGENERACY_MONOTONE_FACTS) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(ISPECL [`n + &1`; `n + &2`;
    `\k:int. if k <= i then k else n + &1`]
      MONOTONE_LIST_INIT_RANGE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_ARITH_TAC;
      GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[] THEN
      COND_CASES_TAC THEN ASM_ARITH_TAC;
      GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[] THEN
      REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC];
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`X:simplicial_set`; `n:int`; `y0:abstract_simplex`;
    `degeneracy_monotone n j`;
    `list_init (n + &2) (\k:int. if k <= i then k else n + &1)`]
    ACTION_COMPOSE) THEN
  ASM_REWRITE_TAC[INT_ARITH `(n + &2) - &1 = n + &1`] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `compose_monotone (degeneracy_monotone n j)
      (list_init (n + &2) (\k. if k <= i then k else n + &1)) =
    list_init (n + &2)
      (\k. if k <= i then (if k <= j then k else k - &1) else n)`
  SUBST1_TAC THENL
   [REWRITE_TAC[degeneracy_monotone] THEN
    W(MP_TAC o PART_MATCH (lhand o rand)
      COMPOSE_LIST_INIT o lhand o snd)
    THEN ANTS_TAC THENL
     [CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[] THEN
      COND_CASES_TAC THEN ASM_ARITH_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC LIST_INIT_EQ THEN GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`n:int`; `n + &2`;
    `\k:int. if k <= i then (if k <= j then k else k - &1) else n`]
    MONOTONE_LIST_INIT_RANGE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_ARITH_TAC;
      GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[] THEN
      REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC;
      GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[] THEN
      REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC];
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`Y:simplicial_set`; `n - &1`; `g0:abstract_simplex`]
    DEGENERACIES_COMMUTE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `?J. j = &J` (X_CHOOSE_THEN `J:num` SUBST_ALL_TAC) THENL
   [EXISTS_TAC `num_of_int j` THEN ASM_SIMP_TAC[INT_OF_NUM_OF_INT];
    ALL_TAC] THEN
  ASM_CASES_TAC `i <= &J` THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`i:int`; `&J:int`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[INT_OF_NUM_SUC; GSYM INT_OF_NUM_ADD] THEN
    MATCH_MP_TAC PAIR_ACTION_COMMON_REPEAT THEN
    MAP_EVERY EXISTS_TAC [`Y:simplicial_set`; `n + &1`] THEN
    ASM_REWRITE_TAC[INT_ARITH `(n + &1) + &1 = n + &2`;
      INT_ARITH `(n + &1) - &1 = n`] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN
      W(MP_TAC o PART_MATCH (lhand o rand)
        REPEATS_AT_LIST_INIT o snd) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN ASM_ARITH_TAC;
        DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN
      REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC;
      MP_TAC(ISPECL [`Y:simplicial_set`;
        `n - &1`] DEGENERATE_ONCE_MEMBER)
      THEN REWRITE_TAC[INT_ARITH `n - &1 + &1 = n`] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        ASM_ARITH_TAC];
    FIRST_X_ASSUM(MP_TAC o SPECL [`&J:int`; `i - &1`]) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[INT_ARITH `(i - &1) + &1 = i`] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC PAIR_ACTION_COMMON_REPEAT THEN
    MAP_EVERY EXISTS_TAC [`Y:simplicial_set`; `n + &1`] THEN
    ASM_REWRITE_TAC[INT_ARITH `(n + &1) + &1 = n + &2`;
      INT_ARITH `(n + &1) - &1 = n`] THEN
    CONJ_TAC THENL
     [W(MP_TAC o PART_MATCH (lhand o rand)
       REPEATS_AT_LIST_INIT o snd) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN ASM_ARITH_TAC;
        DISCH_THEN SUBST1_TAC] THEN
      REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC;
      MP_TAC(ISPECL [`Y:simplicial_set`;
        `n - &1`] DEGENERATE_ONCE_MEMBER)
      THEN REWRITE_TAC[INT_ARITH `n - &1 + &1 = n`] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        ASM_ARITH_TAC]]);;

(* a sum over 0, ..., m - 1 of terms that are all 0 is 0 *)
let ITLIST_LIST_INIT_ZERO = prove
 (`!m (G:int->A frag).
     (!i. &0 <= i /\ i < m ==> G i = frag_0)
     ==> ITLIST (\i c. frag_add (G i) c) (list_init m (\i. i)) frag_0 =
         frag_0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`m:int`; `G:int->A frag`; `\i:int. frag_0:A frag`]
    ITLIST_LIST_INIT_EQ) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
  SPEC_TAC(`list_init m (\i:int. i)`,`l:int list`) THEN
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[ITLIST] THEN
    CONV_TAC FRAG_MODULE);;

(* Lemma tilde (c), bp-m8.tex: h_tilde (s_j y_0, s_j g_0) = 0 for
   abstract members y_0, g_0 of the dimensions n and n - 1 and 0 <= j <=
   n - 1; so h_tilde (s_n x, g) = 0 when the abstract members x and g of
   dimension n have a common degeneracy index *)
let TILDE_FRAG_DEGENERATE = prove
 (`!X n.
     valid_simplicial_set X /\ reduced_simplicial_set X /\
     (!x. ~simplicial_member X (&1) x)
     ==> (!y0 g0 j.
            abstract_member X n y0 /\
            abstract_member (group_simplicial_set (loop_group
              X)) (n - &1)
              g0 /\
            &0 <= j /\ j <= n - &1
            ==> tilde_frag X n (degenerate_once j y0)
                  (degenerate_once j g0) = frag_0) /\
         (!x g. abstract_member X n x /\
                abstract_member (group_simplicial_set
                  (loop_group X)) n g /\
                (?i. MEM i (degeneracy_indices (absm_degeneracy x)) /\
                     MEM i (degeneracy_indices (absm_degeneracy g)))
                ==> tilde_frag X n (degenerate_once n x) g = frag_0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `X:simplicial_set` LOOP_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[tilde_frag] THEN
    MATCH_MP_TAC ITLIST_LIST_INIT_ZERO THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`X:simplicial_set`;
      `group_simplicial_set (loop_group X)`; `n:int`;
      `y0:abstract_simplex`; `g0:abstract_simplex`; `i:int`; `j:int`]
      TILDE_TERM_DEGENERATE_ONCE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  DISCH_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `i:int` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`X:simplicial_set`; `n:int`; `x:abstract_simplex`]
    ABSTRACT_MEMBER_INDICES) THEN
  ASM_REWRITE_TAC[GSYM ALL_MEM] THEN
  DISCH_THEN(MP_TAC o SPEC `i:int` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`X:simplicial_set`; `n:int`; `x:abstract_simplex`;
    `i:int`] FACE_OF_DEGENERACY_INDEX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`group_simplicial_set (loop_group X)`; `n:int`;
    `g:abstract_simplex`; `i:int`] FACE_OF_DEGENERACY_INDEX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ABBREV_TAC `x0 = abstract_face X i n x` THEN
  ABBREV_TAC `g0 = abstract_face (group_simplicial_set (loop_group X))
    i n g` THEN
  SUBGOAL_THEN `abstract_member X (n - &1) x0 /\
    abstract_member (group_simplicial_set (loop_group X)) (n - &1) g0`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["x0"; "g0"] THEN CONJ_TAC THEN
    MATCH_MP_TAC ABSTRACT_FACE_MEMBER THEN ASM_REWRITE_TAC[] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`X:simplicial_set`; `n - &1`; `x0:abstract_simplex`;
    `i:int`; `n - &1`] DEGENERACIES_COMMUTE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[INT_ARITH `n - &1 + &1 = n`] THEN DISCH_TAC THEN
  ONCE_ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(fun th -> REWRITE_TAC[SYM th]) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ALL_TAC; ASM_ARITH_TAC] THEN
  MP_TAC(ISPECL [`X:simplicial_set`; `n - &1`; `x0:abstract_simplex`;
    `n - &1`] DEGENERATE_ONCE_MEMBER) THEN
  REWRITE_TAC[INT_ARITH `n - &1 + &1 = n`] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

(* Lemma tilde (d), bp-m8.tex: for a tilde term (u, v) of dimension n + 1,
   u = y . mu_i and v = s_i g, h_tilde (s_(n+1) u, v) = 0 *)
let TILDE_FRAG_TILDE_TERM = prove
 (`!X n y g i.
     valid_simplicial_set X /\ reduced_simplicial_set X /\
     (!x. ~simplicial_member X (&1) x) /\
     abstract_member X (n + &1) y /\
     abstract_member (group_simplicial_set (loop_group X)) n g /\
     &0 <= i /\ i <= n
     ==> tilde_frag X (n + &1)
           (degenerate_once (n + &1)
              (abstract_action X (n + &1) y
                 (list_init (n + &2) (\k. if k <= i then k
                   else n + &1))))
           (degenerate_once i g) = frag_0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `X:simplicial_set` LOOP_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`group_simplicial_set (loop_group X)`; `n:int`;
    `g:abstract_simplex`] ABSTRACT_MEMBER_DIMENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  (* s_(n+1) (y . mu_i) = y . nu, with nu the list mu_i one longer *)
  MP_TAC(ISPECL [`n + &1`; `n + &2`;
    `\k:int. if k <= i then k else n + &1`]
      MONOTONE_LIST_INIT_RANGE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_ARITH_TAC;
      GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[] THEN
      COND_CASES_TAC THEN ASM_ARITH_TAC;
      GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[] THEN
      REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC];
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`X:simplicial_set`; `n + &1`; `y:abstract_simplex`;
    `list_init (n + &2) (\k:int. if k <= i then k else n + &1)`]
    ACTION_MEMBER) THEN
  ASM_REWRITE_TAC[INT_ARITH `(n + &2) - &1 = n + &1`] THEN
    DISCH_TAC THEN
  MP_TAC(ISPECL [`X:simplicial_set`; `n + &1`;
    `abstract_action X (n + &1) y
       (list_init (n + &2) (\k:int. if k <= i then k else n + &1))`;
    `n + &1`] DEGENERATE_ONCE_AS_ACTION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  MP_TAC(SPECL [`n + &1`; `n + &1`; `n + &1`] DEGENERACY_MONOTONE_FACTS)
  THEN ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(ISPECL [`X:simplicial_set`; `n + &1`; `y:abstract_simplex`;
    `list_init (n + &2) (\k:int. if k <= i then k else n + &1)`;
    `degeneracy_monotone (n + &1) (n + &1)`] ACTION_COMPOSE) THEN
  ASM_REWRITE_TAC[INT_ARITH `(n + &2) - &1 = n + &1`] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `compose_monotone
      (list_init (n + &2) (\k. if k <= i then k else n + &1))
      (degeneracy_monotone (n + &1) (n + &1)) =
    list_init (n + &3) (\k. if k <= i then k else n + &1)`
  SUBST1_TAC THENL
   [REWRITE_TAC[degeneracy_monotone] THEN
    W(MP_TAC o PART_MATCH (lhand o rand)
      COMPOSE_LIST_INIT o lhand o snd)
    THEN ANTS_TAC THENL
     [CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[] THEN
      COND_CASES_TAC THEN ASM_ARITH_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[INT_ARITH `(n + &1) + &2 = n + &3`] THEN
    MATCH_MP_TAC LIST_INIT_EQ THEN GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`n + &1`; `n + &3`;
    `\k:int. if k <= i then k else n + &1`]
      MONOTONE_LIST_INIT_RANGE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_ARITH_TAC;
      GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[] THEN
      COND_CASES_TAC THEN ASM_ARITH_TAC;
      GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[] THEN
      REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC];
    STRIP_TAC] THEN
  (* the terms j *)
  REWRITE_TAC[tilde_frag; INT_ARITH `(n + &1) + &2 = n + &3`;
    INT_ARITH `(n + &1) + &1 = n + &2`] THEN
  MATCH_MP_TAC ITLIST_LIST_INIT_ZERO THEN
  X_GEN_TAC `j:int` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`n + &2`; `n + &3`;
    `\k:int. if k <= j then k else n + &2`]
    MONOTONE_LIST_INIT_RANGE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_ARITH_TAC;
      GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[] THEN
      COND_CASES_TAC THEN ASM_ARITH_TAC;
      GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[] THEN
      REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC];
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`X:simplicial_set`; `n + &1`; `y:abstract_simplex`;
    `list_init (n + &3) (\k:int. if k <= i then k else n + &1)`;
    `list_init (n + &3) (\k:int. if k <= j then k else n + &2)`]
    ACTION_COMPOSE) THEN
  ASM_REWRITE_TAC[INT_ARITH `(n + &3) - &1 = n + &2`] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `compose_monotone (list_init (n + &3) (\k. if k <= i then k
     else n + &1))
      (list_init (n + &3) (\k. if k <= j then k else n + &2)) =
    list_init (n + &3) (\k. if k <= j /\ k <= i then k else n + &1)`
  SUBST1_TAC THENL
   [W(MP_TAC o PART_MATCH (lhand o rand)
     COMPOSE_LIST_INIT o lhand o snd)
    THEN ANTS_TAC THENL
     [CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[] THEN
      COND_CASES_TAC THEN ASM_ARITH_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC LIST_INIT_EQ THEN GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`n + &1`; `n + &3`;
    `\k:int. if k <= j /\ k <= i then k else n + &1`]
    MONOTONE_LIST_INIT_RANGE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_ARITH_TAC;
      GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[] THEN
      COND_CASES_TAC THEN ASM_ARITH_TAC;
      GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[] THEN
      REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC];
    STRIP_TAC] THEN
  SUBGOAL_THEN `?J. j = &J` (X_CHOOSE_THEN `J:num` SUBST_ALL_TAC) THENL
   [EXISTS_TAC `num_of_int j` THEN ASM_SIMP_TAC[INT_OF_NUM_OF_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN `?I0. i = &I0` (X_CHOOSE_THEN `I0:num`
    SUBST_ALL_TAC) THENL
   [EXISTS_TAC `num_of_int i` THEN ASM_SIMP_TAC[INT_OF_NUM_OF_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN `abstract_member (group_simplicial_set (loop_group X))
    (n + &1) (degenerate_once (&I0) g)` ASSUME_TAC THENL
   [MATCH_MP_TAC DEGENERATE_ONCE_MEMBER THEN ASM_REWRITE_TAC[] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(MESON[FRAG_MODULE `frag_cmul c (frag_0:A frag) = frag_0`]
    `p = frag_0 ==> frag_cmul c p = (frag_0:A frag)`) THEN
  ASM_CASES_TAC `J:num <= I0` THENL
   [MP_TAC(ISPECL [`group_simplicial_set (loop_group X)`; `n:int`;
      `g:abstract_simplex`; `&J:int`;
        `&I0:int`] DEGENERACIES_COMMUTE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[INT_OF_NUM_LE; INT_POS] THEN ASM_ARITH_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[INT_OF_NUM_ADD] THEN
    MATCH_MP_TAC PAIR_ACTION_COMMON_REPEAT THEN
    MAP_EVERY EXISTS_TAC [`group_simplicial_set (loop_group X)`;
      `n + &2`] THEN
    ASM_REWRITE_TAC[INT_ARITH `(n + &2) + &1 = n + &3`;
      INT_ARITH `(n + &2) - &1 = n + &1`] THEN
    CONJ_TAC THENL
     [W(MP_TAC o PART_MATCH (lhand o rand)
       REPEATS_AT_LIST_INIT o snd) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[GSYM INT_OF_NUM_SUC; GSYM INT_OF_NUM_ADD] THEN
        ASM_ARITH_TAC;
        DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[GSYM INT_OF_NUM_LE]) THEN
      REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC;
      MATCH_MP_TAC DEGENERATE_ONCE_MEMBER THEN ASM_REWRITE_TAC[] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[GSYM INT_OF_NUM_LE]) THEN
      ASM_ARITH_TAC];
    MATCH_MP_TAC PAIR_ACTION_COMMON_REPEAT THEN
    MAP_EVERY EXISTS_TAC [`group_simplicial_set (loop_group X)`;
      `n + &2`] THEN
    ASM_REWRITE_TAC[INT_ARITH `(n + &2) + &1 = n + &3`;
      INT_ARITH `(n + &2) - &1 = n + &1`] THEN
    W(MP_TAC o PART_MATCH (lhand o rand)
      REPEATS_AT_LIST_INIT o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN ASM_ARITH_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM INT_OF_NUM_LE]) THEN
    REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The map h_hat.                                                            *)
(* ------------------------------------------------------------------------- *)

(* running text before Lemma hat, bp-m8.tex: h_hat (g) for an abstract
   member g of F of dimension n: 0 when g is
   degenerate, and the chain of contraction_hat for the word l when g =
   Absm (Dgop []) (Loop l) *)
let hat_frag = new_definition
  `hat_frag X n g =
     if abstract_is_degenerate g then frag_0
     else chain_of (contraction_hat X n (loop_letters g))`;;

(* ------------------------------------------------------------------------- *)
(* Helpers for Lemma "The map h_hat" (a): the group of the tilde terms.      *)
(* ------------------------------------------------------------------------- *)

(* the tilde terms form a group: 0, sums, negatives, differences and
   multiples of chains of tilde terms are chains of tilde terms *)
let TILDE_TERMS_GROUP = prove
 (`!X n. frag_0 IN tilde_terms X n /\
         (!x y. x IN tilde_terms X n /\ y IN tilde_terms X n
                ==> frag_add x y IN tilde_terms X n /\
                    frag_sub x y IN tilde_terms X n) /\
         (!x. x IN tilde_terms X n ==> frag_neg x IN tilde_terms X n) /\
         (!c x. x IN tilde_terms X n
           ==> frag_cmul c x IN tilde_terms X n)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPEC `\t. ?y g i. abstract_member X (n + &1) y /\
           abstract_member (group_simplicial_set (loop_group X)) n g /\
           &0 <= i /\ i <= n /\
           frag_of t = pair_frag (abstract_action X (n + &1) y
             (list_init (n + &2) (\k. if k <= i then k else n + &1)))
             (degenerate_once i g)`
    (MESON[FRAG_SUPPORT_ADD; SUBSET; IN_UNION]
     `!P x y:generator frag.
        (!t. t IN frag_support x ==> P t) /\
        (!t. t IN frag_support y ==> P t)
        ==> (!t. t IN frag_support (frag_add x y) ==> P t)`)) THEN
  REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[tilde_terms; IN_ELIM_THM] THEN
  REWRITE_TAC[FRAG_SUPPORT_0; NOT_IN_EMPTY; FRAG_SUPPORT_NEG] THEN
  REWRITE_TAC[FRAG_MODULE `!x y:A frag.
    frag_sub x y = frag_add x (frag_neg y)`] THEN
  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> can (find_term
      ((=) `frag_add:generator frag->generator frag->generator frag`))
      (concl th))) THEN
    ASM_REWRITE_TAC[FRAG_SUPPORT_NEG];
    ASM_MESON_TAC[FRAG_SUPPORT_CMUL; SUBSET]]);;

(* h_tilde (y, g) lies in the group of the tilde terms: its terms are
   the generators (y . mu_i, s_i g) or 0 (Lemma "Product simplices"
   (a), (b)) *)
let TILDE_FRAG_IN_TERMS = prove
 (`!X n y g.
     valid_simplicial_set X /\ reduced_simplicial_set X /\
     (!x. ~simplicial_member X (&1) x) /\
     abstract_member X (n + &1) y /\
     abstract_member (group_simplicial_set (loop_group X)) n g
     ==> tilde_frag X n y g IN tilde_terms X n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `X:simplicial_set` LOOP_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[tilde_frag; ITLIST_LIST_INIT] THEN
  MP_TAC(INST_TYPE [`:int`,`:A`] (ISPEC
    `\x:generator frag. x IN tilde_terms X n`
    (MATCH_MP ITERATE_CLOSED MONOIDAL_FRAG_ADD))) THEN
  REWRITE_TAC[NEUTRAL_FRAG_ADD] THEN
  ANTS_TAC THENL [SIMP_TAC[TILDE_TERMS_GROUP]; ALL_TAC] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `i:int` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  MATCH_MP_TAC(CONJUNCT2(CONJUNCT2(CONJUNCT2(SPEC_ALL
    TILDE_TERMS_GROUP)))) THEN
  MP_TAC(ISPECL [`n + &1`; `n + &2`;
    `\k:int. if k <= i then k else n + &1`]
      MONOTONE_LIST_INIT_RANGE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_ARITH_TAC;
      GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[] THEN
      COND_CASES_TAC THEN ASM_ARITH_TAC;
      GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[] THEN
      REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC];
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`X:simplicial_set`; `group_simplicial_set
    (loop_group X)`;
    `n + &1`;
    `abstract_action X (n + &1) y
       (list_init (n + &2) (\k. if k <= i then k else n + &1))`;
    `degenerate_once i g`] PAIR_FRAG_CASES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`X:simplicial_set`; `n + &1`; `y:abstract_simplex`;
        `list_init (n + &2) (\k:int. if k <= i then k else n + &1)`]
        ACTION_MEMBER) THEN
      ASM_REWRITE_TAC[INT_ARITH `(n + &2) - &1 = n + &1`];
      MATCH_MP_TAC DEGENERATE_ONCE_MEMBER THEN ASM_REWRITE_TAC[] THEN
      ASM_ARITH_TAC];
    ALL_TAC] THEN
  ASM_CASES_TAC `disjoint_degeneracies
    (absm_degeneracy (abstract_action X (n + &1) y
       (list_init (n + &2) (\k. if k <= i then k else n + &1))))
    (absm_degeneracy (degenerate_once i (g:abstract_simplex)))` THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[TILDE_TERMS_GROUP] THEN
  ASM_REWRITE_TAC[tilde_terms; IN_ELIM_THM; FRAG_SUPPORT_OF;
    IN_SING] THEN
  GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
  MAP_EVERY EXISTS_TAC [`y:abstract_simplex`; `g:abstract_simplex`;
    `i:int`] THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

(* the members of X x F are generators of chains T *)
let LOOP_PRODUCT_GENERATORS = prove
 (`!X. valid_simplicial_set X /\ reduced_simplicial_set X /\
       (!x. ~simplicial_member X (&1) x)
       ==> !m s. simplicial_member
                   (product_set X (group_simplicial_set (loop_group X)))
                   m s
                 ==> complex_member (chains (twisted_product
                       (canonical_twisting X (loop_group X)))) m
                       (Gmsm s)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `X:simplicial_set` LOOP_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[CHAINS_MEMBER] THEN ASM_MESON_TAC[]);;

(* contraction_tilde for y and g is a valid combination of chains T of
   degree n + 1 whose chain lies in the group of the tilde terms: it is
   0 or the chain h_tilde (y, g) (TILDE_LOOP; without a hypothesis on
   the dimensions of the base point, the part of Lemma tilde (a) that
   holds for all X) *)
let CONTRACTION_TILDE_TERMS = prove
 (`!X n y g.
     valid_simplicial_set X /\ reduced_simplicial_set X /\
     (!x. ~simplicial_member X (&1) x) /\
     abstract_member X (n + &1) y /\
     abstract_member (group_simplicial_set (loop_group X)) n g
     ==> combination_in
           (complex_member (chains (twisted_product
                                      (canonical_twisting X
                                         (loop_group X)))))
           (n + &1) (contraction_tilde X n y g) /\
         (chain_of (contraction_tilde X n y g) = frag_0 \/
          chain_of (contraction_tilde X n y g) = tilde_frag X n y g) /\
         chain_of (contraction_tilde X n y g) IN tilde_terms X n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `X:simplicial_set` LOOP_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`group_simplicial_set (loop_group X)`; `n:int`;
    `g:abstract_simplex`] ABSTRACT_MEMBER_DIMENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `(a /\ b) /\ (b ==> c) ==> a /\ b /\ c`) THEN
  CONJ_TAC THENL
   [ALL_TAC;
    STRIP_TAC THEN ASM_REWRITE_TAC[TILDE_TERMS_GROUP] THEN
    MATCH_MP_TAC TILDE_FRAG_IN_TERMS THEN ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[contraction_tilde] THEN
  MP_TAC(ISPEC `y:abstract_simplex` ABSM_CASES) THEN
  DISCH_THEN(X_CHOOSE_THEN `d:degeneracy` (X_CHOOSE_THEN `s:simplex`
    SUBST_ALL_TAC)) THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  COND_CASES_TAC THEN REWRITE_TAC[COMBINATION_ZERO] THEN
  MP_TAC(ISPECL [`X:simplicial_set`; `group_simplicial_set
    (loop_group X)`;
    `chains (twisted_product (canonical_twisting X (loop_group X)))`;
    `n:int`; `Absm d s`; `g:abstract_simplex`] TILDE_LOOP) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[LOOP_PRODUCT_GENERATORS] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`num_of_int (n + &1)`; `n:int`;
    `zero_combination (n + &1)`]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_ARITH `&0 <= n
     ==> &0 <= n + &1`;
      INT_ARITH `(n + &1) - &1 = n`; INT_LE_REFL; COMBINATION_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `list_init (n + &2) (\t. if t <= n then t else n + &1) =
                identity_monotone (n + &1)` SUBST1_TAC THENL
   [REWRITE_TAC[identity_monotone; INT_ARITH `(n + &1) + &1 = n + &2`]
    THEN MATCH_MP_TAC LIST_INIT_EQ THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`X:simplicial_set`; `n + &1`; `Absm d s`]
    ACTION_ELEMENTARY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  REWRITE_TAC[INT_SUB_REFL; LIST_INIT_ZERO; COMBINATION_ZERO] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[tilde_frag] THEN
  DISJ2_TAC THEN CONV_TAC FRAG_MODULE);;

(* ------------------------------------------------------------------------- *)
(* Helpers for Lemma "The map h_hat" (a): words and their first letters.     *)
(* ------------------------------------------------------------------------- *)

(* N l, for a word l of L_n, is a degeneracy of a loop (Lemma
   loopnormalize (a)) *)
let NORMALIZE_LOOP_SHAPE = prove
 (`!X n l. valid_simplicial_set X /\ loop_words X n l
           ==> ?C l'. normalize_loop n l = Absm (Dgop C) (Loop l')`,
  REPEAT STRIP_TAC THEN
    ASM_CASES_TAC `l:(abstract_simplex#int)list = []`
  THENL
   [ASM_REWRITE_TAC[normalize_loop] THEN
    CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN MESON_TAC[];
    MP_TAC(SPECL [`X:simplicial_set`; `n:int`;
      `l:(abstract_simplex#int)list`] NORMALIZE_LOOP) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;

(* the word of a degeneracy of a loop has the exponents of the loop *)
let LOOP_WORD_EXPONENTS = prove
 (`!C l. MAP SND (loop_word (Absm (Dgop C) (Loop l))) = MAP SND l /\
         loop_letters (Absm (Dgop C) (Loop l)) = l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[loop_word; loop_letters] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN REWRITE_TAC[] THEN
  SPEC_TAC(`l:(abstract_simplex#int)list`,
    `l:(abstract_simplex#int)list`)
  THEN LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[MAP] THEN
  MP_TAC(ISPEC `h:abstract_simplex#int` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:abstract_simplex` (X_CHOOSE_THEN `e:int`
    SUBST1_TAC)) THEN
  REWRITE_TAC[]);;

(* a non-degenerate abstract member g of F of dimension n is Absm (Dgop
   []) (Loop l) for its letters l, which are its word, a word of L_n
   whose letters have no index in common (Lemma loopnormalize (a), (c)) *)
let NONDEGENERATE_LOOP_WORD = prove
 (`!X n g.
     valid_simplicial_set X /\
     abstract_member (group_simplicial_set (loop_group X)) n g /\
     ~abstract_is_degenerate g
     ==> g = Absm (Dgop []) (Loop (loop_letters g)) /\
         loop_word g = loop_letters g /\
         loop_words X n (loop_letters g) /\
         (~(loop_letters g = [])
          ==> !i. ~ALL (\(a,e:int).
                          MEM i (degeneracy_indices
                            (absm_degeneracy a)))
                       (loop_letters g))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n:int`] LOOP_WORD_NORMALIZE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `g:abstract_simplex` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `loop_word g`]
    NORMALIZE_LOOP_SHAPE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:int list` (X_CHOOSE_THEN
    `l:(abstract_simplex#int)list` MP_TAC)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `C:int list = []` SUBST_ALL_TAC THENL
   [UNDISCH_TAC `~abstract_is_degenerate g` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[abstract_is_degenerate; degeneracy_is_identity];
    ALL_TAC] THEN
  SUBGOAL_THEN `loop_word g = l` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[loop_word] THEN
    CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
    REWRITE_TAC[DEGENERATE_DGOP_NIL] THEN
    SPEC_TAC(`l:(abstract_simplex#int)list`,
      `l:(abstract_simplex#int)list`) THEN
    LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[MAP] THEN
    MP_TAC(ISPEC `h:abstract_simplex#int` PAIR_SURJECTIVE) THEN
    DISCH_THEN(X_CHOOSE_THEN `a:abstract_simplex` (X_CHOOSE_THEN `e:int`
      SUBST1_TAC)) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `loop_letters g = l` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[LOOP_WORD_EXPONENTS]; ALL_TAC] THEN
  UNDISCH_TAC `loop_words X n (loop_word g)` THEN
  UNDISCH_TAC `g = Absm (Dgop []) (Loop l)` THEN
  UNDISCH_TAC `loop_word g = l` THEN
    UNDISCH_TAC `loop_letters g = l` THEN
  REPEAT(DISCH_THEN(fun th -> REWRITE_TAC[th] THEN ASSUME_TAC th)) THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n:int`;
    `l:(abstract_simplex#int)list`]
    NORMALIZE_LOOP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C':int list` STRIP_ASSUME_TAC o
    CONJUNCT1 o CONJUNCT2) THEN
  SUBGOAL_THEN `C':int list = []` SUBST_ALL_TAC THENL
   [MP_TAC(TRANS (SYM (REWRITE_RULE[ASSUME `loop_word g = l`;
       ASSUME `g = Absm (Dgop []) (Loop l)`]
       (ASSUME `normalize_loop n (loop_word g) = g`)))
       (ASSUME `normalize_loop n l = Absm (Dgop C') (Loop l')`)) THEN
    REWRITE_TAC[injectivity "abstract_simplex";
      injectivity "degeneracy"] THEN
    MESON_TAC[];
    ASM_MESON_TAC[MEM]]);;

(* a word of L_n with the exponent of its first letter changed to
   another nonzero exponent is still a word of L_n *)
let LOOP_WORDS_EXPONENT = prove
 (`!X n a e e' r.
     loop_words X n (CONS (a,e) r) /\ ~(e' = &0)
     ==> loop_words X n (CONS (a,e') r) /\ loop_words X n r`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[loop_words; reduced_word; ALL; word_is_reduced] THEN
  CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
  STRUCT_CASES_TAC(ISPEC `r:(abstract_simplex#int)list` list_CASES) THEN
  REWRITE_TAC[word_is_reduced] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  SIMP_TAC[FST]);;

(* the size of a word, the sum over its letters a^e of |e| + 1, the
   measure of the recursion of contraction_hat; it depends only on the
   exponents *)
let LOOP_WORD_SIZE_EXPONENTS = prove
 (`!l. ITLIST (\(ae:abstract_simplex#int) s.
                 num_of_int (abs (SND ae)) + 1 + s) l 0 =
       ITLIST (\x s. num_of_int (abs x) + 1 + s) (MAP SND l) 0`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[ITLIST; MAP] THEN
  MP_TAC(ISPEC `h:abstract_simplex#int` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:abstract_simplex` (X_CHOOSE_THEN `e:int`
    SUBST1_TAC)) THEN
  REWRITE_TAC[]);;

(* a word of L_n whose letters have no index in common, with the
   exponent of its first letter changed to another nonzero exponent, is
   its own normalization (Lemma loopnormalize (b) for the identity) *)
let NORMALIZE_LOOP_FIRST_EXPONENT = prove
 (`!X n a e e' r.
     valid_simplicial_set X /\ loop_words X n (CONS (a,e) r) /\
     (!i. ~ALL (\(a,e:int). MEM i (degeneracy_indices
       (absm_degeneracy a)))
               (CONS (a,e) r)) /\
     ~(e' = &0)
     ==> normalize_loop n (CONS (a,e') r) =
         Absm (Dgop []) (Loop (CONS (a,e') r))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `[]:int list`;
    `CONS (a:abstract_simplex,
      e':int) r`] NORMALIZE_LOOP_DEGENERATE) THEN
  REWRITE_TAC[DEGENERATE_DGOP_NIL; list_length; LENGTH; INT_SUB_RZERO;
    NOT_CONS_NIL] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[degeneracy_valid; decreasing_nonnegative] THEN
      ASM_MESON_TAC[LOOP_WORDS_EXPONENT; loop_words];
      CONJ_TAC THENL [ASM_MESON_TAC[LOOP_WORDS_EXPONENT]; ALL_TAC] THEN
      GEN_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `i:int`) THEN
      REWRITE_TAC[ALL] THEN CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
      REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!w. MAP (\(b:abstract_simplex,e:int). b,e) w = w`
    (fun th -> REWRITE_TAC[th]) THEN
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[MAP] THEN
  MP_TAC(ISPEC `h:abstract_simplex#int` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `b:abstract_simplex` (X_CHOOSE_THEN `f:int`
    SUBST1_TAC)) THEN
  REWRITE_TAC[]);;

(* the first letter of a non-degenerate g in F of dimension n: a is a
   letter of dimension n, and pop_first_letter gives the sign of e, the
   letter, and g' = N l' for the word l' of Theorem canonical (b), an
   abstract member of F whose word is smaller (proof of Lemma hat (a)) *)
let LOOP_POP_STEP = prove
 (`!X n g a e r.
     valid_simplicial_set X /\
     abstract_member (group_simplicial_set (loop_group X)) n g /\
     ~abstract_is_degenerate g /\ loop_letters g = CONS (a,e) r
     ==> loop_letter X n a /\ ~(e = &0) /\
         pop_first_letter n (CONS (a,e) r) =
         ((if &0 < e then &1 else -- &1),SOME a,
          normalize_loop n
            (if &0 < e then (if e = &1 then r else CONS (a,e - &1) r)
             else (if e = -- &1 then r else CONS (a,e + &1) r))) /\
         abstract_member (group_simplicial_set (loop_group X)) n
           (normalize_loop n
              (if &0 < e then (if e = &1 then r else CONS (a,e - &1) r)
               else (if e = -- &1 then r else CONS (a,e + &1) r))) /\
         ITLIST (\x s. num_of_int (abs x) + 1 + s)
           (MAP SND (loop_letters (normalize_loop n
              (if &0 < e then (if e = &1 then r else CONS (a,e - &1) r)
               else (if e = -- &1 then r else CONS (a,e + &1) r))))) 0 <
         ITLIST (\x s. num_of_int (abs x) + 1 + s)
           (MAP SND (CONS (a,e) r)) 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `g:abstract_simplex`]
    NONDEGENERATE_LOOP_WORD) THEN
  ASM_REWRITE_TAC[NOT_CONS_NIL] THEN STRIP_TAC THEN
  UNDISCH_TAC `loop_words X n (CONS (a,e) r)` THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN MP_TAC th) THEN
  REWRITE_TAC[loop_words; reduced_word; ALL] THEN
  CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  (* the word of g' and its normalization *)
  ABBREV_TAC `l' = if &0 < e then (if e = &1 then r
    else CONS (a:abstract_simplex,e - &1) r)
    else (if e = -- &1 then r else CONS (a,e + &1) r)` THEN
  SUBGOAL_THEN `loop_words X n l'` ASSUME_TAC THENL
   [EXPAND_TAC "l'" THEN
    REPEAT COND_CASES_TAC THEN
    MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `a:abstract_simplex`;
      `e:int`] LOOP_WORDS_EXPONENT) THEN
    ASM_MESON_TAC[INT_ARITH `&0 < e /\ ~(e = &1) ==> ~(e - &1 = &0)`;
      INT_ARITH `~(&0 < e) /\ ~(e = -- &1) /\ ~(e = &0)
                 ==> ~(e + &1 = &0)`];
    ALL_TAC] THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n:int`;
    `l':(abstract_simplex#int)list`]
    NORMALIZE_LOOP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[pop_first_letter] THEN
    CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
    EXPAND_TAC "l'" THEN
    SUBGOAL_THEN `e < -- &1 \/ e = -- &1 \/ e = &1 \/ &1 < e`
      MP_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
    POP_ASSUM(fun th -> ASSUME_TAC th THEN
      SIMP_TAC[th; INT_ARITH `e < -- &1
                   ==> ~(e > &1) /\ ~(&0 < e) /\ ~(e = -- &1)`;
                 INT_ARITH `&1 < e ==> ~(e < -- &1) /\ e > &1 /\
                   &0 < e /\ ~(e = &1)`]) THEN
    CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[PAIR_EQ] THEN
    CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC NORMALIZE_LOOP_FIRST_EXPONENT THEN
    MAP_EVERY EXISTS_TAC [`X:simplicial_set`; `e:int`] THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  (* the size *)
  MP_TAC(SPECL [`X:simplicial_set`; `n:int`;
    `l':(abstract_simplex#int)list`]
    NORMALIZE_LOOP_SHAPE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:int list` (X_CHOOSE_THEN
    `w:(abstract_simplex#int)list` ASSUME_TAC)) THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n:int`] LOOP_WORD_NORMALIZE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `l':(abstract_simplex#int)list` o
    CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o AP_TERM `MAP
    (SND:abstract_simplex#int->int)`) THEN
  REWRITE_TAC[LOOP_WORD_EXPONENTS] THEN DISCH_THEN SUBST1_TAC THEN
  EXPAND_TAC "l'" THEN
  REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[MAP; ITLIST] THEN
  REWRITE_TAC[ARITH_RULE `a + 1 + s < b + 1 + s <=> a < b`;
    ARITH_RULE `s < a + 1 + s`] THEN
  MATCH_MP_TAC NUM_OF_INT_LT THEN ASM_ARITH_TAC);;

(* the valid combinations of chains T of degree n + 1 in the group of
   the tilde terms are closed under sums, differences and negatives (in
   a form that ASM_SIMP_TAC can use: the parameters occur on the left of
   every rewrite) *)
let TILDE_COMBINATIONS_GROUP = prove
 (`!X n x y.
     let M = complex_member (chains (twisted_product
                                       (canonical_twisting X
                                          (loop_group X)))) in
     (combination_in M (n + &1) x /\ combination_in M (n + &1) y
      ==> combination_in M (n + &1) (add_combinations x y) /\
          combination_in M (n + &1) (subtract_combinations x y)) /\
     (combination_in M (n + &1) x
      ==> combination_in M (n + &1) (negate_combination x)) /\
     (combination_in M (n + &1) x /\ combination_in M (n + &1) y /\
      chain_of x IN tilde_terms X n /\ chain_of y IN tilde_terms X n
      ==> chain_of (add_combinations x y) IN tilde_terms X n /\
          chain_of (subtract_combinations x y) IN tilde_terms X n) /\
     (combination_in M (n + &1) x /\ chain_of x IN tilde_terms X n
      ==> chain_of (negate_combination x) IN tilde_terms X n)`,
  REPEAT GEN_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  SIMP_TAC[COMBINATION_ADD; COMBINATION_SUBTRACT; COMBINATION_NEGATE;
    TILDE_TERMS_GROUP] THEN
  MESON_TAC[COMBINATION_ADD; COMBINATION_SUBTRACT; COMBINATION_NEGATE;
    TILDE_TERMS_GROUP]);;

(* contraction_pair for abstract members x of X and g of F of dimension
   n is a valid combination of chains T of degree n + 1 in the group of
   the tilde terms, when contraction_hat is one for the word of g in
   case g is not degenerate (proof of Lemma hat (a): the four cases of
   contraction_pair are sums of contraction_hat and contraction_tilde) *)
let CONTRACTION_PAIR_TERMS = prove
 (`!X n x g.
     valid_simplicial_set X /\ reduced_simplicial_set X /\
     (!x. ~simplicial_member X (&1) x) /\
     abstract_member X n x /\
     abstract_member (group_simplicial_set (loop_group X)) n g /\
     (~abstract_is_degenerate g
      ==> combination_in
            (complex_member (chains (twisted_product
                                       (canonical_twisting X
                                          (loop_group X)))))
            (n + &1) (contraction_hat X n (loop_letters g)) /\
          chain_of (contraction_hat X n (loop_letters g))
          IN tilde_terms X n)
     ==> combination_in
           (complex_member (chains (twisted_product
                                      (canonical_twisting X
                                         (loop_group X)))))
           (n + &1) (contraction_pair X n x g) /\
         chain_of (contraction_pair X n x g) IN tilde_terms X n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `X:simplicial_set` LOOP_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`group_simplicial_set (loop_group X)`; `n:int`;
    `g:abstract_simplex`] ABSTRACT_MEMBER_DIMENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n:int`;
    `degenerate_once n x`; `g:abstract_simplex`]
    CONTRACTION_TILDE_TERMS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC DEGENERATE_ONCE_MEMBER THEN
    ASM_REWRITE_TAC[INT_LE_REFL];
    DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1 th) THEN
      ASSUME_TAC(CONJUNCT2(CONJUNCT2 th)))] THEN
  REWRITE_TAC[contraction_pair] THEN
  MP_TAC(ISPEC `x:abstract_simplex` ABSM_CASES) THEN
  DISCH_THEN(X_CHOOSE_THEN `d:degeneracy` (X_CHOOSE_THEN `s:simplex`
    SUBST_ALL_TAC)) THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  ASM_CASES_TAC `abstract_is_degenerate g` THEN
  ASM_REWRITE_TAC[COMBINATION_ZERO; TILDE_TERMS_GROUP] THENL
   [COND_CASES_TAC THEN ASM_REWRITE_TAC[COMBINATION_ZERO;
      TILDE_TERMS_GROUP];
    RULE_ASSUM_TAC(REWRITE_RULE[ASSUME
      `~abstract_is_degenerate g`]) THEN
    COND_CASES_TAC THEN
    ASM_SIMP_TAC[REWRITE_RULE[LET_DEF;
      LET_END_DEF] TILDE_COMBINATIONS_GROUP]]);;

(* the empty word gives 0 (the end of the recursion of contraction_hat) *)
let CONTRACTION_HAT_EMPTY = prove
 (`!X n. contraction_hat X n [] = zero_combination (n + &1)`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[contraction_hat] THEN
  REWRITE_TAC[pop_first_letter] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  REWRITE_TAC[distinctness "option"]);;

(* contraction_hat for the word of a non-degenerate abstract member g
   of F of dimension n is a valid combination of chains T of degree
   n + 1 in the group of the tilde terms (proof of Lemma hat (a), by
   induction on the size of the word, the measure of the recursion) *)
let CONTRACTION_HAT_TERMS = prove
 (`!X n g.
     valid_simplicial_set X /\ reduced_simplicial_set X /\
     (!x. ~simplicial_member X (&1) x) /\
     abstract_member (group_simplicial_set (loop_group X)) n g /\
     ~abstract_is_degenerate g
     ==> combination_in
           (complex_member (chains (twisted_product
                                      (canonical_twisting X
                                         (loop_group X)))))
           (n + &1) (contraction_hat X n (loop_letters g)) /\
         chain_of (contraction_hat X n (loop_letters g))
         IN tilde_terms X n`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `a /\ b /\ c /\ d /\ e ==> f <=>
                    a /\ b /\ c ==> d ==> e ==> f`] THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN
  MP_TAC(SPEC `X:simplicial_set` LOOP_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SPEC_TAC(`g:abstract_simplex`,`g:abstract_simplex`) THEN
  SUBGOAL_THEN
   `!m g. ITLIST (\x s. num_of_int (abs x) + 1 + s)
            (MAP SND (loop_letters g)) 0 = m
          ==> abstract_member (group_simplicial_set (loop_group X)) n g
          ==> ~abstract_is_degenerate g
          ==> combination_in
                (complex_member (chains (twisted_product
                                           (canonical_twisting X
                                              (loop_group X)))))
                (n + &1) (contraction_hat X n (loop_letters g)) /\
              chain_of (contraction_hat X n (loop_letters g))
              IN tilde_terms X n`
    (fun th -> MESON_TAC[th]) THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  X_GEN_TAC `g:abstract_simplex` THEN REPEAT DISCH_TAC THEN
  MP_TAC(SPECL [`group_simplicial_set (loop_group X)`; `n:int`;
    `g:abstract_simplex`] ABSTRACT_MEMBER_DIMENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `g:abstract_simplex`]
    NONDEGENERATE_LOOP_WORD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `loop_letters g` list_CASES) THEN STRIP_TAC THENL
   [ASM_REWRITE_TAC[CONTRACTION_HAT_EMPTY; COMBINATION_ZERO;
      TILDE_TERMS_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPEC `h:abstract_simplex#int` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:abstract_simplex` (X_CHOOSE_THEN `e:int`
    SUBST_ALL_TAC)) THEN
  (* the first letter, its sign and the rest gp *)
  SUBGOAL_THEN
   `?s gp. pop_first_letter n (CONS (a,e) t) = (s,SOME a,gp) /\
           (s = &1 \/ s = -- &1) /\
           abstract_member (group_simplicial_set (loop_group X)) n gp /\
           ITLIST (\x s. num_of_int (abs x) + 1 + s)
             (MAP SND (loop_letters gp)) 0 < m`
  MP_TAC THENL
   [MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `g:abstract_simplex`;
      `a:abstract_simplex`; `e:int`; `t:(abstract_simplex#int)list`]
      LOOP_POP_STEP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[PAIR_EQ] THEN
    UNDISCH_TAC `ITLIST (\x s. num_of_int (abs x) + 1 + s)
      (MAP SND (loop_letters g)) 0 = m` THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
    ASM_MESON_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `s:int` (X_CHOOSE_THEN
      `gp:abstract_simplex`
      (MAP_EVERY ASSUME_TAC o CONJUNCTS)))] THEN
  MP_TAC(ISPEC `gp:abstract_simplex` ABSM_CASES) THEN
  DISCH_THEN(X_CHOOSE_THEN `dp:degeneracy` (X_CHOOSE_THEN `z:simplex`
    SUBST_ALL_TAC)) THEN
  SUBGOAL_THEN
   `~abstract_is_degenerate (Absm dp z)
    ==> combination_in
          (complex_member (chains (twisted_product
                                     (canonical_twisting X
                                        (loop_group X)))))
          (n + &1) (contraction_hat X n (loop_letters (Absm dp z))) /\
        chain_of (contraction_hat X n (loop_letters (Absm dp z)))
        IN tilde_terms X n`
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun ih -> FIRST_ASSUM(fun lt ->
      MP_TAC(SPEC `Absm dp z` (MATCH_MP ih lt)))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the letter and its face *)
  UNDISCH_TAC `loop_words X n (loop_letters g)` THEN
  ASM_REWRITE_TAC[loop_words; ALL; loop_letter] THEN
  CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `abstract_member X n (abstract_face X (n + &1) (n + &1) a)`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`X:simplicial_set`; `n + &1`; `a:abstract_simplex`;
      `n + &1`] ABSTRACT_FACE_MEMBER) THEN
    ASM_REWRITE_TAC[INT_ARITH `(n + &1) - &1 = n`] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `a:abstract_simplex`;
    `g:abstract_simplex`] CONTRACTION_TILDE_TERMS) THEN
  ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1 th) THEN
    ASSUME_TAC(CONJUNCT2(CONJUNCT2 th))) THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `a:abstract_simplex`;
    `Absm dp z`] CONTRACTION_TILDE_TERMS) THEN
  ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1 th) THEN
    ASSUME_TAC(CONJUNCT2(CONJUNCT2 th))) THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n:int`;
    `degenerate_once n (abstract_face X (n + &1) (n + &1) a)`;
    `g:abstract_simplex`] CONTRACTION_TILDE_TERMS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC DEGENERATE_ONCE_MEMBER THEN
    ASM_REWRITE_TAC[INT_LE_REFL];
    DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1 th) THEN
      ASSUME_TAC(CONJUNCT2(CONJUNCT2 th)))] THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n:int`;
    `abstract_face X (n + &1) (n + &1) a`; `Absm dp z`]
    CONTRACTION_PAIR_TERMS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* the recursion *)
  UNDISCH_TAC `g = Absm (Dgop []) (Loop (loop_letters g))` THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  MP_TAC(ISPEC `abstract_face X (n + &1) (n + &1) a` ABSM_CASES) THEN
  DISCH_THEN(X_CHOOSE_THEN `dn:degeneracy` (X_CHOOSE_THEN `w:simplex`
    ASSUME_TAC)) THEN
  ONCE_REWRITE_TAC[contraction_hat] THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  FIRST_X_ASSUM(fun th -> if is_eq(concl th) &&
    is_comb(lhs(concl th)) &&
      fst(strip_comb(lhs(concl th))) = `abstract_face`
    then REWRITE_TAC[th] THEN RULE_ASSUM_TAC(REWRITE_RULE[th])
    else failwith "face") THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST_ALL_TAC o check (is_disj o concl))
  THEN CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  COND_CASES_TAC THEN
  ASM_SIMP_TAC[REWRITE_RULE[LET_DEF; LET_END_DEF]
    TILDE_COMBINATIONS_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* Lemma "The map h_hat".                                                    *)
(* ------------------------------------------------------------------------- *)

(* Lemma hat (a), bp-m8.tex: h_hat (g) is the chain of a valid
   combination of chains T of degree n + 1 (the recursion of
   contraction_hat and contraction_pair ends by the definition), and it
   lies in the group of the tilde terms *)
let HAT_FRAG_TERMS = prove
 (`!X n g.
     valid_simplicial_set X /\ reduced_simplicial_set X /\
     (!x. ~simplicial_member X (&1) x) /\
     abstract_member (group_simplicial_set (loop_group X)) n g
     ==> (~abstract_is_degenerate g
          ==> combination_in
                (complex_member (chains (twisted_product
                                           (canonical_twisting X
                                              (loop_group X)))))
                (n + &1) (contraction_hat X n (loop_letters g))) /\
         hat_frag X n g IN tilde_terms X n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[hat_frag] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[CONTRACTION_HAT_TERMS] THEN
  REWRITE_TAC[TILDE_TERMS_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* Lemma "The map h_hat" (a): h_hat (e_n) = 0.                               *)
(* ------------------------------------------------------------------------- *)

(* Lemma hat (a), bp-m8.tex: h_hat (e_n) = 0, for the dimensions n >= 0
   in which e_n is a member *)
let HAT_FRAG_UNIT = prove
 (`!X n.
     valid_simplicial_set X /\ reduced_simplicial_set X /\
     (!x. ~simplicial_member X (&1) x) /\ &0 <= n
     ==> hat_frag X n (simplicial_unit (loop_group X) n) = frag_0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `X:simplicial_set` LOOP_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[hat_frag; SIMPLICIAL_UNIT_ABSM;
    abstract_is_degenerate;
    degeneracy_is_identity; loop_letters] THEN
  ASM_CASES_TAC `n = &0` THENL
   [ASM_REWRITE_TAC[LIST_INIT_ZERO] THEN
    CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
    REWRITE_TAC[CONTRACTION_HAT_EMPTY; COMBINATION_ZERO];
    SUBGOAL_THEN `~(list_init n (\k. n - &1 - k) = [])`
      (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(MP_TAC o AP_TERM `list_length:int list->int`) THEN
    ASM_SIMP_TAC[list_length; LENGTH_LIST_INIT; LENGTH] THEN
    ASM_ARITH_TAC]);;

(* Lemma hat (a), bp-m8.tex: for a non-degenerate g with a word that is
   not empty, with the first letter a to the power e and the rest g' as
   in LOOP_GROUP_GENERATED (Theorem canonical (b)), and a' = s_n d_(n+1)
   a: h_hat (g) = h_hat (g') + h_tilde (a, g') - h_tilde (a', g) if g =
   tau_(n+1) (a) * g' (e > 0), and h_hat (g) = h_hat (g') + h_tilde (a',
   g') - h_tilde (a, g) if g = tau_(n+1) (a)^-1 * g' (e < 0) *)
let HAT_FRAG_RECURSION = prove
 (`!X n g a e r.
     valid_simplicial_set X /\ reduced_simplicial_set X /\
     (!x. ~simplicial_member X (&1) x) /\
     abstract_member (group_simplicial_set (loop_group X)) n g /\
     ~abstract_is_degenerate g /\ loop_word g = CONS (a,e) r
     ==> (&0 < e
          ==> hat_frag X n g =
              frag_sub
                (frag_add
                   (hat_frag X n
                      (normalize_loop n
                         (if e = &1 then r else CONS (a,e - &1) r)))
                   (tilde_frag X n a
                      (normalize_loop n
                         (if e = &1 then r else CONS (a,e - &1) r))))
                (tilde_frag X n
                   (degenerate_once n
                      (abstract_face X (n + &1) (n + &1) a)) g)) /\
         (e < &0
          ==> hat_frag X n g =
              frag_sub
                (frag_add
                   (hat_frag X n
                      (normalize_loop n
                         (if e = -- &1 then r else CONS (a,e + &1) r)))
                   (tilde_frag X n
                      (degenerate_once n
                         (abstract_face X (n + &1) (n + &1) a))
                      (normalize_loop n
                         (if e = -- &1 then r else CONS (a,e + &1) r))))
                (tilde_frag X n a g))`,
  HOLE_TAC);;

(* Lemma hat (a), bp-m8.tex: contraction_pair, for abstract members x of
   X and g of F of dimension n, has the chain h_hat (g) + h_tilde (s_n x,
   g).  ISSUE: that contraction_pair is a valid combination of chains T
   of degree n + 1 is not in the statement of Lemma hat (a), only in its
   proof (its values are sums of values of contraction_tilde); the proof
   of Theorem loopcontraction (a) uses it ("the value of
   contraction_pair, a valid combination with the chain of Lemma
   hat(a)"), so it is added here as a conjunct *)
let CONTRACTION_PAIR_FRAG = prove
 (`!X n x g.
     valid_simplicial_set X /\ reduced_simplicial_set X /\
     (!x. ~simplicial_member X (&1) x) /\
     abstract_member X n x /\
     abstract_member (group_simplicial_set (loop_group X)) n g
     ==> combination_in
           (complex_member (chains (twisted_product
                                      (canonical_twisting X
                                         (loop_group X)))))
           (n + &1) (contraction_pair X n x g) /\
         chain_of (contraction_pair X n x g) =
         frag_add (hat_frag X n g)
           (tilde_frag X n (degenerate_once n x) g)`,
  HOLE_TAC);;

(* Lemma hat (b), bp-m8.tex: h_hat is a crossed homomorphism up to
   h_tilde: h_hat (tau_(n+1) (x) * g) = h_hat (g) + h_tilde (x, g) -
   h_tilde (x', tau_(n+1) (x) * g), with x' = s_n d_(n+1) x *)
let HAT_FRAG_CROSSED = prove
 (`!X n x g.
     valid_simplicial_set X /\ reduced_simplicial_set X /\
     (!x. ~simplicial_member X (&1) x) /\
     abstract_member X (n + &1) x /\
     abstract_member (group_simplicial_set (loop_group X)) n g
     ==> hat_frag X n
           (simplicial_product (loop_group X) n
              (twist (canonical_twisting X (loop_group X))
                (n + &1) x) g) =
         frag_sub (frag_add (hat_frag X n g) (tilde_frag X n x g))
           (tilde_frag X n
              (degenerate_once n (abstract_face X (n + &1) (n + &1) x))
              (simplicial_product (loop_group X) n
                 (twist (canonical_twisting X (loop_group X))
                   (n + &1) x)
                 g))`,
  HOLE_TAC);;

(* Lemma hat (c), bp-m8.tex: d h_hat (g) + sum_i (-1)^i h_hat (d_i g) =
   (b_n, g) for an abstract member g of F of dimension n >= 1 *)
let HAT_FRAG_BOUNDARY = prove
 (`!X n g.
     valid_simplicial_set X /\ reduced_simplicial_set X /\
     (!x. ~simplicial_member X (&1) x) /\ &1 <= n /\
     abstract_member (group_simplicial_set (loop_group X)) n g
     ==> frag_add
           (SND (complex_of (chains (twisted_product
                                       (canonical_twisting X
                                          (loop_group X)))))
              (n + &1) (hat_frag X n g))
           (ITLIST (\i c. frag_add
                            (frag_cmul (sign_power i)
                               (hat_frag X (n - &1)
                                  (abstract_face
                                     (group_simplicial_set
                                       (loop_group X))
                                     i n g)))
                            c)
                   (list_init (n + &1) (\i. i)) frag_0) =
         pair_frag (degenerate_base_point X n) g`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Theorem "The contraction".                                                *)
(* ------------------------------------------------------------------------- *)

(* Theorem loopcontraction (a)-(c), bp-m8.tex, with ct = chains T and
   chi = twisted_product_contraction X ct: (a) chi is a valid map of
   degree 1 on ct, with chi (x, g) = h_hat (g) + h_tilde (s_n x, g) for
   abstract members x of X and g of F of dimension n; (b) d chi + chi d
   is the identity in the degrees n >= 1, chi is 0 in degree 0, and chi
   chi = 0; (c) chi h = 0 for the Shih homotopy h of X and F (on chains
   P, which has the members of ct), and chi h' = 0 for the homotopy h'
   of r *)
let LOOP_CONTRACTION = prove
 (`!X r dl bb ct chi.
     valid_simplicial_set X /\ reduced_simplicial_set X /\
     (!x. ~simplicial_member X (&1) x) /\
     twisted_eilenberg_zilber (canonical_twisting X (loop_group X))
       (tensor_product (chains X)
          (chains (group_simplicial_set (loop_group X)))) =
     (r,Pert dl bb) /\
     ct = chains (twisted_product (canonical_twisting X (loop_group X)))
       /\
     chi = twisted_product_contraction X ct
     ==> (valid_map chi /\ map_source chi = ct /\ map_target chi = ct /\
          map_degree chi = &1 /\
          (!n x g.
             abstract_member X n x /\
             abstract_member (group_simplicial_set (loop_group X)) n g
             ==> map_frag chi n (pair_frag x g) =
                 frag_add (hat_frag X n g)
                   (tilde_frag X n (degenerate_once n x) g))) /\
         (!n x.
            x IN group_carrier (FST (complex_of ct) n)
            ==> (&1 <= n
                 ==> frag_add
                       (SND (complex_of ct) (n + &1) (map_frag chi n x))
                       (map_frag chi (n - &1) (SND (complex_of
                         ct) n x)) =
                     x) /\
                (n = &0 ==> map_frag chi n x = frag_0) /\
                map_frag chi (n + &1) (map_frag chi n x) = frag_0) /\
         (!n x.
            x IN group_carrier (FST (complex_of ct) n)
            ==> map_frag chi (n + &1)
                  (map_frag (shih_homotopy X
                               (group_simplicial_set (loop_group X))
                               (chains (product_set X
                                  (group_simplicial_set
                                    (loop_group X)))))
                     n x) = frag_0 /\
                map_frag chi (n + &1) (map_frag (reduction_h r) n x) =
                frag_0)`,
  HOLE_TAC);;

(* Theorem loopcontraction (d), bp-m8.tex: chi' = f' chi g', the map
   tensor_contraction of loop_space (written as there, with reduction_top
   r for chains T), is a valid map of degree 1 on M_t = reduction_bottom
   r; D chi' + chi' D is the identity in the degrees n >= 1, chi' is 0 in
   degree 0, and chi' chi' = 0 *)
let LOOP_TENSOR_CONTRACTION = prove
 (`!X r dl bb chi'.
     valid_simplicial_set X /\ reduced_simplicial_set X /\
     (!x. ~simplicial_member X (&1) x) /\
     twisted_eilenberg_zilber (canonical_twisting X (loop_group X))
       (tensor_product (chains X)
          (chains (group_simplicial_set (loop_group X)))) =
     (r,Pert dl bb) /\
     chi' = compose_maps_memoized (reduction_f r)
              (compose_maps
                 (twisted_product_contraction X (reduction_top r))
                 (reduction_g r))
     ==> valid_map chi' /\ map_source chi' = reduction_bottom r /\
         map_target chi' = reduction_bottom r /\ map_degree chi' = &1 /\
         (!n x.
            x IN group_carrier (FST (complex_of (reduction_bottom r)) n)
            ==> (&1 <= n
                 ==> frag_add
                       (SND (complex_of (reduction_bottom r)) (n + &1)
                          (map_frag chi' n x))
                       (map_frag chi' (n - &1)
                          (SND (complex_of (reduction_bottom r)) n x)) =
                     x) /\
                (n = &0 ==> map_frag chi' n x = frag_0) /\
                map_frag chi' (n + &1) (map_frag chi' n x) = frag_0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `X:simplicial_set` LOOP_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* r is the twisted Eilenberg-Zilber reduction, from the chains of T *)
  MP_TAC(SPEC `canonical_twisting X (loop_group X)`
    VALID_TWISTED_EILENBERG_ZILBER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r':reduction` (X_CHOOSE_THEN
    `dl':linear_map` (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC))) THEN
  REWRITE_TAC[PAIR_EQ; injectivity "perturbation"] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN (SUBST_ALL_TAC o SYM)) THEN
  MP_TAC(ISPEC `r:reduction` (cases "reduction")) THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:chain_complex` (X_CHOOSE_THEN
    `d:chain_complex` (X_CHOOSE_THEN `f1:linear_map` (X_CHOOSE_THEN
      `g1:linear_map` (X_CHOOSE_THEN `h1:linear_map`
        SUBST_ALL_TAC))))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[reduction_top; reduction_bottom;
    reduction_f; reduction_g; reduction_h]) THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    lhs(concl th) = `d:chain_complex`)) THEN
  REWRITE_TAC[reduction_top; reduction_bottom; reduction_f; reduction_g;
    reduction_h] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    concl th = `c0 = chains (twisted_product
      (canonical_twisting X (loop_group X)))`)) THEN
  (* Theorem "The contraction" (a)-(c) *)
  MP_TAC(ISPECL [`X:simplicial_set`;
    `Rdct (chains (twisted_product (canonical_twisting X
      (loop_group X))))
       d f1 g1 h1`; `dl:linear_map`; `bb:int->generator->int`;
    `chains (twisted_product (canonical_twisting X (loop_group X)))`;
    `twisted_product_contraction X (chains (twisted_product
       (canonical_twisting X (loop_group X))))`] LOOP_CONTRACTION) THEN
  ASM_REWRITE_TAC[reduction_h] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (CONJUNCTS_THEN2
    (LABEL_TAC "uc") (LABEL_TAC "ch"))) THEN
  ABBREV_TAC `chi = twisted_product_contraction X (chains
    (twisted_product (canonical_twisting X (loop_group X))))` THEN
  ABBREV_TAC `c = chains (twisted_product
    (canonical_twisting X (loop_group X)))` THEN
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
     [REPEAT STRIP_TAC THEN
      MATCH_MP_TAC CHAINS_MEMBER_NONNEG THEN
      EXISTS_TAC `twisted_product (canonical_twisting X (loop_group X))`
      THEN EXISTS_TAC `t:generator` THEN ASM_REWRITE_TAC[];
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
  (* chi' chi' = f' chi (1 - d h' - h' d) chi g' = - f' chi d h' chi g'
     = - f' (1 - epsilon - d chi) h' chi g', which is 0 by f' h' = 0,
     epsilon = 0 in the degrees >= 2 and chi h' = 0 *)
  USE_THEN "X" (MP_TAC o SPECL [`n + &1`;
    `map_frag f1 (n + &1) (map_frag chi n z)`]) THEN
  ANTS_TAC THENL
   [USE_THEN "fc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  ASM_CASES_TAC `n < &0` THENL
   [(* in negative degrees the chains of T are 0 *)
    SUBGOAL_THEN `z:generator frag = frag_0` SUBST1_TAC THENL
     [MATCH_MP_TAC CARRIER_NEGATIVE_DEGREE THEN
      EXISTS_TAC `c:chain_complex` THEN EXISTS_TAC `n:int` THEN
      ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC CHAINS_MEMBER_NONNEG THEN
      EXISTS_TAC `twisted_product (canonical_twisting X (loop_group X))`
      THEN EXISTS_TAC `g:generator` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[MAP_FRAG_ADDITIVE]];
    ALL_TAC] THEN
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
  REWRITE_TAC[INT_ARITH `(n + &1) - &1 = n`; MAP_FRAG_ADDITIVE] THEN
  (* chi chi = 0 *)
  ASM_REWRITE_TAC[] THEN
  (* chi h' d = 0 *)
  SUBGOAL_THEN `SND (complex_of c) (n + &1) w IN
                group_carrier (FST (complex_of c) n)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`c:chain_complex`; `n + &1`; `w:generator frag`]
      DIFFERENTIAL_IN_CARRIER) THEN
    ASM_REWRITE_TAC[INT_ARITH `(n + &1) - &1 = n`];
    ALL_TAC] THEN
  USE_THEN "ch" (MP_TAC o SPECL [`n:int`;
    `SND (complex_of c) (n + &1) w`]) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  (* chi d = 1 - epsilon - d chi on y = h' w, of degree n + 2 *)
  SUBGOAL_THEN `map_frag h1 (n + &1) w IN
                group_carrier (FST (complex_of c) ((n + &1) + &1))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> aconv (concl th)
      `!n x. x IN group_carrier (FST (complex_of c) n)
        ==> map_frag h1 n x IN group_carrier (FST (complex_of c)
              (n + &1))`)) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "eps" (MP_TAC o CONJUNCT1 o C MATCH_MP
    (ASSUME `map_frag h1 (n + &1) w IN
             group_carrier (FST (complex_of c) ((n + &1) + &1))`)) THEN
  REWRITE_TAC[INT_ARITH `((n + &1) + &1) - &1 = n + &1`] THEN
  (* chi h' = 0 *)
  USE_THEN "ch" (MP_TAC o SPECL [`n + &1`; `w:generator frag`]) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  REWRITE_TAC[COMPLEX_DIFFERENTIAL_ADDITIVE;
    degree_zero_projection] THEN
  ASM_SIMP_TAC[INT_ARITH `~(n < &0) ==> ~((n + &1) + &1 = &0)`] THEN
  REWRITE_TAC[FRAG_MODULE `frag_add frag_0 a = b
    <=> a = b:generator frag`] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[FRAG_MODULE `frag_sub y frag_0 = y:generator frag`;
    MAP_FRAG_ADDITIVE] THEN
  (* f' h' = 0 *)
  FIRST_X_ASSUM(MP_TAC o SPECL [`n + &1`; `w:generator frag`] o
    check (fun th -> aconv (concl th)
      `!n x. x IN group_carrier (FST (complex_of c) n)
             ==> map_frag f1 (n + &1) (map_frag h1 n x) = frag_0`))
  THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  CONV_TAC FRAG_MODULE);;
