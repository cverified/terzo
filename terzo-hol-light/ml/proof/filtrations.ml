(* ========================================================================= *)
(* The essential dimension of an abstract simplex and two filtrations of     *)
(* chains (blueprint, section "Fibrations", subsection "Two filtrations").   *)
(* ========================================================================= *)

needs "proof/cartesian_products.ml";;
needs "port/twisted_products.ml";;

(* ------------------------------------------------------------------------- *)
(* Definition "The essential dimension and the filtrations".                *)
(* ------------------------------------------------------------------------- *)

(* the dimension of the non-degenerate part of an abstract n-simplex *)
let essential_dimension = new_recursive_definition simplex_RECURSION
  `essential_dimension n (Absm d x) = n - degeneracy_length d`;;

(* the chains of degree n whose support consists of product simplices
   whose base component has essential dimension at most k *)
let base_filtration = new_definition
  `base_filtration k n =
     {c:generator frag |
        !g. g IN frag_support c
            ==> ?u v. g = Gmsm (Crpr u v)
              /\ essential_dimension n u <= k}`;;

(* the chains whose support consists of tensors of left degree at most
   k *)
let left_filtration = new_definition
  `left_filtration k =
     {c:generator frag |
        !g. g IN frag_support c
            ==> ?p a q b. g = Tnpr (Deg p a) (Deg q b) /\ p <= k}`;;

(* the essential dimension of an abstract member lies in [0, n], and it
   is n exactly when the simplex is non-degenerate *)
let ESSENTIAL_DIMENSION_RANGE = prove
 (`!X n a.
     valid_simplicial_set X /\ abstract_member X n a
     ==> &0 <= essential_dimension n a
       /\ essential_dimension n a <= n /\
         (essential_dimension n a = n <=> ~abstract_is_degenerate a)`,
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(SPEC `a:abstract_simplex` ABSM_CASES) THEN
  REWRITE_TAC[ABSTRACT_MEMBER_ABSM; essential_dimension;
    abstract_is_degenerate] THEN
  STRIP_TAC THEN
  MP_TAC(SPEC `d:degeneracy` DEGENERACY_LENGTH_NONNEG) THEN
  SUBGOAL_THEN `&0 <= n - degeneracy_length d` MP_TAC THENL
   [ASM_MESON_TAC[VALID_SIMPLICIAL_SET_ALT]; ALL_TAC] THEN
  STRUCT_CASES_TAC(SPEC `d:degeneracy` DGOP_CASES) THEN
  REWRITE_TAC[degeneracy_is_identity; injectivity "degeneracy"] THEN
  ASM_CASES_TAC `l:int list = []` THEN ASM_REWRITE_TAC[] THEN
  INT_ARITH_TAC);;

(* the two bounds of twisted_products.ml in terms of the filtrations *)
let BOUNDS_AS_FILTRATIONS = prove
 (`(!n u v. base_dimension_bound n (Gmsm (Crpr u v)) =
            essential_dimension n u + &1) /\
   (!n p a b. left_degree_bound n (Tnpr (Deg p a) b) = max
     (&0) p + &1)`,
  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN
    STRUCT_CASES_TAC(SPEC `u:abstract_simplex` ABSM_CASES) THEN
    REWRITE_TAC[base_dimension_bound; essential_dimension] THEN
    CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN REWRITE_TAC[];
    REWRITE_TAC[left_degree_bound] THEN
    CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN REWRITE_TAC[]]);;

(* the non-degenerate part of x . nu, for a non-degenerate member x of
   dimension n, has dimension at most n; by induction on n along the
   recursion of simplex_action *)
let ESSENTIAL_DIMENSION_SIMPLEX_ACTION = prove
 (`!X n x mu.
     valid_simplicial_set X /\ simplicial_member X n x /\
     monotone_list n mu
     ==> essential_dimension (list_length mu - &1)
           (simplex_action X n x mu) <= n`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `valid_simplicial_set X
    ==> !N n x mu. num_of_int n = N /\ simplicial_member X n x /\
                   monotone_list n mu
                   ==> essential_dimension (list_length mu - &1)
                         (simplex_action X n x mu) <= n`
    (fun th -> MESON_TAC[th]) THEN
  DISCH_TAC THEN MATCH_MP_TAC num_WF THEN X_GEN_TAC `N:num` THEN
  DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `surjective_onto n mu` THENL
   [MP_TAC(SPECL [`n:int`; `mu:int list`] SURJECTION_REPEATS) THEN
    ASM_SIMP_TAC[SIMPLEX_ACTION_SURJECTIVE; essential_dimension;
      degeneracy_length] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[SIMPLEX_ACTION_STEP] THEN
  ABBREV_TAC `v = largest_missed n mu` THEN
  MP_TAC(SPECL [`n:int`; `mu:int list`] LARGEST_MISSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`n:int`; `mu:int list`; `v:int`] LOWER_MONOTONE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `abstract_member X (n - &1) (face X v n x)` MP_TAC THENL
   [ASM_MESON_TAC[VALID_SIMPLICIAL_SET_ALT]; ALL_TAC] THEN
  MP_TAC(ISPEC `face X v n x` ABSM_CASES) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ABSTRACT_ACTION_ABSM; ABSTRACT_MEMBER_ABSM] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`n - &1`; `d:degeneracy`]
    DEGENERACY_SURJECTION_GENERAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  SUBGOAL_THEN `&0 <= (n - &1) - degeneracy_length d` ASSUME_TAC THENL
   [ASM_MESON_TAC[VALID_SIMPLICIAL_SET_ALT]; ALL_TAC] THEN
  MP_TAC(SPEC `d:degeneracy` DEGENERACY_LENGTH_NONNEG) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `num_of_int
    ((n - &1) - degeneracy_length d)`)
  THEN ANTS_TAC THENL
   [EXPAND_TAC "N" THEN MATCH_MP_TAC NUM_OF_INT_LT_INT
    THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`(n - &1) - degeneracy_length d`;
    `y:simplex`;
    `compose_monotone (degeneracy_surjection (n - &1) d)
       (lower_monotone v mu)`]) THEN
  ASM_REWRITE_TAC[LENGTH_COMPOSE_MONOTONE] THEN
  ASM_REWRITE_TAC[list_length] THEN ANTS_TAC THENL
   [MATCH_MP_TAC MONOTONE_LIST_COMPOSE THEN
    ASM_REWRITE_TAC[INT_ARITH `((n - &1) + &1) - &1 = n - &1`];
    ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Lemma "The essential dimension does not grow".                            *)
(* ------------------------------------------------------------------------- *)

(* the essential dimension of a . mu is at most that of a; so if a . mu
   is non-degenerate, its dimension is at most that of a *)
let ESSENTIAL_DIMENSION_ACTION = prove
 (`!X n a mu.
     valid_simplicial_set X /\ abstract_member X n a
       /\ monotone_list n mu
     ==> essential_dimension (list_length mu - &1)
           (abstract_action X n a mu) <= essential_dimension n a /\
         (~abstract_is_degenerate (abstract_action X n a mu)
          ==> list_length mu - &1 <= essential_dimension n a)`,
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(SPEC `a:abstract_simplex` ABSM_CASES) THEN
  REWRITE_TAC[ABSTRACT_MEMBER_ABSM; ABSTRACT_ACTION_ABSM] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`n:int`; `d:degeneracy`]
    DEGENERACY_SURJECTION_GENERAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `d:degeneracy` DEGENERACY_LENGTH_NONNEG) THEN
    SUBGOAL_THEN `&0 <= n - degeneracy_length d` MP_TAC THENL
     [ASM_MESON_TAC[VALID_SIMPLICIAL_SET_ALT]; INT_ARITH_TAC];
    DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th))] THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n - degeneracy_length d`;
    `y:simplex`;
    `compose_monotone (degeneracy_surjection n d) mu`]
    ESSENTIAL_DIMENSION_SIMPLEX_ACTION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONOTONE_LIST_COMPOSE THEN
    ASM_REWRITE_TAC[INT_ARITH `(n + &1) - &1 = n`];
    ALL_TAC] THEN
  REWRITE_TAC[LENGTH_COMPOSE_MONOTONE; essential_dimension] THEN
  DISCH_TAC THEN
  MP_TAC(ISPEC `simplex_action X (n - degeneracy_length d) y
    (compose_monotone (degeneracy_surjection n d) mu)` ABSM_CASES) THEN
  STRIP_TAC THEN POP_ASSUM SUBST_ALL_TAC THEN POP_ASSUM MP_TAC THEN
  REWRITE_TAC[essential_dimension; abstract_is_degenerate] THEN
  MP_TAC(SPEC `d':degeneracy` DEGENERACY_LENGTH_NONNEG) THEN
  STRUCT_CASES_TAC(SPEC `d':degeneracy` DGOP_CASES) THEN
  REWRITE_TAC[degeneracy_is_identity; injectivity "degeneracy"] THEN
  ASM_CASES_TAC `l:int list = []` THEN ASM_REWRITE_TAC[] THEN
  INT_ARITH_TAC);;

(* the chains whose support satisfies a predicate Q contain 0, are
   closed under sums, differences, multiples and negation, and contain
   frag_extend f c when f maps the support of c into them (by induction
   on the chain) *)
let FRAG_SUPPORT_PREDICATE_CLOSED = prove
 (`!Q:B->bool.
     (!g. g IN frag_support (frag_0:B frag) ==> Q g) /\
     (!x y. (!g. g IN frag_support x ==> Q g) /\
            (!g. g IN frag_support y ==> Q g)
            ==> (!g. g IN frag_support (frag_add x y) ==> Q g) /\
                (!g. g IN frag_support (frag_sub x y) ==> Q g)) /\
     (!c x. (!g. g IN frag_support x ==> Q g)
            ==> (!g. g IN frag_support (frag_cmul c x) ==> Q g) /\
                (!g. g IN frag_support (frag_neg x) ==> Q g)) /\
     (!(f:A->B frag) c.
        (!a. a IN frag_support c
          ==> !g. g IN frag_support (f a) ==> Q g)
        ==> !g. g IN frag_support (frag_extend f c) ==> Q g)`,
  GEN_TAC THEN
  MATCH_MP_TAC(TAUT `a /\ b /\ c /\ (a /\ b ==> d) ==> a /\ b
    /\ c /\ d`)
  THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[FRAG_SUPPORT_0; NOT_IN_EMPTY];
    REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN GEN_TAC THENL
     [DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[SUBSET]
        FRAG_SUPPORT_ADD));
      DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[SUBSET]
        FRAG_SUPPORT_SUB))] THEN
    REWRITE_TAC[IN_UNION] THEN ASM_MESON_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[FRAG_SUPPORT_NEG] THEN ASM_REWRITE_TAC[] THEN
    GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[SUBSET]
      FRAG_SUPPORT_CMUL)) THEN
    ASM_REWRITE_TAC[];
    STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`\c:A frag. !g. g IN frag_support
                     (frag_extend (f:A->B frag) c) ==> Q g`;
                   `frag_support (c:A frag)`] FRAG_INDUCTION) THEN
    REWRITE_TAC[FRAG_EXTEND_0; FRAG_EXTEND_OF; FRAG_EXTEND_SUB] THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[SUBSET_REFL]]);;

(* ------------------------------------------------------------------------- *)
(* Lemma "The filtrations".                                                  *)
(* ------------------------------------------------------------------------- *)

(* (a) base_filtration k n is closed under the operations of chains,
   grows with k, and an extension that maps the support into it maps the
   chain into it *)
let BASE_FILTRATION_CLOSED = prove
 (`(!k n. frag_0 IN base_filtration k n) /\
   (!k n x y. x IN base_filtration k n /\ y IN base_filtration k n
              ==> frag_add x y IN base_filtration k n /\
                  frag_sub x y IN base_filtration k n) /\
   (!k n c x. x IN base_filtration k n
              ==> frag_cmul c x IN base_filtration k n /\
                  frag_neg x IN base_filtration k n) /\
   (!k k' n x. k <= k' /\ x IN base_filtration k n
               ==> x IN base_filtration k' n) /\
   (!k n (f:A->generator frag) c.
      (!g. g IN frag_support c ==> f g IN base_filtration k n)
              ==> frag_extend f c IN base_filtration k n)`,
  REWRITE_TAC[base_filtration; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[FRAG_SUPPORT_0; NOT_IN_EMPTY];
    MP_TAC(ISPEC `\g. ?u v. g = Gmsm (Crpr u v) /\
                    essential_dimension n u <= k`
      FRAG_SUPPORT_PREDICATE_CLOSED) THEN
    REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_ACCEPT_TAC o el 1 o CONJUNCTS);
    MP_TAC(ISPEC `\g. ?u v. g = Gmsm (Crpr u v) /\
                    essential_dimension n u <= k`
      FRAG_SUPPORT_PREDICATE_CLOSED) THEN
    REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_ACCEPT_TAC o el 2 o CONJUNCTS);
    MESON_TAC[INT_LE_TRANS];
    MP_TAC(ISPEC `\g. ?u v. g = Gmsm (Crpr u v) /\
                    essential_dimension n u <= k`
      FRAG_SUPPORT_PREDICATE_CLOSED) THEN
    REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_ACCEPT_TAC o el 3 o CONJUNCTS)]);;

(* (a) the same for left_filtration k *)
let LEFT_FILTRATION_CLOSED = prove
 (`(!k. frag_0 IN left_filtration k) /\
   (!k x y. x IN left_filtration k /\ y IN left_filtration k
            ==> frag_add x y IN left_filtration k /\
                frag_sub x y IN left_filtration k) /\
   (!k c x. x IN left_filtration k
            ==> frag_cmul c x IN left_filtration k /\
                frag_neg x IN left_filtration k) /\
   (!k k' x. k <= k' /\ x IN left_filtration k
             ==> x IN left_filtration k') /\
   (!k (f:A->generator frag) c.
      (!g. g IN frag_support c ==> f g IN left_filtration k)
            ==> frag_extend f c IN left_filtration k)`,
  REWRITE_TAC[left_filtration; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[FRAG_SUPPORT_0; NOT_IN_EMPTY];
    MP_TAC(ISPEC `\g. ?p a q b. g = Tnpr (Deg p a) (Deg q b) /\ p <= k`
      FRAG_SUPPORT_PREDICATE_CLOSED) THEN
    REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_ACCEPT_TAC o el 1 o CONJUNCTS);
    MP_TAC(ISPEC `\g. ?p a q b. g = Tnpr (Deg p a) (Deg q b) /\ p <= k`
      FRAG_SUPPORT_PREDICATE_CLOSED) THEN
    REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_ACCEPT_TAC o el 2 o CONJUNCTS);
    MESON_TAC[INT_LE_TRANS];
    MP_TAC(ISPEC `\g. ?p a q b. g = Tnpr (Deg p a) (Deg q b) /\ p <= k`
      FRAG_SUPPORT_PREDICATE_CLOSED) THEN
    REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_ACCEPT_TAC o el 3 o CONJUNCTS)]);;

(* (b) the chains of pairs of simplices and of tensors of simplices *)
let PAIR_FRAG_FILTRATION = prove
 (`(!X Y n u v k.
      valid_simplicial_set X /\ valid_simplicial_set Y /\
      abstract_member X n u /\ abstract_member Y n v /\
      essential_dimension n u <= k
      ==> pair_frag u v IN base_filtration k n) /\
   (!p q u v. tensor_pair_frag p q u v IN left_filtration p) /\
   (!p q u v. abstract_is_degenerate u
              ==> tensor_pair_frag p q u v = frag_0)`,
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
   [STRIP_TAC THEN
    ASM_CASES_TAC `abstract_is_degenerate (product_simplex u v)` THENL
     [ASM_SIMP_TAC[pair_frag; ABSTRACT_FRAG_DEGENERATE;
        BASE_FILTRATION_CLOSED];
      ALL_TAC] THEN
    MP_TAC(SPECL [`X:simplicial_set`; `Y:simplicial_set`; `n:int`;
      `u:abstract_simplex`; `v:abstract_simplex`]
      NONDEGENERATE_PAIR_FRAG) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[base_filtration; IN_ELIM_THM; FRAG_SUPPORT_OF;
      IN_SING] THEN
    ASM_MESON_TAC[];
    REWRITE_TAC[tensor_pair_frag; tensor_frag] THEN
    REPEAT(MATCH_MP_TAC(CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2
      LEFT_FILTRATION_CLOSED)))) THEN GEN_TAC THEN DISCH_TAC THEN
      BETA_TAC) THEN
    REWRITE_TAC[left_filtration; IN_ELIM_THM; FRAG_SUPPORT_OF;
      IN_SING] THEN
    MESON_TAC[INT_LE_REFL];
    SIMP_TAC[tensor_pair_frag; ABSTRACT_FRAG_DEGENERATE;
      TENSOR_FRAG_CLAUSES]]);;

(* (c) a chain in a negative filtration is 0: of the chains of a
   product, and of a tensor product whose left factor has no generators
   in negative degrees *)
let FILTRATION_NEGATIVE = prove
 (`(!X Y n k x.
      valid_simplicial_set X /\ valid_simplicial_set Y /\
      x IN group_carrier (FST (complex_of (chains (product_set
        X Y))) n) /\
      x IN base_filtration k n /\ k < &0
      ==> x = frag_0) /\
   (!c d n k x.
      (!m g. complex_member c m g ==> &0 <= m) /\
      x IN group_carrier (FST (complex_of (tensor_product c d)) n) /\
      x IN left_filtration k /\ k < &0
      ==> x = frag_0)`,
  REWRITE_TAC[CARRIER_COMPLEX_OF; base_filtration; left_filtration;
    IN_ELIM_THM; SUBSET] THEN
  CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM FRAG_SUPPORT_EQ_EMPTY; EXTENSION; NOT_IN_EMPTY] THEN
  X_GEN_TAC `g:generator` THEN DISCH_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `g:generator`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:generator`) THEN
    ASM_REWRITE_TAC[CHAINS_MEMBER; PRODUCT_SET_PARTS] THEN
    REPEAT STRIP_TAC THEN
    UNDISCH_TAC `g = Gmsm (Crpr u' v')` THEN
    ASM_REWRITE_TAC[injectivity "generator"; injectivity "simplex"] THEN
    DISCH_THEN(CONJUNCTS_THEN SUBST_ALL_TAC) THEN
    MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `u':abstract_simplex`]
      ESSENTIAL_DIMENSION_RANGE) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    FIRST_X_ASSUM(MP_TAC o SPEC `g:generator`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:generator`) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    UNDISCH_TAC `complex_member (tensor_product c d) n g` THEN
    ASM_REWRITE_TAC[TENSOR_PRODUCT_CLAUSES] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`p:int`; `a:generator`]) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

(* map_frag is the linear extension of its values on the generators *)
let MAP_FRAG_ON_GENERATORS = prove
 (`!m n x. map_frag m n x = frag_extend (\g. map_frag m n
   (frag_of g)) x`,
  REWRITE_TAC[map_frag; FRAG_EXTEND_OF] THEN REWRITE_TAC[ETA_AX]);;

(* ------------------------------------------------------------------------- *)
(* Lemma "The Eilenberg-Zilber maps and the filtrations".                    *)
(* ------------------------------------------------------------------------- *)

(* (a) and (b): the Shih homotopy keeps the base filtration, and
   Alexander-Whitney maps it into the left filtration; (c)
   Eilenberg-MacLane maps the left filtration into the base filtration *)
let EILENBERG_ZILBER_FILTRATIONS = prove
 (`!X Y t k n x.
     valid_simplicial_set X /\ valid_simplicial_set Y /\
     t = tensor_product (chains X) (chains Y)
     ==> (x IN group_carrier
                 (FST (complex_of (chains (product_set X Y))) n) /\
          x IN base_filtration k n
          ==> map_frag (shih_homotopy X Y (chains
            (product_set X Y))) n x
                IN base_filtration k (n + &1) /\
              map_frag (alexander_whitney X Y
                          (chains (product_set X Y)) t) n x
                IN left_filtration k) /\
         (x IN group_carrier (FST (complex_of t) n) /\
          x IN left_filtration k
          ==> map_frag (eilenberg_maclane t (chains
            (product_set X Y))) n x
                IN base_filtration k n)`,
  let BASE_EXT = el 4 (CONJUNCTS BASE_FILTRATION_CLOSED)
  and LEFT_EXT = el 4 (CONJUNCTS LEFT_FILTRATION_CLOSED) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  ONCE_REWRITE_TAC[MAP_FRAG_ON_GENERATORS] THEN
  REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM; SUBSET] THEN
  CONJ_TAC THEN STRIP_TAC THENL
   [(* a generator Gmsm (Crpr u v) of the base filtration *)
    SUBGOAL_THEN
     `!g. g IN frag_support x
          ==> ?u v. abstract_member X n u /\ abstract_member Y n v /\
                    essential_dimension n u <= k /\
                    frag_of g = pair_frag u v`
    ASSUME_TAC THENL
     [X_GEN_TAC `g:generator` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `g:generator` o
        REWRITE_RULE[base_filtration; IN_ELIM_THM]) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `g:generator`) THEN
      ASM_REWRITE_TAC[CHAINS_MEMBER] THEN
      DISCH_THEN(X_CHOOSE_THEN `s:simplex` STRIP_ASSUME_TAC) THEN
      DISCH_THEN(X_CHOOSE_THEN `u:abstract_simplex` (X_CHOOSE_THEN
        `v:abstract_simplex` STRIP_ASSUME_TAC)) THEN
      UNDISCH_TAC `g = Gmsm s` THEN
      ASM_REWRITE_TAC[injectivity "generator"] THEN
      DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
      MAP_EVERY EXISTS_TAC [`u:abstract_simplex`; `v:abstract_simplex`]
      THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `frag_of (Gmsm (Crpr u v)) = pair_frag u v`
        (fun th -> REWRITE_TAC[th]) THENL
       [MATCH_MP_TAC(CONJUNCT1 GENERATORS_AS_PAIRS) THEN
        MAP_EVERY EXISTS_TAC [`X:simplicial_set`; `Y:simplicial_set`;
          `n:int`] THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      UNDISCH_TAC `simplicial_member (product_set X Y) n
        (Crpr u v)` THEN
      REWRITE_TAC[CONJUNCT1 PRODUCT_SET_PARTS;
        injectivity "simplex"] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL [MATCH_MP_TAC BASE_EXT; MATCH_MP_TAC LEFT_EXT] THEN
    X_GEN_TAC `g:generator` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:generator`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:abstract_simplex` (X_CHOOSE_THEN
      `v:abstract_simplex` STRIP_ASSUME_TAC)) THEN
    ASM_SIMP_TAC[SHIH_HOMOTOPY_EVAL; ALEXANDER_WHITNEY_EVAL] THEN
    REWRITE_TAC[product_eval; tensor_eval] THENL
     [MATCH_MP_TAC BASE_EXT; MATCH_MP_TAC LEFT_EXT] THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`alpha:int list`; `beta:int list`] THEN
    DISCH_TAC THEN CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THENL
     [(* the Shih homotopy *)
      MP_TAC(SPEC `n:int` SHIH_RECURSION_TYPE) THEN
      REWRITE_TAC[operator_type] THEN
      DISCH_THEN(MP_TAC o SPECL [`alpha:int list`;
        `beta:int list`]) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MATCH_MP_TAC(CONJUNCT1 PAIR_FRAG_FILTRATION) THEN
      MAP_EVERY EXISTS_TAC [`X:simplicial_set`; `Y:simplicial_set`] THEN
      MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `u:abstract_simplex`;
        `alpha:int list`] ACTION_MEMBER) THEN
      MP_TAC(SPECL [`Y:simplicial_set`; `n:int`; `v:abstract_simplex`;
        `beta:int list`] ACTION_MEMBER) THEN
      MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `u:abstract_simplex`;
        `alpha:int list`] ESSENTIAL_DIMENSION_ACTION) THEN
      ASM_REWRITE_TAC[INT_ARITH `((n + &1) + &1) - &1 = n + &1`] THEN
      ASM_MESON_TAC[INT_LE_TRANS];
      (* Alexander-Whitney *)
      MP_TAC(SPEC `n:int` AW_OPERATOR_INTO) THEN
      REWRITE_TAC[operator_into] THEN
      DISCH_THEN(MP_TAC o SPECL [`alpha:int list`; `beta:int list`] o
        CONJUNCT1) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      ASM_CASES_TAC
        `abstract_is_degenerate (abstract_action X n u alpha)` THENL
       [ASM_SIMP_TAC[PAIR_FRAG_FILTRATION; LEFT_FILTRATION_CLOSED];
        ALL_TAC] THEN
      MATCH_MP_TAC(el 3 (CONJUNCTS LEFT_FILTRATION_CLOSED)) THEN
      EXISTS_TAC `list_length (alpha:int list) - &1` THEN
      REWRITE_TAC[PAIR_FRAG_FILTRATION] THEN
      MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `u:abstract_simplex`;
        `alpha:int list`] ESSENTIAL_DIMENSION_ACTION) THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[INT_LE_TRANS]];
    (* a generator Tnpr of the left filtration *)
    MATCH_MP_TAC BASE_EXT THEN
    X_GEN_TAC `g:generator` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:generator` o
      REWRITE_RULE[left_filtration; IN_ELIM_THM]) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:generator`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `p:int` (X_CHOOSE_THEN `a:generator`
      (X_CHOOSE_THEN `q:int` (X_CHOOSE_THEN `b:generator`
        STRIP_ASSUME_TAC)))) THEN
    UNDISCH_TAC
      `complex_member (tensor_product (chains X) (chains Y)) n g` THEN
    ASM_REWRITE_TAC[TENSOR_PRODUCT_CLAUSES; CHAINS_MEMBER] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (SUBST_ALL_TAC o SYM) (CONJUNCTS_THEN2
      (X_CHOOSE_THEN `x0:simplex` STRIP_ASSUME_TAC)
      (X_CHOOSE_THEN `y0:simplex` STRIP_ASSUME_TAC))) THEN
    ASM_REWRITE_TAC[GENERATORS_AS_PAIRS] THEN
    MP_TAC(SPECL [`X:simplicial_set`; `Y:simplicial_set`; `p:int`;
      `q:int`; `abstract_simplex x0`; `abstract_simplex y0`]
      EILENBERG_MACLANE_EVAL) THEN
    ASM_REWRITE_TAC[ABSTRACT_SIMPLEX_MEMBER] THEN
      DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[product_eval] THEN MATCH_MP_TAC BASE_EXT THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`alpha:int list`; `beta:int list`] THEN
    DISCH_TAC THEN CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN
    MP_TAC(SPECL [`p:int`; `q:int`] SHUFFLE_FAMILY_OPERATOR_TYPE) THEN
    REWRITE_TAC[operator_type] THEN
    DISCH_THEN(MP_TAC o SPECL [`alpha:int list`; `beta:int list`]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MATCH_MP_TAC(CONJUNCT1 PAIR_FRAG_FILTRATION) THEN
    MAP_EVERY EXISTS_TAC [`X:simplicial_set`; `Y:simplicial_set`] THEN
    MP_TAC(SPECL [`X:simplicial_set`; `p:int`; `abstract_simplex x0`;
      `alpha:int list`] ACTION_MEMBER) THEN
    MP_TAC(SPECL [`Y:simplicial_set`; `q:int`; `abstract_simplex y0`;
      `beta:int list`] ACTION_MEMBER) THEN
    MP_TAC(SPECL [`X:simplicial_set`; `p:int`; `abstract_simplex x0`;
      `alpha:int list`] ESSENTIAL_DIMENSION_ACTION) THEN
    ASM_REWRITE_TAC[ABSTRACT_SIMPLEX_MEMBER;
      INT_ARITH `((p + q) + &1) - &1 = p + q`] THEN
    REWRITE_TAC[abstract_simplex; essential_dimension;
      degeneracy_length;
      list_length; LENGTH; INT_SUB_RZERO] THEN
    ASM_MESON_TAC[INT_LE_TRANS]]);;
