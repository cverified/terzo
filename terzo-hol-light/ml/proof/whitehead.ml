(* ========================================================================= *)
(* The Whitehead tower (blueprint, section "The Whitehead tower",            *)
(* subsections "The cochain of a simplicial set on a simplex" to "The        *)
(* homotopy group"): the Whitehead twisting is a valid twisting operator,    *)
(* the stages are spaces, and homotopy_group returns the homology of a stage *)
(* of the tower.                                                             *)
(* ========================================================================= *)

needs "proof/cohomology.ml";;
needs "proof/cocycles.ml";;

(* ------------------------------------------------------------------------- *)
(* Definition "Cochains of a simplicial set".                                *)
(* ------------------------------------------------------------------------- *)

(* c-bar: c y on Absm (Dgop []) y, and 0 on a degenerate simplex *)
let abstract_cochain = new_recursive_definition simplex_RECURSION
  `abstract_cochain (c:simplex->int) (Absm l y) =
     if l = Dgop [] then c y else &0`;;

(* the function on generators with the value c y on Gmsm y, and 0 on
   the other generators *)
let gmsm_cochain = new_definition
  `gmsm_cochain (c:simplex->int) g =
     match g with
       Gmsm y -> c y
     | h -> &0`;;

(* c is an n-cocycle of X modulo m: the alternating sum of c-bar over
   the faces of a member of dimension n + 1 vanishes modulo m *)
let simplicial_cocycle = new_definition
  `simplicial_cocycle X m n (c:simplex->int) <=>
     !x. simplicial_member X (n + &1) x
         ==> (isum {i | &0 <= i /\ i <= n + &1}
                (\i. sign_power i *
                     abstract_cochain c (face X i (n + &1) x))
              == &0) (mod m)`;;

(* c_a, the cochain on Delta^d induced by c on the abstract d-simplex a:
   V -> c-bar of the face of a with the vertices V; the function that
   whitehead_twisting passes to cocycle_head *)
let induced_cochain = new_definition
  `induced_cochain X (c:simplex->int) d a V =
     abstract_cochain c (simplex_face X d a V)`;;

(* Phi_d(a) = Psi^n_d(c_a) *)
let characteristic_map = new_definition
  `characteristic_map X grp m n (c:simplex->int) d a =
     cocycle_element grp m n d (induced_cochain X c d a)`;;

(* ------------------------------------------------------------------------- *)
(* Lemma "The face with given vertices".                                     *)
(* ------------------------------------------------------------------------- *)

(* a list is pairwise related iff its elements at positions i < j are *)
let PAIRWISE_EL_LT = prove
 (`!R (l:A list).
     PAIRWISE R l <=>
     !i j. i < j /\ j < LENGTH l ==> R (EL i l) (EL j l)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[PAIRWISE; LENGTH; CONJUNCT1 LT] THEN
  REWRITE_TAC[GSYM ALL_MEM; MEM_EXISTS_EL] THEN EQ_TAC THENL
   [STRIP_TAC THEN REPEAT GEN_TAC THEN
    MAP_EVERY (fun v -> STRUCT_CASES_TAC (SPEC v num_CASES))
      [`i:num`; `j:num`] THEN
    REWRITE_TAC[EL; HD; TL; LT_REFL; LT_0; LT_SUC; CONJUNCT1 LT] THEN
    ASM_MESON_TAC[];
    REPEAT STRIP_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPECL [`0`; `SUC i`]);
      FIRST_X_ASSUM(MP_TAC o SPECL [`SUC i`; `SUC j`])] THEN
    ASM_REWRITE_TAC[EL; HD; TL; LT_SUC; LT_0]]);;

(* a filter of a pairwise related list is pairwise related *)
let PAIRWISE_FILTER_SUBLIST = prove
 (`!R P (l:A list). PAIRWISE R l ==> PAIRWISE R (FILTER P l)`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[FILTER; PAIRWISE] THEN STRIP_TAC THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[PAIRWISE] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM ALL_MEM]) THEN
  ASM_SIMP_TAC[GSYM ALL_MEM; MEM_FILTER]);;

(* two strictly increasing lists with the same members are equal *)
let PAIRWISE_INCREASING_MEM_EQ = prove
 (`!l1 l2:int list.
     PAIRWISE (<) l1 /\ PAIRWISE (<) l2 /\
     (!x. MEM x l1 <=> MEM x l2)
     ==> l1 = l2`,
  LIST_INDUCT_TAC THEN GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `l2:int list` list_CASES) THEN
  REWRITE_TAC[MEM; NOT_CONS_NIL; CONS_11; PAIRWISE; GSYM ALL_MEM] THENL
   [MESON_TAC[]; MESON_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `h:int = h'` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[INT_LT_ANTISYM]; ASM_REWRITE_TAC[]] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[INT_LT_REFL]);;

(* a non-empty strictly increasing list in [0, q] is monotone *)
let PAIRWISE_INCREASING_MONOTONE = prove
 (`!q l. ~(l = []) /\ ALL (\v. &0 <= v /\ v <= q) l /\ PAIRWISE (<) l
         ==> monotone_list q l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[monotone_list; PAIRWISE_EL_LT] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC INT_LT_IMP_LE THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC);;

(* the list from d down to 0 is strictly decreasing *)
let PAIRWISE_LIST_INIT_DOWN = prove
 (`!d. PAIRWISE (\a b. b < a) (list_init (d + &1) (\k. d - k))`,
  GEN_TAC THEN ASM_CASES_TAC `&0 <= d + &1` THENL
   [ALL_TAC;
    ASM_SIMP_TAC[list_init; PAIRWISE; INT_ARITH
      `~(&0 <= m) ==> m < &0`]] THEN
  REWRITE_TAC[PAIRWISE_EL_LT] THEN
  MP_TAC(ISPECL [`d + &1`; `\k:int. d - k`] LIST_INIT_EL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th] THEN
                       ASSUME_TAC(CONJUNCT2 th)) THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `i < num_of_int (d + &1)` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ASM_SIMP_TAC[]] THEN
  MATCH_MP_TAC(INT_ARITH `a < b ==> d - b < d - a`) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_LT]);;

(* the increasing list of the elements of [0, q] that are not in M *)
let MEM_FACE_COMPLEMENT = prove
 (`!q M v.
     MEM v (FILTER (\v. ~MEM v M) (list_init (q + &1) (\k. k))) <=>
     &0 <= v /\ v <= q /\ ~MEM v M`,
  REWRITE_TAC[MEM_FILTER; MEM_LIST_INIT_ID;
    INT_ARITH `v < q + &1 <=> v <= q`] THEN
  CONV_TAC TAUT);;

(* the fold of simplex_face over a strictly decreasing list M in [0, q]
   that is not all of [0, q] ends with b acted on by the increasing list
   of the other elements of [0, q] (the induction of Lemma "The face with
   given vertices") *)
let SIMPLEX_FACE_FOLD = prove
 (`!X M q b.
     valid_simplicial_set X /\ PAIRWISE (\a b. b < a) M /\
     ALL (\v. &0 <= v /\ v <= q) M /\
     (?v. &0 <= v /\ v <= q /\ ~MEM v M) /\ abstract_member X q b
     ==> FST (list_fold_left (\(a,k) v. (abstract_face X v k a,k - &1))
                (b,q) M) =
         abstract_action X q b
           (FILTER (\v. ~MEM v M) (list_init (q + &1) (\k. k)))`,
  GEN_TAC THEN LIST_INDUCT_TAC THENL
   [REPEAT STRIP_TAC THEN
    REWRITE_TAC[list_fold_left; MEM; FILTER_ALL_EQ; GSYM ALL_MEM] THEN
    SIMP_TAC[FILTER_ALL_EQ; ALL_T; ETA_AX] THEN
    REWRITE_TAC[GSYM identity_monotone] THEN
    ASM_SIMP_TAC[ACTION_ELEMENTARY];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
    REWRITE_TAC[PAIRWISE; ALL; MEM; DE_MORGAN_THM] THEN
  STRIP_TAC THEN REWRITE_TAC[list_fold_left] THEN
  CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM ALL_MEM]) THEN
  SUBGOAL_THEN `&1 <= q` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`X:simplicial_set`; `q:int`; `b:abstract_simplex`;
    `h:int`] ABSTRACT_FACE_AS_ACTION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o ISPECL [`q - &1`; `abstract_face X h q b`])
  THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[GSYM ALL_MEM] THEN CONJ_TAC THENL
     [X_GEN_TAC `x:int` THEN DISCH_TAC THEN
      REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `x:int`)) THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      ASM_CASES_TAC `v < h:int` THENL
       [EXISTS_TAC `v:int` THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
        EXISTS_TAC `h:int` THEN
        CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
        CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
        ASM_MESON_TAC[INT_LT_REFL]]];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[INT_ARITH `q - &1 + &1 = q`] THEN
  ABBREV_TAC `L = FILTER (\v. ~MEM v t) (list_init q (\k. k))` THEN
  SUBGOAL_THEN `!x. MEM x L <=> &0 <= x /\ x <= q - &1 /\ ~MEM x t`
  ASSUME_TAC THENL
   [EXPAND_TAC "L" THEN REWRITE_TAC[MEM_FILTER; MEM_LIST_INIT_ID] THEN
    REWRITE_TAC[INT_ARITH `x < q <=> x <= q - &1`] THEN CONV_TAC TAUT;
    ALL_TAC] THEN
  SUBGOAL_THEN `PAIRWISE (<) (L:int list)` ASSUME_TAC THENL
   [EXPAND_TAC "L" THEN MATCH_MP_TAC PAIRWISE_FILTER_SUBLIST THEN
    REWRITE_TAC[PAIRWISE_LIST_INIT_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN `monotone_list (q - &1) L` ASSUME_TAC THENL
   [MATCH_MP_TAC PAIRWISE_INCREASING_MONOTONE THEN
    ASM_REWRITE_TAC[GSYM ALL_MEM] THEN
    CONJ_TAC THENL [ALL_TAC; ASM_MESON_TAC[]] THEN
    SUBGOAL_THEN `~MEM (h:int) t` ASSUME_TAC THENL
     [ASM_MESON_TAC[INT_LT_REFL]; ALL_TAC] THEN
    DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th; MEM])) THEN
    ASM_CASES_TAC `v < h:int` THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `v:int`);
      FIRST_X_ASSUM(MP_TAC o SPEC `h:int`)] THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`q:int`; `h:int`] FACE_MONOTONE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`X:simplicial_set`; `q:int`; `b:abstract_simplex`;
    `face_monotone q h`; `L:int list`] ACTION_COMPOSE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC PAIRWISE_INCREASING_MEM_EQ THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[compose_monotone; PAIRWISE_MAP] THEN
    UNDISCH_TAC `PAIRWISE (<) (L:int list)` THEN
    REWRITE_TAC[PAIRWISE_EL_LT] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `MEM (EL i L) L /\ MEM (EL j L) (L:int list)`
    MP_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC MEM_EL THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `j:num`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 <= EL i L /\ EL i L < q /\
                  &0 <= EL j L /\ EL j (L:int list) < q`
    STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ASM_SIMP_TAC[]] THEN
    ASM_ARITH_TAC;
    MATCH_MP_TAC PAIRWISE_FILTER_SUBLIST THEN
    REWRITE_TAC[PAIRWISE_LIST_INIT_ID];
    ALL_TAC] THEN
  X_GEN_TAC `x:int` THEN
  REWRITE_TAC[compose_monotone; MEM_MAP; MEM_FILTER;
    MEM_LIST_INIT_ID] THEN
  ASM_REWRITE_TAC[] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `y:int` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `y < q:int` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `x = list_nth (face_monotone q h) y` THEN
    ASM_SIMP_TAC[] THEN COND_CASES_TAC THEN DISCH_THEN SUBST1_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [ALL_TAC; ASM_ARITH_TAC] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN DISCH_TAC THEN
    SUBGOAL_THEN `y + &1 < h` MP_TAC THENL
     [ASM_MESON_TAC[]; ASM_ARITH_TAC];
    STRIP_TAC THEN ASM_CASES_TAC `x < h:int` THENL
     [EXISTS_TAC `x:int` THEN
      SUBGOAL_THEN `&0 <= x /\ x < q` ASSUME_TAC THENL
       [ASM_ARITH_TAC; ASM_SIMP_TAC[]] THEN ASM_ARITH_TAC;
      EXISTS_TAC `x - &1` THEN
      SUBGOAL_THEN `&0 <= x - &1 /\ x - &1 < q /\ ~(x - &1 < h)`
      STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ASM_SIMP_TAC[]] THEN
      REPEAT CONJ_TAC THEN TRY ARITH_TAC THEN TRY ASM_ARITH_TAC THEN
      DISCH_TAC THEN SUBGOAL_THEN `x - &1 < h` MP_TAC THENL
       [ASM_MESON_TAC[]; ASM_ARITH_TAC]]]);;

(* simplex_face X d a V is the action a . V *)
let SIMPLEX_FACE_ACTION = prove
 (`!X d a q V.
     valid_simplicial_set X /\ abstract_member X d a /\
     face_vertices q d V
     ==> simplex_face X d a V = abstract_action X d a V`,
  REPEAT GEN_TAC THEN REWRITE_TAC[face_vertices; GSYM ALL_MEM] THEN
  STRIP_TAC THEN REWRITE_TAC[simplex_face] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ABBREV_TAC `M = FILTER (\v. ~MEM v V) (list_init (d + &1)
    (\k. d - k))`
  THEN
  SUBGOAL_THEN `!x. MEM x M <=> &0 <= x /\ x <= d /\ ~MEM x V`
  ASSUME_TAC THENL
   [EXPAND_TAC "M" THEN REWRITE_TAC[MEM_FILTER; MEM_LIST_INIT_ANY] THEN
    GEN_TAC THEN EQ_TAC THENL
     [STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN EXISTS_TAC `d - x:int` THEN
      ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(V:int list = [])` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `list_length (V:int list) = q + &1` THEN
    ASM_REWRITE_TAC[list_length; LENGTH] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`X:simplicial_set`; `M:int list`; `d:int`;
    `a:abstract_simplex`] SIMPLEX_FACE_FOLD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GSYM ALL_MEM] THEN REPEAT CONJ_TAC THENL
     [EXPAND_TAC "M" THEN MATCH_MP_TAC PAIRWISE_DECREASING_FILTER THEN
      REWRITE_TAC[PAIRWISE_LIST_INIT_DOWN];
      MESON_TAC[];
      EXISTS_TAC `HD V:int` THEN
      SUBGOAL_THEN `MEM (HD V:int) V` ASSUME_TAC THENL
       [UNDISCH_TAC `~(V:int list = [])` THEN
        STRUCT_CASES_TAC(ISPEC `V:int list` list_CASES) THEN
        REWRITE_TAC[HD; MEM];
        ASM_SIMP_TAC[]]];
    DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC PAIRWISE_INCREASING_MEM_EQ THEN
  ASM_REWRITE_TAC[MEM_FACE_COMPLEMENT] THEN CONJ_TAC THENL
   [MATCH_MP_TAC PAIRWISE_FILTER_SUBLIST THEN
    REWRITE_TAC[PAIRWISE_LIST_INIT_ID];
    ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Lemma "The induced cochain".                                              *)
(* ------------------------------------------------------------------------- *)

(* gamma_v of a finite sum is the sum of gamma_v *)
let COCHAIN_FRAG_ITERATE = prove
 (`!(v:A->int) (f:B->A frag) s.
     FINITE s
     ==> cochain_frag v (iterate frag_add s f) =
         isum s (\i. cochain_frag v (f i))`,
  GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[MATCH_MP ITERATE_CLAUSES MONOIDAL_FRAG_ADD; ISUM_CLAUSES;
    NEUTRAL_FRAG_ADD; COCHAIN_FRAG_CLAUSES]);;

(* a property of all abstract simplices, by their form Absm d y *)
let ABSM_INDUCT_ANY = prove
 (`!P. (!d y. P (Absm d y)) ==> !a. P a`,
  MESON_TAC[ABSM_CASES]);;

(* gamma_c of the chain of an abstract simplex b is c-bar b *)
let COCHAIN_ABSTRACT_FRAG = prove
 (`!(c:simplex->int) b.
     cochain_frag (gmsm_cochain c) (abstract_frag b) =
     abstract_cochain c b`,
  GEN_TAC THEN MATCH_MP_TAC ABSM_INDUCT_ANY THEN
  MAP_EVERY X_GEN_TAC [`d:degeneracy`; `y:simplex`] THEN
  MP_TAC(ISPEC `d:degeneracy` (cases "degeneracy")) THEN
  DISCH_THEN(X_CHOOSE_THEN `l:int list` SUBST1_TAC) THEN
  REWRITE_TAC[abstract_frag; abstract_cochain; degeneracy_is_identity;
    injectivity "degeneracy"] THEN
  COND_CASES_TAC THEN
  REWRITE_TAC[COCHAIN_FRAG_CLAUSES; gmsm_cochain] THEN
  CONV_TAC(TOP_DEPTH_CONV CONSTRUCTOR_MATCH_CONV) THEN REFL_TAC);;

(* (a) gamma_c of the differential of a member is the alternating sum of
   c-bar over its faces; so simplicial_cocycle is cocycle_modulo for the
   chains of X *)
let INDUCED_COCHAIN_DIFFERENTIAL = prove
 (`!X m n c.
     valid_simplicial_set X /\ &0 <= m /\ &0 <= n
     ==> (!q x.
            &1 <= q /\ simplicial_member X q x
            ==> cochain_frag (gmsm_cochain c)
                  (chain_of (differential (chains X) q (Gmsm x))) =
                isum {i | &0 <= i /\ i <= q}
                  (\i. sign_power i * abstract_cochain c
                    (face X i q x)))
         /\
         (simplicial_cocycle X m n c <=>
          cocycle_modulo (chains X) m n (gmsm_cochain c))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!q x.
      &1 <= q /\ simplicial_member X q x
      ==> cochain_frag (gmsm_cochain c)
            (chain_of (differential (chains X) q (Gmsm x))) =
          isum {i | &0 <= i /\ i <= q}
            (\i. sign_power i * abstract_cochain c (face X i q x))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[CHAINS_DIFFERENTIAL] THEN
    ASM_SIMP_TAC[FACE_SUM_ITERATE; INT_ARITH `&1 <= q ==> ~(q < &1)`;
      COCHAIN_FRAG_ITERATE; FINITE_INT_SEG; COCHAIN_FRAG_CLAUSES;
      COCHAIN_ABSTRACT_FRAG] THEN
    REWRITE_TAC[isum] THEN
    MATCH_MP_TAC(MATCH_MP ITERATE_EQ MONOIDAL_INT_ADD) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    REWRITE_TAC[ABSTRACT_FACE_NONDEGENERATE];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[simplicial_cocycle; cocycle_modulo;
    CHAINS_MEMBER] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  EQ_TAC THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [ASM_SIMP_TAC[INT_ARITH `&0 <= n ==> &1 <= n + &1`];
    FIRST_X_ASSUM(MP_TAC o SPECL [`Gmsm x`; `x:simplex`]) THEN
    ASM_SIMP_TAC[INT_ARITH `&0 <= n ==> &1 <= n + &1`]]);;

(* a pairwise related list is pairwise related for any relation that
   follows from it on its members *)
let PAIRWISE_MEM_IMP = prove
 (`!R R' (l:A list).
     PAIRWISE R l /\ (!x y. MEM x l /\ MEM y l /\ R x y ==> R' x y)
     ==> PAIRWISE R' l`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[PAIRWISE; MEM; GSYM ALL_MEM] THEN
  REPEAT STRIP_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[]);;

(* the element r of V with the element i removed (counting from k) *)
let LIST_NTH_FILTERI_FROM = prove
 (`!V k i r.
     k <= i /\ i < k + list_length V /\ &0 <= r /\
     r < list_length V - &1
     ==> list_nth (list_filteri_from k (\j v. ~(j = i)) (V:A list)) r =
         list_nth V (if r < i - k then r else r + &1)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[list_length; LENGTH] THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[list_filteri_from; LIST_LENGTH_CONS] THEN
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `k:int = i` THENL
   [ASM_SIMP_TAC[LIST_FILTERI_PAST; INT_ARITH `i < i + &1`;
      INT_SUB_REFL; INT_ARITH `&0 <= r ==> ~(r < &0)`; LIST_NTH_CONS];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `r = &0` THENL
   [ASM_SIMP_TAC[LIST_NTH_CONS; INT_ARITH
      `k <= i /\ ~(k = i) ==> &0 < i - k`];
    ALL_TAC] THEN
  SUBGOAL_THEN `r = (r - &1) + &1` SUBST1_TAC THENL
   [ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[LIST_NTH_CONS; INT_ARITH
    `&0 <= r /\ ~(r = &0) ==> &0 <= r - &1`] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`k + &1`; `i:int`; `r - &1`]) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[INT_ARITH `i - (k + &1) = i - k - &1`;
    INT_ARITH `r - &1 < i - k - &1 <=> r - &1 + &1 < i - k`] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  ASM_SIMP_TAC[LIST_NTH_CONS; INT_ARITH
    `&0 <= r /\ ~(r = &0) ==> &0 <= r - &1 /\ &0 <= r - &1 + &1`]);;

(* removing the element at position i is composing with delta^i *)
let LIST_FILTERI_FACE_MONOTONE = prove
 (`!V i. &0 <= i /\ i < list_length V
         ==> list_filteri (\k v. ~(k = i)) (V:int list) =
             compose_monotone V (face_monotone (list_length V - &1) i)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`list_length (V:int list) - &1`; `i:int`]
    FACE_MONOTONE_PROPERTIES) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  REWRITE_TAC[LIST_EQ_INT; LENGTH_COMPOSE_MONOTONE; list_filteri] THEN
  ASM_SIMP_TAC[LIST_LENGTH_FILTERI_FROM; INT_ADD_LID; INT_LE_REFL] THEN
  X_GEN_TAC `t:int` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[LIST_NTH_FILTERI_FROM; INT_ADD_LID; INT_LE_REFL;
    INT_SUB_RZERO; compose_monotone; LIST_NTH_MAP]);;

(* a degenerate abstract simplex has c-bar 0 *)
let ABSTRACT_COCHAIN_DEGENERATE = prove
 (`!(c:simplex->int) b.
     abstract_is_degenerate b ==> abstract_cochain c b = &0`,
  GEN_TAC THEN MATCH_MP_TAC ABSM_INDUCT_ANY THEN
  MAP_EVERY X_GEN_TAC [`d:degeneracy`; `y:simplex`] THEN
  MP_TAC(ISPEC `d:degeneracy` (cases "degeneracy")) THEN
  DISCH_THEN(X_CHOOSE_THEN `l:int list` SUBST1_TAC) THEN
  SIMP_TAC[abstract_is_degenerate; degeneracy_is_identity;
    abstract_cochain; injectivity "degeneracy"]);;

(* s_t b is degenerate *)
let DEGENERATE_ONCE_DEGENERATE = prove
 (`!t b. abstract_is_degenerate (degenerate_once t b)`,
  GEN_TAC THEN MATCH_MP_TAC ABSM_INDUCT_ANY THEN
  MAP_EVERY X_GEN_TAC [`d:degeneracy`; `y:simplex`] THEN
  MP_TAC(ISPEC `d:degeneracy` (cases "degeneracy")) THEN
  DISCH_THEN(X_CHOOSE_THEN `l:int list` SUBST1_TAC) THEN
  REWRITE_TAC[degenerate_once; insert_degeneracy;
    abstract_is_degenerate;
    degeneracy_is_identity] THEN
  STRUCT_CASES_TAC(ISPEC `l:int list` list_CASES) THEN
  REWRITE_TAC[insert_index] THEN TRY COND_CASES_TAC THEN
  REWRITE_TAC[NOT_CONS_NIL]);;

(* (b) to (d): c_a V = c-bar (a . V), c_a and the faces and degeneracies
   of a, and c_a is a cocycle when c is *)
let INDUCED_COCHAIN = prove
 (`!X m n c d a.
     valid_simplicial_set X /\ &0 <= m /\ &0 <= n /\
     abstract_member X d a
     ==> (!q V. face_vertices q d V
                ==> induced_cochain X c d a V =
                    abstract_cochain c (abstract_action X d a V)) /\
         (!i q V. &1 <= d /\ &0 <= i /\ i <= d /\
                  face_vertices q (d - &1) V
                  ==> induced_cochain X c (d - &1)
                    (abstract_face X i d a)
                        V =
                      face_pull i (induced_cochain X c d a) V) /\
         (!j q V. &0 <= j /\ j <= d /\ face_vertices q (d + &1) V
                  ==> induced_cochain X c (d + &1) (degenerate_once j a)
                        V =
                      degeneracy_pull j (induced_cochain X c d a) V) /\
         (simplicial_cocycle X m n c
          ==> simplex_cocycle m n d (induced_cochain X c d a))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (* (b), by Lemma "The face with given vertices" *)
  SUBGOAL_THEN
   `!e b q V. abstract_member X e b /\ face_vertices q e V
              ==> induced_cochain X (c:simplex->int) e b V =
                  abstract_cochain c (abstract_action X e b V)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[induced_cochain] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC SIMPLEX_FACE_ACTION THEN
    EXISTS_TAC `q:int` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!e q V. face_vertices q e V ==> monotone_list e V`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[face_vertices] THEN STRIP_TAC THEN
    MATCH_MP_TAC PAIRWISE_INCREASING_MONOTONE THEN
      ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN UNDISCH_TAC `list_length (V:int list) = q + &1` THEN
    ASM_REWRITE_TAC[list_length; LENGTH] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    EXISTS_TAC `q:int` THEN ASM_REWRITE_TAC[];
    (* (c) the faces *)
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`d:int`; `i:int`] FACE_MONOTONE_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `face_vertices q d (MAP (\v. if v >= i then v + &1 else v) V)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `face_vertices q (d - &1) V` THEN
      REWRITE_TAC[face_vertices; LIST_LENGTH_MAP; GSYM ALL_MEM;
        MEM_MAP; PAIRWISE_MAP] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [X_GEN_TAC `w:int` THEN
        DISCH_THEN(X_CHOOSE_THEN `v:int` STRIP_ASSUME_TAC) THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `v:int`) THEN ASM_REWRITE_TAC[] THEN
        COND_CASES_TAC THEN ASM_ARITH_TAC;
        MATCH_MP_TAC PAIRWISE_MEM_IMP THEN
        EXISTS_TAC `(<):int->int->bool` THEN ASM_REWRITE_TAC[] THEN
        REPEAT GEN_TAC THEN STRIP_TAC THEN
        REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC];
      ALL_TAC] THEN
    REWRITE_TAC[face_pull] THEN
    MP_TAC(ISPECL [`X:simplicial_set`; `d:int`; `a:abstract_simplex`;
      `i:int`] ABSTRACT_FACE_AS_ACTION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT2 th) THEN
                         MP_TAC(CONJUNCT1 th)) THEN
    FIRST_ASSUM(fun th ->
      MP_TAC(ISPECL [`d - &1`; `abstract_face X i d a`; `q:int`;
                     `V:int list`] th) THEN
      MP_TAC(ISPECL [`d:int`; `a:abstract_simplex`; `q:int`;
        `MAP (\v. if v >= i then v + &1 else v) V`] th)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`X:simplicial_set`; `d:int`; `a:abstract_simplex`;
      `face_monotone d i`; `V:int list`] ACTION_COMPOSE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN FIRST_ASSUM MATCH_MP_TAC THEN
      EXISTS_TAC `q:int` THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC] THEN
    AP_TERM_TAC THEN REWRITE_TAC[compose_monotone] THEN
    MATCH_MP_TAC MAP_EQ THEN
    UNDISCH_TAC `face_vertices q (d - &1) V` THEN
    REWRITE_TAC[face_vertices; GSYM ALL_MEM] THEN STRIP_TAC THEN
    X_GEN_TAC `v:int` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `v:int`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `&0 <= v /\ v < d` (fun th -> ASM_SIMP_TAC[th]) THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[INT_GE] THEN COND_CASES_TAC THEN COND_CASES_TAC THEN
    ASM_ARITH_TAC;
    (* (c) the degeneracies *)
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`d:int`; `j:int`] DEGENERACY_MONOTONE_LIST) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`X:simplicial_set`; `d:int`; `a:abstract_simplex`]
      ACTION_ELEMENTARY) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `j:int` o CONJUNCT1 o CONJUNCT2 o
      CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`X:simplicial_set`; `d:int`; `a:abstract_simplex`;
      `degeneracy_monotone d j`] ACTION_MEMBER) THEN
    ASM_REWRITE_TAC[INT_ARITH `(d + &2) - &1 = d + &1`] THEN
      DISCH_TAC THEN
    SUBGOAL_THEN `monotone_list (d + &1) V` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(fun th ->
      MP_TAC(ISPECL [`d + &1`; `abstract_action X d a
        (degeneracy_monotone d j)`; `q:int`; `V:int list`] th)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`X:simplicial_set`; `d:int`; `a:abstract_simplex`;
      `degeneracy_monotone d j`; `V:int list`] ACTION_COMPOSE) THEN
    ASM_REWRITE_TAC[INT_ARITH `(d + &2) - &1 = d + &1`] THEN
    DISCH_THEN SUBST1_TAC THEN
    (* sigma^j o V is V^(-j) *)
    SUBGOAL_THEN
     `compose_monotone (degeneracy_monotone d j) V =
      MAP (\v. if v > j then v - &1 else v) V`
    (fun th -> SUBST1_TAC th THEN ASSUME_TAC th) THENL
     [REWRITE_TAC[compose_monotone] THEN MATCH_MP_TAC MAP_EQ THEN
      UNDISCH_TAC `face_vertices q (d + &1) V` THEN
      REWRITE_TAC[face_vertices; GSYM ALL_MEM] THEN STRIP_TAC THEN
      X_GEN_TAC `v:int` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `v:int`) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN
      REWRITE_TAC[degeneracy_monotone] THEN
      MP_TAC(ISPECL [`d + &2`; `\k:int. if k <= j then k else k - &1`]
        LIST_INIT_PROPERTIES) THEN
      DISCH_THEN(MP_TAC o SPEC `v:int` o CONJUNCT1 o CONJUNCT2) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[INT_GT] THEN COND_CASES_TAC THEN COND_CASES_TAC THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `monotone_list d (MAP (\v. if v > j then v - &1
      else v) V)`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC MONOTONE_LIST_COMPOSE THEN
      ASM_REWRITE_TAC[INT_ARITH `(d + &2) - &1 = d + &1`];
      ALL_TAC] THEN
    REWRITE_TAC[degeneracy_pull] THEN COND_CASES_TAC THENL
     [(* V contains j and j + 1: V^(-j) repeats, a . V^(-j) is
         degenerate *)
      MATCH_MP_TAC ABSTRACT_COCHAIN_DEGENERATE THEN
      UNDISCH_TAC `face_vertices q (d + &1) V` THEN
      REWRITE_TAC[face_vertices] THEN STRIP_TAC THEN
      MP_TAC(SPECL [`V:int list`;
        `j:int`] PAIRWISE_CONSECUTIVE_SPLIT) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `A:int list` (X_CHOOSE_TAC `B:int list`))
      THEN
      MP_TAC(ISPECL [`X:simplicial_set`; `d:int`; `a:abstract_simplex`;
        `MAP (\v. if v > j then v - &1 else v) V`;
          `LENGTH (A:int list)`]
        ACTION_REPEATS) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
          ASM_REWRITE_TAC[repeats_at] THEN
          REWRITE_TAC[MAP_APPEND; MAP; LENGTH_APPEND;
            LENGTH_MAP; LENGTH]
          THEN CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN
          REWRITE_TAC[EL_APPEND; LENGTH_MAP; LT_REFL; SUB_REFL;
            ARITH_RULE `~(SUC n < n)`; ARITH_RULE `SUC
              n - n = SUC 0`] THEN
          REWRITE_TAC[EL; HD; TL] THEN
          REWRITE_TAC[INT_GT; INT_LT_REFL; INT_ARITH `j < j + &1`] THEN
          INT_ARITH_TAC;
        STRIP_TAC THEN ASM_REWRITE_TAC[DEGENERATE_ONCE_DEGENERATE]];
      (* otherwise V^(-j) is a face of Delta^d, and (b) *)
      CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      EXISTS_TAC `q:int` THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `face_vertices q (d + &1) V` THEN
      REWRITE_TAC[face_vertices; LIST_LENGTH_MAP; GSYM ALL_MEM;
        MEM_MAP; PAIRWISE_MAP] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [X_GEN_TAC `w:int` THEN
        DISCH_THEN(X_CHOOSE_THEN `v:int` STRIP_ASSUME_TAC) THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `v:int`) THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[INT_GT] THEN COND_CASES_TAC THEN ASM_ARITH_TAC;
        MATCH_MP_TAC PAIRWISE_MEM_IMP THEN
        EXISTS_TAC `(<):int->int->bool` THEN ASM_REWRITE_TAC[] THEN
        MAP_EVERY X_GEN_TAC [`v:int`; `w:int`] THEN STRIP_TAC THEN
        SUBGOAL_THEN `~(v = j /\ w = j + &1)` MP_TAC THENL
         [ASM_MESON_TAC[]; ALL_TAC] THEN
        REWRITE_TAC[INT_GT] THEN
        REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC]];
    (* (d) *)
    REWRITE_TAC[simplicial_cocycle; simplex_cocycle] THEN DISCH_TAC THEN
    X_GEN_TAC `V:int list` THEN DISCH_TAC THEN
    SUBGOAL_THEN `monotone_list d V` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `list_length (V:int list) = (n + &1) + &1` ASSUME_TAC
    THENL [ASM_MESON_TAC[face_vertices]; ALL_TAC] THEN
    MP_TAC(ISPECL [`X:simplicial_set`; `d:int`; `a:abstract_simplex`;
      `V:int list`] ACTION_MEMBER) THEN
    ASM_REWRITE_TAC[INT_ARITH `((n + &1) + &1) - &1 = n + &1`] THEN
    ABBREV_TAC `b = abstract_action X d a V` THEN DISCH_TAC THEN
    (* a . V_i = d_i b *)
    SUBGOAL_THEN
     `!i. &0 <= i /\ i <= n + &1
          ==> induced_cochain X c d a (list_filteri (\k v.
            ~(k = i)) V) =
              abstract_cochain c (abstract_face X i (n + &1) b)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      FIRST_ASSUM(fun th ->
        MP_TAC(ISPECL [`d:int`; `a:abstract_simplex`; `n:int`;
          `list_filteri (\k v. ~(k = i)) (V:int list)`] th)) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FACE_VERTICES_FACE THEN
        ASM_REWRITE_TAC[];
        DISCH_THEN SUBST1_TAC] THEN
      AP_TERM_TAC THEN
      MP_TAC(SPECL [`V:int list`;
        `i:int`] LIST_FILTERI_FACE_MONOTONE) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
      ASM_REWRITE_TAC[INT_ARITH `((n + &1) + &1) - &1 = n + &1`] THEN
      MP_TAC(SPECL [`n + &1`; `i:int`] FACE_MONOTONE_FACTS) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
      MP_TAC(ISPECL [`X:simplicial_set`; `d:int`; `a:abstract_simplex`;
        `V:int list`; `face_monotone (n + &1) i`] ACTION_COMPOSE) THEN
      ASM_REWRITE_TAC[INT_ARITH `((n + &1) + &1) - &1 = n + &1`] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      MP_TAC(ISPECL [`X:simplicial_set`; `n + &1`; `b:abstract_simplex`]
        ACTION_ELEMENTARY) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `i:int` o CONJUNCT1 o CONJUNCT2) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `isum {i | &0 <= i /\ i <= n + &1}
        (\i. sign_power i *
             induced_cochain X c d a (list_filteri (\k v.
               ~(k = i)) V)) =
      isum {i | &0 <= i /\ i <= n + &1}
        (\i. sign_power i *
             abstract_cochain c (abstract_face X i (n + &1) b))`
    SUBST1_TAC THENL
     [REWRITE_TAC[isum] THEN
      MATCH_MP_TAC(MATCH_MP ITERATE_EQ MONOIDAL_INT_ADD) THEN
      ASM_SIMP_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    (* b non-degenerate: the cocycle condition; b degenerate: the sum
       is 0, by Lemma "Faces of degeneracies" (c) *)
    UNDISCH_TAC `abstract_member X (n + &1) b` THEN
    SPEC_TAC(`b:abstract_simplex`,`b:abstract_simplex`) THEN
    MATCH_MP_TAC ABSM_INDUCT_ANY THEN
    MAP_EVERY X_GEN_TAC [`e:degeneracy`; `y:simplex`] THEN
    MP_TAC(ISPEC `e:degeneracy` (cases "degeneracy")) THEN
    DISCH_THEN(X_CHOOSE_THEN `l:int list` SUBST1_TAC) THEN
    REWRITE_TAC[ABSTRACT_MEMBER_ABSM; degeneracy_length] THEN
    ASM_CASES_TAC `l:int list = []` THENL
     [ASM_REWRITE_TAC[ABSTRACT_FACE_NONDEGENERATE; list_length; LENGTH;
        INT_SUB_RZERO] THEN
      STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `&0 <= HD l
      /\ HD l + &1 <= n + &1` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `degeneracy_valid (n + &1) (Dgop l)` THEN
      UNDISCH_TAC `~(l:int list = [])` THEN
      SPEC_TAC(`l:int list`,`l:int list`) THEN LIST_INDUCT_TAC THEN
      REWRITE_TAC[NOT_CONS_NIL; degeneracy_valid; HD] THEN
      STRIP_TAC THEN
      FIRST_X_ASSUM(STRIP_ASSUME_TAC o
        MATCH_MP DECREASING_NONNEGATIVE_CONS) THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPECL [`X:simplicial_set`; `n + &1`; `l:int list`;
      `y:simplex`]
      ABSTRACT_FACE_DEGENERATE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC(INTEGER_RULE `x = &0 ==> (x == &0) (mod m)`) THEN
    MATCH_MP_TAC ISUM_TWO_TERMS THEN EXISTS_TAC `HD l:int` THEN
    REWRITE_TAC[FINITE_INT_SEG; IN_ELIM_THM] THEN
    REPEAT CONJ_TAC THEN TRY ASM_ARITH_TAC THENL
     [REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:int`) THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[ABSTRACT_COCHAIN_DEGENERATE; INT_MUL_RZERO];
      FIRST_X_ASSUM(MP_TAC o SPEC `HD l:int`) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
        ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[SIGN_POWER_SUC] THEN INT_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Theorem VALID_WHITEHEAD_TWISTING.                                         *)
(* ------------------------------------------------------------------------- *)

(* degenerate (Dgop []) is the identity *)
let DEGENERATE_EMPTY = prove
 (`!b. degenerate (Dgop []) b = b`,
  MATCH_MP_TAC ABSM_INDUCT_ANY THEN
  REWRITE_TAC[degenerate; compose_degeneracies; ITLIST]);;

(* degenerate (Dgop (CONS j k)) is s_j after degenerate (Dgop k) *)
let DEGENERATE_CONS = prove
 (`!j k b. degenerate (Dgop (CONS j k)) b =
           degenerate_once j (degenerate (Dgop k) b)`,
  GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC ABSM_INDUCT_ANY THEN
  REWRITE_TAC[degenerate; compose_degeneracies; ITLIST;
    degenerate_once]);;

(* (a) Phi is a simplicial map from X to K^n: the membership and the
   degeneracies for every cochain, the faces for a cocycle *)
let CHARACTERISTIC_MAP = prove
 (`!X grp m n c.
     valid_simplicial_set X /\ &0 <= m /\ &2 <= n /\
     (!i. &1 <= i /\ i < n ==> grp i = cyclic_tower m i)
     ==> (!d a. abstract_member X d a
                ==> abstract_member
                      (group_simplicial_set (cyclic_tower m n)) d
                      (characteristic_map X grp m n c d a)) /\
         (!d a j. abstract_member X d a /\ &0 <= j /\ j <= d
                  ==> degenerate_once j
                        (characteristic_map X grp m n c d a) =
                      characteristic_map X grp m n c (d + &1)
                        (degenerate_once j a)) /\
         (!e J d a. abstract_member X d a /\ degeneracy_valid e J /\
                    e - degeneracy_length J = d
                    ==> characteristic_map X grp m n c e
                          (degenerate J a) =
                        degenerate J
                          (characteristic_map X grp m n c d a)) /\
         (simplicial_cocycle X m n c
          ==> !d a i. abstract_member X d a /\ &1 <= d /\
                      &0 <= i /\ i <= d
                      ==> abstract_face
                            (group_simplicial_set
                              (cyclic_tower m n)) i d
                            (characteristic_map X grp m n c d a) =
                          characteristic_map X grp m n c (d - &1)
                            (abstract_face X i d a))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= &0 /\ &1 <= n` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  (* the degeneracies, by Theorem COCYCLE_ELEMENT (c) and (a) and
     Lemma "The induced cochain" (c) *)
  SUBGOAL_THEN
   `!d a j. abstract_member X d a /\ &0 <= j /\ j <= d
            ==> degenerate_once j (characteristic_map X grp m n c d a) =
                characteristic_map X grp m n c (d + &1)
                  (degenerate_once j a)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `&0 <= d` ASSUME_TAC THENL
     [ASM_MESON_TAC[ABSTRACT_MEMBER_DIMENSION]; ALL_TAC] THEN
    MP_TAC(SPECL [`X:simplicial_set`; `m:int`; `n:int`;
      `c:simplex->int`;
      `d:int`; `a:abstract_simplex`] INDUCED_COCHAIN) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN
      ASM_ARITH_TAC; STRIP_TAC] THEN
    REWRITE_TAC[characteristic_map] THEN
    MP_TAC(SPECL [`grp:int->simplicial_group`; `m:int`; `n:int`;
      `d:int`; `induced_cochain X c d a`; `induced_cochain X c d a`]
      COCYCLE_ELEMENT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN(MP_TAC o SPEC `j:int` o el 3 o CONJUNCTS)] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(SPECL [`grp:int->simplicial_group`; `m:int`; `n:int`;
      `d + &1`; `degeneracy_pull j (induced_cochain X c d a)`;
      `induced_cochain X c (d + &1) (degenerate_once j a)`]
      COCYCLE_ELEMENT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[cochain_congruent] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(INTEGER_RULE `x = y ==> (x == y) (mod m)`) THEN
    CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    EXISTS_TAC `n:int` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [(* the membership: Lemma "The recursion of Psi" (a) *)
    REPEAT STRIP_TAC THEN REWRITE_TAC[characteristic_map] THEN
    MP_TAC(SPECL [`grp:int->simplicial_group`; `m:int`; `n:int`;
      `d:int`; `induced_cochain X c d a`]
        COCYCLE_ELEMENT_RECURSION) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ABSTRACT_MEMBER_DIMENSION];
      SIMP_TAC[]];
    (* degenerate J, by induction on J *)
    ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN
    MATCH_MP_TAC degeneracy_INDUCT THEN LIST_INDUCT_TAC THENL
     [REWRITE_TAC[DEGENERATE_EMPTY; degeneracy_length;
       list_length; LENGTH;
        INT_SUB_RZERO] THEN
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`e:int`; `d:int`; `a:abstract_simplex`] THEN
    REWRITE_TAC[DEGENERACY_VALID_PAIRWISE; PAIRWISE; ALL;
      degeneracy_length;
      LIST_LENGTH_CONS; DEGENERATE_CONS] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `degeneracy_valid (e - &1) (Dgop t)` ASSUME_TAC THENL
     [REWRITE_TAC[DEGENERACY_VALID_PAIRWISE] THEN ASM_REWRITE_TAC[] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[GSYM ALL_MEM]) THEN
      REWRITE_TAC[GSYM ALL_MEM] THEN REPEAT STRIP_TAC THEN
      REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `x:int` o check (is_forall o
        concl))) THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `abstract_member X (e - &1) (degenerate (Dgop t) a)` ASSUME_TAC
    THENL
     [MATCH_MP_TAC DEGENERATE_ACTION_MEMBER THEN
      ASM_REWRITE_TAC[degeneracy_length] THEN
      UNDISCH_TAC `abstract_member X d a` THEN MATCH_MP_TAC EQ_IMP THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`e - &1`; `degenerate (Dgop t) a`;
      `h:int`] o check (fun th ->
        can (find_term ((=) `degenerate_once:int->abstract_simplex->
          abstract_simplex`)) (concl th) && is_forall(concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[INT_ARITH `e - &1 + &1 = e`] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[degeneracy_length] THEN
    ASM_ARITH_TAC;
    (* the faces, by Theorem COCYCLE_ELEMENT (d) and (a) and Lemma "The
       induced cochain" (c), (d) *)
    DISCH_TAC THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `&0 <= d` ASSUME_TAC THENL
     [ASM_MESON_TAC[ABSTRACT_MEMBER_DIMENSION]; ALL_TAC] THEN
    MP_TAC(SPECL [`X:simplicial_set`; `m:int`; `n:int`;
      `c:simplex->int`;
      `d:int`; `a:abstract_simplex`] INDUCED_COCHAIN) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN
      ASM_ARITH_TAC; STRIP_TAC] THEN
    REWRITE_TAC[characteristic_map] THEN
    MP_TAC(SPECL [`grp:int->simplicial_group`; `m:int`; `n:int`;
      `d:int`; `induced_cochain X c d a`; `induced_cochain X c d a`]
      COCYCLE_ELEMENT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(MP_TAC o el 4 o CONJUNCTS)] THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[]; DISCH_THEN(MP_TAC o SPEC `i:int`)] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(SPECL [`grp:int->simplicial_group`; `m:int`; `n:int`;
      `d - &1`; `face_pull i (induced_cochain X c d a)`;
      `induced_cochain X c (d - &1) (abstract_face X i d a)`]
      COCYCLE_ELEMENT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[cochain_congruent] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(INTEGER_RULE `x = y ==> (x == y) (mod m)`) THEN
    CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    EXISTS_TAC `n:int` THEN ASM_REWRITE_TAC[]]);;

(* the cochain that whitehead_twisting passes to cocycle_head is the
   induced cochain *)
let WHITEHEAD_TWISTING_COCHAIN = prove
 (`!X (c:simplex->int) d s.
     (\vertices. match simplex_face X d (Absm (Dgop []) s) vertices with
                   Absm (Dgop []) y -> c y
                 | Absm (Dgop (CONS i l)) y -> &0) =
     induced_cochain X c d (Absm (Dgop []) s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM; induced_cochain] THEN
  X_GEN_TAC `V:int list` THEN
  MP_TAC(ISPEC `simplex_face X d (Absm (Dgop []) s) V` ABSM_CASES) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`e:degeneracy`; `y:simplex`] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPEC `e:degeneracy` (cases "degeneracy")) THEN
  DISCH_THEN(X_CHOOSE_THEN `l:int list` SUBST1_TAC) THEN
  MP_TAC(ISPEC `l:int list` list_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN
  CONV_TAC(TOP_DEPTH_CONV CONSTRUCTOR_MATCH_CONV) THEN
  REWRITE_TAC[abstract_cochain; injectivity "degeneracy";
    NOT_CONS_NIL]);;

(* (b) the Whitehead twisting is the universal twisting of
   Gamma_(n-1) after Phi, for every cochain *)
let WHITEHEAD_TWIST_UNIVERSAL = prove
 (`!X grp m n c d a.
     valid_simplicial_set X /\ &0 <= m /\ &2 <= n /\
     (!i. &1 <= i /\ i < n ==> grp i = cyclic_tower m i) /\
     abstract_member X d a /\ &1 <= d
     ==> twist (whitehead_twisting X grp m n c) d a =
         twist (universal_twisting (cyclic_tower m (n - &1))
                  (group_simplicial_set (cyclic_tower m n))) d
           (characteristic_map X grp m n c d a)`,
REPEAT GEN_TAC THEN STRIP_TAC THEN
  (* Lemma "The tower" (a) *)
  MP_TAC(SPEC `m:int` CYCLIC_TOWER) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC `n - &1` (CONJUNCT1 th)) THEN
    MP_TAC(SPEC `n - &1` (CONJUNCT2(CONJUNCT2(CONJUNCT2 th))))) THEN
  REWRITE_TAC[INT_ARITH `n - &1 + &1 = n`;
    valid_abelian_simplicial_group]
  THEN ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `(grp:int->simplicial_group) (n - &1) = cyclic_tower
    m (n - &1)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `GG = cyclic_tower m (n - &1)` THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `W = classifying_simplicial_set GG` THEN
  (* Theorem "The universal twisting" *)
  MP_TAC(SPEC `GG:simplicial_group` UNIVERSAL_TWISTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `U = universal_twisting GG W` THEN
  SUBGOAL_THEN `?f. U = Twist W GG f` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "U" THEN REWRITE_TAC[universal_twisting] THEN
     MESON_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  (* (a): the membership and the degeneracies *)
  MP_TAC(SPECL [`X:simplicial_set`; `grp:int->simplicial_group`;
    `m:int`; `n:int`; `c:simplex->int`] CHARACTERISTIC_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
    (ASSUME_TAC o CONJUNCT1))) THEN
  ABBREV_TAC `Phi = characteristic_map X grp m n c` THEN
  SUBGOAL_THEN
   `?tau. whitehead_twisting X grp m n c = Twist X GG tau /\
          !d s. tau d s =
                if d < n then simplicial_unit GG (d - &1)
                else cocycle_head grp m n d
                       (induced_cochain X c d (Absm (Dgop []) s))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[whitehead_twisting] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    ASM_REWRITE_TAC[WHITEHEAD_TWISTING_COCHAIN] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  (* first for a non-degenerate member *)
  SUBGOAL_THEN
   `!d x. simplicial_member X d x /\ &1 <= d
          ==> tau d x =
              twist (Twist W GG f) d (Phi d (Absm (Dgop []) x))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`grp:int->simplicial_group`; `m:int`; `n:int`;
      `d':int`; `induced_cochain X c d' (Absm (Dgop []) x)`;
      `induced_cochain X c d' (Absm (Dgop []) x)`] COCYCLE_ELEMENT) THEN
    MP_TAC(SPECL [`grp:int->simplicial_group`; `m:int`; `n:int`;
      `d':int`; `induced_cochain X c d' (Absm (Dgop []) x)`]
      COCYCLE_ELEMENT_RECURSION) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
    EXPAND_TAC "Phi" THEN REWRITE_TAC[characteristic_map] THEN
    ASM_REWRITE_TAC[] THEN COND_CASES_TAC THENL
     [REWRITE_TAC[cocycle_element] THEN
      ASM_SIMP_TAC[INT_ARITH `d < n ==> ~(n - &1 <= d - &1)`];
      ASM_SIMP_TAC[INT_ARITH `~(d < n) ==> n <= d`]];
    ALL_TAC] THEN
  (* then for any abstract member Absm (Dgop k) x *)
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    try let l = lhs(snd(strip_forall(concl th))) in
        fst(dest_var(fst(strip_comb l))) = "tau"
    with Failure _ -> false)) THEN
  MP_TAC(ISPEC `a:abstract_simplex` ABSM_CASES) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`K:degeneracy`; `x:simplex`] THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  MP_TAC(ISPEC `K:degeneracy` (cases "degeneracy")) THEN
  DISCH_THEN(X_CHOOSE_THEN `k:int list` SUBST_ALL_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[degeneracy_length] o
    GEN_REWRITE_RULE I [ABSTRACT_MEMBER_ABSM]) THEN
  SUBGOAL_THEN `&0 <= d` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `Absm (Dgop k) x = degenerate (Dgop k) (Absm (Dgop []) x)`
  ASSUME_TAC THENL
   [REWRITE_TAC[degenerate] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC COMPOSE_DEGENERACIES_RIGHT_IDENTITY
    THEN EXISTS_TAC `d:int` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `abstract_member X (d - list_length (k:int list)) (Absm
    (Dgop []) x)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ABSTRACT_MEMBER_ABSM; degeneracy_valid;
     degeneracy_length;
      decreasing_nonnegative] THEN
    REWRITE_TAC[prove(`list_length ([]:int list) = &0`,
      REWRITE_TAC[list_length; LENGTH]); INT_SUB_RZERO] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(Phi:int->abstract_simplex->abstract_simplex) d (Absm (Dgop k) x) =
    degenerate (Dgop k) (Phi (d - list_length (k:int list)) (Absm
      (Dgop []) x))`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC
     (LAND_CONV o RAND_CONV) [th])
    THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[degeneracy_length];
    ALL_TAC] THEN
  ABBREV_TAC `y = (Phi:int->abstract_simplex->abstract_simplex)
                    (d - list_length (k:int list)) (Absm (Dgop
                      []) x)` THEN
  SUBGOAL_THEN `abstract_member W (d - list_length (k:int list)) y`
    ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `valid_simplicial_set W` ASSUME_TAC THENL
   [ASM_MESON_TAC[valid_twisting_operator]; ALL_TAC] THEN
  REWRITE_TAC[TWIST_ABSM; degeneracy_indices; degeneracy_length] THEN
  MP_TAC(SPECL [`d:int`; `k:int list`] DEGENERACY_SURJECTION_STEP) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `MEM (d - &1) k` THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THENL
   [(* d - 1 in k: the unit on both sides *)
    MP_TAC(ISPECL [`W:simplicial_set`; `d - list_length (k:int list)`;
      `y:abstract_simplex`] ACTION_ELEMENTARY) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`d:int`;
      `Dgop k`] o last o CONJUNCTS) THEN
    ASM_REWRITE_TAC[degeneracy_length] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC TWIST_REPEATS_INT THEN
    MP_TAC(SPECL [`d:int`; `k:int list`] DEGENERACY_SURJECTION) THEN
    ASM_SIMP_TAC[];
    (* d - 1 not in k: the degeneracy of the twisting *)
    MP_TAC(SPECL [`d - &1`; `k:int list`] DEGENERACY_SURJECTION) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
      [ASM_ARITH_TAC; STRIP_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP MONOTONE_LIST_NONEMPTY o
      check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                           "monotone_list" with Failure _ ->
                             false)) THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `&1 <= d - list_length (k:int list)` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `(tau:int->simplex->abstract_simplex) (d - list_length
       (k:int list)) x =
      twist (Twist W GG f) (d - list_length (k:int list)) y`
    SUBST1_TAC THENL
     [EXPAND_TAC "y" THEN FIRST_ASSUM MATCH_MP_TAC THEN
       ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`W:simplicial_set`; `GG:simplicial_group`;
      `f:int->simplex->abstract_simplex`; `d - list_length
        (k:int list)`;
      `y:abstract_simplex`] TWIST_FACES_DEGENERACIES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`d:int`;
      `Dgop k`] o CONJUNCT1 o CONJUNCT2)
    THEN ASM_REWRITE_TAC[degeneracy_length] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC]);;

(* (c) and (d): the Whitehead twisting of a cocycle is a valid twisting
   operator, trivial on 1-simplices *)
let VALID_WHITEHEAD_TWISTING = prove
 (`!X grp m n c.
     valid_simplicial_set X /\ &0 <= m /\ &2 <= n /\
     (!i. &1 <= i /\ i < n ==> grp i = cyclic_tower m i) /\
     simplicial_cocycle X m n c
     ==> twisting_base (whitehead_twisting X grp m n c) = X /\
         twisting_group (whitehead_twisting X grp m n c) =
         cyclic_tower m (n - &1) /\
         valid_twisting_operator (whitehead_twisting X grp m n c) /\
         (!a. abstract_member X (&1) a
              ==> twist (whitehead_twisting X grp m n c) (&1) a =
                  simplicial_unit (grp (n - &1)) (&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (* (c): the base and the group, by the definition *)
  SUBGOAL_THEN
   `twisting_base (whitehead_twisting X grp m n c) = X /\
    twisting_group (whitehead_twisting X grp m n c) = grp (n - &1)`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[whitehead_twisting] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    REWRITE_TAC[twisting_base; twisting_group];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  (* Lemma "The tower" (a) *)
  MP_TAC(SPEC `m:int` CYCLIC_TOWER) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `grp (n - &1) = cyclic_tower m (n - &1)` SUBST1_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `GG = cyclic_tower m (n - &1)` THEN
  SUBGOAL_THEN
   `valid_simplicial_group GG /\
    reduced_simplicial_set (group_simplicial_set GG) /\
    group_simplicial_set (cyclic_tower m n) =
    classifying_simplicial_set GG`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "GG" THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `n - &1`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `n - &1`) THEN
    REWRITE_TAC[INT_ARITH `n - &1 + &1 = n`;
      valid_abelian_simplicial_group]
    THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN SIMP_TAC[] THEN
    DISCH_TAC THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `W = classifying_simplicial_set GG` THEN
  (* Theorem "The universal twisting" *)
  MP_TAC(SPEC `GG:simplicial_group` UNIVERSAL_TWISTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `U = universal_twisting GG W` THEN
  SUBGOAL_THEN `?f. U = Twist W GG f` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "U" THEN REWRITE_TAC[universal_twisting] THEN
     MESON_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  (* (a) and (b) *)
  MP_TAC(SPECL [`X:simplicial_set`; `grp:int->simplicial_group`;
    `m:int`; `n:int`; `c:simplex->int`] CHARACTERISTIC_MAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`X:simplicial_set`; `grp:int->simplicial_group`;
    `m:int`; `n:int`; `c:simplex->int`] WHITEHEAD_TWIST_UNIVERSAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `?tau. whitehead_twisting X grp m n c = Twist X GG tau`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[whitehead_twisting] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    SUBGOAL_THEN `(grp:int->simplicial_group) (n - &1) = GG` SUBST1_TAC
    THENL
     [EXPAND_TAC "GG" THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
       ASM_ARITH_TAC;
      MESON_TAC[]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> REWRITE_TAC[th] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
  ABBREV_TAC `Phi = characteristic_map X grp m n c` THEN
  (* the faces of x and their images *)
  SUBGOAL_THEN
   `!d x i. simplicial_member X d x /\ &2 <= d /\ &0 <= i /\ i <= d
            ==> twist (Twist X GG tau) (d - &1) (face X i d x) =
                twist (Twist W GG f) (d - &1)
                  (abstract_face W i d (Phi d (abstract_simplex x)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `face X i d x = abstract_face X i d
      (abstract_simplex x)`
    SUBST1_TAC THENL
     [REWRITE_TAC[abstract_simplex; ABSTRACT_FACE_NONDEGENERATE];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`X:simplicial_set`; `d:int`; `abstract_simplex x`;
      `i:int`] ABSTRACT_FACE_AS_ACTION) THEN
    ASM_REWRITE_TAC[ABSTRACT_SIMPLEX_MEMBER] THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
    FIRST_X_ASSUM(fun th ->
      W(MP_TAC o PART_MATCH (lhand o rand) th o lhand o snd)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
    CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[ABSTRACT_SIMPLEX_MEMBER] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[valid_twisting_operator] THEN
  SUBGOAL_THEN
   `!n x. (tau:int->simplex->abstract_simplex) n x =
          twist (Twist X GG tau) n (abstract_simplex x)`
  (fun th -> ONCE_REWRITE_TAC[th]) THENL
   [REWRITE_TAC[TWIST_ABSTRACT_SIMPLEX]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [valid_twisting_operator] o check (fun th ->
      try fst(dest_const(rator(concl th))) = "valid_twisting_operator"
      with Failure _ -> false)) THEN
  MP_TAC(SPEC `GG:simplicial_group` VALID_SIMPLICIAL_GROUP_LAWS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`d:int`; `x:simplex`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `abstract_member X d (abstract_simplex x)`
      ASSUME_TAC THENL
     [ASM_REWRITE_TAC[ABSTRACT_SIMPLEX_MEMBER]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC TWIST_MEMBER THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`d:int`; `x:simplex`; `i:int`] THEN
      STRIP_TAC THEN
    SUBGOAL_THEN `abstract_member X d (abstract_simplex x)`
      ASSUME_TAC THENL
     [ASM_REWRITE_TAC[ABSTRACT_SIMPLEX_MEMBER]; ALL_TAC] THEN
    SUBGOAL_THEN `&1 <= d /\ i <= d` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`W:simplicial_set`; `GG:simplicial_group`;
      `f:int->simplex->abstract_simplex`; `d:int`;
      `(Phi:int->abstract_simplex->abstract_simplex) d
         (abstract_simplex x)`] TWIST_FACES_DEGENERACIES) THEN
    ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`d:int`; `x:simplex`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `abstract_member X d (abstract_simplex x)`
      ASSUME_TAC THENL
     [ASM_REWRITE_TAC[ABSTRACT_SIMPLEX_MEMBER]; ALL_TAC] THEN
    SUBGOAL_THEN `&1 <= d /\ &0 <= d - &1 /\ d - &1 <= d /\ &0 <= d /\
                  d <= d`
    STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ABBREV_TAC `y = (Phi:int->abstract_simplex->abstract_simplex) d
                      (abstract_simplex x)` THEN
    SUBGOAL_THEN `abstract_member W d y` ASSUME_TAC THENL
     [EXPAND_TAC "y" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `twist (Twist X GG tau) d (abstract_simplex x) =
      twist (Twist W GG f) d y`
    SUBST1_TAC THENL
     [EXPAND_TAC "y" THEN FIRST_ASSUM MATCH_MP_TAC THEN
       ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!i. i = d \/ i = d - &1
          ==> twist (Twist X GG tau) (d - &1) (face X i d x) =
              twist (Twist W GG f) (d - &1) (abstract_face W i d y)`
    (fun th -> REWRITE_TAC[MATCH_MP th (DISJ1(REFL `d:int`)
      `d = d - &1`);
                           MATCH_MP th (DISJ2 `d - &1 = d`
                             (REFL `d - &1`))]) THENL
     [GEN_TAC THEN DISCH_TAC THEN EXPAND_TAC "y" THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM DISJ_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`W:simplicial_set`; `GG:simplicial_group`;
      `f:int->simplex->abstract_simplex`; `d:int`; `y:abstract_simplex`]
      TWIST_LAST_FACES) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`W:simplicial_set`; `d:int`; `y:abstract_simplex`;
      `d:int`] ABSTRACT_FACE_AS_ACTION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
    MP_TAC(ISPECL [`W:simplicial_set`; `GG:simplicial_group`;
      `f:int->simplex->abstract_simplex`; `d - &1`;
      `abstract_face W d d y`] TWIST_MEMBER) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN
      ASM_ARITH_TAC; DISCH_TAC] THEN
    MP_TAC(ISPECL [`W:simplicial_set`; `GG:simplicial_group`;
      `f:int->simplex->abstract_simplex`; `d:int`; `y:abstract_simplex`]
      TWIST_MEMBER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`group_simplicial_set GG`; `d - &1`;
      `twist (Twist W GG f) d y`;
        `d - &1`] ABSTRACT_FACE_AS_ACTION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
                    DISCH_THEN(ASSUME_TAC o CONJUNCT2)] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[INT_ARITH `d - &1 - &1 = d - &2`]) THEN
    REWRITE_TAC[INT_ARITH `d - &1 - &1 = d - &2`] THEN
    ABBREV_TAC `A = twist (Twist W GG f) (d - &1)
      (abstract_face W d d y)`
    THEN
    ABBREV_TAC `B = abstract_face (group_simplicial_set GG) (d - &1)
                      (d - &1) (twist (Twist W GG f) d y)` THEN
    MP_TAC(SPECL [`GG:simplicial_group`; `d - &2`; `A:abstract_simplex`]
      SIMPLICIAL_GROUP_UNIT_INVERSE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`GG:simplicial_group`; `d - &2`; `B:abstract_simplex`]
      SIMPLICIAL_GROUP_UNIT_INVERSE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`d - &2`; `simplicial_inverse GG (d - &2) A`;
      `A:abstract_simplex`; `B:abstract_simplex`] (ASSUME
      `!n a b c. abstract_member (group_simplicial_set GG) n a /\
                 abstract_member (group_simplicial_set GG) n b /\
                 abstract_member (group_simplicial_set GG) n c
                 ==> simplicial_product GG n
                       (simplicial_product GG n a b) c =
                     simplicial_product GG n a
                       (simplicial_product GG n b c)`)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `a:abstract_simplex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[INT_LE_REFL]]);;

(* ------------------------------------------------------------------------- *)
(* Lemma "Zero groups".                                                      *)
(* ------------------------------------------------------------------------- *)

(* is_zero_group of the Smith homology group says that H_n is trivial *)
let IS_ZERO_GROUP_TRIVIAL = prove
 (`!e n. valid_effective e
         ==> (is_zero_group (smith_homology_group e n) <=>
              trivial_group
                (complex_homology (complex_of
                  (effective_complex e)) n))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `n:int` o MATCH_MP
    TERZO_COMPLEX_HOMOLOGY) THEN
  SPEC_TAC(`smith_homology_group e n`,`a:abelian_group`) THEN
  MATCH_MP_TAC abelian_group_INDUCT THEN
  MAP_EVERY X_GEN_TAC [`r:int`; `ts:int list`] THEN
  REWRITE_TAC[normal_abelian_group; is_zero_group] THEN STRIP_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP
    ISOMORPHIC_GROUP_TRIVIALITY) THEN
  REWRITE_TAC[group_of; TRIVIAL_PRODUCT_GROUP; IN_ELIM_THM] THEN
  REWRITE_TAC[TRIVIAL_INTEGER_MOD_GROUP] THEN EQ_TAC THENL
   [STRIP_TAC THEN ASM_REWRITE_TAC[LENGTH; ADD_CLAUSES] THEN
    REWRITE_TAC[NUM_OF_INT_OF_NUM] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_EQ; NUM_OF_INT_OF_NUM; LT];
    DISCH_TAC THEN CONJ_TAC THENL
     [ASM_CASES_TAC `r = &0` THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN
      SUBGOAL_THEN `0 < num_of_int r` ASSUME_TAC THENL
       [REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN
        ASM_SIMP_TAC[INT_OF_NUM_OF_INT] THEN ASM_ARITH_TAC;
        ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC];
      ASM_CASES_TAC `ts:int list = []` THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(X_CHOOSE_THEN `h:int` (X_CHOOSE_THEN `t:int list`
        SUBST_ALL_TAC) o MATCH_MP (MESON[list_CASES]
        `~(l:int list = []) ==> ?h t. l = CONS h t`)) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `num_of_int r`) THEN
      FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [divisor_chain]) THEN
      REWRITE_TAC[ALL; LENGTH; LT_REFL; SUB_REFL; EL; HD;
        ARITH_RULE `x < x + SUC n`] THEN
      STRIP_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
      ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_ARITH `&1:int < h
        ==> &0 <= h`]
      THEN ASM_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Theorem WHITEHEAD_COCYCLE.                                                *)
(* ------------------------------------------------------------------------- *)

(* a cocycle modulo m vanishes modulo m on the boundaries of all chains
   of degree n + 1, not only on those of the generators *)
let COCYCLE_MODULO_CARRIER = prove
 (`!c m n v w.
     cocycle_modulo c m n v /\
     w IN group_carrier (FST (complex_of c) (n + &1))
     ==> (cochain_frag v (SND (complex_of c) (n + &1) w) ==
       &0) (mod m)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cocycle_modulo] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM; SND_COMPLEX_OF] THEN
  SPEC_TAC(`w:generator frag`,`w:generator frag`) THEN
  MATCH_MP_TAC FRAG_INDUCTION THEN
  REWRITE_TAC[FRAG_EXTEND_0; FRAG_EXTEND_OF; FRAG_EXTEND_SUB;
    COCHAIN_FRAG_CLAUSES; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [CONV_TAC INTEGER_RULE;
    CONV_TAC INTEGER_RULE]);;

(* (a) gamma_c is gamma_v after the maps L_n of g of l and R_n of f of r,
   on C_n(X) *)
let WHITEHEAD_COCYCLE_MAPS = prove
 (`!X l r b n E v c.
     is_space (Space X (Efhm (Hmeq l r) b)) /\
     E = effective_complex b /\
     c = (\y. evaluate_cochain (Coch E n v)
                (apply_map (reduction_f r)
                   (apply_map_generator (reduction_g l) n (Gmsm y))))
     ==> !x. x IN group_carrier (FST (complex_of (chains X)) n)
             ==> cochain_frag (gmsm_cochain c) x =
                 cochain_frag v
                   (map_frag (reduction_f r) n
                      (map_frag (reduction_g l) n x))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPEC `l:reduction` (cases "reduction")) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`T1:chain_complex`; `B1:chain_complex`;
    `f1:linear_map`; `g1:linear_map`; `h1:linear_map`] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPEC `r:reduction` (cases "reduction")) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`T2:chain_complex`; `B2:chain_complex`;
    `f2:linear_map`; `g2:linear_map`; `h2:linear_map`] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[is_space; valid_efhm; valid_equivalence; efhm_complex;
    equivalence_left; equivalence_right; reduction_bottom;
      reduction_top;
    reduction_f; reduction_g; efhm_effective] THEN
  STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM SUBST_ALL_TAC) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [valid_reduction] o check
    (fun th -> can (find_term ((=) `f2:linear_map`)) (concl th))) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [valid_reduction] o check
    (fun th -> can (find_term ((=) `g1:linear_map`)) (concl th))) THEN
  REWRITE_TAC[valid_chain_map] THEN
    REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM] THEN
  MATCH_MP_TAC FRAG_INDUCTION THEN
  REWRITE_TAC[COCHAIN_FRAG_CLAUSES; MAP_FRAG_LINEAR] THEN
  CONJ_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  X_GEN_TAC `g:generator` THEN
  REWRITE_TAC[IN_ELIM_THM; CHAINS_MEMBER] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:simplex` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[gmsm_cochain] THEN
  CONV_TAC(TOP_DEPTH_CONV CONSTRUCTOR_MATCH_CONV) THEN
  REWRITE_TAC[MAP_FRAG_GENERATOR] THEN
  MP_TAC(SPEC `g1:linear_map` VALID_MAP_ALT) THEN
  MP_TAC(SPEC `f2:linear_map` VALID_MAP_ALT) THEN
  ASM_REWRITE_TAC[INT_ADD_RID] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  DISCH_THEN(MP_TAC o SPECL [`n:int`; `Gmsm y`] o CONJUNCT1) THEN
  ASM_REWRITE_TAC[CHAINS_MEMBER] THEN
  ANTS_TAC THENL
   [EXISTS_TAC `y:simplex` THEN ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`n:int`;
    `apply_map_generator g1 n (Gmsm y)`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (SUBST1_TAC o SYM)) THEN
  SPEC_TAC(`apply_map f2 (apply_map_generator g1 n (Gmsm y))`,
    `w:combination`) THEN
  MATCH_MP_TAC combination_INDUCT THEN
  REWRITE_TAC[combination_in] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[EVALUATE_COCHAIN]);;

(* (b) and (c): the cocycle of the fibration is an n-cocycle of X modulo
   m that takes the value 1 on a cycle whose class has an order that
   divides m *)
let WHITEHEAD_COCYCLE = prove
 (`!X l r b n m v c.
     is_space (Space X (Efhm (Hmeq l r) b)) /\ &0 <= n /\
     ~trivial_group
        (complex_homology (complex_of (effective_complex b)) n) /\
     cohomology_class b n = m,Coch (effective_complex b) n v /\
     c = (\y. evaluate_cochain (Coch (effective_complex b) n v)
                (apply_map (reduction_f r)
                   (apply_map_generator (reduction_g l) n (Gmsm y))))
     ==> simplicial_cocycle X m n c /\
         unit_class (chains X) m n (gmsm_cochain c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (* (a) *)
  MP_TAC(SPECL [`X:simplicial_set`; `l:reduction`; `r:reduction`;
    `b:effective_chain_complex`; `n:int`; `effective_complex b`;
    `v:generator->int`; `c:simplex->int`] WHITEHEAD_COCYCLE_MAPS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    try fst(dest_var(lhs(concl th))) = "c" with Failure _ ->
      false)) THEN
  (* Theorem COHOMOLOGY_CLASS *)
  SUBGOAL_THEN `valid_simplicial_set X /\ valid_effective b`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `is_space (Space X (Efhm (Hmeq l r) b))` THEN
    SIMP_TAC[is_space; valid_efhm];
    ALL_TAC] THEN
  MP_TAC(SPECL [`b:effective_chain_complex`; `n:int`; `m:int`;
    `effective_complex b`; `n:int`; `v:generator->int`]
    COHOMOLOGY_CLASS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[]] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o MATCH_MP
    (INT_ARITH `m = &0 \/ &2 <= m ==> &0 <= m`)) STRIP_ASSUME_TAC) THEN
  (* Lemma "The induced cochain" (a) *)
  MP_TAC(SPECL [`X:simplicial_set`; `m:int`; `n:int`; `c:simplex->int`]
    INDUCED_COCHAIN_DIFFERENTIAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  (* the reductions *)
  UNDISCH_TAC `is_space (Space X (Efhm (Hmeq l r) b))` THEN
  MP_TAC(ISPEC `l:reduction` (cases "reduction")) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`T1:chain_complex`; `B1:chain_complex`;
    `f1:linear_map`; `g1:linear_map`; `h1:linear_map`] THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  MP_TAC(ISPEC `r:reduction` (cases "reduction")) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`T2:chain_complex`; `B2:chain_complex`;
    `f2:linear_map`; `g2:linear_map`; `h2:linear_map`] THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[reduction_f; reduction_g]) THEN
  REWRITE_TAC[is_space; valid_efhm; valid_equivalence; efhm_complex;
    equivalence_left; equivalence_right; reduction_bottom;
      reduction_top]
  THEN STRIP_TAC THEN
  MAP_EVERY (fun v -> FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      try fst(dest_var(lhs(concl th))) = v with Failure _ -> false)))
    ["B1"; "T1"; "B2"] THEN
  let lth = MATCH_MP REDUCTION_CARRIER_FACTS
    (ASSUME `valid_reduction (Rdct T2 (chains X) f1 g1 h1)`)
  and rth = MATCH_MP REDUCTION_CARRIER_FACTS
    (ASSUME `valid_reduction (Rdct T2 (effective_complex b) f2 g2 h2)`)
  and lid = GEN_REWRITE_RULE I [valid_reduction]
    (ASSUME `valid_reduction (Rdct T2 (chains X) f1 g1 h1)`)
  and rid = GEN_REWRITE_RULE I [valid_reduction]
    (ASSUME `valid_reduction (Rdct T2 (effective_complex b) f2 g2 h2)`)
  and n1 = INT_ARITH `(n + &1) - &1 = n` in
  let clause th k args = SPECL args (el k (CONJUNCTS th)) in
  let use_a t =
    FIRST_ASSUM(MP_TAC o SPEC t o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun u -> is_const u &&
                         fst(dest_const u) = "gmsm_cochain"))
                           (concl th)))
    THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] in
  CONJ_TAC THENL
   [(* (b): L and R commute with the differentials *)
    REWRITE_TAC[cocycle_modulo; CHAINS_MEMBER] THEN
    GEN_TAC THEN
      DISCH_THEN(X_CHOOSE_THEN `x:simplex` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `y:generator frag = frag_of (Gmsm x)` THEN
    SUBGOAL_THEN
     `y IN group_carrier (FST (complex_of (chains X)) (n + &1))`
    ASSUME_TAC THENL
     [EXPAND_TAC "y" THEN
      REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM; FRAG_SUPPORT_OF;
        SUBSET; IN_SING; CHAINS_MEMBER] THEN
      GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
        EXISTS_TAC `x:simplex` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `chain_of (differential (chains X) (n + &1) (Gmsm x)) =
      SND (complex_of (chains X)) (n + &1) y`
    SUBST1_TAC THENL
     [EXPAND_TAC "y" THEN REWRITE_TAC[SND_COMPLEX_OF; FRAG_EXTEND_OF];
      ALL_TAC] THEN
    MP_TAC(clause lth 4 [`n + &1`; `y:generator frag`]) THEN
    ASM_REWRITE_TAC[n1] THEN DISCH_TAC THEN
    use_a `SND (complex_of (chains X)) (n + &1) y` THEN
    MP_TAC(clause lth 6 [`n + &1`; `y:generator frag`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[n1]] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(clause lth 1 [`n + &1`; `y:generator frag`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(clause rth 5 [`n + &1`; `map_frag g1 (n + &1) y`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[n1]] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC COCYCLE_MODULO_CARRIER THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(clause rth 0 [`n + &1`; `map_frag g1 (n + &1) y`]) THEN
    ASM_REWRITE_TAC[];
    (* (c): z = F G' z_E *)
    UNDISCH_TAC `unit_class (effective_complex b) m n v` THEN
    REWRITE_TAC[unit_class; group_kernel; group_image; IN_ELIM_THM;
      IN_IMAGE; COMPLEX_OF_GROUP_OPS] THEN
    DISCH_THEN(X_CHOOSE_THEN `zE:generator frag` (CONJUNCTS_THEN2
      STRIP_ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `w:generator frag` STRIP_ASSUME_TAC)))) THEN
    EXISTS_TAC `map_frag f1 n (map_frag g2 n zE)` THEN
    ABBREV_TAC `x = map_frag g2 n zE` THEN
    SUBGOAL_THEN `x IN group_carrier (FST (complex_of T2) n)` ASSUME_TAC
    THENL
     [EXPAND_TAC "x" THEN MATCH_MP_TAC(clause rth 1 [`n:int`;
       `zE:generator frag`])
      THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `SND (complex_of T2) n x = frag_0` ASSUME_TAC THENL
     [EXPAND_TAC "x" THEN
      MP_TAC(clause rth 6 [`n:int`; `zE:generator frag`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      SUBST1_TAC(ASSUME `SND (complex_of (effective_complex b)) n zE =
                         frag_0`) THEN
      REWRITE_TAC[MAP_FRAG_LINEAR];
      ALL_TAC] THEN
    MP_TAC(clause lth 0 [`n:int`; `x:generator frag`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      MP_TAC(clause lth 5 [`n:int`; `x:generator frag`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      SUBST1_TAC(ASSUME `SND (complex_of T2) n x = frag_0`) THEN
      REWRITE_TAC[MAP_FRAG_LINEAR];
      (* gamma_c z = gamma_v (R L z), and L F = 1 - d H - H d on T *)
      use_a `map_frag f1 n x` THEN
      SUBGOAL_THEN
       `map_frag g1 n (map_frag f1 n x) =
        frag_sub x (SND (complex_of T2) (n + &1) (map_frag h1 n x))`
      SUBST1_TAC THENL
       [MP_TAC(SPECL [`n:int`; `x:generator frag`] (el 13
         (CONJUNCTS lid)))
        THEN ASM_REWRITE_TAC[MAP_FRAG_LINEAR] THEN CONV_TAC FRAG_MODULE;
        ALL_TAC] THEN
      REWRITE_TAC[MAP_FRAG_LINEAR] THEN
      SUBGOAL_THEN `map_frag f2 n x = zE` SUBST1_TAC THENL
       [EXPAND_TAC "x" THEN
        MATCH_MP_TAC(SPECL [`n:int`; `zE:generator frag`]
          (el 12 (CONJUNCTS rid))) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(clause lth 2 [`n:int`; `x:generator frag`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
      MP_TAC(clause rth 5 [`n + &1`; `map_frag h1 n x`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[n1]] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      MP_TAC(SPECL [`effective_complex b`; `m:int`; `n:int`;
        `v:generator->int`; `map_frag f2 (n + &1) (map_frag h1 n x)`]
        COCYCLE_MODULO_CARRIER) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC(clause rth 0 [`n + &1`; `map_frag h1 n x`]) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      UNDISCH_TAC `(cochain_frag (v:generator->int) zE == &1)
        (mod m)` THEN
      REWRITE_TAC[COCHAIN_FRAG_CLAUSES] THEN CONV_TAC INTEGER_RULE;
      (* m z = d (F G' w) *)
      EXISTS_TAC `map_frag f1 (n + &1) (map_frag g2 (n + &1) w)` THEN
      MP_TAC(clause rth 1 [`n + &1`; `w:generator frag`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
      CONJ_TAC THENL
       [EXPAND_TAC "x" THEN REWRITE_TAC[GSYM MAP_FRAG_CMUL] THEN
        SUBST1_TAC(ASSUME `frag_cmul m (zE:generator frag) =
          SND (complex_of (effective_complex b)) (n + &1) w`) THEN
        MP_TAC(clause rth 6 [`n + &1`; `w:generator frag`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[n1]] THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN
        MP_TAC(clause lth 5 [`n + &1`; `map_frag g2 (n + &1) w`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[n1]] THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC;
        MATCH_MP_TAC(clause lth 0 [`n + &1`; `map_frag g2 (n + &1) w`])
        THEN ASM_REWRITE_TAC[]]]]);;

(* ------------------------------------------------------------------------- *)
(* Theorem IS_SPACE_WHITEHEAD_STAGE.                                         *)
(* ------------------------------------------------------------------------- *)

(* the fibration of a space in a degree n >= 2 with H_n not zero is a
   valid twisting operator from X to Gamma_(n-1), trivial on 1-simplices,
   with a space of K^(n-1); and the stage is a space with the twisted
   product as its simplicial set *)
let IS_SPACE_WHITEHEAD_STAGE = prove
 (`!s n.
     is_space s /\ &2 <= n /\ ~is_zero_group (space_homology s n)
     ==> valid_twisting_operator (FST (whitehead_fibration s n)) /\
         twisting_base (FST (whitehead_fibration s n)) =
         space_simplicial_set s /\
         (?m. m = FST (cohomology_class
                         (efhm_effective (space_efhm s)) n) /\
              &0 <= m /\
              twisting_group (FST (whitehead_fibration s n)) =
              cyclic_tower m (n - &1) /\
              is_space (SND (whitehead_fibration s n)) /\
              space_simplicial_set (SND (whitehead_fibration s n)) =
              group_simplicial_set (cyclic_tower m (n - &1))) /\
         (!a. abstract_member (space_simplicial_set s) (&1) a
              ==> twist (FST (whitehead_fibration s n)) (&1) a =
                  simplicial_unit
                    (twisting_group (FST (whitehead_fibration s n)))
                    (&0)) /\
         is_space (whitehead_stage s n) /\
         space_simplicial_set (whitehead_stage s n) =
         twisted_product (FST (whitehead_fibration s n))`,
REPEAT GEN_TAC THEN
  MP_TAC(ISPEC `s:space` (cases "space")) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`X:simplicial_set`; `q:effective_homology`] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPEC `q:effective_homology` (cases "effective_homology")) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`e:equivalence`;
    `b:effective_chain_complex`] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPEC `e:equivalence` (cases "equivalence")) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`l:reduction`; `rr:reduction`] THEN
  DISCH_THEN SUBST1_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `valid_effective b` ASSUME_TAC THENL
   [ASM_MESON_TAC[is_space; valid_efhm]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~trivial_group
      (complex_homology (complex_of (effective_complex b)) n)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[IS_ZERO_GROUP_TRIVIAL; space_homology; efhm_homology];
    ALL_TAC] THEN
  SUBGOAL_THEN `?m c q v. cohomology_class b n = m,Coch c q v`
  STRIP_ASSUME_TAC THENL
   [MESON_TAC[PAIR; cases "cochain"]; ALL_TAC] THEN
  MP_TAC(SPECL [`b:effective_chain_complex`; `n:int`; `m:int`;
    `c:chain_complex`; `q:int`; `v:generator->int`]
      COHOMOLOGY_CLASS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC (CONJUNCTS_THEN2
    SUBST_ALL_TAC
    (CONJUNCTS_THEN2 (ASSUME_TAC o MATCH_MP
       (INT_ARITH `m = &0 \/ &2 <= m ==> &0 <= m`)) STRIP_ASSUME_TAC)))
  THEN
  ABBREV_TAC `tower = eilenberg_maclane_tower m (n - &1)` THEN
  SUBGOAL_THEN
   `!i. &1 <= i /\ i < n
        ==> list_nth tower (i - &1) =
            Sab (cyclic_tower m i),SND (list_nth tower (i - &1)) /\
            is_space (SND (list_nth tower (i - &1))) /\
            space_simplicial_set (SND (list_nth tower (i - &1))) =
            group_simplicial_set (cyclic_tower m i)`
  ASSUME_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN EXPAND_TAC "tower" THEN
    MP_TAC(SPECL [`m:int`; `n - &1`; `i:int`]
      EILENBERG_MACLANE_TOWER_CYCLIC) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    MESON_TAC[PAIR];
    ALL_TAC] THEN
  REWRITE_TAC[whitehead_stage; whitehead_fibration] THEN
  CONV_TAC(ONCE_DEPTH_CONV MATCH_CONV) THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  (fun (asl,w) ->
     let t = find_term (fun t ->
       try fst(dest_const(repeat rator t)) = "whitehead_twisting" &&
           length(snd(strip_comb t)) = 5
       with Failure _ -> false) w in
     let grp = rand(rator(rator(rator t))) in
     ABBREV_TAC (mk_eq(mk_var("grp",type_of grp),grp)) (asl,w)) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o SPEC `n - &1`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[INT_ARITH `(n - &1) - &1 = n - &2`] THEN
  ABBREV_TAC `ks = SND (list_nth
    (tower:(abelian_simplicial_group#space)list) (n - &2))` THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!i. &1 <= i /\ i < n ==> grp i = cyclic_tower m i`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN EXPAND_TAC "grp" THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:int`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    REWRITE_TAC[PAIR_EQ; injectivity "abelian_simplicial_group"] THEN
    REWRITE_TAC[UNWIND_THM1; EXISTS_UNIQUE_REFL; SELECT_REFL] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[] THEN
  (fun (asl,w) ->
     let t = find_term (fun t ->
       try fst(dest_const(repeat rator t)) = "whitehead_twisting" &&
           length(snd(strip_comb t)) = 5
       with Failure _ -> false) w in
     ABBREV_TAC (mk_eq(mk_var("cc",type_of(rand t)),
       rand t)) (asl,w)) THEN
  SUBGOAL_THEN `grp (n - &1) = cyclic_tower m (n - &1)` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `valid_simplicial_set X` ASSUME_TAC THENL
   [ASM_MESON_TAC[is_space]; ALL_TAC] THEN
  (* Theorem WHITEHEAD_COCYCLE: c is a cocycle *)
  MP_TAC(SPECL [`X:simplicial_set`; `l:reduction`; `rr:reduction`;
    `b:effective_chain_complex`; `n:int`; `m:int`; `v:generator->int`;
    `cc:simplex->int`] WHITEHEAD_COCYCLE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    TRY(CONJ_TAC THENL [ALL_TAC; EXPAND_TAC "cc" THEN REWRITE_TAC[]])
    THEN ASM_ARITH_TAC;
    STRIP_TAC] THEN
  (* Theorem VALID_WHITEHEAD_TWISTING *)
  MP_TAC(SPECL [`X:simplicial_set`; `grp:int->simplicial_group`;
    `m:int`; `n:int`; `cc:simplex->int`] VALID_WHITEHEAD_TWISTING) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `twisting_base (whitehead_twisting X grp m n cc) = X /\
    twisting_group (whitehead_twisting X grp m n cc) =
    cyclic_tower m (n - &1)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[whitehead_twisting] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    ASM_REWRITE_TAC[twisting_base; twisting_group];
    ALL_TAC] THEN
  (* Theorem IS_SPACE_FIBRATION_TOTAL_SPACE *)
  MP_TAC(ISPECL [`whitehead_twisting X grp m n cc`;
    `Space X (Efhm (Hmeq l rr) b)`; `ks:space`]
    IS_SPACE_FIBRATION_TOTAL_SPACE) THEN
  ASM_REWRITE_TAC[space_simplicial_set] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `m:int` THEN
  ASM_REWRITE_TAC[space_efhm; efhm_effective]);;

(* ------------------------------------------------------------------------- *)
(* Definition "The climb and the tower".                                     *)
(* ------------------------------------------------------------------------- *)

(* whitehead_climbs k s j r: the climb of whitehead_climb from the stage
   s in the degree j ends with the stage r (the graph of the
   recursion) *)
let whitehead_climbs_RULES,whitehead_climbs_INDUCT,
    whitehead_climbs_CASES = new_inductive_definition
  `(!k s j. k <= j ==> whitehead_climbs k s j s) /\
   (!k s j r. j < k /\ is_zero_group (space_homology s j) /\
              whitehead_climbs k s (j + &1) r
              ==> whitehead_climbs k s j r) /\
   (!k s j r. j < k /\ ~is_zero_group (space_homology s j) /\
              whitehead_climbs k (whitehead_stage s j) j r
              ==> whitehead_climbs k s j r)`;;

(* whitehead_tower s r: r is s or is made from it by stages in degrees
   at least 2 in which the homology is not zero *)
let whitehead_tower_RULES,whitehead_tower_INDUCT,
    whitehead_tower_CASES = new_inductive_definition
  `(!s. whitehead_tower s s) /\
   (!s q j. whitehead_tower s q /\ &2 <= j /\
            ~is_zero_group (space_homology q j)
            ==> whitehead_tower s (whitehead_stage q j))`;;

(* ------------------------------------------------------------------------- *)
(* Theorem TERZO_HOMOTOPY_GROUP.                                             *)
(* ------------------------------------------------------------------------- *)

(* (a) the predicate is the graph of whitehead_climb *)
let WHITEHEAD_CLIMBS_CLIMB = prove
 (`!k s j r. whitehead_climbs k s j r ==> whitehead_climb k s j = r`,
  MATCH_MP_TAC whitehead_climbs_INDUCT THEN REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[whitehead_climb] THEN
  ASM_REWRITE_TAC[INT_GE; GSYM INT_NOT_LT]);;

(* (b) the spaces of the tower of a space are spaces *)
let WHITEHEAD_TOWER_SPACE = prove
 (`!s r. is_space s /\ whitehead_tower s r ==> is_space r`,
  ONCE_REWRITE_TAC[TAUT `a /\ b ==> c <=> b ==> a ==> c`] THEN
  MATCH_MP_TAC whitehead_tower_INDUCT THEN
  MESON_TAC[IS_SPACE_WHITEHEAD_STAGE]);;

(* the tower is transitive *)
let WHITEHEAD_TOWER_TRANS = prove
 (`!s q r. whitehead_tower s q /\ whitehead_tower q r
           ==> whitehead_tower s r`,
  SUBGOAL_THEN
   `!q r. whitehead_tower q r
          ==> !s. whitehead_tower s q ==> whitehead_tower s r`
   (fun th -> MESON_TAC[th]) THEN
  MATCH_MP_TAC whitehead_tower_INDUCT THEN
  MESON_TAC[whitehead_tower_RULES]);;

(* (c) a climb from degree at least 2 stays in the tower *)
let WHITEHEAD_CLIMBS_TOWER = prove
 (`!k s j r. &2 <= j /\ whitehead_climbs k s j r
             ==> whitehead_tower s r`,
  ONCE_REWRITE_TAC[TAUT `a /\ b ==> c <=> b ==> a ==> c`] THEN
  MATCH_MP_TAC whitehead_climbs_INDUCT THEN
  REWRITE_TAC[whitehead_tower_RULES] THEN REPEAT STRIP_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    MATCH_MP_TAC WHITEHEAD_TOWER_TRANS THEN
    EXISTS_TAC `whitehead_stage s j` THEN ASM_SIMP_TAC[] THEN
    ASM_MESON_TAC[whitehead_tower_RULES]]);;

(* (d) for a connected space with H_1 = 0: if the climb from degree 2
   ends, homotopy_group is the homology of the stage reached, a space of
   the tower, and so the simplicial homology of its simplicial set *)
let TERZO_HOMOTOPY_GROUP = prove
 (`!s k r.
     is_space s /\ &2 <= k /\
     equal_abelian_group (space_homology s (&0)) (Ab (&1) []) /\
     is_zero_group (space_homology s (&1)) /\
     whitehead_climbs k s (&2) r
     ==> homotopy_group s k = space_homology r k /\
         is_space r /\ whitehead_tower s r /\
         group_of (homotopy_group s k) isomorphic_group
         simplicial_homology (space_simplicial_set r) k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `homotopy_group s k = space_homology r k`
    SUBST1_TAC THENL
   [ASM_SIMP_TAC[homotopy_group; INT_ARITH `&2 <= k ==> ~(k < &2)`] THEN
    ASM_MESON_TAC[WHITEHEAD_CLIMBS_CLIMB];
    ALL_TAC] THEN
  SUBGOAL_THEN `whitehead_tower s r` ASSUME_TAC THENL
   [MATCH_MP_TAC WHITEHEAD_CLIMBS_TOWER THEN
    MAP_EVERY EXISTS_TAC [`k:int`; `&2:int`] THEN
    ASM_REWRITE_TAC[INT_LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `is_space r` ASSUME_TAC THENL
   [ASM_MESON_TAC[WHITEHEAD_TOWER_SPACE]; ALL_TAC] THEN
  ASM_SIMP_TAC[TERZO_SPACE_HOMOLOGY]);;
