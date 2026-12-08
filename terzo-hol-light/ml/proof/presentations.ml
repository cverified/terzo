(* ========================================================================= *)
(* Simplicial sets presented by lists (blueprint, section "Classifying       *)
(* spaces and Eilenberg-MacLane spaces", subsection "Simplicial sets         *)
(* presented by lists"): the faces of a degeneracy, more simplicial          *)
(* identities, and the lemmas that a simplicial set or group that is         *)
(* presented by lists with the classical faces and degeneracies is valid.    *)
(* ========================================================================= *)

needs "port/eilenberg_maclane_spaces.ml";;
needs "proof/twisted_products.ml";;

(* the cosimplicial identities of sigma_j o delta_i: sigma^j_n o
   delta^i_(n+1) is delta^i_n o sigma^(j-1)_(n-1) for i < j, the identity
   for i = j and i = j + 1, and delta^(i-1)_n o sigma^j_(n-1) for
   i > j + 1 *)
let DEGENERACY_FACE_MONOTONE = prove
 (`(!n i j. &0 <= i /\ i < j /\ j <= n
            ==> compose_monotone (degeneracy_monotone n j)
                  (face_monotone (n + &1) i) =
                compose_monotone (face_monotone n i)
                  (degeneracy_monotone (n - &1) (j - &1))) /\
   (!n i j. &0 <= j /\ j <= n /\ (i = j \/ i = j + &1)
            ==> compose_monotone (degeneracy_monotone n j)
                  (face_monotone (n + &1) i) = identity_monotone n) /\
   (!n i j. &0 <= j /\ j + &1 < i /\ i <= n + &1
            ==> compose_monotone (degeneracy_monotone n j)
                  (face_monotone (n + &1) i) =
                compose_monotone (face_monotone n (i - &1))
                  (degeneracy_monotone (n - &1) j))`,
  REWRITE_TAC[face_monotone; degeneracy_monotone;
    identity_monotone] THEN
  REPEAT STRIP_TAC THEN
  W(fun (_,w) -> let l,r = dest_eq w in
    let tac t = if is_comb t &&
                   fst(strip_comb t) = `compose_monotone:int list->int
                     list->int list`
                then MP_TAC(PART_MATCH (lhand o rand)
                  COMPOSE_LIST_INIT t)
                else ALL_TAC in
    tac l THEN tac r) THEN
  REPEAT(ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN REPEAT STRIP_TAC THEN
    REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC;
    DISCH_THEN SUBST1_TAC]) THEN
  REWRITE_TAC[INT_ARITH `n - &1 + &2 = n + &1`] THEN
  MATCH_MP_TAC LIST_INIT_EQ THEN REPEAT STRIP_TAC THEN
  REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC);;

(* a face map after a surjection determines both: if delta^v o rho =
   delta^w o sigma for monotone surjections rho, sigma onto [m - 1],
   then v = w and rho = sigma *)
let FACE_COMPOSE_INJECTIVE = prove
 (`!m v w rho sigma.
     monotone_list (m - &1) rho /\ surjective_onto (m - &1) rho /\
     monotone_list (m - &1) sigma /\ surjective_onto (m - &1) sigma /\
     &0 <= v /\ v <= m /\ &0 <= w /\ w <= m /\
     compose_monotone (face_monotone m v) rho =
     compose_monotone (face_monotone m w) sigma
     ==> v = w /\ rho = sigma`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `v:int = w` SUBST_ALL_TAC THENL
   [MP_TAC(SPECL [`m:int`; `v:int`; `rho:int list`]
      FACE_COMPOSE_MISSES) THEN
    MP_TAC(SPECL [`m:int`; `w:int`; `sigma:int list`]
      FACE_COMPOSE_MISSES) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MP_TAC(CONJUNCT2 LOWER_FACE_MONOTONE) THEN
    DISCH_THEN(fun th ->
      MP_TAC(SPECL [`m:int`; `rho:int list`; `v:int`; `w:int`] th) THEN
      MP_TAC(SPECL [`m:int`; `sigma:int list`; `w:int`;
        `v:int`] th)) THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[th]) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
    ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[surjective_onto]) THEN
    REPEAT DISCH_TAC THEN
    ASM_CASES_TAC `v:int < w` THENL
     [SUBGOAL_THEN `&0 <= w - &1 /\ w - &1 <= m - &1` ASSUME_TAC THENL
       [ASM_ARITH_TAC; ASM_MESON_TAC[]];
      ASM_CASES_TAC `w:int < v` THENL
       [SUBGOAL_THEN `&0 <= v - &1 /\ v - &1 <= m - &1` ASSUME_TAC
        THENL [ASM_ARITH_TAC; ASM_MESON_TAC[]];
        ASM_ARITH_TAC]];
    ASM_MESON_TAC[LOWER_FACE_MONOTONE]]);;

(* the face d_i of Absm L y (Lemma "Monotone lists" (i), with (g)):
   when pi_L o delta^i is the surjection pi_M, the face is Absm M y *)
let ABSTRACT_FACE_SURJECTION = prove
 (`!X k L y i M.
     &1 <= k /\ &0 <= i /\ i <= k /\ degeneracy_valid k L /\
     degeneracy_valid (k - &1) M /\
     degeneracy_length M = degeneracy_length L - &1 /\
     compose_monotone (degeneracy_surjection k L) (face_monotone k i) =
     degeneracy_surjection (k - &1) M
     ==> abstract_face X i k (Absm L y) = Absm M y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `face_of_degeneracy i L` PAIR_SURJECTIVE) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`L':degeneracy`; `r:int option`] THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`k:int`; `L:degeneracy`; `i:int`; `L':degeneracy`;
    `r:int option`] DEGENERACY_SURJECTION_FACE) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `r:int option` (cases "option")) THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  REWRITE_TAC[option_DISTINCT; option_INJ] THENL
   [STRIP_TAC THEN
    SUBGOAL_THEN `L':degeneracy = M` SUBST_ALL_TAC THENL
     [MATCH_MP_TAC DEGENERACY_SURJECTION_INJECTIVE THEN
      EXISTS_TAC `k - &1` THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      ASM_MESON_TAC[ABSTRACT_FACE_ABSORBED]];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_UNWIND_THM1] THEN STRIP_TAC THEN
  MP_TAC(SPEC `M:degeneracy` DGOP_CASES) THEN
  MP_TAC(SPEC `L':degeneracy` DGOP_CASES) THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  MP_TAC(SPECL [`k - &1`; `l:int list`] DEGENERACY_SURJECTION) THEN
  MP_TAC(SPECL [`k - &1`; `l':int list`] DEGENERACY_SURJECTION) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[degeneracy_length]) THEN
  ASM_SIMP_TAC[INT_ARITH `&1 <= k ==> &0 <= k - &1`] THEN
  REWRITE_TAC[INT_ARITH `k - &1 - (d - &1) = k - d:int`;
    INT_ARITH `k - &1 - d = (k - d) - &1:int`] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k - degeneracy_length L`; `a:int`;
    `degeneracy_surjection (k - &1) (Dgop l)`] FACE_COMPOSE_MISSES) THEN
  ASM_SIMP_TAC[]);;

(* the face d_i of Absm L y (Lemma "Monotone lists" (i), with (g) and
   (f)): when pi_L o delta^i is delta^v o pi_M, the face is the
   degeneracy M of the face v of y *)
let ABSTRACT_FACE_MISSES = prove
 (`!X k L y i M v.
     &1 <= k /\ &0 <= i /\ i <= k /\ degeneracy_valid k L /\
     degeneracy_valid (k - &1) M /\
     degeneracy_length M = degeneracy_length L /\
     &0 <= v /\ v <= k - degeneracy_length L /\
     compose_monotone (degeneracy_surjection k L) (face_monotone k i) =
     compose_monotone (face_monotone (k - degeneracy_length L) v)
       (degeneracy_surjection (k - &1) M)
     ==> abstract_face X i k (Absm L y) =
         degenerate M (face X v (k - degeneracy_length L) y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `face_of_degeneracy i L` PAIR_SURJECTIVE) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`L':degeneracy`; `r:int option`] THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`k:int`; `L:degeneracy`; `i:int`; `L':degeneracy`;
    `r:int option`] DEGENERACY_SURJECTION_FACE) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `M:degeneracy` DGOP_CASES) THEN
  MP_TAC(SPEC `L':degeneracy` DGOP_CASES) THEN
  REPEAT STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_var(lhs(concl th)) && type_of(lhs(concl
      th)) = `:degeneracy`))) THEN
  MP_TAC(SPECL [`k - &1`; `l:int list`] DEGENERACY_SURJECTION) THEN
  MP_TAC(SPECL [`k - &1`; `l':int list`] DEGENERACY_SURJECTION) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[degeneracy_length]) THEN
  ASM_SIMP_TAC[INT_ARITH `&1 <= k ==> &0 <= k - &1`] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `r:int option` (cases "option")) THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[option_DISTINCT; option_INJ;
    FORALL_UNWIND_THM1]) THEN
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN STRIP_ASSUME_TAC o check
    (is_conj o concl))) THEN
  FIRST_ASSUM(fun th ->
    if try lhs(concl th) = `list_length (l:int list)`
       with Failure _ -> false
    then RULE_ASSUM_TAC(REWRITE_RULE[th]) else NO_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_ARITH `k - &1 - (d - &1) = k - d:int`;
    INT_ARITH `k - &1 - d = (k - d) - &1:int`]) THENL
   [MP_TAC(SPECL [`k - degeneracy_length L`; `v:int`;
      `degeneracy_surjection (k - &1) (Dgop l')`]
        FACE_COMPOSE_MISSES) THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`k - degeneracy_length L`; `v:int`; `a:int`;
    `degeneracy_surjection (k - &1) (Dgop l')`;
    `degeneracy_surjection (k - &1) (Dgop l)`]
      FACE_COMPOSE_INJECTIVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `l':int list = l` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (is_var o rhs o concl)) THEN
  MP_TAC(ISPEC `face X v (k - degeneracy_length L) y` ABSM_CASES) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[degenerate] THEN
  MATCH_MP_TAC ABSTRACT_FACE_FACE THEN EXISTS_TAC `v:int` THEN
  ASM_REWRITE_TAC[]);;

(* s_j after the degeneracy M of an abstract simplex with degeneracy e
   is the degeneracy s_j M of it: both are valid with the pi
   pi_e o pi_M o sigma^j (Lemma "Monotone lists" (h), (g)) *)
let INSERT_DEGENERACY_COMPOSE = prove
 (`!p j M e.
     &0 <= j /\ j <= p /\ degeneracy_valid p M /\
     degeneracy_valid (p - degeneracy_length M) e
     ==> insert_degeneracy j (compose_degeneracies M e) =
         compose_degeneracies (insert_degeneracy j M) e`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`p:int`; `M:degeneracy`; `e:degeneracy`]
    DEGENERACY_SURJECTION_COMPOSE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`p + &1`; `j:int`; `compose_degeneracies M e`]
    INSERT_DEGENERACY_SURJECTION) THEN
  MP_TAC(SPECL [`p + &1`; `j:int`; `M:degeneracy`]
    INSERT_DEGENERACY_SURJECTION) THEN
  ASM_REWRITE_TAC[INT_ARITH `(p + &1) - &1 = p`] THEN
  (ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC]) THEN
  (ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC]) THEN
  MP_TAC(SPECL [`p + &1`; `insert_degeneracy j M`; `e:degeneracy`]
    DEGENERACY_SURJECTION_COMPOSE) THEN
  ASM_REWRITE_TAC[INT_ARITH `(p + &1) - (d + &1) = p - d:int`] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  MATCH_MP_TAC DEGENERACY_SURJECTION_INJECTIVE THEN
  EXISTS_TAC `p + &1` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC COMPOSE_MONOTONE_ASSOC THEN
  MP_TAC(SPEC `M:degeneracy` DGOP_CASES) THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  SUBGOAL_THEN `&0 <= p` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`p:int`; `l:int list`] DEGENERACY_SURJECTION) THEN
  MP_TAC(SPECL [`p:int`; `j:int`] DEGENERACY_MONOTONE_LIST) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[monotone_list] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `ALL (\v. &0 <= v
    /\ v <= p) (degeneracy_monotone p j)` THEN
  MATCH_MP_TAC MONO_ALL THEN REWRITE_TAC[] THEN INT_ARITH_TAC);;

(* the step of the proof of Lemma "Faces of a degeneracy": when
   sigma^j_n o delta^i_(n+1) = delta^p_n o sigma^q_(n-1), then
   d_i s_j a = s_q d_p a *)
let FACE_OF_DEGENERATE_ONCE = prove
 (`!X n a i j p q.
     (!n x i. simplicial_member X n x /\ &1 <= n /\ &0 <= i /\ i <= n
              ==> abstract_member X (n - &1) (face X i n x)) /\
     abstract_member X n a /\ &0 <= j /\ j <= n /\
     &0 <= i /\ i <= n + &1 /\ &1 <= n /\ &0 <= p /\ p <= n /\
     &0 <= q /\ q < n /\
     compose_monotone (degeneracy_monotone n j)
       (face_monotone (n + &1) i) =
     compose_monotone (face_monotone n p)
       (degeneracy_monotone (n - &1) q)
     ==> abstract_face X i (n + &1) (degenerate_once j a) =
         degenerate_once q (abstract_face X p n a)`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPEC `a:abstract_simplex` ABSM_CASES) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`K:degeneracy`; `y:simplex`] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ABSTRACT_MEMBER_ABSM; degenerate_once] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`n + &1`; `j:int`; `K:degeneracy`]
    INSERT_DEGENERACY_SURJECTION) THEN
  ASM_REWRITE_TAC[INT_ARITH `(n + &1) - &1 = n`] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`n:int`; `p:int`] FACE_MONOTONE_FACTS) THEN
  MP_TAC(SPECL [`n + &1`; `i:int`] FACE_MONOTONE_FACTS) THEN
  MP_TAC(SPECL [`n:int`; `j:int`] DEGENERACY_MONOTONE_LIST) THEN
  MP_TAC(SPECL [`n - &1`; `q:int`] DEGENERACY_MONOTONE_LIST) THEN
  ASM_SIMP_TAC[INT_ARITH `&1 <= n ==> &1 <= n + &1`;
    INT_ARITH `q < n ==> q <= n - &1`] THEN
  REWRITE_TAC[monotone_list] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `compose_monotone (degeneracy_surjection (n + &1)
      (insert_degeneracy j K)) (face_monotone (n + &1) i) =
    compose_monotone (compose_monotone (degeneracy_surjection n K)
      (face_monotone n p)) (degeneracy_monotone (n - &1) q)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`degeneracy_surjection n K`;
      `degeneracy_monotone n j`; `face_monotone (n + &1) i`]
      COMPOSE_MONOTONE_ASSOC) THEN
    MP_TAC(ISPECL [`degeneracy_surjection n K`; `face_monotone n p`;
      `degeneracy_monotone (n - &1) q`] COMPOSE_MONOTONE_ASSOC) THEN
    ASM_REWRITE_TAC[] THEN
    REPEAT(ANTS_TAC THENL
     [FIRST_ASSUM(fun th -> MP_TAC th THEN MATCH_MP_TAC MONO_ALL THEN
        REWRITE_TAC[] THEN INT_ARITH_TAC);
      DISCH_THEN SUBST1_TAC]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `face_of_degeneracy p K` PAIR_SURJECTIVE) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`K':degeneracy`; `r:int option`] THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`n:int`; `K:degeneracy`; `p:int`; `K':degeneracy`;
    `r:int option`] DEGENERACY_SURJECTION_FACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`n:int`; `q:int`; `K':degeneracy`]
    INSERT_DEGENERACY_SURJECTION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `r:int option` (cases "option")) THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[option_DISTINCT; option_INJ;
    FORALL_UNWIND_THM1]) THEN
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN STRIP_ASSUME_TAC o check
    (is_conj o concl))) THENL
   [MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `Absm (insert_degeneracy q K') y` THEN CONJ_TAC THENL
     [MATCH_MP_TAC ABSTRACT_FACE_SURJECTION THEN
      ASM_REWRITE_TAC[INT_ARITH `(n + &1) - &1 = n`] THEN
      ASM_ARITH_TAC;
      ASM_MESON_TAC[ABSTRACT_FACE_ABSORBED; degenerate_once]];
    ALL_TAC] THEN
  MP_TAC(ISPEC `face X a (n - degeneracy_length K) y` ABSM_CASES) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`e:degeneracy`; `z:simplex`] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`X:simplicial_set`; `p:int`; `n:int`; `K:degeneracy`;
    `y:simplex`; `K':degeneracy`; `a:int`; `e:degeneracy`; `z:simplex`]
    ABSTRACT_FACE_FACE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n + &1`; `insert_degeneracy j K`;
    `y:simplex`; `i:int`; `insert_degeneracy q K'`; `a:int`]
    ABSTRACT_FACE_MISSES) THEN
  ASM_REWRITE_TAC[INT_ARITH `(n + &1) - &1 = n`;
    INT_ARITH `(n + &1) - (d + &1) = n - d:int`] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC COMPOSE_MONOTONE_ASSOC THEN
    MP_TAC(SPEC `K':degeneracy` DGOP_CASES) THEN STRIP_TAC THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MP_TAC(SPECL [`n - &1`; `l:int list`] DEGENERACY_SURJECTION) THEN
    ASM_SIMP_TAC[INT_ARITH `&1 <= n ==> &0 <= n - &1`] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `ALL (\v. &0 <= v /\ v <= n - &1) (degeneracy_monotone (n - &1) q)`
    THEN MATCH_MP_TAC MONO_ALL THEN REWRITE_TAC[] THEN INT_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[degenerate; degenerate_once;
    injectivity "simplex"] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC INSERT_DEGENERACY_COMPOSE THEN
  EXISTS_TAC `n - &1` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`n - degeneracy_length K`; `y:simplex`;
    `a:int`]) THEN
  ASM_REWRITE_TAC[ABSTRACT_MEMBER_ABSM] THEN
  SIMP_TAC[INT_ARITH `n - &1 - d = (n - d) - &1:int`]);;

(* ------------------------------------------------------------------------- *)
(* Lemma "Faces of a degeneracy".                                            *)
(* ------------------------------------------------------------------------- *)

(* in a simplicial set in which every face of a member is an abstract
   member, d_i s_j a is s_(j-1) d_i a for i < j, a for i = j and
   i = j + 1, and s_j d_(i-1) a for i > j + 1 *)
let FACES_OF_DEGENERACY = prove
 (`!X n a i j.
     (!n x i. simplicial_member X n x /\ &1 <= n /\ &0 <= i /\ i <= n
              ==> abstract_member X (n - &1) (face X i n x)) /\
     abstract_member X n a /\ &0 <= j /\ j <= n /\
     &0 <= i /\ i <= n + &1
     ==> abstract_face X i (n + &1) (degenerate_once j a) =
         (if i < j then degenerate_once (j - &1) (abstract_face X i n a)
          else if i = j \/ i = j + &1 then a
          else degenerate_once j (abstract_face X (i - &1) n a))`,
  REPEAT STRIP_TAC THEN COND_CASES_TAC THENL
   [MATCH_MP_TAC FACE_OF_DEGENERATE_ONCE THEN
    ASM_SIMP_TAC[DEGENERACY_FACE_MONOTONE] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  COND_CASES_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC FACE_OF_DEGENERATE_ONCE THEN
    ASM_SIMP_TAC[DEGENERACY_FACE_MONOTONE; INT_ARITH
      `~(i < j) /\ ~(i = j \/ i = j + &1) ==> j + &1 < i`] THEN
    ASM_ARITH_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_disj o concl)) THEN
  MP_TAC(SPEC `a:abstract_simplex` ABSM_CASES) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`K:degeneracy`; `y:simplex`] THEN
  DISCH_THEN SUBST_ALL_TAC THEN DISCH_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ABSTRACT_MEMBER_ABSM]) THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC o check
    (is_conj o concl)) THEN
  REWRITE_TAC[degenerate_once] THEN
  MP_TAC(SPECL [`n + &1`; `j:int`; `K:degeneracy`]
    INSERT_DEGENERACY_SURJECTION) THEN
  ASM_REWRITE_TAC[INT_ARITH `(n + &1) - &1 = n`] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  MATCH_MP_TAC ABSTRACT_FACE_SURJECTION THEN
  ASM_REWRITE_TAC[INT_ARITH `(n + &1) - &1 = n`] THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `K:degeneracy` DGOP_CASES) THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  SUBGOAL_THEN `&0 <= n` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= n + &1` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`n:int`; `l:int list`] DEGENERACY_SURJECTION) THEN
  MP_TAC(SPECL [`n + &1`; `i:int`] FACE_MONOTONE_FACTS) THEN
  MP_TAC(SPECL [`n:int`; `j:int`] DEGENERACY_MONOTONE_LIST) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[monotone_list] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`degeneracy_surjection n (Dgop l)`;
    `degeneracy_monotone n j`; `face_monotone (n + &1) i`]
    COMPOSE_MONOTONE_ASSOC) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC
     `ALL (\v. &0 <= v /\ v <= n + &1) (face_monotone (n + &1) i)` THEN
    MATCH_MP_TAC MONO_ALL THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[DEGENERACY_FACE_MONOTONE] THEN
  MP_TAC(SPECL [`n - list_length (l:int list)`;
    `degeneracy_surjection n (Dgop l)`] COMPOSE_MONOTONE_IDENTITY) THEN
  ASM_REWRITE_TAC[monotone_list; INT_ARITH `(n + &1) - &1 = n`] THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Lemma "More simplicial identities".                                       *)
(* ------------------------------------------------------------------------- *)

(* the cosimplicial identity sigma^j_n o sigma^i_(n+1) =
   sigma^i_n o sigma^(j+1)_(n+1) for 0 <= i <= j <= n *)
let DEGENERACY_DEGENERACY_MONOTONE = prove
 (`!n i j. &0 <= i /\ i <= j /\ j <= n
           ==> compose_monotone (degeneracy_monotone n j)
                 (degeneracy_monotone (n + &1) i) =
               compose_monotone (degeneracy_monotone n i)
                 (degeneracy_monotone (n + &1) (j + &1))`,
  REWRITE_TAC[degeneracy_monotone] THEN REPEAT STRIP_TAC THEN
  W(fun (_,w) -> let l,r = dest_eq w in
    MP_TAC(PART_MATCH (lhand o rand) COMPOSE_LIST_INIT l) THEN
    MP_TAC(PART_MATCH (lhand o rand) COMPOSE_LIST_INIT r)) THEN
  REPEAT(ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN REPEAT STRIP_TAC THEN
    REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC;
    DISCH_THEN SUBST1_TAC]) THEN
  MATCH_MP_TAC LIST_INIT_EQ THEN REPEAT STRIP_TAC THEN
  REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC);;

(* s_j a is the action of sigma^j on a (Lemma "The action" (c)), and an
   abstract member of dimension n + 1 (Lemma "The action" (a)) *)
let DEGENERATE_ONCE_AS_ACTION = prove
 (`!X n a j.
     valid_simplicial_set X /\ abstract_member X n a /\
     &0 <= j /\ j <= n
     ==> degenerate_once j a =
         abstract_action X n a (degeneracy_monotone n j) /\
         abstract_member X (n + &1) (degenerate_once j a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `a:abstract_simplex`]
    ACTION_ELEMENTARY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j:int` o check (fun th ->
    try fst(dest_var(fst(dest_forall(concl th)))) = "j"
    with Failure _ -> false)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `a:abstract_simplex`;
    `degeneracy_monotone n j`] ACTION_MEMBER) THEN
  ASM_SIMP_TAC[DEGENERACY_MONOTONE_LIST] THEN
  REWRITE_TAC[INT_ARITH `(n + &2) - &1 = n + &1`]);;

(* ------------------------------------------------------------------------- *)
(* Lemma "More simplicial identities".                                       *)
(* ------------------------------------------------------------------------- *)

(* (a) s_i s_j a = s_(j+1) s_i a for 0 <= i <= j <= n *)
let DEGENERACIES_COMMUTE = prove
 (`!X n a i j.
     valid_simplicial_set X /\ abstract_member X n a /\
     &0 <= i /\ i <= j /\ j <= n
     ==> degenerate_once i (degenerate_once j a) =
         degenerate_once (j + &1) (degenerate_once i a)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `a:abstract_simplex`;
    `j:int`] DEGENERATE_ONCE_AS_ACTION) THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `a:abstract_simplex`;
    `i:int`] DEGENERATE_ONCE_AS_ACTION) THEN
  ASM_REWRITE_TAC[] THEN
  (ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC]) THEN
  (ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC]) THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n + &1`; `degenerate_once j a`;
    `i:int`] DEGENERATE_ONCE_AS_ACTION) THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n + &1`; `degenerate_once i a`;
    `j + &1`] DEGENERATE_ONCE_AS_ACTION) THEN
  ASM_REWRITE_TAC[] THEN
  (ANTS_TAC THENL
    [ASM_ARITH_TAC; DISCH_THEN(SUBST1_TAC o CONJUNCT1)]) THEN
  (ANTS_TAC THENL
    [ASM_ARITH_TAC; DISCH_THEN(SUBST1_TAC o CONJUNCT1)]) THEN
  SUBGOAL_THEN `&0 <= n` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`n:int`; `j:int`] DEGENERACY_MONOTONE_LIST) THEN
  MP_TAC(SPECL [`n:int`; `i:int`] DEGENERACY_MONOTONE_LIST) THEN
  MP_TAC(SPECL [`n + &1`; `j + &1`] DEGENERACY_MONOTONE_LIST) THEN
  MP_TAC(SPECL [`n + &1`; `i:int`] DEGENERACY_MONOTONE_LIST) THEN
  (ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC]) THEN
  (ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC]) THEN
  (ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC]) THEN
  (ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC]) THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `a:abstract_simplex`;
    `degeneracy_monotone n j`; `degeneracy_monotone (n + &1) i`]
    ACTION_COMPOSE) THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `a:abstract_simplex`;
    `degeneracy_monotone n i`; `degeneracy_monotone (n + &1) (j + &1)`]
    ACTION_COMPOSE) THEN
  ASM_REWRITE_TAC[INT_ARITH `(n + &2) - &1 = n + &1`] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  ASM_SIMP_TAC[DEGENERACY_DEGENERACY_MONOTONE]);;

(* for an index j of K, pi_K o delta^j o sigma^j = pi_K: delta^j o
   sigma^j is the identity except that it sends j to j + 1, and pi_K
   repeats at j *)
let DEGENERACY_SURJECTION_REPEAT = prove
 (`!n k j.
     degeneracy_valid n (Dgop k) /\ MEM j k
     ==> compose_monotone (degeneracy_surjection n (Dgop k))
           (compose_monotone (face_monotone n j)
              (degeneracy_monotone (n - &1) j)) =
         degeneracy_surjection n (Dgop k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= j /\ j < n` STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[DEGENERACY_VALID_PAIRWISE;
      GSYM ALL_MEM]) THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= n /\ &0 <= n + &1` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`n:int`; `k:int list`] DEGENERACY_SURJECTION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`n:int`; `j:int`] FACE_MONOTONE_FACTS) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  REWRITE_TAC[LIST_EQ_INT] THEN
  REWRITE_TAC[COMPOSE_MONOTONE_INT] THEN
  REWRITE_TAC[degeneracy_monotone] THEN
  REWRITE_TAC[INT_ARITH `n - &1 + &2 = n + &1`] THEN
  ASM_SIMP_TAC[LIST_INIT_PROPERTIES] THEN
  X_GEN_TAC `t:int` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[COMPOSE_MONOTONE_INT; LIST_INIT_PROPERTIES] THEN
  ASM_CASES_TAC `t:int = j` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    ASM_SIMP_TAC[INT_LE_REFL; INT_LT_REFL] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `num_of_int j`) THEN
    ASM_SIMP_TAC[INT_OF_NUM_OF_INT; REPEATS_AT_INT];
    ALL_TAC] THEN
  COND_CASES_TAC THEN
  (W(MP_TAC o PART_MATCH (lhand o rand)
     (ASSUME `!k. &0 <= k /\ k < n
                  ==> list_nth (face_monotone n j) k =
                      (if k < j then k else k + &1)`) o
     rand o lhand o snd) THEN
   ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC]) THEN
  AP_TERM_TAC THEN ASM_ARITH_TAC);;

(* (b) if j is an index of the degeneracy of a, then a = s_j d_j a, and
   d_j a is a without the index j *)
let FACE_OF_DEGENERACY_INDEX = prove
 (`!X n a j.
     valid_simplicial_set X /\ abstract_member X n a /\
     MEM j (degeneracy_indices (absm_degeneracy a))
     ==> a = degenerate_once j (abstract_face X j n a) /\
         abstract_face X j n a = remove_degeneracy_index j a`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPEC `a:abstract_simplex` ABSM_CASES) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`d:degeneracy`; `y:simplex`] THEN
  MP_TAC(SPEC `d:degeneracy` DGOP_CASES) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN X_GEN_TAC `k:int list` THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[absm_degeneracy; degeneracy_indices] THEN STRIP_TAC THEN
  SUBGOAL_THEN `abstract_face X j n (Absm (Dgop k) y) =
                remove_degeneracy_index j (Absm (Dgop k) y)`
  ASSUME_TAC THENL
   [REWRITE_TAC[remove_degeneracy_index] THEN
    CONV_TAC(ONCE_DEPTH_CONV MATCH_CONV) THEN
    MATCH_MP_TAC ABSTRACT_FACE_ABSORBED THEN
    ASM_REWRITE_TAC[FACE_OF_DEGENERACY_ALT];
    ASM_REWRITE_TAC[]] THEN
  POP_ASSUM(SUBST1_TAC o SYM) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ABSTRACT_MEMBER_ABSM]) THEN
  FIRST_ASSUM(MP_TAC o check (is_conj o concl)) THEN
  REWRITE_TAC[DEGENERACY_VALID_PAIRWISE; GSYM ALL_MEM] THEN
  DISCH_THEN(MP_TAC o SPEC `j:int` o CONJUNCT2 o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `Absm (Dgop k) y`;
    `j:int`] ABSTRACT_FACE_AS_ACTION) THEN
  ASM_REWRITE_TAC[ABSTRACT_MEMBER_ABSM] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n - &1`;
    `abstract_face X j n (Absm (Dgop k) y)`; `j:int`]
    DEGENERATE_ONCE_AS_ACTION) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
    [ASM_ARITH_TAC; DISCH_THEN(SUBST1_TAC o CONJUNCT1)] THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    try fst(strip_comb(lhs(concl th))) = `abstract_face`
    with Failure _ -> false)) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  MP_TAC(SPECL [`n:int`; `j:int`] FACE_MONOTONE_FACTS) THEN
  MP_TAC(SPECL [`n - &1`; `j:int`] DEGENERACY_MONOTONE_LIST) THEN
  (ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC]) THEN
  (ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC]) THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `Absm (Dgop k) y`;
    `face_monotone n j`; `degeneracy_monotone (n - &1) j`]
    ACTION_COMPOSE) THEN
  ASM_REWRITE_TAC[ABSTRACT_MEMBER_ABSM] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[ABSTRACT_ACTION_ABSM; DEGENERACY_SURJECTION_REPEAT] THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `Absm (Dgop k) y`]
    ACTION_ELEMENTARY) THEN
  ASM_REWRITE_TAC[ABSTRACT_MEMBER_ABSM] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC LAND_CONV
    [GSYM(CONJUNCT1 th)]) THEN
  REWRITE_TAC[ABSTRACT_ACTION_ABSM] THEN AP_TERM_TAC THEN
  MP_TAC(SPECL [`n:int`; `k:int list`] DEGENERACY_SURJECTION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`n - list_length (k:int list)`;
    `degeneracy_surjection n (Dgop k)`] COMPOSE_MONOTONE_IDENTITY) THEN
  ASM_REWRITE_TAC[INT_ARITH `(n + &1) - &1 = n`] THEN SIMP_TAC[]);;

(* (c) s_j is injective on the abstract members of dimension n *)
let DEGENERATE_ONCE_INJECTIVE = prove
 (`!X n a b j.
     valid_simplicial_set X /\ abstract_member X n a /\
     abstract_member X n b /\ &0 <= j /\ j <= n /\
     degenerate_once j a = degenerate_once j b
     ==> a = b`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `b:abstract_simplex`;
    `j:int`; `j:int`] FACES_OF_DEGENERACY) THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `a:abstract_simplex`;
    `j:int`; `j:int`] FACES_OF_DEGENERACY) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[VALID_SIMPLICIAL_SET_ALT]) THEN
  ASM_REWRITE_TAC[INT_LT_REFL] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Lemma "Presentations".                                                    *)
(* ------------------------------------------------------------------------- *)

(* a simplicial set Smst mem base fc whose members have dimension at
   least 0 and whose base point is a vertex, presented by sets L n of
   lists with faces D i n, degeneracies S j n and the abstract simplex
   N l of a list, with the conditions (1) to (8) of the blueprint, is
   valid, and its abstract faces are those of the lists *)
let PRESENTATION = prove
 (`!mem base fc (L:int->A->bool) D S N.
     (!n x. mem n x ==> &0 <= n) /\ mem (&0) base /\
     (!n l. L n l ==> abstract_member (Smst mem base fc) n (N l)) /\
     (!n l i. L n l /\ &1 <= n /\ &0 <= i /\ i <= n
              ==> L (n - &1) (D i n l)) /\
     (!n x. mem n x ==> ?l. L n l /\ N l = Absm (Dgop []) x) /\
     (!n l x i. L n l /\ N l = Absm (Dgop []) x /\
                &1 <= n /\ &0 <= i /\ i <= n
                ==> fc i n x = N (D i n l)) /\
     (!n l k. L n l
       /\ MEM k (degeneracy_indices (absm_degeneracy (N l)))
              ==> l = S k (n - &1) (D k n l)) /\
     (!n l j. L n l /\ &0 <= j /\ j <= n
              ==> N (S j n l) = degenerate_once j (N l)) /\
     (!n l i j. L n l /\ &2 <= n /\ &0 <= i /\ i < j /\ j <= n
                ==> D i (n - &1) (D j n l) =
                    D (j - &1) (n - &1) (D i n l)) /\
     (!n l i j. L n l /\ &0 <= j /\ j <= n /\ &0 <= i /\ i <= n + &1
                ==> D i (n + &1) (S j n l) =
                    (if i < j then S (j - &1) (n - &1) (D i n l)
                     else if i = j \/ i = j + &1 then l
                     else S j (n - &1) (D (i - &1) n l)))
     ==> valid_simplicial_set (Smst mem base fc) /\
         (!n l i. L n l /\ &1 <= n /\ &0 <= i /\ i <= n
                  ==> abstract_face (Smst mem base fc) i n (N l) =
                      N (D i n l))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    match CONJUNCTS th with
      [pos;base;n1;d2;m3;f4;s5;n6;dd7;ds8] ->
  (* a face of a member is an abstract member, by (3), (4), (2), (1) *)
  SUBGOAL_THEN
   `!n x i. mem n x /\ &1 <= n /\ &0 <= i /\ i <= n
            ==> abstract_member (Smst mem base fc) (n - &1)
                  ((fc:int->int->simplex->abstract_simplex) i n x)`
  (fun faces ->
  (* the displayed equation, by induction on the number of indices of
     the degeneracy of N l *)
  SUBGOAL_THEN
   `!r n (l:A). (L:int->A->bool) n l /\
            LENGTH (degeneracy_indices
              (absm_degeneracy ((N:A->abstract_simplex) l))) = r
            ==> !i. &1 <= n /\ &0 <= i /\ i <= n
                    ==> abstract_face (Smst mem base fc) i n (N l) =
                        N ((D:int->int->A->A) i n l)`
  (fun eq ->
    SUBGOAL_THEN
     `!n (l:A) i. L n l /\ &1 <= n /\ &0 <= i /\ i <= n
                  ==> abstract_face (Smst mem base fc) i n (N l) =
                      N ((D:int->int->A->A) i n l)`
    (fun eq' ->
    CONJ_TAC THENL [ALL_TAC; ACCEPT_TAC eq'] THEN
    REWRITE_TAC[valid_simplicial_set; pos; base; faces] THEN
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`n:int`; `x:simplex`] m3) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `l:A` STRIP_ASSUME_TAC) THEN
    MP_TAC(SPECL [`n:int`; `l:A`; `x:simplex`; `i:int`] f4) THEN
    MP_TAC(SPECL [`n:int`; `l:A`; `x:simplex`; `j:int`] f4) THEN
    ASM_REWRITE_TAC[] THEN
    (ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC]) THEN
    (ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC]) THEN
    MP_TAC(SPECL [`n - &1`; `(D:int->int->A->A) j n l`;
      `i:int`] eq') THEN
    MP_TAC(SPECL [`n - &1`; `(D:int->int->A->A) i n l`; `j - &1`] eq')
    THEN
    MP_TAC(SPECL [`n:int`; `l:A`; `i:int`] d2) THEN
    MP_TAC(SPECL [`n:int`; `l:A`; `j:int`] d2) THEN
    ASM_REWRITE_TAC[] THEN
    (ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC]) THEN
    (ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC]) THEN
    ASM_REWRITE_TAC[] THEN
    (ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC]) THEN
    (ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC]) THEN
    AP_TERM_TAC THEN MATCH_MP_TAC dd7 THEN ASM_REWRITE_TAC[]) THEN
    MESON_TAC[eq]) THEN
  INDUCT_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `i:int` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`n:int`; `l:A`] n1) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `(N:A->abstract_simplex) l` ABSM_CASES) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`d:degeneracy`; `x:simplex`] THEN
  MP_TAC(SPEC `d:degeneracy` DGOP_CASES) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN X_GEN_TAC `ks:int list` THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN
    ASSUME_TAC th THEN REWRITE_TAC[th]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[absm_degeneracy; degeneracy_indices;
    LENGTH_EQ_NIL]) THEN
  REWRITE_TAC[ABSTRACT_MEMBER_ABSM; simplicial_member] THENL
   [ASM_REWRITE_TAC[degeneracy_length; list_length; LENGTH;
      INT_SUB_RZERO] THEN
    STRIP_TAC THEN REWRITE_TAC[ABSTRACT_FACE_NONDEGENERATE; face] THEN
    MATCH_MP_TAC f4 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    try is_comb(lhs(concl th)) && rator(lhs(concl th)) =
      `N:A->abstract_simplex` with Failure _ -> false)) THEN
  ABBREV_TAC `k = HD (ks:int list)` THEN
  SUBGOAL_THEN `MEM (k:int) ks` ASSUME_TAC THENL
   [EXPAND_TAC "k" THEN
    UNDISCH_TAC `LENGTH (ks:int list) = SUC r` THEN
    SPEC_TAC(`ks:int list`,`ks:int list`) THEN
    LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; NOT_SUC; MEM; HD];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= k /\ k < n` STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[DEGENERACY_VALID_PAIRWISE;
      GSYM ALL_MEM]) THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `l0 = (D:int->int->A->A) k n l` THEN
  SUBGOAL_THEN `(L:int->A->bool) (n - &1) l0` ASSUME_TAC THENL
   [EXPAND_TAC "l0" THEN MATCH_MP_TAC d2 THEN ASM_REWRITE_TAC[] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `l = (S:int->int->A->A) k (n - &1) l0` ASSUME_TAC THENL
   [EXPAND_TAC "l0" THEN MATCH_MP_TAC s5 THEN
    ASM_REWRITE_TAC[absm_degeneracy; degeneracy_indices];
    ALL_TAC] THEN
  SUBGOAL_THEN `(N:A->abstract_simplex) l = degenerate_once k (N l0)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th])
    THEN MATCH_MP_TAC n6 THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`n - &1`; `l0:A`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `(N:A->abstract_simplex) l0` ABSM_CASES) THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`d:degeneracy`; `y:simplex`] THEN
    MP_TAC(SPEC `d:degeneracy` DGOP_CASES) THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN X_GEN_TAC `k0:int list` THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
    UNDISCH_TAC `LENGTH (ks:int list) = SUC r` THEN
    UNDISCH_TAC `(N:A->abstract_simplex) l = Absm (Dgop ks) x` THEN
    ASM_REWRITE_TAC[degenerate_once; insert_degeneracy;
      injectivity "simplex"; injectivity "degeneracy";
      absm_degeneracy; degeneracy_indices] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
    REWRITE_TAC[LENGTH_INSERT_INDEX; SUC_INJ];
    DISCH_TAC] THEN
  MP_TAC(SPECL [`Smst mem base fc`; `n - &1`;
    `(N:A->abstract_simplex) l0`; `i:int`; `k:int`]
    FACES_OF_DEGENERACY) THEN
  REWRITE_TAC[simplicial_member; face] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[faces] THEN CONJ_TAC THENL
     [MATCH_MP_TAC n1 THEN ASM_REWRITE_TAC[]; ASM_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[INT_SUB_ADD] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[SYM th]) THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBST1_TAC(ASSUME `l = (S:int->int->A->A) k (n - &1) l0`) THEN
  MP_TAC(SPECL [`n - &1`; `l0:A`; `i:int`; `k:int`] ds8) THEN
  REWRITE_TAC[INT_SUB_ADD] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  ASM_CASES_TAC `i:int < k` THEN ASM_REWRITE_TAC[] THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `i:int`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC n6 THEN
    CONJ_TAC THENL [MATCH_MP_TAC d2 THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `i:int = k \/ i = k + &1` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i - &1`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC n6 THEN
    CONJ_TAC THENL [MATCH_MP_TAC d2 THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_ARITH_TAC) THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:int`; `x:simplex`] m3) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`n:int`; `l:A`; `x:simplex`; `i:int`] f4) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC n1 THEN MATCH_MP_TAC d2 THEN ASM_REWRITE_TAC[]
    | _ -> failwith "PRESENTATION"));;

(* ------------------------------------------------------------------------- *)
(* Lemma "Groups presented by lists".                                        *)
(* ------------------------------------------------------------------------- *)

(* in the situation of PRESENTATION, with S j n l in L (n + 1), a map U
   n inverse to N, and groups L n (product prod n, inverse inv n, unit U
   n of the degenerate base point) of which the faces and degeneracies
   are homomorphisms, the simplicial group with the products and
   inverses of the lists is valid, and abelian if the products are
   commutative *)
let PRESENTATION_GROUP = prove
 (`!mem base fc (L:int->A->bool) D S N U prod inv.
     (!n x. mem n x ==> &0 <= n) /\ mem (&0) base /\
     (!n l. L n l ==> abstract_member (Smst mem base fc) n (N l)) /\
     (!n l i. L n l /\ &1 <= n /\ &0 <= i /\ i <= n
              ==> L (n - &1) (D i n l)) /\
     (!n x. mem n x ==> ?l. L n l /\ N l = Absm (Dgop []) x) /\
     (!n l x i. L n l /\ N l = Absm (Dgop []) x /\
                &1 <= n /\ &0 <= i /\ i <= n
                ==> fc i n x = N (D i n l)) /\
     (!n l k. L n l
       /\ MEM k (degeneracy_indices (absm_degeneracy (N l)))
              ==> l = S k (n - &1) (D k n l)) /\
     (!n l j. L n l /\ &0 <= j /\ j <= n
              ==> N (S j n l) = degenerate_once j (N l)) /\
     (!n l i j. L n l /\ &2 <= n /\ &0 <= i /\ i < j /\ j <= n
                ==> D i (n - &1) (D j n l) =
                    D (j - &1) (n - &1) (D i n l)) /\
     (!n l i j. L n l /\ &0 <= j /\ j <= n /\ &0 <= i /\ i <= n + &1
                ==> D i (n + &1) (S j n l) =
                    (if i < j then S (j - &1) (n - &1) (D i n l)
                     else if i = j \/ i = j + &1 then l
                     else S j (n - &1) (D (i - &1) n l))) /\
     (!n l j. L n l /\ &0 <= j /\ j <= n ==> L (n + &1) (S j n l)) /\
     (!n l. L n l ==> U n (N l) = l) /\
     (!n a. abstract_member (Smst mem base fc) n a
            ==> L n (U n a) /\ N (U n a) = a) /\
     (!n l l'. L n l /\ L n l' ==> L n (prod n l l')) /\
     (!n l. L n l ==> L n (inv n l)) /\
     (!n l l' l''. L n l /\ L n l' /\ L n l''
                   ==> prod n (prod n l l') l'' =
                       prod n l (prod n l' l'')) /\
     (!n l. L n l
            ==> prod n (U n (degenerate_base_point (Smst mem
              base fc) n))
                  l = l /\
                prod n (inv n l) l =
                U n (degenerate_base_point (Smst mem base fc) n)) /\
     (!n l l' i. L n l /\ L n l' /\ &1 <= n /\ &0 <= i /\ i <= n
                 ==> D i n (prod n l l') =
                     prod (n - &1) (D i n l) (D i n l')) /\
     (!n l l' j. L n l /\ L n l' /\ &0 <= j /\ j <= n
                 ==> S j n (prod n l l') =
                     prod (n + &1) (S j n l) (S j n l'))
     ==> valid_simplicial_group
           (Smgr (Smst mem base fc) (\n a b. N (prod n (U n a) (U n b)))
              (\n a. N (inv n (U n a)))) /\
         ((!n l l'. L n l /\ L n l' ==> prod n l l' = prod n l' l)
          ==> valid_abelian_simplicial_group
                (Sab (Smgr (Smst mem base fc)
                        (\n a b. N (prod n (U n a) (U n b)))
                        (\n a. N (inv n (U n a))))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    match CONJUNCTS th with
      [pos;base;n1;d2;m3;f4;s5;n6;dd7;ds8;sl;un;nu;pc;ic;asc;
        ui;dh;sh] ->
  MP_TAC(SPECL [`mem:int->simplex->bool`; `base:simplex`;
    `fc:int->int->simplex->abstract_simplex`; `L:int->A->bool`;
    `D:int->int->A->A`; `S:int->int->A->A`; `N:A->abstract_simplex`]
    PRESENTATION) THEN
  ASM_REWRITE_TAC[pos; base; n1; d2; m3; f4; s5; n6; dd7; ds8] THEN
  STRIP_TAC THEN
  (* N and U are inverse bijections between L n and the abstract
     members of dimension n *)
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN
  CONJ_TAC THENL
   [ALL_TAC;
    DISCH_TAC THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[valid_abelian_simplicial_group;
      group_simplicial_set; simplicial_product] THEN
    REPEAT STRIP_TAC THEN AP_TERM_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[nu]] THEN
  ASM_REWRITE_TAC[valid_simplicial_group] THEN REPEAT CONJ_TAC THENL
   [(* closure *)
    REPEAT STRIP_TAC THEN MATCH_MP_TAC n1 THEN MATCH_MP_TAC pc THEN
    ASM_SIMP_TAC[nu];
    (* inverse *)
    REPEAT STRIP_TAC THEN MATCH_MP_TAC n1 THEN MATCH_MP_TAC ic THEN
    ASM_SIMP_TAC[nu];
    (* associativity *)
    REPEAT STRIP_TAC THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[un; nu; pc] THEN MATCH_MP_TAC asc THEN
    ASM_SIMP_TAC[nu];
    (* unit and inverse *)
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `(L:int->A->bool) n
                    ((U:int->abstract_simplex->A) n a) /\
                  N (U n a) = a` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[nu]; ALL_TAC] THEN
    ASM_SIMP_TAC[un; ic; ui] THEN
    MP_TAC(SPECL [`n:int`; `degenerate_base_point (Smst mem base fc) n`]
      nu) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    MATCH_MP_TAC(CONJUNCT2 DEGENERATE_BASE_POINT) THEN
    REWRITE_TAC[simplicial_member; base_point; base] THEN
    ASM_MESON_TAC[ABSTRACT_MEMBER_DIMENSION];
    (* faces *)
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`n:int`; `a:abstract_simplex`] nu) THEN
    MP_TAC(SPECL [`n:int`; `b:abstract_simplex`] nu) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[pc; dh] THEN AP_TERM_TAC THEN
    SUBGOAL_THEN
     `!c. abstract_member (Smst mem base fc) n c
          ==> (D:int->int->A->A) i n
            ((U:int->abstract_simplex->A) n c) =
              U (n - &1) (abstract_face (Smst mem base fc) i n c)`
    (fun th -> ASM_SIMP_TAC[th]) THEN
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`n:int`; `c:abstract_simplex`] nu) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV o
      RAND_CONV) [SYM th]) THEN
    ASM_SIMP_TAC[] THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC un THEN
    MATCH_MP_TAC d2 THEN ASM_REWRITE_TAC[];
    (* degeneracies *)
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`n:int`; `a:abstract_simplex`] nu) THEN
    MP_TAC(SPECL [`n:int`; `b:abstract_simplex`] nu) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!c. abstract_member (Smst mem base fc) n c
          ==> (S:int->int->A->A) j n
            ((U:int->abstract_simplex->A) n c) =
              U (n + &1) (degenerate_once j c)`
    (fun th -> ASM_SIMP_TAC[GSYM th]) THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(SPECL [`n:int`; `c:abstract_simplex`] nu) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV o
        RAND_CONV) [SYM th]) THEN
      ASM_SIMP_TAC[GSYM n6] THEN CONV_TAC SYM_CONV THEN
        MATCH_MP_TAC un THEN
      MATCH_MP_TAC sl THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[GSYM sh] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC n6 THEN ASM_SIMP_TAC[pc]]]
    | _ -> failwith "PRESENTATION_GROUP"));;
