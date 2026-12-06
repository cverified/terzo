(* ========================================================================= *)
(* The twisted product, the twisted Eilenberg-Zilber reduction and the      *)
(* total space of a fibration (blueprint, section "M6", subsections "The    *)
(* twisted product", "The twisted Eilenberg-Zilber reduction" and "The      *)
(* total space of a fibration").                                             *)
(* ========================================================================= *)

needs "proof/simplicial_groups.ml";;
needs "proof/filtrations.ml";;
needs "proof/perturbation.ml";;

(* ------------------------------------------------------------------------- *)
(* Lemma "Faces in the twisted product".                                     *)
(* ------------------------------------------------------------------------- *)

(* (a) the twisted product has the members and the base point of the
   product, and its faces are those of the product except the last *)
let TWISTED_PRODUCT_PARTS = prove
 (`(!B G tau.
      simplicial_member (twisted_product (Twist B G tau)) =
      simplicial_member (product_set B (group_simplicial_set G)) /\
      base_point (twisted_product (Twist B G tau)) =
      base_point (product_set B (group_simplicial_set G)) /\
      abstract_member (twisted_product (Twist B G tau)) =
      abstract_member (product_set B (group_simplicial_set G))) /\
   (!B G tau i n u v.
      i < n
      ==> face (twisted_product (Twist B G tau)) i n (Crpr u v) =
          face (product_set B (group_simplicial_set G)) i n (Crpr u v))
            /\
   (!B G tau n u v.
      face (twisted_product (Twist B G tau)) n n (Crpr u v) =
      product_simplex (abstract_face B n n u)
        (simplicial_product G (n - &1) (twist (Twist B G tau) n u)
           (abstract_face (group_simplicial_set G) n n v)))`,
  REWRITE_TAC[twisted_product; twisting_base; twisting_group;
    simplicial_set; LET_DEF; LET_END_DEF; simplicial_member;
    base_point; face] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  REWRITE_TAC[FUN_EQ_THM; abstract_member; simplicial_member;
    INT_LT_REFL] THEN
  MESON_TAC[]);;

(* the last value of a monotone surjection onto [k] is k *)
let MONOTONE_SURJECTION_LAST = prove
 (`!k mu. monotone_list k mu /\ surjective_onto k mu
          ==> list_nth mu (list_length mu - &1) = k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MONOTONE_SURJECTION_STEPS] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `1 <= LENGTH (mu:int list)` ASSUME_TAC THENL
   [ASM_MESON_TAC[LENGTH_EQ_NIL; ARITH_RULE `1 <= n <=> ~(n = 0)`];
    ALL_TAC] THEN
  ASM_SIMP_TAC[list_length; list_nth; INT_OF_NUM_SUB;
    NUM_OF_INT_OF_NUM]);;

(* the values of mu o nu are the values of mu at the values of nu *)
let MEM_COMPOSE_MONOTONE = prove
 (`!mu nu x. MEM x (compose_monotone mu nu) <=>
             ?y. MEM y nu /\ x = list_nth mu y`,
  REWRITE_TAC[compose_monotone; MEM_MAP]);;

(* the values of a monotone list into [n] lie in [0, n] *)
let MONOTONE_LIST_MEM = prove
 (`!n mu y. monotone_list n mu /\ MEM y mu ==> &0 <= y /\ y <= n`,
  REWRITE_TAC[monotone_list; GSYM ALL_MEM] THEN MESON_TAC[]);;

(* when the face d_i of s_C has to use a face d_a of the simplicial set
   and i < n, then a is not the last index n - |C|: pi_C o delta^i takes
   the value pi_C(n) = n - |C|, and delta^a o pi_C' misses a *)
let FACE_INDEX_BELOW_LAST = prove
 (`!n c i c' a.
     &1 <= n /\ degeneracy_valid n c /\ &0 <= i /\ i < n /\
     face_of_degeneracy i c = (c',SOME a)
     ==> a < n - degeneracy_length c`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:int`; `c:degeneracy`; `i:int`; `c':degeneracy`;
    `SOME (a:int)`] DEGENERACY_SURJECTION_FACE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[option_DISTINCT; option_INJ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `a:int`)) THEN
  REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`n:int`; `c:degeneracy`]
    DEGENERACY_SURJECTION_GENERAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`n - &1`; `c':degeneracy`]
    DEGENERACY_SURJECTION_GENERAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN
   `MEM (n - degeneracy_length c)
      (compose_monotone (degeneracy_surjection n c)
        (face_monotone n i))`
  MP_TAC THENL
   [REWRITE_TAC[MEM_COMPOSE_MONOTONE] THEN EXISTS_TAC `n:int` THEN
    MP_TAC(SPECL [`n:int`; `i:int`] FACE_MONOTONE_PROPERTIES) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`n - degeneracy_length c`;
      `degeneracy_surjection n c`] MONOTONE_SURJECTION_LAST) THEN
    ASM_REWRITE_TAC[INT_ARITH `(n + &1) - &1 = n`] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[MEM_COMPOSE_MONOTONE] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:int` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`(n - &1) - degeneracy_length c'`;
    `degeneracy_surjection (n - &1) c'`;
      `y:int`] MONOTONE_LIST_MEM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`n - degeneracy_length c`; `a:int`]
    FACE_MONOTONE_PROPERTIES) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `y:int` o CONJUNCT1 o CONJUNCT2) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `n - degeneracy_length c =
    list_nth (face_monotone (n - degeneracy_length c) a) y` THEN
  ASM_ARITH_TAC);;

(* the codomain [k] of a monotone list is not empty *)
let MONOTONE_LIST_NONNEG = prove
 (`!k mu. monotone_list k mu ==> &0 <= k`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[monotone_list; ALL; NOT_CONS_NIL] THEN INT_ARITH_TAC);;

(* the last face d_n of s_C: when it does not use a face of the
   simplicial set, pi_C repeats at n - 1 (pi_C o delta^n is surjective,
   so pi_C takes its last value twice); when it uses the face d_a, then
   a is the last index n - |C|, pi_C ends with a step, and pi_C' is the
   front of pi_C (pi_C o delta^n misses a, so only pi_C(n) is a) *)
let LAST_FACE_OF_DEGENERACY = prove
 (`!n c c' r.
     &1 <= n /\ degeneracy_valid n c /\ face_of_degeneracy n c = (c',r)
     ==> (r = NONE
          ==> 2 <= LENGTH (degeneracy_surjection n c) /\
              repeats_at (degeneracy_surjection n c)
                (LENGTH (degeneracy_surjection n c) - 2)) /\
         (!a. r = SOME a
              ==> a = n - degeneracy_length c /\
                  ends_with_step (n - degeneracy_length c)
                    (degeneracy_surjection n c) /\
                  degeneracy_surjection (n - &1) c' =
                  BUTLAST (degeneracy_surjection n c))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`n:int`; `c:degeneracy`; `n:int`; `c':degeneracy`;
    `r:int option`] DEGENERACY_SURJECTION_FACE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`n:int`; `c:degeneracy`]
    DEGENERACY_SURJECTION_GENERAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`n - &1`; `c':degeneracy`]
    DEGENERACY_SURJECTION_GENERAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; STRIP_TAC] THEN
  ABBREV_TAC `p = degeneracy_surjection n c` THEN
  ABBREV_TAC `k = n - degeneracy_length c` THEN
  MP_TAC(SPECL [`k:int`; `p:int list`] MONOTONE_SURJECTION_LAST) THEN
  ASM_REWRITE_TAC[INT_ARITH `(n + &1) - &1 = n`] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`n:int`; `n:int`] FACE_MONOTONE_PROPERTIES) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `&0 <= k` ASSUME_TAC THENL
   [ASM_MESON_TAC[MONOTONE_LIST_NONNEG]; ALL_TAC] THEN
  SUBGOAL_THEN `!i. SUC i < LENGTH (p:int list)
                    ==> EL (SUC i) p = EL i p \/
                        EL (SUC i) p = EL i p + &1` ASSUME_TAC THENL
   [ASM_MESON_TAC[MONOTONE_SURJECTION_STEPS]; ALL_TAC] THEN
  UNDISCH_TAC `monotone_list k p` THEN
  REWRITE_TAC[MONOTONE_LIST_INT] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?N. n = &N` (X_CHOOSE_THEN `N:num` SUBST_ALL_TAC) THENL
   [EXISTS_TAC `num_of_int n` THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC INT_OF_NUM_OF_INT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH (p:int list) = N + 1` ASSUME_TAC THENL
   [UNDISCH_TAC `list_length (p:int list) = &N + &1` THEN
    REWRITE_TAC[list_length; INT_OF_NUM_ADD; INT_OF_NUM_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `1 <= N` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&N - &1 = &(N - 1):int` ASSUME_TAC THENL
   [ASM_SIMP_TAC[INT_OF_NUM_SUB]; ALL_TAC] THEN
  SUBGOAL_THEN `(N + 1) - 2 = N - 1 /\ SUC (N - 1) = N` STRIP_ASSUME_TAC
  THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `list_nth (p:int list) (&N - &1) <= k` ASSUME_TAC THENL
   [ASM_MESON_TAC[INT_ARITH `&1 <= n ==> &0 <= n - &1 /\
      n - &1 < n + &1`];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `(NONE:int option) = NONE
      ==> degeneracy_length c' = degeneracy_length c - &1 /\
          compose_monotone p (face_monotone (&N) (&N)) =
          degeneracy_surjection (&N - &1) c'` THEN
    REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `MEM k (compose_monotone p (face_monotone (&N) (&N)))`
    MP_TAC THENL
     [ASM_REWRITE_TAC[] THEN UNDISCH_TAC
       `surjective_onto (&N - &1 - degeneracy_length c')
          (degeneracy_surjection (&N - &1) c')` THEN
      REWRITE_TAC[surjective_onto] THEN
      DISCH_THEN(MP_TAC o SPEC `k:int`) THEN
      ANTS_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
      MAP_EVERY UNDISCH_TAC [`&N - degeneracy_length c = k`;
        `degeneracy_length c' = degeneracy_length c - &1`;
        `&0 <= k`] THEN
      INT_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[MEM_COMPOSE_MONOTONE] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:int` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `&0 <= y /\ y <= &N - &1` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `MEM y (face_monotone (&N) (&N))` THEN
      ASM_REWRITE_TAC[] THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `list_nth (p:int list) (&N - &1) = k` ASSUME_TAC THENL
     [SUBGOAL_THEN `list_nth (p:int list) y <= list_nth p (&N - &1)`
      MP_TAC THENL [FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
        ALL_TAC] THEN
      MAP_EVERY UNDISCH_TAC [`k = list_nth (p:int list) y`;
        `list_nth (p:int list) (&N - &1) <= k`] THEN
      INT_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[REPEATS_AT_INT; list_length] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_SUC] THEN
    UNDISCH_TAC `list_nth (p:int list) (&N - &1) = k` THEN
    UNDISCH_TAC `list_nth (p:int list) (&N) = k` THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `&(N - 1) + &1 = &N:int` SUBST1_TAC THENL
     [UNDISCH_TAC `&N - &1 = &(N - 1):int` THEN ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `a:int` THEN DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC `!i'. SOME (a:int) = SOME i'
    ==> degeneracy_length c' = degeneracy_length c /\
        &0 <= i' /\ i' <= k /\ &1 <= k /\
        compose_monotone p (face_monotone (&N) (&N)) =
        compose_monotone (face_monotone k i')
          (degeneracy_surjection (&N - &1) c')` THEN
  DISCH_THEN(MP_TAC o SPEC `a:int`) THEN
  REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!y. MEM y (compose_monotone p (face_monotone (&N) (&N)))
                    ==> ~(y:int = a)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[MEM_COMPOSE_MONOTONE] THEN
    X_GEN_TAC `w:int` THEN
    DISCH_THEN(X_CHOOSE_THEN `y:int` STRIP_ASSUME_TAC) THEN
    MP_TAC(SPECL [`&N - &1 - degeneracy_length c'`;
      `degeneracy_surjection (&N - &1) c'`; `y:int`]
      MONOTONE_LIST_MEM) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`k:int`; `a:int`] FACE_MONOTONE_PROPERTIES) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `y:int` o CONJUNCT1 o CONJUNCT2) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `w = list_nth (face_monotone k a) y` THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!q. &0 <= q /\ q <= &N - &1
                    ==> MEM (list_nth (p:int list) q)
                          (compose_monotone p
                             (face_monotone (&N) (&N)))`
    ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[MEM_COMPOSE_MONOTONE] THEN
    EXISTS_TAC `q:int` THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `a:int = k` SUBST_ALL_TAC THENL
   [UNDISCH_TAC `surjective_onto k p` THEN
     REWRITE_TAC[surjective_onto] THEN
    DISCH_THEN(MP_TAC o SPEC `a:int`) THEN
    ASM_REWRITE_TAC[MEM_EXISTS_EL] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC) THEN
    ASM_CASES_TAC `q:num = N` THENL
     [UNDISCH_TAC `list_nth (p:int list) (&N) = k` THEN
      ASM_REWRITE_TAC[LIST_NTH_OF_NUM] THEN MESON_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `&q:int`) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[INT_POS] THEN
       UNDISCH_TAC `&N - &1 = &(N - 1):int` THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[INT_OF_NUM_LE] THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[LIST_NTH_OF_NUM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `list_nth (p:int list) (&N - &1) = k - &1`
    ASSUME_TAC THENL
   [SUBGOAL_THEN `~(list_nth (p:int list) (&N - &1) = k)` MP_TAC THENL
     [ASM_MESON_TAC[INT_ARITH `&1 <= n ==> &0 <= n - &1 /\
        n - &1 <= n - &1`];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `N - 1` o check (fun th ->
      can (find_term ((=) `SUC`)) (concl th))) THEN
    ASM_REWRITE_TAC[ARITH_RULE `N < N + 1`] THEN
    MAP_EVERY UNDISCH_TAC [`list_nth (p:int list) (&N) = k`;
      `&N - &1 = &(N - 1):int`] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[LIST_NTH_OF_NUM] THEN
    DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ends_with_step k p` ASSUME_TAC THENL
   [REWRITE_TAC[ends_with_step] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `~(p:int list = [])` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM LENGTH_EQ_NIL] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[LAST_EL; ARITH_RULE `(N + 1) - 1 = N`] THEN
    MAP_EVERY UNDISCH_TAC [`list_nth (p:int list) (&N) = k`;
      `list_nth (p:int list) (&N - &1) = k - &1`] THEN
    ASM_REWRITE_TAC[LIST_NTH_OF_NUM] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`k:int`; `p:int list`] ENDS_WITH_STEP_FRONT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[MONOTONE_LIST_INT]; STRIP_TAC] THEN
  MP_TAC(SPECL [`k:int`; `&N:int`;
    `p:int list`] ENDS_WITH_STEP_FACES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[MONOTONE_LIST_INT]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o AP_TERM `lower_monotone k`) THEN
  MP_TAC(SPECL [`&N - &1 - degeneracy_length c'`;
    `degeneracy_surjection (&N - &1) c'`] MONOTONE_LIST_NONNEG) THEN
  SUBGOAL_THEN `&N - &1 - degeneracy_length c' = k - &1` SUBST_ALL_TAC
  THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `&N - &1 = &(N - 1):int`]) THEN
  ASM_SIMP_TAC[LOWER_FACE_MONOTONE; INT_LE_REFL]);;

(* the parts of a valid twisting operator that are valid *)
let VALID_TWISTING_PARTS = prove
 (`!B G tau.
     valid_twisting_operator (Twist B G tau)
     ==> valid_simplicial_set B /\ valid_simplicial_group G /\
         valid_simplicial_set (group_simplicial_set G)`,
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `G:simplicial_group` (cases
    "simplicial_group"))
  THEN SIMP_TAC[valid_twisting_operator; valid_simplicial_group;
    group_simplicial_set]);;

(* the face d_i of s_C x is the same in two simplicial sets whose faces
   of x agree where abstract_face uses them *)
let ABSTRACT_FACE_SAME_FACES = prove
 (`!S1 S2 i n c x.
     (!c' a. face_of_degeneracy i c = (c',SOME a)
             ==> face S1 a (n - degeneracy_length c) x =
                 face S2 a (n - degeneracy_length c) x)
     ==> abstract_face S1 i n (Absm c x) =
         abstract_face S2 i n (Absm c x)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPEC `face_of_degeneracy i c` PAIR_SURJECTIVE) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`c':degeneracy`; `r:int option`] THEN
  DISCH_TAC THEN
  MP_TAC(ISPEC `r:int option` (cases "option")) THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  TRY(FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP
        ABSTRACT_FACE_ABSORBED th]) THEN NO_TAC) THEN
  DISCH_THEN(MP_TAC o SPECL [`c':degeneracy`; `a:int`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPEC `face S1 a (n - degeneracy_length c) x` ABSM_CASES) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`e:degeneracy`; `y:simplex`] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`S1:simplicial_set`; `i:int`; `n:int`; `c:degeneracy`;
    `x:simplex`; `c':degeneracy`; `a:int`; `e:degeneracy`; `y:simplex`]
    ABSTRACT_FACE_FACE) THEN
  MP_TAC(SPECL [`S2:simplicial_set`; `i:int`; `n:int`; `c:degeneracy`;
    `x:simplex`; `c':degeneracy`; `a:int`; `e:degeneracy`; `y:simplex`]
    ABSTRACT_FACE_FACE) THEN
  ASM_MESON_TAC[]);;

(* the closure of a valid simplicial group under the product *)
let SIMPLICIAL_PRODUCT_MEMBER = prove
 (`!G n a b.
     valid_simplicial_group G /\
     abstract_member (group_simplicial_set G) n a /\
     abstract_member (group_simplicial_set G) n b
     ==> abstract_member (group_simplicial_set G) n
           (simplicial_product G n a b)`,
  GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `G:simplicial_group` (cases
    "simplicial_group"))
  THEN SIMP_TAC[valid_simplicial_group; group_simplicial_set;
    simplicial_product]);;

(* (b) and (c) the faces of product_simplex u v in the twisted
   product *)
let TWISTED_PRODUCT_FACE = prove
 (`!B G tau n u v.
     valid_twisting_operator (Twist B G tau) /\ abstract_member B n u /\
     abstract_member (group_simplicial_set G) n v /\ &1 <= n
     ==> (!i. &0 <= i /\ i < n
              ==> abstract_face (twisted_product (Twist B G tau)) i n
                    (product_simplex u v) =
                  product_simplex (abstract_face B i n u)
                    (abstract_face (group_simplicial_set G) i n v)) /\
         abstract_face (twisted_product (Twist B G tau)) n n
           (product_simplex u v) =
         product_simplex (abstract_face B n n u)
           (simplicial_product G (n - &1) (twist (Twist B G tau) n u)
              (abstract_face (group_simplicial_set G) n n v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP VALID_TWISTING_PARTS) THEN
  ABBREV_TAC `F' = group_simplicial_set G` THEN
  MP_TAC(SPECL [`B:simplicial_set`; `F':simplicial_set`; `n:int`;
    `u:abstract_simplex`; `v:abstract_simplex`]
      PRODUCT_SIMPLEX_PARTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:degeneracy` (X_CHOOSE_THEN
    `u':abstract_simplex`
    (X_CHOOSE_THEN `v':abstract_simplex` STRIP_ASSUME_TAC))) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `i:int` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`B:simplicial_set`; `F':simplicial_set`; `n:int`;
      `u:abstract_simplex`; `v:abstract_simplex`]
        PRODUCT_SIMPLEX_FACE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `i:int` o CONJUNCT2) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ABSTRACT_FACE_SAME_FACES THEN
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`n:int`; `c:degeneracy`; `i:int`; `c':degeneracy`;
      `a:int`] FACE_INDEX_BELOW_LAST) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    EXPAND_TAC "F'" THEN ASM_SIMP_TAC[TWISTED_PRODUCT_PARTS];
    ALL_TAC] THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    concl th = `u = degenerate c u'`)) THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    concl th = `v = degenerate c v'`)) THEN
  ABBREV_TAC `k = n - degeneracy_length c` THEN
  SUBGOAL_THEN `&0 <= k` ASSUME_TAC THENL
   [ASM_MESON_TAC[ABSTRACT_MEMBER_DIMENSION]; ALL_TAC] THEN
  MP_TAC(SPECL [`n:int`; `c:degeneracy`]
    DEGENERACY_SURJECTION_GENERAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ASSUME `n - degeneracy_length c = k`] THEN STRIP_TAC THEN
  ABBREV_TAC `p = degeneracy_surjection n c` THEN
  SUBGOAL_THEN `abstract_action B k u' p = u` ASSUME_TAC THENL
   [MP_TAC(SPECL [`B:simplicial_set`; `k:int`; `u':abstract_simplex`]
      ACTION_ELEMENTARY) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`n:int`; `c:degeneracy`] o last o
      CONJUNCTS) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!X w. valid_simplicial_set X /\ abstract_member X k w
          ==> abstract_face X n n (degenerate c w) =
              abstract_action X k w
                (compose_monotone p (face_monotone n n))`
    ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `c:degeneracy`;
      `w:abstract_simplex`;
        `n:int`] ABSTRACT_FACE_DEGENERATE_ACTION) THEN
    ASM_REWRITE_TAC[INT_LE_REFL] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPEC `face_of_degeneracy n c` PAIR_SURJECTIVE) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`c':degeneracy`; `r:int option`] THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`n:int`; `c:degeneracy`; `c':degeneracy`;
    `r:int option`]
    LAST_FACE_OF_DEGENERACY) THEN
  MP_TAC(SPECL [`n:int`; `c:degeneracy`; `n:int`; `c':degeneracy`;
    `r:int option`] DEGENERACY_SURJECTION_FACE) THEN
  ASM_REWRITE_TAC[INT_LE_REFL] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPEC `r:int option` (cases "option")) THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  REWRITE_TAC[option_DISTINCT; option_INJ] THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP
      ABSTRACT_FACE_ABSORBED th]) THEN
    MP_TAC(SPECL [`B:simplicial_set`; `G:simplicial_group`;
      `tau:int->simplex->abstract_simplex`; `k:int`;
      `u':abstract_simplex`; `p:int list`] TWIST_REPEATS) THEN
    ASM_REWRITE_TAC[INT_ARITH `(n + &1) - &1 = n /\
      (n + &1) - &2 = n - &1`] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(SPECL [`F':simplicial_set`; `n:int`; `v:abstract_simplex`;
      `n:int`] ABSTRACT_FACE_AS_ACTION) THEN
    ASM_REWRITE_TAC[INT_LE_REFL] THEN
    ANTS_TAC THENL
      [ASM_ARITH_TAC; DISCH_THEN(ASSUME_TAC o CONJUNCT2)] THEN
    MP_TAC(SPECL [`G:simplicial_group`; `n - &1`;
      `abstract_face F' n n v`] SIMPLICIAL_GROUP_UNIT_INVERSE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`B:simplicial_set`; `F':simplicial_set`; `n:int`;
      `u:abstract_simplex`; `v:abstract_simplex`]
        PRODUCT_SIMPLEX_FACE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `n:int` o CONJUNCT2) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP
      ABSTRACT_FACE_ABSORBED th]);
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `a:int`)) THEN
  REWRITE_TAC[] THEN STRIP_TAC THEN
  DISCH_THEN(MP_TAC o SPEC `a:int`) THEN REWRITE_TAC[] THEN
  REWRITE_TAC[ASSUME `n - degeneracy_length c = k`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> concl
    th = `a:int = k`))
  THEN
  MP_TAC(SPECL [`k:int`; `p:int list`] ENDS_WITH_STEP_FRONT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:int`; `k:int`] FACE_MONOTONE_FACTS) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `(n - &1) - degeneracy_length c' = k - &1` ASSUME_TAC
  THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!X w. valid_simplicial_set X /\ abstract_member X k w
          ==> abstract_member X (k - &1) (abstract_face X k k w) /\
              degenerate c' (abstract_face X k k w) =
              abstract_face X n n (degenerate c w)`
    ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`X:simplicial_set`; `k:int`; `w:abstract_simplex`;
      `k:int`] ABSTRACT_FACE_AS_ACTION) THEN
    ASM_REWRITE_TAC[INT_LE_REFL] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(SPECL [`X:simplicial_set`; `k - &1`;
      `abstract_face X k k w`] ACTION_ELEMENTARY) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`n - &1`; `c':degeneracy`] o last o
      CONJUNCTS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`X:simplicial_set`; `k:int`; `w:abstract_simplex`;
      `face_monotone k k`; `BUTLAST (p:int list)`] ACTION_COMPOSE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  POP_ASSUM(fun th ->
    MP_TAC(SPECL [`B:simplicial_set`; `u':abstract_simplex`] th) THEN
    MP_TAC(SPECL [`F':simplicial_set`; `v':abstract_simplex`] th)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`B:simplicial_set`; `G:simplicial_group`;
    `tau:int->simplex->abstract_simplex`; `k:int`;
      `u':abstract_simplex`]
    TWIST_MEMBER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `t' = twist (Twist B G tau) k u'` THEN
  MP_TAC(SPECL [`G:simplicial_group`; `k - &1`; `t':abstract_simplex`;
    `abstract_face F' k k v'`] SIMPLICIAL_PRODUCT_MEMBER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPEC `product_simplex (abstract_face B k k u')
    (simplicial_product G (k - &1) t' (abstract_face F' k k v'))`
    ABSM_CASES) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`e:degeneracy`; `y:simplex`] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`twisted_product (Twist B G tau)`; `n:int`; `n:int`;
    `c:degeneracy`; `Crpr u' v'`; `c':degeneracy`; `k:int`;
    `e:degeneracy`; `y:simplex`] ABSTRACT_FACE_FACE) THEN
  ASM_REWRITE_TAC[TWISTED_PRODUCT_PARTS] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM degenerate] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MP_TAC(SPECL [`B:simplicial_set`; `F':simplicial_set`; `n - &1`;
    `c':degeneracy`; `abstract_face B k k u'`;
    `simplicial_product G (k - &1) t' (abstract_face F' k k v')`]
    PRODUCT_SIMPLEX_DEGENERATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN
  MP_TAC(SPECL [`G:simplicial_group`; `k - &1`; `t':abstract_simplex`;
    `abstract_face F' k k v'`] SIMPLICIAL_GROUP_FACES_DEGENERACIES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`n - &1`;
    `c':degeneracy`] o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(SPECL [`F':simplicial_set`; `k - &1`; `t':abstract_simplex`]
    ACTION_ELEMENTARY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`n - &1`; `c':degeneracy`] o last o
    CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(SPECL [`B:simplicial_set`; `G:simplicial_group`;
    `tau:int->simplex->abstract_simplex`; `k:int`;
      `u':abstract_simplex`;
    `p:int list`] TWIST_ACTION) THEN
  ASM_REWRITE_TAC[INT_ARITH `(n + &1) - &1 = n`] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC);;

(* the associativity of the product of a valid simplicial group *)
let SIMPLICIAL_PRODUCT_ASSOC = prove
 (`!G n a b c.
     valid_simplicial_group G /\
     abstract_member (group_simplicial_set G) n a /\
     abstract_member (group_simplicial_set G) n b /\
     abstract_member (group_simplicial_set G) n c
     ==> simplicial_product G n (simplicial_product G n a b) c =
         simplicial_product G n a (simplicial_product G n b c)`,
  GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `G:simplicial_group` (cases
    "simplicial_group"))
  THEN SIMP_TAC[valid_simplicial_group; group_simplicial_set;
    simplicial_product]);;

(* ------------------------------------------------------------------------- *)
(* Theorem "VALID_TWISTED_PRODUCT".                                          *)
(* ------------------------------------------------------------------------- *)

(* the twisted product of a valid twisting operator is a valid simplicial
   set *)
let VALID_TWISTED_PRODUCT = prove
 (`!t. valid_twisting_operator t
       ==> valid_simplicial_set (twisted_product t)`,
  MATCH_MP_TAC twisting_operator_INDUCT THEN
    MAP_EVERY X_GEN_TAC [`B:simplicial_set`; `G:simplicial_group`;
    `tau:int->simplex->abstract_simplex`] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP VALID_TWISTING_PARTS) THEN
  ABBREV_TAC `F' = group_simplicial_set G` THEN
  MP_TAC(SPECL [`B:simplicial_set`; `F':simplicial_set`]
    VALID_PRODUCT_SET) THEN
  ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV)
    [VALID_SIMPLICIAL_SET_ALT] THEN
  GEN_REWRITE_TAC (RAND_CONV o ONCE_DEPTH_CONV)
    [VALID_SIMPLICIAL_SET_ALT] THEN
  EXPAND_TAC "F'" THEN REWRITE_TAC[TWISTED_PRODUCT_PARTS] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!X n w k. valid_simplicial_set X /\ abstract_member X n w /\
              &1 <= n /\ &0 <= k /\ k <= n
              ==> abstract_member X (n - &1) (abstract_face X k n w)`
    ASSUME_TAC THENL
   [MESON_TAC[ABSTRACT_FACE_AS_ACTION]; ALL_TAC] THEN
  REWRITE_TAC[PRODUCT_SET_PARTS] THEN
  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `u:abstract_simplex`
      (X_CHOOSE_THEN `v:abstract_simplex` STRIP_ASSUME_TAC))
      STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `i:int < n` THENL
     [ASM_SIMP_TAC[TWISTED_PRODUCT_PARTS] THEN
      ASM_REWRITE_TAC[PRODUCT_SET_PARTS] THEN
      MP_TAC(SPECL [`B:simplicial_set`; `F':simplicial_set`; `n - &1`;
        `abstract_face B i n u`; `abstract_face F' i n v`]
        PRODUCT_SIMPLEX_FACE) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `i:int = n` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[TWISTED_PRODUCT_PARTS] THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `abstract_member B (n - &1) (abstract_face B n n u) /\
                  abstract_member F' (n - &1) (abstract_face F' n n v)`
      STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[INT_LE_REFL] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPECL [`B:simplicial_set`; `G:simplicial_group`;
      `tau:int->simplex->abstract_simplex`; `n:int`;
        `u:abstract_simplex`]
      TWIST_MEMBER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`G:simplicial_group`; `n - &1`;
      `twist (Twist B G tau) n u`; `abstract_face F' n n v`]
      SIMPLICIAL_PRODUCT_MEMBER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`B:simplicial_set`; `F':simplicial_set`; `n - &1`;
      `abstract_face B n n u`;
      `simplicial_product G (n - &1) (twist (Twist B G tau) n u)
         (abstract_face F' n n v)`] PRODUCT_SIMPLEX_FACE) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `u:abstract_simplex`
    (X_CHOOSE_THEN `v:abstract_simplex` STRIP_ASSUME_TAC))
    STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `i:int < n` ASSUME_TAC THENL
    [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. &0 <= k /\ k < n
        ==> face (twisted_product (Twist B G tau)) k n (Crpr u v) =
            product_simplex (abstract_face B k n u)
              (abstract_face F' k n v)`
    ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[TWISTED_PRODUCT_PARTS] THEN
    ASM_REWRITE_TAC[PRODUCT_SET_PARTS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. &0 <= k /\ k <= n
        ==> abstract_member B (n - &1) (abstract_face B k n u) /\
            abstract_member F' (n - &1) (abstract_face F' k n v)`
    ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b. abstract_member B (n - &1) a /\ abstract_member F' (n - &1) b
          ==> (!k. &0 <= k /\ k < n - &1
                   ==> abstract_face (twisted_product (Twist B G tau)) k
                         (n - &1) (product_simplex a b) =
                       product_simplex (abstract_face B k (n - &1) a)
                         (abstract_face F' k (n - &1) b)) /\
              abstract_face (twisted_product (Twist B G tau)) (n - &1)
                (n - &1) (product_simplex a b) =
              product_simplex (abstract_face B (n - &1) (n - &1) a)
                (simplicial_product G (n - &1 - &1)
                   (twist (Twist B G tau) (n - &1) a)
                   (abstract_face F' (n - &1) (n - &1) b))`
    ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`B:simplicial_set`; `G:simplicial_group`;
      `tau:int->simplex->abstract_simplex`; `n - &1`;
      `a:abstract_simplex`; `b:abstract_simplex`]
        TWISTED_PRODUCT_FACE) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  ASM_CASES_TAC `j:int < n` THENL
   [SUBGOAL_THEN `&0 <= j /\ i < n - &1 /\ &0 <= j - &1 /\
                  j - &1 < n - &1`
      STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[INT_LT_IMP_LE] THEN
    BINOP_TAC THEN MATCH_MP_TAC ABSTRACT_FACE_FACE_IDENTITY THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `j:int = n` SUBST_ALL_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[TWISTED_PRODUCT_PARTS] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `abstract_member B (n - &1) (abstract_face B n n u) /\
    abstract_member F' (n - &1) (abstract_face F' n n v) /\
    abstract_member B (n - &1) (abstract_face B i n u) /\
    abstract_member F' (n - &1) (abstract_face F' i n v)`
    STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[INT_LE_REFL] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`B:simplicial_set`; `G:simplicial_group`;
    `tau:int->simplex->abstract_simplex`; `n:int`; `u:abstract_simplex`]
    TWIST_MEMBER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `t' = twist (Twist B G tau) n u` THEN
  MP_TAC(SPECL [`G:simplicial_group`; `n - &1`; `t':abstract_simplex`;
    `abstract_face F' n n v`] SIMPLICIAL_PRODUCT_MEMBER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`G:simplicial_group`; `n - &1`; `t':abstract_simplex`;
    `abstract_face F' n n v`] SIMPLICIAL_GROUP_FACES_DEGENERACIES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `!k. &0 <= k /\ k < n - &1
        ==> abstract_face (twisted_product (Twist B G tau)) k (n - &1)
              (product_simplex (abstract_face B n n u)
                 (simplicial_product G (n - &1) t'
                    (abstract_face F' n n v))) =
            product_simplex
              (abstract_face B k (n - &1) (abstract_face B n n u))
              (abstract_face F' k (n - &1)
                 (simplicial_product G (n - &1) t'
                    (abstract_face F' n n v)))`
    ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      MP_TAC(SPECL [`abstract_face B n n u`;
        `simplicial_product G (n - &1) t' (abstract_face F' n
          n v)`] th))
    THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abstract_face (twisted_product (Twist B G tau)) (n - &1) (n - &1)
      (product_simplex (abstract_face B n n u)
         (simplicial_product G (n - &1) t' (abstract_face F' n n v))) =
    product_simplex
      (abstract_face B (n - &1) (n - &1) (abstract_face B n n u))
      (simplicial_product G (n - &1 - &1)
         (twist (Twist B G tau) (n - &1) (abstract_face B n n u))
         (abstract_face F' (n - &1) (n - &1)
            (simplicial_product G (n - &1) t'
               (abstract_face F' n n v))))`
    ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      MP_TAC(SPECL [`abstract_face B n n u`;
        `simplicial_product G (n - &1) t' (abstract_face F' n
          n v)`] th))
    THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abstract_face (twisted_product (Twist B G tau)) (n - &1) (n - &1)
      (product_simplex (abstract_face B i n u) (abstract_face
        F' i n v)) =
    product_simplex
      (abstract_face B (n - &1) (n - &1) (abstract_face B i n u))
      (simplicial_product G (n - &1 - &1)
         (twist (Twist B G tau) (n - &1) (abstract_face B i n u))
         (abstract_face F' (n - &1) (n - &1) (abstract_face F' i n v)))`
    SUBST1_TAC THENL
   [FIRST_ASSUM(fun th ->
      MP_TAC(SPECL [`abstract_face B i n u`; `abstract_face F' i n v`]
        th))
    THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!X z. valid_simplicial_set X /\ abstract_member X n z
                      ==> abstract_face X i (n - &1)
                            (abstract_face X n n z) =
                          abstract_face X (n - &1) (n - &1)
                            (abstract_face X i n z)`
    ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `z:abstract_simplex`;
      `i:int`; `n:int`] ABSTRACT_FACE_FACE_IDENTITY) THEN
    ASM_REWRITE_TAC[INT_LE_REFL];
    ALL_TAC] THEN
  ASM_CASES_TAC `i < n - &1` THENL
   [SUBGOAL_THEN `&0 <= i /\ i < n - &1` (fun th -> ASM_SIMP_TAC[th])
    THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `abstract_face F' i (n - &1)
        (simplicial_product G (n - &1) t' (abstract_face F' n n v)) =
      simplicial_product G (n - &1 - &1) (abstract_face F' i
        (n - &1) t')
        (abstract_face F' i (n - &1) (abstract_face F' n n v))`
      SUBST1_TAC THENL
     [SUBGOAL_THEN `&1 <= n - &1 /\ i <= n - &1` STRIP_ASSUME_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      MP_TAC(SPECL [`G:simplicial_group`; `n - &1`;
        `t':abstract_simplex`;
        `abstract_face F' n n v`]
          SIMPLICIAL_GROUP_FACES_DEGENERACIES) THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN AP_TERM_TAC THEN AP_THM_TAC THEN
    AP_TERM_TAC THEN EXPAND_TAC "t'" THEN EXPAND_TAC "F'" THEN
    MP_TAC(SPECL [`B:simplicial_set`; `G:simplicial_group`;
      `tau:int->simplex->abstract_simplex`; `n:int`;
        `u:abstract_simplex`]
      TWIST_FACES_DEGENERACIES) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `i:int` o CONJUNCT1) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `i = n - &1` SUBST_ALL_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `abstract_face F' (n - &1) (n - &1)
      (simplicial_product G (n - &1) t' (abstract_face F' n n v)) =
    simplicial_product G (n - &1 - &1)
      (abstract_face F' (n - &1) (n - &1) t')
      (abstract_face F' (n - &1) (n - &1) (abstract_face F' n n v))`
    SUBST1_TAC THENL
   [SUBGOAL_THEN `&1 <= n - &1 /\ &0 <= n - &1` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`G:simplicial_group`; `n - &1`; `t':abstract_simplex`;
      `abstract_face F' n n v`]
        SIMPLICIAL_GROUP_FACES_DEGENERACIES) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[INT_LE_REFL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN AP_TERM_TAC THEN
  REWRITE_TAC[INT_ARITH `n - &1 - &1 = n - &2`] THEN
  SUBGOAL_THEN
   `abstract_member F' (n - &2)
      (twist (Twist B G tau) (n - &1) (abstract_face B n n u)) /\
    abstract_member F' (n - &2) (abstract_face F' (n - &1) (n - &1) t')
      /\
    abstract_member F' (n - &2)
      (abstract_face F' (n - &1) (n - &1) (abstract_face F'
        (n - &1) n v))`
    STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[INT_ARITH `n - &2 = (n - &1) - &1`] THEN
    REPEAT CONJ_TAC THENL
     [EXPAND_TAC "F'" THEN MATCH_MP_TAC TWIST_MEMBER THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[INT_LE_REFL] THEN
      ASM_ARITH_TAC;
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[INT_LE_REFL] THEN
      ASM_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`G:simplicial_group`; `n - &2`;
    `twist (Twist B G tau) (n - &1) (abstract_face B n n u)`;
    `abstract_face F' (n - &1) (n - &1) t'`;
    `abstract_face F' (n - &1) (n - &1) (abstract_face F'
      (n - &1) n v)`]
    SIMPLICIAL_PRODUCT_ASSOC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN EXPAND_TAC "t'" THEN
    EXPAND_TAC "F'" THEN
  MATCH_MP_TAC TWIST_LAST_FACES THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Lemma "The twisting perturbation".                                        *)
(* ------------------------------------------------------------------------- *)

(* (a) the twisting perturbation is a valid map of degree -1 on the chains
   of the product *)
let VALID_TWISTING_PERTURBATION_MAP = prove
 (`!B G tau.
     valid_twisting_operator (Twist B G tau)
     ==> valid_map (twisting_perturbation (Twist B G tau)
                      (chains (product_set B (group_simplicial_set G)))) /\
         map_degree (twisting_perturbation (Twist B G tau)
                       (chains (product_set B (group_simplicial_set G)))) =
         -- &1 /\
         map_source (twisting_perturbation (Twist B G tau)
                       (chains (product_set B (group_simplicial_set G)))) =
         chains (product_set B (group_simplicial_set G)) /\
         map_target (twisting_perturbation (Twist B G tau)
                       (chains (product_set B (group_simplicial_set G)))) =
         chains (product_set B (group_simplicial_set G))`,
  HOLE_TAC);;

(* (b) its value on a generator *)
let TWISTING_PERTURBATION_GENERATOR = prove
 (`!B G tau n u v.
     valid_twisting_operator (Twist B G tau) /\
     simplicial_member (product_set B (group_simplicial_set G)) n
       (Crpr u v)
     ==> map_frag (twisting_perturbation (Twist B G tau)
                     (chains (product_set B (group_simplicial_set G)))) n
           (frag_of (Gmsm (Crpr u v))) =
         (if n = &0 then frag_0
          else
            frag_cmul (sign_power n)
              (frag_sub
                 (pair_frag (abstract_face B n n u)
                    (simplicial_product G (n - &1)
                       (twist (Twist B G tau) n u)
                       (abstract_face (group_simplicial_set G) n n v)))
                 (pair_frag (abstract_face B n n u)
                    (abstract_face (group_simplicial_set G) n n v))))`,
  HOLE_TAC);;

(* (c) the differential of the chains of the twisted product is that of
   the product plus the twisting perturbation *)
let TWISTING_PERTURBATION_DIFFERENTIAL = prove
 (`!B G tau n x.
     valid_twisting_operator (Twist B G tau) /\
     complex_member (chains (product_set B (group_simplicial_set G))) n x
     ==> chain_of (differential (chains (twisted_product (Twist B G tau)))
                     n x) =
         frag_add
           (chain_of (differential
              (chains (product_set B (group_simplicial_set G))) n x))
           (chain_of (apply_map_generator
              (twisting_perturbation (Twist B G tau)
                 (chains (product_set B (group_simplicial_set G)))) n x))`,
  HOLE_TAC);;

(* (d) the twisting perturbation lowers the base filtration *)
let TWISTING_PERTURBATION_FILTRATION = prove
 (`!B G tau n k x.
     valid_twisting_operator (Twist B G tau) /\
     x IN group_carrier (FST (complex_of
            (chains (product_set B (group_simplicial_set G)))) n) /\
     x IN base_filtration k n
     ==> map_frag (twisting_perturbation (Twist B G tau)
                     (chains (product_set B (group_simplicial_set G)))) n x
           IN base_filtration (k - &1) (n - &1)`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Theorem "VALID_TWISTING_PERTURBATION".                                    *)
(* ------------------------------------------------------------------------- *)

(* the twisting perturbation with base_dimension_bound is a valid
   perturbation of the Eilenberg-Zilber reduction *)
let VALID_TWISTING_PERTURBATION = prove
 (`!t. valid_twisting_operator t
       ==> valid_perturbation
             (eilenberg_zilber (twisting_base t)
                (group_simplicial_set (twisting_group t))
                (chains (product_set (twisting_base t)
                   (group_simplicial_set (twisting_group t))))
                (tensor_product (chains (twisting_base t))
                   (chains (group_simplicial_set (twisting_group t)))))
             (Pert (twisting_perturbation t
                      (chains (product_set (twisting_base t)
                         (group_simplicial_set (twisting_group t)))))
                base_dimension_bound)`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Lemma "The first term".                                                   *)
(* ------------------------------------------------------------------------- *)

(* for a twisting operator that is trivial on 1-simplices, f delta g
   lowers the left degree of a tensor of simplices by two *)
let TWISTED_FIRST_TERM = prove
 (`!B G tau p q x y.
     valid_twisting_operator (Twist B G tau) /\
     (!a. abstract_member B (&1) a
          ==> twist (Twist B G tau) (&1) a = simplicial_unit G (&0)) /\
     simplicial_member B p x /\ simplicial_member (group_simplicial_set G) q y
     ==> map_frag (alexander_whitney B (group_simplicial_set G)
                     (chains (product_set B (group_simplicial_set G)))
                     (tensor_product (chains B)
                        (chains (group_simplicial_set G))))
           ((p + q) - &1)
           (map_frag (twisting_perturbation (Twist B G tau)
                        (chains (product_set B (group_simplicial_set G))))
              (p + q)
              (map_frag (eilenberg_maclane
                           (tensor_product (chains B)
                              (chains (group_simplicial_set G)))
                           (chains (product_set B
                              (group_simplicial_set G))))
                 (p + q)
                 (frag_of (Tnpr (Deg p (Gmsm x)) (Deg q (Gmsm y))))))
         IN left_filtration (p - &2)`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Theorem "VALID_TWISTED_EILENBERG_ZILBER".                                 *)
(* ------------------------------------------------------------------------- *)

(* the twisted Eilenberg-Zilber reduction is a valid reduction from the
   chains of the twisted product to the tensor product perturbed by dl,
   and dl lowers the left filtration by one, and by two when the twisting
   is trivial on 1-simplices *)
let VALID_TWISTED_EILENBERG_ZILBER = prove
 (`!t. valid_twisting_operator t
       ==> ?r dl.
             twisted_eilenberg_zilber t
               (tensor_product (chains (twisting_base t))
                  (chains (group_simplicial_set (twisting_group t)))) =
             (r,Pert dl left_degree_bound) /\
             valid_reduction r /\
             reduction_top r = chains (twisted_product t) /\
             reduction_bottom r =
             perturbed_complex
               (tensor_product (chains (twisting_base t))
                  (chains (group_simplicial_set (twisting_group t)))) dl /\
             valid_map dl /\ map_degree dl = -- &1 /\
             complex_member (map_source dl) =
             complex_member
               (tensor_product (chains (twisting_base t))
                  (chains (group_simplicial_set (twisting_group t)))) /\
             complex_member (map_target dl) =
             complex_member
               (tensor_product (chains (twisting_base t))
                  (chains (group_simplicial_set (twisting_group t)))) /\
             (!n k x.
                x IN group_carrier (FST (complex_of
                  (tensor_product (chains (twisting_base t))
                     (chains (group_simplicial_set (twisting_group t)))))
                  n) /\
                x IN left_filtration k
                ==> map_frag dl n x IN left_filtration (k - &1)) /\
             ((!a. abstract_member (twisting_base t) (&1) a
                   ==> twist t (&1) a =
                       simplicial_unit (twisting_group t) (&0))
              ==> !n k x.
                    x IN group_carrier (FST (complex_of
                      (tensor_product (chains (twisting_base t))
                         (chains (group_simplicial_set
                            (twisting_group t))))) n) /\
                    x IN left_filtration k
                    ==> map_frag dl n x IN left_filtration (k - &2))`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Lemma "The bound of a perturbed tensor product".                          *)
(* ------------------------------------------------------------------------- *)

(* left_degree_bound bounds the series of a perturbation of the left
   complex of a tensor product of equivalences that lowers the left
   filtration by two: the last hypothesis of
   VALID_PERTURB_EQUIVALENCE_WITH_LEFT *)
let TENSOR_LEFT_DEGREE_BOUND = prove
 (`!e1 e2 left right dl.
     valid_equivalence e1 /\ valid_equivalence e2 /\
     (!n g. complex_member (equivalence_left e1) n g ==> &0 <= n) /\
     left = tensor_product (equivalence_left e1) (equivalence_left e2) /\
     right = tensor_product (equivalence_right e1) (equivalence_right e2) /\
     valid_map dl /\ map_degree dl = -- &1 /\
     complex_member (map_source dl) = complex_member left /\
     complex_member (map_target dl) = complex_member left /\
     (!n k x. x IN group_carrier (FST (complex_of left) n) /\
              x IN left_filtration k
              ==> map_frag dl n x IN left_filtration (k - &2))
     ==> !n x.
           complex_member
             (equivalence_top (tensor_equivalences left right e1 e2)) n x
           ==> &0 <= left_degree_bound n x /\
               ITER (num_of_int (left_degree_bound n x))
                 (\y. map_frag (reduction_h (right_reduction
                         (tensor_equivalences left right e1 e2)))
                        (n - &1)
                        (map_frag (reduction_g (left_reduction
                           (tensor_equivalences left right e1 e2)))
                           (n - &1)
                           (map_frag dl n
                              (map_frag (reduction_f (left_reduction
                                 (tensor_equivalences left right e1 e2)))
                                 n y))))
                 (frag_of x) = frag_0`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Theorem "IS_SPACE_FIBRATION_TOTAL_SPACE".                                 *)
(* ------------------------------------------------------------------------- *)

(* the total space of the fibration of a valid twisting operator that is
   trivial on 1-simplices, with spaces of its base and of its group, is a
   space, and its simplicial set is the twisted product *)
let IS_SPACE_FIBRATION_TOTAL_SPACE = prove
 (`!t sb sg.
     valid_twisting_operator t /\ is_space sb /\ is_space sg /\
     space_simplicial_set sb = twisting_base t /\
     space_simplicial_set sg = group_simplicial_set (twisting_group t) /\
     (!a. abstract_member (twisting_base t) (&1) a
          ==> twist t (&1) a = simplicial_unit (twisting_group t) (&0))
     ==> is_space (fibration_total_space t sb sg) /\
         space_simplicial_set (fibration_total_space t sb sg) =
         twisted_product t`,
  HOLE_TAC);;
