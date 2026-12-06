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
(* Helpers for Lemma "The twisting perturbation".                            *)
(* ------------------------------------------------------------------------- *)


(* the chain of abstract_chain n a is abstract_frag a, and for an
   abstract member of dimension n it is a combination of C_n *)
let ABSTRACT_CHAIN_PARTS = prove
 (`(!n a. chain_of (abstract_chain n a) = abstract_frag a) /\
   (!X n a. abstract_member X n a
            ==> combination_in (complex_member (chains X)) n
                  (abstract_chain n a))`,
  CONJ_TAC THEN REPEAT GEN_TAC THENL
   [STRUCT_CASES_TAC(SPEC `a:abstract_simplex` ABSM_CASES) THEN
    REWRITE_TAC[abstract_chain; abstract_frag] THEN COND_CASES_TAC THEN
    REWRITE_TAC[COMBINATION_ZERO] THEN
    MP_TAC(ISPECL [`\n:int g:generator. T`; `n:int`; `Gmsm y`]
      COMBINATION_GENERATOR) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  STRUCT_CASES_TAC(SPEC `a:abstract_simplex` ABSM_CASES) THEN
  STRUCT_CASES_TAC(SPEC `d:degeneracy` DGOP_CASES) THEN
  REWRITE_TAC[abstract_chain; ABSTRACT_MEMBER_ABSM;
    degeneracy_is_identity] THEN
  COND_CASES_TAC THEN REWRITE_TAC[COMBINATION_ZERO] THEN
  ASM_REWRITE_TAC[degeneracy_length; list_length; LENGTH;
    INT_SUB_RZERO] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`complex_member (chains X)`; `n:int`; `Gmsm y`]
    COMBINATION_GENERATOR) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[CHAINS_MEMBER]; SIMP_TAC[]]);;

(* c (abstract_chain k a - abstract_chain k b) for abstract members a, b
   of dimension k is a combination of C_k with the chain
   c (abstract_frag a - abstract_frag b) *)
let ABSTRACT_CHAIN_SCALE_SUBTRACT = prove
 (`!X k c a b.
     abstract_member X k a /\ abstract_member X k b
     ==> combination_in (complex_member (chains X)) k
           (scale_combination c (subtract_combinations
              (abstract_chain k a) (abstract_chain k b))) /\
         chain_of (scale_combination c (subtract_combinations
              (abstract_chain k a) (abstract_chain k b))) =
         frag_cmul c (frag_sub (abstract_frag a) (abstract_frag b))`,
  MESON_TAC[ABSTRACT_CHAIN_PARTS; COMBINATION_SCALE;
    COMBINATION_SUBTRACT]);;

(* the value of the twisting perturbation on a generator Gmsm (Crpr u v)
   of C_n(B x G): a combination of C_(n-1), with the chain
   (-1)^n (pair_frag (d_n u) (tau_n(u) * d_n v) - pair_frag (d_n u)
   (d_n v)) for n >= 1, and 0 for n = 0 *)
let TWISTING_PERTURBATION_VALUE = prove
 (`!B G tau n u v.
     valid_twisting_operator (Twist B G tau) /\
     simplicial_member (product_set B (group_simplicial_set G)) n
       (Crpr u v)
     ==> combination_in
           (complex_member (chains (product_set B
             (group_simplicial_set G))))
           (n - &1)
           (apply_map_generator (twisting_perturbation (Twist B G tau)
              (chains (product_set B (group_simplicial_set G)))) n
              (Gmsm (Crpr u v))) /\
         chain_of
           (apply_map_generator (twisting_perturbation (Twist B G tau)
              (chains (product_set B (group_simplicial_set G)))) n
              (Gmsm (Crpr u v))) =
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
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[valid_twisting_operator]
      (CONJUNCT1 th)) THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[PRODUCT_SET_PARTS;
      injectivity "simplex"] (CONJUNCT2 th))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    (fun th -> CONJ (CONJUNCT1 th) (CONJUNCT1 (CONJUNCT2 th))) o
    MATCH_MP VALID_SIMPLICIAL_GROUP_LAWS) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check
    (is_var o rhs o concl)))
  THEN
  SUBGOAL_THEN `&0 <= n` ASSUME_TAC THENL
   [ASM_MESON_TAC[ABSTRACT_MEMBER_DIMENSION]; ALL_TAC] THEN
  ASM_CASES_TAC `n = &0` THENL
   [STRUCT_CASES_TAC(SPEC `u:abstract_simplex` ABSM_CASES) THEN
    ASM_REWRITE_TAC[twisting_perturbation; map_on_generators;
      apply_map_generator; LET_DEF; LET_END_DEF] THEN
    CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
    REWRITE_TAC[COMBINATION_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= n` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `abstract_member B (n - &1) (abstract_face B n n u) /\
    abstract_member (group_simplicial_set G) (n - &1)
      (abstract_face (group_simplicial_set G) n n v) /\
    abstract_member (group_simplicial_set G) (n - &1)
      (twist (Twist B G tau) n u)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ABSTRACT_FACE_AS_ACTION; TWIST_MEMBER;
      INT_LE_REFL; INT_ARITH `&1 <= n ==> &0 <= n`];
    ALL_TAC] THEN
  X_CHOOSE_THEN `d:degeneracy` (X_CHOOSE_THEN `z:simplex`
    SUBST_ALL_TAC) (SPEC `u:abstract_simplex` ABSM_CASES) THEN
  ASM_REWRITE_TAC[twisting_perturbation; map_on_generators;
    apply_map_generator; twisting_base; twisting_group; LET_DEF;
    LET_END_DEF] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN REWRITE_TAC[] THEN
  COND_CASES_TAC THENL
   [SUBGOAL_THEN `twist (Twist B G tau) n (Absm d z) =
                  simplicial_unit G (n - &1)` SUBST1_TAC THENL
     [REWRITE_TAC[twist] THEN CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`G:simplicial_group`; `n - &1`;
      `abstract_face (group_simplicial_set G) n n v`]
      SIMPLICIAL_GROUP_UNIT_INVERSE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[COMBINATION_ZERO] THEN CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  REWRITE_TAC[TWISTED_PRODUCT_PARTS] THEN
  SUBGOAL_THEN
   `abstract_member (product_set B (group_simplicial_set G)) (n - &1)
      (product_simplex (abstract_face B n n (Absm d z))
         (simplicial_product G (n - &1) (twist (Twist B G tau) n
            (Absm d z)) (abstract_face (group_simplicial_set G) n n v)))
    /\
    abstract_member (product_set B (group_simplicial_set G)) (n - &1)
      (product_simplex (abstract_face B n n (Absm d z))
         (abstract_face (group_simplicial_set G) n n v))`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRODUCT_SIMPLEX_FACE]; ALL_TAC] THEN
  REWRITE_TAC[pair_frag] THEN
  MATCH_MP_TAC ABSTRACT_CHAIN_SCALE_SUBTRACT THEN ASM_REWRITE_TAC[]);;

(* the twisting perturbation is the map given on generators by its own
   values *)
let TWISTING_PERTURBATION_ON_GENERATORS = prove
 (`!t c. twisting_perturbation t c =
         map_on_generators c c (-- &1)
           (apply_map_generator (twisting_perturbation t c))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[twisting_perturbation; map_on_generators; LET_DEF;
    LET_END_DEF] THEN
  REWRITE_TAC[prove
   (`!s t k f. apply_map_generator (Mrph s t k (On_generators f)) = f`,
    REWRITE_TAC[FUN_EQ_THM; APPLY_MAP_ACTION])]);;

(* ------------------------------------------------------------------------- *)

(* the last face d_n of an abstract member Absm (Dgop K) x of dimension
   n >= 1 with n - 1 not in K has a smaller essential dimension:
   d_n (Absm K x) = x . (pi_K o delta^n) = (d_m x) . pi_K^- for the
   dimension m of x *)
let ESSENTIAL_DIMENSION_LAST_FACE = prove
 (`!X n k x.
     valid_simplicial_set X /\ abstract_member X n (Absm (Dgop k) x) /\
     &1 <= n /\ ~MEM (n - &1) k
     ==> essential_dimension (n - &1) (abstract_face X n n (Absm
       (Dgop k) x))
         <= essential_dimension n (Absm (Dgop k) x) - &1`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ABSTRACT_MEMBER_ABSM; essential_dimension;
    degeneracy_length] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`n:int`; `k:int list`] DEGENERACY_SURJECTION_STEP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`n:int`; `k:int list`] DEGENERACY_SURJECTION) THEN
  ASM_SIMP_TAC[INT_ARITH `&1 <= n ==> &0 <= n`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`n - &1`; `k:int list`] DEGENERACY_SURJECTION) THEN
  ASM_SIMP_TAC[INT_ARITH `&1 <= n ==> &0 <= n - &1`] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MONOTONE_LIST_NONEMPTY o check
    (can (term_match [] `monotone_list (n - &1 - l) r`) o concl)) THEN
  STRIP_TAC THEN
  ABBREV_TAC `m = n - list_length (k:int list)` THEN
  ABBREV_TAC `rho = degeneracy_surjection n (Dgop k)` THEN
  SUBGOAL_THEN `&1 <= m /\ n - &1 - list_length (k:int list) = m - &1`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "m" THEN ASM_ARITH_TAC; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME
    `n - &1 - list_length (k:int list) = m - &1`]) THEN
  SUBGOAL_THEN `abstract_member X m (Absm (Dgop []) x)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ABSTRACT_MEMBER_ABSM; degeneracy_valid;
      decreasing_nonnegative; degeneracy_length; list_length; LENGTH;
      INT_SUB_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `Absm (Dgop k) x = degenerate (Dgop k) (Absm
    (Dgop []) x)`
  SUBST1_TAC THENL
   [REWRITE_TAC[degenerate] THEN
    ASM_MESON_TAC[COMPOSE_DEGENERACIES_RIGHT_IDENTITY;
      INT_ARITH `&1 <= n ==> &0 <= n`];
    ALL_TAC] THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `Dgop k`;
    `Absm (Dgop []) x`; `n:int`] ABSTRACT_FACE_DEGENERATE_ACTION) THEN
  ASM_REWRITE_TAC[degeneracy_length; INT_LE_REFL] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPECL [`m:int`; `n:int`; `rho:int list`] ENDS_WITH_STEP_FACES)
  THEN ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  MP_TAC(SPECL [`m:int`; `m:int`] FACE_MONOTONE_FACTS) THEN
  ASM_REWRITE_TAC[INT_LE_REFL] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`X:simplicial_set`; `m:int`; `Absm (Dgop []) x`;
    `face_monotone m m`; `BUTLAST (rho:int list)`] ACTION_COMPOSE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(SPECL [`X:simplicial_set`; `m:int`; `Absm (Dgop []) x`;
    `m:int`] ABSTRACT_FACE_AS_ACTION) THEN
  ASM_REWRITE_TAC[INT_LE_REFL] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) ASSUME_TAC) THEN
  MP_TAC(SPECL [`X:simplicial_set`; `m - &1`;
    `abstract_face X m m (Absm (Dgop []) x)`; `BUTLAST (rho:int list)`]
    ESSENTIAL_DIMENSION_ACTION) THEN
  MP_TAC(SPECL [`X:simplicial_set`; `m - &1`;
    `abstract_face X m m (Absm (Dgop []) x)`]
    ESSENTIAL_DIMENSION_RANGE) THEN
  ASM_REWRITE_TAC[INT_ARITH `(n - &1 + &1) - &1 = n - &1`] THEN
  INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Lemma "The twisting perturbation".                                        *)
(* ------------------------------------------------------------------------- *)

(* (a) the twisting perturbation is a valid map of degree -1 on the chains
   of the product *)
let VALID_TWISTING_PERTURBATION_MAP = prove
 (`!B G tau.
     valid_twisting_operator (Twist B G tau)
     ==> valid_map (twisting_perturbation (Twist B G tau)
                      (chains (product_set B (group_simplicial_set G))))
                        /\
         map_degree (twisting_perturbation (Twist B G tau)
                       (chains (product_set B
                         (group_simplicial_set G)))) =
         -- &1 /\
         map_source (twisting_perturbation (Twist B G tau)
                       (chains (product_set B
                         (group_simplicial_set G)))) =
         chains (product_set B (group_simplicial_set G)) /\
         map_target (twisting_perturbation (Twist B G tau)
                       (chains (product_set B
                         (group_simplicial_set G)))) =
         chains (product_set B (group_simplicial_set G))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[TWISTING_PERTURBATION_ON_GENERATORS] THEN
  REWRITE_TAC[MAP_ON_GENERATORS_PARTS] THEN
  MATCH_MP_TAC VALID_MAP_ON_GENERATORS THEN
  REWRITE_TAC[CHAINS_MEMBER] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[INT_ARITH `n + -- &1 = n - &1`] THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[PRODUCT_SET_PARTS]) THEN
  STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check
    (is_var o lhs o concl))) THEN
  MP_TAC(SPECL [`B:simplicial_set`; `G:simplicial_group`;
    `tau:int->simplex->abstract_simplex`; `n:int`; `u:abstract_simplex`;
    `v:abstract_simplex`] TWISTING_PERTURBATION_VALUE) THEN
  ASM_SIMP_TAC[]);;

(* (b) its value on a generator *)
let TWISTING_PERTURBATION_GENERATOR = prove
 (`!B G tau n u v.
     valid_twisting_operator (Twist B G tau) /\
     simplicial_member (product_set B (group_simplicial_set G)) n
       (Crpr u v)
     ==> map_frag (twisting_perturbation (Twist B G tau)
                     (chains (product_set B
                       (group_simplicial_set G)))) n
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
  REWRITE_TAC[map_frag; FRAG_EXTEND_OF] THEN
  MESON_TAC[TWISTING_PERTURBATION_VALUE]);;

(* (c) the differential of the chains of the twisted product is that of
   the product plus the twisting perturbation *)
let TWISTING_PERTURBATION_DIFFERENTIAL = prove
 (`!B G tau n x.
     valid_twisting_operator (Twist B G tau) /\
     complex_member (chains (product_set B
       (group_simplicial_set G))) n x
     ==> chain_of (differential (chains (twisted_product
       (Twist B G tau)))
                     n x) =
         frag_add
           (chain_of (differential
              (chains (product_set B (group_simplicial_set G))) n x))
           (chain_of (apply_map_generator
              (twisting_perturbation (Twist B G tau)
                 (chains (product_set B (group_simplicial_set
                   G)))) n x))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CHAINS_MEMBER] THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[PRODUCT_SET_PARTS] o check
    (can (term_match [] `simplicial_member (product_set X Y) n s`) o
     concl)) THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
  SUBGOAL_THEN `valid_simplicial_set (twisted_product (Twist
    B G tau)) /\
                valid_simplicial_set (product_set B
                  (group_simplicial_set G))`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[VALID_TWISTED_PRODUCT; VALID_PRODUCT_SET;
      VALID_SIMPLICIAL_GROUP_LAWS; valid_twisting_operator];
    ALL_TAC] THEN
  SUBGOAL_THEN `simplicial_member (twisted_product (Twist B G tau)) n
                  (Crpr u v)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[TWISTED_PRODUCT_PARTS]; ALL_TAC] THEN
  MP_TAC(SPECL [`B:simplicial_set`; `G:simplicial_group`;
    `tau:int->simplex->abstract_simplex`; `n:int`; `u:abstract_simplex`;
    `v:abstract_simplex`] TWISTING_PERTURBATION_VALUE) THEN
  ASM_SIMP_TAC[CHAINS_DIFFERENTIAL] THEN DISCH_THEN(K ALL_TAC) THEN
  SUBGOAL_THEN `&0 <= n` ASSUME_TAC THENL
   [ASM_MESON_TAC[VALID_SIMPLICIAL_SET_ALT]; ALL_TAC] THEN
  REWRITE_TAC[FACE_SUM_ITERATE] THEN
  ASM_CASES_TAC `n = &0` THEN
  ASM_REWRITE_TAC[INT_ARITH `&0 < &1`] THENL
   [CONV_TAC FRAG_MODULE; ALL_TAC] THEN
  ASM_SIMP_TAC[INT_ARITH `&0 <= n /\ ~(n = &0) ==> ~(n < &1)`;
    FRAG_SUM_LAST] THEN
  REWRITE_TAC[ABSTRACT_FACE_NONDEGENERATE; TWISTED_PRODUCT_PARTS;
    PRODUCT_SET_PARTS; pair_frag] THEN
  SUBGOAL_THEN
   `iterate frag_add {i | &0 <= i /\ i <= n - &1}
      (\i. frag_cmul (sign_power i)
             (abstract_frag (face (twisted_product (Twist B G tau)) i n
                (Crpr u v)))) =
    iterate frag_add {i | &0 <= i /\ i <= n - &1}
      (\i. frag_cmul (sign_power i)
             (abstract_frag (product_simplex (abstract_face B i n u)
                (abstract_face (group_simplicial_set G) i n v))))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(MATCH_MP ITERATE_EQ MONOIDAL_FRAG_ADD) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[TWISTED_PRODUCT_PARTS; PRODUCT_SET_PARTS;
      INT_ARITH `i <= n - &1 ==> i < n`];
    CONV_TAC FRAG_MODULE]);;

(* (d) the twisting perturbation lowers the base filtration *)
let TWISTING_PERTURBATION_FILTRATION = prove
 (`!B G tau n k x.
     valid_twisting_operator (Twist B G tau) /\
     x IN group_carrier (FST (complex_of
            (chains (product_set B (group_simplicial_set G)))) n) /\
     x IN base_filtration k n
     ==> map_frag (twisting_perturbation (Twist B G tau)
                     (chains (product_set B
                       (group_simplicial_set G)))) n x
           IN base_filtration (k - &1) (n - &1)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM; SUBSET] THEN STRIP_TAC
  THEN RULE_ASSUM_TAC(REWRITE_RULE[base_filtration; IN_ELIM_THM]) THEN
  ONCE_REWRITE_TAC[MAP_FRAG_ON_GENERATORS] THEN
  MATCH_MP_TAC(last(CONJUNCTS BASE_FILTRATION_CLOSED)) THEN
  X_GEN_TAC `g:generator` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `g:generator`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `g:generator`) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; CHAINS_MEMBER] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[injectivity "generator"] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:abstract_simplex` (X_CHOOSE_THEN
    `v:abstract_simplex` (CONJUNCTS_THEN2 SUBST_ALL_TAC
      ASSUME_TAC))) THEN
  ASM_SIMP_TAC[TWISTING_PERTURBATION_GENERATOR] THEN
  COND_CASES_TAC THEN REWRITE_TAC[BASE_FILTRATION_CLOSED] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[valid_twisting_operator] o
    check (can (term_match [] `valid_twisting_operator
      t`) o concl)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    (fun th -> CONJ (CONJUNCT1 th) (CONJUNCT1 (CONJUNCT2 th))) o
    MATCH_MP VALID_SIMPLICIAL_GROUP_LAWS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[PRODUCT_SET_PARTS;
    injectivity "simplex"] o check
    (can (term_match [] `simplicial_member (product_set X Y) n s`) o
     concl)) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o
    check (fun th -> is_var(rhs(concl th)) && is_var(lhs(concl
      th))))) THEN
  SUBGOAL_THEN `&1 <= n` ASSUME_TAC THENL
   [ASM_MESON_TAC[ABSTRACT_MEMBER_DIMENSION; INT_ARITH
      `&0 <= n /\ ~(n = &0) ==> &1 <= n`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abstract_member B (n - &1) (abstract_face B n n u) /\
    abstract_member (group_simplicial_set G) (n - &1)
      (abstract_face (group_simplicial_set G) n n v) /\
    abstract_member (group_simplicial_set G) (n - &1)
      (twist (Twist B G tau) n u)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ABSTRACT_FACE_AS_ACTION; TWIST_MEMBER;
      INT_LE_REFL; INT_ARITH `&1 <= n ==> &0 <= n`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN base_filtration (k - &1) (n - &1)
        ==> frag_cmul (sign_power n) y IN
            base_filtration (k - &1) (n - &1)`
  MATCH_MP_TAC THENL [SIMP_TAC[BASE_FILTRATION_CLOSED]; ALL_TAC] THEN
  X_CHOOSE_THEN `d:degeneracy` (X_CHOOSE_THEN `z:simplex`
    SUBST_ALL_TAC) (SPEC `u:abstract_simplex` ABSM_CASES) THEN
  X_CHOOSE_THEN `l:int list` SUBST_ALL_TAC
    (SPEC `d:degeneracy` DGOP_CASES) THEN
  ASM_CASES_TAC `MEM (n - &1) (l:int list)` THENL
   [SUBGOAL_THEN `twist (Twist B G tau) n (Absm (Dgop l) z) =
                  simplicial_unit G (n - &1)` SUBST1_TAC THENL
     [REWRITE_TAC[twist] THEN CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
      ASM_REWRITE_TAC[degeneracy_indices];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`G:simplicial_group`; `n - &1`;
      `abstract_face (group_simplicial_set G) n n v`]
      SIMPLICIAL_GROUP_UNIT_INVERSE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[FRAG_MODULE `frag_sub (y:A frag) y = frag_0`;
      BASE_FILTRATION_CLOSED];
    ALL_TAC] THEN
  MP_TAC(SPECL [`B:simplicial_set`; `n:int`; `l:int list`; `z:simplex`]
    ESSENTIAL_DIMENSION_LAST_FACE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `essential_dimension (n - &1)
                  (abstract_face B n n (Absm (Dgop l) z)) <= k - &1`
  ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(MESON[BASE_FILTRATION_CLOSED]
   `!k n x y. x IN base_filtration k n /\ y IN base_filtration k n
              ==> frag_sub x y IN base_filtration k n`) THEN
  CONJ_TAC THEN MATCH_MP_TAC(CONJUNCT1 PAIR_FRAG_FILTRATION) THEN
  MAP_EVERY EXISTS_TAC [`B:simplicial_set`;
    `group_simplicial_set G`] THEN
  ASM_SIMP_TAC[]);;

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
  MATCH_MP_TAC twisting_operator_INDUCT THEN
  MAP_EVERY X_GEN_TAC [`B:simplicial_set`; `G:simplicial_group`;
    `tau:int->simplex->abstract_simplex`] THEN
  DISCH_TAC THEN REWRITE_TAC[twisting_base; twisting_group] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    VALID_TWISTING_PERTURBATION_MAP)
  THEN
  SUBGOAL_THEN
   `valid_simplicial_set B /\
    valid_simplicial_set (group_simplicial_set G) /\
    valid_simplicial_set (product_set B (group_simplicial_set G)) /\
    valid_simplicial_set (twisted_product (Twist B G tau))`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[VALID_TWISTED_PRODUCT; VALID_PRODUCT_SET;
      VALID_SIMPLICIAL_GROUP_LAWS; valid_twisting_operator];
    ALL_TAC] THEN
  MP_TAC(SPECL [`B:simplicial_set`; `group_simplicial_set G`]
    VALID_EILENBERG_ZILBER) THEN
  ASM_REWRITE_TAC[eilenberg_zilber; reduction] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP REDUCTION_CARRIERS) THEN
  ABBREV_TAC `c = chains (product_set B (group_simplicial_set G))` THEN
  ABBREV_TAC `dl = twisting_perturbation (Twist B G tau) c` THEN
  ASM_REWRITE_TAC[valid_perturbation] THEN
  SUBGOAL_THEN `valid_complex c` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN ASM_SIMP_TAC[VALID_CHAINS]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VALID_PERTURBED_COMPLEX THEN ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `ct = chains (twisted_product (Twist B G tau))` THEN
    SUBGOAL_THEN `valid_complex ct` ASSUME_TAC THENL
     [EXPAND_TAC "ct" THEN ASM_SIMP_TAC[VALID_CHAINS]; ALL_TAC] THEN
    SUBGOAL_THEN `complex_member ct = complex_member c` ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["c"; "ct"] THEN
      REWRITE_TAC[FUN_EQ_THM; CHAINS_MEMBER; TWISTED_PRODUCT_PARTS];
      ALL_TAC] THEN
    SUBGOAL_THEN `!n. group_carrier (FST (complex_of ct) n) =
                      group_carrier (FST (complex_of c) n)` ASSUME_TAC
    THENL [ASM_REWRITE_TAC[CARRIER_COMPLEX_OF]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!n x. x IN group_carrier (FST (complex_of c) n)
            ==> SND (complex_of (perturbed_complex c dl)) n x =
                SND (complex_of ct) n x`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`c:chain_complex`; `perturbed_complex c dl`;
        `dl:linear_map`; `n:int`; `x:generator frag`]
        PERTURBED_DIFFERENTIAL) THEN
      MP_TAC(ISPECL [`c:chain_complex`; `ct:chain_complex`;
        `dl:linear_map`; `n:int`; `x:generator frag`]
        PERTURBED_DIFFERENTIAL) THEN
      MP_TAC(SPECL [`B:simplicial_set`; `G:simplicial_group`;
        `tau:int->simplex->abstract_simplex`]
        TWISTING_PERTURBATION_DIFFERENTIAL) THEN
      MP_TAC(SPECL [`c:chain_complex`; `dl:linear_map`]
        PERTURBED_COMPLEX_PARTS) THEN
      ASM_SIMP_TAC[INT_ARITH `n + -- &1 = n - &1`];
      ALL_TAC] THEN
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`ct:chain_complex`; `n:int`; `x:generator frag`]
      COMPLEX_DIFFERENTIAL_CARRIER) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`n:int`; `x:generator`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `?u v. x = Gmsm (Crpr u v) /\ abstract_member B n u /\
                      abstract_member (group_simplicial_set G) n v`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `complex_member c n x` THEN EXPAND_TAC "c" THEN
    REWRITE_TAC[CHAINS_MEMBER; PRODUCT_SET_PARTS] THEN MESON_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  REWRITE_TAC[BOUNDS_AS_FILTRATIONS] THEN
  MP_TAC(SPECL [`B:simplicial_set`; `n:int`; `u:abstract_simplex`]
    ESSENTIAL_DIMENSION_RANGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `m = essential_dimension n u` THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `h = shih_homotopy B (group_simplicial_set G) c` THEN
  SUBGOAL_THEN
   `!i. ITER i (\y. map_frag h (n - &1) (map_frag dl n y))
          (frag_of (Gmsm (Crpr u v))) IN
        group_carrier (FST (complex_of c) n) /\
        ITER i (\y. map_frag h (n - &1) (map_frag dl n y))
          (frag_of (Gmsm (Crpr u v))) IN
        base_filtration (m - &i) n`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN REWRITE_TAC[ITER] THENL
     [ASM_REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM; base_filtration;
        FRAG_SUPPORT_OF; SUBSET; IN_SING] THEN
      REWRITE_TAC[FORALL_UNWIND_THM2; injectivity "generator"] THEN
      CONJ_TAC THENL
       [UNDISCH_TAC `complex_member c n (Gmsm (Crpr u v))` THEN
        REWRITE_TAC[];
        MAP_EVERY EXISTS_TAC [`u:abstract_simplex`;
          `v:abstract_simplex`] THEN
        ASM_REWRITE_TAC[] THEN INT_ARITH_TAC];
      ALL_TAC] THEN
    ABBREV_TAC `y = ITER i (\y. map_frag h (n - &1) (map_frag dl n y))
                      (frag_of (Gmsm (Crpr u v)))` THEN
    FIRST_X_ASSUM STRIP_ASSUME_TAC THEN
    SUBGOAL_THEN
     `map_frag dl n y IN group_carrier (FST (complex_of c) (n - &1)) /\
      map_frag dl n y IN base_filtration (m - &i - &1) (n - &1)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(SPECL [`dl:linear_map`; `n:int`; `y:generator frag`]
          MAP_FRAG_IN_CARRIER) THEN
        ASM_REWRITE_TAC[INT_ARITH `n + -- &1 = n - &1`];
        MP_TAC(SPECL [`B:simplicial_set`; `G:simplicial_group`;
          `tau:int->simplex->abstract_simplex`; `n:int`; `m - &i`;
          `y:generator frag`] TWISTING_PERTURBATION_FILTRATION) THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MP_TAC(SPECL [`B:simplicial_set`; `group_simplicial_set G`;
      `tensor_product (chains B) (chains (group_simplicial_set G))`;
      `m - &i - &1`; `n - &1`; `map_frag dl n y`]
      EILENBERG_ZILBER_FILTRATIONS) THEN
    ASM_REWRITE_TAC[INT_ARITH `n - &1 + &1 = n`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GSYM INT_OF_NUM_SUC;
      INT_ARITH `m - (i + &1) = m - i - &1`] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`n - &1`; `map_frag dl n y`] o
      check (can (term_match [] `!n x. x IN group_carrier
        (FST (complex_of c) n)
          ==> map_frag h n x IN s n`) o concl)) THEN
    ASM_REWRITE_TAC[INT_ARITH `n - &1 + &1 = n`];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `num_of_int (m + &1)`) THEN
  ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_ARITH `&0 <= m ==> &0 <= m + &1`;
    INT_ARITH `m - (m + &1) = -- &1`] THEN
  STRIP_TAC THEN
  MATCH_MP_TAC(CONJUNCT1 FILTRATION_NEGATIVE) THEN
  MAP_EVERY EXISTS_TAC [`B:simplicial_set`; `group_simplicial_set G`;
    `n:int`; `-- &1`] THEN
  ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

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

(* a tensor of two chains of degrees p and q lies in left_filtration p *)
let TENSOR_FRAG_LEFT_FILTRATION = prove
 (`!p q u v. tensor_frag p q u v IN left_filtration p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tensor_frag] THEN
  REPEAT(MATCH_MP_TAC(el 4 (CONJUNCTS LEFT_FILTRATION_CLOSED)) THEN
    GEN_TAC THEN DISCH_TAC THEN BETA_TAC) THEN
  REWRITE_TAC[left_filtration; IN_ELIM_THM; FRAG_SUPPORT_OF;
    IN_SING] THEN
  MESON_TAC[INT_LE_REFL]);;

(* a map that sends the tensor of two generators of degrees p and q into
   left_filtration (p + j) maps the chains of the tensor product in
   left_filtration k into left_filtration (k + j) (Lemma "The
   filtrations"(a) on the generators) *)
let TENSOR_MAP_LEFT_FILTRATION = prove
 (`!c d m n j.
     (!p q a b. p + q = n /\ complex_member c p a /\
                complex_member d q b
                ==> map_frag m n (tensor_frag p q (frag_of a)
                  (frag_of b))
                      IN left_filtration (p + j))
     ==> !k x. x IN group_carrier (FST (complex_of
       (tensor_product c d)) n)
               /\ x IN left_filtration k
               ==> map_frag m n x IN left_filtration (k + j)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM; SUBSET] THEN
    STRIP_TAC THEN
  ONCE_REWRITE_TAC[MAP_FRAG_ON_GENERATORS] THEN
  MATCH_MP_TAC(el 4 (CONJUNCTS LEFT_FILTRATION_CLOSED)) THEN
  X_GEN_TAC `g:generator` THEN DISCH_TAC THEN BETA_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `g:generator` o
    REWRITE_RULE[left_filtration; IN_ELIM_THM]) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `g:generator`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `p:int` (X_CHOOSE_THEN `a:generator`
    (X_CHOOSE_THEN `q:int` (X_CHOOSE_THEN `b:generator`
      (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC))))) THEN
  UNDISCH_TAC `complex_member (tensor_product c d) n
    (Tnpr (Deg p a) (Deg q b))` THEN
  REWRITE_TAC[TENSOR_PRODUCT_CLAUSES] THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM(CONJUNCT1 TENSOR_FRAG_CLAUSES)] THEN
  MATCH_MP_TAC(el 3 (CONJUNCTS LEFT_FILTRATION_CLOSED)) THEN
  EXISTS_TAC `p + j:int` THEN CONJ_TAC THENL
   [ASM_ARITH_TAC; FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* a map that lowers the left filtration by one on the chains of degree
   n of a complex, and is 0 on those in left_filtration (&0), is
   nilpotent on left_filtration (&m): its m + 1-st power is 0 there *)
let LEFT_FILTRATION_ITER = prove
 (`!U c n.
     (!k y. y IN group_carrier (FST (complex_of c) n) /\
            y IN left_filtration k
            ==> U y IN group_carrier (FST (complex_of c) n) /\
                U y IN left_filtration (k - &1)) /\
     (!y. y IN group_carrier (FST (complex_of c) n) /\
          y IN left_filtration (&0)
          ==> U y = frag_0)
     ==> !m y. y IN group_carrier (FST (complex_of c) n) /\
               y IN left_filtration (&m)
               ==> ITER (SUC m) U y = frag_0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[ITER_ALT] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[CONJUNCT2 ITER_ALT] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  SUBGOAL_THEN `&m:int = &(SUC m) - &1` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN INT_ARITH_TAC;
    ASM_MESON_TAC[]]);;

(* the chain of a generator lies in C_n exactly when the generator does *)
let FRAG_OF_CARRIER = prove
 (`!c n g. frag_of g IN group_carrier (FST (complex_of c) n) <=>
           complex_member c n g`,
  REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM; SUBSET; FRAG_SUPPORT_OF;
    IN_SING] THEN
  MESON_TAC[]);;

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
     left = tensor_product (equivalence_left e1) (equivalence_left e2)
       /\
     right = tensor_product (equivalence_right e1)
       (equivalence_right e2) /\
     valid_map dl /\ map_degree dl = -- &1 /\
     complex_member (map_source dl) = complex_member left /\
     complex_member (map_target dl) = complex_member left /\
     (!n k x. x IN group_carrier (FST (complex_of left) n) /\
              x IN left_filtration k
              ==> map_frag dl n x IN left_filtration (k - &2))
     ==> !n x.
           complex_member
             (equivalence_top (tensor_equivalences left right
               e1 e2)) n x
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
                                 (tensor_equivalences left
                                   right e1 e2)))
                                 n y))))
                 (frag_of x) = frag_0`,
  MATCH_MP_TAC equivalence_INDUCT THEN
  MAP_EVERY X_GEN_TAC [`l1:reduction`; `r1:reduction`] THEN
  MATCH_MP_TAC equivalence_INDUCT THEN
  MAP_EVERY X_GEN_TAC [`l2:reduction`; `r2:reduction`] THEN
  MAP_EVERY (fun (r,ns) -> SPEC_TAC(r,r) THEN
                MATCH_MP_TAC reduction_INDUCT THEN
                  MAP_EVERY X_GEN_TAC ns)
   [`r2:reduction`, [`c4:chain_complex`; `d4:chain_complex`;
      `f4:linear_map`; `g4:linear_map`; `h4:linear_map`];
    `l2:reduction`, [`c2:chain_complex`; `d2:chain_complex`;
      `f2:linear_map`; `g2:linear_map`; `h2:linear_map`];
    `r1:reduction`, [`c3:chain_complex`; `d3:chain_complex`;
      `f3:linear_map`; `g3:linear_map`; `h3:linear_map`];
    `l1:reduction`, [`c1:chain_complex`; `d1:chain_complex`;
      `f1:linear_map`; `g1:linear_map`; `h1:linear_map`]] THEN
  MAP_EVERY X_GEN_TAC [`left:chain_complex`; `right:chain_complex`;
    `dl:linear_map`] THEN
  REWRITE_TAC[valid_equivalence; equivalence_left; equivalence_right;
    reduction_top; reduction_bottom] THEN
  STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    let l,r = dest_eq(concl th) in is_var l && is_var r))) THEN
  REPEAT(FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    let l,r = dest_eq(concl th) in
    is_var l && can (term_match [] `tensor_product c d`) r))) THEN
  REWRITE_TAC[tensor_equivalences; tensor_reductions; LET_DEF;
    LET_END_DEF] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  REWRITE_TAC[equivalence_top; left_reduction; right_reduction;
    reduction_top; reduction_f; reduction_g; reduction_h] THEN
  ABBREV_TAC `tp = tensor_product c1 c2` THEN
  ABBREV_TAC `ff = tensor_maps tp left f1 f2` THEN
  ABBREV_TAC `gg = tensor_maps left tp g1 g2` THEN
  ABBREV_TAC `hh = memoize_map (add_maps
    (tensor_maps tp tp h3 (compose_maps g4 f4))
    (tensor_maps tp tp (identity_map c1) h4))` THEN
  MP_TAC(SPECL [`c1:chain_complex`; `d1:chain_complex`; `f1:linear_map`;
    `g1:linear_map`; `h1:linear_map`; `c2:chain_complex`;
    `d2:chain_complex`; `f2:linear_map`; `g2:linear_map`;
    `h2:linear_map`; `tp:chain_complex`; `left:chain_complex`]
    TENSOR_REDUCTION_MAPS) THEN
  ASM_REWRITE_TAC[valid_chain_map] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c1:chain_complex`; `d3:chain_complex`; `f3:linear_map`;
    `g3:linear_map`; `h3:linear_map`; `c2:chain_complex`;
    `d4:chain_complex`; `f4:linear_map`; `g4:linear_map`;
    `h4:linear_map`; `tp:chain_complex`; `right:chain_complex`]
    TENSOR_REDUCTION_MAPS) THEN
  ASM_REWRITE_TAC[valid_chain_map] THEN STRIP_TAC THEN
  (* ff and gg keep the left filtration, hh raises it by one *)
  SUBGOAL_THEN
   `!n k y. y IN group_carrier (FST (complex_of tp) n) /\
            y IN left_filtration k
            ==> map_frag ff n y IN left_filtration k`
    ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    MP_TAC(SPECL [`c1:chain_complex`; `c2:chain_complex`;
      `ff:linear_map`; `n:int`; `&0`] TENSOR_MAP_LEFT_FILTRATION) THEN
    ASM_REWRITE_TAC[INT_ADD_RID] THEN
    ANTS_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[FRAG_OF_CARRIER; TENSOR_FRAG_LEFT_FILTRATION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n k y. y IN group_carrier (FST (complex_of left) n) /\
            y IN left_filtration k
            ==> map_frag gg n y IN left_filtration k`
    ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    MP_TAC(SPECL [`d1:chain_complex`; `d2:chain_complex`;
      `gg:linear_map`; `n:int`; `&0`] TENSOR_MAP_LEFT_FILTRATION) THEN
    ASM_REWRITE_TAC[INT_ADD_RID] THEN
    ANTS_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[FRAG_OF_CARRIER; TENSOR_FRAG_LEFT_FILTRATION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n k y. y IN group_carrier (FST (complex_of tp) n) /\
            y IN left_filtration k
            ==> map_frag hh n y IN left_filtration (k + &1)`
    ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    MP_TAC(SPECL [`c1:chain_complex`; `c2:chain_complex`;
      `hh:linear_map`; `n:int`; `&1`] TENSOR_MAP_LEFT_FILTRATION) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[FRAG_OF_CARRIER] THEN
    MATCH_MP_TAC(MESON[LEFT_FILTRATION_CLOSED]
     `x IN left_filtration k /\ y IN left_filtration k
      ==> frag_add x y:generator frag IN left_filtration k`) THEN
    REWRITE_TAC[TENSOR_FRAG_LEFT_FILTRATION] THEN
    MATCH_MP_TAC(MESON[LEFT_FILTRATION_CLOSED]
     `x IN left_filtration k
      ==> frag_cmul c x:generator frag IN left_filtration k`) THEN
    MATCH_MP_TAC(el 3 (CONJUNCTS LEFT_FILTRATION_CLOSED)) THEN
    EXISTS_TAC `p:int` THEN
    REWRITE_TAC[TENSOR_FRAG_LEFT_FILTRATION] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  (* dl F lowers the left filtration by two *)
  X_GEN_TAC `n:int` THEN
  SUBGOAL_THEN
   `!k y. y IN group_carrier (FST (complex_of tp) n) /\
          y IN left_filtration k
          ==> map_frag dl n (map_frag ff n y) IN
                group_carrier (FST (complex_of left) (n - &1)) /\
              map_frag dl n (map_frag ff n
                y) IN left_filtration (k - &2)`
    ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `map_frag ff n y IN group_carrier
                    (FST (complex_of left) n)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`ff:linear_map`; `n:int`; `y:generator frag`]
        MAP_FRAG_CARRIER) THEN
      ASM_REWRITE_TAC[INT_ADD_RID];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`dl:linear_map`; `left:chain_complex`;
        `left:chain_complex`; `n:int`; `map_frag ff n y`]
        MAP_FRAG_CARRIER_ENDS) THEN
      ASM_REWRITE_TAC[INT_ARITH `n + -- &1 = n - &1`];
      FIRST_X_ASSUM(fun th -> MATCH_MP_TAC th THEN
        CHANGED_TAC(ASM_REWRITE_TAC[]) THEN NO_TAC) ORELSE
      ASM_MESON_TAC[]];
    ALL_TAC] THEN
  (* the generator, its bound and its filtration *)
  X_GEN_TAC `x:generator` THEN DISCH_TAC THEN
  SUBGOAL_THEN `?p q a b. x = Tnpr (Deg p a) (Deg q b)` MP_TAC THENL
   [MATCH_MP_TAC(CONJUNCT1(CONJUNCT2 TENSOR_PRODUCT_CLAUSES)) THEN
    MAP_EVERY EXISTS_TAC [`c1:chain_complex`; `c2:chain_complex`;
      `n:int`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:int` (X_CHOOSE_THEN `q:int`
    (X_CHOOSE_THEN `a:generator` (X_CHOOSE_THEN `b:generator`
      SUBST_ALL_TAC)))) THEN
  REWRITE_TAC[CONJUNCT2 BOUNDS_AS_FILTRATIONS] THEN
  MP_TAC(SPEC `max (&0) p` INT_OF_NUM_EXISTS) THEN
  REWRITE_TAC[INT_ARITH `&0 <= max (&0) p`] THEN
  DISCH_THEN(X_CHOOSE_TAC `m:num`) THEN
  FIRST_ASSUM SUBST1_TAC THEN
  REWRITE_TAC[INT_OF_NUM_ADD; NUM_OF_INT_OF_NUM; INT_POS;
    GSYM ADD1] THEN
  (* U = H G dl F is nilpotent on the filtration *)
  MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP]
    LEFT_FILTRATION_ITER) THEN
  MAP_EVERY EXISTS_TAC [`tp:chain_complex`; `n:int`] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN BETA_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`k:int`; `y:generator frag`] o
      check (fun th -> can (find_term ((=) `dl:linear_map`)) (concl th)
                       && is_forall (concl th) &&
                       length (fst(strip_forall(concl th))) = 2)) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `z = map_frag dl n (map_frag ff n y)` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `map_frag gg (n - &1) z IN group_carrier (FST (complex_of tp)
        (n - &1)) /\
      map_frag gg (n - &1) z IN left_filtration (k - &2)`
      STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(ISPECL [`gg:linear_map`; `n - &1`; `z:generator frag`]
          MAP_FRAG_CARRIER) THEN
        ASM_REWRITE_TAC[INT_ADD_RID];
        ASM_MESON_TAC[]];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`hh:linear_map`; `n - &1`;
        `map_frag gg (n - &1) z`] MAP_FRAG_CARRIER) THEN
      EXPAND_TAC "hh" THEN ASM_REWRITE_TAC[INT_ARITH `n - &1 + &1 = n`];
      SUBGOAL_THEN `k - &1 = (k - &2) + &1` SUBST1_TAC THENL
       [INT_ARITH_TAC; ASM_MESON_TAC[]]];
    REPEAT STRIP_TAC THEN BETA_TAC THEN
    SUBGOAL_THEN `map_frag dl n (map_frag ff n y) = frag_0`
      (fun th -> REWRITE_TAC[th; MAP_FRAG_LINEAR]) THEN
    MATCH_MP_TAC(CONJUNCT2 FILTRATION_NEGATIVE) THEN
    MAP_EVERY EXISTS_TAC [`d1:chain_complex`; `d2:chain_complex`;
      `n - &1`; `-- &2`] THEN
    ASM_REWRITE_TAC[] THEN
    CONV_TAC INT_REDUCE_CONV THEN
    ONCE_REWRITE_TAC[INT_ARITH `-- &2 = &0 - &2`] THEN
    ASM_MESON_TAC[];
    ASM_REWRITE_TAC[FRAG_OF_CARRIER];
    REWRITE_TAC[left_filtration; IN_ELIM_THM; FRAG_SUPPORT_OF;
      IN_SING] THEN
    GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
    MAP_EVERY EXISTS_TAC [`p:int`; `a:generator`; `q:int`;
      `b:generator`] THEN
    REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Helpers for Theorem "IS_SPACE_FIBRATION_TOTAL_SPACE".                     *)
(* ------------------------------------------------------------------------- *)

(* the chains of a valid simplicial set have no generators in negative
   degrees *)
let CHAINS_MEMBER_NONNEG = prove
 (`!X n g. valid_simplicial_set X /\ complex_member (chains X) n g
           ==> &0 <= n`,
  REWRITE_TAC[CHAINS_MEMBER; VALID_SIMPLICIAL_SET_ALT] THEN
  MESON_TAC[]);;

(* the top and the bottom of a valid reduction are valid complexes *)
let VALID_REDUCTION_COMPLEXES = prove
 (`!r. valid_reduction r
       ==> valid_complex (reduction_top r) /\
           valid_complex (reduction_bottom r)`,
  MATCH_MP_TAC reduction_INDUCT THEN
  SIMP_TAC[valid_reduction; reduction_top; reduction_bottom]);;

(* the left and the right complexes of a valid equivalence are valid *)
let VALID_EQUIVALENCE_COMPLEXES = prove
 (`!e. valid_equivalence e
       ==> valid_complex (equivalence_left e) /\
           valid_complex (equivalence_right e)`,
  MATCH_MP_TAC equivalence_INDUCT THEN
  SIMP_TAC[valid_equivalence; equivalence_left; equivalence_right;
    VALID_REDUCTION_COMPLEXES]);;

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
     space_simplicial_set sg = group_simplicial_set (twisting_group t)
       /\
     (!a. abstract_member (twisting_base t) (&1) a
          ==> twist t (&1) a = simplicial_unit (twisting_group t) (&0))
     ==> is_space (fibration_total_space t sb sg) /\
         space_simplicial_set (fibration_total_space t sb sg) =
         twisted_product t`,
  GEN_TAC THEN
  MATCH_MP_TAC space_INDUCT THEN X_GEN_TAC `X:simplicial_set` THEN
  MATCH_MP_TAC effective_homology_INDUCT THEN
  MAP_EVERY X_GEN_TAC [`e1:equivalence`;
    `b1:effective_chain_complex`] THEN
  MATCH_MP_TAC space_INDUCT THEN X_GEN_TAC `Y:simplicial_set` THEN
  MATCH_MP_TAC effective_homology_INDUCT THEN
  MAP_EVERY X_GEN_TAC [`e2:equivalence`;
    `b2:effective_chain_complex`] THEN
  REWRITE_TAC[is_space; space_simplicial_set; efhm_complex;
    efhm_effective; valid_efhm] THEN
  STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)))
  THEN
  (* the complex cbcg of the definition is cbf *)
  REWRITE_TAC[fibration_total_space; LET_DEF; LET_END_DEF] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  ASM_REWRITE_TAC[efhm_complex] THEN
  (* Theorem "VALID_TWISTED_EILENBERG_ZILBER" *)
  MP_TAC(SPEC `t:twisting_operator` VALID_TWISTED_EILENBERG_ZILBER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `brown:reduction` (X_CHOOSE_THEN
    `dl:linear_map` STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  REWRITE_TAC[PAIR_EQ; injectivity "perturbation"] THEN
  CONV_TAC(TOP_DEPTH_CONV UNWIND_CONV) THEN
  REWRITE_TAC[EXISTS_UNIQUE_REFL; SELECT_REFL] THEN
  REWRITE_TAC[space_simplicial_set; is_space] THEN
  (* Theorem "Product simplices are a twisted simplicial set" *)
  ASM_SIMP_TAC[VALID_TWISTED_PRODUCT] THEN
  ABBREV_TAC `cbf = tensor_product (chains (twisting_base t))
    (chains (group_simplicial_set (twisting_group t)))` THEN
  ABBREV_TAC `ebeg = effective_tensor_product b1 b2` THEN
  SUBGOAL_THEN `valid_complex cbf` ASSUME_TAC THENL
   [EXPAND_TAC "cbf" THEN MATCH_MP_TAC VALID_TENSOR_PRODUCT THEN
    ASM_SIMP_TAC[VALID_CHAINS];
    ALL_TAC] THEN
  (* Theorem "Tensor products" (e): ebeg and tensor *)
  MP_TAC(SPECL [`b1:effective_chain_complex`;
    `b2:effective_chain_complex`] VALID_EFFECTIVE_TENSOR_PRODUCT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM)) THEN
  MP_TAC(SPECL [`cbf:chain_complex`; `effective_complex ebeg`;
    `e1:equivalence`; `e2:equivalence`] VALID_TENSOR_EQUIVALENCES) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `tensor = tensor_equivalences cbf (effective_complex ebeg)
    e1 e2` THEN
  STRIP_TAC THEN
  (* Lemma "The bound of a perturbed tensor product" *)
  MP_TAC(SPECL [`e1:equivalence`; `e2:equivalence`; `cbf:chain_complex`;
    `effective_complex ebeg`; `dl:linear_map`]
    TENSOR_LEFT_DEGREE_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[CHAINS_MEMBER_NONNEG]; DISCH_TAC] THEN
  (* the new left complex, the bottom of brown *)
  MP_TAC(SPECL [`cbf:chain_complex`; `dl:linear_map`]
    PERTURBED_COMPLEX_PARTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `valid_complex (perturbed_complex cbf dl)` ASSUME_TAC
  THENL [ASM_MESON_TAC[VALID_REDUCTION_COMPLEXES]; ALL_TAC] THEN
  (* Theorem "Other perturbation lemmas" (d) *)
  MP_TAC(SPECL [`tensor:equivalence`; `dl:linear_map`;
    `left_degree_bound`; `perturbed_complex cbf dl`;
    `left_degree_bound`; `left_degree_bound`]
    VALID_PERTURB_EQUIVALENCE_WITH_LEFT) THEN
  ASM_SIMP_TAC[] THEN
  ABBREV_TAC `perturbed = perturb_equivalence_with_left tensor
    (Pert dl left_degree_bound) (perturbed_complex cbf dl)
    left_degree_bound left_degree_bound` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `dl':linear_map` STRIP_ASSUME_TAC))) THEN
  (* the right complex: valid, with the members of the complex of ebeg *)
  SUBGOAL_THEN `valid_complex (equivalence_right perturbed) /\
    complex_member (equivalence_right perturbed) =
    complex_member (effective_complex ebeg)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[VALID_EQUIVALENCE_COMPLEXES; PERTURBED_COMPLEX_PARTS];
    ALL_TAC] THEN
  (* Lemma "The group complex of a valid complex" *)
  SUBGOAL_THEN `valid_effective (effective_chain_complex
    (equivalence_right perturbed) (basis ebeg))` ASSUME_TAC THENL
   [MATCH_MP_TAC VALID_EFFECTIVE_CHAIN_COMPLEX THEN
    ASM_MESON_TAC[VALID_EFFECTIVE_ALT];
    ALL_TAC] THEN
  (* Theorem "Bicones": reduction_then_efhm *)
  MP_TAC(SPECL [`brown:reduction`; `Efhm perturbed
    (effective_chain_complex (equivalence_right perturbed)
      (basis ebeg))`] VALID_REDUCTION_THEN_EFHM) THEN
  ASM_REWRITE_TAC[valid_efhm; efhm_complex; effective_chain_complex;
    effective_complex] THEN
  REWRITE_TAC[GSYM effective_chain_complex] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  (* the generators of the effective complex are those of ebeg *)
  REWRITE_TAC[reduction_then_efhm] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  ASM_REWRITE_TAC[efhm_effective; effective_chain_complex;
    effective_complex; PERTURBED_COMPLEX_PARTS] THEN
  SUBST1_TAC(SYM(ASSUME `tensor_product (effective_complex b1)
    (effective_complex b2) = effective_complex ebeg`)) THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MP_TAC th THEN STRIP_ASSUME_TAC(MATCH_MP
    (CONJUNCT1(CONJUNCT2 TENSOR_PRODUCT_CLAUSES)) th)) THEN
  FIRST_X_ASSUM SUBST1_TAC THEN
  REWRITE_TAC[TENSOR_PRODUCT_CLAUSES] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC INT_LE_ADD THEN ASM_MESON_TAC[]);;
