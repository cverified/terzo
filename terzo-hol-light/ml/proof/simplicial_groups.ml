(* ========================================================================= *)
(* Simplicial groups and twisting operators (blueprint, section "M6",       *)
(* subsections "Simplicial groups" and "Twisting operators").                *)
(* ========================================================================= *)

needs "proof/monotone.ml";;
needs "port/simplicial_groups.ml";;

(* ------------------------------------------------------------------------- *)
(* Definition "Valid simplicial groups".                                     *)
(* ------------------------------------------------------------------------- *)

(* the comment of simplicial_group, made precise: the abstract simplices
   of each dimension are closed under the product and the inverse; the
   product is associative, with the degenerate base point as a left unit
   and iv as a left inverse; and the faces and the degeneracies are
   homomorphisms *)
let valid_simplicial_group = new_recursive_definition
  simplicial_group_RECURSION
  `valid_simplicial_group (Smgr X pr iv) <=>
     valid_simplicial_set X /\
     (!n a b. abstract_member X n a /\ abstract_member X n b
              ==> abstract_member X n (pr n a b)) /\
     (!n a. abstract_member X n a ==> abstract_member X n (iv n a)) /\
     (!n a b c. abstract_member X n a /\ abstract_member X n b /\
                abstract_member X n c
                ==> pr n (pr n a b) c = pr n a (pr n b c)) /\
     (!n a. abstract_member X n a
            ==> pr n (degenerate_base_point X n) a = a /\
                pr n (iv n a) a = degenerate_base_point X n) /\
     (!n a b i. abstract_member X n a /\ abstract_member X n b /\
                &1 <= n /\ &0 <= i /\ i <= n
                ==> abstract_face X i n (pr n a b) =
                    pr (n - &1) (abstract_face X i n a)
                      (abstract_face X i n b)) /\
     (!n a b j. abstract_member X n a /\ abstract_member X n b /\
                &0 <= j /\ j <= n
                ==> degenerate_once j (pr n a b) =
                    pr (n + &1) (degenerate_once j a)
                      (degenerate_once j b))`;;

(* the comment of abelian_simplicial_group: a valid simplicial group
   whose product is commutative *)
let valid_abelian_simplicial_group = new_recursive_definition
  abelian_simplicial_group_RECURSION
  `valid_abelian_simplicial_group (Sab G) <=>
     valid_simplicial_group G /\
     (!n a b. abstract_member (group_simplicial_set G) n a /\
              abstract_member (group_simplicial_set G) n b
              ==> simplicial_product G n a b =
                  simplicial_product G n b a)`;;

(* ------------------------------------------------------------------------- *)
(* Lemma "The action on a simplicial group".                                 *)
(* ------------------------------------------------------------------------- *)

(* (a) the unit is a member, it is also a right unit, iv is also a right
   inverse, left inverses are unique, and an idempotent is the unit *)
let SIMPLICIAL_GROUP_UNIT_INVERSE = prove
 (`!G n a.
     valid_simplicial_group G /\
     abstract_member (group_simplicial_set G) n a
     ==> abstract_member (group_simplicial_set G) n (simplicial_unit G n) /\
         simplicial_product G n (simplicial_unit G n) a = a /\
         simplicial_product G n (simplicial_inverse G n a) a =
         simplicial_unit G n /\
         simplicial_product G n a (simplicial_unit G n) = a /\
         simplicial_product G n a (simplicial_inverse G n a) =
         simplicial_unit G n /\
         (!b. abstract_member (group_simplicial_set G) n b /\
              simplicial_product G n b a = simplicial_unit G n
              ==> b = simplicial_inverse G n a) /\
         (simplicial_product G n a a = a ==> a = simplicial_unit G n)`,
  HOLE_TAC);;

(* (b) monotone lists act by homomorphisms *)
let SIMPLICIAL_GROUP_ACTION = prove
 (`!G n a b mu.
     valid_simplicial_group G /\
     abstract_member (group_simplicial_set G) n a /\
     abstract_member (group_simplicial_set G) n b /\
     monotone_list n mu
     ==> abstract_action (group_simplicial_set G) n
           (simplicial_product G n a b) mu =
         simplicial_product G (list_length mu - &1)
           (abstract_action (group_simplicial_set G) n a mu)
           (abstract_action (group_simplicial_set G) n b mu) /\
         abstract_action (group_simplicial_set G) n
           (simplicial_unit G n) mu =
         simplicial_unit G (list_length mu - &1) /\
         abstract_action (group_simplicial_set G) n
           (simplicial_inverse G n a) mu =
         simplicial_inverse G (list_length mu - &1)
           (abstract_action (group_simplicial_set G) n a mu)`,
  HOLE_TAC);;

(* (c) the faces and the degeneracies preserve products, units and
   inverses *)
let SIMPLICIAL_GROUP_FACES_DEGENERACIES = prove
 (`!G n a b.
     valid_simplicial_group G /\
     abstract_member (group_simplicial_set G) n a /\
     abstract_member (group_simplicial_set G) n b
     ==> (!i. &1 <= n /\ &0 <= i /\ i <= n
              ==> abstract_face (group_simplicial_set G) i n
                    (simplicial_product G n a b) =
                  simplicial_product G (n - &1)
                    (abstract_face (group_simplicial_set G) i n a)
                    (abstract_face (group_simplicial_set G) i n b) /\
                  abstract_face (group_simplicial_set G) i n
                    (simplicial_unit G n) =
                  simplicial_unit G (n - &1) /\
                  abstract_face (group_simplicial_set G) i n
                    (simplicial_inverse G n a) =
                  simplicial_inverse G (n - &1)
                    (abstract_face (group_simplicial_set G) i n a)) /\
         (!m j. degeneracy_valid m j /\ m - degeneracy_length j = n
                ==> degenerate j (simplicial_product G n a b) =
                    simplicial_product G m (degenerate j a)
                      (degenerate j b) /\
                    degenerate j (simplicial_unit G n) =
                    simplicial_unit G m /\
                    degenerate j (simplicial_inverse G n a) =
                    simplicial_inverse G m (degenerate j a))`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Definition "Valid twisting operators".                                    *)
(* ------------------------------------------------------------------------- *)

(* the comment of twisting_operator, made precise: tau of a
   non-degenerate n-simplex of B (n >= 1) is an abstract (n-1)-simplex
   of the group, d_i tau x = tau d_i x for i <= n - 2, and
   d_(n-1) tau x = (tau d_n x)^-1 . tau d_(n-1) x.  (That tau of the
   degenerate base point is the unit holds by the definition of twist) *)
let valid_twisting_operator = new_recursive_definition
  twisting_operator_RECURSION
  `valid_twisting_operator (Twist B G tau) <=>
     valid_simplicial_set B /\ valid_simplicial_group G /\
     (!n x. simplicial_member B n x /\ &1 <= n
            ==> abstract_member (group_simplicial_set G) (n - &1)
                  (tau n x)) /\
     (!n x i. simplicial_member B n x /\ &2 <= n /\
              &0 <= i /\ i <= n - &2
              ==> abstract_face (group_simplicial_set G) i (n - &1)
                    (tau n x) =
                  twist (Twist B G tau) (n - &1) (face B i n x)) /\
     (!n x. simplicial_member B n x /\ &2 <= n
            ==> abstract_face (group_simplicial_set G) (n - &1) (n - &1)
                  (tau n x) =
                simplicial_product G (n - &2)
                  (simplicial_inverse G (n - &2)
                     (twist (Twist B G tau) (n - &1) (face B n n x)))
                  (twist (Twist B G tau) (n - &1)
                     (face B (n - &1) n x)))`;;

(* ------------------------------------------------------------------------- *)
(* Definition "Lists that end with a step".                                  *)
(* ------------------------------------------------------------------------- *)

(* rho : [n] -> [m] (n >= 1) ends with a step: rho(n) = m and
   rho(n - 1) = m - 1; its front is BUTLAST rho *)
let ends_with_step = new_definition
  `ends_with_step m (rho:int list) <=>
     2 <= LENGTH rho /\ LAST rho = m /\ EL (LENGTH rho - 2) rho = m - &1`;;

(* ------------------------------------------------------------------------- *)
(* Helpers for Lemma "Lists that end with a step".                           *)
(* ------------------------------------------------------------------------- *)

(* the length and the elements of BUTLAST *)
let BUTLAST_EL = prove
 (`!l:A list.
     ~(l = [])
     ==> LENGTH (BUTLAST l) = LENGTH l - 1 /\
         !i. i < LENGTH l - 1 ==> EL i (BUTLAST l) = EL i l`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP APPEND_BUTLAST_LAST) THEN
  SPEC_TAC(`LAST (l:A list)`,`x:A`) THEN GEN_TAC THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[BUTLAST_APPEND; NOT_CONS_NIL; BUTLAST_CLAUSES;
    APPEND_NIL; LENGTH_APPEND; LENGTH; ADD_SUB;
    ARITH_RULE `SUC 0 = 1`] THEN
  SIMP_TAC[EL_APPEND]);;

(* the length and the elements of BUTLAST, with the positions in :int *)
let BUTLAST_INT = prove
 (`!l:A list.
     ~(l = [])
     ==> list_length (BUTLAST l) = list_length l - &1 /\
         !i. &0 <= i /\ i < list_length l - &1
             ==> list_nth (BUTLAST l) i = list_nth l i`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BUTLAST_EL) THEN
  SUBGOAL_THEN `1 <= LENGTH (l:A list)` ASSUME_TAC THENL
   [ASM_MESON_TAC[LENGTH_EQ_NIL; ARITH_RULE `1 <= n <=> ~(n = 0)`];
    ALL_TAC] THEN
  ASM_SIMP_TAC[list_length; GSYM INT_OF_NUM_SUB] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_EXISTS] THEN
  REWRITE_TAC[IMP_CONJ; LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[LIST_NTH_OF_NUM; INT_OF_NUM_LT; INT_OF_NUM_SUB]);;

(* every element of BUTLAST l is an element of l *)
let MEM_BUTLAST = prove
 (`!(l:A list) x. MEM x (BUTLAST l) ==> MEM x l`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `l:A list = []` THEN
  ASM_REWRITE_TAC[BUTLAST; MEM] THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV)
    [SYM(MATCH_MP APPEND_BUTLAST_LAST th)]) THEN
  SIMP_TAC[MEM_APPEND]);;

(* BUTLAST commutes with MAP *)
let BUTLAST_MAP = prove
 (`!(f:A->B) l. BUTLAST (MAP f l) = MAP f (BUTLAST l)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[BUTLAST; MAP] THEN
  REWRITE_TAC[MAP_EQ_NIL] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[MAP]);;

(* BUTLAST of a list_init of length m + 1 *)
let BUTLAST_LIST_INIT = prove
 (`!m (f:int->A).
     &0 <= m ==> BUTLAST (list_init (m + &1) f) = list_init m f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_EXISTS] THEN
  STRIP_TAC THEN
  ASM_REWRITE_TAC[INT_OF_NUM_ADD; LIST_INIT_OF_NUM; GSYM ADD1;
    list_init_num; BUTLAST_APPEND; BUTLAST_CLAUSES; NOT_CONS_NIL;
    APPEND_NIL]);;

(* ends_with_step with the positions in :int *)
let ENDS_WITH_STEP_INT = prove
 (`!m rho.
     ends_with_step m rho <=>
     &2 <= list_length rho /\
     list_nth rho (list_length rho - &1) = m /\
     list_nth rho (list_length rho - &2) = m - &1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ends_with_step; list_length] THEN
  ASM_CASES_TAC `2 <= LENGTH (rho:int list)` THEN
  ASM_REWRITE_TAC[INT_OF_NUM_LE] THEN
  SUBGOAL_THEN `~(rho:int list = [])` ASSUME_TAC THENL
   [ASM_MESON_TAC[LENGTH; ARITH_RULE `~(2 <= 0)`]; ALL_TAC] THEN
  ASM_SIMP_TAC[LAST_EL; INT_OF_NUM_SUB; ARITH_RULE
    `2 <= n ==> 1 <= n`; list_nth; NUM_OF_INT_OF_NUM]);;

(* repeats_at at a position given in :int *)
let REPEATS_AT_NUM_OF_INT = prove
 (`!(l:int list) t.
     &0 <= t
     ==> (repeats_at l (num_of_int t) <=>
          t + &1 < list_length l
            /\ list_nth l t = list_nth l (t + &1))`,
  SIMP_TAC[REPEATS_AT_INT; INT_OF_NUM_OF_INT]);;

(* ------------------------------------------------------------------------- *)
(* Lemma "Lists that end with a step".                                       *)
(* ------------------------------------------------------------------------- *)

(* (a) the front of a list that ends with a step *)
let ENDS_WITH_STEP_FRONT = prove
 (`!m rho.
     monotone_list m rho /\ ends_with_step m rho
     ==> &1 <= m /\ monotone_list (m - &1) (BUTLAST rho) /\
         LENGTH (BUTLAST rho) = LENGTH rho - 1 /\
         LAST (BUTLAST rho) = m - &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(rho:int list = [])` ASSUME_TAC THENL
   [ASM_MESON_TAC[monotone_list]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BUTLAST_EL) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BUTLAST_INT) THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[ENDS_WITH_STEP_INT]
    (ASSUME `ends_with_step m rho`)) THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[ends_with_step]
    (ASSUME `ends_with_step m rho`)) THEN
  MP_TAC(REWRITE_RULE[MONOTONE_LIST_INT]
    (ASSUME `monotone_list m rho`)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (LABEL_TAC "range") (LABEL_TAC "mono"))) THEN
  SUBGOAL_THEN `&1 <= m` ASSUME_TAC THENL
   [USE_THEN "range" (MP_TAC o SPEC `list_length (rho:int
     list) - &2`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ASM_ARITH_TAC];
    ASM_REWRITE_TAC[]] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[MONOTONE_LIST_INT] THEN REPEAT CONJ_TAC THENL
     [ASM_ARITH_TAC;
      X_GEN_TAC `i:int` THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
      CONJ_TAC THENL
       [USE_THEN "range" (MP_TAC o SPEC `i:int`) THEN
        ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[]];
        USE_THEN "mono" (MP_TAC o SPECL
          [`i:int`; `list_length (rho:int list) - &2`]) THEN
        ANTS_TAC THENL [ASM_ARITH_TAC; ASM_ARITH_TAC]];
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `&0 <= j /\ i < list_length (rho:int list) - &1`
        STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ASM_SIMP_TAC[]] THEN
      USE_THEN "mono" MATCH_MP_TAC THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(BUTLAST rho:int list = [])` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM LENGTH_EQ_NIL] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[LAST_EL; ARITH_RULE `n - 1 - 1 = n - 2`] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `LENGTH (rho:int list) - 2`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC);;

(* (b) composites of lists that end with a step, and of one that ends
   with a step after one that repeats at m - 1 *)
let ENDS_WITH_STEP_COMPOSE = prove
 (`(!k m mu rho.
      monotone_list m rho /\ ends_with_step m rho /\
      monotone_list k mu /\ list_length mu = m + &1 /\
      ends_with_step k mu
      ==> ends_with_step k (compose_monotone mu rho) /\
          BUTLAST (compose_monotone mu rho) =
          compose_monotone (BUTLAST mu) (BUTLAST rho)) /\
   (!k m mu rho.
      monotone_list m rho /\ ends_with_step m rho /\
      monotone_list k mu /\ list_length mu = m + &1 /\
      repeats_at mu (num_of_int (m - &1))
      ==> repeats_at (compose_monotone mu rho) (LENGTH rho - 2))`,
  CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`m:int`; `rho:int list`] ENDS_WITH_STEP_FRONT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC(CONJUNCT2 REPEATS_AT_COMPOSE) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ends_with_step]) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `SUC (LENGTH (rho:int list) - 2) = LENGTH rho - 1`
      SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `~(rho:int list = [])` ASSUME_TAC THENL
     [ASM_MESON_TAC[monotone_list]; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM LAST_EL] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ASM_ARITH_TAC]] THEN
  SUBGOAL_THEN `~(rho:int list = []) /\ ~(mu:int list = [])`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[monotone_list]; ALL_TAC] THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[ENDS_WITH_STEP_INT]
    (ASSUME `ends_with_step m rho`)) THEN
  MP_TAC(REWRITE_RULE[ENDS_WITH_STEP_INT]
    (ASSUME `ends_with_step k mu`)) THEN
  ASM_REWRITE_TAC[INT_ARITH
    `(m + &1) - &1 = m /\ (m + &1) - &2 = m - &1`] THEN
  STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[MONOTONE_LIST_INT]
    (ASSUME `monotone_list m rho`)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (LABEL_TAC "range") (LABEL_TAC "mono"))) THEN
  MP_TAC(SPECL [`mu:int list`; `rho:int list`]
    COMPOSE_MONOTONE_INT) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "comp")) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ENDS_WITH_STEP_INT] THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "comp" (fun th -> SIMP_TAC[th; INT_ARITH
      `&2 <= l ==> &0 <= l - &1 /\ l - &1 < l /\ &0 <= l - &2 /\
                   l - &2 < l`; ASSUME `&2 <= list_length
                   (rho:int list)`]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(compose_monotone mu rho = [])` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM LENGTH_EQ_NIL; COMPOSE_MONOTONE_EL] THEN
    ASM_REWRITE_TAC[LENGTH_EQ_NIL];
    ALL_TAC] THEN
  MP_TAC(MATCH_MP BUTLAST_INT (ASSUME `~(compose_monotone mu rho =
    [])`)) THEN
  MP_TAC(MATCH_MP BUTLAST_INT (ASSUME `~(rho:int list = [])`)) THEN
  MP_TAC(MATCH_MP BUTLAST_INT (ASSUME `~(mu:int list = [])`)) THEN
  ASM_REWRITE_TAC[INT_ARITH `(m + &1) - &1 = m`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "bmu")) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "brho")) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "bcomp")) THEN
  REWRITE_TAC[LIST_EQ_INT] THEN
    ASM_REWRITE_TAC[COMPOSE_MONOTONE_INT] THEN
  X_GEN_TAC `i:int` THEN STRIP_TAC THEN
  SUBGOAL_THEN `i < list_length (rho:int list)` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REMOVE_THEN "bcomp" (fun th -> ASM_SIMP_TAC[th]) THEN
  REMOVE_THEN "comp" (fun th -> ASM_SIMP_TAC[th]) THEN
  ASM_SIMP_TAC[COMPOSE_MONOTONE_INT] THEN
  REMOVE_THEN "brho" (fun th -> ASM_SIMP_TAC[th]) THEN
  CONV_TAC SYM_CONV THEN REMOVE_THEN "bmu" MATCH_MP_TAC THEN
  USE_THEN "range" (MP_TAC o SPEC `i:int`) THEN
  USE_THEN "mono" (MP_TAC o SPECL
    [`i:int`; `list_length (rho:int list) - &2`]) THEN
  ASM_ARITH_TAC);;

(* (c) pi_K repeats at n - 1 when n - 1 is in K, and otherwise ends with
   a step, with front pi_K in dimension n - 1 *)
let DEGENERACY_SURJECTION_STEP = prove
 (`!n k.
     &1 <= n /\ degeneracy_valid n (Dgop k)
     ==> (MEM (n - &1) k
          ==> repeats_at (degeneracy_surjection n (Dgop k))
                (num_of_int (n - &1))) /\
         (~MEM (n - &1) k
          ==> degeneracy_valid (n - &1) (Dgop k) /\
              ends_with_step (n - list_length k)
                (degeneracy_surjection n (Dgop k)) /\
              BUTLAST (degeneracy_surjection n (Dgop k)) =
              degeneracy_surjection (n - &1) (Dgop k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`n:int`; `k:int list`] DEGENERACY_SURJECTION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; STRIP_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_ARITH `&1 <= n
     ==> &0 <= n - &1`];
    DISCH_TAC] THEN
  MP_TAC(REWRITE_RULE[DEGENERACY_VALID_PAIRWISE]
    (ASSUME `degeneracy_valid n (Dgop k)`)) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ALL (\x. &0 <= x /\ x < n - &1) k` ASSUME_TAC THENL
   [UNDISCH_TAC `ALL (\x. &0 <= x /\ x < n) k` THEN
    UNDISCH_TAC `~MEM (n - &1) k` THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN
    MESON_TAC[INT_ARITH `x < n /\ ~(x = n - &1) ==> x < n - &1`];
    ALL_TAC] THEN
  SUBGOAL_THEN `FILTER (\j. j < n) k = k
    /\ FILTER (\j. j < n - &1) k = k`
    STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC FILTER_ALL_EQ THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_comb o concl) o
      check (fun th -> rator(rator(concl th)) = `ALL:(int->bool)->int
      list->bool`))) THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[DEGENERACY_VALID_PAIRWISE] THEN CONJ_TAC THENL
   [REWRITE_TAC[ENDS_WITH_STEP_INT] THEN
    ASM_REWRITE_TAC[INT_ARITH `(n + &1) - &1 = n /\
      (n + &1) - &2 = n - &1`] THEN
    REWRITE_TAC[degeneracy_surjection] THEN
    ASM_SIMP_TAC[LIST_INIT_PROPERTIES; INT_ARITH
      `&1 <= n ==> &0 <= n /\ n < n + &1 /\ &0 <= n - &1 /\
                   n - &1 < n + &1`] THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    REWRITE_TAC[degeneracy_surjection; INT_SUB_ADD] THEN
    ASM_SIMP_TAC[BUTLAST_LIST_INIT; INT_ARITH
      `&1 <= n ==> &0 <= n`]]);;

(* (d) the faces delta^i_n with i <= n - 2, and the last edge [m-1, m] *)
let ELEMENTARY_STEPS = prove
 (`(!n i. &2 <= n /\ &0 <= i /\ i <= n - &2
          ==> ends_with_step n (face_monotone n i) /\
              BUTLAST (face_monotone n i) = face_monotone (n - &1) i) /\
   (!m. &1 <= m
        ==> monotone_list m [m - &1; m]
          /\ ends_with_step m [m - &1; m] /\
            BUTLAST [m - &1; m] = [m - &1])`,
  CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [MP_TAC(SPECL [`n:int`; `i:int`] FACE_MONOTONE_PROPERTIES) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[ENDS_WITH_STEP_INT] THEN
      ASM_SIMP_TAC[INT_ARITH `&2 <= n ==> &0 <= n - &1 /\ n - &1 < n /\
        &0 <= n - &2 /\ n - &2 < n`] THEN
      REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC;
      REWRITE_TAC[face_monotone] THEN
      MP_TAC(ISPECL [`n - &1`; `\k:int. if k < i then k else k + &1`]
        BUTLAST_LIST_INIT) THEN
      REWRITE_TAC[INT_SUB_ADD] THEN ANTS_TAC THENL
       [ASM_ARITH_TAC; SIMP_TAC[]]];
    REWRITE_TAC[monotone_list; ends_with_step; ALL; NOT_CONS_NIL;
      LENGTH; LAST_CLAUSES; BUTLAST_CLAUSES;
      ARITH_RULE `SUC i < SUC (SUC 0) <=> i = 0`] THEN
    REWRITE_TAC[FORALL_UNWIND_THM2; num_CONV `2`; num_CONV `1`;
      SUB_REFL; EL; HD; TL; LE_REFL] THEN
    ASM_ARITH_TAC]);;

(* (e) a list that ends with a step and misses v *)
let ENDS_WITH_STEP_LOWER = prove
 (`!m rho v.
     monotone_list m rho /\ ends_with_step m rho /\
     &0 <= v /\ v <= m /\ ~MEM v rho
     ==> v <= m - &2 /\ ends_with_step (m - &1) (lower_monotone v rho)
       /\
         BUTLAST rho =
         compose_monotone (face_monotone (m - &1) v)
           (BUTLAST (lower_monotone v rho))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`m:int`; `rho:int list`] ENDS_WITH_STEP_FRONT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[ENDS_WITH_STEP_INT]
    (ASSUME `ends_with_step m rho`)) THEN
  SUBGOAL_THEN `~(v = m) /\ ~(v = m - &1)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_TAC THEN
    UNDISCH_TAC `~MEM (v:int) rho` THEN ASM_REWRITE_TAC[] THENL
     [SUBST1_TAC(SYM(ASSUME
        `list_nth (rho:int list) (list_length rho - &1) = m`));
      SUBST1_TAC(SYM(ASSUME
        `list_nth (rho:int list) (list_length
          rho - &2) = m - &1`))] THEN
    MATCH_MP_TAC LIST_NTH_MEM THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;
    REWRITE_TAC[ENDS_WITH_STEP_INT; lower_monotone;
      LIST_LENGTH_MAP] THEN
    ASM_SIMP_TAC[LIST_NTH_MAP; INT_ARITH `&2 <= l ==> &0 <= l - &1 /\
      l - &1 < l /\ &0 <= l - &2 /\ l - &2 < l`] THEN
    REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC;
    REWRITE_TAC[lower_monotone; BUTLAST_MAP] THEN
    REWRITE_TAC[GSYM lower_monotone] THEN
    MP_TAC(SPECL [`m - &1`; `BUTLAST rho:int list`; `v:int`]
      LOWER_MONOTONE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL [ASM_ARITH_TAC; ASM_MESON_TAC[MEM_BUTLAST]];
      DISCH_THEN(ACCEPT_TAC o last o CONJUNCTS)]]);;

(* (f) the last two faces after a list that ends with a step *)
let ENDS_WITH_STEP_FACES = prove
 (`!m n rho.
     monotone_list m rho /\ ends_with_step m rho /\
     list_length rho = n + &1
     ==> compose_monotone rho (face_monotone n n) =
         compose_monotone (face_monotone m m) (BUTLAST rho) /\
         (&2 <= n /\ ends_with_step (m - &1) (BUTLAST rho)
          ==> compose_monotone rho (face_monotone n (n - &1)) =
              compose_monotone (face_monotone m (m - &1))
                (BUTLAST rho)) /\
         (&2 <= n /\ repeats_at (BUTLAST rho) (num_of_int (n - &2))
          ==> repeats_at (compose_monotone rho (face_monotone n n))
                (num_of_int (n - &2)) /\
              ends_with_step m
                (compose_monotone rho (face_monotone n (n - &1))) /\
              BUTLAST (compose_monotone rho (face_monotone n
                (n - &1))) =
              compose_monotone (BUTLAST rho)
                (face_monotone (n - &1) (n - &1)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`m:int`; `rho:int list`] ENDS_WITH_STEP_FRONT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(rho:int list = [])` ASSUME_TAC THENL
   [ASM_MESON_TAC[monotone_list]; ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[ENDS_WITH_STEP_INT]
    (ASSUME `ends_with_step m rho`)) THEN
  ASM_REWRITE_TAC[INT_ARITH `(n + &1) - &1 = n /\
    (n + &1) - &2 = n - &1`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= n` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  (* the elements of rho in [0, n - 1] are in [0, m - 1] *)
  SUBGOAL_THEN `!t. &0 <= t /\ t < n
                    ==> &0 <= list_nth rho t /\ list_nth rho t < m`
    (LABEL_TAC "low") THENL
   [MP_TAC(REWRITE_RULE[MONOTONE_LIST_INT]
      (ASSUME `monotone_list m rho`)) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
      (LABEL_TAC "r") (LABEL_TAC "mo"))) THEN
    REPEAT STRIP_TAC THENL
     [USE_THEN "r" (MP_TAC o SPEC `t:int`) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[]];
      USE_THEN "mo" (MP_TAC o SPECL [`t:int`; `n - &1`]) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; ASM_ARITH_TAC]];
    ALL_TAC] THEN
  MP_TAC(CONJUNCT2(CONJUNCT2(REWRITE_RULE[MONOTONE_LIST_INT]
      (ASSUME `monotone_list m rho`)))) THEN
  DISCH_THEN(LABEL_TAC "mono") THEN
  SUBGOAL_THEN `&0 <= m - &1 /\ m - &1 < m /\ &0 <= n - &1 /\
                n - &1 < n` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(MATCH_MP BUTLAST_INT (ASSUME `~(rho:int list = [])`)) THEN
  ASM_REWRITE_TAC[INT_ARITH `(n + &1) - &1 = n`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "brho")) THEN
  MP_TAC(SPECL [`n:int`; `n:int`] FACE_MONOTONE_PROPERTIES) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC
    "fnn" o CONJUNCT1)) THEN
  MP_TAC(SPECL [`n:int`; `n - &1`] FACE_MONOTONE_PROPERTIES) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC
    "fn1" o CONJUNCT1)) THEN
  MP_TAC(SPECL [`m:int`; `m:int`] FACE_MONOTONE_PROPERTIES) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC
    "fmm" o CONJUNCT1)) THEN
  MP_TAC(SPECL [`m:int`; `m - &1`] FACE_MONOTONE_PROPERTIES) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC
    "fm1" o CONJUNCT1)) THEN
  MP_TAC(SPECL [`n - &1`; `n - &1`] FACE_MONOTONE_PROPERTIES) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC
    "fn11" o CONJUNCT1)) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[LIST_EQ_INT; COMPOSE_MONOTONE_INT] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:int` THEN STRIP_TAC THEN
    USE_THEN "low" (MP_TAC o SPEC `t:int`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
    ASM_SIMP_TAC[COMPOSE_MONOTONE_INT];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    REWRITE_TAC[ENDS_WITH_STEP_INT] THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    USE_THEN "brho" (MP_TAC o SPEC `n - &2`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
    SUBGOAL_THEN `list_nth (rho:int list) (n - &2) = m - &2` ASSUME_TAC
    THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[LIST_EQ_INT; COMPOSE_MONOTONE_INT] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:int` THEN STRIP_TAC THEN
    ASM_CASES_TAC `t < n - &1` THENL
     [USE_THEN "mono" (MP_TAC o SPECL [`t:int`; `n - &2`]) THEN
      USE_THEN "low" (MP_TAC o SPEC `t:int`) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
      SUBGOAL_THEN `list_nth (rho:int list) t < m - &1` ASSUME_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[COMPOSE_MONOTONE_INT];
      SUBGOAL_THEN `t = n - &1` SUBST_ALL_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[COMPOSE_MONOTONE_INT; INT_LT_REFL; INT_SUB_ADD]];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    SUBGOAL_THEN `&0 <= n - &2 /\ n - &2 < n /\ n - &2 < n - &1`
      STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REPEATS_AT_NUM_OF_INT; INT_ARITH
      `n - &2 + &1 = n - &1`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `list_nth (rho:int list) (n - &2) = m - &1` ASSUME_TAC
    THENL
     [USE_THEN "brho" (MP_TAC o SPEC `n - &2`) THEN
      USE_THEN "brho" (MP_TAC o SPEC `n - &1`) THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[COMPOSE_MONOTONE_INT];
      ASM_SIMP_TAC[COMPOSE_MONOTONE_INT];
      REWRITE_TAC[ENDS_WITH_STEP_INT] THEN
      ASM_SIMP_TAC[COMPOSE_MONOTONE_INT; INT_LT_REFL; INT_SUB_ADD] THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `~(compose_monotone rho (face_monotone n
      (n - &1)) = [])`
      ASSUME_TAC THENL
     [REWRITE_TAC[GSYM LENGTH_EQ_NIL; COMPOSE_MONOTONE_EL] THEN
      REWRITE_TAC[LENGTH_EQ_NIL] THEN DISCH_TAC THEN
      UNDISCH_TAC `list_length (face_monotone n (n - &1)) = n` THEN
      ASM_REWRITE_TAC[list_length; LENGTH] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(MATCH_MP BUTLAST_INT (ASSUME
      `~(compose_monotone rho (face_monotone n (n - &1)) = [])`)) THEN
    ASM_REWRITE_TAC[COMPOSE_MONOTONE_INT] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "bc")) THEN
    REWRITE_TAC[LIST_EQ_INT; COMPOSE_MONOTONE_INT] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:int` THEN STRIP_TAC THEN
    SUBGOAL_THEN `t < n` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REMOVE_THEN "bc" (fun th -> ASM_SIMP_TAC[th]) THEN
    ASM_SIMP_TAC[COMPOSE_MONOTONE_INT]]);;

(* (g) a list that repeats at n - 1 has equal last two faces *)
let REPEATS_LAST_FACES = prove
 (`!m n rho.
     monotone_list m rho /\ list_length rho = n + &1 /\ &1 <= n /\
     repeats_at rho (num_of_int (n - &1))
     ==> compose_monotone rho (face_monotone n n) =
         compose_monotone rho (face_monotone n (n - &1))`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `&1 <= n` THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[REPEATS_AT_NUM_OF_INT; INT_SUB_ADD;
    INT_ARITH `&1 <= n ==> &0 <= n - &1`] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`n:int`; `n:int`] FACE_MONOTONE_PROPERTIES) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC
    "fnn" o CONJUNCT1)) THEN
  MP_TAC(SPECL [`n:int`; `n - &1`] FACE_MONOTONE_PROPERTIES) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC
    "fn1" o CONJUNCT1)) THEN
  REWRITE_TAC[LIST_EQ_INT; COMPOSE_MONOTONE_INT] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:int` THEN STRIP_TAC THEN
  ASM_CASES_TAC `t < n - &1` THENL
   [ASM_SIMP_TAC[COMPOSE_MONOTONE_INT];
    SUBGOAL_THEN `t = n - &1` SUBST_ALL_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[COMPOSE_MONOTONE_INT; INT_LT_REFL; INT_SUB_ADD]]);;

(* ------------------------------------------------------------------------- *)
(* Lemma "The twisting of abstract simplices".                               *)
(* ------------------------------------------------------------------------- *)

(* (a) tau of an abstract member is an abstract member *)
let TWIST_MEMBER = prove
 (`!B G tau n a.
     valid_twisting_operator (Twist B G tau) /\ abstract_member B n a /\
     &1 <= n
     ==> abstract_member (group_simplicial_set G) (n - &1)
           (twist (Twist B G tau) n a)`,
  HOLE_TAC);;

(* (b) tau (a . rho) is the unit when rho repeats at n - 1 *)
let TWIST_REPEATS = prove
 (`!B G tau m a rho.
     valid_twisting_operator (Twist B G tau) /\ abstract_member B m a /\
     monotone_list m rho /\ 2 <= LENGTH rho /\
     repeats_at rho (LENGTH rho - 2)
     ==> twist (Twist B G tau) (list_length rho - &1)
           (abstract_action B m a rho) =
         simplicial_unit G (list_length rho - &2)`,
  HOLE_TAC);;

(* (c) tau commutes with the lists that end with a step *)
let TWIST_ACTION = prove
 (`!B G tau m a rho.
     valid_twisting_operator (Twist B G tau) /\ abstract_member B m a /\
     &1 <= m /\ monotone_list m rho /\ ends_with_step m rho
     ==> twist (Twist B G tau) (list_length rho - &1)
           (abstract_action B m a rho) =
         abstract_action (group_simplicial_set G) (m - &1)
           (twist (Twist B G tau) m a) (BUTLAST rho)`,
  HOLE_TAC);;

(* (d) the faces d_i with i <= n - 2, the degeneracies, and the last
   vertex of tau a *)
let TWIST_FACES_DEGENERACIES = prove
 (`!B G tau n a.
     valid_twisting_operator (Twist B G tau) /\ abstract_member B n a /\
     &1 <= n
     ==> (!i. &2 <= n /\ &0 <= i /\ i <= n - &2
              ==> abstract_face (group_simplicial_set G) i (n - &1)
                    (twist (Twist B G tau) n a) =
                  twist (Twist B G tau) (n - &1) (abstract_face B i n a)) /\
         (!m j. degeneracy_valid (m - &1) j /\
                m - degeneracy_length j = n
                ==> twist (Twist B G tau) m (degenerate j a) =
                    degenerate j (twist (Twist B G tau) n a)) /\
         abstract_action (group_simplicial_set G) (n - &1)
           (twist (Twist B G tau) n a) [n - &1] =
         twist (Twist B G tau) (&1)
           (abstract_action B n a [n - &1; n])`,
  HOLE_TAC);;

(* (e) the last twisting identity on abstract simplices:
   tau (d_n a) . d_(n-1) tau a = tau (d_(n-1) a) *)
let TWIST_LAST_FACES = prove
 (`!B G tau n a.
     valid_twisting_operator (Twist B G tau) /\ abstract_member B n a /\
     &2 <= n
     ==> simplicial_product G (n - &2)
           (twist (Twist B G tau) (n - &1) (abstract_face B n n a))
           (abstract_face (group_simplicial_set G) (n - &1) (n - &1)
              (twist (Twist B G tau) n a)) =
         twist (Twist B G tau) (n - &1) (abstract_face B (n - &1) n a)`,
  HOLE_TAC);;
