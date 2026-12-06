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

(* ========================================================================= *)
(* M6, proof/simplicial_groups.ml: Lemma "The action on a simplicial group" *)
(* and Lemma "The twisting of abstract simplices" (agent gb).              *)
(* ========================================================================= *)

(* the base point of a valid simplicial set is a vertex *)
let VALID_SIMPLICIAL_SET_BASE_POINT = prove
 (`!X. valid_simplicial_set X
   ==> simplicial_member X (&0) (base_point X)`,
  MATCH_MP_TAC simplicial_set_INDUCT THEN
  REWRITE_TAC[valid_simplicial_set; simplicial_member; base_point] THEN
  MESON_TAC[]);;

(* abstract members of a valid simplicial set have nonnegative
   dimension *)
let ABSTRACT_MEMBER_NONNEG = prove
 (`!X n a. valid_simplicial_set X /\ abstract_member X n a ==> &0 <= n`,
  MATCH_MP_TAC simplicial_set_INDUCT THEN
  REWRITE_TAC[valid_simplicial_set] THEN REPEAT GEN_TAC THEN
  MP_TAC(SPEC `a:abstract_simplex` ABSM_CASES) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ABSTRACT_MEMBER_ABSM; simplicial_member] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `d:degeneracy` DEGENERACY_LENGTH_NONNEG) THEN
  FIRST_X_ASSUM(MP_TAC o check (is_forall o concl)) THEN
  ASM_MESON_TAC[INT_ARITH `&0 <= n - l /\ &0 <= l ==> &0 <= n`]);;

(* the laws of a valid simplicial group, in terms of simplicial_product,
   simplicial_inverse and simplicial_unit *)
let VALID_SIMPLICIAL_GROUP_LAWS = prove
 (`!G. valid_simplicial_group G
       ==> valid_simplicial_set (group_simplicial_set G) /\
           (!n a b. abstract_member (group_simplicial_set G) n a /\
                    abstract_member (group_simplicial_set G) n b
                    ==> abstract_member (group_simplicial_set G) n
                          (simplicial_product G n a b)) /\
           (!n a. abstract_member (group_simplicial_set G) n a
                  ==> abstract_member (group_simplicial_set G) n
                        (simplicial_inverse G n a)) /\
           (!n a b c. abstract_member (group_simplicial_set G) n a /\
                      abstract_member (group_simplicial_set G) n b /\
                      abstract_member (group_simplicial_set G) n c
                      ==> simplicial_product G n
                            (simplicial_product G n a b) c =
                          simplicial_product G n a
                            (simplicial_product G n b c)) /\
           (!n a. abstract_member (group_simplicial_set G) n a
                  ==> simplicial_product G n (simplicial_unit G n) a =
                      a /\
                      simplicial_product G n (simplicial_inverse G n a)
                        a = simplicial_unit G n) /\
           (!n a b i. abstract_member (group_simplicial_set G) n a /\
                      abstract_member (group_simplicial_set G) n b /\
                      &1 <= n /\ &0 <= i /\ i <= n
                      ==> abstract_face (group_simplicial_set G) i n
                            (simplicial_product G n a b) =
                          simplicial_product G (n - &1)
                            (abstract_face
                              (group_simplicial_set G) i n a)
                            (abstract_face (group_simplicial_set G) i n
                               b)) /\
           (!n a b j. abstract_member (group_simplicial_set G) n a /\
                      abstract_member (group_simplicial_set G) n b /\
                      &0 <= j /\ j <= n
                      ==>
                        degenerate_once j (simplicial_product G n a b) =
                          simplicial_product G (n + &1)
                            (degenerate_once j a)
                              (degenerate_once j b))`,
  MATCH_MP_TAC simplicial_group_INDUCT THEN
  REWRITE_TAC[valid_simplicial_group; group_simplicial_set;
    simplicial_product; simplicial_inverse; simplicial_unit]);;

(* the unit of a valid simplicial group is an abstract member *)
let SIMPLICIAL_UNIT_MEMBER = prove
 (`!G n. valid_simplicial_group G /\ &0 <= n
         ==> abstract_member (group_simplicial_set G) n
               (simplicial_unit G n)`,
  MATCH_MP_TAC simplicial_group_INDUCT THEN
  REWRITE_TAC[valid_simplicial_group; group_simplicial_set;
    simplicial_unit] THEN
  MESON_TAC[DEGENERATE_BASE_POINT; VALID_SIMPLICIAL_SET_BASE_POINT]);;

(* a set P with an associative product, a left unit e and left inverses
   is a group: e is also a right unit, iv a right inverse, left inverses
   are unique, and an idempotent is the unit *)
let GROUP_LAWS_FROM_LEFT = prove
 (`!P (pr:A->A->A) iv e.
     P e /\
     (!a b. P a /\ P b ==> P (pr a b)) /\ (!a. P a ==> P (iv a)) /\
     (!a b c. P a /\ P b /\ P c ==> pr (pr a b) c = pr a (pr b c)) /\
     (!a. P a ==> pr e a = a /\ pr (iv a) a = e)
     ==> !a. P a
             ==> pr a e = a /\ pr a (iv a) = e /\
                 (!b. P b /\ pr b a = e ==> b = iv a) /\
                 (pr a a = a ==> a = e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!a:A. P a ==> (pr:A->A->A) a ((iv:A->A) a) = e`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    ABBREV_TAC `b:A = (iv:A->A) a` THEN
    ABBREV_TAC `c:A = (iv:A->A) b` THEN
    SUBGOAL_THEN `(P:A->bool) b /\ P c /\ P ((pr:A->A->A) a b)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `(pr:A->A->A) (pr (c:A) b) (pr a b)` THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `(pr:A->A->A) (c:A) (pr b (pr a b))` THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `(pr:A->A->A) (c:A) (pr (pr b a) b)` THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; ASM_MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!a:A. P a ==> (pr:A->A->A) a e = a` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS `(pr:A->A->A) a (pr ((iv:A->A) a) a)` THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `(pr:A->A->A) (pr a ((iv:A->A) a)) a` THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; ASM_MESON_TAC[]];
    ALL_TAC] THEN
  GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS `(pr:A->A->A) b (pr a ((iv:A->A) a))` THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `(pr:A->A->A) (pr b a) ((iv:A->A) a)` THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; ASM_MESON_TAC[]];
    DISCH_TAC THEN
    TRANS_TAC EQ_TRANS `(pr:A->A->A) (pr ((iv:A->A) a) a) a` THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `(pr:A->A->A) ((iv:A->A) a) (pr a a)` THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; ASM_MESON_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Lemma "The action on a simplicial group".                                 *)
(* ------------------------------------------------------------------------- *)

(* (a) the unit is a member, it is also a right unit, iv is also a right
   inverse, left inverses are unique, and an idempotent is the unit *)
let SIMPLICIAL_GROUP_UNIT_INVERSE = prove
 (`!G n a.
     valid_simplicial_group G /\
     abstract_member (group_simplicial_set G) n a
     ==> abstract_member (group_simplicial_set G) n
       (simplicial_unit G n) /\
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
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    VALID_SIMPLICIAL_GROUP_LAWS) THEN
  SUBGOAL_THEN
   `abstract_member (group_simplicial_set G) n (simplicial_unit G n)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[SIMPLICIAL_UNIT_MEMBER; ABSTRACT_MEMBER_NONNEG];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`abstract_member (group_simplicial_set G) n`;
                 `simplicial_product G n`; `simplicial_inverse G n`;
                 `simplicial_unit G n`] GROUP_LAWS_FROM_LEFT) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `a:abstract_simplex`) THEN
  ASM_MESON_TAC[]);;

(* (b) of Lemma "The action on a simplicial group" for products, by
   induction on n + |mu|: a repeat of mu is a degeneracy after a shorter
   list, a missed value a face before a list into [n - 1], and otherwise
   mu is the identity *)
let SIMPLICIAL_GROUP_ACTION_PRODUCT = prove
 (`!G n a b mu.
     valid_simplicial_group G /\
     abstract_member (group_simplicial_set G) n a /\
     abstract_member (group_simplicial_set G) n b /\
     monotone_list n mu
     ==> abstract_action (group_simplicial_set G) n
           (simplicial_product G n a b) mu =
         simplicial_product G (list_length mu - &1)
           (abstract_action (group_simplicial_set G) n a mu)
           (abstract_action (group_simplicial_set G) n b mu)`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `!N n a b mu.
      n + list_length mu <= &N /\
      valid_simplicial_group G /\
      abstract_member (group_simplicial_set G) n a /\
      abstract_member (group_simplicial_set G) n b /\
      monotone_list n mu
      ==> abstract_action (group_simplicial_set G) n
            (simplicial_product G n a b) mu =
          simplicial_product G (list_length mu - &1)
            (abstract_action (group_simplicial_set G) n a mu)
            (abstract_action (group_simplicial_set G) n b mu)`
  ASSUME_TAC THENL
   [ALL_TAC;
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    EXISTS_TAC `num_of_int (n + list_length (mu:int list))` THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP MONOTONE_LIST_NONEMPTY) THEN
    SIMP_TAC[INT_OF_NUM_OF_INT; INT_ARITH
     `&0 <= n /\ &1 <= l ==> &0 <= n + l`; INT_LE_REFL]] THEN
  INDUCT_TAC THEN REPEAT STRIP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o MATCH_MP MONOTONE_LIST_NONEMPTY) THEN
    POP_ASSUM_LIST(MP_TAC o el 3) THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    VALID_SIMPLICIAL_GROUP_LAWS) THEN
  SUBGOAL_THEN `&0 <= n /\ &1 <= list_length (mu:int list)`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[MONOTONE_LIST_NONEMPTY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abstract_member (group_simplicial_set G) n
      (simplicial_product G n a b)`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `?t. repeats_at (mu:int list) t` THENL
   [FIRST_X_ASSUM(X_CHOOSE_TAC `t:num`) THEN
    MP_TAC(SPECL [`n:int`; `mu:int list`; `t:num`]
      REPEATS_AT_DEGENERACY) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `mu0:int list`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        MP_TAC))) THEN
    SUBGOAL_THEN
     `&0 <= &t /\ &t <= list_length (mu:int list) - &2 /\
      list_length (mu0:int list) - &1 = list_length mu - &2`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `repeats_at (mu:int list) t` THEN
      REWRITE_TAC[repeats_at] THEN STRIP_TAC THEN
      SUBGOAL_THEN `1 <= LENGTH (mu:int list)` ASSUME_TAC THENL
       [UNDISCH_TAC `SUC t < LENGTH (mu:int list)` THEN ARITH_TAC;
        ALL_TAC] THEN
      ASM_SIMP_TAC[list_length; GSYM INT_OF_NUM_SUB] THEN
      UNDISCH_TAC `SUC t < LENGTH (mu:int list)` THEN
      REWRITE_TAC[GSYM INT_OF_NUM_LT; GSYM INT_OF_NUM_SUC] THEN
      INT_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPECL [`list_length (mu:int list) - &2`; `&t:int`]
      DEGENERACY_MONOTONE_LIST) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    DISCH_THEN(fun eq ->
      SUBGOAL_THEN
       `!c. abstract_member (group_simplicial_set G) n c
            ==> abstract_action (group_simplicial_set G) n c mu =
                degenerate_once (&t)
                  (abstract_action (group_simplicial_set G) n c mu0)`
      ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN
        GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [eq] THEN
        MATCH_MP_TAC EQ_TRANS THEN
        EXISTS_TAC
         `abstract_action (group_simplicial_set G)
            (list_length (mu0:int list) - &1)
            (abstract_action (group_simplicial_set G) n c mu0)
            (degeneracy_monotone (list_length (mu:int list) - &2)
               (&t))` THEN
        CONJ_TAC THENL
         [CONV_TAC SYM_CONV THEN MATCH_MP_TAC ACTION_COMPOSE THEN
          ASM_REWRITE_TAC[];
          ASM_REWRITE_TAC[] THEN
          MP_TAC(ISPECL [`group_simplicial_set G`;
            `list_length (mu:int list) - &2`;
            `abstract_action (group_simplicial_set G) n c mu0`]
            ACTION_ELEMENTARY) THEN
          ANTS_TAC THENL
           [ASM_REWRITE_TAC[] THEN
            SUBST1_TAC(SYM(ASSUME `list_length (mu0:int list) - &1 =
                                   list_length (mu:int
                                     list) - &2`)) THEN
            MATCH_MP_TAC ACTION_MEMBER THEN ASM_REWRITE_TAC[];
            ASM_SIMP_TAC[]]];
        ALL_TAC]) THEN
    SUBGOAL_THEN
     `!c. abstract_member (group_simplicial_set G) n c
          ==> abstract_member (group_simplicial_set G)
                (list_length (mu:int list) - &2)
                (abstract_action (group_simplicial_set G) n c mu0)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBST1_TAC(SYM(ASSUME `list_length (mu0:int list) - &1 =
                             list_length (mu:int list) - &2`)) THEN
      MATCH_MP_TAC ACTION_MEMBER THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`n:int`; `a:abstract_simplex`;
      `b:abstract_simplex`; `mu0:int list`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `n + list_length (mu:int list) <= &(SUC N)` THEN
      UNDISCH_TAC `list_length (mu0:int list) - &1 =
                   list_length (mu:int list) - &2` THEN
      REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[INT_ARITH `(l - &2) + &1 = l - &1`];
    ALL_TAC] THEN
  ASM_CASES_TAC `surjective_onto n (mu:int list)` THENL
   [MP_TAC(SPECL [`n:int`; `mu:int list`] SURJECTION_REPEATS) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `monotone_repeats (&0) (mu:int list) = []`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(MESON[list_CASES; MEM]
       `(!x:int. ~MEM x l) ==> l = []`) THEN
      ASM_MESON_TAC[MEM_MONOTONE_REPEATS];
      ALL_TAC] THEN
    REWRITE_TAC[DEGENERACY_SURJECTION_IDENTITY;
      ISPEC `[]:int list` list_length; LENGTH] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `list_length (mu:int list) - &1 = n` ASSUME_TAC THENL
     [POP_ASSUM_LIST(MP_TAC o el 1) THEN INT_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `mu = identity_monotone n` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[ASSUME `list_length (mu:int list) - &1 = n`] THEN
    REWRITE_TAC[ASSUME `mu = identity_monotone n`] THEN
    ASM_SIMP_TAC[ACTION_ELEMENTARY];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `v:int` STRIP_ASSUME_TAC o
    REWRITE_RULE[surjective_onto; NOT_FORALL_THM; NOT_IMP]) THEN
  MP_TAC(SPECL [`n:int`; `mu:int list`; `v:int`] LOWER_MONOTONE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      MP_TAC))) THEN
  MP_TAC(SPECL [`n:int`; `v:int`] FACE_MONOTONE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  DISCH_THEN(fun eq ->
    SUBGOAL_THEN
     `!c. abstract_member (group_simplicial_set G) n c
          ==> abstract_action (group_simplicial_set G) n c mu =
              abstract_action (group_simplicial_set G) (n - &1)
                (abstract_face (group_simplicial_set G) v n c)
                (lower_monotone v mu) /\
              abstract_member (group_simplicial_set G) (n - &1)
                (abstract_face (group_simplicial_set G) v n c)`
    ASSUME_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`group_simplicial_set G`; `n:int`;
        `c:abstract_simplex`;
        `v:int`] ABSTRACT_FACE_AS_ACTION) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [eq] THEN
      CONV_TAC SYM_CONV THEN
      MP_TAC(ISPECL [`group_simplicial_set G`; `n:int`;
        `c:abstract_simplex`;
        `face_monotone n v`; `lower_monotone v (mu:int list)`]
        ACTION_COMPOSE) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC]) THEN
  SUBGOAL_THEN `list_length (lower_monotone v (mu:int list)) =
                list_length mu`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[list_length]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`n - &1`;
    `abstract_face (group_simplicial_set G) v n a`;
    `abstract_face (group_simplicial_set G) v n b`;
    `lower_monotone v (mu:int list)`]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN
    UNDISCH_TAC `n + list_length (mu:int list) <= &(SUC N)` THEN
    REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[]);;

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
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    VALID_SIMPLICIAL_GROUP_LAWS) THEN
  MP_TAC(SPECL [`G:simplicial_group`; `n:int`; `a:abstract_simplex`]
    SIMPLICIAL_GROUP_UNIT_INVERSE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SIMPLICIAL_GROUP_ACTION_PRODUCT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. abstract_member (group_simplicial_set G) n c
        ==> abstract_member (group_simplicial_set G)
              (list_length (mu:int list) - &1)
              (abstract_action (group_simplicial_set G) n c mu)`
  ASSUME_TAC THENL [ASM_MESON_TAC[ACTION_MEMBER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `abstract_member (group_simplicial_set G) n
     (simplicial_inverse G n a)`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `abstract_action (group_simplicial_set G) n
     (simplicial_unit G n) mu =
    simplicial_unit G (list_length (mu:int list) - &1)`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`G:simplicial_group`; `list_length (mu:int
     list) - &1`;
      `abstract_action (group_simplicial_set G) n (simplicial_unit G n)
         mu`] SIMPLICIAL_GROUP_UNIT_INVERSE) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o last o CONJUNCTS) THEN
    MP_TAC(SPECL [`G:simplicial_group`; `n:int`; `simplicial_unit G n`;
      `simplicial_unit G n`; `mu:int list`]
      SIMPLICIAL_GROUP_ACTION_PRODUCT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`G:simplicial_group`; `list_length (mu:int list) - &1`;
    `abstract_action (group_simplicial_set G) n a mu`]
    SIMPLICIAL_GROUP_UNIT_INVERSE) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MATCH_MP_TAC o el 5 o CONJUNCTS) THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`G:simplicial_group`; `n:int`;
    `simplicial_inverse G n a`;
    `a:abstract_simplex`; `mu:int list`]
    SIMPLICIAL_GROUP_ACTION_PRODUCT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_REWRITE_TAC[]);;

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
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `valid_simplicial_set (group_simplicial_set G) /\
    abstract_member (group_simplicial_set G) n (simplicial_unit G n) /\
    abstract_member (group_simplicial_set G) n
      (simplicial_product G n a b) /\
    abstract_member (group_simplicial_set G) n
      (simplicial_inverse G n a)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[VALID_SIMPLICIAL_GROUP_LAWS;
      SIMPLICIAL_GROUP_UNIT_INVERSE];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`n:int`; `i:int`] FACE_MONOTONE_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[ABSTRACT_FACE_AS_ACTION] THEN
    MP_TAC(SPECL [`G:simplicial_group`; `n:int`; `a:abstract_simplex`;
      `b:abstract_simplex`; `face_monotone n i`]
      SIMPLICIAL_GROUP_ACTION) THEN
    ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 <= m` ASSUME_TAC THENL
     [MP_TAC(SPEC `j:degeneracy` DEGENERACY_LENGTH_NONNEG) THEN
      MP_TAC(ISPECL [`group_simplicial_set G`; `n:int`;
        `a:abstract_simplex`] ABSTRACT_MEMBER_NONNEG) THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPECL [`m:int`; `j:degeneracy`]
      DEGENERACY_SURJECTION_GENERAL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!c. abstract_member (group_simplicial_set G) n c
          ==> degenerate j c =
              abstract_action (group_simplicial_set G) n c
                (degeneracy_surjection m j)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
      MP_TAC(ISPECL [`group_simplicial_set G`; `n:int`;
        `c:abstract_simplex`] ACTION_ELEMENTARY) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(SPECL [`G:simplicial_group`; `n:int`; `a:abstract_simplex`;
      `b:abstract_simplex`; `degeneracy_surjection m j`]
      SIMPLICIAL_GROUP_ACTION) THEN
    ASM_REWRITE_TAC[INT_ARITH `(m + &1) - &1 = m`]]);;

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
     2 <= LENGTH rho /\ LAST rho = m
       /\ EL (LENGTH rho - 2) rho = m - &1`;;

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

(* twist on an Absm, without the match *)
let TWIST_ABSM = prove
 (`!B G tau n d x.
     twist (Twist B G tau) n (Absm d x) =
     if MEM (n - &1) (degeneracy_indices d)
     then simplicial_unit G (n - &1)
     else degenerate d (tau (n - degeneracy_length d) x)`,
  REWRITE_TAC[twist] THEN CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  REWRITE_TAC[]);;

(* twist on a non-degenerate simplex is tau *)
let TWIST_ABSTRACT_SIMPLEX = prove
 (`!B G tau n x. twist (Twist B G tau) n (abstract_simplex
   x) = tau n x`,
  REWRITE_TAC[abstract_simplex; TWIST_ABSM; degeneracy_indices; MEM;
    degeneracy_length; list_length; LENGTH; INT_SUB_RZERO] THEN
  MESON_TAC[ABSM_CASES; degenerate; COMPOSE_DEGENERACIES]);;

(* a degeneracy valid in dimension m takes abstract members of dimension
   m - |l| to abstract members of dimension m (by Lemma "The action" (a)
   and (c)) *)
let DEGENERATE_ACTION_MEMBER = prove
 (`!X m l w.
     valid_simplicial_set X /\ degeneracy_valid m l /\
     abstract_member X (m - degeneracy_length l) w
     ==> abstract_member X m (degenerate l w)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= m` ASSUME_TAC THENL
   [MP_TAC(SPEC `l:degeneracy` DEGENERACY_LENGTH_NONNEG) THEN
    MP_TAC(ISPECL [`X:simplicial_set`; `m - degeneracy_length l`;
      `w:abstract_simplex`] ABSTRACT_MEMBER_NONNEG) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`m:int`; `l:degeneracy`]
    DEGENERACY_SURJECTION_GENERAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`X:simplicial_set`; `m - degeneracy_length l`;
    `w:abstract_simplex`] ACTION_ELEMENTARY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`m:int`; `l:degeneracy`] o last o
    CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`X:simplicial_set`; `m - degeneracy_length l`;
    `w:abstract_simplex`; `degeneracy_surjection m l`]
    ACTION_MEMBER) THEN
  ASM_REWRITE_TAC[INT_ARITH `(m + &1) - &1 = m`]);;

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
  REPEAT GEN_TAC THEN
  MP_TAC(SPEC `a:abstract_simplex` ABSM_CASES) THEN
  DISCH_THEN(X_CHOOSE_THEN `d:degeneracy` (X_CHOOSE_THEN `y:simplex`
    SUBST1_TAC)) THEN
  MP_TAC(SPEC `d:degeneracy` DGOP_CASES) THEN
  DISCH_THEN(X_CHOOSE_THEN `k:int list` SUBST1_TAC) THEN
  REWRITE_TAC[valid_twisting_operator; TWIST_ABSM; ABSTRACT_MEMBER_ABSM;
    degeneracy_indices; degeneracy_length] THEN
  STRIP_TAC THEN COND_CASES_TAC THENL
   [MATCH_MP_TAC SIMPLICIAL_UNIT_MEMBER THEN ASM_REWRITE_TAC[] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`n:int`; `k:int list`] DEGENERACY_SURJECTION_STEP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`n - &1`; `Dgop k`] DEGENERACY_SURJECTION_GENERAL) THEN
  ASM_REWRITE_TAC[INT_ARITH `&0 <= n - &1 <=> &1 <= n`] THEN
  REWRITE_TAC[degeneracy_length] THEN
  DISCH_THEN(MP_TAC o MATCH_MP MONOTONE_LIST_RANGE o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MATCH_MP_TAC DEGENERATE_ACTION_MEMBER THEN
  ASM_SIMP_TAC[VALID_SIMPLICIAL_GROUP_LAWS; degeneracy_length] THEN
  REWRITE_TAC[INT_ARITH `(n - &1) - l = (n - l) - &1`] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_ARITH_TAC);;

(* (b) tau (a . rho) is the unit when rho repeats at n - 1 *)
let TWIST_REPEATS = prove
 (`!B G tau m a rho.
     valid_twisting_operator (Twist B G tau) /\ abstract_member B m a /\
     monotone_list m rho /\ 2 <= LENGTH rho /\
     repeats_at rho (LENGTH rho - 2)
     ==> twist (Twist B G tau) (list_length rho - &1)
           (abstract_action B m a rho) =
         simplicial_unit G (list_length rho - &2)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`B:simplicial_set`; `m:int`; `a:abstract_simplex`;
    `rho:int list`; `LENGTH (rho:int list) - 2`] ACTION_REPEATS) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[valid_twisting_operator]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:abstract_simplex`
    (CONJUNCTS_THEN2 MP_TAC SUBST1_TAC)) THEN
  MP_TAC(SPEC `c:abstract_simplex` ABSM_CASES) THEN
  DISCH_THEN(X_CHOOSE_THEN `d:degeneracy` (X_CHOOSE_THEN `y:simplex`
    SUBST1_TAC)) THEN
  MP_TAC(SPEC `d:degeneracy` DGOP_CASES) THEN
  DISCH_THEN(X_CHOOSE_THEN `k:int list` SUBST1_TAC) THEN
  SUBGOAL_THEN `&(LENGTH (rho:int list) - 2) = list_length rho - &2`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[list_length; GSYM INT_OF_NUM_SUB]; ALL_TAC] THEN
  REWRITE_TAC[ABSTRACT_MEMBER_ABSM; degeneracy_valid; degenerate_once;
    insert_degeneracy; TWIST_ABSM; degeneracy_indices;
    INT_ARITH `(l - &1) - &1 = l - &2`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `MEM (list_length (rho:int list) - &2)
      (insert_index (list_length rho - &2) k)`
   (fun th -> REWRITE_TAC[th]) THEN
  POP_ASSUM_LIST(MP_TAC o el 1) THEN
  STRUCT_CASES_TAC(ISPEC `k:int list` list_CASES) THEN
  REWRITE_TAC[insert_index; MEM; HD; NOT_CONS_NIL] THEN
  DISCH_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[MEM] THEN
  ASM_ARITH_TAC);;

(* (c) for an abstract member Absm d x from (c) for its non-degenerate
   part x as an abstract simplex (the last step of the proof of (c)) *)
let TWIST_ACTION_REDUCE = prove
 (`!B G tau m d x rho.
     valid_twisting_operator (Twist B G tau) /\
     abstract_member B m (Absm d x) /\ &1 <= m /\
     monotone_list m rho /\ ends_with_step m rho /\
     (&1 <= m - degeneracy_length d
      ==> !nu. monotone_list (m - degeneracy_length d) nu /\
               ends_with_step (m - degeneracy_length d) nu
               ==> twist (Twist B G tau) (list_length nu - &1)
                     (abstract_action B (m - degeneracy_length d)
                        (abstract_simplex x) nu) =
                   abstract_action (group_simplicial_set G)
                     ((m - degeneracy_length d) - &1)
                     (tau (m - degeneracy_length d) x) (BUTLAST nu))
     ==> twist (Twist B G tau) (list_length rho - &1)
           (abstract_action B m (Absm d x) rho) =
         abstract_action (group_simplicial_set G) (m - &1)
           (twist (Twist B G tau) m (Absm d x)) (BUTLAST rho)`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPEC `d:degeneracy` DGOP_CASES) THEN
  DISCH_THEN(X_CHOOSE_THEN `k:int list` SUBST1_TAC) THEN
  REWRITE_TAC[degeneracy_length; ABSTRACT_MEMBER_ABSM] THEN
  STRIP_TAC THEN
  MP_TAC(ASSUME `valid_twisting_operator (Twist B G tau)`) THEN
  REWRITE_TAC[valid_twisting_operator] THEN STRIP_TAC THEN
  ASSUME_TAC(CONJUNCT1(MATCH_MP VALID_SIMPLICIAL_GROUP_LAWS
    (ASSUME `valid_simplicial_group G`))) THEN
  MP_TAC(SPECL [`m:int`; `rho:int list`] ENDS_WITH_STEP_FRONT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASSUME_TAC(MATCH_MP (INT_ARITH `&1 <= m ==> &0 <= m`)
    (ASSUME `&1 <= m`)) THEN
  MP_TAC(SPECL [`m:int`; `Dgop k`] DEGENERACY_SURJECTION_GENERAL) THEN
  ASM_REWRITE_TAC[degeneracy_length] THEN
  STRIP_TAC THEN
  ABBREV_TAC `nu = compose_monotone (degeneracy_surjection m (Dgop k))
                     (rho:int list)` THEN
  SUBGOAL_THEN
   `monotone_list (m - list_length k) nu /\
    list_length (nu:int list) = list_length (rho:int list) /\
    LENGTH nu = LENGTH rho /\
    abstract_member B (m - list_length k) (abstract_simplex x) /\
    abstract_action B m (Absm (Dgop k) x) rho =
    abstract_action B (m - list_length k) (abstract_simplex x) nu`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "nu" THEN REWRITE_TAC[LENGTH_COMPOSE_MONOTONE] THEN
    MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC MONOTONE_LIST_COMPOSE THEN
      ASM_REWRITE_TAC[INT_ARITH `(m + &1) - &1 = m`];
      DISCH_TAC] THEN
    REWRITE_TAC[abstract_simplex; ABSTRACT_MEMBER_ABSM;
      ABSTRACT_ACTION_ABSM; degeneracy_valid; decreasing_nonnegative;
      degeneracy_length; ISPEC `[]:int list` list_length; LENGTH;
      INT_SUB_RZERO; DEGENERACY_SURJECTION_IDENTITY] THEN
    ASM_SIMP_TAC[COMPOSE_MONOTONE_IDENTITY];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[TWIST_ABSM; degeneracy_indices;
    degeneracy_length] THEN
  COND_CASES_TAC THENL
   [MP_TAC(SPECL [`m:int`;
     `k:int list`] DEGENERACY_SURJECTION_STEP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(CONJUNCT2 ENDS_WITH_STEP_COMPOSE) THEN
    DISCH_THEN(MP_TAC o SPECL [`m - list_length (k:int list)`; `m:int`;
      `degeneracy_surjection m (Dgop k)`; `rho:int list`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `2 <= LENGTH (rho:int list)` ASSUME_TAC THENL
     [ASM_MESON_TAC[ends_with_step]; ALL_TAC] THEN
    MP_TAC(SPECL [`B:simplicial_set`; `G:simplicial_group`;
      `tau:int->simplex->abstract_simplex`; `m - list_length
        (k:int list)`;
      `abstract_simplex x`; `nu:int list`] TWIST_REPEATS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(SPECL [`G:simplicial_group`; `m - &1`; `simplicial_unit
      G (m - &1)`;
      `simplicial_unit G (m - &1)`; `BUTLAST (rho:int list)`]
      SIMPLICIAL_GROUP_ACTION) THEN
    ASM_SIMP_TAC[SIMPLICIAL_UNIT_MEMBER; INT_ARITH `&1 <= m
      ==> &0 <= m - &1`] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN
    AP_TERM_TAC THEN
    ASM_SIMP_TAC[list_length; GSYM INT_OF_NUM_SUB;
      ARITH_RULE `2 <= l ==> 1 <= l`] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`m:int`; `k:int list`] DEGENERACY_SURJECTION_STEP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`m - &1`; `Dgop k`] DEGENERACY_SURJECTION_GENERAL) THEN
  ASM_REWRITE_TAC[degeneracy_length; INT_ARITH `&0 <= m - &1
    <=> &1 <= m`;
    INT_ARITH `(m - &1) - l = (m - l) - &1`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= m - list_length (k:int list)` ASSUME_TAC THENL
   [MP_TAC(MATCH_MP MONOTONE_LIST_RANGE (ASSUME
     `monotone_list ((m - list_length (k:int list)) - &1)
        (degeneracy_surjection (m - &1) (Dgop k))`)) THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(CONJUNCT1 ENDS_WITH_STEP_COMPOSE) THEN
  DISCH_THEN(MP_TAC o SPECL [`m - list_length (k:int list)`; `m:int`;
    `degeneracy_surjection m (Dgop k)`; `rho:int list`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th -> MP_TAC(SPEC `nu:int list` (MP th (ASSUME
    `&1 <= m - list_length (k:int list)`)))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`group_simplicial_set G`;
    `(m - list_length (k:int list)) - &1`;
    `tau (m - list_length (k:int list)) (x:simplex):abstract_simplex`]
    ACTION_ELEMENTARY) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`m - &1`;
    `Dgop k`] o last o CONJUNCTS) THEN
  ASM_REWRITE_TAC[degeneracy_length;
    INT_ARITH `(m - &1) - l = (m - l) - &1`] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`group_simplicial_set G`;
    `(m - list_length (k:int list)) - &1`;
    `tau (m - list_length (k:int list)) (x:simplex):abstract_simplex`;
    `degeneracy_surjection (m - &1) (Dgop k)`; `BUTLAST (rho:int list)`]
    ACTION_COMPOSE) THEN
  ASM_SIMP_TAC[INT_ARITH `((m - &1) + &1) - &1 = m - &1`]);;

(* the claim for a non-degenerate k-simplex x, k >= 1, from (c) for the
   abstract members of dimension k - 1 (the induction step of (c)) *)
let SIMPLEX_TWIST_ACTION_STEP = prove
 (`!B G tau k x nu.
     valid_twisting_operator (Twist B G tau) /\
     simplicial_member B k x /\ &1 <= k /\
     monotone_list k nu /\ ends_with_step k nu /\
     (&2 <= k
      ==> !a rho. abstract_member B (k - &1) a /\
                  monotone_list (k - &1) rho /\
                  ends_with_step (k - &1) rho
                  ==> twist (Twist B G tau) (list_length rho - &1)
                        (abstract_action B (k - &1) a rho) =
                      abstract_action (group_simplicial_set G)
                        ((k - &1) - &1)
                        (twist (Twist B G tau) (k - &1) a)
                        (BUTLAST rho))
     ==> twist (Twist B G tau) (list_length nu - &1)
           (abstract_action B k (abstract_simplex x) nu) =
         abstract_action (group_simplicial_set G) (k - &1) (tau k x)
           (BUTLAST nu)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `valid_twisting_operator (Twist B G tau)`) THEN
  REWRITE_TAC[valid_twisting_operator] THEN STRIP_TAC THEN
  ASSUME_TAC(CONJUNCT1(MATCH_MP VALID_SIMPLICIAL_GROUP_LAWS
    (ASSUME `valid_simplicial_group G`))) THEN
  MP_TAC(SPECL [`k:int`; `nu:int list`] ENDS_WITH_STEP_FRONT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `2 <= LENGTH (nu:int list)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ends_with_step]; ALL_TAC] THEN
  SUBGOAL_THEN
   `abstract_member (group_simplicial_set G) (k - &1)
      ((tau:int->simplex->abstract_simplex) k x)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `surjective_onto k (nu:int list)` THENL
   [MP_TAC(ISPECL [`B:simplicial_set`; `k:int`; `x:simplex`;
     `nu:int list`]
      ACTION_SURJECTION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(SPECL [`k:int`; `nu:int list`] SURJECTION_REPEATS) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `r = monotone_repeats (&0) (nu:int list)` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `&1 <= list_length (nu:int list) - &1` ASSUME_TAC THENL
     [UNDISCH_TAC `2 <= LENGTH (nu:int list)` THEN
      REWRITE_TAC[list_length; GSYM INT_OF_NUM_LE] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPECL [`list_length (nu:int list) - &1`; `r:int list`]
      DEGENERACY_SURJECTION_STEP) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `MEM (list_length (nu:int list) - &1 - &1) r` THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `ends_with_step k (nu:int list)` THEN
      ASM_SIMP_TAC[ends_with_step; repeats_at; list_length;
        INT_ARITH `(l - &1) - &1 = l - &2`; INT_OF_NUM_SUB;
        NUM_OF_INT_OF_NUM; LAST_EL; GSYM LENGTH_EQ_NIL;
        ARITH_RULE `2 <= l ==> ~(l = 0)`;
        ARITH_RULE `2 <= l ==> SUC (l - 2) = l - 1`] THEN
      INT_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[TWIST_ABSM; degeneracy_indices; degeneracy_length;
      INT_ARITH `l - (l - k) = k:int`] THEN
    MP_TAC(ISPECL [`group_simplicial_set G`; `k - &1`;
      `(tau:int->simplex->abstract_simplex) k x`]
      ACTION_ELEMENTARY) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`list_length (nu:int list) - &1 - &1`;
      `Dgop r`] o last o CONJUNCTS) THEN
    ASM_REWRITE_TAC[degeneracy_length] THEN
    ANTS_TAC THENL [INT_ARITH_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    REFL_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `v:int` STRIP_ASSUME_TAC o
    REWRITE_RULE[surjective_onto; NOT_FORALL_THM; NOT_IMP]) THEN
  MP_TAC(SPECL [`k:int`; `nu:int list`;
    `v:int`] ENDS_WITH_STEP_LOWER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:int`; `nu:int list`; `v:int`] LOWER_MONOTONE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `nu1 = lower_monotone v (nu:int list)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (ASSUME_TAC o SYM))) THEN
  SUBGOAL_THEN `&2 <= k` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`k:int`; `v:int`] FACE_MONOTONE_FACTS) THEN
  ASM_SIMP_TAC[INT_ARITH `v <= k - &2 ==> v <= k`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k - &1`; `v:int`] FACE_MONOTONE_FACTS) THEN
  ASM_SIMP_TAC[INT_ARITH `v <= k - &2 ==> v <= k - &1`;
    INT_ARITH `&2 <= k ==> &1 <= k - &1`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k - &1`; `nu1:int list`] ENDS_WITH_STEP_FRONT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `abstract_member B k (abstract_simplex x) /\
    abstract_member B (k - &1) (face B v k x)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
     [REWRITE_TAC[abstract_simplex; ABSTRACT_MEMBER_ABSM;
        degeneracy_valid; decreasing_nonnegative; degeneracy_length;
        list_length; LENGTH; INT_SUB_RZERO] THEN
      ASM_REWRITE_TAC[];
      DISCH_TAC THEN
      MP_TAC(ISPECL [`B:simplicial_set`; `k:int`; `abstract_simplex x`;
        `v:int`] ABSTRACT_FACE_AS_ACTION) THEN
      ASM_SIMP_TAC[INT_ARITH `v <= k - &2 ==> v <= k`] THEN
      DISCH_THEN(MP_TAC o CONJUNCT2) THEN
      REWRITE_TAC[abstract_simplex; ABSTRACT_FACE_NONDEGENERATE]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abstract_action B k (abstract_simplex x) nu =
    abstract_action B (k - &1) (face B v k x) nu1`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check
      (fun th -> rand(concl th) = `nu:int list`)) THEN
    MP_TAC(ISPECL [`B:simplicial_set`; `k:int`; `abstract_simplex x`;
      `face_monotone k v`; `nu1:int list`] ACTION_COMPOSE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`B:simplicial_set`; `k:int`; `abstract_simplex x`;
      `v:int`] ABSTRACT_FACE_AS_ACTION) THEN
    ASM_SIMP_TAC[INT_ARITH `v <= k - &2 ==> v <= k`] THEN
    REWRITE_TAC[abstract_simplex; ABSTRACT_FACE_NONDEGENERATE] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `list_length (nu:int list) = list_length (nu1:int list)`
  SUBST1_TAC THENL [ASM_REWRITE_TAC[list_length]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`face B v k x`; `nu1:int list`] o
    C MP (ASSUME `&2 <= k`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `twist (Twist B G tau) (k - &1) (face B v k x) =
    abstract_action (group_simplicial_set G) (k - &1)
      ((tau:int->simplex->abstract_simplex) k x) (face_monotone
        (k - &1) v)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`group_simplicial_set G`; `k - &1`;
      `(tau:int->simplex->abstract_simplex) k x`; `v:int`]
      ABSTRACT_FACE_AS_ACTION) THEN
    ASM_SIMP_TAC[INT_ARITH `v <= k - &2 ==> v <= k - &1`;
      INT_ARITH `&2 <= k ==> &1 <= k - &1`] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
    CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`group_simplicial_set G`; `k - &1`;
    `(tau:int->simplex->abstract_simplex) k x`;
      `face_monotone (k - &1) v`;
    `BUTLAST (nu1:int list)`] ACTION_COMPOSE) THEN
  ASM_REWRITE_TAC[]);;

(* the claim for non-degenerate simplices: tau_n (x . nu) = tau x . nu^-
   when nu : [n] -> [k] ends with a step; by induction on k, with
   TWIST_ACTION_REDUCE for the abstract members of dimension k - 1 *)
let SIMPLEX_TWIST_ACTION = prove
 (`!B G tau k x nu.
     valid_twisting_operator (Twist B G tau) /\
     simplicial_member B k x /\ &1 <= k /\
     monotone_list k nu /\ ends_with_step k nu
     ==> twist (Twist B G tau) (list_length nu - &1)
           (abstract_action B k (abstract_simplex x) nu) =
         abstract_action (group_simplicial_set G) (k - &1) (tau k x)
           (BUTLAST nu)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `!N k x nu.
      k <= &N /\
      valid_twisting_operator (Twist B G tau) /\
      simplicial_member B k x /\ &1 <= k /\
      monotone_list k nu /\ ends_with_step k nu
      ==> twist (Twist B G tau) (list_length nu - &1)
            (abstract_action B k (abstract_simplex x) nu) =
          abstract_action (group_simplicial_set G) (k - &1) (tau k x)
            (BUTLAST nu)`
   (fun th -> MESON_TAC[th; INT_OF_NUM_OF_INT; INT_LE_REFL;
                        INT_ARITH `&1 <= k ==> &0 <= k`]) THEN
  INDUCT_TAC THENL
   [MESON_TAC[INT_ARITH `~(k <= &0 /\ &1 <= k)`]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SIMPLEX_TWIST_ACTION_STEP THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC(MESON[ABSM_CASES]
   `(!d y. P (Absm d y)) ==> !a. P a`) THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TWIST_ACTION_REDUCE THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_TAC THEN GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MP_TAC(SPEC `d:degeneracy` DEGENERACY_LENGTH_NONNEG) THEN
    UNDISCH_TAC `k <= &(SUC N)` THEN
    REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN INT_ARITH_TAC;
    ASM_MESON_TAC[ABSTRACT_MEMBER_ABSM]]);;

(* (c) tau commutes with the lists that end with a step *)
let TWIST_ACTION = prove
 (`!B G tau m a rho.
     valid_twisting_operator (Twist B G tau) /\ abstract_member B m a /\
     &1 <= m /\ monotone_list m rho /\ ends_with_step m rho
     ==> twist (Twist B G tau) (list_length rho - &1)
           (abstract_action B m a rho) =
         abstract_action (group_simplicial_set G) (m - &1)
           (twist (Twist B G tau) m a) (BUTLAST rho)`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPEC `a:abstract_simplex` ABSM_CASES) THEN
  DISCH_THEN(X_CHOOSE_THEN `d:degeneracy` (X_CHOOSE_THEN `y:simplex`
    SUBST1_TAC)) THEN
  STRIP_TAC THEN MATCH_MP_TAC TWIST_ACTION_REDUCE THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC SIMPLEX_TWIST_ACTION THEN
  ASM_MESON_TAC[ABSTRACT_MEMBER_ABSM]);;

(* (d) the faces d_i with i <= n - 2, the degeneracies, and the last
   vertex of tau a *)
let TWIST_FACES_DEGENERACIES = prove
 (`!B G tau n a.
     valid_twisting_operator (Twist B G tau) /\ abstract_member B n a /\
     &1 <= n
     ==> (!i. &2 <= n /\ &0 <= i /\ i <= n - &2
              ==> abstract_face (group_simplicial_set G) i (n - &1)
                    (twist (Twist B G tau) n a) =
                  twist (Twist B G tau) (n - &1) (abstract_face
                    B i n a)) /\
         (!m j. degeneracy_valid (m - &1) j /\
                m - degeneracy_length j = n
                ==> twist (Twist B G tau) m (degenerate j a) =
                    degenerate j (twist (Twist B G tau) n a)) /\
         abstract_action (group_simplicial_set G) (n - &1)
           (twist (Twist B G tau) n a) [n - &1] =
         twist (Twist B G tau) (&1)
           (abstract_action B n a [n - &1; n])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `valid_twisting_operator (Twist B G tau)`) THEN
  REWRITE_TAC[valid_twisting_operator] THEN STRIP_TAC THEN
  ASSUME_TAC(CONJUNCT1(MATCH_MP VALID_SIMPLICIAL_GROUP_LAWS
    (ASSUME `valid_simplicial_group G`))) THEN
  MP_TAC(SPECL [`B:simplicial_set`; `G:simplicial_group`;
    `tau:int->simplex->abstract_simplex`; `n:int`; `a:abstract_simplex`]
    TWIST_MEMBER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(CONJUNCT1 ELEMENTARY_STEPS) THEN
    DISCH_THEN(MP_TAC o SPECL [`n:int`; `i:int`]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`n:int`; `i:int`] FACE_MONOTONE_FACTS) THEN
    ASM_SIMP_TAC[INT_ARITH `i <= n - &2 ==> i <= n`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`B:simplicial_set`; `n:int`; `a:abstract_simplex`;
      `i:int`] ABSTRACT_FACE_AS_ACTION) THEN
    ASM_SIMP_TAC[INT_ARITH `i <= n - &2 ==> i <= n`] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL [`group_simplicial_set G`; `n - &1`;
      `twist (Twist B G tau) n a`;
        `i:int`] ABSTRACT_FACE_AS_ACTION) THEN
    ASM_SIMP_TAC[INT_ARITH `i <= n - &2 ==> i <= n - &1`;
      INT_ARITH `&2 <= n ==> &1 <= n - &1`] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    MP_TAC(SPECL [`B:simplicial_set`; `G:simplicial_group`;
      `tau:int->simplex->abstract_simplex`; `n:int`;
        `a:abstract_simplex`;
      `face_monotone n i`] TWIST_ACTION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC;
    REPEAT GEN_TAC THEN
    MP_TAC(SPEC `j:degeneracy` DGOP_CASES) THEN
    DISCH_THEN(X_CHOOSE_THEN `l:int list` SUBST1_TAC) THEN
    REWRITE_TAC[degeneracy_length] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `degeneracy_valid m (Dgop l) /\ ~MEM (m - &1) l /\ &1 <= m`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `degeneracy_valid (m - &1) (Dgop l)` THEN
      REWRITE_TAC[DEGENERACY_VALID_PAIRWISE; GSYM ALL_MEM] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [ASM_MESON_TAC[INT_ARITH `x < m - &1 ==> x < m`];
        ASM_MESON_TAC[INT_LT_REFL];
        MP_TAC(SPEC `Dgop l` DEGENERACY_LENGTH_NONNEG) THEN
        REWRITE_TAC[degeneracy_length] THEN ASM_ARITH_TAC];
      ALL_TAC] THEN
    MP_TAC(SPECL [`m:int`;
      `l:int list`] DEGENERACY_SURJECTION_STEP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`m:int`; `Dgop l`] DEGENERACY_SURJECTION_GENERAL) THEN
    ASM_SIMP_TAC[degeneracy_length; INT_ARITH `&1 <= m
      ==> &0 <= m`] THEN
    STRIP_TAC THEN
    MP_TAC(SPECL [`B:simplicial_set`; `G:simplicial_group`;
      `tau:int->simplex->abstract_simplex`; `n:int`;
        `a:abstract_simplex`;
      `degeneracy_surjection m (Dgop l)`] TWIST_ACTION) THEN
    ASM_REWRITE_TAC[INT_ARITH `(m + &1) - &1 = m`] THEN
    MP_TAC(ISPECL [`B:simplicial_set`; `n:int`; `a:abstract_simplex`]
      ACTION_ELEMENTARY) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`m:int`;
      `Dgop l`] o last o CONJUNCTS) THEN
    ASM_REWRITE_TAC[degeneracy_length] THEN DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`group_simplicial_set G`; `n - &1`;
      `twist (Twist B G tau) n a`] ACTION_ELEMENTARY) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`m - &1`;
      `Dgop l`] o last o CONJUNCTS) THEN
    ASM_REWRITE_TAC[degeneracy_length] THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN ACCEPT_TAC];
    MP_TAC(CONJUNCT2 ELEMENTARY_STEPS) THEN
    DISCH_THEN(MP_TAC o SPEC `n:int`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`B:simplicial_set`; `G:simplicial_group`;
      `tau:int->simplex->abstract_simplex`; `n:int`;
        `a:abstract_simplex`;
      `[n - &1; n]`] TWIST_ACTION) THEN
    ASM_REWRITE_TAC[list_length; LENGTH; ARITH_RULE `SUC(SUC
      0) = 2`] THEN
    CONV_TAC(ONCE_DEPTH_CONV INT_REDUCE_CONV) THEN
    DISCH_THEN(ACCEPT_TAC o SYM)]);;

(* (b) with the length of rho as an integer: tau_n (a . rho) is the unit
   when rho : [n] -> [m] repeats at n - 1 *)
let TWIST_REPEATS_INT = prove
 (`!B G tau m n a rho.
     valid_twisting_operator (Twist B G tau) /\ abstract_member B m a /\
     monotone_list m rho /\ list_length rho = n + &1 /\ &1 <= n /\
     repeats_at rho (num_of_int (n - &1))
     ==> twist (Twist B G tau) n (abstract_action B m a rho) =
         simplicial_unit G (n - &1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `2 <= LENGTH (rho:int list) /\ LENGTH rho - 2 = num_of_int (n - &1)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `list_length (rho:int list) = n + &1` THEN
    REWRITE_TAC[list_length] THEN DISCH_TAC THEN
    SUBGOAL_THEN `2 <= LENGTH (rho:int list)` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `n - &1 = &(LENGTH (rho:int list) - 2)`
      SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB] THEN ASM_ARITH_TAC;
      REWRITE_TAC[NUM_OF_INT_OF_NUM]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`B:simplicial_set`; `G:simplicial_group`;
    `tau:int->simplex->abstract_simplex`; `m:int`; `a:abstract_simplex`;
    `rho:int list`] TWIST_REPEATS) THEN
  ASM_REWRITE_TAC[INT_ARITH `(n + &1) - &1 = n
    /\ (n + &1) - &2 = n - &1`]);;

(* p . (p^-1 . r) = r in a valid simplicial group *)
let SIMPLICIAL_PRODUCT_CANCEL = prove
 (`!G n p r.
     valid_simplicial_group G /\
     abstract_member (group_simplicial_set G) n p /\
     abstract_member (group_simplicial_set G) n r
     ==> simplicial_product G n p
           (simplicial_product G n (simplicial_inverse G n p) r) = r`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `G:simplicial_group` VALID_SIMPLICIAL_GROUP_LAWS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`G:simplicial_group`; `n:int`; `p:abstract_simplex`]
    SIMPLICIAL_GROUP_UNIT_INVERSE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `simplicial_product G n
      (simplicial_product G n p (simplicial_inverse G n p)) r` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_MESON_TAC[];
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]);;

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
  REPEAT GEN_TAC THEN
  MP_TAC(SPEC `a:abstract_simplex` ABSM_CASES) THEN
  DISCH_THEN(X_CHOOSE_THEN `d:degeneracy` (X_CHOOSE_THEN `x:simplex`
    SUBST1_TAC)) THEN
  MP_TAC(SPEC `d:degeneracy` DGOP_CASES) THEN
  DISCH_THEN(X_CHOOSE_THEN `k:int list` SUBST1_TAC) THEN
  STRIP_TAC THEN
  MP_TAC(ASSUME `valid_twisting_operator (Twist B G tau)`) THEN
  REWRITE_TAC[valid_twisting_operator] THEN STRIP_TAC THEN
  ASSUME_TAC(CONJUNCT1(MATCH_MP VALID_SIMPLICIAL_GROUP_LAWS
    (ASSUME `valid_simplicial_group G`))) THEN
  MP_TAC(ASSUME `abstract_member B n (Absm (Dgop k) x)`) THEN
  REWRITE_TAC[ABSTRACT_MEMBER_ABSM; degeneracy_length] THEN
  ABBREV_TAC `m = n - list_length (k:int list)` THEN STRIP_TAC THEN
  ABBREV_TAC `rho = degeneracy_surjection n (Dgop k)` THEN
  MP_TAC(SPECL [`n:int`; `Dgop k`] DEGENERACY_SURJECTION_GENERAL) THEN
  ASM_SIMP_TAC[degeneracy_length; INT_ARITH `&2 <= n ==> &0 <= n`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `abstract_member B m (abstract_simplex x)`
    ASSUME_TAC THENL
   [ASM_REWRITE_TAC[abstract_simplex; ABSTRACT_MEMBER_ABSM;
      degeneracy_valid; decreasing_nonnegative; degeneracy_length;
      list_length; LENGTH; INT_SUB_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abstract_action B m (abstract_simplex x) rho = Absm (Dgop k) x`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`B:simplicial_set`; `m:int`; `abstract_simplex x`]
      ACTION_ELEMENTARY) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`n:int`;
      `Dgop k`] o last o CONJUNCTS) THEN
    ASM_REWRITE_TAC[degeneracy_length] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[abstract_simplex; degenerate] THEN
    ASM_MESON_TAC[COMPOSE_DEGENERACIES_RIGHT_IDENTITY;
      INT_ARITH `&2 <= n ==> &0 <= n`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. &0 <= i /\ i <= n
        ==> abstract_face B i n (Absm (Dgop k) x) =
            abstract_action B m (abstract_simplex x)
              (compose_monotone rho (face_monotone n i)) /\
            abstract_member B (n - &1)
              (abstract_face B i n (Absm (Dgop k) x))`
  ASSUME_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`B:simplicial_set`; `n:int`; `Absm (Dgop k) x`;
      `i:int`] ABSTRACT_FACE_AS_ACTION) THEN
    ASM_SIMP_TAC[INT_ARITH `&2 <= n ==> &1 <= n`] THEN
    DISCH_THEN(K ALL_TAC) THEN
    MP_TAC(SPECL [`n:int`; `i:int`] FACE_MONOTONE_FACTS) THEN
    ASM_SIMP_TAC[INT_ARITH `&2 <= n ==> &1 <= n`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`B:simplicial_set`; `m:int`; `abstract_simplex x`;
      `rho:int list`; `face_monotone n i`] ACTION_COMPOSE) THEN
    ASM_REWRITE_TAC[INT_ARITH `(n + &1) - &1 = n`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= n /\ n <= n /\ &0 <= n - &1 /\ n - &1 <= n /\ &1 <= n - &1 /\
    &1 <= n /\ n - &1 - &1 = n - &2 /\ &0 <= n - &2`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `&2 <= n` THEN INT_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `MEM (n - &1) (k:int list)` THENL
   [REWRITE_TAC[TWIST_ABSM; degeneracy_indices;
      ASSUME `MEM (n - &1) (k:int list)`] THEN
    MP_TAC(SPECL [`G:simplicial_group`; `n - &1`;
      `simplicial_unit G (n - &1)`; `simplicial_unit G (n - &1)`]
      SIMPLICIAL_GROUP_FACES_DEGENERACIES) THEN
    SIMP_TAC[SIMPLICIAL_UNIT_MEMBER; ASSUME `valid_simplicial_group G`;
      ASSUME `&0 <= n - &1`] THEN
    DISCH_THEN(MP_TAC o SPEC `n - &1` o CONJUNCT1) THEN
    REWRITE_TAC[INT_LE_REFL; ASSUME `&0 <= n - &1`;
      ASSUME `&1 <= n - &1`] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN
    REWRITE_TAC[ASSUME `n - &1 - &1 = n - &2`] THEN
    SUBGOAL_THEN
     `abstract_face B n n (Absm (Dgop k) x) =
      abstract_face B (n - &1) n (Absm (Dgop k) x)`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM(fun th -> MP_TAC(SPEC `n:int` th) THEN
        MP_TAC(SPEC `n - &1` th)) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
      AP_TERM_TAC THEN MATCH_MP_TAC REPEATS_LAST_FACES THEN
      EXISTS_TAC `m:int` THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL [`n:int`;
        `k:int list`] DEGENERACY_SURJECTION_STEP) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPECL [`G:simplicial_group`; `n - &2`;
      `twist (Twist B G tau) (n - &1)
         (abstract_face B (n - &1) n (Absm (Dgop k) x))`]
      SIMPLICIAL_GROUP_UNIT_INVERSE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      SUBST1_TAC(SYM(ASSUME `n - &1 - &1 = n - &2`)) THEN
      MATCH_MP_TAC TWIST_MEMBER THEN ASM_SIMP_TAC[];
      SIMP_TAC[]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> MP_TAC(SPEC `n:int` th) THEN
    MP_TAC(SPEC `n - &1` th)) THEN
  REWRITE_TAC[ASSUME `&0 <= n`; ASSUME `n <= n`; ASSUME `&0 <= n - &1`;
    ASSUME `n - &1 <= n`] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  MP_TAC(SPECL [`n:int`; `k:int list`] DEGENERACY_SURJECTION_STEP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `rho1 = degeneracy_surjection (n - &1) (Dgop k)` THEN
  MP_TAC(SPECL [`n - &1`; `Dgop k`] DEGENERACY_SURJECTION_GENERAL) THEN
  ASM_REWRITE_TAC[degeneracy_length;
    INT_ARITH `(n - &1) - l = (n - l) - &1`;
    INT_ARITH `(n - &1) + &1 = n`] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`m:int`; `rho:int list`] ENDS_WITH_STEP_FRONT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `twist (Twist B G tau) n (Absm (Dgop k) x) =
    abstract_action (group_simplicial_set G) (m - &1)
      ((tau:int->simplex->abstract_simplex) m x) rho1`
  SUBST1_TAC THENL
   [MP_TAC(SPECL [`B:simplicial_set`; `G:simplicial_group`;
      `tau:int->simplex->abstract_simplex`; `m:int`;
        `abstract_simplex x`;
      `rho:int list`] TWIST_ACTION) THEN
    ASM_REWRITE_TAC[TWIST_ABSTRACT_SIMPLEX;
      INT_ARITH `(n + &1) - &1 = n`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abstract_member (group_simplicial_set G) (m - &1)
      ((tau:int->simplex->abstract_simplex) m x)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`n:int`; `n:int`] FACE_MONOTONE_FACTS) THEN
  MP_TAC(SPECL [`n:int`; `n - &1`] FACE_MONOTONE_FACTS) THEN
  MP_TAC(SPECL [`n - &1`; `n - &1`] FACE_MONOTONE_FACTS) THEN
  ASM_REWRITE_TAC[INT_LE_REFL] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `abstract_face (group_simplicial_set G) (n - &1) (n - &1)
      (abstract_action (group_simplicial_set G) (m - &1)
         ((tau:int->simplex->abstract_simplex) m x) rho1) =
    abstract_action (group_simplicial_set G) (m - &1) (tau m x)
      (compose_monotone rho1 (face_monotone (n - &1) (n - &1))) /\
    abstract_member (group_simplicial_set G) (n - &2)
      (abstract_action (group_simplicial_set G) (m - &1) (tau m x)
        (compose_monotone rho1 (face_monotone (n - &1) (n - &1))))`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `abstract_action (group_simplicial_set G) (n - &1)
        (abstract_action (group_simplicial_set G) (m - &1)
           ((tau:int->simplex->abstract_simplex) m x) rho1)
        (face_monotone (n - &1) (n - &1)) =
      abstract_action (group_simplicial_set G) (m - &1) (tau m x)
        (compose_monotone rho1 (face_monotone (n - &1) (n - &1)))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`group_simplicial_set G`; `m - &1`;
        `(tau:int->simplex->abstract_simplex) m x`; `rho1:int list`;
        `face_monotone (n - &1) (n - &1)`] ACTION_COMPOSE) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`group_simplicial_set G`; `n - &1`;
      `abstract_action (group_simplicial_set G) (m - &1)
         ((tau:int->simplex->abstract_simplex) m x) rho1`; `n - &1`]
      ABSTRACT_FACE_AS_ACTION) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[INT_LE_REFL] THEN
      MP_TAC(ISPECL [`group_simplicial_set G`; `m - &1`;
        `(tau:int->simplex->abstract_simplex) m x`; `rho1:int list`]
        ACTION_MEMBER) THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th] THEN
        MP_TAC(CONJUNCT2 th) THEN REWRITE_TAC[CONJUNCT1 th])];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `MEM (n - &2) (k:int list)` THENL
   [MP_TAC(SPECL [`n - &1`;
     `k:int list`] DEGENERACY_SURJECTION_STEP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`m:int`; `n:int`; `rho:int list`]
      ENDS_WITH_STEP_FACES) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(MP_TAC o last o CONJUNCTS)] THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`B:simplicial_set`; `G:simplicial_group`;
      `tau:int->simplex->abstract_simplex`; `m:int`; `n - &1`;
      `abstract_simplex x`; `compose_monotone rho (face_monotone n n)`]
      TWIST_REPEATS_INT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[LENGTH_COMPOSE_MONOTONE;
        INT_ARITH `(n - &1) + &1 = n`] THEN
      MATCH_MP_TAC MONOTONE_LIST_COMPOSE THEN
      ASM_REWRITE_TAC[INT_ARITH `(n + &1) - &1 = n`];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(SPECL [`B:simplicial_set`; `G:simplicial_group`;
      `tau:int->simplex->abstract_simplex`; `m:int`;
        `abstract_simplex x`;
      `compose_monotone rho (face_monotone n (n - &1))`]
        TWIST_ACTION) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONOTONE_LIST_COMPOSE THEN
      ASM_REWRITE_TAC[INT_ARITH `(n + &1) - &1 = n`];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[LENGTH_COMPOSE_MONOTONE;
      TWIST_ABSTRACT_SIMPLEX] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(SPEC `G:simplicial_group` VALID_SIMPLICIAL_GROUP_LAWS) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`n - &1`; `k:int list`] DEGENERACY_SURJECTION_STEP) THEN
  ASM_REWRITE_TAC[INT_ARITH `(n - &1) - l = (n - l) - &1`] THEN
  STRIP_TAC THEN
  ABBREV_TAC `rho2 = degeneracy_surjection (n - &2) (Dgop k)` THEN
  MP_TAC(SPECL [`n - &2`; `Dgop k`] DEGENERACY_SURJECTION_GENERAL) THEN
  ASM_REWRITE_TAC[degeneracy_length;
    INT_ARITH `(n - &2) - l = (n - l) - &2`;
    INT_ARITH `(n - &2) + &1 = n - &1`] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`m - &1`; `rho1:int list`] ENDS_WITH_STEP_FRONT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&2 <= m /\ m - &1 - &1 = m - &2` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `&1 <= m - &1` THEN INT_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`m:int`; `n:int`; `rho:int list`]
    ENDS_WITH_STEP_FACES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`m - &1`; `n - &1`; `rho1:int list`]
    ENDS_WITH_STEP_FACES) THEN
  ASM_REWRITE_TAC[INT_ARITH `(n - &1) + &1 = n`] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(SPECL [`m - &1`; `m - &1`] FACE_MONOTONE_FACTS) THEN
  ASM_REWRITE_TAC[INT_LE_REFL; INT_ARITH `&0 <= m - &1
    <=> &1 <= m`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!j. &0 <= j /\ j <= m
        ==> abstract_action B m (abstract_simplex x)
              (compose_monotone (face_monotone m j) rho1) =
            abstract_action B (m - &1) (face B j m x) rho1 /\
            abstract_member B (m - &1) (face B j m x)`
  ASSUME_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`m:int`; `j:int`] FACE_MONOTONE_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`B:simplicial_set`; `m:int`; `abstract_simplex x`;
      `j:int`] ABSTRACT_FACE_AS_ACTION) THEN
    ASM_REWRITE_TAC[abstract_simplex; ABSTRACT_FACE_NONDEGENERATE] THEN
    REWRITE_TAC[GSYM abstract_simplex] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o SYM) ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`B:simplicial_set`; `m:int`; `abstract_simplex x`;
      `face_monotone m j`; `rho1:int list`] ACTION_COMPOSE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. &0 <= j /\ j <= m
        ==> twist (Twist B G tau) (n - &1)
              (abstract_action B m (abstract_simplex x)
                 (compose_monotone (face_monotone m j) rho1)) =
            abstract_action (group_simplicial_set G) (m - &2)
              (twist (Twist B G tau) (m - &1) (face B j m x)) rho2 /\
            abstract_member (group_simplicial_set G) (m - &2)
              (twist (Twist B G tau) (m - &1) (face B j m x))`
  ASSUME_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:int`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(SPECL [`B:simplicial_set`; `G:simplicial_group`;
        `tau:int->simplex->abstract_simplex`; `m - &1`; `face B j m x`;
        `rho1:int list`] TWIST_ACTION) THEN
      ASM_REWRITE_TAC[INT_ARITH `n - &1 = (n - &1) - &1 + &1`] THEN
      ASM_REWRITE_TAC[INT_ARITH `n - &1 - &1 + &1 = n - &1`];
      SUBST1_TAC(SYM(ASSUME `m - &1 - &1 = m - &2`)) THEN
      MATCH_MP_TAC TWIST_MEMBER THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= m /\ m <= m /\ &0 <= m - &1 /\ m - &1 <= m`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `&2 <= m` THEN INT_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ASSUME `compose_monotone rho (face_monotone n n) =
                      compose_monotone (face_monotone m m) rho1`;
              ASSUME `compose_monotone rho (face_monotone n (n - &1)) =
                      compose_monotone (face_monotone m (m - &1)) rho1`;
              ASSUME `compose_monotone rho1
                        (face_monotone (n - &1) (n - &1)) =
                      compose_monotone (face_monotone (m - &1) (m - &1))
                        rho2`] THEN
  FIRST_X_ASSUM(fun th -> MP_TAC(SPEC `m:int` th) THEN
    MP_TAC(SPEC `m - &1` th)) THEN
  REWRITE_TAC[ASSUME `&0 <= m`; ASSUME `m <= m`; ASSUME `&0 <= m - &1`;
    ASSUME `m - &1 <= m`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN
   `abstract_action (group_simplicial_set G) (m - &1)
      ((tau:int->simplex->abstract_simplex) m x)
      (compose_monotone (face_monotone (m - &1) (m - &1)) rho2) =
    abstract_action (group_simplicial_set G) (m - &2)
      (abstract_face (group_simplicial_set G) (m - &1) (m - &1)
         (tau m x)) rho2 /\
    abstract_member (group_simplicial_set G) (m - &2)
      (abstract_face (group_simplicial_set G) (m - &1) (m - &1)
         (tau m x))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`group_simplicial_set G`; `m - &1`;
      `(tau:int->simplex->abstract_simplex) m x`; `m - &1`]
      ABSTRACT_FACE_AS_ACTION) THEN
    ASM_REWRITE_TAC[INT_LE_REFL] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o SYM) ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`group_simplicial_set G`; `m - &1`;
      `(tau:int->simplex->abstract_simplex) m x`;
      `face_monotone (m - &1) (m - &1)`; `rho2:int list`]
      ACTION_COMPOSE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`G:simplicial_group`; `m - &2`;
    `twist (Twist B G tau) (m - &1) (face B m m x)`;
    `abstract_face (group_simplicial_set G) (m - &1) (m - &1)
       ((tau:int->simplex->abstract_simplex) m x)`;
    `rho2:int list`] SIMPLICIAL_GROUP_ACTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `abstract_face (group_simplicial_set G) (m - &1) (m - &1)
      ((tau:int->simplex->abstract_simplex) m x) =
    simplicial_product G (m - &2)
      (simplicial_inverse G (m - &2)
         (twist (Twist B G tau) (m - &1) (face B m m x)))
      (twist (Twist B G tau) (m - &1) (face B (m - &1) m x))`
  SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC SIMPLICIAL_PRODUCT_CANCEL THEN ASM_REWRITE_TAC[]);;
