(* ========================================================================= *)
(* Eilenberg-MacLane spaces (blueprint, section "M7", subsection            *)
(* "Eilenberg-MacLane spaces"): the tower of the K(pi, n) consists of       *)
(* spaces, and so K(Z, n) and K(Z/m, n) are spaces.                          *)
(* ========================================================================= *)

needs "proof/classifying_spaces.ml";;

(* the tower of eilenberg_maclane_tower m n is a list of n pairs (ag, s)
   of a valid abelian simplicial group Sab g and a space s with its
   simplicial set F, which is reduced, and whose top complex has no
   differential in degree 1 *)
let VALID_EILENBERG_MACLANE_TOWER = prove
 (`!m n.
     &0 <= m /\ &1 <= n
     ==> list_length (eilenberg_maclane_tower m n) = n /\
         ALL (\(ag,s). ?g. ag = Sab g /\
                           valid_abelian_simplicial_group ag /\
                           is_space s /\
                           space_simplicial_set
                             s = group_simplicial_set g /\
                           reduced_simplicial_set
                             (group_simplicial_set g) /\
                           degree_one_cycles (space_top s))
           (eilenberg_maclane_tower m n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?k. n = &k + &1` (CHOOSE_THEN SUBST1_TAC) THENL
   [EXISTS_TAC `num_of_int (n - &1)` THEN
    ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_ARITH `&1 <= n
      ==> &0 <= n - &1`]
    THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  POP_ASSUM(K ALL_TAC) THEN SPEC_TAC(`k:num`,`k:num`) THEN
  INDUCT_TAC THENL
   [(* n = 1: the nerve, Theorems VALID_NERVE_GROUP and NERVE_SPACE *)
    ONCE_REWRITE_TAC[eilenberg_maclane_tower] THEN
    REWRITE_TAC[INT_ARITH `&0 + &1 = &1`; INT_LT_REFL] THEN
    REWRITE_TAC[list_length; LENGTH; ALL; ARITH] THEN
    MP_TAC(SPEC `m:int` NERVE_SPACE) THEN
    MP_TAC(SPEC `m:int` VALID_NERVE_GROUP) THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPEC `nerve_group m` (cases
      "abelian_simplicial_group")) THEN
    DISCH_THEN(X_CHOOSE_THEN `g:simplicial_group` ASSUME_TAC) THEN
    ASM_REWRITE_TAC[abelian_group_of] THEN REPEAT STRIP_TAC THEN
    SUBST1_TAC(ISPEC `nerve_space m` (GSYM PAIR)) THEN
    CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN
    EXISTS_TAC `g:simplicial_group` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* n > 1: the last pair of the tower for n - 1, VALID_CLASSIFYING_GROUP
     and IS_SPACE_CLASSIFYING_SPACE *)
  POP_ASSUM STRIP_ASSUME_TAC THEN
  REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN
  ONCE_REWRITE_TAC[eilenberg_maclane_tower] THEN
  REWRITE_TAC[INT_ARITH `~((&k + &1) + &1 < &1)`;
    INT_ARITH `~((&k + &1) + &1 = &1)`;
    INT_ARITH `((&k + &1) + &1) - &1 = &k + &1`;
    INT_ARITH `((&k + &1) + &1) - &2 = &k`] THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  SUBGOAL_THEN
   `MEM (list_nth (eilenberg_maclane_tower m (&k + &1)) (&k))
        (eilenberg_maclane_tower m (&k + &1))`
  MP_TAC THENL
   [MATCH_MP_TAC LIST_NTH_MEM THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[GSYM ALL_MEM]) THEN
  SPEC_TAC(`list_nth (eilenberg_maclane_tower m (&k + &1)) (&k)`,
           `p:abelian_simplicial_group#space`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`ag:abelian_simplicial_group`; `s:space`] THEN
  DISCH_THEN(fun th -> DISCH_THEN(MP_TAC o MATCH_MP th)) THEN
  CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN
  DISCH_THEN(X_CHOOSE_THEN `g:simplicial_group` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  REWRITE_TAC[PAIR_EQ; injectivity "abelian_simplicial_group"] THEN
  CONV_TAC(TOP_DEPTH_CONV UNWIND_CONV) THEN
  REWRITE_TAC[EXISTS_UNIQUE_REFL; SELECT_REFL] THEN
  ASM_REWRITE_TAC[list_length; LENGTH_APPEND; LENGTH;
    ALL_APPEND; ALL] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `list_length (eilenberg_maclane_tower m (&k + &1)) =
                 &k + &1` THEN
    REWRITE_TAC[list_length; ARITH_RULE `SUC 0 = 1`;
      GSYM INT_OF_NUM_ADD] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN
  MP_TAC(ISPEC `classifying_group (Sab g)`
    (cases "abelian_simplicial_group")) THEN
  DISCH_THEN(X_CHOOSE_TAC `g':simplicial_group`) THEN
  EXISTS_TAC `g':simplicial_group` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `g:simplicial_group` VALID_CLASSIFYING_GROUP) THEN
  ASM_REWRITE_TAC[abelian_group_of] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC IS_SPACE_CLASSIFYING_SPACE THEN
  ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[valid_abelian_simplicial_group]);;

(* K(Z, n) (m = 0) and K(Z/m, n) are spaces *)
let IS_SPACE_EILENBERG_MACLANE_SPACE = prove
 (`!m n. &0 <= m /\ &1 <= n ==> is_space (eilenberg_maclane_space m n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`m:int`; `n:int`] VALID_EILENBERG_MACLANE_TOWER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `MEM (list_nth (eilenberg_maclane_tower m n) (n - &1))
        (eilenberg_maclane_tower m n)`
  MP_TAC THENL
   [MATCH_MP_TAC LIST_NTH_MEM THEN ASM_REWRITE_TAC[] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[GSYM ALL_MEM]) THEN
  REWRITE_TAC[eilenberg_maclane_space;
    eilenberg_maclane_group_space] THEN
  SPEC_TAC(`list_nth (eilenberg_maclane_tower m n) (n - &1)`,
           `p:abelian_simplicial_group#space`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`ag:abelian_simplicial_group`; `s:space`] THEN
  DISCH_THEN(fun th -> DISCH_THEN(MP_TAC o MATCH_MP th)) THEN
  CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[]);;
