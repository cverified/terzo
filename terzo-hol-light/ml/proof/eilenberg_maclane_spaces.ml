(* ========================================================================= *)
(* Eilenberg-MacLane spaces (blueprint, section "Classifying spaces and      *)
(* Eilenberg-MacLane spaces", subsection "Eilenberg-MacLane spaces"): the    *)
(* tower of the K(pi, n) consists of spaces, and so K(Z, n) and K(Z/m, n)    *)
(* are spaces.                                                               *)
(* ========================================================================= *)

needs "proof/classifying_spaces.ml";;

(* list_nth of a concatenation, at a position of the first list *)
let LIST_NTH_APPEND_LEFT = prove
 (`!(l:A list) l' i.
     &0 <= i /\ i < list_length l
     ==> list_nth (APPEND l l') i = list_nth l i`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_EXISTS] THEN
  REWRITE_TAC[IMP_CONJ; LEFT_IMP_EXISTS_THM] THEN X_GEN_TAC `k:num` THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[list_length; INT_OF_NUM_LT; LIST_NTH_OF_NUM] THEN
  SIMP_TAC[EL_APPEND]);;

(* the tower of eilenberg_maclane_tower m n is a list of n pairs (ag, s)
   of a valid abelian simplicial group Sab g and a space s with its
   simplicial set F, which is reduced, and whose top complex has no
   differential in degree 1; the group of the element 0 is the nerve,
   and the group of the element i > 0 is the classifying group of that
   of the element i - 1 *)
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
           (eilenberg_maclane_tower m n) /\
         FST (list_nth (eilenberg_maclane_tower m n) (&0)) =
         nerve_group m /\
         (!i. &1 <= i /\ i < n
              ==> FST (list_nth (eilenberg_maclane_tower m n) i) =
                  classifying_group
                    (FST (list_nth (eilenberg_maclane_tower m n)
                       (i - &1))))`,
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
    REWRITE_TAC[LIST_NTH_OF_NUM; EL; HD;
      INT_ARITH `~(&1 <= i /\ i < &1)`] THEN
    MP_TAC(SPEC `m:int` NERVE_SPACE) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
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
  ABBREV_TAC `tw = eilenberg_maclane_tower m (&k + &1)` THEN
  SUBGOAL_THEN
   `MEM (list_nth tw (&k)) (tw:(abelian_simplicial_group#space)list)`
  MP_TAC THENL
   [MATCH_MP_TAC LIST_NTH_MEM THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[GSYM ALL_MEM] o check (fun th ->
    try fst(dest_const(fst(strip_comb(concl th)))) = "ALL"
    with Failure _ -> false)) THEN
  DISCH_THEN(fun th -> DISCH_THEN(MP_TAC o MATCH_MP th)) THEN
  ABBREV_TAC `p = list_nth (tw:(abelian_simplicial_group#space)list)
    (&k)` THEN
  MP_TAC(ISPEC `p:abelian_simplicial_group#space` PAIR_SURJECTIVE) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`ag:abelian_simplicial_group`; `s:space`] THEN
  DISCH_THEN SUBST_ALL_TAC THEN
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
   [UNDISCH_TAC `list_length (tw:(abelian_simplicial_group#space)list) =
                 &k + &1` THEN
    REWRITE_TAC[list_length; ARITH_RULE `SUC 0 = 1`;
      GSYM INT_OF_NUM_ADD] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    (* the groups: the element 0 is still that of the tower for n - 1,
       and the new last one is the classifying group of the old last
       one *)
    CONJ_TAC THENL
     [ASM_SIMP_TAC[LIST_NTH_APPEND_LEFT; INT_LE_REFL;
        INT_ARITH `&0 < &k + &1`];
      ALL_TAC] THEN
    X_GEN_TAC `i:int` THEN STRIP_TAC THEN
    ASM_CASES_TAC `i < &k + &1` THENL
     [ASM_SIMP_TAC[LIST_NTH_APPEND_LEFT;
        INT_ARITH `&1 <= i ==> &0 <= i`;
        INT_ARITH `&1 <= i ==> &0 <= i - &1`;
        INT_ARITH `i < &k + &1 ==> i - &1 < &k + &1`];
      SUBGOAL_THEN
       `i = list_length (tw:(abelian_simplicial_group#space)list)`
      SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[LIST_NTH_APPEND_CONS] THEN
      ASM_SIMP_TAC[LIST_NTH_APPEND_LEFT; INT_POS;
        INT_ARITH `(&k + &1) - &1 = &k`;
          INT_ARITH `&k < &k + &1`]]] THEN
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
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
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
