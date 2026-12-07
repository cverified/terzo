(* ========================================================================= *)
(* Kan's loop group G X and the canonical twisting (blueprint, section      *)
(* "M8", subsection "The loop group of Kan"): the lists of G X, the faces   *)
(* and degeneracies of words given on the letters, the normalization of     *)
(* words, VALID_LOOP_GROUP and VALID_CANONICAL_TWISTING.                    *)
(*                                                                           *)
(* Notation of the statements: X is a valid simplicial set, G is            *)
(* loop_group X, with the simplicial set F = group_simplicial_set G, and    *)
(* t is canonical_twisting X G.  N is normalize_loop n, U is loop_word,     *)
(* <a> is letter_word n a, D_i is loop_face_word X i n and S_j is           *)
(* loop_degeneracy_word j; S_J, for a degeneracy J, is written out as       *)
(* MAP (\(b,e). (degenerate (Dgop J) b,e)).                                 *)
(* ========================================================================= *)

needs "proof/free_groups.ml";;

type_invention_error := true;;
prioritize_int ();;

(* ------------------------------------------------------------------------- *)
(* Definition "Lists of GX".                                                 *)
(* ------------------------------------------------------------------------- *)

(* Definition looplists, bp-m8.tex: a letter of dimension n: an abstract
   member a of X of dimension n + 1 with n not in its degeneracy (not in
   the image of s_n) *)
let loop_letter = new_definition
  `loop_letter X n a <=>
     abstract_member X (n + &1) a /\ ~last_degenerate n a`;;

(* Definition looplists, bp-m8.tex: L_n, the reduced words of letters of
   dimension n, for n >= 0; empty for n < 0 *)
let loop_words = new_definition
  `loop_words X n l <=>
     &0 <= n /\ reduced_word l /\
     ALL (\(a,e:int). loop_letter X n a) l`;;

(* Definition looplists, bp-m8.tex: <a>, the word of an abstract member
   a of X of dimension n + 1: [(a,1)] if n is not in the degeneracy of
   a, and [] if it is *)
let letter_word = new_definition
  `letter_word n a = if last_degenerate n a then [] else [(a,&1)]`;;

(* Definition looplists, bp-m8.tex: D_i, for n >= 1 and 0 <= i <= n: the
   extension of letter_face X i n for i < n and of letter_last_face X n
   for i = n *)
let loop_face_word = new_definition
  `loop_face_word X i n l =
     if i < n then word_extend (letter_face X i n) l
     else word_extend (letter_last_face X n) l`;;

(* Definition looplists, bp-m8.tex: S_j, degenerate_once j on every letter *)
let loop_degeneracy_word = new_definition
  `loop_degeneracy_word j (l:(abstract_simplex#int)list) =
     MAP (\(a,e). (degenerate_once j a,e)) l`;;

(* Definition looplists, bp-m8.tex: the face i n (Loop l) of F is N
   (D_i l), for all i and n by the definitions *)
let LOOP_GROUP_FACE_WORD = prove
 (`!X i n l.
     face (group_simplicial_set (loop_group X)) i n (Loop l) =
     normalize_loop (n - &1) (loop_face_word X i n l)`,
  REWRITE_TAC[loop_group; simplicial_group; group_simplicial_set;
              simplicial_set; face; loop_face_word; word_extend;
              LET_DEF; LET_END_DEF] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[]);;

(* ========================================================================= *)
(* Proofs of the lemmas of proof/loop_groups.ml, each after its helpers.    *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Helpers on the parts of loop_group.                                       *)
(* ------------------------------------------------------------------------- *)

(* a match on an option with a known constructor *)
let OPTION_MATCH_CLAUSES = prove
 (`(!(a:A) (f:A->B) b. (match SOME a with SOME y -> f y | NONE -> b) =
                       f a) /\
   (!(f:A->B) b. (match NONE with SOME y -> f y | NONE -> b) = b)`,
  REPEAT STRIP_TAC THEN CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  REWRITE_TAC[option_DISTINCT; option_INJ; UNWIND_THM1; UNWIND_THM2;
    EXISTS_UNIQUE_REFL; SELECT_REFL; EXISTS_REFL]);;

(* a match on an abstract simplex *)
let ABSM_MATCH = prove
 (`(!a (f:degeneracy->simplex->B).
      (match a with Absm d y -> f d y) =
      f (absm_degeneracy a) (absm_simplex a)) /\
   (!a (f:int list->simplex->B).
      (match a with Absm (Dgop d) y -> f d y) =
      f (degeneracy_indices (absm_degeneracy a)) (absm_simplex a))`,
  CONJ_TAC THEN GEN_TAC THEN
  STRUCT_CASES_TAC(SPEC `a:abstract_simplex` ABSM_CASES) THEN
  STRUCT_CASES_TAC(SPEC `d:degeneracy` DGOP_CASES) THEN
  REWRITE_TAC[absm_degeneracy; absm_simplex; degeneracy_indices] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN REWRITE_TAC[]);;

(* last_degenerate by the indices *)
let LAST_DEGENERATE_INDICES = prove
 (`!n a. last_degenerate n a <=>
         MEM n (degeneracy_indices (absm_degeneracy a))`,
  REWRITE_TAC[last_degenerate; ABSM_MATCH]);;

(* the parts of loop_group: the members are the Loop l with l in L_n and
   no index of [0, n) common to the letters, the base point is Loop [],
   and the product, the inverse and the unit *)
let LOOP_GROUP_PARTS = prove
 (`!X. (!n x. simplicial_member (group_simplicial_set
   (loop_group X)) n x
              <=> ?l. x = Loop l /\ loop_words X n l /\
                      !i. &0 <= i /\ i < n
                          ==> ~ALL (\(a,e:int).
                                MEM i (degeneracy_indices
                                         (absm_degeneracy a))) l) /\
       base_point (group_simplicial_set (loop_group X)) = Loop [] /\
       (!n a b. simplicial_product (loop_group X) n a b =
                normalize_loop n (word_product (loop_word a)
                  (loop_word b))) /\
       (!n a. simplicial_inverse (loop_group X) n a =
              normalize_loop n (word_inverse (loop_word a))) /\
       (!n. simplicial_unit (loop_group X) n =
            degenerate_base_point (group_simplicial_set
              (loop_group X)) n)`,
  GEN_TAC THEN
  REWRITE_TAC[loop_group; simplicial_group; simplicial_set;
    group_simplicial_set; simplicial_member; base_point;
    simplicial_product; simplicial_inverse; simplicial_unit; LET_DEF;
    LET_END_DEF; word_product; word_inverse; ABSM_MATCH] THEN
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(SPEC `x:simplex` (CONJUNCT1 (cases "simplex"))) THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  REWRITE_TAC[distinctness "simplex"; injectivity "simplex";
    UNWIND_THM1] THEN
  REWRITE_TAC[loop_words; reduced_word; loop_letter;
    LAST_DEGENERATE_INDICES; GSYM ALL_MEM; FORALL_PAIR_THM; GSYM EX_MEM;
    LIST_INIT_PROPERTIES] THEN
  REWRITE_TAC[INT_GE; NOT_EXISTS_THM; IMP_CONJ; LEFT_IMP_EXISTS_THM;
    UNWIND_THM2; DE_MORGAN_THM] THEN
  REWRITE_TAC[TAUT `~p \/ ~q <=> q ==> ~p`] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Helpers for Lemma "Letters" (a).                                          *)
(* ------------------------------------------------------------------------- *)

(* the reduced word of the empty word, and the inverses of the empty word
   and of a one-letter word *)
let WORD_NIL_CLAUSES = prove
 (`reduce_word [] = [] /\ word_inverse [] = [] /\
   (!x e. word_inverse [(x,e)] = [(x,--e)]) /\
   (!x e. ~(e = &0) ==> reduce_word [(x,e)] = [(x,e)])`,
  REWRITE_TAC[reduce_word; list_fold_left; REVERSE; word_inverse;
    list_rev_map; MAP; negate_int; APPEND] THEN
  ASM_SIMP_TAC[PUSH_LETTER_CLAUSES; REVERSE; APPEND]);;

(* the empty word to any power is empty *)
let WORD_POWER_NIL = prove
 (`!e. word_power [] e = []`,
  SUBGOAL_THEN `!m. ITER m (word_product []) [] = []` ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[ITER; word_product; APPEND;
      WORD_NIL_CLAUSES];
    ASM_REWRITE_TAC[word_power; WORD_NIL_CLAUSES; COND_ID]]);;

(* the power of the inverse is the opposite power *)
let WORD_POWER_INVERSE = prove
 (`!r e. reduced_word r
         ==> word_power (word_inverse r) e = word_power r (--e)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_power; INT_NEG_NEG] THEN
  ASM_CASES_TAC `e = &0` THENL
   [ASM_REWRITE_TAC[INT_NEG_0; INT_LE_REFL; NUM_OF_INT_OF_NUM; ITER];
    ALL_TAC] THEN
  ASM_CASES_TAC `&0 <= e` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `~(&0 <= --e)` (fun th -> REWRITE_TAC[th]) THEN
    ASM_ARITH_TAC;
    SUBGOAL_THEN `&0 <= --e` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_ARITH_TAC; ASM_SIMP_TAC[el 4 (CONJUNCTS WORD_GROUP_LAWS)]]]);;

(* the reduced word of e copies of a word g is ITER e of the product
   with g *)
let REDUCE_WORD_COPIES = prove
 (`!g e. &0 <= e
         ==> reduce_word (list_concat (list_init e (\k:int. g))) =
             ITER (num_of_int e) (word_product g) []`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[list_init; INT_ARITH `&0 <= e ==> ~(e < &0)`] THEN
  SPEC_TAC(`num_of_int e`,`m:num`) THEN INDUCT_TAC THENL
   [REWRITE_TAC[list_init_num; list_concat; ITER; WORD_NIL_CLAUSES];
    ALL_TAC] THEN
  REWRITE_TAC[LIST_INIT_NUM_CONS; list_concat; ITER] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  GEN_REWRITE_TAC LAND_CONV
    [CONJUNCT2(SPEC_ALL(CONJUNCT2 REDUCE_WORD_APPEND))] THEN
  ASM_REWRITE_TAC[word_product]);;

(* the word <a> is reduced *)
let LETTER_WORD_REDUCED = prove
 (`!n a. reduced_word (letter_word n a)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[letter_word] THEN COND_CASES_TAC THEN
  REWRITE_TAC[REDUCED_WORD_CONS] THEN CONV_TAC INT_REDUCE_CONV);;

(* the word <a> of an abstract member of dimension n + 1 is in L_n *)
let LETTER_WORD_LOOP_WORDS = prove
 (`!X n a. &0 <= n /\ abstract_member X (n + &1) a
           ==> loop_words X n (letter_word n a)`,
  REPEAT STRIP_TAC THEN
    REWRITE_TAC[loop_words; LETTER_WORD_REDUCED] THEN
  ASM_REWRITE_TAC[letter_word] THEN COND_CASES_TAC THEN
  REWRITE_TAC[ALL] THEN CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  ASM_REWRITE_TAC[loop_letter]);;

(* the letters of the powers of a reduced word are its letters *)
let ALL_WORD_POWER = prove
 (`!P r e. reduced_word r /\ ALL (\(y,f:int). P y) r
           ==> ALL (\(y,f:int). P y) (word_power r e)`,
  SUBGOAL_THEN
   `!P s m. reduced_word s /\ ALL (\(y,f:int). P y) s
            ==> reduced_word (ITER m (word_product s) []) /\
                ALL (\(y,f:int). P y) (ITER m (word_product s) [])`
  ASSUME_TAC THENL
   [GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
    REWRITE_TAC[ITER; ALL; REDUCED_WORD_CONS] THEN
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[el 0 (CONJUNCTS WORD_GROUP_LAWS)] THEN
    MP_TAC(ISPECL [`P:abstract_simplex->bool`;
      `s:(abstract_simplex#int)list`;
      `ITER m (word_product s) []`]
      (el 8 (CONJUNCTS REDUCED_WORDS_GROUP))) THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_power] THEN
    COND_CASES_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`P:abstract_simplex->bool`;
      `r:(abstract_simplex#int)list`; `num_of_int e`]) THEN
    ASM_SIMP_TAC[];
    FIRST_X_ASSUM(MP_TAC o SPECL [`P:abstract_simplex->bool`;
      `word_inverse r`; `num_of_int (--e)`]) THEN
    MP_TAC(ISPECL [`P:abstract_simplex->bool`;
      `r:(abstract_simplex#int)list`; `r:(abstract_simplex#int)list`]
      (el 8 (CONJUNCTS REDUCED_WORDS_GROUP))) THEN
    ASM_SIMP_TAC[el 1 (CONJUNCTS WORD_GROUP_LAWS)]]);;

(* L_n holds [], and it is closed under the products, the inverses and
   the powers (Lemma freegroup (d): a subgroup) *)
let LOOP_WORDS_GROUP = prove
 (`!X n r r' e.
     loop_words X n r /\ loop_words X n r'
     ==> loop_words X n (word_product r r') /\
         loop_words X n (word_inverse r) /\
         loop_words X n (word_power r e) /\ loop_words X n []`,
  REWRITE_TAC[loop_words] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ALL; REDUCED_WORD_CONS] THEN
  ASM_SIMP_TAC[el 0 (CONJUNCTS WORD_GROUP_LAWS);
    el 1 (CONJUNCTS WORD_GROUP_LAWS); WORD_POWER_STEP;
      ALL_WORD_POWER] THEN
  MP_TAC(ISPECL [`loop_letter X n`; `r:(abstract_simplex#int)list`;
    `r':(abstract_simplex#int)list`]
    (el 8 (CONJUNCTS REDUCED_WORDS_GROUP))) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* L_n is closed under the inverses *)
let LOOP_WORDS_INVERSE = prove
 (`!X n r. loop_words X n r ==> loop_words X n (word_inverse r)`,
  MESON_TAC[LOOP_WORDS_GROUP]);;

(* the values of an extension, for values of phi with letters in a set
   Q, have their letters in Q *)
let WORD_EXTEND_VALUES = prove
 (`!P Q phi gamma l.
     word_multiplicative P phi gamma /\
     (!x. P x ==> ALL (\(y,f:int). Q y) (gamma x)) /\
     ALL (\(y,e:int). P y) l /\ ALL (\(y,e:int). ~(e = &0)) l
     ==> ALL (\(y,f:int). Q y) (word_extend phi l)`,
  REPEAT GEN_TAC THEN
  SPEC_TAC(`l:(abstract_simplex#int)list`,
    `l:(abstract_simplex#int)list`) THEN
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[word_extend; list_concat_map; WORD_NIL_CLAUSES; ALL];
    ALL_TAC] THEN
  SPEC_TAC(`h:abstract_simplex#int`,`h:abstract_simplex#int`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:abstract_simplex`; `e:int`] THEN
  REWRITE_TAC[ALL] THEN CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN
  STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[prove(`CONS (h:abstract_simplex#int)
    t = APPEND [h] t`,
    REWRITE_TAC[APPEND])] THEN
  REWRITE_TAC[WORD_EXTEND_APPEND] THEN
  MP_TAC(ISPECL [`P:abstract_simplex->bool`;
    `phi:abstract_simplex#int->(abstract_simplex#int)list`;
    `gamma:abstract_simplex->(abstract_simplex#int)list`;
    `x:abstract_simplex`; `e:int`] WORD_EXTEND_LETTER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`Q:abstract_simplex->bool`;
    `word_power (gamma (x:abstract_simplex)) e`;
    `word_extend (phi:abstract_simplex#int->(abstract_simplex#int)list)
       t`] (el 8 (CONJUNCTS REDUCED_WORDS_GROUP))) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[word_multiplicative]) THEN
  ASM_SIMP_TAC[WORD_POWER_STEP; WORD_EXTEND_APPEND; ALL_WORD_POWER]);;

(* the letters of the i-th face, i < n: reduce_word of letter_face is
   <d_i a>^e *)
let LETTER_FACE_POWER = prove
 (`!X i n a e.
     ~(e = &0)
     ==> reduce_word (letter_face X i n (a,e)) =
         word_power (letter_word (n - &1) (abstract_face X i
           (n + &1) a))
           e`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[letter_face; letter_word; LET_DEF; LET_END_DEF] THEN
  COND_CASES_TAC THEN
  ASM_SIMP_TAC[WORD_POWER_NIL; WORD_NIL_CLAUSES;
    el 5 (CONJUNCTS REDUCED_WORDS_GROUP)]);;

(* the letters of the last face: reduce_word of letter_last_face is
   (<d_(n+1) a>^-1 . <d_n a>)^e, by the five cases of letter_last_face *)
let LETTER_LAST_FACE_POWER = prove
 (`!X n a e.
     ~(e = &0)
     ==> reduce_word (letter_last_face X n (a,e)) =
         word_power
           (word_product
              (word_inverse (letter_word (n - &1)
                 (abstract_face X (n + &1) (n + &1) a)))
              (letter_word (n - &1) (abstract_face X n (n + &1) a))) e`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[letter_last_face; letter_word; LET_DEF; LET_END_DEF;
    EQUAL_LETTER] THEN
  MAP_EVERY ABBREV_TAC
   [`a1 = abstract_face X n (n + &1) a`;
    `a2 = abstract_face X (n + &1) (n + &1) a`] THEN
  SUBGOAL_THEN `!x:abstract_simplex c. ~(c = &0)
    ==> reduced_word [(x,c)]`
  ASSUME_TAC THENL [SIMP_TAC[REDUCED_WORD_CONS]; ALL_TAC] THEN
  SUBGOAL_THEN `~(&1 = &0) /\ ~(-- &1 = &0) /\ ~(--e = &0)`
  STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `last_degenerate (n - &1) a1` THEN
  ASM_CASES_TAC `last_degenerate (n - &1) a2` THEN
  ASM_REWRITE_TAC[] THENL
   [REWRITE_TAC[WORD_NIL_CLAUSES; word_product; APPEND; WORD_POWER_NIL];
    ASM_SIMP_TAC[WORD_NIL_CLAUSES; el 3 (CONJUNCTS
      WORD_GROUP_LAWS)] THEN
    ASM_SIMP_TAC[el 5 (CONJUNCTS REDUCED_WORDS_GROUP);
      GSYM(el 2 (CONJUNCTS WORD_NIL_CLAUSES)); WORD_POWER_INVERSE];
    ASM_SIMP_TAC[WORD_NIL_CLAUSES; el 3 (CONJUNCTS WORD_GROUP_LAWS);
      el 5 (CONJUNCTS REDUCED_WORDS_GROUP)];
    ALL_TAC] THEN
  ASM_CASES_TAC `a1:abstract_simplex = a2` THEN ASM_REWRITE_TAC[] THENL
   [ASM_SIMP_TAC[el 5 (CONJUNCTS WORD_GROUP_LAWS); WORD_POWER_NIL;
      WORD_NIL_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `word_product (word_inverse [a2,&1]) [a1,&1] = [a2,-- &1; a1,&1] /\
    word_inverse [a2,-- &1; a1,&1] = [a1,-- &1; a2,&1]`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[word_product; word_inverse; list_rev_map; MAP; REVERSE;
      APPEND; negate_int; INT_NEG_NEG] THEN
    MATCH_MP_TAC(CONJUNCT2(CONJUNCT2(SPEC_ALL
      REDUCE_WORD_REDUCED))) THEN
    ASM_REWRITE_TAC[REDUCED_WORD_CONS; NOT_CONS_NIL; HD];
    ALL_TAC] THEN
  REWRITE_TAC[word_power] THEN COND_CASES_TAC THENL
   [ASM_SIMP_TAC[INT_LT_IMP_LE; REDUCE_WORD_COPIES;
      INT_ARITH `e > &0 ==> &0 <= e`];
    ASM_SIMP_TAC[INT_ARITH `~(e > &0) /\ ~(e = &0) ==> ~(&0 <= e)`;
      INT_ARITH `~(e > &0) ==> &0 <= --e`; REDUCE_WORD_COPIES] THEN
    REWRITE_TAC[word_inverse; list_rev_map; MAP; REVERSE; APPEND;
      negate_int; INT_NEG_NEG]]);;

(* Lemma letters (a) with the values gamma written out: <d_i a> for
   i < n, and <d_(n+1) a>^-1 . <d_n a> for i = n *)
let LETTER_FACES_VALUES = prove
 (`!X n i.
     valid_simplicial_set X /\ &1 <= n /\ &0 <= i /\ i <= n
     ==> word_multiplicative (loop_letter X n)
           (if i < n then letter_face X i n else letter_last_face X n)
           (\a. if i < n
                then letter_word (n - &1) (abstract_face X i (n + &1) a)
                else word_product
                       (word_inverse (letter_word (n - &1)
                          (abstract_face X (n + &1) (n + &1) a)))
                       (letter_word (n - &1)
                          (abstract_face X n (n + &1) a))) /\
         (!a. loop_letter X n a
              ==> loop_words X (n - &1)
                    (if i < n
                     then letter_word (n - &1)
                            (abstract_face X i (n + &1) a)
                     else word_product
                            (word_inverse (letter_word (n - &1)
                               (abstract_face X (n + &1) (n + &1) a)))
                            (letter_word (n - &1)
                               (abstract_face X n (n + &1) a))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[word_multiplicative] THEN BETA_TAC THEN
  SUBGOAL_THEN
   `!b j. &0 <= j /\ j <= n + &1 /\ loop_letter X n b
          ==> loop_words X (n - &1)
                (letter_word (n - &1) (abstract_face X j (n + &1) b))`
  ASSUME_TAC THENL
   [REWRITE_TAC[loop_letter] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC LETTER_WORD_LOOP_WORDS THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[INT_SUB_ADD] THEN
    MP_TAC(ISPECL [`X:simplicial_set`; `n + &1`; `b:abstract_simplex`;
      `j:int`] ABSTRACT_FACE_MEMBER) THEN
    ASM_REWRITE_TAC[INT_ARITH `(n + &1) - &1 = n:int`] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN X_GEN_TAC `b:abstract_simplex` THEN DISCH_TAC THENL
   [ASM_SIMP_TAC[LETTER_WORD_REDUCED; LETTER_FACE_POWER];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_ARITH_TAC;
    ASM_SIMP_TAC[LETTER_LAST_FACE_POWER;
      el 0 (CONJUNCTS WORD_GROUP_LAWS)];
    SUBGOAL_THEN
     `loop_words X (n - &1) (letter_word (n - &1)
        (abstract_face X (n + &1) (n + &1) b)) /\
      loop_words X (n - &1) (letter_word (n - &1)
        (abstract_face X n (n + &1) b))`
    MP_TAC THENL
     [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
       ASM_REWRITE_TAC[] THEN
      ASM_ARITH_TAC;
      MESON_TAC[LOOP_WORDS_GROUP]]]);;

(* ------------------------------------------------------------------------- *)
(* Lemma "Letters".                                                          *)
(* ------------------------------------------------------------------------- *)

(* Lemma letters (a), bp-m8.tex: letter_face X i n (i < n) and
   letter_last_face X n are multiplicative on the letters of dimension
   n >= 1, with values in L_(n-1) (the proof takes <d_i a> and
   <d_(n+1) a>^-1 . <d_n a>) *)
let LETTER_FACES_MULTIPLICATIVE = prove
 (`!X n i.
     valid_simplicial_set X /\ &1 <= n /\ &0 <= i /\ i <= n
     ==> ?gamma.
           word_multiplicative (loop_letter X n)
             (if i < n then letter_face X i n else letter_last_face X n)
             gamma /\
           (!a. loop_letter X n a ==> loop_words X (n - &1) (gamma a))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> let th' = MATCH_MP LETTER_FACES_VALUES th in
    EXISTS_TAC (rand(lhand(concl th'))) THEN BETA_TAC THEN
    REWRITE_TAC[th']));;

(* D_i as the extension of the map of letter_face or letter_last_face *)
let LOOP_FACE_WORD_EXTEND = prove
 (`!X i n l.
     loop_face_word X i n l =
     word_extend (if i < n then letter_face X i n
                  else letter_last_face X n) l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[loop_face_word] THEN
    COND_CASES_TAC THEN
  REWRITE_TAC[]);;

(* Lemma letters (a), bp-m8.tex: so D_i is a homomorphism from L_n to
   L_(n-1) *)
let LOOP_FACE_WORD_HOMOMORPHISM = prove
 (`!X n i l l'.
     valid_simplicial_set X /\ &1 <= n /\ &0 <= i /\ i <= n /\
     loop_words X n l /\ loop_words X n l'
     ==> loop_words X (n - &1) (loop_face_word X i n l) /\
         loop_face_word X i n (word_product l l') =
         word_product (loop_face_word X i n l) (loop_face_word
           X i n l')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `i:int`]
    LETTER_FACES_MULTIPLICATIVE) THEN
  ASM_REWRITE_TAC[LOOP_FACE_WORD_EXTEND] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `gamma:abstract_simplex->(abstract_simplex#int)list`
    STRIP_ASSUME_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[loop_words; reduced_word]) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[loop_words; WORD_EXTEND_APPEND] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC WORD_EXTEND_VALUES THEN
    MAP_EVERY EXISTS_TAC [`loop_letter X n`;
      `gamma:abstract_simplex->(abstract_simplex#int)list`] THEN
    ASM_SIMP_TAC[];
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP
      WORD_EXTEND_HOMOMORPHISM) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[reduced_word]]);;

(* the index j is in insert_index j k *)
let MEM_INSERT_INDEX_SELF = prove
 (`!k j. MEM j (insert_index j k)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[insert_index; MEM] THEN
  GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[MEM]);;

(* Lemma letters (a), bp-m8.tex: D_i <a> = <d_i a> (i < n) and D_n <a> =
   <d_(n+1) a>^-1 . <d_n a> for every abstract member a of X of
   dimension n + 1, also one with n in its degeneracy *)
let LOOP_FACE_LETTER_WORD = prove
 (`!X n a.
     valid_simplicial_set X /\ &1 <= n /\ abstract_member X (n + &1) a
     ==> (!i. &0 <= i /\ i < n
              ==> loop_face_word X i n (letter_word n a) =
                  letter_word (n - &1) (abstract_face X i (n + &1) a))
                    /\
         loop_face_word X n n (letter_word n a) =
         word_product
           (word_inverse (letter_word (n - &1)
              (abstract_face X (n + &1) (n + &1) a)))
           (letter_word (n - &1) (abstract_face X n (n + &1) a))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `last_degenerate n (a:abstract_simplex)` THENL
   [ALL_TAC;
    SUBGOAL_THEN `letter_word n a = [a,&1] /\ loop_letter X n a`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[letter_word; loop_letter]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `!i. &0 <= i /\ i <= n
          ==> loop_face_word X i n [a,&1] =
              (if i < n
               then letter_word (n - &1) (abstract_face X i (n + &1) a)
               else word_product
                      (word_inverse (letter_word (n - &1)
                         (abstract_face X (n + &1) (n + &1) a)))
                      (letter_word (n - &1)
                         (abstract_face X n (n + &1) a)))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[LOOP_FACE_WORD_EXTEND] THEN
      MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `i:int`]
        LETTER_FACES_VALUES) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o CONJUNCT2 o
        MATCH_MP WORD_EXTEND_HOMOMORPHISM o CONJUNCT1) THEN
      DISCH_THEN(MP_TAC o SPEC `a:abstract_simplex`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `i:int`) THEN
      ASM_SIMP_TAC[INT_LT_IMP_LE];
      FIRST_X_ASSUM(MP_TAC o SPEC `n:int`) THEN
      REWRITE_TAC[INT_LT_REFL; INT_LE_REFL] THEN
        DISCH_THEN MATCH_MP_TAC THEN
      ASM_ARITH_TAC]] THEN
  (* n in the degeneracy of a: a = s_n d_n a, and both sides are [] *)
  SUBGOAL_THEN `letter_word n a = []` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[letter_word]; ALL_TAC] THEN
  REWRITE_TAC[LOOP_FACE_WORD_EXTEND; word_extend; list_concat_map;
    WORD_NIL_CLAUSES] THEN
  MP_TAC(ISPECL [`X:simplicial_set`; `n + &1`; `a:abstract_simplex`;
    `n:int`] FACE_OF_DEGENERACY_INDEX) THEN
  ASM_REWRITE_TAC[GSYM LAST_DEGENERATE_INDICES] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  ABBREV_TAC `b = abstract_face X n (n + &1) a` THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `abstract_member X n b` ASSUME_TAC THENL
   [EXPAND_TAC "b" THEN
    MP_TAC(ISPECL [`X:simplicial_set`; `n + &1`; `a:abstract_simplex`;
      `n:int`] ABSTRACT_FACE_MEMBER) THEN
    ASM_REWRITE_TAC[INT_ARITH `(n + &1) - &1 = n:int`] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`X:simplicial_set`; `n:int`; `b:abstract_simplex`;
      `i:int`; `n:int`] FACES_OF_DEGENERACY_VALID) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[letter_word; LAST_DEGENERATE_INDICES;
      DEGENERATE_ONCE_INDICES; MEM_INSERT_INDEX_SELF];
    MP_TAC(ISPECL [`X:simplicial_set`; `n:int`; `b:abstract_simplex`;
      `n + &1`; `n:int`] FACES_OF_DEGENERACY_VALID) THEN
    MP_TAC(ISPECL [`X:simplicial_set`; `n:int`; `b:abstract_simplex`;
      `n:int`; `n:int`] FACES_OF_DEGENERACY_VALID) THEN
    ASM_REWRITE_TAC[INT_LT_REFL] THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[INT_ARITH `~(n + &1 < n:int)`] THEN
    SIMP_TAC[LETTER_WORD_REDUCED; el 5 (CONJUNCTS WORD_GROUP_LAWS)]]);;

(* ------------------------------------------------------------------------- *)
(* Lemma "Letters" (b).                                                      *)
(* ------------------------------------------------------------------------- *)

(* s_j a, for j <= n, has n + 1 in its degeneracy exactly when a has n:
   insert_index j raises the indices from j on *)
let LAST_DEGENERATE_DEGENERATE_ONCE = prove
 (`!X n a j.
     abstract_member X (n + &1) a /\ &0 <= j /\ j <= n
     ==> (last_degenerate (n + &1) (degenerate_once j a) <=>
          last_degenerate n a)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[LAST_DEGENERATE_INDICES; DEGENERATE_ONCE_INDICES] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP MEM_INSERT_INDEX
    (CONJUNCT1(MATCH_MP ABSTRACT_MEMBER_INDICES th))]) THEN
  ASM_SIMP_TAC[INT_ARITH `j <= n ==> ~(n + &1 = j) /\ ~(n + &1 < j) /\
    j < n + &1`; INT_ARITH `(n + &1) - &1 = n:int`]);;

(* a word stays reduced under a map of its letters that is injective
   on them *)
let REDUCED_WORD_MAP_INJECTIVE = prove
 (`!f l. reduced_word l /\
         (!a b e e'. MEM (a,e) l /\ MEM (b,e') l /\ f a = f b ==> a = b)
         ==> reduced_word (MAP (\(a,
           e:int). (f a:abstract_simplex,e)) l)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[MAP] THEN
  SPEC_TAC(`h:abstract_simplex#int`,`h:abstract_simplex#int`) THEN
  REWRITE_TAC[FORALL_PAIR_THM; REDUCED_WORD_CONS; MEM] THEN
  MAP_EVERY X_GEN_TAC [`x:abstract_simplex`; `e:int`] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (is_imp o concl)) THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `(t:(abstract_simplex#int)list) = [] \/
    ~(FST (HD t) = (x:abstract_simplex))` THEN
  FIRST_X_ASSUM(MP_TAC o check (is_forall o concl)) THEN
  STRUCT_CASES_TAC(ISPEC `t:(abstract_simplex#int)list` list_CASES) THEN
  REWRITE_TAC[MAP; NOT_CONS_NIL; HD; MEM] THEN
  SPEC_TAC(`h:abstract_simplex#int`,`h:abstract_simplex#int`) THEN
  REWRITE_TAC[FORALL_PAIR_THM; FST; PAIR_EQ] THEN
  MESON_TAC[]);;

(* the concatenation of one-letter words is a MAP *)
let LIST_CONCAT_MAP_LETTERS = prove
 (`!(f:abstract_simplex->abstract_simplex) l.
     list_concat_map (\(a,e:int). [(f a,e)]) l =
     MAP (\(a,e). (f a,e)) l`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[list_concat_map; MAP] THEN
  SPEC_TAC(`h:abstract_simplex#int`,`h:abstract_simplex#int`) THEN
  REWRITE_TAC[FORALL_PAIR_THM; APPEND]);;

(* Lemma letters (b), bp-m8.tex: for 0 <= j <= n, s_j maps the letters
   of dimension n injectively to letters of dimension n + 1; so S_j maps
   L_n to L_(n+1), it is a homomorphism, and S_j <a> = <s_j a> for every
   abstract member a of dimension n + 1 *)
let LOOP_DEGENERACY_WORD = prove
 (`!X n j.
     valid_simplicial_set X /\ &0 <= j /\ j <= n
     ==> (!a. loop_letter X n a
              ==> loop_letter X (n + &1) (degenerate_once j a)) /\
         (!a b. loop_letter X n a /\ loop_letter X n b /\
                degenerate_once j a = degenerate_once j b
                ==> a = b) /\
         (!l. loop_words X n l
              ==> loop_words X (n + &1) (loop_degeneracy_word j l)) /\
         (!l l'. loop_words X n l /\ loop_words X n l'
                 ==> loop_degeneracy_word j (word_product l l') =
                     word_product (loop_degeneracy_word j l)
                       (loop_degeneracy_word j l')) /\
         (!a. abstract_member X (n + &1) a
              ==> loop_degeneracy_word j (letter_word n a) =
                  letter_word (n + &1) (degenerate_once j a))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(p /\ q) /\ ((p /\ q) ==> r) /\
    ((p /\ q /\ r) ==> s) /\ t ==> p /\ q /\ r /\ s /\ t`) THEN
  REPEAT CONJ_TAC THENL
   [(* s_j of a letter is a letter *)
    REWRITE_TAC[loop_letter] THEN REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC DEGENERATE_ONCE_MEMBER THEN ASM_REWRITE_TAC[] THEN
      ASM_ARITH_TAC;
      ASM_MESON_TAC[LAST_DEGENERATE_DEGENERATE_ONCE]];
    (* s_j is injective *)
    REWRITE_TAC[loop_letter] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC DEGENERATE_ONCE_INJECTIVE THEN
    MAP_EVERY EXISTS_TAC [`X:simplicial_set`; `n + &1`; `j:int`] THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    (* so S_j maps L_n to L_(n+1) *)
    STRIP_TAC THEN REWRITE_TAC[loop_words; loop_degeneracy_word] THEN
    REPEAT STRIP_TAC THENL
     [ASM_ARITH_TAC;
      MATCH_MP_TAC REDUCED_WORD_MAP_INJECTIVE THEN
        ASM_REWRITE_TAC[] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[ALL_MEM_PAIRS]) THEN ASM_MESON_TAC[];
      RULE_ASSUM_TAC(REWRITE_RULE[ALL_MEM_PAIRS]) THEN
      REWRITE_TAC[ALL_MEM_PAIRS; MEM_MAP; EXISTS_PAIR_THM; PAIR_EQ] THEN
      ASM_MESON_TAC[]];
    (* S_j is the extension of (a,e) |-> [(s_j a,e)], a homomorphism *)
    STRIP_TAC THEN
    SUBGOAL_THEN
     `word_multiplicative (loop_letter X n)
        (\(a,e). [(degenerate_once j a,e)])
        (\a. [(degenerate_once j a,&1)])`
    ASSUME_TAC THENL
     [REWRITE_TAC[word_multiplicative] THEN
      CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
      SIMP_TAC[REDUCED_WORD_CONS; WORD_NIL_CLAUSES;
        el 5 (CONJUNCTS REDUCED_WORDS_GROUP)] THEN
      CONV_TAC INT_REDUCE_CONV;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!l. loop_words X n l
          ==> loop_degeneracy_word j l =
              word_extend (\(a,e). [(degenerate_once j a,e)]) l`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      REWRITE_TAC[word_extend; LIST_CONCAT_MAP_LETTERS;
        GSYM loop_degeneracy_word] THEN
      CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC(CONJUNCT2(CONJUNCT2(SPEC_ALL
        REDUCE_WORD_REDUCED))) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `l:(abstract_simplex#int)list`) THEN
      ASM_SIMP_TAC[loop_words; loop_degeneracy_word];
      ALL_TAC] THEN
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[el 0 (CONJUNCTS (SPEC_ALL LOOP_WORDS_GROUP))] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP
      WORD_EXTEND_HOMOMORPHISM) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[loop_words]) THEN ASM_REWRITE_TAC[];
    (* S_j <a> = <s_j a> *)
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `a:abstract_simplex`;
      `j:int`] LAST_DEGENERATE_DEGENERATE_ONCE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[letter_word] THEN COND_CASES_TAC THEN
    REWRITE_TAC[loop_degeneracy_word; MAP] THEN
    CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN REFL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Helpers for Lemma "Letters" (c).                                          *)
(* ------------------------------------------------------------------------- *)

(* a homomorphism of reduced words over a set of letters preserves the
   unit and the inverses (as in every group) *)
let WORD_HOMOMORPHISM_INVERSE = prove
 (`!P (G:(abstract_simplex#int)list->(abstract_simplex#int)list).
     (!r. reduced_word r /\ ALL (\(y,e:int). P y) r
          ==> reduced_word (G r)) /\
     (!r r'. reduced_word r /\ reduced_word r' /\
             ALL (\(y,e:int). P y) r /\ ALL (\(y,e:int). P y) r'
             ==> G (word_product r r') = word_product (G r) (G r'))
     ==> G [] = [] /\
         (!r. reduced_word r /\ ALL (\(y,e:int). P y) r
              ==> G (word_inverse r) = word_inverse (G r))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `reduced_word [] /\
                ALL (\(y:abstract_simplex,e:int). P y) [] /\
                word_product [] [] = []` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REDUCED_WORD_CONS; ALL; word_product; APPEND;
      WORD_NIL_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN
    `(G:(abstract_simplex#int)list->(abstract_simplex#int)list)
                [] = []` ASSUME_TAC THENL
   [MATCH_MP_TAC WORD_IDEMPOTENT THEN ASM_SIMP_TAC[] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`P:abstract_simplex->bool`;
    `r:(abstract_simplex#int)list`; `r:(abstract_simplex#int)list`]
    (el 8 (CONJUNCTS REDUCED_WORDS_GROUP))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `reduced_word (word_inverse r)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[el 1 (CONJUNCTS WORD_GROUP_LAWS)]; ALL_TAC] THEN
  MATCH_MP_TAC WORD_RIGHT_INVERSE THEN
  ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`r:(abstract_simplex#int)list`;
    `word_inverse r`] o check (fun th -> length(fst(strip_forall
      (concl th))) = 2)) THEN
  ASM_SIMP_TAC[el 5 (CONJUNCTS WORD_GROUP_LAWS)]);;

(* x . (x^-1 . y) = y and x^-1 . (x . y) = y *)
let WORD_CANCEL_LEFT = prove
 (`!x y. reduced_word x /\ reduced_word y
         ==> word_product x (word_product (word_inverse x) y) = y /\
             word_product (word_inverse x) (word_product x y) = y`,
  SIMP_TAC[GSYM(el 2 (CONJUNCTS WORD_GROUP_LAWS));
    el 5 (CONJUNCTS WORD_GROUP_LAWS); el 3 (CONJUNCTS
      WORD_GROUP_LAWS)]);;

(* (w^-1 . x)^-1 . (w^-1 . y) = x^-1 . y, the cancellation in the proof
   of Lemma letters (c) for i = n - 1, j = n *)
let WORD_CANCEL_MIDDLE = prove
 (`!w x y. reduced_word w /\ reduced_word x /\ reduced_word y
           ==> word_product
                 (word_inverse (word_product (word_inverse w) x))
                 (word_product (word_inverse w) y) =
               word_product (word_inverse x) y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `word_inverse (word_product (word_inverse w) x) =
                word_product (word_inverse x) w` SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC WORD_RIGHT_INVERSE THEN
    REWRITE_TAC[el 0 (CONJUNCTS WORD_GROUP_LAWS);
      el 2 (CONJUNCTS WORD_GROUP_LAWS)] THEN
    ASM_SIMP_TAC[WORD_CANCEL_LEFT; el 5 (CONJUNCTS WORD_GROUP_LAWS)];
    REWRITE_TAC[el 2 (CONJUNCTS WORD_GROUP_LAWS)] THEN
    ASM_SIMP_TAC[WORD_CANCEL_LEFT; el 1 (CONJUNCTS WORD_GROUP_LAWS)]]);;

(* Lemma wordhom (c) on L_n: two maps from L_n to L_m that preserve the
   product and agree on the words <a> of the letters are equal *)
let LOOP_WORD_MAPS_EQ = prove
 (`!X n m F1 F2.
     &0 <= n /\
     (!r. loop_words X n r
          ==> loop_words X m (F1 r) /\ loop_words X m (F2 r)) /\
     (!r r'. loop_words X n r /\ loop_words X n r'
             ==> F1 (word_product r r') = word_product (F1 r) (F1 r') /\
                 F2 (word_product r r') = word_product (F2 r)
                   (F2 r')) /\
     (!a. loop_letter X n a ==> F1 (letter_word n a) =
                                F2 (letter_word n a))
     ==> !r. loop_words X n r ==> F1 r = F2 r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!r. loop_words X n r <=>
                    reduced_word r /\ ALL (\(y,
                      e:int). loop_letter X n y) r`
  (fun th -> REWRITE_TAC[th] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [ASM_REWRITE_TAC[loop_words]; ALL_TAC] THEN
  MATCH_MP_TAC WORD_HOMOMORPHISMS_EQ THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[loop_words];
    ASM_SIMP_TAC[];
    X_GEN_TAC `a:abstract_simplex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `a:abstract_simplex`) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[loop_letter]) THEN
    ASM_REWRITE_TAC[letter_word; loop_letter]]);;

(* D_i is a homomorphism from L_n to L_(n-1), also of the inverses *)
let LOOP_FACE_WORD_GROUP = prove
 (`!X n i.
     valid_simplicial_set X /\ &1 <= n /\ &0 <= i /\ i <= n
     ==> (!r. loop_words X n r
              ==> loop_words X (n - &1) (loop_face_word X i n r)) /\
         (!r r'. loop_words X n r /\ loop_words X n r'
                 ==> loop_face_word X i n (word_product r r') =
                     word_product (loop_face_word X i n r)
                       (loop_face_word X i n r')) /\
         (!r. loop_words X n r
              ==> loop_face_word X i n (word_inverse r) =
                  word_inverse (loop_face_word X i n r))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ q /\ (p /\ q ==> r) ==> p /\ q /\ r`) THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[LOOP_FACE_WORD_HOMOMORPHISM];
    ASM_MESON_TAC[LOOP_FACE_WORD_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `!r. loop_words X n r <=>
                    reduced_word r /\ ALL (\(y,
                      e:int). loop_letter X n y) r`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[loop_words] THEN GEN_TAC THEN EQ_TAC THEN
     SIMP_TAC[] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`loop_letter X n`; `loop_face_word X i n`]
    WORD_HOMOMORPHISM_INVERSE) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[loop_words]; SIMP_TAC[]]);;

(* S_j is a homomorphism from L_n to L_(n+1), also of the inverses *)
let LOOP_DEGENERACY_WORD_GROUP = prove
 (`!X n j.
     valid_simplicial_set X /\ &0 <= j /\ j <= n
     ==> (!r. loop_words X n r
              ==> loop_words X (n + &1) (loop_degeneracy_word j r)) /\
         (!r r'. loop_words X n r /\ loop_words X n r'
                 ==> loop_degeneracy_word j (word_product r r') =
                     word_product (loop_degeneracy_word j r)
                       (loop_degeneracy_word j r')) /\
         (!r. loop_words X n r
              ==> loop_degeneracy_word j (word_inverse r) =
                  word_inverse (loop_degeneracy_word j r))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `j:int`]
    LOOP_DEGENERACY_WORD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `!r. loop_words X n r <=>
                    reduced_word r /\ ALL (\(y,
                      e:int). loop_letter X n y) r`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[loop_words] THEN GEN_TAC THEN EQ_TAC THEN
     SIMP_TAC[] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`loop_letter X n`; `loop_degeneracy_word j`]
    WORD_HOMOMORPHISM_INVERSE) THEN
  ANTS_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[loop_words]) THEN
    ASM_MESON_TAC[loop_words; INT_ARITH `&0 <= j /\ j <= n
      ==> &0 <= n`];
    SIMP_TAC[]]);;

(* the first identity of Lemma letters (c) on the word <a> of an abstract
   member a of dimension n + 1: by (a), it is the identity of the faces
   of X (Corollary simpid) *)
let LOOP_FACE_FACE_LETTER = prove
 (`!X n a i j.
     valid_simplicial_set X /\ &2 <= n /\ &0 <= i /\ i < j /\ j <= n /\
     abstract_member X (n + &1) a
     ==> loop_face_word X i (n - &1)
           (loop_face_word X j n (letter_word n a)) =
         loop_face_word X (j - &1) (n - &1)
           (loop_face_word X i n (letter_word n a))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!k. &0 <= k /\ k <= n + &1
        ==> abstract_member X n (abstract_face X k (n + &1) a)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`X:simplicial_set`; `n + &1`; `a:abstract_simplex`;
      `k:int`] ABSTRACT_FACE_MEMBER) THEN
    ASM_REWRITE_TAC[INT_ARITH `(n + &1) - &1 = n:int`] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b. abstract_member X n b
        ==> (!k. &0 <= k /\ k < n - &1
                 ==> loop_face_word X k (n - &1) (letter_word
                   (n - &1) b) =
                     letter_word ((n - &1) - &1) (abstract_face
                       X k n b)) /\
            loop_face_word X (n - &1) (n - &1) (letter_word
              (n - &1) b) =
            word_product
              (word_inverse (letter_word ((n - &1) - &1)
                 (abstract_face X n n b)))
              (letter_word ((n - &1) - &1)
                 (abstract_face X (n - &1) n b))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(REWRITE_RULE[INT_SUB_ADD] (SPECL [`X:simplicial_set`;
      `n - &1`; `b:abstract_simplex`] LOOP_FACE_LETTER_WORD)) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `a:abstract_simplex`]
    LOOP_FACE_LETTER_WORD) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN
   `!p q. &0 <= p /\ p < q /\ q <= n + &1
          ==> abstract_face X p n (abstract_face X q (n + &1) a) =
              abstract_face X (q - &1) n (abstract_face X p (n + &1) a)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`X:simplicial_set`; `n + &1`; `a:abstract_simplex`;
      `p:int`; `q:int`] ABSTRACT_FACE_FACE_IDENTITY) THEN
    ASM_REWRITE_TAC[INT_ARITH `(n + &1) - &1 = n:int`] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `j < n:int` THENL
   [(* j < n: <d_i d_j a> = <d_(j-1) d_i a> *)
    SUBGOAL_THEN `&0 <= j /\ i < n /\ i < n - &1 /\ &0 <= j - &1 /\
                  j - &1 < n - &1 /\ j <= n + &1 /\ i <= n + &1`
    STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `j = n:int` SUBST_ALL_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `loop_words X (n - &1) (letter_word (n - &1)
                  (abstract_face X (n + &1) (n + &1) a)) /\
                loop_words X (n - &1) (letter_word (n - &1)
                  (abstract_face X n (n + &1) a))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC LETTER_WORD_LOOP_WORDS THEN
    REWRITE_TAC[INT_SUB_ADD] THEN CONJ_TAC THEN TRY ASM_ARITH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `i < n:int /\ i < n + &1 /\ i <= n + &1 /\ &0 <= n /\
                &0 <= n + &1 /\ n <= n + &1 /\ n + &1 <= n + &1 /\
                n < n + &1 /\ &0 <= n - &1 /\ n - &1 < n /\
                n - &1 <= n + &1 /\ n - &1 < n + &1`
  STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n - &1`; `i:int`]
    LOOP_FACE_WORD_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  ASM_SIMP_TAC[LOOP_WORDS_INVERSE] THEN
  ASM_CASES_TAC `i < n - &1` THENL
   [(* i < n - 1 *)
    ASM_SIMP_TAC[INT_ARITH `(n + &1) - &1 = n:int`];
    ALL_TAC] THEN
  (* i = n - 1 *)
  SUBGOAL_THEN `i = n - &1` SUBST_ALL_TAC THENL
    [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[INT_LT_REFL] THEN
  (* the simplicial identities d_n d_(n+1) = d_n d_n, d_(n-1) d_(n+1) =
     d_n d_(n-1) and d_(n-1) d_n = d_(n-1) d_(n-1) leave a cancellation *)
  ASM_SIMP_TAC[INT_ARITH `(n + &1) - &1 = n:int`] THEN
  MATCH_MP_TAC WORD_CANCEL_MIDDLE THEN
    REWRITE_TAC[LETTER_WORD_REDUCED]);;

(* the second identity of Lemma letters (c) on the word <a> of an
   abstract member a of dimension n + 1: by (a) and (b), it is Lemma
   facedeg on a, and for i = n + 1 the last face of s_j a *)
let LOOP_FACE_DEGENERACY_LETTER = prove
 (`!X n a i j.
     valid_simplicial_set X /\ &0 <= j /\ j <= n /\ &0 <= i /\
     i <= n + &1 /\ abstract_member X (n + &1) a
     ==> loop_face_word X i (n + &1)
           (loop_degeneracy_word j (letter_word n a)) =
         (if i < j
          then loop_degeneracy_word (j - &1)
                 (loop_face_word X i n (letter_word n a))
          else if i = j \/ i = j + &1 then letter_word n a
          else loop_degeneracy_word j
                 (loop_face_word X (i - &1) n (letter_word n a)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `j:int`]
    LOOP_DEGENERACY_WORD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[el 4 (CONJUNCTS th)]) THEN
  SUBGOAL_THEN `abstract_member X ((n + &1) + &1) (degenerate_once j a)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC DEGENERATE_ONCE_MEMBER THEN ASM_REWRITE_TAC[] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n + &1`; `degenerate_once j a`]
    LOOP_FACE_LETTER_WORD) THEN
  ASM_REWRITE_TAC[INT_ARITH `(n + &1) - &1 = n:int`] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN
   `!k. &0 <= k /\ k <= (n + &1) + &1
        ==> abstract_face X k ((n + &1) + &1) (degenerate_once j a) =
            (if k < j
             then degenerate_once (j - &1) (abstract_face X k
               (n + &1) a)
             else if k = j \/ k = j + &1 then a
             else degenerate_once j (abstract_face X (k - &1)
               (n + &1) a))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC FACES_OF_DEGENERACY_VALID THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  (* the lower words: D_k <a> for k < n, and S_j' on L_(n-1) *)
  SUBGOAL_THEN
   `!k. &0 <= k /\ k <= n + &1
        ==> abstract_member X n (abstract_face X k (n + &1) a)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`X:simplicial_set`; `n + &1`; `a:abstract_simplex`;
      `k:int`] ABSTRACT_FACE_MEMBER) THEN
    ASM_REWRITE_TAC[INT_ARITH `(n + &1) - &1 = n:int`] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `i < n + &1` THENL
   [SUBGOAL_THEN `i <= (n + &1) + &1` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ASM_SIMP_TAC[]] THEN
    ASM_CASES_TAC `i < j:int` THEN ASM_REWRITE_TAC[] THENL
     [(* i < j: S_(j-1) <d_i a> *)
      MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `a:abstract_simplex`]
        LOOP_FACE_LETTER_WORD) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
        [ASM_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `i:int` o CONJUNCT1) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
      SUBGOAL_THEN `abstract_member X n (abstract_face X (i)
        (n + &1) a)`
      ASSUME_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
      MP_TAC(REWRITE_RULE[INT_SUB_ADD] (SPECL [`X:simplicial_set`;
        `n - &1`; `j - &1`] LOOP_DEGENERACY_WORD)) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
        [ASM_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN(fun th -> ASM_SIMP_TAC[el 4 (CONJUNCTS th)]);
      ALL_TAC] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    (* i > j + 1: S_j <d_(i-1) a> *)
    MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `a:abstract_simplex`]
      LOOP_FACE_LETTER_WORD) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `i - &1` o CONJUNCT1) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN `abstract_member X n (abstract_face X (i - &1)
      (n + &1) a)`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(REWRITE_RULE[INT_SUB_ADD] (SPECL [`X:simplicial_set`;
      `n - &1`; `j:int`] LOOP_DEGENERACY_WORD)) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[el 4 (CONJUNCTS th)]);
    ALL_TAC] THEN
  (* i = n + 1, the last face *)
  SUBGOAL_THEN `i = n + &1` SUBST_ALL_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 <= (n + &1) + &1 /\ (n + &1) + &1 <= (n + &1) + &1 /\
                &0 <= n + &1 /\ n + &1 <= (n + &1) + &1 /\
                ~((n + &1) + &1 < j) /\ ~((n + &1) + &1 = j) /\
                ~((n + &1) + &1 = j + &1) /\ ~(n + &1 < j) /\
                ~(n + &1 = j)`
  STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[INT_ARITH `((n + &1) + &1) - &1 = n + &1:int`] THEN
  ASM_CASES_TAC `j = n:int` THENL
   [(* j = n: <s_n d_(n+1) a> is empty *)
    FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `!b. letter_word n (degenerate_once n b) = []`
      (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[letter_word; LAST_DEGENERATE_INDICES;
        DEGENERATE_ONCE_INDICES; MEM_INSERT_INDEX_SELF];
      ALL_TAC] THEN
    SIMP_TAC[WORD_NIL_CLAUSES; LETTER_WORD_REDUCED;
      el 3 (CONJUNCTS WORD_GROUP_LAWS)];
    ALL_TAC] THEN
  (* j < n: S_j D_n <a> *)
  SUBGOAL_THEN `~(n + &1 = j + &1) /\ &1 <= n /\ j <= n - &1 /\
                (n + &1) - &1 = n`
  STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `a:abstract_simplex`]
    LOOP_FACE_LETTER_WORD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  MP_TAC(REWRITE_RULE[INT_SUB_ADD] (SPECL [`X:simplicial_set`;
    `n - &1`; `j:int`] LOOP_DEGENERACY_WORD)) THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n - &1`; `j:int`]
    LOOP_DEGENERACY_WORD_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `abstract_member X n (abstract_face X (n + &1)
    (n + &1) a) /\
                abstract_member X n (abstract_face X n (n + &1) a)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `loop_words X (n - &1) (letter_word (n - &1)
      (abstract_face X (n + &1) (n + &1) a)) /\
    loop_words X (n - &1) (letter_word (n - &1)
      (abstract_face X n (n + &1) a))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC LETTER_WORD_LOOP_WORDS THEN
    ASM_REWRITE_TAC[INT_SUB_ADD] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[LOOP_WORDS_INVERSE]);;

(* Lemma letters (c), bp-m8.tex: D_i D_j = D_(j-1) D_i on L_n for n >= 2
   and 0 <= i < j <= n; and D_i S_j is S_(j-1) D_i if i < j, the
   identity if i = j or i = j + 1, and S_j D_(i-1) if i > j + 1 *)
let LOOP_WORDS_IDENTITIES = prove
 (`!X n l.
     valid_simplicial_set X /\ loop_words X n l
     ==> (!i j. &2 <= n /\ &0 <= i /\ i < j /\ j <= n
                ==> loop_face_word X i (n - &1)
                  (loop_face_word X j n l) =
                    loop_face_word X (j - &1) (n - &1)
                      (loop_face_word X i n l)) /\
         (!i j. &0 <= j /\ j <= n /\ &0 <= i /\ i <= n + &1
                ==> loop_face_word X i (n + &1)
                      (loop_degeneracy_word j l) =
                    (if i < j
                     then loop_degeneracy_word (j - &1)
                            (loop_face_word X i n l)
                     else if i = j \/ i = j + &1 then l
                     else loop_degeneracy_word j
                            (loop_face_word X (i - &1) n l)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= n` ASSUME_TAC THENL
   [ASM_MESON_TAC[loop_words]; ALL_TAC] THEN
  CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [(* both sides are homomorphisms L_n -> L_(n-2) that agree on <a> *)
    MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `(n - &1) - &1`;
      `\r. loop_face_word X i (n - &1) (loop_face_word X j n r)`;
      `\r. loop_face_word X (j - &1) (n - &1) (loop_face_word X i n r)`]
      LOOP_WORD_MAPS_EQ) THEN
    BETA_TAC THEN
    MAP_EVERY (fun (p,q) ->
      MP_TAC(SPECL [`X:simplicial_set`; p; q] LOOP_FACE_WORD_GROUP) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC])
     [`n:int`,`j:int`; `n:int`,`i:int`; `n - &1`,`i:int`;
      `n - &1`,`j - &1`] THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN REWRITE_TAC[loop_letter] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC LOOP_FACE_FACE_LETTER THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    (* both sides are homomorphisms L_n -> L_n that agree on <a> *)
    MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `n:int`;
      `\r. loop_face_word X i (n + &1) (loop_degeneracy_word j r)`;
      `\r. if i < j then loop_degeneracy_word (j - &1)
                           (loop_face_word X i n r)
           else if i = j \/ i = j + &1 then r
           else loop_degeneracy_word j (loop_face_word X (i - &1) n r)`]
      LOOP_WORD_MAPS_EQ) THEN
    BETA_TAC THEN
    ANTS_TAC THENL [ALL_TAC; DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]]
    THEN
    MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `j:int`]
      LOOP_DEGENERACY_WORD_GROUP) THEN
    MP_TAC(REWRITE_RULE[INT_ARITH `(n + &1) - &1 = n:int`]
      (SPECL [`X:simplicial_set`; `n + &1`; `i:int`]
        LOOP_FACE_WORD_GROUP)) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `(a /\ b) /\ c ==> a /\ b /\ c`) THEN
    CONJ_TAC THENL
     [ALL_TAC;
      REWRITE_TAC[loop_letter] THEN REPEAT STRIP_TAC THEN
      MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `a:abstract_simplex`;
        `i:int`; `j:int`] LOOP_FACE_DEGENERACY_LETTER) THEN
      ASM_REWRITE_TAC[]] THEN
    ASM_CASES_TAC `i < j:int` THEN ASM_REWRITE_TAC[] THENL
     [MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `i:int`]
        LOOP_FACE_WORD_GROUP) THEN
      MP_TAC(REWRITE_RULE[INT_SUB_ADD] (SPECL [`X:simplicial_set`;
        `n - &1`; `j - &1`] LOOP_DEGENERACY_WORD_GROUP)) THEN
      ASM_REWRITE_TAC[] THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_CASES_TAC `i = j \/ i = j + &1` THEN ASM_REWRITE_TAC[] THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `i - &1`]
      LOOP_FACE_WORD_GROUP) THEN
    MP_TAC(REWRITE_RULE[INT_SUB_ADD] (SPECL [`X:simplicial_set`;
      `n - &1`; `j:int`] LOOP_DEGENERACY_WORD_GROUP)) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Helpers for Lemma "Normalization of words".                               *)
(* ------------------------------------------------------------------------- *)

(* normalize_loop of a word that is not empty: C is the list of the
   indices of the first letter that all letters have, and every letter
   Absm K y becomes Absm K' y with K' the x - #{c in C | c < x} for the x
   in K outside C *)
let NORMALIZE_LOOP_NONEMPTY = prove
 (`!n l C.
     ~(l = []) /\
     C = FILTER (\i. ALL (\(a,e:int). MEM i (degeneracy_indices
                                              (absm_degeneracy a))) l)
           (degeneracy_indices (absm_degeneracy (FST (HD l))))
     ==> normalize_loop n l =
         Absm (Dgop C)
           (Loop (MAP (\(a,e).
                    (Absm (Dgop (list_filter_map
                       (\x. if MEM x C then NONE
                            else SOME (x - list_length
                                             (FILTER (\c. c < x) C)))
                       (degeneracy_indices (absm_degeneracy a))))
                       (absm_simplex a),e)) l))`,
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `l:(abstract_simplex#int)list` list_CASES) THEN
  REWRITE_TAC[NOT_CONS_NIL; HD] THEN
  SPEC_TAC(`h:abstract_simplex#int`,`h:abstract_simplex#int`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`a0:abstract_simplex`; `e0:int`] THEN
  STRUCT_CASES_TAC(SPEC `a0:abstract_simplex` ABSM_CASES) THEN
  STRUCT_CASES_TAC(SPEC `d:degeneracy` DGOP_CASES) THEN
  REWRITE_TAC[FST; absm_degeneracy; degeneracy_indices] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[REWRITE_RULE[ABSM_MATCH] normalize_loop] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF; PAIR_EQ; CONS_11;
    injectivity "abstract_simplex"; injectivity "degeneracy";
    UNWIND_THM1; UNWIND_THM2; EXISTS_UNIQUE_REFL; SELECT_REFL;
    GSYM CONJ_ASSOC]);;

(* the list C of normalize_loop holds the indices common to all letters,
   strictly decreasing when the first letter's indices are *)
let NORMALIZE_COMMON_INDICES = prove
 (`!l:(abstract_simplex#int)list i.
     ~(l = [])
     ==> (MEM i (FILTER (\i. ALL (\(a,e:int). MEM i (degeneracy_indices
                                                 (absm_degeneracy a)))
                                                   l)
                  (degeneracy_indices (absm_degeneracy (FST (HD l)))))
                    <=>
          ALL (\(a,e:int). MEM i (degeneracy_indices
            (absm_degeneracy a)))
            l)`,
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `l:(abstract_simplex#int)list` list_CASES) THEN
  REWRITE_TAC[NOT_CONS_NIL; HD; MEM_FILTER] THEN
  SPEC_TAC(`h:abstract_simplex#int`,`h:abstract_simplex#int`) THEN
  REWRITE_TAC[FORALL_PAIR_THM; ALL; FST] THEN MESON_TAC[]);;

(* an abstract simplex from its parts *)
let ABSM_PARTS = prove
 (`!a. Absm (Dgop (degeneracy_indices (absm_degeneracy a)))
   (absm_simplex a)
       = a`,
  GEN_TAC THEN
    STRUCT_CASES_TAC(SPEC `a:abstract_simplex` ABSM_CASES) THEN
  STRUCT_CASES_TAC(SPEC `d:degeneracy` DGOP_CASES) THEN
  REWRITE_TAC[absm_degeneracy; absm_simplex; degeneracy_indices]);;

(* MAP on the letters of a word, composed and as the identity *)
let MAP_LETTERS = prove
 (`(!(f:A->B) (g:C->A) (l:(C#D)list).
      MAP (\(a,e). (f a,e)) (MAP (\(b,e). (g b,e)) l) =
      MAP (\(b,e). (f (g b),e)) l) /\
   (!(f:A->A) (l:(A#D)list).
      (!b e. MEM (b,e) l ==> f b = b) ==> MAP (\(b,e). (f b,e)) l = l)`,
  CONJ_TAC THEN GEN_TAC THENL [GEN_TAC; ALL_TAC] THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[MAP; MEM] THEN
  SPEC_TAC(`h:C#D`,`h:C#D`) THEN TRY(SPEC_TAC(`h:A#D`,`h:A#D`)) THEN
  REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ; CONS_11] THEN
  ASM_MESON_TAC[]);;

(* the indices of a letter of dimension n are below n: they are a valid
   degeneracy in dimension n *)
let LOOP_LETTER_VALID = prove
 (`!X n a. loop_letter X n a
           ==> degeneracy_valid n
                 (Dgop (degeneracy_indices (absm_degeneracy a)))`,
  REWRITE_TAC[loop_letter; LAST_DEGENERATE_INDICES] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    ABSTRACT_MEMBER_INDICES) THEN
  ASM_REWRITE_TAC[DEGENERACY_VALID_PAIRWISE] THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM ALL_MEM]) THEN
  X_GEN_TAC `x:int` THEN DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `x:int`)) THEN
    ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `x:int = n` THEN ASM_REWRITE_TAC[] THENL
   [ASM_MESON_TAC[]; ASM_ARITH_TAC]);;

(* the members of the rest of K after C, x |-> x - #{c in C | c < x} on
   the x in K outside C *)
let MEM_REST_INDICES = prove
 (`!C k y.
     MEM y (list_filter_map
              (\x. if MEM x C then NONE
                   else SOME (x - list_length (FILTER (\c.
                     c < x) C))) k)
     <=> ?x. MEM x k /\ ~MEM x C /\
             y = x - list_length (FILTER (\c. c < x) C)`,
  REWRITE_TAC[MEM_LIST_FILTER_MAP] THEN REPEAT GEN_TAC THEN
  AP_TERM_TAC THEN ABS_TAC THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[option_DISTINCT; option_INJ] THEN MESON_TAC[]);;

(* Lemma loopnormalize (a) for one letter Absm K y with C in K: the
   letter Absm K' y that normalize_loop writes, K' the rest of K after
   C, is a letter of dimension n - |C| with s_C (Absm K' y) = Absm K y
   (Lemma monotone (j) as EXTRACT_REST_COMPOSE: the rest is valid in
   dimension n - |C|, and K is compose_degeneracies C K') *)
let LOOP_LETTER_REST = prove
 (`!X n a C.
     valid_simplicial_set X /\ &0 <= n /\ loop_letter X n a /\
     PAIRWISE (\a b. b < a) C /\
     (!x. MEM x C ==> MEM x (degeneracy_indices (absm_degeneracy a)))
     ==> degeneracy_valid n (Dgop C) /\
         degeneracy_valid (n - list_length C)
           (Dgop (list_filter_map
              (\x. if MEM x C then NONE
                   else SOME (x - list_length (FILTER (\c. c < x) C)))
              (degeneracy_indices (absm_degeneracy a)))) /\
         loop_letter X (n - list_length C)
           (Absm (Dgop (list_filter_map
              (\x. if MEM x C then NONE
                   else SOME (x - list_length (FILTER (\c. c < x) C)))
              (degeneracy_indices (absm_degeneracy a))))
              (absm_simplex a)) /\
         degenerate (Dgop C)
           (Absm (Dgop (list_filter_map
              (\x. if MEM x C then NONE
                   else SOME (x - list_length (FILTER (\c. c < x) C)))
              (degeneracy_indices (absm_degeneracy a))))
              (absm_simplex a)) = a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `k = degeneracy_indices (absm_degeneracy a)` THEN
  ABBREV_TAC `r = list_filter_map
    (\x. if MEM x C then NONE
         else SOME (x - list_length (FILTER (\c. c < x) C))) k` THEN
  MP_TAC(SPECL [`n:int`; `k:int list`; `C:int list`]
    EXTRACT_REST_COMPOSE) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[LOOP_LETTER_VALID]; ASM_REWRITE_TAC[] THEN
     STRIP_TAC] THEN
  ASM_REWRITE_TAC[degenerate] THEN
  CONJ_TAC THENL
   [ALL_TAC; EXPAND_TAC "k" THEN REWRITE_TAC[ABSM_PARTS]] THEN
  MP_TAC(SPECL [`n:int`; `Dgop C`; `Dgop r`]
    DEGENERACY_SURJECTION_COMPOSE) THEN
  ASM_REWRITE_TAC[degeneracy_length] THEN STRIP_TAC THEN
  UNDISCH_TAC `loop_letter X n a` THEN
  REWRITE_TAC[loop_letter; LAST_DEGENERATE_INDICES] THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o RAND_CONV) [GSYM
    ABSM_PARTS] THEN
  ASM_REWRITE_TAC[ABSTRACT_MEMBER_ABSM; degeneracy_length;
    absm_degeneracy;
    absm_simplex; degeneracy_indices] THEN
  STRIP_TAC THEN
  UNDISCH_TAC `degeneracy_valid (n - list_length (C:int list)) (Dgop r)`
  THEN
  REWRITE_TAC[DEGENERACY_VALID_PAIRWISE; GSYM ALL_MEM] THEN
    STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[INT_ARITH `x < m ==> x < m + &1:int`];
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (find_term ((=) `simplicial_member`)) (concl th))) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    INT_ARITH_TAC;
    ASM_MESON_TAC[INT_LT_REFL]]);;

(* Lemma loopnormalize (a): an index common to all the rests K' would be
   x - #{c in C | c < x} for an x common to all the K outside C, as this
   map is strictly increasing outside C *)
let REST_INDICES_NO_COMMON = prove
 (`!l C.
     ~(l = []) /\ PAIRWISE (\a b. b < a) C /\
     (!x. MEM x C <=>
          ALL (\(a,e:int). MEM x (degeneracy_indices
            (absm_degeneracy a)))
            l)
     ==> !i. ~ALL (\(a,e:int).
                MEM i (list_filter_map
                  (\x. if MEM x C then NONE
                       else SOME (x - list_length (FILTER (\c.
                         c < x) C)))
                  (degeneracy_indices (absm_degeneracy a)))) l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN
  REWRITE_TAC[MEM_REST_INDICES; ALL_MEM_PAIRS] THEN DISCH_TAC THEN
  SUBGOAL_THEN `?a0:abstract_simplex e0:int. MEM (a0,e0) l`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~(l:(abstract_simplex#int)list = [])` THEN
    STRUCT_CASES_TAC(ISPEC `l:(abstract_simplex#int)list`
      list_CASES) THEN
    REWRITE_TAC[MEM; EXISTS_PAIR_THM] THEN MESON_TAC[PAIR];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> MP_TAC(MATCH_MP th
    (ASSUME `MEM (a0:abstract_simplex,e0:int) l`))) THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:int` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ALL (\(a,e:int). MEM x0 (degeneracy_indices
                  (absm_degeneracy a))) l` (fun th ->
                    ASM_MESON_TAC[th]) THEN
  REWRITE_TAC[ALL_MEM_PAIRS] THEN
  MAP_EVERY X_GEN_TAC [`a:abstract_simplex`; `e:int`] THEN
    DISCH_TAC THEN
  FIRST_ASSUM(fun th -> MP_TAC(MATCH_MP th
    (ASSUME `MEM (a:abstract_simplex,e:int) l`))) THEN
  DISCH_THEN(X_CHOOSE_THEN `x:int` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `x:int = x0` (fun th -> ASM_MESON_TAC[th]) THEN
  MAP_EVERY (fun (p,q) -> MP_TAC(CONV_RULE(ONCE_DEPTH_CONV(fun t ->
      if is_abs t then ALPHA_CONV `c:int` t else failwith "alpha"))
      (SPECL [`C:int list`; p; q] COUNT_BELOW_STRICT)))
    [`x:int`,`x0:int`; `x0:int`,`x:int`] THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `i = x - list_length (FILTER (\c. c < x) (C:int
    list))` THEN
  UNDISCH_TAC `i = x0 - list_length (FILTER (\c. c < x0) (C:int
    list))` THEN
  INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Lemma "Normalization of words".                                           *)
(* ------------------------------------------------------------------------- *)

(* Lemma loopnormalize (a), bp-m8.tex: N [] is the degenerate base point
   of F; for a word l of L_n that is not empty, with C the indices
   common to the degeneracies of all its letters, C is valid in
   dimension n and N l = Absm C (Loop l') for a word l' of L_(n - |C|)
   that is not empty, whose letters have no index in common, and with l
   = S_C l'; so N l is an abstract member of F of dimension n *)
let NORMALIZE_LOOP = prove
 (`!X n l.
     valid_simplicial_set X /\ loop_words X n l
     ==> normalize_loop n [] =
         degenerate_base_point (group_simplicial_set (loop_group X)) n
           /\
         (~(l = [])
          ==> ?C l'. (!i. MEM i C <=>
                          ALL (\(a,e:int).
                                 MEM i (degeneracy_indices
                                          (absm_degeneracy a))) l) /\
                     degeneracy_valid n (Dgop C) /\
                     normalize_loop n l = Absm (Dgop C) (Loop l') /\
                     loop_words X (n - list_length C) l' /\
                     ~(l' = []) /\
                     (!i. ~ALL (\(a,e:int).
                                  MEM i (degeneracy_indices
                                           (absm_degeneracy a))) l') /\
                     l = MAP (\(b,e). (degenerate (Dgop C) b,e)) l') /\
         abstract_member (group_simplicial_set (loop_group X)) n
           (normalize_loop n l)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= n` ASSUME_TAC THENL
   [ASM_MESON_TAC[loop_words]; ALL_TAC] THEN
  SUBGOAL_THEN
   `normalize_loop n [] =
    degenerate_base_point (group_simplicial_set (loop_group X)) n`
  ASSUME_TAC THENL
   [REWRITE_TAC[normalize_loop] THEN
     CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
    REWRITE_TAC[degenerate_base_point; LOOP_GROUP_PARTS];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [ALL_TAC;
    ASM_CASES_TAC `l:(abstract_simplex#int)list = []` THEN
    ASM_REWRITE_TAC[] THENL
     [MATCH_MP_TAC(CONJUNCT2 DEGENERATE_BASE_POINT) THEN
      ASM_REWRITE_TAC[LOOP_GROUP_PARTS; injectivity "simplex";
        UNWIND_THM1] THEN
      REWRITE_TAC[loop_words; INT_LE_REFL; REDUCED_WORD_CONS; ALL] THEN
      INT_ARITH_TAC;
      DISCH_THEN(X_CHOOSE_THEN `C:int list` (X_CHOOSE_THEN
        `l':(abstract_simplex#int)list` STRIP_ASSUME_TAC)) THEN
      ASM_REWRITE_TAC[ABSTRACT_MEMBER_ABSM; degeneracy_length;
        LOOP_GROUP_PARTS; injectivity "simplex"; UNWIND_THM1] THEN
      ASM_MESON_TAC[]]] THEN
  DISCH_TAC THEN
  ABBREV_TAC
   `C = FILTER (\i. ALL (\(a,e:int). MEM i (degeneracy_indices
                                             (absm_degeneracy a))) l)
          (degeneracy_indices (absm_degeneracy (FST (HD l))))` THEN
  SUBGOAL_THEN
   `!i. MEM i C <=>
        ALL (\(a,e:int). MEM i (degeneracy_indices
          (absm_degeneracy a))) l`
  ASSUME_TAC THENL
   [EXPAND_TAC "C" THEN ASM_SIMP_TAC[NORMALIZE_COMMON_INDICES];
     ALL_TAC] THEN
  SUBGOAL_THEN
   `!a e. MEM (a:abstract_simplex,e:int) l
          ==> loop_letter X n a /\ ~(e = &0) /\
              !x. MEM x C
                ==> MEM x (degeneracy_indices (absm_degeneracy a))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `loop_words X n l` THEN
    ASM_REWRITE_TAC[loop_words; reduced_word; ALL_MEM_PAIRS] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `PAIRWISE (\a b. b < a) (C:int list)` ASSUME_TAC THENL
   [EXPAND_TAC "C" THEN MATCH_MP_TAC PAIRWISE_DECREASING_FILTER THEN
    UNDISCH_TAC `~(l:(abstract_simplex#int)list = [])` THEN
    UNDISCH_TAC `!a e. MEM (a:abstract_simplex,e:int) l
       ==> loop_letter X n a /\ ~(e = &0) /\
           !x. MEM x C
             ==> MEM x (degeneracy_indices (absm_degeneracy a))`
    THEN
    STRUCT_CASES_TAC(ISPEC `l:(abstract_simplex#int)list`
      list_CASES) THEN
    REWRITE_TAC[NOT_CONS_NIL; HD; MEM] THEN
    SPEC_TAC(`h:abstract_simplex#int`,`h:abstract_simplex#int`) THEN
    REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
    MESON_TAC[LOOP_LETTER_VALID; DEGENERACY_VALID_PAIRWISE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a e. MEM (a:abstract_simplex,e:int) l
          ==> degeneracy_valid n (Dgop C) /\
              degeneracy_valid (n - list_length C)
                (Dgop (list_filter_map
                   (\x. if MEM x C then NONE
                        else SOME (x - list_length (FILTER (\c.
                          c < x) C)))
                   (degeneracy_indices (absm_degeneracy a)))) /\
              loop_letter X (n - list_length C)
                (Absm (Dgop (list_filter_map
                   (\x. if MEM x C then NONE
                        else SOME (x - list_length (FILTER (\c.
                          c < x) C)))
                   (degeneracy_indices (absm_degeneracy a))))
                   (absm_simplex a)) /\
              degenerate (Dgop C)
                (Absm (Dgop (list_filter_map
                   (\x. if MEM x C then NONE
                        else SOME (x - list_length (FILTER (\c.
                          c < x) C)))
                   (degeneracy_indices (absm_degeneracy a))))
                   (absm_simplex a)) = a`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
     MATCH_MP_TAC LOOP_LETTER_REST THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?a0:abstract_simplex e0:int. MEM (a0,e0) l`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~(l:(abstract_simplex#int)list = [])` THEN
    STRUCT_CASES_TAC(ISPEC `l:(abstract_simplex#int)list`
      list_CASES) THEN
    REWRITE_TAC[MEM; EXISTS_PAIR_THM] THEN MESON_TAC[PAIR];
    ALL_TAC] THEN
  SUBGOAL_THEN `degeneracy_valid n (Dgop C)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`C:int list`;
    `MAP (\(a,e:int). (Absm (Dgop (list_filter_map
            (\x. if MEM x C then NONE
                 else SOME (x - list_length (FILTER (\c. c < x) C)))
            (degeneracy_indices (absm_degeneracy a))))
            (absm_simplex a),e)) l`] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    (* the normal form *)
    MATCH_MP_TAC NORMALIZE_LOOP_NONEMPTY THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; EXPAND_TAC "C" THEN
      REFL_TAC];
    (* the new word is in L_(n - |C|) *)
    REWRITE_TAC[loop_words] THEN REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `degeneracy_valid n (Dgop C)` THEN
      REWRITE_TAC[DEGENERACY_VALID_PAIRWISE] THEN STRIP_TAC THEN
      MP_TAC(SPECL [`C:int list`; `&0`; `n:int`]
        PAIRWISE_DECREASING_LENGTH_BOUND) THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      MATCH_MP_TAC REDUCED_WORD_MAP_INJECTIVE THEN
      CONJ_TAC THENL [ASM_MESON_TAC[loop_words]; ALL_TAC] THEN
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      ASM_MESON_TAC[];
      REWRITE_TAC[ALL_MEM_PAIRS; MEM_MAP; EXISTS_PAIR_THM; PAIR_EQ] THEN
      ASM_MESON_TAC[]];
    REWRITE_TAC[MAP_EQ_NIL] THEN FIRST_ASSUM ACCEPT_TAC;
    (* no common index *)
    REWRITE_TAC[ALL_MAP; o_DEF] THEN GEN_TAC THEN
    MP_TAC(SPECL [`l:(abstract_simplex#int)list`; `C:int list`]
      REST_INDICES_NO_COMMON) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `i:int`) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN AP_THM_TAC THEN
    AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM] THEN
    REWRITE_TAC[absm_degeneracy; degeneracy_indices];
    (* l = S_C l' *)
    REWRITE_TAC[MAP_LETTERS] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC(CONJUNCT2 MAP_LETTERS) THEN ASM_MESON_TAC[]]);;

(* the parts of degenerate d b *)
let DEGENERATE_PARTS = prove
 (`!d b. absm_degeneracy (degenerate d b) =
         compose_degeneracies d (absm_degeneracy b) /\
         absm_simplex (degenerate d b) = absm_simplex b`,
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(SPEC `b:abstract_simplex` ABSM_CASES) THEN
  REWRITE_TAC[degenerate; absm_degeneracy; absm_simplex]);;

(* Lemma loopnormalize (b) for one letter b of dimension n - |J|: the
   degeneracy K of s_J b is valid in dimension n, it has the pi
   pi_K' o pi_J (Lemma monotone (h)), so it repeats exactly at J and at
   the t not in J with pi_J(t) in K', the indices K' of b; and the rest
   of K after J is K' again *)
let LOOP_LETTER_DEGENERATE = prove
 (`!X n J b.
     valid_simplicial_set X /\ degeneracy_valid n (Dgop J) /\
     &0 <= n - list_length J /\ loop_letter X (n - list_length J) b
     ==> degeneracy_valid n (Dgop (degeneracy_indices
           (absm_degeneracy (degenerate (Dgop J) b)))) /\
         (!i. &0 <= i
              ==> (MEM i (degeneracy_indices
                            (absm_degeneracy (degenerate (Dgop
                              J) b))) <=>
                   MEM i J \/
                   i < n /\
                   MEM (i - list_length (FILTER (\j. j < i) J))
                     (degeneracy_indices (absm_degeneracy b)))) /\
         list_filter_map
           (\x. if MEM x J then NONE
                else SOME (x - list_length (FILTER (\c. c < x) J)))
           (degeneracy_indices (absm_degeneracy (degenerate
             (Dgop J) b))) =
         degeneracy_indices (absm_degeneracy b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= n` ASSUME_TAC THENL
   [UNDISCH_TAC `&0 <= n - list_length (J:int list)` THEN
    REWRITE_TAC[list_length] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `r = degeneracy_indices (absm_degeneracy b)` THEN
  SUBGOAL_THEN `degeneracy_valid (n - list_length (J:int
    list)) (Dgop r)`
  ASSUME_TAC THENL [ASM_MESON_TAC[LOOP_LETTER_VALID]; ALL_TAC] THEN
  SUBGOAL_THEN `absm_degeneracy b = Dgop r` ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN
    STRUCT_CASES_TAC(SPEC `absm_degeneracy b` DGOP_CASES) THEN
    REWRITE_TAC[degeneracy_indices];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[DEGENERATE_PARTS] THEN
  MP_TAC(SPEC `compose_degeneracies (Dgop J) (Dgop r)` DGOP_CASES) THEN
  DISCH_THEN(X_CHOOSE_TAC `l:int list`) THEN
  ASM_REWRITE_TAC[degeneracy_indices] THEN
  MP_TAC(SPECL [`n:int`; `Dgop J`; `Dgop r`]
    DEGENERACY_SURJECTION_COMPOSE) THEN
  ASM_REWRITE_TAC[degeneracy_length] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `i:int` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`n:int`; `J:int list`; `r:int list`; `l:int list`]
      MEM_COMPOSE_DEGENERACIES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `num_of_int i`) THEN
    ASM_SIMP_TAC[INT_OF_NUM_OF_INT];
    ALL_TAC] THEN
  MP_TAC(SPECL [`n:int`; `l:int list`; `J:int list`]
    EXTRACT_REST_COMPOSE) THEN
  ANTS_TAC THENL
   [MP_TAC(SPECL [`n:int`; `J:int list`; `r:int list`; `l:int list`]
      MEM_COMPOSE_DEGENERACIES) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `degeneracy_valid n (Dgop J)` THEN
    REWRITE_TAC[DEGENERACY_VALID_PAIRWISE; GSYM ALL_MEM] THEN
      STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:int` THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 <= x` ASSUME_TAC THENL
      [ASM_MESON_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `num_of_int x` o check (fun th ->
      is_forall(concl th) &&
      type_of(fst(dest_forall(concl th))) = `:num`)) THEN
    ASM_SIMP_TAC[INT_OF_NUM_OF_INT];
    ALL_TAC] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`n:int`; `J:int list`;
    `Dgop (list_filter_map
       (\x. if MEM x J then NONE
            else SOME (x - list_length (FILTER (\c. c < x) J))) l)`;
    `Dgop r`] COMPOSE_DEGENERACIES_CANCEL) THEN
  ASM_REWRITE_TAC[injectivity "degeneracy"]);;

(* Lemma loopnormalize (b), bp-m8.tex: if l = S_J l' for a J valid in
   dimension n and a word l' of L_(n - |J|) that is not empty and whose
   letters have no index in common, then N l = Absm J (Loop l') *)
let NORMALIZE_LOOP_DEGENERATE = prove
 (`!X n J l'.
     valid_simplicial_set X /\ degeneracy_valid n (Dgop J) /\
     loop_words X (n - list_length J) l' /\ ~(l' = []) /\
     (!i. ~ALL (\(a,e:int).
                  MEM i (degeneracy_indices (absm_degeneracy a))) l')
     ==> normalize_loop n (MAP (\(b,e). (degenerate (Dgop J) b,e)) l') =
         Absm (Dgop J) (Loop l')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= n - list_length (J:int list)` ASSUME_TAC THENL
   [ASM_MESON_TAC[loop_words]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!b e. MEM (b,e:int) l'
          ==> degeneracy_valid n (Dgop (degeneracy_indices
                (absm_degeneracy (degenerate (Dgop J) b)))) /\
              (!i. &0 <= i
                   ==> (MEM i (degeneracy_indices
                          (absm_degeneracy (degenerate (Dgop J) b))) <=>
                        MEM i J \/
                        i < n /\
                        MEM (i - list_length (FILTER (\j. j < i) J))
                          (degeneracy_indices (absm_degeneracy b)))) /\
              list_filter_map
                (\x. if MEM x J then NONE
                     else SOME (x - list_length (FILTER (\c. c < x) J)))
                (degeneracy_indices
                   (absm_degeneracy (degenerate (Dgop J) b))) =
              degeneracy_indices (absm_degeneracy b)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC LOOP_LETTER_DEGENERATE THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `loop_words X (n - list_length (J:int list)) l'` THEN
    REWRITE_TAC[loop_words; ALL_MEM_PAIRS] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?b0:abstract_simplex e0:int. MEM (b0,e0) l'`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~(l':(abstract_simplex#int)list = [])` THEN
    STRUCT_CASES_TAC(ISPEC `l':(abstract_simplex#int)list`
      list_CASES) THEN
    REWRITE_TAC[MEM; EXISTS_PAIR_THM] THEN MESON_TAC[PAIR];
    ALL_TAC] THEN
  (* the indices common to all letters of S_J l' are those of J *)
  SUBGOAL_THEN
   `J = FILTER (\i. ALL (\(a,e:int). MEM i (degeneracy_indices
                                             (absm_degeneracy a)))
                      (MAP (\(b,e). (degenerate (Dgop J) b,e)) l'))
          (degeneracy_indices (absm_degeneracy
             (FST (HD (MAP (\(b,e). (degenerate (Dgop J) b,e)) l')))))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC PAIRWISE_DECREASING_MEM_EQ THEN REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[DEGENERACY_VALID_PAIRWISE];
      MATCH_MP_TAC PAIRWISE_DECREASING_FILTER THEN
      UNDISCH_TAC `~(l':(abstract_simplex#int)list = [])` THEN
      UNDISCH_TAC `!b e. MEM (b,e:int) l'
        ==> degeneracy_valid n (Dgop (degeneracy_indices
              (absm_degeneracy (degenerate (Dgop J) b)))) /\
            (!i. &0 <= i
                 ==> (MEM i (degeneracy_indices
                        (absm_degeneracy (degenerate (Dgop J) b))) <=>
                      MEM i J \/
                      i < n /\
                      MEM (i - list_length (FILTER (\j. j < i) J))
                        (degeneracy_indices (absm_degeneracy b)))) /\
            list_filter_map
              (\x. if MEM x J then NONE
                   else SOME (x - list_length (FILTER (\c. c < x) J)))
              (degeneracy_indices
                 (absm_degeneracy (degenerate (Dgop J) b))) =
            degeneracy_indices (absm_degeneracy b)` THEN
      STRUCT_CASES_TAC(ISPEC `l':(abstract_simplex#int)list` list_CASES)
      THEN REWRITE_TAC[NOT_CONS_NIL; MAP; HD; MEM] THEN
      SPEC_TAC(`h:abstract_simplex#int`,`h:abstract_simplex#int`) THEN
      REWRITE_TAC[FORALL_PAIR_THM] THEN
        CONV_TAC(DEPTH_CONV GEN_BETA_CONV)
      THEN REWRITE_TAC[FST] THEN
      MESON_TAC[DEGENERACY_VALID_PAIRWISE];
      ALL_TAC] THEN
    X_GEN_TAC `i:int` THEN
    ASM_SIMP_TAC[NORMALIZE_COMMON_INDICES; MAP_EQ_NIL] THEN
    SUBGOAL_THEN
     `ALL (\(a,e:int). MEM i (degeneracy_indices (absm_degeneracy a)))
        (MAP (\(b,e). (degenerate (Dgop J) b,e)) l') <=>
      !b e. MEM (b,e:int) l'
            ==> MEM i (degeneracy_indices
                         (absm_degeneracy (degenerate (Dgop J) b)))`
    SUBST1_TAC THENL
     [REWRITE_TAC[ALL_MAP; GSYM ALL_MEM; o_DEF; FORALL_PAIR_THM] THEN
      CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[];
      ALL_TAC] THEN
    EQ_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `&0 <= i` ASSUME_TAC THENL
       [UNDISCH_TAC `MEM (i:int) J` THEN
        UNDISCH_TAC `degeneracy_valid n (Dgop J)` THEN
        REWRITE_TAC[DEGENERACY_VALID_PAIRWISE; GSYM ALL_MEM] THEN
        MESON_TAC[];
        ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`b:abstract_simplex`; `e:int`] o
        check (fun th -> can (find_term ((=) `degeneracy_valid`))
          (concl th))) THEN
      ASM_SIMP_TAC[];
      DISCH_TAC THEN
      SUBGOAL_THEN `&0 <= i` ASSUME_TAC THENL
       [SUBGOAL_THEN
         `MEM i (degeneracy_indices
                   (absm_degeneracy (degenerate (Dgop J) b0))) /\
          degeneracy_valid n (Dgop (degeneracy_indices
                   (absm_degeneracy (degenerate (Dgop J) b0))))`
        MP_TAC THENL
         [ASM_MESON_TAC[];
          REWRITE_TAC[DEGENERACY_VALID_PAIRWISE; GSYM ALL_MEM] THEN
          MESON_TAC[]];
        ALL_TAC] THEN
      ASM_CASES_TAC `MEM (i:int) J` THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC
        `i - list_length (FILTER (\j. j < i) (J:int list))` o
        check (fun th -> is_forall(concl th) &&
          is_neg(snd(dest_forall(concl th))))) THEN
      REWRITE_TAC[ALL_MEM_PAIRS] THEN ASM_MESON_TAC[]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`n:int`;
    `MAP (\(b,e). (degenerate (Dgop J) b,e))
       (l':(abstract_simplex#int)list)`; `J:int list`]
    NORMALIZE_LOOP_NONEMPTY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[MAP_EQ_NIL] THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[injectivity "abstract_simplex"; injectivity "simplex";
    MAP_LETTERS] THEN
  MATCH_MP_TAC(CONJUNCT2 MAP_LETTERS) THEN
  MAP_EVERY X_GEN_TAC [`b:abstract_simplex`; `e:int`] THEN
    DISCH_TAC THEN
  REWRITE_TAC[GSYM(CONJUNCT1(SPEC_ALL DEGENERATE_PARTS))] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`b:abstract_simplex`; `e:int`] o
    check (fun th -> can (find_term ((=) `degeneracy_valid`))
      (concl th))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[DEGENERATE_PARTS; ABSM_PARTS]);;

(* the word of Absm d (Loop l): the letters of l with d applied *)
let LOOP_WORD_ABSM = prove
 (`!d l. loop_word (Absm d (Loop l)) =
         MAP (\(b,e:int). (degenerate d b,e)) l`,
  REWRITE_TAC[loop_word] THEN CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  REWRITE_TAC[]);;

(* s_(j :: J) = s_j s_J *)
let DEGENERATE_DGOP_CONS_ONCE = prove
 (`!j J b. degenerate (Dgop (CONS j J)) b =
           degenerate_once j (degenerate (Dgop J) b)`,
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(SPEC `b:abstract_simplex` ABSM_CASES) THEN
  REWRITE_TAC[degenerate; degenerate_once;
    compose_degeneracies; ITLIST]);;

(* S_J maps L_m to L_(m + |J|), for J valid in dimension m + |J|: Lemma
   letters (b) applied index by index *)
let LOOP_WORDS_DEGENERATE = prove
 (`!X J m l.
     valid_simplicial_set X /\
     degeneracy_valid (m + list_length J) (Dgop J) /\ loop_words X m l
     ==> loop_words X (m + list_length J)
           (MAP (\(b,e:int). (degenerate (Dgop J) b,e)) l)`,
  GEN_TAC THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[list_length; LENGTH; INT_ADD_RID] THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `MAP (\(b,e:int). (degenerate (Dgop []) b,e)) l = l`
      (fun th -> ASM_REWRITE_TAC[th]) THEN
    MATCH_MP_TAC(CONJUNCT2 MAP_LETTERS) THEN
    REWRITE_TAC[DEGENERATE_DGOP_NIL];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC `degeneracy_valid (m + list_length (CONS h t)) (Dgop
    (CONS h t))`
  THEN REWRITE_TAC[DEGENERACY_VALID_PAIRWISE; PAIRWISE; ALL;
    list_length; LENGTH; GSYM INT_OF_NUM_SUC] THEN
  REWRITE_TAC[GSYM list_length] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`m:int`;
    `l:(abstract_simplex#int)list`])
  THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[DEGENERACY_VALID_PAIRWISE] THEN
    UNDISCH_TAC `ALL (\b. b < h) t` THEN
    UNDISCH_TAC `ALL (\x. &0 <= x /\ x < m + list_length t + &1) t` THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN
    SUBGOAL_THEN `h < m + list_length (t:int list) + &1` MP_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MESON_TAC[INT_ARITH `x < h /\ h < m + l + &1 ==> x < m + l:int`];
    DISCH_TAC] THEN
  MP_TAC(SPECL [`X:simplicial_set`; `m + list_length (t:int list)`;
    `h:int`] LOOP_DEGENERACY_WORD) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `MAP (\(b,
    e:int). (degenerate (Dgop t) b,e)) l`
    o el 2 o CONJUNCTS) THEN
  ASM_REWRITE_TAC[loop_degeneracy_word; MAP_LETTERS;
    DEGENERATE_DGOP_CONS_ONCE; INT_ADD_ASSOC]);;

(* a degeneracy valid in dimension n with n indices is s_(n-1) ... s_0 *)
let FULL_DEGENERACY_DOWN = prove
 (`!J n. degeneracy_valid n (Dgop J) /\ list_length J = n
         ==> J = list_init n (\k. n - &1 - k)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[list_length; LENGTH] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[DOWN_POSITIONS];
    ALL_TAC] THEN
  REWRITE_TAC[DEGENERACY_VALID_PAIRWISE; PAIRWISE; ALL; list_length;
    LENGTH; GSYM INT_OF_NUM_SUC] THEN
  REWRITE_TAC[GSYM list_length] THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`t:int list`; `&0`; `h:int`]
    PAIRWISE_DECREASING_LENGTH_BOUND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ALL (\b. b < h) t` THEN
    UNDISCH_TAC `ALL (\x. &0 <= x /\ x < n) t` THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[];
    DISCH_TAC] THEN
  SUBGOAL_THEN `h = n - &1` SUBST_ALL_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n - &1`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[DEGENERACY_VALID_PAIRWISE] THEN
    CONJ_TAC THENL [ALL_TAC; ASM_ARITH_TAC] THEN
    UNDISCH_TAC `ALL (\b. b < n - &1) t` THEN
    UNDISCH_TAC `ALL (\x. &0 <= x /\ x < n) t` THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPEC `n - &1` DOWN_POSITIONS_SUC) THEN
  REWRITE_TAC[INT_SUB_ADD] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  REFL_TAC);;

(* Lemma loopnormalize (c), bp-m8.tex: U (N l) = l; and for every
   abstract member a of F of dimension n, U a is in L_n and N (U a) = a
   *)
let LOOP_WORD_NORMALIZE = prove
 (`!X n.
     valid_simplicial_set X
     ==> (!l. loop_words X n l
       ==> loop_word (normalize_loop n l) = l) /\
         (!a. abstract_member (group_simplicial_set (loop_group X)) n a
              ==> loop_words X n (loop_word a) /\
                  normalize_loop n (loop_word a) = a)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `l:(abstract_simplex#int)list` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`X:simplicial_set`; `n:int`;
      `l:(abstract_simplex#int)list`] NORMALIZE_LOOP) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `l:(abstract_simplex#int)list = []` THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
     [ASM_REWRITE_TAC[degenerate_base_point; LOOP_GROUP_PARTS;
        LOOP_WORD_ABSM; MAP];
      ALL_TAC] THEN
    FIRST_X_ASSUM(fun th -> REWRITE_TAC[check (fun th ->
      is_eq(concl th) && is_comb(lhs(concl th)) &&
      rand(lhs(concl th)) = `l:(abstract_simplex#int)list`) th]) THEN
    REWRITE_TAC[LOOP_WORD_ABSM] THEN
    CONV_TAC SYM_CONV THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `a:abstract_simplex` THEN
  STRUCT_CASES_TAC(SPEC `a:abstract_simplex` ABSM_CASES) THEN
  STRUCT_CASES_TAC(SPEC `d:degeneracy` DGOP_CASES) THEN
  REWRITE_TAC[ABSTRACT_MEMBER_ABSM; degeneracy_length; LOOP_GROUP_PARTS]
  THEN STRIP_TAC THEN ASM_REWRITE_TAC[LOOP_WORD_ABSM] THEN
  SUBGOAL_THEN `&0 <= n - list_length (l:int list)` ASSUME_TAC THENL
   [ASM_MESON_TAC[loop_words]; ALL_TAC] THEN
  ASM_CASES_TAC `l':(abstract_simplex#int)list = []` THENL
   [(* Loop [] is a member of dimension 0 only: l has all n indices *)
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN `list_length (l:int list) = n` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `&0` o check (is_forall o concl)) THEN
      REWRITE_TAC[ALL] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[MAP] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[loop_words; REDUCED_WORD_CONS; ALL] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && rhs(concl th) = `n:int`)) THEN
      REWRITE_TAC[list_length; INT_POS];
      ALL_TAC] THEN
    REWRITE_TAC[normalize_loop] THEN
      CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
    REWRITE_TAC[injectivity "abstract_simplex";
      injectivity "degeneracy"]
    THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC FULL_DEGENERACY_DOWN THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the letters of l' have no index in common at all *)
  SUBGOAL_THEN
   `!i. ~ALL (\(a,e:int).
               MEM i (degeneracy_indices (absm_degeneracy a))) l'`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:int` THEN
    ASM_CASES_TAC `&0 <= i /\ i < n - list_length (l:int list)` THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `~(l':(abstract_simplex#int)list = [])` THEN
    UNDISCH_TAC `loop_words X (n - list_length (l:int list)) l'` THEN
    STRUCT_CASES_TAC(ISPEC `l':(abstract_simplex#int)list`
      list_CASES) THEN
    REWRITE_TAC[NOT_CONS_NIL; loop_words; ALL] THEN
    SPEC_TAC(`h:abstract_simplex#int`,`h:abstract_simplex#int`) THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN
      CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP LOOP_LETTER_VALID) THEN
    REWRITE_TAC[DEGENERACY_VALID_PAIRWISE; GSYM ALL_MEM] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL [`X:simplicial_set`; `l:int list`;
      `n - list_length (l:int list)`; `l':(abstract_simplex#int)list`]
      LOOP_WORDS_DEGENERATE) THEN
    ASM_REWRITE_TAC[INT_SUB_ADD];
    MATCH_MP_TAC NORMALIZE_LOOP_DEGENERATE THEN
    EXISTS_TAC `X:simplicial_set` THEN ASM_REWRITE_TAC[]]);;

(* s_(n-1) ... s_0 is valid in dimension n, with n indices *)
let DOWN_LIST_VALID_LENGTH = prove
 (`!n. &0 <= n
       ==> degeneracy_valid n (Dgop (list_init n (\k. n - &1 - k))) /\
           list_length (list_init n (\k. n - &1 - k)) = n`,
  GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[LIST_LENGTH_LIST_INIT] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP INT_OF_NUM_OF_INT) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[DOWN_LIST_VALID]);;

(* s_j of s_(n-1) ... s_0 is s_n ... s_0, for 0 <= j <= n *)
let INSERT_INDEX_DOWN = prove
 (`!n j. &0 <= j /\ j <= n
         ==> insert_index j (list_init n (\k. n - &1 - k)) =
             list_init (n + &1) (\k. (n + &1) - &1 - k)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FULL_DEGENERACY_DOWN THEN
  MP_TAC(SPEC `n:int` DOWN_LIST_VALID_LENGTH) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`n:int`; `list_init n (\k. n - &1 - k)`; `j:int`]
    DEGENERACY_VALID_INSERT_INDEX) THEN
  ASM_SIMP_TAC[]);;

(* a degeneracy valid in dimension n is valid in dimension n + 1 *)
let DEGENERACY_VALID_SUC = prove
 (`!n J. degeneracy_valid n (Dgop J)
         ==> degeneracy_valid (n + &1) (Dgop J)`,
  REWRITE_TAC[DEGENERACY_VALID_PAIRWISE; GSYM ALL_MEM] THEN
  MESON_TAC[INT_ARITH `x < n ==> x < n + &1:int`]);;

(* Lemma loopnormalize (d), bp-m8.tex, for one letter: if k is an index
   of a letter a of dimension n, then a = s_k d_k a (Lemma simpid2 (b)),
   d_k a is a letter of dimension n - 1 (if it had the index n - 1,
   s_k d_k a would have n), and letter_face gives d_k a *)
let LOOP_LETTER_FACE_INDEX = prove
 (`!X n k a e.
     valid_simplicial_set X /\ loop_letter X n a /\
     MEM k (degeneracy_indices (absm_degeneracy a))
     ==> a = degenerate_once k (abstract_face X k (n + &1) a) /\
         loop_letter X (n - &1) (abstract_face X k (n + &1) a) /\
         letter_face X k n (a,e) = [(abstract_face X k (n + &1) a,e)]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= k /\ k < n` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP LOOP_LETTER_VALID) THEN
    REWRITE_TAC[DEGENERACY_VALID_PAIRWISE; GSYM ALL_MEM] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `abstract_member X (n + &1) a` ASSUME_TAC THENL
   [ASM_MESON_TAC[loop_letter]; ALL_TAC] THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n + &1`; `a:abstract_simplex`;
    `k:int`] FACE_OF_DEGENERACY_INDEX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ABBREV_TAC `b = abstract_face X k (n + &1) a` THEN
  SUBGOAL_THEN `abstract_member X ((n - &1) + &1) b` ASSUME_TAC THENL
   [REWRITE_TAC[INT_ARITH `(n - &1) + &1 = (n + &1) - &1`] THEN
    EXPAND_TAC "b" THEN MATCH_MP_TAC ABSTRACT_FACE_MEMBER THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~last_degenerate (n - &1) b` ASSUME_TAC THENL
   [MP_TAC(SPECL [`X:simplicial_set`; `n - &1`; `b:abstract_simplex`;
      `k:int`] LAST_DEGENERATE_DEGENERATE_ONCE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `a:abstract_simplex`)) THEN
    REWRITE_TAC[INT_ARITH `(n - &1) + &1 = n`] THEN
    ASM_MESON_TAC[loop_letter];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[letter_face; loop_letter; LET_DEF; LET_END_DEF] THEN
  ASM_REWRITE_TAC[GSYM INT_ADD_ASSOC; INT_ARITH `-- &1 + &1 = &0`;
    INT_ADD_RID; INT_ARITH `n - &1 = n + -- &1`] THEN
  UNDISCH_TAC `abstract_member X ((n - &1) + &1) b` THEN
  REWRITE_TAC[INT_ARITH `(n - &1) + &1 = n`]);;

(* Lemma loopnormalize (d), bp-m8.tex: if k is an index of every letter
   of a word of letters of dimension n, then the letters of D_k are d_k
   on every letter *)
let LIST_CONCAT_MAP_LETTER_FACE = prove
 (`!X n k l.
     valid_simplicial_set X /\
     ALL (\(a,e:int). loop_letter X n a /\
                      MEM k (degeneracy_indices (absm_degeneracy a))) l
     ==> list_concat_map (letter_face X k n) l =
         MAP (\(a,e). (abstract_face X k (n + &1) a,e)) l`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[list_concat_map; MAP; ALL] THEN
  SPEC_TAC(`h:abstract_simplex#int`,`h:abstract_simplex#int`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
    CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `k:int`;
    `p1:abstract_simplex`;
    `p2:int`] LOOP_LETTER_FACE_INDEX) THEN
  ASM_SIMP_TAC[APPEND]);;

(* Lemma loopnormalize (d), bp-m8.tex: N (S_j l) = s_j (N l) for 0 <= j
   <= n; and if k is in the degeneracy of N l, then l = S_k (D_k l) *)
let NORMALIZE_LOOP_DEGENERACY = prove
 (`!X n l.
     valid_simplicial_set X /\ loop_words X n l
     ==> (!j. &0 <= j /\ j <= n
              ==> normalize_loop (n + &1) (loop_degeneracy_word j l) =
                  degenerate_once j (normalize_loop n l)) /\
         (!k. MEM k (degeneracy_indices
                       (absm_degeneracy (normalize_loop n l)))
              ==> l = loop_degeneracy_word k (loop_face_word X k n l))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n:int`;
    `l:(abstract_simplex#int)list`] NORMALIZE_LOOP) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `l:(abstract_simplex#int)list = []` THENL
   [(* the empty word: the degenerate base point *)
    FIRST_X_ASSUM SUBST_ALL_TAC THEN DISCH_THEN(K ALL_TAC) THEN
    REWRITE_TAC[normalize_loop; loop_degeneracy_word; MAP;
      loop_face_word; word_extend; list_concat_map; WORD_NIL_CLAUSES;
      COND_ID] THEN
    CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
    REWRITE_TAC[degenerate_once; insert_degeneracy] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[INSERT_INDEX_DOWN];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:int list` (X_CHOOSE_THEN
    `l':(abstract_simplex#int)list` STRIP_ASSUME_TAC) o CONJUNCT1 o
    CONJUNCT2) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[check (fun th ->
    is_eq(concl th) &&
    lhs(concl th) = `normalize_loop n l`) th]) THEN
  REWRITE_TAC[absm_degeneracy; degeneracy_indices] THEN
  CONJ_TAC THENL
   [(* S_j S_C = S_(insert_index j C), then (b) *)
    X_GEN_TAC `j:int` THEN STRIP_TAC THEN
    REWRITE_TAC[degenerate_once; insert_degeneracy] THEN
    MP_TAC(SPECL [`n:int`; `C:int list`; `j:int`]
      DEGENERACY_VALID_INSERT_INDEX) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN
     `loop_degeneracy_word j l =
      MAP (\(b,e:int). (degenerate (Dgop (insert_index j C)) b,e)) l'`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM(fun th -> REWRITE_TAC[check (fun th ->
        is_eq(concl th) &&
        lhs(concl th) = `l:(abstract_simplex#int)list`) th]) THEN
      REWRITE_TAC[loop_degeneracy_word; MAP_LETTERS] THEN
      MATCH_MP_TAC MAP_EQ THEN
      REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
      CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
      MAP_EVERY X_GEN_TAC [`b:abstract_simplex`; `e:int`] THEN
      DISCH_TAC THEN REWRITE_TAC[PAIR_EQ] THEN
      CONV_TAC SYM_CONV THEN
      MP_TAC(SPECL [`X:simplicial_set`; `(n + &1) + &1`; `j:int`;
        `C:int list`; `b:abstract_simplex`]
          DEGENERATE_INSERT_INDEX) THEN
      REWRITE_TAC[INT_ARITH `((n + &1) + &1) - &1 = n + &1`] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[DEGENERACY_VALID_SUC] THEN
      CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[INT_ARITH `(n + &1) - c = (n - c) + &1:int`] THEN
      UNDISCH_TAC `loop_words X (n - list_length (C:int list)) l'` THEN
      REWRITE_TAC[loop_words; ALL_MEM_PAIRS; loop_letter] THEN
      ASM_MESON_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC NORMALIZE_LOOP_DEGENERATE THEN
    EXISTS_TAC `X:simplicial_set` THEN ASM_REWRITE_TAC[] THEN
    ASM_REWRITE_TAC[INT_ARITH `(n + &1) - (c + &1) = n - c:int`];
    ALL_TAC] THEN
  (* k is an index of every letter, below n *)
  X_GEN_TAC `k:int` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_eq(concl th) &&
    lhs(concl th) = `l:(abstract_simplex#int)list`)) THEN
  SUBGOAL_THEN `k < n` ASSUME_TAC THENL
   [UNDISCH_TAC `degeneracy_valid n (Dgop C)` THEN
    REWRITE_TAC[DEGENERACY_VALID_PAIRWISE; GSYM ALL_MEM] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ALL (\(a,e:int). loop_letter X n a /\
                     MEM k (degeneracy_indices (absm_degeneracy a))) l`
  ASSUME_TAC THENL
   [UNDISCH_TAC `loop_words X n l` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `k:int` o check (fun th ->
      is_forall(concl th) && is_iff(snd(dest_forall(concl th))))) THEN
    ASM_REWRITE_TAC[loop_words; ALL_MEM_PAIRS] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[loop_face_word; word_extend] THEN
  ASM_SIMP_TAC[LIST_CONCAT_MAP_LETTER_FACE] THEN
  SUBGOAL_THEN
   `!a e. MEM (a,e:int) l
          ==> a = degenerate_once k (abstract_face X k (n + &1) a)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `ALL (\(a,e:int). loop_letter X n a /\
                       MEM k (degeneracy_indices
                         (absm_degeneracy a))) l`
    THEN REWRITE_TAC[ALL_MEM_PAIRS] THEN
    DISCH_TAC THEN MAP_EVERY X_GEN_TAC [`a:abstract_simplex`;
      `e:int`] THEN
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`a:abstract_simplex`; `e:int`]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `k:int`;
      `a:abstract_simplex`; `e:int`] LOOP_LETTER_FACE_INDEX) THEN
    ANTS_TAC THENL
      [ASM_REWRITE_TAC[]; DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `reduce_word (MAP (\(a,e:int). (abstract_face X k (n + &1) a,e)) l) =
    MAP (\(a,e:int). (abstract_face X k (n + &1) a,e)) l`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(el 2 (CONJUNCTS (SPEC_ALL REDUCE_WORD_REDUCED))) THEN
    MATCH_MP_TAC REDUCED_WORD_MAP_INJECTIVE THEN
    CONJ_TAC THENL [ASM_MESON_TAC[loop_words]; ASM_MESON_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[loop_degeneracy_word; MAP_LETTERS] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC(CONJUNCT2 MAP_LETTERS) THEN
  ASM_MESON_TAC[]);;

(* loop_group X is Smgr of a simplicial set with the base point Loop []
   and of the product N (U a . U b) and the inverse N ((U a)^-1) *)
let LOOP_GROUP_SMGR = prove
 (`!X. ?mem fc.
     loop_group X =
     Smgr (Smst mem (Loop []) fc)
       (\n a b. normalize_loop n (word_product (loop_word a)
                  (loop_word b)))
       (\n a. normalize_loop n (word_inverse (loop_word a)))`,
  GEN_TAC THEN
  REWRITE_TAC[loop_group; simplicial_group; simplicial_set; LET_DEF;
    LET_END_DEF; word_product; word_inverse] THEN
  MESON_TAC[]);;

(* Theorem loopgroup, bp-m8.tex, condition (3) of Lemma present: for a
   word l of L_n whose letters have no index of [0, n) in common, N l
   is Absm (Dgop []) (Loop l): for l not empty by Lemma loopnormalize
   (a), and for l = [] because then n = 0 *)
let NORMALIZE_LOOP_MEMBER = prove
 (`!X n l.
     valid_simplicial_set X /\ loop_words X n l /\
     (!i. &0 <= i /\ i < n
          ==> ~ALL (\(a,e:int).
                      MEM i (degeneracy_indices (absm_degeneracy a))) l)
     ==> normalize_loop n l = Absm (Dgop []) (Loop l)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `l:(abstract_simplex#int)list = []` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN `n = &0` SUBST1_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `&0`) THEN
      UNDISCH_TAC `loop_words X n []` THEN
      REWRITE_TAC[loop_words; ALL] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[normalize_loop] THEN CONV_TAC(TOP_DEPTH_CONV MATCH_CONV)
    THEN REWRITE_TAC[DOWN_POSITIONS];
    ALL_TAC] THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n:int`;
    `l:(abstract_simplex#int)list`] NORMALIZE_LOOP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:int list` (X_CHOOSE_THEN
    `l':(abstract_simplex#int)list` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `C:int list = []` SUBST_ALL_TAC THENL
   [FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_eq(concl th) &&
      lhs(concl th) = `l:(abstract_simplex#int)list`)) THEN
    UNDISCH_TAC `degeneracy_valid n (Dgop C)` THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_forall(concl th) &&
      is_iff(snd(dest_forall(concl th))))) THEN
    STRUCT_CASES_TAC(ISPEC `C:int list` list_CASES) THEN
    REWRITE_TAC[DEGENERACY_VALID_PAIRWISE; ALL; MEM] THEN
    DISCH_THEN(MP_TAC o SPEC `h:int`) THEN REWRITE_TAC[] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `l':(abstract_simplex#int)list = l` SUBST_ALL_TAC THENL
   [FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [check (fun th ->
      is_eq(concl th) &&
      lhs(concl th) = `l:(abstract_simplex#int)list`) th]) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC(CONJUNCT2 MAP_LETTERS) THEN
    REWRITE_TAC[DEGENERATE_DGOP_NIL];
    FIRST_ASSUM ACCEPT_TAC]);;

(* Theorem loopgroup, bp-m8.tex, condition (4) of Lemma present: if N l
   = Absm (Dgop []) x with n >= 1, then l is not empty (N [] has n
   indices) and x is Loop l (Lemma loopnormalize (a) with C empty) *)
let NORMALIZE_LOOP_NONDEGENERATE = prove
 (`!X n l x.
     valid_simplicial_set X /\ loop_words X n l /\ &1 <= n /\
     normalize_loop n l = Absm (Dgop []) x
     ==> x = Loop l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `l:(abstract_simplex#int)list = []` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    UNDISCH_TAC `normalize_loop n [] = Absm (Dgop []) x` THEN
    REWRITE_TAC[normalize_loop] THEN CONV_TAC(TOP_DEPTH_CONV MATCH_CONV)
    THEN REWRITE_TAC[injectivity "abstract_simplex";
      injectivity "degeneracy"] THEN
    DISCH_THEN(MP_TAC o AP_TERM `list_length:int list->int` o CONJUNCT1)
    THEN MP_TAC(SPEC `n:int` DOWN_LIST_VALID_LENGTH) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    REWRITE_TAC[list_length; LENGTH] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n:int`;
    `l:(abstract_simplex#int)list`] NORMALIZE_LOOP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:int list` (X_CHOOSE_THEN
    `l':(abstract_simplex#int)list` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `C:int list = [] /\ x = Loop l'` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `normalize_loop n l = Absm (Dgop []) x` THEN
    UNDISCH_TAC `normalize_loop n l = Absm (Dgop C) (Loop l')` THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[injectivity "abstract_simplex";
      injectivity "degeneracy"]
    THEN MESON_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM SUBST1_TAC THEN REWRITE_TAC[injectivity "simplex"] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_eq(concl th) &&
    lhs(concl th) = `C:int list`)) THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
    lhs(concl th) = `l:(abstract_simplex#int)list`)) THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC(CONJUNCT2 MAP_LETTERS) THEN
  REWRITE_TAC[DEGENERATE_DGOP_NIL]);;

(* Theorem loopgroup, bp-m8.tex: Lemma present and Lemma presentgroup for
   F, with the sets L_n, the functions D_i, S_j and N, and U.  N has no
   dimension argument in PRESENTATION, so a list of the presentation is
   the pair (n,l) of a word l of L_n and its dimension *)
let LOOP_GROUP_PRESENTED = prove
 (`!X mem fc.
     valid_simplicial_set X /\
     loop_group X =
     Smgr (Smst mem (Loop []) fc)
       (\n a b. normalize_loop n (word_product (loop_word a)
                  (loop_word b)))
       (\n a. normalize_loop n (word_inverse (loop_word a)))
     ==> valid_simplicial_group (loop_group X) /\
         (!n l i. loop_words X n l /\ &1 <= n /\ &0 <= i /\ i <= n
                  ==> abstract_face (group_simplicial_set
                        (loop_group X)) i n (normalize_loop n l) =
                      normalize_loop (n - &1) (loop_face_word
                        X i n l))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (fun eq ->
    let rw th = REWRITE_RULE[eq; group_simplicial_set] th in
    MP_TAC(rw (CONJUNCT1 (SPEC `X:simplicial_set`
      LOOP_GROUP_PARTS))) THEN
    MP_TAC(rw (SPEC `X:simplicial_set` LOOP_GROUP_FACE_WORD)) THEN
    MP_TAC(rw (SPEC `X:simplicial_set` NORMALIZE_LOOP)) THEN
    MP_TAC(rw (SPEC `X:simplicial_set` LOOP_WORD_NORMALIZE)) THEN
    REWRITE_TAC[eq; group_simplicial_set])) THEN
  REWRITE_TAC[simplicial_member; face] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun lwn -> DISCH_THEN(fun nl -> DISCH_THEN(fun fw ->
    DISCH_THEN(fun memc -> fun (asl,w) ->
  (* the lists of the presentation, the conditions of PRESENTATION_GROUP
     (the first ten are those of PRESENTATION), with the pairs taken
     apart *)
  let inst =
   [`mem:int->simplex->bool`; `Loop []`;
    `fc:int->int->simplex->abstract_simplex`;
    `\n (p:int#(abstract_simplex#int)list).
       FST p = n /\ loop_words X n (SND p)`;
    `\i n (p:int#(abstract_simplex#int)list).
       (n - &1, loop_face_word X i n (SND p))`;
    `\j n (p:int#(abstract_simplex#int)list).
       (n + &1, loop_degeneracy_word j (SND p))`;
    `\p:int#(abstract_simplex#int)list. normalize_loop (FST p) (SND p)`;
    `\n:int a. (n,loop_word a)`;
    `\n:int (p:int#(abstract_simplex#int)list)
        (p':int#(abstract_simplex#int)list).
       (n,word_product (SND p) (SND p'))`;
    `\n:int (p:int#(abstract_simplex#int)list).
       (n,word_inverse (SND p))`] in
  let grp = ISPECL inst PRESENTATION_GROUP in
  let pres = ISPECL (fst(chop_list 7 inst)) PRESENTATION in
  let norm = DEPTH_CONV BETA_CONV THENC
    REWRITE_CONV[FORALL_PAIR_THM; EXISTS_PAIR_THM; FST; SND; PAIR_EQ]
    THENC REWRITE_CONV[IMP_CONJ; RIGHT_FORALL_IMP_THM;
      FORALL_UNWIND_THM2] in
  let ants = map (rand o concl o norm) (conjuncts(lhand(concl grp))) in
  (SUBGOAL_THEN (list_mk_conj ants) (MAP_EVERY ASSUME_TAC o CONJUNCTS)
   THENL
   [REPEAT CONJ_TAC THENL
     [(* the members have a dimension at least 0 *)
      REWRITE_TAC[memc] THEN MESON_TAC[loop_words];
      (* Loop [] is a member of dimension 0 *)
      REWRITE_TAC[memc] THEN
      EXISTS_TAC `[]:(abstract_simplex#int)list` THEN
      REWRITE_TAC[loop_words; REDUCED_WORD_CONS; ALL] THEN
        INT_ARITH_TAC;
      (* (1) Lemma loopnormalize (a) *)
      REPEAT STRIP_TAC THEN MP_TAC(SPECL [`n:int`;
        `p2:(abstract_simplex#int)list`] nl) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN(ACCEPT_TAC o CONJUNCT2 o CONJUNCT2)];
      (* (2) Lemma letters (a) *)
      REPEAT STRIP_TAC THEN
      MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `i:int`;
        `p2:(abstract_simplex#int)list`;
          `p2:(abstract_simplex#int)list`]
        LOOP_FACE_WORD_HOMOMORPHISM) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      (* (3) *)
      REWRITE_TAC[memc] THEN REPEAT STRIP_TAC THEN
      MAP_EVERY EXISTS_TAC [`n:int`;
        `l:(abstract_simplex#int)list`] THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NORMALIZE_LOOP_MEMBER THEN
      EXISTS_TAC `X:simplicial_set` THEN ASM_REWRITE_TAC[];
      (* (4) *)
      REPEAT STRIP_TAC THEN
      MP_TAC(SPECL [`X:simplicial_set`; `n:int`;
        `p2:(abstract_simplex#int)list`; `x:simplex`]
        NORMALIZE_LOOP_NONDEGENERATE) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[fw];
      (* (5) Lemma loopnormalize (d) *)
      REPEAT STRIP_TAC THENL [INT_ARITH_TAC; ALL_TAC] THEN
      MP_TAC(SPECL [`X:simplicial_set`; `n:int`;
        `p2:(abstract_simplex#int)list`] NORMALIZE_LOOP_DEGENERACY) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN FIRST_ASSUM ACCEPT_TAC;
      (* (6) Lemma loopnormalize (d) *)
      REPEAT STRIP_TAC THEN
      MP_TAC(SPECL [`X:simplicial_set`; `n:int`;
        `p2:(abstract_simplex#int)list`] NORMALIZE_LOOP_DEGENERACY) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
      (* (7) Lemma letters (c) *)
      REPEAT STRIP_TAC THEN
      MP_TAC(SPECL [`X:simplicial_set`; `n:int`;
        `p2:(abstract_simplex#int)list`] LOOP_WORDS_IDENTITIES) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
      (* (8) Lemma letters (c) *)
      REPEAT STRIP_TAC THEN
      MP_TAC(SPECL [`X:simplicial_set`; `n:int`;
        `p2:(abstract_simplex#int)list`] LOOP_WORDS_IDENTITIES) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPECL [`i:int`; `j:int`] o CONJUNCT2) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      ASM_CASES_TAC `i:int < j` THEN ASM_REWRITE_TAC[PAIR_EQ] THENL
       [INT_ARITH_TAC; ALL_TAC] THEN
      ASM_CASES_TAC `i:int = j \/ i = j + &1` THEN
      ASM_REWRITE_TAC[PAIR_EQ] THEN INT_ARITH_TAC;
      (* S_j maps L_n to L_(n+1): Lemma letters (b) *)
      REPEAT STRIP_TAC THEN
      MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `j:int`]
        LOOP_DEGENERACY_WORD) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MATCH_MP_TAC o el 2 o CONJUNCTS) THEN
      FIRST_ASSUM ACCEPT_TAC;
      (* U is inverse to N: Lemma loopnormalize (c) *)
      MESON_TAC[lwn];
      MESON_TAC[lwn];
      (* the L_n are groups: Lemma freegroup (d) *)
      MESON_TAC[LOOP_WORDS_GROUP];
      MESON_TAC[LOOP_WORDS_INVERSE];
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC(el 2 (CONJUNCTS REDUCED_WORDS_GROUP)) THEN
      ASM_MESON_TAC[loop_words];
      (* the unit [] = U e_n *)
      REPEAT GEN_TAC THEN DISCH_TAC THEN
      SUBGOAL_THEN `loop_word (degenerate_base_point
                      (Smst mem (Loop []) fc) n) = []`
      SUBST1_TAC THENL
       [SUBGOAL_THEN `loop_words X n []` ASSUME_TAC THENL
         [ASM_MESON_TAC[LOOP_WORDS_GROUP]; ALL_TAC] THEN
        MP_TAC(SPECL [`n:int`; `[]:(abstract_simplex#int)list`] nl) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
          DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1)] THEN
        ASM_MESON_TAC[lwn];
        ALL_TAC] THEN
      SUBGOAL_THEN `reduced_word p2` ASSUME_TAC THENL
       [ASM_MESON_TAC[loop_words]; ALL_TAC] THEN
      ASM_SIMP_TAC[el 3 (CONJUNCTS REDUCED_WORDS_GROUP);
        el 4 (CONJUNCTS REDUCED_WORDS_GROUP)];
      (* the D_i and S_j are homomorphisms: Lemma letters (a), (b) *)
      REPEAT STRIP_TAC THEN
      MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `i:int`;
        `p2:(abstract_simplex#int)list`;
          `p2':(abstract_simplex#int)list`]
        LOOP_FACE_WORD_HOMOMORPHISM) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      REPEAT STRIP_TAC THEN
      MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `j:int`]
        LOOP_DEGENERACY_WORD) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MATCH_MP_TAC o el 3 o CONJUNCTS) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC pres THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN CONV_TAC norm THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONV_RULE norm o CONJUNCT2) THEN
  DISCH_TAC THEN
  MP_TAC grp THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN CONV_TAC norm THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[FST; SND] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]) (asl,w))))));;

(* ------------------------------------------------------------------------- *)
(* Theorem "VALID_LOOP_GROUP".                                               *)
(* ------------------------------------------------------------------------- *)

(* Theorem loopgroup, bp-m8.tex: for a valid simplicial set X,
   loop_group X is a valid simplicial group *)
let VALID_LOOP_GROUP = prove
 (`!x. valid_simplicial_set x
   ==> valid_simplicial_group (loop_group x)`,
  GEN_TAC THEN DISCH_TAC THEN
  X_CHOOSE_THEN `mem:int->simplex->bool` (X_CHOOSE_TAC
    `fc:int->int->simplex->abstract_simplex`)
    (SPEC `x:simplicial_set` LOOP_GROUP_SMGR) THEN
  MP_TAC(SPECL [`x:simplicial_set`; `mem:int->simplex->bool`;
    `fc:int->int->simplex->abstract_simplex`] LOOP_GROUP_PRESENTED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1));;

(* Theorem loopgroup, bp-m8.tex (the identities): for l, l' in L_n,
   d_i (N l) = N (D_i l) (n >= 1, 0 <= i <= n), N l * N l' = N (l . l'),
   (N l)^-1 = N (l^-1) and e_n = N [] *)
let LOOP_GROUP_WORDS = prove
 (`!X n l l'.
     valid_simplicial_set X /\ loop_words X n l /\ loop_words X n l'
     ==> (!i. &1 <= n /\ &0 <= i /\ i <= n
              ==> abstract_face (group_simplicial_set
                (loop_group X)) i n
                    (normalize_loop n l) =
                  normalize_loop (n - &1) (loop_face_word X i n l)) /\
         simplicial_product (loop_group X) n (normalize_loop n l)
           (normalize_loop n l') =
         normalize_loop n (word_product l l') /\
         simplicial_inverse (loop_group X) n (normalize_loop n l) =
         normalize_loop n (word_inverse l) /\
         simplicial_unit (loop_group X) n = normalize_loop n []`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_CHOOSE_THEN `mem:int->simplex->bool` (X_CHOOSE_TAC
    `fc:int->int->simplex->abstract_simplex`)
    (SPEC `X:simplicial_set` LOOP_GROUP_SMGR) THEN
  MP_TAC(SPECL [`X:simplicial_set`; `mem:int->simplex->bool`;
    `fc:int->int->simplex->abstract_simplex`] LOOP_GROUP_PRESENTED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_eq(concl th) &&
    lhs(concl th) = `loop_group X`)) THEN
  CONJ_TAC THENL [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n:int`] LOOP_WORD_NORMALIZE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ASM_SIMP_TAC[LOOP_GROUP_PARTS] THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n:int`;
    `l:(abstract_simplex#int)list`] NORMALIZE_LOOP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ACCEPT_TAC o SYM o CONJUNCT1));;

(* Theorem canonical (a), bp-m8.tex: tau_n (a) = N <a> for every abstract
   member a of X of dimension n >= 1, with the word letter_word (n - 1)
   a and N = normalize_loop (n - 1) (before VALID_CANONICAL_TWISTING,
   whose proof uses it).  For a = Absm K x: if n - 1 is in K, twist
   gives e_(n-1) = N []; otherwise degenerate K of tau (x), which is N
   of the one-letter word of a (Lemma loopnormalize (b)) *)
let CANONICAL_TWIST_WORD = prove
 (`!X n a.
     valid_simplicial_set X /\ &1 <= n /\ abstract_member X n a
     ==> twist (canonical_twisting X (loop_group X)) n a =
         normalize_loop (n - &1) (letter_word (n - &1) a)`,
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(SPEC `a:abstract_simplex` ABSM_CASES) THEN
  STRUCT_CASES_TAC(SPEC `d:degeneracy` DGOP_CASES) THEN
  REWRITE_TAC[ABSTRACT_MEMBER_ABSM; degeneracy_length] THEN
    STRIP_TAC THEN
  REWRITE_TAC[canonical_twisting; twist; letter_word; last_degenerate;
    degeneracy_indices; degeneracy_length] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  COND_CASES_TAC THENL
   [(* the unit e_(n-1) = N [] *)
    REWRITE_TAC[LOOP_GROUP_PARTS] THEN
    MP_TAC(SPECL [`X:simplicial_set`; `n - &1`;
      `[]:(abstract_simplex#int)list`] NORMALIZE_LOOP) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[loop_words; REDUCED_WORD_CONS; ALL] THEN
      ASM_ARITH_TAC;
      DISCH_THEN(ACCEPT_TAC o SYM o CONJUNCT1)];
    ALL_TAC] THEN
  (* l is valid in dimension n - 1, as n - 1 is not in it *)
  SUBGOAL_THEN `degeneracy_valid (n - &1) (Dgop l)` ASSUME_TAC THENL
   [UNDISCH_TAC `~MEM (n - &1) l` THEN
    UNDISCH_TAC `degeneracy_valid n (Dgop l)` THEN
    REWRITE_TAC[DEGENERACY_VALID_PAIRWISE; GSYM ALL_MEM] THEN
    MESON_TAC[INT_ARITH `x < n /\ ~(x = n - &1) ==> x < n - &1:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (n - &1) - list_length (l:int list)` ASSUME_TAC
  THENL
   [MP_TAC(SPECL [`l:int list`; `&0`; `n - &1`]
      PAIRWISE_DECREASING_LENGTH_BOUND) THEN
    UNDISCH_TAC `degeneracy_valid (n - &1) (Dgop l)` THEN
    REWRITE_TAC[DEGENERACY_VALID_PAIRWISE] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n - &1`; `l:int list`;
    `[(Absm (Dgop []) y,&1)]`] NORMALIZE_LOOP_DEGENERATE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[NOT_CONS_NIL; ALL; loop_words;
     REDUCED_WORD_CONS] THEN
    CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
    REWRITE_TAC[absm_degeneracy; degeneracy_indices; MEM; loop_letter;
      LAST_DEGENERATE_INDICES; ABSTRACT_MEMBER_ABSM; degeneracy_length;
      DEGENERACY_VALID_PAIRWISE; PAIRWISE; ALL;
      prove(`list_length ([]:int list) = &0`,
            REWRITE_TAC[list_length; LENGTH])] THEN
    ASM_REWRITE_TAC[INT_SUB_RZERO; INT_ARITH
      `((n - &1) - l) + &1 = n - l:int`] THEN
    CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[MAP] THEN CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  SUBGOAL_THEN `compose_degeneracies (Dgop l) (Dgop []) = Dgop l`
  ASSUME_TAC THENL
   [MATCH_MP_TAC COMPOSE_DEGENERACIES_RIGHT_IDENTITY THEN
    EXISTS_TAC `n:int` THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[degenerate;
    INT_ARITH `(n - &1) - l = n - &1 - l`] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC);;

(* ------------------------------------------------------------------------- *)
(* Theorem "VALID_CANONICAL_TWISTING".                                       *)
(* ------------------------------------------------------------------------- *)

(* Theorem canonical (a), bp-m8.tex: the canonical twisting is a valid
   twisting operator *)
let VALID_CANONICAL_TWISTING = prove
 (`!x. valid_simplicial_set x
       ==> valid_twisting_operator
             (canonical_twisting x (loop_group x))`,
  GEN_TAC THEN DISCH_TAC THEN
  (* tau (y) = N <y>, with y as an abstract simplex *)
  SUBGOAL_THEN
   `!n y. simplicial_member x n y /\ &1 <= n
          ==> Absm (Dgop []) (Loop [(Absm (Dgop []) y,&1)]) =
              normalize_loop (n - &1)
                (letter_word (n - &1) (Absm (Dgop []) y)) /\
              loop_words x (n - &1)
                (letter_word (n - &1) (Absm (Dgop []) y))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `abstract_member x n (Absm (Dgop []) y)`
      ASSUME_TAC THENL
     [ASM_REWRITE_TAC[ABSTRACT_MEMBER_ABSM; degeneracy_length;
        DEGENERACY_VALID_PAIRWISE; PAIRWISE; ALL; list_length; LENGTH;
        INT_SUB_RZERO];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(SPECL [`x:simplicial_set`; `n:int`; `Absm (Dgop []) y`]
        CANONICAL_TWIST_WORD) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[canonical_twisting; twist; degeneracy_indices; MEM;
        degeneracy_length; list_length; LENGTH; INT_SUB_RZERO] THEN
      CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
      REWRITE_TAC[DEGENERATE_DGOP_NIL];
      MATCH_MP_TAC LETTER_WORD_LOOP_WORDS THEN
      ASM_REWRITE_TAC[INT_SUB_ADD] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[canonical_twisting; valid_twisting_operator] THEN
  REWRITE_TAC[GSYM canonical_twisting] THEN
  ASM_SIMP_TAC[VALID_LOOP_GROUP] THEN REPEAT CONJ_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [(* tau (y) is an abstract member of F *)
    MP_TAC(SPECL [`x:simplicial_set`; `n - &1`;
      `letter_word (n - &1) (Absm (Dgop []) x')`] NORMALIZE_LOOP) THEN
    ASM_SIMP_TAC[];
    (* d_i tau (y) = N (D_i <y>) = N <d_i y> = tau (d_i y) *)
    SUBGOAL_THEN `&1 <= n` ASSUME_TAC THENL
      [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(SPECL [`x:simplicial_set`; `n - &1`;
      `letter_word (n - &1) (Absm (Dgop []) x')`;
      `letter_word (n - &1) (Absm (Dgop []) x')`] LOOP_GROUP_WORDS) THEN
    ASM_SIMP_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `i:int` o CONJUNCT1) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(SPECL [`x:simplicial_set`; `n - &1`; `Absm (Dgop []) x'`]
      LOOP_FACE_LETTER_WORD) THEN
    ASM_REWRITE_TAC[INT_SUB_ADD; ABSTRACT_MEMBER_ABSM;
      degeneracy_length;
      DEGENERACY_VALID_PAIRWISE; PAIRWISE; ALL; list_length; LENGTH;
      INT_SUB_RZERO] THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `i:int` o CONJUNCT1) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[ABSTRACT_FACE_NONDEGENERATE] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC CANONICAL_TWIST_WORD THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[GSYM ABSTRACT_FACE_NONDEGENERATE] THEN
    MATCH_MP_TAC ABSTRACT_FACE_MEMBER THEN
    ASM_REWRITE_TAC[ABSTRACT_MEMBER_ABSM; degeneracy_length;
      DEGENERACY_VALID_PAIRWISE; PAIRWISE; ALL; list_length; LENGTH;
      INT_SUB_RZERO] THEN ASM_ARITH_TAC;
    (* d_(n-1) tau (y) = N (<d_n y>^-1 . <d_(n-1) y>) *)
    SUBGOAL_THEN `&1 <= n` ASSUME_TAC THENL
      [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(SPECL [`x:simplicial_set`; `n - &1`;
      `letter_word (n - &1) (Absm (Dgop []) x')`;
      `letter_word (n - &1) (Absm (Dgop []) x')`] LOOP_GROUP_WORDS) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `n - &1` o CONJUNCT1) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(SPECL [`x:simplicial_set`; `n - &1`; `Absm (Dgop []) x'`]
      LOOP_FACE_LETTER_WORD) THEN
    ASM_REWRITE_TAC[INT_SUB_ADD; ABSTRACT_MEMBER_ABSM;
      degeneracy_length;
      DEGENERACY_VALID_PAIRWISE; PAIRWISE; ALL; list_length; LENGTH;
      INT_SUB_RZERO] THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    REWRITE_TAC[ABSTRACT_FACE_NONDEGENERATE;
      INT_ARITH `(n - &1) - &1 = n - &2`] THEN
    (* the two faces are abstract members of dimension n - 1 *)
    SUBGOAL_THEN
     `abstract_member x (n - &1) (face x n n x') /\
      abstract_member x (n - &1) (face x (n - &1) n x')`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM ABSTRACT_FACE_NONDEGENERATE] THEN
      CONJ_TAC THEN MATCH_MP_TAC ABSTRACT_FACE_MEMBER THEN
      ASM_REWRITE_TAC[ABSTRACT_MEMBER_ABSM; degeneracy_length;
        DEGENERACY_VALID_PAIRWISE; PAIRWISE; ALL; list_length; LENGTH;
        INT_SUB_RZERO] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `loop_words x (n - &2) (letter_word (n - &2) (face x n n x')) /\
      loop_words x (n - &2)
        (letter_word (n - &2) (face x (n - &1) n x'))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC LETTER_WORD_LOOP_WORDS THEN
      ASM_REWRITE_TAC[INT_ARITH `(n - &2) + &1 = n - &1`] THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPECL [`x:simplicial_set`; `n - &2`;
      `word_inverse (letter_word (n - &2) (face x n n x'))`;
      `letter_word (n - &2) (face x (n - &1) n x')`]
        LOOP_GROUP_WORDS) THEN
    ASM_SIMP_TAC[LOOP_WORDS_INVERSE] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1 o CONJUNCT2) THEN
    MP_TAC(SPECL [`x:simplicial_set`; `n - &2`;
      `letter_word (n - &2) (face x n n x')`;
      `letter_word (n - &2) (face x n n x')`] LOOP_GROUP_WORDS) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1 o CONJUNCT2 o
      CONJUNCT2) THEN
    REWRITE_TAC[INT_ARITH `n - &2 = (n - &1) - &1`] THEN
    BINOP_TAC THENL [AP_TERM_TAC; ALL_TAC] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC CANONICAL_TWIST_WORD THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

(* Theorem canonical (b), bp-m8.tex: an abstract member g of F of
   dimension n whose word is not empty, with the first letter a (a letter
   of dimension n) to the power e, is tau_(n+1) (a) * g' for e > 0 and
   tau_(n+1) (a)^-1 * g' for e < 0, where the word of g' is the rest,
   with the exponent of a one closer to 0 *)
let LOOP_GROUP_GENERATED = prove
 (`!X n g a e r.
     valid_simplicial_set X /\
     abstract_member (group_simplicial_set (loop_group X)) n g /\
     loop_word g = CONS (a,e) r
     ==> loop_letter X n a /\
         (&0 < e
          ==> g = simplicial_product (loop_group X) n
                    (twist (canonical_twisting X (loop_group X))
                      (n + &1) a)
                    (normalize_loop n
                       (if e = &1 then r else CONS (a,e - &1) r))) /\
         (e < &0
          ==> g = simplicial_product (loop_group X) n
                    (simplicial_inverse (loop_group X) n
                       (twist (canonical_twisting X (loop_group X))
                          (n + &1) a))
                    (normalize_loop n
                       (if e = -- &1 then r else CONS (a,e + &1) r)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n:int`] LOOP_WORD_NORMALIZE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `g:abstract_simplex` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `loop_letter X n a /\ &0 <= n` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `loop_words X n (CONS (a,e) r)` THEN
    REWRITE_TAC[loop_words; ALL] THEN CONV_TAC(DEPTH_CONV GEN_BETA_CONV)
    THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  (* tau_(n+1) (a) = N [(a,1)] (part (a)) *)
  SUBGOAL_THEN `letter_word n a = [(a,&1)]` ASSUME_TAC THENL
   [REWRITE_TAC[letter_word] THEN
     ASM_MESON_TAC[loop_letter]; ALL_TAC] THEN
  SUBGOAL_THEN
   `twist (canonical_twisting X (loop_group X)) (n + &1) a =
    normalize_loop n [(a,&1)]`
  SUBST1_TAC THENL
   [MP_TAC(SPECL [`X:simplicial_set`; `n + &1`; `a:abstract_simplex`]
      CANONICAL_TWIST_WORD) THEN
    ASM_REWRITE_TAC[INT_ARITH `(n + &1) - &1 = n`] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ASM_MESON_TAC[loop_letter]];
    ALL_TAC] THEN
  SUBGOAL_THEN `loop_words X n [(a,&1)]` ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC LETTER_WORD_LOOP_WORDS THEN ASM_MESON_TAC[loop_letter];
    ALL_TAC] THEN
  (* the rest, with the exponent of a lowered by f, is in L_n *)
  SUBGOAL_THEN
   `!f. ~(f = &0)
        ==> loop_words X n (if e = f then r else CONS (a,e - f) r)`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    UNDISCH_TAC `loop_words X n (CONS (a,e) r)` THEN
    REWRITE_TAC[loop_words; REDUCED_WORD_CONS; ALL] THEN
    CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
    COND_CASES_TAC THEN
    REWRITE_TAC[loop_words; REDUCED_WORD_CONS; ALL] THEN
    CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `reduced_word (CONS (a,e) r)` ASSUME_TAC THENL
   [ASM_MESON_TAC[loop_words]; ALL_TAC] THEN
  CONJ_TAC THEN DISCH_TAC THENL
   [(* N [(a,1)] * N r' = N ([(a,1)] . r') = N (U g) = g *)
    MP_TAC(SPECL [`X:simplicial_set`; `n:int`;
      `[(a:abstract_simplex,&1)]`;
      `if e = &1 then r else CONS (a:abstract_simplex,e - &1) r`]
      LOOP_GROUP_WORDS) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[INT_ARITH `~(&1 = &0)`]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN
    ASM_SIMP_TAC[WORD_PRODUCT_FIRST_LETTER; INT_ARITH `~(&1 = &0)`];
    (* (N [(a,1)])^-1 = N [(a,-1)], and as before *)
    MP_TAC(SPECL [`X:simplicial_set`; `n:int`;
      `[(a:abstract_simplex,&1)]`;
      `[(a:abstract_simplex,&1)]`] LOOP_GROUP_WORDS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
    REWRITE_TAC[WORD_NIL_CLAUSES] THEN
    MP_TAC(SPECL [`X:simplicial_set`; `n:int`;
      `[(a:abstract_simplex,-- &1)]`;
      `if e = -- &1 then r else CONS (a:abstract_simplex,e + &1) r`]
      LOOP_GROUP_WORDS) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN CONJ_TAC THENL
       [SUBGOAL_THEN `[(a:abstract_simplex,-- &1)] =
                      word_inverse [(a,&1)]` SUBST1_TAC THENL
         [REWRITE_TAC[WORD_NIL_CLAUSES];
          ASM_SIMP_TAC[LOOP_WORDS_INVERSE]];
        FIRST_X_ASSUM(MP_TAC o SPEC `-- &1`) THEN
        REWRITE_TAC[INT_ARITH `e - -- &1 = e + &1`] THEN
        DISCH_THEN MATCH_MP_TAC THEN INT_ARITH_TAC];
      ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN
    MP_TAC(SPECL [`a:abstract_simplex`; `e:int`; `-- &1`;
      `r:(abstract_simplex#int)list`]
      WORD_PRODUCT_FIRST_LETTER) THEN
    ASM_REWRITE_TAC[INT_ARITH `e - -- &1 = e + &1`] THEN
    ANTS_TAC THENL [INT_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[]]);;

(* Theorem canonical (c), bp-m8.tex: if X has no members in the
   dimensions 1 to m, an abstract member of X of a dimension n with
   0 <= n <= m has all the indices 0 to n - 1 (its non-degenerate part
   has dimension 0) *)
let NO_MEMBERS_ALL_INDICES = prove
 (`!X m n a.
     valid_simplicial_set X /\
     (!n x. &1 <= n /\ n <= m ==> ~simplicial_member X n x) /\
     n <= m /\ abstract_member X n a
     ==> !i. &0 <= i /\ i < n
             ==> MEM i (degeneracy_indices (absm_degeneracy a))`,
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(SPEC `a:abstract_simplex` ABSM_CASES) THEN
  STRUCT_CASES_TAC(SPEC `d:degeneracy` DGOP_CASES) THEN
  REWRITE_TAC[ABSTRACT_MEMBER_ABSM; degeneracy_length; absm_degeneracy;
    degeneracy_indices] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= n - list_length (l:int list)` ASSUME_TAC THENL
   [ASM_MESON_TAC[VALID_SIMPLICIAL_SET_ALT]; ALL_TAC] THEN
  SUBGOAL_THEN `list_length (l:int list) = n` ASSUME_TAC THENL
   [MATCH_MP_TAC(INT_ARITH `&0 <= n - l /\ ~(&1 <= n - l
     /\ n - l <= m) /\
                            n <= m /\ &0 <= l ==> l = n:int`) THEN
    ASM_REWRITE_TAC[list_length; INT_POS] THEN
    REWRITE_TAC[GSYM list_length] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`l:int list`; `n:int`] FULL_DEGENERACY_DOWN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[DOWN_POSITIONS]);;

(* Theorem canonical (c), bp-m8.tex: so, for 0 <= n <= m - 1, there are
   no letters of dimension n, and the only word of L_n is [] *)
let NO_MEMBERS_LOOP_WORDS = prove
 (`!X m n l.
     valid_simplicial_set X /\
     (!n x. &1 <= n /\ n <= m ==> ~simplicial_member X n x) /\
     n <= m - &1 /\ loop_words X n l
     ==> l = []`,
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `l:(abstract_simplex#int)list` list_CASES) THEN
  REWRITE_TAC[NOT_CONS_NIL] THEN
  SPEC_TAC(`h:abstract_simplex#int`,`h:abstract_simplex#int`) THEN
  REWRITE_TAC[FORALL_PAIR_THM; loop_words; ALL] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  REWRITE_TAC[loop_letter; LAST_DEGENERATE_INDICES] THEN
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC `~MEM n (degeneracy_indices (absm_degeneracy p1))` THEN
  REWRITE_TAC[] THEN
  MP_TAC(SPECL [`X:simplicial_set`; `m:int`; `n + &1`;
    `p1:abstract_simplex`]
    NO_MEMBERS_ALL_INDICES) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC);;

(* Theorem canonical (c), bp-m8.tex: if X is reduced and has no members
   in the dimensions 1 to m, for an m >= 1, then F is reduced and has no
   members in the dimensions 1 to m - 1, and t is trivial on
   1-simplices *)
let LOOP_GROUP_REDUCED = prove
 (`!X m.
     valid_simplicial_set X /\ reduced_simplicial_set X /\ &1 <= m /\
     (!n x. &1 <= n /\ n <= m ==> ~simplicial_member X n x)
     ==> reduced_simplicial_set (group_simplicial_set (loop_group X)) /\
         (!n x. &1 <= n /\ n <= m - &1
                ==> ~simplicial_member
                       (group_simplicial_set (loop_group X)) n x) /\
         (!a. abstract_member X (&1) a
              ==> twist (canonical_twisting X (loop_group X)) (&1) a =
                  simplicial_unit (loop_group X) (&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[reduced_simplicial_set; LOOP_GROUP_PARTS] THEN
  REPEAT CONJ_TAC THENL
   [(* L_0 has the empty word only: the member Loop [] *)
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[injectivity "simplex"] THEN
    MATCH_MP_TAC NO_MEMBERS_LOOP_WORDS THEN
    MAP_EVERY EXISTS_TAC [`X:simplicial_set`; `m:int`; `&0`] THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    (* for 1 <= n <= m - 1 the empty word gives no member *)
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[NOT_EXISTS_THM] THEN
      X_GEN_TAC `l:(abstract_simplex#int)list`
    THEN STRIP_TAC THEN
    SUBGOAL_THEN `l:(abstract_simplex#int)list = []` SUBST_ALL_TAC THENL
     [MATCH_MP_TAC NO_MEMBERS_LOOP_WORDS THEN
      MAP_EVERY EXISTS_TAC [`X:simplicial_set`; `m:int`; `n:int`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `&0`) THEN REWRITE_TAC[ALL] THEN
    ASM_ARITH_TAC;
    (* an abstract member of dimension 1 has the index 0 *)
    X_GEN_TAC `a:abstract_simplex` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`X:simplicial_set`; `m:int`; `&1`;
      `a:abstract_simplex`]
      NO_MEMBERS_ALL_INDICES) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `&0`) THEN
    CONV_TAC INT_REDUCE_CONV THEN
    STRUCT_CASES_TAC(SPEC `a:abstract_simplex` ABSM_CASES) THEN
    STRUCT_CASES_TAC(SPEC `d:degeneracy` DGOP_CASES) THEN
    REWRITE_TAC[absm_degeneracy; degeneracy_indices] THEN DISCH_TAC THEN
    REWRITE_TAC[canonical_twisting; twist; degeneracy_indices] THEN
    CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
    CONV_TAC INT_REDUCE_CONV THEN ASM_REWRITE_TAC[LOOP_GROUP_PARTS]]);;
