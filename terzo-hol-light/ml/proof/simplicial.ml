(* ========================================================================= *)
(* Simplicial sets and their normalized chains (blueprint: Lemma "Faces of  *)
(* degeneracies", Definition "Valid simplicial sets", Theorems "The          *)
(* normalized chain complex" and TERZO_EFFECTIVE_SPACE_HOMOLOGY).            *)
(* ========================================================================= *)

needs "proof/smith_homology.ml";;

type_invention_error := true;;
prioritize_int ();;

(* the simplicial homology of a simplicial set: the homology of its
   normalized chain complex *)
let simplicial_homology = new_definition
  `simplicial_homology X n = complex_homology (complex_of
    (chains X)) n`;;

(* the comment of simplicial_set, made precise: no simplices in negative
   dimension, the base point is a vertex, faces of simplices are
   simplices, and the simplicial identities d_i d_j = d_(j-1) d_i
   (i < j) *)
let valid_simplicial_set = new_recursive_definition
  simplicial_set_RECURSION
  `valid_simplicial_set (Smst m base f) <=>
     (!n x. m n x ==> &0 <= n) /\ m (&0) base /\
     (!n x i. m n x /\ &1 <= n /\ &0 <= i /\ i <= n
              ==> abstract_member (Smst m base f) (n - &1)
                    (f i n x)) /\
     (!n x i j. m n x /\ &2 <= n /\ &0 <= i /\ i < j /\ j <= n
                ==> abstract_face (Smst m base f) i (n - &1)
                      (f j n x) =
                    abstract_face (Smst m base f) (j - &1) (n - &1)
                      (f i n x))`;;

(* ========================================================================= *)
(* The proofs of the lemmas of proof/simplicial.ml and proof/finite.ml, each *)
(* after the helper lemmas it needs.                                         *)
(* ========================================================================= *)

(* insert_index adds one index *)
let LENGTH_INSERT_INDEX = prove
 (`!k j. LENGTH (insert_index j k) = SUC (LENGTH k)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[insert_index; LENGTH] THEN
  GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[LENGTH]);;

(* ------------------------------------------------------------------------- *)
(* Lemma "Faces of degeneracies".                                            *)
(* ------------------------------------------------------------------------- *)

(* (a) *)
let COMPOSE_DEGENERACIES = prove
 (`(!j k. degeneracy_length (compose_degeneracies j k) =
          degeneracy_length j + degeneracy_length k) /\
   (!k. compose_degeneracies (Dgop []) k = k)`,
  REWRITE_TAC[compose_degeneracies; ITLIST] THEN
  MATCH_MP_TAC degeneracy_INDUCT THEN
    REWRITE_TAC[compose_degeneracies] THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[ITLIST; degeneracy_length;
    list_length; LENGTH; INT_ADD_LID] THEN
  MATCH_MP_TAC degeneracy_INDUCT THEN GEN_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `Dgop a`) THEN
  SPEC_TAC(`ITLIST insert_degeneracy t (Dgop a)`,`d:degeneracy`) THEN
  MATCH_MP_TAC degeneracy_INDUCT THEN
  REWRITE_TAC[insert_degeneracy; degeneracy_length; list_length;
    LENGTH_INSERT_INDEX; LENGTH; GSYM INT_OF_NUM_SUC] THEN
  INT_ARITH_TAC);;

(* face_of_degeneracy on the identity *)
let FACE_OF_DEGENERACY_IDENTITY = prove
 (`!i. face_of_degeneracy i (Dgop []) = (Dgop [],SOME i)`,
  REWRITE_TAC[face_of_degeneracy; MEM; LET_DEF; LET_END_DEF; FILTER;
    list_length; LENGTH; MAP; INT_SUB_RZERO]);;

(* every abstract simplex is an Absm *)
let ABSM_CASES = prove
 (`!a. ?d y. a = Absm d y`,
  MESON_TAC[cases "simplex"]);;

(* every degeneracy is a Dgop *)
let DGOP_CASES = prove
 (`!d. ?l. d = Dgop l`,
  MESON_TAC[cases "degeneracy"]);;

(* abstract_face when the face of the degeneracy is absorbed *)
let ABSTRACT_FACE_ABSORBED = prove
 (`!s i n d x d'.
     face_of_degeneracy i d = (d',NONE)
     ==> abstract_face s i n (Absm d x) = Absm d' x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abstract_face] THEN
  CONV_TAC(ONCE_DEPTH_CONV MATCH_CONV) THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(ONCE_DEPTH_CONV MATCH_CONV) THEN
  REWRITE_TAC[PAIR_EQ; option_DISTINCT; option_INJ] THEN MESON_TAC[]);;

(* abstract_face when a face of the non-degenerate part is taken *)
let ABSTRACT_FACE_FACE = prove
 (`!s i n d x d' j e y.
     face_of_degeneracy i d = (d',SOME j) /\
     face s j (n - degeneracy_length d) x = Absm e y
     ==> abstract_face s i n (Absm d x) =
         Absm (compose_degeneracies d' e) y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abstract_face] THEN
  CONV_TAC(ONCE_DEPTH_CONV MATCH_CONV) THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(ONCE_DEPTH_CONV MATCH_CONV) THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(ONCE_DEPTH_CONV MATCH_CONV) THEN
  REWRITE_TAC[PAIR_EQ; option_DISTINCT; option_INJ] THEN MESON_TAC[]);;

(* (b) *)
let ABSTRACT_FACE_NONDEGENERATE = prove
 (`!X i n x. abstract_face X i n (Absm (Dgop []) x) = face X i n x`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPEC `face X i n x` ABSM_CASES) THEN STRIP_TAC THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `Absm (compose_degeneracies (Dgop []) d) y` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ABSTRACT_FACE_FACE THEN EXISTS_TAC `i:int` THEN
    ASM_REWRITE_TAC[FACE_OF_DEGENERACY_IDENTITY; degeneracy_length;
      list_length; LENGTH; INT_SUB_RZERO];
    ASM_REWRITE_TAC[COMPOSE_DEGENERACIES]]);;

(* face_of_degeneracy without the let *)
let FACE_OF_DEGENERACY_ALT = prove
 (`!i k. face_of_degeneracy i (Dgop k) =
         if MEM i k
         then Dgop (list_filter_map
                      (\x. if x = i then NONE
                           else if x > i then SOME (x - &1)
                           else SOME x) k),NONE
         else if i > &0 /\ MEM (i - &1) k
         then Dgop (list_filter_map
                      (\x. if x = i - &1 then NONE
                           else if x > i - &1 then SOME (x - &1)
                           else SOME x) k),NONE
         else Dgop (MAP (\x. if x > i then x - &1 else x) k),
              SOME (i - list_length (FILTER (\x. x < i) k))`,
  REWRITE_TAC[face_of_degeneracy; LET_DEF; LET_END_DEF]);;

(* the head of a decreasing nonnegative list is nonnegative and larger
   than the rest, which is nonnegative *)
let DECREASING_NONNEGATIVE_CONS = prove
 (`!l a. decreasing_nonnegative (CONS a l)
         ==> &0 <= a /\ ALL (\x. &0 <= x /\ x < a) l`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[decreasing_nonnegative; ALL] THENL
   [INT_ARITH_TAC; ALL_TAC] THEN
  GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `h:int`) THEN
  ASM_REWRITE_TAC[GSYM ALL_MEM] THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THEN TRY(ASM_ARITH_TAC) THEN
  X_GEN_TAC `x:int` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:int`) THEN ASM_REWRITE_TAC[] THEN
  ASM_ARITH_TAC);;

(* removing c from a list whose elements are below c changes nothing *)
let LOWER_ABOVE_BELOW = prove
 (`!l c. ALL (\x. x < c) l
         ==> list_filter_map
               (\x. if x = c then NONE
                    else if x > c then SOME (x - &1) else SOME x)
               l = l`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[list_filter_map; ALL] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(h:int = c) /\ ~(h > c)` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(ONCE_DEPTH_CONV MATCH_CONV) THEN
  ASM_SIMP_TAC[]);;

(* list_filter_map keeps a head that it maps to SOME *)
let LIST_FILTER_MAP_CONS_NONEMPTY = prove
 (`!(f:A->B option) h t.
     ~(f h = NONE) ==> ~(list_filter_map f (CONS h t) = [])`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPEC `(f:A->B option) h` (cases "option")) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[option_DISTINCT; list_filter_map] THEN
  CONV_TAC(ONCE_DEPTH_CONV MATCH_CONV) THEN REWRITE_TAC[NOT_CONS_NIL]);;

(* an abstract simplex is degenerate iff its degeneracy has indices *)
let ABSTRACT_IS_DEGENERATE_LENGTH = prove
 (`!d y. abstract_is_degenerate (Absm d y) <=>
         ~(degeneracy_length d = &0)`,
  MATCH_MP_TAC degeneracy_INDUCT THEN
  REWRITE_TAC[abstract_is_degenerate; degeneracy_is_identity;
    degeneracy_length; list_length; INT_OF_NUM_EQ; LENGTH_EQ_NIL]);;

(* the length of a degeneracy is nonnegative, and zero only for the
   identity *)
let DEGENERACY_LENGTH_NONNEG = prove
 (`!d. &0 <= degeneracy_length d /\
       (degeneracy_length d = &0 <=> d = Dgop [])`,
  MATCH_MP_TAC degeneracy_INDUCT THEN
  REWRITE_TAC[degeneracy_length; list_length; INT_POS; INT_OF_NUM_EQ;
    LENGTH_EQ_NIL; injectivity "degeneracy"]);;

(* the face d_i of s_K, i not the largest index k of K nor k + 1, keeps
   an index *)
let FACE_OF_DEGENERACY_KEEPS = prove
 (`!h t i. ~(i = h) /\ ~(i = h + &1)
           ==> ~(FST (face_of_degeneracy i (Dgop (CONS h t))) =
                 Dgop [])`,
  REPEAT STRIP_TAC THEN POP_ASSUM MP_TAC THEN
  REWRITE_TAC[FACE_OF_DEGENERACY_ALT] THEN
  REPEAT(COND_CASES_TAC THEN REWRITE_TAC[injectivity "degeneracy"]) THEN
  REWRITE_TAC[MAP; NOT_CONS_NIL] THEN
  MATCH_MP_TAC LIST_FILTER_MAP_CONS_NONEMPTY THEN
  ASM_REWRITE_TAC[INT_ARITH `h = i - &1 <=> i = h + &1`] THEN
  COND_CASES_TAC THEN REWRITE_TAC[option_DISTINCT]);;

(* (c) the faces of a degenerate simplex *)
let ABSTRACT_FACE_DEGENERATE = prove
 (`!X n k y i.
     ~(k = []) /\ degeneracy_valid n (Dgop k) /\ &0 <= i /\ i <= n
     ==> abstract_face X (HD k) n (Absm (Dgop k) y) =
         Absm (Dgop (TL k)) y /\
         abstract_face X (HD k + &1) n (Absm (Dgop k) y) =
         Absm (Dgop (TL k)) y /\
         (~(i = HD k) /\ ~(i = HD k + &1)
          ==> abstract_is_degenerate
                (abstract_face X i n (Absm (Dgop k) y)))`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[NOT_CONS_NIL; HD; TL; degeneracy_valid] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    DECREASING_NONNEGATIVE_CONS) THEN
  SUBGOAL_THEN `ALL (\x. x < h) t` ASSUME_TAC THENL
   [POP_ASSUM MP_TAC THEN MATCH_MP_TAC MONO_ALL THEN SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC ABSTRACT_FACE_ABSORBED THEN
    REWRITE_TAC[FACE_OF_DEGENERACY_ALT; MEM; injectivity "degeneracy";
      list_filter_map] THEN
    CONV_TAC(ONCE_DEPTH_CONV MATCH_CONV) THEN
      ASM_SIMP_TAC[LOWER_ABOVE_BELOW];
    MATCH_MP_TAC ABSTRACT_FACE_ABSORBED THEN
    SUBGOAL_THEN `~MEM (h + &1) (CONS h t) /\ h + &1 > &0`
      STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[MEM; INT_ARITH `~(h + &1 = h)`] THEN
      CONJ_TAC THENL [ALL_TAC; ASM_ARITH_TAC] THEN
      DISCH_TAC THEN UNDISCH_TAC `ALL (\x. x < h) t` THEN
      REWRITE_TAC[GSYM ALL_MEM] THEN
      DISCH_THEN(MP_TAC o SPEC `h + &1`) THEN ASM_REWRITE_TAC[] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[FACE_OF_DEGENERACY_ALT;
      INT_ARITH `(h + &1) - &1 = h`;
      MEM; injectivity "degeneracy"; list_filter_map] THEN
    CONV_TAC(ONCE_DEPTH_CONV MATCH_CONV) THEN
      ASM_SIMP_TAC[LOWER_ABOVE_BELOW];
    STRIP_TAC] THEN
  MP_TAC(SPECL [`h:int`; `t:int list`; `i:int`]
    FACE_OF_DEGENERACY_KEEPS) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `face_of_degeneracy i (Dgop (CONS h t))`
    PAIR_SURJECTIVE) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`d':degeneracy`; `p:int option`] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPEC `p:int option` (cases "option")) THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THENL
   [ASM_SIMP_TAC[ABSTRACT_FACE_ABSORBED; ABSTRACT_IS_DEGENERATE_LENGTH;
      DEGENERACY_LENGTH_NONNEG];
    ALL_TAC] THEN
  MP_TAC(ISPEC `face X a (n - degeneracy_length (Dgop (CONS h t))) y`
    ABSM_CASES) THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> FIRST_ASSUM(fun th' ->
    REWRITE_TAC[MATCH_MP ABSTRACT_FACE_FACE (CONJ th th')])) THEN
  REWRITE_TAC[ABSTRACT_IS_DEGENERATE_LENGTH; COMPOSE_DEGENERACIES] THEN
  MP_TAC(SPEC `d':degeneracy` DEGENERACY_LENGTH_NONNEG) THEN
  MP_TAC(SPEC `d:degeneracy` DEGENERACY_LENGTH_NONNEG) THEN
  ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Theorem "The normalized chain complex".                                   *)
(* ------------------------------------------------------------------------- *)

(* the chain of an abstract simplex: its generator, or 0 if it is
   degenerate *)
let abstract_frag = new_recursive_definition simplex_RECURSION
  `abstract_frag (Absm d y) =
     if degeneracy_is_identity d then frag_of (Gmsm y) else frag_0`;;

(* D_n(a) = sum (-1)^i (d_i a), for n >= 1, and 0 otherwise *)
let face_sum = new_definition
  `face_sum X n a =
     if n < &1 then frag_0
     else ITLIST (\i c. frag_add
                          (frag_cmul (sign_power i)
                             (abstract_frag (abstract_face X i n a))) c)
                 (list_init (n + &1) (\i. i)) frag_0`;;

(* list_filter_map on a head mapped to SOME *)
let LIST_FILTER_MAP_SOME = prove
 (`!(f:A->B option) h t y.
     f h = SOME y
     ==> list_filter_map f (CONS h t) = CONS y (list_filter_map f t)`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[list_filter_map] THEN
  CONV_TAC(ONCE_DEPTH_CONV MATCH_CONV) THEN REWRITE_TAC[]);;

(* list_filter_map on a head mapped to NONE *)
let LIST_FILTER_MAP_NONE = prove
 (`!(f:A->B option) h t.
     f h = NONE ==> list_filter_map f (CONS h t) = list_filter_map f t`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[list_filter_map] THEN
  CONV_TAC(ONCE_DEPTH_CONV MATCH_CONV) THEN REWRITE_TAC[]);;

(* abstract_member on an Absm *)
let ABSTRACT_MEMBER_ABSM = prove
 (`!s n d x. abstract_member s n (Absm d x) <=>
             degeneracy_valid n d /\
             simplicial_member s (n - degeneracy_length d) x`,
  REWRITE_TAC[abstract_member] THEN
    CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  REWRITE_TAC[]);;

(* the chain of a degenerate abstract simplex is 0 *)
let ABSTRACT_FRAG_DEGENERATE = prove
 (`!a. abstract_is_degenerate a ==> abstract_frag a = frag_0`,
  GEN_TAC THEN
    STRUCT_CASES_TAC(SPEC `a:abstract_simplex` ABSM_CASES) THEN
  SIMP_TAC[abstract_is_degenerate; abstract_frag]);;

(* the generators of the normalized chain complex *)
let CHAINS_MEMBER = prove
 (`!X n g. complex_member (chains X) n g <=>
           ?x. g = Gmsm x /\ simplicial_member X n x`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[chains; LET_DEF; LET_END_DEF; chain_complex;
    complex_member] THEN
  MP_TAC(SPEC `g:generator` (CONJUNCT1(cases "generator"))) THEN
  STRIP_TAC THEN
  ASM_REWRITE_TAC[distinctness "generator";
    injectivity "generator"] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN MESON_TAC[]);;

(* the differential of the normalized chain complex on a simplex *)
let CHAINS_DIFFERENTIAL_GMSM = prove
 (`!X n x.
     differential (chains X) n (Gmsm x) =
     if n <= &0 then zero_combination (n - &1)
     else combination_of_terms (n - &1)
            (list_filter_map
               (\i. match face X i n x with
                      Absm (Dgop []) y -> SOME (sign_power i,Gmsm y)
                    | Absm (Dgop (CONS j l)) y -> NONE)
               (list_init (n + &1) (\i. i)))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[chains; LET_DEF; LET_END_DEF; chain_complex;
    differential] THEN
  CONV_TAC(ONCE_DEPTH_CONV MATCH_CONV) THEN REWRITE_TAC[]);;

(* the positions 0, ..., m - 1 *)
let MEM_LIST_INIT_ID = prove
 (`!m i. MEM i (list_init m (\i. i)) <=> &0 <= i /\ i < m`,
  REPEAT GEN_TAC THEN REWRITE_TAC[list_init] THEN COND_CASES_TAC THENL
   [ASM_REWRITE_TAC[MEM] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    GEN_REWRITE_TAC (RAND_CONV o RAND_CONV o RAND_CONV)
     [GSYM(MATCH_MP INT_OF_NUM_OF_INT
        (REWRITE_RULE[INT_NOT_LT] th))]) THEN
  SPEC_TAC(`num_of_int m`,`k:num`) THEN
  INDUCT_TAC THEN
  ASM_REWRITE_TAC[list_init_num; MEM; MEM_APPEND;
    GSYM INT_OF_NUM_SUC] THEN
  ARITH_TAC);;

(* the term of a face in the differential: a generator with its sign,
   or nothing for a degenerate face *)
let FACE_TERM_CASES = prove
 (`!a (c:int). (?y. a = Absm (Dgop []) y /\
              (match a with
                 Absm (Dgop []) y -> SOME (c,Gmsm y)
               | Absm (Dgop (CONS j l)) y -> NONE) = SOME (c,Gmsm y)) \/
         (abstract_is_degenerate a /\
          (match a with
             Absm (Dgop []) y -> SOME (c,Gmsm y)
           | Absm (Dgop (CONS j l)) y -> NONE) = NONE)`,
  GEN_TAC THEN
    STRUCT_CASES_TAC(SPEC `a:abstract_simplex` ABSM_CASES) THEN
  STRUCT_CASES_TAC(SPEC `d:degeneracy` DGOP_CASES) THEN
  MP_TAC(ISPEC `l:int list` list_CASES) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[abstract_is_degenerate; degeneracy_is_identity;
    NOT_CONS_NIL; injectivity "simplex"; injectivity "degeneracy"] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  REWRITE_TAC[injectivity "simplex"; injectivity "degeneracy";
    NOT_CONS_NIL] THEN MESON_TAC[]);;

(* the chain of the terms of the faces is the alternating sum of their
   chains *)
let TERMS_CHAIN_FACES = prove
 (`!g L. terms_chain
           (list_filter_map
              (\i. match g i with
                     Absm (Dgop []) y -> SOME (sign_power i,Gmsm y)
                   | Absm (Dgop (CONS j l)) y -> NONE) L) =
         ITLIST (\i c. frag_add (frag_cmul (sign_power i)
                                   (abstract_frag (g i))) c) L frag_0`,
  GEN_TAC THEN
  ABBREV_TAC `tm = \i. match (g:int->abstract_simplex) i with
                      Absm (Dgop []) y -> SOME (sign_power i,Gmsm y)
                    | Absm (Dgop (CONS j l)) y -> NONE` THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[list_filter_map; ITLIST;
    terms_chain] THEN
  MP_TAC(SPECL [`(g:int->abstract_simplex) h`; `sign_power h`]
    FACE_TERM_CASES) THEN
  STRIP_TAC THENL
   [SUBGOAL_THEN `(tm:int->(int#generator)option) h =
                  SOME (sign_power h,Gmsm y)` ASSUME_TAC THENL
     [EXPAND_TAC "tm" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP
      LIST_FILTER_MAP_SOME th]) THEN
    ASM_REWRITE_TAC[terms_chain; abstract_frag; degeneracy_is_identity];
    SUBGOAL_THEN `(tm:int->(int#generator)option) h = NONE`
      ASSUME_TAC THENL
     [EXPAND_TAC "tm" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP
      LIST_FILTER_MAP_NONE th]) THEN
    ASM_SIMP_TAC[ABSTRACT_FRAG_DEGENERATE] THEN CONV_TAC FRAG_MODULE]);;

(* the differential of a generator is D_n of its simplex *)
let CHAINS_DIFFERENTIAL = prove
 (`!X n x. valid_simplicial_set X /\ simplicial_member X n x
           ==> combination_in (complex_member (chains X)) (n - &1)
                 (differential (chains X) n (Gmsm x)) /\
               chain_of (differential (chains X) n (Gmsm x)) =
               face_sum X n (Absm (Dgop []) x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[CHAINS_DIFFERENTIAL_GMSM; face_sum] THEN
  ASM_CASES_TAC `n <= &0` THEN
  ASM_REWRITE_TAC[COMBINATION_ZERO; INT_ARITH `n < &1 <=> n <= &0`] THEN
  MATCH_MP_TAC(MESON[COMBINATION_OF_TERMS]
   `(!a g. MEM (a,g) l ==> m n g) /\ terms_chain l = c
    ==> combination_in m n (combination_of_terms n l) /\
        chain_of (combination_of_terms n l) = c`) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[MEM_LIST_FILTER_MAP; MEM_LIST_INIT_ID;
     CHAINS_MEMBER] THEN
    MAP_EVERY X_GEN_TAC [`c:int`; `g:generator`] THEN
    DISCH_THEN(X_CHOOSE_THEN `i:int` STRIP_ASSUME_TAC) THEN
    MP_TAC(SPECL [`face X i n x`; `sign_power i`] FACE_TERM_CASES) THEN
    STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    ASM_REWRITE_TAC[option_DISTINCT; option_INJ; PAIR_EQ] THEN
    STRIP_TAC THEN EXISTS_TAC `y:simplex` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `valid_simplicial_set X` THEN
    MP_TAC(ISPEC `X:simplicial_set` (cases "simplicial_set")) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[valid_simplicial_set] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
    DISCH_THEN(MP_TAC o SPECL [`n:int`; `x:simplex`; `i:int`]) THEN
    UNDISCH_TAC `simplicial_member X n x` THEN
    UNDISCH_TAC `face X i n x = Absm (Dgop []) y` THEN
    ASM_REWRITE_TAC[simplicial_member; face] THEN
    REPEAT DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[ABSTRACT_MEMBER_ABSM; degeneracy_length;
      list_length;
      LENGTH; INT_SUB_RZERO; simplicial_member] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[TERMS_CHAIN_FACES; ABSTRACT_FACE_NONDEGENERATE]);;

(* a sum of chains over a list as a sum over the positions *)
let ITLIST_LIST_INIT_NUM = prove
 (`!(f:int->A frag) k b.
     ITLIST (\i c. frag_add (f i) c) (list_init_num k (\i. i)) b =
     frag_add (iterate frag_add {i | &0 <= i /\ i < &k} f) b`,
  GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[list_init_num; ITLIST; ITLIST_APPEND] THENL
   [REWRITE_TAC[INT_ARITH `~(&0 <= i /\ i < &0)`; EMPTY_GSPEC;
      NEUTRAL_FRAG_ADD;
      MATCH_MP ITERATE_CLAUSES MONOIDAL_FRAG_ADD] THEN
    CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  GEN_TAC THEN
  SUBGOAL_THEN `{i | &0 <= i /\ i < &(SUC k)} =
                &k INSERT {i | &0 <= i /\ i < &k}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT;
     GSYM INT_OF_NUM_SUC] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  SIMP_TAC[NEUTRAL_FRAG_ADD;
      MATCH_MP ITERATE_CLAUSES MONOIDAL_FRAG_ADD; FINITE_INT_SEG] THEN
  REWRITE_TAC[IN_ELIM_THM; INT_LT_REFL] THEN CONV_TAC FRAG_MODULE);;

(* the same for list_init *)
let ITLIST_LIST_INIT = prove
 (`!(f:int->A frag) m.
     ITLIST (\i c. frag_add (f i) c) (list_init m (\i. i)) frag_0 =
     iterate frag_add {i | &0 <= i /\ i < m} f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[list_init] THEN COND_CASES_TAC THENL
   [ASM_REWRITE_TAC[ITLIST] THEN
    SUBGOAL_THEN `{i:int | &0 <= i /\ i < m} = {}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
      ASM_ARITH_TAC;
      SIMP_TAC[NEUTRAL_FRAG_ADD;
      MATCH_MP ITERATE_CLAUSES MONOIDAL_FRAG_ADD]];
    REWRITE_TAC[ITLIST_LIST_INIT_NUM] THEN
    FIRST_X_ASSUM(fun th -> REWRITE_TAC[MATCH_MP INT_OF_NUM_OF_INT
      (REWRITE_RULE[INT_NOT_LT] th)]) THEN
    CONV_TAC FRAG_MODULE]);;

(* face_sum as a sum over the face indices *)
let FACE_SUM_ITERATE = prove
 (`!X n a. face_sum X n a =
           if n < &1 then frag_0
           else iterate frag_add {i | &0 <= i /\ i <= n}
                  (\i. frag_cmul (sign_power i)
                         (abstract_frag (abstract_face X i n a)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[face_sum] THEN COND_CASES_TAC THEN
  REWRITE_TAC[ITLIST_LIST_INIT; INT_ARITH `i < n + &1 <=> i <= n`]);;

(* the sign changes from one index to the next *)
let SIGN_POWER_SUC = prove
 (`!i. &0 <= i ==> sign_power (i + &1) = -- sign_power i`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[SIGN_POWER; INT_ARITH `&0 <= i ==> &0 <= i + &1`] THEN
  SUBGOAL_THEN `num_of_int (i + &1) = SUC (num_of_int i)`
    SUBST1_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_SUC] THEN
    ASM_SIMP_TAC[INT_OF_NUM_OF_INT;
      INT_ARITH `&0 <= i ==> &0 <= i + &1`];
    REWRITE_TAC[INT_POW] THEN INT_ARITH_TAC]);;

(* D_n vanishes on degenerate simplices *)
let FACE_SUM_DEGENERATE = prove
 (`!X n a. valid_simplicial_set X /\ &1 <= n /\ abstract_member X n a /\
           abstract_is_degenerate a
           ==> face_sum X n a = frag_0`,
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(SPEC `a:abstract_simplex` ABSM_CASES) THEN
  STRUCT_CASES_TAC(SPEC `d:degeneracy` DGOP_CASES) THEN
  REWRITE_TAC[ABSTRACT_MEMBER_ABSM; abstract_is_degenerate;
    degeneracy_is_identity] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= HD l /\ HD l + &1 <= n` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `degeneracy_valid n (Dgop l)` THEN
    UNDISCH_TAC `~(l:int list = [])` THEN
    SPEC_TAC(`l:int list`,`l:int list`) THEN LIST_INDUCT_TAC THEN
    REWRITE_TAC[NOT_CONS_NIL; degeneracy_valid; HD] THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o
      MATCH_MP DECREASING_NONNEGATIVE_CONS) THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `l:int list`; `y:simplex`]
    ABSTRACT_FACE_DEGENERATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[FACE_SUM_ITERATE;
    INT_ARITH `n < &1 <=> ~(&1 <= n)`] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `iterate frag_add {HD l, HD l + &1}
    (\i. frag_cmul (sign_power i)
          (abstract_frag (abstract_face X i n (Absm (Dgop l) y))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(MATCH_MP ITERATE_SUPERSET MONOIDAL_FRAG_ADD) THEN
    REWRITE_TAC[SUBSET; IN_INSERT; NOT_IN_EMPTY; IN_ELIM_THM;
      NEUTRAL_FRAG_ADD] THEN
    CONJ_TAC THENL [GEN_TAC THEN STRIP_TAC THEN
      ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[DE_MORGAN_THM] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:int`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP ABSTRACT_FRAG_DEGENERATE
      (CONJUNCT2(CONJUNCT2 th))]) THEN
    CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  SIMP_TAC[MATCH_MP ITERATE_CLAUSES MONOIDAL_FRAG_ADD; FINITE_INSERT;
    FINITE_EMPTY; NEUTRAL_FRAG_ADD] THEN
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; INT_ARITH `~(h = h + &1)`] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:int`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  ASM_SIMP_TAC[SIGN_POWER_SUC] THEN CONV_TAC FRAG_MODULE);;

(* a chain complex is the Chcm of its membership and differential *)
let CHCM_PARTS = prove
 (`!c. c = Chcm (complex_member c) (differential c)`,
  MATCH_MP_TAC chain_complex_INDUCT THEN
  REWRITE_TAC[complex_member; differential; injectivity "chain_complex";
    FUN_EQ_THM]);;

(* the alternating double sum of f i j vanishes when f j i = f i (j - 1)
   for i < j: the pairs with j < i cancel those with i <= j *)
let DOUBLE_FACE_SUM = prove
 (`!(f:int->int->A frag) n.
     (!i j. &0 <= i /\ i < j /\ j <= n ==> f j i = f i (j - &1))
     ==> iterate frag_add {i | &0 <= i /\ i <= n}
           (\i. frag_cmul (sign_power i)
                  (iterate frag_add {j | &0 <= j /\ j <= n - &1}
                     (\j. frag_cmul (sign_power j) (f i j)))) = frag_0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FRAG_CMUL_SUM] THEN
  SIMP_TAC[MATCH_MP ITERATE_ITERATE_PRODUCT MONOIDAL_FRAG_ADD;
    FINITE_INT_SEG] THEN
  ABBREV_TAC
   `B = {(i:int,j:int) | &0 <= i /\ i <= j /\ j <= n - &1}` THEN
  SUBGOAL_THEN
   `{i,j | i IN {i | &0 <= i /\ i <= n} /\
           j IN {j | &0 <= j /\ j <= n - &1}} =
    IMAGE (\(i:int,j:int). (j + &1,i)) B UNION B`
  SUBST1_TAC THENL
   [EXPAND_TAC "B" THEN
    REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_PAIR_THM; IN_UNION;
      IN_IMAGE; EXISTS_PAIR_THM; PAIR_EQ; IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`a:int`; `b:int`] THEN EQ_TAC THENL
     [STRIP_TAC THEN ASM_CASES_TAC `b:int < a` THENL
       [DISJ1_TAC THEN MAP_EVERY EXISTS_TAC [`b:int`; `a - &1`] THEN
        ASM_ARITH_TAC;
        DISJ2_TAC THEN ASM_ARITH_TAC];
      STRIP_TAC THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (B:int#int->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{i,j | i IN {i:int | &0 <= i /\ i <= n - &1} /\
                       j IN {j:int | &0 <= j /\ j <= n - &1}}` THEN
    SIMP_TAC[FINITE_PRODUCT_DEPENDENT; FINITE_INT_SEG] THEN
    EXPAND_TAC "B" THEN
    REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_ELIM_PAIR_THM;
      IN_ELIM_THM] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand)
    (MATCH_MP ITERATE_UNION MONOIDAL_FRAG_ADD) o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE] THEN EXPAND_TAC "B" THEN
    REWRITE_TAC[DISJOINT; EXTENSION; FORALL_PAIR_THM; IN_INTER;
      NOT_IN_EMPTY; IN_IMAGE; EXISTS_PAIR_THM; PAIR_EQ;
      IN_ELIM_PAIR_THM] THEN
    ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand)
    (MATCH_MP ITERATE_IMAGE MONOIDAL_FRAG_ADD) o lhand o lhand
      o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ] THEN ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  ABBREV_TAC
   `G = \(i:int,j:int).
          frag_cmul (sign_power i)
            (frag_cmul (sign_power j) ((f:int->int->A frag) i j))` THEN
  SUBGOAL_THEN
   `iterate frag_add B
      ((G:int#int->A frag) o (\(i:int,j:int). (j + &1,i))) =
    iterate frag_add B (\p. frag_cmul (-- &1) (G p))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(MATCH_MP ITERATE_EQ MONOIDAL_FRAG_ADD) THEN
    EXPAND_TAC "B" THEN EXPAND_TAC "G" THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM; o_THM] THEN
    CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
    MAP_EVERY X_GEN_TAC [`i:int`; `j:int`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`i:int`; `j + &1`]) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[INT_ARITH `(j + &1) - &1 = j`] THEN
      DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `&0 <= j` ASSUME_TAC THENL
      [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[SIGN_POWER_SUC] THEN
    CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM FRAG_CMUL_SUM; ETA_AX] THEN CONV_TAC FRAG_MODULE);;

(* valid_simplicial_set in terms of the parts of the simplicial set *)
let VALID_SIMPLICIAL_SET_ALT = prove
 (`!X. valid_simplicial_set X <=>
       (!n x. simplicial_member X n x ==> &0 <= n) /\
       simplicial_member X (&0) (base_point X) /\
       (!n x i. simplicial_member X n x /\ &1 <= n /\ &0 <= i /\ i <= n
                ==> abstract_member X (n - &1) (face X i n x)) /\
       (!n x i j. simplicial_member X n x /\ &2 <= n /\
                  &0 <= i /\ i < j /\ j <= n
                  ==> abstract_face X i (n - &1) (face X j n x) =
                      abstract_face X (j - &1) (n - &1)
                        (face X i n x))`,
  MATCH_MP_TAC simplicial_set_INDUCT THEN
  REWRITE_TAC[valid_simplicial_set; simplicial_member;
    base_point; face]);;

(* the differential applied to the chain of an abstract member is its
   face sum *)
let FRAG_EXTEND_ABSTRACT_FRAG = prove
 (`!X m a. valid_simplicial_set X /\ abstract_member X m a
           ==> frag_extend (\h. chain_of (differential (chains X) m h))
                 (abstract_frag a) =
               face_sum X m a`,
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(SPEC `a:abstract_simplex` ABSM_CASES) THEN
  STRUCT_CASES_TAC(SPEC `d:degeneracy` DGOP_CASES) THEN
  ASM_CASES_TAC `l:int list = []` THEN
  ASM_REWRITE_TAC[abstract_frag; degeneracy_is_identity; FRAG_EXTEND_OF;
    FRAG_EXTEND_0; ABSTRACT_MEMBER_ABSM; degeneracy_length; list_length;
    LENGTH; INT_SUB_RZERO] THEN
  STRIP_TAC THENL
   [ASM_MESON_TAC[CHAINS_DIFFERENTIAL]; ALL_TAC] THEN
  ASM_CASES_TAC `&1 <= m` THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC FACE_SUM_DEGENERATE THEN
    ASM_REWRITE_TAC[ABSTRACT_MEMBER_ABSM; abstract_is_degenerate;
      degeneracy_is_identity; degeneracy_length; list_length];
    ASM_REWRITE_TAC[face_sum; INT_ARITH `m < &1 <=> ~(&1 <= m)`]]);;

let VALID_CHAINS = prove
 (`!X. valid_simplicial_set X ==> valid_complex (chains X)`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC RAND_CONV [CHCM_PARTS] THEN
  REWRITE_TAC[valid_complex; CHAINS_MEMBER] THEN
  CONJ_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `x:simplex` STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[CHAINS_DIFFERENTIAL] THEN
  REWRITE_TAC[FACE_SUM_ITERATE] THEN COND_CASES_TAC THEN
  REWRITE_TAC[FRAG_EXTEND_0] THEN
  SIMP_TAC[FRAG_EXTEND_SUM; FINITE_INT_SEG; o_DEF; FRAG_EXTEND_CMUL;
    ABSTRACT_FACE_NONDEGENERATE] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [VALID_SIMPLICIAL_SET_ALT]) THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `iterate frag_add {i | &0 <= i /\ i <= n}
    (\i. frag_cmul (sign_power i)
           (face_sum X (n - &1) (face X i n x)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(MATCH_MP ITERATE_EQ MONOIDAL_FRAG_ADD) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    AP_TERM_TAC THEN MATCH_MP_TAC FRAG_EXTEND_ABSTRACT_FRAG THEN
    ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[FACE_SUM_ITERATE] THEN
  ASM_CASES_TAC `n - &1 < &1` THEN ASM_REWRITE_TAC[] THENL
   [REWRITE_TAC[FRAG_MODULE
      `frag_cmul c frag_0 = frag_0:generator frag`] THEN
    REWRITE_TAC[GSYM NEUTRAL_FRAG_ADD] THEN
    MATCH_MP_TAC(MATCH_MP ITERATE_EQ_NEUTRAL MONOIDAL_FRAG_ADD) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC DOUBLE_FACE_SUM THEN REPEAT STRIP_TAC THEN
  AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let VALID_EFFECTIVE_CHAINS = prove
 (`!X b. valid_simplicial_set X /\
         (!k x. MEM x (b k) <=> simplicial_member X k x)
         ==> valid_effective (effective_chains X b)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[effective_chains] THEN
  MATCH_MP_TAC VALID_EFFECTIVE_CHAIN_COMPLEX THEN
  ASM_SIMP_TAC[VALID_CHAINS; CHAINS_MEMBER; MEM_MAP] THEN
  MESON_TAC[]);;

(* Theorem TERZO_EFFECTIVE_SPACE_HOMOLOGY *)
let TERZO_EFFECTIVE_SPACE_HOMOLOGY = prove
 (`!X b n. valid_simplicial_set X /\
           (!k x. MEM x (b k) <=> simplicial_member X k x)
           ==> group_of (space_homology (effective_space X b) n)
               isomorphic_group simplicial_homology X n`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[effective_space; space_homology;
    effective_homology_of_effective; efhm_homology;
    simplicial_homology] THEN
  MP_TAC(SPECL [`effective_chains X b`; `n:int`]
    TERZO_COMPLEX_HOMOLOGY) THEN
  ASM_SIMP_TAC[VALID_EFFECTIVE_CHAINS] THEN
  REWRITE_TAC[effective_chains; effective_chain_complex;
    effective_complex] THEN
  SIMP_TAC[]);;
