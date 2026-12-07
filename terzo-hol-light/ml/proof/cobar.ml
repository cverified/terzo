(* ========================================================================= *)
(* The cobar construction (blueprint, section "M8", subsection "The cobar   *)
(* construction"): cobar words, the vertical cobar complex and the cobar    *)
(* construction of a coalgebra are valid (VALID_COBAR), the cobar of a      *)
(* reduction and of an equivalence, and the effective homology of the       *)
(* cobar construction (VALID_COBAR_EFHM).                                    *)
(*                                                                           *)
(* Notation: a word is a generator Allp l; for a chain x of degree d >= 1   *)
(* and a chain w of words, [x | w] is cobar_prefix_frag d x w and [w | x]   *)
(* is cobar_suffix_frag d x w.  eta_w = (-1)^(k+1) for a word of k          *)
(* letters is sign_power (&(LENGTH l) + &1), and eps_x = (-1)^(d+1) for a   *)
(* letter of degree d is sign_power (d + &1).                                *)
(* ========================================================================= *)

needs "proof/coalgebras.ml";;
needs "port/cobar.ml";;

type_invention_error := true;;
prioritize_int ();;

(* ------------------------------------------------------------------------- *)
(* Definitions.                                                              *)
(* ------------------------------------------------------------------------- *)

(* running text before Lemma cobarwords, bp-m8.tex: [x | w], the
   chain of words that puts the letters of the chain x (of
   degree d) before the words of the chain w, bilinear in x and w *)
let cobar_prefix_frag = new_definition
  `cobar_prefix_frag d x w =
     frag_extend (\c.
       frag_extend (\v. match v with
                          Allp ws -> frag_of (Allp (CONS (Deg d c) ws))
                        | _ -> frag_0) w) x`;;

(* running text before Lemma cobarwords, bp-m8.tex: [w | x], the
   chain of words that puts the letters of the chain x (of
   degree d) after the words of the chain w, bilinear in x and w *)
let cobar_suffix_frag = new_definition
  `cobar_suffix_frag d x w =
     frag_extend (\c.
       frag_extend (\v. match v with
                          Allp ws ->
                            frag_of (Allp (APPEND ws [Deg d c]))
                        | _ -> frag_0) w) x`;;

(* running text before Lemma cobarwords, bp-m8.tex: [z | w], for a
   chain z of c (x) c: the sum of the k [a | b | w] over
   the terms k a (x) b of z in which a and b both have a degree that is
   at least 1 (the reduced part of z) *)
let cobar_prefix2_frag = new_definition
  `cobar_prefix2_frag z w =
     frag_extend (\t.
       match t with
         Tnpr (Deg p a) (Deg q b) ->
           if &1 <= p /\ &1 <= q
           then cobar_prefix_frag p (frag_of a)
                  (cobar_prefix_frag q (frag_of b) w)
           else frag_0
       | _ -> frag_0) z`;;

(* running text before Lemma cobarwords, bp-m8.tex: [w | z], for a
   chain z of c (x) c: the sum of the k [w | a | b] over
   the terms k a (x) b of the reduced part of z *)
let cobar_suffix2_frag = new_definition
  `cobar_suffix2_frag z w =
     frag_extend (\t.
       match t with
         Tnpr (Deg p a) (Deg q b) ->
           if &1 <= p /\ &1 <= q
           then cobar_suffix_frag q (frag_of b)
                  (cobar_suffix_frag p (frag_of a) w)
           else frag_0
       | _ -> frag_0) z`;;

(* the chains of words of exactly j letters (for Lemma cobarwords (c):
   "keep the number of letters") *)
let cobar_letters = new_definition
  `cobar_letters j =
     {c | !v. v IN frag_support c ==> ?l. v = Allp l /\ LENGTH l = j}`;;

(* proof of Theorem cobarefhm, bp-m8.tex: the k-long chains, every word
   in the support has at least k letters, all of a degree of at least 2
   *)
let cobar_long_filtration = new_definition
  `cobar_long_filtration k =
     {c | !v. v IN frag_support c
              ==> ?l. v = Allp l /\ k <= &(LENGTH l) /\
                      ALL (\y. match y with Deg d u -> &2 <= d) l}`;;

(* ------------------------------------------------------------------------- *)
(* Proofs of the lemmas of proof/cobar.ml (agent pB).                       *)
(* ------------------------------------------------------------------------- *)

(* the degree of a cobar word, with an accumulator *)
let COBAR_WORD_DEGREE_ACC = prove
 (`!l acc.
     list_fold_left (\acc x. match x with Deg d y -> add_int
       acc (d - &1))
       acc l = acc + cobar_word_degree l`,
  LIST_INDUCT_TAC THEN
    REWRITE_TAC[cobar_word_degree; list_fold_left] THENL
   [INT_ARITH_TAC; ALL_TAC] THEN
  POP_ASSUM(fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPEC `h:graded_generator` (CONJUNCT1 (CONJUNCT2 (cases
    "generator")))) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN REWRITE_TAC[add_int] THEN
  INT_ARITH_TAC);;

(* the degree of a cobar word: each letter of degree d adds d - 1 *)
let COBAR_WORD_DEGREE_CLAUSES = prove
 (`cobar_word_degree [] = &0 /\
   (!d a l. cobar_word_degree (CONS (Deg d a) l) =
            (d - &1) + cobar_word_degree l)`,
  REWRITE_TAC[cobar_word_degree; list_fold_left] THEN
  REWRITE_TAC[COBAR_WORD_DEGREE_ACC] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN REWRITE_TAC[add_int] THEN
  INT_ARITH_TAC);;

(* the members of the vertical cobar complex *)
let VERTICAL_COBAR_MEMBER = prove
 (`!c n w.
     complex_member (vertical_cobar c) n w <=>
     ?l. w = Allp l /\
         ALL (\x. match x with Deg d y -> d >= &1
           /\ complex_member c d y)
           l /\
         cobar_word_degree l = n`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[vertical_cobar; chain_complex; LET_DEF; LET_END_DEF;
    complex_member] THEN
  MP_TAC(ISPEC `w:generator` (CONJUNCT1 (cases "generator"))) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  REWRITE_TAC[distinctness "generator"; injectivity "generator"] THEN
  MESON_TAC[]);;

(* the condition on the letters of a cobar word, letter by letter *)
let ALL_COBAR_LETTERS = prove
 (`(!c. ALL (\x. match x with Deg d y -> d >= &1
   /\ complex_member c d y)
          [] <=> T) /\
   (!c d y t.
      ALL (\x. match x with Deg d y -> d >= &1 /\ complex_member c d y)
        (CONS (Deg d y) t) <=>
      d >= &1 /\ complex_member c d y /\
      ALL (\x. match x with Deg d y -> d >= &1
        /\ complex_member c d y) t)`,
  REWRITE_TAC[ALL; CONJ_ASSOC]);;

(* a word whose letters have degrees at least 1 has a degree that is not
   negative, and at least its length if the degrees are at least 2 *)
let COBAR_WORD_DEGREE_LOWER = prove
 (`!c l. ALL (\x. match x with Deg d y -> d >= &1
   /\ complex_member c d y)
           l
         ==> &0 <= cobar_word_degree l /\
             (ALL (\y. match y with Deg d u -> &2 <= d) l
              ==> &(LENGTH l) <= cobar_word_degree l)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ALL_COBAR_LETTERS; LENGTH;
    COBAR_WORD_DEGREE_CLAUSES] THENL
   [INT_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPEC `h:graded_generator` (CONJUNCT1 (CONJUNCT2 (cases
    "generator")))) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[COBAR_WORD_DEGREE_CLAUSES;
    ALL_COBAR_LETTERS; ALL] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
  UNDISCH_TAC `a0 >= &1` THEN
  REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN
  DISCH_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_INT_ARITH_TAC;
    STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC]);;

(* the functions in cobar_prefix and cobar_prefix_frag on a word *)
let COBAR_PREFIX_ON_WORD = prove
 (`(!d c ws. (\v. match v with
                    Allp ws -> frag_of (Allp (CONS (Deg d c) ws))
                  | _ -> frag_0) (Allp ws) =
             frag_of (Allp (CONS (Deg d c) ws))) /\
   (!d a c b ws. (\(b,w). match w with
                            Allp ws -> (multiply_int a b,
                                        Allp (CONS (Deg d c) ws))
                          | _ -> (&0,w)) (b,Allp ws) =
                 (multiply_int a b,Allp (CONS (Deg d c) ws)))`,
  REPEAT STRIP_TAC THEN
  CONV_TAC(LAND_CONV(GEN_BETA_CONV THENC MATCH_CONV)) THEN
  REWRITE_TAC[injectivity "generator"] THEN
  CONV_TAC(TOP_DEPTH_CONV UNWIND_CONV) THEN
  REWRITE_TAC[EXISTS_UNIQUE_REFL; SELECT_REFL]);;

(* the terms of cobar_prefix for one letter c with coefficient a: their
   chain and their generators, when the generators of k are words *)
let COBAR_PREFIX_ROW = prove
 (`!d a c k.
     (!b w. MEM (b,w) k ==> ?ws. w = Allp ws)
     ==> terms_chain
           (MAP (\(b,w). match w with
                           Allp ws -> (multiply_int a b,
                                       Allp (CONS (Deg d c) ws))
                         | _ -> (&0,w)) k) =
         frag_cmul a
           (frag_extend (\v. match v with
                               Allp ws -> frag_of (Allp (CONS
                                 (Deg d c) ws))
                             | _ -> frag_0) (terms_chain k)) /\
         (!e g. MEM (e,g)
                  (MAP (\(b,w). match w with
                                  Allp ws -> (multiply_int a b,
                                              Allp (CONS (Deg d c) ws))
                                | _ -> (&0,w)) k)
                ==> ?b ws. MEM (b,Allp ws) k /\
                           g = Allp (CONS (Deg d c) ws))`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[MAP; terms_chain; MEM; FRAG_EXTEND_0] THEN
  TRY(CONV_TAC FRAG_MODULE) THEN
  STRUCT_CASES_TAC(ISPEC `h:int#generator` PAIR_SURJECTIVE) THEN
  REWRITE_TAC[PAIR_EQ] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`x:int`; `y:generator`]) THEN
  REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `ws:graded_generator list`
    SUBST_ALL_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; STRIP_TAC] THEN
  ASM_REWRITE_TAC[terms_chain; FRAG_EXTEND_ADD; FRAG_EXTEND_CMUL;
    FRAG_EXTEND_OF; PAIR_EQ; COBAR_PREFIX_ON_WORD] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[multiply_int] THEN CONV_TAC FRAG_MODULE; ALL_TAC] THEN
  ASM_MESON_TAC[]);;

(* the terms of cobar_prefix: their chain and their generators, when the
   generators of k are words *)
let COBAR_PREFIX_TERMS = prove
 (`!d l k.
     (!b w. MEM (b,w) k ==> ?ws. w = Allp ws)
     ==> terms_chain
           (list_concat_map (\(a,c).
              MAP (\(b,w). match w with
                             Allp ws -> (multiply_int a b,
                                         Allp (CONS (Deg d c) ws))
                           | _ -> (&0,w)) k) l) =
         cobar_prefix_frag d (terms_chain l) (terms_chain k) /\
         (!e g. MEM (e,g)
                  (list_concat_map (\(a,c).
                     MAP (\(b,w). match w with
                                    Allp ws -> (multiply_int a b,
                                                Allp (CONS
                                                  (Deg d c) ws))
                                  | _ -> (&0,w)) k) l)
                ==> ?a c b ws. MEM (a,c) l /\ MEM (b,Allp ws) k /\
                               g = Allp (CONS (Deg d c) ws))`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[list_concat_map; terms_chain; cobar_prefix_frag;
    FRAG_EXTEND_0; MEM] THEN
  STRUCT_CASES_TAC(ISPEC `h:int#generator` PAIR_SURJECTIVE) THEN
  CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `k:(int#generator)list`) THEN
  ASM_REWRITE_TAC[cobar_prefix_frag] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`d:int`; `x:int`; `y:generator`;
    `k:(int#generator)list`] COBAR_PREFIX_ROW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[TERMS_CHAIN_APPEND; FRAG_EXTEND_ADD; FRAG_EXTEND_CMUL;
    FRAG_EXTEND_OF; MEM_APPEND; PAIR_EQ] THEN
  ASM_MESON_TAC[]);;

(* cobar_prefix of valid combinations is valid, with the chain [x | y] *)
let COBAR_PREFIX_COMBINATION = prove
 (`!a d m x y.
     &1 <= d /\ combination_in (complex_member a) d x /\
     combination_in (complex_member (vertical_cobar a)) m y
     ==> combination_in (complex_member (vertical_cobar a))
           ((d - &1) + m) (cobar_prefix x y) /\
         chain_of (cobar_prefix x y) =
         cobar_prefix_frag d (chain_of x) (chain_of y)`,
  REPEAT GEN_TAC THEN
  COMBINATION_CASES_TAC `x:combination` `p:int`
    `l:(int#generator)list` THEN
  COMBINATION_CASES_TAC `y:combination` `q:int`
    `k:(int#generator)list` THEN
  REWRITE_TAC[combination_in] THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM SUBST_ALL_TAC) THEN
  REWRITE_TAC[cobar_prefix] THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTRUCTOR_CONV [`Cmbn`])) THEN
  SUBGOAL_THEN `!b w. MEM (b,w) (k:(int#generator)list)
    ==> ?ws. w = Allp ws`
    ASSUME_TAC THENL
   [ASM_MESON_TAC[VERTICAL_COBAR_MEMBER]; ALL_TAC] THEN
  MP_TAC(SPECL [`d:int`; `l:(int#generator)list`;
    `k:(int#generator)list`] COBAR_PREFIX_TERMS) THEN
  ASM_REWRITE_TAC[chain_of] THEN STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) COMBINATION_OF_TERMS o
    lhand o snd) THEN
  ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`e:int`; `t:generator`] THEN
    DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o C MATCH_MP th)) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[VERTICAL_COBAR_MEMBER] THEN
    EXISTS_TAC `CONS (Deg d c) ws` THEN
    REWRITE_TAC[ALL_COBAR_LETTERS; COBAR_WORD_DEGREE_CLAUSES] THEN
    SUBGOAL_THEN `complex_member a d c /\
                  complex_member (vertical_cobar a) m (Allp ws)`
    MP_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[VERTICAL_COBAR_MEMBER; injectivity "generator"] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[GE] THEN ASM_INT_ARITH_TAC;
    ASM_SIMP_TAC[]]);;

(* cobar_prefix_frag on generators, and its linearity in each argument *)
let COBAR_PREFIX_FRAG_CLAUSES = prove
 (`(!d c ws. cobar_prefix_frag d (frag_of c) (frag_of (Allp ws)) =
             frag_of (Allp (CONS (Deg d c) ws))) /\
   (!d (f:A->generator frag) u w.
      cobar_prefix_frag d (frag_extend f u) w =
      frag_extend (\a. cobar_prefix_frag d (f a) w) u) /\
   (!d (g:A->generator frag) x v.
      cobar_prefix_frag d x (frag_extend g v) =
      frag_extend (\b. cobar_prefix_frag d x (g b)) v) /\
   (!d w. cobar_prefix_frag d frag_0 w = frag_0) /\
   (!d x. cobar_prefix_frag d x frag_0 = frag_0) /\
   (!d x1 x2 w. cobar_prefix_frag d (frag_add x1 x2) w =
                frag_add (cobar_prefix_frag d x1 w)
                  (cobar_prefix_frag d x2 w)) /\
   (!d x1 x2 w. cobar_prefix_frag d (frag_sub x1 x2) w =
                frag_sub (cobar_prefix_frag d x1 w)
                  (cobar_prefix_frag d x2 w)) /\
   (!d x w. cobar_prefix_frag d (frag_neg x) w =
            frag_neg (cobar_prefix_frag d x w)) /\
   (!d k x w. cobar_prefix_frag d (frag_cmul k x) w =
              frag_cmul k (cobar_prefix_frag d x w)) /\
   (!d x w1 w2. cobar_prefix_frag d x (frag_add w1 w2) =
                frag_add (cobar_prefix_frag d x w1)
                  (cobar_prefix_frag d x w2)) /\
   (!d x w1 w2. cobar_prefix_frag d x (frag_sub w1 w2) =
                frag_sub (cobar_prefix_frag d x w1)
                  (cobar_prefix_frag d x w2)) /\
   (!d x w. cobar_prefix_frag d x (frag_neg w) =
            frag_neg (cobar_prefix_frag d x w)) /\
   (!d k x w. cobar_prefix_frag d x (frag_cmul k w) =
              frag_cmul k (cobar_prefix_frag d x w))`,
  REWRITE_TAC[cobar_prefix_frag; FRAG_EXTEND_OF;
    FRAG_EXTEND_FRAG_EXTEND;
    FRAG_EXTEND_0; FRAG_EXTEND_ADD; FRAG_EXTEND_SUB; FRAG_EXTEND_NEG;
    FRAG_EXTEND_CMUL; FRAG_EXTEND_POINTWISE; COBAR_PREFIX_ON_WORD] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[FRAG_EXTEND_SWAP];
    MATCH_MP_TAC FRAG_EXTEND_EQ_0 THEN REWRITE_TAC[]]);;

(* cobar_prefix_frag as the linear extension of its values on generators
   in each argument *)
let COBAR_PREFIX_FRAG_GENERATORS = prove
 (`(!d x w. cobar_prefix_frag d x w =
            frag_extend (\c. cobar_prefix_frag d (frag_of c) w) x) /\
   (!d x w. cobar_prefix_frag d x w =
            frag_extend (\v. cobar_prefix_frag d x (frag_of v)) w)`,
  CONJ_TAC THEN REPEAT GEN_TAC THENL
   [GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [FRAG_EXPANSION];
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [FRAG_EXPANSION]] THEN
  REWRITE_TAC[COBAR_PREFIX_FRAG_CLAUSES]);;

(* the chain of cobar_prefix x y, when the generators of y are words *)
let CHAIN_OF_COBAR_PREFIX = prove
 (`!x y. (!b w. MEM (b,w) (combination_terms y) ==> ?ws. w = Allp ws)
         ==> chain_of (cobar_prefix x y) =
             cobar_prefix_frag (combination_degree x) (chain_of x)
               (chain_of y)`,
  REPEAT GEN_TAC THEN
  COMBINATION_CASES_TAC `x:combination` `d:int`
    `l:(int#generator)list` THEN
  COMBINATION_CASES_TAC `y:combination` `m:int`
    `k:(int#generator)list` THEN
  REWRITE_TAC[combination_terms; combination_degree; cobar_prefix] THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTRUCTOR_CONV [`Cmbn`])) THEN
  REWRITE_TAC[combination_of_terms; chain_of; NORMALIZE_TERMS] THEN
  MESON_TAC[COBAR_PREFIX_TERMS]);;

(* cobar_prefix x y is a valid combination of words, also for a letter
   chain x of degree 0 that is 0 *)
let COBAR_PREFIX_VALID = prove
 (`!a d m x y.
     combination_in (complex_member a) d x /\
     combination_in (complex_member (vertical_cobar a)) m y /\
     (&1 <= d \/ chain_of x = frag_0)
     ==> combination_in (complex_member (vertical_cobar a))
       ((d - &1) + m)
           (cobar_prefix x y) /\
         chain_of (cobar_prefix x y) =
         cobar_prefix_frag d (chain_of x) (chain_of y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      DISJ_CASES_TAC)) THENL
   [ASM_MESON_TAC[COBAR_PREFIX_COMBINATION]; ALL_TAC] THEN
  POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN
  COMBINATION_CASES_TAC `x:combination` `d':int`
    `l:(int#generator)list` THEN
  COMBINATION_CASES_TAC `y:combination` `m':int`
    `k:(int#generator)list` THEN
  REWRITE_TAC[combination_in; chain_of] THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check
    (is_var o lhs o concl))) THEN
  SUBGOAL_THEN `l:(int#generator)list = []` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC VALID_TERMS_CHAIN_INJECTIVE THEN
    ASM_REWRITE_TAC[VALID_TERMS_CLAUSES; terms_chain];
    ALL_TAC] THEN
  REWRITE_TAC[cobar_prefix] THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTRUCTOR_CONV [`Cmbn`])) THEN
  REWRITE_TAC[list_concat_map; combination_of_terms; combination_in;
    chain_of; terms_chain; COBAR_PREFIX_FRAG_CLAUSES] THEN
  MESON_TAC[NORMALIZE_TERMS; MEM; terms_chain]);;

(* the chain of prefix_letters l y: the letters l put before the words of
   the chain of y (a generator that is not a word gives 0) *)
let PREFIX_LETTERS_CHAIN = prove
 (`!l y. chain_of (prefix_letters l y) =
         frag_extend (\v. match v with
                            Allp ws -> frag_of (Allp (APPEND l ws))
                          | _ -> frag_0) (chain_of y)`,
  GEN_TAC THEN GEN_TAC THEN
  COMBINATION_CASES_TAC `y:combination` `m:int`
    `k:(int#generator)list` THEN
  REWRITE_TAC[prefix_letters] THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTRUCTOR_CONV [`Cmbn`])) THEN
  REWRITE_TAC[CHAIN_OF_COMBINATION_OF_TERMS; chain_of] THEN
  SPEC_TAC(`k:(int#generator)list`,`k:(int#generator)list`) THEN
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[MAP; terms_chain; FRAG_EXTEND_0; FRAG_EXTEND_ADD;
    FRAG_EXTEND_CMUL; FRAG_EXTEND_OF] THEN
  STRUCT_CASES_TAC(ISPEC `h:int#generator` PAIR_SURJECTIVE) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPEC `y:generator` (CONJUNCT1 (cases "generator"))) THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(TOP_DEPTH_CONV(GEN_BETA_CONV ORELSEC MATCH_CONV)) THEN
  REWRITE_TAC[injectivity "generator"; distinctness "generator"] THEN
  CONV_TAC(TOP_DEPTH_CONV UNWIND_CONV) THEN
  REWRITE_TAC[EXISTS_UNIQUE_REFL; SELECT_REFL] THEN
  CONV_TAC FRAG_MODULE);;

(* the degree of a concatenation of cobar words *)
let COBAR_WORD_DEGREE_APPEND = prove
 (`!l ws. cobar_word_degree (APPEND l ws) =
          cobar_word_degree l + cobar_word_degree ws`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[APPEND; COBAR_WORD_DEGREE_CLAUSES; INT_ADD_LID] THEN
  MP_TAC(ISPEC `h:graded_generator` (CONJUNCT1 (CONJUNCT2 (cases
    "generator")))) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[COBAR_WORD_DEGREE_CLAUSES] THEN
  INT_ARITH_TAC);;

(* prefix_letters l y is a valid combination of words, for valid letters
   l and a valid combination of words y *)
let PREFIX_LETTERS_VALID = prove
 (`!c l m y.
     ALL (\x. match x with Deg d y -> d >= &1
       /\ complex_member c d y) l /\
     combination_in (complex_member (vertical_cobar c)) m y
     ==> combination_in (complex_member (vertical_cobar c))
           (cobar_word_degree l + m) (prefix_letters l y)`,
  REPEAT GEN_TAC THEN
  COMBINATION_CASES_TAC `y:combination` `p:int`
    `k:(int#generator)list` THEN
  REWRITE_TAC[prefix_letters] THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTRUCTOR_CONV [`Cmbn`])) THEN
  REWRITE_TAC[combination_in] THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  REWRITE_TAC[GSYM combination_in] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) COMBINATION_OF_TERMS o snd) THEN
  MATCH_MP_TAC(TAUT `a ==> (a ==> b /\ c) ==> b`) THEN
  REWRITE_TAC[MEM_MAP; EXISTS_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `g:generator`] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:int` (X_CHOOSE_THEN `w:generator`
    STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`b:int`; `w:generator`]) THEN
  ASM_REWRITE_TAC[VERTICAL_COBAR_MEMBER] THEN
  DISCH_THEN(X_CHOOSE_THEN `ws:graded_generator list`
    (CONJUNCTS_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
    is_pair(lhs(concl th)))) THEN
  CONV_TAC(LAND_CONV(RAND_CONV MATCH_CONV)) THEN
  REWRITE_TAC[injectivity "generator"] THEN
  CONV_TAC(TOP_DEPTH_CONV UNWIND_CONV) THEN
  REWRITE_TAC[EXISTS_UNIQUE_REFL; SELECT_REFL; PAIR_EQ] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `APPEND l ws:graded_generator list` THEN
  ASM_REWRITE_TAC[ALL_APPEND; COBAR_WORD_DEGREE_APPEND]);;

(* prefix_letters with one letter has the chain [a | y] *)
let PREFIX_LETTERS_SINGLE = prove
 (`!d a y. chain_of (prefix_letters [Deg d a] y) =
           cobar_prefix_frag d (frag_of a) (chain_of y)`,
  REWRITE_TAC[PREFIX_LETTERS_CHAIN; cobar_prefix_frag; FRAG_EXTEND_OF;
    APPEND]);;

(* the differential of the vertical cobar complex on words: 0 on [] and
   d [a | w] = (-1)^(|w| - 1) [d a | w] + (-1)^(d - 1) [a | d w] *)
let VERTICAL_COBAR_DIFFERENTIAL_CLAUSES = prove
 (`(!c n. differential (vertical_cobar c) n (Allp []) =
          zero_combination (n - &1)) /\
   (!c n d a ws.
      differential (vertical_cobar c) n (Allp (CONS (Deg d a) ws)) =
      add_combinations
        (scale_combination (sign_power (list_length ws - &1))
           (cobar_prefix (differential c d a)
              (generator_combination (n - (d - &1)) (Allp ws))))
        (scale_combination (sign_power (d - &1))
           (prefix_letters [Deg d a]
              (differential (vertical_cobar c) (n - (d - &1))
                 (Allp ws)))))`,
  REWRITE_TAC[vertical_cobar; chain_complex; LET_DEF; LET_END_DEF;
    differential] THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTRUCTOR_CONV [`Allp`])) THEN
  REWRITE_TAC[vertical_cobar_word_differential] THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTRUCTOR_CONV [`Deg`])) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF]);;

(* the sign of k - 1 is the sign of k + 1 *)
let SIGN_POWER_MINUS_PLUS = prove
 (`!k. sign_power (k - &1) = sign_power (k + &1)`,
  REWRITE_TAC[SIGN_POWER_ADD; SIGN_POWER_VALUES] THEN INT_ARITH_TAC);;

(* the values of the differential of the vertical cobar complex on its
   members are valid combinations *)
let VERTICAL_COBAR_DIFFERENTIAL_VALID = prove
 (`!c. valid_complex c /\ degree_one_cycles c
       ==> !l n. complex_member (vertical_cobar c) n (Allp l)
                 ==> combination_in (complex_member (vertical_cobar c))
                       (n - &1) (differential (vertical_cobar c) n
                         (Allp l))`,
  GEN_TAC THEN STRIP_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[VERTICAL_COBAR_DIFFERENTIAL_CLAUSES;
    COMBINATION_ZERO] THEN
  MP_TAC(ISPEC `h:graded_generator`
    (CONJUNCT1 (CONJUNCT2 (cases "generator")))) THEN
  DISCH_THEN(X_CHOOSE_THEN `d:int` (X_CHOOSE_THEN `a:generator`
    SUBST_ALL_TAC)) THEN
  X_GEN_TAC `n:int` THEN
  REWRITE_TAC[VERTICAL_COBAR_DIFFERENTIAL_CLAUSES] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[VERTICAL_COBAR_MEMBER;
    injectivity "generator"]) THEN
  DISCH_THEN(X_CHOOSE_THEN `l':graded_generator list`
    STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o
    check (fun th -> rhs(concl th) = `l':graded_generator list`)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ALL_COBAR_LETTERS;
    COBAR_WORD_DEGREE_CLAUSES]) THEN
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC o
    check (is_conj o concl))) THEN
  SUBGOAL_THEN `complex_member (vertical_cobar c) (n - (d - &1))
    (Allp t)`
  ASSUME_TAC THENL
   [REWRITE_TAC[VERTICAL_COBAR_MEMBER; injectivity "generator"] THEN
    EXISTS_TAC `t:graded_generator list` THEN ASM_REWRITE_TAC[] THEN
    ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n - (d - &1)`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`c:chain_complex`; `d:int`; `a:generator`]
    LETTER_DIFFERENTIAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:chain_complex`; `d - &1`; `n - (d - &1)`;
    `differential c d a`;
    `generator_combination (n - (d - &1)) (Allp t)`]
    COBAR_PREFIX_VALID) THEN
  ASM_SIMP_TAC[COMBINATION_GENERATOR] THEN
  REWRITE_TAC[INT_ARITH `((d - &1) - &1) + n - (d - &1) = n - &1`] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`c:chain_complex`; `[Deg d a]`; `n - (d - &1) - &1`;
    `differential (vertical_cobar c) (n - (d - &1)) (Allp t)`]
    PREFIX_LETTERS_VALID) THEN
  ASM_REWRITE_TAC[ALL_COBAR_LETTERS; COBAR_WORD_DEGREE_CLAUSES] THEN
  REWRITE_TAC[INT_ARITH `((d - &1) + &0) + n - (d - &1) - &1 =
    n - &1`] THEN
  STRIP_TAC THEN
  ASM_MESON_TAC[COMBINATION_ADD; COMBINATION_SCALE]);;

(* Lemma cobarwords (b) for d_v, on generators *)
let VERTICAL_COBAR_DIFFERENTIAL_GENERATOR = prove
 (`!c d m a ws.
     valid_complex c /\ degree_one_cycles c /\ &1 <= d /\
     complex_member c d a /\ complex_member (vertical_cobar c)
       m (Allp ws)
     ==> chain_of (differential (vertical_cobar c) ((d - &1) + m)
                     (Allp (CONS (Deg d a) ws))) =
         frag_add
           (frag_cmul (sign_power (&(LENGTH ws) + &1))
              (cobar_prefix_frag (d - &1)
                 (chain_of (differential c d a)) (frag_of (Allp ws))))
           (frag_cmul (sign_power (d + &1))
              (cobar_prefix_frag d (frag_of a)
                 (chain_of (differential (vertical_cobar c) m
                    (Allp ws)))))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[VERTICAL_COBAR_DIFFERENTIAL_CLAUSES;
    INT_ARITH `((d - &1) + m) - (d - &1) = m:int`] THEN
  MP_TAC(SPECL [`c:chain_complex`; `d:int`; `a:generator`]
    LETTER_DIFFERENTIAL) THEN
  ASM_REWRITE_TAC[INT_GE] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:chain_complex`; `d - &1`; `m:int`;
    `differential c d a`; `generator_combination m (Allp ws)`]
    COBAR_PREFIX_VALID) THEN
  ASM_SIMP_TAC[COMBINATION_GENERATOR;
    CHAIN_OF_GENERATOR_COMBINATION] THEN
  REWRITE_TAC[INT_ARITH `((d - &1) - &1) + m = ((d - &1) + m)
    - &1`] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`c:chain_complex`]
    VERTICAL_COBAR_DIFFERENTIAL_VALID) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`ws:graded_generator list`; `m:int`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`c:chain_complex`; `[Deg d a]`; `m - &1`;
    `differential (vertical_cobar c) m (Allp ws)`]
    PREFIX_LETTERS_VALID) THEN
  ASM_REWRITE_TAC[ALL_COBAR_LETTERS; COBAR_WORD_DEGREE_CLAUSES; INT_GE;
    INT_ARITH `((d - &1) + &0) + m - &1 = ((d - &1) + m) - &1`] THEN
  DISCH_TAC THEN
  REWRITE_TAC[list_length; SIGN_POWER_MINUS_PLUS] THEN
  MP_TAC(ISPECL [`complex_member (vertical_cobar c)`;
    `((d - &1) + m) - &1`; `sign_power (&(LENGTH (ws:graded_generator
      list)) + &1)`;
    `cobar_prefix (differential c d a) (generator_combination m
      (Allp ws))`] COMBINATION_SCALE) THEN
  MP_TAC(ISPECL [`complex_member (vertical_cobar c)`;
    `((d - &1) + m) - &1`; `sign_power (d + &1)`;
    `prefix_letters [Deg d a] (differential (vertical_cobar c) m
      (Allp ws))`] COMBINATION_SCALE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`complex_member (vertical_cobar c)`;
    `((d - &1) + m) - &1`;
    `scale_combination (sign_power (&(LENGTH (ws:graded_generator
      list)) + &1))
      (cobar_prefix (differential c d a) (generator_combination m
        (Allp ws)))`;
    `scale_combination (sign_power (d + &1))
      (prefix_letters [Deg d a] (differential (vertical_cobar c) m
        (Allp ws)))`] COMBINATION_ADD) THEN
  ASM_SIMP_TAC[PREFIX_LETTERS_SINGLE]);;

(* Lemma cobarwords (b) for d_v, on a chain x and a word *)
let VERTICAL_COBAR_DIFFERENTIAL_FRAG = prove
 (`!c d m x l.
      valid_complex c /\ degree_one_cycles c /\ &1 <= d /\
      x IN group_carrier (FST (complex_of c) d) /\
      complex_member (vertical_cobar c) m (Allp l)
      ==> SND (complex_of (vertical_cobar c)) ((d - &1) + m)
            (cobar_prefix_frag d x (frag_of (Allp l))) =
          frag_add
            (frag_cmul (sign_power (&(LENGTH l) + &1))
               (cobar_prefix_frag (d - &1) (SND (complex_of c) d x)
                  (frag_of (Allp l))))
            (frag_cmul (sign_power (d + &1))
               (cobar_prefix_frag d x
                  (SND (complex_of (vertical_cobar c)) m
                     (frag_of (Allp l)))))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM] THEN
  REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN
  SPEC_TAC(`x:generator frag`,`x:generator frag`) THEN
  MATCH_MP_TAC FRAG_INDUCTION THEN
  REWRITE_TAC[COBAR_PREFIX_FRAG_CLAUSES;
    COMPLEX_DIFFERENTIAL_ADDITIVE] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN CONV_TAC FRAG_MODULE;
    ALL_TAC;
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN CONV_TAC FRAG_MODULE] THEN
  X_GEN_TAC `a:generator` THEN REWRITE_TAC[IN_ELIM_THM] THEN
  REPEAT DISCH_TAC THEN
  REWRITE_TAC[COBAR_PREFIX_FRAG_CLAUSES; SND_COMPLEX_OF_GENERATOR] THEN
  MATCH_MP_TAC VERTICAL_COBAR_DIFFERENTIAL_GENERATOR THEN
  ASM_REWRITE_TAC[]);;

(* the horizontal differential of the cobar construction: its ends and
   degree, its values on words, and the recursion of the word
   differential *)
let HORIZONTAL_COBAR_CLAUSES = prove
 (`(!v clgb. map_source (horizontal_cobar_differential v clgb) = v /\
             map_target (horizontal_cobar_differential v clgb) = v /\
             map_degree (horizontal_cobar_differential v clgb) = -- &1)
               /\
   (!v clgb n l.
      apply_map_generator (horizontal_cobar_differential v clgb) n
        (Allp l) =
      horizontal_cobar_word_differential (coproduct clgb) n l) /\
   (!dl n. horizontal_cobar_word_differential dl n [] =
           zero_combination (n - &1)) /\
   (!dl n d a ws.
      horizontal_cobar_word_differential dl n (CONS (Deg d a) ws) =
      add_combinations
        (combination_of_terms (n - &1)
           (list_filter_map (\(b,t).
              match t with
                Tnpr (Deg p x) (Deg q y) ->
                  if p >= &1 /\ q >= &1 then
                    SOME (multiply_int (sign_power
                      (list_length ws - &1))
                            b,
                          Allp (CONS (Deg p x) (CONS (Deg q y) ws)))
                  else NONE
              | _ -> NONE)
              (combination_terms (apply_map_generator dl d a))))
        (prefix_letters [Deg d a]
           (horizontal_cobar_word_differential dl (n - (d - &1)) ws)))`,
  REWRITE_TAC[horizontal_cobar_differential; LET_DEF; LET_END_DEF;
    MAP_ON_GENERATORS_PARTS] THEN
  REWRITE_TAC[map_on_generators; APPLY_MAP_ACTION] THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV ["Allp"])) THEN
  REWRITE_TAC[horizontal_cobar_word_differential] THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV ["Deg"])) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN
  SPEC_TAC(`apply_map_generator dl d a`,`z:combination`) THEN
  GEN_TAC THEN
  COMBINATION_CASES_TAC `z:combination` `e:int`
    `l:(int#generator)list` THEN
  REWRITE_TAC[combination_terms] THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTRUCTOR_CONV [`Cmbn`])) THEN
  REWRITE_TAC[]);;

(* case analysis on the variables of type graded_generator of the goal
   and its assumptions: each is Deg d a *)
let GRADED_CASES_TAC (asl,w) =
  let vs = filter (fun v -> type_of v = `:graded_generator`)
    (freesl (w::map (concl o snd) asl)) in
  MAP_EVERY (fun t -> MP_TAC(ISPEC t (CONJUNCT1 (CONJUNCT2 (cases
    "generator")))) THEN STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC) vs
    (asl,w);;

(* the constructors of generators, for MATCH_ON_CONSTANTS_CONV *)
let GENERATOR_CONSTRUCTORS =
  ["Symbol"; "Gmsm"; "Tnpr"; "Con0"; "Con1"; "Bcnb"; "Bcnc"; "Bcnd";
   "Abar"; "Allp"];;

(* the terms of the horizontal differential for the first letter: their
   chain is s [z | w] for the chain z of the coproduct terms, and their
   generators are the words [x | y | w] for the terms x (x) y of the
   reduced part *)
let COBAR_FILTER_TERMS = prove
 (`!s ws l.
     terms_chain
       (list_filter_map (\(b,t).
          match t with
            Tnpr (Deg p x) (Deg q y) ->
              if p >= &1 /\ q >= &1 then
                SOME (multiply_int s b,
                      Allp (CONS (Deg p x) (CONS (Deg q y) ws)))
              else NONE
          | _ -> NONE) l) =
     frag_cmul s (cobar_prefix2_frag (terms_chain l)
                    (frag_of (Allp ws))) /\
     (!b g. MEM (b,g)
              (list_filter_map (\(b,t).
                 match t with
                   Tnpr (Deg p x) (Deg q y) ->
                     if p >= &1 /\ q >= &1 then
                       SOME (multiply_int s b,
                             Allp (CONS (Deg p x) (CONS (Deg q y) ws)))
                     else NONE
                 | _ -> NONE) l)
            ==> ?a p x q y. MEM (a,Tnpr (Deg p x) (Deg q y)) l /\
                            &1 <= p /\ &1 <= q /\
                            g = Allp (CONS (Deg p x) (CONS (Deg
                              q y) ws)))`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[FORALL_AND_THM] THEN
    CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[MEM_LIST_FILTER_MAP; EXISTS_PAIR_THM] THEN
    REPEAT GEN_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `a:int` (X_CHOOSE_THEN `t:generator`
      STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPEC `t:generator` (CONJUNCT1 (cases "generator"))) THEN
    STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
      GRADED_CASES_TAC THEN
    RULE_ASSUM_TAC(CONV_RULE(TOP_DEPTH_CONV(GEN_BETA_CONV ORELSEC
      MATCH_CONV))) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[distinctness "option"]) THEN
    TRY(FIRST_ASSUM CONTR_TAC) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[injectivity "generator";
      injectivity "graded_generator"]) THEN
    RULE_ASSUM_TAC(CONV_RULE(TOP_DEPTH_CONV UNWIND_CONV)) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[EXISTS_UNIQUE_REFL; SELECT_REFL]) THEN
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    COND_CASES_TAC THEN
    REWRITE_TAC[distinctness "option"; injectivity "option";
      PAIR_EQ] THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      rhs(concl th) = `g:generator`)) THEN
    REWRITE_TAC[injectivity "generator"; CONS_11;
      injectivity "graded_generator"] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[INT_GE]) THEN ASM_MESON_TAC[]] THEN
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[list_filter_map; terms_chain; cobar_prefix2_frag;
    FRAG_EXTEND_0] THEN TRY(CONV_TAC FRAG_MODULE THEN NO_TAC) THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC[GSYM cobar_prefix2_frag] THEN
  DISCH_TAC THEN
  STRUCT_CASES_TAC(ISPEC `h:int#generator` PAIR_SURJECTIVE) THEN
  REWRITE_TAC[cobar_prefix2_frag; FRAG_EXTEND_ADD; FRAG_EXTEND_CMUL;
    FRAG_EXTEND_OF] THEN
  REWRITE_TAC[GSYM cobar_prefix2_frag] THEN
  MP_TAC(ISPEC `y:generator` (CONJUNCT1 (cases "generator"))) THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  GRADED_CASES_TAC THEN
  CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV
    GENERATOR_CONSTRUCTORS))
  THEN TRY COND_CASES_TAC THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV ["SOME";
    "NONE"])) THEN
  ASM_REWRITE_TAC[terms_chain; COBAR_PREFIX_FRAG_CLAUSES; multiply_int;
    INT_GE] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_GE]) THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC FRAG_MODULE);;

(* the facts about a valid coalgebra that the cobar construction uses:
   its complex is valid, the coproduct is a chain map from c to c (x) c,
   its values on the generators are valid combinations, and it is
   coassociative *)
let VALID_COALGEBRA_FACTS = prove
 (`!clgb. valid_coalgebra clgb
          ==> valid_complex (coalgebra_complex clgb) /\
              valid_chain_map (coproduct clgb) /\
              map_source (coproduct clgb) = coalgebra_complex clgb /\
              map_target (coproduct clgb) =
              tensor_product (coalgebra_complex clgb)
                (coalgebra_complex clgb) /\
              (!d a. complex_member (coalgebra_complex clgb) d a
                     ==> combination_in
                           (complex_member
                              (tensor_product (coalgebra_complex clgb)
                                 (coalgebra_complex clgb))) d
                           (apply_map_generator (coproduct clgb) d a))
                             /\
              (!n x. x IN group_carrier (FST (complex_of
                       (coalgebra_complex clgb)) n)
                     ==> map_frag (coproduct clgb) n x IN
                         group_carrier (FST (complex_of
                           (tensor_product (coalgebra_complex clgb)
                              (coalgebra_complex clgb))) n)) /\
              (!n x. x IN group_carrier (FST (complex_of
                       (coalgebra_complex clgb)) n)
                     ==> tensor_assoc_frag
                           (map_frag (tensor_maps
                              (tensor_product (coalgebra_complex clgb)
                                 (coalgebra_complex clgb))
                              (tensor_product (tensor_product
                                 (coalgebra_complex clgb)
                                 (coalgebra_complex clgb))
                                 (coalgebra_complex clgb))
                              (coproduct clgb)
                              (identity_map (coalgebra_complex clgb))) n
                              (map_frag (coproduct clgb) n x)) =
                         map_frag (tensor_maps
                            (tensor_product (coalgebra_complex clgb)
                               (coalgebra_complex clgb))
                            (tensor_product (coalgebra_complex clgb)
                               (tensor_product (coalgebra_complex clgb)
                                  (coalgebra_complex clgb)))
                            (identity_map (coalgebra_complex clgb))
                            (coproduct clgb)) n
                           (map_frag (coproduct clgb) n x))`,
  GEN_TAC THEN MP_TAC(ISPEC `clgb:coalgebra` (cases "coalgebra")) THEN
  DISCH_THEN(X_CHOOSE_THEN `c:chain_complex` (X_CHOOSE_THEN
    `dl:linear_map` SUBST1_TAC)) THEN
  REWRITE_TAC[valid_coalgebra; coalgebra_complex; coproduct] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN UNDISCH_TAC `valid_chain_map dl` THEN
    REWRITE_TAC[valid_chain_map; VALID_MAP_ALT] THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_MESON_TAC[INT_ADD_RID];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`dl:linear_map`; `n:int`; `x:generator frag`]
      MAP_FRAG_IN_CARRIER) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[valid_chain_map]) THEN
    ASM_REWRITE_TAC[INT_ADD_RID]]);;

(* the generators of a valid combination are members *)
let COMBINATION_IN_TERMS = prove
 (`!m n z a g. combination_in m n z /\ MEM (a,g) (combination_terms z)
               ==> m n g`,
  REPEAT GEN_TAC THEN
  COMBINATION_CASES_TAC `z:combination` `p:int`
    `l:(int#generator)list` THEN
  REWRITE_TAC[combination_in; combination_terms] THEN MESON_TAC[]);;

(* the values of the horizontal differential on the members of the
   vertical cobar complex are valid combinations *)
let HORIZONTAL_COBAR_VALID = prove
 (`!clgb. valid_coalgebra clgb
          ==> !l n. complex_member (vertical_cobar (coalgebra_complex
                      clgb)) n (Allp l)
                    ==> combination_in
                          (complex_member (vertical_cobar
                             (coalgebra_complex clgb))) (n - &1)
                          (apply_map_generator
                             (horizontal_cobar_differential
                                (vertical_cobar
                                  (coalgebra_complex clgb))
                                clgb) n (Allp l))`,
  GEN_TAC THEN DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP
    VALID_COALGEBRA_FACTS) THEN
  REWRITE_TAC[HORIZONTAL_COBAR_CLAUSES] THEN
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[HORIZONTAL_COBAR_CLAUSES; COMBINATION_ZERO] THEN
  MP_TAC(ISPEC `h:graded_generator`
    (CONJUNCT1 (CONJUNCT2 (cases "generator")))) THEN
  DISCH_THEN(X_CHOOSE_THEN `d:int` (X_CHOOSE_THEN `a:generator`
    SUBST_ALL_TAC)) THEN
  X_GEN_TAC `n:int` THEN
  REWRITE_TAC[HORIZONTAL_COBAR_CLAUSES] THEN
  REWRITE_TAC[VERTICAL_COBAR_MEMBER; injectivity "generator";
    UNWIND_THM1; ALL_COBAR_LETTERS; COBAR_WORD_DEGREE_CLAUSES] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n - (d - &1)`) THEN
  REWRITE_TAC[VERTICAL_COBAR_MEMBER; injectivity "generator";
    UNWIND_THM1] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN
    ASM_INT_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(SPECL [`coalgebra_complex clgb`; `[Deg d a]`;
    `n - (d - &1) - &1`;
    `horizontal_cobar_word_differential (coproduct clgb) (n - (d - &1))
       t`] PREFIX_LETTERS_VALID) THEN
  ASM_REWRITE_TAC[ALL_COBAR_LETTERS; COBAR_WORD_DEGREE_CLAUSES] THEN
  REWRITE_TAC[INT_ARITH `((d - &1) + &0) + n - (d - &1) - &1 =
    n - &1`] THEN
  DISCH_TAC THEN
  MATCH_MP_TAC(MESON[COMBINATION_ADD]
   `!m n x y. combination_in m n x /\ combination_in m n y
              ==> combination_in m n (add_combinations x y)`) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`sign_power (list_length (t:graded_generator list) -
    &1)`; `t:graded_generator list`;
    `combination_terms (apply_map_generator (coproduct clgb) d a)`]
    COBAR_FILTER_TERMS) THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  ABBREV_TAC `ts = list_filter_map (\(b,t').
              match t' with
                Tnpr (Deg p x) (Deg q y) ->
                  if p >= &1 /\ q >= &1 then
                    SOME (multiply_int (sign_power (list_length t - &1))
                            b,
                          Allp (CONS (Deg p x) (CONS (Deg q y) t)))
                  else NONE
              | _ -> NONE)
              (combination_terms (apply_map_generator (coproduct clgb)
                d a))` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`complex_member (vertical_cobar (coalgebra_complex
    clgb))`; `n - &1`; `ts:(int#generator)list`] COMBINATION_OF_TERMS)
  THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  MAP_EVERY X_GEN_TAC [`b:int`; `g:generator`] THEN
  DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o C MATCH_MP th)) THEN
  DISCH_THEN(X_CHOOSE_THEN `a':int` (X_CHOOSE_THEN `p:int`
    (X_CHOOSE_THEN `x:generator` (X_CHOOSE_THEN `q:int`
    (X_CHOOSE_THEN `y:generator` STRIP_ASSUME_TAC))))) THEN
  MP_TAC(ISPECL [`complex_member (tensor_product
    (coalgebra_complex clgb)
    (coalgebra_complex clgb))`; `d:int`;
    `apply_map_generator (coproduct clgb) d a`; `a':int`;
    `Tnpr (Deg p x) (Deg q y)`] COMBINATION_IN_TERMS) THEN
  ASM_SIMP_TAC[TENSOR_PRODUCT_CLAUSES] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[VERTICAL_COBAR_MEMBER; injectivity "generator";
    UNWIND_THM1; ALL_COBAR_LETTERS; COBAR_WORD_DEGREE_CLAUSES] THEN
  ASM_INT_ARITH_TAC);;

(* the terms of the horizontal differential for the first letter a of
   degree d of a word [a | t] form a valid combination *)
let HORIZONTAL_COBAR_FIRST_VALID = prove
 (`!clgb d a t m s.
     valid_coalgebra clgb /\
     complex_member (coalgebra_complex clgb) d a /\
     complex_member (vertical_cobar (coalgebra_complex clgb)) m (Allp t)
     ==> combination_in
           (complex_member (vertical_cobar (coalgebra_complex clgb)))
           (((d - &1) + m) - &1)
           (combination_of_terms (((d - &1) + m) - &1)
              (list_filter_map (\(b,t').
                 match t' with
                   Tnpr (Deg p x) (Deg q y) ->
                     if p >= &1 /\ q >= &1 then
                       SOME (multiply_int s b,
                             Allp (CONS (Deg p x) (CONS (Deg q y) t)))
                     else NONE
                 | _ -> NONE)
                 (combination_terms (apply_map_generator
                   (coproduct clgb)
                   d a)))) /\
         chain_of
           (combination_of_terms (((d - &1) + m) - &1)
              (list_filter_map (\(b,t').
                 match t' with
                   Tnpr (Deg p x) (Deg q y) ->
                     if p >= &1 /\ q >= &1 then
                       SOME (multiply_int s b,
                             Allp (CONS (Deg p x) (CONS (Deg q y) t)))
                     else NONE
                 | _ -> NONE)
                 (combination_terms (apply_map_generator
                   (coproduct clgb)
                   d a)))) =
         frag_cmul s (cobar_prefix2_frag
                        (map_frag (coproduct clgb) d (frag_of a))
                        (frag_of (Allp t)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o MATCH_MP
    VALID_COALGEBRA_FACTS) STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`s:int`; `t:graded_generator list`;
    `combination_terms (apply_map_generator (coproduct clgb) d a)`]
    COBAR_FILTER_TERMS) THEN
  REWRITE_TAC[map_frag; FRAG_EXTEND_OF; GSYM CHAIN_OF_TERMS] THEN
  STRIP_TAC THEN
  ASM_REWRITE_TAC[CHAIN_OF_COMBINATION_OF_TERMS] THEN
  MATCH_MP_TAC(MESON[COMBINATION_OF_TERMS]
   `!m n l. (!a g. MEM (a,g) l ==> m n g)
            ==> combination_in m n (combination_of_terms n l)`) THEN
  MAP_EVERY X_GEN_TAC [`b:int`; `g:generator`] THEN
  DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o C MATCH_MP th)) THEN
  DISCH_THEN(X_CHOOSE_THEN `a':int` (X_CHOOSE_THEN `p:int`
    (X_CHOOSE_THEN `x:generator` (X_CHOOSE_THEN `q:int`
    (X_CHOOSE_THEN `y:generator` STRIP_ASSUME_TAC))))) THEN
  MP_TAC(ISPECL [`complex_member (tensor_product
    (coalgebra_complex clgb)
    (coalgebra_complex clgb))`; `d:int`;
    `apply_map_generator (coproduct clgb) d a`; `a':int`;
    `Tnpr (Deg p x) (Deg q y)`] COMBINATION_IN_TERMS) THEN
  ASM_SIMP_TAC[TENSOR_PRODUCT_CLAUSES] THEN STRIP_TAC THEN
  UNDISCH_TAC `complex_member (vertical_cobar
    (coalgebra_complex clgb)) m
    (Allp t)` THEN
  ASM_REWRITE_TAC[VERTICAL_COBAR_MEMBER; injectivity "generator";
    UNWIND_THM1; ALL_COBAR_LETTERS; COBAR_WORD_DEGREE_CLAUSES] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[INT_GE] THEN ASM_INT_ARITH_TAC);;

(* rewrite the chain of the first add_combinations x y of the goal to
   the sum of the chains, with x and y valid combinations of the given
   membership and degree by the assumptions *)
let COMBINATION_ADD_TAC mem deg (asl,w) =
  let t = find_term (fun t -> try fst(dest_const(fst(strip_comb t))) =
    "add_combinations" && length(snd(strip_comb t)) = 2
    with Failure _ -> false) w in
  (MP_TAC(ISPECL [mem; deg; lhand t; rand t] COMBINATION_ADD) THEN
   ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT2)])
  (asl,w);;

(* Lemma cobarwords (b) for d_h, on generators *)
let HORIZONTAL_COBAR_GENERATOR = prove
 (`!clgb d m a ws.
     valid_coalgebra clgb /\ &1 <= d /\
     complex_member (coalgebra_complex clgb) d a /\
     complex_member (vertical_cobar (coalgebra_complex clgb))
       m (Allp ws)
     ==> map_frag (horizontal_cobar_differential
                     (vertical_cobar (coalgebra_complex clgb)) clgb)
           ((d - &1) + m) (frag_of (Allp (CONS (Deg d a) ws))) =
         frag_add
           (frag_cmul (sign_power (&(LENGTH ws) + &1))
              (cobar_prefix2_frag (map_frag (coproduct clgb) d
                 (frag_of a)) (frag_of (Allp ws))))
           (cobar_prefix_frag d (frag_of a)
              (map_frag (horizontal_cobar_differential
                           (vertical_cobar (coalgebra_complex
                             clgb)) clgb)
                 m (frag_of (Allp ws))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`clgb:coalgebra`; `d:int`; `a:generator`;
    `ws:graded_generator list`; `m:int`;
    `sign_power (list_length (ws:graded_generator list) - &1)`]
    HORIZONTAL_COBAR_FIRST_VALID) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC `clgb:coalgebra` HORIZONTAL_COBAR_VALID) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`ws:graded_generator list`; `m:int`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`coalgebra_complex clgb`; `[Deg d a]`; `m - &1`;
    `apply_map_generator (horizontal_cobar_differential
       (vertical_cobar (coalgebra_complex clgb)) clgb) m (Allp ws)`]
    PREFIX_LETTERS_VALID) THEN
  ASM_REWRITE_TAC[ALL_COBAR_LETTERS; COBAR_WORD_DEGREE_CLAUSES; INT_GE;
    INT_ARITH `((d - &1) + &0) + m - &1 = ((d - &1) + m) - &1`] THEN
  DISCH_TAC THEN
  REWRITE_TAC[map_frag; FRAG_EXTEND_OF] THEN
  REWRITE_TAC[HORIZONTAL_COBAR_CLAUSES;
    INT_ARITH `((d - &1) + m) - (d - &1) = m:int`] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[HORIZONTAL_COBAR_CLAUSES]) THEN
  COMBINATION_ADD_TAC `complex_member (vertical_cobar (coalgebra_complex
    clgb))` `((d - &1) + m) - &1` THEN
  ASM_REWRITE_TAC[PREFIX_LETTERS_SINGLE; list_length;
    SIGN_POWER_MINUS_PLUS; map_frag; FRAG_EXTEND_OF;
    HORIZONTAL_COBAR_CLAUSES]);;

(* [z | w] and [w | z] are linear in the chain z of c (x) c *)
let COBAR_PREFIX2_FRAG_LINEAR = prove
 (`(!w. cobar_prefix2_frag frag_0 w = frag_0) /\
   (!z1 z2 w. cobar_prefix2_frag (frag_add z1 z2) w =
              frag_add (cobar_prefix2_frag z1 w)
                (cobar_prefix2_frag z2 w))
   /\
   (!z1 z2 w. cobar_prefix2_frag (frag_sub z1 z2) w =
              frag_sub (cobar_prefix2_frag z1 w)
                (cobar_prefix2_frag z2 w))
   /\
   (!z w. cobar_prefix2_frag (frag_neg z) w =
          frag_neg (cobar_prefix2_frag z w)) /\
   (!k z w. cobar_prefix2_frag (frag_cmul k z) w =
            frag_cmul k (cobar_prefix2_frag z w)) /\
   (!w. cobar_suffix2_frag frag_0 w = frag_0) /\
   (!z1 z2 w. cobar_suffix2_frag (frag_add z1 z2) w =
              frag_add (cobar_suffix2_frag z1 w)
                (cobar_suffix2_frag z2 w))
   /\
   (!z1 z2 w. cobar_suffix2_frag (frag_sub z1 z2) w =
              frag_sub (cobar_suffix2_frag z1 w)
                (cobar_suffix2_frag z2 w))
   /\
   (!z w. cobar_suffix2_frag (frag_neg z) w =
          frag_neg (cobar_suffix2_frag z w)) /\
   (!k z w. cobar_suffix2_frag (frag_cmul k z) w =
            frag_cmul k (cobar_suffix2_frag z w))`,
  REWRITE_TAC[cobar_prefix2_frag; cobar_suffix2_frag; FRAG_EXTEND_0;
    FRAG_EXTEND_ADD; FRAG_EXTEND_SUB; FRAG_EXTEND_NEG;
    FRAG_EXTEND_CMUL]);;

(* Lemma cobarwords (b) for d_h, on a chain x and a word *)
let HORIZONTAL_COBAR_FRAG = prove
 (`!clgb d m x l.
      valid_coalgebra clgb /\ &1 <= d /\
      x IN group_carrier (FST (complex_of (coalgebra_complex
        clgb)) d) /\
      complex_member (vertical_cobar (coalgebra_complex
        clgb)) m (Allp l)
      ==> map_frag (horizontal_cobar_differential
                      (vertical_cobar (coalgebra_complex clgb)) clgb)
            ((d - &1) + m) (cobar_prefix_frag d x (frag_of (Allp l))) =
          frag_add
            (frag_cmul (sign_power (&(LENGTH l) + &1))
               (cobar_prefix2_frag (map_frag (coproduct clgb) d x)
                  (frag_of (Allp l))))
            (cobar_prefix_frag d x
               (map_frag (horizontal_cobar_differential
                            (vertical_cobar (coalgebra_complex clgb))
                            clgb) m (frag_of (Allp l))))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM] THEN
  REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN
  SPEC_TAC(`x:generator frag`,`x:generator frag`) THEN
  MATCH_MP_TAC FRAG_INDUCTION THEN
  REWRITE_TAC[COBAR_PREFIX_FRAG_CLAUSES; MAP_FRAG_ADDITIVE;
    COBAR_PREFIX2_FRAG_LINEAR] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN CONV_TAC FRAG_MODULE;
    ALL_TAC;
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN CONV_TAC FRAG_MODULE] THEN
  X_GEN_TAC `a:generator` THEN REWRITE_TAC[IN_ELIM_THM] THEN
  REPEAT DISCH_TAC THEN
  REWRITE_TAC[COBAR_PREFIX_FRAG_CLAUSES] THEN
  MATCH_MP_TAC HORIZONTAL_COBAR_GENERATOR THEN
  ASM_REWRITE_TAC[]);;

(* the cobar of a map: its ends and degree, and its values on words, []
   on [] and [f a1 | f w] on [a1 | w], with the value on a word given
   by the ITLIST of the definition *)
let COBAR_MAP_CLAUSES = prove
 (`(!s t f. map_source (cobar_map s t f) = s /\
            map_target (cobar_map s t f) = t /\
            map_degree (cobar_map s t f) = &0) /\
   (!s t f n l.
      apply_map_generator (cobar_map s t f) n (Allp l) =
      ITLIST (\x acc. match x with
                        Deg d c ->
                          cobar_prefix (apply_map_generator f d c) acc)
        l (generator_combination (&0) (Allp []))) /\
   (!s t f n. apply_map_generator (cobar_map s t f) n (Allp []) =
              generator_combination (&0) (Allp [])) /\
   (!s t f n m d c ws.
      apply_map_generator (cobar_map s t f) n (Allp (CONS (Deg
        d c) ws)) =
      cobar_prefix (apply_map_generator f d c)
        (apply_map_generator (cobar_map s t f) m (Allp ws)))`,
  REWRITE_TAC[cobar_map; MAP_ON_GENERATORS_PARTS] THEN
  REWRITE_TAC[map_on_generators; APPLY_MAP_ACTION] THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV ["Allp"])) THEN
  REWRITE_TAC[ITLIST] THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV ["Deg"])) THEN
  REWRITE_TAC[]);;

(* the values of the cobar of a valid map of degree 0 on the members of
   the vertical cobar complex are valid combinations of the same degree
   *)
let COBAR_MAP_VALID = prove
 (`!a b f.
     valid_map f /\ map_source f = a /\ map_target f = b /\
     map_degree f = &0
     ==> !l n. complex_member (vertical_cobar a) n (Allp l)
               ==> combination_in (complex_member (vertical_cobar b)) n
                     (apply_map_generator
                        (cobar_map (vertical_cobar a)
                          (vertical_cobar b) f)
                        n (Allp l))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[COBAR_MAP_CLAUSES; VERTICAL_COBAR_MEMBER;
      injectivity "generator"; UNWIND_THM1;
        COBAR_WORD_DEGREE_CLAUSES] THEN
    GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
    MP_TAC(ISPECL [`complex_member (vertical_cobar b)`; `&0`; `Allp []`]
      COMBINATION_GENERATOR) THEN
    REWRITE_TAC[VERTICAL_COBAR_MEMBER; injectivity "generator";
      UNWIND_THM1; ALL_COBAR_LETTERS; COBAR_WORD_DEGREE_CLAUSES] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `h:graded_generator`
    (CONJUNCT1 (CONJUNCT2 (cases "generator")))) THEN
  DISCH_THEN(X_CHOOSE_THEN `d:int` (X_CHOOSE_THEN `c:generator`
    SUBST_ALL_TAC)) THEN
  X_GEN_TAC `n:int` THEN
  REWRITE_TAC[VERTICAL_COBAR_MEMBER; injectivity "generator";
    UNWIND_THM1; ALL_COBAR_LETTERS; COBAR_WORD_DEGREE_CLAUSES] THEN
  STRIP_TAC THEN
  REWRITE_TAC[SPECL [`vertical_cobar a`; `vertical_cobar b`;
    `f:linear_map`; `n:int`; `n - (d - &1)`]
    (CONJUNCT2(CONJUNCT2(CONJUNCT2 COBAR_MAP_CLAUSES)))] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n - (d - &1)`) THEN
  REWRITE_TAC[VERTICAL_COBAR_MEMBER; injectivity "generator";
    UNWIND_THM1]
  THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN
   `combination_in (complex_member b) d (apply_map_generator f d c)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `valid_map f` THEN REWRITE_TAC[VALID_MAP_ALT] THEN
    ASM_SIMP_TAC[INT_ADD_RID];
    ALL_TAC] THEN
  MP_TAC(SPECL [`b:chain_complex`; `d:int`; `n - (d - &1)`;
    `apply_map_generator f d c`;
    `apply_map_generator (cobar_map (vertical_cobar a)
       (vertical_cobar b) f) (n - (d - &1)) (Allp t)`]
    COBAR_PREFIX_COMBINATION) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[INT_ARITH `(d - &1) + n - (d - &1) = n:int`] THEN
  SIMP_TAC[]);;

(* Lemma cobarwords (b) for the cobar of a map, on a chain x and a word:
   f [x | w] = [f x | f w] *)
let COBAR_MAP_FRAG = prove
 (`!a b f d m x l.
      valid_map f /\
      map_source f = a /\ map_target f = b /\ map_degree f = &0 /\
      &1 <= d /\ x IN group_carrier (FST (complex_of a) d) /\
      complex_member (vertical_cobar a) m (Allp l)
      ==> map_frag (cobar_map (vertical_cobar a) (vertical_cobar b) f)
            ((d - &1) + m) (cobar_prefix_frag d x (frag_of (Allp l))) =
          cobar_prefix_frag d (map_frag f d x)
            (map_frag (cobar_map (vertical_cobar a)
              (vertical_cobar b) f)
               m (frag_of (Allp l)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM] THEN
  REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN
  SPEC_TAC(`x:generator frag`,`x:generator frag`) THEN
  MATCH_MP_TAC FRAG_INDUCTION THEN
  REWRITE_TAC[COBAR_PREFIX_FRAG_CLAUSES; MAP_FRAG_ADDITIVE] THEN
  CONJ_TAC THENL
   [ALL_TAC; REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]] THEN
  X_GEN_TAC `c:generator` THEN REWRITE_TAC[IN_ELIM_THM] THEN
  REPEAT DISCH_TAC THEN
  REWRITE_TAC[COBAR_PREFIX_FRAG_CLAUSES; map_frag; FRAG_EXTEND_OF] THEN
  REWRITE_TAC[SPECL [`vertical_cobar a`; `vertical_cobar b`;
    `f:linear_map`; `(d - &1) + m`; `m:int`]
    (CONJUNCT2(CONJUNCT2(CONJUNCT2 COBAR_MAP_CLAUSES)))] THEN
  MP_TAC(SPECL [`a:chain_complex`; `b:chain_complex`; `f:linear_map`]
    COBAR_MAP_VALID) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`l:graded_generator list`; `m:int`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `combination_in (complex_member b) d (apply_map_generator f d c)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `valid_map f` THEN REWRITE_TAC[VALID_MAP_ALT] THEN
    ASM_SIMP_TAC[INT_ADD_RID];
    ALL_TAC] THEN
  MP_TAC(SPECL [`b:chain_complex`; `d:int`; `m:int`;
    `apply_map_generator f d c`;
    `apply_map_generator (cobar_map (vertical_cobar a)
      (vertical_cobar b) f) m (Allp l)`] COBAR_PREFIX_COMBINATION) THEN
  ASM_SIMP_TAC[]);;

(* the chain of a sum of combinations is the sum of their chains *)
let CHAIN_OF_SUM_COMBINATIONS = prove
 (`!n xs. chain_of (sum_combinations n xs) =
          ITLIST (\x c. frag_add (chain_of x) c) xs frag_0`,
  GEN_TAC THEN
  REWRITE_TAC[sum_combinations; chain_of] THEN
  REWRITE_TAC[NORMALIZE_TERMS] THEN
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[list_concat_map; ITLIST; terms_chain;
    TERMS_CHAIN_APPEND; GSYM CHAIN_OF_TERMS]);;

(* putting the letters a before the words of a chain, and then the
   letters b before that, is putting the letters b a before them *)
let COBAR_LETTERS_PREFIX_APPEND = prove
 (`!a b w.
     frag_extend (\v. match v with
                        Allp ws -> frag_of (Allp (APPEND b ws))
                      | _ -> frag_0)
       (frag_extend (\v. match v with
                           Allp ws -> frag_of (Allp (APPEND a ws))
                         | _ -> frag_0) w) =
     frag_extend (\v. match v with
                        Allp ws -> frag_of (Allp (APPEND
                          (APPEND b a) ws))
                      | _ -> frag_0) w`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FRAG_EXTEND_FRAG_EXTEND] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  X_GEN_TAC `g:generator` THEN
  MP_TAC(ISPEC `g:generator` (CONJUNCT1 (cases "generator"))) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV
    GENERATOR_CONSTRUCTORS)) THEN
  REWRITE_TAC[FRAG_EXTEND_0; FRAG_EXTEND_OF] THEN
  CONV_TAC(TOP_DEPTH_CONV(GEN_BETA_CONV ORELSEC
    MATCH_ON_CONSTANTS_CONV GENERATOR_CONSTRUCTORS)) THEN
  REWRITE_TAC[APPEND_ASSOC]);;

(* putting no letters before the words of [x | w] changes nothing, and
   putting one letter before the words of a chain is [a | w] *)
let COBAR_LETTERS_PREFIX_CLAUSES = prove
 (`(!d x w.
      frag_extend (\v. match v with
                         Allp ws -> frag_of (Allp (APPEND [] ws))
                       | _ -> frag_0) (cobar_prefix_frag d x w) =
      cobar_prefix_frag d x w) /\
   (!d a w.
      frag_extend (\v. match v with
                         Allp ws -> frag_of (Allp (APPEND [Deg d a] ws))
                       | _ -> frag_0) w =
      cobar_prefix_frag d (frag_of a) w)`,
  REWRITE_TAC[cobar_prefix_frag; FRAG_EXTEND_OF; APPEND] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[FRAG_EXTEND_FRAG_EXTEND] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  X_GEN_TAC `c:generator` THEN REWRITE_TAC[] THEN
  REWRITE_TAC[FRAG_EXTEND_FRAG_EXTEND] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  X_GEN_TAC `g:generator` THEN
  MP_TAC(ISPEC `g:generator` (CONJUNCT1 (cases "generator"))) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV
    GENERATOR_CONSTRUCTORS)) THEN
  REWRITE_TAC[FRAG_EXTEND_0; FRAG_EXTEND_OF] THEN
  CONV_TAC(TOP_DEPTH_CONV(GEN_BETA_CONV ORELSEC
    MATCH_ON_CONSTANTS_CONV GENERATOR_CONSTRUCTORS)) THEN
  REWRITE_TAC[]);;

(* the terms of the cobar of a homotopy on the letters rest, after the
   letters before: the letters of the reverse of before put before the
   terms after no letters, with the sign (-1)^(e - e') (the induction of
   Lemma cobarwords (b) for h) *)
let COBAR_HOMOTOPY_TERMS_SUM = prove
 (`!h gf rest before e e'.
     ITLIST (\x c. frag_add (chain_of x) c)
       (cobar_homotopy_terms h gf e before rest) frag_0 =
     frag_cmul (sign_power (e - e'))
       (frag_extend (\v. match v with
                           Allp ws -> frag_of (Allp (APPEND
                             (REVERSE before) ws))
                         | _ -> frag_0)
          (ITLIST (\x c. frag_add (chain_of x) c)
             (cobar_homotopy_terms h gf e' [] rest) frag_0))`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[cobar_homotopy_terms; ITLIST; FRAG_EXTEND_0] THEN
  TRY(REPEAT GEN_TAC THEN CONV_TAC FRAG_MODULE THEN NO_TAC) THEN
  MP_TAC(ISPEC `h':graded_generator`
    (CONJUNCT1 (CONJUNCT2 (cases "generator")))) THEN
  DISCH_THEN(X_CHOOSE_THEN `d:int` (X_CHOOSE_THEN `c:generator`
    SUBST_ALL_TAC)) THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV ["Deg"])) THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[ITLIST] THEN REPEAT GEN_TAC THEN
  ABBREV_TAC `ev = list_length (FILTER (\x. match x with Deg dl y ->
    (dl - &1) rem &2 = &0) (CONS (Deg d c) t))` THEN
  ABBREV_TAC `X = cobar_prefix (apply_map_generator h d c)
    (ITLIST (\x acc. match x with Deg dl cl -> cobar_prefix
      (apply_map_generator gf dl cl) acc) t
      (generator_combination (&0) (Allp [])))` THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[SPECL [`CONS (Deg d c) before`;
    `e:int`; `e':int`] th]) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[SPECL [`[Deg d c]`;
    `e':int`; `e':int`] th]) THEN
  REWRITE_TAC[CHAIN_OF_SCALE_COMBINATION; PREFIX_LETTERS_CHAIN;
    FRAG_EXTEND_ADD; FRAG_EXTEND_CMUL] THEN
  REWRITE_TAC[COBAR_LETTERS_PREFIX_APPEND] THEN
  REWRITE_TAC[REVERSE; APPEND; APPEND_NIL; INT_SUB_REFL;
    SIGN_POWER_VALUES] THEN
  SUBGOAL_THEN `sign_power (e + ev) =
                sign_power (e - e') * sign_power (e' + ev)`
  SUBST1_TAC THENL
   [REWRITE_TAC[SIGN_POWER_ADD] THEN
    MP_TAC(SPEC `e':int` (CONJUNCT1 SIGN_POWER_VALUES)) THEN
    CONV_TAC INT_RING;
    CONV_TAC FRAG_MODULE]);;

(* the cobar of a homotopy: its ends and degree, zero when h is Zero,
   and otherwise its value on a word, the sum of cobar_homotopy_terms *)
let COBAR_HOMOTOPY_CLAUSES = prove
 (`(!v h gf. map_source (cobar_homotopy v h gf) = v /\
             map_target (cobar_homotopy v h gf) = v /\
             map_degree (cobar_homotopy v h gf) = &1) /\
   (!v h gf n c. map_is_zero h
                 ==> map_frag (cobar_homotopy v h gf) n c = frag_0) /\
   (!v h gf n l.
      ~map_is_zero h
      ==> apply_map_generator (cobar_homotopy v h gf) n (Allp l) =
          sum_combinations (n + &1)
            (cobar_homotopy_terms h gf (cobar_word_degree l) [] l))`,
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[cobar_homotopy] THEN
  ASM_CASES_TAC `map_is_zero h` THEN
  ASM_SIMP_TAC[ZERO_MAP_PARTS; MAP_ON_GENERATORS_PARTS;
    MAP_FRAG_IS_ZERO] THEN
  REWRITE_TAC[zero_map; map_on_generators; APPLY_MAP_ACTION] THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV ["Allp"])) THEN
  REWRITE_TAC[]);;

(* each letter of degree d adds d - 1 to the degree and one to the
   number of letters with d - 1 even when d - 1 is even: so the sign of
   the sum of the two is the sign of the length *)
let COBAR_WORD_PARITY = prove
 (`!l. sign_power (cobar_word_degree l +
                   list_length (FILTER (\x. match x with Deg dl y ->
                     (dl - &1) rem &2 = &0) l)) =
       sign_power (&(LENGTH l))`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[FILTER; COBAR_WORD_DEGREE_CLAUSES; list_length; LENGTH;
    INT_ADD_LID] THEN
  MP_TAC(ISPEC `h:graded_generator`
    (CONJUNCT1 (CONJUNCT2 (cases "generator")))) THEN
  DISCH_THEN(X_CHOOSE_THEN `d:int` (X_CHOOSE_THEN `c:generator`
    SUBST_ALL_TAC)) THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV ["Deg"])) THEN
  REWRITE_TAC[COBAR_WORD_DEGREE_CLAUSES] THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC[list_length] THEN
  COND_CASES_TAC THEN REWRITE_TAC[LENGTH; GSYM INT_OF_NUM_SUC] THEN
  POP_ASSUM MP_TAC THEN
  W(fun (asl,w) -> let t = find_term (fun t ->
      try fst(dest_const(rator t)) = "int_of_num" &&
          (let u = rand t in fst(dest_const(rator u)) = "LENGTH" &&
           fst(dest_const(fst(strip_comb(rand u)))) = "FILTER")
      with Failure _ -> false) w in
    SPEC_TAC(t,`k:int`)) THEN
  SPEC_TAC(`cobar_word_degree t`,`e:int`) THEN
  SPEC_TAC(`&(LENGTH (t:graded_generator list)):int`,`n:int`) THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[SIGN_POWER_DIVIDES; CONJUNCT1 INT_REM_2_DIVIDES] THEN
  REWRITE_TAC[INT_2_DIVIDES_ADD; INT_2_DIVIDES_SUB] THEN
  REWRITE_TAC[GSYM(CONJUNCT1 INT_REM_2_DIVIDES)] THEN
  CONV_TAC INT_REDUCE_CONV THEN
  MAP_EVERY ASM_CASES_TAC
   [`d rem &2 = &0`; `e rem &2 = &0`; `k rem &2 = &0`;
    `n rem &2 = &0`] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV);;

(* Lemma cobarwords (b) for the cobar of a homotopy, on generators: h [c
   | w] = eta_w [h c | gf w] + eps_c [c | h w] *)
let COBAR_HOMOTOPY_GENERATOR = prove
 (`!a h gf d m c ws.
     valid_map h /\ map_source h = a /\ map_target h = a /\
     map_degree h = &1 /\
     valid_map gf /\ map_source gf = a /\ map_target gf = a /\
     map_degree gf = &0 /\
     &1 <= d /\ complex_member a d c /\
     complex_member (vertical_cobar a) m (Allp ws)
     ==> map_frag (cobar_homotopy (vertical_cobar a) h gf)
       ((d - &1) + m)
           (frag_of (Allp (CONS (Deg d c) ws))) =
         frag_add
           (frag_cmul (sign_power (&(LENGTH ws) + &1))
              (cobar_prefix_frag (d + &1) (map_frag h d (frag_of c))
                 (map_frag (cobar_map (vertical_cobar a)
                              (vertical_cobar a) gf)
                    m (frag_of (Allp ws)))))
           (frag_cmul (sign_power (d + &1))
              (cobar_prefix_frag d (frag_of c)
                 (map_frag (cobar_homotopy (vertical_cobar a) h gf) m
                    (frag_of (Allp ws)))))`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `map_is_zero h` THENL
   [ASM_SIMP_TAC[COBAR_HOMOTOPY_CLAUSES; MAP_FRAG_IS_ZERO;
      COBAR_PREFIX_FRAG_CLAUSES] THEN
    CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  REWRITE_TAC[map_frag; FRAG_EXTEND_OF] THEN
  ASM_SIMP_TAC[COBAR_HOMOTOPY_CLAUSES; CHAIN_OF_SUM_COMBINATIONS] THEN
  REWRITE_TAC[CONJUNCT2 cobar_homotopy_terms] THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV ["Deg"])) THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[ITLIST] THEN
  REWRITE_TAC[GSYM(SPECL [`vertical_cobar a`; `vertical_cobar a`;
    `gf:linear_map`; `m:int`] (CONJUNCT1(CONJUNCT2 COBAR_MAP_CLAUSES)))]
  THEN
  REWRITE_TAC[SPECL [`h:linear_map`; `gf:linear_map`;
    `ws:graded_generator list`; `[Deg d c]`;
    `cobar_word_degree (CONS (Deg d c) ws)`; `cobar_word_degree ws`]
    COBAR_HOMOTOPY_TERMS_SUM] THEN
  REWRITE_TAC[COBAR_WORD_PARITY; CHAIN_OF_SCALE_COMBINATION;
    PREFIX_LETTERS_CHAIN; REVERSE] THEN
  SUBGOAL_THEN
   `chain_of (cobar_prefix (apply_map_generator h d c)
      (apply_map_generator (cobar_map (vertical_cobar a) (vertical_cobar
        a) gf) m (Allp ws))) =
    cobar_prefix_frag (d + &1) (chain_of (apply_map_generator h d c))
      (chain_of (apply_map_generator (cobar_map (vertical_cobar a)
        (vertical_cobar a) gf) m (Allp ws)))`
  SUBST1_TAC THENL
   [MP_TAC(SPECL [`a:chain_complex`; `a:chain_complex`; `gf:linear_map`]
      COBAR_MAP_VALID) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`ws:graded_generator list`;
      `m:int`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `combination_in (complex_member a) (d + &1)
      (apply_map_generator h d c)` ASSUME_TAC THENL
     [UNDISCH_TAC `valid_map h` THEN REWRITE_TAC[VALID_MAP_ALT] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP COMBINATION_DEGREE) THEN
    MATCH_MP_TAC CHAIN_OF_COBAR_PREFIX THEN
    MAP_EVERY X_GEN_TAC [`b:int`; `w:generator`] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`complex_member (vertical_cobar a)`; `m:int`;
      `apply_map_generator (cobar_map (vertical_cobar a)
        (vertical_cobar a) gf) m (Allp ws)`; `b:int`; `w:generator`]
      COMBINATION_IN_TERMS) THEN
    ASM_REWRITE_TAC[VERTICAL_COBAR_MEMBER] THEN MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[COBAR_LETTERS_PREFIX_CLAUSES] THEN
  REWRITE_TAC[CONJUNCT1 APPEND] THEN
  REWRITE_TAC[COBAR_LETTERS_PREFIX_CLAUSES] THEN
  REWRITE_TAC[COBAR_WORD_DEGREE_CLAUSES; LENGTH; GSYM INT_OF_NUM_SUC;
    INT_ARITH `(d - &1 + e) - e = d - &1`; SIGN_POWER_MINUS_PLUS]);;

(* a property holds for all elements of the reverse of a list iff it
   holds for all elements of the list *)
let ALL_REVERSE_LIST = prove
 (`!P (l:A list). ALL P (REVERSE l) <=> ALL P l`,
  REWRITE_TAC[GSYM ALL_MEM; MEM_REVERSE]);;

(* the degree of the reverse of a cobar word *)
let COBAR_WORD_DEGREE_REVERSE = prove
 (`!l. cobar_word_degree (REVERSE l) = cobar_word_degree l`,
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[REVERSE; COBAR_WORD_DEGREE_APPEND] THEN
  MP_TAC(ISPEC `h:graded_generator`
    (CONJUNCT1 (CONJUNCT2 (cases "generator")))) THEN
  DISCH_THEN(X_CHOOSE_THEN `d:int` (X_CHOOSE_THEN `c:generator`
    SUBST_ALL_TAC)) THEN
  REWRITE_TAC[COBAR_WORD_DEGREE_CLAUSES] THEN INT_ARITH_TAC);;

(* the terms of the cobar of a homotopy on valid letters are valid
   combinations *)
let COBAR_HOMOTOPY_TERMS_VALID = prove
 (`!a h gf.
     valid_map h /\ map_source h = a /\ map_target h = a /\
     map_degree h = &1 /\
     valid_map gf /\ map_source gf = a /\ map_target gf = a /\
     map_degree gf = &0
     ==> !rest before e.
           ALL (\x. match x with Deg d y -> d >= &1
             /\ complex_member a d y)
             before /\
           ALL (\x. match x with Deg d y -> d >= &1
             /\ complex_member a d y)
             rest
           ==> ALL (combination_in (complex_member (vertical_cobar a))
                      (cobar_word_degree
                        before + cobar_word_degree rest +
                       &1))
                 (cobar_homotopy_terms h gf e before rest)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[cobar_homotopy_terms; ALL] THEN
  MP_TAC(ISPEC `h':graded_generator`
    (CONJUNCT1 (CONJUNCT2 (cases "generator")))) THEN
  DISCH_THEN(X_CHOOSE_THEN `d:int` (X_CHOOSE_THEN `c:generator`
    SUBST_ALL_TAC)) THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV ["Deg"])) THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[ALL] THEN
  REWRITE_TAC[GSYM(SPECL [`vertical_cobar a`; `vertical_cobar a`;
    `gf:linear_map`; `cobar_word_degree t`]
    (CONJUNCT1(CONJUNCT2 COBAR_MAP_CLAUSES)))] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL_COBAR_LETTERS] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [ALL_TAC;
    FIRST_X_ASSUM(MP_TAC o SPECL [`CONS (Deg d c) before`;
      `e:int`]) THEN
    ASM_REWRITE_TAC[ALL_COBAR_LETTERS; COBAR_WORD_DEGREE_CLAUSES] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    AP_TERM_TAC THEN INT_ARITH_TAC] THEN
  MP_TAC(SPECL [`a:chain_complex`; `a:chain_complex`; `gf:linear_map`]
    COBAR_MAP_VALID) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`t:graded_generator list`;
    `cobar_word_degree t`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[VERTICAL_COBAR_MEMBER; injectivity "generator";
      UNWIND_THM1];
    DISCH_TAC] THEN
  SUBGOAL_THEN `combination_in (complex_member a) (d + &1)
    (apply_map_generator h d c)` ASSUME_TAC THENL
   [UNDISCH_TAC `valid_map h` THEN REWRITE_TAC[VALID_MAP_ALT] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`a:chain_complex`; `d + &1`; `cobar_word_degree t`;
    `apply_map_generator h d c`;
    `apply_map_generator (cobar_map (vertical_cobar a)
       (vertical_cobar a) gf) (cobar_word_degree t) (Allp t)`]
    COBAR_PREFIX_COMBINATION) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_INT_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`a:chain_complex`; `REVERSE (before:graded_generator
    list)`; `((d + &1) - &1) + cobar_word_degree t`;
    `cobar_prefix (apply_map_generator h d c)
       (apply_map_generator (cobar_map (vertical_cobar a)
          (vertical_cobar a) gf) (cobar_word_degree t) (Allp t))`]
    PREFIX_LETTERS_VALID) THEN
  ASM_REWRITE_TAC[ALL_REVERSE_LIST; COBAR_WORD_DEGREE_REVERSE] THEN
  DISCH_TAC THEN
  MATCH_MP_TAC(MESON[COMBINATION_SCALE]
   `!m n n' k x. combination_in m n x /\ n = n'
                 ==> combination_in m n' (scale_combination k x)`) THEN
  EXISTS_TAC `cobar_word_degree (before:graded_generator list) +
    ((d + &1) - &1) + cobar_word_degree t` THEN
  ASM_REWRITE_TAC[COBAR_WORD_DEGREE_CLAUSES] THEN INT_ARITH_TAC);;

(* the values of the cobar of a homotopy on the members of the vertical
   cobar complex are valid combinations of one degree more *)
let COBAR_HOMOTOPY_VALID = prove
 (`!a h gf.
     valid_map h /\ map_source h = a /\ map_target h = a /\
     map_degree h = &1 /\
     valid_map gf /\ map_source gf = a /\ map_target gf = a /\
     map_degree gf = &0
     ==> !l n. complex_member (vertical_cobar a) n (Allp l)
               ==> combination_in (complex_member (vertical_cobar a))
                     (n + &1)
                     (apply_map_generator (cobar_homotopy
                       (vertical_cobar a) h gf) n (Allp l))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `map_is_zero h` THENL
   [ASM_REWRITE_TAC[cobar_homotopy; zero_map; APPLY_MAP_ACTION;
      COMBINATION_ZERO];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN ASM_SIMP_TAC[COBAR_HOMOTOPY_CLAUSES] THEN
  REWRITE_TAC[VERTICAL_COBAR_MEMBER; injectivity "generator";
    UNWIND_THM1] THEN
  STRIP_TAC THEN
  MATCH_MP_TAC(MESON[COMBINATION_SUM]
   `!m n xs. ALL (combination_in m n) xs
             ==> combination_in m n (sum_combinations n xs)`) THEN
  MP_TAC(SPECL [`a:chain_complex`; `h:linear_map`; `gf:linear_map`]
    COBAR_HOMOTOPY_TERMS_VALID) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`l:graded_generator list`;
    `[]:graded_generator
    list`; `cobar_word_degree l`]) THEN
  ASM_REWRITE_TAC[ALL; COBAR_WORD_DEGREE_CLAUSES; INT_ADD_LID]);;

(* Lemma cobarwords (b) for the cobar of a homotopy, on a chain x and a
   word *)
let COBAR_HOMOTOPY_FRAG = prove
 (`!a h gf d m x l.
      valid_map h /\ map_source h = a /\ map_target h = a /\
      map_degree h = &1 /\
      valid_map gf /\ map_source gf = a /\ map_target gf = a /\
      map_degree gf = &0 /\
      &1 <= d /\ x IN group_carrier (FST (complex_of a) d) /\
      complex_member (vertical_cobar a) m (Allp l)
      ==> map_frag (cobar_homotopy (vertical_cobar a) h gf)
            ((d - &1) + m) (cobar_prefix_frag d x (frag_of (Allp l))) =
          frag_add
            (frag_cmul (sign_power (&(LENGTH l) + &1))
               (cobar_prefix_frag (d + &1) (map_frag h d x)
                  (map_frag (cobar_map (vertical_cobar a)
                               (vertical_cobar a) gf)
                     m (frag_of (Allp l)))))
            (frag_cmul (sign_power (d + &1))
               (cobar_prefix_frag d x
                  (map_frag (cobar_homotopy (vertical_cobar a) h gf) m
                     (frag_of (Allp l)))))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM] THEN
  REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN
  SPEC_TAC(`x:generator frag`,`x:generator frag`) THEN
  MATCH_MP_TAC FRAG_INDUCTION THEN
  REWRITE_TAC[COBAR_PREFIX_FRAG_CLAUSES; MAP_FRAG_ADDITIVE] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN CONV_TAC FRAG_MODULE;
    ALL_TAC;
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN CONV_TAC FRAG_MODULE] THEN
  X_GEN_TAC `c:generator` THEN REWRITE_TAC[IN_ELIM_THM] THEN
  REPEAT DISCH_TAC THEN
  REWRITE_TAC[COBAR_PREFIX_FRAG_CLAUSES] THEN
  MATCH_MP_TAC COBAR_HOMOTOPY_GENERATOR THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Lemma "Cobar words".                                                      *)
(* ------------------------------------------------------------------------- *)

(* Lemma cobarwords (a), bp-m8.tex: the members of vertical_cobar c have
   a degree that is not negative; a member of degree n whose letters all
   have a degree of at least 2 has at most n letters; cobar_prefix x y is
   a valid combination of words with the chain [x | y]; and prefix_letters
   [Deg d a] y has the chain [a | y] *)
let COBAR_WORDS_MEMBERS = prove
 (`!c. valid_complex c /\ degree_one_cycles c
       ==> (!n w. complex_member (vertical_cobar c) n w ==> &0 <= n) /\
           (!n l. complex_member (vertical_cobar c) n (Allp l) /\
                  ALL (\y. match y with Deg d u -> &2 <= d) l
                  ==> &(LENGTH l) <= n) /\
           (!d m x y.
              &1 <= d /\ combination_in (complex_member c) d x /\
              combination_in (complex_member (vertical_cobar c)) m y
              ==> combination_in (complex_member (vertical_cobar c))
                    ((d - &1) + m) (cobar_prefix x y) /\
                  chain_of (cobar_prefix x y) =
                  cobar_prefix_frag d (chain_of x) (chain_of y)) /\
           (!d a m y.
              &1 <= d /\ complex_member c d a /\
              combination_in (complex_member (vertical_cobar c)) m y
              ==> chain_of (prefix_letters [Deg d a] y) =
                  cobar_prefix_frag d (frag_of a) (chain_of y))`,
  REPEAT STRIP_TAC THENL
   [UNDISCH_TAC `complex_member (vertical_cobar c) n w` THEN
    REWRITE_TAC[VERTICAL_COBAR_MEMBER] THEN STRIP_TAC THEN
    ASM_MESON_TAC[COBAR_WORD_DEGREE_LOWER];
    UNDISCH_TAC `complex_member (vertical_cobar c) n (Allp l)` THEN
    REWRITE_TAC[VERTICAL_COBAR_MEMBER; injectivity "generator";
      UNWIND_THM1] THEN
    STRIP_TAC THEN ASM_MESON_TAC[COBAR_WORD_DEGREE_LOWER];
    ASM_MESON_TAC[COBAR_PREFIX_COMBINATION];
    ASM_MESON_TAC[COBAR_PREFIX_COMBINATION];
    REWRITE_TAC[PREFIX_LETTERS_SINGLE]]);;

(* Lemma cobarwords (b), bp-m8.tex: on a chain x of degree d >= 1 and a
   word w, d_v [x | w] = eta_w [d x | w] + eps_x [x | d_v w], d_h [x |
   w] = eta_w [Delta x | w] + [x | d_h w] (for a coproduct Delta, made
   precise as the coproduct of a valid coalgebra on c), f [x | w] = [f x
   | f w] (f of degree 0) and h [x | w] = eta_w [h x | gf w] + eps_x [x
   | h w] (h of degree 1, gf of degree 0, gf w for cobar_map of gf); and
   d_v [] = d_h [] = h [] = 0, f [] = [] *)
let COBAR_WORDS_MAPS = prove
 (`(!c d m x l.
      valid_complex c /\ degree_one_cycles c /\ &1 <= d /\
      x IN group_carrier (FST (complex_of c) d) /\
      complex_member (vertical_cobar c) m (Allp l)
      ==> SND (complex_of (vertical_cobar c)) ((d - &1) + m)
            (cobar_prefix_frag d x (frag_of (Allp l))) =
          frag_add
            (frag_cmul (sign_power (&(LENGTH l) + &1))
               (cobar_prefix_frag (d - &1) (SND (complex_of c) d x)
                  (frag_of (Allp l))))
            (frag_cmul (sign_power (d + &1))
               (cobar_prefix_frag d x
                  (SND (complex_of (vertical_cobar c)) m
                     (frag_of (Allp l)))))) /\
   (!c. SND (complex_of (vertical_cobar c)) (&0) (frag_of (Allp [])) =
        frag_0) /\
   (!clgb d m x l.
      valid_coalgebra clgb /\
      degree_one_cycles (coalgebra_complex clgb) /\ &1 <= d /\
      x IN group_carrier (FST (complex_of (coalgebra_complex
        clgb)) d) /\
      complex_member (vertical_cobar (coalgebra_complex
        clgb)) m (Allp l)
      ==> map_frag (horizontal_cobar_differential
                      (vertical_cobar (coalgebra_complex clgb)) clgb)
            ((d - &1) + m) (cobar_prefix_frag d x (frag_of (Allp l))) =
          frag_add
            (frag_cmul (sign_power (&(LENGTH l) + &1))
               (cobar_prefix2_frag (map_frag (coproduct clgb) d x)
                  (frag_of (Allp l))))
            (cobar_prefix_frag d x
               (map_frag (horizontal_cobar_differential
                            (vertical_cobar (coalgebra_complex clgb))
                            clgb) m (frag_of (Allp l))))) /\
   (!clgb. map_frag (horizontal_cobar_differential
                       (vertical_cobar (coalgebra_complex clgb)) clgb)
             (&0) (frag_of (Allp [])) = frag_0) /\
   (!a b f d m x l.
      valid_complex a /\ degree_one_cycles a /\ valid_map f /\
      map_source f = a /\ map_target f = b /\ map_degree f = &0 /\
      &1 <= d /\ x IN group_carrier (FST (complex_of a) d) /\
      complex_member (vertical_cobar a) m (Allp l)
      ==> map_frag (cobar_map (vertical_cobar a) (vertical_cobar b) f)
            ((d - &1) + m) (cobar_prefix_frag d x (frag_of (Allp l))) =
          cobar_prefix_frag d (map_frag f d x)
            (map_frag (cobar_map (vertical_cobar a)
              (vertical_cobar b) f)
               m (frag_of (Allp l)))) /\
   (!s t f. map_frag (cobar_map s t f) (&0) (frag_of (Allp [])) =
            frag_of (Allp [])) /\
   (!a h gf d m x l.
      valid_complex a /\ degree_one_cycles a /\
      valid_map h /\ map_source h = a /\ map_target h = a /\
      map_degree h = &1 /\
      valid_map gf /\ map_source gf = a /\ map_target gf = a /\
      map_degree gf = &0 /\
      &1 <= d /\ x IN group_carrier (FST (complex_of a) d) /\
      complex_member (vertical_cobar a) m (Allp l)
      ==> map_frag (cobar_homotopy (vertical_cobar a) h gf)
            ((d - &1) + m) (cobar_prefix_frag d x (frag_of (Allp l))) =
          frag_add
            (frag_cmul (sign_power (&(LENGTH l) + &1))
               (cobar_prefix_frag (d + &1) (map_frag h d x)
                  (map_frag (cobar_map (vertical_cobar a)
                               (vertical_cobar a) gf)
                     m (frag_of (Allp l)))))
            (frag_cmul (sign_power (d + &1))
               (cobar_prefix_frag d x
                  (map_frag (cobar_homotopy (vertical_cobar a) h gf) m
                     (frag_of (Allp l)))))) /\
   (!v h gf. map_frag (cobar_homotopy v h gf) (&0) (frag_of (Allp [])) =
             frag_0)`,
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC VERTICAL_COBAR_DIFFERENTIAL_FRAG THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[SND_COMPLEX_OF; FRAG_EXTEND_OF;
      VERTICAL_COBAR_DIFFERENTIAL_CLAUSES; COMBINATION_ZERO];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC HORIZONTAL_COBAR_FRAG THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[map_frag; FRAG_EXTEND_OF; HORIZONTAL_COBAR_CLAUSES;
      COMBINATION_ZERO];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC COBAR_MAP_FRAG THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[map_frag; FRAG_EXTEND_OF; COBAR_MAP_CLAUSES;
      CHAIN_OF_GENERATOR_COMBINATION];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC COBAR_HOMOTOPY_FRAG THEN
    ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN ASM_CASES_TAC `map_is_zero h` THEN
    ASM_SIMP_TAC[COBAR_HOMOTOPY_CLAUSES] THEN
    REWRITE_TAC[map_frag; FRAG_EXTEND_OF] THEN
    ASM_SIMP_TAC[COBAR_HOMOTOPY_CLAUSES; CHAIN_OF_SUM_COMBINATIONS;
      cobar_homotopy_terms; ITLIST]]);;

(* the facts about a word [c | t] of the vertical cobar complex that the
   inductions on words use *)
let VERTICAL_COBAR_CONS = prove
 (`!a n d c t.
     complex_member (vertical_cobar a) n (Allp (CONS (Deg d c) t))
     ==> &1 <= d /\ complex_member a d c /\
         complex_member (vertical_cobar a) (cobar_word_degree t)
           (Allp t) /\
         n = (d - &1) + cobar_word_degree t /\
         frag_of c IN group_carrier (FST (complex_of a) d)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[VERTICAL_COBAR_MEMBER; injectivity "generator";
    UNWIND_THM1; ALL_COBAR_LETTERS; COBAR_WORD_DEGREE_CLAUSES] THEN
  STRIP_TAC THEN
  ASM_REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM; FRAG_SUPPORT_OF;
    SING_SUBSET] THEN
  ASM_INT_ARITH_TAC);;

(* the empty word has degree 0 *)
let VERTICAL_COBAR_NIL = prove
 (`!a n. complex_member (vertical_cobar a) n (Allp []) ==> n = &0`,
  REWRITE_TAC[VERTICAL_COBAR_MEMBER; injectivity "generator";
    UNWIND_THM1; COBAR_WORD_DEGREE_CLAUSES] THEN
  MESON_TAC[]);;

(* the words of [x | w] are those of w with a letter of x of degree d
   before them *)
let COBAR_PREFIX_FRAG_SUPPORT = prove
 (`!d x w s t.
     frag_support x SUBSET s /\ frag_support w SUBSET t
     ==> frag_support (cobar_prefix_frag d x w) SUBSET
         {v | ?c ws. v = Allp (CONS (Deg d c) ws) /\ c IN s /\
                     Allp ws IN t}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cobar_prefix_frag] THEN
  MATCH_MP_TAC FRAG_SUPPORT_FRAG_EXTEND_SUBSET THEN
  EXISTS_TAC `s:generator->bool` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `c:generator` THEN DISCH_TAC THEN
  MATCH_MP_TAC FRAG_SUPPORT_FRAG_EXTEND_SUBSET THEN
  EXISTS_TAC `t:generator->bool` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `g:generator` THEN DISCH_TAC THEN
  MP_TAC(ISPEC `g:generator` (CONJUNCT1 (cases "generator"))) THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV
    GENERATOR_CONSTRUCTORS)) THEN
  REWRITE_TAC[FRAG_SUPPORT_0; EMPTY_SUBSET; FRAG_SUPPORT_OF;
    SING_SUBSET; IN_ELIM_THM; injectivity "generator"] THEN
  ASM_MESON_TAC[]);;

(* the words of [z | w] are those of w with two letters before them *)
let COBAR_PREFIX2_FRAG_SUPPORT = prove
 (`!z w t.
     frag_support w SUBSET t
     ==> frag_support (cobar_prefix2_frag z w) SUBSET
         {v | ?p a q b ws. v = Allp (CONS (Deg p a) (CONS (Deg q b) ws))
                           /\ Allp ws IN t}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cobar_prefix2_frag] THEN
  MATCH_MP_TAC FRAG_SUPPORT_FRAG_EXTEND_SUBSET THEN
  EXISTS_TAC `(:generator)` THEN REWRITE_TAC[SUBSET_UNIV] THEN
  X_GEN_TAC `g:generator` THEN DISCH_TAC THEN
  MP_TAC(ISPEC `g:generator` (CONJUNCT1 (cases "generator"))) THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  GRADED_CASES_TAC THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV
    GENERATOR_CONSTRUCTORS)) THEN
  REWRITE_TAC[FRAG_SUPPORT_0; EMPTY_SUBSET] THEN
  COND_CASES_TAC THEN REWRITE_TAC[FRAG_SUPPORT_0; EMPTY_SUBSET] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_conj o concl)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  MATCH_MP_TAC SUBSET_TRANS THEN
  EXISTS_TAC `{v | ?c ws. v = Allp (CONS (Deg a0' c) ws) /\
    c IN (:generator) /\
    Allp ws IN {v | ?c ws. v = Allp (CONS (Deg a0'' c) ws) /\
                           c IN (:generator) /\ Allp ws IN t}}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC COBAR_PREFIX_FRAG_SUPPORT THEN
    REWRITE_TAC[SUBSET_UNIV] THEN
    MATCH_MP_TAC COBAR_PREFIX_FRAG_SUPPORT THEN
    ASM_REWRITE_TAC[SUBSET_UNIV];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_UNIV] THEN
  MESON_TAC[injectivity "generator"; injectivity "list"]);;

(* the chains of words of j letters are closed under the operations on
   chains, putting a letter before them adds one letter, and putting two
   letters before them adds two *)
let COBAR_LETTERS_CLOSED = prove
 (`(!j. frag_0 IN cobar_letters j) /\
   (!j x y. x IN cobar_letters j /\ y IN cobar_letters j
            ==> frag_add x y IN cobar_letters j) /\
   (!j x y. x IN cobar_letters j /\ y IN cobar_letters j
            ==> frag_sub x y IN cobar_letters j) /\
   (!j x. x IN cobar_letters j ==> frag_neg x IN cobar_letters j) /\
   (!j k x. x IN cobar_letters j
     ==> frag_cmul k x IN cobar_letters j) /\
   (!j ws. LENGTH ws = j ==> frag_of (Allp ws) IN cobar_letters j) /\
   (!j d x w. w IN cobar_letters j
              ==> cobar_prefix_frag d x w IN cobar_letters (j + 1)) /\
   (!j z w. w IN cobar_letters j
            ==> cobar_prefix2_frag z w IN cobar_letters (j + 2))`,
  SUBGOAL_THEN
   `!j c. c IN cobar_letters j <=>
          frag_support c SUBSET {v | ?l. v = Allp l /\ LENGTH l = j}`
  (fun th -> REWRITE_TAC[th])
  THENL [REWRITE_TAC[cobar_letters; IN_ELIM_THM; SUBSET]; ALL_TAC] THEN
  REWRITE_TAC[FRAG_SUPPORT_0; EMPTY_SUBSET; FRAG_SUPPORT_NEG;
    FRAG_SUPPORT_OF; SING_SUBSET; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [MESON_TAC[FRAG_SUPPORT_ADD; SUBSET_TRANS; UNION_SUBSET];
    MESON_TAC[FRAG_SUPPORT_SUB; SUBSET_TRANS; UNION_SUBSET];
    MESON_TAC[FRAG_SUPPORT_CMUL; SUBSET_TRANS];
    MESON_TAC[];
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`d:int`; `x:generator frag`; `w:generator frag`;
      `(:generator)`; `{v | ?l. v = Allp l /\ LENGTH l = j}`]
      COBAR_PREFIX_FRAG_SUPPORT) THEN
    ASM_REWRITE_TAC[SUBSET_UNIV] THEN
    MATCH_MP_TAC(SET_RULE
     `t SUBSET u ==> s SUBSET t ==> s SUBSET (u:generator->bool)`) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_UNIV] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[injectivity "generator"] THEN
    REWRITE_TAC[UNWIND_THM1; LENGTH] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[injectivity "generator"]) THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`z:generator frag`; `w:generator frag`;
      `{v | ?l. v = Allp l /\ LENGTH l = j}`]
      COBAR_PREFIX2_FRAG_SUPPORT) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(SET_RULE
     `t SUBSET u ==> s SUBSET t ==> s SUBSET (u:generator->bool)`) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[injectivity "generator"] THEN
    REWRITE_TAC[UNWIND_THM1; LENGTH] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[injectivity "generator"]) THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC]);;

(* Lemma cobarwords (c) for the cobar of a map: the words of f w have the
   number of letters of w, and their letters are terms of f of the
   letters of w, letter by letter *)
let COBAR_MAP_LETTERS = prove
 (`!a b f.
     valid_map f /\ map_source f = a /\ map_target f = b /\
     map_degree f = &0
     ==> !l n v.
           complex_member (vertical_cobar a) n (Allp l) /\
           v IN frag_support
                  (map_frag (cobar_map (vertical_cobar a)
                               (vertical_cobar b) f) n
                     (frag_of (Allp l)))
           ==> ?l'. v = Allp l' /\ LENGTH l' = LENGTH l /\
                    !i. i < LENGTH l
                        ==> ?d0 y0 y'.
                              EL i l = Deg d0 y0 /\
                              EL i l' = Deg d0 y' /\
                              y' IN frag_support
                                      (map_frag f d0 (frag_of y0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[map_frag; FRAG_EXTEND_OF; COBAR_MAP_CLAUSES;
      CHAIN_OF_GENERATOR_COMBINATION; FRAG_SUPPORT_OF; IN_SING] THEN
    REPEAT STRIP_TAC THEN EXISTS_TAC `[]:graded_generator list` THEN
    ASM_REWRITE_TAC[LENGTH; LT];
    ALL_TAC] THEN
  MP_TAC(ISPEC `h:graded_generator`
    (CONJUNCT1 (CONJUNCT2 (cases "generator")))) THEN
  DISCH_THEN(X_CHOOSE_THEN `d:int` (X_CHOOSE_THEN `c:generator`
    SUBST_ALL_TAC)) THEN
  MAP_EVERY X_GEN_TAC [`n:int`; `v:generator`] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (STRIP_ASSUME_TAC o MATCH_MP VERTICAL_COBAR_CONS) MP_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`a:chain_complex`; `b:chain_complex`; `f:linear_map`;
    `d:int`; `cobar_word_degree t`; `frag_of (c:generator)`;
    `t:graded_generator list`] COBAR_MAP_FRAG) THEN
  ASM_REWRITE_TAC[CONJUNCT1 COBAR_PREFIX_FRAG_CLAUSES] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC(SET_RULE `!s t. s SUBSET t /\
                           (!v:generator. v IN t ==> P v)
                           ==> v IN s ==> P v`) THEN
  EXISTS_TAC `{v | ?y ws. v = Allp (CONS (Deg d y) ws) /\
    y IN frag_support (map_frag f d (frag_of c)) /\
    Allp ws IN frag_support (map_frag (cobar_map (vertical_cobar a)
      (vertical_cobar b) f) (cobar_word_degree t) (frag_of (Allp t)))}`
  THEN CONJ_TAC THENL
   [MATCH_MP_TAC COBAR_PREFIX_FRAG_SUPPORT THEN
     REWRITE_TAC[SUBSET_REFL];
    ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:generator`; `y:generator`;
    `ws:graded_generator list`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`cobar_word_degree t`; `Allp ws`]) THEN
  ASM_REWRITE_TAC[injectivity "generator"; UNWIND_THM1] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[LENGTH] THEN
  INDUCT_TAC THEN REWRITE_TAC[EL; HD; TL; LT_SUC] THENL
   [DISCH_TAC THEN MAP_EVERY EXISTS_TAC
      [`d:int`; `c:generator`; `y:generator`] THEN
    ASM_REWRITE_TAC[];
    ASM_MESON_TAC[]]);;

(* Lemma cobarwords (c) for the cobar of a homotopy: the words of h w
   have the number of letters of w, and their letters are letters of w
   or terms of h or of gf of letters of w *)
let COBAR_HOMOTOPY_LETTERS = prove
 (`!a h gf.
     valid_map h /\ map_source h = a /\ map_target h = a /\
     map_degree h = &1 /\
     valid_map gf /\ map_source gf = a /\ map_target gf = a /\
     map_degree gf = &0
     ==> !l n v.
           complex_member (vertical_cobar a) n (Allp l) /\
           v IN frag_support
                  (map_frag (cobar_homotopy (vertical_cobar a) h gf) n
                     (frag_of (Allp l)))
           ==> ?l'. v = Allp l' /\ LENGTH l' = LENGTH l /\
                    ALL (\y'. MEM y' l \/
                              ?d0 y0 d1 y1.
                                MEM (Deg d0 y0) l /\ y' = Deg d1 y1 /\
                                (d1 = d0 + &1 /\
                                 y1 IN frag_support
                                         (map_frag h d0 (frag_of y0)) \/
                                 d1 = d0 /\
                                 y1 IN frag_support
                                         (map_frag gf d0
                                            (frag_of y0)))) l'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2
      (ASSUME_TAC o MATCH_MP VERTICAL_COBAR_NIL) MP_TAC) THEN
    FIRST_X_ASSUM SUBST1_TAC THEN
    REWRITE_TAC[COBAR_WORDS_MAPS; FRAG_SUPPORT_0; NOT_IN_EMPTY];
    ALL_TAC] THEN
  MP_TAC(ISPEC `h':graded_generator`
    (CONJUNCT1 (CONJUNCT2 (cases "generator")))) THEN
  DISCH_THEN(X_CHOOSE_THEN `d:int` (X_CHOOSE_THEN `c:generator`
    SUBST_ALL_TAC)) THEN
  MAP_EVERY X_GEN_TAC [`n:int`; `v:generator`] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (STRIP_ASSUME_TAC o MATCH_MP VERTICAL_COBAR_CONS) MP_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`a:chain_complex`; `h:linear_map`; `gf:linear_map`;
    `d:int`; `cobar_word_degree t`; `frag_of (c:generator)`;
    `t:graded_generator list`] COBAR_HOMOTOPY_FRAG) THEN
  ASM_REWRITE_TAC[CONJUNCT1 COBAR_PREFIX_FRAG_CLAUSES] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC(SET_RULE `!s t. s SUBSET t /\
                           (!v:generator. v IN t ==> P v)
                           ==> v IN s ==> P v`) THEN
  EXISTS_TAC `{v | ?y ws. v = Allp (CONS (Deg (d + &1) y) ws) /\
    y IN frag_support (map_frag h d (frag_of c)) /\
    Allp ws IN frag_support (map_frag (cobar_map (vertical_cobar a)
      (vertical_cobar a) gf) (cobar_word_degree t) (frag_of (Allp t)))}
    UNION
    {v | ?y ws. v = Allp (CONS (Deg d y) ws) /\
    y IN frag_support (frag_of c) /\
    Allp ws IN frag_support (map_frag (cobar_homotopy (vertical_cobar a)
      h gf) (cobar_word_degree t) (frag_of (Allp t)))}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC
     `frag_support (frag_cmul (sign_power (&(LENGTH t) + &1))
       (cobar_prefix_frag (d + &1) (map_frag h d (frag_of c))
         (map_frag (cobar_map (vertical_cobar a) (vertical_cobar a) gf)
           (cobar_word_degree t) (frag_of (Allp t))))) UNION
      frag_support (frag_cmul (sign_power (d + &1))
       (cobar_prefix_frag d (frag_of c)
         (map_frag (cobar_homotopy (vertical_cobar a) h gf)
           (cobar_word_degree t) (frag_of (Allp t)))))` THEN
    REWRITE_TAC[FRAG_SUPPORT_ADD] THEN
    MATCH_MP_TAC(SET_RULE `s SUBSET u /\ t SUBSET v
      ==> s UNION t SUBSET u UNION (v:generator->bool)`) THEN
    CONJ_TAC THEN
    W(fun (_,w) -> MATCH_MP_TAC SUBSET_TRANS THEN
      EXISTS_TAC (mk_comb(`frag_support:generator
        frag->generator->bool`,
        rand(rand(lhand w))))) THEN
    REWRITE_TAC[FRAG_SUPPORT_CMUL] THEN
    MATCH_MP_TAC COBAR_PREFIX_FRAG_SUPPORT THEN
      REWRITE_TAC[SUBSET_REFL];
    ALL_TAC] THEN
  REWRITE_TAC[IN_UNION; IN_ELIM_THM; FRAG_SUPPORT_OF; IN_SING] THEN
  X_GEN_TAC `u:generator` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[injectivity "generator"; UNWIND_THM1; LENGTH;
    ALL] THENL
   [MP_TAC(SPECL [`a:chain_complex`; `a:chain_complex`; `gf:linear_map`]
      COBAR_MAP_LETTERS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`t:graded_generator list`;
      `cobar_word_degree t`; `Allp ws`]) THEN
    ASM_REWRITE_TAC[injectivity "generator"; UNWIND_THM1] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [DISJ2_TAC THEN MAP_EVERY EXISTS_TAC
        [`d:int`; `c:generator`; `d + &1`; `y:generator`] THEN
      ASM_REWRITE_TAC[MEM];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM ALL_EL] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `d0:int` (X_CHOOSE_THEN `y0:generator`
      (X_CHOOSE_THEN `y':generator` STRIP_ASSUME_TAC))) THEN
    DISJ2_TAC THEN MAP_EVERY EXISTS_TAC
      [`d0:int`; `y0:generator`; `d0:int`; `y':generator`] THEN
    ASM_REWRITE_TAC[MEM] THEN DISJ2_TAC THEN
    UNDISCH_TAC `EL i t = Deg d0 y0` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC MEM_EL THEN
    ASM_MESON_TAC[];
    FIRST_X_ASSUM(MP_TAC o SPECL [`cobar_word_degree t`;
      `Allp ws`]) THEN
    ASM_REWRITE_TAC[injectivity "generator"; UNWIND_THM1] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[MEM] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> try fst(dest_const(fst
      (strip_comb(concl th)))) = "ALL" with Failure _ -> false)) THEN
    MATCH_MP_TAC MONO_ALL THEN REWRITE_TAC[] THEN MESON_TAC[]]);;

(* Lemma cobarwords (c), bp-m8.tex: d_v, the cobar of a map of degree 0
   and the cobar of a homotopy keep the number of letters of a word, and
   d_h raises it by one; the letters of the words of f w are terms of f
   of the letters of w (letter by letter), and those of h w are letters
   of w or terms of h or of gf of letters of w *)
let COBAR_WORDS_LETTERS = prove
 (`(!c n l.
      valid_complex c /\ degree_one_cycles c /\
      complex_member (vertical_cobar c) n (Allp l)
      ==> SND (complex_of (vertical_cobar c)) n (frag_of (Allp l)) IN
          cobar_letters (LENGTH l)) /\
   (!clgb n l.
      valid_coalgebra clgb /\
      degree_one_cycles (coalgebra_complex clgb) /\
      complex_member (vertical_cobar (coalgebra_complex
        clgb)) n (Allp l)
      ==> map_frag (horizontal_cobar_differential
                      (vertical_cobar (coalgebra_complex clgb)) clgb) n
            (frag_of (Allp l)) IN cobar_letters (LENGTH l + 1)) /\
   (!a b f n l.
      valid_map f /\ map_source f = a /\ map_target f = b /\
      map_degree f = &0 /\ complex_member (vertical_cobar a) n (Allp l)
      ==> map_frag (cobar_map (vertical_cobar a) (vertical_cobar b) f) n
            (frag_of (Allp l)) IN cobar_letters (LENGTH l) /\
          (!v. v IN frag_support
                      (map_frag (cobar_map (vertical_cobar a)
                                   (vertical_cobar b) f) n
                         (frag_of (Allp l)))
               ==> ?l'. v = Allp l' /\ LENGTH l' = LENGTH l /\
                        !i. i < LENGTH l
                            ==> ?d0 y0 y'.
                                  EL i l = Deg d0 y0 /\
                                  EL i l' = Deg d0 y' /\
                                  y' IN frag_support
                                          (map_frag f d0 (frag_of y0))))
                                            /\
   (!a h gf n l.
      valid_map h /\ map_source h = a /\ map_target h = a /\
      map_degree h = &1 /\
      valid_map gf /\ map_source gf = a /\ map_target gf = a /\
      map_degree gf = &0 /\ complex_member (vertical_cobar a) n (Allp l)
      ==> map_frag (cobar_homotopy (vertical_cobar a) h gf) n
            (frag_of (Allp l)) IN cobar_letters (LENGTH l) /\
          (!v. v IN frag_support
                      (map_frag (cobar_homotopy
                        (vertical_cobar a) h gf) n
                         (frag_of (Allp l)))
               ==> ?l'. v = Allp l' /\
                        ALL (\y'. MEM y' l \/
                                  ?d0 y0 d1 y1.
                                    MEM (Deg d0 y0) l
                                      /\ y' = Deg d1 y1 /\
                                    (d1 = d0 + &1 /\
                                     y1 IN frag_support
                                             (map_frag h d0
                                               (frag_of y0)) \/
                                     d1 = d0 /\
                                     y1 IN frag_support
                                             (map_frag gf d0
                                                (frag_of y0)))) l'))`,
  let WORD_TAC =
    MATCH_MP_TAC list_INDUCT THEN CONJ_TAC THENL
     [GEN_TAC THEN
      DISCH_THEN(SUBST1_TAC o MATCH_MP VERTICAL_COBAR_NIL) THEN
      REWRITE_TAC[COBAR_WORDS_MAPS; COBAR_LETTERS_CLOSED];
      ALL_TAC] THEN
    X_GEN_TAC `e:graded_generator` THEN
    X_GEN_TAC `t:graded_generator list` THEN DISCH_TAC THEN
    MP_TAC(ISPEC `e:graded_generator`
      (CONJUNCT1 (CONJUNCT2 (cases "generator")))) THEN
    DISCH_THEN(X_CHOOSE_THEN `k:int` (X_CHOOSE_THEN `y:generator`
      SUBST1_TAC)) THEN
    X_GEN_TAC `n:int` THEN
    DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP VERTICAL_COBAR_CONS) THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && is_var(lhs(concl th)))) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `cobar_word_degree t`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    REWRITE_TAC[LENGTH; ADD1] THEN
    REWRITE_TAC[GSYM(CONJUNCT1 COBAR_PREFIX_FRAG_CLAUSES)] in
  let ADD_TAC = MATCH_MP_TAC(el 1 (CONJUNCTS COBAR_LETTERS_CLOSED)) THEN
    CONJ_TAC in
  let CMUL_TAC = MATCH_MP_TAC(el 4 (CONJUNCTS COBAR_LETTERS_CLOSED)) in
  let PREFIX_TAC = MATCH_MP_TAC(el 6 (CONJUNCTS
    COBAR_LETTERS_CLOSED)) in
  let PREFIX2_TAC = MATCH_MP_TAC(el 7 (CONJUNCTS
    COBAR_LETTERS_CLOSED)) in
  let WORD_IN_TAC = MATCH_MP_TAC(el 5 (CONJUNCTS COBAR_LETTERS_CLOSED))
    THEN REFL_TAC in
  REPEAT CONJ_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (can (term_match []
      `complex_member v n (Allp l)`) o concl)) THEN
    SPEC_TAC(`n:int`,`n:int`) THEN
    SPEC_TAC(`l:graded_generator list`,`l:graded_generator list`) THEN
    WORD_TAC THEN
    MP_TAC(ISPECL [`c:chain_complex`; `k:int`; `cobar_word_degree t`;
      `frag_of (y:generator)`; `t:graded_generator list`]
      VERTICAL_COBAR_DIFFERENTIAL_FRAG) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ADD_TAC THEN CMUL_TAC THEN PREFIX_TAC THEN
    ASM_REWRITE_TAC[] THEN WORD_IN_TAC;
    REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (can (term_match []
      `complex_member v n (Allp l)`) o concl)) THEN
    SPEC_TAC(`n:int`,`n:int`) THEN
    SPEC_TAC(`l:graded_generator list`,`l:graded_generator list`) THEN
    WORD_TAC THEN
    MP_TAC(ISPECL [`clgb:coalgebra`; `k:int`; `cobar_word_degree t`;
      `frag_of (y:generator)`; `t:graded_generator list`]
      HORIZONTAL_COBAR_FRAG) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ADD_TAC THENL
     [REWRITE_TAC[ARITH_RULE `(n + 1) + 1 = n + 2`] THEN
      CMUL_TAC THEN PREFIX2_TAC THEN WORD_IN_TAC;
      PREFIX_TAC THEN ASM_REWRITE_TAC[]];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`a:chain_complex`; `b:chain_complex`; `f:linear_map`]
      COBAR_MAP_LETTERS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`l:graded_generator list`; `n:int`]) THEN
    ASM_REWRITE_TAC[cobar_letters; IN_ELIM_THM] THEN MESON_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`a:chain_complex`; `h:linear_map`; `gf:linear_map`]
      COBAR_HOMOTOPY_LETTERS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`l:graded_generator list`; `n:int`]) THEN
    ASM_REWRITE_TAC[cobar_letters; IN_ELIM_THM] THEN MESON_TAC[]]);;

(* induction over all chains *)
let FRAG_INDUCTION_UNIV = prove
 (`!P. P frag_0 /\ (!a. P (frag_of a)) /\
       (!c1 c2. P c1 /\ P c2 ==> P (frag_sub c1 c2))
       ==> !c:A frag. P c`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`P:A frag->bool`; `(:A)`] FRAG_INDUCTION) THEN
  ASM_REWRITE_TAC[IN_UNIV; SUBSET_UNIV] THEN ASM_MESON_TAC[]);;

(* [w | x] puts the letters of x after the words of w: on a word *)
let COBAR_SUFFIX_ON_WORD = prove
 (`!d c ws. (\v. match v with
                   Allp ws -> frag_of (Allp (APPEND ws [Deg d c]))
                 | _ -> frag_0) (Allp ws) =
            frag_of (Allp (APPEND ws [Deg d c]))`,
  REPEAT STRIP_TAC THEN
  CONV_TAC(LAND_CONV(GEN_BETA_CONV THENC MATCH_CONV)) THEN
  REWRITE_TAC[injectivity "generator"] THEN
  CONV_TAC(TOP_DEPTH_CONV UNWIND_CONV) THEN
  REWRITE_TAC[EXISTS_UNIQUE_REFL; SELECT_REFL]);;

(* [w | x] is linear in x and in w, and on a letter c and a word ws it is
   the word ws c *)
let COBAR_SUFFIX_FRAG_CLAUSES = prove
 (`(!d c ws. cobar_suffix_frag d (frag_of c) (frag_of (Allp ws)) =
             frag_of (Allp (APPEND ws [Deg d c]))) /\
   (!d (f:A->generator frag) u w.
      cobar_suffix_frag d (frag_extend f u) w =
      frag_extend (\a. cobar_suffix_frag d (f a) w) u) /\
   (!d (g:A->generator frag) x v.
      cobar_suffix_frag d x (frag_extend g v) =
      frag_extend (\b. cobar_suffix_frag d x (g b)) v) /\
   (!d w. cobar_suffix_frag d frag_0 w = frag_0) /\
   (!d x. cobar_suffix_frag d x frag_0 = frag_0) /\
   (!d x1 x2 w. cobar_suffix_frag d (frag_add x1 x2) w =
                frag_add (cobar_suffix_frag d x1 w)
                  (cobar_suffix_frag d x2 w)) /\
   (!d x1 x2 w. cobar_suffix_frag d (frag_sub x1 x2) w =
                frag_sub (cobar_suffix_frag d x1 w)
                  (cobar_suffix_frag d x2 w)) /\
   (!d x w. cobar_suffix_frag d (frag_neg x) w =
            frag_neg (cobar_suffix_frag d x w)) /\
   (!d k x w. cobar_suffix_frag d (frag_cmul k x) w =
              frag_cmul k (cobar_suffix_frag d x w)) /\
   (!d x w1 w2. cobar_suffix_frag d x (frag_add w1 w2) =
                frag_add (cobar_suffix_frag d x w1)
                  (cobar_suffix_frag d x w2)) /\
   (!d x w1 w2. cobar_suffix_frag d x (frag_sub w1 w2) =
                frag_sub (cobar_suffix_frag d x w1)
                  (cobar_suffix_frag d x w2)) /\
   (!d x w. cobar_suffix_frag d x (frag_neg w) =
            frag_neg (cobar_suffix_frag d x w)) /\
   (!d k x w. cobar_suffix_frag d x (frag_cmul k w) =
              frag_cmul k (cobar_suffix_frag d x w))`,
  REWRITE_TAC[cobar_suffix_frag; FRAG_EXTEND_OF;
    FRAG_EXTEND_FRAG_EXTEND;
    FRAG_EXTEND_0; FRAG_EXTEND_ADD; FRAG_EXTEND_SUB; FRAG_EXTEND_NEG;
    FRAG_EXTEND_CMUL; FRAG_EXTEND_POINTWISE; COBAR_SUFFIX_ON_WORD] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[FRAG_EXTEND_SWAP];
    MATCH_MP_TAC FRAG_EXTEND_EQ_0 THEN REWRITE_TAC[]]);;

(* putting letters before and after the words of a chain commute *)
let COBAR_SUFFIX_PREFIX = prove
 (`!d x p y w.
     cobar_suffix_frag d x (cobar_prefix_frag p y w) =
     cobar_prefix_frag p y (cobar_suffix_frag d x w)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[cobar_prefix_frag; cobar_suffix_frag] THEN
  REWRITE_TAC[FRAG_EXTEND_FRAG_EXTEND] THEN
  CONV_TAC(RAND_CONV(REWR_CONV FRAG_EXTEND_SWAP)) THEN BETA_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN
  MP_TAC(ISPEC `a':generator` (CONJUNCT1 (cases "generator"))) THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV
    GENERATOR_CONSTRUCTORS)) THEN
  REWRITE_TAC[FRAG_EXTEND_0; FRAG_EXTEND_OF] THEN
  CONV_TAC(TOP_DEPTH_CONV(GEN_BETA_CONV ORELSEC
    MATCH_ON_CONSTANTS_CONV GENERATOR_CONSTRUCTORS)) THEN
  REWRITE_TAC[APPEND]);;

(* [z | w] and [w | z] commute with putting letters after or before the
   words of w *)
let COBAR_SUFFIX_PREFIX2 = prove
 (`(!d x z w.
      cobar_suffix_frag d x (cobar_prefix2_frag z w) =
      cobar_prefix2_frag z (cobar_suffix_frag d x w)) /\
   (!z p y w.
      cobar_suffix2_frag z (cobar_prefix_frag p y w) =
      cobar_prefix_frag p y (cobar_suffix2_frag z w))`,
  REWRITE_TAC[cobar_prefix2_frag; cobar_suffix2_frag;
    COBAR_SUFFIX_FRAG_CLAUSES; COBAR_PREFIX_FRAG_CLAUSES] THEN
  REPEAT STRIP_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `g:generator` THEN
  MP_TAC(ISPEC `g:generator` (CONJUNCT1 (cases "generator"))) THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN
  GRADED_CASES_TAC THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV
    GENERATOR_CONSTRUCTORS)) THEN
  REWRITE_TAC[COBAR_SUFFIX_FRAG_CLAUSES; COBAR_PREFIX_FRAG_CLAUSES] THEN
  TRY COND_CASES_TAC THEN
  REWRITE_TAC[COBAR_SUFFIX_FRAG_CLAUSES; COBAR_PREFIX_FRAG_CLAUSES] THEN
  REWRITE_TAC[COBAR_SUFFIX_PREFIX]);;

(* putting letters after the empty word is putting them before it *)
let COBAR_SUFFIX_NIL = prove
 (`(!d x. cobar_suffix_frag d x (frag_of (Allp [])) =
          cobar_prefix_frag d x (frag_of (Allp []))) /\
   (!z. cobar_suffix2_frag z (frag_of (Allp [])) =
        cobar_prefix2_frag z (frag_of (Allp [])))`,
  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN
    ONCE_REWRITE_TAC[CONJUNCT1 COBAR_PREFIX_FRAG_GENERATORS] THEN
    REWRITE_TAC[cobar_suffix_frag; FRAG_EXTEND_OF;
      COBAR_SUFFIX_ON_WORD; COBAR_PREFIX_FRAG_CLAUSES; APPEND];
    ALL_TAC] THEN
  GEN_TAC THEN REWRITE_TAC[cobar_prefix2_frag; cobar_suffix2_frag] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `g:generator` THEN
  MP_TAC(ISPEC `g:generator` (CONJUNCT1 (cases "generator"))) THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN
  GRADED_CASES_TAC THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV
    GENERATOR_CONSTRUCTORS)) THEN
  TRY COND_CASES_TAC THEN
  REWRITE_TAC[COBAR_SUFFIX_FRAG_CLAUSES; COBAR_PREFIX_FRAG_CLAUSES;
    APPEND]);;

(* putting letters after a word [c | t] *)
let COBAR_SUFFIX_CONS = prove
 (`(!d x p c t.
      cobar_suffix_frag d x (frag_of (Allp (CONS (Deg p c) t))) =
      cobar_prefix_frag p (frag_of c)
        (cobar_suffix_frag d x (frag_of (Allp t)))) /\
   (!z p c t.
      cobar_suffix2_frag z (frag_of (Allp (CONS (Deg p c) t))) =
      cobar_prefix_frag p (frag_of c)
        (cobar_suffix2_frag z (frag_of (Allp t))))`,
  REWRITE_TAC[GSYM(CONJUNCT1 COBAR_PREFIX_FRAG_CLAUSES);
    COBAR_SUFFIX_PREFIX; COBAR_SUFFIX_PREFIX2]);;

(* the words of [t | x] for a word t *)
let COBAR_SUFFIX_WORD_SUPPORT = prove
 (`!d x t s.
     frag_support x SUBSET s
     ==> frag_support (cobar_suffix_frag d x (frag_of (Allp t))) SUBSET
         {v | ?y. v = Allp (APPEND t [Deg d y]) /\ y IN s}`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[cobar_suffix_frag; FRAG_EXTEND_OF;
    COBAR_SUFFIX_ON_WORD] THEN
  MATCH_MP_TAC FRAG_SUPPORT_FRAG_EXTEND_SUBSET THEN
  EXISTS_TAC `s:generator->bool` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[FRAG_SUPPORT_OF; SING_SUBSET; IN_ELIM_THM] THEN
  MESON_TAC[]);;

(* [t | x] for a word t of degree e and a chain x of degree d >= 1 is a
   chain of degree e + d - 1 of words of one letter more *)
let COBAR_SUFFIX_CARRIER = prove
 (`!c d e x t.
     &1 <= d /\ x IN group_carrier (FST (complex_of c) d) /\
     complex_member (vertical_cobar c) e (Allp t)
     ==> cobar_suffix_frag d x (frag_of (Allp t)) IN
         group_carrier (FST (complex_of (vertical_cobar c))
           (e + (d - &1)))
         /\
         cobar_suffix_frag d x (frag_of (Allp t)) IN
         cobar_letters (LENGTH t + 1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o SPECL [`d:int`; `t:graded_generator list`] o
    MATCH_MP COBAR_SUFFIX_WORD_SUPPORT) THEN
  SUBGOAL_THEN
   `!v. (?y. v = Allp (APPEND t [Deg d y]) /\
             y IN {g | complex_member c d g})
        ==> complex_member (vertical_cobar c) (e + (d - &1)) v /\
            ?l. v = Allp l /\ LENGTH l = LENGTH t + 1`
  ASSUME_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[cobar_letters; IN_ELIM_THM] THEN
    CONJ_TAC THENL [ASM SET_TAC[]; ASM SET_TAC[]]] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `v:generator` THEN
  DISCH_THEN(X_CHOOSE_THEN `y:generator` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[injectivity "generator"; UNWIND_THM1;
    LENGTH_APPEND; LENGTH; ADD_CLAUSES] THEN
  UNDISCH_TAC `complex_member (vertical_cobar c) e (Allp t)` THEN
  REWRITE_TAC[VERTICAL_COBAR_MEMBER; injectivity "generator";
    UNWIND_THM1; ALL_APPEND; ALL; COBAR_WORD_DEGREE_APPEND;
    COBAR_WORD_DEGREE_CLAUSES] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(ONCE_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV ["Deg"])) THEN
  ASM_REWRITE_TAC[INT_GE; ADD1; INT_ADD_RID]);;

(* induction over the chains of the vertical cobar complex of degree m
   whose words have j letters *)
let COBAR_WORDS_INDUCTION = prove
 (`!P c m j.
     P frag_0 /\
     (!l. complex_member (vertical_cobar c) m (Allp l) /\ LENGTH l = j
          ==> P (frag_of (Allp l))) /\
     (!w1 w2. P w1 /\ P w2 ==> P (frag_sub w1 w2))
     ==> !w. w IN group_carrier (FST (complex_of (vertical_cobar c)) m)
       /\
             w IN cobar_letters j
             ==> P w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[CARRIER_COMPLEX_OF; cobar_letters; IN_ELIM_THM] THEN
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `frag_support w SUBSET
    {v | complex_member (vertical_cobar c) m v /\
         ?l. v = Allp l /\ LENGTH l = j}` MP_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SPEC_TAC(`w:generator frag`,`w:generator frag`) THEN
  MATCH_MP_TAC FRAG_INDUCTION THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[]);;

(* the clauses of COBAR_PREFIX_FRAG_CLAUSES that say that [x | w] is
   linear, without those for frag_extend *)
let COBAR_PREFIX_FRAG_LINEAR =
  end_itlist CONJ (tl(tl(tl(CONJUNCTS COBAR_PREFIX_FRAG_CLAUSES))));;

(* Lemma cobarwords (b) for d_v, on a chain x and a chain w of words of j
   letters *)
let VERTICAL_COBAR_CHAIN = prove
 (`!c d m j x w.
     valid_complex c /\ degree_one_cycles c /\ &1 <= d /\
     x IN group_carrier (FST (complex_of c) d) /\
     w IN group_carrier (FST (complex_of (vertical_cobar c)) m) /\
     w IN cobar_letters j
     ==> SND (complex_of (vertical_cobar c)) ((d - &1) + m)
           (cobar_prefix_frag d x w) =
         frag_add
           (frag_cmul (sign_power (&j + &1))
              (cobar_prefix_frag (d - &1) (SND (complex_of c) d x) w))
           (frag_cmul (sign_power (d + &1))
              (cobar_prefix_frag d x
                 (SND (complex_of (vertical_cobar c)) m w)))`,
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th -> is_comb(concl th) &&
    rand(concl th) = `cobar_letters j` ||
    can (term_match [] `w IN group_carrier (FST (complex_of
      (vertical_cobar v)) m)`) (concl th)))) THEN
  REWRITE_TAC[IMP_IMP] THEN
  SPEC_TAC(`w:generator frag`,`w:generator frag`)
  THEN MATCH_MP_TAC COBAR_WORDS_INDUCTION THEN
  REWRITE_TAC[SND_COMPLEX_OF_CLAUSES; COBAR_PREFIX_FRAG_LINEAR] THEN
  REPEAT CONJ_TAC THENL
   [CONV_TAC FRAG_MODULE;
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC VERTICAL_COBAR_DIFFERENTIAL_FRAG THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC FRAG_MODULE]);;

(* [z | 0] = 0 and [0 | z] = 0 *)
let COBAR_PREFIX2_FRAG_ZERO = prove
 (`(!z. cobar_prefix2_frag z frag_0 = frag_0) /\
   (!z. cobar_suffix2_frag z frag_0 = frag_0)`,
  REWRITE_TAC[cobar_prefix2_frag; cobar_suffix2_frag] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FRAG_EXTEND_EQ_0 THEN
  X_GEN_TAC `g:generator` THEN DISCH_TAC THEN
  MP_TAC(ISPEC `g:generator` (CONJUNCT1 (cases "generator"))) THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN
  TRY GRADED_CASES_TAC THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV
    GENERATOR_CONSTRUCTORS)) THEN
  REWRITE_TAC[COBAR_PREFIX_FRAG_CLAUSES; COBAR_SUFFIX_FRAG_CLAUSES;
    COND_ID]);;

(* [z | w] and [w | z] are linear in w *)
let COBAR_PREFIX2_FRAG_RIGHT = prove
 (`(!z w1 w2. cobar_prefix2_frag z (frag_add w1 w2) =
              frag_add (cobar_prefix2_frag z w1)
                (cobar_prefix2_frag z w2))
   /\
   (!z w1 w2. cobar_prefix2_frag z (frag_sub w1 w2) =
              frag_sub (cobar_prefix2_frag z w1)
                (cobar_prefix2_frag z w2))
   /\
   (!z w. cobar_prefix2_frag z (frag_neg w) =
          frag_neg (cobar_prefix2_frag z w)) /\
   (!z k w. cobar_prefix2_frag z (frag_cmul k w) =
            frag_cmul k (cobar_prefix2_frag z w)) /\
   (!z w1 w2. cobar_suffix2_frag z (frag_add w1 w2) =
              frag_add (cobar_suffix2_frag z w1)
                (cobar_suffix2_frag z w2))
   /\
   (!z w1 w2. cobar_suffix2_frag z (frag_sub w1 w2) =
              frag_sub (cobar_suffix2_frag z w1)
                (cobar_suffix2_frag z w2))
   /\
   (!z w. cobar_suffix2_frag z (frag_neg w) =
          frag_neg (cobar_suffix2_frag z w)) /\
   (!z k w. cobar_suffix2_frag z (frag_cmul k w) =
            frag_cmul k (cobar_suffix2_frag z w))`,
  REWRITE_TAC[cobar_prefix2_frag; cobar_suffix2_frag;
    GSYM FRAG_EXTEND_POINTWISE] THEN
  REPEAT STRIP_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `g:generator` THEN
  MP_TAC(ISPEC `g:generator` (CONJUNCT1 (cases "generator"))) THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN
  TRY GRADED_CASES_TAC THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV
    GENERATOR_CONSTRUCTORS)) THEN
  TRY COND_CASES_TAC THEN
  REWRITE_TAC[COBAR_PREFIX_FRAG_CLAUSES; COBAR_SUFFIX_FRAG_CLAUSES] THEN
  CONV_TAC FRAG_MODULE);;

(* Lemma cobarwords (b) for d_h, on a chain x and a chain w of words of j
   letters *)
let HORIZONTAL_COBAR_CHAIN = prove
 (`!clgb d m j x w.
     valid_coalgebra clgb /\ &1 <= d /\
     x IN group_carrier (FST (complex_of (coalgebra_complex clgb)) d) /\
     w IN group_carrier (FST (complex_of (vertical_cobar
       (coalgebra_complex clgb))) m) /\
     w IN cobar_letters j
     ==> map_frag (horizontal_cobar_differential
                     (vertical_cobar (coalgebra_complex clgb)) clgb)
           ((d - &1) + m) (cobar_prefix_frag d x w) =
         frag_add
           (frag_cmul (sign_power (&j + &1))
              (cobar_prefix2_frag (map_frag (coproduct clgb) d x) w))
           (cobar_prefix_frag d x
              (map_frag (horizontal_cobar_differential
                           (vertical_cobar (coalgebra_complex clgb))
                           clgb) m w))`,
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th -> is_comb(concl th) &&
    rand(concl th) = `cobar_letters j` ||
    can (term_match [] `w IN group_carrier (FST (complex_of
      (vertical_cobar v)) m)`) (concl th)))) THEN
  REWRITE_TAC[IMP_IMP] THEN
  SPEC_TAC(`w:generator frag`,`w:generator frag`)
  THEN MATCH_MP_TAC COBAR_WORDS_INDUCTION THEN
  REWRITE_TAC[MAP_FRAG_ADDITIVE; COBAR_PREFIX_FRAG_LINEAR;
    COBAR_PREFIX2_FRAG_RIGHT] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[COBAR_PREFIX2_FRAG_ZERO] THEN CONV_TAC FRAG_MODULE;
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC HORIZONTAL_COBAR_FRAG THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC FRAG_MODULE]);;

(* the clauses of COBAR_SUFFIX_FRAG_CLAUSES that say that [w | x] is
   linear, without those for frag_extend *)
let COBAR_SUFFIX_FRAG_LINEAR =
  end_itlist CONJ (tl(tl(tl(CONJUNCTS COBAR_SUFFIX_FRAG_CLAUSES))));;

(* the signs of a word of one letter more, and of a word [c | t] *)
let COBAR_SIGN_STEPS = prove
 (`(!k. sign_power (&(k + 1) + &1) = --sign_power (&k + &1)) /\
   (!p e. sign_power ((p - &1) + e) = sign_power
     (p + &1) * sign_power e)`,
  REWRITE_TAC[GSYM INT_OF_NUM_ADD; SIGN_POWER_ADD;
    SIGN_POWER_MINUS_PLUS;
    SIGN_POWER_VALUES] THEN
  REWRITE_TAC[INT_ARITH `(&k + &1) + &1 = (&k + &1) + &1:int`] THEN
  REWRITE_TAC[GSYM SIGN_POWER_ADD; SIGN_POWER_MINUS_PLUS] THEN
  REWRITE_TAC[SIGN_POWER_ADD; SIGN_POWER_VALUES] THEN INT_ARITH_TAC);;

(* Lemma cobarwords (d), bp-m8.tex: for a word w of degree e and a chain
   x of degree d >= 1, d_v [w | x] = - [d_v w | x] - (-1)^e [w | d x]
   and d_h [w | x] = - [d_h w | x] - [w | Delta x] *)
let COBAR_WORDS_SUFFIX = prove
 (`(!c d e x l.
      valid_complex c /\ degree_one_cycles c /\ &1 <= d /\
      x IN group_carrier (FST (complex_of c) d) /\
      complex_member (vertical_cobar c) e (Allp l)
      ==> SND (complex_of (vertical_cobar c)) (e + (d - &1))
            (cobar_suffix_frag d x (frag_of (Allp l))) =
          frag_sub
            (frag_neg (cobar_suffix_frag d x
               (SND (complex_of (vertical_cobar c)) e (frag_of
                 (Allp l)))))
            (frag_cmul (sign_power e)
               (cobar_suffix_frag (d - &1) (SND (complex_of c) d x)
                  (frag_of (Allp l))))) /\
   (!clgb d e x l.
      valid_coalgebra clgb /\
      degree_one_cycles (coalgebra_complex clgb) /\ &1 <= d /\
      x IN group_carrier (FST (complex_of (coalgebra_complex
        clgb)) d) /\
      complex_member (vertical_cobar (coalgebra_complex
        clgb)) e (Allp l)
      ==> map_frag (horizontal_cobar_differential
                      (vertical_cobar (coalgebra_complex clgb)) clgb)
            (e + (d - &1)) (cobar_suffix_frag d x (frag_of (Allp l))) =
          frag_sub
            (frag_neg (cobar_suffix_frag d x
               (map_frag (horizontal_cobar_differential
                            (vertical_cobar (coalgebra_complex clgb))
                            clgb) e (frag_of (Allp l)))))
            (cobar_suffix2_frag (map_frag (coproduct clgb) d x)
               (frag_of (Allp l))))`,
  let SETUP_TAC cx =
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (can (term_match []
      `complex_member v e (Allp l)`) o concl)) THEN
    SPEC_TAC(`e:int`,`e:int`) THEN
    SPEC_TAC(`l:graded_generator list`,`l:graded_generator list`) THEN
    LIST_INDUCT_TAC THENL
     [GEN_TAC THEN
      DISCH_THEN(SUBST1_TAC o MATCH_MP VERTICAL_COBAR_NIL) THEN
      SUBGOAL_THEN `!v. complex_member (vertical_cobar v)
        (&0) (Allp [])`
      ASSUME_TAC THENL
       [REWRITE_TAC[VERTICAL_COBAR_MEMBER; injectivity "generator";
          UNWIND_THM1; ALL; COBAR_WORD_DEGREE_CLAUSES];
        ALL_TAC] THEN
      REWRITE_TAC[COBAR_SUFFIX_NIL; INT_ADD_LID; COBAR_WORDS_MAPS;
        COBAR_SUFFIX_FRAG_LINEAR; SIGN_POWER_VALUES];
      ALL_TAC] THENL [ALL_TAC; ALL_TAC] THEN TRY(
    MP_TAC(ISPEC `h:graded_generator`
      (CONJUNCT1 (CONJUNCT2 (cases "generator")))) THEN
    DISCH_THEN(X_CHOOSE_THEN `p:int` (X_CHOOSE_THEN `y:generator`
      SUBST1_TAC)) THEN
    X_GEN_TAC `e:int` THEN
    DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP VERTICAL_COBAR_CONS) THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && is_var(lhs(concl th)))) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `cobar_word_degree t`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    REWRITE_TAC[COBAR_SUFFIX_CONS] THEN
    REWRITE_TAC[INT_ARITH `((p - &1) + e) + (d - &1) =
                           (p - &1) + (e + (d - &1))`] THEN
    MP_TAC(ISPECL [cx; `d:int`; `cobar_word_degree t`;
      `x:generator frag`; `t:graded_generator list`]
      COBAR_SUFFIX_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC) in
  CONJ_TAC THENL
   [SETUP_TAC `c:chain_complex` THENL
     [MP_TAC(ISPECL [`c:chain_complex`; `d:int`; `&0`;
       `x:generator frag`;
        `[]:graded_generator list`]
          VERTICAL_COBAR_DIFFERENTIAL_FRAG) THEN
      ASM_REWRITE_TAC[INT_ADD_RID] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[COBAR_WORDS_MAPS; COBAR_PREFIX_FRAG_LINEAR; LENGTH;
        INT_ADD_LID; SIGN_POWER_VALUES] THEN
      CONV_TAC FRAG_MODULE;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`c:chain_complex`; `p:int`;
      `cobar_word_degree t + (d - &1)`;
        `LENGTH (t:graded_generator list)
      + 1`; `frag_of (y:generator)`;
      `cobar_suffix_frag d x (frag_of (Allp t))`]
      VERTICAL_COBAR_CHAIN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM(CONJUNCT1 COBAR_PREFIX_FRAG_CLAUSES)] THEN
    MP_TAC(ISPECL [`c:chain_complex`; `p:int`; `cobar_word_degree t`;
      `frag_of (y:generator)`; `t:graded_generator list`]
      VERTICAL_COBAR_DIFFERENTIAL_FRAG) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[COBAR_SUFFIX_FRAG_LINEAR; COBAR_SUFFIX_PREFIX;
      COBAR_PREFIX_FRAG_LINEAR; COBAR_SIGN_STEPS] THEN
    CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  SETUP_TAC `coalgebra_complex clgb` THENL
   [MP_TAC(ISPECL [`clgb:coalgebra`; `d:int`; `&0`; `x:generator frag`;
      `[]:graded_generator list`] HORIZONTAL_COBAR_FRAG) THEN
    ASM_REWRITE_TAC[INT_ADD_RID] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[COBAR_WORDS_MAPS; COBAR_PREFIX_FRAG_LINEAR; LENGTH;
      INT_ADD_LID; SIGN_POWER_VALUES; COBAR_SUFFIX_NIL] THEN
    CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`clgb:coalgebra`; `p:int`;
    `cobar_word_degree t + (d - &1)`; `LENGTH (t:graded_generator list)
    + 1`; `frag_of (y:generator)`;
    `cobar_suffix_frag d x (frag_of (Allp t))`]
    HORIZONTAL_COBAR_CHAIN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM(CONJUNCT1 COBAR_PREFIX_FRAG_CLAUSES)] THEN
  MP_TAC(ISPECL [`clgb:coalgebra`; `p:int`; `cobar_word_degree t`;
    `frag_of (y:generator)`; `t:graded_generator list`]
    HORIZONTAL_COBAR_FRAG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[COBAR_SUFFIX_FRAG_LINEAR; COBAR_SUFFIX_PREFIX;
    COBAR_SUFFIX_PREFIX2; COBAR_PREFIX_FRAG_LINEAR; COBAR_SIGN_STEPS;
    COBAR_SUFFIX_CONS] THEN
  CONV_TAC FRAG_MODULE);;

(* d_v d_v = 0 on the words (the proof of Theorem cobar) *)
let VERTICAL_COBAR_DIFFERENTIAL_SQUARE = prove
 (`!c. valid_complex c /\ degree_one_cycles c
       ==> !l n. complex_member (vertical_cobar c) n (Allp l)
                 ==> SND (complex_of (vertical_cobar c)) (n - &1)
                       (SND (complex_of (vertical_cobar c)) n
                          (frag_of (Allp l))) = frag_0`,
  GEN_TAC THEN STRIP_TAC THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SND_COMPLEX_OF_GENERATOR;
      VERTICAL_COBAR_DIFFERENTIAL_CLAUSES; COMBINATION_ZERO;
      SND_COMPLEX_OF_CLAUSES];
    ALL_TAC] THEN
  MP_TAC(ISPEC `h:graded_generator`
    (CONJUNCT1 (CONJUNCT2 (cases "generator")))) THEN
  DISCH_THEN(X_CHOOSE_THEN `d:int` (X_CHOOSE_THEN `y:generator`
    SUBST_ALL_TAC)) THEN
  X_GEN_TAC `n:int` THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP VERTICAL_COBAR_CONS) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)))) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `cobar_word_degree t`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`c:chain_complex`; `cobar_word_degree t`;
    `t:graded_generator list`] (CONJUNCT1 COBAR_WORDS_LETTERS)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `m = cobar_word_degree t` THEN
  REWRITE_TAC[GSYM(CONJUNCT1 COBAR_PREFIX_FRAG_CLAUSES)] THEN
  MP_TAC(ISPECL [`c:chain_complex`; `d:int`; `m:int`;
    `frag_of (y:generator)`; `t:graded_generator list`]
    VERTICAL_COBAR_DIFFERENTIAL_FRAG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[SND_COMPLEX_OF_CLAUSES] THEN
  ABBREV_TAC `x = SND (complex_of c) d (frag_of y)` THEN
  ABBREV_TAC `w = SND (complex_of (vertical_cobar c)) m
    (frag_of (Allp t))` THEN
  SUBGOAL_THEN
   `x IN group_carrier (FST (complex_of c) (d - &1)) /\
    w IN group_carrier (FST (complex_of (vertical_cobar c)) (m - &1)) /\
    SND (complex_of c) (d - &1) x = frag_0 /\
    (d = &1 ==> x = frag_0)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["x"; "w"] THEN
    REWRITE_TAC[SND_COMPLEX_OF_GENERATOR] THEN REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[COMBINATION_IN_CARRIER; VALID_COMPLEX_DIFFERENTIAL];
      MATCH_MP_TAC COMBINATION_IN_CARRIER THEN
      MATCH_MP_TAC(MATCH_MP VERTICAL_COBAR_DIFFERENTIAL_VALID
        (ASSUME `valid_complex c /\ degree_one_cycles c`)) THEN
      ASM_REWRITE_TAC[];
      ASM_MESON_TAC[VALID_COMPLEX_DIFFERENTIAL];
      ASM_MESON_TAC[degree_one_cycles]];
    ALL_TAC] THEN
  (* the first term: d_v [d y | t] = (-1)^d [d y | d_v t] *)
  SUBGOAL_THEN
   `SND (complex_of (vertical_cobar c)) (((d - &1) + m) - &1)
      (cobar_prefix_frag (d - &1) x (frag_of (Allp t))) =
    frag_cmul (sign_power d) (cobar_prefix_frag (d - &1) x w)`
  SUBST1_TAC THENL
   [ASM_CASES_TAC `d = &1` THENL
     [ASM_SIMP_TAC[COBAR_PREFIX_FRAG_CLAUSES;
       SND_COMPLEX_OF_CLAUSES] THEN
      CONV_TAC FRAG_MODULE;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`c:chain_complex`; `d - &1`; `m:int`;
      `x:generator frag`; `t:graded_generator list`]
      VERTICAL_COBAR_DIFFERENTIAL_FRAG) THEN
    ASM_REWRITE_TAC[INT_ARITH `((d - &1) - &1) + m = ((d - &1)
      + m) - &1`;
      INT_ARITH `(d - &1) + &1 = d`] THEN
    ANTS_TAC THENL [ASM_INT_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[COBAR_PREFIX_FRAG_CLAUSES] THEN
      CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  (* the second term: d_v [y | d_v t] = eta_t [d y | d_v t] *)
  MP_TAC(ISPECL [`c:chain_complex`; `d:int`; `m - &1`;
    `LENGTH (t:graded_generator list)`; `frag_of (y:generator)`;
    `w:generator frag`] VERTICAL_COBAR_CHAIN) THEN
  ASM_REWRITE_TAC[INT_ARITH `(d - &1) + m - &1 = ((d - &1) + m) - &1`]
  THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[COBAR_PREFIX_FRAG_CLAUSES] THEN
  SUBST1_TAC(SPEC `d:int` SIGN_POWER_PREDECESSOR) THEN
  CONV_TAC FRAG_MODULE);;

(* ------------------------------------------------------------------------- *)
(* Theorem "VALID_COBAR".                                                    *)
(* ------------------------------------------------------------------------- *)

(* Theorem cobar, bp-m8.tex (first part): the vertical cobar complex of
   a valid complex without differential in degree 1 is valid *)
let VALID_VERTICAL_COBAR = prove
 (`!c. valid_complex c /\ degree_one_cycles c
       ==> valid_complex (vertical_cobar c)`,
  GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[VALID_COMPLEX_DIFFERENTIAL] THEN
  CONJ_TAC THEN MAP_EVERY X_GEN_TAC [`n:int`; `g:generator`] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `l:graded_generator list`
    (SUBST_ALL_TAC o CONJUNCT1) o
      REWRITE_RULE[VERTICAL_COBAR_MEMBER]) THENL
   [ASM_MESON_TAC[VERTICAL_COBAR_DIFFERENTIAL_VALID];
    REWRITE_TAC[GSYM(CONJUNCT1 SND_COMPLEX_OF_GENERATOR)] THEN
    ASM_MESON_TAC[VERTICAL_COBAR_DIFFERENTIAL_SQUARE]]);;

(* prove !u v. L u v = R u v for L and R additive in u and in v, by
   induction on u and on v, with the linearity rules ths; the case of
   two generators is left *)
let BILINEAR_INDUCT_TAC ths =
  MATCH_MP_TAC FRAG_INDUCTION_UNIV THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC ths THEN CONV_TAC FRAG_MODULE;
    GEN_TAC THEN MATCH_MP_TAC FRAG_INDUCTION_UNIV THEN REPEAT CONJ_TAC
    THENL
     [REWRITE_TAC ths THEN CONV_TAC FRAG_MODULE;
      ALL_TAC;
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC ths THEN
      CONV_TAC FRAG_MODULE];
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC ths THEN
    CONV_TAC FRAG_MODULE];;

(* [z | w] for a tensor u (x) v of chains of degrees p and q *)
let COBAR_PREFIX2_TENSOR = prove
 (`!p q u v w.
     cobar_prefix2_frag (tensor_frag p q u v) w =
     if &1 <= p /\ &1 <= q
     then cobar_prefix_frag p u (cobar_prefix_frag q v w)
     else frag_0`,
  REPEAT GEN_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`v:generator frag`,`v:generator frag`) THEN
  SPEC_TAC(`u:generator frag`,`u:generator frag`) THEN
  BILINEAR_INDUCT_TAC [TENSOR_FRAG_CLAUSES; COBAR_PREFIX2_FRAG_LINEAR;
    COBAR_PREFIX_FRAG_LINEAR] THEN
  REWRITE_TAC[TENSOR_FRAG_CLAUSES; cobar_prefix2_frag;
    FRAG_EXTEND_OF] THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV
    GENERATOR_CONSTRUCTORS)) THEN
  ASM_REWRITE_TAC[]);;

(* tensor_assoc_frag is additive *)
let TENSOR_ASSOC_FRAG_LINEAR = prove
 (`tensor_assoc_frag frag_0 = frag_0 /\
   (!x y. tensor_assoc_frag (frag_sub x y) =
          frag_sub (tensor_assoc_frag x) (tensor_assoc_frag y))`,
  REWRITE_TAC[tensor_assoc_frag; FRAG_EXTEND_0; FRAG_EXTEND_SUB]);;

(* the additive map that sends a (x) z, for a of degree r >= 1, to
   [a | [z | w]] (so a' (x) (b' (x) c') to [a' | b' | c' | w] when the
   three degrees are at least 1, the map of the proof of Theorem cobar),
   on u (x) y, and on the reassociated (y (x) v) *)
let COBAR_TRIPLE_TENSOR = prove
 (`(!r s u y w.
      frag_extend (\g. match g with
                         Tnpr (Deg r a) (Deg s z) ->
                           if &1 <= r
                           then cobar_prefix_frag r (frag_of a)
                                  (cobar_prefix2_frag (frag_of z) w)
                           else frag_0
                       | _ -> frag_0) (tensor_frag r s u y) =
      if &1 <= r then cobar_prefix_frag r u (cobar_prefix2_frag y w)
      else frag_0) /\
   (!p q y v w.
      frag_extend (\g. match g with
                         Tnpr (Deg r a) (Deg s z) ->
                           if &1 <= r
                           then cobar_prefix_frag r (frag_of a)
                                  (cobar_prefix2_frag (frag_of z) w)
                           else frag_0
                       | _ -> frag_0)
        (tensor_assoc_frag (tensor_frag p q y v)) =
      if &1 <= q then cobar_prefix2_frag y (cobar_prefix_frag q v w)
      else frag_0)`,
  CONJ_TAC THEN REPEAT GEN_TAC THENL
   [COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`y:generator frag`,`y:generator frag`) THEN
    SPEC_TAC(`u:generator frag`,`u:generator frag`) THEN
    BILINEAR_INDUCT_TAC [TENSOR_FRAG_CLAUSES; COBAR_PREFIX2_FRAG_LINEAR;
      COBAR_PREFIX_FRAG_LINEAR; FRAG_EXTEND_0; FRAG_EXTEND_SUB;
      COBAR_PREFIX2_FRAG_RIGHT; COBAR_PREFIX2_FRAG_ZERO] THEN
    REWRITE_TAC[TENSOR_FRAG_CLAUSES; FRAG_EXTEND_OF] THEN
    CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV
      GENERATOR_CONSTRUCTORS)) THEN
    ASM_REWRITE_TAC[];
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`v:generator frag`,`v:generator frag`) THEN
    SPEC_TAC(`y:generator frag`,`y:generator frag`) THEN
    BILINEAR_INDUCT_TAC [TENSOR_FRAG_CLAUSES; COBAR_PREFIX2_FRAG_LINEAR;
      COBAR_PREFIX_FRAG_LINEAR; FRAG_EXTEND_0; FRAG_EXTEND_SUB;
      COBAR_PREFIX2_FRAG_RIGHT; COBAR_PREFIX2_FRAG_ZERO;
      TENSOR_ASSOC_FRAG_LINEAR] THEN
    REWRITE_TAC[TENSOR_FRAG_CLAUSES; FRAG_EXTEND_OF; tensor_assoc_frag;
      cobar_prefix2_frag] THEN
    X_GEN_TAC `g:generator` THEN
    MP_TAC(ISPEC `a:generator` (CONJUNCT1 (cases "generator"))) THEN
    STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN
    TRY GRADED_CASES_TAC THEN
    CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV
      GENERATOR_CONSTRUCTORS)) THEN
    REWRITE_TAC[FRAG_EXTEND_0; FRAG_EXTEND_OF] THEN
    CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV
      GENERATOR_CONSTRUCTORS)) THEN
    REWRITE_TAC[FRAG_EXTEND_OF] THEN
    CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV
      GENERATOR_CONSTRUCTORS)) THEN
    ASM_CASES_TAC `&1 <= a0'` THEN ASM_CASES_TAC `&1 <= a0` THEN
    ASM_REWRITE_TAC[COBAR_PREFIX_FRAG_LINEAR]]);;

(* [z | w] = 0 for a chain z of a tensor product of degree at most 1:
   its terms have a factor of degree at most 0 *)
let COBAR_PREFIX2_LOW = prove
 (`!c d p y w.
     y IN group_carrier (FST (complex_of (tensor_product c d)) p) /\
     p <= &1
     ==> cobar_prefix2_frag y w = frag_0`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  SPEC_TAC(`y:generator frag`,`y:generator frag`) THEN
  MATCH_MP_TAC TENSOR_CARRIER_INDUCT THEN
  REWRITE_TAC[COBAR_PREFIX2_FRAG_LINEAR; COBAR_PREFIX2_TENSOR] THEN
  CONJ_TAC THENL [SIMP_TAC[] THEN CONV_TAC FRAG_MODULE; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
  ASM_INT_ARITH_TAC);;

(* [x | w] for chains x of c of degree d >= 1 and w of the vertical
   cobar complex of degree m is a chain of degree (d - 1) + m *)
let COBAR_PREFIX_CARRIER = prove
 (`!c d m x w.
     &1 <= d /\ x IN group_carrier (FST (complex_of c) d) /\
     w IN group_carrier (FST (complex_of (vertical_cobar c)) m)
     ==> cobar_prefix_frag d x w IN
         group_carrier (FST (complex_of (vertical_cobar c))
           ((d - &1) + m))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`d:int`; `x:generator frag`; `w:generator frag`;
    `{g | complex_member c d g}`;
    `{g | complex_member (vertical_cobar c) m g}`]
    COBAR_PREFIX_FRAG_SUPPORT) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(SET_RULE
   `t SUBSET u ==> s SUBSET t ==> s SUBSET (u:generator->bool)`) THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `complex_member (vertical_cobar c) m (Allp ws)` THEN
  REWRITE_TAC[VERTICAL_COBAR_MEMBER; injectivity "generator";
    UNWIND_THM1; ALL; COBAR_WORD_DEGREE_CLAUSES] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(ONCE_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV ["Deg"])) THEN
  ASM_REWRITE_TAC[INT_GE]);;

(* the maps Delta (x) 1 and 1 (x) Delta of the coassociativity on a
   tensor u (x) v of chains *)
let COPRODUCT_TENSOR_MAPS = prove
 (`!clgb n p q u v.
     valid_coalgebra clgb /\
     u IN group_carrier (FST (complex_of (coalgebra_complex clgb)) p) /\
     v IN group_carrier (FST (complex_of (coalgebra_complex clgb)) q)
     ==> map_frag (tensor_maps
                     (tensor_product (coalgebra_complex clgb)
                        (coalgebra_complex clgb))
                     (tensor_product (tensor_product
                        (coalgebra_complex clgb)
                        (coalgebra_complex clgb))
                        (coalgebra_complex clgb))
                     (coproduct clgb)
                     (identity_map (coalgebra_complex clgb))) n
           (tensor_frag p q u v) =
         tensor_frag p q (map_frag (coproduct clgb) p u) v /\
         map_frag (tensor_maps
                     (tensor_product (coalgebra_complex clgb)
                        (coalgebra_complex clgb))
                     (tensor_product (coalgebra_complex clgb)
                        (tensor_product (coalgebra_complex clgb)
                           (coalgebra_complex clgb)))
                     (identity_map (coalgebra_complex clgb))
                     (coproduct clgb)) n
           (tensor_frag p q u v) =
         tensor_frag p q u (map_frag (coproduct clgb) q v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP VALID_COALGEBRA_FACTS) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[valid_chain_map]) THEN
  CONJ_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) TENSOR_MAPS_FRAG o lhand o snd)
  THEN ASM_REWRITE_TAC[VALID_IDENTITY_MAP; MAP_FRAG_IDENTITY_MAP] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[INT_MUL_LZERO; INT_ADD_RID; SIGN_POWER_VALUES] THEN
  CONV_TAC FRAG_MODULE);;

(* the proof of Theorem cobar, d_h d_h = 0: for a chain z of c (x) c of
   degree d and a word t, d_h [z | t] = - eta_t Phi ((Delta (x) 1) z) +
   eta_t Phi ((1 (x) Delta) z) + [z | d_h t], where Phi sends a' (x) (b'
   (x) c') to [a' | b' | c' | t] when the three degrees are at least 1
   (so on a term a (x) b of the reduced part of z, d_h [a | b | t] = -
   eta_t [Delta a | b | t] + eta_t [a | Delta b | t] + [a | b | d_h t]) *)
let HORIZONTAL_COBAR_PREFIX2 = prove
 (`!clgb d m z t.
     valid_coalgebra clgb /\
     z IN group_carrier (FST (complex_of (tensor_product
       (coalgebra_complex clgb) (coalgebra_complex clgb))) d) /\
     complex_member (vertical_cobar (coalgebra_complex clgb)) m (Allp t)
     ==> map_frag (horizontal_cobar_differential
                     (vertical_cobar (coalgebra_complex clgb)) clgb)
           ((d - &2) + m) (cobar_prefix2_frag z (frag_of (Allp t))) =
         frag_add
           (frag_cmul (--sign_power (&(LENGTH t) + &1))
              (frag_extend (\g. match g with
                                  Tnpr (Deg r a) (Deg s y) ->
                                    if &1 <= r
                                    then cobar_prefix_frag r (frag_of a)
                                           (cobar_prefix2_frag
                                             (frag_of y)
                                              (frag_of (Allp t)))
                                    else frag_0
                                | _ -> frag_0)
                 (tensor_assoc_frag
                    (map_frag (tensor_maps
                       (tensor_product (coalgebra_complex clgb)
                          (coalgebra_complex clgb))
                       (tensor_product (tensor_product
                          (coalgebra_complex clgb)
                          (coalgebra_complex clgb))
                          (coalgebra_complex clgb))
                       (coproduct clgb)
                       (identity_map (coalgebra_complex clgb))) d z))))
           (frag_add
              (frag_cmul (sign_power (&(LENGTH t) + &1))
                 (frag_extend (\g. match g with
                                     Tnpr (Deg r a) (Deg s y) ->
                                       if &1 <= r
                                       then cobar_prefix_frag r
                                         (frag_of a)
                                              (cobar_prefix2_frag
                                                 (frag_of y)
                                                 (frag_of (Allp t)))
                                       else frag_0
                                   | _ -> frag_0)
                    (map_frag (tensor_maps
                       (tensor_product (coalgebra_complex clgb)
                          (coalgebra_complex clgb))
                       (tensor_product (coalgebra_complex clgb)
                          (tensor_product (coalgebra_complex clgb)
                             (coalgebra_complex clgb)))
                       (identity_map (coalgebra_complex clgb))
                       (coproduct clgb)) d z)))
              (cobar_prefix2_frag z
                 (map_frag (horizontal_cobar_differential
                              (vertical_cobar (coalgebra_complex clgb))
                              clgb) m (frag_of (Allp t)))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC
    ASSUME_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP VALID_COALGEBRA_FACTS) THEN
  SPEC_TAC(`z:generator frag`,`z:generator frag`) THEN
  MATCH_MP_TAC TENSOR_CARRIER_INDUCT THEN
  REWRITE_TAC[MAP_FRAG_ADDITIVE; COBAR_PREFIX2_FRAG_LINEAR;
    TENSOR_ASSOC_FRAG_LINEAR; FRAG_EXTEND_0; FRAG_EXTEND_SUB] THEN
  REWRITE_TAC[MAP_FRAG_ADDITIVE] THEN
  REPEAT CONJ_TAC THENL
   [CONV_TAC FRAG_MODULE;
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`p:int`; `q:int`; `u:generator frag`;
    `v:generator frag`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`clgb:coalgebra`; `d:int`; `p:int`; `q:int`;
    `u:generator frag`; `v:generator frag`] COPRODUCT_TENSOR_MAPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[COBAR_TRIPLE_TENSOR; COBAR_PREFIX2_TENSOR] THEN
  SUBGOAL_THEN
   `frag_of (Allp t) IN group_carrier (FST (complex_of (vertical_cobar
      (coalgebra_complex clgb))) m)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM; FRAG_SUPPORT_OF;
      SING_SUBSET];
    ALL_TAC] THEN
  ASM_CASES_TAC `&1 <= p /\ &1 <= q` THEN ASM_REWRITE_TAC[] THENL
   [ALL_TAC;
    FIRST_X_ASSUM(DISJ_CASES_TAC o REWRITE_RULE[DE_MORGAN_THM]) THEN
    ASM_REWRITE_TAC[] THENL
     [MP_TAC(ISPECL [`coalgebra_complex clgb`; `coalgebra_complex clgb`;
        `p:int`; `map_frag (coproduct clgb) p u`;
        `cobar_prefix_frag q v (frag_of (Allp t))`] COBAR_PREFIX2_LOW);
      MP_TAC(ISPECL [`coalgebra_complex clgb`; `coalgebra_complex clgb`;
        `q:int`; `map_frag (coproduct clgb) q v`;
        `frag_of (Allp t)`] COBAR_PREFIX2_LOW)] THEN
    ASM_SIMP_TAC[] THEN
    (ANTS_TAC THENL [ASM_INT_ARITH_TAC; DISCH_THEN SUBST1_TAC]) THEN
    REWRITE_TAC[COND_ID; COBAR_PREFIX_FRAG_LINEAR; MAP_FRAG_ADDITIVE;
      COBAR_PREFIX2_FRAG_ZERO] THEN
    CONV_TAC FRAG_MODULE] THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `(d - &2) + m = (p - &1) + ((q - &1) + m)` SUBST1_TAC
  THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`clgb:coalgebra`; `p:int`; `(q - &1) + m`;
    `LENGTH (t:graded_generator list) + 1`; `u:generator frag`;
    `cobar_prefix_frag q v (frag_of (Allp t))`]
    HORIZONTAL_COBAR_CHAIN) THEN
  ASM_SIMP_TAC[COBAR_PREFIX_CARRIER; COBAR_LETTERS_CLOSED] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`clgb:coalgebra`; `q:int`; `m:int`;
    `v:generator frag`; `t:graded_generator list`]
    HORIZONTAL_COBAR_FRAG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[COBAR_PREFIX_FRAG_LINEAR; COBAR_SIGN_STEPS] THEN
  CONV_TAC FRAG_MODULE);;

(* d_h is a valid map of degree -1 on the vertical cobar complex *)
let HORIZONTAL_COBAR_MAP = prove
 (`!clgb. valid_coalgebra clgb
          ==> valid_map (horizontal_cobar_differential
                           (vertical_cobar (coalgebra_complex clgb))
                           clgb)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `clgb:coalgebra` HORIZONTAL_COBAR_VALID) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[horizontal_cobar_differential; LET_DEF; LET_END_DEF] THEN
  DISCH_TAC THEN MATCH_MP_TAC VALID_MAP_ON_GENERATORS THEN
  MAP_EVERY X_GEN_TAC [`n:int`; `g:generator`] THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `l:graded_generator list`
    (SUBST_ALL_TAC o CONJUNCT1) o
      REWRITE_RULE[VERTICAL_COBAR_MEMBER]) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`l:graded_generator list`;
    `n:int`]) THEN
  ASM_REWRITE_TAC[map_on_generators; APPLY_MAP_ACTION;
    INT_ARITH `n + -- &1 = n - &1`] THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV ["Allp"])) THEN
  REWRITE_TAC[]);;

(* abbreviate the frag_extend f c subterms of the goal by variables, one
   for alpha-equivalent ones, so that FRAG_MODULE sees them as the same
   atom (it does not identify alpha-equivalent atoms) *)
let FRAG_EXTEND_ABBREV_TAC =
  W(fun (_,w) ->
    let ts = find_terms (fun t -> try
      fst(dest_const(fst(strip_comb t))) = "frag_extend" &&
      length(snd(strip_comb t)) = 2 with Failure _ -> false) w in
    let reps = itlist (fun t acc -> if exists (aconv t) acc then acc
      else t::acc) ts [] in
    MAP_EVERY (fun t -> ABBREV_TAC (mk_eq(genvar(type_of t),
      t))) reps);;

(* d_h d_h = 0 on the words (the proof of Theorem cobar) *)
let HORIZONTAL_COBAR_SQUARE = prove
 (`!clgb. valid_coalgebra clgb /\
          degree_one_cycles (coalgebra_complex clgb)
          ==> !l n. complex_member (vertical_cobar
                      (coalgebra_complex clgb)) n (Allp l)
                    ==> map_frag (horizontal_cobar_differential
                                    (vertical_cobar
                                      (coalgebra_complex clgb)) clgb)
                          (n - &1)
                          (map_frag (horizontal_cobar_differential
                                       (vertical_cobar
                                         (coalgebra_complex clgb))
                                       clgb) n (frag_of (Allp l))) =
                        frag_0`,
  GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP VALID_COALGEBRA_FACTS) THEN
  MP_TAC(SPEC `clgb:coalgebra` HORIZONTAL_COBAR_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[map_frag; FRAG_EXTEND_OF; HORIZONTAL_COBAR_CLAUSES;
      COMBINATION_ZERO; FRAG_EXTEND_0];
    ALL_TAC] THEN
  MP_TAC(ISPEC `h:graded_generator`
    (CONJUNCT1 (CONJUNCT2 (cases "generator")))) THEN
  DISCH_THEN(X_CHOOSE_THEN `d:int` (X_CHOOSE_THEN `y:generator`
    SUBST_ALL_TAC)) THEN
  X_GEN_TAC `n:int` THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP VERTICAL_COBAR_CONS) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)))) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `cobar_word_degree t`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`clgb:coalgebra`; `cobar_word_degree t`;
    `t:graded_generator list`]
    (CONJUNCT1(CONJUNCT2 COBAR_WORDS_LETTERS))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `m = cobar_word_degree t` THEN
  REWRITE_TAC[GSYM(CONJUNCT1 COBAR_PREFIX_FRAG_CLAUSES)] THEN
  MP_TAC(ISPECL [`clgb:coalgebra`; `d:int`; `m:int`;
    `frag_of (y:generator)`; `t:graded_generator list`]
    HORIZONTAL_COBAR_FRAG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[MAP_FRAG_ADDITIVE; MAP_FRAG_CMUL] THEN
  MP_TAC(ISPECL [`clgb:coalgebra`; `d:int`; `m:int`;
    `map_frag (coproduct clgb) d (frag_of y)`;
      `t:graded_generator list`]
    HORIZONTAL_COBAR_PREFIX2) THEN
  ASM_SIMP_TAC[INT_ARITH `(d - &2) + m = ((d - &1) + m) - &1`] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `map_frag (horizontal_cobar_differential
      (vertical_cobar (coalgebra_complex clgb)) clgb) m
      (frag_of (Allp t)) IN
    group_carrier (FST (complex_of (vertical_cobar
      (coalgebra_complex clgb))) (m - &1))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`horizontal_cobar_differential
      (vertical_cobar (coalgebra_complex clgb)) clgb`; `m:int`;
      `frag_of (Allp t)`] MAP_FRAG_IN_CARRIER) THEN
    ASM_REWRITE_TAC[HORIZONTAL_COBAR_CLAUSES; CARRIER_COMPLEX_OF;
      IN_ELIM_THM; FRAG_SUPPORT_OF; SING_SUBSET;
      INT_ARITH `m + -- &1 = m - &1`];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`clgb:coalgebra`; `d:int`; `m - &1`;
    `LENGTH (t:graded_generator list) + 1`; `frag_of (y:generator)`;
    `map_frag (horizontal_cobar_differential
      (vertical_cobar (coalgebra_complex clgb)) clgb) m
      (frag_of (Allp t))`] HORIZONTAL_COBAR_CHAIN) THEN
  ASM_REWRITE_TAC[INT_ARITH `(d - &1) + m - &1 = ((d - &1) + m) - &1`]
  THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`d:int`; `frag_of (y:generator)`] o
    check (fun th -> can (find_term (fun t -> t = `tensor_assoc_frag`))
      (concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[COBAR_PREFIX_FRAG_LINEAR; COBAR_SIGN_STEPS] THEN
  FRAG_EXTEND_ABBREV_TAC THEN
  CONV_TAC FRAG_MODULE);;

(* the proof of Theorem cobar, d_v d_h + d_h d_v = 0: for a chain z of
   c (x) c of degree d and a word t, d_v [z | t] = - eta_t [D z | t] +
   (-1)^d [z | d_v t], with D the differential of c (x) c (so on a term
   a (x) b of the reduced part of z, eta_t d_v [a | b | t] = - [d a | b
   | t] + eps_a [a | d b | t] + eta_t eps_a eps_b [a | b | d_v t]) *)
let VERTICAL_COBAR_PREFIX2 = prove
 (`!c d m z t.
     valid_complex c /\ degree_one_cycles c /\
     z IN group_carrier (FST (complex_of (tensor_product c c)) d) /\
     complex_member (vertical_cobar c) m (Allp t)
     ==> SND (complex_of (vertical_cobar c)) ((d - &2) + m)
           (cobar_prefix2_frag z (frag_of (Allp t))) =
         frag_add
           (frag_cmul (--sign_power (&(LENGTH t) + &1))
              (cobar_prefix2_frag (SND (complex_of
                (tensor_product c c)) d
                 z) (frag_of (Allp t))))
           (frag_cmul (sign_power d)
              (cobar_prefix2_frag z
                 (SND (complex_of (vertical_cobar c)) m
                    (frag_of (Allp t)))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC))) THEN
  SPEC_TAC(`z:generator frag`,`z:generator frag`) THEN
  MATCH_MP_TAC TENSOR_CARRIER_INDUCT THEN
  REWRITE_TAC[SND_COMPLEX_OF_CLAUSES; COBAR_PREFIX2_FRAG_LINEAR] THEN
  REWRITE_TAC[SND_COMPLEX_OF_CLAUSES] THEN
  REPEAT CONJ_TAC THENL
   [CONV_TAC FRAG_MODULE;
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`p:int`; `q:int`; `u:generator frag`;
    `v:generator frag`] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  ASM_SIMP_TAC[TENSOR_PRODUCT_DIFFERENTIAL] THEN
  REWRITE_TAC[COBAR_PREFIX2_FRAG_LINEAR; COBAR_PREFIX2_TENSOR] THEN
  SUBGOAL_THEN
   `frag_of (Allp t) IN group_carrier (FST (complex_of (vertical_cobar
      c)) m)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM; FRAG_SUPPORT_OF;
      SING_SUBSET];
    ALL_TAC] THEN
  ASM_CASES_TAC `&1 <= p /\ &1 <= q` THENL
   [ALL_TAC;
    SUBGOAL_THEN `~(&1 <= p - &1 /\ &1 <= q) /\ ~(&1 <= p
      /\ &1 <= q - &1)`
    STRIP_ASSUME_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[SND_COMPLEX_OF_CLAUSES] THEN
      CONV_TAC FRAG_MODULE] THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `((p + q) - &2) + m = (p - &1) + ((q - &1) + m)`
  SUBST1_TAC THENL [INT_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`c:chain_complex`; `p:int`; `(q - &1) + m`;
    `LENGTH (t:graded_generator list) + 1`; `u:generator frag`;
    `cobar_prefix_frag q v (frag_of (Allp t))`]
    VERTICAL_COBAR_CHAIN) THEN
  ASM_SIMP_TAC[COBAR_PREFIX_CARRIER; COBAR_LETTERS_CLOSED] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`c:chain_complex`; `q:int`; `m:int`;
    `v:generator frag`; `t:graded_generator list`]
    VERTICAL_COBAR_DIFFERENTIAL_FRAG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[COBAR_PREFIX_FRAG_LINEAR; COBAR_SIGN_STEPS;
    SIGN_POWER_ADD; SIGN_POWER_VALUES] THEN
  ASM_CASES_TAC `&1 <= p - &1` THEN ASM_CASES_TAC `&1 <= q - &1` THEN
  ASM_REWRITE_TAC[] THEN
  TRY(SUBGOAL_THEN `p = &1` SUBST_ALL_TAC THENL
       [ASM_INT_ARITH_TAC; ALL_TAC]) THEN
  TRY(SUBGOAL_THEN `q = &1` SUBST_ALL_TAC THENL
       [ASM_INT_ARITH_TAC; ALL_TAC]) THEN
  ASM_SIMP_TAC[DEGREE_ONE_CYCLES_CARRIER; COBAR_PREFIX_FRAG_LINEAR] THEN
  CONV_TAC FRAG_MODULE);;

(* d_v d_h + d_h d_v = 0 on the words (the proof of Theorem cobar) *)
let COBAR_DIFFERENTIALS_ANTICOMMUTE = prove
 (`!clgb. valid_coalgebra clgb /\
          degree_one_cycles (coalgebra_complex clgb)
          ==> !l n. complex_member (vertical_cobar
                      (coalgebra_complex clgb)) n (Allp l)
                    ==> frag_add
                          (SND (complex_of (vertical_cobar
                             (coalgebra_complex clgb))) (n - &1)
                             (map_frag (horizontal_cobar_differential
                                          (vertical_cobar
                                            (coalgebra_complex clgb))
                                          clgb) n (frag_of (Allp l))))
                          (map_frag (horizontal_cobar_differential
                                       (vertical_cobar
                                         (coalgebra_complex clgb)) clgb)
                             (n - &1)
                             (SND (complex_of (vertical_cobar
                                (coalgebra_complex clgb))) n
                                (frag_of (Allp l)))) =
                        frag_0`,
  GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP VALID_COALGEBRA_FACTS) THEN
  MP_TAC(SPEC `clgb:coalgebra` HORIZONTAL_COBAR_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `a = coalgebra_complex clgb` THEN
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[map_frag; FRAG_EXTEND_OF; HORIZONTAL_COBAR_CLAUSES;
      SND_COMPLEX_OF_GENERATOR; VERTICAL_COBAR_DIFFERENTIAL_CLAUSES;
      COMBINATION_ZERO; FRAG_EXTEND_0; SND_COMPLEX_OF_CLAUSES] THEN
    CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  MP_TAC(ISPEC `h:graded_generator`
    (CONJUNCT1 (CONJUNCT2 (cases "generator")))) THEN
  DISCH_THEN(X_CHOOSE_THEN `d:int` (X_CHOOSE_THEN `y:generator`
    SUBST_ALL_TAC)) THEN
  X_GEN_TAC `n:int` THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP VERTICAL_COBAR_CONS) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)))) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `cobar_word_degree t`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`clgb:coalgebra`; `cobar_word_degree t`;
    `t:graded_generator list`]
    (CONJUNCT1(CONJUNCT2 COBAR_WORDS_LETTERS))) THEN
  MP_TAC(ISPECL [`a:chain_complex`; `cobar_word_degree t`;
    `t:graded_generator list`] (CONJUNCT1 COBAR_WORDS_LETTERS)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  ABBREV_TAC `m = cobar_word_degree t` THEN
  (* the carriers *)
  SUBGOAL_THEN
   `frag_of (Allp t) IN
      group_carrier (FST (complex_of (vertical_cobar a)) m) /\
    SND (complex_of (vertical_cobar a)) m (frag_of (Allp t)) IN
      group_carrier (FST (complex_of (vertical_cobar a)) (m - &1)) /\
    map_frag (horizontal_cobar_differential (vertical_cobar a) clgb) m
      (frag_of (Allp t)) IN
      group_carrier (FST (complex_of (vertical_cobar a)) (m - &1)) /\
    SND (complex_of a) d (frag_of y) IN
      group_carrier (FST (complex_of a) (d - &1)) /\
    map_frag (coproduct clgb) d (frag_of y) IN
      group_carrier (FST (complex_of (tensor_product a a)) d)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN
    ASM_REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM; FRAG_SUPPORT_OF;
      SING_SUBSET] THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`vertical_cobar a`; `m:int`; `frag_of (Allp t)`]
        DIFFERENTIAL_IN_CARRIER);
      MP_TAC(ISPECL [`horizontal_cobar_differential (vertical_cobar a)
        clgb`; `m:int`; `frag_of (Allp t)`] MAP_FRAG_IN_CARRIER);
      MP_TAC(ISPECL [`a:chain_complex`; `d:int`;
        `frag_of (y:generator)`]
        DIFFERENTIAL_IN_CARRIER)] THEN
    ASM_SIMP_TAC[VALID_VERTICAL_COBAR; HORIZONTAL_COBAR_CLAUSES;
      CARRIER_COMPLEX_OF; IN_ELIM_THM; FRAG_SUPPORT_OF; SING_SUBSET;
      INT_ARITH `m + -- &1 = m - &1`];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM(CONJUNCT1 COBAR_PREFIX_FRAG_CLAUSES)] THEN
  MP_TAC(ISPECL [`clgb:coalgebra`; `d:int`; `m:int`;
    `frag_of (y:generator)`; `t:graded_generator list`]
    HORIZONTAL_COBAR_FRAG) THEN
  MP_TAC(ISPECL [`a:chain_complex`; `d:int`; `m:int`;
    `frag_of (y:generator)`; `t:graded_generator list`]
    VERTICAL_COBAR_DIFFERENTIAL_FRAG) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  REWRITE_TAC[SND_COMPLEX_OF_CLAUSES; MAP_FRAG_ADDITIVE;
    MAP_FRAG_CMUL] THEN
  (* d_v [Delta y | t] *)
  MP_TAC(ISPECL [`a:chain_complex`; `d:int`; `m:int`;
    `map_frag (coproduct clgb) d (frag_of y)`;
      `t:graded_generator list`]
    VERTICAL_COBAR_PREFIX2) THEN
  ASM_REWRITE_TAC[INT_ARITH `(d - &2) + m = ((d - &1) + m) - &1`] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `SND (complex_of (tensor_product a a)) d
      (map_frag (coproduct clgb) d (frag_of y)) =
    map_frag (coproduct clgb) (d - &1) (SND (complex_of a) d
      (frag_of y))`
  SUBST1_TAC THENL
   [UNDISCH_TAC `valid_chain_map (coproduct clgb)` THEN
    REWRITE_TAC[VALID_CHAIN_MAP_ALT] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* d_v [y | d_h t] *)
  MP_TAC(ISPECL [`a:chain_complex`; `d:int`; `m - &1`;
    `LENGTH (t:graded_generator list) + 1`; `frag_of (y:generator)`;
    `map_frag (horizontal_cobar_differential (vertical_cobar a) clgb) m
      (frag_of (Allp t))`] VERTICAL_COBAR_CHAIN) THEN
  ASM_REWRITE_TAC[INT_ARITH `(d - &1) + m - &1 = ((d - &1) + m) - &1`]
  THEN DISCH_THEN SUBST1_TAC THEN
  (* d_h [y | d_v t] *)
  MP_TAC(ISPECL [`clgb:coalgebra`; `d:int`; `m - &1`;
    `LENGTH (t:graded_generator list)`; `frag_of (y:generator)`;
    `SND (complex_of (vertical_cobar a)) m (frag_of (Allp t))`]
    HORIZONTAL_COBAR_CHAIN) THEN
  ASM_REWRITE_TAC[INT_ARITH `(d - &1) + m - &1 = ((d - &1) + m) - &1`]
  THEN DISCH_THEN SUBST1_TAC THEN
  (* the induction hypothesis *)
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
    rand(concl th) = `frag_0:generator frag` &&
    is_comb(lhs(concl th)))) THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP (FRAG_MODULE
    `frag_add x y = frag_0 ==> y = frag_neg x:generator frag`)) THEN
  (* d_h [d y | t] *)
  ASM_CASES_TAC `d = &1` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    ASM_SIMP_TAC[DEGREE_ONE_CYCLES_CARRIER; COBAR_PREFIX_FRAG_LINEAR;
      MAP_FRAG_ADDITIVE; COBAR_PREFIX2_FRAG_LINEAR] THEN
    REWRITE_TAC[SIGN_POWER_ADD; SIGN_POWER_VALUES] THEN
    CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`clgb:coalgebra`; `d - &1`; `m:int`;
    `SND (complex_of a) d (frag_of y)`; `t:graded_generator list`]
    HORIZONTAL_COBAR_FRAG) THEN
  ASM_REWRITE_TAC[INT_ARITH `(d - &1 - &1) + m = ((d - &1) + m) - &1`]
  THEN ANTS_TAC THENL [ASM_INT_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[COBAR_PREFIX_FRAG_LINEAR; COBAR_SIGN_STEPS] THEN
  SUBST1_TAC(SPEC `d:int` SIGN_POWER_PREDECESSOR) THEN
  CONV_TAC FRAG_MODULE);;

(* Theorem cobar, bp-m8.tex: the cobar construction of a valid
   coalgebra whose complex has no differential in degree 1 is valid *)
let VALID_COBAR = prove
 (`!clgb. valid_coalgebra clgb /\
          degree_one_cycles (coalgebra_complex clgb)
          ==> valid_complex (cobar clgb)`,
  GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP VALID_COALGEBRA_FACTS) THEN
  MP_TAC(SPEC `clgb:coalgebra` HORIZONTAL_COBAR_MAP) THEN
  MP_TAC(SPEC `coalgebra_complex clgb` VALID_VERTICAL_COBAR) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  REWRITE_TAC[cobar; cobar_of_vertical] THEN
  MATCH_MP_TAC VALID_PERTURBED_COMPLEX THEN
  ASM_REWRITE_TAC[HORIZONTAL_COBAR_CLAUSES] THEN
  MP_TAC(ISPECL [`vertical_cobar (coalgebra_complex clgb)`;
    `horizontal_cobar_differential (vertical_cobar (coalgebra_complex
      clgb)) clgb`]
    PERTURBED_COMPLEX_PARTS) THEN
  ASM_REWRITE_TAC[HORIZONTAL_COBAR_CLAUSES] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!n x. x IN group_carrier
             (FST (complex_of (vertical_cobar
               (coalgebra_complex clgb))) n)
          ==> SND (complex_of (perturbed_complex
                 (vertical_cobar (coalgebra_complex clgb))
                 (horizontal_cobar_differential
                    (vertical_cobar (coalgebra_complex clgb))
                      clgb))) n x =
              frag_add
                (SND (complex_of (vertical_cobar (coalgebra_complex
                  clgb))) n x)
                (map_frag (horizontal_cobar_differential
                             (vertical_cobar (coalgebra_complex
                               clgb)) clgb) n x)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC PERTURBED_DIFFERENTIAL THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `SND (complex_of (vertical_cobar (coalgebra_complex clgb))) n x IN
    group_carrier
      (FST (complex_of (vertical_cobar (coalgebra_complex clgb)))
        (n - &1)) /\
    map_frag (horizontal_cobar_differential
                (vertical_cobar (coalgebra_complex clgb)) clgb) n x IN
    group_carrier
      (FST (complex_of (vertical_cobar (coalgebra_complex clgb)))
        (n - &1))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[DIFFERENTIAL_IN_CARRIER] THEN
    MP_TAC(ISPECL [`horizontal_cobar_differential
      (vertical_cobar (coalgebra_complex clgb)) clgb`; `n:int`;
      `x:generator frag`] MAP_FRAG_IN_CARRIER) THEN
    ASM_REWRITE_TAC[HORIZONTAL_COBAR_CLAUSES; INT_ARITH `m + --
      &1 = m - &1`];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CARRIER_COMPLEX_OF_CLOSED] THEN
  REWRITE_TAC[COMPLEX_DIFFERENTIAL_ADDITIVE; MAP_FRAG_ADDITIVE] THEN
  UNDISCH_TAC
   `x IN group_carrier
      (FST (complex_of (vertical_cobar (coalgebra_complex
        clgb))) n)` THEN
  REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM] THEN
  SPEC_TAC(`x:generator frag`,`x:generator frag`) THEN
  MATCH_MP_TAC FRAG_INDUCTION THEN
  REWRITE_TAC[COMPLEX_DIFFERENTIAL_ADDITIVE; MAP_FRAG_ADDITIVE] THEN
  REPEAT CONJ_TAC THENL
   [CONV_TAC FRAG_MODULE;
    ALL_TAC;
    REPEAT GEN_TAC THEN DISCH_THEN MP_TAC THEN
      CONV_TAC FRAG_MODULE] THEN
  X_GEN_TAC `g:generator` THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `l:graded_generator list`
    (SUBST_ALL_TAC o CONJUNCT1) o
      REWRITE_RULE[VERTICAL_COBAR_MEMBER]) THEN
  MP_TAC(SPEC `coalgebra_complex clgb`
    VERTICAL_COBAR_DIFFERENTIAL_SQUARE) THEN
  MP_TAC(SPEC `clgb:coalgebra` HORIZONTAL_COBAR_SQUARE) THEN
  MP_TAC(SPEC `clgb:coalgebra` COBAR_DIFFERENTIALS_ANTICOMMUTE) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN(MP_TAC o SPECL [`l:graded_generator list`; `n:int`])
    THEN ASM_REWRITE_TAC[] THEN DISCH_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (term_match [] `frag_add a b = frag_0:generator frag`)
      (concl th))) THEN
  CONV_TAC FRAG_MODULE);;

(* the vertical cobar of a linear map of degree 0 is a valid map (the
   proof of Lemma cobarreduction, by Lemma cobarwords (a)) *)
let COBAR_MAP_MAP = prove
 (`!a b f. valid_map f /\ map_source f = a /\ map_target f = b /\
           map_degree f = &0
           ==> valid_map (cobar_map (vertical_cobar a)
                            (vertical_cobar b) f)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:chain_complex`; `b:chain_complex`; `f:linear_map`]
    COBAR_MAP_VALID) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[cobar_map] THEN
  DISCH_TAC THEN MATCH_MP_TAC VALID_MAP_ON_GENERATORS THEN
  MAP_EVERY X_GEN_TAC [`n:int`; `g:generator`] THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `l:graded_generator list`
    (SUBST_ALL_TAC o CONJUNCT1) o
      REWRITE_RULE[VERTICAL_COBAR_MEMBER]) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`l:graded_generator list`;
    `n:int`]) THEN
  ASM_REWRITE_TAC[cobar_map; map_on_generators; APPLY_MAP_ACTION;
    INT_ADD_RID] THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV ["Allp"])) THEN
  REWRITE_TAC[]);;

(* the vertical cobar of a homotopy is a valid map (the proof of Lemma
   cobarreduction, by Lemma cobarwords (a)) *)
let COBAR_HOMOTOPY_MAP = prove
 (`!a h gf.
     valid_map h /\ map_source h = a /\ map_target h = a /\
     map_degree h = &1 /\
     valid_map gf /\ map_source gf = a /\ map_target gf = a /\
     map_degree gf = &0
     ==> valid_map (cobar_homotopy (vertical_cobar a) h gf)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:chain_complex`; `h:linear_map`; `gf:linear_map`]
    COBAR_HOMOTOPY_VALID) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[cobar_homotopy] THEN
  COND_CASES_TAC THEN REWRITE_TAC[VALID_ZERO_MAP] THEN
  DISCH_TAC THEN MATCH_MP_TAC VALID_MAP_ON_GENERATORS THEN
  MAP_EVERY X_GEN_TAC [`n:int`; `g:generator`] THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `l:graded_generator list`
    (SUBST_ALL_TAC o CONJUNCT1) o
      REWRITE_RULE[VERTICAL_COBAR_MEMBER]) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`l:graded_generator list`;
    `n:int`]) THEN
  ASM_REWRITE_TAC[cobar_homotopy; map_on_generators;
    APPLY_MAP_ACTION] THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV ["Allp"])) THEN
  REWRITE_TAC[]);;

(* the facts about the vertical cobar of a valid reduction from a
   complex with degree_one_cycles that the proof of COBAR_REDUCTION
   uses: the complexes and maps are valid, g f is the composite, and
   the maps and differentials take carriers to carriers *)
let COBAR_REDUCTION_FACTS = prove
 (`!c d f g h.
     valid_reduction (Rdct c d f g h) /\ degree_one_cycles c
     ==> degree_one_cycles d /\
       valid_complex c /\ valid_complex d /\
       valid_complex (vertical_cobar c)
         /\ valid_complex (vertical_cobar d) /\
       valid_map (cobar_map (vertical_cobar c) (vertical_cobar d) f) /\
       valid_map (cobar_map (vertical_cobar d) (vertical_cobar c) g) /\
       valid_map (cobar_map (vertical_cobar c) (vertical_cobar c)
         (compose_maps g f)) /\
       valid_map (cobar_homotopy (vertical_cobar c) h
         (compose_maps g f)) /\
       valid_map (compose_maps g f) /\
       map_source (compose_maps g f) = c /\
       map_target (compose_maps g f) = c /\
       map_degree (compose_maps g f) = &0 /\
       (!n x. x IN group_carrier (FST (complex_of c) n)
              ==> map_frag (compose_maps g f) n x =
                  map_frag g n (map_frag f n x)) /\
       (!n x. x IN group_carrier (FST (complex_of c) n)
              ==> map_frag f n x IN
                  group_carrier (FST (complex_of d) n)) /\
       (!n x. x IN group_carrier (FST (complex_of d) n)
              ==> map_frag g n x IN
                  group_carrier (FST (complex_of c) n)) /\
       (!n x. x IN group_carrier (FST (complex_of c) n)
              ==> map_frag h n x IN
                  group_carrier (FST (complex_of c) (n + &1))) /\
       (!n x. x IN group_carrier (FST (complex_of c) n)
              ==> map_frag (compose_maps g f) n x IN
                  group_carrier (FST (complex_of c) n)) /\
       (!n x. x IN group_carrier (FST (complex_of (vertical_cobar c)) n)
              ==> map_frag (cobar_map (vertical_cobar c)
                    (vertical_cobar d) f) n x IN
                  group_carrier (FST (complex_of (vertical_cobar d)) n))
         /\
       (!n x. x IN group_carrier (FST (complex_of (vertical_cobar d)) n)
              ==> map_frag (cobar_map (vertical_cobar d)
                    (vertical_cobar c) g) n x IN
                  group_carrier (FST (complex_of (vertical_cobar c)) n))
         /\
       (!n x. x IN group_carrier (FST (complex_of (vertical_cobar c)) n)
              ==> map_frag (cobar_map (vertical_cobar c)
                    (vertical_cobar c) (compose_maps g f)) n x IN
                  group_carrier (FST (complex_of (vertical_cobar c)) n))
         /\
       (!n x. x IN group_carrier (FST (complex_of (vertical_cobar c)) n)
              ==> map_frag (cobar_homotopy (vertical_cobar c) h
                    (compose_maps g f)) n x IN
                  group_carrier (FST (complex_of (vertical_cobar c))
                    (n + &1))) /\
       (!n x. x IN group_carrier (FST (complex_of c) n)
              ==> SND (complex_of c) n x IN
                  group_carrier (FST (complex_of c) (n - &1))) /\
       (!n x. x IN group_carrier (FST (complex_of d) n)
              ==> SND (complex_of d) n x IN
                  group_carrier (FST (complex_of d) (n - &1))) /\
       (!n x. x IN group_carrier (FST (complex_of (vertical_cobar c)) n)
              ==> SND (complex_of (vertical_cobar c)) n x IN
                  group_carrier (FST (complex_of (vertical_cobar c))
                    (n - &1))) /\
       (!n x. x IN group_carrier (FST (complex_of (vertical_cobar d)) n)
              ==> SND (complex_of (vertical_cobar d)) n x IN
                  group_carrier (FST (complex_of (vertical_cobar d))
                    (n - &1)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:chain_complex`; `d:chain_complex`; `f:linear_map`;
    `g:linear_map`; `h:linear_map`] REDUCTION_DEGREE_ONE_CYCLES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  UNDISCH_TAC `valid_reduction (Rdct c d f g h)` THEN
  REWRITE_TAC[valid_reduction] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[valid_chain_map]) THEN
  ASM_SIMP_TAC[VALID_VERTICAL_COBAR; COBAR_MAP_MAP] THEN
  MP_TAC(ISPECL [`g:linear_map`; `f:linear_map`]
    VALID_COMPOSE_MAPS) THEN
  ASM_REWRITE_TAC[INT_ADD_RID] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`c:chain_complex`; `h:linear_map`;
    `compose_maps g f`] COBAR_HOMOTOPY_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`c:chain_complex`; `d:chain_complex`; `f:linear_map`]
    COBAR_MAP_MAP) THEN
  MP_TAC(ISPECL [`d:chain_complex`; `c:chain_complex`; `g:linear_map`]
    COBAR_MAP_MAP) THEN
  MP_TAC(ISPECL [`c:chain_complex`; `c:chain_complex`;
    `compose_maps g f`] COBAR_MAP_MAP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  ASM_SIMP_TAC[DIFFERENTIAL_IN_CARRIER; VALID_VERTICAL_COBAR] THEN
  SUBGOAL_THEN
   `!n x. x IN group_carrier (FST (complex_of c) n)
          ==> map_frag f n x IN group_carrier (FST (complex_of d) n)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`f:linear_map`; `n:int`; `x:generator frag`]
      MAP_FRAG_IN_CARRIER) THEN
    ASM_REWRITE_TAC[INT_ADD_RID];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  W(fun (_,w) -> let m = rand(rator(rator(lhand w))) in
    let x = rand(lhand w) in
    MP_TAC(ISPECL [m; `n:int`; x] MAP_FRAG_IN_CARRIER)) THEN
  ASM_SIMP_TAC[COBAR_MAP_CLAUSES; COBAR_HOMOTOPY_CLAUSES;
    INT_ADD_RID]);;

(* a property of chains of the vertical cobar complex that holds for
   the words and is closed under subtraction holds for all chains *)
let VERTICAL_COBAR_CARRIER_INDUCTION = prove
 (`!a P. (!n. P n frag_0) /\
         (!n x y. P n x /\ P n y ==> P n (frag_sub x y)) /\
         (!l n. complex_member (vertical_cobar a) n (Allp l)
                ==> P n (frag_of (Allp l)))
         ==> !n x. x IN group_carrier (FST (complex_of
                     (vertical_cobar a)) n)
                   ==> P n x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN
  REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM] THEN
  MATCH_MP_TAC FRAG_INDUCTION THEN ASM_SIMP_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `w:generator` THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `l:graded_generator list`
    (SUBST_ALL_TAC o CONJUNCT1) o
      REWRITE_RULE[VERTICAL_COBAR_MEMBER]) THEN
  ASM_SIMP_TAC[]);;

(* Lemma cobarwords (b) for the cobar of a map of degree 0, on a chain
   x and a chain w: f [x | w] = [f x | f w] *)
let COBAR_MAP_CHAIN = prove
 (`!a b f d m x w.
      valid_map f /\
      map_source f = a /\ map_target f = b /\ map_degree f = &0 /\
      &1 <= d /\ x IN group_carrier (FST (complex_of a) d) /\
      w IN group_carrier (FST (complex_of (vertical_cobar a)) m)
      ==> map_frag (cobar_map (vertical_cobar a) (vertical_cobar b) f)
            ((d - &1) + m) (cobar_prefix_frag d x w) =
          cobar_prefix_frag d (map_frag f d x)
            (map_frag (cobar_map (vertical_cobar a)
              (vertical_cobar b) f) m w)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  SPEC_TAC(`w:generator frag`,`w:generator frag`) THEN
  SPEC_TAC(`m:int`,`m:int`) THEN
  MATCH_MP_TAC VERTICAL_COBAR_CARRIER_INDUCTION THEN
  REWRITE_TAC[MAP_FRAG_ADDITIVE; COBAR_PREFIX_FRAG_LINEAR] THEN
  SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC COBAR_MAP_FRAG THEN ASM_REWRITE_TAC[]);;

(* Lemma cobarwords (b) for the cobar of a homotopy, on a chain x and a
   chain w of words of j letters: h [x | w] = eta_w [h x | gf w] + eps_x
   [x | h w] *)
let COBAR_HOMOTOPY_CHAIN = prove
 (`!a h gf d m j x w.
      valid_map h /\ map_source h = a /\ map_target h = a /\
      map_degree h = &1 /\
      valid_map gf /\ map_source gf = a /\ map_target gf = a /\
      map_degree gf = &0 /\
      &1 <= d /\ x IN group_carrier (FST (complex_of a) d) /\
      w IN group_carrier (FST (complex_of (vertical_cobar a)) m) /\
      w IN cobar_letters j
      ==> map_frag (cobar_homotopy (vertical_cobar a) h gf)
            ((d - &1) + m) (cobar_prefix_frag d x w) =
          frag_add
            (frag_cmul (sign_power (&j + &1))
               (cobar_prefix_frag (d + &1) (map_frag h d x)
                  (map_frag (cobar_map (vertical_cobar a)
                               (vertical_cobar a) gf) m w)))
            (frag_cmul (sign_power (d + &1))
               (cobar_prefix_frag d x
                  (map_frag (cobar_homotopy (vertical_cobar a) h gf) m
                     w)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th -> is_comb(concl th) &&
    rand(concl th) = `cobar_letters j` ||
    can (term_match [] `w IN group_carrier (FST (complex_of
      (vertical_cobar v)) m)`) (concl th)))) THEN
  REWRITE_TAC[IMP_IMP] THEN
  SPEC_TAC(`w:generator frag`,`w:generator frag`)
  THEN MATCH_MP_TAC COBAR_WORDS_INDUCTION THEN
  REWRITE_TAC[MAP_FRAG_ADDITIVE; COBAR_PREFIX_FRAG_LINEAR] THEN
  REPEAT CONJ_TAC THENL
   [CONV_TAC FRAG_MODULE;
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC COBAR_HOMOTOPY_FRAG THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC FRAG_MODULE]);;

(* use an instance of a rule for the maps of the cobar construction on
   a prefix [x | w], its hypotheses by the assumptions and the theorems
   ths, and rewrite with it whatever has its degree up to integer
   arithmetic *)
let COBAR_STEP_TAC ths th tms =
  MP_TAC(ISPECL tms th) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST [ASM_SIMP_TAC ths THEN NO_TAC; ASM_INT_ARITH_TAC];
    DISCH_THEN BAR_DEGREE_REWRITE_TAC];;

(* the start of an induction on a word of a vertical cobar complex:
   the empty word (of degree 0) by the theorems ths, and for a word
   [y | t] with y of degree k the induction hypothesis on t (of degree
   cobar_word_degree t, whose words are in the carrier) *)
let COBAR_WORD_INDUCT_TAC ths =
  MATCH_MP_TAC list_INDUCT THEN CONJ_TAC THENL
   [GEN_TAC THEN
     DISCH_THEN(SUBST1_TAC o MATCH_MP VERTICAL_COBAR_NIL) THEN
    REWRITE_TAC ths THEN CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  X_GEN_TAC `e:graded_generator` THEN
  X_GEN_TAC `t:graded_generator list` THEN DISCH_TAC THEN
  MP_TAC(ISPEC `e:graded_generator`
    (CONJUNCT1 (CONJUNCT2 (cases "generator")))) THEN
  DISCH_THEN(X_CHOOSE_THEN `k:int` (X_CHOOSE_THEN `y:generator`
    SUBST1_TAC)) THEN
  X_GEN_TAC `n:int` THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP VERTICAL_COBAR_CONS) THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)))) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `cobar_word_degree t`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP (el 1 (CONJUNCTS
    (SPEC_ALL CARRIER_CLAUSES))) o check
    (fun th -> can (term_match [] `complex_member v m (Allp t)`)
      (concl th))) THEN
  REWRITE_TAC[GSYM(CONJUNCT1 COBAR_PREFIX_FRAG_CLAUSES)];;

(* f g = 1 for the vertical cobars of the maps of a reduction, on
   words *)
let COBAR_MAPS_INVERSE = prove
 (`!c d f g h.
     valid_reduction (Rdct c d f g h) /\ degree_one_cycles c
     ==> !l n. complex_member (vertical_cobar d) n (Allp l)
               ==> map_frag (cobar_map (vertical_cobar c)
                 (vertical_cobar d) f) n
                     (map_frag (cobar_map (vertical_cobar d)
                       (vertical_cobar c) g)
                        n (frag_of (Allp l))) =
                   frag_of (Allp l)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:chain_complex`; `d:chain_complex`; `f:linear_map`;
    `g:linear_map`; `h:linear_map`] COBAR_REDUCTION_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `valid_reduction (Rdct c d f g h)` THEN
  REWRITE_TAC[valid_reduction] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[valid_chain_map]) THEN
  COBAR_WORD_INDUCT_TAC[COBAR_WORDS_MAPS] THEN
  COBAR_STEP_TAC [] COBAR_MAP_FRAG
   [`d:chain_complex`; `c:chain_complex`; `g:linear_map`; `k:int`;
    `cobar_word_degree t`; `frag_of (y:generator)`;
    `t:graded_generator list`] THEN
  COBAR_STEP_TAC [] COBAR_MAP_CHAIN
   [`c:chain_complex`; `d:chain_complex`; `f:linear_map`; `k:int`;
    `cobar_word_degree t`; `map_frag g k (frag_of (y:generator))`;
    `map_frag (cobar_map (vertical_cobar d) (vertical_cobar c) g)
       (cobar_word_degree t) (frag_of (Allp t))`] THEN
  ASM_SIMP_TAC[]);;

(* the vertical cobar of a chain map of degree 0 between complexes with
   degree_one_cycles is a chain map (the proof of Lemma
   cobarreduction) *)
let COBAR_MAP_CHAIN_MAP = prove
 (`!a b f.
     valid_complex a /\ valid_complex b /\
     degree_one_cycles a /\ degree_one_cycles b /\
     valid_chain_map f /\ map_source f = a /\ map_target f = b
     ==> valid_chain_map (cobar_map (vertical_cobar a)
                            (vertical_cobar b) f)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ASSUME `valid_chain_map f`) THEN
  REWRITE_TAC[VALID_CHAIN_MAP_ALT] THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`a:chain_complex`; `b:chain_complex`; `f:linear_map`]
    COBAR_MAP_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[COBAR_MAP_CLAUSES] THEN
  SUBGOAL_THEN
   `(!n x. x IN group_carrier (FST (complex_of a) n)
           ==> map_frag f n x IN group_carrier (FST (complex_of b) n))
             /\
    (!n x. x IN group_carrier (FST (complex_of a) n)
           ==> SND (complex_of a) n x IN
               group_carrier (FST (complex_of a) (n - &1))) /\
    (!n x. x IN group_carrier (FST (complex_of (vertical_cobar a)) n)
           ==> map_frag (cobar_map (vertical_cobar a)
             (vertical_cobar b) f) n x
               IN group_carrier (FST (complex_of (vertical_cobar b)) n))
                 /\
    (!n x. x IN group_carrier (FST (complex_of (vertical_cobar a)) n)
           ==> SND (complex_of (vertical_cobar a)) n x IN
               group_carrier (FST (complex_of (vertical_cobar a))
                 (n - &1)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[DIFFERENTIAL_IN_CARRIER; VALID_VERTICAL_COBAR] THEN
    REPEAT STRIP_TAC THEN
    W(fun (_,w) -> let m = rand(rator(rator(lhand w))) in
      MP_TAC(ISPECL [m; `n:int`; `x:generator frag`]
        MAP_FRAG_IN_CARRIER)) THEN
    ASM_REWRITE_TAC[COBAR_MAP_CLAUSES; INT_ADD_RID];
    ALL_TAC] THEN
  MATCH_MP_TAC VERTICAL_COBAR_CARRIER_INDUCTION THEN
  REWRITE_TAC[MAP_FRAG_ADDITIVE; COMPLEX_DIFFERENTIAL_ADDITIVE] THEN
  SIMP_TAC[] THEN
  COBAR_WORD_INDUCT_TAC[COBAR_WORDS_MAPS; MAP_FRAG_ADDITIVE] THEN
  COBAR_STEP_TAC [] COBAR_MAP_FRAG
   [`a:chain_complex`; `b:chain_complex`; `f:linear_map`; `k:int`;
    `cobar_word_degree t`; `frag_of (y:generator)`;
    `t:graded_generator list`] THEN
  COBAR_STEP_TAC [COBAR_WORDS_LETTERS] VERTICAL_COBAR_CHAIN
   [`b:chain_complex`; `k:int`; `cobar_word_degree t`;
    `LENGTH (t:graded_generator list)`;
    `map_frag f k (frag_of (y:generator))`;
    `map_frag (cobar_map (vertical_cobar a) (vertical_cobar b) f)
       (cobar_word_degree t) (frag_of (Allp t))`] THEN
  COBAR_STEP_TAC [] (CONJUNCT1 COBAR_WORDS_MAPS)
   [`a:chain_complex`; `k:int`; `cobar_word_degree t`;
    `frag_of (y:generator)`; `t:graded_generator list`] THEN
  REWRITE_TAC[MAP_FRAG_ADDITIVE; MAP_FRAG_CMUL] THEN
  COBAR_STEP_TAC [] COBAR_MAP_CHAIN
   [`a:chain_complex`; `b:chain_complex`; `f:linear_map`; `k:int`;
    `cobar_word_degree t - &1`; `frag_of (y:generator)`;
    `SND (complex_of (vertical_cobar a)) (cobar_word_degree t)
       (frag_of (Allp t))`] THEN
  ASM_SIMP_TAC[] THEN
  ASM_CASES_TAC `k = &1` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    ASM_SIMP_TAC[DEGREE_ONE_CYCLES_CARRIER; MAP_FRAG_ADDITIVE;
      COBAR_PREFIX_FRAG_LINEAR];
    ALL_TAC] THEN
  COBAR_STEP_TAC [] COBAR_MAP_FRAG
   [`a:chain_complex`; `b:chain_complex`; `f:linear_map`; `k - &1`;
    `cobar_word_degree t`; `SND (complex_of a) k (frag_of
      (y:generator))`;
    `t:graded_generator list`] THEN
  REFL_TAC);;

(* the cobar of g f is the cobar of g after that of f, for the maps of
   a reduction (the proof of Lemma cobarreduction) *)
let COBAR_MAP_COMPOSE = prove
 (`!c d f g h.
     valid_reduction (Rdct c d f g h) /\ degree_one_cycles c
     ==> !n x. x IN group_carrier (FST (complex_of
       (vertical_cobar c)) n)
               ==> map_frag (cobar_map (vertical_cobar c)
                     (vertical_cobar c) (compose_maps g f)) n x =
                   map_frag (cobar_map (vertical_cobar d)
                     (vertical_cobar c) g) n
                     (map_frag (cobar_map (vertical_cobar c)
                        (vertical_cobar d) f) n x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:chain_complex`; `d:chain_complex`; `f:linear_map`;
    `g:linear_map`; `h:linear_map`] COBAR_REDUCTION_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `valid_reduction (Rdct c d f g h)` THEN
  REWRITE_TAC[valid_reduction] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[valid_chain_map]) THEN
  MATCH_MP_TAC VERTICAL_COBAR_CARRIER_INDUCTION THEN
  REWRITE_TAC[MAP_FRAG_ADDITIVE] THEN SIMP_TAC[] THEN
  COBAR_WORD_INDUCT_TAC[COBAR_WORDS_MAPS] THEN
  COBAR_STEP_TAC [] COBAR_MAP_FRAG
   [`c:chain_complex`; `c:chain_complex`; `compose_maps g f`; `k:int`;
    `cobar_word_degree t`; `frag_of (y:generator)`;
    `t:graded_generator list`] THEN
  COBAR_STEP_TAC [] COBAR_MAP_FRAG
   [`c:chain_complex`; `d:chain_complex`; `f:linear_map`; `k:int`;
    `cobar_word_degree t`; `frag_of (y:generator)`;
    `t:graded_generator list`] THEN
  COBAR_STEP_TAC [] COBAR_MAP_CHAIN
   [`d:chain_complex`; `c:chain_complex`; `g:linear_map`; `k:int`;
    `cobar_word_degree t`; `map_frag f k (frag_of (y:generator))`;
    `map_frag (cobar_map (vertical_cobar c) (vertical_cobar d) f)
       (cobar_word_degree t) (frag_of (Allp t))`] THEN
  ASM_SIMP_TAC[]);;

(* d h + h d = 1 - g f for the vertical cobars of the maps of a
   reduction, on words (the proof of Lemma cobarreduction) *)
let COBAR_HOMOTOPY_WORDS = prove
 (`!c d f g h.
     valid_reduction (Rdct c d f g h) /\ degree_one_cycles c
     ==> !l n. complex_member (vertical_cobar c) n (Allp l)
               ==> frag_add
                     (SND (complex_of (vertical_cobar c)) (n + &1)
                        (map_frag (cobar_homotopy (vertical_cobar c) h
                          (compose_maps g f)) n (frag_of (Allp l))))
                     (map_frag (cobar_homotopy (vertical_cobar c) h
                       (compose_maps g f)) (n - &1)
                        (SND (complex_of (vertical_cobar c)) n
                           (frag_of (Allp l)))) =
                   frag_sub (frag_of (Allp l))
                     (map_frag (cobar_map (vertical_cobar d)
                       (vertical_cobar c) g) n
                        (map_frag (cobar_map (vertical_cobar c)
                          (vertical_cobar d) f) n (frag_of (Allp l))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:chain_complex`; `d:chain_complex`; `f:linear_map`;
    `g:linear_map`; `h:linear_map`] COBAR_MAP_COMPOSE) THEN
  MP_TAC(SPECL [`c:chain_complex`; `d:chain_complex`; `f:linear_map`;
    `g:linear_map`; `h:linear_map`] COBAR_REDUCTION_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN DISCH_TAC THEN
  UNDISCH_TAC `valid_reduction (Rdct c d f g h)` THEN
  REWRITE_TAC[valid_reduction] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:chain_complex`; `d:chain_complex`; `f:linear_map`]
    COBAR_MAP_CHAIN_MAP) THEN
  MP_TAC(ISPECL [`d:chain_complex`; `c:chain_complex`; `g:linear_map`]
    COBAR_MAP_CHAIN_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[VALID_CHAIN_MAP_ALT; COBAR_MAP_CLAUSES] THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[VALID_CHAIN_MAP_ALT]) THEN
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC o
    check (is_conj o concl))) THEN
  COBAR_WORD_INDUCT_TAC[COBAR_WORDS_MAPS; MAP_FRAG_ADDITIVE;
    COMPLEX_DIFFERENTIAL_ADDITIVE] THEN
  (* h [y | t] and d [y | t] *)
  COBAR_STEP_TAC [] COBAR_HOMOTOPY_FRAG
   [`c:chain_complex`; `h:linear_map`; `compose_maps g f`; `k:int`;
    `cobar_word_degree t`; `frag_of (y:generator)`;
    `t:graded_generator list`] THEN
  COBAR_STEP_TAC [] (CONJUNCT1 COBAR_WORDS_MAPS)
   [`c:chain_complex`; `k:int`; `cobar_word_degree t`;
    `frag_of (y:generator)`; `t:graded_generator list`] THEN
  REWRITE_TAC[COMPLEX_DIFFERENTIAL_ADDITIVE; MAP_FRAG_ADDITIVE;
    MAP_FRAG_CMUL; SND_COMPLEX_OF_CLAUSES] THEN
  (* d [h y | gf t], d [y | h t] and h [y | d t] *)
  COBAR_STEP_TAC [COBAR_WORDS_LETTERS] VERTICAL_COBAR_CHAIN
   [`c:chain_complex`; `k + &1`; `cobar_word_degree t`;
    `LENGTH (t:graded_generator list)`;
    `map_frag h k (frag_of (y:generator))`;
    `map_frag (cobar_map (vertical_cobar c) (vertical_cobar c)
       (compose_maps g f)) (cobar_word_degree t) (frag_of (Allp t))`]
  THEN
  COBAR_STEP_TAC [COBAR_WORDS_LETTERS] VERTICAL_COBAR_CHAIN
   [`c:chain_complex`; `k:int`; `cobar_word_degree t + &1`;
    `LENGTH (t:graded_generator list)`; `frag_of (y:generator)`;
    `map_frag (cobar_homotopy (vertical_cobar c) h (compose_maps g f))
       (cobar_word_degree t) (frag_of (Allp t))`] THEN
  COBAR_STEP_TAC [COBAR_WORDS_LETTERS] COBAR_HOMOTOPY_CHAIN
   [`c:chain_complex`; `h:linear_map`; `compose_maps g f`; `k:int`;
    `cobar_word_degree t - &1`; `LENGTH (t:graded_generator list)`;
    `frag_of (y:generator)`;
    `SND (complex_of (vertical_cobar c)) (cobar_word_degree t)
       (frag_of (Allp t))`] THEN
  (* g f [y | t] *)
  COBAR_STEP_TAC [] COBAR_MAP_FRAG
   [`c:chain_complex`; `d:chain_complex`; `f:linear_map`; `k:int`;
    `cobar_word_degree t`; `frag_of (y:generator)`;
    `t:graded_generator list`] THEN
  COBAR_STEP_TAC [] COBAR_MAP_CHAIN
   [`d:chain_complex`; `c:chain_complex`; `g:linear_map`; `k:int`;
    `cobar_word_degree t`; `map_frag f k (frag_of (y:generator))`;
    `map_frag (cobar_map (vertical_cobar c) (vertical_cobar d) f)
       (cobar_word_degree t) (frag_of (Allp t))`] THEN
  REWRITE_TAC[INT_ARITH `(k + &1) - &1 = k`] THEN
  (* gf = g f on the rest, and f and g are chain maps *)
  ASM_SIMP_TAC[] THEN
  (* the identity on the first letter, and the induction hypothesis *)
  SUBGOAL_THEN
   `SND (complex_of c) (k + &1) (map_frag h k (frag_of (y:generator))) =
    frag_sub (frag_sub (frag_of y) (map_frag g k (map_frag f
      k (frag_of y))))
      (map_frag h (k - &1) (SND (complex_of c) k (frag_of y)))`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`k:int`; `frag_of (y:generator)`] o
      check (fun th -> let c = concl th in
        can (find_term ((=) `map_frag h`)) c &&
        can (find_term ((=) `frag_sub:generator frag->generator frag->
                               generator frag`)) c)) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP (MESON[FRAG_MODULE
    `frag_add a b = c ==> a = frag_sub c (b:generator frag)`]
    `!a b c. frag_add a b = c ==> a = frag_sub c (b:generator frag)`)
    o check (fun th ->
    can (term_match [] `frag_add a b = frag_sub x y:generator frag`)
      (concl th))) THEN
  ASM_CASES_TAC `k = &1` THENL
   [SUBGOAL_THEN `SND (complex_of c) k (frag_of (y:generator)) = frag_0`
     SUBST1_TAC THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      ASM_SIMP_TAC[DEGREE_ONE_CYCLES_CARRIER];
      ALL_TAC] THEN
    REWRITE_TAC[MAP_FRAG_ADDITIVE; COBAR_PREFIX_FRAG_LINEAR];
    COBAR_STEP_TAC [] COBAR_HOMOTOPY_FRAG
     [`c:chain_complex`; `h:linear_map`; `compose_maps g f`; `k - &1`;
      `cobar_word_degree t`; `SND (complex_of c) k (frag_of y)`;
      `t:graded_generator list`] THEN
    ASM_SIMP_TAC[INT_SUB_ADD]] THEN
  REWRITE_TAC[COBAR_PREFIX_FRAG_LINEAR; SIGN_POWER_ADD;
    SIGN_POWER_VALUES] THEN
  DISJ_CASES_THEN SUBST1_TAC (SPEC `k:int` SIGN_POWER_CASES) THEN
  DISJ_CASES_THEN SUBST1_TAC
    (SPEC `&(LENGTH (t:graded_generator list))` SIGN_POWER_CASES) THEN
  CONV_TAC FRAG_MODULE);;

(* the start of the proofs of the identities of the cobar of a
   reduction: the facts of COBAR_REDUCTION_FACTS, those of the
   reduction, and that the cobar of g f is that of g after that of f *)
let COBAR_REDUCTION_START_TAC =
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:chain_complex`; `d:chain_complex`; `f:linear_map`;
    `g:linear_map`; `h:linear_map`] COBAR_MAP_COMPOSE) THEN
  MP_TAC(SPECL [`c:chain_complex`; `d:chain_complex`; `f:linear_map`;
    `g:linear_map`; `h:linear_map`] COBAR_REDUCTION_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN DISCH_TAC THEN
  UNDISCH_TAC `valid_reduction (Rdct c d f g h)` THEN
  REWRITE_TAC[valid_reduction] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[valid_chain_map]);;

(* f h = 0 for the vertical cobars of the maps of a reduction, on
   words (the proof of Lemma cobarreduction) *)
let COBAR_MAP_HOMOTOPY_WORDS = prove
 (`!c d f g h.
     valid_reduction (Rdct c d f g h) /\ degree_one_cycles c
     ==> !l n. complex_member (vertical_cobar c) n (Allp l)
               ==> map_frag (cobar_map (vertical_cobar c)
                     (vertical_cobar d) f) (n + &1)
                     (map_frag (cobar_homotopy (vertical_cobar c) h
                       (compose_maps g f)) n (frag_of (Allp l))) =
                   frag_0`,
  COBAR_REDUCTION_START_TAC THEN
  COBAR_WORD_INDUCT_TAC[COBAR_WORDS_MAPS; MAP_FRAG_ADDITIVE] THEN
  COBAR_STEP_TAC [] COBAR_HOMOTOPY_FRAG
   [`c:chain_complex`; `h:linear_map`; `compose_maps g f`; `k:int`;
    `cobar_word_degree t`; `frag_of (y:generator)`;
    `t:graded_generator list`] THEN
  REWRITE_TAC[MAP_FRAG_ADDITIVE; MAP_FRAG_CMUL] THEN
  COBAR_STEP_TAC [] COBAR_MAP_CHAIN
   [`c:chain_complex`; `d:chain_complex`; `f:linear_map`; `k + &1`;
    `cobar_word_degree t`; `map_frag h k (frag_of (y:generator))`;
    `map_frag (cobar_map (vertical_cobar c) (vertical_cobar c)
       (compose_maps g f)) (cobar_word_degree t) (frag_of (Allp t))`]
  THEN
  COBAR_STEP_TAC [] COBAR_MAP_CHAIN
   [`c:chain_complex`; `d:chain_complex`; `f:linear_map`; `k:int`;
    `cobar_word_degree t + &1`; `frag_of (y:generator)`;
    `map_frag (cobar_homotopy (vertical_cobar c) h (compose_maps g f))
       (cobar_word_degree t) (frag_of (Allp t))`] THEN
  ASM_SIMP_TAC[] THEN
  REWRITE_TAC[COBAR_PREFIX_FRAG_LINEAR] THEN CONV_TAC FRAG_MODULE);;

(* h g = 0 for the vertical cobars of the maps of a reduction, on
   words (the proof of Lemma cobarreduction) *)
let COBAR_HOMOTOPY_MAP_WORDS = prove
 (`!c d f g h.
     valid_reduction (Rdct c d f g h) /\ degree_one_cycles c
     ==> !l n. complex_member (vertical_cobar d) n (Allp l)
               ==> map_frag (cobar_homotopy (vertical_cobar c) h
                     (compose_maps g f)) n
                     (map_frag (cobar_map (vertical_cobar d)
                       (vertical_cobar c) g) n (frag_of (Allp l))) =
                   frag_0`,
  COBAR_REDUCTION_START_TAC THEN
  COBAR_WORD_INDUCT_TAC[COBAR_WORDS_MAPS; MAP_FRAG_ADDITIVE] THEN
  COBAR_STEP_TAC [] COBAR_MAP_FRAG
   [`d:chain_complex`; `c:chain_complex`; `g:linear_map`; `k:int`;
    `cobar_word_degree t`; `frag_of (y:generator)`;
    `t:graded_generator list`] THEN
  COBAR_STEP_TAC [COBAR_WORDS_LETTERS] COBAR_HOMOTOPY_CHAIN
   [`c:chain_complex`; `h:linear_map`; `compose_maps g f`; `k:int`;
    `cobar_word_degree t`; `LENGTH (t:graded_generator list)`;
    `map_frag g k (frag_of (y:generator))`;
    `map_frag (cobar_map (vertical_cobar d) (vertical_cobar c) g)
       (cobar_word_degree t) (frag_of (Allp t))`] THEN
  ASM_SIMP_TAC[] THEN
  REWRITE_TAC[COBAR_PREFIX_FRAG_LINEAR] THEN CONV_TAC FRAG_MODULE);;

(* h h = 0 for the vertical cobar of the homotopy of a reduction, on
   words (the proof of Lemma cobarreduction: the terms contain h h,
   h g f or g f h) *)
let COBAR_HOMOTOPY_SQUARE_WORDS = prove
 (`!c d f g h.
     valid_reduction (Rdct c d f g h) /\ degree_one_cycles c
     ==> !l n. complex_member (vertical_cobar c) n (Allp l)
               ==> map_frag (cobar_homotopy (vertical_cobar c) h
                     (compose_maps g f)) (n + &1)
                     (map_frag (cobar_homotopy (vertical_cobar c) h
                       (compose_maps g f)) n (frag_of (Allp l))) =
                   frag_0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MP_TAC th THEN
    MP_TAC(MATCH_MP COBAR_MAP_HOMOTOPY_WORDS th) THEN
    MP_TAC(MATCH_MP COBAR_HOMOTOPY_MAP_WORDS th)) THEN
  DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!n x. x IN group_carrier (FST (complex_of (vertical_cobar d)) n)
          ==> map_frag (cobar_homotopy (vertical_cobar c) h
                (compose_maps g f)) n
                (map_frag (cobar_map (vertical_cobar d)
                  (vertical_cobar c) g) n x) = frag_0`
  ASSUME_TAC THENL
   [MATCH_MP_TAC VERTICAL_COBAR_CARRIER_INDUCTION THEN
    ASM_SIMP_TAC[MAP_FRAG_ADDITIVE] THEN CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  COBAR_REDUCTION_START_TAC THEN
  COBAR_WORD_INDUCT_TAC[COBAR_WORDS_MAPS; MAP_FRAG_ADDITIVE] THEN
  COBAR_STEP_TAC [] COBAR_HOMOTOPY_FRAG
   [`c:chain_complex`; `h:linear_map`; `compose_maps g f`; `k:int`;
    `cobar_word_degree t`; `frag_of (y:generator)`;
    `t:graded_generator list`] THEN
  REWRITE_TAC[MAP_FRAG_ADDITIVE; MAP_FRAG_CMUL] THEN
  COBAR_STEP_TAC [COBAR_WORDS_LETTERS] COBAR_HOMOTOPY_CHAIN
   [`c:chain_complex`; `h:linear_map`; `compose_maps g f`; `k + &1`;
    `cobar_word_degree t`; `LENGTH (t:graded_generator list)`;
    `map_frag h k (frag_of (y:generator))`;
    `map_frag (cobar_map (vertical_cobar c) (vertical_cobar c)
       (compose_maps g f)) (cobar_word_degree t) (frag_of (Allp t))`]
  THEN
  COBAR_STEP_TAC [COBAR_WORDS_LETTERS] COBAR_HOMOTOPY_CHAIN
   [`c:chain_complex`; `h:linear_map`; `compose_maps g f`; `k:int`;
    `cobar_word_degree t + &1`; `LENGTH (t:graded_generator list)`;
    `frag_of (y:generator)`;
    `map_frag (cobar_homotopy (vertical_cobar c) h (compose_maps g f))
       (cobar_word_degree t) (frag_of (Allp t))`] THEN
  ASM_SIMP_TAC[] THEN
  REWRITE_TAC[MAP_FRAG_ADDITIVE; COBAR_PREFIX_FRAG_LINEAR] THEN
  CONV_TAC FRAG_MODULE);;

(* ------------------------------------------------------------------------- *)
(* Lemma "The cobar of a reduction".                                         *)
(* ------------------------------------------------------------------------- *)

(* Lemma cobarreduction, bp-m8.tex: the bottom of a valid reduction from
   a complex without differential in degree 1 has none either, and the
   cobar of the reduction is a valid reduction between the vertical cobar
   complexes; so is the cobar of a valid equivalence whose top has no
   differential in degree 1, with the top the vertical cobar complex of
   the top *)
let COBAR_REDUCTION = prove
 (`(!c d f g h.
      valid_reduction (Rdct c d f g h) /\ degree_one_cycles c
      ==> degree_one_cycles d /\
          valid_reduction
            (cobar_reduction (vertical_cobar c) (vertical_cobar d)
               (Rdct c d f g h)) /\
          reduction_top (cobar_reduction (vertical_cobar c)
                           (vertical_cobar d) (Rdct c d f g h)) =
          vertical_cobar c /\
          reduction_bottom (cobar_reduction (vertical_cobar c)
                              (vertical_cobar d) (Rdct c d f g h)) =
          vertical_cobar d) /\
   (!e. valid_equivalence e /\ degree_one_cycles (equivalence_top e)
        ==> valid_equivalence
              (cobar_equivalence (vertical_cobar (equivalence_left e))
                 (vertical_cobar (equivalence_right e)) e) /\
            equivalence_left
              (cobar_equivalence (vertical_cobar (equivalence_left e))
                 (vertical_cobar (equivalence_right e)) e) =
            vertical_cobar (equivalence_left e) /\
            equivalence_right
              (cobar_equivalence (vertical_cobar (equivalence_left e))
                 (vertical_cobar (equivalence_right e)) e) =
            vertical_cobar (equivalence_right e) /\
            equivalence_top
              (cobar_equivalence (vertical_cobar (equivalence_left e))
                 (vertical_cobar (equivalence_right e)) e) =
            vertical_cobar (equivalence_top e))`,
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`c:chain_complex`; `d:chain_complex`; `f:linear_map`;
      `g:linear_map`; `h:linear_map`] COBAR_REDUCTION_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY (fun th -> MP_TAC(SPECL [`c:chain_complex`;
      `d:chain_complex`; `f:linear_map`; `g:linear_map`; `h:linear_map`]
      th) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC)
     [COBAR_MAPS_INVERSE; COBAR_HOMOTOPY_WORDS;
       COBAR_MAP_HOMOTOPY_WORDS;
      COBAR_HOMOTOPY_MAP_WORDS; COBAR_HOMOTOPY_SQUARE_WORDS] THEN
    UNDISCH_TAC `valid_reduction (Rdct c d f g h)` THEN
    REWRITE_TAC[valid_reduction] THEN STRIP_TAC THEN
    REWRITE_TAC[cobar_reduction] THEN
    CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV ["Rdct"])) THEN
    REWRITE_TAC[valid_reduction; reduction_top; reduction_bottom] THEN
    ASM_SIMP_TAC[COBAR_MAP_CHAIN_MAP; COBAR_MAP_CLAUSES;
      COBAR_HOMOTOPY_CLAUSES] THEN
    REPEAT CONJ_TAC THEN
      MATCH_MP_TAC VERTICAL_COBAR_CARRIER_INDUCTION THEN
    REWRITE_TAC[MAP_FRAG_ADDITIVE; COMPLEX_DIFFERENTIAL_ADDITIVE] THEN
    ASM_SIMP_TAC[] THEN REPEAT CONJ_TAC THEN
    TRY(CONV_TAC FRAG_MODULE THEN NO_TAC) THEN
    REPEAT GEN_TAC THEN DISCH_THEN MP_TAC THEN CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  DISCH_TAC THEN GEN_TAC THEN
  MP_TAC(ISPEC `e:equivalence` (cases "equivalence")) THEN
  DISCH_THEN(X_CHOOSE_THEN `l:reduction` (X_CHOOSE_THEN `r:reduction`
    SUBST1_TAC)) THEN
  MP_TAC(ISPEC `l:reduction` (cases "reduction")) THEN
  DISCH_THEN(X_CHOOSE_THEN `c:chain_complex` (X_CHOOSE_THEN
    `d:chain_complex` (X_CHOOSE_THEN `f:linear_map` (X_CHOOSE_THEN
    `g:linear_map` (X_CHOOSE_THEN `h:linear_map` SUBST1_TAC))))) THEN
  MP_TAC(ISPEC `r:reduction` (cases "reduction")) THEN
  DISCH_THEN(X_CHOOSE_THEN `c':chain_complex` (X_CHOOSE_THEN
    `d':chain_complex` (X_CHOOSE_THEN `f':linear_map` (X_CHOOSE_THEN
    `g':linear_map` (X_CHOOSE_THEN `h':linear_map` SUBST1_TAC))))) THEN
  REWRITE_TAC[valid_equivalence; equivalence_left; equivalence_right;
    equivalence_top; reduction_top; reduction_bottom] THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  REWRITE_TAC[cobar_equivalence] THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV ["Hmeq"])) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF; reduction_top] THEN
  REWRITE_TAC[valid_equivalence; equivalence_left; equivalence_right;
    equivalence_top] THEN
  ASM_MESON_TAC[]);;

(* a cobar word whose letters have degrees of at least 2 has at least as
   many letters as its degree says, and each letter has a degree of at
   most the degree of the word plus 1 *)
let COBAR_WORD_LETTER_BOUND = prove
 (`!l. ALL (\y. match y with Deg d u -> &2 <= d) l
       ==> &(LENGTH l) <= cobar_word_degree l /\
           ALL (\y. match y with Deg d u ->
             d <= cobar_word_degree l + &1)
             l`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[ALL; LENGTH; COBAR_WORD_DEGREE_CLAUSES; INT_LE_REFL] THEN
  MP_TAC(ISPEC `h:graded_generator`
    (CONJUNCT1 (CONJUNCT2 (cases "generator")))) THEN
  DISCH_THEN(X_CHOOSE_THEN `k:int` (X_CHOOSE_THEN `y:generator`
    SUBST1_TAC)) THEN
  REWRITE_TAC[COBAR_WORD_DEGREE_CLAUSES] THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV ["Deg"])) THEN
  STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN
  REPEAT CONJ_TAC THENL [ASM_INT_ARITH_TAC; ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC `ALL (\y. match y with Deg d u -> d <= cobar_word_degree t
    + &1) t` THEN
  MATCH_MP_TAC MONO_ALL THEN
  X_GEN_TAC `z:graded_generator` THEN
  MP_TAC(ISPEC `z:graded_generator`
    (CONJUNCT1 (CONJUNCT2 (cases "generator")))) THEN
  DISCH_THEN(X_CHOOSE_THEN `k':int` (X_CHOOSE_THEN `y':generator`
    SUBST1_TAC)) THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV ["Deg"])) THEN
  ASM_INT_ARITH_TAC);;

(* for a basis B of each degree that lists the generators of a complex
   r, the lists of cobar_words B n (n >= 0) are the words of degree n
   whose letters are generators of r of degrees of at least 2 (the
   proof of Theorem cobarefhm (a), by induction) *)
let COBAR_WORDS_MEMBER = prove
 (`!r B. (!d y. MEM y (B d) <=> complex_member r d y)
         ==> !w n. &0 <= n
                   ==> (MEM w (cobar_words B n) <=>
                        cobar_word_degree w = n /\
                        ALL (\y. match y with
                                   Deg d u -> &2 <= d /\
                                              complex_member r d u) w)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN LIST_INDUCT_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN ONCE_REWRITE_TAC[cobar_words] THEN
    REWRITE_TAC[ALL; COBAR_WORD_DEGREE_CLAUSES] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[MEM] THEN
    REWRITE_TAC[MEM_LIST_CONCAT_MAP; MEM_MAP; NOT_CONS_NIL] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `h:graded_generator`
    (CONJUNCT1 (CONJUNCT2 (cases "generator")))) THEN
  DISCH_THEN(X_CHOOSE_THEN `d:int` (X_CHOOSE_THEN `y:generator`
    SUBST1_TAC)) THEN
  X_GEN_TAC `n:int` THEN DISCH_TAC THEN
    ONCE_REWRITE_TAC[cobar_words] THEN
  REWRITE_TAC[ALL; COBAR_WORD_DEGREE_CLAUSES] THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV ["Deg"])) THEN
  COND_CASES_TAC THENL
   [ASM_REWRITE_TAC[MEM; NOT_CONS_NIL] THEN
    REPEAT STRIP_TAC THEN
    MP_TAC(SPEC `t:graded_generator list` COBAR_WORD_LETTER_BOUND) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `ALL (\y. match y with
        Deg d u -> &2 <= d /\ complex_member r d u) t` THEN
      MATCH_MP_TAC MONO_ALL THEN X_GEN_TAC `z:graded_generator` THEN
      MP_TAC(ISPEC `z:graded_generator`
        (CONJUNCT1 (CONJUNCT2 (cases "generator")))) THEN
      DISCH_THEN(X_CHOOSE_THEN `k':int` (X_CHOOSE_THEN `y':generator`
        SUBST1_TAC)) THEN
      CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV ["Deg"])) THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPEC `LENGTH (t:graded_generator list)` INT_POS) THEN
    ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[MEM_LIST_CONCAT_MAP; MEM_MAP; CONS_11;
    injectivity "graded_generator"; LIST_INIT_PROPERTIES] THEN
  SUBGOAL_THEN
   `ALL (\y. match y with Deg d u -> &2 <= d /\ complex_member r d u) t
    ==> &0 <= cobar_word_degree t`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(SPEC `t:graded_generator list` COBAR_WORD_LETTER_BOUND) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `ALL (\y. match y with
        Deg d u -> &2 <= d /\ complex_member r d u) t` THEN
      MATCH_MP_TAC MONO_ALL THEN X_GEN_TAC `z:graded_generator` THEN
      MP_TAC(ISPEC `z:graded_generator`
        (CONJUNCT1 (CONJUNCT2 (cases "generator")))) THEN
      DISCH_THEN(X_CHOOSE_THEN `k':int` (X_CHOOSE_THEN `y':generator`
        SUBST1_TAC)) THEN
      CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV ["Deg"])) THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPEC `LENGTH (t:graded_generator list)` INT_POS) THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (find_term ((=) `cobar_words`)) (concl th))) THEN
  DISCH_TAC THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `d':int` (CONJUNCTS_THEN2
      (X_CHOOSE_THEN `i:int` STRIP_ASSUME_TAC)
      (X_CHOOSE_THEN `y':generator` (CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `t':graded_generator list`
          STRIP_ASSUME_TAC))))) THEN
    REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      is_eq(concl th) && is_var(lhs(concl th))))) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `n - (i + &2) + &1`) THEN
    ANTS_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> can (term_match []
      `MEM (a:generator) (B (k:int))`) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  EXISTS_TAC `d:int` THEN CONJ_TAC THENL
   [EXISTS_TAC `d - &2` THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
  EXISTS_TAC `y:generator` THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `t:graded_generator list` THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n - d + &1`) THEN
  ANTS_TAC THENL [ASM_INT_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC);;

(* a complex without generators of degree 1 has degree_one_cycles *)
let DEGREE_ONE_CYCLES_EMPTY = prove
 (`!c. (!x. ~complex_member c (&1) x) ==> degree_one_cycles c`,
  SIMP_TAC[degree_one_cycles]);;

(* the letter condition of the members of vertical_cobar c, for a complex
   c without generators of degree 1: degree at least 2 *)
let COBAR_LETTER_DEGREE_TWO = prove
 (`!c. (!x. ~complex_member c (&1) x)
       ==> (\y. match y with Deg d u -> d >= &1
         /\ complex_member c d u) =
           (\y. match y with Deg d u -> &2 <= d
             /\ complex_member c d u)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  X_GEN_TAC `z:graded_generator` THEN
  MP_TAC(ISPEC `z:graded_generator`
    (CONJUNCT1 (CONJUNCT2 (cases "generator")))) THEN
  DISCH_THEN(X_CHOOSE_THEN `k:int` (X_CHOOSE_THEN `y:generator`
    SUBST1_TAC)) THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV ["Deg"])) THEN
  ASM_CASES_TAC `k = &1` THENL
   [ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    AP_THM_TAC THEN AP_TERM_TAC THEN ASM_INT_ARITH_TAC]);;

(* a case split on a letter z of a cobar word: Deg k' y' *)
let COBAR_LETTER_CASES_TAC =
  X_GEN_TAC `z:graded_generator` THEN
  MP_TAC(ISPEC `z:graded_generator`
    (CONJUNCT1 (CONJUNCT2 (cases "generator")))) THEN
  DISCH_THEN(X_CHOOSE_THEN `k':int` (X_CHOOSE_THEN `y':generator`
    SUBST1_TAC)) THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV ["Deg"]));;

(* effective_chain_complex c b has the complex c, and its basis in
   degree n has the elements of b n *)
let EFFECTIVE_CHAIN_COMPLEX_PARTS = prove
 (`!c b. effective_complex (effective_chain_complex c b) = c /\
         (!n w. MEM w (basis (effective_chain_complex c b) n) <=>
                MEM w (b n))`,
  REWRITE_TAC[effective_chain_complex; effective_complex; basis] THEN
  SIMP_TAC[LIST_SORT_UNIQ; TOTAL_ORDER_COMPARE_GENERATOR]);;

(* the proof of Theorem cobarefhm, first item: for a valid effective
   complex b without generators of degree 1, effective_vertical_cobar b
   is a valid effective complex with the complex vertical_cobar of that
   of b, and its basis in degree n consists of the words of degree n
   whose letters are generators of b of degrees from 2 to n + 1 (none
   for n < 0) *)
let VALID_EFFECTIVE_VERTICAL_COBAR = prove
 (`!b. valid_effective b /\ (!x. ~complex_member (effective_complex b)
                                   (&1) x)
       ==> valid_effective (effective_vertical_cobar b) /\
           effective_complex (effective_vertical_cobar b) =
           vertical_cobar (effective_complex b) /\
           (!n w. MEM w (basis (effective_vertical_cobar b) n) <=>
                  &0 <= n /\
                  ?l. w = Allp l /\ cobar_word_degree l = n /\
                      ALL (\y. match y with
                                 Deg d u -> &2 <= d /\ d <= n + &1 /\
                                            complex_member
                                              (effective_complex b)
                                              d u) l)`,
  GEN_TAC THEN STRIP_TAC THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[VALID_EFFECTIVE_ALT]
    (ASSUME `valid_effective b`)) THEN
  SUBGOAL_THEN `basis b (&1) = []` ASSUME_TAC THENL
   [MP_TAC(ISPEC `basis b (&1)` list_CASES) THEN STRIP_TAC THEN
    ASM_MESON_TAC[MEM];
    ALL_TAC] THEN
  MP_TAC(SPEC `effective_complex b` DEGREE_ONE_CYCLES_EMPTY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC `effective_complex b` COBAR_WORDS_MEMBERS) THEN
  MP_TAC(ISPECL [`effective_complex b`;
    `basis b`] COBAR_WORDS_MEMBER) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  REWRITE_TAC[effective_vertical_cobar] THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV ["NIL"; "CONS"])) THEN
  REWRITE_TAC[EFFECTIVE_CHAIN_COMPLEX_PARTS] THEN
  SUBGOAL_THEN
   `!n w. MEM w (if n < &0 then []
                 else MAP (\w. Allp w) (cobar_words (basis b) n)) <=>
          &0 <= n /\
          ?l. w = Allp l /\ cobar_word_degree l = n /\
              ALL (\y. match y with
                         Deg d u -> &2 <= d /\ complex_member
                                      (effective_complex b) d u) l`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN COND_CASES_TAC THENL
     [ASM_SIMP_TAC[MEM; INT_ARITH `n < &0 ==> ~(&0 <= n)`];
      ALL_TAC] THEN
    ASM_SIMP_TAC[INT_ARITH `~(n < &0) ==> &0 <= n`; MEM_MAP] THEN
    FIRST_X_ASSUM(fun th -> REWRITE_TAC[MATCH_MP th
      (REWRITE_RULE[INT_NOT_LT] (ASSUME `~(n < &0)`))]) THEN
    MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC VALID_EFFECTIVE_CHAIN_COMPLEX THEN
    ASM_SIMP_TAC[VALID_VERTICAL_COBAR] THEN
    REWRITE_TAC[VERTICAL_COBAR_MEMBER] THEN
    ASM_SIMP_TAC[COBAR_LETTER_DEGREE_TWO] THEN
    REPEAT GEN_TAC THEN EQ_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPECL [`n:int`; `g:generator`] o
        CONJUNCT1) THEN
      ASM_REWRITE_TAC[VERTICAL_COBAR_MEMBER] THEN
      ASM_SIMP_TAC[COBAR_LETTER_DEGREE_TWO] THEN ASM_MESON_TAC[];
      ASM_MESON_TAC[]];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `l:graded_generator list` THEN
  ASM_CASES_TAC `w = Allp l` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `cobar_word_degree l = n` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(SPEC `l:graded_generator list` COBAR_WORD_LETTER_BOUND) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `ALL (\y. match y with Deg d u -> &2 <= d /\
        complex_member (effective_complex b) d u) l` THEN
      MATCH_MP_TAC MONO_ALL THEN COBAR_LETTER_CASES_TAC THEN SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    UNDISCH_TAC `ALL (\y. match y with Deg d u -> &2 <= d /\
      complex_member (effective_complex b) d u) l` THEN
    REWRITE_TAC[IMP_IMP; AND_ALL] THEN
    MATCH_MP_TAC MONO_ALL THEN COBAR_LETTER_CASES_TAC THEN SIMP_TAC[];
    MATCH_MP_TAC MONO_ALL THEN COBAR_LETTER_CASES_TAC THEN
      SIMP_TAC[]]);;

(* the k-long chains (cobar_long_filtration k) contain 0, are closed
   under subtraction, and are l-long for l <= k (the proof of Theorem
   cobarefhm) *)
let COBAR_LONG_CLOSED = prove
 (`(!k. frag_0 IN cobar_long_filtration k) /\
   (!k x y. x IN cobar_long_filtration k /\ y IN cobar_long_filtration k
            ==> frag_sub x y IN cobar_long_filtration k) /\
   (!k k' x. x IN cobar_long_filtration k' /\ k <= k'
             ==> x IN cobar_long_filtration k)`,
  REWRITE_TAC[cobar_long_filtration; IN_ELIM_THM; FRAG_SUPPORT_0;
    NOT_IN_EMPTY] THEN
  REPEAT STRIP_TAC THENL
   [MP_TAC(ISPECL [`x:generator frag`; `y:generator frag`]
      FRAG_SUPPORT_SUB) THEN
    REWRITE_TAC[SUBSET; IN_UNION] THEN
    DISCH_THEN(MP_TAC o SPEC `v:generator`) THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[];
    FIRST_X_ASSUM(MP_TAC o SPEC `v:generator`) THEN
      ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN EXISTS_TAC `l:graded_generator list` THEN
    ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC]);;

(* a map that takes the words of degree n of a complex s, whose letters
   have degrees of at least 2, to (LENGTH + e)-long chains takes the
   k-long chains of degree n to (k + e)-long chains *)
let COBAR_LONG_MAP = prove
 (`!s M n k e.
     (!l. complex_member s n (Allp l) /\
          ALL (\y. match y with Deg d u -> &2 <= d) l
          ==> map_frag M n (frag_of (Allp l)) IN
              cobar_long_filtration (&(LENGTH l) + e))
     ==> !y. y IN group_carrier (FST (complex_of s) n) /\
             y IN cobar_long_filtration k
             ==> map_frag M n y IN cobar_long_filtration (k + e)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN
  REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `frag_support y SUBSET
    {v | complex_member s n v /\
         ?l. v = Allp l /\ k <= &(LENGTH l) /\
             ALL (\y. match y with Deg d u -> &2 <= d) l}`
  MP_TAC THENL
   [UNDISCH_TAC `y IN cobar_long_filtration k` THEN
    REWRITE_TAC[cobar_long_filtration] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SPEC_TAC(`y:generator frag`,`y:generator frag`) THEN
  MATCH_MP_TAC FRAG_INDUCTION THEN
  REWRITE_TAC[MAP_FRAG_ADDITIVE; IN_ELIM_THM] THEN
  SIMP_TAC[COBAR_LONG_CLOSED] THEN
  X_GEN_TAC `g:generator` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN
    `l:graded_generator list` STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  MATCH_MP_TAC(CONJUNCT2(CONJUNCT2 COBAR_LONG_CLOSED)) THEN
  EXISTS_TAC `&(LENGTH (l:graded_generator list)) + e` THEN
  ASM_SIMP_TAC[] THEN ASM_INT_ARITH_TAC);;

(* a k-long chain of degree n with k > n is 0 (the proof of Theorem
   cobarefhm, by Lemma cobarwords (a)) *)
let COBAR_LONG_ZERO = prove
 (`!c n k y.
     valid_complex c /\ degree_one_cycles c /\
     y IN group_carrier (FST (complex_of (vertical_cobar c)) n) /\
     y IN cobar_long_filtration k /\ n < k
     ==> y = frag_0`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[CARRIER_COMPLEX_OF; cobar_long_filtration;
    IN_ELIM_THM] THEN
  STRIP_TAC THEN REWRITE_TAC[GSYM FRAG_SUPPORT_EQ_EMPTY] THEN
  REWRITE_TAC[EXTENSION; NOT_IN_EMPTY] THEN X_GEN_TAC `v:generator` THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `v:generator`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  MP_TAC(SPEC `c:chain_complex` COBAR_WORDS_MEMBERS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`n:int`; `l:graded_generator list`] o
    CONJUNCT1 o CONJUNCT2) THEN
  ANTS_TAC THENL [ASM SET_TAC[]; ASM_INT_ARITH_TAC]);;

(* the chains of the vertical cobar complex of a complex without
   generators of degree 1 whose words have j letters are j-long *)
let COBAR_LETTERS_LONG = prove
 (`!a m j y.
     (!x. ~complex_member a (&1) x) /\
     y IN group_carrier (FST (complex_of (vertical_cobar a)) m) /\
     y IN cobar_letters j
     ==> y IN cobar_long_filtration (&j)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[CARRIER_COMPLEX_OF; cobar_long_filtration; cobar_letters;
    IN_ELIM_THM] THEN
  STRIP_TAC THEN X_GEN_TAC `v:generator` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `v:generator`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:graded_generator list`
    STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `l:graded_generator list` THEN
  ASM_REWRITE_TAC[INT_LE_REFL] THEN
  SUBGOAL_THEN `complex_member (vertical_cobar a) m (Allp l)`
    MP_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[VERTICAL_COBAR_MEMBER; COBAR_LETTER_DEGREE_TWO;
    injectivity "generator"; UNWIND_THM1] THEN
  STRIP_TAC THEN
  UNDISCH_TAC `ALL (\y. match y with Deg d u -> &2 <= d /\
    complex_member a d u) l` THEN
  MATCH_MP_TAC MONO_ALL THEN COBAR_LETTER_CASES_TAC THEN SIMP_TAC[]);;

(* the cobar of a map of degree 0 takes k-long chains to k-long chains:
   it keeps the number of the letters and their degrees (the proof of
   Theorem cobarefhm, by Lemma cobarwords (c)) *)
let COBAR_MAP_LONG = prove
 (`!a b f.
     valid_map f /\ map_source f = a /\ map_target f = b /\
     map_degree f = &0
     ==> !n k y.
           y IN group_carrier (FST (complex_of (vertical_cobar a)) n) /\
           y IN cobar_long_filtration k
           ==> map_frag (cobar_map (vertical_cobar a) (vertical_cobar b)
                 f) n y IN cobar_long_filtration k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`n:int`; `k:int`] THEN
  MP_TAC(ISPECL [`vertical_cobar a`;
    `cobar_map (vertical_cobar a) (vertical_cobar b) f`; `n:int`;
    `k:int`; `&0`] COBAR_LONG_MAP) THEN
  REWRITE_TAC[INT_ADD_RID] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `l:graded_generator list` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`a:chain_complex`; `b:chain_complex`; `f:linear_map`;
    `n:int`; `l:graded_generator list`]
    (el 2 (CONJUNCTS COBAR_WORDS_LETTERS))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  REWRITE_TAC[cobar_long_filtration; IN_ELIM_THM] THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `v:generator` THEN
  DISCH_THEN(fun th -> DISCH_THEN(MP_TAC o MATCH_MP th)) THEN
  DISCH_THEN(X_CHOOSE_THEN `l':graded_generator list` STRIP_ASSUME_TAC)
  THEN EXISTS_TAC `l':graded_generator list` THEN
  ASM_REWRITE_TAC[INT_LE_REFL; GSYM ALL_EL] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d0:int` (X_CHOOSE_THEN `y0:generator`
    (X_CHOOSE_THEN `y1:generator` STRIP_ASSUME_TAC))) THEN
  UNDISCH_TAC `ALL (\y. match y with Deg d u -> &2 <= d) l` THEN
  REWRITE_TAC[GSYM ALL_EL] THEN DISCH_THEN(MP_TAC o SPEC `i:num`) THEN
  ASM_REWRITE_TAC[] THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV ["Deg"])) THEN
  REWRITE_TAC[]);;

(* the cobar of a homotopy takes k-long chains to k-long chains: it
   keeps the number of the letters, and writes letters of w, or h or
   g f of letters of w (the proof of Theorem cobarefhm, by Lemma
   cobarwords (c)) *)
let COBAR_HOMOTOPY_LONG = prove
 (`!a h gf.
     valid_map h /\ map_source h = a /\ map_target h = a /\
     map_degree h = &1 /\
     valid_map gf /\ map_source gf = a /\ map_target gf = a /\
     map_degree gf = &0
     ==> !n k y.
           y IN group_carrier (FST (complex_of (vertical_cobar a)) n) /\
           y IN cobar_long_filtration k
           ==> map_frag (cobar_homotopy (vertical_cobar a) h gf) n y IN
               cobar_long_filtration k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`n:int`; `k:int`] THEN
  MP_TAC(ISPECL [`vertical_cobar a`;
    `cobar_homotopy (vertical_cobar a) h gf`; `n:int`;
    `k:int`; `&0`] COBAR_LONG_MAP) THEN
  REWRITE_TAC[INT_ADD_RID] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `l:graded_generator list` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`a:chain_complex`; `h:linear_map`; `gf:linear_map`;
    `n:int`; `l:graded_generator list`]
    (el 3 (CONJUNCTS COBAR_WORDS_LETTERS))) THEN
  ASM_REWRITE_TAC[cobar_letters; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[cobar_long_filtration; IN_ELIM_THM] THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `v:generator` THEN
  DISCH_THEN(fun th -> DISCH_THEN(fun th' -> MP_TAC(MATCH_MP
    th th') THEN
    FIRST_X_ASSUM(MP_TAC o C MATCH_MP th'))) THEN
  DISCH_THEN(X_CHOOSE_THEN `l'':graded_generator list` STRIP_ASSUME_TAC)
  THEN DISCH_THEN(X_CHOOSE_THEN `l':graded_generator list`
    STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `l'':graded_generator list = l'` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[injectivity "generator"]; ALL_TAC] THEN
  EXISTS_TAC `l':graded_generator list` THEN
  ASM_REWRITE_TAC[INT_LE_REFL] THEN
  UNDISCH_TAC `ALL (\y. match y with Deg d u -> &2 <= d) l` THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> can (find_term ((=) `MEM:
    graded_generator->graded_generator list->bool`)) (concl th) &&
    not(is_forall(concl th)))) THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `z:graded_generator` THEN
  DISCH_THEN(fun th -> DISCH_THEN(MP_TAC o MATCH_MP th)) THEN
  STRIP_TAC THENL
   [ASM_SIMP_TAC[];
    FIRST_X_ASSUM(MP_TAC o SPEC `Deg d0 y0`) THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV ["Deg"])) THEN
    INT_ARITH_TAC;
    FIRST_X_ASSUM(MP_TAC o SPEC `Deg d0 y0`) THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV ["Deg"])) THEN
    INT_ARITH_TAC]);;

(* the horizontal differential takes the k-long chains of the vertical
   cobar complex of a coalgebra without generators of degree 1 to
   (k + 1)-long chains (the proof of Theorem cobarefhm, by Lemma
   cobarwords (c)) *)
let HORIZONTAL_COBAR_LONG = prove
 (`!clgb.
     valid_coalgebra clgb /\
     (!x. ~complex_member (coalgebra_complex clgb) (&1) x)
     ==> !n k y.
           y IN group_carrier (FST (complex_of (vertical_cobar
             (coalgebra_complex clgb))) n) /\
           y IN cobar_long_filtration k
           ==> map_frag (horizontal_cobar_differential
                 (vertical_cobar (coalgebra_complex clgb)) clgb) n y IN
               cobar_long_filtration (k + &1)`,
  GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`n:int`; `k:int`] THEN
  MP_TAC(SPEC `coalgebra_complex clgb` DEGREE_ONE_CYCLES_EMPTY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC `clgb:coalgebra` HORIZONTAL_COBAR_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`vertical_cobar (coalgebra_complex clgb)`;
    `horizontal_cobar_differential
      (vertical_cobar (coalgebra_complex clgb)) clgb`; `n:int`;
    `k:int`; `&1`] COBAR_LONG_MAP) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `l:graded_generator list` THEN STRIP_TAC THEN
  REWRITE_TAC[INT_OF_NUM_SUC; GSYM ADD1] THEN
  MATCH_MP_TAC COBAR_LETTERS_LONG THEN
  MAP_EVERY EXISTS_TAC [`coalgebra_complex clgb`; `n - &1`] THEN
  ASM_SIMP_TAC[COBAR_WORDS_LETTERS] THEN
  MP_TAC(ISPECL [`horizontal_cobar_differential
    (vertical_cobar (coalgebra_complex clgb)) clgb`; `n:int`;
    `frag_of (Allp l)`] MAP_FRAG_IN_CARRIER) THEN
  ASM_SIMP_TAC[HORIZONTAL_COBAR_CLAUSES; CARRIER_CLAUSES;
    INT_ARITH `n + -- &1 = n - &1`; ADD1; COBAR_WORDS_LETTERS]);;

(* the left reduction of perturb_equivalence_with_left is that of the
   easy perturbation lemma (Theorem otherpl (a)): its top is the top of
   the equivalence perturbed by g dl f, with f and g of the left
   reduction, and its f is the old f *)
let PERTURB_EQUIVALENCE_WITH_LEFT_LEFT = prove
 (`!e dl b new_left tb rb.
     valid_equivalence e /\
     valid_map dl /\ map_degree dl = -- &1 /\
     complex_member (map_source dl) =
     complex_member (equivalence_left e) /\
     complex_member (map_target dl) =
     complex_member (equivalence_left e) /\
     valid_complex new_left /\
     complex_member new_left = complex_member (equivalence_left e) /\
     (!n x. complex_member (equivalence_left e) n x
            ==> chain_of (differential new_left n x) =
                frag_add (chain_of (differential
                  (equivalence_left e) n x))
                  (chain_of (apply_map_generator dl n x)))
     ==> ?tdl.
           equivalence_top
             (perturb_equivalence_with_left e (Pert dl b) new_left tb
                rb) =
           perturbed_complex (equivalence_top e) tdl /\
           valid_map tdl /\ map_degree tdl = -- &1 /\
           complex_member (map_source tdl) =
           complex_member (equivalence_top e) /\
           complex_member (map_target tdl) =
           complex_member (equivalence_top e) /\
           (!n x.
              x IN group_carrier (FST (complex_of
                (equivalence_top e)) n)
              ==> map_frag tdl n x =
                  map_frag (reduction_g (left_reduction e)) (n - &1)
                    (map_frag dl n
                       (map_frag (reduction_f (left_reduction e)) n
                          x))) /\
           (!n. map_frag (reduction_f (left_reduction
                  (perturb_equivalence_with_left e (Pert dl b) new_left
                     tb rb))) n =
                map_frag (reduction_f (left_reduction e)) n)`,
  GEN_TAC THEN
  X_CHOOSE_THEN `l:reduction` (X_CHOOSE_THEN `r:reduction` SUBST1_TAC)
    (ISPEC `e:equivalence` (cases "equivalence")) THEN
  MAP_EVERY (fun (t,vs) ->
    X_CHOOSE_THEN (el 0 vs) (X_CHOOSE_THEN (el 1 vs) (X_CHOOSE_THEN
      (el 2 vs) (X_CHOOSE_THEN (el 3 vs) (X_CHOOSE_THEN (el 4 vs)
        SUBST1_TAC)))) (ISPEC t (cases "reduction")))
   [`l:reduction`, [`c:chain_complex`; `d:chain_complex`;
                    `f:linear_map`; `g:linear_map`; `h:linear_map`];
    `r:reduction`, [`c':chain_complex`; `e:chain_complex`;
                    `f2:linear_map`; `g2:linear_map`;
                    `h2:linear_map`]] THEN
  REWRITE_TAC[valid_equivalence; equivalence_left; equivalence_right;
              equivalence_top; reduction_top; reduction_bottom;
              left_reduction; reduction_f; reduction_g] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:chain_complex`; `d:chain_complex`; `f:linear_map`;
    `g:linear_map`; `h:linear_map`; `dl:linear_map`;
    `b:int->generator->int`; `new_left:chain_complex`;
    `tb:int->generator->int`]
    VALID_EASY_PERTURBATION_LEMMA_WITH_BOTTOM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f':linear_map` (X_CHOOSE_THEN
    `g':linear_map`
    (X_CHOOSE_THEN `h':linear_map` (X_CHOOSE_THEN `tdl:linear_map`
      STRIP_ASSUME_TAC)))) THEN
  EXISTS_TAC `tdl:linear_map` THEN
  REWRITE_TAC[perturb_equivalence_with_left] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  REWRITE_TAC[UNWIND_THM1; UNWIND_THM2; EXISTS_UNIQUE_REFL; SELECT_REFL;
              EXISTS_REFL; injectivity "equivalence"] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ASM_REWRITE_TAC[reduction_top; equivalence_top; left_reduction;
    reduction_f]);;

(* ------------------------------------------------------------------------- *)
(* Theorem "VALID_COBAR_EFHM".                                               *)
(* ------------------------------------------------------------------------- *)

(* Theorem cobarefhm, bp-m8.tex: for a valid coalgebra whose complex has
   no generators of degree 1, and a valid effective homology Efhm e b of
   that complex whose top has no differential in degree 1 and whose
   effective complex has no generators of degree 1, cobar_efhm is a valid
   effective homology of cobar clgb, and (a) its basis in degree n
   consists of the words of degree n whose letters are generators of b of
   degrees from 2 to n + 1 (none for n < 0); (b) the top of its
   equivalence has the members of vertical_cobar c, for the top c of e,
   and the differential d_v + g d_h f on the chains, and the map f of its
   left reduction is f, where f and g are the cobar maps of the left
   reduction of e *)
let VALID_COBAR_EFHM = prove
 (`!clgb e b.
     valid_coalgebra clgb /\
     (!x. ~complex_member (coalgebra_complex clgb) (&1) x) /\
     valid_efhm (Efhm e b) /\
     efhm_complex (Efhm e b) = coalgebra_complex clgb /\
     degree_one_cycles (equivalence_top e) /\
     (!x. ~complex_member (effective_complex b) (&1) x)
     ==> valid_efhm (cobar_efhm clgb (cobar clgb) (Efhm e b)) /\
         efhm_complex (cobar_efhm clgb (cobar clgb) (Efhm e b)) =
         cobar clgb /\
         (!n w. MEM w (basis (efhm_effective
                                (cobar_efhm clgb (cobar clgb)
                                  (Efhm e b)))
                         n) <=>
                &0 <= n /\
                ?l. w = Allp l /\ cobar_word_degree l = n /\
                    ALL (\y. match y with
                               Deg d u -> &2 <= d /\ d <= n + &1 /\
                                          complex_member
                                            (effective_complex
                                              b) d u) l) /\
         complex_member
           (equivalence_top (efhm_equivalence
              (cobar_efhm clgb (cobar clgb) (Efhm e b)))) =
         complex_member (vertical_cobar (equivalence_top e)) /\
         (!n x.
            x IN group_carrier
                   (FST (complex_of (vertical_cobar
                     (equivalence_top e))) n)
            ==> SND (complex_of (equivalence_top (efhm_equivalence
                       (cobar_efhm clgb (cobar clgb) (Efhm e
                         b))))) n x =
                frag_add
                  (SND (complex_of (vertical_cobar
                    (equivalence_top e))) n
                     x)
                  (map_frag (cobar_map
                               (vertical_cobar (equivalence_left e))
                               (vertical_cobar (equivalence_top e))
                               (reduction_g (left_reduction
                                 e))) (n - &1)
                     (map_frag (horizontal_cobar_differential
                                  (vertical_cobar (equivalence_left e))
                                  clgb) n
                        (map_frag (cobar_map
                                     (vertical_cobar
                                       (equivalence_top e))
                                     (vertical_cobar
                                       (equivalence_left e))
                                     (reduction_f (left_reduction e))) n
                           x)))) /\
         (!n x.
            x IN group_carrier
                   (FST (complex_of (vertical_cobar
                     (equivalence_top e))) n)
            ==> map_frag (reduction_f (left_reduction (efhm_equivalence
                            (cobar_efhm clgb (cobar clgb) (Efhm e
                              b))))) n x =
                map_frag (cobar_map (vertical_cobar (equivalence_top e))
                            (vertical_cobar (equivalence_left e))
                            (reduction_f (left_reduction e))) n x)`,
  REPEAT GEN_TAC THEN
  X_CHOOSE_THEN `l:reduction` (X_CHOOSE_THEN `rr:reduction` SUBST1_TAC)
    (ISPEC `e:equivalence` (cases "equivalence")) THEN
  MAP_EVERY (fun (t,vs) ->
    X_CHOOSE_THEN (el 0 vs) (X_CHOOSE_THEN (el 1 vs) (X_CHOOSE_THEN
      (el 2 vs) (X_CHOOSE_THEN (el 3 vs) (X_CHOOSE_THEN (el 4 vs)
        SUBST1_TAC)))) (ISPEC t (cases "reduction")))
   [`l:reduction`, [`c:chain_complex`; `a:chain_complex`;
                    `f:linear_map`; `g:linear_map`; `h:linear_map`];
    `rr:reduction`, [`c':chain_complex`; `r:chain_complex`;
                     `f':linear_map`; `g':linear_map`;
                     `h':linear_map`]] THEN
  REWRITE_TAC[valid_efhm; efhm_complex; efhm_equivalence;
    efhm_effective; valid_equivalence; equivalence_left;
    equivalence_right; equivalence_top; reduction_top;
    reduction_bottom; left_reduction; reduction_f; reduction_g] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    concl th = `c:chain_complex = c'`)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    concl th = `a = coalgebra_complex clgb`)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    concl th = `r = effective_complex b`)) THEN
  (* the complexes a and r have degree_one_cycles *)
  MP_TAC(SPEC `coalgebra_complex clgb` DEGREE_ONE_CYCLES_EMPTY) THEN
  MP_TAC(SPEC `effective_complex b` DEGREE_ONE_CYCLES_EMPTY) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(SPECL [`c:chain_complex`; `coalgebra_complex clgb`;
    `f:linear_map`;
    `g:linear_map`; `h:linear_map`] COBAR_REDUCTION_FACTS) THEN
  MP_TAC(SPECL [`c:chain_complex`; `effective_complex b`;
    `f':linear_map`;
    `g':linear_map`; `h':linear_map`] COBAR_REDUCTION_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  (* eb *)
  MP_TAC(SPEC `b:effective_chain_complex`
    VALID_EFFECTIVE_VERTICAL_COBAR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* ve *)
  MP_TAC(CONJUNCT2 COBAR_REDUCTION) THEN
  DISCH_THEN(MP_TAC o SPEC `Hmeq (Rdct c (coalgebra_complex clgb) f g h)
    (Rdct c (effective_complex b) f' g' h')`) THEN
  ASM_REWRITE_TAC[valid_equivalence; equivalence_left;
    equivalence_right; equivalence_top; reduction_top;
    reduction_bottom] THEN
  ABBREV_TAC `ve = cobar_equivalence (vertical_cobar
    (coalgebra_complex clgb))
    (vertical_cobar (effective_complex b)) (Hmeq (Rdct c
      (coalgebra_complex clgb) f g h) (Rdct c (effective_complex b) f'
      g' h'))` THEN
  STRIP_TAC THEN
  REWRITE_TAC[cobar_efhm] THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV ["Efhm"])) THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ASM_REWRITE_TAC[equivalence_left; reduction_bottom] THEN
  (* the maps of the reductions *)
  STRIP_ASSUME_TAC(REWRITE_RULE[valid_reduction; valid_chain_map]
    (ASSUME `valid_reduction (Rdct c (coalgebra_complex clgb) f
      g h)`)) THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[valid_reduction; valid_chain_map]
    (ASSUME `valid_reduction (Rdct c (effective_complex b) f' g' h')`))
  THEN
  (* the horizontal differential and the cobar construction *)
  MP_TAC(SPEC `clgb:coalgebra` HORIZONTAL_COBAR_MAP) THEN
  MP_TAC(SPEC `clgb:coalgebra` VALID_COBAR) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `cobar clgb = perturbed_complex
    (vertical_cobar (coalgebra_complex clgb))
    (horizontal_cobar_differential
      (vertical_cobar (coalgebra_complex clgb)) clgb)` ASSUME_TAC THENL
   [REWRITE_TAC[cobar; cobar_of_vertical]; ALL_TAC] THEN
  MP_TAC(ISPECL [`vertical_cobar (coalgebra_complex clgb)`;
    `horizontal_cobar_differential (vertical_cobar (coalgebra_complex
    clgb)) clgb`]
    PERTURBED_COMPLEX_PARTS) THEN
  ASM_REWRITE_TAC[HORIZONTAL_COBAR_CLAUSES] THEN
  REWRITE_TAC[GSYM(ASSUME `cobar clgb = perturbed_complex
    (vertical_cobar (coalgebra_complex clgb))
    (horizontal_cobar_differential
      (vertical_cobar (coalgebra_complex clgb)) clgb)`)] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `cobar clgb`)) THEN
  SUBGOAL_THEN
   `!n x. x IN group_carrier
             (FST (complex_of (vertical_cobar (coalgebra_complex
               clgb))) n)
          ==> map_frag (horizontal_cobar_differential (vertical_cobar
            (coalgebra_complex clgb)) clgb) n x IN group_carrier
                (FST (complex_of (vertical_cobar (coalgebra_complex
                  clgb)))
                   (n - &1))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`horizontal_cobar_differential (vertical_cobar
      (coalgebra_complex clgb)) clgb`; `n:int`; `x:generator frag`]
      MAP_FRAG_IN_CARRIER) THEN
    ASM_REWRITE_TAC[HORIZONTAL_COBAR_CLAUSES; INT_ARITH `n + --
      &1 = n - &1`];
    ALL_TAC] THEN
  (* the maps of ve *)
  SUBGOAL_THEN
   `reduction_f (left_reduction ve) =
    cobar_map (vertical_cobar c)
      (vertical_cobar (coalgebra_complex clgb)) f /\
    reduction_g (left_reduction ve) =
    cobar_map (vertical_cobar (coalgebra_complex clgb))
      (vertical_cobar c) g /\
    reduction_h (right_reduction ve) =
    cobar_homotopy (vertical_cobar c) h' (compose_maps g' f')`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "ve" THEN REWRITE_TAC[cobar_equivalence] THEN
    CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV ["Hmeq"])) THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    REWRITE_TAC[reduction_top; cobar_reduction] THEN
    CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV ["Rdct"])) THEN
    REWRITE_TAC[left_reduction; right_reduction; reduction_f;
      reduction_g; reduction_h];
    ALL_TAC] THEN
  (* U = h g d_h f on the long chains (the proof of Theorem cobarefhm):
     g d_h f adds a letter, of a degree of at least 2, and h keeps
     them *)
  MP_TAC(SPEC `clgb:coalgebra` HORIZONTAL_COBAR_LONG) THEN
  MP_TAC(ISPECL [`coalgebra_complex clgb`; `c:chain_complex`;
    `g:linear_map`] COBAR_MAP_LONG) THEN
  MP_TAC(ISPECL [`c:chain_complex`; `coalgebra_complex clgb`;
    `f:linear_map`] COBAR_MAP_LONG) THEN
  MP_TAC(ISPECL [`c:chain_complex`; `h':linear_map`;
    `compose_maps g' f'`] COBAR_HOMOTOPY_LONG) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `!n k y.
      y IN group_carrier (FST (complex_of (vertical_cobar
        (coalgebra_complex clgb))) n) /\
      y IN cobar_long_filtration k
      ==> map_frag (cobar_homotopy (vertical_cobar c) h'
            (compose_maps g' f')) (n - &1)
            (map_frag (cobar_map (vertical_cobar (coalgebra_complex
              clgb)) (vertical_cobar c) g) (n - &1)
              (map_frag (horizontal_cobar_differential (vertical_cobar
                (coalgebra_complex clgb)) clgb) n y)) IN
          group_carrier (FST (complex_of (vertical_cobar c)) n) /\
          map_frag (cobar_homotopy (vertical_cobar c) h'
            (compose_maps g' f')) (n - &1)
            (map_frag (cobar_map (vertical_cobar (coalgebra_complex
              clgb)) (vertical_cobar c) g) (n - &1)
              (map_frag (horizontal_cobar_differential (vertical_cobar
                (coalgebra_complex clgb)) clgb) n y)) IN
          cobar_long_filtration (k + &1)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    ABBREV_TAC `y1 = map_frag (horizontal_cobar_differential
      (vertical_cobar (coalgebra_complex clgb)) clgb) n y` THEN
    SUBGOAL_THEN
     `y1 IN group_carrier (FST (complex_of (vertical_cobar
        (coalgebra_complex clgb))) (n - &1)) /\
      y1 IN cobar_long_filtration (k + &1)`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "y1" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    ABBREV_TAC `y2 = map_frag (cobar_map (vertical_cobar
      (coalgebra_complex clgb)) (vertical_cobar c) g) (n - &1) y1` THEN
    SUBGOAL_THEN
     `y2 IN group_carrier (FST (complex_of (vertical_cobar c))
        (n - &1)) /\
      y2 IN cobar_long_filtration (k + &1)`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "y2" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`n - &1`; `y2:generator frag`] o
      check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `cobar_homotopy (vertical_cobar c) h'
          (compose_maps g' f')`)) (concl th) &&
        can (find_term ((=) `group_carrier:(generator frag)group->
          generator frag->bool`)) (concl th) &&
        not(can (find_term ((=) `cobar_long_filtration`)) (concl th))))
    THEN ASM_REWRITE_TAC[INT_SUB_ADD];
    ALL_TAC] THEN
  (* the bound: U^i of a word of k letters is (k + i)-long for i >= 1,
     so 0 for k + i > n (the proof of Theorem cobarefhm) *)
  SUBGOAL_THEN
   `!n x. complex_member (vertical_cobar c) n x
          ==> &0 <= cobar_bound n x /\
              ITER (num_of_int (cobar_bound n x))
                (\y. map_frag (cobar_homotopy (vertical_cobar c) h'
                       (compose_maps g' f')) (n - &1)
                       (map_frag (cobar_map (vertical_cobar
                          (coalgebra_complex clgb)) (vertical_cobar c)
                          g) (n - &1)
                          (map_frag (horizontal_cobar_differential
                            (vertical_cobar (coalgebra_complex clgb))
                            clgb) n
                             (map_frag (cobar_map (vertical_cobar c)
                               (vertical_cobar (coalgebra_complex
                                 clgb)) f) n y))))
                (frag_of x) = frag_0`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`n:int`; `x:generator`] THEN DISCH_TAC THEN
    FIRST_ASSUM(X_CHOOSE_THEN `l:graded_generator list`
      (SUBST_ALL_TAC o CONJUNCT1) o
        REWRITE_RULE[VERTICAL_COBAR_MEMBER]) THEN
    REWRITE_TAC[cobar_bound] THEN
    CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV ["Allp"])) THEN
    REWRITE_TAC[list_length] THEN
    SUBGOAL_THEN
     `!N. 1 <= N
          ==> ITER N
                (\y. map_frag (cobar_homotopy (vertical_cobar c) h'
                       (compose_maps g' f')) (n - &1)
                       (map_frag (cobar_map (vertical_cobar
                          (coalgebra_complex clgb)) (vertical_cobar c)
                          g) (n - &1)
                          (map_frag (horizontal_cobar_differential
                            (vertical_cobar (coalgebra_complex clgb))
                            clgb) n
                             (map_frag (cobar_map (vertical_cobar c)
                               (vertical_cobar (coalgebra_complex
                                 clgb)) f) n y))))
                (frag_of (Allp l)) IN
              group_carrier (FST (complex_of (vertical_cobar c)) n) /\
              ITER N
                (\y. map_frag (cobar_homotopy (vertical_cobar c) h'
                       (compose_maps g' f')) (n - &1)
                       (map_frag (cobar_map (vertical_cobar
                          (coalgebra_complex clgb)) (vertical_cobar c)
                          g) (n - &1)
                          (map_frag (horizontal_cobar_differential
                            (vertical_cobar (coalgebra_complex clgb))
                            clgb) n
                             (map_frag (cobar_map (vertical_cobar c)
                               (vertical_cobar (coalgebra_complex
                                 clgb)) f) n y))))
                (frag_of (Allp l)) IN
              cobar_long_filtration (&(LENGTH l) + &N)`
    ASSUME_TAC THENL
     [INDUCT_TAC THEN REWRITE_TAC[ARITH_RULE `~(1 <= 0)`] THEN
      DISCH_TAC THEN REWRITE_TAC[ITER; GSYM INT_OF_NUM_SUC] THEN
      REWRITE_TAC[INT_ADD_ASSOC] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_CASES_TAC `N = 0` THENL
       [ASM_REWRITE_TAC[ITER; INT_ADD_RID] THEN
        SUBGOAL_THEN
         `frag_of (Allp l) IN group_carrier (FST (complex_of
            (vertical_cobar c)) n)`
        ASSUME_TAC THENL [ASM_SIMP_TAC[CARRIER_CLAUSES]; ALL_TAC] THEN
        ASM_SIMP_TAC[] THEN MATCH_MP_TAC COBAR_LETTERS_LONG THEN
        MAP_EVERY EXISTS_TAC [`coalgebra_complex clgb`; `n:int`] THEN
        ASM_SIMP_TAC[COBAR_WORDS_LETTERS];
        ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `&0 <= int_max (&1) ((n - &(LENGTH (l:graded_generator list))) +
        &1)`
    ASSUME_TAC THENL [INT_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `N = num_of_int (int_max (&1)
      ((n - &(LENGTH (l:graded_generator list))) + &1))` THEN
    SUBGOAL_THEN `&N = int_max (&1)
      ((n - &(LENGTH (l:graded_generator list))) + &1)` ASSUME_TAC THENL
     [EXPAND_TAC "N" THEN ASM_SIMP_TAC[INT_OF_NUM_OF_INT]; ALL_TAC] THEN
    SUBGOAL_THEN `1 <= N /\ n < &(LENGTH (l:graded_generator list)) +
      &N` STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN ASM_REWRITE_TAC[] THEN
      INT_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC COBAR_LONG_ZERO THEN
    MAP_EVERY EXISTS_TAC [`c:chain_complex`; `n:int`;
      `&(LENGTH (l:graded_generator list)) + &N`] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* Theorem "Other perturbation lemmas" (d) *)
  SUBGOAL_THEN
   `!n x. complex_member (vertical_cobar (coalgebra_complex clgb)) n x
          ==> chain_of (differential (cobar clgb) n x) =
              frag_add (chain_of (differential
                (vertical_cobar (coalgebra_complex clgb)) n x))
                (chain_of (apply_map_generator
                  (horizontal_cobar_differential (vertical_cobar
                  (coalgebra_complex clgb)) clgb) n x))`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  MAP_EVERY (fun th -> MP_TAC(SPECL [`ve:equivalence`;
    `horizontal_cobar_differential (vertical_cobar (coalgebra_complex
      clgb)) clgb`; `cobar_bound`; `cobar clgb`; `cobar_bound`;
    `cobar_bound`] th))
   [PERTURB_EQUIVALENCE_WITH_LEFT_LEFT;
    PERTURB_EQUIVALENCE_WITH_LEFT_TOP;
    VALID_PERTURB_EQUIVALENCE_WITH_LEFT] THEN
  ASM_REWRITE_TAC[HORIZONTAL_COBAR_CLAUSES] THEN
  ABBREV_TAC `pe = perturb_equivalence_with_left ve
    (Pert (horizontal_cobar_differential (vertical_cobar
      (coalgebra_complex clgb)) clgb) cobar_bound) (cobar clgb)
      cobar_bound cobar_bound` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `dl':linear_map` STRIP_ASSUME_TAC))) THEN
  DISCH_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `tdl:linear_map` STRIP_ASSUME_TAC) THEN
  (* the right complex: valid, with the members of the vertical cobar
     of the effective complex *)
  SUBGOAL_THEN `valid_complex (equivalence_right pe) /\
    complex_member (equivalence_right pe) =
    complex_member (vertical_cobar (effective_complex b))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[VALID_EQUIVALENCE_COMPLEXES; PERTURBED_COMPLEX_PARTS];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `equivalence_right pe`)) THEN
  MP_TAC(ASSUME `valid_effective (effective_vertical_cobar b)`) THEN
  REWRITE_TAC[VALID_EFFECTIVE_ALT] THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  ASM_REWRITE_TAC[valid_efhm; efhm_complex; efhm_equivalence;
    efhm_effective; EFFECTIVE_CHAIN_COMPLEX_PARTS] THEN
  REPEAT CONJ_TAC THEN
  TRY(MATCH_MP_TAC VALID_EFFECTIVE_CHAIN_COMPLEX THEN
      ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  (* (b): the differential of the top, d_v + g d_h f *)
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`vertical_cobar c`; `tdl:linear_map`]
    PERTURBED_COMPLEX_PARTS) THEN
  ASM_SIMP_TAC[VALID_VERTICAL_COBAR] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`vertical_cobar c`;
    `perturbed_complex (vertical_cobar c) tdl`; `tdl:linear_map`;
    `n:int`; `x:generator frag`] PERTURBED_DIFFERENTIAL) THEN
  ASM_SIMP_TAC[]);;
