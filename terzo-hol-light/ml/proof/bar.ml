(* ========================================================================= *)
(* The bar construction (blueprint, section "Classifying spaces and          *)
(* Eilenberg-MacLane spaces", subsection "The bar construction"): bar words, *)
(* the vertical bar complex and the bar construction of an algebra are       *)
(* valid, the bar of a reduction and of an equivalence, and the effective    *)
(* homology of the bar construction.                                         *)
(* ========================================================================= *)

needs "proof/algebras.ml";;

(* [x | w]: the chain of words of degree d + 1 + k that puts the letters
   of the chain x (of degree d) before the words of the chain w (of
   degree k), bilinear in x and w *)
let bar_prefix_frag = new_definition
  `bar_prefix_frag d x w =
     frag_extend (\c.
       frag_extend (\v. match v with
                          Abar ws -> frag_of (Abar (CONS (Deg d c) ws))
                        | _ -> frag_0) w) x`;;

(* m(x, w): the product of the chain x of degree d into the first letter
   of the words of w, m(x, []) = 0 and m(x, [y | w]) = [x . y | w] *)
let bar_multiply = new_definition
  `bar_multiply mu d x w =
     frag_extend (\v. match v with
                        Abar ws ->
                          (match ws with
                             [] -> frag_0
                           | CONS l ws' ->
                               (match l with
                                  Deg e y ->
                                    bar_prefix_frag (d + e)
                                      (map_frag mu (d + e)
                                         (tensor_frag d e x
                                           (frag_of y)))
                                      (frag_of (Abar ws'))))
                      | _ -> frag_0) w`;;

(* the chains of words of exactly j letters *)
let bar_letters = new_definition
  `bar_letters j =
     {c | !v. v IN frag_support c ==> ?l. v = Abar l /\ LENGTH l = j}`;;

(* the degree of a bar word, with an accumulator *)
let BAR_WORD_DEGREE_ACC = prove
 (`!l acc.
     list_fold_left (\acc x. match x with Deg d y -> add_int
       acc (d + &1))
       acc l = acc + bar_word_degree l`,
  LIST_INDUCT_TAC THEN
    REWRITE_TAC[bar_word_degree; list_fold_left] THENL
   [INT_ARITH_TAC; ALL_TAC] THEN
  POP_ASSUM(fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPEC `h:graded_generator` (CONJUNCT1 (CONJUNCT2 (cases
    "generator")))) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN REWRITE_TAC[add_int] THEN
  INT_ARITH_TAC);;

(* the degree of a bar word: each letter of degree d adds d + 1 *)
let BAR_WORD_DEGREE_CLAUSES = prove
 (`bar_word_degree [] = &0 /\
   (!d a l. bar_word_degree (CONS (Deg d a) l) =
            (d + &1) + bar_word_degree l)`,
  REWRITE_TAC[bar_word_degree; list_fold_left] THEN
  REWRITE_TAC[BAR_WORD_DEGREE_ACC] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN REWRITE_TAC[add_int] THEN
  INT_ARITH_TAC);;

(* the members of the vertical bar complex *)
let VERTICAL_BAR_MEMBER = prove
 (`!a n w.
     complex_member (vertical_bar a) n w <=>
     ?l. w = Abar l /\
         ALL (\x. match x with Deg d y -> d >= &1
           /\ complex_member a d y)
           l /\
         bar_word_degree l = n`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[vertical_bar; chain_complex; LET_DEF; LET_END_DEF;
    complex_member] THEN
  MP_TAC(ISPEC `w:generator` (CONJUNCT1 (cases "generator"))) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  REWRITE_TAC[distinctness "generator"; injectivity "generator"] THEN
  MESON_TAC[]);;

(* the condition on the letters of a bar word, letter by letter *)
let ALL_BAR_LETTERS = prove
 (`(!a. ALL (\x. match x with Deg d y -> d >= &1
   /\ complex_member a d y)
          [] <=> T) /\
   (!a d y t.
      ALL (\x. match x with Deg d y -> d >= &1 /\ complex_member a d y)
        (CONS (Deg d y) t) <=>
      d >= &1 /\ complex_member a d y /\
      ALL (\x. match x with Deg d y -> d >= &1
        /\ complex_member a d y) t)`,
  REWRITE_TAC[ALL; CONJ_ASSOC]);;

(* a word whose letters have degrees at least 1 has a degree at least
   twice its length *)
let BAR_WORD_DEGREE_LOWER = prove
 (`!a l. ALL (\x. match x with Deg d y -> d >= &1
   /\ complex_member a d y)
           l
         ==> &2 * &(LENGTH l) <= bar_word_degree l`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ALL_BAR_LETTERS; LENGTH; BAR_WORD_DEGREE_CLAUSES] THENL
   [INT_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPEC `h:graded_generator` (CONJUNCT1 (CONJUNCT2 (cases
    "generator")))) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[BAR_WORD_DEGREE_CLAUSES;
    ALL_BAR_LETTERS] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
  UNDISCH_TAC `a0 >= &1` THEN
  REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN INT_ARITH_TAC);;

(* the functions in bar_prefix and bar_prefix_frag on a word *)
let BAR_PREFIX_ON_WORD = prove
 (`(!d c ws. (\v. match v with
                    Abar ws -> frag_of (Abar (CONS (Deg d c) ws))
                  | _ -> frag_0) (Abar ws) =
             frag_of (Abar (CONS (Deg d c) ws))) /\
   (!d a c b ws. (\(b,w). match w with
                            Abar ws -> (multiply_int a b,
                                        Abar (CONS (Deg d c) ws))
                          | _ -> (&0,w)) (b,Abar ws) =
                 (multiply_int a b,Abar (CONS (Deg d c) ws)))`,
  REPEAT STRIP_TAC THEN
  CONV_TAC(LAND_CONV(GEN_BETA_CONV THENC MATCH_CONV)) THEN
  REWRITE_TAC[injectivity "generator"] THEN
  CONV_TAC(TOP_DEPTH_CONV UNWIND_CONV) THEN
  REWRITE_TAC[EXISTS_UNIQUE_REFL; SELECT_REFL]);;

(* the terms of bar_prefix for one letter c with coefficient a: their
   chain and their generators, when the generators of k are words *)
let BAR_PREFIX_ROW = prove
 (`!d a c k.
     (!b w. MEM (b,w) k ==> ?ws. w = Abar ws)
     ==> terms_chain
           (MAP (\(b,w). match w with
                           Abar ws -> (multiply_int a b,
                                       Abar (CONS (Deg d c) ws))
                         | _ -> (&0,w)) k) =
         frag_cmul a
           (frag_extend (\v. match v with
                               Abar ws -> frag_of (Abar (CONS
                                 (Deg d c) ws))
                             | _ -> frag_0) (terms_chain k)) /\
         (!e g. MEM (e,g)
                  (MAP (\(b,w). match w with
                                  Abar ws -> (multiply_int a b,
                                              Abar (CONS (Deg d c) ws))
                                | _ -> (&0,w)) k)
                ==> ?b ws. MEM (b,Abar ws) k /\
                           g = Abar (CONS (Deg d c) ws))`,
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
    FRAG_EXTEND_OF; PAIR_EQ; BAR_PREFIX_ON_WORD] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[multiply_int] THEN CONV_TAC FRAG_MODULE; ALL_TAC] THEN
  ASM_MESON_TAC[]);;

(* the terms of bar_prefix: their chain and their generators, when the
   generators of k are words *)
let BAR_PREFIX_TERMS = prove
 (`!d l k.
     (!b w. MEM (b,w) k ==> ?ws. w = Abar ws)
     ==> terms_chain
           (list_concat_map (\(a,c).
              MAP (\(b,w). match w with
                             Abar ws -> (multiply_int a b,
                                         Abar (CONS (Deg d c) ws))
                           | _ -> (&0,w)) k) l) =
         bar_prefix_frag d (terms_chain l) (terms_chain k) /\
         (!e g. MEM (e,g)
                  (list_concat_map (\(a,c).
                     MAP (\(b,w). match w with
                                    Abar ws -> (multiply_int a b,
                                                Abar (CONS
                                                  (Deg d c) ws))
                                  | _ -> (&0,w)) k) l)
                ==> ?a c b ws. MEM (a,c) l /\ MEM (b,Abar ws) k /\
                               g = Abar (CONS (Deg d c) ws))`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[list_concat_map; terms_chain; bar_prefix_frag;
    FRAG_EXTEND_0; MEM] THEN
  STRUCT_CASES_TAC(ISPEC `h:int#generator` PAIR_SURJECTIVE) THEN
  CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `k:(int#generator)list`) THEN
  ASM_REWRITE_TAC[bar_prefix_frag] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`d:int`; `x:int`; `y:generator`;
    `k:(int#generator)list`] BAR_PREFIX_ROW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[TERMS_CHAIN_APPEND; FRAG_EXTEND_ADD; FRAG_EXTEND_CMUL;
    FRAG_EXTEND_OF; MEM_APPEND; PAIR_EQ] THEN
  ASM_MESON_TAC[]);;

(* bar_prefix of valid combinations is valid, with the chain [x | y] *)
let BAR_PREFIX_COMBINATION = prove
 (`!a d m x y.
     &1 <= d /\ combination_in (complex_member a) d x /\
     combination_in (complex_member (vertical_bar a)) m y
     ==> combination_in (complex_member (vertical_bar a))
           (d + &1 + m) (bar_prefix x y) /\
         chain_of (bar_prefix x y) =
         bar_prefix_frag d (chain_of x) (chain_of y)`,
  REPEAT GEN_TAC THEN
  COMBINATION_CASES_TAC `x:combination` `p:int`
    `l:(int#generator)list` THEN
  COMBINATION_CASES_TAC `y:combination` `q:int`
    `k:(int#generator)list` THEN
  REWRITE_TAC[combination_in] THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM SUBST_ALL_TAC) THEN
  REWRITE_TAC[bar_prefix] THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTRUCTOR_CONV [`Cmbn`])) THEN
  SUBGOAL_THEN `!b w. MEM (b,w) (k:(int#generator)list)
    ==> ?ws. w = Abar ws`
    ASSUME_TAC THENL
   [ASM_MESON_TAC[VERTICAL_BAR_MEMBER]; ALL_TAC] THEN
  MP_TAC(SPECL [`d:int`; `l:(int#generator)list`;
    `k:(int#generator)list`] BAR_PREFIX_TERMS) THEN
  ASM_REWRITE_TAC[chain_of] THEN STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) COMBINATION_OF_TERMS o
    lhand o snd) THEN
  ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`e:int`; `t:generator`] THEN
    DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o C MATCH_MP th)) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[VERTICAL_BAR_MEMBER] THEN
    EXISTS_TAC `CONS (Deg d c) ws` THEN
    REWRITE_TAC[ALL_BAR_LETTERS; BAR_WORD_DEGREE_CLAUSES] THEN
    SUBGOAL_THEN `complex_member a d c /\
                  complex_member (vertical_bar a) m (Abar ws)`
    MP_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[VERTICAL_BAR_MEMBER; injectivity "generator"] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[GE] THEN ASM_INT_ARITH_TAC;
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Lemma "Bar words".                                                        *)
(* ------------------------------------------------------------------------- *)

(* (a) the members of the vertical bar complex have a degree that is not
   negative and not 1, the only member of degree 0 is [], and
   bar_prefix of valid combinations is valid, with the chain [x | y] *)
let BAR_WORDS_MEMBERS = prove
 (`!a. valid_complex a /\ degree_one_cycles a
       ==> (!n w. complex_member (vertical_bar a) n w
                  ==> &0 <= n /\ ~(n = &1)) /\
           (!w. complex_member (vertical_bar a) (&0) w
             <=> w = Abar []) /\
           (!d m x y.
              &1 <= d /\ combination_in (complex_member a) d x /\
              combination_in (complex_member (vertical_bar a)) m y
              ==> combination_in (complex_member (vertical_bar a))
                    (d + &1 + m) (bar_prefix x y) /\
                  chain_of (bar_prefix x y) =
                  bar_prefix_frag d (chain_of x) (chain_of y))`,
  GEN_TAC THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[VERTICAL_BAR_MEMBER] THEN REPEAT GEN_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `l:graded_generator list` STRIP_ASSUME_TAC)
    THEN FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP BAR_WORD_DEGREE_LOWER) THEN
    SPEC_TAC(`l:graded_generator list`,`l:graded_generator list`) THEN
    LIST_INDUCT_TAC THEN
      REWRITE_TAC[LENGTH; BAR_WORD_DEGREE_CLAUSES] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN
    MP_TAC(ISPEC `h:graded_generator` (CONJUNCT1 (CONJUNCT2 (cases
      "generator")))) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[BAR_WORD_DEGREE_CLAUSES] THEN
    INT_ARITH_TAC;
    REWRITE_TAC[VERTICAL_BAR_MEMBER] THEN GEN_TAC THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `l:graded_generator list`
        STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[injectivity "generator"] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP BAR_WORD_DEGREE_LOWER) THEN
      ASM_REWRITE_TAC[] THEN
      SPEC_TAC(`l:graded_generator list`,`l:graded_generator list`) THEN
      LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; NOT_CONS_NIL] THEN
      REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN INT_ARITH_TAC;
      DISCH_THEN SUBST1_TAC THEN EXISTS_TAC `[]:graded_generator list`
      THEN REWRITE_TAC[ALL; BAR_WORD_DEGREE_CLAUSES]];
    MATCH_ACCEPT_TAC(SPEC `a:chain_complex` BAR_PREFIX_COMBINATION)]);;

(* bar_prefix_frag on generators, and its linearity in each argument *)
let BAR_PREFIX_FRAG_CLAUSES = prove
 (`(!d c ws. bar_prefix_frag d (frag_of c) (frag_of (Abar ws)) =
             frag_of (Abar (CONS (Deg d c) ws))) /\
   (!d (f:A->generator frag) u w.
      bar_prefix_frag d (frag_extend f u) w =
      frag_extend (\a. bar_prefix_frag d (f a) w) u) /\
   (!d (g:A->generator frag) x v.
      bar_prefix_frag d x (frag_extend g v) =
      frag_extend (\b. bar_prefix_frag d x (g b)) v) /\
   (!d w. bar_prefix_frag d frag_0 w = frag_0) /\
   (!d x. bar_prefix_frag d x frag_0 = frag_0) /\
   (!d x1 x2 w. bar_prefix_frag d (frag_add x1 x2) w =
                frag_add (bar_prefix_frag d x1 w)
                  (bar_prefix_frag d x2 w)) /\
   (!d x1 x2 w. bar_prefix_frag d (frag_sub x1 x2) w =
                frag_sub (bar_prefix_frag d x1 w)
                  (bar_prefix_frag d x2 w)) /\
   (!d x w. bar_prefix_frag d (frag_neg x) w =
            frag_neg (bar_prefix_frag d x w)) /\
   (!d k x w. bar_prefix_frag d (frag_cmul k x) w =
              frag_cmul k (bar_prefix_frag d x w)) /\
   (!d x w1 w2. bar_prefix_frag d x (frag_add w1 w2) =
                frag_add (bar_prefix_frag d x w1)
                  (bar_prefix_frag d x w2)) /\
   (!d x w1 w2. bar_prefix_frag d x (frag_sub w1 w2) =
                frag_sub (bar_prefix_frag d x w1)
                  (bar_prefix_frag d x w2)) /\
   (!d x w. bar_prefix_frag d x (frag_neg w) =
            frag_neg (bar_prefix_frag d x w)) /\
   (!d k x w. bar_prefix_frag d x (frag_cmul k w) =
              frag_cmul k (bar_prefix_frag d x w))`,
  REWRITE_TAC[bar_prefix_frag; FRAG_EXTEND_OF; FRAG_EXTEND_FRAG_EXTEND;
    FRAG_EXTEND_0; FRAG_EXTEND_ADD; FRAG_EXTEND_SUB; FRAG_EXTEND_NEG;
    FRAG_EXTEND_CMUL; FRAG_EXTEND_POINTWISE; BAR_PREFIX_ON_WORD] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[FRAG_EXTEND_SWAP];
    MATCH_MP_TAC FRAG_EXTEND_EQ_0 THEN REWRITE_TAC[]]);;

(* bar_prefix_frag as the linear extension of its values on generators
   in each argument *)
let BAR_PREFIX_FRAG_GENERATORS = prove
 (`(!d x w. bar_prefix_frag d x w =
            frag_extend (\c. bar_prefix_frag d (frag_of c) w) x) /\
   (!d x w. bar_prefix_frag d x w =
            frag_extend (\v. bar_prefix_frag d x (frag_of v)) w)`,
  CONJ_TAC THEN REPEAT GEN_TAC THENL
   [GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [FRAG_EXPANSION];
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [FRAG_EXPANSION]] THEN
  REWRITE_TAC[BAR_PREFIX_FRAG_CLAUSES]);;

(* the chain of bar_prefix x y, when the generators of y are words *)
let CHAIN_OF_BAR_PREFIX = prove
 (`!x y. (!b w. MEM (b,w) (combination_terms y) ==> ?ws. w = Abar ws)
         ==> chain_of (bar_prefix x y) =
             bar_prefix_frag (combination_degree x) (chain_of x)
               (chain_of y)`,
  REPEAT GEN_TAC THEN
  COMBINATION_CASES_TAC `x:combination` `d:int`
    `l:(int#generator)list` THEN
  COMBINATION_CASES_TAC `y:combination` `m:int`
    `k:(int#generator)list` THEN
  REWRITE_TAC[combination_terms; combination_degree; bar_prefix] THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTRUCTOR_CONV [`Cmbn`])) THEN
  REWRITE_TAC[combination_of_terms; chain_of; NORMALIZE_TERMS] THEN
  MESON_TAC[BAR_PREFIX_TERMS]);;

(* bar_prefix x y is a valid combination of words, also for a letter
   chain x of degree 0 that is 0 *)
let BAR_PREFIX_VALID = prove
 (`!a d m x y.
     combination_in (complex_member a) d x /\
     combination_in (complex_member (vertical_bar a)) m y /\
     (&1 <= d \/ chain_of x = frag_0)
     ==> combination_in (complex_member (vertical_bar a)) (d + &1 + m)
           (bar_prefix x y) /\
         chain_of (bar_prefix x y) =
         bar_prefix_frag d (chain_of x) (chain_of y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      DISJ_CASES_TAC)) THENL
   [ASM_MESON_TAC[BAR_PREFIX_COMBINATION]; ALL_TAC] THEN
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
  REWRITE_TAC[bar_prefix] THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTRUCTOR_CONV [`Cmbn`])) THEN
  REWRITE_TAC[list_concat_map; combination_of_terms; combination_in;
    chain_of; terms_chain; BAR_PREFIX_FRAG_CLAUSES] THEN
  MESON_TAC[NORMALIZE_TERMS; MEM; terms_chain]);;

(* the differential of the vertical bar complex on words: 0 on [] and
   d [a1 | w] = - [d a1 | w] + (-1)^(d1 + 1) [a1 | d w] *)
let VERTICAL_BAR_DIFFERENTIAL_CLAUSES = prove
 (`(!a n. differential (vertical_bar a) n (Abar []) =
          zero_combination (n - &1)) /\
   (!a n d c ws.
      differential (vertical_bar a) n (Abar (CONS (Deg d c) ws)) =
      add_combinations
        (negate_combination
           (bar_prefix (differential a d c)
              (generator_combination (n - (d + &1)) (Abar ws))))
        (scale_combination (sign_power (d + &1))
           (bar_prefix (generator_combination d c)
              (differential (vertical_bar a) (n - (d + &1))
                 (Abar ws)))))`,
  REWRITE_TAC[vertical_bar; chain_complex; LET_DEF; LET_END_DEF;
    differential] THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTRUCTOR_CONV [`Abar`])) THEN
  REWRITE_TAC[vertical_bar_word_differential; bar_prefix_letter] THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTRUCTOR_CONV [`Deg`])) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF]);;

(* the differential of a letter of degree d >= 1: a valid combination of
   degree d - 1 that is 0 for d = 1 *)
let LETTER_DIFFERENTIAL = prove
 (`!a d c. valid_complex a /\ degree_one_cycles a /\ d >= &1 /\
           complex_member a d c
           ==> combination_in (complex_member a) (d - &1)
                 (differential a d c) /\
               (&1 <= d - &1
                 \/ chain_of (differential a d c) = frag_0)`,
  REWRITE_TAC[VALID_COMPLEX_DIFFERENTIAL; degree_one_cycles; GE] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  ASM_CASES_TAC `d = &1` THENL
   [ASM_MESON_TAC[]; DISJ1_TAC THEN ASM_INT_ARITH_TAC]);;

(* the values of the differential of the vertical bar complex on its
   members are valid combinations *)
let VERTICAL_BAR_DIFFERENTIAL_VALID = prove
 (`!a. valid_complex a /\ degree_one_cycles a
       ==> !l n. complex_member (vertical_bar a) n (Abar l)
                 ==> combination_in (complex_member (vertical_bar a))
                       (n - &1) (differential (vertical_bar a) n
                         (Abar l))`,
  GEN_TAC THEN STRIP_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[VERTICAL_BAR_DIFFERENTIAL_CLAUSES; COMBINATION_ZERO] THEN
  MP_TAC(ISPEC `h:graded_generator`
    (CONJUNCT1 (CONJUNCT2 (cases "generator")))) THEN
  DISCH_THEN(X_CHOOSE_THEN `d:int` (X_CHOOSE_THEN `c:generator`
    SUBST_ALL_TAC)) THEN
  X_GEN_TAC `n:int` THEN
  REWRITE_TAC[VERTICAL_BAR_DIFFERENTIAL_CLAUSES] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[VERTICAL_BAR_MEMBER;
    injectivity "generator"]) THEN
  DISCH_THEN(X_CHOOSE_THEN `l':graded_generator list`
    STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o
    check (fun th -> rhs(concl th) = `l':graded_generator list`)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ALL_BAR_LETTERS; BAR_WORD_DEGREE_CLAUSES])
  THEN REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC o
    check (is_conj o concl))) THEN
  SUBGOAL_THEN `complex_member (vertical_bar a) (n - (d + &1)) (Abar t)`
  ASSUME_TAC THENL
   [REWRITE_TAC[VERTICAL_BAR_MEMBER; injectivity "generator"] THEN
    EXISTS_TAC `t:graded_generator list` THEN ASM_REWRITE_TAC[] THEN
    ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n - (d + &1)`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`a:chain_complex`; `d:int`; `c:generator`]
    LETTER_DIFFERENTIAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a:chain_complex`; `d - &1`; `n - (d + &1)`;
    `differential a d c`;
    `generator_combination (n - (d + &1)) (Abar t)`]
    BAR_PREFIX_VALID) THEN
  ASM_SIMP_TAC[COMBINATION_GENERATOR] THEN
  REWRITE_TAC[INT_ARITH `(d - &1) + &1 + n - (d + &1) = n - &1`] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`a:chain_complex`; `d:int`; `(n - (d + &1)) - &1`;
    `generator_combination d c`;
    `differential (vertical_bar a) (n - (d + &1)) (Abar t)`]
    BAR_PREFIX_VALID) THEN
  ASM_SIMP_TAC[COMBINATION_GENERATOR;
    INT_ARITH `d >= &1 ==> &1 <= d`] THEN
  REWRITE_TAC[INT_ARITH `d + &1 + (n - (d + &1)) - &1 = n - &1`] THEN
  STRIP_TAC THEN
  ASM_MESON_TAC[COMBINATION_ADD; COMBINATION_NEGATE;
    COMBINATION_SCALE]);;

(* (b) for d_v, on generators: d [c | w] = - [d c | w] + (-1)^(d + 1)
   [c | d w] *)
let VERTICAL_BAR_DIFFERENTIAL_GENERATOR = prove
 (`!a d m c ws.
     valid_complex a /\ degree_one_cycles a /\ &1 <= d /\
     complex_member a d c /\ complex_member (vertical_bar a) m (Abar ws)
     ==> chain_of (differential (vertical_bar a) (d + &1 + m)
                     (Abar (CONS (Deg d c) ws))) =
         frag_add
           (frag_neg (bar_prefix_frag (d - &1)
              (chain_of (differential a d c)) (frag_of (Abar ws))))
           (frag_cmul (sign_power (d + &1))
              (bar_prefix_frag d (frag_of c)
                 (chain_of (differential (vertical_bar a) m
                    (Abar ws)))))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[VERTICAL_BAR_DIFFERENTIAL_CLAUSES;
    INT_ARITH `(d + &1 + m) - (d + &1) = m:int`] THEN
  MP_TAC(SPECL [`a:chain_complex`; `d:int`; `c:generator`]
    LETTER_DIFFERENTIAL) THEN
  ASM_REWRITE_TAC[INT_GE] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a:chain_complex`; `d - &1`; `m:int`;
    `differential a d c`; `generator_combination m (Abar ws)`]
    BAR_PREFIX_VALID) THEN
  ASM_SIMP_TAC[COMBINATION_GENERATOR;
    CHAIN_OF_GENERATOR_COMBINATION] THEN
  REWRITE_TAC[INT_ARITH `(d - &1) + &1 + m = (d + &1 + m) - &1`] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`a:chain_complex`] VERTICAL_BAR_DIFFERENTIAL_VALID) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`ws:graded_generator list`; `m:int`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`a:chain_complex`; `d:int`; `m - &1`;
    `generator_combination d c`;
    `differential (vertical_bar a) m (Abar ws)`]
    BAR_PREFIX_VALID) THEN
  ASM_SIMP_TAC[COMBINATION_GENERATOR;
    CHAIN_OF_GENERATOR_COMBINATION] THEN
  REWRITE_TAC[INT_ARITH `d + &1 + m - &1 = (d + &1 + m) - &1`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`complex_member (vertical_bar a)`; `(d + &1 + m) - &1`;
    `bar_prefix (differential a d c) (generator_combination m
      (Abar ws))`]
    COMBINATION_NEGATE) THEN
  MP_TAC(ISPECL [`complex_member (vertical_bar a)`; `(d + &1 + m) - &1`;
    `sign_power (d + &1)`;
    `bar_prefix (generator_combination d c)
       (differential (vertical_bar a) m (Abar ws))`]
    COMBINATION_SCALE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`complex_member (vertical_bar a)`; `(d + &1 + m) - &1`;
    `negate_combination (bar_prefix (differential a d c)
       (generator_combination m (Abar ws)))`;
    `scale_combination (sign_power (d + &1))
       (bar_prefix (generator_combination d c)
          (differential (vertical_bar a) m (Abar ws)))`]
    COMBINATION_ADD) THEN
  ASM_SIMP_TAC[]);;

(* (b) for d_v, on chains *)
let VERTICAL_BAR_DIFFERENTIAL_FRAG = prove
 (`!a d m x w.
     valid_complex a /\ degree_one_cycles a /\ &1 <= d /\
     x IN group_carrier (FST (complex_of a) d) /\
     w IN group_carrier (FST (complex_of (vertical_bar a)) m)
     ==> SND (complex_of (vertical_bar a)) (d + &1 + m)
           (bar_prefix_frag d x w) =
         frag_add
           (frag_neg (bar_prefix_frag (d - &1) (SND (complex_of
             a) d x) w))
           (frag_cmul (sign_power (d + &1))
              (bar_prefix_frag d x
                 (SND (complex_of (vertical_bar a)) m w)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM] THEN
  REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  POP_ASSUM MP_TAC THEN SPEC_TAC(`w:generator frag`,`w:generator frag`)
  THEN POP_ASSUM MP_TAC THEN
  SPEC_TAC(`x:generator frag`,`x:generator frag`) THEN
  MATCH_MP_TAC FRAG_INDUCTION THEN
  REWRITE_TAC[BAR_PREFIX_FRAG_CLAUSES;
    COMPLEX_DIFFERENTIAL_ADDITIVE] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN CONV_TAC FRAG_MODULE;
    ALL_TAC;
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN CONV_TAC FRAG_MODULE] THEN
  X_GEN_TAC `c:generator` THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_TAC THEN MATCH_MP_TAC FRAG_INDUCTION THEN
  REWRITE_TAC[BAR_PREFIX_FRAG_CLAUSES;
    COMPLEX_DIFFERENTIAL_ADDITIVE] THEN
  REPEAT CONJ_TAC THENL
   [CONV_TAC FRAG_MODULE;
    ALL_TAC;
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC FRAG_MODULE] THEN
  X_GEN_TAC `v:generator` THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[VERTICAL_BAR_MEMBER]) THEN
  DISCH_THEN(X_CHOOSE_THEN `ws:graded_generator list`
    (SUBST_ALL_TAC o CONJUNCT1)) THEN
  REWRITE_TAC[BAR_PREFIX_FRAG_CLAUSES; SND_COMPLEX_OF;
    FRAG_EXTEND_OF] THEN
  MATCH_MP_TAC VERTICAL_BAR_DIFFERENTIAL_GENERATOR THEN
  ASM_REWRITE_TAC[]);;

(* MATCH_CONV, only on the matches whose scrutinee is an application of
   a constant with one of the given names *)
let MATCH_ON_CONSTANTS_CONV ns tm =
  match tm with
    Comb(Comb(Const("_MATCH",_),e),_)
      when (match fst(strip_comb e) with
              Const(n,_) -> mem n ns
            | _ -> false) -> MATCH_CONV tm
  | _ -> failwith "MATCH_ON_CONSTANTS_CONV";;

(* the horizontal differential of the bar construction: its ends and
   degree, and its values on words, 0 on [] and [a1], and
   (-1)^(d1 + 1) ([a1 | d [a2 | w]] + [a1 a2 | w]) *)
let HORIZONTAL_BAR_CLAUSES = prove
 (`(!v alg. map_source (horizontal_bar_differential v alg) = v /\
            map_target (horizontal_bar_differential v alg) = v /\
            map_degree (horizontal_bar_differential v alg) = -- &1) /\
   (!v alg n. apply_map_generator (horizontal_bar_differential v alg) n
                (Abar []) = zero_combination (n - &1)) /\
   (!v alg n d c. apply_map_generator
     (horizontal_bar_differential v alg)
                    n (Abar [Deg d c]) = zero_combination (n - &1)) /\
   (!v alg n d c e y ws.
      apply_map_generator (horizontal_bar_differential v alg) n
        (Abar (CONS (Deg d c) (CONS (Deg e y) ws))) =
      scale_combination (sign_power (d + &1))
        (add_combinations
           (bar_prefix (generator_combination d c)
              (apply_map_generator (horizontal_bar_differential v alg)
                 (n - d - &1) (Abar (CONS (Deg e y) ws))))
           (bar_prefix
              (apply_map_generator (algebra_product alg) (d + e)
                 (Tnpr (Deg d c) (Deg e y)))
              (generator_combination (bar_word_degree ws)
                (Abar ws)))))`,
  REWRITE_TAC[horizontal_bar_differential; LET_DEF; LET_END_DEF;
    MAP_ON_GENERATORS_PARTS] THEN
  REWRITE_TAC[map_on_generators; APPLY_MAP_ACTION] THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV ["Abar"])) THEN
  REWRITE_TAC[horizontal_bar_word_differential; bar_prefix_letter] THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV
    ["Deg"; "NIL"; "CONS"])) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF]);;

(* the product of two letters is a valid combination of letters *)
let ALGEBRA_PRODUCT_LETTERS = prove
 (`!alg d e c y.
     valid_algebra alg /\ complex_member (algebra_complex alg) d c /\
     complex_member (algebra_complex alg) e y
     ==> combination_in (complex_member (algebra_complex alg)) (d + e)
           (apply_map_generator (algebra_product alg) (d + e)
              (Tnpr (Deg d c) (Deg e y)))`,
  GEN_TAC THEN MP_TAC(ISPEC `alg:algebra` (cases "algebra")) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:chain_complex` (X_CHOOSE_THEN
    `mu:linear_map` SUBST1_TAC)) THEN
  REWRITE_TAC[valid_algebra; algebra_complex; algebra_product;
    valid_chain_map; VALID_MAP_ALT] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(SPECL [`d + e:int`; `Tnpr (Deg d c) (Deg e y)`] th) THEN
    ASM_REWRITE_TAC[TENSOR_PRODUCT_CLAUSES; INT_ADD_RID] THEN NO_TAC));;

(* the values of the horizontal differential on the members of the
   vertical bar complex are valid combinations *)
let HORIZONTAL_BAR_VALID = prove
 (`!alg. valid_algebra alg /\ degree_one_cycles (algebra_complex alg)
         ==> !l n. complex_member (vertical_bar (algebra_complex alg)) n
                     (Abar l)
                   ==> combination_in
                         (complex_member
                            (vertical_bar (algebra_complex
                              alg))) (n - &1)
                         (apply_map_generator
                            (horizontal_bar_differential
                               (vertical_bar (algebra_complex alg)) alg)
                            n (Abar l))`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `valid_complex (algebra_complex alg)` ASSUME_TAC THENL
   [UNDISCH_TAC `valid_algebra alg` THEN
    MP_TAC(ISPEC `alg:algebra` (cases "algebra")) THEN
    STRIP_TAC THEN ASM_SIMP_TAC[valid_algebra; algebra_complex];
    ALL_TAC] THEN
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[HORIZONTAL_BAR_CLAUSES; COMBINATION_ZERO] THEN
  MP_TAC(ISPEC `h:graded_generator`
    (CONJUNCT1 (CONJUNCT2 (cases "generator")))) THEN
  DISCH_THEN(X_CHOOSE_THEN `d:int` (X_CHOOSE_THEN `c:generator`
    SUBST_ALL_TAC)) THEN
  MP_TAC(ISPEC `t:graded_generator list`
    (CONJUNCT2 (CONJUNCT2 (cases "generator")))) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN
    `h':graded_generator` (X_CHOOSE_THEN `ws:graded_generator list`
      SUBST_ALL_TAC))) THEN
  REWRITE_TAC[HORIZONTAL_BAR_CLAUSES; COMBINATION_ZERO] THEN
  MP_TAC(ISPEC `h':graded_generator`
    (CONJUNCT1 (CONJUNCT2 (cases "generator")))) THEN
  DISCH_THEN(X_CHOOSE_THEN `e:int` (X_CHOOSE_THEN `y:generator`
    SUBST_ALL_TAC)) THEN
  X_GEN_TAC `n:int` THEN
  REWRITE_TAC[HORIZONTAL_BAR_CLAUSES; VERTICAL_BAR_MEMBER;
    injectivity "generator"; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `l':graded_generator list` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o
    check (fun th -> rhs(concl th) = `l':graded_generator list`)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ALL_BAR_LETTERS; BAR_WORD_DEGREE_CLAUSES])
  THEN
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC o
    check (is_conj o concl))) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n - d - &1`) THEN
  REWRITE_TAC[VERTICAL_BAR_MEMBER; injectivity "generator";
    ALL_BAR_LETTERS; BAR_WORD_DEGREE_CLAUSES] THEN
  ANTS_TAC THENL
   [EXISTS_TAC `CONS (Deg e y) ws` THEN
    ASM_REWRITE_TAC[ALL_BAR_LETTERS; BAR_WORD_DEGREE_CLAUSES] THEN
    ASM_INT_ARITH_TAC;
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `complex_member (vertical_bar (algebra_complex alg))
      (bar_word_degree ws) (Abar ws)`
  ASSUME_TAC THENL
   [REWRITE_TAC[VERTICAL_BAR_MEMBER; injectivity "generator"] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`algebra_complex alg`; `d:int`; `(n - d - &1) - &1`;
    `generator_combination d c`;
    `apply_map_generator (horizontal_bar_differential
       (vertical_bar (algebra_complex alg)) alg) (n - d - &1)
       (Abar (CONS (Deg e y) ws))`] BAR_PREFIX_VALID) THEN
  ASM_SIMP_TAC[COMBINATION_GENERATOR;
    INT_ARITH `d >= &1 ==> &1 <= d`] THEN
  REWRITE_TAC[INT_ARITH `d + &1 + (n - d - &1) - &1 = n - &1`] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`alg:algebra`; `d:int`; `e:int`; `c:generator`;
    `y:generator`] ALGEBRA_PRODUCT_LETTERS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`algebra_complex alg`; `d + e:int`;
    `bar_word_degree ws`;
    `apply_map_generator (algebra_product alg) (d + e)
       (Tnpr (Deg d c) (Deg e y))`;
    `generator_combination (bar_word_degree ws) (Abar ws)`]
    BAR_PREFIX_VALID) THEN
  ASM_SIMP_TAC[COMBINATION_GENERATOR] THEN
  ANTS_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(d + e) + &1 + bar_word_degree ws = n - &1`
  SUBST1_TAC THENL [ASM_INT_ARITH_TAC; STRIP_TAC] THEN
  ASM_MESON_TAC[COMBINATION_ADD; COMBINATION_SCALE]);;

(* m(x, w) on words, and its linearity in w *)
let BAR_MULTIPLY_CLAUSES = prove
 (`(!mu d x. bar_multiply mu d x (frag_of (Abar [])) = frag_0) /\
   (!mu d x e y ws.
      bar_multiply mu d x (frag_of (Abar (CONS (Deg e y) ws))) =
      bar_prefix_frag (d + e)
        (map_frag mu (d + e) (tensor_frag d e x (frag_of y)))
        (frag_of (Abar ws))) /\
   (!mu d x. bar_multiply mu d x frag_0 = frag_0) /\
   (!mu d x w1 w2. bar_multiply mu d x (frag_sub w1 w2) =
                   frag_sub (bar_multiply mu d x w1)
                     (bar_multiply mu d x w2))`,
  REWRITE_TAC[bar_multiply; FRAG_EXTEND_OF; FRAG_EXTEND_0;
    FRAG_EXTEND_SUB] THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV
    ["Abar"; "Deg"; "NIL"; "CONS"])) THEN
  REWRITE_TAC[]);;

(* (b) for d_h, on generators *)
let HORIZONTAL_BAR_GENERATOR = prove
 (`!alg d m c ws.
     valid_algebra alg /\ degree_one_cycles (algebra_complex alg) /\
     &1 <= d /\ complex_member (algebra_complex alg) d c /\
     complex_member (vertical_bar (algebra_complex alg)) m (Abar ws)
     ==> map_frag (horizontal_bar_differential
                     (vertical_bar (algebra_complex alg)) alg)
           (d + &1 + m) (frag_of (Abar (CONS (Deg d c) ws))) =
         frag_cmul (sign_power (d + &1))
           (frag_add (bar_multiply (algebra_product alg) d (frag_of c)
                        (frag_of (Abar ws)))
              (bar_prefix_frag d (frag_of c)
                 (map_frag (horizontal_bar_differential
                              (vertical_bar (algebra_complex alg)) alg)
                    m (frag_of (Abar ws)))))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPEC `ws:graded_generator list`
    (CONJUNCT2 (CONJUNCT2 (cases "generator")))) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN
    `h':graded_generator` (X_CHOOSE_THEN `ws':graded_generator list`
      SUBST1_TAC))) THEN
  REWRITE_TAC[map_frag; FRAG_EXTEND_OF; HORIZONTAL_BAR_CLAUSES;
    BAR_MULTIPLY_CLAUSES; COMBINATION_ZERO;
      BAR_PREFIX_FRAG_CLAUSES] THENL
   [STRIP_TAC THEN CONV_TAC FRAG_MODULE; ALL_TAC] THEN
  MP_TAC(ISPEC `h':graded_generator`
    (CONJUNCT1 (CONJUNCT2 (cases "generator")))) THEN
  DISCH_THEN(X_CHOOSE_THEN `e:int` (X_CHOOSE_THEN `y:generator`
    SUBST1_TAC)) THEN
  REWRITE_TAC[HORIZONTAL_BAR_CLAUSES; BAR_MULTIPLY_CLAUSES;
    TENSOR_FRAG_CLAUSES; GSYM map_frag] THEN
  REWRITE_TAC[map_frag; FRAG_EXTEND_OF;
    INT_ARITH `(d + &1 + m) - d - &1 = m:int`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `valid_complex (algebra_complex alg)` ASSUME_TAC THENL
   [UNDISCH_TAC `valid_algebra alg` THEN
    MP_TAC(ISPEC `alg:algebra` (cases "algebra")) THEN
    STRIP_TAC THEN ASM_SIMP_TAC[valid_algebra; algebra_complex];
    ALL_TAC] THEN
  MP_TAC(ASSUME `complex_member (vertical_bar (algebra_complex alg)) m
    (Abar (CONS (Deg e y) ws'))`) THEN
  REWRITE_TAC[VERTICAL_BAR_MEMBER; injectivity "generator";
    UNWIND_THM1; ALL_BAR_LETTERS; BAR_WORD_DEGREE_CLAUSES] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `complex_member (vertical_bar (algebra_complex alg))
      (bar_word_degree ws') (Abar ws')`
  ASSUME_TAC THENL
   [REWRITE_TAC[VERTICAL_BAR_MEMBER; injectivity "generator"] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC `alg:algebra` HORIZONTAL_BAR_VALID) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`CONS (Deg e y) ws'`; `m:int`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`algebra_complex alg`; `d:int`; `m - &1`;
    `generator_combination d c`;
    `apply_map_generator (horizontal_bar_differential
       (vertical_bar (algebra_complex alg)) alg) m
       (Abar (CONS (Deg e y) ws'))`] BAR_PREFIX_VALID) THEN
  ASM_SIMP_TAC[COMBINATION_GENERATOR;
    CHAIN_OF_GENERATOR_COMBINATION] THEN
  REWRITE_TAC[INT_ARITH `d + &1 + m - &1 = (d + &1 + m) - &1`] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`alg:algebra`; `d:int`; `e:int`; `c:generator`;
    `y:generator`] ALGEBRA_PRODUCT_LETTERS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`algebra_complex alg`; `d + e:int`;
    `bar_word_degree ws'`;
    `apply_map_generator (algebra_product alg) (d + e)
       (Tnpr (Deg d c) (Deg e y))`;
    `generator_combination (bar_word_degree ws') (Abar ws')`]
    BAR_PREFIX_VALID) THEN
  ASM_SIMP_TAC[COMBINATION_GENERATOR;
    CHAIN_OF_GENERATOR_COMBINATION] THEN
  ANTS_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(d + e) + &1 + bar_word_degree ws' = (d + &1 + m) - &1`
  SUBST1_TAC THENL [ASM_INT_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(ISPECL [`complex_member (vertical_bar (algebra_complex alg))`;
    `(d + &1 + m) - &1`;
    `bar_prefix (generator_combination d c)
       (apply_map_generator (horizontal_bar_differential
          (vertical_bar (algebra_complex alg)) alg) m
          (Abar (CONS (Deg e y) ws')))`;
    `bar_prefix (apply_map_generator (algebra_product alg) (d + e)
       (Tnpr (Deg d c) (Deg e y)))
       (generator_combination (bar_word_degree ws') (Abar ws'))`]
    COMBINATION_ADD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`complex_member (vertical_bar (algebra_complex alg))`;
    `(d + &1 + m) - &1`; `sign_power (d + &1)`;
    `add_combinations
       (bar_prefix (generator_combination d c)
          (apply_map_generator (horizontal_bar_differential
             (vertical_bar (algebra_complex alg)) alg) m
             (Abar (CONS (Deg e y) ws'))))
       (bar_prefix (apply_map_generator (algebra_product alg) (d + e)
          (Tnpr (Deg d c) (Deg e y)))
          (generator_combination (bar_word_degree ws') (Abar ws')))`]
    COMBINATION_SCALE) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
  CONV_TAC FRAG_MODULE);;

(* m(x, w) on a word is linear in x *)
let BAR_MULTIPLY_WORD_LINEAR = prove
 (`!mu d ws x1 x2.
     bar_multiply mu d frag_0 (frag_of (Abar ws)) = frag_0 /\
     bar_multiply mu d (frag_sub x1 x2) (frag_of (Abar ws)) =
     frag_sub (bar_multiply mu d x1 (frag_of (Abar ws)))
       (bar_multiply mu d x2 (frag_of (Abar ws)))`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[BAR_MULTIPLY_CLAUSES] THEN
  REPEAT GEN_TAC THENL [CONV_TAC FRAG_MODULE; ALL_TAC] THEN
  MP_TAC(ISPEC `h:graded_generator`
    (CONJUNCT1 (CONJUNCT2 (cases "generator")))) THEN
  DISCH_THEN(X_CHOOSE_THEN `e:int` (X_CHOOSE_THEN `y:generator`
    SUBST1_TAC)) THEN
  REWRITE_TAC[BAR_MULTIPLY_CLAUSES; TENSOR_FRAG_CLAUSES;
    MAP_FRAG_ADDITIVE; BAR_PREFIX_FRAG_CLAUSES]);;

(* (b) for d_h, on chains *)
let HORIZONTAL_BAR_FRAG = prove
 (`!alg d m x w.
     valid_algebra alg /\ degree_one_cycles (algebra_complex alg) /\
     &1 <= d /\
     x IN group_carrier (FST (complex_of (algebra_complex alg)) d) /\
     w IN group_carrier
            (FST (complex_of (vertical_bar (algebra_complex alg))) m)
     ==> map_frag (horizontal_bar_differential
                     (vertical_bar (algebra_complex alg)) alg)
           (d + &1 + m) (bar_prefix_frag d x w) =
         frag_cmul (sign_power (d + &1))
           (frag_add (bar_multiply (algebra_product alg) d x w)
              (bar_prefix_frag d x
                 (map_frag (horizontal_bar_differential
                              (vertical_bar (algebra_complex alg)) alg)
                    m w)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM] THEN
  REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  POP_ASSUM MP_TAC THEN SPEC_TAC(`w:generator frag`,`w:generator frag`)
  THEN MATCH_MP_TAC FRAG_INDUCTION THEN
  REWRITE_TAC[BAR_PREFIX_FRAG_CLAUSES; MAP_FRAG_ADDITIVE;
    BAR_MULTIPLY_CLAUSES] THEN
  REPEAT CONJ_TAC THENL
   [CONV_TAC FRAG_MODULE;
    ALL_TAC;
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC FRAG_MODULE] THEN
  X_GEN_TAC `v:generator` THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[VERTICAL_BAR_MEMBER]) THEN
  DISCH_THEN(X_CHOOSE_THEN `ws:graded_generator list`
    (SUBST_ALL_TAC o CONJUNCT1)) THEN
  UNDISCH_TAC `frag_support x SUBSET
    {g | complex_member (algebra_complex alg) d g}` THEN
  SPEC_TAC(`x:generator frag`,`x:generator frag`) THEN
  MATCH_MP_TAC FRAG_INDUCTION THEN
  REWRITE_TAC[BAR_PREFIX_FRAG_CLAUSES; MAP_FRAG_ADDITIVE;
    BAR_MULTIPLY_WORD_LINEAR] THEN
  REPEAT CONJ_TAC THENL
   [CONV_TAC FRAG_MODULE;
    ALL_TAC;
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC FRAG_MODULE] THEN
  X_GEN_TAC `c:generator` THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_TAC THEN REWRITE_TAC[BAR_PREFIX_FRAG_CLAUSES] THEN
  MATCH_MP_TAC HORIZONTAL_BAR_GENERATOR THEN ASM_REWRITE_TAC[]);;

(* the bar of a map: its ends and degree, and its values on words, [] on
   [] and [f a1 | f w] on [a1 | w] *)
let BAR_MAP_CLAUSES = prove
 (`(!s t f. map_source (bar_map s t f) = s /\
            map_target (bar_map s t f) = t /\
            map_degree (bar_map s t f) = &0) /\
   (!s t f n. apply_map_generator (bar_map s t f) n (Abar []) =
              generator_combination (&0) (Abar [])) /\
   (!s t f n m d c ws.
      apply_map_generator (bar_map s t f) n (Abar (CONS (Deg d c) ws)) =
      bar_prefix (apply_map_generator f d c)
        (apply_map_generator (bar_map s t f) m (Abar ws)))`,
  REWRITE_TAC[bar_map; MAP_ON_GENERATORS_PARTS] THEN
  REWRITE_TAC[map_on_generators; APPLY_MAP_ACTION] THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV ["Abar"])) THEN
  REWRITE_TAC[ITLIST] THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV ["Deg"])) THEN
  REWRITE_TAC[]);;

(* the values of the bar of a valid map of degree 0 on the members of
   the vertical bar complex are valid combinations of the same degree *)
let BAR_MAP_VALID = prove
 (`!a b f.
     valid_map f /\ map_source f = a /\ map_target f = b /\
     map_degree f = &0
     ==> !l n. complex_member (vertical_bar a) n (Abar l)
               ==> combination_in (complex_member (vertical_bar b)) n
                     (apply_map_generator
                        (bar_map (vertical_bar a) (vertical_bar b) f) n
                        (Abar l))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[BAR_MAP_CLAUSES; VERTICAL_BAR_MEMBER;
      injectivity "generator"; UNWIND_THM1;
        BAR_WORD_DEGREE_CLAUSES] THEN
    GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
    MP_TAC(ISPECL [`complex_member (vertical_bar b)`; `&0`; `Abar []`]
      COMBINATION_GENERATOR) THEN
    REWRITE_TAC[VERTICAL_BAR_MEMBER; injectivity "generator";
      UNWIND_THM1; ALL_BAR_LETTERS; BAR_WORD_DEGREE_CLAUSES] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `h:graded_generator`
    (CONJUNCT1 (CONJUNCT2 (cases "generator")))) THEN
  DISCH_THEN(X_CHOOSE_THEN `d:int` (X_CHOOSE_THEN `c:generator`
    SUBST_ALL_TAC)) THEN
  X_GEN_TAC `n:int` THEN
  REWRITE_TAC[VERTICAL_BAR_MEMBER; injectivity "generator"; UNWIND_THM1;
    ALL_BAR_LETTERS; BAR_WORD_DEGREE_CLAUSES] THEN
  STRIP_TAC THEN
  REWRITE_TAC[SPECL [`vertical_bar a`; `vertical_bar b`; `f:linear_map`;
    `n:int`; `n - (d + &1)`] (CONJUNCT2(CONJUNCT2
      BAR_MAP_CLAUSES))] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n - (d + &1)`) THEN
  REWRITE_TAC[VERTICAL_BAR_MEMBER; injectivity "generator"; UNWIND_THM1]
  THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN
   `combination_in (complex_member b) d (apply_map_generator f d c)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `valid_map f` THEN REWRITE_TAC[VALID_MAP_ALT] THEN
    ASM_SIMP_TAC[INT_ADD_RID];
    ALL_TAC] THEN
  MP_TAC(SPECL [`b:chain_complex`; `d:int`; `n - (d + &1)`;
    `apply_map_generator f d c`;
    `apply_map_generator (bar_map (vertical_bar a) (vertical_bar b) f)
       (n - (d + &1)) (Abar t)`] BAR_PREFIX_COMBINATION) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[INT_ARITH `d + &1 + n - (d + &1) = n:int`] THEN
  SIMP_TAC[]);;

(* (b) for the bar of a map, on chains: f [x | w] = [f x | f w] *)
let BAR_MAP_FRAG = prove
 (`!a b f d m x w.
     valid_map f /\ map_source f = a /\ map_target f = b /\
     map_degree f = &0 /\ &1 <= d /\
     x IN group_carrier (FST (complex_of a) d) /\
     w IN group_carrier (FST (complex_of (vertical_bar a)) m)
     ==> map_frag (bar_map (vertical_bar a) (vertical_bar b) f)
           (d + &1 + m) (bar_prefix_frag d x w) =
         bar_prefix_frag d (map_frag f d x)
           (map_frag (bar_map (vertical_bar a) (vertical_bar
             b) f) m w)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM] THEN
  REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  POP_ASSUM MP_TAC THEN SPEC_TAC(`w:generator frag`,`w:generator frag`)
  THEN MATCH_MP_TAC FRAG_INDUCTION THEN
  REWRITE_TAC[BAR_PREFIX_FRAG_CLAUSES; MAP_FRAG_ADDITIVE] THEN
  CONJ_TAC THENL
   [ALL_TAC; REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]] THEN
  X_GEN_TAC `v:generator` THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[VERTICAL_BAR_MEMBER]) THEN
  DISCH_THEN(X_CHOOSE_THEN `ws:graded_generator list`
    (SUBST_ALL_TAC o CONJUNCT1)) THEN
  UNDISCH_TAC `frag_support x SUBSET {g | complex_member a d g}` THEN
  SPEC_TAC(`x:generator frag`,`x:generator frag`) THEN
  MATCH_MP_TAC FRAG_INDUCTION THEN
  REWRITE_TAC[BAR_PREFIX_FRAG_CLAUSES; MAP_FRAG_ADDITIVE] THEN
  CONJ_TAC THENL
   [ALL_TAC; REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]] THEN
  X_GEN_TAC `c:generator` THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_TAC THEN
  REWRITE_TAC[BAR_PREFIX_FRAG_CLAUSES; map_frag; FRAG_EXTEND_OF] THEN
  REWRITE_TAC[SPECL [`vertical_bar a`; `vertical_bar b`; `f:linear_map`;
    `d + &1 + m`; `m:int`] (CONJUNCT2(CONJUNCT2 BAR_MAP_CLAUSES))] THEN
  MP_TAC(SPECL [`a:chain_complex`; `b:chain_complex`; `f:linear_map`]
    BAR_MAP_VALID) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`ws:graded_generator list`; `m:int`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `combination_in (complex_member b) d (apply_map_generator f d c)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `valid_map f` THEN REWRITE_TAC[VALID_MAP_ALT] THEN
    ASM_SIMP_TAC[INT_ADD_RID];
    ALL_TAC] THEN
  MP_TAC(SPECL [`b:chain_complex`; `d:int`; `m:int`;
    `apply_map_generator f d c`;
    `apply_map_generator (bar_map (vertical_bar a) (vertical_bar b) f)
       m (Abar ws)`] BAR_PREFIX_COMBINATION) THEN
  ASM_SIMP_TAC[]);;

(* the bar of a homotopy: its ends and degree, zero when h is Zero, and
   otherwise its values on words, 0 on [] and - [h a1 | w] + (-1)^(d1 +
   1) [gf a1 | h w] on [a1 | w] *)
let BAR_HOMOTOPY_CLAUSES = prove
 (`(!v h gf. map_source (bar_homotopy v h gf) = v /\
             map_target (bar_homotopy v h gf) = v /\
             map_degree (bar_homotopy v h gf) = &1) /\
   (!v h gf n c. map_is_zero h
                 ==> map_frag (bar_homotopy v h gf) n c = frag_0) /\
   (!v h gf n. apply_map_generator (bar_homotopy v h gf) n (Abar []) =
               zero_combination (n + &1)) /\
   (!v h gf n d c ws.
      ~map_is_zero h
      ==> apply_map_generator (bar_homotopy v h gf) n
            (Abar (CONS (Deg d c) ws)) =
          add_combinations
            (negate_combination
               (bar_prefix (apply_map_generator h d c)
                  (generator_combination (n - d - &1) (Abar ws))))
            (scale_combination (sign_power (d + &1))
               (bar_prefix (apply_map_generator gf d c)
                  (apply_map_generator (bar_homotopy v h gf)
                     (n - d - &1) (Abar ws)))))`,
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[bar_homotopy] THEN
  ASM_CASES_TAC `map_is_zero h` THEN
  ASM_SIMP_TAC[ZERO_MAP_PARTS; MAP_ON_GENERATORS_PARTS;
    MAP_FRAG_IS_ZERO] THEN
  REWRITE_TAC[zero_map; map_on_generators; APPLY_MAP_ACTION] THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV ["Abar"])) THEN
  REWRITE_TAC[bar_word_homotopy] THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV ["Deg"])) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF]);;

(* the values of the bar of a homotopy on the members of the vertical bar
   complex are valid combinations *)
let BAR_HOMOTOPY_VALID = prove
 (`!a h gf.
     valid_map h /\ map_source h = a /\ map_target h = a /\
     map_degree h = &1 /\
     valid_map gf /\ map_source gf = a /\ map_target gf = a /\
     map_degree gf = &0
     ==> !l n. complex_member (vertical_bar a) n (Abar l)
               ==> combination_in (complex_member (vertical_bar a))
                     (n + &1)
                     (apply_map_generator (bar_homotopy
                       (vertical_bar a) h gf)
                        n (Abar l))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `map_is_zero h` THENL
   [ASM_REWRITE_TAC[bar_homotopy; zero_map; APPLY_MAP_ACTION;
      COMBINATION_ZERO];
    ALL_TAC] THEN
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[BAR_HOMOTOPY_CLAUSES; COMBINATION_ZERO] THEN
  MP_TAC(ISPEC `h':graded_generator`
    (CONJUNCT1 (CONJUNCT2 (cases "generator")))) THEN
  DISCH_THEN(X_CHOOSE_THEN `d:int` (X_CHOOSE_THEN `c:generator`
    SUBST_ALL_TAC)) THEN
  X_GEN_TAC `n:int` THEN ASM_SIMP_TAC[BAR_HOMOTOPY_CLAUSES] THEN
  REWRITE_TAC[VERTICAL_BAR_MEMBER; injectivity "generator"; UNWIND_THM1;
    ALL_BAR_LETTERS; BAR_WORD_DEGREE_CLAUSES] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n - d - &1`) THEN
  REWRITE_TAC[VERTICAL_BAR_MEMBER; injectivity "generator"; UNWIND_THM1]
  THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN
   `combination_in (complex_member a) (d + &1)
      (apply_map_generator h d c) /\
    combination_in (complex_member a) d (apply_map_generator gf d c)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `valid_map gf` THEN UNDISCH_TAC `valid_map h` THEN
    REWRITE_TAC[VALID_MAP_ALT] THEN ASM_SIMP_TAC[INT_ADD_RID];
    ALL_TAC] THEN
  MP_TAC(SPECL [`a:chain_complex`; `d + &1`; `n - d - &1`;
    `apply_map_generator h d c`;
    `generator_combination (n - d - &1) (Abar t)`]
    BAR_PREFIX_COMBINATION) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(MESON[COMBINATION_GENERATOR]
      `m n g ==> combination_in m n (generator_combination n g)`) THEN
    REWRITE_TAC[VERTICAL_BAR_MEMBER; injectivity "generator";
      UNWIND_THM1] THEN
    ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[INT_ARITH `(d + &1) + &1 + n - d - &1 = n + &1:int`] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`a:chain_complex`; `d:int`; `(n - d - &1) + &1`;
    `apply_map_generator gf d c`;
    `apply_map_generator (bar_homotopy (vertical_bar a) h gf)
       (n - d - &1) (Abar t)`] BAR_PREFIX_COMBINATION) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[INT_ARITH `d + &1 + (n - d - &1) + &1 = n + &1:int`] THEN
  STRIP_TAC THEN
  ASM_MESON_TAC[COMBINATION_ADD; COMBINATION_NEGATE;
    COMBINATION_SCALE]);;

(* (b) for the bar of a homotopy, on chains: h [x | w] = - [h x | w] +
   (-1)^(d + 1) [gf x | h w] *)
let BAR_HOMOTOPY_FRAG = prove
 (`!a h gf d m x w.
     valid_map h /\ map_source h = a /\ map_target h = a /\
     map_degree h = &1 /\
     valid_map gf /\ map_source gf = a /\ map_target gf = a /\
     map_degree gf = &0 /\
     &1 <= d /\ x IN group_carrier (FST (complex_of a) d) /\
     w IN group_carrier (FST (complex_of (vertical_bar a)) m)
     ==> map_frag (bar_homotopy (vertical_bar a) h gf) (d + &1 + m)
           (bar_prefix_frag d x w) =
         frag_add (frag_neg (bar_prefix_frag (d + &1)
           (map_frag h d x) w))
           (frag_cmul (sign_power (d + &1))
              (bar_prefix_frag d (map_frag gf d x)
                 (map_frag (bar_homotopy (vertical_bar a) h gf) m w)))`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `map_is_zero h` THENL
   [ASM_SIMP_TAC[BAR_HOMOTOPY_CLAUSES; MAP_FRAG_IS_ZERO;
      BAR_PREFIX_FRAG_CLAUSES] THEN
    CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM] THEN
  REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  POP_ASSUM MP_TAC THEN SPEC_TAC(`w:generator frag`,`w:generator frag`)
  THEN MATCH_MP_TAC FRAG_INDUCTION THEN
  REWRITE_TAC[BAR_PREFIX_FRAG_CLAUSES; MAP_FRAG_ADDITIVE] THEN
  REPEAT CONJ_TAC THENL
   [CONV_TAC FRAG_MODULE;
    ALL_TAC;
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC FRAG_MODULE] THEN
  X_GEN_TAC `v:generator` THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[VERTICAL_BAR_MEMBER]) THEN
  DISCH_THEN(X_CHOOSE_THEN `ws:graded_generator list`
    (SUBST_ALL_TAC o CONJUNCT1)) THEN
  UNDISCH_TAC `frag_support x SUBSET {g | complex_member a d g}` THEN
  SPEC_TAC(`x:generator frag`,`x:generator frag`) THEN
  MATCH_MP_TAC FRAG_INDUCTION THEN
  REWRITE_TAC[BAR_PREFIX_FRAG_CLAUSES; MAP_FRAG_ADDITIVE] THEN
  REPEAT CONJ_TAC THENL
   [CONV_TAC FRAG_MODULE;
    ALL_TAC;
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC FRAG_MODULE] THEN
  X_GEN_TAC `c:generator` THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_TAC THEN
  REWRITE_TAC[BAR_PREFIX_FRAG_CLAUSES] THEN
  REWRITE_TAC[map_frag; FRAG_EXTEND_OF] THEN
  ASM_SIMP_TAC[BAR_HOMOTOPY_CLAUSES;
    INT_ARITH `(d + &1 + m) - d - &1 = m:int`] THEN
  MP_TAC(SPECL [`a:chain_complex`; `h:linear_map`; `gf:linear_map`]
    BAR_HOMOTOPY_VALID) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`ws:graded_generator list`; `m:int`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `combination_in (complex_member a) (d + &1)
      (apply_map_generator h d c) /\
    combination_in (complex_member a) d (apply_map_generator gf d c)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `valid_map gf` THEN UNDISCH_TAC `valid_map h` THEN
    REWRITE_TAC[VALID_MAP_ALT] THEN ASM_SIMP_TAC[INT_ADD_RID];
    ALL_TAC] THEN
  MP_TAC(SPECL [`a:chain_complex`; `d + &1`; `m:int`;
    `apply_map_generator h d c`;
    `generator_combination m (Abar ws)`] BAR_PREFIX_COMBINATION) THEN
  ASM_SIMP_TAC[COMBINATION_GENERATOR; CHAIN_OF_GENERATOR_COMBINATION;
    INT_ARITH `&1 <= d ==> &1 <= d + &1`] THEN
  REWRITE_TAC[INT_ARITH `(d + &1) + &1 + m = (d + &1 + m) +
    &1:int`] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`a:chain_complex`; `d:int`; `m + &1`;
    `apply_map_generator gf d c`;
    `apply_map_generator (bar_homotopy (vertical_bar a) h gf) m
       (Abar ws)`] BAR_PREFIX_COMBINATION) THEN
  ASM_REWRITE_TAC[INT_ARITH `d + &1 + m + &1 = (d + &1 + m) + &1:int`]
  THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`complex_member (vertical_bar a)`; `(d + &1 + m) + &1`;
    `bar_prefix (apply_map_generator h d c)
       (generator_combination m (Abar ws))`] COMBINATION_NEGATE) THEN
  MP_TAC(ISPECL [`complex_member (vertical_bar a)`; `(d + &1 + m) + &1`;
    `sign_power (d + &1)`;
    `bar_prefix (apply_map_generator gf d c)
       (apply_map_generator (bar_homotopy (vertical_bar a) h gf) m
          (Abar ws))`] COMBINATION_SCALE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`complex_member (vertical_bar a)`; `(d + &1 + m) + &1`;
    `negate_combination (bar_prefix (apply_map_generator h d c)
       (generator_combination m (Abar ws)))`;
    `scale_combination (sign_power (d + &1))
       (bar_prefix (apply_map_generator gf d c)
          (apply_map_generator (bar_homotopy (vertical_bar a) h gf) m
             (Abar ws)))`] COMBINATION_ADD) THEN
  ASM_SIMP_TAC[]);;

(* the chains of words of j letters are closed under the operations on
   chains, and putting a letter before them adds one letter *)
let BAR_LETTERS_CLOSED = prove
 (`(!j. frag_0 IN bar_letters j) /\
   (!j x y. x IN bar_letters j /\ y IN bar_letters j
            ==> frag_add x y IN bar_letters j) /\
   (!j x y. x IN bar_letters j /\ y IN bar_letters j
            ==> frag_sub x y IN bar_letters j) /\
   (!j x. x IN bar_letters j ==> frag_neg x IN bar_letters j) /\
   (!j k x. x IN bar_letters j ==> frag_cmul k x IN bar_letters j) /\
   (!j ws. LENGTH ws = j ==> frag_of (Abar ws) IN bar_letters j) /\
   (!j d x w. w IN bar_letters j
              ==> bar_prefix_frag d x w IN bar_letters (j + 1))`,
  SUBGOAL_THEN
   `!j c. c IN bar_letters j <=>
          frag_support c SUBSET {v | ?l. v = Abar l /\ LENGTH l = j}`
  (fun th -> REWRITE_TAC[th])
  THENL [REWRITE_TAC[bar_letters; IN_ELIM_THM; SUBSET]; ALL_TAC] THEN
  REWRITE_TAC[FRAG_SUPPORT_0; EMPTY_SUBSET; FRAG_SUPPORT_NEG;
    FRAG_SUPPORT_OF; SING_SUBSET; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [MESON_TAC[FRAG_SUPPORT_ADD; SUBSET_TRANS; UNION_SUBSET];
    MESON_TAC[FRAG_SUPPORT_SUB; SUBSET_TRANS; UNION_SUBSET];
    MESON_TAC[FRAG_SUPPORT_CMUL; SUBSET_TRANS];
    MESON_TAC[];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[bar_prefix_frag] THEN
  MATCH_MP_TAC FRAG_SUPPORT_FRAG_EXTEND_SUBSET THEN
  EXISTS_TAC `(:generator)` THEN REWRITE_TAC[SUBSET_UNIV] THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC FRAG_SUPPORT_FRAG_EXTEND_SUBSET THEN
  EXISTS_TAC `{v | ?l. v = Abar l /\ LENGTH l = j}` THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[BAR_PREFIX_ON_WORD; FRAG_SUPPORT_OF; SING_SUBSET;
    IN_ELIM_THM; injectivity "generator"; LENGTH; UNWIND_THM1] THEN
  ARITH_TAC);;

(* (b) the vertical differential, the horizontal differential, the bar of
   a map of degree 0 and the bar of a homotopy on [x | w] and on [] *)
let BAR_WORDS_MAPS = prove
 (`(!a d m x w.
      valid_complex a /\ degree_one_cycles a /\ &1 <= d /\
      x IN group_carrier (FST (complex_of a) d) /\
      w IN group_carrier (FST (complex_of (vertical_bar a)) m)
      ==> SND (complex_of (vertical_bar a)) (d + &1 + m)
            (bar_prefix_frag d x w) =
          frag_add
            (frag_neg (bar_prefix_frag (d - &1) (SND (complex_of
              a) d x) w))
            (frag_cmul (sign_power (d + &1))
               (bar_prefix_frag d x
                  (SND (complex_of (vertical_bar a)) m w)))) /\
   (!a. SND (complex_of (vertical_bar a)) (&0) (frag_of (Abar [])) =
        frag_0) /\
   (!alg d m x w.
      valid_algebra alg /\ degree_one_cycles (algebra_complex alg) /\
      &1 <= d /\
      x IN group_carrier (FST (complex_of (algebra_complex alg)) d) /\
      w IN group_carrier
             (FST (complex_of (vertical_bar (algebra_complex alg))) m)
      ==> map_frag (horizontal_bar_differential
                      (vertical_bar (algebra_complex alg)) alg)
            (d + &1 + m) (bar_prefix_frag d x w) =
          frag_cmul (sign_power (d + &1))
            (frag_add (bar_multiply (algebra_product alg) d x w)
               (bar_prefix_frag d x
                  (map_frag (horizontal_bar_differential
                               (vertical_bar (algebra_complex alg)) alg)
                     m w)))) /\
   (!alg. map_frag (horizontal_bar_differential
                      (vertical_bar (algebra_complex alg)) alg)
            (&0) (frag_of (Abar [])) = frag_0) /\
   (!a b f d m x w.
      valid_complex a /\ degree_one_cycles a /\ valid_map f /\
      map_source f = a /\ map_target f = b /\ map_degree f = &0 /\
      &1 <= d /\ x IN group_carrier (FST (complex_of a) d) /\
      w IN group_carrier (FST (complex_of (vertical_bar a)) m)
      ==> map_frag (bar_map (vertical_bar a) (vertical_bar b) f)
            (d + &1 + m) (bar_prefix_frag d x w) =
          bar_prefix_frag d (map_frag f d x)
            (map_frag (bar_map (vertical_bar a) (vertical_bar b)
              f) m w)) /\
   (!s t f. map_frag (bar_map s t f) (&0) (frag_of (Abar [])) =
            frag_of (Abar [])) /\
   (!a h gf d m x w.
      valid_complex a /\ degree_one_cycles a /\
      valid_map h /\ map_source h = a /\ map_target h = a /\
      map_degree h = &1 /\
      valid_map gf /\ map_source gf = a /\ map_target gf = a /\
      map_degree gf = &0 /\
      &1 <= d /\ x IN group_carrier (FST (complex_of a) d) /\
      w IN group_carrier (FST (complex_of (vertical_bar a)) m)
      ==> map_frag (bar_homotopy (vertical_bar a) h gf) (d + &1 + m)
            (bar_prefix_frag d x w) =
          frag_add (frag_neg (bar_prefix_frag (d + &1)
            (map_frag h d x) w))
            (frag_cmul (sign_power (d + &1))
               (bar_prefix_frag d (map_frag gf d x)
                  (map_frag (bar_homotopy (vertical_bar a) h gf) m w))))
                    /\
   (!v h gf. map_frag (bar_homotopy v h gf) (&0) (frag_of (Abar [])) =
             frag_0)`,
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
     MATCH_MP_TAC VERTICAL_BAR_DIFFERENTIAL_FRAG THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[SND_COMPLEX_OF; FRAG_EXTEND_OF;
      VERTICAL_BAR_DIFFERENTIAL_CLAUSES; COMBINATION_ZERO];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC HORIZONTAL_BAR_FRAG THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[map_frag; FRAG_EXTEND_OF; HORIZONTAL_BAR_CLAUSES;
      COMBINATION_ZERO];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC BAR_MAP_FRAG THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[map_frag; FRAG_EXTEND_OF; BAR_MAP_CLAUSES;
      CHAIN_OF_GENERATOR_COMBINATION];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC BAR_HOMOTOPY_FRAG THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[map_frag; FRAG_EXTEND_OF; BAR_HOMOTOPY_CLAUSES;
      COMBINATION_ZERO]]);;

(* the facts about a word [c | t] of the vertical bar complex that the
   inductions on words use *)
let VERTICAL_BAR_CONS = prove
 (`!a n d c t.
     complex_member (vertical_bar a) n (Abar (CONS (Deg d c) t))
     ==> &1 <= d /\ complex_member a d c /\
         complex_member (vertical_bar a) (bar_word_degree t) (Abar t) /\
         n = d + &1 + bar_word_degree t /\
         frag_of c IN group_carrier (FST (complex_of a) d) /\
         frag_of (Abar t) IN
         group_carrier (FST (complex_of (vertical_bar a))
                          (bar_word_degree t))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[VERTICAL_BAR_MEMBER; injectivity "generator"; UNWIND_THM1;
    ALL_BAR_LETTERS; BAR_WORD_DEGREE_CLAUSES] THEN
  STRIP_TAC THEN
  ASM_REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM; FRAG_SUPPORT_OF;
    SING_SUBSET; VERTICAL_BAR_MEMBER; injectivity "generator";
    UNWIND_THM1] THEN
  ASM_INT_ARITH_TAC);;

(* the empty word has degree 0 *)
let VERTICAL_BAR_NIL = prove
 (`!a n. complex_member (vertical_bar a) n (Abar []) ==> n = &0`,
  REWRITE_TAC[VERTICAL_BAR_MEMBER; injectivity "generator"; UNWIND_THM1;
    BAR_WORD_DEGREE_CLAUSES] THEN
  MESON_TAC[]);;

(* rewrite with |- F k0 a = r every subterm F k a of the goal whose k
   is k0 by integer arithmetic *)
let BAR_DEGREE_REWRITE_TAC th (asl,w) =
  let l = lhs(concl th) in
  let fk0,arg = dest_comb l in
  let f,k0 = dest_comb fk0 in
  let ts = setify(find_terms (fun t -> is_comb t && rand t = arg &&
    is_comb(rator t) && rator(rator t) = f) w) in
  let mk t = let k = rand(rator t) in
    let eq = if k = k0 then REFL k else INT_ARITH (mk_eq(k,k0)) in
    TRANS (AP_THM (AP_TERM f eq) arg) th in
  let ths = mapfilter mk ts in
  if ths = [] then failwith "BAR_DEGREE_REWRITE_TAC"
  else PURE_REWRITE_TAC ths (asl,w);;

(* use an instance of a rule for the maps of the bar construction on a
   word with a first letter, its hypotheses by the assumptions *)
let BAR_STEP_TAC th tms =
  MP_TAC(ISPECL tms th) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST [ASM_SIMP_TAC[] THEN NO_TAC; ASM_INT_ARITH_TAC];
    DISCH_THEN BAR_DEGREE_REWRITE_TAC];;

(* Lemma "Bar words" (c): the vertical differential, the vertical bar of
   a map of degree 0 and the vertical bar of a homotopy keep the number
   of letters of a word, and the horizontal differential lowers it by
   one and is 0 on the words of at most one letter *)
let BAR_WORDS_LETTERS = prove
 (`(!a n l.
      valid_complex a /\ degree_one_cycles a /\
      complex_member (vertical_bar a) n (Abar l)
      ==> SND (complex_of (vertical_bar a)) n (frag_of (Abar l)) IN
          bar_letters (LENGTH l)) /\
   (!a b f n l.
      valid_map f /\ map_source f = a /\ map_target f = b /\
      map_degree f = &0 /\ complex_member (vertical_bar a) n (Abar l)
      ==> map_frag (bar_map (vertical_bar a) (vertical_bar b) f) n
            (frag_of (Abar l)) IN bar_letters (LENGTH l)) /\
   (!a h gf n l.
      valid_map h /\ map_source h = a /\ map_target h = a /\
      map_degree h = &1 /\
      valid_map gf /\ map_source gf = a /\ map_target gf = a /\
      map_degree gf = &0 /\ complex_member (vertical_bar a) n (Abar l)
      ==> map_frag (bar_homotopy (vertical_bar a) h gf) n
            (frag_of (Abar l)) IN bar_letters (LENGTH l)) /\
   (!alg n l.
      valid_algebra alg /\ degree_one_cycles (algebra_complex alg) /\
      complex_member (vertical_bar (algebra_complex alg)) n (Abar l)
      ==> map_frag (horizontal_bar_differential
                      (vertical_bar (algebra_complex alg)) alg) n
            (frag_of (Abar l)) IN bar_letters (LENGTH l - 1) /\
          (LENGTH l <= 1
           ==> map_frag (horizontal_bar_differential
                           (vertical_bar (algebra_complex alg)) alg) n
                 (frag_of (Abar l)) = frag_0))`,
  let WORD_TAC =
    MATCH_MP_TAC list_INDUCT THEN CONJ_TAC THENL
     [GEN_TAC THEN
       DISCH_THEN(SUBST1_TAC o MATCH_MP VERTICAL_BAR_NIL) THEN
      REWRITE_TAC[BAR_WORDS_MAPS; LENGTH] THEN
      SIMP_TAC[BAR_LETTERS_CLOSED; LENGTH; LE_0;
        ARITH_RULE `0 - 1 = 0`];
      ALL_TAC] THEN
    X_GEN_TAC `e:graded_generator` THEN
    X_GEN_TAC `t:graded_generator list` THEN DISCH_TAC THEN
    MP_TAC(ISPEC `e:graded_generator`
      (CONJUNCT1 (CONJUNCT2 (cases "generator")))) THEN
    DISCH_THEN(X_CHOOSE_THEN `k:int` (X_CHOOSE_THEN `y:generator`
      SUBST1_TAC)) THEN
    X_GEN_TAC `n:int` THEN
    DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP VERTICAL_BAR_CONS) THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && is_var(lhs(concl th)))) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `bar_word_degree t`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    REWRITE_TAC[LENGTH; ADD1; ARITH_RULE `(n + 1) - 1 = n`] THEN
    REWRITE_TAC[GSYM(CONJUNCT1 BAR_PREFIX_FRAG_CLAUSES)] in
  let CLOSED_TAC =
    REPEAT(FIRST
     [MATCH_MP_TAC(el 6 (CONJUNCTS BAR_LETTERS_CLOSED));
      MATCH_MP_TAC(el 1 (CONJUNCTS BAR_LETTERS_CLOSED)) THEN CONJ_TAC;
      MATCH_MP_TAC(el 3 (CONJUNCTS BAR_LETTERS_CLOSED));
      MATCH_MP_TAC(el 4 (CONJUNCTS BAR_LETTERS_CLOSED))]) THEN
    ASM_SIMP_TAC[BAR_LETTERS_CLOSED] in
  REPEAT CONJ_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (can (term_match []
      `complex_member v n (Abar l)`) o concl)) THEN
    SPEC_TAC(`n:int`,`n:int`) THEN
    SPEC_TAC(`l:graded_generator list`,`l:graded_generator list`) THEN
    WORD_TAC THEN
    BAR_STEP_TAC VERTICAL_BAR_DIFFERENTIAL_FRAG
     [`a:chain_complex`; `k:int`; `bar_word_degree t`;
      `frag_of (y:generator)`; `frag_of (Abar t)`] THEN
    CLOSED_TAC;
    REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (can (term_match []
      `complex_member v n (Abar l)`) o concl)) THEN
    SPEC_TAC(`n:int`,`n:int`) THEN
    SPEC_TAC(`l:graded_generator list`,`l:graded_generator list`) THEN
    WORD_TAC THEN
    BAR_STEP_TAC BAR_MAP_FRAG
     [`a:chain_complex`; `b:chain_complex`; `f:linear_map`; `k:int`;
      `bar_word_degree t`; `frag_of (y:generator)`;
      `frag_of (Abar t)`] THEN
    CLOSED_TAC;
    REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (can (term_match []
      `complex_member v n (Abar l)`) o concl)) THEN
    SPEC_TAC(`n:int`,`n:int`) THEN
    SPEC_TAC(`l:graded_generator list`,`l:graded_generator list`) THEN
    WORD_TAC THEN
    BAR_STEP_TAC BAR_HOMOTOPY_FRAG
     [`a:chain_complex`; `h:linear_map`; `gf:linear_map`; `k:int`;
      `bar_word_degree t`; `frag_of (y:generator)`;
      `frag_of (Abar t)`] THEN
    CLOSED_TAC;
    REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (can (term_match []
      `complex_member v n (Abar l)`) o concl)) THEN
    SPEC_TAC(`n:int`,`n:int`) THEN
    SPEC_TAC(`l:graded_generator list`,`l:graded_generator list`) THEN
    WORD_TAC THEN
    BAR_STEP_TAC HORIZONTAL_BAR_FRAG
     [`alg:algebra`; `k:int`; `bar_word_degree t`;
      `frag_of (y:generator)`; `frag_of (Abar t)`] THEN
    MP_TAC(ISPEC `t:graded_generator list`
      (CONJUNCT2 (CONJUNCT2 (cases "generator")))) THEN
    DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN
      `e':graded_generator` (X_CHOOSE_THEN `t':graded_generator list`
        SUBST_ALL_TAC))) THENL
     [FIRST_X_ASSUM(MP_TAC o check (is_conj o concl)) THEN
      REWRITE_TAC[LENGTH; LE_0] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[BAR_MULTIPLY_CLAUSES;
        BAR_PREFIX_FRAG_CLAUSES] THEN
      REWRITE_TAC[FRAG_MODULE `frag_cmul k (frag_add frag_0 frag_0) =
                               frag_0:generator frag`] THEN
      REWRITE_TAC[BAR_LETTERS_CLOSED];
      ALL_TAC] THEN
    MP_TAC(ISPEC `e':graded_generator`
      (CONJUNCT1 (CONJUNCT2 (cases "generator")))) THEN
    DISCH_THEN(X_CHOOSE_THEN `k':int` (X_CHOOSE_THEN `z:generator`
      SUBST_ALL_TAC)) THEN
    REWRITE_TAC[LENGTH; ARITH_RULE `~(SUC n + 1 <= 1)`] THEN
    REWRITE_TAC[BAR_MULTIPLY_CLAUSES] THEN
    FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o check (is_conj o concl)) THEN
    REWRITE_TAC[LENGTH; ARITH_RULE `SUC n - 1 = n`] THEN DISCH_TAC THEN
    MATCH_MP_TAC(el 4 (CONJUNCTS BAR_LETTERS_CLOSED)) THEN
    MATCH_MP_TAC(el 1 (CONJUNCTS BAR_LETTERS_CLOSED)) THEN
    REWRITE_TAC[ADD1] THEN CONJ_TAC THEN
    MATCH_MP_TAC(el 6 (CONJUNCTS BAR_LETTERS_CLOSED)) THEN
    ASM_SIMP_TAC[BAR_LETTERS_CLOSED]]);;

(* the differential of a complex on a generator, and on a multiple *)
let SND_COMPLEX_OF_GENERATOR = prove
 (`(!c n g. SND (complex_of c) n (frag_of g) =
            chain_of (differential c n g)) /\
   (!c n k x. SND (complex_of c) n (frag_cmul k x) =
              frag_cmul k (SND (complex_of c) n x))`,
  REWRITE_TAC[SND_COMPLEX_OF; FRAG_EXTEND_OF; FRAG_EXTEND_CMUL]);;

(* a valid combination gives a chain of the carrier *)
let COMBINATION_IN_CARRIER = prove
 (`!c n x. combination_in (complex_member c) n x
           ==> chain_of x IN group_carrier (FST (complex_of c) n)`,
  REPEAT STRIP_TAC THEN
    REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM] THEN
  MATCH_MP_TAC COMBINATION_SUPPORT_GSPEC THEN ASM_REWRITE_TAC[]);;

(* the sign of a letter of degree d - 1 is minus that of degree d *)
let SIGN_POWER_PREDECESSOR = prove
 (`!d. sign_power d = --(sign_power (d + &1))`,
  REWRITE_TAC[SIGN_POWER_ADD; SIGN_POWER_VALUES] THEN INT_ARITH_TAC);;

(* d_v d_v = 0 on the words *)
let VERTICAL_BAR_DIFFERENTIAL_SQUARE = prove
 (`!a. valid_complex a /\ degree_one_cycles a
       ==> !l n. complex_member (vertical_bar a) n (Abar l)
                 ==> SND (complex_of (vertical_bar a)) (n - &1)
                       (SND (complex_of (vertical_bar a)) n
                          (frag_of (Abar l))) = frag_0`,
  GEN_TAC THEN STRIP_TAC THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SND_COMPLEX_OF_GENERATOR;
      VERTICAL_BAR_DIFFERENTIAL_CLAUSES; COMBINATION_ZERO;
      COMPLEX_DIFFERENTIAL_ADDITIVE];
    ALL_TAC] THEN
  MP_TAC(ISPEC `h:graded_generator`
    (CONJUNCT1 (CONJUNCT2 (cases "generator")))) THEN
  DISCH_THEN(X_CHOOSE_THEN `d:int` (X_CHOOSE_THEN `c:generator`
    SUBST_ALL_TAC)) THEN
  X_GEN_TAC `n:int` THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP VERTICAL_BAR_CONS) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)))) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `bar_word_degree t`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `m = bar_word_degree t` THEN
  MP_TAC(SPECL [`a:chain_complex`; `d:int`; `m:int`; `c:generator`;
    `t:graded_generator list`] VERTICAL_BAR_DIFFERENTIAL_GENERATOR) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM(CONJUNCT1 SND_COMPLEX_OF_GENERATOR)] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[COMPLEX_DIFFERENTIAL_ADDITIVE;
    SND_COMPLEX_OF_GENERATOR] THEN
  REWRITE_TAC[GSYM(CONJUNCT1 SND_COMPLEX_OF_GENERATOR)] THEN
  ABBREV_TAC `x = SND (complex_of a) d (frag_of c)` THEN
  ABBREV_TAC `w = SND (complex_of (vertical_bar a)) m
    (frag_of (Abar t))`
  THEN
  SUBGOAL_THEN
   `x IN group_carrier (FST (complex_of a) (d - &1)) /\
    w IN group_carrier (FST (complex_of (vertical_bar a)) (m - &1)) /\
    SND (complex_of a) (d - &1) x = frag_0 /\
    (d = &1 ==> x = frag_0)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["x"; "w"] THEN
    REWRITE_TAC[SND_COMPLEX_OF_GENERATOR] THEN REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[COMBINATION_IN_CARRIER; VALID_COMPLEX_DIFFERENTIAL];
      MATCH_MP_TAC COMBINATION_IN_CARRIER THEN
      MATCH_MP_TAC(MATCH_MP VERTICAL_BAR_DIFFERENTIAL_VALID
        (ASSUME `valid_complex a /\ degree_one_cycles a`)) THEN
      ASM_REWRITE_TAC[];
      ASM_MESON_TAC[VALID_COMPLEX_DIFFERENTIAL];
      ASM_MESON_TAC[degree_one_cycles]];
    ALL_TAC] THEN
  (* the first term: d_v [d c | t] = (-1)^d [d c | d_v t] *)
  SUBGOAL_THEN
   `SND (complex_of (vertical_bar a)) ((d + &1 + m) - &1)
      (bar_prefix_frag (d - &1) x (frag_of (Abar t))) =
    frag_cmul (sign_power d) (bar_prefix_frag (d - &1) x w)`
  SUBST1_TAC THENL
   [ASM_CASES_TAC `d = &1` THENL
     [ASM_SIMP_TAC[BAR_PREFIX_FRAG_CLAUSES;
        COMPLEX_DIFFERENTIAL_ADDITIVE] THEN
      CONV_TAC FRAG_MODULE;
      ALL_TAC] THEN
    MP_TAC(SPECL [`a:chain_complex`; `d - &1`; `m:int`;
      `x:generator frag`;
      `frag_of (Abar t)`] VERTICAL_BAR_DIFFERENTIAL_FRAG) THEN
    ASM_REWRITE_TAC[INT_ARITH `(d - &1) + &1 + m = (d + &1 + m) - &1`;
      INT_ARITH `(d - &1) + &1 = d`] THEN
    ANTS_TAC THENL [ASM_INT_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[BAR_PREFIX_FRAG_CLAUSES] THEN CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  (* the second term: d_v [c | d_v t] = - [d c | d_v t] *)
  MP_TAC(SPECL [`a:chain_complex`; `d:int`; `m - &1`;
    `frag_of (c:generator)`;
    `w:generator frag`] VERTICAL_BAR_DIFFERENTIAL_FRAG) THEN
  ASM_REWRITE_TAC[INT_ARITH `d + &1 + m - &1 = (d + &1 + m) - &1`] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `SND (complex_of (vertical_bar a)) (m - &1) w = frag_0`
  SUBST1_TAC THENL [EXPAND_TAC "w" THEN ASM_MESON_TAC[]; ALL_TAC]
  THEN REWRITE_TAC[BAR_PREFIX_FRAG_CLAUSES] THEN
  SUBST1_TAC(SPEC `d:int` SIGN_POWER_PREDECESSOR) THEN
  CONV_TAC FRAG_MODULE);;

(* the vertical bar complex of a valid complex without differential in
   degree 1 is valid *)
let VERTICAL_BAR_VALID = prove
 (`!a. valid_complex a /\ degree_one_cycles a
       ==> valid_complex (vertical_bar a)`,
  GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[VALID_COMPLEX_DIFFERENTIAL] THEN
  CONJ_TAC THEN MAP_EVERY X_GEN_TAC [`n:int`; `g:generator`] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `l:graded_generator list`
    (SUBST_ALL_TAC o CONJUNCT1) o
      REWRITE_RULE[VERTICAL_BAR_MEMBER]) THENL
   [ASM_MESON_TAC[VERTICAL_BAR_DIFFERENTIAL_VALID];
    REWRITE_TAC[GSYM(CONJUNCT1 SND_COMPLEX_OF_GENERATOR)] THEN
    ASM_MESON_TAC[VERTICAL_BAR_DIFFERENTIAL_SQUARE]]);;

(* a sign is 1 or -1 *)
let SIGN_POWER_CASES = prove
 (`!k. sign_power k = &1 \/ sign_power k = -- &1`,
  REWRITE_TAC[sign_power] THEN MESON_TAC[]);;

(* m(x, w) is linear in w *)
let BAR_MULTIPLY_LINEAR = prove
 (`!mu d x w1 w2 k.
     bar_multiply mu d x (frag_add w1 w2) =
     frag_add (bar_multiply mu d x w1) (bar_multiply mu d x w2) /\
     bar_multiply mu d x (frag_neg w1) = frag_neg
       (bar_multiply mu d x w1)
     /\
     bar_multiply mu d x (frag_cmul k w1) =
     frag_cmul k (bar_multiply mu d x w1)`,
  REWRITE_TAC[bar_multiply; FRAG_EXTEND_ADD; FRAG_EXTEND_NEG;
    FRAG_EXTEND_CMUL]);;

(* m(x, [y | v]) = [x . y | v] on chains *)
let BAR_MULTIPLY_PREFIX = prove
 (`!a mu d e x y v k.
     v IN group_carrier (FST (complex_of (vertical_bar a)) k)
     ==> bar_multiply mu d x (bar_prefix_frag e y v) =
         bar_prefix_frag (d + e) (map_frag mu (d + e)
           (tensor_frag d e x y))
           v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM] THEN
  SPEC_TAC(`v:generator frag`,`v:generator frag`) THEN
  MATCH_MP_TAC FRAG_INDUCTION THEN
  REWRITE_TAC[BAR_PREFIX_FRAG_CLAUSES; BAR_MULTIPLY_CLAUSES] THEN
  CONJ_TAC THENL
   [ALL_TAC; REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]] THEN
  X_GEN_TAC `w:generator` THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `ws:graded_generator list`
    (SUBST1_TAC o CONJUNCT1) o REWRITE_RULE[VERTICAL_BAR_MEMBER]) THEN
  MP_TAC(ISPECL [`\y:generator frag.
      bar_multiply mu d x (bar_prefix_frag e y (frag_of (Abar ws))) =
      bar_prefix_frag (d + e) (map_frag mu (d + e)
        (tensor_frag d e x y))
        (frag_of (Abar ws))`; `(:generator)`] FRAG_INDUCTION) THEN
  REWRITE_TAC[SUBSET_UNIV; BAR_PREFIX_FRAG_CLAUSES;
    BAR_MULTIPLY_CLAUSES;
    TENSOR_FRAG_CLAUSES; MAP_FRAG_ADDITIVE] THEN
  ANTS_TAC THENL
   [SIMP_TAC[BAR_MULTIPLY_CLAUSES; TENSOR_FRAG_CLAUSES; map_frag;
      FRAG_EXTEND_OF; BAR_PREFIX_FRAG_CLAUSES];
    DISCH_THEN(MATCH_ACCEPT_TAC o SPEC `y:generator frag`)]);;

(* the horizontal differential is a valid map of degree -1 on the
   vertical bar complex *)
let HORIZONTAL_BAR_MAP = prove
 (`!alg. valid_algebra alg /\ degree_one_cycles (algebra_complex alg)
         ==> valid_map (horizontal_bar_differential
                          (vertical_bar (algebra_complex alg)) alg)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `alg:algebra` HORIZONTAL_BAR_VALID) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[horizontal_bar_differential; LET_DEF; LET_END_DEF] THEN
  DISCH_TAC THEN MATCH_MP_TAC VALID_MAP_ON_GENERATORS THEN
  MAP_EVERY X_GEN_TAC [`n:int`; `g:generator`] THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `l:graded_generator list`
    (SUBST_ALL_TAC o CONJUNCT1) o
      REWRITE_RULE[VERTICAL_BAR_MEMBER]) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`l:graded_generator list`;
    `n:int`]) THEN
  ASM_REWRITE_TAC[map_on_generators; APPLY_MAP_ACTION;
    INT_ARITH `n + -- &1 = n - &1`] THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV ["Abar"])) THEN
  REWRITE_TAC[]);;

(* map_frag on multiples *)
let MAP_FRAG_CMUL = prove
 (`!f n k x. map_frag f n (frag_cmul k x) = frag_cmul k
   (map_frag f n x)`,
  REWRITE_TAC[map_frag; FRAG_EXTEND_CMUL]);;

(* the sign of the product of letters of degrees d and e *)
let SIGN_POWER_PRODUCT = prove
 (`!d e. sign_power ((d + e) + &1) =
         --(sign_power (d + &1) * sign_power (e + &1))`,
  REWRITE_TAC[SIGN_POWER_ADD; SIGN_POWER_VALUES] THEN INT_ARITH_TAC);;

(* the facts about a valid algebra that the bar construction uses: its
   complex is valid, the product is valid on the carriers, and it is
   associative *)
let VALID_ALGEBRA_FACTS = prove
 (`!alg. valid_algebra alg
         ==> valid_complex (algebra_complex alg) /\
             valid_chain_map (algebra_product alg) /\
             map_source (algebra_product alg) =
             tensor_product (algebra_complex alg) (algebra_complex alg)
               /\
             map_target (algebra_product alg) = algebra_complex alg /\
             (!p q x y.
                x IN group_carrier (FST (complex_of
                  (algebra_complex alg)) p)
                /\
                y IN group_carrier (FST (complex_of
                  (algebra_complex alg)) q)
                ==> map_frag (algebra_product alg) (p + q)
                      (tensor_frag p q x y) IN
                    group_carrier
                      (FST (complex_of (algebra_complex alg))
                        (p + q))) /\
             (!p q r x y z.
                x IN group_carrier (FST (complex_of
                  (algebra_complex alg)) p)
                /\
                y IN group_carrier (FST (complex_of
                  (algebra_complex alg)) q)
                /\
                z IN group_carrier (FST (complex_of
                  (algebra_complex alg)) r)
                ==> map_frag (algebra_product alg) ((p + q) + r)
                      (tensor_frag (p + q) r
                         (map_frag (algebra_product alg) (p + q)
                            (tensor_frag p q x y)) z) =
                    map_frag (algebra_product alg) (p + (q + r))
                      (tensor_frag p (q + r) x
                         (map_frag (algebra_product alg) (q + r)
                            (tensor_frag q r y z))))`,
  GEN_TAC THEN MP_TAC(ISPEC `alg:algebra` (cases "algebra")) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:chain_complex` (X_CHOOSE_THEN
    `mu:linear_map` SUBST1_TAC)) THEN
  REWRITE_TAC[valid_algebra; algebra_complex; algebra_product] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ASSUME `valid_chain_map mu`) THEN
  REWRITE_TAC[valid_chain_map] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`mu:linear_map`; `p + q:int`; `tensor_frag p q x y`]
    MAP_FRAG_IN_CARRIER) THEN
  ASM_SIMP_TAC[TENSOR_FRAG_CARRIER; INT_ADD_RID]);;

(* m(x, m(y, w)) = m(x . y, w) on words, by the associativity *)
let BAR_MULTIPLY_ASSOC = prove
 (`!alg d e x y ws k.
     valid_algebra alg /\
     x IN group_carrier (FST (complex_of (algebra_complex alg)) d) /\
     y IN group_carrier (FST (complex_of (algebra_complex alg)) e) /\
     complex_member (vertical_bar (algebra_complex alg)) k (Abar ws)
     ==> bar_multiply (algebra_product alg) d x
           (bar_multiply (algebra_product alg) e y (frag_of
             (Abar ws))) =
         bar_multiply (algebra_product alg) (d + e)
           (map_frag (algebra_product alg) (d + e)
             (tensor_frag d e x y))
           (frag_of (Abar ws))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPEC `ws:graded_generator list`
    (CONJUNCT2 (CONJUNCT2 (cases "generator")))) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN
    `h:graded_generator` (X_CHOOSE_THEN `t:graded_generator list`
      SUBST1_TAC))) THEN
  REWRITE_TAC[BAR_MULTIPLY_CLAUSES] THEN
  MP_TAC(ISPEC `h:graded_generator`
    (CONJUNCT1 (CONJUNCT2 (cases "generator")))) THEN
  DISCH_THEN(X_CHOOSE_THEN `f:int` (X_CHOOSE_THEN `z:generator`
    SUBST1_TAC)) THEN
  REWRITE_TAC[BAR_MULTIPLY_CLAUSES] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o MATCH_MP
    VALID_ALGEBRA_FACTS) (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (STRIP_ASSUME_TAC o MATCH_MP
        VERTICAL_BAR_CONS)))) THEN
  MP_TAC(ISPECL [`algebra_complex alg`; `algebra_product alg`; `d:int`;
    `e + f:int`; `x:generator frag`;
    `map_frag (algebra_product alg) (e + f) (tensor_frag e f y
      (frag_of z))`;
    `frag_of (Abar t)`; `bar_word_degree t`] BAR_MULTIPLY_PREFIX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`d:int`; `e:int`; `f:int`;
    `x:generator frag`; `y:generator frag`;
      `frag_of (z:generator)`]) THEN
  ASM_REWRITE_TAC[GSYM INT_ADD_ASSOC] THEN SIMP_TAC[]);;

(* d_h d_h = 0 on the words *)
let HORIZONTAL_BAR_SQUARE = prove
 (`!alg. valid_algebra alg /\ degree_one_cycles (algebra_complex alg)
         ==> !l n. complex_member (vertical_bar (algebra_complex alg)) n
                     (Abar l)
                   ==> map_frag (horizontal_bar_differential
                                   (vertical_bar
                                     (algebra_complex alg)) alg)
                         (n - &1)
                         (map_frag (horizontal_bar_differential
                                      (vertical_bar
                                        (algebra_complex alg))
                                      alg) n (frag_of (Abar l))) =
                       frag_0`,
  GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP VALID_ALGEBRA_FACTS) THEN
  MP_TAC(SPEC `alg:algebra` HORIZONTAL_BAR_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!m w. w IN group_carrier
             (FST (complex_of (vertical_bar (algebra_complex alg))) m)
          ==> map_frag (horizontal_bar_differential
                          (vertical_bar (algebra_complex alg))
                            alg) m w IN
              group_carrier
                (FST (complex_of (vertical_bar (algebra_complex alg)))
                   (m - &1))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`horizontal_bar_differential
      (vertical_bar (algebra_complex alg)) alg`; `m:int`;
      `w:generator frag`] MAP_FRAG_IN_CARRIER) THEN
    ASM_REWRITE_TAC[HORIZONTAL_BAR_CLAUSES; INT_ARITH `m + --
      &1 = m - &1`];
    ALL_TAC] THEN
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[map_frag; FRAG_EXTEND_OF; HORIZONTAL_BAR_CLAUSES;
      COMBINATION_ZERO; FRAG_EXTEND_0];
    ALL_TAC] THEN
  MP_TAC(ISPEC `h:graded_generator`
    (CONJUNCT1 (CONJUNCT2 (cases "generator")))) THEN
  DISCH_THEN(X_CHOOSE_THEN `d:int` (X_CHOOSE_THEN `c:generator`
    SUBST_ALL_TAC)) THEN
  X_GEN_TAC `n:int` THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP VERTICAL_BAR_CONS) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)))) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `bar_word_degree t`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPEC `t:graded_generator list`
    (CONJUNCT2 (CONJUNCT2 (cases "generator")))) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN
    `h':graded_generator` (X_CHOOSE_THEN `t':graded_generator list`
      SUBST_ALL_TAC))) THENL
   [REWRITE_TAC[map_frag; FRAG_EXTEND_OF; HORIZONTAL_BAR_CLAUSES;
      COMBINATION_ZERO; FRAG_EXTEND_0];
    ALL_TAC] THEN
  MP_TAC(ISPEC `h':graded_generator`
    (CONJUNCT1 (CONJUNCT2 (cases "generator")))) THEN
  DISCH_THEN(X_CHOOSE_THEN `e:int` (X_CHOOSE_THEN `y:generator`
    SUBST_ALL_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP VERTICAL_BAR_CONS o check
    (fun th -> can (term_match [] `complex_member v k (Abar
      (CONS h l))`)
                 (concl th))) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    try lhs(concl th) = `bar_word_degree (CONS (Deg e y) t')`
    with Failure _ -> false)) THEN
  (* d_h [c | w] = e_c (m(c, w) + [c | d_h w]), with m(c, w) =
     [c . y | t'] *)
  MP_TAC(SPECL [`alg:algebra`; `d:int`; `(e + &1 + bar_word_degree t')`;
    `c:generator`;
    `CONS (Deg e y) t'`] HORIZONTAL_BAR_GENERATOR) THEN
  ASM_REWRITE_TAC[BAR_MULTIPLY_CLAUSES] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[MAP_FRAG_CMUL; MAP_FRAG_ADDITIVE] THEN
  SUBGOAL_THEN
   `map_frag (algebra_product alg) (d + e) (tensor_frag d e (frag_of c)
     (frag_of y)) IN group_carrier (FST (complex_of (algebra_complex
     alg)) (d + e))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  (* d_h [c . y | t'] *)
  MP_TAC(SPECL [`alg:algebra`; `d + e:int`; `bar_word_degree t'`;
    `map_frag (algebra_product alg) (d + e) (tensor_frag d e (frag_of c)
      (frag_of y))`; `frag_of (Abar t')`] HORIZONTAL_BAR_FRAG) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(d + e) + &1 + bar_word_degree t' =
                (d + &1 + (e + &1 + bar_word_degree t')) - &1 /\
                d + &1 + (e + &1 + bar_word_degree t') - &1 =
                (d + &1 + (e + &1 + bar_word_degree t')) - &1`
  (fun th -> REWRITE_TAC[th]) THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  ANTS_TAC THENL [ASM_INT_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  (* d_h [c | d_h w] *)
  MP_TAC(SPECL [`alg:algebra`; `d:int`; `(e + &1 + bar_word_degree
    t') - &1`; `frag_of (c:generator)`;
    `map_frag (horizontal_bar_differential (vertical_bar
      (algebra_complex alg)) alg) ((e + &1 + bar_word_degree t'))
      (frag_of (Abar (CONS (Deg e y) t')))`] HORIZONTAL_BAR_FRAG) THEN
  ASM_SIMP_TAC[] THEN
  REWRITE_TAC[INT_ARITH `d + &1 + m - &1 = (d + &1 + m) - &1`] THEN
  DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[BAR_PREFIX_FRAG_CLAUSES] THEN
  (* d_h w = e_y (m(y, t') + [y | d_h t']) *)
  MP_TAC(SPECL [`alg:algebra`; `e:int`; `bar_word_degree t'`;
    `y:generator`;
    `t':graded_generator list`] HORIZONTAL_BAR_GENERATOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[BAR_MULTIPLY_LINEAR] THEN
  MP_TAC(ISPECL [`algebra_complex alg`; `algebra_product alg`; `d:int`;
    `e:int`; `frag_of (c:generator)`; `frag_of (y:generator)`;
    `map_frag (horizontal_bar_differential (vertical_bar
      (algebra_complex alg)) alg) (bar_word_degree t') (frag_of (Abar
      t'))`; `bar_word_degree t' - &1`] BAR_MULTIPLY_PREFIX) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPECL [`alg:algebra`; `d:int`; `e:int`;
    `frag_of (c:generator)`;
    `frag_of (y:generator)`; `t':graded_generator list`;
    `bar_word_degree t'`] BAR_MULTIPLY_ASSOC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[SIGN_POWER_PRODUCT] THEN
  DISJ_CASES_THEN SUBST1_TAC (SPEC `d + &1` SIGN_POWER_CASES) THEN
  CONV_TAC FRAG_MODULE);;

(* the rule of Leibniz for the product of a valid algebra: d (x . y) =
   d x . y + (-1)^p x . d y *)
let ALGEBRA_LEIBNIZ = prove
 (`!alg p q x y.
     valid_algebra alg /\
     x IN group_carrier (FST (complex_of (algebra_complex alg)) p) /\
     y IN group_carrier (FST (complex_of (algebra_complex alg)) q)
     ==> SND (complex_of (algebra_complex alg)) (p + q)
           (map_frag (algebra_product alg) (p + q) (tensor_frag
             p q x y)) =
         frag_add
           (map_frag (algebra_product alg) ((p + q) - &1)
              (tensor_frag (p - &1) q
                 (SND (complex_of (algebra_complex alg)) p x) y))
           (frag_cmul (sign_power p)
              (map_frag (algebra_product alg) ((p + q) - &1)
                 (tensor_frag p (q - &1) x
                    (SND (complex_of (algebra_complex alg)) q y))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP VALID_ALGEBRA_FACTS) THEN
  MP_TAC(ASSUME `valid_chain_map (algebra_product alg)`) THEN
  REWRITE_TAC[VALID_CHAIN_MAP_ALT] THEN
  DISCH_THEN(MP_TAC o SPECL [`p + q:int`; `tensor_frag p q x y`] o
    CONJUNCT2 o CONJUNCT2) THEN
  ASM_SIMP_TAC[TENSOR_FRAG_CARRIER; TENSOR_PRODUCT_DIFFERENTIAL] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[MAP_FRAG_ADDITIVE; MAP_FRAG_CMUL]);;

(* d_v d_h + d_h d_v = 0 on the words *)
let BAR_DIFFERENTIALS_ANTICOMMUTE = prove
 (`!alg. valid_algebra alg /\ degree_one_cycles (algebra_complex alg)
         ==> !l n. complex_member (vertical_bar (algebra_complex alg)) n
                     (Abar l)
                   ==> frag_add
                         (SND (complex_of (vertical_bar
                           (algebra_complex alg)))
                            (n - &1)
                            (map_frag (horizontal_bar_differential
                                         (vertical_bar
                                           (algebra_complex alg))
                                         alg) n (frag_of (Abar l))))
                         (map_frag (horizontal_bar_differential
                                      (vertical_bar
                                        (algebra_complex alg))
                                      alg) (n - &1)
                            (SND (complex_of
                                    (vertical_bar
                                      (algebra_complex alg))) n
                               (frag_of (Abar l)))) =
                       frag_0`,
  GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP VALID_ALGEBRA_FACTS) THEN
  MP_TAC(SPEC `alg:algebra` HORIZONTAL_BAR_MAP) THEN
  MP_TAC(SPEC `algebra_complex alg` VERTICAL_BAR_VALID) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `!m w. w IN group_carrier
             (FST (complex_of (vertical_bar (algebra_complex alg))) m)
          ==> map_frag (horizontal_bar_differential
                          (vertical_bar (algebra_complex alg))
                            alg) m w IN
              group_carrier
                (FST (complex_of (vertical_bar (algebra_complex alg)))
                   (m - &1)) /\
              SND (complex_of (vertical_bar (algebra_complex
                alg))) m w IN
              group_carrier
                (FST (complex_of (vertical_bar (algebra_complex alg)))
                   (m - &1))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[DIFFERENTIAL_IN_CARRIER] THEN
    MP_TAC(ISPECL [`horizontal_bar_differential
      (vertical_bar (algebra_complex alg)) alg`; `m:int`;
      `w:generator frag`] MAP_FRAG_IN_CARRIER) THEN
    ASM_REWRITE_TAC[HORIZONTAL_BAR_CLAUSES; INT_ARITH `m + --
      &1 = m - &1`];
    ALL_TAC] THEN
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[map_frag; FRAG_EXTEND_OF; HORIZONTAL_BAR_CLAUSES;
      SND_COMPLEX_OF_GENERATOR; VERTICAL_BAR_DIFFERENTIAL_CLAUSES;
      COMBINATION_ZERO; FRAG_EXTEND_0;
        COMPLEX_DIFFERENTIAL_ADDITIVE] THEN
    CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  MP_TAC(ISPEC `h:graded_generator`
    (CONJUNCT1 (CONJUNCT2 (cases "generator")))) THEN
  DISCH_THEN(X_CHOOSE_THEN `d:int` (X_CHOOSE_THEN `c:generator`
    SUBST_ALL_TAC)) THEN
  X_GEN_TAC `n:int` THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP VERTICAL_BAR_CONS) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)))) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `bar_word_degree t`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  (* the letter c, its differential, and the case d = 1 *)
  SUBGOAL_THEN
   `SND (complex_of (algebra_complex alg)) d (frag_of c) IN
    group_carrier (FST (complex_of (algebra_complex alg)) (d - &1)) /\
    (d = &1 ==> SND (complex_of (algebra_complex alg)) d (frag_of c) =
                frag_0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[DIFFERENTIAL_IN_CARRIER] THEN
    REWRITE_TAC[SND_COMPLEX_OF_GENERATOR] THEN
    ASM_MESON_TAC[degree_one_cycles];
    ALL_TAC] THEN
  MP_TAC(SPECL [`algebra_complex alg`; `d:int`; `bar_word_degree t`;
    `c:generator`; `t:graded_generator list`]
    VERTICAL_BAR_DIFFERENTIAL_GENERATOR) THEN
  ASM_REWRITE_TAC[GSYM(CONJUNCT1 SND_COMPLEX_OF_GENERATOR)] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[MAP_FRAG_CMUL; MAP_FRAG_ADDITIVE] THEN
  (* d_h [d c | w] = (-1)^d (m(d c, w) + [d c | d_h w]) *)
  SUBGOAL_THEN
   `map_frag (horizontal_bar_differential
                (vertical_bar (algebra_complex alg)) alg)
      ((d + &1 + bar_word_degree t) - &1)
      (bar_prefix_frag (d - &1)
         (SND (complex_of (algebra_complex alg)) d (frag_of c))
         (frag_of (Abar t))) =
    frag_cmul (sign_power d)
      (frag_add
         (bar_multiply (algebra_product alg) (d - &1)
            (SND (complex_of (algebra_complex alg)) d (frag_of c))
            (frag_of (Abar t)))
         (bar_prefix_frag (d - &1)
            (SND (complex_of (algebra_complex alg)) d (frag_of c))
            (map_frag (horizontal_bar_differential
                         (vertical_bar (algebra_complex alg)) alg)
               (bar_word_degree t) (frag_of (Abar t)))))`
  SUBST1_TAC THENL
   [ASM_CASES_TAC `d = &1` THENL
     [ASM_SIMP_TAC[BAR_PREFIX_FRAG_CLAUSES; MAP_FRAG_ADDITIVE] THEN
      REWRITE_TAC[bar_multiply; FRAG_EXTEND_OF] THEN
      MP_TAC(ISPEC `t:graded_generator list`
        (CONJUNCT2 (CONJUNCT2 (cases "generator")))) THEN
      DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN
        `h':graded_generator` (X_CHOOSE_THEN `t':graded_generator list`
          SUBST1_TAC))) THEN
      TRY(MP_TAC(ISPEC `h':graded_generator`
        (CONJUNCT1 (CONJUNCT2 (cases "generator")))) THEN
      DISCH_THEN(X_CHOOSE_THEN `e:int` (X_CHOOSE_THEN `y:generator`
        SUBST1_TAC))) THEN
      REWRITE_TAC[GSYM bar_multiply; BAR_MULTIPLY_CLAUSES;
        TENSOR_FRAG_CLAUSES; MAP_FRAG_ADDITIVE;
          BAR_PREFIX_FRAG_CLAUSES] THEN
      CONV_TAC FRAG_MODULE;
      ALL_TAC] THEN
    MP_TAC(SPECL [`alg:algebra`; `d - &1`; `bar_word_degree t`;
      `SND (complex_of (algebra_complex alg)) d (frag_of c)`;
      `frag_of (Abar t)`] HORIZONTAL_BAR_FRAG) THEN
    ASM_REWRITE_TAC[INT_ARITH `(d - &1) + &1 + m = (d + &1 + m) - &1`;
      INT_ARITH `(d - &1) + &1 = d`] THEN
    ANTS_TAC THENL [ASM_INT_ARITH_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPEC `t:graded_generator list`
    (CONJUNCT2 (CONJUNCT2 (cases "generator")))) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN
    `h':graded_generator` (X_CHOOSE_THEN `t':graded_generator list`
      SUBST_ALL_TAC))) THENL
   [REWRITE_TAC[SND_COMPLEX_OF_GENERATOR;
     VERTICAL_BAR_DIFFERENTIAL_CLAUSES;
      COMBINATION_ZERO; BAR_PREFIX_FRAG_CLAUSES; BAR_MULTIPLY_CLAUSES;
      MAP_FRAG_ADDITIVE] THEN
    REWRITE_TAC[map_frag; FRAG_EXTEND_OF; HORIZONTAL_BAR_CLAUSES;
      COMBINATION_ZERO; FRAG_EXTEND_0; BAR_PREFIX_FRAG_CLAUSES;
      COMPLEX_DIFFERENTIAL_ADDITIVE] THEN
    CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  MP_TAC(ISPEC `h':graded_generator`
    (CONJUNCT1 (CONJUNCT2 (cases "generator")))) THEN
  DISCH_THEN(X_CHOOSE_THEN `e:int` (X_CHOOSE_THEN `y:generator`
    SUBST_ALL_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP VERTICAL_BAR_CONS o check
    (fun th -> can (term_match [] `complex_member v k (Abar
      (CONS h l))`)
                 (concl th))) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    try lhs(concl th) = `bar_word_degree (CONS (Deg e y) t')`
    with Failure _ -> false)) THEN
  SUBGOAL_THEN
   `SND (complex_of (algebra_complex alg)) e (frag_of
     y) IN group_carrier (FST (complex_of (algebra_complex alg))
     (e - &1)) /\
    map_frag (algebra_product alg) (d + e) (tensor_frag d e (frag_of c)
      (frag_of y)) IN group_carrier (FST (complex_of (algebra_complex
      alg)) (d + e))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[DIFFERENTIAL_IN_CARRIER];
    ALL_TAC] THEN
  (* d_h [c | w] = e_c ([c . y | t'] + [c | d_h w]) *)
  MP_TAC(SPECL [`alg:algebra`; `d:int`; `(e + &1 + bar_word_degree t')`;
    `c:generator`;
    `CONS (Deg e y) t'`] HORIZONTAL_BAR_GENERATOR) THEN
  ASM_REWRITE_TAC[BAR_MULTIPLY_CLAUSES] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[COMPLEX_DIFFERENTIAL_ADDITIVE;
    SND_COMPLEX_OF_GENERATOR] THEN
  REWRITE_TAC[GSYM(CONJUNCT1 SND_COMPLEX_OF_GENERATOR)] THEN
  SUBGOAL_THEN `(d + e) + &1 + bar_word_degree
    t' = (d + &1 + (e + &1 + bar_word_degree t')) - &1 /\
                d + &1 + (e + &1 + bar_word_degree
                  t') - &1 = (d + &1 + (e + &1 + bar_word_degree
                  t')) - &1 /\
                (d - &1) + e = (d + e) - &1 /\
                d + (e - &1) = (d + e) - &1`
  (fun th -> REWRITE_TAC[th] THEN ASSUME_TAC th) THENL
   [INT_ARITH_TAC; ALL_TAC] THEN
  (* d_v [c . y | t'] *)
  MP_TAC(SPECL [`algebra_complex alg`; `d + e:int`; `bar_word_degree
    t'`; `map_frag (algebra_product alg) (d + e) (tensor_frag d e
    (frag_of c) (frag_of y))`; `frag_of (Abar t')`]
    VERTICAL_BAR_DIFFERENTIAL_FRAG) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_INT_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  (* d_v [c | d_h w] *)
  MP_TAC(SPECL [`algebra_complex alg`; `d:int`;
    `(e + &1 + bar_word_degree t') - &1`; `frag_of (c:generator)`;
    `map_frag (horizontal_bar_differential (vertical_bar
      (algebra_complex alg)) alg) (e + &1 + bar_word_degree t') (frag_of
      (Abar (CONS (Deg e y) t')))`] VERTICAL_BAR_DIFFERENTIAL_FRAG) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  (* d_h [c | d_v w] *)
  MP_TAC(SPECL [`alg:algebra`; `d:int`; `(e + &1 + bar_word_degree
    t') - &1`; `frag_of (c:generator)`;
    `SND (complex_of (vertical_bar (algebra_complex alg)))
      (e + &1 + bar_word_degree t') (frag_of (Abar (CONS (Deg e y)
      t')))`] HORIZONTAL_BAR_FRAG) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  (* m(c, d_v w) = - [c . d y | t'] + e_y [c . y | d_v t'] *)
  SUBGOAL_THEN
   `bar_multiply (algebra_product alg) d (frag_of c) (SND (complex_of
     (vertical_bar (algebra_complex alg))) (e + &1 + bar_word_degree t')
     (frag_of (Abar (CONS (Deg e y) t')))) =
    frag_add
      (frag_neg (bar_prefix_frag ((d + e) - &1)
         (map_frag (algebra_product alg) ((d + e) - &1)
            (tensor_frag d (e - &1) (frag_of c) (SND (complex_of
              (algebra_complex alg)) e (frag_of y)))) (frag_of
              (Abar t'))))
      (frag_cmul (sign_power (e + &1))
         (bar_prefix_frag (d + e) (map_frag (algebra_product alg)
           (d + e) (tensor_frag d e (frag_of c) (frag_of y)))
            (SND (complex_of (vertical_bar (algebra_complex alg)))
              (bar_word_degree t') (frag_of (Abar t')))))`
  SUBST1_TAC THENL
   [MP_TAC(SPECL [`algebra_complex alg`; `e:int`; `bar_word_degree t'`;
     `y:generator`;
      `t':graded_generator list`]
        VERTICAL_BAR_DIFFERENTIAL_GENERATOR) THEN
    ASM_REWRITE_TAC[GSYM(CONJUNCT1 SND_COMPLEX_OF_GENERATOR)] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[BAR_MULTIPLY_LINEAR] THEN
    MP_TAC(ISPECL [`algebra_complex alg`; `algebra_product alg`;
      `d:int`; `e - &1`; `frag_of (c:generator)`;
      `SND (complex_of (algebra_complex alg)) e (frag_of y)`;
        `frag_of (Abar t')`; `bar_word_degree t'`]
        BAR_MULTIPLY_PREFIX) THEN
    MP_TAC(ISPECL [`algebra_complex alg`; `algebra_product alg`;
      `d:int`; `e:int`; `frag_of (c:generator)`;
      `frag_of (y:generator)`;
      `SND (complex_of (vertical_bar (algebra_complex alg)))
        (bar_word_degree t') (frag_of (Abar t'))`;
        `bar_word_degree t' - &1`]
      BAR_MULTIPLY_PREFIX) THEN
    ASM_SIMP_TAC[DIFFERENTIAL_IN_CARRIER];
    ALL_TAC] THEN
  (* the rule of Leibniz *)
  MP_TAC(SPECL [`alg:algebra`; `d:int`; `e:int`;
    `frag_of (c:generator)`;
    `frag_of (y:generator)`] ALGEBRA_LEIBNIZ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  (* the induction hypothesis *)
  SUBGOAL_THEN
   `map_frag (horizontal_bar_differential (vertical_bar (algebra_complex
     alg)) alg) ((e + &1 + bar_word_degree t') - &1) (SND (complex_of
     (vertical_bar (algebra_complex alg))) (e + &1 + bar_word_degree t')
     (frag_of (Abar (CONS (Deg e y) t')))) =
    frag_neg (SND (complex_of (vertical_bar (algebra_complex alg)))
      ((e + &1 + bar_word_degree t') - &1) (map_frag
      (horizontal_bar_differential (vertical_bar (algebra_complex alg))
      alg) (e + &1 + bar_word_degree t') (frag_of (Abar (CONS (Deg e
      y) t')))))`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (term_match [] `frag_add a b = frag_0:generator frag`)
        (concl th))) THEN
    CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  REWRITE_TAC[BAR_PREFIX_FRAG_CLAUSES; BAR_MULTIPLY_CLAUSES;
    SIGN_POWER_PRODUCT] THEN
  SUBST1_TAC(SPEC `d:int` SIGN_POWER_PREDECESSOR) THEN
  DISJ_CASES_THEN SUBST1_TAC (SPEC `d + &1` SIGN_POWER_CASES) THEN
  CONV_TAC FRAG_MODULE);;

(* ------------------------------------------------------------------------- *)
(* Theorem "VALID_BAR".                                                      *)
(* ------------------------------------------------------------------------- *)

(* the vertical bar complex of a valid complex without differential in
   degree 1 is valid, and so is the bar construction of a valid algebra
   whose complex has no differential in degree 1 *)
let VALID_BAR = prove
 (`(!a. valid_complex a /\ degree_one_cycles a
        ==> valid_complex (vertical_bar a)) /\
   (!alg. valid_algebra alg /\ degree_one_cycles (algebra_complex alg)
          ==> valid_complex (bar alg))`,
  CONJ_TAC THENL [ACCEPT_TAC VERTICAL_BAR_VALID; ALL_TAC] THEN
  GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP VALID_ALGEBRA_FACTS) THEN
  MP_TAC(SPEC `alg:algebra` HORIZONTAL_BAR_MAP) THEN
  MP_TAC(SPEC `algebra_complex alg` VERTICAL_BAR_VALID) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  REWRITE_TAC[bar; bar_of_vertical] THEN
  MATCH_MP_TAC VALID_PERTURBED_COMPLEX THEN
  ASM_REWRITE_TAC[HORIZONTAL_BAR_CLAUSES] THEN
  MP_TAC(ISPECL [`vertical_bar (algebra_complex alg)`;
    `horizontal_bar_differential (vertical_bar (algebra_complex
      alg)) alg`]
    PERTURBED_COMPLEX_PARTS) THEN
  ASM_REWRITE_TAC[HORIZONTAL_BAR_CLAUSES] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!n x. x IN group_carrier
             (FST (complex_of (vertical_bar (algebra_complex alg))) n)
          ==> SND (complex_of (perturbed_complex
                 (vertical_bar (algebra_complex alg))
                 (horizontal_bar_differential
                    (vertical_bar (algebra_complex alg)) alg))) n x =
              frag_add
                (SND (complex_of (vertical_bar (algebra_complex
                  alg))) n x)
                (map_frag (horizontal_bar_differential
                             (vertical_bar (algebra_complex
                               alg)) alg) n x)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC PERTURBED_DIFFERENTIAL THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `SND (complex_of (vertical_bar (algebra_complex alg))) n x IN
    group_carrier
      (FST (complex_of (vertical_bar (algebra_complex alg)))
        (n - &1)) /\
    map_frag (horizontal_bar_differential
                (vertical_bar (algebra_complex alg)) alg) n x IN
    group_carrier
      (FST (complex_of (vertical_bar (algebra_complex alg))) (n - &1))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[DIFFERENTIAL_IN_CARRIER] THEN
    MP_TAC(ISPECL [`horizontal_bar_differential
      (vertical_bar (algebra_complex alg)) alg`; `n:int`;
      `x:generator frag`] MAP_FRAG_IN_CARRIER) THEN
    ASM_REWRITE_TAC[HORIZONTAL_BAR_CLAUSES; INT_ARITH `m + --
      &1 = m - &1`];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CARRIER_COMPLEX_OF_CLOSED] THEN
  REWRITE_TAC[COMPLEX_DIFFERENTIAL_ADDITIVE; MAP_FRAG_ADDITIVE] THEN
  UNDISCH_TAC
   `x IN group_carrier
      (FST (complex_of (vertical_bar (algebra_complex alg))) n)` THEN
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
      REWRITE_RULE[VERTICAL_BAR_MEMBER]) THEN
  MP_TAC(SPEC `algebra_complex alg`
    VERTICAL_BAR_DIFFERENTIAL_SQUARE) THEN
  MP_TAC(SPEC `alg:algebra` HORIZONTAL_BAR_SQUARE) THEN
  MP_TAC(SPEC `alg:algebra` BAR_DIFFERENTIALS_ANTICOMMUTE) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN(MP_TAC o SPECL [`l:graded_generator list`; `n:int`])
    THEN ASM_REWRITE_TAC[] THEN DISCH_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (term_match [] `frag_add a b = frag_0:generator frag`)
      (concl th))) THEN
  CONV_TAC FRAG_MODULE);;

(* the differential of a complex with degree_one_cycles vanishes on the
   chains of degree 1 *)
let DEGREE_ONE_CYCLES_CARRIER = prove
 (`!c x. degree_one_cycles c
   /\ x IN group_carrier (FST (complex_of c) (&1))
         ==> SND (complex_of c) (&1) x = frag_0`,
  REWRITE_TAC[degree_one_cycles; CARRIER_COMPLEX_OF; IN_ELIM_THM] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  SPEC_TAC(`x:generator frag`,`x:generator frag`) THEN
  MATCH_MP_TAC FRAG_INDUCTION THEN
  REWRITE_TAC[COMPLEX_DIFFERENTIAL_ADDITIVE; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[SND_COMPLEX_OF_GENERATOR] THEN CONV_TAC FRAG_MODULE);;

(* the bottom of a valid reduction from a complex with
   degree_one_cycles has degree_one_cycles: d y = d f g y = f d g y =
   0 *)
let REDUCTION_DEGREE_ONE_CYCLES = prove
 (`!c d f g h. valid_reduction (Rdct c d f g h) /\ degree_one_cycles c
               ==> degree_one_cycles d`,
  REWRITE_TAC[valid_reduction] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[degree_one_cycles] THEN X_GEN_TAC `y:generator` THEN
  DISCH_TAC THEN
    REWRITE_TAC[GSYM(CONJUNCT1 SND_COMPLEX_OF_GENERATOR)] THEN
  SUBGOAL_THEN `frag_of y IN group_carrier (FST (complex_of d) (&1))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM; FRAG_SUPPORT_OF;
      SING_SUBSET];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`&1`; `frag_of (y:generator)`] o check
    (fun th -> can (term_match [] `!n x. P n x ==> map_frag f n
       (map_frag g n x) = x`) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
    [GSYM th]) THEN
  SUBGOAL_THEN `map_frag g (&1) (frag_of y) IN
                group_carrier (FST (complex_of c) (&1))`
                  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`g:linear_map`; `&1`; `frag_of (y:generator)`]
      MAP_FRAG_IN_CARRIER) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[valid_chain_map]) THEN
    ASM_REWRITE_TAC[INT_ADD_RID];
    ALL_TAC] THEN
  MP_TAC(ASSUME `valid_chain_map f`) THEN
  REWRITE_TAC[VALID_CHAIN_MAP_ALT] THEN
  DISCH_THEN(MP_TAC o SPECL [`&1`; `map_frag g (&1) (frag_of y)`] o
    CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[DEGREE_ONE_CYCLES_CARRIER] THEN
  REWRITE_TAC[map_frag; FRAG_EXTEND_0]);;

(* the vertical bar of a linear map of degree 0 is a valid map *)
let BAR_MAP_MAP = prove
 (`!a b f. valid_map f /\ map_source f = a /\ map_target f = b /\
           map_degree f = &0
           ==> valid_map (bar_map (vertical_bar a) (vertical_bar b) f)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:chain_complex`; `b:chain_complex`; `f:linear_map`]
    BAR_MAP_VALID) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[bar_map] THEN
  DISCH_TAC THEN MATCH_MP_TAC VALID_MAP_ON_GENERATORS THEN
  MAP_EVERY X_GEN_TAC [`n:int`; `g:generator`] THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `l:graded_generator list`
    (SUBST_ALL_TAC o CONJUNCT1) o
      REWRITE_RULE[VERTICAL_BAR_MEMBER]) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`l:graded_generator list`;
    `n:int`]) THEN
  ASM_REWRITE_TAC[bar_map; map_on_generators; APPLY_MAP_ACTION;
    INT_ADD_RID] THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV ["Abar"])) THEN
  REWRITE_TAC[]);;

(* the vertical bar of a homotopy is a valid map *)
let BAR_HOMOTOPY_MAP = prove
 (`!a h gf.
     valid_map h /\ map_source h = a /\ map_target h = a /\
     map_degree h = &1 /\
     valid_map gf /\ map_source gf = a /\ map_target gf = a /\
     map_degree gf = &0
     ==> valid_map (bar_homotopy (vertical_bar a) h gf)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:chain_complex`; `h:linear_map`; `gf:linear_map`]
    BAR_HOMOTOPY_VALID) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[bar_homotopy] THEN
  COND_CASES_TAC THEN REWRITE_TAC[VALID_ZERO_MAP] THEN
  DISCH_TAC THEN MATCH_MP_TAC VALID_MAP_ON_GENERATORS THEN
  MAP_EVERY X_GEN_TAC [`n:int`; `g:generator`] THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `l:graded_generator list`
    (SUBST_ALL_TAC o CONJUNCT1) o
      REWRITE_RULE[VERTICAL_BAR_MEMBER]) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`l:graded_generator list`;
    `n:int`]) THEN
  ASM_REWRITE_TAC[bar_homotopy; map_on_generators;
    APPLY_MAP_ACTION] THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV ["Abar"])) THEN
  REWRITE_TAC[]);;

(* the facts about the vertical bar of a valid reduction from a complex
   with degree_one_cycles that the proof of BAR_REDUCTION uses: the
   complexes and maps are valid, g f is the composite, and the maps and
   differentials take carriers to carriers *)
let BAR_REDUCTION_FACTS = prove
 (`!c d f g h.
     valid_reduction (Rdct c d f g h) /\ degree_one_cycles c
     ==> degree_one_cycles d /\
       valid_complex c /\ valid_complex d /\
       valid_complex (vertical_bar c)
         /\ valid_complex (vertical_bar d) /\
       valid_map (bar_map (vertical_bar c) (vertical_bar d) f) /\
       valid_map (bar_map (vertical_bar d) (vertical_bar c) g) /\
       valid_map (bar_homotopy (vertical_bar c) h (compose_maps g f)) /\
       valid_map (compose_maps g f) /\
       map_source (compose_maps g f) = c /\
       map_target (compose_maps g f) = c /\
       map_degree (compose_maps g f) = &0 /\
       (!n x. x IN group_carrier (FST (complex_of (c)) (n))
              ==> map_frag (compose_maps g f) n x =
                  map_frag g n (map_frag f n x)) /\
       (!n x. x IN group_carrier (FST (complex_of (c)) (n))
              ==> map_frag (f) n x IN group_carrier (FST (complex_of
                (d)) (n))) /\
       (!n x. x IN group_carrier (FST (complex_of (d)) (n))
              ==> map_frag (g) n x IN group_carrier (FST (complex_of
                (c)) (n))) /\
       (!n x. x IN group_carrier (FST (complex_of (c)) (n))
              ==> map_frag (h) n x IN group_carrier (FST (complex_of
                (c)) (n + &1))) /\
       (!n x. x IN group_carrier (FST (complex_of (vertical_bar c)) (n))
              ==> map_frag (bar_map (vertical_bar c) (vertical_bar d) f)
                n x IN group_carrier (FST (complex_of (vertical_bar
                d)) (n))) /\
       (!n x. x IN group_carrier (FST (complex_of (vertical_bar d)) (n))
              ==> map_frag (bar_map (vertical_bar d) (vertical_bar c) g)
                n x IN group_carrier (FST (complex_of (vertical_bar
                c)) (n))) /\
       (!n x. x IN group_carrier (FST (complex_of (vertical_bar c)) (n))
              ==> map_frag (bar_homotopy (vertical_bar c) h
                (compose_maps g f)) n x IN group_carrier (FST
                (complex_of (vertical_bar c)) (n + &1))) /\
       (!n x. x IN group_carrier (FST (complex_of (c)) (n))
              ==> SND (complex_of (c)) n x IN group_carrier (FST
                (complex_of (c)) (n - &1))) /\
       (!n x. x IN group_carrier (FST (complex_of (d)) (n))
              ==> SND (complex_of (d)) n x IN group_carrier (FST
                (complex_of (d)) (n - &1))) /\
       (!n x. x IN group_carrier (FST (complex_of (vertical_bar c)) (n))
              ==> SND (complex_of (vertical_bar c)) n x IN group_carrier
                (FST (complex_of (vertical_bar c)) (n - &1))) /\
       (!n x. x IN group_carrier (FST (complex_of (vertical_bar d)) (n))
              ==> SND (complex_of (vertical_bar d)) n x IN group_carrier
                (FST (complex_of (vertical_bar d)) (n - &1)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:chain_complex`; `d:chain_complex`; `f:linear_map`;
    `g:linear_map`; `h:linear_map`] REDUCTION_DEGREE_ONE_CYCLES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  UNDISCH_TAC `valid_reduction (Rdct c d f g h)` THEN
  REWRITE_TAC[valid_reduction] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[valid_chain_map]) THEN
  ASM_SIMP_TAC[VERTICAL_BAR_VALID; BAR_MAP_MAP] THEN
  MP_TAC(ISPECL [`g:linear_map`; `f:linear_map`]
    VALID_COMPOSE_MAPS) THEN
  ASM_REWRITE_TAC[INT_ADD_RID] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`c:chain_complex`; `h:linear_map`;
    `compose_maps g f`] BAR_HOMOTOPY_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`c:chain_complex`; `d:chain_complex`; `f:linear_map`]
    BAR_MAP_MAP) THEN
  MP_TAC(ISPECL [`d:chain_complex`; `c:chain_complex`; `g:linear_map`]
    BAR_MAP_MAP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  ASM_SIMP_TAC[DIFFERENTIAL_IN_CARRIER; VERTICAL_BAR_VALID] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  W(fun (_,w) -> let m = rand(rator(rator(lhand w))) in
    MP_TAC(ISPECL [m; `n:int`; `x:generator frag`]
      MAP_FRAG_IN_CARRIER)) THEN
  ASM_REWRITE_TAC[BAR_MAP_CLAUSES; BAR_HOMOTOPY_CLAUSES; INT_ADD_RID]);;

(* a property of chains of the vertical bar complex that holds for the
   words and is closed under subtraction holds for all chains *)
let VERTICAL_BAR_CARRIER_INDUCTION = prove
 (`!a P. (!n. P n frag_0) /\
         (!n x y. P n x /\ P n y ==> P n (frag_sub x y)) /\
         (!l n. complex_member (vertical_bar a) n (Abar l)
                ==> P n (frag_of (Abar l)))
         ==> !n x. x IN group_carrier (FST (complex_of
           (vertical_bar a)) n)
                   ==> P n x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN
  REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM] THEN
  MATCH_MP_TAC FRAG_INDUCTION THEN ASM_SIMP_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `w:generator` THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `l:graded_generator list`
    (SUBST_ALL_TAC o CONJUNCT1) o
      REWRITE_RULE[VERTICAL_BAR_MEMBER]) THEN
  ASM_SIMP_TAC[]);;

(* f g = 1 for the vertical bars of the maps of a reduction, on words *)
let BAR_MAPS_INVERSE = prove
 (`!c d f g h.
     valid_reduction (Rdct c d f g h) /\ degree_one_cycles c
     ==> !l n. complex_member (vertical_bar d) n (Abar l)
               ==> map_frag (bar_map (vertical_bar c)
                 (vertical_bar d) f) n
                     (map_frag (bar_map (vertical_bar d)
                       (vertical_bar c) g)
                        n (frag_of (Abar l))) =
                   frag_of (Abar l)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:chain_complex`; `d:chain_complex`; `f:linear_map`;
    `g:linear_map`; `h:linear_map`] BAR_REDUCTION_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `valid_reduction (Rdct c d f g h)` THEN
  REWRITE_TAC[valid_reduction] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[valid_chain_map]) THEN
  MATCH_MP_TAC list_INDUCT THEN CONJ_TAC THENL
   [GEN_TAC THEN DISCH_THEN(SUBST1_TAC o MATCH_MP VERTICAL_BAR_NIL) THEN
    REWRITE_TAC[BAR_WORDS_MAPS];
    ALL_TAC] THEN
  X_GEN_TAC `e:graded_generator` THEN
    X_GEN_TAC `t:graded_generator list`
  THEN DISCH_TAC THEN
  MP_TAC(ISPEC `e:graded_generator`
    (CONJUNCT1 (CONJUNCT2 (cases "generator")))) THEN
  DISCH_THEN(X_CHOOSE_THEN `k:int` (X_CHOOSE_THEN `y:generator`
    SUBST1_TAC)) THEN
  X_GEN_TAC `n:int` THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP VERTICAL_BAR_CONS) THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)))) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `bar_word_degree t`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM(CONJUNCT1 BAR_PREFIX_FRAG_CLAUSES)] THEN
  BAR_STEP_TAC (el 4 (CONJUNCTS BAR_WORDS_MAPS))
   [`d:chain_complex`; `c:chain_complex`; `g:linear_map`; `k:int`;
    `bar_word_degree t`; `frag_of (y:generator)`;
    `frag_of (Abar t)`] THEN
  BAR_STEP_TAC (el 4 (CONJUNCTS BAR_WORDS_MAPS))
   [`c:chain_complex`; `d:chain_complex`; `f:linear_map`; `k:int`;
    `bar_word_degree t`; `map_frag g k (frag_of (y:generator))`;
    `map_frag (bar_map (vertical_bar d) (vertical_bar c) g)
       (bar_word_degree t) (frag_of (Abar t))`] THEN
  ASM_SIMP_TAC[]);;

(* the vertical bar of a chain map of degree 0 between complexes with
   degree_one_cycles is a chain map *)
let BAR_MAP_CHAIN_MAP = prove
 (`!a b f.
     valid_complex a /\ valid_complex b /\
     degree_one_cycles a /\ degree_one_cycles b /\
     valid_chain_map f /\ map_source f = a /\ map_target f = b
     ==> valid_chain_map (bar_map (vertical_bar a) (vertical_bar b) f)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ASSUME `valid_chain_map f`) THEN
  REWRITE_TAC[VALID_CHAIN_MAP_ALT] THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`a:chain_complex`; `b:chain_complex`; `f:linear_map`]
    BAR_MAP_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[BAR_MAP_CLAUSES] THEN
  SUBGOAL_THEN
   `(!n x. x IN group_carrier (FST (complex_of a) n)
           ==> map_frag f n x IN group_carrier (FST (complex_of b) n))
             /\
    (!n x. x IN group_carrier (FST (complex_of a) n)
           ==> SND (complex_of a) n x IN
               group_carrier (FST (complex_of a) (n - &1))) /\
    (!n x. x IN group_carrier (FST (complex_of (vertical_bar a)) n)
           ==> map_frag (bar_map (vertical_bar a)
             (vertical_bar b) f) n x
               IN group_carrier (FST (complex_of (vertical_bar b)) n))
                 /\
    (!n x. x IN group_carrier (FST (complex_of (vertical_bar a)) n)
           ==> SND (complex_of (vertical_bar a)) n x IN
               group_carrier (FST (complex_of (vertical_bar a))
                 (n - &1)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[DIFFERENTIAL_IN_CARRIER; VERTICAL_BAR_VALID] THEN
    REPEAT STRIP_TAC THEN
    W(fun (_,w) -> let m = rand(rator(rator(lhand w))) in
      MP_TAC(ISPECL [m; `n:int`; `x:generator frag`]
        MAP_FRAG_IN_CARRIER)) THEN
    ASM_REWRITE_TAC[BAR_MAP_CLAUSES; INT_ADD_RID];
    ALL_TAC] THEN
  MATCH_MP_TAC VERTICAL_BAR_CARRIER_INDUCTION THEN
  REWRITE_TAC[MAP_FRAG_ADDITIVE; COMPLEX_DIFFERENTIAL_ADDITIVE] THEN
  SIMP_TAC[] THEN
  MATCH_MP_TAC list_INDUCT THEN CONJ_TAC THENL
   [GEN_TAC THEN DISCH_THEN(SUBST1_TAC o MATCH_MP VERTICAL_BAR_NIL) THEN
    REWRITE_TAC[BAR_WORDS_MAPS; MAP_FRAG_ADDITIVE];
    ALL_TAC] THEN
  X_GEN_TAC `e:graded_generator` THEN
    X_GEN_TAC `t:graded_generator list`
  THEN DISCH_TAC THEN
  MP_TAC(ISPEC `e:graded_generator`
    (CONJUNCT1 (CONJUNCT2 (cases "generator")))) THEN
  DISCH_THEN(X_CHOOSE_THEN `k:int` (X_CHOOSE_THEN `y:generator`
    SUBST1_TAC)) THEN
  X_GEN_TAC `n:int` THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP VERTICAL_BAR_CONS) THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)))) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `bar_word_degree t`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM(CONJUNCT1 BAR_PREFIX_FRAG_CLAUSES)] THEN
  BAR_STEP_TAC (el 4 (CONJUNCTS BAR_WORDS_MAPS))
   [`a:chain_complex`; `b:chain_complex`; `f:linear_map`; `k:int`;
    `bar_word_degree t`; `frag_of (y:generator)`;
    `frag_of (Abar t)`] THEN
  BAR_STEP_TAC (el 0 (CONJUNCTS BAR_WORDS_MAPS))
   [`b:chain_complex`; `k:int`; `bar_word_degree t`;
    `map_frag f k (frag_of (y:generator))`;
    `map_frag (bar_map (vertical_bar a) (vertical_bar b) f)
       (bar_word_degree t) (frag_of (Abar t))`] THEN
  BAR_STEP_TAC (el 0 (CONJUNCTS BAR_WORDS_MAPS))
   [`a:chain_complex`; `k:int`; `bar_word_degree t`;
    `frag_of (y:generator)`; `frag_of (Abar t)`] THEN
  REWRITE_TAC[MAP_FRAG_ADDITIVE; MAP_FRAG_CMUL] THEN
  BAR_STEP_TAC (el 4 (CONJUNCTS BAR_WORDS_MAPS))
   [`a:chain_complex`; `b:chain_complex`; `f:linear_map`; `k:int`;
    `bar_word_degree t - &1`; `frag_of (y:generator)`;
    `SND (complex_of (vertical_bar a)) (bar_word_degree t)
       (frag_of (Abar t))`] THEN
  ASM_SIMP_TAC[] THEN
  ASM_CASES_TAC `k = &1` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    ASM_SIMP_TAC[DEGREE_ONE_CYCLES_CARRIER; MAP_FRAG_ADDITIVE;
      BAR_PREFIX_FRAG_CLAUSES];
    ALL_TAC] THEN
  BAR_STEP_TAC (el 4 (CONJUNCTS BAR_WORDS_MAPS))
   [`a:chain_complex`; `b:chain_complex`; `f:linear_map`; `k - &1`;
    `bar_word_degree t`; `SND (complex_of a) k (frag_of (y:generator))`;
    `frag_of (Abar t)`] THEN
  REFL_TAC);;

(* d h + h d = 1 - g f for the vertical bars of the maps of a reduction,
   on words *)
let BAR_HOMOTOPY_WORDS = prove
 (`!c d f g h.
     valid_reduction (Rdct c d f g h) /\ degree_one_cycles c
     ==> !l n. complex_member (vertical_bar c) n (Abar l)
               ==> frag_add
                     (SND (complex_of (vertical_bar c)) (n + &1)
                        (map_frag (bar_homotopy (vertical_bar c) h
                          (compose_maps g f)) n (frag_of (Abar l))))
                     (map_frag (bar_homotopy (vertical_bar c) h
                       (compose_maps g f)) (n - &1)
                        (SND (complex_of (vertical_bar c)) n
                           (frag_of (Abar l)))) =
                   frag_sub (frag_of (Abar l))
                     (map_frag (bar_map (vertical_bar d)
                       (vertical_bar c) g) n
                        (map_frag (bar_map (vertical_bar c)
                          (vertical_bar d) f) n (frag_of (Abar l))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:chain_complex`; `d:chain_complex`; `f:linear_map`;
    `g:linear_map`; `h:linear_map`] BAR_REDUCTION_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `valid_reduction (Rdct c d f g h)` THEN
  REWRITE_TAC[valid_reduction] THEN STRIP_TAC THEN
  MP_TAC(ASSUME `valid_chain_map f`) THEN
  MP_TAC(ASSUME `valid_chain_map g`) THEN
  REWRITE_TAC[VALID_CHAIN_MAP_ALT] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[valid_chain_map]) THEN
  MATCH_MP_TAC list_INDUCT THEN CONJ_TAC THENL
   [GEN_TAC THEN DISCH_THEN(SUBST1_TAC o MATCH_MP VERTICAL_BAR_NIL) THEN
    REWRITE_TAC[BAR_WORDS_MAPS; MAP_FRAG_ADDITIVE;
      COMPLEX_DIFFERENTIAL_ADDITIVE] THEN
    CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  X_GEN_TAC `e:graded_generator` THEN
    X_GEN_TAC `t:graded_generator list`
  THEN DISCH_TAC THEN
  MP_TAC(ISPEC `e:graded_generator`
    (CONJUNCT1 (CONJUNCT2 (cases "generator")))) THEN
  DISCH_THEN(X_CHOOSE_THEN `k:int` (X_CHOOSE_THEN `y:generator`
    SUBST1_TAC)) THEN
  X_GEN_TAC `n:int` THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP VERTICAL_BAR_CONS) THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)))) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `bar_word_degree t`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM(CONJUNCT1 BAR_PREFIX_FRAG_CLAUSES)] THEN
  (* h [y | w] and d [y | w] *)
  BAR_STEP_TAC (el 6 (CONJUNCTS BAR_WORDS_MAPS))
   [`c:chain_complex`; `h:linear_map`; `compose_maps g f`; `k:int`;
     `bar_word_degree t`;
    `frag_of (y:generator)`; `frag_of (Abar t)`] THEN
  BAR_STEP_TAC (el 0 (CONJUNCTS BAR_WORDS_MAPS))
   [`c:chain_complex`; `k:int`; `bar_word_degree t`;
     `frag_of (y:generator)`; `frag_of (Abar t)`] THEN
  REWRITE_TAC[COMPLEX_DIFFERENTIAL_ADDITIVE; MAP_FRAG_ADDITIVE;
    MAP_FRAG_CMUL; CONJUNCT2 SND_COMPLEX_OF_GENERATOR] THEN
  (* d [h y | w], d [g f y | h w] and h [y | d w] *)
  BAR_STEP_TAC (el 0 (CONJUNCTS BAR_WORDS_MAPS))
   [`c:chain_complex`; `k + &1`; `bar_word_degree t`;
     `map_frag h k (frag_of (y:generator))`;
    `frag_of (Abar t)`] THEN
  BAR_STEP_TAC (el 0 (CONJUNCTS BAR_WORDS_MAPS))
   [`c:chain_complex`; `k:int`; `bar_word_degree t + &1`;
    `map_frag (compose_maps g f) k (frag_of (y:generator))`;
      `map_frag (bar_homotopy (vertical_bar c) h (compose_maps g f))
      (bar_word_degree t) (frag_of (Abar t))`] THEN
  BAR_STEP_TAC (el 6 (CONJUNCTS BAR_WORDS_MAPS))
   [`c:chain_complex`; `h:linear_map`; `compose_maps g f`; `k:int`;
     `bar_word_degree t - &1`;
    `frag_of (y:generator)`; `SND (complex_of (vertical_bar c))
      (bar_word_degree t) (frag_of (Abar t))`] THEN
  (* g f [y | w] *)
  BAR_STEP_TAC (el 4 (CONJUNCTS BAR_WORDS_MAPS))
   [`c:chain_complex`; `d:chain_complex`; `f:linear_map`; `k:int`;
    `bar_word_degree t`; `frag_of (y:generator)`;
      `frag_of (Abar t)`] THEN
  BAR_STEP_TAC (el 4 (CONJUNCTS BAR_WORDS_MAPS))
   [`d:chain_complex`; `c:chain_complex`; `g:linear_map`; `k:int`;
    `bar_word_degree t`; `map_frag f k (frag_of (y:generator))`;
    `map_frag (bar_map (vertical_bar c) (vertical_bar d) f)
      (bar_word_degree t) (frag_of (Abar t))`] THEN
  (* the identities on the first letter *)
  SUBGOAL_THEN
   `SND (complex_of c) (k + &1) (map_frag h k (frag_of (y:generator))) =
    frag_sub (frag_sub (frag_of (y:generator)) (map_frag g k (map_frag f
      k (frag_of (y:generator)))))
      (map_frag h (k - &1) (SND (complex_of c) k (frag_of
        (y:generator))))`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`k:int`; `frag_of (y:generator)`] o
      check (fun th -> let c = concl th in
        can (find_term ((=) `map_frag h`)) c &&
        can (find_term ((=) `frag_sub:generator frag->generator frag->
                               generator frag`)) c)) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `SND (complex_of c) k (map_frag (compose_maps g f) k (frag_of
     (y:generator))) =
    map_frag g (k - &1) (map_frag f (k - &1) (SND (complex_of c) k
      (frag_of (y:generator))))`
  SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  REWRITE_TAC[BAR_PREFIX_FRAG_CLAUSES; MAP_FRAG_ADDITIVE] THEN
  REWRITE_TAC[INT_ARITH `(k + &1) + &1 = k + &2`;
    INT_ARITH `(k + &1) - &1 = k`] THEN
  SUBGOAL_THEN `sign_power (k + &2) = --sign_power (k + &1) /\
                sign_power k = --sign_power (k + &1)`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[INT_ARITH `k + &2 = (k + &1) + &1`] THEN
    MESON_TAC[SIGN_POWER_PREDECESSOR; INT_NEG_NEG];
    ALL_TAC] THEN
  ASM_CASES_TAC `k = &1` THENL
   [SUBGOAL_THEN `SND (complex_of c) k (frag_of (y:generator)) = frag_0`
     SUBST1_TAC THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      ASM_SIMP_TAC[DEGREE_ONE_CYCLES_CARRIER];
      ALL_TAC] THEN
    REWRITE_TAC[MAP_FRAG_ADDITIVE; BAR_PREFIX_FRAG_CLAUSES];
    BAR_STEP_TAC (el 6 (CONJUNCTS BAR_WORDS_MAPS))
     [`c:chain_complex`; `h:linear_map`; `compose_maps g f`; `k - &1`;
       `bar_word_degree t`;
      `SND (complex_of c) k (frag_of (y:generator))`;
        `frag_of (Abar t)`] THEN
    ASM_SIMP_TAC[INT_SUB_ADD] THEN
    SUBGOAL_THEN `sign_power k = --sign_power (k + &1)`
    (fun th -> REWRITE_TAC[th]) THENL
     [MESON_TAC[SIGN_POWER_PREDECESSOR; INT_NEG_NEG]; ALL_TAC]] THEN
  FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP (MESON[FRAG_MODULE
    `frag_add a b = c ==> a = frag_sub c (b:generator frag)`]
    `!a b c. frag_add a b = c ==> a = frag_sub c (b:generator frag)`)
    o check (fun th ->
    can (term_match [] `frag_add a b = frag_sub x y:generator frag`)
      (concl th))) THEN
  REWRITE_TAC[BAR_PREFIX_FRAG_CLAUSES] THEN
  DISJ_CASES_THEN SUBST1_TAC (SPEC `k + &1` SIGN_POWER_CASES) THEN
  CONV_TAC FRAG_MODULE);;

(* f h = 0 for the vertical bars of the maps of a reduction, on words *)
let BAR_MAP_HOMOTOPY_WORDS = prove
 (`!c d f g h.
     valid_reduction (Rdct c d f g h) /\ degree_one_cycles c
     ==> !l n. complex_member (vertical_bar c) n (Abar l)
               ==> map_frag (bar_map (vertical_bar c) (vertical_bar d)
                 f) (n + &1)
                     (map_frag (bar_homotopy (vertical_bar c) h
                       (compose_maps g f)) n (frag_of (Abar
                       l))) = frag_0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:chain_complex`; `d:chain_complex`; `f:linear_map`;
    `g:linear_map`; `h:linear_map`] BAR_REDUCTION_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `valid_reduction (Rdct c d f g h)` THEN
  REWRITE_TAC[valid_reduction] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[valid_chain_map]) THEN
  MATCH_MP_TAC list_INDUCT THEN CONJ_TAC THENL
   [GEN_TAC THEN DISCH_THEN(SUBST1_TAC o MATCH_MP VERTICAL_BAR_NIL) THEN
    REWRITE_TAC[BAR_WORDS_MAPS; MAP_FRAG_ADDITIVE];
    ALL_TAC] THEN
  X_GEN_TAC `e:graded_generator` THEN
    X_GEN_TAC `t:graded_generator list`
  THEN DISCH_TAC THEN
  MP_TAC(ISPEC `e:graded_generator`
    (CONJUNCT1 (CONJUNCT2 (cases "generator")))) THEN
  DISCH_THEN(X_CHOOSE_THEN `k:int` (X_CHOOSE_THEN `y:generator`
    SUBST1_TAC)) THEN
  X_GEN_TAC `n:int` THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP VERTICAL_BAR_CONS) THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)))) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `bar_word_degree t`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM(CONJUNCT1 BAR_PREFIX_FRAG_CLAUSES)] THEN
  BAR_STEP_TAC (el 6 (CONJUNCTS BAR_WORDS_MAPS))
   [`c:chain_complex`; `h:linear_map`; `compose_maps g f`; `k:int`;
     `bar_word_degree t`;
    `frag_of (y:generator)`; `frag_of (Abar t)`] THEN
  REWRITE_TAC[MAP_FRAG_ADDITIVE; MAP_FRAG_CMUL] THEN
  BAR_STEP_TAC (el 4 (CONJUNCTS BAR_WORDS_MAPS))
   [`c:chain_complex`; `d:chain_complex`; `f:linear_map`; `k + &1`;
    `bar_word_degree t`; `map_frag h k (frag_of (y:generator))`;
      `frag_of (Abar t)`] THEN
  BAR_STEP_TAC (el 4 (CONJUNCTS BAR_WORDS_MAPS))
   [`c:chain_complex`; `d:chain_complex`; `f:linear_map`; `k:int`;
    `bar_word_degree t + &1`; `map_frag (compose_maps g f) k (frag_of
      (y:generator))`;
    `map_frag (bar_homotopy (vertical_bar c) h (compose_maps g f))
      (bar_word_degree t) (frag_of (Abar t))`] THEN
  ASM_SIMP_TAC[] THEN
  REWRITE_TAC[MAP_FRAG_ADDITIVE; BAR_PREFIX_FRAG_CLAUSES] THEN
  CONV_TAC FRAG_MODULE);;

(* h g = 0 for the vertical bars of the maps of a reduction, on words *)
let BAR_HOMOTOPY_MAP_WORDS = prove
 (`!c d f g h.
     valid_reduction (Rdct c d f g h) /\ degree_one_cycles c
     ==> !l n. complex_member (vertical_bar d) n (Abar l)
               ==> map_frag (bar_homotopy (vertical_bar c) h
                 (compose_maps g f)) n
                     (map_frag (bar_map (vertical_bar d) (vertical_bar
                       c) g) n (frag_of (Abar l))) = frag_0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:chain_complex`; `d:chain_complex`; `f:linear_map`;
    `g:linear_map`; `h:linear_map`] BAR_REDUCTION_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `valid_reduction (Rdct c d f g h)` THEN
  REWRITE_TAC[valid_reduction] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[valid_chain_map]) THEN
  MATCH_MP_TAC list_INDUCT THEN CONJ_TAC THENL
   [GEN_TAC THEN DISCH_THEN(SUBST1_TAC o MATCH_MP VERTICAL_BAR_NIL) THEN
    REWRITE_TAC[BAR_WORDS_MAPS; MAP_FRAG_ADDITIVE];
    ALL_TAC] THEN
  X_GEN_TAC `e:graded_generator` THEN
    X_GEN_TAC `t:graded_generator list`
  THEN DISCH_TAC THEN
  MP_TAC(ISPEC `e:graded_generator`
    (CONJUNCT1 (CONJUNCT2 (cases "generator")))) THEN
  DISCH_THEN(X_CHOOSE_THEN `k:int` (X_CHOOSE_THEN `y:generator`
    SUBST1_TAC)) THEN
  X_GEN_TAC `n:int` THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP VERTICAL_BAR_CONS) THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)))) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `bar_word_degree t`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM(CONJUNCT1 BAR_PREFIX_FRAG_CLAUSES)] THEN
  BAR_STEP_TAC (el 4 (CONJUNCTS BAR_WORDS_MAPS))
   [`d:chain_complex`; `c:chain_complex`; `g:linear_map`; `k:int`;
    `bar_word_degree t`; `frag_of (y:generator)`;
      `frag_of (Abar t)`] THEN
  BAR_STEP_TAC (el 6 (CONJUNCTS BAR_WORDS_MAPS))
   [`c:chain_complex`; `h:linear_map`; `compose_maps g f`; `k:int`;
     `bar_word_degree t`;
    `map_frag g k (frag_of (y:generator))`; `map_frag (bar_map
      (vertical_bar d) (vertical_bar c) g) (bar_word_degree t) (frag_of
      (Abar t))`] THEN
  ASM_SIMP_TAC[] THEN
  REWRITE_TAC[MAP_FRAG_ADDITIVE; BAR_PREFIX_FRAG_CLAUSES] THEN
  CONV_TAC FRAG_MODULE);;

(* h h = 0 for the vertical bar of the homotopy of a reduction, on
   words *)
let BAR_HOMOTOPY_SQUARE_WORDS = prove
 (`!c d f g h.
     valid_reduction (Rdct c d f g h) /\ degree_one_cycles c
     ==> !l n. complex_member (vertical_bar c) n (Abar l)
               ==> map_frag (bar_homotopy (vertical_bar c) h
                 (compose_maps g f)) (n + &1)
                     (map_frag (bar_homotopy (vertical_bar c) h
                       (compose_maps g f)) n (frag_of (Abar
                       l))) = frag_0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:chain_complex`; `d:chain_complex`; `f:linear_map`;
    `g:linear_map`; `h:linear_map`] BAR_REDUCTION_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `valid_reduction (Rdct c d f g h)` THEN
  REWRITE_TAC[valid_reduction] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[valid_chain_map]) THEN
  MATCH_MP_TAC list_INDUCT THEN CONJ_TAC THENL
   [GEN_TAC THEN DISCH_THEN(SUBST1_TAC o MATCH_MP VERTICAL_BAR_NIL) THEN
    REWRITE_TAC[BAR_WORDS_MAPS; MAP_FRAG_ADDITIVE];
    ALL_TAC] THEN
  X_GEN_TAC `e:graded_generator` THEN
    X_GEN_TAC `t:graded_generator list`
  THEN DISCH_TAC THEN
  MP_TAC(ISPEC `e:graded_generator`
    (CONJUNCT1 (CONJUNCT2 (cases "generator")))) THEN
  DISCH_THEN(X_CHOOSE_THEN `k:int` (X_CHOOSE_THEN `y:generator`
    SUBST1_TAC)) THEN
  X_GEN_TAC `n:int` THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP VERTICAL_BAR_CONS) THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)))) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `bar_word_degree t`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM(CONJUNCT1 BAR_PREFIX_FRAG_CLAUSES)] THEN
  BAR_STEP_TAC (el 6 (CONJUNCTS BAR_WORDS_MAPS))
   [`c:chain_complex`; `h:linear_map`; `compose_maps g f`; `k:int`;
     `bar_word_degree t`;
    `frag_of (y:generator)`; `frag_of (Abar t)`] THEN
  REWRITE_TAC[MAP_FRAG_ADDITIVE; MAP_FRAG_CMUL] THEN
  BAR_STEP_TAC (el 6 (CONJUNCTS BAR_WORDS_MAPS))
   [`c:chain_complex`; `h:linear_map`; `compose_maps g f`; `k + &1`;
     `bar_word_degree t`;
    `map_frag h k (frag_of (y:generator))`; `frag_of (Abar t)`] THEN
  BAR_STEP_TAC (el 6 (CONJUNCTS BAR_WORDS_MAPS))
   [`c:chain_complex`; `h:linear_map`; `compose_maps g f`; `k:int`;
     `bar_word_degree t + &1`;
    `map_frag (compose_maps g f) k (frag_of (y:generator))`;
      `map_frag (bar_homotopy (vertical_bar c) h (compose_maps g f))
      (bar_word_degree t) (frag_of (Abar t))`] THEN
  ASM_SIMP_TAC[] THEN
  REWRITE_TAC[MAP_FRAG_ADDITIVE; BAR_PREFIX_FRAG_CLAUSES] THEN
  CONV_TAC FRAG_MODULE);;

(* ------------------------------------------------------------------------- *)
(* Lemma "The bar of a reduction".                                           *)
(* ------------------------------------------------------------------------- *)

(* the bottom of a reduction from a complex without differential in
   degree 1 has none either, and the bar of the reduction is a valid
   reduction between the vertical bar complexes; so is the bar of an
   equivalence whose top has no differential in degree 1 *)
let BAR_REDUCTION = prove
 (`(!c d f g h.
      valid_reduction (Rdct c d f g h) /\ degree_one_cycles c
      ==> degree_one_cycles d /\
          valid_reduction
            (bar_reduction (vertical_bar c) (vertical_bar d)
               (Rdct c d f g h)) /\
          reduction_top (bar_reduction (vertical_bar c) (vertical_bar d)
                           (Rdct c d f g h)) = vertical_bar c /\
          reduction_bottom (bar_reduction (vertical_bar c)
            (vertical_bar d)
                              (Rdct c d f g h)) = vertical_bar d) /\
   (!e. valid_equivalence e /\ degree_one_cycles (equivalence_top e)
        ==> valid_equivalence
              (bar_equivalence (vertical_bar (equivalence_left e))
                 (vertical_bar (equivalence_right e)) e) /\
            equivalence_left
              (bar_equivalence (vertical_bar (equivalence_left e))
                 (vertical_bar (equivalence_right e)) e) =
            vertical_bar (equivalence_left e) /\
            equivalence_right
              (bar_equivalence (vertical_bar (equivalence_left e))
                 (vertical_bar (equivalence_right e)) e) =
            vertical_bar (equivalence_right e) /\
            equivalence_top
              (bar_equivalence (vertical_bar (equivalence_left e))
                 (vertical_bar (equivalence_right e)) e) =
            vertical_bar (equivalence_top e))`,
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`c:chain_complex`; `d:chain_complex`; `f:linear_map`;
      `g:linear_map`; `h:linear_map`] BAR_REDUCTION_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY (fun th -> MP_TAC(SPECL [`c:chain_complex`;
      `d:chain_complex`; `f:linear_map`; `g:linear_map`; `h:linear_map`]
      th) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC)
     [BAR_MAPS_INVERSE; BAR_HOMOTOPY_WORDS; BAR_MAP_HOMOTOPY_WORDS;
      BAR_HOMOTOPY_MAP_WORDS; BAR_HOMOTOPY_SQUARE_WORDS] THEN
    UNDISCH_TAC `valid_reduction (Rdct c d f g h)` THEN
    REWRITE_TAC[valid_reduction] THEN STRIP_TAC THEN
    REWRITE_TAC[bar_reduction] THEN
    CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV ["Rdct"])) THEN
    REWRITE_TAC[valid_reduction; reduction_top; reduction_bottom] THEN
    ASM_SIMP_TAC[BAR_MAP_CHAIN_MAP; BAR_MAP_CLAUSES;
      BAR_HOMOTOPY_CLAUSES] THEN
    REPEAT CONJ_TAC THEN
      MATCH_MP_TAC VERTICAL_BAR_CARRIER_INDUCTION THEN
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
  REWRITE_TAC[bar_equivalence] THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV ["Hmeq"])) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF; reduction_top] THEN
  REWRITE_TAC[valid_equivalence; equivalence_left; equivalence_right;
    equivalence_top] THEN
  ASM_MESON_TAC[]);;

(* the lists of bar_words, for a basis of each degree that lists the
   generators of a complex, are the words of the vertical bar complex,
   in the degrees where there are any *)
let BAR_WORDS_MEMBER = prove
 (`!a B. (!d y. MEM y (B d) <=> complex_member a d y)
         ==> !w n. &0 <= n
                   ==> (MEM w (bar_words B n) <=>
                        complex_member (vertical_bar a) n (Abar w))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN LIST_INDUCT_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN ONCE_REWRITE_TAC[bar_words] THEN
    REWRITE_TAC[VERTICAL_BAR_MEMBER; injectivity "generator";
      UNWIND_THM1; ALL; BAR_WORD_DEGREE_CLAUSES] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[MEM] THEN
    REWRITE_TAC[MEM_LIST_CONCAT_MAP; MEM_MAP; NOT_CONS_NIL] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `h:graded_generator`
    (CONJUNCT1 (CONJUNCT2 (cases "generator")))) THEN
  DISCH_THEN(X_CHOOSE_THEN `d:int` (X_CHOOSE_THEN `y:generator`
    SUBST1_TAC)) THEN
  X_GEN_TAC `n:int` THEN DISCH_TAC THEN ONCE_REWRITE_TAC[bar_words] THEN
  REWRITE_TAC[VERTICAL_BAR_MEMBER; injectivity "generator";
    UNWIND_THM1; ALL_BAR_LETTERS; BAR_WORD_DEGREE_CLAUSES] THEN
  MP_TAC(ISPECL [`a:chain_complex`; `t:graded_generator list`]
    BAR_WORD_DEGREE_LOWER) THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[MEM; NOT_CONS_NIL] THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl))
    THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPEC `LENGTH (t:graded_generator list)` INT_POS) THEN
    ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_TAC THEN
  REWRITE_TAC[MEM_LIST_CONCAT_MAP; MEM_MAP; CONS_11;
    injectivity "graded_generator"; MEM_LIST_INIT_SHIFT] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `d':int` (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
      (X_CHOOSE_THEN `y':generator` (CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `t':graded_generator list`
          STRIP_ASSUME_TAC))))) THEN
    REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
      is_eq(concl th) && is_var(rhs(concl th))))) THEN
    SUBGOAL_THEN `&0 <= n - d - &1` ASSUME_TAC THENL
     [ASM_INT_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `n - d - &1` o check
      (is_forall o concl))
    THEN ASM_REWRITE_TAC[VERTICAL_BAR_MEMBER; injectivity "generator";
      UNWIND_THM1] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ASSUME
      `!d y. MEM y (B d) <=> complex_member a d y`]) THEN
    ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= n - d - &1` ASSUME_TAC THENL
   [MP_TAC(ISPEC `LENGTH (t:graded_generator list)` INT_POS) THEN
    ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `d:int` THEN CONJ_TAC THENL
    [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  EXISTS_TAC `y:generator` THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `t:graded_generator list` THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n - d - &1` o check (is_forall o concl))
  THEN ASM_REWRITE_TAC[VERTICAL_BAR_MEMBER; injectivity "generator";
    UNWIND_THM1] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC);;

(* the vertical bar complex of a valid effective complex whose complex
   has degree_one_cycles is a valid effective complex, with the vertical
   bar complex of the complex *)
let VALID_EFFECTIVE_VERTICAL_BAR = prove
 (`!b. valid_effective b /\ degree_one_cycles (effective_complex b)
       ==> valid_effective (effective_vertical_bar b) /\
           effective_complex (effective_vertical_bar b) =
           vertical_bar (effective_complex b)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[effective_vertical_bar; effective_chain_complex;
    effective_complex] THEN
  REWRITE_TAC[GSYM effective_chain_complex] THEN
  MATCH_MP_TAC VALID_EFFECTIVE_CHAIN_COMPLEX THEN
  MP_TAC(ASSUME `valid_effective b`) THEN
  REWRITE_TAC[VALID_EFFECTIVE_ALT] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[VERTICAL_BAR_VALID] THEN
  MAP_EVERY X_GEN_TAC [`n:int`; `g:generator`] THEN
  MP_TAC(SPEC `effective_complex b` BAR_WORDS_MEMBERS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  COND_CASES_TAC THENL
   [REWRITE_TAC[MEM] THEN ASM_MESON_TAC[INT_NOT_LT]; ALL_TAC] THEN
  REWRITE_TAC[MEM_MAP] THEN
  MP_TAC(ISPECL [`effective_complex b`;
    `basis b`] BAR_WORDS_MEMBER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `w:graded_generator list` STRIP_ASSUME_TAC)
    THEN ASM_MESON_TAC[INT_NOT_LT];
    DISCH_TAC THEN
    FIRST_ASSUM(X_CHOOSE_THEN `w:graded_generator list`
      (SUBST_ALL_TAC o CONJUNCT1) o
        REWRITE_RULE[VERTICAL_BAR_MEMBER]) THEN
    EXISTS_TAC `w:graded_generator list` THEN
    ASM_MESON_TAC[INT_NOT_LT]]);;

(* a property of the chains of the vertical bar complex of degree n
   whose words have j letters, that holds for these words and is closed
   under subtraction, holds for all of them *)
let BAR_LETTERS_FRAG_INDUCTION = prove
 (`!a n j P.
     P frag_0 /\ (!x y. P x /\ P y ==> P (frag_sub x y)) /\
     (!l. complex_member (vertical_bar a) n (Abar l) /\ LENGTH l = j
          ==> P (frag_of (Abar l)))
     ==> !y. y IN group_carrier (FST (complex_of (vertical_bar a)) n) /\
             y IN bar_letters j
             ==> P y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN
  REWRITE_TAC[CARRIER_COMPLEX_OF; bar_letters; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `frag_support y SUBSET
    {w | complex_member (vertical_bar a) n w /\
         ?l. w = Abar l /\ LENGTH l = j}`
  MP_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SPEC_TAC(`y:generator frag`,`y:generator frag`) THEN
  MATCH_MP_TAC FRAG_INDUCTION THEN ASM_SIMP_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `w:generator` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN
    `l:graded_generator list` STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
  ASM_MESON_TAC[]);;

(* a map that takes the chains of degree n with j + 1 letters to chains
   of degree n with j letters, and is 0 on the chains with at most one
   letter, is nilpotent: m + 1 iterations are 0 on the chains with m
   letters *)
let BAR_LETTERS_ITER = prove
 (`!U s.
     (!j y. y IN s /\ y IN bar_letters (SUC j)
            ==> U y IN s /\ U y IN bar_letters j) /\
     (!j y. y IN s /\ y IN bar_letters j /\ j <= 1 ==> U y = frag_0)
     ==> !m y. y IN s /\ y IN bar_letters m
               ==> ITER (SUC m) U y = frag_0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[ITER_ALT] THEN ASM_MESON_TAC[LE_0]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[CONJUNCT2 ITER_ALT] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[]);;

(* the top of perturb_equivalence_with_left is the top of the equivalence
   perturbed by the easy perturbation lemma, with the same members *)
let PERTURB_EQUIVALENCE_WITH_LEFT_TOP = prove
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
     ==> complex_member
           (equivalence_top
              (perturb_equivalence_with_left e (Pert dl b) new_left tb
                 rb)) =
         complex_member (equivalence_top e)`,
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
              equivalence_top; reduction_top; reduction_bottom] THEN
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
  REWRITE_TAC[perturb_equivalence_with_left] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  REWRITE_TAC[UNWIND_THM1; UNWIND_THM2; EXISTS_UNIQUE_REFL; SELECT_REFL;
              EXISTS_REFL; injectivity "equivalence"] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ASM_REWRITE_TAC[reduction_top; equivalence_top;
    PERTURBED_COMPLEX_PARTS]);;

(* a map that takes the words of degree n with j letters to chains with
   j' letters takes all chains of degree n with j letters there; and one
   that is 0 on these words is 0 on these chains *)
let BAR_LETTERS_MAP = prove
 (`!a M n j j'.
     (!l. complex_member (vertical_bar a) n (Abar l) /\ LENGTH l = j
          ==> map_frag M n (frag_of (Abar l)) IN bar_letters j')
     ==> !y. y IN group_carrier (FST (complex_of (vertical_bar a)) n) /\
             y IN bar_letters j
             ==> map_frag M n y IN bar_letters j'`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC BAR_LETTERS_FRAG_INDUCTION THEN
  ASM_SIMP_TAC[MAP_FRAG_ADDITIVE; BAR_LETTERS_CLOSED]);;

let BAR_LETTERS_MAP_ZERO = prove
 (`!a M n j.
     (!l. complex_member (vertical_bar a) n (Abar l) /\ LENGTH l = j
          ==> map_frag M n (frag_of (Abar l)) = frag_0)
     ==> !y. y IN group_carrier (FST (complex_of (vertical_bar a)) n) /\
             y IN bar_letters j
             ==> map_frag M n y = frag_0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC BAR_LETTERS_FRAG_INDUCTION THEN
  ASM_SIMP_TAC[MAP_FRAG_ADDITIVE] THEN CONV_TAC FRAG_MODULE);;

(* Lemma "Bar words" (c) on chains: the vertical bars of a map and of a
   homotopy keep the number of letters, and the horizontal differential
   lowers it by one and is 0 on the chains with at most one letter *)
let BAR_LETTERS_CHAINS = prove
 (`(!a b f n j y.
      valid_map f /\ map_source f = a /\ map_target f = b /\
      map_degree f = &0 /\
      y IN group_carrier (FST (complex_of (vertical_bar a)) n) /\
      y IN bar_letters j
      ==> map_frag (bar_map (vertical_bar a) (vertical_bar b) f) n y IN
          bar_letters j) /\
   (!a h gf n j y.
      valid_map h /\ map_source h = a /\ map_target h = a /\
      map_degree h = &1 /\
      valid_map gf /\ map_source gf = a /\ map_target gf = a /\
      map_degree gf = &0 /\
      y IN group_carrier (FST (complex_of (vertical_bar a)) n) /\
      y IN bar_letters j
      ==> map_frag (bar_homotopy (vertical_bar a) h gf) n y IN
          bar_letters j) /\
   (!alg n j y.
      valid_algebra alg /\ degree_one_cycles (algebra_complex alg) /\
      y IN group_carrier
             (FST (complex_of (vertical_bar (algebra_complex
               alg))) n) /\
      y IN bar_letters (SUC j)
      ==> map_frag (horizontal_bar_differential
                      (vertical_bar (algebra_complex alg)) alg) n y IN
          bar_letters j) /\
   (!alg n j y.
      valid_algebra alg /\ degree_one_cycles (algebra_complex alg) /\
      y IN group_carrier
             (FST (complex_of (vertical_bar (algebra_complex
               alg))) n) /\
      y IN bar_letters j /\ j <= 1
      ==> map_frag (horizontal_bar_differential
                      (vertical_bar (algebra_complex alg)) alg) n y =
          frag_0)`,
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [MP_TAC(ISPECL [`a:chain_complex`;
      `bar_map (vertical_bar a) (vertical_bar b) f`; `n:int`; `j:num`;
      `j:num`] BAR_LETTERS_MAP);
    MP_TAC(ISPECL [`a:chain_complex`;
      `bar_homotopy (vertical_bar a) h gf`; `n:int`; `j:num`;
      `j:num`] BAR_LETTERS_MAP);
    MP_TAC(ISPECL [`algebra_complex alg`;
      `horizontal_bar_differential (vertical_bar (algebra_complex alg))
         alg`; `n:int`; `SUC j`; `j:num`] BAR_LETTERS_MAP);
    MP_TAC(ISPECL [`algebra_complex alg`;
      `horizontal_bar_differential (vertical_bar (algebra_complex alg))
         alg`; `n:int`; `j:num`] BAR_LETTERS_MAP_ZERO)] THEN
  (ANTS_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]]) THEN
  X_GEN_TAC `l:graded_generator list` THEN STRIP_TAC THENL
   [MP_TAC(SPECL [`a:chain_complex`; `b:chain_complex`; `f:linear_map`;
      `n:int`; `l:graded_generator list`]
      (el 1 (CONJUNCTS BAR_WORDS_LETTERS)));
    MP_TAC(SPECL [`a:chain_complex`; `h:linear_map`; `gf:linear_map`;
      `n:int`; `l:graded_generator list`]
      (el 2 (CONJUNCTS BAR_WORDS_LETTERS)));
    MP_TAC(SPECL [`alg:algebra`; `n:int`; `l:graded_generator list`]
      (el 3 (CONJUNCTS BAR_WORDS_LETTERS)));
    MP_TAC(SPECL [`alg:algebra`; `n:int`; `l:graded_generator list`]
      (el 3 (CONJUNCTS BAR_WORDS_LETTERS)))] THEN
  ASM_REWRITE_TAC[ARITH_RULE `SUC j - 1 = j`] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Theorem "VALID_BAR_EFHM".                                                 *)
(* ------------------------------------------------------------------------- *)

(* the effective homology of the bar construction of a valid algebra,
   from a valid effective homology of its complex whose top has no
   differential in degree 1: valid, of the bar construction, without
   generators in negative degrees, and with a top that has the members
   of the vertical bar complex of the old top *)
let VALID_BAR_EFHM = prove
 (`!alg q.
     valid_algebra alg /\ valid_efhm q /\
     efhm_complex q = algebra_complex alg /\
     degree_one_cycles (equivalence_top (efhm_equivalence q))
     ==> valid_efhm (bar_efhm alg (bar alg) q) /\
         efhm_complex (bar_efhm alg (bar alg) q) = bar alg /\
         (!n x. complex_member
                  (effective_complex (efhm_effective (bar_efhm
                    alg (bar alg)
                     q))) n x
                ==> &0 <= n) /\
         complex_member
           (equivalence_top (efhm_equivalence (bar_efhm alg (bar
             alg) q))) =
         complex_member
           (vertical_bar (equivalence_top (efhm_equivalence q)))`,
  GEN_TAC THEN MATCH_MP_TAC effective_homology_INDUCT THEN
  MAP_EVERY X_GEN_TAC [`e:equivalence`;
    `b:effective_chain_complex`] THEN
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
    reduction_bottom] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    concl th = `c:chain_complex = c'`)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    concl th = `a = algebra_complex alg`)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    concl th = `r = effective_complex b`)) THEN
  (* the bottoms have degree_one_cycles *)
  MP_TAC(SPECL [`c:chain_complex`; `algebra_complex alg`;
    `f:linear_map`;
    `g:linear_map`; `h:linear_map`] BAR_REDUCTION_FACTS) THEN
  MP_TAC(SPECL [`c:chain_complex`; `effective_complex b`;
    `f':linear_map`;
    `g':linear_map`; `h':linear_map`] BAR_REDUCTION_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  (* eb *)
  MP_TAC(SPEC `b:effective_chain_complex`
    VALID_EFFECTIVE_VERTICAL_BAR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* ve *)
  MP_TAC(CONJUNCT2 BAR_REDUCTION) THEN
  DISCH_THEN(MP_TAC o SPEC `Hmeq (Rdct c (algebra_complex alg) f g h)
    (Rdct c (effective_complex b) f' g' h')`) THEN
  ASM_REWRITE_TAC[valid_equivalence; equivalence_left;
    equivalence_right;
    equivalence_top; reduction_top; reduction_bottom] THEN
  ABBREV_TAC `ve = bar_equivalence (vertical_bar (algebra_complex alg))
    (vertical_bar (effective_complex b)) (Hmeq (Rdct c (algebra_complex
      alg) f g h)
      (Rdct c (effective_complex b) f' g' h'))` THEN
  STRIP_TAC THEN
  REWRITE_TAC[bar_efhm] THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV ["Efhm"])) THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ASM_REWRITE_TAC[equivalence_left; reduction_bottom] THEN
  (* the maps of the reductions *)
  STRIP_ASSUME_TAC(REWRITE_RULE[valid_reduction; valid_chain_map]
    (ASSUME `valid_reduction (Rdct c (algebra_complex alg) f
      g h)`)) THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[valid_reduction; valid_chain_map]
    (ASSUME `valid_reduction (Rdct c (effective_complex b) f' g' h')`))
  THEN
  (* the horizontal differential and the bar construction *)
  MP_TAC(SPEC `alg:algebra` HORIZONTAL_BAR_MAP) THEN
  MP_TAC(SPEC `alg:algebra` (CONJUNCT2 VALID_BAR)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `bar alg = perturbed_complex
    (vertical_bar (algebra_complex alg)) (horizontal_bar_differential
      (vertical_bar (algebra_complex alg)) alg)` ASSUME_TAC THENL
   [REWRITE_TAC[bar; bar_of_vertical]; ALL_TAC] THEN
  MP_TAC(ISPECL [`vertical_bar (algebra_complex alg)`;
    `horizontal_bar_differential (vertical_bar (algebra_complex
    alg)) alg`]
    PERTURBED_COMPLEX_PARTS) THEN
  ASM_REWRITE_TAC[HORIZONTAL_BAR_CLAUSES] THEN
  REWRITE_TAC[GSYM(ASSUME `bar alg = perturbed_complex
    (vertical_bar (algebra_complex alg)) (horizontal_bar_differential
      (vertical_bar (algebra_complex alg)) alg)`)] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!n x. x IN group_carrier
             (FST (complex_of (vertical_bar (algebra_complex alg))) n)
          ==> map_frag (horizontal_bar_differential (vertical_bar
            (algebra_complex alg)) alg) n x IN group_carrier
                (FST (complex_of (vertical_bar (algebra_complex alg)))
                   (n - &1))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`horizontal_bar_differential (vertical_bar
      (algebra_complex alg)) alg`; `n:int`; `x:generator frag`]
      MAP_FRAG_IN_CARRIER) THEN
    ASM_REWRITE_TAC[HORIZONTAL_BAR_CLAUSES; INT_ARITH `n + --
      &1 = n - &1`]
    THEN NO_TAC;
    ALL_TAC] THEN
  (* the homotopy of the right reduction from degree n - 1 to n *)
  SUBGOAL_THEN
   `!n x. x IN group_carrier (FST (complex_of (vertical_bar
     c)) (n - &1))
          ==> map_frag (bar_homotopy (vertical_bar c) h' (compose_maps
            g' f')) (n - &1) x IN
              group_carrier (FST (complex_of (vertical_bar c)) n)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`n - &1`; `x:generator frag`] o check
      (fun th -> can (find_term ((=) `h':linear_map`)) (concl th) &&
                 can (find_term ((=) `bar_homotopy`)) (concl th) &&
                 is_forall (concl th))) THEN
    ASM_REWRITE_TAC[INT_SUB_ADD] THEN NO_TAC;
    ALL_TAC] THEN
  (* the bound: Lemma "Bar words" (c) *)
  SUBGOAL_THEN
   `!n x. complex_member (vertical_bar c) n x
          ==> &0 <= bar_bound n x /\
              ITER (num_of_int (bar_bound n x))
                (\y. map_frag (reduction_h (right_reduction
                  ve)) (n - &1)
                       (map_frag (reduction_g (left_reduction
                         ve)) (n - &1)
                          (map_frag (horizontal_bar_differential
                            (vertical_bar (algebra_complex alg)) alg) n
                             (map_frag (reduction_f
                               (left_reduction ve)) n
                                y))))
                (frag_of x) = frag_0`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `reduction_f (left_reduction ve) = bar_map (vertical_bar c)
       (vertical_bar (algebra_complex alg)) f /\
      reduction_g (left_reduction ve) = bar_map (vertical_bar
        (algebra_complex alg)) (vertical_bar c) g /\
      reduction_h (right_reduction ve) = bar_homotopy (vertical_bar c)
        h' (compose_maps g' f')`
    (fun th -> REWRITE_TAC[th]) THENL
     [EXPAND_TAC "ve" THEN REWRITE_TAC[bar_equivalence] THEN
      CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV ["Hmeq"])) THEN
      CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
      REWRITE_TAC[reduction_top; bar_reduction] THEN
      CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV ["Rdct"])) THEN
      REWRITE_TAC[left_reduction; right_reduction; reduction_f;
        reduction_g; reduction_h];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`n:int`; `x:generator`] THEN DISCH_TAC THEN
    FIRST_ASSUM(X_CHOOSE_THEN `l:graded_generator list`
      (SUBST_ALL_TAC o CONJUNCT1) o
        REWRITE_RULE[VERTICAL_BAR_MEMBER]) THEN
    REWRITE_TAC[bar_bound] THEN
    CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV ["Abar"])) THEN
    REWRITE_TAC[list_length] THEN
    REWRITE_TAC[INT_ARITH `&0 <= &n + &1`; INT_OF_NUM_SUC] THEN
    REWRITE_TAC[NUM_OF_INT_OF_NUM] THEN
    MP_TAC(ISPECL
     [`\y. map_frag (bar_homotopy (vertical_bar c) h' (compose_maps g'
       f')) (n - &1)
             (map_frag (bar_map (vertical_bar (algebra_complex alg))
               (vertical_bar c) g) (n - &1)
                (map_frag (horizontal_bar_differential (vertical_bar
                  (algebra_complex alg)) alg) n (map_frag (bar_map
                  (vertical_bar c) (vertical_bar (algebra_complex alg))
                  f) n y)))`;
      `group_carrier (FST (complex_of (vertical_bar c)) n)`]
      BAR_LETTERS_ITER) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
      REWRITE_TAC[] THENL
       [SUBGOAL_THEN
         `map_frag (bar_map (vertical_bar c) (vertical_bar
           (algebra_complex alg)) f) n y IN
          group_carrier (FST (complex_of (vertical_bar (algebra_complex
            alg))) n) /\
          map_frag (bar_map (vertical_bar c) (vertical_bar
            (algebra_complex alg)) f) n y IN bar_letters (SUC j)`
        STRIP_ASSUME_TAC THENL
         [ASM_SIMP_TAC[BAR_LETTERS_CHAINS] THEN NO_TAC; ALL_TAC] THEN
        SUBGOAL_THEN
         `map_frag (horizontal_bar_differential (vertical_bar
           (algebra_complex alg)) alg) n (map_frag (bar_map
           (vertical_bar c) (vertical_bar (algebra_complex
           alg)) f) n y) IN
          group_carrier (FST (complex_of (vertical_bar (algebra_complex
            alg))) (n - &1)) /\
          map_frag (horizontal_bar_differential (vertical_bar
            (algebra_complex alg)) alg) n (map_frag (bar_map
            (vertical_bar c) (vertical_bar (algebra_complex alg)) f) n
            y) IN bar_letters j`
        STRIP_ASSUME_TAC THENL
         [ASM_SIMP_TAC[BAR_LETTERS_CHAINS] THEN NO_TAC; ALL_TAC] THEN
        SUBGOAL_THEN
         `map_frag (bar_map (vertical_bar (algebra_complex alg))
           (vertical_bar c) g) (n - &1)
            (map_frag (horizontal_bar_differential (vertical_bar
              (algebra_complex alg)) alg) n (map_frag (bar_map
              (vertical_bar c) (vertical_bar (algebra_complex alg))
              f) n y)) IN
          group_carrier (FST (complex_of (vertical_bar c)) (n - &1)) /\
          map_frag (bar_map (vertical_bar (algebra_complex alg))
            (vertical_bar c) g) (n - &1)
            (map_frag (horizontal_bar_differential (vertical_bar
              (algebra_complex alg)) alg) n (map_frag (bar_map
              (vertical_bar c) (vertical_bar (algebra_complex alg)) f) n
              y)) IN bar_letters j`
        STRIP_ASSUME_TAC THENL
         [ASM_SIMP_TAC[BAR_LETTERS_CHAINS] THEN NO_TAC; ALL_TAC] THEN
        ASM_SIMP_TAC[BAR_LETTERS_CHAINS] THEN NO_TAC;
        SUBGOAL_THEN
         `map_frag (bar_map (vertical_bar c) (vertical_bar
           (algebra_complex alg)) f) n y IN
          group_carrier (FST (complex_of (vertical_bar (algebra_complex
            alg))) n) /\
          map_frag (bar_map (vertical_bar c) (vertical_bar
            (algebra_complex alg)) f) n y IN bar_letters j`
        STRIP_ASSUME_TAC THENL
         [ASM_SIMP_TAC[BAR_LETTERS_CHAINS] THEN NO_TAC; ALL_TAC] THEN
        MP_TAC(SPECL [`alg:algebra`; `n:int`; `j:num`;
          `map_frag (bar_map (vertical_bar c) (vertical_bar
            (algebra_complex alg)) f) n y`] (el 3 (CONJUNCTS
            BAR_LETTERS_CHAINS))) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        REWRITE_TAC[MAP_FRAG_ADDITIVE]];
      DISCH_THEN MATCH_MP_TAC] THEN
    ASM_REWRITE_TAC[FRAG_OF_CARRIER] THEN
    MATCH_MP_TAC(el 5 (CONJUNCTS BAR_LETTERS_CLOSED)) THEN REFL_TAC;
    ALL_TAC] THEN
  (* Theorem "Other perturbation lemmas" (d) *)
  SUBGOAL_THEN
   `!n x. complex_member (vertical_bar (algebra_complex alg)) n x
          ==> chain_of (differential (bar alg) n x) =
              frag_add (chain_of (differential
                (vertical_bar (algebra_complex alg)) n x))
                (chain_of (apply_map_generator
                  (horizontal_bar_differential (vertical_bar
                  (algebra_complex alg)) alg) n x))`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `bar alg`)) THEN
  MP_TAC(SPECL [`ve:equivalence`; `horizontal_bar_differential
    (vertical_bar (algebra_complex alg)) alg`; `bar_bound`; `bar alg`;
    `bar_bound`; `bar_bound`] PERTURB_EQUIVALENCE_WITH_LEFT_TOP) THEN
  MP_TAC(SPECL [`ve:equivalence`; `horizontal_bar_differential
    (vertical_bar (algebra_complex alg)) alg`; `bar_bound`; `bar alg`;
    `bar_bound`; `bar_bound`] VALID_PERTURB_EQUIVALENCE_WITH_LEFT) THEN
  ASM_REWRITE_TAC[HORIZONTAL_BAR_CLAUSES] THEN
  ABBREV_TAC `pe = perturb_equivalence_with_left ve
    (Pert (horizontal_bar_differential (vertical_bar (algebra_complex
      alg)) alg) bar_bound) (bar alg) bar_bound bar_bound` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `dl':linear_map` STRIP_ASSUME_TAC))) THEN
  DISCH_TAC THEN
  (* the right complex: valid, with the members of the vertical bar of
     the effective complex *)
  SUBGOAL_THEN `valid_complex (equivalence_right pe) /\
    complex_member (equivalence_right pe) =
    complex_member (vertical_bar (effective_complex b))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[VALID_EQUIVALENCE_COMPLEXES; PERTURBED_COMPLEX_PARTS];
    ALL_TAC] THEN
  MP_TAC(ASSUME `valid_effective (effective_vertical_bar b)`) THEN
  REWRITE_TAC[VALID_EFFECTIVE_ALT] THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
  ASM_REWRITE_TAC[valid_efhm; efhm_complex; efhm_equivalence;
    efhm_effective; effective_chain_complex; effective_complex] THEN
  REWRITE_TAC[GSYM effective_chain_complex] THEN CONJ_TAC THENL
   [MATCH_MP_TAC VALID_EFFECTIVE_CHAIN_COMPLEX THEN
     ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[PERTURBED_COMPLEX_PARTS];
    ALL_TAC] THEN
  REWRITE_TAC[PERTURBED_COMPLEX_PARTS] THEN
  MP_TAC(SPEC `effective_complex b` BAR_WORDS_MEMBERS) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;
