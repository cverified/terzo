(* ========================================================================= *)
(* Bicones and the composition of equivalences (blueprint, section "M4",    *)
(* subsections "Cones" (Lemma "Cone combinations", for bicones) and         *)
(* "Bicones and the composition of equivalences").                           *)
(* ========================================================================= *)

needs "proof/reductions.ml";;
needs "port/bicones.ml";;

(* ------------------------------------------------------------------------- *)
(* Lemma "Cone combinations", for bicones.                                   *)
(* ------------------------------------------------------------------------- *)

(* the membership of the generators of the bicone of B, C and D *)
let bicone_member = new_definition
  `bicone_member mb mc md n g =
     match g with
       Bcnb x -> mb n x
     | Bcnc x -> mc (n + &1) x
     | Bcnd x -> md n x
     | _ -> F`;;

(* the generators of the terms with a constructor C applied to their
   generators *)
let TERMS_CONSTRUCTOR_SND = prove
 (`!(C:generator->generator) l.
     MAP SND (MAP (\(a:int,g). (a,C g)) l) = MAP C (MAP SND l)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[MAP] THEN
  STRUCT_CASES_TAC(ISPEC `h:int#generator` PAIR_SURJECTIVE) THEN
  REWRITE_TAC[]);;

(* the terms with a constructor C applied to their generators *)
let TERMS_CONSTRUCTOR_MEM = prove
 (`!(C:generator->generator) l a g.
     MEM (a,g) (MAP (\(a:int,g). (a,C g)) l) <=>
     ?x. g = C x /\ MEM (a,x) l`,
  REWRITE_TAC[MEM_MAP; EXISTS_PAIR_THM; PAIR_EQ] THEN MESON_TAC[]);;

(* a constructor that keeps the order keeps term lists valid *)
let TERMS_CONSTRUCTOR_VALID = prove
 (`!C:generator->generator.
     (!a b. compare_generator (C a) (C b) = compare_generator a b)
     ==> !l. valid_terms (MAP (\(a:int,g). (a,C g)) l) <=>
             valid_terms l`,
  GEN_TAC THEN DISCH_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[MAP; VALID_TERMS_CLAUSES] THEN
  STRUCT_CASES_TAC(ISPEC `h:int#generator` PAIR_SURJECTIVE) THEN
  ASM_REWRITE_TAC[VALID_TERMS_CLAUSES; TERMS_CONSTRUCTOR_SND] THEN
  REWRITE_TAC[MEM_MAP] THEN ASM_MESON_TAC[]);;

(* the chain of the terms with a constructor C applied to their
   generators is the linear extension of C on the chain *)
let TERMS_CONSTRUCTOR_CHAIN = prove
 (`!(C:generator->generator) l.
     terms_chain (MAP (\(a:int,g). (a,C g)) l) =
     frag_extend (\x. frag_of (C x)) (terms_chain l)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[MAP; terms_chain; FRAG_EXTEND_0] THEN
  STRUCT_CASES_TAC(ISPEC `h:int#generator` PAIR_SURJECTIVE) THEN
  REWRITE_TAC[terms_chain; FRAG_EXTEND_ADD; FRAG_EXTEND_CMUL;
    FRAG_EXTEND_OF]);;

(* the order of the three kinds of bicone generators *)
let COMPARE_BICONE_PARTS = prove
 (`!a b. compare_generator (Bcnb a) (Bcnc b) < &0 /\
         compare_generator (Bcnb a) (Bcnd b) < &0 /\
         compare_generator (Bcnc a) (Bcnd b) < &0`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[MATCH_MP (last (CONJUNCTS COMPARE_GENERATOR))
    (prove(`~(generator_constructor_index (Bcnb a) =
              generator_constructor_index (Bcnc b))`,
           REWRITE_TAC[generator_constructor_index] THEN
           CONV_TAC INT_REDUCE_CONV))] THEN
  REWRITE_TAC[MATCH_MP (last (CONJUNCTS COMPARE_GENERATOR))
    (prove(`~(generator_constructor_index (Bcnb a) =
              generator_constructor_index (Bcnd b))`,
           REWRITE_TAC[generator_constructor_index] THEN
           CONV_TAC INT_REDUCE_CONV))] THEN
  REWRITE_TAC[MATCH_MP (last (CONJUNCTS COMPARE_GENERATOR))
    (prove(`~(generator_constructor_index (Bcnc a) =
              generator_constructor_index (Bcnd b))`,
           REWRITE_TAC[generator_constructor_index] THEN
           CONV_TAC INT_REDUCE_CONV))] THEN
  REWRITE_TAC[generator_constructor_index; compare_int;
    int_compare] THEN
  CONV_TAC INT_REDUCE_CONV);;

(* the bicone membership on each kind of generator, and its cases *)
let BICONE_MEMBER_CLAUSES = prove
 (`!mb mc md n.
     (!x. bicone_member mb mc md n (Bcnb x) <=> mb n x) /\
     (!x. bicone_member mb mc md n (Bcnc x) <=> mc (n + &1) x) /\
     (!x. bicone_member mb mc md n (Bcnd x) <=> md n x) /\
     (!g. bicone_member mb mc md n g <=>
          (?x. g = Bcnb x /\ mb n x) \/
          (?x. g = Bcnc x /\ mc (n + &1) x) \/
          (?x. g = Bcnd x /\ md n x))`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `(!x. bicone_member mb mc md n (Bcnb x) <=> mb n x) /\
    (!x. bicone_member mb mc md n (Bcnc x) <=> mc (n + &1) x) /\
    (!x. bicone_member mb mc md n (Bcnd x) <=> md n x)`
  (fun th -> REWRITE_TAC[th] THEN ASSUME_TAC th) THENL
   [REWRITE_TAC[bicone_member] THEN
    CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  GEN_TAC THEN
  STRUCT_CASES_TAC(SPEC `g:generator` (CONJUNCT1 generator_CASES)) THEN
  ASM_REWRITE_TAC[distinctness "generator"; injectivity "generator";
    UNWIND_THM1] THEN
  REWRITE_TAC[bicone_member] THEN CONV_TAC(TOP_DEPTH_CONV MATCH_CONV));;

(* the membership of the bicone of two reductions *)
let BICONE_MEMBER = prove
 (`!b c d f1 g1 h1 c' f2 g2 h2.
     complex_member (bicone (Rdct b c f1 g1 h1) (Rdct d c' f2 g2 h2)) =
     bicone_member (complex_member b) (complex_member c)
       (complex_member d)`,
  REWRITE_TAC[FUN_EQ_THM; bicone; bicone_member; LET_DEF; LET_END_DEF;
    chain_complex; complex_member] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN REWRITE_TAC[]);;

(* the chain of bicone_combination, for all combinations *)
let BICONE_COMBINATION_CHAIN = prove
 (`!b c d.
     chain_of (bicone_combination b c d) =
     frag_add (frag_extend (\x. frag_of (Bcnb x)) (chain_of b))
       (frag_add (frag_extend (\x. frag_of (Bcnc x)) (chain_of c))
                 (frag_extend (\x. frag_of (Bcnd x)) (chain_of d)))`,
  REPEAT GEN_TAC THEN
  COMBINATION_CASES_TAC `b:combination` `p:int`
    `l:(int#generator)list` THEN
  COMBINATION_CASES_TAC `c:combination` `q:int`
    `k:(int#generator)list` THEN
  COMBINATION_CASES_TAC `d:combination` `r:int`
    `j:(int#generator)list` THEN
  REWRITE_TAC[bicone_combination] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  REWRITE_TAC[chain_of; TERMS_CHAIN_APPEND; TERMS_CONSTRUCTOR_CHAIN]);;

(* bicone_combination of valid combinations is valid, with chain the sum
   of the images of the three chains *)
let BICONE_COMBINATION = prove
 (`!mb mc md n b c d.
     combination_in mb n b /\ combination_in mc (n + &1) c /\
     combination_in md n d
     ==> combination_in (bicone_member mb mc md) n
           (bicone_combination b c d) /\
         chain_of (bicone_combination b c d) =
         frag_add (frag_extend (\x. frag_of (Bcnb x)) (chain_of b))
           (frag_add (frag_extend (\x. frag_of (Bcnc x)) (chain_of c))
                     (frag_extend (\x. frag_of (Bcnd x))
                       (chain_of d)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BICONE_COMBINATION_CHAIN] THEN
  COMBINATION_CASES_TAC `b:combination` `p:int`
    `l:(int#generator)list` THEN
  COMBINATION_CASES_TAC `c:combination` `q:int`
    `k:(int#generator)list` THEN
  COMBINATION_CASES_TAC `d:combination` `r:int`
    `j:(int#generator)list` THEN
  REWRITE_TAC[bicone_combination] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  REWRITE_TAC[combination_in] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[VALID_TERMS_APPEND] THEN
  ASM_SIMP_TAC[TERMS_CONSTRUCTOR_VALID; COMPARE_GENERATOR;
    TERMS_CONSTRUCTOR_SND; MEM_APPEND; TERMS_CONSTRUCTOR_MEM;
    MAP_APPEND] THEN
  REWRITE_TAC[MEM_MAP] THEN
  REPEAT CONJ_TAC THENL
   [MESON_TAC[COMPARE_BICONE_PARTS];
    MESON_TAC[COMPARE_BICONE_PARTS];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[BICONE_MEMBER_CLAUSES] THEN ASM_MESON_TAC[]);;

(* list_filter_map of a concatenation *)
let FILTER_MAP_APPEND = prove
 (`!(f:A->B option) l m.
     list_filter_map f (APPEND l m) =
     APPEND (list_filter_map f l) (list_filter_map f m)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[APPEND; list_filter_map] THEN GEN_TAC THEN
  MP_TAC(ISPEC `(f:A->B option) h` (cases "option")) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  REWRITE_TAC[APPEND]);;

(* a match on an option *)
let SELECT_OPTION_CLAUSES = prove
 (`(!P Q v. (match SOME v with SOME x -> P x | NONE -> Q) = (P:A->B) v)
   /\
   (!P Q. (match NONE with SOME x -> (P:A->B) x | NONE -> Q) = Q)`,
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN REWRITE_TAC[]);;

(* selecting the terms whose generator S maps to SOME x, with x as
   their generator: the selected terms *)
let TERMS_SELECT_MEM = prove
 (`!(S:generator->generator option) l a x.
     MEM (a,x) (list_filter_map (\(a:int,g). match S g with
                   SOME x -> SOME (a,x) | NONE -> NONE) l) <=>
     ?g. MEM (a,g) l /\ S g = SOME x`,
  REWRITE_TAC[MEM_LIST_FILTER_MAP; EXISTS_PAIR_THM] THEN
  SUBGOAL_THEN
   `!s b a (y:generator).
      (match s with SOME x -> SOME (b:int,x) | NONE -> NONE) =
      SOME (a,y) <=> b = a /\ s = SOME y`
   (fun th -> REWRITE_TAC[th]) THENL
   [REPEAT GEN_TAC THEN
    STRUCT_CASES_TAC(ISPEC `s:generator option` (cases "option")) THEN
    CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
    REWRITE_TAC[option_DISTINCT; option_INJ; PAIR_EQ];
    MESON_TAC[]]);;

(* the selection undoes a constructor that S inverts, and removes the
   terms of a constructor that S drops *)
let TERMS_SELECT_CONSTRUCTOR = prove
 (`!(S:generator->generator option) (C:generator->generator) l.
     ((!x. S (C x) = SOME x)
      ==> list_filter_map (\(a:int,g). match S g with
            SOME x -> SOME (a,x) | NONE -> NONE)
            (MAP (\(a:int,g). (a,C g)) l) = l) /\
     ((!x. S (C x) = NONE)
      ==> list_filter_map (\(a:int,g). match S g with
            SOME x -> SOME (a,x) | NONE -> NONE)
            (MAP (\(a:int,g). (a,C g)) l) = [])`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[MAP; list_filter_map] THEN
  STRUCT_CASES_TAC(ISPEC `h:int#generator` PAIR_SURJECTIVE) THEN
  REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN ASM_SIMP_TAC[]);;

(* the selection by an order-preserving constructor keeps term lists
   valid *)
let TERMS_SELECT_VALID = prove
 (`!(S:generator->generator option) (C:generator->generator).
     (!a b. compare_generator (C a) (C b) = compare_generator a b) /\
     (!g x. S g = SOME x <=> g = C x)
     ==> !l. valid_terms l
             ==> valid_terms (list_filter_map (\(a:int,
               g). match S g with
                   SOME x -> SOME (a,x) | NONE -> NONE) l)`,
  GEN_TAC THEN GEN_TAC THEN STRIP_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[list_filter_map; VALID_TERMS_CLAUSES] THEN
  STRUCT_CASES_TAC(ISPEC `h:int#generator` PAIR_SURJECTIVE) THEN
  REWRITE_TAC[VALID_TERMS_CLAUSES] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPEC `(S:generator->generator option) y` (cases
    "option")) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[SELECT_OPTION_CLAUSES] THEN
  ASM_REWRITE_TAC[VALID_TERMS_CLAUSES] THEN
  X_GEN_TAC `k:generator` THEN
  REWRITE_TAC[MEM_MAP; EXISTS_PAIR_THM; TERMS_SELECT_MEM] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:int` (X_CHOOSE_THEN `k':generator`
    (CONJUNCTS_THEN2 (X_CHOOSE_THEN `g:generator` STRIP_ASSUME_TAC)
      SUBST_ALL_TAC))) THEN
  SUBGOAL_THEN `y = (C:generator->generator) a /\ g = C k'`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `g:generator` o check (fun th ->
    can (find_term ((=) `compare_generator`)) (concl th) &&
    not (can (find_term ((=) `C:generator->generator`)) (concl th))))
  THEN ASM_REWRITE_TAC[MEM_MAP; EXISTS_PAIR_THM] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

(* the selections of split_bicone_combination on the bicone generators *)
let BICONE_SELECT = prove
 (`(!x. (match Bcnb x with Bcnb x -> SOME x | _ -> NONE) = SOME x) /\
   (!x. (match Bcnc x with Bcnb x -> SOME x | _ -> NONE) = NONE) /\
   (!x. (match Bcnd x with Bcnb x -> SOME x | _ -> NONE) = NONE) /\
   (!x. (match Bcnb x with Bcnc x -> SOME x | _ -> NONE) = NONE) /\
   (!x. (match Bcnc x with Bcnc x -> SOME x | _ -> NONE) = SOME x) /\
   (!x. (match Bcnd x with Bcnc x -> SOME x | _ -> NONE) = NONE) /\
   (!x. (match Bcnb x with Bcnd x -> SOME x | _ -> NONE) = NONE) /\
   (!x. (match Bcnc x with Bcnd x -> SOME x | _ -> NONE) = NONE) /\
   (!x. (match Bcnd x with Bcnd x -> SOME x | _ -> NONE) = SOME x) /\
   (!g x. (match g with Bcnb x -> SOME x | _ -> NONE) = SOME x <=>
          g = Bcnb x) /\
   (!g x. (match g with Bcnc x -> SOME x | _ -> NONE) = SOME x <=>
          g = Bcnc x) /\
   (!g x. (match g with Bcnd x -> SOME x | _ -> NONE) = SOME x <=>
          g = Bcnd x)`,
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  TRY(STRUCT_CASES_TAC(SPEC `g:generator` (CONJUNCT1 generator_CASES)))
  THEN CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  REWRITE_TAC[option_DISTINCT; option_INJ; distinctness "generator";
    injectivity "generator"]);;

(* bicone_combination on combinations written out *)
let BICONE_COMBINATION_CMBN = prove
 (`!n b m c k d.
     bicone_combination (Cmbn n b) (Cmbn m c) (Cmbn k d) =
     Cmbn n (APPEND (MAP (\(a,g). (a,Bcnb g)) b)
              (APPEND (MAP (\(a,g). (a,Bcnc g)) c)
                      (MAP (\(a,g). (a,Bcnd g)) d)))`,
  REWRITE_TAC[bicone_combination] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN REWRITE_TAC[]);;

(* split_bicone_combination on a combination written out *)
let SPLIT_BICONE_CMBN = prove
 (`!n l.
     split_bicone_combination (Cmbn n l) =
     (Cmbn n (list_filter_map (\(a:int,g). match
        (match g with Bcnb x -> SOME x | _ -> NONE) with
          SOME x -> SOME (a,x) | NONE -> NONE) l),
      Cmbn (n + &1) (list_filter_map (\(a:int,g). match
        (match g with Bcnc x -> SOME x | _ -> NONE) with
          SOME x -> SOME (a,x) | NONE -> NONE) l),
      Cmbn n (list_filter_map (\(a:int,g). match
        (match g with Bcnd x -> SOME x | _ -> NONE) with
          SOME x -> SOME (a,x) | NONE -> NONE) l))`,
  REWRITE_TAC[split_bicone_combination] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN BETA_TAC THEN REWRITE_TAC[]);;

(* a term list of bicone generators has the chain of its three parts *)
let TERMS_CHAIN_BICONE_SPLIT = prove
 (`!l. (!a g. MEM (a,g) l
              ==> (?x. g = Bcnb x) \/ (?x. g = Bcnc x) \/
                  (?x. g = Bcnd x))
       ==> terms_chain l =
           frag_add (frag_extend (\x. frag_of (Bcnb x))
             (terms_chain (list_filter_map (\(a:int,g). match
               (match g with Bcnb x -> SOME x | _ -> NONE) with
                 SOME x -> SOME (a,x) | NONE -> NONE) l)))
           (frag_add (frag_extend (\x. frag_of (Bcnc x))
             (terms_chain (list_filter_map (\(a:int,g). match
               (match g with Bcnc x -> SOME x | _ -> NONE) with
                 SOME x -> SOME (a,x) | NONE -> NONE) l)))
             (frag_extend (\x. frag_of (Bcnd x))
             (terms_chain (list_filter_map (\(a:int,g). match
               (match g with Bcnd x -> SOME x | _ -> NONE) with
                 SOME x -> SOME (a,x) | NONE -> NONE) l))))`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[list_filter_map; terms_chain; FRAG_EXTEND_0] THENL
   [DISCH_TAC THEN CONV_TAC FRAG_MODULE; ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `h:int#generator` PAIR_SURJECTIVE) THEN
  REWRITE_TAC[MEM] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x:int`; `y:generator`]) THEN
  REWRITE_TAC[] THEN
  STRIP_TAC THEN
    ASM_REWRITE_TAC[BICONE_SELECT; SELECT_OPTION_CLAUSES] THEN
  REWRITE_TAC[terms_chain; FRAG_EXTEND_ADD; FRAG_EXTEND_CMUL;
    FRAG_EXTEND_OF] THEN
  CONV_TAC FRAG_MODULE);;

(* the instances of TERMS_SELECT_VALID, TERMS_SELECT_MEM and
   TERMS_SELECT_CONSTRUCTOR for the selections of
   split_bicone_combination *)
let BICONE_SELECT_INSTANCES =
  let sel c = mk_abs(`g:generator`,
    subst [c,`Bcnb`] `match g with Bcnb x -> SOME x | _ -> NONE`) in
  let cs = [`Bcnb`; `Bcnc`; `Bcnd`] in
  map (fun c -> BETA_RULE(ISPECL [sel c; c] TERMS_SELECT_VALID)) cs @
  map (fun c -> BETA_RULE(ISPEC (sel c) TERMS_SELECT_MEM)) cs @
  flat (map (fun c -> map (fun c' ->
    BETA_RULE(ISPECL [sel c; c'] TERMS_SELECT_CONSTRUCTOR)) cs) cs);;

(* split_bicone_combination is the inverse of bicone_combination on
   combinations of bicone generators *)
let SPLIT_BICONE_COMBINATION = prove
 (`(!mb mc md n x.
      combination_in (bicone_member mb mc md) n x
      ==> ?b c d. split_bicone_combination x = (b,c,d) /\
                  combination_in mb n b
                    /\ combination_in mc (n + &1) c /\
                  combination_in md n d /\
                  bicone_combination b c d = x) /\
   (!mb mc md n b c d.
      combination_in mb n b /\ combination_in mc (n + &1) c /\
      combination_in md n d
      ==> split_bicone_combination (bicone_combination b c
        d) = (b,c,d))`,
  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN
    COMBINATION_CASES_TAC `x:combination` `k:int`
      `l:(int#generator)list` THEN
    REWRITE_TAC[combination_in; SPLIT_BICONE_CMBN] THEN STRIP_TAC THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    W(fun (_,w) ->
      let tup = lhand(fst(dest_conj(snd(strip_exists w)))) in
      let bcd = striplist dest_pair tup in
      MAP_EVERY EXISTS_TAC bcd THEN
      SUBGOAL_THEN (list_mk_conj (map2 (fun m t ->
          list_mk_comb(`combination_in`,[m; rand(rator t); t]))
          [`mb:int->generator->bool`; `mc:int->generator->bool`;
           `md:int->generator->bool`] bcd))
        STRIP_ASSUME_TAC THENL
       [REWRITE_TAC[combination_in] THEN
        ASM_SIMP_TAC(COMPARE_GENERATOR :: BICONE_SELECT ::
          BICONE_SELECT_INSTANCES) THEN
        RULE_ASSUM_TAC(REWRITE_RULE[BICONE_MEMBER_CLAUSES]) THEN
        REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_forall o
          concl)) THEN
        DISCH_THEN(fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
        ASM_REWRITE_TAC[distinctness "generator";
          injectivity "generator"] THEN MESON_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL ([`mb:int->generator->bool`;
        `mc:int->generator->bool`; `md:int->generator->bool`;
        `n:int`] @ bcd) BICONE_COMBINATION)) THEN
    ASM_REWRITE_TAC[BICONE_COMBINATION_CMBN; combination_in; chain_of;
      injectivity "combination"] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC VALID_TERMS_CHAIN_INJECTIVE THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC TERMS_CHAIN_BICONE_SPLIT THEN
    RULE_ASSUM_TAC(REWRITE_RULE[BICONE_MEMBER_CLAUSES]) THEN
    ASM_MESON_TAC[];
    REPEAT GEN_TAC THEN
    COMBINATION_CASES_TAC `b:combination` `p:int`
      `lb:(int#generator)list` THEN
    COMBINATION_CASES_TAC `c:combination` `q:int`
      `lc:(int#generator)list` THEN
    COMBINATION_CASES_TAC `d:combination` `r:int`
      `ld:(int#generator)list` THEN
    REWRITE_TAC[combination_in] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[BICONE_COMBINATION_CMBN; SPLIT_BICONE_CMBN] THEN
    SIMP_TAC(FILTER_MAP_APPEND :: BICONE_SELECT ::
      BICONE_SELECT_INSTANCES) THEN
    REWRITE_TAC[APPEND; APPEND_NIL]]);;

(* the clauses of a valid complex for any complex *)
let VALID_COMPLEX_FACTS = prove
 (`!c. valid_complex c
       ==> (!n g. complex_member c n g
                  ==> combination_in (complex_member c) (n - &1)
                        (differential c n g)) /\
           (!n g. complex_member c n g
                  ==> frag_extend (\h. chain_of (differential c
                    (n - &1) h))
                        (chain_of (differential c n g)) = frag_0)`,
  MATCH_MP_TAC chain_complex_INDUCT THEN
  REWRITE_TAC[valid_complex; COMPLEX_MEMBER_CHCM; differential]);;

(* the B, C and D parts of a chain of a bicone: the linear maps that
   send Bcnb x, Bcnc x and Bcnd x to x and the other generators to 0 *)
let bicone_part_b = new_definition
  `bicone_part_b =
     frag_extend (\g. match g with Bcnb x -> frag_of x | _ -> frag_0)`;;

let bicone_part_c = new_definition
  `bicone_part_c =
     frag_extend (\g. match g with Bcnc x -> frag_of x | _ -> frag_0)`;;

let bicone_part_d = new_definition
  `bicone_part_d =
     frag_extend (\g. match g with Bcnd x -> frag_of x | _ -> frag_0)`;;

(* the parts are linear, and their values on the bicone generators *)
let BICONE_PART_CLAUSES = prove
 (`(!x. bicone_part_b (frag_of (Bcnb x)) = frag_of x /\
        bicone_part_b (frag_of (Bcnc x)) = frag_0 /\
        bicone_part_b (frag_of (Bcnd x)) = frag_0 /\
        bicone_part_c (frag_of (Bcnb x)) = frag_0 /\
        bicone_part_c (frag_of (Bcnc x)) = frag_of x /\
        bicone_part_c (frag_of (Bcnd x)) = frag_0 /\
        bicone_part_d (frag_of (Bcnb x)) = frag_0 /\
        bicone_part_d (frag_of (Bcnc x)) = frag_0 /\
        bicone_part_d (frag_of (Bcnd x)) = frag_of x) /\
   (!x y. bicone_part_b frag_0 = frag_0 /\
          bicone_part_b (frag_add x y) =
          frag_add (bicone_part_b x) (bicone_part_b y) /\
          bicone_part_b (frag_sub x y) =
          frag_sub (bicone_part_b x) (bicone_part_b y) /\
          bicone_part_b (frag_neg x) = frag_neg (bicone_part_b x) /\
          bicone_part_c frag_0 = frag_0 /\
          bicone_part_c (frag_add x y) =
          frag_add (bicone_part_c x) (bicone_part_c y) /\
          bicone_part_c (frag_sub x y) =
          frag_sub (bicone_part_c x) (bicone_part_c y) /\
          bicone_part_c (frag_neg x) = frag_neg (bicone_part_c x) /\
          bicone_part_d frag_0 = frag_0 /\
          bicone_part_d (frag_add x y) =
          frag_add (bicone_part_d x) (bicone_part_d y) /\
          bicone_part_d (frag_sub x y) =
          frag_sub (bicone_part_d x) (bicone_part_d y) /\
          bicone_part_d (frag_neg x) = frag_neg (bicone_part_d x))`,
  REWRITE_TAC[bicone_part_b; bicone_part_c; bicone_part_d;
    FRAG_EXTEND_OF; FRAG_EXTEND_0; FRAG_EXTEND_ADD; FRAG_EXTEND_SUB;
    FRAG_EXTEND_NEG] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN REWRITE_TAC[]);;

(* the parts of the images of the three injections *)
let BICONE_PART_INJECT = prove
 (`!y. bicone_part_b (frag_extend (\x. frag_of (Bcnb x)) y) = y /\
       bicone_part_b (frag_extend (\x. frag_of (Bcnc x)) y) = frag_0 /\
       bicone_part_b (frag_extend (\x. frag_of (Bcnd x)) y) = frag_0 /\
       bicone_part_c (frag_extend (\x. frag_of (Bcnb x)) y) = frag_0 /\
       bicone_part_c (frag_extend (\x. frag_of (Bcnc x)) y) = y /\
       bicone_part_c (frag_extend (\x. frag_of (Bcnd x)) y) = frag_0 /\
       bicone_part_d (frag_extend (\x. frag_of (Bcnb x)) y) = frag_0 /\
       bicone_part_d (frag_extend (\x. frag_of (Bcnc x)) y) = frag_0 /\
       bicone_part_d (frag_extend (\x. frag_of (Bcnd x)) y) = y`,
  GEN_TAC THEN
  REWRITE_TAC[bicone_part_b; bicone_part_c; bicone_part_d;
    FRAG_EXTEND_FRAG_EXTEND; FRAG_EXTEND_OF] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  REWRITE_TAC[ETA_AX; GSYM FRAG_EXPANSION] THEN
  MATCH_MP_TAC FRAG_EXTEND_EQ_0 THEN REWRITE_TAC[]);;

(* a chain of bicone generators has its parts in the three complexes,
   and is the sum of the images of its parts *)
let BICONE_CHAIN_PARTS = prove
 (`!mb mc md n z.
     frag_support z SUBSET {g | bicone_member mb mc md n g}
     ==> frag_support (bicone_part_b z) SUBSET {x | mb n x} /\
         frag_support (bicone_part_c z) SUBSET {x | mc (n + &1) x} /\
         frag_support (bicone_part_d z) SUBSET {x | md n x} /\
         frag_add (frag_extend (\x. frag_of (Bcnb x)) (bicone_part_b z))
           (frag_add (frag_extend (\x. frag_of (Bcnc x))
                        (bicone_part_c z))
                     (frag_extend (\x. frag_of (Bcnd x))
                        (bicone_part_d z))) = z`,
  MAP_EVERY X_GEN_TAC [`mb:int->generator->bool`;
    `mc:int->generator->bool`; `md:int->generator->bool`; `n:int`] THEN
  MATCH_MP_TAC FRAG_INDUCTION THEN
  REWRITE_TAC[BICONE_PART_CLAUSES; FRAG_SUPPORT_0; EMPTY_SUBSET;
    FRAG_EXTEND_0; FRAG_EXTEND_SUB] THEN
  REPEAT CONJ_TAC THENL
   [CONV_TAC FRAG_MODULE;
    REWRITE_TAC[IN_ELIM_THM; BICONE_MEMBER_CLAUSES] THEN
    REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[BICONE_PART_CLAUSES; FRAG_SUPPORT_OF;
      FRAG_SUPPORT_0;
      EMPTY_SUBSET; SING_SUBSET; IN_ELIM_THM; FRAG_EXTEND_0;
      FRAG_EXTEND_OF] THEN
    CONV_TAC FRAG_MODULE;
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[FRAG_SUPPORT_SUB; SUBSET_TRANS; UNION_SUBSET];
      ASM_MESON_TAC[FRAG_SUPPORT_SUB; SUBSET_TRANS; UNION_SUBSET];
      ASM_MESON_TAC[FRAG_SUPPORT_SUB; SUBSET_TRANS; UNION_SUBSET];
      ASSUM_LIST(fun ths -> FRAG_LINEAR_TAC
        (filter (is_eq o concl) ths))]]);;

(* the sum of the images of chains of the three complexes is a chain of
   bicone generators *)
let BICONE_CHAIN_IN = prove
 (`!mb mc md n x y w.
     frag_support x SUBSET {x | mb n x} /\
     frag_support y SUBSET {x | mc (n + &1) x} /\
     frag_support w SUBSET {x | md n x}
     ==> frag_support
           (frag_add (frag_extend (\x. frag_of (Bcnb x)) x)
              (frag_add (frag_extend (\x. frag_of (Bcnc x)) y)
                        (frag_extend (\x. frag_of (Bcnd x)) w)))
         SUBSET {g | bicone_member mb mc md n g}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBSET_TRANS THEN
  EXISTS_TAC `frag_support (frag_extend (\x. frag_of (Bcnb x)) x) UNION
              (frag_support (frag_extend (\x. frag_of (Bcnc x)) y) UNION
               frag_support (frag_extend (\x. frag_of (Bcnd
                 x)) w))` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`frag_extend (\x. frag_of (Bcnb x)) x`;
      `frag_add (frag_extend (\x. frag_of (Bcnc x)) y)
                (frag_extend (\x. frag_of (Bcnd x)) w)`]
      FRAG_SUPPORT_ADD) THEN
    MP_TAC(ISPECL [`frag_extend (\x. frag_of (Bcnc x)) y`;
      `frag_extend (\x. frag_of (Bcnd x)) w`] FRAG_SUPPORT_ADD) THEN
    SET_TAC[];
    REWRITE_TAC[UNION_SUBSET] THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC FRAG_SUPPORT_FRAG_EXTEND_SUBSET THENL
     [EXISTS_TAC `{x | (mb:int->generator->bool) n x}`;
      EXISTS_TAC `{x | (mc:int->generator->bool) (n + &1) x}`;
      EXISTS_TAC `{x | (md:int->generator->bool) n x}`] THEN
    ASM_REWRITE_TAC[FRAG_SUPPORT_OF; SING_SUBSET; IN_ELIM_THM;
      BICONE_MEMBER_CLAUSES; injectivity "generator";
      distinctness "generator"] THEN
    MESON_TAC[]]);;

(* MATCH_CONV, only on the matches whose scrutinee is an application of
   one of the given constructors (so that the matches on variables
   inside the clauses stay as they are) *)
let MATCH_ON_CONSTRUCTOR_CONV cs tm =
  match tm with
    Comb(Comb(Const("_MATCH",_),e),_)
      when mem (fst(strip_comb e)) cs -> MATCH_CONV tm
  | _ -> failwith "MATCH_ON_CONSTRUCTOR_CONV";;

(* the differential of the bicone of two reductions on its generators *)
let BICONE_DIFFERENTIAL = prove
 (`!b c d f1 g1 h1 c' f2 g2 h2 n x.
     differential (bicone (Rdct b c f1 g1 h1) (Rdct d c' f2 g2 h2)) n
       (Bcnb x) =
     bicone_combination (differential b n x)
       (apply_map_generator f1 n x)
       (zero_combination (n - &1)) /\
     differential (bicone (Rdct b c f1 g1 h1) (Rdct d c' f2 g2 h2)) n
       (Bcnc x) =
     bicone_combination (zero_combination (n - &1))
       (negate_combination (differential c (n + &1) x))
       (zero_combination (n - &1)) /\
     differential (bicone (Rdct b c f1 g1 h1) (Rdct d c' f2 g2 h2)) n
       (Bcnd x) =
     bicone_combination (zero_combination (n - &1))
       (apply_map_generator f2 n x) (differential d n x)`,
  REWRITE_TAC[bicone] THEN
  CONV_TAC(TOP_DEPTH_CONV (MATCH_ON_CONSTRUCTOR_CONV [`Rdct`])) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF; chain_complex; differential] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN REWRITE_TAC[]);;

(* the parts of the differential of a chain of the bicone of two
   reductions with f-maps f1 and f2: d (b, c, d) = (d b, f1 b + f2 d -
   d c, d d) *)
let BICONE_DIFFERENTIAL_PARTS = prove
 (`!b c d f1 g1 h1 c' f2 g2 h2 n z.
     valid_complex c /\
     frag_support z SUBSET
       {g | bicone_member (complex_member b) (complex_member c)
              (complex_member d) n g}
     ==> bicone_part_b (SND (complex_of
           (bicone (Rdct b c f1 g1 h1) (Rdct d c' f2 g2 h2))) n z) =
         SND (complex_of b) n (bicone_part_b z) /\
         bicone_part_c (SND (complex_of
           (bicone (Rdct b c f1 g1 h1) (Rdct d c' f2 g2 h2))) n z) =
         frag_sub (frag_add (map_frag f1 n (bicone_part_b z))
                     (map_frag f2 n (bicone_part_d z)))
           (SND (complex_of c) (n + &1) (bicone_part_c z)) /\
         bicone_part_d (SND (complex_of
           (bicone (Rdct b c f1 g1 h1) (Rdct d c' f2 g2 h2))) n z) =
         SND (complex_of d) n (bicone_part_d z)`,
  MAP_EVERY X_GEN_TAC [`b:chain_complex`; `c:chain_complex`;
    `d:chain_complex`; `f1:linear_map`; `g1:linear_map`;
    `h1:linear_map`; `c':chain_complex`; `f2:linear_map`;
    `g2:linear_map`; `h2:linear_map`; `n:int`] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  MATCH_MP_TAC FRAG_INDUCTION THEN
  REWRITE_TAC[COMPLEX_DIFFERENTIAL_ADDITIVE; BICONE_PART_CLAUSES;
    MAP_FRAG_ADDITIVE] THEN
  REPEAT CONJ_TAC THENL
   [CONV_TAC FRAG_MODULE;
    REWRITE_TAC[IN_ELIM_THM; BICONE_MEMBER_CLAUSES] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[BICONE_PART_CLAUSES] THEN
    REWRITE_TAC[SND_COMPLEX_OF; map_frag; FRAG_EXTEND_OF;
      FRAG_EXTEND_0; BICONE_DIFFERENTIAL; BICONE_COMBINATION_CHAIN;
      BICONE_PART_CLAUSES; BICONE_PART_INJECT; COMBINATION_ZERO] THEN
    MP_TAC(ISPECL [`complex_member c`; `n:int`;
      `differential c (n + &1) x`] COMBINATION_NEGATE) THEN
    MP_TAC(SPECL [`n + &1`; `x:generator`] (CONJUNCT1
      (MATCH_MP VALID_COMPLEX_FACTS (ASSUME `valid_complex c`)))) THEN
    REWRITE_TAC[INT_ARITH `(n + &1) - &1 = n`] THEN
    ASM_CASES_TAC `complex_member c (n + &1) x` THEN
    ASM_SIMP_TAC[] THEN REPEAT(DISCH_THEN(K ALL_TAC)) THEN
    CONV_TAC FRAG_MODULE;
    REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC FRAG_MODULE]);;

(* the differentials of the group complex of a valid complex compose to
   zero *)
let DIFFERENTIAL_DIFFERENTIAL = prove
 (`!c n x.
     valid_complex c
     ==> (x IN group_carrier (FST (complex_of c) n)
          ==> SND (complex_of c) (n - &1) (SND (complex_of c) n x) =
              frag_0) /\
         (x IN group_carrier (FST (complex_of c) (n + &1))
          ==> SND (complex_of c) n (SND (complex_of c) (n + &1) x) =
              frag_0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_COMPLEX_COMPLEX_OF) THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM PAIR] THEN
  REWRITE_TAC[group_complex] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2 o CONJUNCT2) THEN
  CONJ_TAC THEN DISCH_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`n:int`; `x:generator frag`] o
      check (is_forall o concl)) THEN
    ASM_SIMP_TAC[COMPLEX_OF_GROUP_OPS];
    FIRST_X_ASSUM(MP_TAC o SPECL [`n + &1`; `x:generator frag`] o
      check (is_forall o concl)) THEN
    ASM_SIMP_TAC[COMPLEX_OF_GROUP_OPS;
      INT_ARITH `(n + &1) - &1 = n`]]);;

(* the differential sends C_n into C_(n-1) when it does so on the
   generators *)
let DIFFERENTIAL_CARRIER_OF_MEMBERS = prove
 (`!c n x.
     (!n g. complex_member c n g
            ==> combination_in (complex_member c) (n - &1)
                  (differential c n g)) /\
     x IN group_carrier (FST (complex_of c) n)
     ==> SND (complex_of c) n x IN
         group_carrier (FST (complex_of c) (n - &1))`,
  REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM; SND_COMPLEX_OF] THEN
  REPEAT STRIP_TAC THEN
    MATCH_MP_TAC FRAG_SUPPORT_FRAG_EXTEND_SUBSET THEN
  EXISTS_TAC `{g | complex_member c n g}` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC COMBINATION_SUPPORT_GSPEC THEN ASM_SIMP_TAC[]);;

(* the bicone of valid reductions from b to c and from d to c: the parts
   of its chains, its chains from parts, a chain is determined by its
   parts, and the parts of the differential *)
let BICONE_STRUCTURE = prove
 (`!bc b c d f1 g1 h1 f2 g2 h2.
     valid_reduction (Rdct b c f1 g1 h1) /\
     valid_reduction (Rdct d c f2 g2 h2) /\
     bc = bicone (Rdct b c f1 g1 h1) (Rdct d c f2 g2 h2)
     ==> (!n z. z IN group_carrier (FST (complex_of bc) n)
                ==> bicone_part_b z IN
                    group_carrier (FST (complex_of b) n) /\
                    bicone_part_c z IN
                    group_carrier (FST (complex_of c) (n + &1)) /\
                    bicone_part_d z IN
                    group_carrier (FST (complex_of d) n)) /\
         (!n x y w.
            x IN group_carrier (FST (complex_of b) n) /\
            y IN group_carrier (FST (complex_of c) (n + &1)) /\
            w IN group_carrier (FST (complex_of d) n)
            ==> frag_add (frag_extend (\x. frag_of (Bcnb x)) x)
                  (frag_add (frag_extend (\x. frag_of (Bcnc x)) y)
                            (frag_extend (\x. frag_of (Bcnd x)) w)) IN
                group_carrier (FST (complex_of bc) n)) /\
         (!n z w. z IN group_carrier (FST (complex_of bc) n) /\
                  w IN group_carrier (FST (complex_of bc) n) /\
                  bicone_part_b z = bicone_part_b w /\
                  bicone_part_c z = bicone_part_c w /\
                  bicone_part_d z = bicone_part_d w
                  ==> z = w) /\
         (!n z. z IN group_carrier (FST (complex_of bc) n)
                ==> bicone_part_b (SND (complex_of bc) n z) =
                    SND (complex_of b) n (bicone_part_b z) /\
                    bicone_part_c (SND (complex_of bc) n z) =
                    frag_sub (frag_add (map_frag f1 n (bicone_part_b z))
                                (map_frag f2 n (bicone_part_d z)))
                      (SND (complex_of c) (n + &1) (bicone_part_c z)) /\
                    bicone_part_d (SND (complex_of bc) n z) =
                    SND (complex_of d) n (bicone_part_d z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `valid_complex c` ASSUME_TAC THENL
   [ASM_MESON_TAC[valid_reduction]; ALL_TAC] THEN
  ASM_REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM; BICONE_MEMBER] THEN
  ASM_SIMP_TAC[BICONE_CHAIN_PARTS; BICONE_CHAIN_IN;
    BICONE_DIFFERENTIAL_PARTS] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`complex_member b`; `complex_member c`;
    `complex_member d`; `n:int`; `z:generator frag`]
    BICONE_CHAIN_PARTS) THEN
  MP_TAC(SPECL [`complex_member b`; `complex_member c`;
    `complex_member d`; `n:int`; `w:generator frag`]
    BICONE_CHAIN_PARTS) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

(* the first half of BICONE_COMBINATION *)
let BICONE_COMBINATION_IN = prove
 (`!mb mc md n b c d.
     combination_in mb n b /\ combination_in mc (n + &1) c /\
     combination_in md n d
     ==> combination_in (bicone_member mb mc md) n
           (bicone_combination b c d)`,
  SIMP_TAC[BICONE_COMBINATION]);;

(* ------------------------------------------------------------------------- *)
(* Theorem "Bicones".                                                        *)
(* ------------------------------------------------------------------------- *)

(* the bicone of valid reductions from B to C and from D to C is a valid
   complex *)
let VALID_BICONE = prove
 (`!r1 r2. valid_reduction r1 /\ valid_reduction r2 /\
           reduction_bottom r1 = reduction_bottom r2
           ==> valid_complex (bicone r1 r2)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPEC `r1:reduction` (cases "reduction")) THEN
  MP_TAC(ISPEC `r2:reduction` (cases "reduction")) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`d:chain_complex`; `c':chain_complex`;
    `f2:linear_map`; `g2:linear_map`; `h2:linear_map`] THEN
  DISCH_THEN SUBST1_TAC THEN
  MAP_EVERY X_GEN_TAC [`b:chain_complex`; `c:chain_complex`;
    `f1:linear_map`; `g1:linear_map`; `h1:linear_map`] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[reduction_bottom] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  ABBREV_TAC `bc = bicone (Rdct b c f1 g1 h1) (Rdct d c f2 g2 h2)` THEN
  MP_TAC(SPECL [`bc:chain_complex`; `b:chain_complex`;
    `c:chain_complex`; `d:chain_complex`; `f1:linear_map`;
    `g1:linear_map`; `h1:linear_map`; `f2:linear_map`; `g2:linear_map`;
    `h2:linear_map`] BICONE_STRUCTURE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(STRIP_ASSUME_TAC o
      MATCH_MP REDUCTION_CARRIER_FACTS o check (fun th ->
        concl th = t)))
    [`valid_reduction (Rdct b c f1 g1 h1)`;
     `valid_reduction (Rdct d c f2 g2 h2)`] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[valid_reduction; valid_chain_map]) THEN
  POP_ASSUM_LIST(MAP_EVERY STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!n g. complex_member bc n g
          ==> combination_in (complex_member bc) (n - &1)
                (differential bc n g)`
  ASSUME_TAC THENL
   [EXPAND_TAC "bc" THEN
    REWRITE_TAC[BICONE_MEMBER; BICONE_MEMBER_CLAUSES] THEN
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      is_var(lhs(concl th)))) THEN
    REWRITE_TAC[BICONE_DIFFERENTIAL] THEN
    MATCH_MP_TAC BICONE_COMBINATION_IN THEN
    REWRITE_TAC[INT_SUB_ADD; COMBINATION_ZERO] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[VALID_MAP_ALT]) THEN
    RULE_ASSUM_TAC(REWRITE_RULE(INT_ADD_RID :: map ASSUME
      [`map_source f1 = b`; `map_target f1 = c`; `map_degree f1 = &0`;
       `map_source f2 = d`; `map_target f2 = c`;
       `map_degree f2 = &0`])) THEN
    ASM_SIMP_TAC[VALID_COMPLEX_FACTS; INT_ADD_RID] THEN
    MATCH_MP_TAC(MESON[COMBINATION_NEGATE]
     `!m n x. combination_in m n x
              ==> combination_in m n (negate_combination x)`) THEN
    MP_TAC(SPECL [`n + &1`; `x:generator`] (CONJUNCT1
      (MATCH_MP VALID_COMPLEX_FACTS (ASSUME `valid_complex c`)))) THEN
    ASM_REWRITE_TAC[INT_ARITH `(n + &1) - &1 = n`];
    ALL_TAC] THEN
  GEN_REWRITE_TAC RAND_CONV [CHCM_PARTS] THEN
  ASM_REWRITE_TAC[valid_complex] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `chain_of (differential bc n g) =
                SND (complex_of bc) n (frag_of g)` SUBST1_TAC THENL
   [REWRITE_TAC[SND_COMPLEX_OF; FRAG_EXTEND_OF]; ALL_TAC] THEN
  REWRITE_TAC[GSYM SND_COMPLEX_OF] THEN
  SUBGOAL_THEN `frag_of g IN group_carrier (FST (complex_of bc) n)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM; FRAG_SUPPORT_OF;
      SING_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n z. z IN group_carrier (FST (complex_of bc) n)
                      ==> SND (complex_of bc) n z IN
                          group_carrier (FST (complex_of bc) (n - &1))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[DIFFERENTIAL_CARRIER_OF_MEMBERS]; ALL_TAC] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o SPEC `(n - &1) - &1` o check (fun th ->
    let vs,bd = strip_forall (concl th) in
    length vs = 3 && is_imp bd && is_eq (rand bd) &&
    is_var (lhs (rand bd)))) THEN
  ASM_SIMP_TAC[CARRIER_COMPLEX_OF_CLOSED; BICONE_PART_CLAUSES;
    COMPLEX_DIFFERENTIAL_ADDITIVE; MAP_FRAG_ADDITIVE;
    DIFFERENTIAL_DIFFERENTIAL; INT_SUB_ADD] THEN
  CONV_TAC FRAG_MODULE);;

(* a map on combinations from a bicone is valid, with meaning L, when it
   is so on the combinations bicone_combination b c d of valid parts *)
let BICONE_SOURCE_MAP = prove
 (`!b c d f1 g1 h1 c' f2 g2 h2 t k fm L.
     (!n x y w.
        combination_in (complex_member b) n x /\
        combination_in (complex_member c) (n + &1) y /\
        combination_in (complex_member d) n w
        ==> combination_in (complex_member t) (n + k)
              (fm (bicone_combination x y w)) /\
            chain_of (fm (bicone_combination x y w)) =
            L n (frag_add (frag_extend (\x. frag_of (Bcnb x))
              (chain_of x))
                   (frag_add (frag_extend (\x. frag_of (Bcnc x))
                                (chain_of y))
                             (frag_extend (\x. frag_of (Bcnd x))
                                (chain_of w))))) /\
     (!n. L n frag_0 = frag_0 /\
          !x y. L n (frag_sub x y) = frag_sub (L n x) (L n y))
     ==> valid_map (map_on_combinations
           (bicone (Rdct b c f1 g1 h1) (Rdct d c' f2 g2 h2)) t k fm) /\
         !n z. z IN group_carrier (FST (complex_of
                 (bicone (Rdct b c f1 g1 h1) (Rdct d c' f2 g2 h2))) n)
               ==> map_frag (map_on_combinations
                     (bicone (Rdct b c f1 g1 h1) (Rdct d c' f2 g2 h2))
                     t k fm) n z = L n z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM] THEN
  MATCH_MP_TAC VALID_MAP_ON_COMBINATIONS_LINEAR THEN
  ASM_REWRITE_TAC[BICONE_MEMBER] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP (CONJUNCT1
    SPLIT_BICONE_COMBINATION)) THEN
  STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[BICONE_COMBINATION_CHAIN]);;

(* the homotopy identity of a valid reduction, solved for d h *)
let REDUCTION_HOMOTOPY_SOLVED = prove
 (`!c d f g h.
     valid_reduction (Rdct c d f g h)
     ==> !n x. x IN group_carrier (FST (complex_of c) n)
               ==> SND (complex_of c) (n + &1) (map_frag h n x) =
                   frag_sub (frag_sub x (map_frag g n (map_frag f n x)))
                     (map_frag h (n - &1) (SND (complex_of c) n x))`,
  REWRITE_TAC[valid_reduction] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`n:int`; `x:generator frag`] o
    check (fun th -> can (find_term ((=)
      `frag_add:generator frag->generator frag->generator frag`))
      (concl th))) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC FRAG_MODULE);;

(* SIMP_TAC, with the side conditions of conditional rewrites solved to
   depth 8 instead of 3: the facts about carriers and combinations here
   come in chains of conditional facts *)
let DEEP_SIMP_TAC thl =
  CONV_TAC(GEN_SIMPLIFY_CONV TOP_DEPTH_SQCONV (basic_ss []) 8 thl);;

(* a side of the bicone of reductions X -> C <- Y, when X also reduces
   to E: the reduction of the bicone to E, given abstractly by the parts
   px, pc, py of the chains of the bicone, the chain J u v w with parts
   u, v, w, and the meaning of the maps f, g, h, as in the blueprint:
   f (x, c, y) = fe x, g a = (ge a, 0, - gy fx ge a) and
   h (x, c, y) = (he x, 0, gy c + hy y - gy fx he x) *)
let BICONE_SIDE_REDUCTION = prove
 (`!bc xs e c ys fe ge he fx gx hx fy gy hy px pc py J mf mg mh.
     valid_complex bc /\
     valid_reduction (Rdct xs e fe ge he) /\
     valid_reduction (Rdct xs c fx gx hx) /\
     valid_reduction (Rdct ys c fy gy hy) /\
     (!n z. z IN group_carrier (FST (complex_of bc) n)
            ==> px z IN group_carrier (FST (complex_of xs) n) /\
                pc z IN group_carrier (FST (complex_of c) (n + &1)) /\
                py z IN group_carrier (FST (complex_of ys) n)) /\
     (!u v w. px (J u v w) = u /\ pc (J u v w) = v /\
              py (J u v w) = w) /\
     px frag_0 = frag_0 /\ pc frag_0 = frag_0 /\ py frag_0 = frag_0 /\
     (!a b. px (frag_add a b) = frag_add (px a) (px b) /\
            px (frag_sub a b) = frag_sub (px a) (px b) /\
            pc (frag_add a b) = frag_add (pc a) (pc b) /\
            pc (frag_sub a b) = frag_sub (pc a) (pc b) /\
            py (frag_add a b) = frag_add (py a) (py b) /\
            py (frag_sub a b) = frag_sub (py a) (py b)) /\
     (!n z w. z IN group_carrier (FST (complex_of bc) n) /\
              w IN group_carrier (FST (complex_of bc) n) /\
              px z = px w /\ pc z = pc w /\ py z = py w
              ==> z = w) /\
     (!n z. z IN group_carrier (FST (complex_of bc) n)
            ==> px (SND (complex_of bc) n z) =
                SND (complex_of xs) n (px z) /\
                pc (SND (complex_of bc) n z) =
                frag_sub (frag_add (map_frag fx n (px z))
                            (map_frag fy n (py z)))
                  (SND (complex_of c) (n + &1) (pc z)) /\
                py (SND (complex_of bc) n z) =
                SND (complex_of ys) n (py z)) /\
     valid_map mf /\ map_source mf = bc /\ map_target mf = e /\
     map_degree mf = &0 /\
     (!n z. z IN group_carrier (FST (complex_of bc) n)
            ==> map_frag mf n z = map_frag fe n (px z)) /\
     valid_map mg /\ map_source mg = e /\ map_target mg = bc /\
     map_degree mg = &0 /\
     (!n a. a IN group_carrier (FST (complex_of e) n)
            ==> map_frag mg n a =
                J (map_frag ge n a) frag_0
                  (map_frag gy n (map_frag fx n
                     (frag_neg (map_frag ge n a))))) /\
     valid_map mh /\ map_source mh = bc /\ map_target mh = bc /\
     map_degree mh = &1 /\
     (!n z. z IN group_carrier (FST (complex_of bc) n)
            ==> map_frag mh n z =
                J (map_frag he n (px z)) frag_0
                  (frag_sub (frag_add (map_frag gy (n + &1) (pc z))
                                      (map_frag hy n (py z)))
                     (map_frag gy (n + &1)
                        (map_frag fx (n + &1)
                           (map_frag he n (px z))))))
     ==> valid_reduction (Rdct bc e mf mg mh)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun t -> MP_TAC(MATCH_MP REDUCTION_HOMOTOPY_SOLVED
      (ASSUME t)) THEN
    MP_TAC(MATCH_MP REDUCTION_CARRIER_FACTS (ASSUME t)))
   [`valid_reduction (Rdct xs e fe ge he)`;
    `valid_reduction (Rdct xs c fx gx hx)`;
    `valid_reduction (Rdct ys c fy gy hy)`] THEN
  REPEAT(DISCH_THEN(STRIP_ASSUME_TAC)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[valid_reduction]) THEN
  POP_ASSUM_LIST(MAP_EVERY STRIP_ASSUME_TAC) THEN
  MAP_EVERY (fun m -> MP_TAC(ISPEC m MAP_FRAG_IN_CARRIER))
    [`mf:linear_map`; `mg:linear_map`; `mh:linear_map`] THEN
  ASM_REWRITE_TAC[INT_ADD_RID] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPEC `bc:chain_complex` DIFFERENTIAL_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(!n x. x IN group_carrier (FST (complex_of bc) (n + &1))
           ==> SND (complex_of bc) (n + &1) x IN
               group_carrier (FST (complex_of bc) n)) /\
    (!n x. x IN group_carrier (FST (complex_of bc) (n - &1))
           ==> map_frag mh (n - &1) x IN
               group_carrier (FST (complex_of bc) n))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THENL
     [MP_TAC(ISPECL [`bc:chain_complex`; `n + &1`; `x:generator frag`]
        DIFFERENTIAL_IN_CARRIER);
      FIRST_X_ASSUM(MP_TAC o SPECL [`n - &1`; `x:generator frag`] o
        check (fun th -> can (find_term ((=) `mh:linear_map`))
          (concl th)))] THEN
    ASM_REWRITE_TAC[INT_ARITH `(n + &1) - &1 = n`;
      INT_ARITH `n - &1 + &1 = n`];
    ALL_TAC] THEN
  REWRITE_TAC[valid_reduction] THEN
  ASM_REWRITE_TAC[VALID_CHAIN_MAP_ALT] THEN
  let is_ext th =
    let vs,bd = strip_forall (concl th) in
    length vs = 3 && is_imp bd && is_eq (rand bd) &&
    is_var (lhs (rand bd)) in
  let ext_at t =
    FIRST_ASSUM(MATCH_MP_TAC o SPEC t o check is_ext) in
  let simp_tac =
    ASSUM_LIST(fun asl -> DEEP_SIMP_TAC
      ([MAP_FRAG_ADDITIVE; COMPLEX_DIFFERENTIAL_ADDITIVE;
        CARRIER_COMPLEX_OF_CLOSED; INT_ARITH `(n + &1) - &1 = n`;
        INT_ARITH `n - &1 + &1 = n`] @
       filter (not o is_ext) asl)) THEN
    TRY(CONV_TAC FRAG_MODULE) in
  let is_carrier th =
    let c = snd(strip_forall(concl th)) in
    let c = if is_imp c then rand c else c in
    let c = if is_conj c then lhand c else c in
    is_comb c && is_comb (rator c) &&
    rator (rator c) = `(IN):generator frag->(generator
      frag->bool)->bool`
  in
  let carrier_tac =
    ASSUM_LIST(fun asl -> DEEP_SIMP_TAC
      ([CARRIER_COMPLEX_OF_CLOSED; INT_ARITH `(n + &1) - &1 = n`;
        INT_ARITH `n - &1 + &1 = n`] @ filter is_carrier asl)) in
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THENL
   [simp_tac; ext_at `n - &1`; simp_tac; ext_at `n:int`; simp_tac;
    ext_at `n + &1`; ext_at `(n + &1) + &1`] THEN
  REPEAT CONJ_TAC THEN TRY carrier_tac THEN simp_tac);;

(* a valid map sends a combination of its source to one of its target,
   in the degree shifted by its degree *)
let VALID_MAP_COMBINATION_IN = prove
 (`!f n x. valid_map f /\
           combination_in (complex_member (map_source f)) n x
           ==> combination_in (complex_member (map_target f))
                 (n + map_degree f) (apply_map f x)`,
  MESON_TAC[VALID_MAP_ALT]);;

(* the chain and the degree of the image of a combination under a valid
   map, with the degree read off the combination *)
let APPLY_MAP_DEGREE_CHAIN = prove
 (`!f x. valid_map f /\
         combination_in (complex_member (map_source f))
           (combination_degree x) x
         ==> chain_of (apply_map f x) =
             map_frag f (combination_degree x) (chain_of x) /\
             combination_degree (apply_map f x) =
             combination_degree x + map_degree f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`combination_degree x`; `x:combination`] o
    CONJUNCT2 o REWRITE_RULE[VALID_MAP_ALT]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP COMBINATION_DEGREE));;

(* the degrees of the sum, the difference and the opposite of
   combinations, and the chain of the opposite *)
let COMBINATION_OPS_CLAUSES = prove
 (`!x y. chain_of (negate_combination x) = frag_neg (chain_of x) /\
         combination_degree (negate_combination x) =
         combination_degree x /\
         combination_degree (add_combinations x y) =
         combination_degree x /\
         combination_degree (subtract_combinations x y) =
         combination_degree x`,
  REPEAT GEN_TAC THEN
  COMBINATION_CASES_TAC `x:combination` `p:int`
    `l:(int#generator)list` THEN
  COMBINATION_CASES_TAC `y:combination` `q:int`
    `k:(int#generator)list` THEN
  REWRITE_TAC[negate_combination; scale_combination; chain_of;
    combination_degree; SCALE_TERMS_CHAIN; subtract_combinations;
    add_combinations] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  REWRITE_TAC[combination_degree] THEN CONV_TAC FRAG_MODULE);;

(* the chains of the sum and the difference of two combinations of C_n,
   with n read off the first *)
let COMBINATION_ADD_SUBTRACT_CHAIN = prove
 (`!m x y.
     combination_in m (combination_degree x) x /\
     combination_in m (combination_degree x) y
     ==> chain_of (add_combinations x y) =
         frag_add (chain_of x) (chain_of y) /\
         chain_of (subtract_combinations x y) =
         frag_sub (chain_of x) (chain_of y)`,
  MESON_TAC[COMBINATION_ADD; COMBINATION_SUBTRACT]);;

(* the composite of valid equivalences A <<= B =>> C and C <<= D =>> E is
   a valid equivalence from A to E *)
let VALID_COMPOSE_EQUIVALENCES = prove
 (`!e1 e2. valid_equivalence e1 /\ valid_equivalence e2 /\
           equivalence_right e1 = equivalence_left e2
           ==> valid_equivalence (compose_equivalences e1 e2) /\
               equivalence_left (compose_equivalences e1 e2) =
               equivalence_left e1 /\
               equivalence_right (compose_equivalences e1 e2) =
               equivalence_right e2`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPEC `e1:equivalence` (cases "equivalence")) THEN
  MP_TAC(ISPEC `e2:equivalence` (cases "equivalence")) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`l2:reduction`; `r2:reduction`] THEN
  DISCH_THEN SUBST1_TAC THEN
  MAP_EVERY X_GEN_TAC [`l1:reduction`; `r1:reduction`] THEN
  DISCH_THEN SUBST1_TAC THEN
  MAP_EVERY (fun (r,vs) ->
    MP_TAC(ISPEC r (cases "reduction")) THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC vs THEN DISCH_THEN SUBST1_TAC)
   [`l1:reduction`, [`b:chain_complex`; `ca:chain_complex`;
      `f1:linear_map`; `g1:linear_map`; `h1:linear_map`];
    `r1:reduction`, [`b':chain_complex`; `c:chain_complex`;
      `f2:linear_map`; `g2:linear_map`; `h2:linear_map`];
    `l2:reduction`, [`d:chain_complex`; `c':chain_complex`;
      `f3:linear_map`; `g3:linear_map`; `h3:linear_map`];
    `r2:reduction`, [`d':chain_complex`; `ce:chain_complex`;
      `f4:linear_map`; `g4:linear_map`; `h4:linear_map`]] THEN
  REWRITE_TAC[valid_equivalence; equivalence_left; equivalence_right;
    reduction_top; reduction_bottom] THEN
  STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    is_eq (concl th) && is_var (rhs (concl th)) &&
    is_var (lhs (concl th))))) THEN
  REWRITE_TAC[compose_equivalences] THEN
  CONV_TAC(TOP_DEPTH_CONV (MATCH_ON_CONSTRUCTOR_CONV [`Hmeq`])) THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[valid_equivalence; equivalence_left; equivalence_right;
    reduction_top; reduction_bottom] THEN
  MP_TAC(ISPECL [`bicone (Rdct b c f2 g2 h2) (Rdct d c f3 g3 h3)`;
    `b:chain_complex`; `c:chain_complex`; `d:chain_complex`;
    `f2:linear_map`; `g2:linear_map`; `h2:linear_map`; `f3:linear_map`;
    `g3:linear_map`; `h3:linear_map`] BICONE_STRUCTURE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `valid_complex (bicone (Rdct b c f2 g2 h2) (Rdct d c f3 g3 h3))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC VALID_BICONE THEN ASM_REWRITE_TAC[reduction_bottom];
    ALL_TAC] THEN
  MAP_EVERY (fun t -> STRIP_ASSUME_TAC(REWRITE_RULE[valid_reduction;
      valid_chain_map] (ASSUME t)))
   [`valid_reduction (Rdct b ca f1 g1 h1)`;
    `valid_reduction (Rdct b c f2 g2 h2)`;
    `valid_reduction (Rdct d c f3 g3 h3)`;
    `valid_reduction (Rdct d ce f4 g4 h4)`] THEN
  MAP_EVERY (fun f -> MP_TAC(ISPEC f VALID_MAP_COMBINATION_IN) THEN
      ASM_REWRITE_TAC[INT_ADD_RID] THEN DISCH_TAC)
   [`f1:linear_map`; `g1:linear_map`; `h1:linear_map`;
    `f2:linear_map`; `g2:linear_map`; `h2:linear_map`;
    `f3:linear_map`; `g3:linear_map`; `h3:linear_map`;
    `f4:linear_map`; `g4:linear_map`; `h4:linear_map`] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(ISPECL
     [`bicone (Rdct b c f2 g2 h2) (Rdct d c f3 g3 h3)`;
      `b:chain_complex`; `ca:chain_complex`; `c:chain_complex`;
      `d:chain_complex`; `f1:linear_map`; `g1:linear_map`;
      `h1:linear_map`; `f2:linear_map`; `g2:linear_map`;
      `h2:linear_map`; `f3:linear_map`; `g3:linear_map`;
      `h3:linear_map`; `bicone_part_b`; `bicone_part_c`;
      `bicone_part_d`;
      `\u v w. frag_add (frag_extend (\x. frag_of (Bcnb x)) u)
                 (frag_add (frag_extend (\x. frag_of (Bcnc x)) v)
                           (frag_extend (\x. frag_of (Bcnd x)) w))`]
     BICONE_SIDE_REDUCTION);
    MATCH_MP_TAC(ISPECL
     [`bicone (Rdct b c f2 g2 h2) (Rdct d c f3 g3 h3)`;
      `d:chain_complex`; `ce:chain_complex`; `c:chain_complex`;
      `b:chain_complex`; `f4:linear_map`; `g4:linear_map`;
      `h4:linear_map`; `f3:linear_map`; `g3:linear_map`;
      `h3:linear_map`; `f2:linear_map`; `g2:linear_map`;
      `h2:linear_map`; `bicone_part_d`; `bicone_part_c`;
      `bicone_part_b`;
      `\u v w. frag_add (frag_extend (\x. frag_of (Bcnb x)) w)
                 (frag_add (frag_extend (\x. frag_of (Bcnc x)) v)
                           (frag_extend (\x. frag_of (Bcnd x)) u))`]
     BICONE_SIDE_REDUCTION)] THEN
  ASM_REWRITE_TAC[MAP_ON_COMBINATIONS_PARTS; BICONE_PART_CLAUSES;
    BICONE_PART_INJECT] THEN
  (* the complexes b, c, d made local constants of these rewrites by
     assumptions of the goal, so that simp does not read them as
     existential variables of the side conditions *)
  let members = map (fun t ->
      ADD_ASSUM `valid_reduction (Rdct b c f2 g2 h2)`
        (ADD_ASSUM `valid_reduction (Rdct d c f3 g3 h3)`
          (ISPEC t COMBINATION_ADD_SUBTRACT_CHAIN)))
    [`complex_member b`; `complex_member c`; `complex_member d`] in
  let degree_tac =
    ASSUM_LIST(MAP_EVERY (fun th ->
      try ASSUME_TAC(MATCH_MP COMBINATION_DEGREE th)
      with Failure _ -> ALL_TAC)) in
  let is_ext th =
    let vs,bd = strip_forall (concl th) in
    is_imp bd && is_eq (rand bd) && is_var (lhs (rand bd)) in
  let combination_tac =
    REPEAT GEN_TAC THEN REWRITE_TAC[] THEN STRIP_TAC THEN
    TRY(MP_TAC(ISPECL [`complex_member b`; `complex_member c`;
      `complex_member d`; `n:int`; `x:combination`; `y:combination`;
      `w:combination`] (CONJUNCT2 SPLIT_BICONE_COMBINATION)) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC) THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    REWRITE_TAC[BICONE_MEMBER; BICONE_COMBINATION_CHAIN] THEN
    degree_tac THEN
    ASM_REWRITE_TAC[INT_ADD_RID] THEN
    ASSUM_LIST(fun asl -> DEEP_SIMP_TAC
      ([BICONE_COMBINATION_IN; COMBINATION_ZERO; INT_ADD_RID;
        APPLY_MAP_DEGREE_CHAIN; COMBINATION_OPS_CLAUSES;
          COMBINATION_ADD;
        COMBINATION_SUBTRACT; COMBINATION_NEGATE; BICONE_PART_CLAUSES;
        BICONE_PART_INJECT; FRAG_EXTEND_0; FRAG_EXTEND_ADD;
        FRAG_EXTEND_SUB; FRAG_EXTEND_NEG; MAP_FRAG_ADDITIVE] @
       members @ filter (not o is_ext) asl)) THEN
    TRY(CONV_TAC FRAG_MODULE) in
  let linear_tac =
    REPEAT GEN_TAC THEN REWRITE_TAC[] THEN
    REWRITE_TAC[MAP_FRAG_ADDITIVE; BICONE_PART_CLAUSES; FRAG_EXTEND_0;
      FRAG_EXTEND_SUB; FRAG_EXTEND_ADD; FRAG_EXTEND_NEG] THEN
    CONV_TAC FRAG_MODULE in
  let pair_tac =
    (MATCH_MP_TAC BICONE_SOURCE_MAP ORELSE
     (REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM] THEN
      MATCH_MP_TAC VALID_MAP_ON_COMBINATIONS_LINEAR)) THEN
    CONJ_TAC THENL [combination_tac; linear_tac] in
  let other_tac =
    (REPEAT STRIP_TAC THEN
     TRY(ASSUM_LIST(fun asl -> SIMP_TAC(filter (not o is_ext)
       asl))) THEN
     CONV_TAC FRAG_MODULE) ORELSE
    ASM_MESON_TAC[] in
  REPEAT(pair_tac ORELSE
    (MATCH_MP_TAC(TAUT `(a /\ b) /\ c ==> a /\ b /\ c`) THEN
     CONJ_TAC THENL [pair_tac; ALL_TAC]) ORELSE
    (CONJ_TAC THENL [other_tac; ALL_TAC]) ORELSE other_tac));;

(* a valid reduction followed by a valid effective homology of its bottom
   is a valid effective homology of its top *)
let VALID_REDUCTION_THEN_EFHM = prove
 (`!r q. valid_reduction r /\ valid_efhm q /\
         reduction_bottom r = efhm_complex q
         ==> valid_efhm (reduction_then_efhm r q) /\
             efhm_complex (reduction_then_efhm r q) = reduction_top r`,
  GEN_TAC THEN MATCH_MP_TAC effective_homology_INDUCT THEN
  MAP_EVERY X_GEN_TAC [`e:equivalence`;
    `b:effective_chain_complex`] THEN
  REWRITE_TAC[reduction_then_efhm] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  REWRITE_TAC[valid_efhm; efhm_complex] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`equivalence_of_reduction r`; `e:equivalence`]
    VALID_COMPOSE_EQUIVALENCES) THEN
  ASM_SIMP_TAC[VALID_EQUIVALENCE_OF_REDUCTION] THEN
  REWRITE_TAC[equivalence_of_reduction; equivalence_left;
    equivalence_right; trivial_reduction; reduction_bottom] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]);;
