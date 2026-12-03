(* ========================================================================= *)
(* Combinations and their chains (blueprint: Definition "Terms and their    *)
(* chains", Lemmas "Valid term lists", "The operations on combinations",    *)
(* "Linear extension").                                                      *)
(* ========================================================================= *)

needs "proof/basics.ml";;

type_invention_error := true;;
prioritize_int ();;

(* the chain of a term list: the element of the free abelian group on the
   generators *)
let terms_chain = new_recursive_definition list_RECURSION
  `(terms_chain [] = frag_0) /\
   (terms_chain (CONS t l) =
      frag_add (frag_cmul (FST t) (frag_of (SND t:generator)))
               (terms_chain l))`;;

(* the chain of a combination *)
let chain_of = new_recursive_definition combination_RECURSION
  `chain_of (Cmbn n l) = terms_chain l`;;

(* a valid term list: generators strictly increasing, coefficients
   nonzero *)
let valid_terms = new_definition
  `valid_terms (l:(int#generator)list) <=>
     strictly_sorted_by compare_generator (MAP SND l) /\
     ALL (\t. ~(FST t = &0)) l`;;

(* a combination lies in C_n of the membership predicate m *)
let combination_in = new_recursive_definition combination_RECURSION
  `combination_in m n (Cmbn k l) <=>
     k = n /\ valid_terms l /\ (!a g. MEM (a,g) l ==> m n g)`;;

(* strictly sorted lists for a total order: the first element is below
   all the others *)
let STRICTLY_SORTED_BY_CONS_ALL = prove
 (`!(cmp:A->A->int) x l.
     total_order_by cmp
     ==> (strictly_sorted_by cmp (CONS x l) <=>
          (!y. MEM y l ==> cmp x y < &0) /\ strictly_sorted_by cmp l)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [ASM_MESON_TAC[STRICTLY_SORTED_BY_MEM; STRICTLY_SORTED_BY_CLAUSES];
    REWRITE_TAC[STRICTLY_SORTED_BY_CLAUSES] THEN
    STRUCT_CASES_TAC(ISPEC `l:A list` list_CASES) THEN
    REWRITE_TAC[NOT_CONS_NIL; HD; MEM] THEN MESON_TAC[]]);;

(* the comparison of generators is zero on equal generators *)
let COMPARE_GENERATOR_REFL = prove
 (`!g. compare_generator g g = &0`,
  MESON_TAC[REWRITE_RULE[total_order_by]
    (CONJUNCT1 TOTAL_ORDER_COMPARE_GENERATOR)]);;

(* a valid term list, by recursion *)
let VALID_TERMS_CLAUSES = prove
 (`valid_terms [] /\
   (!a g l. valid_terms (CONS (a,g) l) <=>
            ~(a = &0) /\
            (!h. MEM h (MAP SND l) ==> compare_generator g h < &0) /\
            valid_terms l)`,
  REWRITE_TAC[valid_terms; MAP; ALL;
    CONJUNCT1 STRICTLY_SORTED_BY_CLAUSES]
  THEN
  SIMP_TAC[STRICTLY_SORTED_BY_CONS_ALL;
    TOTAL_ORDER_COMPARE_GENERATOR] THEN
  MESON_TAC[]);;

(* the coefficient of h in the chain of CONS (a,g) l *)
let DEST_FRAG_TERMS_CHAIN_CONS = prove
 (`!a g l h. dest_frag (terms_chain (CONS (a,g) l)) h =
             (if h = g then a else &0) + dest_frag (terms_chain l) h`,
  REWRITE_TAC[terms_chain; DEST_FRAG_ADD; DEST_FRAG_CMUL;
    DEST_FRAG_OF] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN INT_ARITH_TAC);;

(* (a) the support and the coefficients of the chain of a valid term
   list *)
let VALID_TERMS_CHAIN = prove
 (`!l. valid_terms l
       ==> frag_support (terms_chain l) = set_of_list (MAP SND l) /\
           (!a g. MEM (a,g) l ==> dest_frag (terms_chain l) g = a) /\
           (!g. ~MEM g (MAP SND l)
             ==> dest_frag (terms_chain l) g = &0)`,
  SUBGOAL_THEN
   `!l. valid_terms l
        ==> (!a g. MEM (a,g) l ==> dest_frag (terms_chain l) g = a) /\
            (!g. ~MEM g (MAP SND l)
                 ==> dest_frag (terms_chain l) g = &0)`
  ASSUME_TAC THENL
   [LIST_INDUCT_TAC THEN
    REWRITE_TAC[MEM; MAP; CONJUNCT1 terms_chain; DEST_FRAG_0] THEN
    STRUCT_CASES_TAC(ISPEC `h:int#generator` PAIR_SURJECTIVE) THEN
    REWRITE_TAC[VALID_TERMS_CLAUSES; DEST_FRAG_TERMS_CHAIN_CONS] THEN
    STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `~MEM (y:generator) (MAP SND (t:(int#generator)list))`
    ASSUME_TAC THENL
     [ASM_MESON_TAC[COMPARE_GENERATOR_REFL; INT_LT_REFL];
      ALL_TAC] THEN
    CONJ_TAC THEN REPEAT GEN_TAC THENL
     [REWRITE_TAC[PAIR_EQ] THEN STRIP_TAC THENL
       [ASM_SIMP_TAC[] THEN INT_ARITH_TAC;
        SUBGOAL_THEN `MEM (g:generator) (MAP SND
          (t:(int#generator)list))`
        ASSUME_TAC THENL
         [REWRITE_TAC[MEM_MAP; EXISTS_PAIR_THM] THEN ASM_MESON_TAC[];
          ALL_TAC] THEN
        SUBGOAL_THEN `~(g:generator = y)` (fun th ->
          REWRITE_TAC[th]) THENL
         [ASM_MESON_TAC[]; ASM_SIMP_TAC[] THEN INT_ARITH_TAC]];
      REWRITE_TAC[DE_MORGAN_THM] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[] THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `l:(int#generator)list`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[EXTENSION; frag_support; IN_ELIM_THM; IN_SET_OF_LIST] THEN
  X_GEN_TAC `g:generator` THEN
  ASM_CASES_TAC `MEM (g:generator) (MAP SND
    (l:(int#generator)list))` THEN
  ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[MEM_MAP; EXISTS_PAIR_THM]) THEN
  DISCH_THEN(X_CHOOSE_THEN `b:int` (X_CHOOSE_THEN `h:generator`
    STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_SIMP_TAC[] THEN
  UNDISCH_TAC `valid_terms l` THEN
    REWRITE_TAC[valid_terms; GSYM ALL_MEM] THEN
  DISCH_THEN(MP_TAC o SPEC `(b:int,h:generator)` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[FST] THEN
  FIRST_X_ASSUM(fun th -> REWRITE_TAC[MATCH_MP th
    (ASSUME `MEM (b:int,h:generator) l`)]));;

(* two term lists with the same generators in the same order, whose
   coefficients are the values of one function f, are equal *)
let TERMS_EQ_BY_COEFFICIENTS = prove
 (`!l m (f:B->A).
     MAP SND l = MAP SND m /\ (!a g. MEM (a,g) l ==> f g = a) /\
     (!a g. MEM (a,g) m ==> f g = a)
     ==> l = m`,
  LIST_INDUCT_TAC THEN GEN_TAC THEN
  DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `p:A#B` (X_CHOOSE_THEN
    `r:(A#B)list` SUBST1_TAC)) (ISPEC `m:(A#B)list` list_CASES) THEN
  REWRITE_TAC[MAP; NOT_CONS_NIL; MEM; CONS_11] THEN
  MAP_EVERY (fun v -> STRUCT_CASES_TAC
    (ISPEC v PAIR_SURJECTIVE)) [`h:A#B`; `p:A#B`] THEN
  REWRITE_TAC[PAIR_EQ] THEN
  GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `f:B->A` THEN
    ASM_MESON_TAC[]]);;

(* (b) a valid term list is determined by its chain *)
let VALID_TERMS_CHAIN_INJECTIVE = prove
 (`!l m. valid_terms l /\ valid_terms m /\ terms_chain l = terms_chain m
         ==> l = m`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC TERMS_EQ_BY_COEFFICIENTS THEN
  EXISTS_TAC `dest_frag (terms_chain (l:(int#generator)list))` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC STRICTLY_SORTED_UNIQUE THEN
    EXISTS_TAC `compare_generator` THEN
    RULE_ASSUM_TAC(REWRITE_RULE[valid_terms]) THEN
    ASM_REWRITE_TAC[TOTAL_ORDER_COMPARE_GENERATOR] THEN
    REWRITE_TAC[GSYM IN_SET_OF_LIST] THEN
    ASM_MESON_TAC[VALID_TERMS_CHAIN; valid_terms];
    ASM_MESON_TAC[VALID_TERMS_CHAIN];
    ASM_MESON_TAC[VALID_TERMS_CHAIN]]);;

(* the chain of a term list is additive (proved before
   TERMS_CHAIN_PERMUTATION, which uses it) *)
let TERMS_CHAIN_APPEND_ADD = prove
 (`!l m. terms_chain (APPEND l m) = frag_add (terms_chain l)
   (terms_chain m)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[APPEND; terms_chain] THEN
  REWRITE_TAC[FRAG_MODULE `frag_add frag_0 x:generator frag = x`] THEN
  REWRITE_TAC[FRAG_MODULE `frag_add x (frag_add y z):generator frag =
    frag_add (frag_add x y) z`]);;

(* (c) the chain of a term list does not depend on the order, and is
   additive *)
let TERMS_CHAIN_PERMUTATION = prove
 (`!l m. list_permutation l m ==> terms_chain l = terms_chain m`,
  REWRITE_TAC[list_permutation] THEN LIST_INDUCT_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[FILTER; LENGTH] THEN DISCH_TAC THEN
    SUBGOAL_THEN `m:(int#generator)list = []` SUBST1_TAC THENL
     [UNDISCH_TAC `!x:int#generator. 0 = LENGTH (FILTER (\y.
       y = x) m)` THEN
      SPEC_TAC(`m:(int#generator)list`,`m:(int#generator)list`) THEN
      LIST_INDUCT_TAC THEN REWRITE_TAC[NOT_CONS_NIL] THEN
      DISCH_THEN(MP_TAC o SPEC `h:int#generator`) THEN
      REWRITE_TAC[FILTER; LENGTH] THEN ARITH_TAC;
      REFL_TAC];
    ALL_TAC] THEN
  X_GEN_TAC `m:(int#generator)list` THEN DISCH_TAC THEN
  SUBGOAL_THEN `MEM (h:int#generator) m` MP_TAC THENL
   [REWRITE_TAC[MEM_FILTER_LENGTH] THEN
    FIRST_X_ASSUM(fun th -> REWRITE_TAC[GSYM th]) THEN
    REWRITE_TAC[FILTER; LENGTH; NOT_SUC];
    ALL_TAC] THEN
  REWRITE_TAC[MEM_APPEND_DECOMPOSE] THEN
  DISCH_THEN(X_CHOOSE_THEN `m1:(int#generator)list`
    (X_CHOOSE_THEN `m2:(int#generator)list` SUBST_ALL_TAC)) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `APPEND m1 m2:(int#generator)list`) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `x:int#generator` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:int#generator`) THEN
    REWRITE_TAC[FILTER; FILTER_APPEND; LENGTH; LENGTH_APPEND] THEN
    COND_CASES_TAC THEN REWRITE_TAC[LENGTH] THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[terms_chain; TERMS_CHAIN_APPEND_ADD] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[FRAG_MODULE `frag_add x (frag_add y z):generator frag =
    frag_add y (frag_add x z)`]);;

let TERMS_CHAIN_APPEND = prove
 (`!l m. terms_chain (APPEND l m) = frag_add (terms_chain l)
   (terms_chain m)`,
  MATCH_ACCEPT_TAC TERMS_CHAIN_APPEND_ADD);;

(* the operations on combinations: each result lies in C_n, with the
   chain given (Lemma "The operations on combinations") *)
let COMBINATION_ZERO = prove
 (`!m n. combination_in m n (zero_combination n) /\
         chain_of (zero_combination n) = frag_0`,
  REWRITE_TAC[zero_combination; combination_in; chain_of; terms_chain;
    VALID_TERMS_CLAUSES; MEM]);;

let COMBINATION_GENERATOR = prove
 (`!m n g. m n g
           ==> combination_in m n (generator_combination n g) /\
               chain_of (generator_combination n g) = frag_of g`,
  SIMP_TAC[generator_combination; combination_in; chain_of; terms_chain;
    VALID_TERMS_CLAUSES; MEM; MAP; PAIR_EQ; INT_OF_NUM_EQ;
      ARITH_EQ] THEN
  REPEAT STRIP_TAC THEN CONV_TAC FRAG_MODULE);;

(* the facts on the order of generators that the proofs use *)
let COMPARE_GENERATOR_FACTS = prove
 (`(!g h. compare_generator g h = &0 <=> g = h) /\
   (!g h. compare_generator g h > &0 <=> compare_generator h g < &0) /\
   (!g h k. compare_generator g h < &0 /\ compare_generator h k < &0
            ==> compare_generator g k < &0)`,
  MP_TAC(CONJUNCT1 TOTAL_ORDER_COMPARE_GENERATOR) THEN
  REWRITE_TAC[total_order_by] THEN MESON_TAC[]);;

(* the concatenation of valid term lists is valid if the generators of
   the first are below those of the second *)
let VALID_TERMS_APPEND = prove
 (`!l m. valid_terms (APPEND l m) <=>
         valid_terms l /\ valid_terms m /\
         (!g h. MEM g (MAP SND l) /\ MEM h (MAP SND m)
                ==> compare_generator g h < &0)`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[APPEND; VALID_TERMS_CLAUSES; MAP; MEM] THEN
  STRUCT_CASES_TAC(ISPEC `h:int#generator` PAIR_SURJECTIVE) THEN
  ASM_REWRITE_TAC[VALID_TERMS_CLAUSES; MAP; MEM; MAP_APPEND;
    MEM_APPEND] THEN
  MESON_TAC[]);;

(* the loop of add_terms: with an accumulator r (reversed) of terms
   below those of l and m, the result is valid, its chain is the sum,
   and its generators come from r, l and m *)
let ADD_TERMS_LOOP_CORRECT = prove
 (`!l m r.
     valid_terms l /\ valid_terms m /\ valid_terms r /\
     (!g h. MEM g (MAP SND r) /\ (MEM h (MAP SND l)
       \/ MEM h (MAP SND m))
            ==> compare_generator g h < &0)
     ==> valid_terms (add_terms_loop l m (REVERSE r)) /\
         terms_chain (add_terms_loop l m (REVERSE r)) =
         frag_add (terms_chain r)
                  (frag_add (terms_chain l) (terms_chain m)) /\
         (!g. MEM g (MAP SND (add_terms_loop l m (REVERSE r)))
              ==> MEM g (MAP SND r) \/ MEM g (MAP SND l) \/
                  MEM g (MAP SND m))`,
  let rev_tac p =
    SUBGOAL_THEN (subst [p,`p:int#generator`]
      `CONS (p:int#generator) (REVERSE r) =
       REVERSE (APPEND (r:(int#generator)list) [p])`)
    SUBST1_TAC THENL [REWRITE_TAC[REVERSE_APPEND; REVERSE; APPEND];
                      ALL_TAC]
  and fin_tac =
    DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[MAP_APPEND; MEM_APPEND;
      MAP; MEM; TERMS_CHAIN_APPEND_ADD; terms_chain]) THEN
    ASM_REWRITE_TAC[TERMS_CHAIN_APPEND_ADD; terms_chain; MAP; MEM] THEN
    CONJ_TAC THENL [CONV_TAC FRAG_MODULE; ASM_MESON_TAC[]]
  and hyp_tac =
    REWRITE_TAC[VALID_TERMS_APPEND; VALID_TERMS_CLAUSES; MAP_APPEND;
      MEM_APPEND; MAP; MEM] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[COMPARE_GENERATOR_FACTS] in
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN
    REWRITE_TAC[add_terms_loop; list_rev_append; REVERSE_REVERSE;
      TERMS_CHAIN_APPEND_ADD; VALID_TERMS_APPEND; MAP_APPEND;
      MEM_APPEND; MAP; MEM; terms_chain] THEN
    STRIP_TAC THEN
    ASM_REWRITE_TAC[FRAG_MODULE `frag_add frag_0 x:generator frag = x`;
      FRAG_MODULE `frag_add x frag_0:generator frag = x`] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(LABEL_TAC "outer") THEN
  MP_TAC(ISPEC `h:int#generator` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:int` (X_CHOOSE_THEN `g:generator`
    SUBST1_TAC)) THEN
  LIST_INDUCT_TAC THENL
   [GEN_TAC THEN
    REWRITE_TAC[add_terms_loop; list_rev_append; REVERSE_REVERSE;
      TERMS_CHAIN_APPEND_ADD; VALID_TERMS_APPEND; MAP_APPEND;
      MEM_APPEND; MAP; MEM; terms_chain] THEN
    STRIP_TAC THEN
    ASM_REWRITE_TAC[FRAG_MODULE `frag_add frag_0 x:generator frag = x`;
      FRAG_MODULE `frag_add x frag_0:generator frag = x`] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(LABEL_TAC "inner") THEN
  MP_TAC(ISPEC `h:int#generator` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `b:int` (X_CHOOSE_THEN `k:generator`
    SUBST1_TAC)) THEN
  X_GEN_TAC `r:(int#generator)list` THEN
  REWRITE_TAC[add_terms_loop] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[MAP; MEM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `~(a = &0) /\ (!h. MEM h (MAP SND t)
     ==> compare_generator g h < &0) /\
    valid_terms t /\
    ~(b = &0) /\ (!h. MEM h (MAP SND t')
      ==> compare_generator k h < &0) /\
    valid_terms t'`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[VALID_TERMS_CLAUSES];
    ALL_TAC] THEN
  ASM_CASES_TAC `compare_generator g k < &0` THEN
    ASM_REWRITE_TAC[] THENL
   [rev_tac `((a:int),(g:generator))` THEN
    USE_THEN "outer" (MP_TAC o SPECL [`CONS ((b:int),(k:generator)) t'`;
      `APPEND r [(a:int),(g:generator)]`]) THEN
    ANTS_TAC THENL [hyp_tac; fin_tac];
    ALL_TAC] THEN
  ASM_CASES_TAC `compare_generator g k > &0` THEN
    ASM_REWRITE_TAC[] THENL
   [rev_tac `((b:int),(k:generator))` THEN
    USE_THEN "inner" (MP_TAC o SPEC `APPEND r [(b:int),
      (k:generator)]`) THEN
    ANTS_TAC THENL [hyp_tac; fin_tac];
    ALL_TAC] THEN
  SUBGOAL_THEN `k:generator = g` SUBST_ALL_TAC THENL
   [MP_TAC(SPECL [`g:generator`; `k:generator`]
      (CONJUNCT1 COMPARE_GENERATOR_FACTS)) THEN
    ASM_MESON_TAC[INT_ARITH `~(x < &0) /\ ~(x > &0) ==> x = &0:int`];
    ALL_TAC] THEN
  REWRITE_TAC[add_int] THEN
  ASM_CASES_TAC `a + b = &0` THEN ASM_REWRITE_TAC[] THENL
   [USE_THEN "outer" (MP_TAC o SPECL [`t':(int#generator)list`;
      `r:(int#generator)list`]) THEN
    ANTS_TAC THENL [hyp_tac; ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP (INT_ARITH
      `a + b = &0 ==> b = --a:int`)) THEN
    fin_tac;
    rev_tac `((a + b:int),(g:generator))` THEN
    USE_THEN "outer" (MP_TAC o SPECL [`t':(int#generator)list`;
      `APPEND r [(a + b:int),(g:generator)]`]) THEN
    ANTS_TAC THENL [hyp_tac; fin_tac]]);;

(* the cases of a combination x, as Cmbn n l with the names given *)
let COMBINATION_CASES_TAC x n l =
  MP_TAC(SPEC x (cases "combination")) THEN
  DISCH_THEN(X_CHOOSE_THEN n (X_CHOOSE_THEN l SUBST1_TAC));;

let COMBINATION_ADD = prove
 (`!m n x y. combination_in m n x /\ combination_in m n y
             ==> combination_in m n (add_combinations x y) /\
                 chain_of (add_combinations x y) =
                 frag_add (chain_of x) (chain_of y)`,
  REPEAT GEN_TAC THEN
  COMBINATION_CASES_TAC `x:combination` `p:int`
    `l:(int#generator)list` THEN
  COMBINATION_CASES_TAC `y:combination` `q:int`
    `k:(int#generator)list` THEN
  REWRITE_TAC[combination_in; add_combinations; chain_of;
    add_terms] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`l:(int#generator)list`; `k:(int#generator)list`;
    `[]:(int#generator)list`] ADD_TERMS_LOOP_CORRECT) THEN
  ASM_REWRITE_TAC[REVERSE; VALID_TERMS_CLAUSES; MAP; MEM; terms_chain;
    FRAG_MODULE `frag_add frag_0 x:generator frag = x`] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`c:int`; `g:generator`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `g:generator`) THEN
  REWRITE_TAC[MEM_MAP; EXISTS_PAIR_THM] THEN ASM_MESON_TAC[]);;

(* scale_terms multiplies each coefficient *)
let SCALE_TERMS_MAP = prove
 (`!c l. scale_terms c l =
         if c = &0 then [] else MAP (\(a,g). (c * a,g)) l`,
  REWRITE_TAC[scale_terms; list_rev_map; REVERSE_REVERSE;
    multiply_int]);;

(* the chain of scale_terms c l is c times the chain of l *)
let SCALE_TERMS_CHAIN = prove
 (`!c l. terms_chain (scale_terms c l) = frag_cmul c (terms_chain l)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SCALE_TERMS_MAP] THEN
  COND_CASES_TAC THEN
  ASM_REWRITE_TAC[terms_chain;
    FRAG_MODULE `frag_cmul (&0) x:generator frag = frag_0`] THEN
  SPEC_TAC(`l:(int#generator)list`,`l:(int#generator)list`) THEN
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[MAP; terms_chain;
    FRAG_MODULE `frag_cmul c frag_0:generator frag = frag_0`] THEN
  STRUCT_CASES_TAC(ISPEC `h:int#generator` PAIR_SURJECTIVE) THEN
  REWRITE_TAC[] THEN CONV_TAC FRAG_MODULE);;

(* scale_terms keeps valid term lists valid, and keeps or removes their
   generators *)
let SCALE_TERMS_VALID = prove
 (`!c l. valid_terms l
         ==> valid_terms (scale_terms c l) /\
             (!a g. MEM (a,g) (scale_terms c l) ==> ?b. MEM (b,g) l)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SCALE_TERMS_MAP] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[VALID_TERMS_CLAUSES; MEM] THEN
  SPEC_TAC(`l:(int#generator)list`,`l:(int#generator)list`) THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[MAP; MEM] THEN
  STRUCT_CASES_TAC(ISPEC `h:int#generator` PAIR_SURJECTIVE) THEN
  REWRITE_TAC[VALID_TERMS_CLAUSES] THEN
  SUBGOAL_THEN `!l. MAP SND (MAP (\(a,g). (c * a,g:generator)) l) =
                    MAP SND l`
    (fun th -> REWRITE_TAC[th]) THENL
   [LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[MAP] THEN
    STRUCT_CASES_TAC(ISPEC `h:int#generator` PAIR_SURJECTIVE) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[INT_ENTIRE; PAIR_EQ] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

let COMBINATION_SCALE = prove
 (`!m n c x. combination_in m n x
             ==> combination_in m n (scale_combination c x) /\
                 chain_of (scale_combination c x) =
                 frag_cmul c (chain_of x)`,
  REPEAT GEN_TAC THEN
  COMBINATION_CASES_TAC `x:combination` `p:int`
    `l:(int#generator)list` THEN
  REWRITE_TAC[combination_in; scale_combination; chain_of;
    SCALE_TERMS_CHAIN] THEN
  MESON_TAC[SCALE_TERMS_VALID]);;

let COMBINATION_NEGATE = prove
 (`!m n x. combination_in m n x
           ==> combination_in m n (negate_combination x) /\
               chain_of (negate_combination x) = frag_neg (chain_of x)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
    REWRITE_TAC[negate_combination] THEN
  MP_TAC(SPECL [`m:int->generator->bool`; `n:int`; `-- &1:int`;
    `x:combination`] COMBINATION_SCALE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC FRAG_MODULE);;

let COMBINATION_SUBTRACT = prove
 (`!m n x y. combination_in m n x /\ combination_in m n y
             ==> combination_in m n (subtract_combinations x y) /\
                 chain_of (subtract_combinations x y) =
                 frag_sub (chain_of x) (chain_of y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[subtract_combinations] THEN
  MP_TAC(SPECL [`m:int->generator->bool`; `n:int`; `y:combination`]
    COMBINATION_NEGATE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`m:int->generator->bool`; `n:int`; `x:combination`;
    `negate_combination y`] COMBINATION_ADD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC FRAG_MODULE);;

(* the loop of merge_sorted_terms on a nonempty list sorted by
   generators: with an accumulator r (reversed) of terms below those of
   the list, the result is valid, its chain is the sum, and its
   generators come from r and the list *)
let MERGE_SORTED_TERMS_LOOP_CONS = prove
 (`!l p r.
     sorted_by compare_generator (MAP SND (CONS p l))
       /\ valid_terms r /\
     (!g h. MEM g (MAP SND r) /\ MEM h (MAP SND (CONS p l))
            ==> compare_generator g h < &0)
     ==> valid_terms (merge_sorted_terms_loop (CONS p l) (REVERSE r)) /\
         terms_chain (merge_sorted_terms_loop (CONS p l) (REVERSE r)) =
         frag_add (terms_chain r) (terms_chain (CONS p l)) /\
         (!g. MEM g (MAP SND (merge_sorted_terms_loop (CONS p l)
                                (REVERSE r)))
              ==> MEM g (MAP SND r) \/ MEM g (MAP SND (CONS p l)))`,
  let rev_tac p =
    SUBGOAL_THEN (subst [p,`p:int#generator`]
      `CONS (p:int#generator) (REVERSE r) =
       REVERSE (APPEND (r:(int#generator)list) [p])`)
    SUBST1_TAC THENL [REWRITE_TAC[REVERSE_APPEND; REVERSE; APPEND];
                      ALL_TAC]
  and fin_tac =
    DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[MAP_APPEND; MEM_APPEND;
      MAP; MEM; TERMS_CHAIN_APPEND_ADD; terms_chain; add_int]) THEN
    ASM_REWRITE_TAC[TERMS_CHAIN_APPEND_ADD; terms_chain; MAP; MEM;
      add_int] THEN
    REPEAT CONJ_TAC THEN TRY(CONV_TAC FRAG_MODULE) THEN
    ASM_MESON_TAC[] in
  LIST_INDUCT_TAC THEN GEN_TAC THEN
  MP_TAC(ISPEC `p:int#generator` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:int` (X_CHOOSE_THEN `g:generator`
    SUBST1_TAC)) THEN
  X_GEN_TAC `r:(int#generator)list` THEN
  REWRITE_TAC[merge_sorted_terms_loop; MAP; MEM] THENL
   [STRIP_TAC THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[merge_sorted_terms_loop; REVERSE_REVERSE] THENL
     [REWRITE_TAC[terms_chain] THEN REPEAT CONJ_TAC THEN
      TRY(CONV_TAC FRAG_MODULE) THEN MESON_TAC[];
      rev_tac `((a:int),(g:generator))` THEN
      REWRITE_TAC[REVERSE_REVERSE; VALID_TERMS_APPEND;
        VALID_TERMS_CLAUSES; MAP_APPEND; MEM_APPEND; MAP; MEM;
        TERMS_CHAIN_APPEND_ADD; terms_chain] THEN
      ASM_SIMP_TAC[] THEN CONJ_TAC THENL
       [ASM_MESON_TAC[]; CONV_TAC FRAG_MODULE]];
    ALL_TAC] THEN
  MP_TAC(ISPEC `h:int#generator` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `b:int` (X_CHOOSE_THEN `k:generator`
    SUBST1_TAC)) THEN
  REWRITE_TAC[merge_sorted_terms_loop; MAP; MEM; EQUAL_DATA] THEN
  STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[NOT_CONS_NIL; HD] (ONCE_REWRITE_RULE
    [SORTED_BY_CLAUSES] (ASSUME `sorted_by compare_generator
      (CONS g (CONS k (MAP SND (t:(int#generator)list))))`))) THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `g:generator = k` THEN ASM_REWRITE_TAC[] THENL
   [FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`(add_int a b,g:generator)`;
      `r:(int#generator)list`] o check (is_forall o concl)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[MAP; MEM] THEN ASM_MESON_TAC[]; fin_tac];
    ALL_TAC] THEN
  ASM_CASES_TAC `a = &0` THEN ASM_REWRITE_TAC[] THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`(b:int,k:generator)`;
      `r:(int#generator)list`] o check (is_forall o concl)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[MAP; MEM] THEN ASM_MESON_TAC[]; fin_tac];
    ALL_TAC] THEN
  rev_tac `((a:int),(g:generator))` THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`(b:int,k:generator)`;
    `APPEND r [(a:int),
      (g:generator)]`] o check (is_forall o concl)) THEN
  ANTS_TAC THENL [ALL_TAC; fin_tac] THEN
  ASM_REWRITE_TAC[MAP; MEM; VALID_TERMS_APPEND; VALID_TERMS_CLAUSES;
    MAP_APPEND; MEM_APPEND] THEN
  SUBGOAL_THEN `compare_generator g k < &0` ASSUME_TAC THENL
   [ASM_MESON_TAC[INT_LE_LT; COMPARE_GENERATOR_FACTS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`compare_generator`; `k:generator`;
    `MAP SND (t:(int#generator)list)`] SORTED_BY_MEM) THEN
  ASM_SIMP_TAC[TOTAL_ORDER_IMP_PREORDER;
    TOTAL_ORDER_COMPARE_GENERATOR] THEN
  DISCH_TAC THEN ASM_MESON_TAC[INT_LE_LT; COMPARE_GENERATOR_FACTS]);;

(* comparing terms by their generators is a total preorder *)
let TOTAL_PREORDER_TERMS_BY_GENERATOR = prove
 (`total_preorder_by (\(a:int,g) (b:int,h). compare_generator g h)`,
  MP_TAC(MATCH_MP TOTAL_ORDER_IMP_PREORDER
    (CONJUNCT1 TOTAL_ORDER_COMPARE_GENERATOR)) THEN
  REWRITE_TAC[total_preorder_by; FORALL_PAIR_THM] THEN MESON_TAC[]);;

(* a term list sorted by generators has its generators sorted *)
let SORTED_TERMS_BY_GENERATOR = prove
 (`!l. sorted_by (\(a:int,g) (b:int,h). compare_generator g h) l
       ==> sorted_by compare_generator (MAP SND l)`,
  GEN_TAC THEN
  SUBGOAL_THEN `!x y. (\(a:int,g) (b:int,
    h). compare_generator g h) x y =
                      compare_generator (SND x) (SND y)`
    ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM]; ALL_TAC] THEN
  ASM_REWRITE_TAC[sorted_by; LENGTH_MAP] THEN
  DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `i < LENGTH (l:(int#generator)list)` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ASM_SIMP_TAC[EL_MAP]]);;

(* normalize_terms gives a valid term list with the same chain *)
let NORMALIZE_TERMS = prove
 (`!l. valid_terms (normalize_terms l) /\
       terms_chain (normalize_terms l) = terms_chain l /\
       (!a g. MEM (a,g) (normalize_terms l) ==> ?b. MEM (b,g) l)`,
  GEN_TAC THEN REWRITE_TAC[normalize_terms; merge_sorted_terms] THEN
  MP_TAC(ISPECL [`\(a:int,g) (b:int,h). compare_generator g h`;
    `l:(int#generator)list`] LIST_STABLE_SORT) THEN
  REWRITE_TAC[TOTAL_PREORDER_TERMS_BY_GENERATOR] THEN
  SPEC_TAC(`list_stable_sort (\(a:int,g) (b:int,
    h). compare_generator g h)
    (l:(int#generator)list)`,`s:(int#generator)list`) THEN
  GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP TERMS_CHAIN_PERMUTATION) THEN
  SUBGOAL_THEN `!a g. MEM (a,g) s ==> MEM (a,g) (l:(int#generator)list)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `list_permutation s (l:(int#generator)list)` THEN
    SIMP_TAC[list_permutation; MEM_FILTER_LENGTH];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP SORTED_TERMS_BY_GENERATOR) THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN `p:int#generator`
    (X_CHOOSE_THEN `t:(int#generator)list` SUBST_ALL_TAC))
    (ISPEC `s:(int#generator)list` list_CASES) THEN
  REWRITE_TAC[merge_sorted_terms_loop; REVERSE; VALID_TERMS_CLAUSES;
    MEM; terms_chain] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`t:(int#generator)list`; `p:int#generator`;
    `[]:(int#generator)list`] MERGE_SORTED_TERMS_LOOP_CONS) THEN
  ASM_REWRITE_TAC[REVERSE; VALID_TERMS_CLAUSES; MAP; MEM; terms_chain;
    FRAG_MODULE `frag_add frag_0 x:generator frag = x`] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`c:int`; `g:generator`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `g:generator`) THEN
  REWRITE_TAC[MEM_MAP; EXISTS_PAIR_THM] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  STRIP_TAC THENL
   [EXISTS_TAC `FST(p:int#generator)` THEN
     FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[MEM; PAIR];
    ASM_MESON_TAC[MEM]]);;

let COMBINATION_OF_TERMS = prove
 (`!m n l. (!a g. MEM (a,g) l ==> m n g)
           ==> combination_in m n (combination_of_terms n l) /\
               chain_of (combination_of_terms n l) = terms_chain l`,
  REWRITE_TAC[combination_of_terms; combination_in; chain_of] THEN
  MESON_TAC[NORMALIZE_TERMS]);;

(* the chain of a combination is the chain of its terms *)
let CHAIN_OF_TERMS = prove
 (`!x. chain_of x = terms_chain (combination_terms x)`,
  GEN_TAC THEN
  COMBINATION_CASES_TAC `x:combination` `p:int`
    `l:(int#generator)list` THEN
  REWRITE_TAC[chain_of; combination_terms]);;

let COMBINATION_SUM = prove
 (`!m n xs. ALL (combination_in m n) xs
            ==> combination_in m n (sum_combinations n xs) /\
                chain_of (sum_combinations n xs) =
                ITLIST (\x c. frag_add (chain_of x) c) xs frag_0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[sum_combinations; GSYM combination_of_terms] THEN
  SUBGOAL_THEN
   `(!a g. MEM (a,g) (list_concat_map combination_terms xs)
           ==> (m:int->generator->bool) n g) /\
    terms_chain (list_concat_map combination_terms xs) =
    ITLIST (\x c. frag_add (chain_of x) c) xs frag_0`
  (fun th -> MESON_TAC[th; COMBINATION_OF_TERMS]) THEN
  UNDISCH_TAC `ALL (combination_in (m:int->generator->bool) n) xs` THEN
  SPEC_TAC(`xs:combination list`,`xs:combination list`) THEN
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[ALL; list_concat_map; MEM; ITLIST; terms_chain] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[MEM_APPEND; TERMS_CHAIN_APPEND;
    GSYM CHAIN_OF_TERMS] THEN
  UNDISCH_TAC `combination_in (m:int->generator->bool) n h` THEN
  COMBINATION_CASES_TAC `h:combination` `p:int`
    `l:(int#generator)list` THEN
  REWRITE_TAC[combination_in; combination_terms] THEN ASM_MESON_TAC[]);;

(* the first element that satisfies P, if there is one *)
let LIST_FIND_OPT = prove
 (`!(P:A->bool) l.
     (list_find_opt P l = NONE ==> !x. MEM x l ==> ~P x) /\
     (!x. list_find_opt P l = SOME x ==> MEM x l /\ P x)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[list_find_opt; MEM; distinctness "option"] THEN
  COND_CASES_TAC THEN
  ASM_REWRITE_TAC[distinctness "option"; injectivity "option"] THEN
  ASM_MESON_TAC[]);;

(* the coefficient of a generator, and the test for zero *)
let COMBINATION_COEFFICIENT = prove
 (`!m n x g. combination_in m n x
             ==> coefficient x g = dest_frag (chain_of x) g`,
  REPEAT GEN_TAC THEN
  COMBINATION_CASES_TAC `x:combination` `p:int`
    `l:(int#generator)list` THEN
  REWRITE_TAC[combination_in; coefficient; chain_of] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\(a:int,h:generator). equal_generator g h`;
    `l:(int#generator)list`] LIST_FIND_OPT) THEN
  STRUCT_CASES_TAC(ISPEC
    `list_find_opt (\(a:int,h:generator). equal_generator g h) l`
    (cases "option")) THEN
  REWRITE_TAC[distinctness "option"; injectivity "option"] THENL
   [REWRITE_TAC[FORALL_PAIR_THM; EQUAL_DATA] THEN STRIP_TAC THEN
    CONV_TAC SYM_CONV THEN
    MP_TAC(SPEC `l:(int#generator)list` VALID_TERMS_CHAIN) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[MEM_MAP; EXISTS_PAIR_THM] THEN ASM_MESON_TAC[];
    STRUCT_CASES_TAC(ISPEC `a:int#generator` PAIR_SURJECTIVE) THEN
    REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `(x:int,y:generator)`) THEN
    REWRITE_TAC[EQUAL_DATA] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
    MP_TAC(SPEC `l:(int#generator)list` VALID_TERMS_CHAIN) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let COMBINATION_IS_ZERO = prove
 (`!m n x. combination_in m n x
           ==> (combination_is_zero x <=> chain_of x = frag_0)`,
  REPEAT GEN_TAC THEN
  COMBINATION_CASES_TAC `x:combination` `p:int`
    `l:(int#generator)list` THEN
  REWRITE_TAC[combination_in; combination_is_zero; chain_of] THEN
  STRIP_TAC THEN EQ_TAC THEN SIMP_TAC[terms_chain] THEN
  UNDISCH_TAC `valid_terms l` THEN
  DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `q:int#generator`
    (X_CHOOSE_THEN `t:(int#generator)list` SUBST1_TAC))
    (ISPEC `l:(int#generator)list` list_CASES) THEN
  REWRITE_TAC[NOT_CONS_NIL] THEN
  STRUCT_CASES_TAC(ISPEC `q:int#generator` PAIR_SURJECTIVE) THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `CONS (x:int,y:generator) t` VALID_TERMS_CHAIN) THEN
  ASM_REWRITE_TAC[DEST_FRAG_0; MEM] THEN
  DISCH_THEN(MP_TAC o SPECL [`x:int`; `y:generator`] o CONJUNCT2) THEN
  REWRITE_TAC[] THEN ASM_MESON_TAC[VALID_TERMS_CLAUSES]);;

(* the generators of a combination in C_n are in C_n, and a combination
   in C_n of m is in C_n of a larger predicate *)
let COMBINATION_IN_MONO = prove
 (`!m m' n x. combination_in m n x /\ (!g. m n g ==> m' n g)
              ==> combination_in m' n x`,
  REPEAT GEN_TAC THEN
  COMBINATION_CASES_TAC `x:combination` `p:int`
    `l:(int#generator)list` THEN
  REWRITE_TAC[combination_in] THEN MESON_TAC[]);;

let COMBINATION_DEGREE = prove
 (`!m n x. combination_in m n x ==> combination_degree x = n`,
  REPEAT GEN_TAC THEN
  COMBINATION_CASES_TAC `x:combination` `p:int`
    `l:(int#generator)list` THEN
  SIMP_TAC[combination_in; combination_degree]);;

(* the chain of a combination in C_n has support in C_n *)
let COMBINATION_SUPPORT = prove
 (`!m n x. combination_in m n x
   ==> frag_support (chain_of x) SUBSET m n`,
  REPEAT GEN_TAC THEN
  COMBINATION_CASES_TAC `x:combination` `p:int`
    `l:(int#generator)list` THEN
  REWRITE_TAC[combination_in; chain_of] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[VALID_TERMS_CHAIN] THEN
  REWRITE_TAC[SUBSET; IN_SET_OF_LIST; MEM_MAP; EXISTS_PAIR_THM] THEN
  REWRITE_TAC[IN] THEN ASM_MESON_TAC[]);;

(* a chain with support in C_n is the chain of a combination in C_n *)
let CHAIN_OF_SURJECTIVE = prove
 (`!m n c. frag_support c SUBSET m n
           ==> ?x. combination_in m n x /\ chain_of x = c`,
  GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC FRAG_INDUCTION THEN
  REPEAT CONJ_TAC THENL
   [MESON_TAC[COMBINATION_ZERO];
    REWRITE_TAC[IN] THEN MESON_TAC[COMBINATION_GENERATOR];
    MESON_TAC[COMBINATION_SUBTRACT]]);;

(* the generators of scale_terms a l are generators of l *)
let MEM_SCALE_TERMS = prove
 (`!a l b (h:generator). MEM (b,h) (scale_terms a l)
   ==> ?c. MEM (c,h) l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SCALE_TERMS_MAP] THEN
  COND_CASES_TAC THEN REWRITE_TAC[MEM; MEM_MAP; EXISTS_PAIR_THM] THEN
  REWRITE_TAC[PAIR_EQ] THEN MESON_TAC[]);;

(* the terms of the linear extension: their chain is the linear
   extension of the chains, and their generators are those of the
   values *)
let LINEAR_EXTENSION_TERMS = prove
 (`!(f:int->generator->combination) n l.
     terms_chain (list_concat_map
       (\(a,g). scale_terms a (combination_terms (f n g))) l) =
     frag_extend (\g. chain_of (f n g)) (terms_chain l) /\
     (!b h. MEM (b,h) (list_concat_map
              (\(a,g). scale_terms a (combination_terms (f n g))) l)
            ==> ?a g c. MEM (a,g) l /\
                        MEM (c,h) (combination_terms (f n g)))`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[list_concat_map; terms_chain; FRAG_EXTEND_0; MEM] THEN
  STRUCT_CASES_TAC(ISPEC `h:int#generator` PAIR_SURJECTIVE) THEN
  ASM_REWRITE_TAC[TERMS_CHAIN_APPEND; SCALE_TERMS_CHAIN;
    FRAG_EXTEND_ADD;
    FRAG_EXTEND_CMUL; FRAG_EXTEND_OF; terms_chain; GSYM CHAIN_OF_TERMS;
    MEM_APPEND] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o MATCH_MP MEM_SCALE_TERMS) THEN MESON_TAC[];
    ASM_MESON_TAC[]]);;

(* Lemma "Linear extension" *)
let LINEAR_EXTENSION = prove
 (`!m m' k f n x.
     combination_in m n x /\
     (!g. m n g ==> combination_in m' (n + k) (f n g))
     ==> combination_in m' (n + k) (linear_extension k f x) /\
         chain_of (linear_extension k f x) =
         frag_extend (\g. chain_of (f n g)) (chain_of x)`,
  REPEAT GEN_TAC THEN
  COMBINATION_CASES_TAC `x:combination` `p:int`
    `l:(int#generator)list` THEN
  REWRITE_TAC[combination_in; linear_extension; chain_of] THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  ASM_CASES_TAC `l:(int#generator)list = []` THENL
   [ASM_REWRITE_TAC[combination_in; chain_of; terms_chain;
     FRAG_EXTEND_0;
      VALID_TERMS_CLAUSES; MEM];
    ASM_REWRITE_TAC[]] THEN
  COND_CASES_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    SPEC_TAC(`SND (HD (l:(int#generator)list))`,`g:generator`) THEN
    GEN_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
    REWRITE_TAC[terms_chain; FRAG_MODULE
      `frag_add (frag_cmul (&1) x) frag_0:generator frag = x`;
      FRAG_EXTEND_OF] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    EXISTS_TAC `&1:int` THEN REWRITE_TAC[MEM];
    ALL_TAC] THEN
  REWRITE_TAC[combination_in; chain_of] THEN
  MP_TAC(ISPECL [`f:int->generator->combination`; `n:int`;
    `l:(int#generator)list`] LINEAR_EXTENSION_TERMS) THEN
  STRIP_TAC THEN
  MP_TAC(ISPEC `list_concat_map
     (\(a,g). scale_terms a (combination_terms
        ((f:int->generator->combination) n g)))
     (l:(int#generator)list)` NORMALIZE_TERMS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`c:int`; `h:generator`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `?a g d. MEM (a,g) (l:(int#generator)list) /\
     MEM (d:int,h:generator)
       (combination_terms ((f:int->generator->combination) n g))`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `combination_in m' (n + k)
    ((f:int->generator->combination) n (g:generator))`
  MP_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `MEM (d:int,h:generator)
    (combination_terms ((f:int->generator->combination) n g))` THEN
  COMBINATION_CASES_TAC `(f:int->generator->combination) n g`
    `q:int` `r:(int#generator)list` THEN
  REWRITE_TAC[combination_terms; combination_in] THEN MESON_TAC[]);;
