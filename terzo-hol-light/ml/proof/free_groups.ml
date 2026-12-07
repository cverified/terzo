(* ========================================================================= *)
(* The free groups of reduced words (blueprint, section "M8", subsection    *)
(* "Reduced words"): reduce_word as a stack, the group of the reduced       *)
(* words, and the homomorphisms of words given on the letters.              *)
(*                                                                           *)
(* A word is a list of pairs (x,e) of a letter x (an abstract simplex) and  *)
(* an integer exponent e.  A stack is the reverse of a reduced word; as     *)
(* reduced_word does not depend on the direction of the list               *)
(* (REDUCED_WORD_REVERSE), a stack is a list s with reduced_word s.         *)
(* push_letter s (x,e) is written s <| (x,e) in the blueprint, and          *)
(* list_fold_left push_letter s l is s <| l.                                *)
(* ========================================================================= *)

needs "proof/eilenberg_maclane_spaces.ml";;
needs "port/loop_groups.ml";;

type_invention_error := true;;
prioritize_int ();;

(* ------------------------------------------------------------------------- *)
(* Definitions.                                                              *)
(* ------------------------------------------------------------------------- *)

(* a reduced word: its exponents are not 0 and neighbouring letters
   differ *)
let reduced_word = new_definition
  `reduced_word (l:(abstract_simplex#int)list) <=>
     ALL (\(x,e). ~(e = &0)) l /\ word_is_reduced l`;;

(* r . r' = reduce_word (r @ r'), the product of loop_group *)
let word_product = new_definition
  `word_product (r:(abstract_simplex#int)list) r' =
     reduce_word (APPEND r r')`;;

(* r^-1: the reverse of r with the exponents negated, the inverse of
   loop_group *)
let word_inverse = new_definition
  `word_inverse (r:(abstract_simplex#int)list) =
     list_rev_map (\(y,e). (y,negate_int e)) r`;;

(* the power r^e: r^0 = [], r^(e+1) = r . r^e, and r^(-e) = (r^-1)^e for
   e >= 0 *)
let word_power = new_definition
  `word_power (r:(abstract_simplex#int)list) e =
     if &0 <= e then ITER (num_of_int e) (word_product r) []
     else ITER (num_of_int (--e)) (word_product (word_inverse r)) []`;;

(* running text before Lemma wordhom, bp-m8.tex: phi is
   multiplicative on the set P of letters, with the values gamma:
   for every letter x of P, gamma x is a reduced word with
   reduce_word (phi (x,e)) = (gamma x)^e for e <> 0 *)
let word_multiplicative = new_definition
  `word_multiplicative P
     (phi:abstract_simplex#int->(abstract_simplex#int)list) gamma <=>
     !x. P x
         ==> reduced_word (gamma x) /\
             !e. ~(e = &0)
                 ==> reduce_word (phi (x,e)) = word_power (gamma x) e`;;

(* running text before Lemma wordhom: the extension Phi(l) =
   reduce_word (concat_map phi l) of phi *)
let word_extend = new_definition
  `word_extend (phi:abstract_simplex#int->(abstract_simplex#int)list)
    l =
     reduce_word (list_concat_map phi l)`;;

(* ------------------------------------------------------------------------- *)
(* Facts of the running text.                                                *)
(* ------------------------------------------------------------------------- *)

(* running text before Lemma freegroup, bp-m8.tex: equal_letter is
   equality *)
let EQUAL_LETTER = prove
 (`!a b. equal_letter a b <=> a = b`,
  REWRITE_TAC[equal_letter; EQUAL_DATA]);;

(* ========================================================================= *)
(* Proofs of the lemmas of proof/free_groups.ml, each after its helpers.    *)
(* ========================================================================= *)

(* push_letter by cases, with equal_letter as equality *)
let PUSH_LETTER_CLAUSES = prove
 (`(!s x. push_letter s (x,&0) = s) /\
   (!x e. push_letter [] (x,e) = if e = &0 then [] else [(x,e)]) /\
   (!y f s x e.
      push_letter (CONS (y,f) s) (x,e) =
      if e = &0 then CONS (y,f) s
      else if x = y then (if e + f = &0 then s else CONS (y,e + f) s)
      else CONS (x,e) (CONS (y,f) s))`,
  REWRITE_TAC[push_letter; EQUAL_LETTER; add_int; LET_DEF;
    LET_END_DEF] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[]);;

(* reduced_word of a list with a head *)
let REDUCED_WORD_CONS = prove
 (`(reduced_word [] <=> T) /\
   (!x e l. reduced_word (CONS (x,e) l) <=>
            ~(e = &0) /\ reduced_word l /\
            (l = [] \/ ~(FST (HD l) = x)))`,
  REWRITE_TAC[reduced_word; ALL; word_is_reduced] THEN
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `l:(abstract_simplex#int)list` list_CASES) THEN
  REWRITE_TAC[ALL; word_is_reduced; NOT_CONS_NIL; HD] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  REWRITE_TAC[EQUAL_LETTER] THEN
  STRUCT_CASES_TAC(ISPEC `h:abstract_simplex#int` PAIR_SURJECTIVE) THEN
  REWRITE_TAC[FST] THEN CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
  (* a tautology up to the symmetry of x = x' (MESON took 3.6 s) *)
  MP_TAC(ISPECL [`x:abstract_simplex`; `x':abstract_simplex`]
    EQ_SYM_EQ) THEN CONV_TAC TAUT);;

(* reduced_word of a concatenation *)
let REDUCED_WORD_APPEND = prove
 (`!l m. reduced_word (APPEND l m) <=>
         reduced_word l /\ reduced_word m /\
         (l = [] \/ m = [] \/ ~(FST (LAST l) = FST (HD m)))`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[APPEND; REDUCED_WORD_CONS] THEN
  STRUCT_CASES_TAC(ISPEC `h:abstract_simplex#int` PAIR_SURJECTIVE) THEN
  REWRITE_TAC[REDUCED_WORD_CONS; NOT_CONS_NIL; LAST] THEN
  GEN_TAC THEN ASM_REWRITE_TAC[APPEND_EQ_NIL] THEN
  ASM_CASES_TAC `t:(abstract_simplex#int)list = []` THEN
  ASM_REWRITE_TAC[APPEND; REDUCED_WORD_CONS; FST] THEN
  ASM_SIMP_TAC[HD_APPEND] THEN MESON_TAC[]);;

(* the reverse of a list is empty exactly when the list is *)
let REVERSE_EQ_NIL_LIST = prove
 (`!l:A list. REVERSE l = [] <=> l = []`,
  MESON_TAC[LENGTH_REVERSE; LENGTH_EQ_NIL]);;

(* running text before Lemma freegroup, bp-m8.tex: a word is reduced
   exactly when its reverse is: so a stack, the
   reverse of a reduced word, is a reduced word *)
let REDUCED_WORD_REVERSE = prove
 (`!l:(abstract_simplex#int)list.
     reduced_word (REVERSE l) <=> reduced_word l`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[REVERSE] THEN
  STRUCT_CASES_TAC(ISPEC `h:abstract_simplex#int` PAIR_SURJECTIVE) THEN
  ASM_REWRITE_TAC[REDUCED_WORD_APPEND; REDUCED_WORD_CONS; NOT_CONS_NIL;
    HD; FST; REVERSE_EQ_NIL_LIST] THEN
  ASM_CASES_TAC `t:(abstract_simplex#int)list = []` THEN
  ASM_SIMP_TAC[LAST_REVERSE] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Lemma "The group of the reduced words".                                   *)
(* ------------------------------------------------------------------------- *)

(* Lemma freegroup (a), bp-m8.tex: pushing a pair on a stack gives a
   stack, each of whose pairs is a pair of the old stack or has the
   pushed letter *)
let PUSH_LETTER_STACK = prove
 (`!s x e.
     reduced_word s
     ==> reduced_word (push_letter s (x,e)) /\
         (!y f. MEM (y,f) (push_letter s (x,e))
                ==> MEM (y,f) s \/ y = x)`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[PUSH_LETTER_CLAUSES] THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[MEM; REDUCED_WORD_CONS; PAIR_EQ] THEN MESON_TAC[];
    ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `h:abstract_simplex#int` PAIR_SURJECTIVE) THEN
  REWRITE_TAC[PUSH_LETTER_CLAUSES] THEN
  REPEAT COND_CASES_TAC THEN
  ASM_REWRITE_TAC[REDUCED_WORD_CONS; MEM; PAIR_EQ; HD; FST;
    NOT_CONS_NIL] THEN
  MESON_TAC[]);;

(* pushing a word on a stack gives a stack, whose letters are letters of
   the stack or of the word *)
let FOLD_PUSH_STACK = prove
 (`!l s. reduced_word s
         ==> reduced_word (list_fold_left push_letter s l) /\
             (!y f. MEM (y,f) (list_fold_left push_letter s l)
                    ==> (?g. MEM (y,g) s) \/ (?g. MEM (y,g) l))`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[list_fold_left; MEM] THENL
   [MESON_TAC[]; ALL_TAC] THEN
  SPEC_TAC(`h:abstract_simplex#int`,`h:abstract_simplex#int`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:abstract_simplex`; `b:int`] THEN
  REWRITE_TAC[PAIR_EQ] THEN GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`s:(abstract_simplex#int)list`; `a:abstract_simplex`;
    `b:int`] PUSH_LETTER_STACK) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
    `push_letter s (a:abstract_simplex,b:int)`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`y:abstract_simplex`; `f:int`] THEN
  DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o C MATCH_MP th)) THEN
  STRIP_TAC THEN ASM_MESON_TAC[]);;

(* a pair whose letter is not the top of the stack is pushed as it is *)
let PUSH_LETTER_NEW = prove
 (`!s x e. ~(e = &0) /\ (s = [] \/ ~(FST (HD s) = x))
           ==> push_letter s (x,e) = CONS (x,e) s`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[PUSH_LETTER_CLAUSES; NOT_CONS_NIL] THEN
  STRUCT_CASES_TAC(ISPEC `h:abstract_simplex#int` PAIR_SURJECTIVE) THEN
  REWRITE_TAC[PUSH_LETTER_CLAUSES; HD; FST] THEN MESON_TAC[]);;

(* a reduced word is pushed on a stack without a cancellation when its
   first letter is not the top of the stack *)
let FOLD_PUSH_REDUCED = prove
 (`!l s. reduced_word l /\ reduced_word s /\
         (s = [] \/ l = [] \/ ~(FST (HD s) = FST (HD l)))
         ==> list_fold_left push_letter s l = APPEND (REVERSE l) s`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[list_fold_left; REVERSE; APPEND] THEN
  STRUCT_CASES_TAC(ISPEC `h:abstract_simplex#int` PAIR_SURJECTIVE) THEN
  REWRITE_TAC[REDUCED_WORD_CONS; NOT_CONS_NIL; HD; FST] THEN
  GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ASM_SIMP_TAC[PUSH_LETTER_NEW; GSYM APPEND_ASSOC; APPEND] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[REDUCED_WORD_CONS; NOT_CONS_NIL; HD; FST] THEN
  ASM_MESON_TAC[]);;

(* Lemma freegroup (a), bp-m8.tex: reduce_word l is reduced, its letters
   are letters of l, and it is l when l is reduced *)
let REDUCE_WORD_REDUCED = prove
 (`!l:(abstract_simplex#int)list.
     reduced_word (reduce_word l) /\
     (!y f. MEM (y,f) (reduce_word l) ==> ?g. MEM (y,g) l) /\
     (reduced_word l ==> reduce_word l = l)`,
  GEN_TAC THEN REWRITE_TAC[reduce_word; REDUCED_WORD_REVERSE;
    MEM_REVERSE] THEN
  MP_TAC(SPECL [`l:(abstract_simplex#int)list`;
    `[]:(abstract_simplex#int)list`] FOLD_PUSH_STACK) THEN
  REWRITE_TAC[REDUCED_WORD_CONS; MEM] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`l:(abstract_simplex#int)list`;
    `[]:(abstract_simplex#int)list`] FOLD_PUSH_REDUCED) THEN
  ASM_REWRITE_TAC[REDUCED_WORD_CONS; APPEND_NIL; REVERSE_REVERSE] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[REVERSE_REVERSE]);;

(* Lemma freegroup (b), bp-m8.tex: for a stack s, (s <| (x,e)) <|
   (x,f) = s <| (x,e+f) and s <| (x,0) = s *)
let PUSH_LETTER_ADD = prove
 (`!s x e f.
      reduced_word s
      ==> push_letter (push_letter s (x,e)) (x,f) =
          push_letter s (x,e + f) /\
          push_letter s (x,&0) = s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[PUSH_LETTER_CLAUSES] THEN
  ASM_CASES_TAC `e = &0` THEN
  ASM_REWRITE_TAC[PUSH_LETTER_CLAUSES; INT_ADD_LID] THEN
  ASM_CASES_TAC `f = &0` THEN
  ASM_REWRITE_TAC[PUSH_LETTER_CLAUSES; INT_ADD_RID] THEN
  POP_ASSUM_LIST(MAP_EVERY MP_TAC) THEN
  STRUCT_CASES_TAC(ISPEC `s:(abstract_simplex#int)list` list_CASES) THEN
  REWRITE_TAC[PUSH_LETTER_CLAUSES] THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[PUSH_LETTER_CLAUSES] THEN
    REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[CONS_11; PAIR_EQ] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  SPEC_TAC(`h:abstract_simplex#int`,`h:abstract_simplex#int`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`y:abstract_simplex`; `g:int`] THEN
  REWRITE_TAC[REDUCED_WORD_CONS; PUSH_LETTER_CLAUSES] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `x:abstract_simplex = y` THEN
  TRY(FIRST_X_ASSUM(SUBST_ALL_TAC o check
    (fun th -> concl th = `x:abstract_simplex = y`))) THEN
  ASM_REWRITE_TAC[PUSH_LETTER_CLAUSES] THEN
  REPEAT COND_CASES_TAC THEN
  ASM_SIMP_TAC[PUSH_LETTER_NEW; PUSH_LETTER_CLAUSES; CONS_11;
    PAIR_EQ] THEN
  REPEAT COND_CASES_TAC THEN
  ASM_REWRITE_TAC[CONS_11; PAIR_EQ; NOT_CONS_NIL; GSYM NOT_CONS_NIL] THEN
  ASM_ARITH_TAC);;

(* induction on a list from its end *)
let LIST_SNOC_INDUCT = prove
 (`!P. P [] /\ (!l x:A. P l ==> P (APPEND l [x])) ==> !l. P l`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!l:A list. P (REVERSE l)` ASSUME_TAC THENL
   [LIST_INDUCT_TAC THEN ASM_SIMP_TAC[REVERSE];
    ASM_MESON_TAC[REVERSE_REVERSE]]);;

(* fold_left over a concatenation *)
let LIST_FOLD_LEFT_APPEND = prove
 (`!(f:B->A->B) l m a.
     list_fold_left f a (APPEND l m) =
     list_fold_left f (list_fold_left f a l) m`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[APPEND; list_fold_left]);;

(* the step of the proof of Lemma freegroup (c): for stacks s and t,
   s <| (the reverse of t <| (x,e)) = (s <| the reverse of t) <| (x,e) *)
let FOLD_PUSH_REVERSE_PUSH = prove
 (`!s t x e.
     reduced_word s /\ reduced_word t
     ==> list_fold_left push_letter s (REVERSE (push_letter t (x,e))) =
         push_letter (list_fold_left push_letter s (REVERSE t)) (x,e)`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `e = &0` THEN ASM_REWRITE_TAC[PUSH_LETTER_CLAUSES] THEN
  STRUCT_CASES_TAC(ISPEC `t:(abstract_simplex#int)list` list_CASES) THEN
  ASM_REWRITE_TAC[PUSH_LETTER_CLAUSES; REVERSE; APPEND;
    list_fold_left] THEN
  SPEC_TAC(`h:abstract_simplex#int`,`h:abstract_simplex#int`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`y:abstract_simplex`; `g:int`] THEN
  REWRITE_TAC[REDUCED_WORD_CONS; PUSH_LETTER_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THEN
  ASM_REWRITE_TAC[REVERSE; LIST_FOLD_LEFT_APPEND; list_fold_left] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  MP_TAC(SPECL [`REVERSE t':(abstract_simplex#int)list`;
    `s:(abstract_simplex#int)list`] FOLD_PUSH_STACK) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ASM_SIMP_TAC[PUSH_LETTER_ADD] THEN
  COND_CASES_TAC THEN
  ASM_REWRITE_TAC[REVERSE; LIST_FOLD_LEFT_APPEND; list_fold_left] THEN
  ASM_SIMP_TAC[PUSH_LETTER_ADD; INT_ARITH `e + g = &0 ==> g + e = &0`;
    INT_ADD_SYM]);;

(* pushing the reverse of a stack on the empty stack gives the stack *)
let FOLD_PUSH_REVERSE_STACK = prove
 (`!t. reduced_word t ==> list_fold_left push_letter [] (REVERSE t) = t`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`REVERSE t:(abstract_simplex#int)list`;
    `[]:(abstract_simplex#int)list`] FOLD_PUSH_REDUCED) THEN
  ASM_REWRITE_TAC[REDUCED_WORD_REVERSE; REDUCED_WORD_CONS; APPEND_NIL;
    REVERSE_REVERSE]);;

(* Lemma freegroup (c), bp-m8.tex: s <| m = s <| reduce_word m for a
   stack s; so reduce_word (l @ m) is reduce_word (reduce_word l @ m)
   and reduce_word (l @ reduce_word m) *)
let REDUCE_WORD_APPEND = prove
 (`(!s m:(abstract_simplex#int)list.
      reduced_word s
      ==> list_fold_left push_letter s m =
          list_fold_left push_letter s (reduce_word m)) /\
   (!l m:(abstract_simplex#int)list.
      reduce_word (APPEND l m) = reduce_word (APPEND (reduce_word l) m)
        /\
      reduce_word (APPEND l m) = reduce_word (APPEND l
        (reduce_word m)))`,
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC LIST_SNOC_INDUCT THEN
    REWRITE_TAC[reduce_word; list_fold_left; REVERSE] THEN
    X_GEN_TAC `l:(abstract_simplex#int)list` THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`x:abstract_simplex`; `e:int`] THEN
    REWRITE_TAC[LIST_FOLD_LEFT_APPEND; list_fold_left] THEN
    DISCH_THEN SUBST1_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC FOLD_PUSH_REVERSE_PUSH THEN
    ASM_MESON_TAC[FOLD_PUSH_STACK; REDUCED_WORD_CONS];
    DISCH_TAC THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[reduce_word; LIST_FOLD_LEFT_APPEND] THEN
    SUBGOAL_THEN `reduced_word (list_fold_left push_letter []
                    (l:(abstract_simplex#int)list))` ASSUME_TAC THENL
     [ASM_MESON_TAC[FOLD_PUSH_STACK; REDUCED_WORD_CONS]; ALL_TAC] THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP FOLD_PUSH_REVERSE_STACK th]) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
      [`list_fold_left push_letter [] (l:(abstract_simplex#int)list)`;
       `m:(abstract_simplex#int)list`]) THEN
    ASM_REWRITE_TAC[reduce_word] THEN SIMP_TAC[]]);;

(* ALL over a list of pairs, by the membership of the pairs *)
let ALL_MEM_PAIRS = prove
 (`!(P:A->B->bool) l. ALL (\(y,e). P y e) l <=> !y e. MEM (y,e) l ==> P y e`,
  REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM]);;

(* negating the exponents keeps a word reduced, and twice is nothing *)
let REDUCED_WORD_MAP_NEG = prove
 (`!r. (reduced_word (MAP (\(y,e). (y,negate_int e)) r) <=>
        reduced_word r) /\
       MAP (\(y,e). (y,negate_int e))
         (MAP (\(y,e). (y,negate_int e)) r) = r`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MAP] THEN
  SPEC_TAC(`h:abstract_simplex#int`,`h:abstract_simplex#int`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:abstract_simplex`; `e:int`] THEN
  ASM_REWRITE_TAC[MAP; REDUCED_WORD_CONS; negate_int; INT_NEG_EQ_0;
    INT_NEG_NEG; MAP_EQ_NIL] THEN
  MP_TAC(ISPEC `t:(abstract_simplex#int)list` list_CASES) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[MAP; HD; NOT_CONS_NIL] THEN
  SPEC_TAC(`h:abstract_simplex#int`,`h:abstract_simplex#int`) THEN
  REWRITE_TAC[FORALL_PAIR_THM; FST]);;

(* the group laws of the reduced words: word_product and word_inverse
   keep words reduced, the product is associative with the unit [],
   r^-1 . r = [] = r . r^-1, and (r^-1)^-1 = r *)
let WORD_GROUP_LAWS = prove
 (`(!r r'. reduced_word (word_product r r')) /\
   (!r. reduced_word r ==> reduced_word (word_inverse r)) /\
   (!r r' r''. word_product (word_product r r') r'' =
               word_product r (word_product r' r'')) /\
   (!r. reduced_word r
        ==> word_product [] r = r /\ word_product r [] = r) /\
   (!r. reduced_word r ==> word_inverse (word_inverse r) = r) /\
   (!r. reduced_word r
        ==> word_product (word_inverse r) r = [] /\
            word_product r (word_inverse r) = [])`,
  MATCH_MP_TAC(TAUT `a /\ b /\ c /\ d /\ e /\ (b /\ e ==> f)
                     ==> a /\ b /\ c /\ d /\ e /\ f`) THEN
  REWRITE_TAC[word_product; word_inverse; list_rev_map] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[REDUCE_WORD_REDUCED];
    SIMP_TAC[REDUCED_WORD_REVERSE; REDUCED_WORD_MAP_NEG];
    MESON_TAC[REDUCE_WORD_APPEND; APPEND_ASSOC];
    SIMP_TAC[APPEND; APPEND_NIL; REDUCE_WORD_REDUCED];
    SIMP_TAC[GSYM MAP_REVERSE; REVERSE_REVERSE; REDUCED_WORD_MAP_NEG];
    ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!r:(abstract_simplex#int)list. reduced_word r
        ==> reduce_word (APPEND (REVERSE (MAP (\(y,e). (y,negate_int e))
              r)) r) = []`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[reduce_word] THEN
    REWRITE_TAC[LIST_FOLD_LEFT_APPEND] THEN
    SUBGOAL_THEN `reduced_word (MAP (\(y,e). (y,negate_int e))
                    (r:(abstract_simplex#int)list))`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[REDUCED_WORD_MAP_NEG]; ALL_TAC] THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP FOLD_PUSH_REVERSE_STACK th]) THEN
    SUBGOAL_THEN
     `!r s:(abstract_simplex#int)list. ALL (\(y,e). ~(e = &0)) r
            ==> list_fold_left push_letter
                  (APPEND (MAP (\(y,e). (y,negate_int e)) r) s) r = s`
     (fun th -> MP_TAC(SPECL [`r:(abstract_simplex#int)list`;
       `[]:(abstract_simplex#int)list`] th)) THENL
     [LIST_INDUCT_TAC THEN REWRITE_TAC[MAP; APPEND; list_fold_left] THEN
      SPEC_TAC(`h:abstract_simplex#int`,`h:abstract_simplex#int`) THEN
      REWRITE_TAC[FORALL_PAIR_THM] THEN
      MAP_EVERY X_GEN_TAC [`x:abstract_simplex`; `e:int`] THEN
      REWRITE_TAC[MAP; APPEND; list_fold_left; ALL; PUSH_LETTER_CLAUSES;
        prove(`!e. e + negate_int e = &0`,
              REWRITE_TAC[negate_int] THEN INT_ARITH_TAC)] THEN
      POP_ASSUM MP_TAC THEN SIMP_TAC[];
      ANTS_TAC THENL [ASM_MESON_TAC[reduced_word]; ALL_TAC] THEN
      REWRITE_TAC[APPEND_NIL] THEN SIMP_TAC[REVERSE]];
    ALL_TAC] THEN
  GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
    `REVERSE (MAP (\(y,e). (y,negate_int e))
       (r:(abstract_simplex#int)list))`) THEN
  ASM_SIMP_TAC[REDUCED_WORD_REVERSE; REDUCED_WORD_MAP_NEG]);;

(* the powers r^e are reduced, r^0 = [], and r^(e+1) = r . r^e *)
let WORD_POWER_STEP = prove
 (`!r e. reduced_word (word_power r e) /\ word_power r (&0) = [] /\
         (reduced_word r
          ==> word_power r (e + &1) = word_product r (word_power r e))`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `!f n. reduced_word (ITER n (word_product f) [])`
  ASSUME_TAC THENL
   [GEN_TAC THEN INDUCT_TAC THEN
    REWRITE_TAC[ITER; REDUCED_WORD_CONS; WORD_GROUP_LAWS];
    ALL_TAC] THEN
  REWRITE_TAC[word_power] THEN CONJ_TAC THENL
   [COND_CASES_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[INT_LE_REFL; NUM_OF_INT_OF_NUM; ITER] THEN DISCH_TAC THEN
  ASM_CASES_TAC `&0 <= e` THENL
   [SUBGOAL_THEN `num_of_int (e + &1) = SUC (num_of_int e)` SUBST1_TAC
    THENL
     [REWRITE_TAC[GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_SUC] THEN
      ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_ARITH
        `&0 <= e ==> &0 <= e + &1`];
      ASM_SIMP_TAC[ITER; INT_ARITH `&0 <= e ==> &0 <= e + &1`]];
    ALL_TAC] THEN
  SUBGOAL_THEN `num_of_int (--e) = SUC (num_of_int (--(e + &1)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_SUC] THEN
    ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_ARITH
      `~(&0 <= e) ==> &0 <= --(e + &1) /\ &0 <= --e`] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ITER] THEN
  SUBGOAL_THEN
   `(if &0 <= e + &1 then ITER (num_of_int (e + &1)) (word_product r) []
     else ITER (num_of_int (--(e + &1)))
            (word_product (word_inverse r)) []) =
    ITER (num_of_int (--(e + &1))) (word_product (word_inverse r)) []`
  SUBST1_TAC THENL
   [COND_CASES_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `e + &1 = &0` SUBST1_TAC THENL
     [ASM_ARITH_TAC; REWRITE_TAC[INT_NEG_0; NUM_OF_INT_OF_NUM; ITER]];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`word_inverse r`;
    `num_of_int (--(e + &1))`]) THEN
  SPEC_TAC(`ITER (num_of_int (--(e + &1)))
              (word_product (word_inverse r)) []`,
           `w:(abstract_simplex#int)list`) THEN
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM(el 2 (CONJUNCTS WORD_GROUP_LAWS))] THEN
  ASM_SIMP_TAC[el 3 (CONJUNCTS WORD_GROUP_LAWS);
    el 5 (CONJUNCTS WORD_GROUP_LAWS)]);;

(* the rule of the exponents: r^e . r^f = r^(e+f), by induction on e in
   both directions, with r^e = r^-1 . r^(e+1) *)
let WORD_POWER_ADD = prove
 (`!r e f. reduced_word r
           ==> word_product (word_power r e) (word_power r f) =
               word_power r (e + f)`,
  let ASSOC = el 2 (CONJUNCTS WORD_GROUP_LAWS)
  and UNITS = el 3 (CONJUNCTS WORD_GROUP_LAWS)
  and INV = el 5 (CONJUNCTS WORD_GROUP_LAWS) in
  GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!e. word_power r e =
        word_product (word_inverse r) (word_power r (e + &1))`
  (fun inv ->
    MATCH_MP_TAC INT_INDUCT_BOTH_WAYS THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[WORD_POWER_STEP; UNITS; INT_ADD_LID]; ALL_TAC] THEN
    X_GEN_TAC `e:int` THEN EQ_TAC THEN DISCH_TAC THEN
    X_GEN_TAC `f:int` THENL
     [REWRITE_TAC[INT_ARITH `(e + &1) + f = (e + f) + &1`] THEN
      ASM_SIMP_TAC[WORD_POWER_STEP; ASSOC];
      GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [inv] THEN
      ASM_REWRITE_TAC[ASSOC; INT_ARITH `(e + &1) + f = (e + f) + &1`]
      THEN CONV_TAC SYM_CONV THEN MATCH_ACCEPT_TAC inv]) THEN
  GEN_TAC THEN ASM_SIMP_TAC[WORD_POWER_STEP] THEN
  REWRITE_TAC[GSYM ASSOC] THEN ASM_SIMP_TAC[INV; UNITS;
    WORD_POWER_STEP]);;

(* the powers of a word of one letter with exponent c <> 0 *)
let WORD_POWER_LETTER_ITER = prove
 (`!x c n. ~(c = &0)
           ==> ITER n (word_product [(x,c)]) [] =
               if n = 0 then [] else [(x,&n * c)]`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THEN REWRITE_TAC[ITER; NOT_SUC] THEN
  ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[word_product; reduce_word; APPEND; list_fold_left;
    PUSH_LETTER_CLAUSES; REVERSE; INT_OF_NUM_SUC; INT_MUL_LID;
    ARITH_RULE `SUC 0 = 1`; INT_ENTIRE; INT_OF_NUM_EQ] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN
  REWRITE_TAC[INT_ARITH `&n * c + c = (&n + &1) * c`; INT_ENTIRE] THEN
  ASM_REWRITE_TAC[INT_ARITH `~(&n + &1 = &0)`; REVERSE; APPEND]);;

(* Lemma freegroup (d), bp-m8.tex: the reduced words are a group under
   word_product, with the unit [] and the inverse word_inverse;
   [(x,1)]^e = [(x,e)] for e <> 0, the powers are reduced and r^e . r^f
   = r^(e+f); and the reduced words whose letters are in a set P are a
   subgroup *)
let REDUCED_WORDS_GROUP = prove
 (`(!r r'. reduced_word r /\ reduced_word r'
           ==> reduced_word (word_product r r')) /\
   (!r. reduced_word r ==> reduced_word (word_inverse r)) /\
   (!r r' r''. reduced_word r /\ reduced_word r' /\ reduced_word r''
               ==> word_product (word_product r r') r'' =
                   word_product r (word_product r' r'')) /\
   (!r. reduced_word r
        ==> word_product [] r = r /\ word_product r [] = r) /\
   (!r. reduced_word r ==> word_product (word_inverse r) r = []) /\
   (!x e. ~(e = &0) ==> word_power [(x,&1)] e = [(x,e)]) /\
   (!r e. reduced_word r ==> reduced_word (word_power r e)) /\
   (!r e f. reduced_word r
            ==> word_product (word_power r e) (word_power r f) =
                word_power r (e + f)) /\
   (!P r r'. reduced_word r /\ reduced_word r' /\
             ALL (\(y,e). P y) r /\ ALL (\(y,e). P y) r'
             ==> ALL (\(y,e). P y) (word_product r r') /\
                 ALL (\(y,e). P y) (word_inverse r))`,
  SIMP_TAC[WORD_GROUP_LAWS; WORD_POWER_STEP; WORD_POWER_ADD] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[word_power] THEN
    COND_CASES_TAC THENL
     [ASM_SIMP_TAC[WORD_POWER_LETTER_ITER; INT_OF_NUM_OF_INT;
        INT_ARITH `~(&1 = &0)`; INT_MUL_RID] THEN
      REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
      ASM_SIMP_TAC[INT_OF_NUM_OF_INT];
      REWRITE_TAC[word_inverse; list_rev_map; MAP; REVERSE; APPEND;
        negate_int] THEN
      CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
      ASM_SIMP_TAC[WORD_POWER_LETTER_ITER; INT_ARITH `~(-- &1 = &0)`] THEN
      REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
      ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_ARITH
        `~(&0 <= e) ==> &0 <= --e /\ ~(--e = &0) /\ --e * -- &1 = e`]];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `ALL (\(y,e:int). P y) (r:(abstract_simplex#int)list)` THEN
  UNDISCH_TAC `ALL (\(y,e:int). P y) (r':(abstract_simplex#int)list)` THEN
  REWRITE_TAC[ALL_MEM_PAIRS; word_product; word_inverse; list_rev_map;
    MEM_REVERSE; MEM_MAP; EXISTS_PAIR_THM; PAIR_EQ] THEN
  REPEAT STRIP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o MATCH_MP (CONJUNCT1(CONJUNCT2
      (SPEC_ALL REDUCE_WORD_REDUCED)))) THEN
    REWRITE_TAC[MEM_APPEND] THEN ASM_MESON_TAC[];
    ASM_MESON_TAC[]]);;

(* concat_map of a concatenation *)
let LIST_CONCAT_MAP_APPEND = prove
 (`!(f:A->B list) l m.
     list_concat_map f (APPEND l m) =
     APPEND (list_concat_map f l) (list_concat_map f m)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[APPEND; list_concat_map; APPEND_ASSOC]);;

(* the extension Phi of phi takes @ to the product, and its values are
   reduced (the proof of Lemma wordhom, by Lemma freegroup (c)) *)
let WORD_EXTEND_APPEND = prove
 (`!phi l m.
     reduced_word (word_extend phi l) /\
     word_extend phi (APPEND l m) =
     word_product (word_extend phi l) (word_extend phi m)`,
  REWRITE_TAC[word_extend; word_product; LIST_CONCAT_MAP_APPEND;
    REDUCE_WORD_REDUCED] THEN
  MESON_TAC[REDUCE_WORD_APPEND]);;

(* Phi [(x,e)] = gamma(x)^e for a letter x of P and e <> 0 *)
let WORD_EXTEND_LETTER = prove
 (`!P phi gamma x e.
     word_multiplicative P phi gamma /\ P x /\ ~(e = &0)
     ==> word_extend phi [(x,e)] = word_power (gamma x) e`,
  REWRITE_TAC[word_multiplicative; word_extend; list_concat_map;
    APPEND_NIL] THEN
  MESON_TAC[]);;

(* the step of the proof of Lemma wordhom (a): for a stack t over P,
   Phi (the reverse of t <| (x,e)) = Phi (the reverse of t) .
   Phi [(x,e)] *)
let WORD_EXTEND_PUSH = prove
 (`!P phi gamma t x e.
     word_multiplicative P phi gamma /\ reduced_word t /\
     ALL (\(y,e). P y) t /\ P x /\ ~(e = &0)
     ==> word_extend phi (REVERSE (push_letter t (x,e))) =
         word_product (word_extend phi (REVERSE t))
           (word_extend phi [(x,e)])`,
  let ASSOC = el 2 (CONJUNCTS WORD_GROUP_LAWS)
  and UNITS = el 3 (CONJUNCTS WORD_GROUP_LAWS) in
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `t:(abstract_simplex#int)list` list_CASES) THEN
  REWRITE_TAC[PUSH_LETTER_CLAUSES] THENL
   [STRIP_TAC THEN ASM_REWRITE_TAC[REVERSE; APPEND] THEN
    REWRITE_TAC[word_extend; list_concat_map] THEN
    REWRITE_TAC[reduce_word; list_fold_left; REVERSE] THEN
    REWRITE_TAC[GSYM reduce_word] THEN
    SIMP_TAC[UNITS; REDUCE_WORD_REDUCED];
    ALL_TAC] THEN
  SPEC_TAC(`h:abstract_simplex#int`,`h:abstract_simplex#int`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`y:abstract_simplex`; `g:int`] THEN
  REWRITE_TAC[REDUCED_WORD_CONS; ALL; PUSH_LETTER_CLAUSES] THEN
  CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[REVERSE; WORD_EXTEND_APPEND]] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  REWRITE_TAC[REVERSE; WORD_EXTEND_APPEND] THEN
  MP_TAC(SPECL [`P:abstract_simplex->bool`;
    `phi:abstract_simplex#int->(abstract_simplex#int)list`;
    `gamma:abstract_simplex->(abstract_simplex#int)list`]
    WORD_EXTEND_LETTER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `reduced_word (gamma (x:abstract_simplex):
                  (abstract_simplex#int)list)` ASSUME_TAC THENL
   [ASM_MESON_TAC[word_multiplicative]; ALL_TAC] THEN
  REWRITE_TAC[ASSOC] THEN ASM_SIMP_TAC[WORD_POWER_ADD] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[REVERSE; WORD_EXTEND_APPEND] THEN
  ASM_SIMP_TAC[INT_ARITH `e + g = &0 ==> g + e = &0`; WORD_POWER_STEP;
    UNITS; WORD_EXTEND_APPEND; INT_ADD_SYM]);;

(* ------------------------------------------------------------------------- *)
(* Lemma "Homomorphisms of words".                                           *)
(* ------------------------------------------------------------------------- *)

(* Lemma wordhom (a), bp-m8.tex: Phi (reduce_word l) = Phi l for a word
   l with exponents that are not 0, whose letters are in P *)
let WORD_EXTEND_REDUCE = prove
 (`!P phi gamma l.
     word_multiplicative P phi gamma /\
     ALL (\(y,e). P y) l /\ ALL (\(y,e). ~(e = &0)) l
     ==> word_extend phi (reduce_word l) = word_extend phi l`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `a /\ b ==> c <=> a ==> b ==> c`] THEN
  DISCH_TAC THEN SPEC_TAC(`l:(abstract_simplex#int)list`,
    `l:(abstract_simplex#int)list`) THEN
  MATCH_MP_TAC LIST_SNOC_INDUCT THEN CONJ_TAC THENL
   [REWRITE_TAC[reduce_word; list_fold_left; REVERSE]; ALL_TAC] THEN
  X_GEN_TAC `l:(abstract_simplex#int)list` THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:abstract_simplex`; `e:int`] THEN
  REWRITE_TAC[ALL_APPEND; ALL] THEN
  CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[WORD_EXTEND_APPEND] THEN
  FIRST_X_ASSUM(fun th -> REWRITE_TAC[GSYM(MP (MP th
    (ASSUME `ALL (\(y,e:int). P y) (l:(abstract_simplex#int)list)`))
    (ASSUME `ALL (\(y,e). ~(e = &0)) (l:(abstract_simplex#int)list)`))])
  THEN
  REWRITE_TAC[reduce_word; LIST_FOLD_LEFT_APPEND; list_fold_left] THEN
  MP_TAC(SPECL [`l:(abstract_simplex#int)list`;
    `[]:(abstract_simplex#int)list`] FOLD_PUSH_STACK) THEN
  REWRITE_TAC[REDUCED_WORD_CONS; MEM] THEN STRIP_TAC THEN
  MATCH_MP_TAC WORD_EXTEND_PUSH THEN
  EXISTS_TAC `P:abstract_simplex->bool` THEN
  EXISTS_TAC `gamma:abstract_simplex->(abstract_simplex#int)list` THEN
  ASM_REWRITE_TAC[ALL_MEM_PAIRS] THEN
  UNDISCH_TAC `ALL (\(y,e:int). P y) (l:(abstract_simplex#int)list)` THEN
  REWRITE_TAC[ALL_MEM_PAIRS] THEN ASM_MESON_TAC[]);;

(* Lemma wordhom (b), bp-m8.tex: Phi is a homomorphism on the reduced
   words over P, with Phi [(x,1)] = gamma x *)
let WORD_EXTEND_HOMOMORPHISM = prove
 (`!P phi gamma.
     word_multiplicative P phi gamma
     ==> (!r r'. reduced_word r /\ reduced_word r' /\
                 ALL (\(y,e). P y) r /\ ALL (\(y,e). P y) r'
                 ==> word_extend phi (word_product r r') =
                     word_product (word_extend phi r)
                       (word_extend phi r')) /\
         (!x. P x ==> word_extend phi [(x,&1)] = gamma x)`,
  REPEAT STRIP_TAC THENL
   [REWRITE_TAC[word_product] THEN
    MP_TAC(SPECL [`P:abstract_simplex->bool`;
      `phi:abstract_simplex#int->(abstract_simplex#int)list`;
      `gamma:abstract_simplex->(abstract_simplex#int)list`;
      `APPEND r r':(abstract_simplex#int)list`] WORD_EXTEND_REDUCE) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[reduced_word]) THEN
    ASM_REWRITE_TAC[ALL_APPEND; WORD_EXTEND_APPEND] THEN
    REWRITE_TAC[word_product];
    MP_TAC(SPECL [`P:abstract_simplex->bool`;
      `phi:abstract_simplex#int->(abstract_simplex#int)list`;
      `gamma:abstract_simplex->(abstract_simplex#int)list`;
      `x:abstract_simplex`; `&1`] WORD_EXTEND_LETTER) THEN
    ASM_REWRITE_TAC[INT_ARITH `~(&1 = &0)`] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `reduced_word (gamma (x:abstract_simplex):
                    (abstract_simplex#int)list)` ASSUME_TAC THENL
     [ASM_MESON_TAC[word_multiplicative]; ALL_TAC] THEN
    MP_TAC(SPECL [`gamma (x:abstract_simplex):(abstract_simplex#int)list`;
      `&0`] WORD_POWER_STEP) THEN
    ASM_SIMP_TAC[INT_ADD_LID; WORD_GROUP_LAWS]]);;

(* a reduced word (x,e) :: r is [(x,f)] times the rest, with the
   exponent of x lowered by f (for f <> 0) *)
let WORD_PRODUCT_FIRST_LETTER = prove
 (`!x e f r.
     reduced_word (CONS (x,e) r) /\ ~(f = &0)
     ==> word_product [(x,f)] (if e = f then r else CONS (x,e - f) r) =
         CONS (x,e) r`,
  REPEAT GEN_TAC THEN REWRITE_TAC[REDUCED_WORD_CONS] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[word_product; reduce_word; APPEND; list_fold_left;
    PUSH_LETTER_CLAUSES] THEN
  ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[list_fold_left; PUSH_LETTER_CLAUSES; INT_SUB_0;
    INT_ARITH `(e - f) + f = e:int`] THEN
  (W(fun (_,w) -> let t = rand(lhs w) in
     MP_TAC(ISPECL [rand t; rand(rator t)] FOLD_PUSH_REDUCED))) THEN
  ASM_REWRITE_TAC[REDUCED_WORD_CONS; NOT_CONS_NIL; HD; FST] THEN
  (ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN SUBST1_TAC]) THEN
  REWRITE_TAC[REVERSE_APPEND; REVERSE_REVERSE; REVERSE; APPEND] THEN
  ASM_REWRITE_TAC[]);;

(* the inverse is unique: a . b = [] gives b = a^-1 *)
let WORD_RIGHT_INVERSE = prove
 (`!a b. reduced_word a /\ reduced_word b /\ word_product a b = []
         ==> b = word_inverse a`,
  let ASSOC = el 2 (CONJUNCTS WORD_GROUP_LAWS)
  and UNITS = el 3 (CONJUNCTS WORD_GROUP_LAWS)
  and INV = el 5 (CONJUNCTS WORD_GROUP_LAWS) in
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `b:(abstract_simplex#int)list` UNITS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
  MP_TAC(SPEC `a:(abstract_simplex#int)list` INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
  ASM_REWRITE_TAC[ASSOC] THEN ASM_SIMP_TAC[UNITS; WORD_GROUP_LAWS]);;

(* the only reduced word w with w . w = w is [] *)
let WORD_IDEMPOTENT = prove
 (`!w. reduced_word w /\ word_product w w = w ==> w = []`,
  let ASSOC = el 2 (CONJUNCTS WORD_GROUP_LAWS)
  and UNITS = el 3 (CONJUNCTS WORD_GROUP_LAWS)
  and INV = el 5 (CONJUNCTS WORD_GROUP_LAWS) in
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `w:(abstract_simplex#int)list` INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV)
    [SYM th]) THEN
  REWRITE_TAC[GSYM ASSOC] THEN ASM_SIMP_TAC[INV; UNITS]);;

(* Lemma wordhom (c), bp-m8.tex: two maps from the reduced words over P
   to the reduced words that preserve the product and agree on the words
   [(x,1)] are equal *)
let WORD_HOMOMORPHISMS_EQ = prove
 (`!P F1 F2.
     (!r. reduced_word r /\ ALL (\(y,e). P y) r
          ==> reduced_word (F1 r) /\ reduced_word (F2 r)) /\
     (!r r'. reduced_word r /\ reduced_word r' /\
             ALL (\(y,e). P y) r /\ ALL (\(y,e). P y) r'
             ==> F1 (word_product r r') = word_product (F1 r) (F1 r') /\
                 F2 (word_product r r') = word_product (F2 r)
                   (F2 r')) /\
     (!x. P x ==> F1 [(x,&1)] = F2 [(x,&1)])
     ==> !r. reduced_word r /\ ALL (\(y,e). P y) r ==> F1 r = F2 r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!G. (!r. reduced_word r /\ ALL (\(y,e). P y) r
             ==> reduced_word (G r)) /\
        (!r r'. reduced_word r /\ reduced_word r' /\
                ALL (\(y,e). P y) r /\ ALL (\(y,e). P y) r'
                ==> G (word_product r r') = word_product (G r) (G r'))
        ==> G [] = [] /\
            !x. P x ==> G [(x,-- &1)] = word_inverse (G [(x,&1)])`
  MP_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(G:(abstract_simplex#int)list->
                    (abstract_simplex#int)list) [] = []` ASSUME_TAC THENL
     [MATCH_MP_TAC WORD_IDEMPOTENT THEN
      ASM_SIMP_TAC[REDUCED_WORD_CONS; ALL] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`[]:(abstract_simplex#int)list`;
        `[]:(abstract_simplex#int)list`]) THEN
      REWRITE_TAC[REDUCED_WORD_CONS; ALL] THEN
      REWRITE_TAC[word_product; APPEND; reduce_word; list_fold_left;
        REVERSE] THEN
      DISCH_THEN(ACCEPT_TAC o SYM);
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC WORD_RIGHT_INVERSE THEN
    ASM_SIMP_TAC[REDUCED_WORD_CONS; ALL; INT_ARITH `~(-- &1 = &0)`;
      INT_ARITH `~(&1 = &0)`] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`[x,&1]:(abstract_simplex#int)list`;
      `[x,-- &1]:(abstract_simplex#int)list`]) THEN
    ASM_SIMP_TAC[REDUCED_WORD_CONS; ALL; INT_ARITH `~(-- &1 = &0)`;
      INT_ARITH `~(&1 = &0)`] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[word_product; reduce_word; APPEND; list_fold_left;
      PUSH_LETTER_CLAUSES; INT_ARITH `~(-- &1 = &0)`;
      INT_ARITH `~(&1 = &0)`; INT_ARITH `-- &1 + &1 = &0`; REVERSE] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC `F1:(abstract_simplex#int)list->
                    (abstract_simplex#int)list` th) THEN
    MP_TAC(SPEC `F2:(abstract_simplex#int)list->
                    (abstract_simplex#int)list` th)) THEN
  ASM_SIMP_TAC[] THEN REPEAT(DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `!x f. P x /\ (f = &1 \/ f = -- &1)
          ==> (F1:(abstract_simplex#int)list->(abstract_simplex#int)list)
                [(x,f)] = F2 [(x,f)]`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  LIST_INDUCT_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SPEC_TAC(`h:abstract_simplex#int`,`h:abstract_simplex#int`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN X_GEN_TAC `x:abstract_simplex` THEN
  REWRITE_TAC[ALL] THEN CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
  SUBGOAL_THEN
   `!n e. num_of_int (abs e) = n /\ reduced_word (CONS (x,e) t) /\
          P x /\ ALL (\(y,e:int). P y) t
          ==> (F1:(abstract_simplex#int)list->(abstract_simplex#int)list)
                (CONS (x,e) t) = F2 (CONS (x,e) t)`
  (fun th -> MESON_TAC[th]) THEN
  INDUCT_TAC THEN X_GEN_TAC `e:int` THEN STRIP_TAC THENL
   [UNDISCH_TAC `reduced_word (CONS (x,e) t)` THEN
    REWRITE_TAC[REDUCED_WORD_CONS] THEN
    UNDISCH_TAC `num_of_int (abs e) = 0` THEN
    REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
    SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs e = &(SUC n)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      try rand(concl th) = `SUC n` with Failure _ -> false)) THEN
    SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS];
    ALL_TAC] THEN
  ABBREV_TAC `f = if &0 < e then &1 else -- &1` THEN
  SUBGOAL_THEN `(f = &1 \/ f = -- &1) /\ ~(f = &0) /\
                (e = f <=> n = 0) /\ abs (e - f) = &n`
  (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)
  THENL
   [EXPAND_TAC "f" THEN UNDISCH_TAC `abs e = &(SUC n)` THEN
    REWRITE_TAC[GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_SUC] THEN
    COND_CASES_TAC THEN POP_ASSUM MP_TAC THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`x:abstract_simplex`; `e:int`; `f:int`;
    `t:(abstract_simplex#int)list`] WORD_PRODUCT_FIRST_LETTER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `reduced_word (if n = 0 then t else CONS (x,e - f) t) /\
    ALL (\(y,e:int). P y) (if n = 0 then t else CONS (x,e - f) t)`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[REDUCED_WORD_CONS]) THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[REDUCED_WORD_CONS; ALL] THEN
    CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
    ASM_REWRITE_TAC[INT_SUB_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `reduced_word [x,f] /\ ALL (\(y,e:int). P y) [x,f]`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REDUCED_WORD_CONS; ALL] THEN
    CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN AP_TERM_TAC THEN
  COND_CASES_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[REDUCED_WORD_CONS]) THEN ASM_MESON_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[NUM_OF_INT_OF_NUM] THEN
    UNDISCH_TAC `reduced_word (if n = 0 then t else CONS (x,e - f) t)` THEN
    ASM_REWRITE_TAC[]]);;
