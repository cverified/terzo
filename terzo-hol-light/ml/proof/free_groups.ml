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

(* running text before Lemma freegroup, bp-m8.tex: a word is reduced
   exactly when its reverse is: so a stack, the
   reverse of a reduced word, is a reduced word *)
let REDUCED_WORD_REVERSE = prove
 (`!l:(abstract_simplex#int)list.
     reduced_word (REVERSE l) <=> reduced_word l`,
  HOLE_TAC);;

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
  HOLE_TAC);;

(* Lemma freegroup (a), bp-m8.tex: reduce_word l is reduced, its letters
   are letters of l, and it is l when l is reduced *)
let REDUCE_WORD_REDUCED = prove
 (`!l:(abstract_simplex#int)list.
     reduced_word (reduce_word l) /\
     (!y f. MEM (y,f) (reduce_word l) ==> ?g. MEM (y,g) l) /\
     (reduced_word l ==> reduce_word l = l)`,
  HOLE_TAC);;

(* Lemma freegroup (b), bp-m8.tex: for a stack s, (s <| (x,e)) <|
   (x,f) = s <| (x,e+f) and s <| (x,0) = s *)
let PUSH_LETTER_ADD = prove
 (`!s x e f.
      reduced_word s
      ==> push_letter (push_letter s (x,e)) (x,f) =
          push_letter s (x,e + f) /\
          push_letter s (x,&0) = s`,
  HOLE_TAC);;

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
  HOLE_TAC);;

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
  HOLE_TAC);;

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
  HOLE_TAC);;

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
  HOLE_TAC);;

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
  HOLE_TAC);;
