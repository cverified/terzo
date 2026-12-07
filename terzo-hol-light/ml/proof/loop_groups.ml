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
  HOLE_TAC);;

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
  HOLE_TAC);;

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
  HOLE_TAC);;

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
  HOLE_TAC);;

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
  HOLE_TAC);;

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
  HOLE_TAC);;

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
  HOLE_TAC);;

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
  HOLE_TAC);;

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
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Theorem "VALID_LOOP_GROUP".                                               *)
(* ------------------------------------------------------------------------- *)

(* Theorem loopgroup, bp-m8.tex: for a valid simplicial set X,
   loop_group X is a valid simplicial group *)
let VALID_LOOP_GROUP = prove
 (`!x. valid_simplicial_set x
   ==> valid_simplicial_group (loop_group x)`,
  HOLE_TAC);;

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
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Theorem "VALID_CANONICAL_TWISTING".                                       *)
(* ------------------------------------------------------------------------- *)

(* Theorem canonical (a), bp-m8.tex: the canonical twisting is a valid
   twisting operator *)
let VALID_CANONICAL_TWISTING = prove
 (`!x. valid_simplicial_set x
       ==> valid_twisting_operator
             (canonical_twisting x (loop_group x))`,
  HOLE_TAC);;

(* Theorem canonical (a), bp-m8.tex: tau_n (a) = N <a> for every abstract
   member a of X of dimension n >= 1, with the word letter_word (n - 1)
   a and N = normalize_loop (n - 1) *)
let CANONICAL_TWIST_WORD = prove
 (`!X n a.
     valid_simplicial_set X /\ &1 <= n /\ abstract_member X n a
     ==> twist (canonical_twisting X (loop_group X)) n a =
         normalize_loop (n - &1) (letter_word (n - &1) a)`,
  HOLE_TAC);;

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
  HOLE_TAC);;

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
  HOLE_TAC);;
