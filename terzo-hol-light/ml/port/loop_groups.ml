(* ========================================================================= *)
(* Kan's loop group G X of a simplicial set X (a model of the loop space     *)
(* when X is reduced), and its canonical twisting operator X -> G X          *)
(* (terzo-ocaml/src/loop_groups.ml).  Kenzo: loop-spaces.lisp,               *)
(* ls-twisted-products.lisp.                                                 *)
(*                                                                           *)
(* An n-simplex of G X is a word x1^e1 ... xk^ek in the free group on the    *)
(* (n+1)-simplices of X that are not in the image of s_n, with s_n of the    *)
(* base point as the unit.  A non-degenerate n-simplex is Loop l with l      *)
(* such a reduced word whose letters have no degeneracy index in common;     *)
(* any n-simplex is Absm s_C (Loop l).                                       *)
(* ========================================================================= *)

needs "port/simplicial_groups.ml";;

(* whether two letters are equal *)
let equal_letter = new_definition
  `equal_letter a b <=> equal_abstract_simplex a b`;;

(* the reversed reduced word rev with the letter x^e appended at its end
   (the head of rev), cancelling with the last letter: the free group
   reduction as a stack.  Kenzo: apowr-niloop *)
let push_letter = new_definition
  `push_letter rev (x,e) =
     if e = &0 then rev
     else
       match rev with
         CONS (y,f) rest ->
           if equal_letter x y then
             let s = add_int e f in
             if s = &0 then rest else CONS (y,s) rest
           else CONS (x,e) rev
       | [] -> CONS (x,e) rev`;;

(* the reduced word of a list of letters, by pushing them one by one *)
let reduce_word = new_definition
  `reduce_word l = REVERSE (list_fold_left push_letter [] l)`;;

(* the abstract n-simplex of G X of a reduced word of (n+1)-simplices:
   the degeneracy common to all letters is extracted.  Kenzo:
   normalize-loop *)
let normalize_loop = new_definition
  `normalize_loop n l =
     match l with
       [] -> Absm (Dgop (list_init n (\k. n - &1 - k))) (Loop [])
     | CONS (Absm (Dgop d0) y0,e0) rest0 ->
         let common =
           FILTER (\i.
               ALL (\(a,e). match a with Absm (Dgop d) x -> MEM i d) l)
             d0 in
         let rest = \d.
           list_filter_map (\x.
               if MEM x common then NONE
               else SOME (x - list_length (FILTER (\c. c < x) common)))
             d in
         Absm (Dgop common)
           (Loop (MAP (\(a,e). match a with
                                 Absm (Dgop d) x ->
                                   (Absm (Dgop (rest d)) x,e))
                    l))`;;

(* the word of an abstract n-simplex of G X, with the degeneracy applied
   to each letter (for an abstract simplex that is not a loop, OCaml
   raises Invalid_argument; here the empty word).  Kenzo:
   unnormalize-loop *)
let loop_word = new_definition
  `loop_word a =
     match a with
       Absm d x ->
         match x with
           Loop l -> MAP (\(b,e). (degenerate d b,e)) l
         | _ -> []`;;

(* whether the abstract (n+1)-simplex a is in the image of s_n *)
let last_degenerate = new_definition
  `last_degenerate n a <=>
     match a with
       Absm d y -> MEM n (degeneracy_indices d)`;;

(* the letters of the i-th face (i < n) of the letter x^e of a loop of
   dimension n: d_i x, or nothing if it is in the image of s_(n-1).
   Kenzo: apowr-face4 *)
let letter_face = new_definition
  `letter_face x i n (a,e:int) =
     let b = abstract_face x i (n + &1) a in
     if last_degenerate (n - &1) b then [] else [(b,e)]`;;

(* the letters of the n-th face of the letter a^e of a loop of dimension
   n: (d_(n+1) a)^-1 (d_n a), to the power e, with the letters in the
   image of s_(n-1) omitted.  Kenzo: apowr-lastface4 *)
let letter_last_face = new_definition
  `letter_last_face x n (a,e) =
     let a1 = abstract_face x n (n + &1) a in
     let a2 = abstract_face x (n + &1) (n + &1) a in
     let unit1 = last_degenerate (n - &1) a1 in
     let unit2 = last_degenerate (n - &1) a2 in
     if unit1 /\ unit2 then []
     else if unit1 then [(a2,--e)]
     else if unit2 then [(a1,e)]
     else if equal_letter a1 a2 then []
     else if e > &0 then
       list_concat (list_init e (\k. [(a2,-- &1); (a1,&1)]))
     else list_concat (list_init (--e) (\k. [(a1,-- &1); (a2,&1)]))`;;

(* whether neighbouring letters of a word differ; by recursion on the
   word *)
let word_is_reduced = new_recursive_definition list_RECURSION
  `(word_is_reduced [] <=> T) /\
   (word_is_reduced (CONS (ae:abstract_simplex#int) l) <=>
      match l with
        [] -> T
      | CONS bf l' ->
          ~equal_letter (FST ae) (FST bf) /\ word_is_reduced l)`;;

(* the loop group G X of a simplicial set X.  Membership:
   Loop l in dimension n, l a reduced word of abstract (n+1)-simplices
   of X not in the image of s_n, with nonzero exponents and no
   degeneracy index common to all letters.  Faces: d_i on each letter
   for i < n, and the last face as in letter_last_face (on a simplex
   that is not a loop, OCaml raises Invalid_argument; here the simplex
   itself, as an abstract simplex).  The product of words is the reduced
   word of the concatenation (Kenzo: loop-space-grml-sintr).  Kenzo:
   loop-space *)
let loop_group = new_definition
  `loop_group x =
     let member = \n s.
       match s with
         Loop l ->
           n >= &0 /\
           ALL (\(a,e). ~(e = &0) /\ abstract_member x (n + &1) a /\
                        ~(match a with
                            Absm d y -> MEM n (degeneracy_indices d)))
             l /\
           word_is_reduced l /\
           ~(EX (\i.
                  ALL (\(a,e). match a with
                                 Absm d y -> MEM i
                                   (degeneracy_indices d))
                    l)
               (list_init n (\i. i)))
       | _ -> F in
     let face = \i n s.
       match s with
         Loop l ->
           let letters =
             if i < n then list_concat_map (letter_face x i n) l
             else list_concat_map (letter_last_face x n) l in
           normalize_loop (n - &1) (reduce_word letters)
       | _ -> Absm (Dgop []) s in
     let set = simplicial_set member (Loop []) face in
     let product = \n a b.
       normalize_loop n (reduce_word (APPEND (loop_word a)
         (loop_word b))) in
     let inverse = \n a.
       normalize_loop n
         (list_rev_map (\(y,e). (y,negate_int e)) (loop_word a)) in
     simplicial_group set product inverse`;;

(* the canonical twisting operator X -> G X: tau x is the one-letter word
   x of dimension n - 1.  Kenzo: the twisting of twisted-crts-prdc
   (absm-loopabsm) *)
let canonical_twisting = new_definition
  `canonical_twisting x g =
     Twist x g (\n y. Absm (Dgop []) (Loop [(Absm (Dgop []) y,&1)]))`;;
