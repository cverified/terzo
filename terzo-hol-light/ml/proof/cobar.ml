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
  HOLE_TAC);;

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
  HOLE_TAC);;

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
  HOLE_TAC);;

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
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Theorem "VALID_COBAR".                                                    *)
(* ------------------------------------------------------------------------- *)

(* Theorem cobar, bp-m8.tex (first part): the vertical cobar complex of
   a valid complex without differential in degree 1 is valid *)
let VALID_VERTICAL_COBAR = prove
 (`!c. valid_complex c /\ degree_one_cycles c
       ==> valid_complex (vertical_cobar c)`,
  HOLE_TAC);;

(* Theorem cobar, bp-m8.tex: the cobar construction of a valid
   coalgebra whose complex has no differential in degree 1 is valid *)
let VALID_COBAR = prove
 (`!clgb. valid_coalgebra clgb /\
          degree_one_cycles (coalgebra_complex clgb)
          ==> valid_complex (cobar clgb)`,
  HOLE_TAC);;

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
  HOLE_TAC);;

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
  HOLE_TAC);;
