(* ========================================================================= *)
(* The bar construction (blueprint, section "M7", subsection "The bar       *)
(* construction"): bar words, the vertical bar complex and the bar          *)
(* construction of an algebra are valid, the bar of a reduction and of an   *)
(* equivalence, and the effective homology of the bar construction.         *)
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
                                         (tensor_frag d e x (frag_of y)))
                                      (frag_of (Abar ws'))))
                      | _ -> frag_0) w`;;

(* the chains of words of exactly j letters *)
let bar_letters = new_definition
  `bar_letters j =
     {c | !v. v IN frag_support c ==> ?l. v = Abar l /\ LENGTH l = j}`;;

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
           (!w. complex_member (vertical_bar a) (&0) w <=> w = Abar []) /\
           (!d m x y.
              &1 <= d /\ combination_in (complex_member a) d x /\
              combination_in (complex_member (vertical_bar a)) m y
              ==> combination_in (complex_member (vertical_bar a))
                    (d + &1 + m) (bar_prefix x y) /\
                  chain_of (bar_prefix x y) =
                  bar_prefix_frag d (chain_of x) (chain_of y))`,
  HOLE_TAC);;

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
            (frag_neg (bar_prefix_frag (d - &1) (SND (complex_of a) d x) w))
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
            (map_frag (bar_map (vertical_bar a) (vertical_bar b) f) m w)) /\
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
          frag_add (frag_neg (bar_prefix_frag (d + &1) (map_frag h d x) w))
            (frag_cmul (sign_power (d + &1))
               (bar_prefix_frag d (map_frag gf d x)
                  (map_frag (bar_homotopy (vertical_bar a) h gf) m w)))) /\
   (!v h gf. map_frag (bar_homotopy v h gf) (&0) (frag_of (Abar [])) =
             frag_0)`,
  HOLE_TAC);;

(* (c) d_v, the bar of a map and the bar of a homotopy keep the number of
   letters of a word, and d_h lowers it by one and is 0 on the words of
   at most one letter *)
let BAR_WORDS_LETTERS = prove
 (`!a alg b f h gf n l.
     valid_complex a /\ degree_one_cycles a /\
     valid_algebra alg /\ algebra_complex alg = a /\
     valid_map f /\ map_source f = a /\ map_target f = b /\
     map_degree f = &0 /\
     valid_map h /\ map_source h = a /\ map_target h = a /\
     map_degree h = &1 /\
     valid_map gf /\ map_source gf = a /\ map_target gf = a /\
     map_degree gf = &0 /\
     complex_member (vertical_bar a) n (Abar l)
     ==> SND (complex_of (vertical_bar a)) n (frag_of (Abar l)) IN
         bar_letters (LENGTH l) /\
         map_frag (bar_map (vertical_bar a) (vertical_bar b) f) n
           (frag_of (Abar l)) IN bar_letters (LENGTH l) /\
         map_frag (bar_homotopy (vertical_bar a) h gf) n
           (frag_of (Abar l)) IN bar_letters (LENGTH l) /\
         map_frag (horizontal_bar_differential (vertical_bar a) alg) n
           (frag_of (Abar l)) IN bar_letters (LENGTH l - 1) /\
         (LENGTH l <= 1
          ==> map_frag (horizontal_bar_differential (vertical_bar a) alg) n
                (frag_of (Abar l)) = frag_0)`,
  HOLE_TAC);;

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
  HOLE_TAC);;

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
          reduction_bottom (bar_reduction (vertical_bar c) (vertical_bar d)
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
  HOLE_TAC);;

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
                  (effective_complex (efhm_effective (bar_efhm alg (bar alg)
                     q))) n x
                ==> &0 <= n) /\
         complex_member
           (equivalence_top (efhm_equivalence (bar_efhm alg (bar alg) q))) =
         complex_member
           (vertical_bar (equivalence_top (efhm_equivalence q)))`,
  HOLE_TAC);;
