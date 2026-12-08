(* ========================================================================= *)
(* The bar construction of an algebra, of reductions and of equivalences,  *)
(* and the effective homology of the bar construction                       *)
(* (terzo-ocaml/src/bar.ml).  Kenzo: bar.lisp.                               *)
(*                                                                           *)
(* A generator of Bar A in degree n is a bar word                            *)
(* Abar [Deg d1 a1; ...; Deg dk ak] with ai in A_di, di >= 1 and             *)
(* n = (d1 + 1) + ... + (dk + 1); Kenzo stores di + 1.  The signs follow     *)
(* Kenzo.                                                                    *)
(* ========================================================================= *)

needs "port/algebras.ml";;

(* the degree in the bar construction of a word *)
let bar_word_degree = new_definition
  `bar_word_degree l =
     list_fold_left
       (\acc x. match x with Deg d y -> add_int acc (d + &1))
       (&0) l`;;

(* the letter Deg d a times each word of a combination of bar words,
   for a combination x of A_d.  A term whose generator is not a bar
   word (OCaml raises Invalid_argument) gets the coefficient 0, so that
   combination_of_terms drops it.  Kenzo: cmbn-abar-cmbn-tnpr *)
let bar_prefix = new_definition
  `bar_prefix x y =
     match x with
       Cmbn d l ->
         match y with
           Cmbn m k ->
             combination_of_terms (d + &1 + m)
               (list_concat_map (\(a,c).
                  MAP (\(b,w).
                         match w with
                           Abar ws ->
                             (multiply_int a b,Abar (CONS (Deg d c) ws))
                         | _ -> (&0,w))
                    k)
                  l)`;;

(* the letter first times each word of a combination of bar words *)
let bar_prefix_letter = new_definition
  `bar_prefix_letter first y =
     match first with
       Deg d a -> bar_prefix (generator_combination d a) y`;;

(* the differential of the vertical bar complex of A on the word l of
   degree n, induced by the differential of A:
     d [a1 | w] = - [d a1 | w] + (-1)^(d1 + 1) [a1 | d w];
   by recursion on the word.  Kenzo: bar-intr-vrtc-dffr *)
let vertical_bar_word_differential = new_recursive_definition
  list_RECURSION
  `(vertical_bar_word_differential a n [] =
      zero_combination (n - &1)) /\
   (vertical_bar_word_differential a n (CONS first rest) =
      match first with
        Deg d1 a1 ->
          let m = n - (d1 + &1) in
          add_combinations
            (negate_combination
               (bar_prefix (differential a d1 a1)
                  (generator_combination m (Abar rest))))
            (scale_combination (sign_power (d1 + &1))
               (bar_prefix_letter first
                  (vertical_bar_word_differential a m rest))))`;;

(* the vertical bar complex of A: the bar words with the differential
   induced by the differential of A.  On a generator that is not a bar
   word (OCaml raises Invalid_argument) the differential is the zero
   combination.  Kenzo: vrtc-bar of a chain complex *)
let vertical_bar = new_definition
  `vertical_bar a =
     let member = \n g.
       match g with
         Abar l ->
           ALL (\x. match x with
                       Deg d y -> d >= &1 /\ complex_member a d y)
             l /\
           bar_word_degree l = n
       | _ -> F in
     chain_complex member (\n g.
       match g with
         Abar l -> vertical_bar_word_differential a n l
       | _ -> zero_combination (n - &1))`;;

(* the horizontal differential of the bar construction of an algebra
   with the product mu on the word l of degree n:
     d [a1 | a2 | w] = (-1)^(d1 + 1) ([a1 a2 | w] + [a1 | d [a2 | w]]),
   d [a1] = 0; by recursion on the word.  Kenzo: bar-intr-hrzn-dffr *)
let horizontal_bar_word_differential = new_recursive_definition
  list_RECURSION
  `(horizontal_bar_word_differential mu n [] =
      zero_combination (n - &1)) /\
   (horizontal_bar_word_differential mu n (CONS first rest1) =
      match rest1 with
        [] -> zero_combination (n - &1)
      | CONS second rest2 ->
          match first with
            Deg d1 a1 ->
              match second with
                Deg d2 a2 ->
                  let sign = sign_power (d1 + &1) in
                  let product =
                    apply_map_generator mu (d1 + d2)
                      (Tnpr (Deg d1 a1) (Deg d2 a2)) in
                  scale_combination sign
                    (add_combinations
                       (bar_prefix_letter first
                          (horizontal_bar_word_differential mu
                             (n - d1 - &1) rest1))
                       (bar_prefix product
                          (generator_combination (bar_word_degree rest2)
                             (Abar rest2)))))`;;

(* the horizontal differential of the bar construction of an algebra, on
   the given vertical bar complex v (on a generator that is not a bar
   word, OCaml raises Invalid_argument; here the zero combination) *)
let horizontal_bar_differential = new_definition
  `horizontal_bar_differential v alg =
     let mu = algebra_product alg in
     map_on_generators v v (-- &1) (\n g.
       match g with
         Abar l -> horizontal_bar_word_differential mu n l
       | _ -> zero_combination (n - &1))`;;

(* the bar construction of an algebra, with the given vertical bar
   complex of its chain complex.  Kenzo: bar of an algebra *)
let bar_of_vertical = new_definition
  `bar_of_vertical v alg =
     perturbed_complex v (horizontal_bar_differential v alg)`;;

(* the bar construction of an algebra *)
let bar = new_definition
  `bar alg = bar_of_vertical (vertical_bar (algebra_complex alg)) alg`;;

(* the vertical bar of a linear map f : A -> B of degree 0, between the
   given vertical bar complexes: the word [a1 | ... | ak] goes to the
   product of the f ai (on a generator that is not a bar word, OCaml
   raises Invalid_argument; here the zero combination).  Kenzo:
   vrtc-bar of a morphism *)
let bar_map = new_definition
  `bar_map source target f =
     map_on_generators source target (&0) (\n g.
       match g with
         Abar l ->
           ITLIST (\x acc.
                     match x with
                       Deg d a ->
                         bar_prefix (apply_map_generator f d a) acc)
             l (generator_combination (&0) (Abar []))
       | _ -> zero_combination n)`;;

(* the vertical bar of a homotopy h with g f on the word l of degree n:
     h [a1 | w] = - [h a1 | w] + (-1)^(d1 + 1) [gf a1 | h w];
   by recursion on the word.  Kenzo: hmtp-vrtc-bar *)
let bar_word_homotopy = new_recursive_definition list_RECURSION
  `(bar_word_homotopy h gf n [] = zero_combination (n + &1)) /\
   (bar_word_homotopy h gf n (CONS first rest) =
      match first with
        Deg d1 a1 ->
          let m = n - d1 - &1 in
          add_combinations
            (negate_combination
               (bar_prefix (apply_map_generator h d1 a1)
                  (generator_combination m (Abar rest))))
            (scale_combination (sign_power (d1 + &1))
               (bar_prefix (apply_map_generator gf d1 a1)
                  (bar_word_homotopy h gf m rest))))`;;

(* the vertical bar of a homotopy h with g f, on the given vertical bar
   complex (on a generator that is not a bar word, OCaml raises
   Invalid_argument; here the zero combination) *)
let bar_homotopy = new_definition
  `bar_homotopy v h gf =
     if map_is_zero h then zero_map v v (&1)
     else
       map_on_generators v v (&1) (\n g.
         match g with
           Abar l -> bar_word_homotopy h gf n l
         | _ -> zero_combination (n + &1))`;;

(* the vertical bar of a reduction, between the given vertical bar
   complexes of its top and bottom.  Kenzo: vrtc-bar of a reduction *)
let bar_reduction = new_definition
  `bar_reduction top bottom r =
     match r with
       Rdct c d f g h ->
         Rdct top bottom (bar_map top bottom f) (bar_map bottom top g)
           (bar_homotopy top h (compose_maps g f))`;;

(* the vertical bar of an equivalence, with the given vertical bar
   complexes of its left and right complexes.  Kenzo: vrtc-bar of a
   homotopy equivalence *)
let bar_equivalence = new_definition
  `bar_equivalence left right e =
     match e with
       Hmeq l r ->
         let top = vertical_bar (reduction_top l) in
         Hmeq (bar_reduction top left l) (bar_reduction top right r)`;;

(* the bar words of degree n with letters from a basis of each degree
   (at least 1); by recursion on n, each letter having degree at least
   two in the bar construction (the letters have degrees d from 1 to
   n - 1, so the rest has degree n - d - 1 < n; for n < 0 there are no
   letters).  Kenzo: bar-basis *)
let BAR_WORDS_EXIST = prove
 (`?bar_words.
     !b n. bar_words b n =
       if n = &0 then [[]]
       else
         list_concat_map (\d.
             list_concat_map (\a.
                 MAP (\w. CONS (Deg d a) w) (bar_words b (n - d - &1)))
               (b d))
           (list_init (max (&0) (n - &1)) (\k. k + &1))`,
  let LIST_INIT_NUM_MEM = prove
   (`!k (f:int->int) x. MEM x (list_init_num k f)
                        ==> ?i. i < k /\ x = f (&i)`,
    INDUCT_TAC THEN REWRITE_TAC[list_init_num; MEM; MEM_APPEND] THEN
    REPEAT STRIP_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPECL [`f:int->int`; `x:int`]) THEN
      ASM_REWRITE_TAC[] THEN
      MESON_TAC[ARITH_RULE `i < k ==> i < SUC k`];
      EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC]) in
  let LIST_CONCAT_MAP_EXT = prove
   (`!(f:A->B list) g l. (!x. MEM x l ==> f x = g x)
                         ==> list_concat_map f l = list_concat_map g l`,
    GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
    REWRITE_TAC[list_concat_map; MEM] THEN REPEAT STRIP_TAC THEN
    BINOP_TAC THEN ASM_SIMP_TAC[]) in
  MP_TAC(ISPEC
   `\f (b:int->generator list,n:int).
       if n = &0 then [[]]
       else
         list_concat_map (\d.
             list_concat_map (\a.
                 MAP (\w. CONS (Deg d a) w) (f (b,n - d - &1)))
               (b d))
           (list_init (max (&0) (n - &1)) (\k. k + &1))`
   (MATCH_MP WF_REC (ISPEC
      `\(b:int->generator list,n:int). num_of_int n` WF_MEASURE))) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; MEASURE] THEN
    MAP_EVERY X_GEN_TAC
     [`f:(int->generator list)#int->(graded_generator list)list`;
      `g:(int->generator list)#int->(graded_generator list)list`;
      `b:int->generator list`; `n:int`] THEN
    DISCH_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC LIST_CONCAT_MAP_EXT THEN X_GEN_TAC `d:int` THEN
    REWRITE_TAC[list_init] THEN COND_CASES_TAC THEN
    REWRITE_TAC[MEM] THEN
    DISCH_THEN(MP_TAC o MATCH_MP LIST_INIT_NUM_MEM) THEN
    DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC LIST_CONCAT_MAP_EXT THEN X_GEN_TAC `a:generator` THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN AP_TERM_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC NUM_OF_INT_LT THEN
    SUBGOAL_THEN `&i < max (&0) (n - &1)` MP_TAC THENL
     [SUBGOAL_THEN
       `&(num_of_int (max (&0) (n - &1))) = max (&0) (n - &1)`
       (SUBST1_TAC o SYM) THENL
       [MATCH_MP_TAC INT_OF_NUM_OF_INT THEN INT_ARITH_TAC;
        ASM_REWRITE_TAC[INT_OF_NUM_LT]];
      INT_ARITH_TAC];
    DISCH_THEN(X_CHOOSE_TAC
      `f:(int->generator list)#int->(graded_generator list)list`) THEN
    EXISTS_TAC `\b n. (f:(int->generator list)#int->
                         (graded_generator list)list) (b,n)` THEN
    REPEAT GEN_TAC THEN REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THEN
    CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN REFL_TAC]);;

let bar_words = new_specification ["bar_words"] BAR_WORDS_EXIST;;

(* the vertical bar complex of an effective complex as an effective
   complex *)
let effective_vertical_bar = new_definition
  `effective_vertical_bar e =
     effective_chain_complex (vertical_bar (effective_complex e))
       (\n. if n < &0 then []
            else MAP (\w. Abar w) (bar_words (basis e) n))`;;

(* the bound of the perturbation series of the bar construction: the
   horizontal differential removes a letter, the vertical homotopy keeps
   the number of letters (on a generator that is not a bar word, OCaml
   raises Invalid_argument; here 0) *)
let bar_bound = new_definition
  `bar_bound (n:int) g =
     match g with
       Abar l -> list_length l + &1
     | _ -> &0`;;

(* the effective homology of the bar construction of an algebra, from an
   effective homology of its complex, with the bar complex given: the
   vertical bar of the equivalence, perturbed by the horizontal
   differential.  Kenzo: bar of a homotopy equivalence *)
let bar_efhm = new_definition
  `bar_efhm alg bar_c efhm =
     match efhm with
       Efhm e b ->
         let left = vertical_bar (equivalence_left e) in
         let eb = effective_vertical_bar b in
         let ve = bar_equivalence left (effective_complex eb) e in
         let delta = horizontal_bar_differential left alg in
         let pe =
           perturb_equivalence_with_left ve (Pert delta bar_bound) bar_c
             bar_bound bar_bound in
         Efhm pe (effective_chain_complex (equivalence_right pe)
                    (basis eb))`;;
