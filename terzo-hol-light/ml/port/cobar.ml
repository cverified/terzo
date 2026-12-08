(* ========================================================================= *)
(* The cobar construction of a coalgebra, of reductions and of              *)
(* equivalences, and the effective homology of the cobar construction        *)
(* (terzo-ocaml/src/cobar.ml).  Kenzo: cobar.lisp.                           *)
(*                                                                           *)
(* A generator of Cobar C in degree n is a cobar word                        *)
(* Allp [Deg d1 c1; ...; Deg dk ck] with ci in C_di, di >= 1 and             *)
(* n = (d1 - 1) + ... + (dk - 1); Kenzo stores di - 1.  For the chains of    *)
(* a 1-reduced simplicial set di >= 2, as C_1 = 0.  The signs follow Kenzo.  *)
(* ========================================================================= *)

needs "port/coalgebras.ml";;
needs "port/reductions.ml";;

(* the degree in the cobar construction of a word *)
let cobar_word_degree = new_definition
  `cobar_word_degree l =
     list_fold_left (\acc x. match x with Deg d y -> add_int
       acc (d - &1))
       (&0) l`;;

(* the letter Deg d c times each word of a combination of cobar words,
   for a combination x of C_d: the combination of the words c :: w.  A
   term whose generator is not a cobar word (OCaml raises
   Invalid_argument) gets the coefficient 0, so that
   combination_of_terms drops it.  Kenzo: cmbn-allp-cmbn-tnpr *)
let cobar_prefix = new_definition
  `cobar_prefix x y =
     match x with
       Cmbn d l ->
         match y with
           Cmbn m k ->
             combination_of_terms ((d - &1) + m)
               (list_concat_map (\(a,c).
                  MAP (\(b,w).
                         match w with
                           Allp ws ->
                             (multiply_int a b,Allp (CONS (Deg d c) ws))
                         | _ -> (&0,w))
                    k)
                  l)`;;

(* the combination of the words in which the given word is prefixed by
   the letters l, with the same coefficients (a term whose generator is
   not a cobar word gets the coefficient 0, as in cobar_prefix) *)
let prefix_letters = new_definition
  `prefix_letters l y =
     match y with
       Cmbn m k ->
         combination_of_terms (cobar_word_degree l + m)
           (MAP (\(b,w).
                   match w with
                     Allp ws -> (b,Allp (APPEND l ws))
                   | _ -> (&0,w))
              k)`;;

(* the differential of the vertical cobar complex of C on the word l of
   degree n, induced by the differential of C:
     d [c1 | w] = (-1)^(|w| - 1) [d c1 | w] + (-1)^(d1 - 1) [c1 | d w]
   with |w| the number of letters of w; by recursion on the word.
   Kenzo: cobar-intr-vrtc-dffr *)
let vertical_cobar_word_differential = new_recursive_definition
  list_RECURSION
  `(vertical_cobar_word_differential c n [] = zero_combination
    (n - &1)) /\
   (vertical_cobar_word_differential c n (CONS first rest) =
      match first with
        Deg d1 c1 ->
          let m = n - (d1 - &1) in
          add_combinations
            (scale_combination (sign_power (list_length rest - &1))
               (cobar_prefix (differential c d1 c1)
                  (generator_combination m (Allp rest))))
            (scale_combination (sign_power (d1 - &1))
               (prefix_letters [first]
                  (vertical_cobar_word_differential c m rest))))`;;

(* the vertical cobar complex of C: the cobar words with the differential
   induced by the differential of C.  The letters have degree at least 1
   in C, and the differential of C must vanish in degree 1 (otherwise it
   would give letters of degree 0).  Letters of degree 1 do occur: the
   top complex of the effective homology of a loop space has generators
   of degree 1, although the chains of a 1-reduced simplicial set and
   its effective complex have none.  On a generator that is not a cobar
   word (OCaml raises Invalid_argument) the differential is the zero
   combination.  Kenzo: vrtc-cobar of a chain complex *)
let vertical_cobar = new_definition
  `vertical_cobar c =
     let member = \n g.
       match g with
         Allp l ->
           ALL (\x. match x with Deg d y -> d >= &1
             /\ complex_member c d y)
             l /\
           cobar_word_degree l = n
       | _ -> F in
     chain_complex member (\n g.
       match g with
         Allp l -> vertical_cobar_word_differential c n l
       | _ -> zero_combination (n - &1))`;;

(* the horizontal differential of the cobar construction of a coalgebra
   with the coproduct dl on the word l of degree n:
     d [c1 | w] = (-1)^(|w| - 1) sum [c' | c'' | w] + [c1 | d w]
   over the terms c' (x) c'' of the reduced coproduct of c1 (both
   degrees positive); by recursion on the word (a term of the coproduct
   that is not a tensor, where OCaml raises Invalid_argument, is
   omitted).  Kenzo: cobar-intr-hrzn-dffr *)
let horizontal_cobar_word_differential = new_recursive_definition
  list_RECURSION
  `(horizontal_cobar_word_differential dl n [] =
      zero_combination (n - &1)) /\
   (horizontal_cobar_word_differential dl n (CONS first rest) =
      match first with
        Deg d1 c1 ->
          let m = n - (d1 - &1) in
          let sign = sign_power (list_length rest - &1) in
          match apply_map_generator dl d1 c1 with
            Cmbn e terms ->
              add_combinations
                (combination_of_terms (n - &1)
                   (list_filter_map (\(a,t).
                        match t with
                          Tnpr (Deg p x) (Deg q y) ->
                            if p >= &1 /\ q >= &1 then
                              SOME (multiply_int sign a,
                                    Allp (CONS (Deg p x)
                                            (CONS (Deg q y) rest)))
                            else NONE
                        | _ -> NONE)
                      terms))
                (prefix_letters [first]
                   (horizontal_cobar_word_differential dl m rest)))`;;

(* the horizontal differential of the cobar construction of a coalgebra,
   on the given vertical cobar complex v (on a generator that is not a
   cobar word, OCaml raises Invalid_argument; here the zero
   combination) *)
let horizontal_cobar_differential = new_definition
  `horizontal_cobar_differential v clgb =
     let dl = coproduct clgb in
     map_on_generators v v (-- &1) (\n g.
       match g with
         Allp l -> horizontal_cobar_word_differential dl n l
       | _ -> zero_combination (n - &1))`;;

(* the cobar construction of a coalgebra, with the given vertical cobar
   complex of its chain complex: the sum of the vertical and horizontal
   differentials.  Kenzo: cobar of a coalgebra *)
let cobar_of_vertical = new_definition
  `cobar_of_vertical v clgb =
     perturbed_complex v (horizontal_cobar_differential v clgb)`;;

(* the cobar construction of a coalgebra *)
let cobar = new_definition
  `cobar clgb =
     cobar_of_vertical (vertical_cobar (coalgebra_complex clgb)) clgb`;;

(* the vertical cobar of a linear map f : C -> D of degree 0, between the
   given vertical cobar complexes: the word [c1 | ... | ck] goes to the
   product of the f ci (on a generator that is not a cobar word, OCaml
   raises Invalid_argument; here the zero combination).  Kenzo:
   vrtc-cobar of a morphism, mrph-vrtc-cobar-intr *)
let cobar_map = new_definition
  `cobar_map source target f =
     map_on_generators source target (&0) (\n g.
       match g with
         Allp l ->
           ITLIST (\x acc. match x with
                             Deg d c ->
                               cobar_prefix (apply_map_generator
                                 f d c) acc)
             l (generator_combination (&0) (Allp []))
       | _ -> zero_combination n)`;;

(* the terms of the vertical cobar of a homotopy h with g f on a word
   of degree e, by recursion on the letters rest that are left, before
   being the letters already passed, in reverse order: for the first
   letter c of rest, the letters of before (in their order), h c, and
   g f of the letters after c, with the sign (-1)^(e + #{letters of rest
   with dl - 1 even}) (OCaml tests the parity with (dl - 1) land 1 = 0,
   here (dl - 1) rem 2 = 0).  Kenzo: hmtp-vrtc-cobar *)
let cobar_homotopy_terms = new_recursive_definition list_RECURSION
  `(cobar_homotopy_terms h gf e before [] = []) /\
   (cobar_homotopy_terms h gf e before (CONS first after) =
      match first with
        Deg d c ->
          let evens =
            list_length
              (FILTER (\x. match x with Deg dl y -> (dl - &1)
                rem &2 = &0)
                 (CONS first after)) in
          let tail =
            ITLIST (\x acc. match x with
                              Deg dl cl ->
                                cobar_prefix
                                  (apply_map_generator gf dl cl)
                                  acc)
              after (generator_combination (&0) (Allp [])) in
          CONS (scale_combination (sign_power (e + evens))
                  (prefix_letters (REVERSE before)
                     (cobar_prefix (apply_map_generator h d c) tail)))
               (cobar_homotopy_terms h gf e (CONS (Deg d c) before)
                  after))`;;

(* the vertical cobar of a homotopy h with g f, on the given vertical
   cobar complex: the word [c1 | ... | ck] of degree n goes to the sum
   over j of the words [c1 | ... | c(j-1) | h cj | gf c(j+1) | ... |
   gf ck] with the sign (-1)^(e + #{l >= j : dl - 1 even}), e the sum
   of the dl - 1 (on a generator that is not a cobar word, OCaml raises
   Invalid_argument; here the zero combination).  Kenzo:
   hmtp-vrtc-cobar *)
let cobar_homotopy = new_definition
  `cobar_homotopy v h gf =
     if map_is_zero h then zero_map v v (&1)
     else
       map_on_generators v v (&1) (\n g.
         match g with
           Allp l ->
             sum_combinations (n + &1)
               (cobar_homotopy_terms h gf (cobar_word_degree l) [] l)
         | _ -> zero_combination (n + &1))`;;

(* the vertical cobar of a reduction, between the given vertical cobar
   complexes of its top and bottom.  Kenzo: vrtc-cobar of a reduction *)
let cobar_reduction = new_definition
  `cobar_reduction top bottom r =
     match r with
       Rdct c d f g h ->
         Rdct top bottom (cobar_map top bottom f) (cobar_map
           bottom top g)
           (cobar_homotopy top h (compose_maps g f))`;;

(* the vertical cobar of an equivalence, with the given vertical cobar
   complexes of its left and right complexes.  Kenzo: vrtc-cobar of a
   homotopy equivalence *)
let cobar_equivalence = new_definition
  `cobar_equivalence left right e =
     match e with
       Hmeq l r ->
         let top = vertical_cobar (reduction_top l) in
         Hmeq (cobar_reduction top left l) (cobar_reduction top
           right r)`;;

(* the cobar words of degree n with letters from a basis of each degree
   (at least 2); by recursion on n, each letter having degree at least
   one in the cobar construction (the letters have degrees d from 2 to
   n + 1, so the rest has degree n - d + 1 < n; for n < 0 there are no
   letters: OCaml's List.init raises Invalid_argument there, but
   cobar_words is not called with a negative degree) *)
let COBAR_WORDS_EXIST = prove
 (`?cobar_words.
     !b n. cobar_words b n =
       if n = &0 then [[]]
       else
         list_concat_map (\d.
             list_concat_map (\c.
                 MAP (\w. CONS (Deg d c) w) (cobar_words b
                   (n - d + &1)))
               (b d))
           (list_init n (\k. k + &2))`,
  let LIST_INIT_NUM_MEM = prove
   (`!k (f:int->int) x. MEM x (list_init_num k f)
                        ==> ?i. i < k /\ x = f (&i)`,
    INDUCT_TAC THEN REWRITE_TAC[list_init_num; MEM; MEM_APPEND] THEN
    REPEAT STRIP_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPECL [`f:int->int`; `x:int`]) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[ARITH_RULE `i < k
        ==> i < SUC k`];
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
             list_concat_map (\c.
                 MAP (\w. CONS (Deg d c) w) (f (b,n - d + &1)))
               (b d))
           (list_init n (\k. k + &2))`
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
    SUBGOAL_THEN `&i < n` MP_TAC THENL
     [SUBGOAL_THEN `&(num_of_int n) = n` (SUBST1_TAC o SYM) THENL
       [MATCH_MP_TAC INT_OF_NUM_OF_INT THEN ASM_ARITH_TAC;
        ASM_REWRITE_TAC[INT_OF_NUM_LT]];
      INT_ARITH_TAC];
    DISCH_THEN(X_CHOOSE_TAC
      `f:(int->generator list)#int->(graded_generator list)list`) THEN
    EXISTS_TAC `\b n. (f:(int->generator list)#int->
                         (graded_generator list)list) (b,n)` THEN
    REPEAT GEN_TAC THEN REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THEN
    CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN REFL_TAC]);;

(* the cobar words of degree n with letters from a basis of each degree
   (at least 2): the equations of COBAR_WORDS_EXIST above *)
let cobar_words = new_specification ["cobar_words"] COBAR_WORDS_EXIST;;

(* the vertical cobar complex of an effective complex E with E_1 = 0
   (the words do not use E_0), as an effective complex (when E_1 is
   not empty, OCaml raises Invalid_argument; here the vertical cobar
   complex with the empty basis).  Kenzo: cobar-basis *)
let effective_vertical_cobar = new_definition
  `effective_vertical_cobar e =
     match basis e (&1) with
       CONS x l ->
         effective_chain_complex (vertical_cobar (effective_complex e))
           (\n. [])
     | [] ->
         effective_chain_complex (vertical_cobar (effective_complex e))
           (\n. if n < &0 then []
                else MAP (\w. Allp w) (cobar_words (basis e) n))`;;

(* the bound of the perturbation series of the cobar construction: the
   horizontal differential adds a letter, and all letters produced have
   degree at least one in the cobar construction (on a generator that is
   not a cobar word, OCaml raises Invalid_argument; here 0) *)
let cobar_bound = new_definition
  `cobar_bound n g =
     match g with
       Allp l -> int_max (&1) ((n - list_length l) + &1)
     | _ -> &0`;;

(* the effective homology of the cobar construction of a coalgebra, from
   an effective homology of its complex, with the cobar complex given:
   the vertical cobar of the equivalence, perturbed by the horizontal
   differential.  Kenzo: cobar of a homotopy equivalence *)
let cobar_efhm = new_definition
  `cobar_efhm clgb cobar_c efhm =
     match efhm with
       Efhm e b ->
         let left = vertical_cobar (equivalence_left e) in
         let eb = effective_vertical_cobar b in
         let ve = cobar_equivalence left (effective_complex eb) e in
         let dl = horizontal_cobar_differential left clgb in
         let pe =
           perturb_equivalence_with_left ve (Pert dl
             cobar_bound) cobar_c
             cobar_bound cobar_bound in
         Efhm pe (effective_chain_complex (equivalence_right pe)
                    (basis eb))`;;
