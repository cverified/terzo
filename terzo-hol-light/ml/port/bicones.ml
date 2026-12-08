(* ========================================================================= *)
(* Bicones and the composition of equivalences                               *)
(* (terzo-ocaml/src/bicones.ml).  Kenzo: bicones.lisp.                       *)
(*                                                                           *)
(* The bicone of two reductions B => C and D => C with the same bottom C    *)
(* is B_n + C_(n+1) + D_n, with the generators Bcnb b, Bcnc c, Bcnd d and   *)
(* the differential d (b, c, d) = (d b, f1 b + f2 d - d c, d d).            *)
(* ========================================================================= *)

needs "port/reductions.ml";;

(* the three parts of an element of a bicone of degree n: in B_n, C_(n+1)
   and D_n.  The canonical order puts the parts in this order.  Partial:
   only bicone generators (OCaml raises Invalid_argument on others; here
   they are left out).  Kenzo: dispatch-bicn-cmbn *)
let split_bicone_combination = new_recursive_definition
  combination_RECURSION
  `split_bicone_combination (Cmbn n terms) =
     let part = \select. list_filter_map (\(a,g).
       match select g with SOME x -> SOME (a,x) | NONE -> NONE) terms in
     (Cmbn n (part (\g. match g with Bcnb x -> SOME x | _ -> NONE)),
      Cmbn (n + &1) (part (\g. match g with Bcnc x -> SOME x |
        _ -> NONE)),
      Cmbn n (part (\g. match g with Bcnd x -> SOME x | _ -> NONE)))`;;

(* the element (b, c, d) of the bicone in degree n.  Partial: the degrees
   must fit (OCaml raises Invalid_argument; here the degree of b is
   used).  Kenzo: make-bicn-cmbn *)
let bicone_combination = new_recursive_definition combination_RECURSION
  `bicone_combination (Cmbn n b) c d =
     match c with
       Cmbn m c' ->
         match d with
           Cmbn k d' ->
             Cmbn n (APPEND (MAP (\(a,g). (a,Bcnb g)) b)
                       (APPEND (MAP (\(a,g). (a,Bcnc g)) c')
                               (MAP (\(a,g). (a,Bcnd g)) d')))`;;

(* the bicone of reductions r1 : B => C and r2 : D => C.  The
   differential of a generator that is not a bicone generator is the zero
   combination (OCaml raises Invalid_argument).  Kenzo: bicone *)
let bicone = new_definition
  `bicone r1 r2 =
     match r1 with
       Rdct b c f1 g1 h1 ->
         match r2 with
           Rdct d c2 f2 g2 h2 ->
             let member = \n g. match g with
                                  Bcnb x -> complex_member b n x
                                | Bcnc x -> complex_member c (n + &1) x
                                | Bcnd x -> complex_member d n x
                                | _ -> F in
             let dif = \n g.
               match g with
                 Bcnb x ->
                   bicone_combination (differential b n x)
                     (apply_map_generator f1 n x)
                     (zero_combination (n - &1))
               | Bcnc x ->
                   bicone_combination (zero_combination (n - &1))
                     (negate_combination (differential c (n + &1) x))
                     (zero_combination (n - &1))
               | Bcnd x ->
                   bicone_combination (zero_combination (n - &1))
                     (apply_map_generator f2 n x) (differential d n x)
               | _ -> zero_combination (n - &1) in
             chain_complex member dif`;;

(* the composite of A <<= B =>> C and C <<= D =>> E, through the bicone
   of B => C <= D: A <<= bicone =>> E.  Kenzo: cmps of equivalences *)
let compose_equivalences = new_definition
  `compose_equivalences e1 e2 =
     match e1 with
       Hmeq (Rdct b ca f1 g1 h1) (Rdct b' c f2 g2 h2) ->
         match e2 with
           Hmeq (Rdct d c' f3 g3 h3) (Rdct d' ce f4 g4 h4) ->
             let r1 = Rdct b' c f2 g2 h2 and l2 = Rdct d c' f3 g3 h3 in
             let bc = bicone r1 l2 in
             let zero_c = \x. zero_combination
                                (combination_degree x + &1) in
             let lf =
               map_on_combinations bc ca (&0) (\x.
                 let (b,c,d) = split_bicone_combination x in
                 apply_map f1 b) in
             let lg =
               map_on_combinations ca bc (&0) (\x.
                 let b = apply_map g1 x in
                 bicone_combination b (zero_c x)
                   (apply_map g3 (apply_map f2
                     (negate_combination b)))) in
             let lh =
               map_on_combinations bc bc (&1) (\x.
                 let (b,c,d) = split_bicone_combination x in
                 let b' = apply_map h1 b in
                 bicone_combination b'
                   (zero_combination (combination_degree c + &1))
                   (subtract_combinations
                      (add_combinations (apply_map g3 c)
                         (apply_map h3 d))
                      (apply_map g3 (apply_map f2 b')))) in
             let rf =
               map_on_combinations bc ce (&0) (\x.
                 let (b,c,d) = split_bicone_combination x in
                 apply_map f4 d) in
             let rg =
               map_on_combinations ce bc (&0) (\x.
                 let d = apply_map g4 x in
                 bicone_combination
                   (apply_map g2 (apply_map f3 (negate_combination d)))
                   (zero_c x) d) in
             let rh =
               map_on_combinations bc bc (&1) (\x.
                 let (b,c,d) = split_bicone_combination x in
                 let d' = apply_map h4 d in
                 bicone_combination
                   (subtract_combinations
                      (add_combinations (apply_map g2 c)
                         (apply_map h2 b))
                      (apply_map g2 (apply_map f3 d')))
                   (zero_combination (combination_degree c + &1)) d') in
             Hmeq (Rdct bc ca lf lg lh) (Rdct bc ce rf rg rh)`;;

(* the composite of a reduction r : C => C' with the effective homology
   of C': the effective homology of C, through a bicone *)
let reduction_then_efhm = new_definition
  `reduction_then_efhm r efhm =
     match efhm with
       Efhm e b -> Efhm (compose_equivalences
                           (equivalence_of_reduction r) e) b`;;
