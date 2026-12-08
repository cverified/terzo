(* ========================================================================= *)
(* Combinations (terzo-ocaml/src/combinations.ml): the elements of the free *)
(* abelian group C_n on the generators of degree n, as sorted lists of       *)
(* terms (coefficient, generator).  Kenzo: combinations.lisp.                *)
(* ========================================================================= *)

needs "port/order.ml";;

(* the zero of C_n *)
let zero_combination = new_definition
  `zero_combination n = Cmbn n []`;;

(* the generator g of C_n as a combination *)
let generator_combination = new_definition
  `generator_combination n g = Cmbn n [(&1,g)]`;;

(* the degree of a combination *)
let combination_degree = new_recursive_definition combination_RECURSION
  `combination_degree (Cmbn n l) = n`;;

(* the terms of a combination *)
let combination_terms = new_recursive_definition combination_RECURSION
  `combination_terms (Cmbn n l) = l`;;

(* whether a combination is zero *)
let combination_is_zero = new_recursive_definition combination_RECURSION
  `combination_is_zero (Cmbn n l) <=> l = []`;;

(* the sum of two sorted term lists, again sorted, without zero
   coefficients.  The terms are collected in reverse order in an
   accumulator, so that the recursion is a loop: combinations can have
   hundreds of thousands of terms.  By recursion on the total length *)
let add_terms_loop = define
  `(add_terms_loop [] m acc = list_rev_append acc m) /\
   (add_terms_loop (CONS p l) [] acc = list_rev_append acc (CONS p l))
     /\
   (add_terms_loop (CONS (a,g) l) (CONS (b,h) m) acc =
      let c = compare_generator g h in
      if c < &0 then add_terms_loop l (CONS (b,h) m) (CONS (a,g) acc)
      else if c > &0 then add_terms_loop (CONS (a,
        g) l) m (CONS (b,h) acc)
      else let s = add_int a b in
           if s = &0 then add_terms_loop l m acc
           else add_terms_loop l m (CONS (s,g) acc))`;;

(* the sum of two sorted term lists: add_terms_loop with an empty
   accumulator *)
let add_terms = new_definition
  `add_terms l m = add_terms_loop l m []`;;

(* the sum of two elements of C_n; the degrees must agree (OCaml raises
   Invalid_argument otherwise; here the degree is the first one).
   Kenzo: 2cmbn-add *)
let add_combinations = new_recursive_definition combination_RECURSION
  `add_combinations (Cmbn m l) y =
     match y with Cmbn n k -> Cmbn m (add_terms l k)`;;

(* c times a term list *)
let scale_terms = new_definition
  `scale_terms c (l:(int#generator)list) =
     if c = &0 then []
     else REVERSE (list_rev_map (\(a,g). (multiply_int c a,g)) l)`;;

(* c times a combination.  Kenzo: n-cmbn *)
let scale_combination = new_recursive_definition combination_RECURSION
  `scale_combination c (Cmbn n l) = Cmbn n (scale_terms c l)`;;

(* the opposite of a combination.  Kenzo: cmbn-opps *)
let negate_combination = new_definition
  `negate_combination x = scale_combination (-- &1) x`;;

(* the difference of two elements of C_n.  Kenzo: 2cmbn-sbtr *)
let subtract_combinations = new_definition
  `subtract_combinations x y = add_combinations x
    (negate_combination y)`;;

(* merging the adjacent terms with equal generators of a term list sorted
   by generators (not necessarily strictly), with an accumulator as in
   add_terms; by recursion on the list.  The guard of the second OCaml
   case is the first test of the third clause *)
let merge_sorted_terms_loop = define
  `(merge_sorted_terms_loop [] acc = REVERSE acc) /\
   (merge_sorted_terms_loop [(a,g)] acc =
      if a = &0 then merge_sorted_terms_loop [] acc
      else merge_sorted_terms_loop [] (CONS (a,g) acc)) /\
   (merge_sorted_terms_loop (CONS (a,g) (CONS (b,h) l)) acc =
      if equal_generator g h
      then merge_sorted_terms_loop (CONS (add_int a b,g) l) acc
      else if a = &0 then merge_sorted_terms_loop (CONS (b,h) l) acc
      else merge_sorted_terms_loop (CONS (b,h) l) (CONS (a,g) acc))`;;

(* the merge of a sorted term list: merge_sorted_terms_loop with an
   empty accumulator *)
let merge_sorted_terms = new_definition
  `merge_sorted_terms l = merge_sorted_terms_loop l []`;;

(* the normal form of an arbitrary list of terms: sorted, merged and
   without zero coefficients *)
let normalize_terms = new_definition
  `normalize_terms (l:(int#generator)list) =
     merge_sorted_terms
       (list_stable_sort (\(a:int,g) (b:int,
         h). compare_generator g h) l)`;;

(* the element of C_n with the given terms, in any order and possibly
   with repetitions and zero coefficients.  Kenzo: make-cmbn with
   normalization *)
let combination_of_terms = new_definition
  `combination_of_terms n l = Cmbn n (normalize_terms l)`;;

(* the sum of a list of elements of C_n (OCaml raises Invalid_argument
   for an element of another degree; here its terms are used) *)
let sum_combinations = new_definition
  `sum_combinations n l =
     Cmbn n (normalize_terms (list_concat_map combination_terms l))`;;

(* the coefficient of a generator in a combination *)
let coefficient = new_recursive_definition combination_RECURSION
  `coefficient (Cmbn n l) g =
     match list_find_opt (\(a:int,h). equal_generator g h) l with
       SOME (a,h) -> a
     | NONE -> &0`;;

(* the linear extension of a map on generators of degree n, raising the
   degree by k, applied to an element of C_n: sum of a_i f(g_i).  The
   values f n g_i must have degree n + k (OCaml raises Invalid_argument
   otherwise; here the value is used as it is) *)
let linear_extension = new_recursive_definition combination_RECURSION
  `linear_extension k f (Cmbn n l) =
     if l = [] then Cmbn (n + k) []
     else if l = [(&1,SND (HD l))] then f n (SND (HD l))
     else Cmbn (n + k)
            (normalize_terms
               (list_concat_map
                  (\(a,g). scale_terms a (combination_terms (f n
                    g))) l))`;;

(* the generators that occur in a combination *)
let combination_generators = new_recursive_definition
  combination_RECURSION
  `combination_generators (Cmbn n l) = MAP SND l`;;
