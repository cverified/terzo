(* Combinations: the elements of the free abelian group C_n on the
   generators of degree n, as sorted lists of terms (coefficient,
   generator).  Kenzo: combinations.lisp. *)

open Integers
open Datatypes
open Order

(* the zero of C_n *)
let zero_combination (n : int) : combination = Cmbn (n, [])

(* the generator g of C_n as a combination *)
let generator_combination (n : int) (g : generator) : combination =
  Cmbn (n, [(1, g)])

(* the degree of a combination *)
let combination_degree (Cmbn (n, _)) : int = n

(* the terms of a combination *)
let combination_terms (Cmbn (_, l)) : (int * generator) list = l

(* whether a combination is zero *)
let combination_is_zero (Cmbn (_, l)) : bool =
  match l with [] -> true | _ :: _ -> false

(* the sum of two sorted term lists, again sorted, without zero
   coefficients.  The terms are collected in reverse order in an
   accumulator, so that the recursion is a loop: combinations can have
   hundreds of thousands of terms.  By recursion on the total length *)
let rec add_terms_loop (l : (int * generator) list)
    (m : (int * generator) list) (acc : (int * generator) list)
  : (int * generator) list =
  match l, m with
  | [], _ -> List.rev_append acc m
  | _, [] -> List.rev_append acc l
  | (a, g) :: l', (b, h) :: m' ->
    let c = compare_generator g h in
    if c < 0 then add_terms_loop l' m ((a, g) :: acc)
    else if c > 0 then add_terms_loop l m' ((b, h) :: acc)
    else
      let s = add_int a b in
      if s = 0 then add_terms_loop l' m' acc
      else add_terms_loop l' m' ((s, g) :: acc)

(* the sum of two sorted term lists: add_terms_loop with an empty
   accumulator *)
let add_terms (l : (int * generator) list) (m : (int * generator) list)
  : (int * generator) list =
  add_terms_loop l m []

(* the sum of two elements of C_n; the degrees must agree.  Kenzo: 2cmbn-add *)
let add_combinations (Cmbn (m, l)) (Cmbn (n, k)) : combination =
  if m <> n then invalid_arg "add_combinations: different degrees"
  else Cmbn (m, add_terms l k)

(* c times a term list *)
let scale_terms (c : int) (l : (int * generator) list)
  : (int * generator) list =
  if c = 0 then []
  else List.rev (List.rev_map (fun (a, g) -> (multiply_int c a, g)) l)

(* c times a combination.  Kenzo: n-cmbn *)
let scale_combination (c : int) (Cmbn (n, l)) : combination =
  Cmbn (n, scale_terms c l)

(* the opposite of a combination.  Kenzo: cmbn-opps *)
let negate_combination (x : combination) : combination =
  scale_combination (-1) x

(* the difference of two elements of C_n.  Kenzo: 2cmbn-sbtr *)
let subtract_combinations (x : combination) (y : combination)
  : combination =
  add_combinations x (negate_combination y)

(* merging the adjacent terms with equal generators of a term list
   sorted by generators (not necessarily strictly), with an accumulator
   as in add_terms; by recursion on the list *)
let rec merge_sorted_terms_loop (l : (int * generator) list)
    (acc : (int * generator) list) : (int * generator) list =
  match l with
  | [] -> List.rev acc
  | (a, g) :: (b, h) :: l' when equal_generator g h ->
    merge_sorted_terms_loop ((add_int a b, g) :: l') acc
  | (a, g) :: l' ->
    if a = 0 then merge_sorted_terms_loop l' acc
    else merge_sorted_terms_loop l' ((a, g) :: acc)

(* the merge of a sorted term list: merge_sorted_terms_loop with an
   empty accumulator *)
let merge_sorted_terms (l : (int * generator) list)
  : (int * generator) list =
  merge_sorted_terms_loop l []

(* the normal form of an arbitrary list of terms: sorted, merged and
   without zero coefficients *)
let normalize_terms (l : (int * generator) list) : (int * generator) list =
  merge_sorted_terms
    (List.stable_sort (fun (_, g) (_, h) -> compare_generator g h) l)

(* the element of C_n with the given terms, in any order and possibly
   with repetitions and zero coefficients.  Kenzo: make-cmbn with
   normalization *)
let combination_of_terms (n : int) (l : (int * generator) list)
  : combination =
  Cmbn (n, normalize_terms l)

(* the sum of a list of elements of C_n *)
let sum_combinations (n : int) (l : combination list) : combination =
  Cmbn (n,
        normalize_terms
          (List.concat_map
             (fun (Cmbn (m, k)) ->
               if m <> n then invalid_arg "sum_combinations: degree"
               else k)
             l))

(* the coefficient of a generator in a combination *)
let coefficient (Cmbn (_, l)) (g : generator) : int =
  match List.find_opt (fun (_, h) -> equal_generator g h) l with
  | Some (a, _) -> a
  | None -> 0

(* the linear extension of a map on generators of degree n, raising the
   degree by k, applied to an element of C_n: sum of a_i f(g_i).  The
   values f n g_i must have degree n + k. *)
let linear_extension (k : int) (f : int -> generator -> combination)
    (Cmbn (n, l)) : combination =
  match l with
  | [] -> Cmbn (n + k, [])
  | [(1, g)] ->
    let (Cmbn (m, _) as v) = f n g in
    if m <> n + k then invalid_arg "linear_extension: degree" else v
  | _ ->
    Cmbn (n + k,
          normalize_terms
            (List.concat_map
               (fun (a, g) ->
                  let (Cmbn (m, t)) = f n g in
                  if m <> n + k then invalid_arg "linear_extension: degree"
                  else scale_terms a t)
               l))

(* the generators that occur in a combination *)
let combination_generators (Cmbn (_, l)) : generator list =
  List.map snd l
