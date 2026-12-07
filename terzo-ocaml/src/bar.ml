(* The bar construction of an algebra, of reductions and of
   equivalences, and the effective homology of the bar construction.
   Kenzo: bar.lisp.

   A generator of Bar A in degree n is a bar word
   Abar [Deg (d1, a1); ...; Deg (dk, ak)] with ai in A_di, di >= 1 and
   n = (d1 + 1) + ... + (dk + 1); Kenzo stores di + 1.  The signs follow
   Kenzo. *)

open Integers
open Datatypes
open Combinations
open Chain_complexes
open Reductions
open Algebras

(* the degree in the bar construction of a word *)
let bar_word_degree (l : graded_generator list) : int =
  List.fold_left (fun acc (Deg (d, _)) -> add_int acc (d + 1)) 0 l

(* the letter Deg (d, a) times each word of a combination of bar words,
   for a combination x of A_d.  Kenzo: cmbn-abar-cmbn-tnpr *)
let bar_prefix (x : combination) (y : combination) : combination =
  let (Cmbn (d, l)) = x and (Cmbn (m, k)) = y in
  combination_of_terms (d + 1 + m)
    (List.concat_map (fun (a, c) ->
         List.map (fun (b, w) ->
             match w with
             | Abar ws -> (multiply_int a b, Abar (Deg (d, c) :: ws))
             | _ -> invalid_arg "bar_prefix: not a bar word")
           k)
       l)

(* the letter first times each word of a combination of bar words *)
let bar_prefix_letter (first : graded_generator) (y : combination)
  : combination =
  let (Deg (d, a)) = first in
  bar_prefix (generator_combination d a) y

(* the differential of the vertical bar complex of A on the word l of
   degree n, induced by the differential of A:
     d [a1 | w] = - [d a1 | w] + (-1)^(d1 + 1) [a1 | d w];
   by recursion on the word.  Kenzo: bar-intr-vrtc-dffr *)
let rec vertical_bar_word_differential (a : chain_complex) (n : int)
    (l : graded_generator list) : combination =
  match l with
  | [] -> zero_combination (n - 1)
  | (Deg (d1, a1) as first) :: rest ->
    let m = n - (d1 + 1) in
    add_combinations
      (negate_combination
         (bar_prefix (differential a d1 a1)
            (generator_combination m (Abar rest))))
      (scale_combination (sign_power (d1 + 1))
         (bar_prefix_letter first (vertical_bar_word_differential a m rest)))

(* the vertical bar complex of A: the bar words with the differential
   induced by the differential of A.  Kenzo: vrtc-bar of a chain
   complex *)
let vertical_bar (name : string) (a : chain_complex) : chain_complex =
  let member n g =
    match g with
    | Abar l ->
      List.for_all (fun (Deg (d, x)) -> d >= 1 && complex_member a d x) l
      && bar_word_degree l = n
    | Symbol _ | Gmsm _ | Tnpr _ | Con0 _ | Con1 _ | Bcnb _ | Bcnc _ | Bcnd _
    | Allp _ -> false in
  chain_complex name member (fun n g ->
      match g with
      | Abar l -> vertical_bar_word_differential a n l
      | _ -> invalid_arg "vertical_bar: not a bar word")

(* the horizontal differential of the bar construction of an algebra
   with the product mu on the word l of degree n:
     d [a1 | a2 | w] = (-1)^(d1 + 1) ([a1 a2 | w] + [a1 | d [a2 | w]]),
   d [a1] = 0; by recursion on the word.  Kenzo: bar-intr-hrzn-dffr *)
let rec horizontal_bar_word_differential (mu : linear_map) (n : int)
    (l : graded_generator list) : combination =
  match l with
  | [] | [_] -> zero_combination (n - 1)
  | (Deg (d1, a1) as first) :: (Deg (d2, a2) :: rest2 as rest1) ->
    let sign = sign_power (d1 + 1) in
    let product =
      apply_map_generator mu (d1 + d2) (Tnpr (Deg (d1, a1), Deg (d2, a2)))
    in
    scale_combination sign
      (add_combinations
         (bar_prefix_letter first
            (horizontal_bar_word_differential mu (n - d1 - 1) rest1))
         (bar_prefix product
            (generator_combination (bar_word_degree rest2) (Abar rest2))))

(* the horizontal differential of the bar construction of an algebra, on
   the given vertical bar complex v *)
let horizontal_bar_differential (v : chain_complex) (alg : algebra)
  : linear_map =
  let mu = algebra_product alg in
  map_on_generators v v (-1) (fun n g ->
      match g with
      | Abar l -> horizontal_bar_word_differential mu n l
      | _ -> invalid_arg "horizontal_bar_differential: not a bar word")

(* the bar construction of an algebra, with the given vertical bar
   complex of its chain complex.  Kenzo: bar of an algebra *)
let bar_of_vertical (name : string) (v : chain_complex) (alg : algebra)
  : chain_complex =
  perturbed_complex name v (horizontal_bar_differential v alg)

(* the bar construction of an algebra *)
let bar (name : string) (alg : algebra) : chain_complex =
  bar_of_vertical name
    (vertical_bar (name ^ "-vertical") (algebra_complex alg)) alg

(* the vertical bar of a linear map f : A -> B of degree 0, between the
   given vertical bar complexes: the word [a1 | ... | ak] goes to the
   product of the f ai.  Kenzo: vrtc-bar of a morphism *)
let bar_map (source : chain_complex) (target : chain_complex)
    (f : linear_map) : linear_map =
  map_on_generators source target 0 (fun _ g ->
      match g with
      | Abar l ->
        List.fold_right (fun (Deg (d, a)) acc ->
            bar_prefix (apply_map_generator f d a) acc)
          l (generator_combination 0 (Abar []))
      | _ -> invalid_arg "bar_map: not a bar word")

(* the vertical bar of a homotopy h with g f on the word l of degree n:
     h [a1 | w] = - [h a1 | w] + (-1)^(d1 + 1) [gf a1 | h w];
   by recursion on the word.  Kenzo: hmtp-vrtc-bar *)
let rec bar_word_homotopy (h : linear_map) (gf : linear_map) (n : int)
    (l : graded_generator list) : combination =
  match l with
  | [] -> zero_combination (n + 1)
  | Deg (d1, a1) :: rest ->
    let m = n - d1 - 1 in
    add_combinations
      (negate_combination
         (bar_prefix (apply_map_generator h d1 a1)
            (generator_combination m (Abar rest))))
      (scale_combination (sign_power (d1 + 1))
         (bar_prefix (apply_map_generator gf d1 a1)
            (bar_word_homotopy h gf m rest)))

(* the vertical bar of a homotopy h with g f, on the given vertical bar
   complex *)
let bar_homotopy (v : chain_complex) (h : linear_map) (gf : linear_map)
  : linear_map =
  if map_is_zero h then zero_map v v 1
  else
    map_on_generators v v 1 (fun n g ->
        match g with
        | Abar l -> bar_word_homotopy h gf n l
        | _ -> invalid_arg "bar_homotopy: not a bar word")

(* the vertical bar of a reduction, between the given vertical bar
   complexes of its top and bottom.  Kenzo: vrtc-bar of a reduction *)
let bar_reduction (top : chain_complex) (bottom : chain_complex)
    (r : reduction) : reduction =
  let (Rdct (_, _, f, g, h)) = r in
  Rdct (top, bottom, bar_map top bottom f, bar_map bottom top g,
        bar_homotopy top h (compose_maps g f))

(* the vertical bar of an equivalence, with the given vertical bar
   complexes of its left and right complexes.  Kenzo: vrtc-bar of a
   homotopy equivalence *)
let bar_equivalence (name : string) (left : chain_complex)
    (right : chain_complex) (e : equivalence) : equivalence =
  let (Hmeq (l, r)) = e in
  let top = vertical_bar (name ^ "-top") (reduction_top l) in
  Hmeq (bar_reduction top left l, bar_reduction top right r)

(* the bar words of degree n with letters from a basis of each degree
   (at least 1); by recursion on n, each letter having degree at least
   two in the bar construction.  Kenzo: bar-basis *)
let rec bar_words (b : int -> generator list) (n : int)
  : graded_generator list list =
  if n = 0 then [[]]
  else
    List.concat_map (fun d ->
        List.concat_map (fun a ->
            List.map (fun w -> Deg (d, a) :: w) (bar_words b (n - d - 1)))
          (b d))
      (List.init (max 0 (n - 1)) (fun k -> k + 1))

(* the vertical bar complex of an effective complex as an effective
   complex *)
let effective_vertical_bar (name : string) (e : effective_chain_complex)
  : effective_chain_complex =
  effective_chain_complex (vertical_bar name (effective_complex e))
    (fun n ->
      if n < 0 then [] else List.map (fun w -> Abar w) (bar_words (basis e) n))

(* the bound of the perturbation series of the bar construction: the
   horizontal differential removes a letter, the vertical homotopy keeps
   the number of letters *)
let bar_bound (_ : int) (g : generator) : int =
  match g with
  | Abar l -> List.length l + 1
  | _ -> invalid_arg "bar_bound: not a bar word"

(* the effective homology of the bar construction of an algebra, from an
   effective homology of its complex, with the bar complex given: the
   vertical bar of the equivalence, perturbed by the horizontal
   differential.  Kenzo: bar of a homotopy equivalence *)
let bar_efhm (name : string) (alg : algebra) (bar_c : chain_complex)
    (efhm : effective_homology) : effective_homology =
  let (Efhm (e, b)) = efhm in
  let left = vertical_bar (name ^ "-vertical") (equivalence_left e) in
  let eb = effective_vertical_bar (name ^ "-effective") b in
  let ve = bar_equivalence name left (effective_complex eb) e in
  let delta = horizontal_bar_differential left alg in
  let pe =
    perturb_equivalence_with_left ve (Pert (delta, bar_bound)) bar_c
      bar_bound bar_bound name in
  Efhm (pe, effective_chain_complex (equivalence_right pe) (basis eb))
