(* The cobar construction of a coalgebra, of reductions and of
   equivalences, and the effective homology of the cobar construction.
   Kenzo: cobar.lisp.

   A generator of Cobar C in degree n is a cobar word
   Allp [Deg (d1, c1); ...; Deg (dk, ck)] with ci in C_di, di >= 1 and
   n = (d1 - 1) + ... + (dk - 1); Kenzo stores di - 1.  For the chains
   of a 1-reduced simplicial set di >= 2, as C_1 = 0.  The signs follow
   Kenzo. *)

open Integers
open Datatypes
open Combinations
open Chain_complexes
open Reductions
open Coalgebras

(* the degree in the cobar construction of a word *)
let cobar_word_degree (l : graded_generator list) : int =
  List.fold_left (fun acc (Deg (d, _)) -> add_int acc (d - 1)) 0 l

(* the letter Deg (d, c) times each word of a combination of cobar words,
   for a combination x of C_d: the combination of the words c :: w.
   Kenzo: cmbn-allp-cmbn-tnpr *)
let cobar_prefix (x : combination) (y : combination) : combination =
  let (Cmbn (d, l)) = x and (Cmbn (m, k)) = y in
  combination_of_terms (d - 1 + m)
    (List.concat_map (fun (a, c) ->
         List.map (fun (b, w) ->
             match w with
             | Allp ws -> (multiply_int a b, Allp (Deg (d, c) :: ws))
             | _ -> invalid_arg "cobar_prefix: not a cobar word")
           k)
       l)

(* the combination of the words in which the given word is prefixed by
   the letters l, with the same coefficients *)
let prefix_letters (l : graded_generator list) (y : combination)
  : combination =
  let (Cmbn (m, k)) = y in
  combination_of_terms (cobar_word_degree l + m)
    (List.map (fun (b, w) ->
         match w with
         | Allp ws -> (b, Allp (l @ ws))
         | _ -> invalid_arg "prefix_letters: not a cobar word") k)

(* the differential of the vertical cobar complex of C on the word l of
   degree n, induced by the differential of C:
     d [c1 | w] = (-1)^(|w| - 1) [d c1 | w] + (-1)^(d1 - 1) [c1 | d w]
   with |w| the number of letters of w; by recursion on the word.
   Kenzo: cobar-intr-vrtc-dffr *)
let rec vertical_cobar_word_differential (c : chain_complex) (n : int)
    (l : graded_generator list) : combination =
  match l with
  | [] -> zero_combination (n - 1)
  | (Deg (d1, c1) as first) :: rest ->
    let m = n - (d1 - 1) in
    add_combinations
      (scale_combination (sign_power (List.length rest - 1))
         (cobar_prefix (differential c d1 c1)
            (generator_combination m (Allp rest))))
      (scale_combination (sign_power (d1 - 1))
         (prefix_letters [first] (vertical_cobar_word_differential c m rest)))

(* the vertical cobar complex of C: the cobar words with the differential
   induced by the differential of C.  The
   letters have degree at least 1 in C, and the differential of C must
   vanish in degree 1 (otherwise it would give letters of degree 0).
   Letters of degree 1 do occur: the top complex of the effective
   homology of a loop space has generators of degree 1, although the
   chains of a 1-reduced simplicial set and its effective complex have
   none.  Kenzo: vrtc-cobar of a chain complex *)
let vertical_cobar (name : string) (c : chain_complex) : chain_complex =
  let member n g =
    match g with
    | Allp l ->
      List.for_all (fun (Deg (d, x)) -> d >= 1 && complex_member c d x) l
      && cobar_word_degree l = n
    | Symbol _ | Gmsm _ | Tnpr _ | Con0 _ | Con1 _ | Bcnb _ | Bcnc _ | Bcnd _
    | Abar _ -> false in
  chain_complex name member (fun n g ->
      match g with
      | Allp l -> vertical_cobar_word_differential c n l
      | _ -> invalid_arg "vertical_cobar: not a cobar word")

(* the horizontal differential of the cobar construction of a coalgebra
   with the coproduct delta on the word l of degree n:
     d [c1 | w] = (-1)^(|w| - 1) sum [c' | c'' | w] + [c1 | d w]
   over the terms c' (x) c'' of the reduced coproduct of c1 (both
   degrees positive); by recursion on the word.  Kenzo:
   cobar-intr-hrzn-dffr *)
let rec horizontal_cobar_word_differential (delta : linear_map) (n : int)
    (l : graded_generator list) : combination =
  match l with
  | [] -> zero_combination (n - 1)
  | (Deg (d1, c1) as first) :: rest ->
    let m = n - (d1 - 1) in
    let sign = sign_power (List.length rest - 1) in
    let (Cmbn (_, terms)) = apply_map_generator delta d1 c1 in
    add_combinations
      (combination_of_terms (n - 1)
         (List.filter_map (fun (a, t) ->
              match t with
              | Tnpr (Deg (p, x), Deg (q, y)) ->
                if p >= 1 && q >= 1 then
                  Some (multiply_int sign a,
                        Allp (Deg (p, x) :: Deg (q, y) :: rest))
                else None
              | _ -> invalid_arg "horizontal_cobar_differential: tensor")
             terms))
      (prefix_letters [first]
         (horizontal_cobar_word_differential delta m rest))

(* the horizontal differential of the cobar construction of a coalgebra,
   on the given vertical cobar complex v *)
let horizontal_cobar_differential (v : chain_complex) (clgb : coalgebra)
  : linear_map =
  let delta = coproduct clgb in
  map_on_generators v v (-1) (fun n g ->
      match g with
      | Allp l -> horizontal_cobar_word_differential delta n l
      | _ -> invalid_arg "horizontal_cobar_differential: not a cobar word")

(* the cobar construction of a coalgebra, with the given vertical cobar
   complex of its chain complex: the sum of the vertical and horizontal
   differentials.  Kenzo: cobar of a coalgebra *)
let cobar_of_vertical (name : string) (v : chain_complex) (clgb : coalgebra)
  : chain_complex =
  perturbed_complex name v (horizontal_cobar_differential v clgb)

(* the cobar construction of a coalgebra *)
let cobar (name : string) (clgb : coalgebra) : chain_complex =
  cobar_of_vertical name
    (vertical_cobar (name ^ "-vertical") (coalgebra_complex clgb)) clgb

(* the vertical cobar of a linear map f : C -> D of degree 0, between the
   given vertical cobar complexes: the word [c1 | ... | ck] goes to the
   product of the f ci.  Kenzo: vrtc-cobar of a morphism,
   mrph-vrtc-cobar-intr *)
let cobar_map (source : chain_complex) (target : chain_complex)
    (f : linear_map) : linear_map =
  map_on_generators source target 0 (fun _ g ->
      match g with
      | Allp l ->
        List.fold_right (fun (Deg (d, c)) acc ->
            cobar_prefix (apply_map_generator f d c) acc)
          l (generator_combination 0 (Allp []))
      | _ -> invalid_arg "cobar_map: not a cobar word")

(* the terms of the vertical cobar of a homotopy h with g f on a word
   of degree e, by recursion on the letters rest that are left, before
   being the letters already passed, in reverse order: for the first
   letter c of rest, the letters of before (in their order), h c, and
   g f of the letters after c, with the sign (-1)^(e + #{letters of rest
   with dl - 1 even}).  Kenzo: hmtp-vrtc-cobar *)
let rec cobar_homotopy_terms (h : linear_map) (gf : linear_map) (e : int)
    (before : graded_generator list) (rest : graded_generator list)
  : combination list =
  match rest with
  | [] -> []
  | (Deg (d, c)) :: after ->
    let evens =
      List.length
        (List.filter (fun (Deg (dl, _)) -> (dl - 1) land 1 = 0) rest) in
    let tail =
      List.fold_right (fun (Deg (dl, cl)) acc ->
          cobar_prefix (apply_map_generator gf dl cl) acc)
        after (generator_combination 0 (Allp [])) in
    scale_combination (sign_power (e + evens))
      (prefix_letters (List.rev before)
         (cobar_prefix (apply_map_generator h d c) tail))
    :: cobar_homotopy_terms h gf e (Deg (d, c) :: before) after

(* the vertical cobar of a homotopy h with g f, on the given vertical
   cobar complex: the word [c1 | ... | ck] of degree n goes to the sum
   over j of the words [c1 | ... | c(j-1) | h cj | gf c(j+1) | ... |
   gf ck] with the sign (-1)^(e + #{l >= j : dl - 1 even}), e the sum
   of the dl - 1.  Kenzo: hmtp-vrtc-cobar *)
let cobar_homotopy (v : chain_complex) (h : linear_map) (gf : linear_map)
  : linear_map =
  if map_is_zero h then zero_map v v 1
  else
    map_on_generators v v 1 (fun n g ->
        match g with
        | Allp l ->
          sum_combinations (n + 1)
            (cobar_homotopy_terms h gf (cobar_word_degree l) [] l)
        | _ -> invalid_arg "cobar_homotopy: not a cobar word")

(* the vertical cobar of a reduction, between the given vertical cobar
   complexes of its top and bottom.  Kenzo: vrtc-cobar of a reduction *)
let cobar_reduction (top : chain_complex) (bottom : chain_complex)
    (r : reduction) : reduction =
  let (Rdct (_, _, f, g, h)) = r in
  Rdct (top, bottom, cobar_map top bottom f, cobar_map bottom top g,
        cobar_homotopy top h (compose_maps g f))

(* the vertical cobar of an equivalence, with the given vertical cobar
   complexes of its left and right complexes.  Kenzo: vrtc-cobar of a
   homotopy equivalence *)
let cobar_equivalence (name : string) (left : chain_complex)
    (right : chain_complex) (e : equivalence) : equivalence =
  let (Hmeq (l, r)) = e in
  let top = vertical_cobar (name ^ "-top") (reduction_top l) in
  Hmeq (cobar_reduction top left l, cobar_reduction top right r)

(* the cobar words of degree n with letters from a basis of each degree
   (at least 2); by recursion on n, each letter having degree at least
   one in the cobar construction *)
let rec cobar_words (b : int -> generator list) (n : int)
  : graded_generator list list =
  if n = 0 then [[]]
  else
    List.concat_map (fun d ->
        List.concat_map (fun c ->
            List.map (fun w -> Deg (d, c) :: w) (cobar_words b (n - d + 1)))
          (b d))
      (List.init n (fun k -> k + 2))

(* the vertical cobar complex of an effective complex E with E_1 = 0
   and E_0 generated by the base point, as an effective complex.  Kenzo:
   cobar-basis *)
let effective_vertical_cobar (name : string) (e : effective_chain_complex)
  : effective_chain_complex =
  match basis e 1 with
  | _ :: _ -> invalid_arg "effective_vertical_cobar: not simply connected"
  | [] ->
    effective_chain_complex (vertical_cobar name (effective_complex e))
      (fun n ->
        if n < 0 then [] else
          List.map (fun w -> Allp w) (cobar_words (basis e) n))

(* the bound of the perturbation series of the cobar construction: the
   horizontal differential adds a letter, and all letters produced have
   degree at least one in the cobar construction *)
let cobar_bound (n : int) (g : generator) : int =
  match g with
  | Allp l -> max 1 (n - List.length l + 1)
  | _ -> invalid_arg "cobar_bound: not a cobar word"

(* the effective homology of the cobar construction of a coalgebra, from
   an effective homology of its complex, with the cobar complex given:
   the vertical cobar of the equivalence, perturbed by the horizontal
   differential.  Kenzo: cobar of a homotopy equivalence *)
let cobar_efhm (name : string) (clgb : coalgebra) (cobar_c : chain_complex)
    (efhm : effective_homology) : effective_homology =
  let (Efhm (e, b)) = efhm in
  let left = vertical_cobar (name ^ "-vertical") (equivalence_left e) in
  let eb = effective_vertical_cobar (name ^ "-effective") b in
  let ve = cobar_equivalence name left (effective_complex eb) e in
  let delta = horizontal_cobar_differential left clgb in
  let pe =
    perturb_equivalence_with_left ve (Pert (delta, cobar_bound)) cobar_c
      cobar_bound cobar_bound name in
  Efhm (pe, effective_chain_complex (equivalence_right pe) (basis eb))
