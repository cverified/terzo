(* Checks of the invariants of the structures on samples of generators,
   shared by the test suites. *)

open Datatypes
open Order
open Combinations
open Chain_complexes
open Reductions

(* d o d = 0 on the given generators of C_n *)
let differential_squares_to_zero (c : chain_complex) (n : int)
    (gens : generator list) : bool =
  List.for_all
    (fun g ->
      combination_is_zero
        (differential_combination c (differential c n g)))
    gens

(* the differential maps generators of C_n to combinations of generators
   of C_(n-1) *)
let differential_stays_in_complex (c : chain_complex) (n : int)
    (gens : generator list) : bool =
  List.for_all
    (fun g ->
      let (Cmbn (m, terms)) = differential c n g in
      m = n - 1 && List.for_all (fun (_, h) -> complex_member c (n - 1) h)
        terms)
    gens

(* the basis of an effective complex consists of members, is sorted
   strictly, and the members are among the given candidates exactly the
   basis elements *)
let basis_is_correct (e : effective_chain_complex) (n : int)
    (candidates : generator list) : bool =
  let c = effective_complex e in
  let b = basis e n in
  let rec strictly_sorted l =
    match l with
    | x :: (y :: _ as l') -> compare_generator x y < 0 && strictly_sorted l'
    | _ -> true in
  strictly_sorted b
  && List.for_all (complex_member c n) b
  && List.for_all
    (fun g ->
      complex_member c n g = List.exists (equal_generator g) b)
    candidates

(* two maps agree on the given generators of degree n *)
let maps_agree (f : linear_map) (g : linear_map) (n : int)
    (gens : generator list) : bool =
  List.for_all
    (fun x ->
      equal_combination (apply_map_generator f n x)
        (apply_map_generator g n x))
    gens

(* a map is zero on the given generators of degree n *)
let map_vanishes (f : linear_map) (n : int) (gens : generator list) : bool =
  List.for_all
    (fun x -> combination_is_zero (apply_map_generator f n x))
    gens

(* f commutes with the differentials (with the sign (-1)^k for a map of
   degree k: d f = (-1)^k f d) on the given generators of degree n *)
let map_commutes_with_differentials (f : linear_map) (n : int)
    (gens : generator list) : bool =
  let k = map_degree f in
  let s = if k land 1 = 0 then 1 else -1 in
  List.for_all
    (fun x ->
      equal_combination
        (differential_combination (map_target f) (apply_map_generator f n x))
        (scale_combination s
           (apply_map f (differential (map_source f) n x))))
    gens

(* the reduction identities on the given generators of degree n of the
   top (gens_top) and of the bottom (gens_bottom): f g = id, f h = 0,
   h g = 0, h h = 0, d h + h d = id - g f, and f and g are chain maps *)
let reduction_identities (r : reduction) (n : int)
    (gens_top : generator list) (gens_bottom : generator list) : bool =
  let (Rdct (top, bottom, f, g, h)) = r in
  let fg = compose_maps f g and fh = compose_maps f h
  and hg = compose_maps h g and hh = compose_maps h h in
  let dh = compose_maps (differential_map top) h
  and hd = compose_maps h (differential_map top)
  and gf = compose_maps g f in
  maps_agree fg (identity_map bottom) n gens_bottom
  && map_vanishes fh n gens_top
  && map_vanishes hg n gens_bottom
  && map_vanishes hh n gens_top
  && maps_agree (add_maps dh hd) (subtract_maps (identity_map top) gf) n
    gens_top
  && map_commutes_with_differentials f n gens_top
  && map_commutes_with_differentials g n gens_bottom

(* the identities of both reductions of an equivalence *)
let equivalence_identities (e : equivalence) (n : int)
    (gens_top : generator list) (gens_left : generator list)
    (gens_right : generator list) : bool =
  let (Hmeq (l, r)) = e in
  reduction_identities l n gens_top gens_left
  && reduction_identities r n gens_top gens_right
