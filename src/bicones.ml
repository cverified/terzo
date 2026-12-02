(* Bicones and the composition of equivalences.  Kenzo: bicones.lisp.

   The bicone of two reductions B => C and D => C with the same bottom C
   is B_n + C_(n+1) + D_n, with the generators Bcnb b, Bcnc c, Bcnd d and
   the differential d (b, c, d) = (d b, f1 b + f2 d - d c, d d). *)

open Datatypes
open Combinations
open Chain_complexes
open Reductions

(* the three parts of an element of a bicone of degree n: in B_n, C_(n+1)
   and D_n.  The canonical order puts the parts in this order.  Partial:
   only bicone generators.  Kenzo: dispatch-bicn-cmbn *)
let split_bicone_combination (Cmbn (n, terms))
  : combination * combination * combination =
  let part select = List.filter_map (fun (a, g) ->
      match select g with Some x -> Some (a, x) | None -> None) terms in
  List.iter (fun (_, g) ->
      match g with
      | Bcnb _ | Bcnc _ | Bcnd _ -> ()
      | Symbol _ | Gmsm _ | Tnpr _ | Con0 _ | Con1 _ | Abar _ | Allp _ ->
        invalid_arg "split_bicone_combination: not a bicone generator")
    terms;
  (Cmbn (n, part (fun g -> match g with Bcnb x -> Some x | _ -> None)),
   Cmbn (n + 1, part (fun g -> match g with Bcnc x -> Some x | _ -> None)),
   Cmbn (n, part (fun g -> match g with Bcnd x -> Some x | _ -> None)))

(* the element (b, c, d) of the bicone in degree n.  Kenzo:
   make-bicn-cmbn *)
let bicone_combination (Cmbn (n, b)) (Cmbn (m, c)) (Cmbn (k, d))
  : combination =
  if m <> n + 1 || k <> n then invalid_arg "bicone_combination: degrees"
  else
    Cmbn (n, List.map (fun (a, g) -> (a, Bcnb g)) b
             @ List.map (fun (a, g) -> (a, Bcnc g)) c
             @ List.map (fun (a, g) -> (a, Bcnd g)) d)

(* the bicone of reductions r1 : B => C and r2 : D => C.  Kenzo: bicone *)
let bicone (name : string) (r1 : reduction) (r2 : reduction)
  : chain_complex =
  let (Rdct (b, c, f1, _, _)) = r1 and (Rdct (d, _, f2, _, _)) = r2 in
  let member n g =
    match g with
    | Bcnb x -> complex_member b n x
    | Bcnc x -> complex_member c (n + 1) x
    | Bcnd x -> complex_member d n x
    | Symbol _ | Gmsm _ | Tnpr _ | Con0 _ | Con1 _ | Abar _ | Allp _ ->
      false in
  let dif n g =
    match g with
    | Bcnb x ->
      bicone_combination (differential b n x) (apply_map_generator f1 n x)
        (zero_combination (n - 1))
    | Bcnc x ->
      bicone_combination (zero_combination (n - 1))
        (negate_combination (differential c (n + 1) x))
        (zero_combination (n - 1))
    | Bcnd x ->
      bicone_combination (zero_combination (n - 1))
        (apply_map_generator f2 n x) (differential d n x)
    | Symbol _ | Gmsm _ | Tnpr _ | Con0 _ | Con1 _ | Abar _ | Allp _ ->
      invalid_arg "bicone: not a bicone generator" in
  chain_complex name member dif

(* the composite of A <<= B =>> C and C <<= D =>> E, through the bicone
   of B => C <= D: A <<= bicone =>> E.  Kenzo: cmps of equivalences *)
let compose_equivalences (name : string) (e1 : equivalence)
    (e2 : equivalence) : equivalence =
  let (Hmeq (Rdct (_, ca, f1, g1, h1), (Rdct (_, _, f2, g2, h2) as r1))) = e1
  and (Hmeq ((Rdct (_, _, f3, g3, h3) as l2), Rdct (_, ce, f4, g4, h4))) = e2
  in
  let bc = bicone name r1 l2 in
  let zero_c x = zero_combination (combination_degree x + 1) in
  let lf =
    map_on_combinations bc ca 0 (fun x ->
        let (b, _, _) = split_bicone_combination x in apply_map f1 b) in
  let lg =
    map_on_combinations ca bc 0 (fun x ->
        let b = apply_map g1 x in
        bicone_combination b (zero_c x)
          (apply_map g3 (apply_map f2 (negate_combination b)))) in
  let lh =
    map_on_combinations bc bc 1 (fun x ->
        let (b, c, d) = split_bicone_combination x in
        let b' = apply_map h1 b in
        bicone_combination b' (zero_combination (combination_degree c + 1))
          (subtract_combinations
             (add_combinations (apply_map g3 c) (apply_map h3 d))
             (apply_map g3 (apply_map f2 b')))) in
  let rf =
    map_on_combinations bc ce 0 (fun x ->
        let (_, _, d) = split_bicone_combination x in apply_map f4 d) in
  let rg =
    map_on_combinations ce bc 0 (fun x ->
        let d = apply_map g4 x in
        bicone_combination
          (apply_map g2 (apply_map f3 (negate_combination d))) (zero_c x) d)
  in
  let rh =
    map_on_combinations bc bc 1 (fun x ->
        let (b, c, d) = split_bicone_combination x in
        let d' = apply_map h4 d in
        bicone_combination
          (subtract_combinations
             (add_combinations (apply_map g2 c) (apply_map h2 b))
             (apply_map g2 (apply_map f3 d')))
          (zero_combination (combination_degree c + 1)) d') in
  Hmeq (Rdct (bc, ca, lf, lg, lh), Rdct (bc, ce, rf, rg, rh))

(* the composite of a reduction r : C => C' with the effective homology
   of C': the effective homology of C, through a bicone *)
let reduction_then_efhm (name : string) (r : reduction)
    (efhm : effective_homology) : effective_homology =
  let (Efhm (e, b)) = efhm in
  Efhm (compose_equivalences name (equivalence_of_reduction r) e, b)
