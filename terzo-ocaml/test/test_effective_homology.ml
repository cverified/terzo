(* Tests of stage 2: reductions, perturbation lemmas, cones, bicones,
   composition of equivalences, tensor products. *)

open Datatypes
open Order
open Combinations
open Chain_complexes
open Homology
open Elementary_complexes
open Reductions
open Cones
open Bicones
open Tensor_products
open Testing
open Invariants

let s x = Symbol x

(* C: v0, a0 (degree 0), b1, w1, c1 (degree 1), e2 (degree 2) with
   d b1 = a0, d e2 = c1; it reduces to D: v0, w1 with zero differential *)
let big =
  symbolic_complex "C"
    [(0, "v0"); (0, "a0"); (1, "b1"); (1, "w1"); (1, "c1"); (2, "e2")]
    [(1, "b1", [(1, "a0")]); (2, "e2", [(1, "c1")])]

let small = symbolic_complex "D" [(0, "v0"); (1, "w1")] []

let big_c = effective_complex big
let small_c = effective_complex small

let projection =
  map_on_generators big_c small_c 0 (fun n g ->
      match g with
      | Symbol ("v0" | "w1") -> generator_combination n g
      | _ -> zero_combination n)

let inclusion =
  map_on_generators small_c big_c 0 (fun n g -> generator_combination n g)

let homotopy =
  map_on_generators big_c big_c 1 (fun n g ->
      match g with
      | Symbol "a0" -> generator_combination (n + 1) (s "b1")
      | Symbol "c1" -> generator_combination (n + 1) (s "e2")
      | _ -> zero_combination (n + 1))

let r = reduction big_c small_c projection inclusion homotopy

let top_gens n = basis big n
let bottom_gens n = basis small n

(* the perturbation delta w1 = 2 v0, delta c1 = -2 v0, delta e2 = w1 *)
let delta =
  map_on_generators big_c big_c (-1) (fun n g ->
      match g with
      | Symbol "w1" -> Cmbn (n - 1, [(2, s "v0")])
      | Symbol "c1" -> Cmbn (n - 1, [(-2, s "v0")])
      | Symbol "e2" -> Cmbn (n - 1, [(1, s "w1")])
      | _ -> zero_combination (n - 1))

let (r', delta') =
  basic_perturbation_lemma r (Pert (delta, degree_bound)) degree_bound
    "C'" "D'"

let reduction_tests =
  List.concat_map (fun n ->
      [ check ("reduction identities " ^ string_of_int n)
          (reduction_identities r n (top_gens n) (bottom_gens n));
        check ("trivial reduction " ^ string_of_int n)
          (reduction_identities (trivial_reduction big_c) n (top_gens n)
             (top_gens n));
        check ("composite with trivial " ^ string_of_int n)
          (reduction_identities
             (compose_reductions r (trivial_reduction big_c)) n
             (top_gens n) (bottom_gens n));
        check ("perturbed reduction identities " ^ string_of_int n)
          (reduction_identities r' n (top_gens n) (bottom_gens n));
        check ("perturbed top d o d " ^ string_of_int n)
          (differential_squares_to_zero (reduction_top r') n (top_gens n));
      ]) [0; 1; 2; 3]
  @ [ check "perturbed bottom differential"
        (equal_combination (differential (reduction_bottom r') 1 (s "w1"))
           (Cmbn (0, [(2, s "v0")])));
      check "perturbation of the bottom"
        (equal_combination
           (apply_map_generator (perturbation_map delta') 1 (s "w1"))
           (Cmbn (0, [(2, s "v0")])));
      check "perturbed homology H_0 = Z/2"
        (let e = effective_chain_complex (reduction_bottom r') (basis small) in
         equal_abelian_group (smith_homology_group e 0) (Ab (0, [2]))
         && equal_abelian_group (smith_homology_group e 1) (Ab (0, [])));
      check "perturbed top homology agrees"
        (let e = effective_chain_complex (reduction_top r') (basis big) in
         equal_abelian_group (smith_homology_group e 0) (Ab (0, [2]))
         && equal_abelian_group (smith_homology_group e 1) (Ab (0, []))
         && equal_abelian_group (smith_homology_group e 2) (Ab (0, [])));
      check_raises "a wrong bound is detected" (fun () ->
          let (r2, _) =
            basic_perturbation_lemma r
              (Pert (delta, fun _ _ -> 0)) degree_bound "x" "y" in
          apply_map_generator (reduction_g r2) 1 (s "w1"));
    ]

(* the easy perturbation lemma: perturb the bottom by w1 -> 3 v0 *)
let bottom_delta =
  map_on_generators small_c small_c (-1) (fun n g ->
      match g with
      | Symbol "w1" -> Cmbn (n - 1, [(3, s "v0")])
      | _ -> zero_combination (n - 1))

let (re, _) =
  easy_perturbation_lemma r (Pert (bottom_delta, degree_bound)) degree_bound
    "Ce" "De"

let easy_tests =
  List.map (fun n ->
      check ("easy perturbation identities " ^ string_of_int n)
        (reduction_identities re n (top_gens n) (bottom_gens n)))
    [0; 1; 2]
  @ [ check "easy perturbation homology"
        (let e = effective_chain_complex (reduction_top re) (basis big) in
         equal_abelian_group (smith_homology_group e 0) (Ab (0, [3]))) ]

(* an equivalence C <<= C =>> D and its perturbation *)
let e = equivalence_of_reduction r

let perturbed_e =
  perturb_equivalence (trivial_equivalence big_c) (Pert (delta, degree_bound))
    degree_bound degree_bound "Cp"

let equivalence_tests =
  List.concat_map (fun n ->
      [ check ("equivalence identities " ^ string_of_int n)
          (equivalence_identities e n (top_gens n) (top_gens n)
             (bottom_gens n));
        check ("perturbed equivalence identities " ^ string_of_int n)
          (equivalence_identities perturbed_e n (top_gens n) (top_gens n)
             (top_gens n)) ])
    [0; 1; 2]

(* compositions of equivalences through bicones *)
let e2 = equivalence r r
let composite = compose_equivalences "bicone" e e2

let bicone_gens n =
  List.map (fun g -> Bcnb g) (top_gens n)
  @ List.map (fun g -> Bcnc g) (bottom_gens (n + 1))
  @ List.map (fun g -> Bcnd g) (top_gens n)

let bicone_tests =
  List.concat_map (fun n ->
      [ check ("bicone d o d " ^ string_of_int n)
          (differential_squares_to_zero (equivalence_top composite) n
             (bicone_gens n));
        check ("composite equivalence identities " ^ string_of_int n)
          (equivalence_identities composite n (bicone_gens n) (top_gens n)
             (bottom_gens n)) ])
    [0; 1; 2; 3]

(* cones *)
let two = map_on_generators (effective_complex unit_complex)
    (effective_complex unit_complex) 0
    (fun n g -> Cmbn (n, [(2, g)]))

let cone_two =
  effective_cone "cone 2" two unit_complex unit_complex

let id_big = identity_map big_c
let cone_id = effective_cone "cone id" id_big big big

let cone_gens e n = basis e n

let cone_tests =
  [ check "H_0(cone 2) = Z/2"
      (equal_abelian_group (smith_homology_group cone_two 0) (Ab (0, [2])));
    check "H_1(cone 2) = 0"
      (equal_abelian_group (smith_homology_group cone_two 1) (Ab (0, [])));
    check "cone of the identity is acyclic"
      (List.for_all (fun n ->
           equal_abelian_group (smith_homology_group cone_id n) (Ab (0, [])))
          [0; 1; 2; 3]);
    check "cone d o d"
      (List.for_all (fun n ->
           differential_squares_to_zero (effective_complex cone_id) n
             (cone_gens cone_id n)) [1; 2; 3]);
  ]

(* the effective homology of a cone, from the equivalences C <<= C =>> D *)
let phi =
  map_on_generators big_c big_c 0 (fun n g ->
      match g with
      | Symbol "v0" -> Cmbn (n, [(2, s "v0")])
      | Symbol "w1" -> Cmbn (n, [(1, s "w1")])
      | _ -> zero_combination n)

let cone_phi = cone "cone phi" phi
let efhm_big = Efhm (e, small)
let cone_e = cone_efhm "cone phi" cone_phi phi efhm_big efhm_big

let cone_efhm_tests =
  let (Efhm (hm, eb)) = cone_e in
  let top_cone_gens n =
    List.map (fun g -> Con0 g) (top_gens n)
    @ List.map (fun g -> Con1 g) (top_gens (n - 1)) in
  List.map (fun n ->
      check ("cone efhm identities " ^ string_of_int n)
        (equivalence_identities hm n (top_cone_gens n) (top_cone_gens n)
           (basis eb n)))
    [0; 1; 2; 3]
  @ [ check "cone efhm homology H_0 = Z/2"
        (equal_abelian_group (efhm_homology cone_e 0) (Ab (0, [2])));
      check "cone efhm homology H_1 = 0"
        (equal_abelian_group (efhm_homology cone_e 1) (Ab (0, [])));
      check "cone efhm homology H_2 = 0 (w1 killed)"
        (equal_abelian_group (efhm_homology cone_e 2) (Ab (0, []))) ]

(* tensor products *)
let rp2 =
  symbolic_complex "RP2" [(0, "e0"); (1, "e1"); (2, "e2")]
    [(2, "e2", [(2, "e1")])]

let rp2_rp2 = effective_tensor_product "RP2 x RP2" rp2 rp2

let tensor_tests =
  let h n = smith_homology_group rp2_rp2 n in
  [ check "H_0(RP2 (x) RP2) = Z" (equal_abelian_group (h 0) (Ab (1, [])));
    check "H_1 = Z/2 + Z/2" (equal_abelian_group (h 1) (Ab (0, [2; 2])));
    check "H_2 = Z/2" (equal_abelian_group (h 2) (Ab (0, [2])));
    check "H_3 = Z/2" (equal_abelian_group (h 3) (Ab (0, [2])));
    check "H_4 = 0" (equal_abelian_group (h 4) (Ab (0, [])));
    check "tensor d o d"
      (List.for_all (fun n ->
           differential_squares_to_zero (effective_complex rp2_rp2) n
             (basis rp2_rp2 n)) [1; 2; 3; 4]);
  ]

let tensor_reduction_tests =
  let top = tensor_product "C (x) C" big_c big_c in
  let bottom = tensor_product "D (x) D" small_c small_c in
  let rr = tensor_reductions top bottom r r in
  let tb = effective_tensor_product "C (x) C" big big in
  let bb = effective_tensor_product "D (x) D" small small in
  List.map (fun n ->
      check ("tensor reduction identities " ^ string_of_int n)
        (reduction_identities rr n (basis tb n) (basis bb n)))
    [0; 1; 2; 3; 4]
  @ List.map (fun n ->
      check ("tensor of perturbed reductions " ^ string_of_int n)
        (let t' = tensor_product "C' (x) C" (reduction_top r') big_c
         and b' = tensor_product "D' (x) D" (reduction_bottom r') small_c in
         reduction_identities (tensor_reductions t' b' r' r) n (basis tb n)
           (basis bb n)))
      [0; 1; 2; 3]
  @ [ check "tensor efhm"
        (let efhm = tensor_efhm "CC" top efhm_big efhm_big in
         equal_abelian_group (efhm_homology efhm 1) (Ab (2, []))
         && equal_abelian_group (efhm_homology efhm 2) (Ab (1, []))) ]

let () =
  run_suite "effective homology"
    (reduction_tests @ easy_tests @ equivalence_tests @ bicone_tests
     @ cone_tests @ cone_efhm_tests @ tensor_tests @ tensor_reduction_tests)
