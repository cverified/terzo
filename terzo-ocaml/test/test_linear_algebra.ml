(* Tests of stage 1: integers, order, memoization, combinations, chain
   complexes, Smith normal form and homology. *)

open Integers
open Datatypes
open Order
open Memo
open Combinations
open Chain_complexes
open Matrices
open Homology
open Elementary_complexes
open Testing
open Invariants

let integer_tests = [
  check "add" (add_int 3 4 = 7);
  check_raises "add overflow" (fun () -> add_int max_int 1);
  check_raises "add overflow negative" (fun () -> add_int min_int (-1));
  check "add no overflow" (add_int max_int min_int = -1);
  check_raises "negate overflow" (fun () -> negate_int min_int);
  check "multiply" (multiply_int (-6) 7 = -42);
  check_raises "multiply overflow" (fun () -> multiply_int max_int 2);
  check_raises "multiply overflow -1" (fun () -> multiply_int (-1) min_int);
  check_raises "multiply overflow big" (fun () ->
      multiply_int (1 lsl 32) (1 lsl 32));
  check "multiply min_int" (multiply_int 1 min_int = min_int);
  check_raises "quotient overflow" (fun () -> quotient_int min_int (-1));
  check "remainder"
    (remainder_int (-7) 2 = -1 && remainder_int min_int (-1) = 0);
  check "gcd" (gcd_int 12 (-18) = 6 && gcd_int 0 5 = 5 && gcd_int 0 0 = 0);
]

(* sample data for the order and the memoizers *)
let sample_simplices = [
  Cell "*"; Cell "s2"; Cell "s3"; Vertices []; Vertices [0; 2];
  Vertices [0; 1; 2]; Nerve [1]; Nerve [-1; 2]; Nerve [];
  Crpr (Absm (Dgop [1], Cell "s2"), Absm (Dgop [0], Cell "s2"));
  Crpr (Absm (Dgop [], Cell "s2"), Absm (Dgop [1; 0], Cell "*"));
  Loop [(Absm (Dgop [], Cell "s3"), 1)];
  Loop [(Absm (Dgop [], Cell "s3"), 1); (Absm (Dgop [1], Cell "s2"), -2)];
  Loop [];
  Gbar [Absm (Dgop [], Nerve [3]); Absm (Dgop [], Nerve [])];
  Gbar [];
]

let sample_generators =
  List.map (fun x -> Gmsm x) sample_simplices
  @ [ Symbol "a"; Symbol "b"; Symbol "";
      Tnpr (Deg (2, Symbol "a"), Deg (0, Symbol "b"));
      Tnpr (Deg (1, Symbol "a"), Deg (1, Symbol "b"));
      Con0 (Symbol "a"); Con1 (Symbol "a"); Con1 (Con0 (Symbol "b"));
      Bcnb (Symbol "a"); Bcnc (Symbol "a"); Bcnd (Symbol "a");
      Abar [Deg (1, Symbol "a"); Deg (2, Symbol "b")]; Abar [];
      Allp [Deg (2, Symbol "a")]; Allp [];
      Allp [Deg (2, Symbol "a"); Deg (3, Tnpr (Deg (1, Symbol "a"),
                                                 Deg (2, Symbol "b")))] ]

let sign c = if c < 0 then -1 else if c > 0 then 1 else 0

let order_tests = [
  check "order agrees with Stdlib.compare on simplices"
    (List.for_all (fun x -> List.for_all (fun y ->
         sign (compare_simplex x y) = sign (compare x y)) sample_simplices)
        sample_simplices);
  check "order agrees with Stdlib.compare on generators"
    (List.for_all (fun x -> List.for_all (fun y ->
         sign (compare_generator x y) = sign (compare x y))
         sample_generators)
        sample_generators);
  check "order is reflexive"
    (List.for_all (fun x -> compare_generator x x = 0) sample_generators);
  check "constructor order" (compare_generator (Con0 (Symbol "z"))
                               (Con1 (Symbol "a")) < 0);
  check "prefix first" (compare_degeneracy (Dgop [3]) (Dgop [3; 1]) < 0);
]

(* memoization: the memoized function agrees with the function, and
   evaluates every key once (the counter is test code) *)
let memo_tests =
  let count = ref 0 in
  let f g = incr count; Hashtbl.hash g in
  let m = memo_generator f in
  let agree = List.for_all (fun g -> m g = f g) sample_generators in
  count := 0;
  List.iter (fun g -> ignore (m g)) sample_generators;
  List.iter (fun g -> ignore (m g)) sample_generators;
  let second = !count in
  let count2 = ref 0 in
  let h n g = incr count2; n + Hashtbl.hash g in
  let mh = memo_int_generator h in
  let agree2 = List.for_all (fun g -> mh (-3) g = h (-3) g && mh 5 g = h 5 g)
      sample_generators in
  count2 := 0;
  List.iter (fun g -> ignore (mh (-3) g); ignore (mh 5 g)) sample_generators;
  [ check "memo agrees" agree;
    check "memo evaluates once" (second = 0);
    check "memo_int_generator agrees" agree2;
    check "memo_int_generator evaluates once" (!count2 = 0);
    check "memo_int negative" (memo_int (fun n -> n * n) (-1000) = 1000000);
  ]

let a = Symbol "a" and b = Symbol "b" and c = Symbol "c"

let combination_tests = [
  check "normalization"
    (equal_combination (combination_of_terms 2 [(1, b); (2, a); (-1, b)])
       (Cmbn (2, [(2, a)])));
  check "add"
    (equal_combination
       (add_combinations (Cmbn (1, [(1, a); (1, b)]))
          (Cmbn (1, [(-1, a); (3, c)])))
       (Cmbn (1, [(1, b); (3, c)])));
  check_raises "add different degrees" (fun () ->
      add_combinations (zero_combination 1) (zero_combination 2));
  check "scale" (equal_combination (scale_combination 0 (Cmbn (1, [(1, a)])))
                   (zero_combination 1));
  check "linear extension"
    (equal_combination
       (linear_extension 1 (fun n g -> Cmbn (n + 1, [(1, g); (1, c)]))
          (Cmbn (0, [(2, a); (-2, b)])))
       (Cmbn (1, [(2, a); (-2, b)])));
  check "coefficient" (coefficient (Cmbn (1, [(5, b)])) b = 5);
]

(* the cellular chain complex of RP^2: Z <-0- Z <-2- Z *)
let rp2 =
  symbolic_complex "RP2" [(0, "e0"); (1, "e1"); (2, "e2")]
    [(2, "e2", [(2, "e1")])]

(* the cellular chain complex of the torus: d e2 = 0, d e1 = 0 *)
let torus =
  symbolic_complex "T2" [(0, "v"); (1, "a"); (1, "b"); (2, "t")] []

(* a complex with H_1 = Z/2 + Z/6 hidden in a non-diagonal matrix:
   d x = 2a + 4b, d y = 6b + 12c... *)
let tricky =
  symbolic_complex "tricky"
    [(1, "a"); (1, "b"); (1, "c"); (2, "x"); (2, "y"); (2, "z")]
    [(2, "x", [(2, "a"); (4, "b")]);
     (2, "y", [(6, "b"); (12, "c")]);
     (2, "z", [(2, "a"); (10, "b"); (12, "c")])]

let homology_tests = [
  check "RP2 d o d" (differential_squares_to_zero (effective_complex rp2) 2
                       [Symbol "e2"]);
  check "RP2 basis" (basis_is_correct rp2 1 [Symbol "e0"; Symbol "e1"]);
  check "H_0(RP2) = Z"
    (equal_abelian_group (smith_homology_group rp2 0) (Ab (1, [])));
  check "H_1(RP2) = Z/2"
    (equal_abelian_group (smith_homology_group rp2 1) (Ab (0, [2])));
  check "H_2(RP2) = 0"
    (equal_abelian_group (smith_homology_group rp2 2) (Ab (0, [])));
  check "H_1(T2) = Z^2"
    (equal_abelian_group (smith_homology_group torus 1) (Ab (2, [])));
  check "H_2(T2) = Z"
    (equal_abelian_group (smith_homology_group torus 2) (Ab (1, [])));
  (* x, y, z span a lattice; z - x = 6b + 12c = y so rank 2:
     image spanned by (2,4,0), (0,6,12): SNF 2, 6 *)
  check "H_1(tricky) = Z + Z/2 + Z/6"
    (equal_abelian_group (smith_homology_group tricky 1) (Ab (1, [2; 6])));
  check "H_2(tricky) = Z"
    (equal_abelian_group (smith_homology_group tricky 2) (Ab (1, [])));
  check "unit complex"
    (equal_abelian_group (smith_homology_group unit_complex 0) (Ab (1, [])));
  check "invariant factors" (invariant_factors [4; 6; 1; 3] = [6; 12]);
  check "invariant factors 2" (invariant_factors [2; 3] = [6]);
  check "diagonal of a 2x2"
    (List.sort compare (diagonal_entries (Mtrx (2, [[(0, 2); (1, 3)];
                                                  [(0, 4); (1, 5)]])))
     = [1; 2]);
  check "abelian group string"
    (abelian_group_string (Ab (1, [2; 12])) = "Z + Z/2 + Z/12");
]

(* the maps of a chain complex *)
let map_tests =
  let c = effective_complex rp2 in
  let d = differential_map c in
  let gens = [Symbol "e0"; Symbol "e1"; Symbol "e2"] in
  [ check "identity commutes" (map_commutes_with_differentials
                                 (identity_map c) 2 [Symbol "e2"]);
    check "differential anticommutes with itself"
      (map_commutes_with_differentials d 2 [Symbol "e2"]);
    check "d o d = 0 as maps"
      (map_vanishes (compose_maps d d) 2 [Symbol "e2"]);
    check "memoized composition agrees"
      (maps_agree (compose_maps d (identity_map c))
         (compose_maps_memoized d (identity_map c)) 1 gens);
    check "f - f = 0"
      (map_vanishes (subtract_maps d d) 2 [Symbol "e2"]);
  ]

(* the checks of the arguments: tables of symbolic complexes, degrees of
   maps *)
let check_tests =
  let c = effective_complex rp2 in
  let wrong_degree =
    map_on_generators c c 0 (fun n g -> generator_combination (n + 1) g) in
  [ check "for_all_pairs"
      (for_all_pairs (fun a b -> a < b) [1; 2; 3]
       && not (for_all_pairs (fun a b -> a < b) [1; 3; 2]));
    check "valid symbolic tables"
      (valid_symbolic_tables [(0, "e0"); (1, "e1"); (2, "e2")]
         [(2, "e2", [(2, "e1")])]);
    check "d o d <> 0 is not valid"
      (not (valid_symbolic_tables [(0, "v"); (1, "e"); (2, "t")]
              [(1, "e", [(1, "v")]); (2, "t", [(1, "e")])]));
    check "a term outside the basis is not valid"
      (not (valid_symbolic_tables [(0, "v"); (1, "e")]
              [(1, "e", [(1, "w")])]));
    check "a generator twice is not valid"
      (not (valid_symbolic_tables [(0, "v"); (0, "v")] []));
    check "an entry outside the basis is not valid"
      (not (valid_symbolic_tables [(0, "v")] [(1, "e", [(1, "v")])]));
    check "an entry twice is not valid"
      (not (valid_symbolic_tables [(0, "v"); (1, "e")]
              [(1, "e", [(1, "v")]); (1, "e", [(1, "v")])]));
    check_raises "symbolic_complex checks d o d = 0" (fun () ->
        symbolic_complex "wrong" [(0, "v"); (1, "e"); (2, "t")]
          [(1, "e", [(1, "v")]); (2, "t", [(1, "e")])]);
    check_raises "apply_map checks the degree" (fun () ->
        apply_map wrong_degree (generator_combination 1 (Symbol "e1")));
    check_raises "add_maps checks the degrees" (fun () ->
        add_maps (identity_map c) (differential_map c));
  ]

let () =
  run_suite "linear algebra"
    (integer_tests @ order_tests @ memo_tests @ combination_tests
     @ homology_tests @ map_tests @ check_tests)
