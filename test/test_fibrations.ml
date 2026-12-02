(* Tests of stage 4: simplicial groups, Kan's loop group, twisted
   products, the twisted Eilenberg-Zilber reduction, coalgebras, the
   cobar construction, and the effective homology of total spaces and
   loop spaces. *)

open Datatypes
open Order
open Reductions
open Tensor_products
open Simplicial_sets
open Simplicial_groups
open Spaces
open Finite_simplicial_sets
open Cartesian_products
open Loop_groups
open Twisted_products
open Testing
open Invariants

(* all abstract n-simplices s_D x with x in the basis of dimension m *)
let abstract_simplices (simplex_basis : int -> simplex list) (n : int)
  : abstract_simplex list =
  List.concat_map (fun m ->
      List.concat_map (fun x ->
          List.map (fun d -> Absm (Dgop d, x)) (subsets_of_size n (n - m)))
        (simplex_basis m))
    (List.init (n + 1) (fun m -> m))

(* the simplicial identities d_i d_j = d_(j-1) d_i (i < j) *)
let simplicial_identities (x : simplicial_set) (n : int)
    (simplices : abstract_simplex list) : bool =
  List.for_all (fun a ->
      List.for_all (fun j ->
          List.for_all (fun i ->
              equal_abstract_simplex
                (abstract_face x i (n - 1) (abstract_face x j n a))
                (abstract_face x (j - 1) (n - 1) (abstract_face x i n a)))
            (List.init j (fun i -> i)))
        (List.init (n + 1) (fun j -> j)))
    simplices

let sphere_basis k n =
  if n = 0 then [Cell "*"] else if n = k then [Cell ("s" ^ string_of_int k)]
  else []

(* sample non-degenerate n-simplices of G X: the reduced words of length
   at most k in the letters (abstract (n+1)-simplices of X that are not
   in the image of s_n), exponents in {-2, -1, 1, 2} *)
let sample_loops (letters : abstract_simplex list) (n : int) (k : int)
  : simplex list =
  let rec words k =
    if k = 0 then [[]]
    else
      [] :: List.concat_map (fun w ->
          List.concat_map (fun a ->
              List.map (fun e -> (a, e) :: w) [-2; -1; 1; 2])
            letters)
        (words (k - 1)) in
  let nondegenerate w =
    not (List.exists (fun i ->
        List.for_all (fun (Absm (d, _), _) ->
            List.mem i (degeneracy_indices d)) w)
        (List.init n (fun i -> i))) in
  sort_simplices
    (List.filter_map (fun w ->
         let r = reduce_word w in
         if List.length r = List.length w && nondegenerate r then
           Some (Loop r)
         else None)
       (words k))

let loop_letters (simplex_basis : int -> simplex list) (n : int)
  : abstract_simplex list =
  List.filter (fun (Absm (d, _)) -> not (List.mem n (degeneracy_indices d)))
    (List.filter (fun (Absm (_, x)) ->
         match x with Cell "*" -> false | _ -> true)
        (abstract_simplices simplex_basis (n + 1)))

let s2 = sphere 2
let s3 = sphere 3
let xs3 = space_simplicial_set s3
let gs3 = loop_group xs3
let gs3_set = group_simplicial_set gs3
let loops3 n k = sample_loops (loop_letters (sphere_basis 3) n) n k

let abstract_loops n k =
  List.concat_map (fun m ->
      List.concat_map (fun x ->
          List.map (fun d -> Absm (Dgop d, x)) (subsets_of_size n (n - m)))
        (loops3 m k))
    (List.init (n + 1) (fun m -> m))

let loop_tests =
  [ check "sample loops are members"
      (List.for_all (fun n ->
           List.for_all (fun x -> simplicial_member gs3_set n x) (loops3 n 2))
          [0; 1; 2; 3; 4]);
    check "number of sample loops in dimension 3"
      (List.length (loops3 3 2) > 20);
    check "G S3 simplicial identities"
      (List.for_all (fun n ->
           simplicial_identities gs3_set n (abstract_loops n 2))
          [2; 3; 4]);
    check "faces are homomorphisms"
      (List.for_all (fun n ->
           let l = abstract_loops n 1 in
           List.for_all (fun a ->
               List.for_all (fun b ->
                   List.for_all (fun i ->
                       equal_abstract_simplex
                         (abstract_face gs3_set i n (group_product gs3 n a b))
                         (group_product gs3 (n - 1)
                            (abstract_face gs3_set i n a)
                            (abstract_face gs3_set i n b)))
                     (List.init (n + 1) (fun i -> i)))
                 l) l)
          [2; 3; 4]);
    check "inverse"
      (List.for_all (fun a ->
           equal_abstract_simplex
             (group_product gs3 3 a (group_inverse gs3 3 a))
             (group_unit gs3 3))
          (abstract_loops 3 2));
    check "associativity"
      (let l = abstract_loops 3 1 in
       List.for_all (fun a -> List.for_all (fun b -> List.for_all (fun c ->
           equal_abstract_simplex
             (group_product gs3 3 (group_product gs3 3 a b) c)
             (group_product gs3 3 a (group_product gs3 3 b c))) l) l) l);
    check "C(G S3) d o d"
      (let c = chains gs3_set in
       List.for_all (fun n ->
           differential_squares_to_zero c n
             (List.map (fun x -> Gmsm x) (loops3 n 2)))
         [1; 2; 3; 4]);
  ]

(* the twisted product S3 x_tau G S3 *)
let tau3 = canonical_twisting xs3 gs3
let total3 = twisted_product tau3

let total_samples n =
  List.concat_map (fun (Absm (d1, _) as a) ->
      List.filter_map (fun (Absm (d2, _) as b) ->
          if disjoint_degeneracies d1 d2 then Some (Crpr (a, b)) else None)
        (abstract_loops n 1))
    (abstract_simplices (sphere_basis 3) n)

let abstract_total n =
  List.concat_map (fun m ->
      List.concat_map (fun x ->
          List.map (fun d -> Absm (Dgop d, x)) (subsets_of_size n (n - m)))
        (total_samples m))
    (List.init (n + 1) (fun m -> m))

let twisted_tests =
  [ check "total space members"
      (List.for_all (fun n ->
           List.for_all (simplicial_member total3 n) (total_samples n))
          [0; 1; 2; 3; 4]);
    check "total space simplicial identities"
      (List.for_all (fun n -> simplicial_identities total3 n (abstract_total n))
         [2; 3; 4]);
    check "total space d o d"
      (let c = chains total3 in
       List.for_all (fun n ->
           differential_squares_to_zero c n
             (List.map (fun x -> Gmsm x) (total_samples n)))
         [1; 2; 3; 4; 5]);
  ]

(* the twisted Eilenberg-Zilber reduction for S3 x_tau G S3 *)
let szczarba_tests =
  let cbf =
    tensor_product "CS3 (x) CGS3" (space_chains s3) (chains gs3_set) in
  let (r, _) = twisted_eilenberg_zilber tau3 cbf in
  let tops n = List.map (fun x -> Gmsm x) (total_samples n) in
  let bottoms n =
    List.concat_map (fun p ->
        List.concat_map (fun u ->
            List.map (fun v -> Tnpr (Deg (p, Gmsm u), Deg (n - p, Gmsm v)))
              (loops3 (n - p) 2))
          (sphere_basis 3 p))
      (List.init (n + 1) (fun p -> p)) in
  [ check "twisted tensor product d o d"
      (List.for_all (fun n ->
           differential_squares_to_zero (reduction_bottom r) n (bottoms n))
          [1; 2; 3; 4; 5; 6]) ]
  @ List.map (fun n ->
      check ("twisted Eilenberg-Zilber identities " ^ string_of_int n)
        (reduction_identities r n (tops n) (bottoms n)))
    [0; 1; 2; 3; 4; 5]

let () =
  ignore s2;
  run_suite "fibrations"
    (loop_tests @ twisted_tests @ szczarba_tests)
