(* Tests of stage 5: nerves of cyclic groups, W-bar, algebras, the bar
   construction and the effective homology of K(pi, n). *)

open Datatypes
open Order
open Combinations
open Chain_complexes
open Reductions
open Simplicial_sets
open Simplicial_groups
open Spaces
open Cartesian_products
open Twisted_products
open Algebras
open Bar
open Classifying_spaces
open Eilenberg_maclane_spaces
open Testing
open Invariants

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

(* d_i s_j identities *)
let degeneracy_identities (x : simplicial_set) (n : int)
    (simplices : abstract_simplex list) : bool =
  List.for_all (fun a ->
      List.for_all (fun j ->
          List.for_all (fun i ->
              let lhs = abstract_face x i (n + 1) (degenerate_once j a) in
              let rhs =
                if i < j then degenerate_once (j - 1) (abstract_face x i n a)
                else if i = j || i = j + 1 then a
                else degenerate_once j (abstract_face x (i - 1) n a) in
              equal_abstract_simplex lhs rhs)
            (List.init (n + 2) (fun i -> i)))
        (List.init (n + 1) (fun j -> j)))
    simplices

(* all lists of length n with entries in the given list *)
let rec lists (entries : int list) (n : int) : int list list =
  if n = 0 then [[]]
  else
    List.concat_map (fun l -> List.map (fun a -> a :: l) entries)
      (lists entries (n - 1))

(* sample abstract n-simplices of the nerve: entries in -1, 0, 1, 2 *)
let nerve_samples (m : int) (n : int) : abstract_simplex list =
  List.map (fun l -> nerve_simplex (List.map (reduce_modulo m) l))
    (lists [-1; 0; 1; 2] n)

let (Sab kz1) = nerve_group 0
let kz1_set = group_simplicial_set kz1
let (Sab kz2_1) = nerve_group 2

let nerve_tests =
  [ check "K(Z,1) simplicial identities"
      (List.for_all (fun n -> simplicial_identities kz1_set n
                        (nerve_samples 0 n)) [2; 3; 4]);
    check "K(Z,1) degeneracy identities"
      (List.for_all (fun n -> degeneracy_identities kz1_set n
                        (nerve_samples 0 n)) [0; 1; 2; 3]);
    check "K(Z/2,1) simplicial identities"
      (List.for_all (fun n -> simplicial_identities
                        (group_simplicial_set kz2_1) n
                        (nerve_samples 2 n)) [2; 3; 4]);
    check "K(Z,1) faces are homomorphisms"
      (List.for_all (fun n ->
           let l = nerve_samples 0 n in
           List.for_all (fun a -> List.for_all (fun b ->
               List.for_all (fun i ->
                   equal_abstract_simplex
                     (abstract_face kz1_set i n (simplicial_product kz1 n a b))
                     (simplicial_product kz1 (n - 1)
                        (abstract_face kz1_set i n a)
                        (abstract_face kz1_set i n b)))
                 (List.init (n + 1) (fun i -> i))) l) l)
          [1; 2; 3]);
    check "circle reduction identities"
      (let (_, s) = nerve_space 0 in
       let (Efhm (e, b)) = space_efhm s in
       let r = right_reduction e in
       List.for_all (fun n ->
           reduction_identities r n
             (List.filter_map (fun (Absm (d, x)) ->
                  if degeneracy_is_identity d then Some (Gmsm x) else None)
                 (nerve_samples 0 n))
             (basis b n))
         [0; 1; 2; 3; 4]);
  ]

(* W-bar K(Z, 1) = K(Z, 2) *)
let w = classifying_simplicial_set kz1
let (Sab wg) = classifying_group (Sab kz1)

(* sample abstract n-simplices of W-bar K(Z, 1): lists of samples *)
let gbar_samples (n : int) : abstract_simplex list =
  let rec go i =
    if i < 0 then [[]]
    else
      List.concat_map (fun rest ->
          List.map (fun a -> a :: rest) (nerve_samples 0 i))
        (go (i - 1)) in
  (* go i builds the lists [g(i); ...; g0] *)
  List.map (fun l -> normalize_gbar kz1 l) (go (n - 1))

let gbar_nondegenerate n =
  List.filter_map (fun (Absm (d, x)) ->
      if degeneracy_is_identity d then Some x else None)
    (gbar_samples n)

let wbar_tests =
  [ check "normalize_gbar of s_i"
      (List.for_all (fun n ->
           List.for_all (fun a ->
               List.for_all (fun i ->
                   let s = degenerate_once i a in
                   equal_abstract_simplex
                     (normalize_gbar kz1 (gbar_list kz1 (n + 1) s)) s)
                 (List.init (n + 1) (fun i -> i)))
             (gbar_samples n))
          [1; 2; 3]);
    check "W-bar members"
      (List.for_all (fun n ->
           List.for_all (simplicial_member w n) (gbar_nondegenerate n))
          [0; 1; 2; 3]);
    check "W-bar simplicial identities"
      (List.for_all (fun n -> simplicial_identities w n (gbar_samples n))
         [2; 3]);
    check "W-bar degeneracy identities"
      (List.for_all (fun n -> degeneracy_identities w n (gbar_samples n))
         [0; 1; 2]);
    check "W-bar group: faces are homomorphisms"
      (let n = 3 in
       let l = gbar_samples n in
       let l = List.filteri (fun k _ -> k mod 7 = 0) l in
       let wset = group_simplicial_set wg in
       List.for_all (fun a -> List.for_all (fun b ->
           List.for_all (fun i ->
               equal_abstract_simplex
                 (abstract_face wset i n (simplicial_product wg n a b))
                 (simplicial_product wg (n - 1) (abstract_face wset i n a)
                    (abstract_face wset i n b)))
             (List.init (n + 1) (fun i -> i))) l) l);
    check "W-bar group: inverse"
      (List.for_all (fun a ->
           equal_abstract_simplex
             (simplicial_product wg 3 a (simplicial_inverse wg 3 a))
             (simplicial_unit wg 3))
          (gbar_samples 3));
    check "C W-bar d o d"
      (let c = chains w in
       List.for_all (fun n ->
           differential_squares_to_zero c n
             (List.map (fun x -> Gmsm x) (gbar_nondegenerate n)))
         [1; 2; 3; 4]);
  ]

(* the universal twisting K(Z,2) -> K(Z,1), its total space and the
   contraction *)
let universal_tests =
  let tau = universal_twisting kz1 w in
  let total = twisted_product tau in
  let c = chains total in
  let h = universal_contraction kz1 c in
  let samples n =
    List.concat_map (fun (Absm (d1, _) as a) ->
        List.filter_map (fun (Absm (d2, _) as b) ->
            if disjoint_degeneracies d1 d2 then
              Some (Gmsm (Crpr (a, b)))
            else None)
          (nerve_samples 0 n))
      (gbar_samples n) in
  [ check "total space d o d"
      (List.for_all (fun n -> differential_squares_to_zero c n (samples n))
         [1; 2; 3]);
    check "contraction: dh + hd = id in positive degrees"
      (List.for_all (fun n ->
           List.for_all (fun x ->
               let y = generator_combination n x in
               equal_combination
                 (add_combinations
                    (differential_combination c (apply_map h y))
                    (apply_map h (differential_combination c y)))
                 y)
             (samples n))
          [1; 2; 3]);
  ]

(* the algebra and the bar construction of C K(Z, 1) *)
let bar_tests =
  let ckz = chains kz1_set in
  let alg = simplicial_group_algebra kz1 ckz in
  let gens n =
    List.filter_map (fun (Absm (d, x)) ->
        if degeneracy_is_identity d then Some (Gmsm x) else None)
      (nerve_samples 0 n) in
  let tensors n =
    List.concat_map (fun p ->
        List.concat_map (fun x ->
            List.map (fun y -> Tnpr (Deg (p, x), Deg (n - p, y)))
              (gens (n - p)))
          (gens p))
      (List.init (n + 1) (fun p -> p)) in
  let b = bar "bar" alg in
  let words n = List.map (fun w -> Abar w) (bar_words gens n) in
  [ check "product is a chain map"
      (List.for_all (fun n ->
           map_commutes_with_differentials (algebra_product alg) n
             (tensors n))
          [1; 2; 3]);
    check "bar d o d"
      (List.for_all (fun n -> differential_squares_to_zero b n (words n))
         [1; 2; 3; 4; 5; 6]);
  ]

let homology_is (s : space) (expected : (int * abelian_group) list) : bool =
  List.for_all (fun (n, a) -> equal_abelian_group (space_homology s n) a)
    expected

let groups (l : (int * int list) list) : (int * abelian_group) list =
  List.mapi (fun n (r, t) -> (n, Ab (r, t))) l

(* results from Lisp Kenzo ((homology (k-z 3) 0 11) etc.), which agree
   with the literature (Cartan, Serre) *)
let result_tests =
  [ check "H(K(Z,1))"
      (homology_is (eilenberg_maclane_space 0 1)
         (groups [(1, []); (1, []); (0, []); (0, [])]));
    check "H(K(Z,2))"
      (homology_is (eilenberg_maclane_space 0 2)
         (List.init 9 (fun n -> (n, Ab ((if n land 1 = 0 then 1 else 0),
                                        [])))));
    check "H(K(Z/2,1))"
      (homology_is (eilenberg_maclane_space 2 1)
         (groups [(1, []); (0, [2]); (0, []); (0, [2]); (0, []); (0, [2])]));
    check "H(K(Z/2,2))"
      (homology_is (eilenberg_maclane_space 2 2)
         (groups [(1, []); (0, []); (0, [2]); (0, []); (0, [4]); (0, [2]);
                  (0, [2]); (0, [2]); (0, [2; 8]); (0, [2; 2])]));
    check "H(K(Z,3))"
      (homology_is (eilenberg_maclane_space 0 3)
         (groups [(1, []); (0, []); (0, []); (1, []); (0, []); (0, [2]);
                  (0, []); (0, [3]); (0, [2]); (0, [2])]));
    check "H(K(Z/2,3))"
      (homology_is (eilenberg_maclane_space 2 3)
         (groups [(1, []); (0, []); (0, []); (0, [2]); (0, []); (0, [2]);
                  (0, [2]); (0, [2]); (0, [2])]));
    check "H(K(Z,4))"
      (homology_is (eilenberg_maclane_space 0 4)
         (groups [(1, []); (0, []); (0, []); (0, []); (1, []); (0, []);
                  (0, [2]); (0, []); (1, [3]); (0, [])]));
    check "H(K(Z/3,1)) (the nerve of Z/3 as an effective space)"
      (homology_is (eilenberg_maclane_space 3 1)
         (groups [(1, []); (0, [3]); (0, []); (0, [3]); (0, [])]));
  ]

(* the reduction identities of the effective homology of K(Z, 2) *)
let efhm_tests =
  let s = eilenberg_maclane_space 0 2 in
  let (Efhm (e, b)) = space_efhm s in
  let (Hmeq (l, r)) = e in
  let left_gens n = List.map (fun x -> Gmsm x) (gbar_nondegenerate n) in
  let gens n =
    List.filter_map (fun (Absm (d, x)) ->
        if degeneracy_is_identity d then Some (Gmsm x) else None)
      (nerve_samples 0 n) in
  let words n = List.map (fun w -> Abar w) (bar_words gens n) in
  let tensors f g n =
    List.concat_map (fun p ->
        List.concat_map (fun x ->
            List.map (fun y -> Tnpr (Deg (p, x), Deg (n - p, y))) (g (n - p)))
          (f p))
      (List.init (n + 1) (fun p -> p)) in
  let hat n = tensors (tensors left_gens gens) words n in
  let top_gens n =
    List.map (fun g -> Bcnb g) (hat n)
    @ List.map (fun g -> Bcnc g) (words (n + 1))
    @ List.map (fun g -> Bcnd g) (words n) in
  [ check "K(Z,2) efhm identities"
      (List.for_all (fun n ->
           reduction_identities l n (top_gens n) (left_gens n)
           && reduction_identities r n (top_gens n) (basis b n))
          [0; 1; 2; 3]) ]

(* the checks of the arguments of the Eilenberg-MacLane spaces *)
let argument_tests =
  [ check_raises "a negative modulus" (fun () -> nerve_group (-2));
    check_raises "K(Z/m, n) for m < 0" (fun () ->
        eilenberg_maclane_space (-2) 1);
    check_raises "K(Z, 0)" (fun () -> eilenberg_maclane_space 0 0);
  ]

let () =
  run_suite "classifying spaces"
    (nerve_tests @ wbar_tests @ universal_tests @ bar_tests @ result_tests
     @ efhm_tests @ argument_tests)
