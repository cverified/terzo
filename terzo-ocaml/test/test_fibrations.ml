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
open Combinations
open Chain_complexes
open Coalgebras
open Cobar
open Loop_spaces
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
                         (abstract_face gs3_set i n
                            (simplicial_product gs3 n a b))
                         (simplicial_product gs3 (n - 1)
                            (abstract_face gs3_set i n a)
                            (abstract_face gs3_set i n b)))
                     (List.init (n + 1) (fun i -> i)))
                 l) l)
          [2; 3; 4]);
    check "inverse"
      (List.for_all (fun a ->
           equal_abstract_simplex
             (simplicial_product gs3 3 a (simplicial_inverse gs3 3 a))
             (simplicial_unit gs3 3))
          (abstract_loops 3 2));
    check "associativity"
      (let l = abstract_loops 3 1 in
       List.for_all (fun a -> List.for_all (fun b -> List.for_all (fun c ->
           equal_abstract_simplex
             (simplicial_product gs3 3 (simplicial_product gs3 3 a b) c)
             (simplicial_product gs3 3 a (simplicial_product gs3 3 b c)))
             l) l) l);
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
      (List.for_all
         (fun n -> simplicial_identities total3 n (abstract_total n))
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

(* the cobar construction of C S2 and C S3 *)
let cobar_tests =
  let test s k =
    let x = space_simplicial_set s in
    let clgb = simplicial_coalgebra x (space_chains s) in
    let v = vertical_cobar "vertical" (space_chains s) in
    let c = cobar_of_vertical "cobar" v clgb in
    let e = effective_chains x (sphere_basis k) in
    let words n =
      List.map (fun w -> Allp w) (cobar_words (basis e) n) in
    [ check ("cobar d o d S" ^ string_of_int k)
        (List.for_all (fun n -> differential_squares_to_zero c n (words n))
           [1; 2; 3; 4; 5; 6]);
      check ("coproduct is a chain map S" ^ string_of_int k)
        (List.for_all (fun n ->
             map_commutes_with_differentials (coproduct clgb) n
               (basis e n))
            [0; 1; 2; 3; 4]) ] in
  test s2 2 @ test s3 3
  @ [ check "cobar words of S3 in degree 4"
        (List.length
           (cobar_words (fun n -> List.map (fun x -> Gmsm x)
                            (sphere_basis 3 n)) 4) = 1) ]

(* the contraction of the acyclic twisted product S3 x_tau G S3 *)
let contraction_tests =
  let c = chains total3 in
  let h = twisted_product_contraction xs3 c in
  let gens n = List.map (fun x -> Gmsm x) (total_samples n) in
  [ check "contraction: dh + hd = id in positive degrees"
      (List.for_all (fun n ->
           List.for_all (fun x ->
               let y = generator_combination n x in
               equal_combination
                 (add_combinations
                    (differential_combination c (apply_map h y))
                    (apply_map h (differential_combination c y)))
                 y)
             (gens n))
          [1; 2; 3; 4]);
    check "contraction: h h = 0"
      (List.for_all (fun n ->
           List.for_all (fun x ->
               combination_is_zero
                 (apply_map h (apply_map h (generator_combination n x))))
             (gens n))
          [0; 1; 2; 3; 4]) ]

(* the same contraction for the sphere S3' whose 3-simplex has the name
   of its base point, Cell "*" (a test for a repaired bug: the
   contraction took every simplex with the name of the base point for a
   degeneracy of the base point); the samples are those
   of S3 with the 3-simplex renamed *)
let rec rename_s3_simplex (x : simplex) : simplex =
  match x with
  | Cell c -> if compare_string c "s3" = 0 then Cell "*" else x
  | Crpr (a, b) -> Crpr (rename_s3_abstract a, rename_s3_abstract b)
  | Loop l -> Loop (List.map (fun (a, e) -> (rename_s3_abstract a, e)) l)
  | Vertices _ | Nerve _ | Gbar _ -> invalid_arg "rename_s3_simplex"

and rename_s3_abstract (Absm (d, x)) : abstract_simplex =
  Absm (d, rename_s3_simplex x)

let base_named_contraction_tests =
  let x = finite_simplicial_set "S3'"
      [(0, "*", []);
       (3, "*", List.init 4 (fun _ -> degenerate_vertex 2 "*"))] in
  let total = twisted_product (canonical_twisting x (loop_group x)) in
  let c = chains total in
  let h = twisted_product_contraction x c in
  let gens n =
    List.map (fun y -> Gmsm (rename_s3_simplex y)) (total_samples n) in
  [ check "contraction, base point name: dh + hd = id"
      (List.for_all (fun n ->
           List.for_all (fun y ->
               let z = generator_combination n y in
               equal_combination
                 (add_combinations
                    (differential_combination c (apply_map h z))
                    (apply_map h (differential_combination c z)))
                 z)
             (gens n))
          [1; 2; 3; 4]) ]

let homology_is (s : space) (expected : (int * abelian_group) list) : bool =
  List.for_all (fun (n, a) -> equal_abelian_group (space_homology s n) a)
    expected

let z = Ab (1, [])
let zero = Ab (0, [])

(* results: H_*(Omega S^n) from the literature (the James construction);
   H_*(Omega^2 S^3) from Lisp Kenzo (homology (loop-space (sphere 3) 2)
   0 7) *)
let loop_space_tests =
  let ls3 = loop_space s3 and ls2 = loop_space s2 in
  let l2s3 = loop_space ls3 in
  [ check "H(Omega S3)"
      (homology_is ls3
         (List.init 9 (fun n -> (n, if n land 1 = 0 then z else zero))));
    check "H(Omega S2)" (homology_is ls2 (List.init 7 (fun n -> (n, z))));
    check "H(Omega^2 S3)"
      (homology_is l2s3
         [(0, z); (1, z); (2, Ab (0, [2])); (3, Ab (0, [2]));
          (4, Ab (0, [6])); (5, Ab (0, [6])); (6, Ab (0, [2; 2]))]);
    check "loop space efhm identities"
      (let (Efhm (e, b)) = space_efhm ls3 in
       let gs n = List.map (fun x -> Gmsm x) (loops3 n 1) in
       let cells n = List.map (fun x -> Gmsm x) (sphere_basis 3 n) in
       let words n = List.map (fun w -> Allp w) (cobar_words cells n) in
       let tensors f g n =
         List.concat_map (fun p ->
             List.concat_map (fun x ->
                 List.map (fun y -> Tnpr (Deg (p, x), Deg (n - p, y)))
                   (g (n - p)))
               (f p))
           (List.init (n + 1) (fun p -> p)) in
       let hat n = tensors words (tensors cells gs) n in
       let top n =
         List.map (fun g -> Bcnb g) (hat n)
         @ List.map (fun g -> Bcnc g) (words (n + 1))
         @ List.map (fun g -> Bcnd g) (words n) in
       List.for_all (fun n ->
           equivalence_identities e n (top n) (gs n) (basis b n))
         [0; 1; 2; 3; 4]);
    (* the top complex of the effective homology of G S3 has the
       generator y1 of degree 1, the differential of y2: so the
       vertical cobar complex of it, which the second loop space needs,
       has letters of degree 1 *)
    check "the vertical cobar of the top complex of a loop space"
      (let (Efhm (e, _)) = space_efhm ls3 in
       let v = vertical_cobar "v" (equivalence_top e) in
       let s3 = Deg (3, Gmsm (Cell "s3")) in
       let unit = Tnpr (Deg (0, Gmsm (Cell "*")), Deg (0, Gmsm (Loop []))) in
       let y1 = Deg (1, Bcnc (Allp [s3])) in
       let y2 = Deg (2, Bcnb (Tnpr (Deg (2, Allp [s3]), Deg (0, unit)))) in
       List.for_all (fun (n, w) ->
           complex_member v n (Allp w)
           && differential_stays_in_complex v n [Allp w]
           && differential_squares_to_zero v n [Allp w])
         [(0, [y1]); (1, [y2]); (1, [y1; y2]); (1, [y2; y1]);
          (2, [y2; y2])]
       && not (combination_is_zero (differential v 1 (Allp [y2]))));
  ]

(* the Serre effective homology of total spaces: S3 x_tau G S3 is
   contractible, and with the trivial twisting S2 x Omega S3 has the
   homology of the product *)
let serre_tests =
  let ls3 = loop_space s3 in
  let total = fibration_total_space tau3 s3 ls3 in
  let trivial = Twist (space_simplicial_set s2, gs3,
                       fun n _ -> simplicial_unit gs3 (n - 1)) in
  let product = fibration_total_space trivial s2 ls3 in
  [ check "S3 x_tau G S3 is acyclic"
      (homology_is total
         (List.init 7 (fun n -> (n, if n = 0 then z else zero))));
    check "S2 x_trivial G S3"
      (homology_is product
         [(0, z); (1, zero); (2, Ab (2, [])); (3, zero); (4, Ab (2, []));
          (5, zero); (6, Ab (2, []))]);
  ]

(* loop_space checks that the space is 1-reduced, by its effective
   complex *)
let reduced_tests =
  [ check_raises "the loop space of S1" (fun () -> loop_space (sphere 1));
    check_raises "the loop space of two points" (fun () ->
        loop_space (finite_space "two points" [(0, "p", []); (0, "q", [])]));
  ]

let () =
  run_suite "fibrations"
    (loop_tests @ twisted_tests @ szczarba_tests @ cobar_tests
     @ contraction_tests @ base_named_contraction_tests @ loop_space_tests
     @ serre_tests @ reduced_tests)
