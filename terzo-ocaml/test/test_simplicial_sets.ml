(* Tests of stage 3: degeneracies, simplicial sets, normalized chains,
   finite simplicial sets, products and the Eilenberg-Zilber reduction. *)

open Datatypes
open Order
open Chain_complexes
open Reductions
open Tensor_products
open Simplicial_sets
open Spaces
open Finite_simplicial_sets
open Simplicial_complexes
open Cartesian_products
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

(* the non-degenerate n-simplices of X x Y from bases of X and Y *)
let product_basis bx by n =
  List.concat_map (fun (Absm (d1, _) as a) ->
      List.filter_map (fun (Absm (d2, _) as b) ->
          if disjoint_degeneracies d1 d2 then Some (Crpr (a, b)) else None)
        (abstract_simplices by n))
    (abstract_simplices bx n)

(* the simplicial identities d_i d_j = d_(j-1) d_i (i < j) on the given
   abstract n-simplices *)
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

(* d_i s_j identities on the abstract simplices: d_i s_j = s_(j-1) d_i
   (i < j), = id (i = j, j + 1), = s_j d_(i-1) (i > j + 1) *)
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

let degeneracy_tests = [
  check "insert" (equal_degeneracy (insert_degeneracy 1 (Dgop [3; 1]))
                    (Dgop [4; 2; 1]));
  check "insert above" (equal_degeneracy (insert_degeneracy 5 (Dgop [3; 1]))
                          (Dgop [5; 3; 1]));
  check "compose"
    (equal_degeneracy (compose_degeneracies (Dgop [1]) (Dgop [0]))
                     (Dgop [1; 0]));
  check "compose s0 s0" (equal_degeneracy
                           (compose_degeneracies (Dgop [0]) (Dgop [0]))
                           (Dgop [1; 0]));
  check "extract" (let (c, r1, r2) =
                     extract_common_degeneracy (Dgop [3; 1]) (Dgop [1; 0]) in
                   equal_degeneracy c (Dgop [1])
                   && equal_degeneracy r1 (Dgop [2])
                   && equal_degeneracy r2 (Dgop [0]));
  check "subsets" (List.length (subsets_of_size 5 2) = 10);
]

let s2 = sphere 2
let s3 = sphere 3
let m24 = moore 2 4
let d3 = delta 3

let sphere_basis k n =
  if n = 0 then [Cell "*"] else if n = k then [Cell ("s" ^ string_of_int k)]
  else []

let moore_basis n =
  if n = 0 then [Cell "*"] else if n = 4 then [Cell "m4"]
  else if n = 5 then [Cell "n5"] else []

let delta_basis k n =
  sort_simplices (List.map (fun l -> Vertices l) (vertex_subsets k n))

let finite_tests =
  [ check "S3 simplicial identities"
      (List.for_all (fun n ->
           simplicial_identities (space_simplicial_set s3) n
             (abstract_simplices (sphere_basis 3) n)) [2; 3; 4]);
    check "S3 degeneracy identities"
      (List.for_all (fun n ->
           degeneracy_identities (space_simplicial_set s3) n
             (abstract_simplices (sphere_basis 3) n)) [0; 1; 2; 3]);
    check "Moore simplicial identities"
      (List.for_all (fun n ->
           simplicial_identities (space_simplicial_set m24) n
             (abstract_simplices moore_basis n)) [2; 4; 5; 6]);
    check "Delta3 simplicial identities"
      (List.for_all (fun n ->
           simplicial_identities (space_simplicial_set d3) n
             (abstract_simplices (delta_basis 3) n)) [2; 3; 4]);
    check "H(S3)"
      (List.for_all (fun n ->
           equal_abelian_group (space_homology s3 n)
             (if n = 0 || n = 3 then Ab (1, []) else Ab (0, [])))
          [0; 1; 2; 3; 4; 5]);
    check "H(S2)"
      (List.for_all (fun n ->
           equal_abelian_group (space_homology s2 n)
             (if n = 0 || n = 2 then Ab (1, []) else Ab (0, [])))
          [0; 1; 2; 3]);
    (* Kenzo's moore 2 4: H_4 = Z/2 *)
    check "H(M(Z/2,4))"
      (List.for_all (fun n ->
           equal_abelian_group (space_homology m24 n)
             (if n = 0 then Ab (1, []) else if n = 4 then Ab (0, [2])
              else Ab (0, [])))
          [0; 1; 2; 3; 4; 5; 6]);
    check "H(Moore 3 4) = Z/3 in degree 4"
      (equal_abelian_group (space_homology (moore 3 4) 4) (Ab (0, [3])));
    check "Delta3 is contractible"
      (List.for_all (fun n ->
           equal_abelian_group (space_homology d3 n)
             (if n = 0 then Ab (1, []) else Ab (0, [])))
          [0; 1; 2; 3]);
  ]

(* products *)
let s2_s3 = product_set (space_simplicial_set s2)
    (space_simplicial_set s3)

let product_tests =
  let x = space_simplicial_set s2 and y = space_simplicial_set s3 in
  let cxy = chains s2_s3 in
  let t = tensor_product "C S2 (x) C S3" (space_chains s2) (space_chains s3) in
  let ez = eilenberg_zilber x y cxy t in
  let pb n = List.map (fun s -> Gmsm s)
      (product_basis (sphere_basis 2) (sphere_basis 3) n) in
  let tb n =
    List.concat_map (fun p ->
        List.concat_map (fun u ->
            List.map (fun v -> Tnpr (Deg (p, Gmsm u), Deg (n - p, Gmsm v)))
              (sphere_basis 3 (n - p)))
          (sphere_basis 2 p))
      (List.init (n + 1) (fun p -> p)) in
  let abstract_product n =
    List.concat_map (fun m ->
        List.concat_map (fun (Absm (_, s)) ->
            List.map (fun d -> Absm (Dgop d, s)) (subsets_of_size n (n - m)))
          (List.map (fun s -> Absm (Dgop [], s))
             (product_basis (sphere_basis 2) (sphere_basis 3) m)))
      (List.init (n + 1) (fun m -> m)) in
  [ check "product members"
      (List.for_all (fun n ->
           List.for_all (fun g -> complex_member cxy n g) (pb n))
         [0; 1; 2; 3]);
    check "product simplicial identities"
      (List.for_all
         (fun n -> simplicial_identities s2_s3 n (abstract_product n))
         [2; 3; 4; 5]);
    check "product d o d"
      (List.for_all (fun n -> differential_squares_to_zero cxy n (pb n))
         [1; 2; 3; 4; 5]);
    check "product stays in complex"
      (List.for_all (fun n -> differential_stays_in_complex cxy n (pb n))
         [1; 2; 3; 4; 5]);
  ]
  @ List.map (fun n ->
      check ("Eilenberg-Zilber identities " ^ string_of_int n)
        (reduction_identities ez n (pb n) (tb n)))
    [0; 1; 2; 3; 4; 5; 6]

(* the Eilenberg-Zilber reduction for Delta^2 x Delta^1 (many non-degenerate
   simplices) *)
let delta_product_tests =
  let d2 = delta 2 and d1 = delta 1 in
  let x = space_simplicial_set d2 and y = space_simplicial_set d1 in
  let p = product_set x y in
  let cxy = chains p in
  let t = tensor_product "C D2 (x) C D1" (space_chains d2) (space_chains d1) in
  let ez = eilenberg_zilber x y cxy t in
  let pb n = List.map (fun s -> Gmsm s)
      (product_basis (delta_basis 2) (delta_basis 1) n) in
  let tb n =
    List.concat_map (fun q ->
        List.concat_map (fun u ->
            List.map (fun v -> Tnpr (Deg (q, Gmsm u), Deg (n - q, Gmsm v)))
              (delta_basis 1 (n - q)))
          (delta_basis 2 q))
      (List.init (n + 1) (fun q -> q)) in
  List.map (fun n ->
      check ("Eilenberg-Zilber identities Delta2 x Delta1 " ^ string_of_int n)
        (reduction_identities ez n (pb n) (tb n)))
    [0; 1; 2; 3; 4]

let product_space_tests =
  let p = product_space s2 s3 in
  let pm = product_space m24 s2 in
  [ check "H(S2 x S3)"
      (List.for_all (fun n ->
           equal_abelian_group (space_homology p n)
             (if List.mem n [0; 2; 3; 5] then Ab (1, []) else Ab (0, [])))
          [0; 1; 2; 3; 4; 5; 6]);
    check "H(M(Z/2,4) x S2)"
      (List.for_all (fun n ->
           equal_abelian_group (space_homology pm n)
             (if n = 0 || n = 2 then Ab (1, [])
              else if n = 4 || n = 6 then Ab (0, [2])
              else Ab (0, [])))
          [0; 1; 2; 3; 4; 5; 6; 7]);
    check "product efhm identities"
      (let (Efhm (e, b)) = space_efhm p in
       let top_gens n =
         List.map (fun g -> Bcnb g)
           (List.map (fun s -> Gmsm s)
              (product_basis (sphere_basis 2) (sphere_basis 3) n))
         @ List.map (fun g -> Bcnc g)
           (basis b (n + 1))
         @ List.map (fun g -> Bcnd g) (basis b n) in
       List.for_all (fun n ->
           equivalence_identities e n (top_gens n)
             (List.map (fun s -> Gmsm s)
                (product_basis (sphere_basis 2) (sphere_basis 3) n))
             (basis b n))
         [0; 1; 2; 3; 4; 5]);
  ]

(* finite simplicial complexes given by facets, with homology known
   from the literature (the triangulations: the 7-vertex torus of
   Moebius and Csaszar, the 6-vertex projective plane; Betti numbers
   checked over Q, F_2 and F_3) *)
let tetrahedron_boundary = [[0; 1; 2]; [0; 1; 3]; [0; 2; 3]; [1; 2; 3]]

let torus7 =
  List.concat_map (fun i ->
      [List.sort compare [i; (i + 1) mod 7; (i + 3) mod 7];
       List.sort compare [i; (i + 2) mod 7; (i + 3) mod 7]])
    [0; 1; 2; 3; 4; 5; 6]

let projective_plane6 =
  [[1; 2; 4]; [1; 2; 6]; [1; 3; 4]; [1; 3; 5]; [1; 5; 6]; [2; 3; 5];
   [2; 3; 6]; [2; 4; 5]; [3; 4; 6]; [4; 5; 6]]

let triangle_and_edge = [[0; 1; 2]; [0; 1]; [3; 4]]

(* the simplices of the basis of the effective complex of a space *)
let space_basis_of (sp : space) (n : int) : simplex list =
  let (Efhm (_, b)) = space_efhm sp in
  List.map (fun g ->
      match g with Gmsm s -> s | _ -> invalid_arg "space_basis_of")
    (basis b n)

(* the homology of a complex in degrees 0 to 3 is the given list *)
let complex_homology_is (fs : int list list) (hs : abelian_group list)
  : bool =
  List.for_all2 (fun n h ->
      equal_abelian_group (space_homology (complex_space fs) n) h)
    [0; 1; 2; 3] hs

(* the basis of complex_space lists exactly the members of complex_set *)
let complex_basis_ok (fs : int list list) : bool =
  let x = complex_set fs and b = space_basis_of (complex_space fs) in
  List.for_all (fun n ->
      List.for_all (fun s -> simplicial_member x n s) (b n)
      && List.for_all (fun l ->
          simplicial_member x n (Vertices l)
          = List.exists (fun s -> equal_simplex s (Vertices l)) (b n))
        (vertex_subsets (largest_vertex fs) n))
    [0; 1; 2; 3]

let complex_tests =
  [ check "valid facets"
      (List.for_all valid_facets
         [tetrahedron_boundary; torus7; projective_plane6;
          triangle_and_edge]
       && not (valid_facets []) && not (valid_facets [[]])
       && not (valid_facets [[1; 0]]) && not (valid_facets [[-1; 0]]));
    check "H(boundary of the tetrahedron)"
      (complex_homology_is tetrahedron_boundary
         [Ab (1, []); Ab (0, []); Ab (1, []); Ab (0, [])]);
    check "H(torus)"
      (complex_homology_is torus7
         [Ab (1, []); Ab (2, []); Ab (1, []); Ab (0, [])]);
    check "H(projective plane)"
      (complex_homology_is projective_plane6
         [Ab (1, []); Ab (0, [2]); Ab (0, []); Ab (0, [])]);
    check "H(triangle and edge)"
      (complex_homology_is triangle_and_edge
         [Ab (2, []); Ab (0, []); Ab (0, []); Ab (0, [])]);
    check "complex bases"
      (List.for_all complex_basis_ok
         [tetrahedron_boundary; torus7; projective_plane6;
          triangle_and_edge]);
    check "complex simplicial identities"
      (List.for_all (fun n ->
           simplicial_identities (complex_set torus7) n
             (abstract_simplices (space_basis_of (complex_space torus7)) n))
          [2; 3]);
    check "Delta has no simplex of dimension -1"
      (not (simplicial_member (delta_set 2) (-1) (Vertices [])));
  ]

(* the checks of tables and facets: the projective plane with one
   simplex in each dimension is valid; tables with a missing face, a
   face of the wrong dimension, a wrong number of faces, a simplex twice,
   no vertex, or faces that violate the simplicial identities are not *)
let table_tests =
  let point = Absm (Dgop [], Cell "*") and a = Absm (Dgop [], Cell "a") in
  let rp2_table =
    [(0, "*", []); (1, "a", [point; point]);
     (2, "t", [a; Absm (Dgop [0], Cell "*"); a])] in
  let p = Absm (Dgop [], Cell "p") and q = Absm (Dgop [], Cell "q") in
  [ check "a valid table" (valid_table rp2_table);
    check "the table of S3 is valid"
      (valid_table
         [(0, "*", []);
          (3, "s3", List.init 4 (fun _ -> degenerate_vertex 2 "*"))]);
    check "a missing face"
      (not (valid_table [(0, "*", []); (1, "a", [point; q])]));
    check "a face of the wrong dimension"
      (not (valid_table [(0, "*", []); (1, "a", [point; point]);
                         (2, "t", [a; point; a])]));
    check "a wrong number of faces"
      (not (valid_table [(0, "*", []); (1, "a", [point])]));
    check "a simplex twice"
      (not (valid_table [(0, "*", []); (0, "*", [])]));
    check "no vertex" (not (valid_table [(1, "a", [])]));
    check "the simplicial identities"
      (not (valid_table
              [(0, "p", []); (0, "q", []); (1, "a", [q; p]);
               (2, "t", [a; a; a])]));
    check_raises "finite_space checks the table" (fun () ->
        finite_space "wrong" [(0, "*", []); (1, "a", [point; q])]);
    check_raises "complex_space checks the facets" (fun () ->
        complex_space [[1; 0]]);
    check_raises "the dimension of a sphere" (fun () -> sphere 0);
  ]

let () =
  run_suite "simplicial sets"
    (degeneracy_tests @ finite_tests @ product_tests @ delta_product_tests
     @ product_space_tests @ complex_tests @ table_tests)
