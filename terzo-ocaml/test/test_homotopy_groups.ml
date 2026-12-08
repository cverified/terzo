(* Tests of stage 6: cohomology classes, the simplices of K(pi, n) given
   by cocycles, the twisting operators of the Whitehead tower, and
   homotopy groups of spheres and of a Moore space. *)

open Integers
open Datatypes
open Order
open Combinations
open Chain_complexes
open Reductions
open Matrices
open Homology
open Simplicial_sets
open Simplicial_groups
open Spaces
open Finite_simplicial_sets
open Elementary_complexes
open Simplicial_complexes
open Cartesian_products
open Eilenberg_maclane_spaces
open Cohomology
open Whitehead
open Testing
open Invariants

let s x = Symbol x

(* a complex with H_2 = Z + Z/2 + Z/2 + Z/6 and a basis that is not adapted
   to it:
     d a = u, d b = u, d e = 2 u, d c = d f = 0,
     d p = 2 (a - b) + 4 c, d q = 6 c, d r = 2 f + 4 c *)
let messy =
  let gens n =
    match n with
    | 1 -> [s "u"]
    | 2 -> [s "a"; s "b"; s "c"; s "e"; s "f"]
    | 3 -> [s "p"; s "q"; s "r"]
    | _ -> [] in
  let d n g =
    match g with
    | Symbol ("a" | "b") -> generator_combination (n - 1) (s "u")
    | Symbol "e" -> Cmbn (n - 1, [(2, s "u")])
    | Symbol "p" ->
      combination_of_terms (n - 1) [(2, s "a"); (-2, s "b"); (4, s "c")]
    | Symbol "q" -> Cmbn (n - 1, [(6, s "c")])
    | Symbol "r" -> combination_of_terms (n - 1) [(2, s "f"); (4, s "c")]
    | _ -> zero_combination (n - 1) in
  let member n g = List.exists (equal_generator g) (gens n) in
  effective_chain_complex (chain_complex "messy" member d) gens

(* the kernel with coordinates: z A = 0, and the coordinates are dual to
   the kernel vectors *)
let kernel_correct (rows : (int * int) list list) : bool =
  let kernel = kernel_with_coordinates rows in
  let times_matrix z =
    List.fold_left (fun acc (i, x) ->
        add_scaled_row acc x (List.nth rows i))
      [] z in
  List.for_all (fun (z, _) -> times_matrix z = []) kernel
  && List.for_all (fun (z, _) ->
      List.for_all (fun (z', w') ->
          dot_product w' z = (if z' == z then 1 else 0))
        kernel)
    kernel

(* the cocycle of a cohomology class of E in degree n vanishes on the
   boundaries modulo m, and is onto Z/m on the cycles (or onto Z for
   m = 0) *)
let class_correct (e : effective_chain_complex) (n : int) : bool =
  let (m, coch) = cohomology_class e n in
  let c = effective_complex e in
  let modulo x = reduce_modulo m x in
  let on_boundaries =
    List.for_all (fun g ->
        modulo (evaluate_cochain coch (differential c (n + 1) g)) = 0)
      (basis e (n + 1)) in
  let (Mtrx (_, rows)) = differential_matrix e n in
  let bn = basis e n in
  let cycle z =
    Cmbn (n, List.map (fun (i, x) -> (x, List.nth bn i)) z) in
  let values =
    List.map (fun (z, _) -> evaluate_cochain coch (cycle z))
      (kernel_with_coordinates rows) in
  let g = List.fold_left gcd_int m values in
  on_boundaries && absolute_int g = 1

(* the complex with generators x0, ..., x(q-1) in degree 1 (cycles) and
   y0, ..., y(p-1) in degree 2, with d y_i the row i of the given rows
   (p, q <= 10): H_1 is the cokernel of the matrix *)
let matrix_complex (q : int) (rows : (int * int) list list)
  : effective_chain_complex =
  let x j = "x" ^ string_of_int j and y i = "y" ^ string_of_int i in
  symbolic_complex "matrix"
    (List.init q (fun j -> (1, x j)) @ List.mapi (fun i _ -> (2, y i)) rows)
    (List.mapi (fun i r -> (2, y i, List.map (fun (j, a) -> (a, x j)) r))
       rows)

(* a 6 x 6 matrix with entries of absolute value at most 20 whose
   diagonalization has the pivots 1, 1, 1, 1, -1, 48995630: the exact
   column transformation overflows, so the class has to be computed
   modulo the pivot *)
let overflow_rows =
  [[(0, -10); (1, 16); (2, -14); (3, -8); (4, -6); (5, -20)];
   [(0, -20); (1, -10); (2, -6); (3, -2); (4, 11); (5, 8)];
   [(0, -3); (1, -2); (2, -14); (4, -19); (5, 18)];
   [(0, -10); (1, 18); (2, 6); (3, 17); (4, 19); (5, 1)];
   [(0, -20); (1, 16); (2, -12); (3, 15); (4, 19); (5, 18)];
   [(0, 16); (1, -11); (2, 17); (3, 10); (4, 12); (5, -3)]]

(* pseudo-random matrices: p rows of q entries in [-b, b], from a linear
   congruential generator with the given seed *)
let random_rows (seed : int) (p : int) (q : int) (b : int)
  : (int * int) list list =
  let next s = (s * 1103515245 + 12345) land 0x7fffffff in
  let rec entries s k =
    if k = 0 then []
    else
      let s' = next s in
      ((s' lsr 8) mod (2 * b + 1) - b) :: entries s' (k - 1) in
  let values = entries (next seed) (p * q) in
  List.init p (fun i ->
      List.filter (fun (_, a) -> a <> 0)
        (List.init q (fun j -> (j, List.nth values (i * q + j)))))

(* the class of a matrix complex in degree 1 is correct and has the
   order of a torsion summand of H_1, if H_1 has torsion, or is free;
   matrices whose homology overflows already are passed over *)
let matrix_class_correct (q : int) (rows : (int * int) list list) : bool =
  let e = matrix_complex q rows in
  match smith_homology_group e 1 with
  | exception Overflow -> true
  | Ab (0, []) -> true
  | Ab (_, torsion) ->
    let (m, _) = cohomology_class e 1 in
    class_correct e 1
    && (match torsion with
        | [] -> m = 0
        | _ -> m > 1 && List.exists (fun t -> t mod m = 0) torsion)

let cohomology_tests =
  [ check "kernel with coordinates"
      (kernel_correct [[(0, 1); (1, 2)]; [(0, 2); (1, 4)]; []; [(1, 3)];
                       [(0, 1); (1, 5)]]);
    check "kernel with coordinates, zero matrix" (kernel_correct [[]; []]);
    check "kernel of d_2 of messy"
      (let (Mtrx (_, rows)) = differential_matrix messy 2 in
       kernel_correct rows && List.length (kernel_with_coordinates rows) = 4);
    check "H_2 of messy" (smith_homology_group messy 2 = Ab (1, [2; 2; 6]));
    check "cohomology class of messy" (class_correct messy 2);
    check "cohomology class of messy is torsion"
      (let (m, _) = cohomology_class messy 2 in m = 2 || m = 6);
    check "cohomology class of S3"
      (let e = efhm_effective (space_efhm (sphere 3)) in
       class_correct e 3 && fst (cohomology_class e 3) = 0);
    check "cohomology class of M(Z/2,4)"
      (let e = efhm_effective (space_efhm (moore 2 4)) in
       class_correct e 4 && fst (cohomology_class e 4) = 2);
    check_raises "no cohomology class in degree 2 of S3" (fun () ->
        cohomology_class (efhm_effective (space_efhm (sphere 3))) 2);
    check "H_1 of the overflow matrix"
      (smith_homology_group (matrix_complex 6 overflow_rows) 1
       = Ab (0, [48995630]));
    check "cohomology class of the overflow matrix"
      (let e = matrix_complex 6 overflow_rows in
       class_correct e 1 && fst (cohomology_class e 1) = 48995630);
    check "cohomology classes of 300 pseudo-random matrices"
      (List.for_all (fun seed ->
           let p = 1 + seed mod 7 and q = 1 + (seed / 7) mod 7 in
           matrix_class_correct q (random_rows seed p q 20))
          (List.init 300 (fun seed -> seed)));
  ]

(* a deterministic integer-valued (n-1)-cochain on Delta^d, depending on
   a seed *)
let cochain_value (seed : int) (face : int list) : int =
  let h =
    List.fold_left (fun h v -> (h * 7 + v * 3 + seed) mod 11) seed face in
  h mod 5 - 2

(* its coboundary, an n-cocycle: (delta b) s = sum (-1)^i b (d_i s) *)
let coboundary (b : int list -> int) (s : int list) : int =
  List.fold_left (fun acc i ->
      let face = List.filteri (fun j _ -> j <> i) s in
      acc + (if i mod 2 = 0 then b face else - b face))
    0 (List.init (List.length s) (fun i -> i))

(* the cocycle pulled back along the coface map delta_i *)
let pull_back (i : int) (c : int list -> int) (s : int list) : int =
  c (List.map (fun v -> if v >= i then v + 1 else v) s)

(* the simplices of K(Z/m, n) of the cocycles: the faces of the simplex
   of a cocycle are the simplices of the pulled back cocycles, and the
   simplices are members *)
let cocycle_faces_correct (m : int) (n : int) (d : int) : bool =
  let tower = eilenberg_maclane_tower m n in
  let group i = let (Sab g, _) = List.nth tower (i - 1) in g in
  let x = group_simplicial_set (group n) in
  List.for_all (fun seed ->
      let c = coboundary (cochain_value seed) in
      let a = cocycle_simplex group m n d c in
      abstract_member x d a
      && List.for_all (fun i ->
          equal_abstract_simplex (abstract_face x i d a)
            (cocycle_simplex group m n (d - 1) (pull_back i c)))
        (List.init (d + 1) (fun i -> i)))
    (List.init 12 (fun seed -> seed))

(* whether some cocycle simplices are non-degenerate, so that the test
   above is not empty *)
let some_nondegenerate (m : int) (n : int) (d : int) : bool =
  let tower = eilenberg_maclane_tower m n in
  let group i = let (Sab g, _) = List.nth tower (i - 1) in g in
  List.exists (fun seed ->
      let (Absm (dg, _)) =
        cocycle_simplex group m n d (coboundary (cochain_value seed)) in
      degeneracy_is_identity dg)
    (List.init 12 (fun seed -> seed))

let cocycle_tests =
  List.concat_map (fun (m, n, d) ->
      let name =
        Printf.sprintf "K(Z/%d,%d) cocycle simplices in dimension %d" m n d in
      [ check name (cocycle_faces_correct m n d);
        check (name ^ " non-degenerate") (some_nondegenerate m n d) ])
    [(0, 1, 3); (0, 2, 3); (0, 2, 4); (0, 2, 5); (0, 3, 4); (0, 3, 5);
     (2, 2, 4); (2, 3, 4); (2, 3, 5); (3, 2, 4); (0, 4, 5)]

(* the twisting identities of tau : X -> G on non-degenerate
   d-simplices x of X:
     d_i tau x = tau d_i x                     (i < d - 1),
     d_(d-1) tau x = (tau d_d x)^-1 tau d_(d-1) x *)
let twisting_identities (t : twisting_operator) (d : int)
    (simplices : simplex list) : bool =
  let x = twisting_base t and g = twisting_group t in
  let gx = group_simplicial_set g in
  List.for_all (fun y ->
      let a = Absm (Dgop [], y) in
      let ty = twist t d a in
      List.for_all (fun i ->
          equal_abstract_simplex (abstract_face gx i (d - 1) ty)
            (twist t (d - 1) (abstract_face x i d a)))
        (List.init (d - 1) (fun i -> i))
      && equal_abstract_simplex (abstract_face gx (d - 1) (d - 1) ty)
        (simplicial_product g (d - 2)
           (simplicial_inverse g (d - 2)
              (twist t (d - 1) (abstract_face x d d a)))
           (twist t (d - 1) (abstract_face x (d - 1) d a))))
    simplices

(* the simplicial identities d_i d_j = d_(j-1) d_i (i < j) *)
let simplicial_identities (x : simplicial_set) (n : int)
    (simplices : simplex list) : bool =
  List.for_all (fun y ->
      let a = Absm (Dgop [], y) in
      List.for_all (fun j ->
          List.for_all (fun i ->
              equal_abstract_simplex
                (abstract_face x i (n - 1) (abstract_face x j n a))
                (abstract_face x (j - 1) (n - 1) (abstract_face x i n a)))
            (List.init j (fun i -> i)))
        (List.init (n + 1) (fun j -> j)))
    simplices

(* the first stages of the Whitehead tower of S3: X4 = S3 x_tau K(Z,2)
   and the fibration X4 -> K(Z/2, 3) *)
let s3 = sphere 3
let (tau3, _) = whitehead_fibration s3 3
let x4 = whitehead_stage s3 3
let (tau4, _) = whitehead_fibration x4 4
let kz2_group =
  let (Sab g, _) = eilenberg_maclane_group_space 0 2 in g

(* non-degenerate d-simplices of X4: pairs of an abstract simplex of S3
   and a cocycle simplex of K(Z, 2) *)
let x4_samples (d : int) : simplex list =
  let group i = let (Sab g, _) = eilenberg_maclane_group_space 0 i in g in
  let fibre =
    List.map (fun seed ->
        cocycle_simplex group 0 2 d (coboundary (cochain_value seed)))
      (List.init 12 (fun seed -> seed))
    @ [simplicial_unit kz2_group d] in
  let base =
    degenerate_base_point (space_simplicial_set s3) d
    :: List.map (fun k -> Absm (Dgop k, Cell "s3"))
      (subsets_of_size d (d - 3)) in
  List.concat_map (fun a ->
      List.filter_map (fun b ->
          match product_simplex a b with
          | Absm (Dgop [], y) -> Some y
          | Absm (Dgop (_ :: _), _) -> None)
        fibre)
    base

let whitehead_tests =
  [ check "S3 -> K(Z,2) twisting identities"
      (twisting_identities tau3 3 [Cell "s3"]);
    check "X4 samples are non-degenerate members"
      (List.for_all (fun d ->
           let l = x4_samples d in
           List.length l > 3
           && List.for_all (simplicial_member (space_simplicial_set x4) d) l)
          [3; 4; 5]);
    check "X4 simplicial identities"
      (List.for_all (fun d ->
           simplicial_identities (space_simplicial_set x4) d (x4_samples d))
          [3; 4; 5]);
    check "X4 d o d"
      (List.for_all (fun d ->
           differential_squares_to_zero (space_chains x4) d
             (List.map (fun y -> Gmsm y) (x4_samples d)))
          [4; 5; 6]);
    check "X4 -> K(Z/2,3) twisting identities"
      (List.for_all (fun d -> twisting_identities tau4 d (x4_samples d))
         [3; 4; 5; 6]);
    check "X4 to its effective complex is a chain map"
      (let (Efhm (Hmeq (l, r), _)) = space_efhm x4 in
       let f = compose_maps (reduction_f r) (reduction_g l) in
       List.for_all (fun d ->
           map_commutes_with_differentials f d
             (List.map (fun y -> Gmsm y) (x4_samples d)))
         [3; 4; 5; 6]);
    check "H_*(X4) = Z, 0, 0, 0, Z/2, 0, Z/3 (Kenzo)"
      (List.map (space_homology x4) [0; 1; 2; 3; 4; 5; 6]
       = [Ab (1, []); Ab (0, []); Ab (0, []); Ab (0, []); Ab (0, [2]);
          Ab (0, []); Ab (0, [3])]);
  ]

(* homotopy groups of spheres (Toda, "Composition methods in homotopy
   groups of spheres", 1962) and of the Moore space M(Z/2, 4) (Kenzo,
   notebook 21) *)
let homotopy_tests =
  let pi (name, sp, k, expected) =
    let (g, t) = timed (fun () -> homotopy_group sp k) in
    Printf.printf "pi_%d(%s) = %s (%.2fs)\n%!" k name
      (abelian_group_string g) t;
    check (Printf.sprintf "pi_%d(%s)" k name) (g = expected) in
  List.map pi
    [("S2", sphere 2, 2, Ab (1, []));
     ("S2", sphere 2, 3, Ab (1, []));
     ("S2", sphere 2, 4, Ab (0, [2]));
     ("S2", sphere 2, 5, Ab (0, [2]));
     ("S3", sphere 3, 3, Ab (1, []));
     ("S3", sphere 3, 4, Ab (0, [2]));
     ("S3", sphere 3, 5, Ab (0, [2]));
     ("S3", sphere 3, 6, Ab (0, [12]));
     ("S4", sphere 4, 5, Ab (0, [2]));
     ("S4", sphere 4, 6, Ab (0, [2]));
     ("M(Z/2,4)", moore 2 4, 4, Ab (0, [2]));
     ("M(Z/2,4)", moore 2 4, 5, Ab (0, [2]))]
  @ [check_raises "pi_1 is not computed" (fun () ->
      homotopy_group (sphere 3) 1);
     check_raises "S1 is not simply connected" (fun () ->
         homotopy_group (sphere 1) 3);
     (* the boundary of a tetrahedron with an isolated fifth vertex:
        H_1 = 0, but the climb would not end *)
     check "a space that is not connected"
       (match
          homotopy_group
            (complex_space [[0; 1; 2]; [0; 1; 3]; [0; 2; 3]; [1; 2; 3]; [4]])
            3
        with
        | _ -> false
        | exception Invalid_argument _ -> true)]

(* sharing: S3 with a face operator that counts its evaluations.  The
   tower up to pi_5 evaluates the faces of S3 118 times (they are
   memoized in the constructions above them; the bound 400 leaves room
   for changes, but not for a lost cache), and computing the
   homology of a stage again evaluates nothing (the caches live in the
   stage) *)
let face_calls = ref 0
let counting_s3 =
  let x = space_simplicial_set s3 in
  let counting =
    simplicial_set "S3" (simplicial_member x) (base_point x)
      (fun i n y -> incr face_calls; face x i n y) in
  effective_space counting (fun n ->
      if n = 0 then [Cell "*"] else if n = 3 then [Cell "s3"] else [])

let sharing_tests =
  let x5 = whitehead_stage (whitehead_stage counting_s3 3) 4 in
  let h = space_homology x5 5 in
  let first = !face_calls in
  let h' = space_homology x5 5 in
  Printf.printf "faces of S3 evaluated for pi_5(S3): %d\n%!" first;
  [ check "pi_5(S3) through the counting S3" (h = Ab (0, [2]) && h' = h);
    check "few face evaluations (118 when written)" (first <= 400);
    check "no face evaluations when computing again"
      (!face_calls = first) ]

let () =
  run_suite "homotopy groups"
    (cohomology_tests @ cocycle_tests @ whitehead_tests @ homotopy_tests
     @ sharing_tests)
