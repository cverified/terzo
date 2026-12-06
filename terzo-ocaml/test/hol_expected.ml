(* Writes the expected values of the tests by evaluation of the HOL Light
   port (terzo-hol-light/ml/tests/expected.ml): small computations, each
   as a pair of a HOL Light term and its value computed here, printed as
   a HOL Light term.  terzo-hol-light/ml/tests/run.ml evaluates the terms
   in the logic and compares.  Run with
     dune exec test/hol_expected.exe > ../terzo-hol-light/ml/tests/expected.ml
*)

open Datatypes
open Chain_complexes
open Matrices
open Simplicial_sets
open Spaces
open Finite_simplicial_sets
open Reductions
open Cones
open Bicones
open Tensor_products
open Cartesian_products
open Simplicial_groups
open Twisted_products

(* printing values as HOL Light terms *)
let hol_int (n : int) : string =
  if n < 0 then "-- &" ^ string_of_int (-n) else "&" ^ string_of_int n

let hol_list (f : 'a -> string) (l : 'a list) : string =
  "[" ^ String.concat "; " (List.map f l) ^ "]"

let hol_string (s : string) : string = "\"" ^ s ^ "\""

let rec hol_simplex (x : simplex) : string =
  match x with
  | Cell s -> "Cell " ^ hol_string s
  | Vertices l -> "Vertices " ^ hol_list hol_int l
  | Nerve l -> "Nerve " ^ hol_list hol_int l
  | Crpr (a, b) ->
    "Crpr (" ^ hol_abstract_simplex a ^ ") (" ^ hol_abstract_simplex b ^ ")"
  | Loop w ->
    "Loop "
    ^ hol_list (fun (a, e) -> "(" ^ hol_abstract_simplex a ^ "," ^ hol_int e
                              ^ ")") w
  | Gbar l -> "Gbar " ^ hol_list hol_abstract_simplex l

and hol_abstract_simplex (Absm (Dgop d, x)) : string =
  "Absm (Dgop " ^ hol_list hol_int d ^ ") (" ^ hol_simplex x ^ ")"

let rec hol_generator (g : generator) : string =
  match g with
  | Symbol s -> "Symbol " ^ hol_string s
  | Gmsm x -> "Gmsm (" ^ hol_simplex x ^ ")"
  | Tnpr (a, b) ->
    "Tnpr (" ^ hol_graded_generator a ^ ") (" ^ hol_graded_generator b ^ ")"
  | Con0 x -> "Con0 (" ^ hol_generator x ^ ")"
  | Con1 x -> "Con1 (" ^ hol_generator x ^ ")"
  | Bcnb x -> "Bcnb (" ^ hol_generator x ^ ")"
  | Bcnc x -> "Bcnc (" ^ hol_generator x ^ ")"
  | Bcnd x -> "Bcnd (" ^ hol_generator x ^ ")"
  | Abar l -> "Abar " ^ hol_list hol_graded_generator l
  | Allp l -> "Allp " ^ hol_list hol_graded_generator l

and hol_graded_generator (Deg (d, g)) : string =
  "Deg (" ^ hol_int d ^ ") (" ^ hol_generator g ^ ")"

let hol_combination (Cmbn (n, l)) : string =
  "Cmbn (" ^ hol_int n ^ ") "
  ^ hol_list (fun (a, g) -> "(" ^ hol_int a ^ "," ^ hol_generator g ^ ")") l

let hol_group (Ab (r, ts)) : string =
  "Ab (" ^ hol_int r ^ ") " ^ hol_list hol_int ts

let hol_rows (rows : (int * int) list list) : string =
  hol_list (hol_list (fun (j, a) -> "(" ^ hol_int j ^ "," ^ hol_int a ^ ")"))
    rows

(* the tests: (HOL Light term, value) *)
let tetrahedron_boundary = [[0; 1; 2]; [0; 1; 3]; [0; 2; 3]; [1; 2; 3]]

let torus7 =
  List.concat_map (fun i ->
      [List.sort compare [i; (i + 1) mod 7; (i + 3) mod 7];
       List.sort compare [i; (i + 2) mod 7; (i + 3) mod 7]])
    [0; 1; 2; 3; 4; 5; 6]

let projective_plane6 =
  [[1; 2; 4]; [1; 2; 6]; [1; 3; 4]; [1; 3; 5]; [1; 5; 6]; [2; 3; 5];
   [2; 3; 6]; [2; 4; 5]; [3; 4; 6]; [4; 5; 6]]

let matrices =
  [Mtrx (3, [[(0, 2); (1, 4)]; [(0, 6); (2, 3)]]);
   Mtrx (2, [[(0, 2); (1, 4)]; [(0, 4); (1, 8)]]);
   Mtrx (3, [[(0, 6)]; [(1, 4)]; [(0, 3); (1, 2); (2, 5)]])]

let homology_tests (name : string) (sp : space) (degrees : int list) =
  List.map (fun n ->
      ("space_homology (" ^ name ^ ") (" ^ hol_int n ^ ")",
       hol_group (space_homology sp n)))
    degrees

let tests : (string * string) list =
  [("differential (chains (space_simplicial_set (sphere (&2)))) (&2) \
     (Gmsm (Cell \"s2\"))",
    hol_combination
      (differential (chains (space_simplicial_set (sphere 2))) 2
         (Gmsm (Cell "s2"))));
   ("differential (chains (delta_set (&3))) (&2) \
     (Gmsm (Vertices [&0; &1; &3]))",
    hol_combination
      (differential (chains (delta_set 3)) 2 (Gmsm (Vertices [0; 1; 3]))));
   ("face (delta_set (&3)) (&1) (&2) (Vertices [&0; &2; &3])",
    hol_abstract_simplex (face (delta_set 3) 1 2 (Vertices [0; 2; 3])));
   ("abstract_face (space_simplicial_set (moore (&2) (&2))) (&0) (&2) \
     (degenerate_vertex (&2) \"*\")",
    hol_abstract_simplex
      (abstract_face (space_simplicial_set (moore 2 2)) 0 2
         (degenerate_vertex 2 "*")));
   ("differential (cone (identity_map (chains (space_simplicial_set \
     (sphere (&2)))))) (&3) (Con1 (Gmsm (Cell \"s2\")))",
    hol_combination
      (differential
         (cone "c" (identity_map (chains (space_simplicial_set (sphere 2)))))
         3 (Con1 (Gmsm (Cell "s2")))));
   ("differential (bicone (trivial_reduction (chains (delta_set (&1)))) \
     (trivial_reduction (chains (delta_set (&1))))) (&0) \
     (Bcnc (Gmsm (Vertices [&0; &1])))",
    hol_combination
      (differential
         (bicone "b" (trivial_reduction (chains (delta_set 1)))
            (trivial_reduction (chains (delta_set 1))))
         0 (Bcnc (Gmsm (Vertices [0; 1])))));
   ("differential (tensor_product (chains (delta_set (&1))) \
     (chains (delta_set (&1)))) (&2) \
     (Tnpr (Deg (&1) (Gmsm (Vertices [&0; &1]))) \
     (Deg (&1) (Gmsm (Vertices [&0; &1]))))",
    hol_combination
      (differential
         (tensor_product "t" (chains (delta_set 1)) (chains (delta_set 1)))
         2 (Tnpr (Deg (1, Gmsm (Vertices [0; 1])),
                  Deg (1, Gmsm (Vertices [0; 1]))))));
   ("invariant_factors [&2; &3; &4; &6]",
    hol_list hol_int (invariant_factors [2; 3; 4; 6]))]
  @ List.map (fun (Mtrx (c, rows) as m) ->
      ("diagonal_entries (Mtrx (" ^ hol_int c ^ ") " ^ hol_rows rows ^ ")",
       hol_list hol_int (diagonal_entries m)))
    matrices
  @ homology_tests "sphere (&2)" (sphere 2) [0; 1; 2; 3]
  @ homology_tests "moore (&2) (&2)" (moore 2 2) [0; 1; 2; 3]
  @ homology_tests "delta (&2)" (delta 2) [-1; 0; 1; 2]
  @ List.concat_map (fun fs ->
      homology_tests
        ("complex_space " ^ hol_list (hol_list hol_int) fs)
        (Simplicial_complexes.complex_space fs) [0; 1; 2])
    [tetrahedron_boundary; torus7; projective_plane6]
  @ List.map (fun n ->
      ("efhm_homology (tensor_efhm (tensor_product (space_chains \
        (sphere (&2))) (space_chains (sphere (&2)))) (space_efhm \
        (sphere (&2))) (space_efhm (sphere (&2)))) (" ^ hol_int n ^ ")",
       hol_group
         (efhm_homology
            (tensor_efhm "t"
               (tensor_product "t" (space_chains (sphere 2))
                  (space_chains (sphere 2)))
               (space_efhm (sphere 2)) (space_efhm (sphere 2))) n)))
    [2; 3; 4]
  @ (let d1 = delta_set 1 in
     let p = product_set d1 d1 in
     let cp = chains p in
     let t = tensor_product "t" (chains d1) (chains d1) in
     let s01 = Vertices [0; 1] in
     let hp = "product_set (delta_set (&1)) (delta_set (&1))" in
     let hcp = "chains (" ^ hp ^ ")" in
     let ht = "tensor_product (chains (delta_set (&1))) \
               (chains (delta_set (&1)))" in
     let g2 = Gmsm (Crpr (Absm (Dgop [0], s01), Absm (Dgop [1], s01))) in
     let g1 = Gmsm (Crpr (Absm (Dgop [], s01), Absm (Dgop [], s01))) in
     let tt = Tnpr (Deg (1, Gmsm s01), Deg (1, Gmsm s01)) in
     [("shuffle_operator (&1) (&2)",
       hol_list (fun (c, (a, b)) ->
           "(" ^ hol_int c ^ ",(" ^ hol_list hol_int a ^ ","
           ^ hol_list hol_int b ^ "))") (shuffle_operator 1 2));
      ("face (" ^ hp ^ ") (&1) (&2) (" ^ hol_simplex
         (match g2 with Gmsm x -> x | _ -> assert false) ^ ")",
       hol_abstract_simplex
         (face p 1 2 (match g2 with Gmsm x -> x | _ -> assert false)));
      ("apply_map_generator (alexander_whitney (delta_set (&1)) \
        (delta_set (&1)) (" ^ hcp ^ ") (" ^ ht ^ ")) (&2) ("
       ^ hol_generator g2 ^ ")",
       hol_combination
         (apply_map_generator (alexander_whitney d1 d1 cp t) 2 g2));
      ("apply_map_generator (alexander_whitney (delta_set (&1)) \
        (delta_set (&1)) (" ^ hcp ^ ") (" ^ ht ^ ")) (&1) ("
       ^ hol_generator g1 ^ ")",
       hol_combination
         (apply_map_generator (alexander_whitney d1 d1 cp t) 1 g1));
      ("apply_map_generator (eilenberg_maclane (" ^ ht ^ ") (" ^ hcp
       ^ ")) (&2) (" ^ hol_generator tt ^ ")",
       hol_combination
         (apply_map_generator (eilenberg_maclane t cp) 2 tt));
      ("apply_map_generator (shih_homotopy (delta_set (&1)) \
        (delta_set (&1)) (" ^ hcp ^ ")) (&1) (" ^ hol_generator g1 ^ ")",
       hol_combination
         (apply_map_generator (shih_homotopy d1 d1 cp) 1 g1))])
  @ homology_tests "product_space (sphere (&1)) (sphere (&1))"
      (product_space (sphere 1) (sphere 1)) [1; 2]
  @ (let pt = delta_set 0 in
     let g = Smgr (pt, (fun _ _ b -> b), (fun _ a -> a)) in
     let s2 = space_simplicial_set (sphere 2) in
     let tw = Twist (s2, g, fun n _ -> simplicial_unit g (n - 1)) in
     let hg = "Smgr (delta_set (&0)) (\\n a b. b) (\\n a. a)" in
     let htw =
       "Twist (space_simplicial_set (sphere (&2))) (" ^ hg
       ^ ") (\\n x. simplicial_unit (" ^ hg ^ ") (n - &1))" in
     let c = chains (product_set s2 pt) in
     let hc = "chains (product_set (space_simplicial_set (sphere (&2))) \
               (delta_set (&0)))" in
     let a2 = Absm (Dgop [], Cell "s2") in
     let x2 = Crpr (a2, Absm (Dgop [1; 0], Vertices [0])) in
     let a3 = Absm (Dgop [1], Cell "s2") in
     let x3 =
       Crpr (Absm (Dgop [2], Cell "s2"), Absm (Dgop [2; 1; 0], Vertices [0]))
     in
     let tn = Tnpr (Deg (-1, Symbol "a"), Deg (3, Symbol "b")) in
     [("twist (" ^ htw ^ ") (&2) (" ^ hol_abstract_simplex a2 ^ ")",
       hol_abstract_simplex (twist tw 2 a2));
      ("twist (" ^ htw ^ ") (&3) (" ^ hol_abstract_simplex a3 ^ ")",
       hol_abstract_simplex (twist tw 3 a3));
      ("face (twisted_product (" ^ htw ^ ")) (&2) (&2) (" ^ hol_simplex x2
       ^ ")",
       hol_abstract_simplex (face (twisted_product tw) 2 2 x2));
      ("apply_map_generator (twisting_perturbation (" ^ htw ^ ") (" ^ hc
       ^ ")) (&2) (Gmsm (" ^ hol_simplex x2 ^ "))",
       hol_combination
         (apply_map_generator (twisting_perturbation tw c) 2 (Gmsm x2)));
      ("base_dimension_bound (&3) (Gmsm (" ^ hol_simplex x3 ^ "))",
       hol_int (base_dimension_bound 3 (Gmsm x3)));
      ("left_degree_bound (&2) (" ^ hol_generator tn ^ ")",
       hol_int (left_degree_bound 2 tn))]
     (* fibration_total_space is not evaluated in the logic: its homology
        took more than 5 minutes even in degree 0, and the basis of its
        effective complex more than 2 (evaluation by rewriting builds the
        whole construction, and the perturbation series are not
        memoized); test_fibrations.ml tests it in OCaml *)
  )

let () =
  print_string
    "(* Generated by terzo-ocaml/test/hol_expected.ml: HOL Light terms and\n\
    \   their values computed by the OCaml text, for tests/run.ml. *)\n\n\
     let terzo_expected = [\n";
  List.iteri (fun i (t, v) ->
      Printf.printf "  (`%s`,\n   `%s`)%s\n" t v
        (if i + 1 < List.length tests then ";" else "];;"))
    tests
