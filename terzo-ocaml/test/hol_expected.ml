(* Writes the expected values of the tests by evaluation of the HOL Light
   port (terzo-hol-light/ml/tests/expected.ml): small computations, each
   as a pair of a HOL Light term and its value computed here, printed as
   a HOL Light term.  terzo-hol-light/ml/tests/run.ml evaluates the terms
   in the logic and compares.  Run with
     dune exec test/hol_expected.exe > ../terzo-hol-light/ml/tests/expected.ml
*)

open Datatypes
open Combinations
open Elementary_complexes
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
open Algebras
open Bar
open Classifying_spaces
open Eilenberg_maclane_spaces
open Loop_groups
open Coalgebras
open Cobar
open Loop_spaces
open Cohomology
open Whitehead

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

(* the Whitehead tower: cochains and cohomology classes, cocycles as
   simplices of K(Z/m, n), the Whitehead twisting.  The functions on faces of a
   simplex and on simplices are written twice, as OCaml functions and as
   HOL Light terms *)
let whitehead_tests : (string * string) list =
  let hrow r =
    hol_list (fun (j, a) -> "(" ^ hol_int j ^ "," ^ hol_int a ^ ")") r in
  let hpairs = function
    | [] -> "[]:((int#int)list#(int#int)list)list"
    | l -> hol_list (fun (z, w) -> "(" ^ hrow z ^ "," ^ hrow w ^ ")") l in
  let rows = [[(0, 2); (1, 4)]; [(0, 1); (1, 2)]; [(1, 3)]] in
  let rows2 = [[(0, 2); (1, 4); (2, 6)]; [(0, 4); (1, 2); (2, 8)]] in
  let hsome = function
    | Some i -> "SOME (" ^ hol_int i ^ ")" | None -> "NONE" in
  let eff_s2 = efhm_effective (space_efhm (sphere 2)) in
  let heff_s2 = "efhm_effective (space_efhm (sphere (&2)))" in
  let eff_m22 = efhm_effective (space_efhm (moore 2 2)) in
  let heff_m22 = "efhm_effective (space_efhm (moore (&2) (&2)))" in
  let class_value e he n g =
    let (m, coch) = cohomology_class e n in
    [("FST (cohomology_class (" ^ he ^ ") (" ^ hol_int n ^ "))", hol_int m);
     ("evaluate_cochain (SND (cohomology_class (" ^ he ^ ") ("
      ^ hol_int n ^ "))) (generator_combination (" ^ hol_int n ^ ") ("
      ^ hol_generator g ^ "))",
      hol_int (evaluate_cochain coch (generator_combination n g)))] in
  (* the groups K(Z/m, 1) and K(Z/m, 2) *)
  let grp m i =
    let (Sab g) = nerve_group m in
    if i = 1 then g
    else let (Sab g2) = classifying_group (Sab g) in g2 in
  let hgrp m = "(\\i. if i = &1 then abelian_group_of (nerve_group ("
               ^ hol_int m ^ ")) else abelian_group_of (classifying_group "
               ^ "(nerve_group (" ^ hol_int m ^ "))))" in
  (* cochains on Delta^3 *)
  let c2 s = if s = [0; 1; 2] then 1 else if s = [1; 2; 3] then 2
    else if s = [0; 2; 3] then 1 else 0 in
  let hc2 = "(\\s. if s = [&0; &1; &2] then &1 else if s = [&1; &2; &3] "
            ^ "then &2 else if s = [&0; &2; &3] then &1 else &0)" in
  let c3 s = if s = [0; 1; 2; 3] then 1 else 0 in
  let hc3 = "(\\s. if s = [&0; &1; &2; &3] then &1 else &0)" in
  let c1 s = if s = [0; 1] then 1 else if s = [1; 2] then 2 else 0 in
  let hc1 = "(\\s. if s = [&0; &1] then &1 else if s = [&1; &2] then &2 "
            ^ "else &0)" in
  let d3 = delta_set 3 in
  let hd3 = "delta_set (&3)" in
  let v l = Absm (Dgop [], Vertices l) in
  let cv y = match y with
    | Vertices [0; 1; 2] -> 1 | Vertices [1; 2; 3] -> 2 | _ -> 0 in
  let hcv = "(\\y. if y = Vertices [&0; &1; &2] then &1 else if y = "
            ^ "Vertices [&1; &2; &3] then &2 else &0)" in
  let tw m = whitehead_twisting d3 (grp m) m 2 cv in
  let htw m = "whitehead_twisting (" ^ hd3 ^ ") " ^ hgrp m ^ " ("
              ^ hol_int m ^ ") (&2) " ^ hcv in
  let s3 = space_simplicial_set (sphere 3) in
  let hs3 = "space_simplicial_set (sphere (&3))" in
  let cs3 y = match y with Cell "s3" -> 1 | _ -> 0 in
  let hcs3 = "(\\y. if y = Cell \"s3\" then &1 else &0)" in
  [("dot_product [(&0,&2); (&2,&3); (&5,-- &1)] [(&2,&4); (&3,&1); "
    ^ "(&5,&2)]",
    hol_int (dot_product [(0, 2); (2, 3); (5, -1)] [(2, 4); (3, 1); (5, 2)]));
   ("kernel_with_coordinates " ^ hol_rows rows,
    hpairs (kernel_with_coordinates rows));
   ("kernel_with_coordinates " ^ hol_rows rows2,
    hpairs (kernel_with_coordinates rows2));
   ("FST (diagonalize_with_columns (&0) (Mtrx (&3) " ^ hol_rows rows2
    ^ "))",
    hrow (fst (diagonalize_with_columns 0 (Mtrx (3, rows2)))));
   ("MAP (SND (diagonalize_with_columns (&0) (Mtrx (&3) " ^ hol_rows rows2
    ^ "))) [&0; &1; &2]",
    hol_list hrow
      (List.map (snd (diagonalize_with_columns 0 (Mtrx (3, rows2))))
         [0; 1; 2]));
   ("MAP (SND (diagonalize_with_columns (&2) (Mtrx (&3) " ^ hol_rows rows2
    ^ "))) [&0; &1; &2]",
    hol_list hrow
      (List.map (snd (diagonalize_with_columns 2 (Mtrx (3, rows2))))
         [0; 1; 2]));
   ("basis_position [Symbol \"a\"; Symbol \"b\"; Symbol \"c\"] "
    ^ "(Symbol \"b\")",
    hsome (basis_position [Symbol "a"; Symbol "b"; Symbol "c"]
             (Symbol "b")))]
  @ class_value eff_s2 heff_s2 2 (Gmsm (Cell "s2"))
  @ class_value eff_m22 heff_m22 2 (Gmsm (Cell "m2"))
  @ [("fundamental_simplex (&3) (&1)",
      hol_simplex (fundamental_simplex 3 1));
     ("head_cocycle (&3) (&3) " ^ hc2 ^ " [&0; &1]",
      hol_int (head_cocycle 3 3 c2 [0; 1]));
     ("head_cocycle (&3) (&3) " ^ hc2 ^ " [&0; &2]",
      hol_int (head_cocycle 3 3 c2 [0; 2]));
     ("cocycle_simplex " ^ hgrp 3 ^ " (&3) (&1) (&3) " ^ hc1,
      hol_abstract_simplex (cocycle_simplex (grp 3) 3 1 3 c1));
     ("cocycle_simplex " ^ hgrp 3 ^ " (&3) (&2) (&3) " ^ hc2,
      hol_abstract_simplex (cocycle_simplex (grp 3) 3 2 3 c2));
     ("cocycle_simplex " ^ hgrp 2 ^ " (&2) (&3) (&3) " ^ hc3,
      hol_abstract_simplex (cocycle_simplex (grp 2) 2 3 3 c3));
     ("cocycle_head " ^ hgrp 3 ^ " (&3) (&2) (&3) " ^ hc2,
      hol_abstract_simplex (cocycle_head (grp 3) 3 2 3 c2));
     ("simplex_face (" ^ hd3 ^ ") (&3) " ^ "(Absm (Dgop []) (Vertices "
      ^ "[&0; &1; &2; &3])) [&0; &2]",
      hol_abstract_simplex (simplex_face d3 3 (v [0; 1; 2; 3]) [0; 2]));
     ("twist (" ^ htw 3 ^ ") (&3) (Absm (Dgop []) (Vertices "
      ^ "[&0; &1; &2; &3]))",
      hol_abstract_simplex (twist (tw 3) 3 (v [0; 1; 2; 3])));
     ("twist (" ^ htw 3 ^ ") (&2) (Absm (Dgop []) (Vertices "
      ^ "[&1; &2; &3]))",
      hol_abstract_simplex (twist (tw 3) 2 (v [1; 2; 3])));
     ("twist (" ^ htw 3 ^ ") (&1) (Absm (Dgop []) (Vertices [&1; &2]))",
      hol_abstract_simplex (twist (tw 3) 1 (v [1; 2])));
     ("twist (whitehead_twisting (" ^ hs3 ^ ") " ^ hgrp 0 ^ " (&0) (&3) "
      ^ hcs3 ^ ") (&3) (Absm (Dgop []) (Cell \"s3\"))",
      hol_abstract_simplex
        (twist (whitehead_twisting s3 (grp 0) 0 3 cs3) 3
           (Absm (Dgop [], Cell "s3"))));
     ("is_zero_group (Ab (&0) [])", "T");
     ("is_zero_group (Ab (&0) [&2])", "F")]

let hol_bool (b : bool) : string = if b then "T" else "F"

(* a table of a finite simplicial set *)
let hol_table (t : (int * string * abstract_simplex list) list) : string =
  hol_list
    (fun (n, c, faces) ->
      "(" ^ hol_int n ^ "," ^ hol_string c ^ ","
      ^ hol_list hol_abstract_simplex faces ^ ")")
    t

(* a basis table and a differential table of a symbolic complex *)
let hol_basis_table (t : (int * string) list) : string =
  hol_list (fun (n, s) -> "(" ^ hol_int n ^ "," ^ hol_string s ^ ")") t

let hol_differential_table (t : (int * string * (int * string) list) list)
  : string =
  hol_list
    (fun (n, s, terms) ->
      "(" ^ hol_int n ^ "," ^ hol_string s ^ "," ^ hol_basis_table terms
      ^ ")")
    t

(* the checks of tables: valid_table and valid_symbolic_tables *)
let table_tests : (string * string) list =
  let point = Absm (Dgop [], Cell "*") and a = Absm (Dgop [], Cell "a") in
  let p = Absm (Dgop [], Cell "p") and q = Absm (Dgop [], Cell "q") in
  let tables =
    [[(0, "*", []); (1, "a", [point; point]);
      (2, "t", [a; Absm (Dgop [0], Cell "*"); a])];
     [(0, "p", []); (0, "q", []); (1, "a", [q; p]); (2, "t", [a; a; a])];
     [(0, "*", []); (1, "a", [point; q])];
     [(0, "*", []); (0, "*", [])]] in
  let symbolic =
    [([(0, "e0"); (1, "e1"); (2, "e2")], [(2, "e2", [(2, "e1")])]);
     ([(0, "v"); (1, "e"); (2, "t")],
      [(1, "e", [(1, "v")]); (2, "t", [(1, "e")])]);
     ([(0, "v"); (1, "e")], [(1, "e", [(1, "w")])])] in
  List.map (fun t -> ("valid_table " ^ hol_table t, hol_bool (valid_table t)))
    tables
  @ List.map
      (fun (bt, dt) ->
        ("valid_symbolic_tables " ^ hol_basis_table bt ^ " "
         ^ hol_differential_table dt,
         hol_bool (valid_symbolic_tables bt dt)))
      symbolic

let tests : (string * string) list =
  table_tests @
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
  @ (let hg m = "abelian_group_of (nerve_group (" ^ hol_int m ^ "))" in
     let hx m = "group_simplicial_set (" ^ hg m ^ ")" in
     let g m = match nerve_group m with Sab g -> g in
     let x m = group_simplicial_set (g m) in
     let nv l = Absm (Dgop [], Nerve l) in
     let ckz = chains (x 0) and circle = space_chains (sphere 1) in
     let hckz = "chains (" ^ hx 0 ^ ")"
     and hcircle = "space_chains (sphere (&1))" in
     let cr = circle_reduction ckz circle in
     let hcr = "circle_reduction (" ^ hckz ^ ") (" ^ hcircle ^ ")" in
     let alg = simplicial_group_algebra (g 3) (chains (x 3)) in
     let halg = "simplicial_group_algebra (" ^ hg 3 ^ ") (chains (" ^ hx 3
                ^ "))" in
     let w3 = classifying_simplicial_set (g 3) in
     let hw3 = "classifying_simplicial_set (" ^ hg 3 ^ ")" in
     let w2 = classifying_simplicial_set (g 2) in
     let hw2 = "classifying_simplicial_set (" ^ hg 2 ^ ")" in
     let total2 = chains (twisted_product (universal_twisting (g 2) w2)) in
     let htotal2 = "chains (twisted_product (universal_twisting (" ^ hg 2
                   ^ ") (" ^ hw2 ^ ")))" in
     let cwgb =
       tensor_product "t" (tensor_product "t" (chains w3) (chains (x 3)))
         (bar "b" alg) in
     let hcwgb = "tensor_product (tensor_product (chains (" ^ hw3
                 ^ ")) (chains (" ^ hx 3 ^ "))) (bar (" ^ halg ^ "))" in
     let word = [Deg (1, Gmsm (Nerve [1])); Deg (1, Gmsm (Nerve [2]))] in
     let zword = [Deg (1, Gmsm (Nerve [3])); Deg (1, Gmsm (Nerve [-2]))] in
     let l3 = [Absm (Dgop [1], Nerve [1]); Absm (Dgop [0], Nerve []);
               nv []] in
     let m3 = [nv [1; 2]; nv [2]; nv []] in
     let basis_ab n = if n = 1 then [Symbol "a"] else if n = 2
       then [Symbol "b"] else [] in
     let tw = Tnpr (Deg (2, Tnpr (Deg (1, Gmsm (Gbar [nv [1]])),
                                  Deg (1, Gmsm (Nerve [1])))),
                    Deg (2, Abar [Deg (1, Gmsm (Nerve [2]))])) in
     [("face (" ^ hx 3 ^ ") (&1) (&2) (Nerve [&1; &2])",
       hol_abstract_simplex (face (x 3) 1 2 (Nerve [1; 2])));
      ("face (" ^ hx 0 ^ ") (&1) (&3) (Nerve [&2; -- &2; &5])",
       hol_abstract_simplex (face (x 0) 1 3 (Nerve [2; -2; 5])));
      ("face (" ^ hx 0 ^ ") (&3) (&3) (Nerve [&2; -- &2; &5])",
       hol_abstract_simplex (face (x 0) 3 3 (Nerve [2; -2; 5])));
      ("simplicial_product (" ^ hg 3 ^ ") (&2) (" ^ hol_abstract_simplex
         (nv [1; 2]) ^ ") (Absm (Dgop [&0]) (Nerve [&2]))",
       hol_abstract_simplex
         (simplicial_product (g 3) 2 (nv [1; 2])
            (Absm (Dgop [0], Nerve [2]))));
      ("simplicial_inverse (" ^ hg 3 ^ ") (&2) (" ^ hol_abstract_simplex
         (nv [1; 2]) ^ ")",
       hol_abstract_simplex (simplicial_inverse (g 3) 2 (nv [1; 2])));
      ("apply_map_generator (reduction_f (" ^ hcr ^ ")) (&1) \
        (Gmsm (Nerve [&3]))",
       hol_combination
         (apply_map_generator (reduction_f cr) 1 (Gmsm (Nerve [3]))));
      ("apply_map_generator (reduction_h (" ^ hcr ^ ")) (&2) \
        (Gmsm (Nerve [&3; &4]))",
       hol_combination
         (apply_map_generator (reduction_h cr) 2 (Gmsm (Nerve [3; 4]))));
      ("apply_map_generator (reduction_h (" ^ hcr ^ ")) (&2) \
        (Gmsm (Nerve [-- &2; &1]))",
       hol_combination
         (apply_map_generator (reduction_h cr) 2 (Gmsm (Nerve [-2; 1]))));
      ("nerve_lists (&3) (&2)",
       hol_list (hol_list hol_int) (nerve_lists 3 2));
      ("apply_map_generator (algebra_product (" ^ halg ^ ")) (&2) \
        (Tnpr (Deg (&1) (Gmsm (Nerve [&1]))) (Deg (&1) (Gmsm (Nerve [&2]))))",
       hol_combination
         (apply_map_generator (algebra_product alg) 2
            (Tnpr (Deg (1, Gmsm (Nerve [1])), Deg (1, Gmsm (Nerve [2]))))));
      ("normalize_gbar (" ^ hg 2 ^ ") " ^ hol_list hol_abstract_simplex l3,
       hol_abstract_simplex (normalize_gbar (g 2) l3));
      ("gbar_list (" ^ hg 2 ^ ") (&3) (" ^ hol_abstract_simplex
         (normalize_gbar (g 2) l3) ^ ")",
       hol_list hol_abstract_simplex
         (gbar_list (g 2) 3 (normalize_gbar (g 2) l3)));
      ("face (" ^ hw3 ^ ") (&1) (&3) (Gbar " ^ hol_list hol_abstract_simplex
         m3 ^ ")",
       hol_abstract_simplex (face w3 1 3 (Gbar m3)));
      ("face (" ^ hw3 ^ ") (&2) (&3) (Gbar " ^ hol_list hol_abstract_simplex
         m3 ^ ")",
       hol_abstract_simplex (face w3 2 3 (Gbar m3)));
      ("simplicial_member (" ^ hw3 ^ ") (&3) (Gbar "
       ^ hol_list hol_abstract_simplex m3 ^ ")",
       if simplicial_member w3 3 (Gbar m3) then "T" else "F");
      ("differential (bar (" ^ halg ^ ")) (&4) (Abar "
       ^ hol_list hol_graded_generator word ^ ")",
       hol_combination (differential (bar "b" alg) 4 (Abar word)));
      ("bar_words (\\n. if n = &1 then [Symbol \"a\"] else if n = &2 \
        then [Symbol \"b\"] else []) (&5)",
       hol_list (hol_list hol_graded_generator) (bar_words basis_ab 5));
      ("apply_map_generator (bar_map (vertical_bar (" ^ hckz
       ^ ")) (vertical_bar (" ^ hcircle ^ ")) (reduction_f (" ^ hcr
       ^ "))) (&4) (Abar " ^ hol_list hol_graded_generator zword ^ ")",
       hol_combination
         (apply_map_generator
            (bar_map (vertical_bar "v" ckz) (vertical_bar "v" circle)
               (reduction_f cr)) 4 (Abar zword)));
      ("apply_map_generator (universal_contraction (" ^ hg 2 ^ ") ("
       ^ htotal2 ^ ")) (&1) (Gmsm (Crpr (" ^ hol_abstract_simplex
         (Absm (Dgop [], Gbar [nv [1]])) ^ ") (" ^ hol_abstract_simplex
         (nv [1]) ^ ")))",
       hol_combination
         (apply_map_generator (universal_contraction (g 2) total2) 1
            (Gmsm (Crpr (Absm (Dgop [], Gbar [nv [1]]), nv [1])))));
      ("apply_map_generator (bar_twisting_perturbation (" ^ halg ^ ") ("
       ^ hcwgb ^ ")) (&4) (" ^ hol_generator tw ^ ")",
       hol_combination
         (apply_map_generator (bar_twisting_perturbation alg cwgb) 4 tw))])
  @ (let hm = "space_simplicial_set (moore (&2) (&2))" in
     let m = space_simplicial_set (moore 2 2) in
     let hg = "loop_group (" ^ hm ^ ")" in
     let g = loop_group m in
     let hgm = "group_simplicial_set (" ^ hg ^ ")" in
     let gm = group_simplicial_set g in
     let cell c = Absm (Dgop [], Cell c) in
     let a = cell "a" and b = cell "b" in
     let word = [(a, 2); (b, 1); (b, -1); (a, -2); (a, 1); (b, 3)] in
     let dl = [(Absm (Dgop [2; 0], Cell "m2"), 1);
               (Absm (Dgop [2; 1], Cell "m2"), -1)] in
     let n3 = cell "n3" and m2 = cell "m2" in
     let l2 = [(n3, 2); (Absm (Dgop [1], Cell "m2"), -1)] in
     let hclgb = "simplicial_coalgebra (" ^ hm ^ ") (chains (" ^ hm ^ "))" in
     let clgb = simplicial_coalgebra m (chains m) in
     let hd2 = "delta_set (&2)" in
     let d2 = delta_set 2 in
     let hcob = "cobar (" ^ hclgb ^ ")" in
     let cob = cobar "c" clgb in
     let ckz = chains (group_simplicial_set
                         (match nerve_group 0 with
                          | Sab g -> g)) in
     let hckz = "chains (group_simplicial_set (abelian_group_of \
                 (nerve_group (&0))))" in
     let circle = space_chains (sphere 1) in
     let hcircle = "space_chains (sphere (&1))" in
     let cr = circle_reduction ckz circle in
     let hcr = "circle_reduction (" ^ hckz ^ ") (" ^ hcircle ^ ")" in
     let zword = [Deg (1, Gmsm (Nerve [3])); Deg (2, Gmsm (Nerve [3; 4]))] in
     let zword1 = [Deg (1, Gmsm (Nerve [3])); Deg (1, Gmsm (Nerve [-2]))] in
     let tau = canonical_twisting m g in
     let htau = "canonical_twisting (" ^ hm ^ ") (" ^ hg ^ ")" in
     let total = chains (twisted_product tau) in
     let htotal = "chains (twisted_product (" ^ htau ^ "))" in
     let base1 = Absm (Dgop [0], Cell "*") in
     let pair x y = Gmsm (Crpr (x, y)) in
     let lp l = Absm (Dgop [], Loop l) in
     let contraction_tests =
       [(1, pair base1 (lp [(m2, 1)]));
        (1, pair base1 (lp [(m2, -1)]));
        (1, pair base1 (lp [(m2, 2)]));
        (2, pair m2 (Absm (Dgop [1; 0], Loop [])));
        (2, pair (Absm (Dgop [1; 0], Cell "*")) (lp [(n3, 1)]));
        (2, pair (Absm (Dgop [1; 0], Cell "*")) (lp l2))] in
     let cxg = tensor_product "t" (chains m) (chains gm) in
     let hcxg = "tensor_product (chains (" ^ hm ^ ")) (chains (" ^ hgm
                ^ "))" in
     let uu = tensor_product "u" cob cxg in
     let huu = "tensor_product (" ^ hcob ^ ") (" ^ hcxg ^ ")" in
     let tu = Tnpr (Deg (1, Allp [Deg (2, Gmsm (Cell "m2"))]),
                    Deg (3, Tnpr (Deg (3, Gmsm (Cell "n3")),
                                  Deg (0, Gmsm (Loop []))))) in
     [("reduce_word " ^ hol_list (fun (x, e) ->
          "(" ^ hol_abstract_simplex x ^ "," ^ hol_int e ^ ")") word,
       hol_list (fun (x, e) ->
           "(" ^ hol_abstract_simplex x ^ "," ^ hol_int e ^ ")")
         (reduce_word word));
      ("normalize_loop (&3) " ^ hol_list (fun (x, e) ->
          "(" ^ hol_abstract_simplex x ^ "," ^ hol_int e ^ ")") dl,
       hol_abstract_simplex (normalize_loop 3 dl));
      ("face (" ^ hgm ^ ") (&2) (&2) (Loop " ^ hol_list (fun (x, e) ->
          "(" ^ hol_abstract_simplex x ^ "," ^ hol_int e ^ ")") l2 ^ ")",
       hol_abstract_simplex (face gm 2 2 (Loop l2)));
      ("face (" ^ hgm ^ ") (&0) (&2) (Loop " ^ hol_list (fun (x, e) ->
          "(" ^ hol_abstract_simplex x ^ "," ^ hol_int e ^ ")") l2 ^ ")",
       hol_abstract_simplex (face gm 0 2 (Loop l2)));
      ("simplicial_member (" ^ hgm ^ ") (&2) (Loop " ^ hol_list
         (fun (x, e) -> "(" ^ hol_abstract_simplex x ^ "," ^ hol_int e
                        ^ ")") l2 ^ ")",
       if simplicial_member gm 2 (Loop l2) then "T" else "F");
      ("simplicial_product (" ^ hg ^ ") (&2) (" ^ hol_abstract_simplex
         (lp l2) ^ ") (" ^ hol_abstract_simplex (lp [(n3, -1)]) ^ ")",
       hol_abstract_simplex (simplicial_product g 2 (lp l2) (lp [(n3, -1)])));
      ("simplicial_inverse (" ^ hg ^ ") (&2) (" ^ hol_abstract_simplex
         (lp l2) ^ ")",
       hol_abstract_simplex (simplicial_inverse g 2 (lp l2)));
      ("apply_map_generator (coproduct (simplicial_coalgebra (" ^ hd2
       ^ ") (chains (" ^ hd2 ^ ")))) (&2) (Gmsm (Vertices [&0; &1; &2]))",
       hol_combination
         (apply_map_generator
            (coproduct (simplicial_coalgebra d2 (chains d2))) 2
            (Gmsm (Vertices [0; 1; 2]))));
      ("differential (" ^ hcob ^ ") (&3) (Allp [Deg (&3) (Gmsm (Cell \
        \"n3\")); Deg (&2) (Gmsm (Cell \"m2\"))])",
       hol_combination
         (differential cob 3
            (Allp [Deg (3, Gmsm (Cell "n3")); Deg (2, Gmsm (Cell "m2"))])));
      ("cobar_words (\\n. if n = &2 then [Symbol \"a\"] else if n = &3 \
        then [Symbol \"b\"] else []) (&3)",
       hol_list (hol_list hol_graded_generator)
         (cobar_words (fun n -> if n = 2 then [Symbol "a"] else if n = 3
                        then [Symbol "b"] else []) 3));
      ("apply_map_generator (cobar_homotopy (vertical_cobar (" ^ hckz
       ^ ")) (reduction_h (" ^ hcr ^ ")) (compose_maps (reduction_g ("
       ^ hcr ^ ")) (reduction_f (" ^ hcr ^ ")))) (&1) (Allp "
       ^ hol_list hol_graded_generator zword ^ ")",
       hol_combination
         (apply_map_generator
            (cobar_homotopy (vertical_cobar "v" ckz) (reduction_h cr)
               (compose_maps (reduction_g cr) (reduction_f cr)))
            1 (Allp zword)));
      ("apply_map_generator (cobar_map (vertical_cobar (" ^ hckz
       ^ ")) (vertical_cobar (" ^ hcircle ^ ")) (reduction_f (" ^ hcr
       ^ "))) (&0) (Allp " ^ hol_list hol_graded_generator zword1 ^ ")",
       hol_combination
         (apply_map_generator
            (cobar_map (vertical_cobar "v" ckz) (vertical_cobar "v" circle)
               (reduction_f cr)) 0 (Allp zword1)));
      ("apply_map_generator (cobar_twisting_perturbation (" ^ hclgb ^ ") ("
       ^ huu ^ ")) (&4) (" ^ hol_generator tu ^ ")",
       hol_combination
         (apply_map_generator (cobar_twisting_perturbation clgb uu) 4 tu))]
     @ (let hw x = "(" ^ hol_abstract_simplex x ^ ")" in
        let hword l = hol_list (fun (x, e) ->
            "(" ^ hol_abstract_simplex x ^ "," ^ hol_int e ^ ")") l in
        let sp k = space_simplicial_set (sphere k) in
        let hsp k = "space_simplicial_set (sphere (" ^ hol_int k ^ "))" in
        let gs k = loop_group (sp k) in
        let hgs k = "loop_group (" ^ hsp k ^ ")" in
        let s2 = cell "s2" and s3 = cell "s3" in
        let u3 = [(Absm (Dgop [0], Cell "s2"), 1);
                  (Absm (Dgop [1], Cell "s2"), -2)] in
        let w2 = [(n3, 1); (Absm (Dgop [0], Cell "m2"), -1)] in
        [("loop_word (Absm (Dgop [&1]) (Loop " ^ hword [(s2, 2); (s2, -1)]
          ^ "))",
          hword (loop_word (Absm (Dgop [1], Loop [(s2, 2); (s2, -1)]))));
         ("face (group_simplicial_set (" ^ hgs 2 ^ ")) (&1) (&1) (Loop "
          ^ hword [(s2, 2)] ^ ")",
          hol_abstract_simplex
            (face (group_simplicial_set (gs 2)) 1 1 (Loop [(s2, 2)])));
         ("face (group_simplicial_set (" ^ hgs 2 ^ ")) (&2) (&2) (Loop "
          ^ hword u3 ^ ")",
          hol_abstract_simplex
            (face (group_simplicial_set (gs 2)) 2 2 (Loop u3)));
         ("simplicial_product (" ^ hgs 2 ^ ") (&2) " ^ hw (lp u3)
          ^ " (Absm (Dgop [&1]) (Loop " ^ hword [(s2, 1)] ^ "))",
          hol_abstract_simplex
            (simplicial_product (gs 2) 2 (lp u3)
               (Absm (Dgop [1], Loop [(s2, 1)]))));
         ("face (group_simplicial_set (" ^ hgs 3 ^ ")) (&2) (&2) (Loop "
          ^ hword [(s3, -2)] ^ ")",
          hol_abstract_simplex
            (face (group_simplicial_set (gs 3)) 2 2 (Loop [(s3, -2)])));
         ("simplicial_product (" ^ hgs 3 ^ ") (&2) " ^ hw (lp [(s3, 2)])
          ^ " " ^ hw (lp [(s3, -1)]),
          hol_abstract_simplex
            (simplicial_product (gs 3) 2 (lp [(s3, 2)]) (lp [(s3, -1)])));
         ("simplicial_inverse (" ^ hgs 2 ^ ") (&2) " ^ hw (lp u3),
          hol_abstract_simplex (simplicial_inverse (gs 2) 2 (lp u3)));
         ("face (" ^ hgm ^ ") (&1) (&2) (Loop " ^ hword w2 ^ ")",
          hol_abstract_simplex (face gm 1 2 (Loop w2)));
         ("twist (" ^ htau ^ ") (&3) " ^ hw n3,
          hol_abstract_simplex (twist tau 3 n3));
         ("twist (" ^ htau ^ ") (&3) " ^ hw (Absm (Dgop [1], Cell "m2")),
          hol_abstract_simplex (twist tau 3 (Absm (Dgop [1], Cell "m2"))));
         ("twist (" ^ htau ^ ") (&3) " ^ hw (Absm (Dgop [2], Cell "m2")),
          hol_abstract_simplex (twist tau 3 (Absm (Dgop [2], Cell "m2"))))])
     @ List.map (fun (n, t) ->
         ("apply_map_generator (twisted_product_contraction (" ^ hm
          ^ ") (" ^ htotal ^ ")) (" ^ hol_int n ^ ") (" ^ hol_generator t
          ^ ")",
          hol_combination
            (apply_map_generator (twisted_product_contraction m total) n t)))
         contraction_tests)
  @ whitehead_tests

let () =
  print_string
    "(* Generated by terzo-ocaml/test/hol_expected.ml: HOL Light terms and\n\
    \   their values computed by the OCaml text, for tests/run.ml. *)\n\n\
     let terzo_expected = [\n";
  List.iteri (fun i (t, v) ->
      Printf.printf "  (`%s`,\n   `%s`)%s\n" t v
        (if i + 1 < List.length tests then ";" else "];;"))
    tests
