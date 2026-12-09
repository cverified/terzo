(* The toplevel input of "A Tutorial Introduction to Terzo"
   (tutorial.tex), in order.  Run it from the directory terzo-ocaml:

     ocaml -short-paths -init top.ml < ../doc/tutorial.ml

   The script tutorial-check.sh runs it and puts the outputs in
   tutorial-out/, from where the tutorial includes them.  Lines of the
   form (* @chunk name *) start the listing tutorial-out/name.txt, and
   (* @show n *) before a phrase shows only the first n lines of its
   output, followed by "...".  Other comments are not shown. *)

(* Section 2: how values print *)
(* @chunk values *)
Absm (Dgop [3; 1], Cell "s3");;
Cmbn (3, [(2, Symbol "a"); (-1, Symbol "b")]);;
Ab (1, [2; 12]);;
abelian_group_string (Ab (1, [2; 12]));;

(* Section 3: chain complexes given by hand *)
(* @chunk complex *)
let rp2 =
  symbolic_complex "RP2" [(0, "v"); (1, "e"); (2, "t")]
    [(2, "t", [(2, "e")])];;
basis rp2 1;;
differential (effective_complex rp2) 2 (Symbol "t");;
smith_homology_groups rp2 0 3;;

(* @chunk smith *)
let c =
  symbolic_complex "C" [(1, "a"); (1, "b"); (1, "c"); (2, "x"); (2, "y")]
    [(2, "x", [(2, "a"); (4, "b")]); (2, "y", [(6, "b"); (12, "c")])];;
differential_matrix c 2;;
smith_homology_group c 1;;

(* Section 4: simplicial sets *)
(* @chunk helpers *)
let homology s m n =
  List.init (n - m + 1)
    (fun i -> abelian_group_string (space_homology s (m + i)));;
let timed f x =
  let t = Sys.time () in
  let y = f x in
  Printf.printf "(%.2f s)\n" (Sys.time () -. t); y;;

(* @chunk sphere *)
(* @show 2 *)
let s3 = sphere 3;;
let x = space_simplicial_set s3;;
face x 1 3 (Cell "s3");;
differential (space_chains s3) 3 (Gmsm (Cell "s3"));;
homology s3 0 4;;

(* @chunk moore *)
differential (space_chains (moore 2 4)) 5 (Gmsm (Cell "n5"));;
homology (moore 2 4) 0 6;;
homology (moore 3 4) 0 6;;

(* @chunk complexes *)
differential (space_chains (delta 3)) 2 (Gmsm (Vertices [0; 1; 3]));;
(* @show 1 *)
let torus =
  complex_space
    [[0; 1; 3]; [0; 2; 3]; [1; 2; 4]; [1; 3; 4]; [2; 3; 5]; [2; 4; 5];
     [3; 4; 6]; [3; 5; 6]; [0; 4; 5]; [0; 4; 6]; [1; 5; 6]; [0; 1; 5];
     [0; 2; 6]; [1; 2; 6]];;
homology torus 0 3;;
(* @show 1 *)
let projective_plane =
  complex_space
    [[1; 2; 4]; [1; 2; 6]; [1; 3; 4]; [1; 3; 5]; [1; 5; 6]; [2; 3; 5];
     [2; 3; 6]; [2; 4; 5]; [3; 4; 6]; [4; 5; 6]];;
homology projective_plane 0 3;;

(* @chunk finite *)
let point = Absm (Dgop [], Cell "*") and a = Absm (Dgop [], Cell "a");;
(* @show 1 *)
let rp2_space =
  finite_space "RP2"
    [(0, "*", []); (1, "a", [point; point]);
     (2, "t", [a; Absm (Dgop [0], Cell "*"); a])];;
differential (space_chains rp2_space) 2 (Gmsm (Cell "t"));;
homology rp2_space 0 3;;
(* @show 1 *)
let dunce_hat =
  finite_space "dunce hat"
    [(0, "*", []); (1, "a", [point; point]); (2, "t", [a; a; a])];;
homology dunce_hat 0 3;;

(* Section 5: products and the Eilenberg-Zilber reduction *)
(* @chunk product *)
(* @show 1 *)
let p = product_space (sphere 2) (sphere 3);;
homology p 0 6;;
let e = efhm_effective (space_efhm p);;
basis e 5;;

(* @chunk ez *)
let d1 = space_simplicial_set (delta 1);;
let square = product_set d1 d1;;
let t =
  tensor_product "C D1 (x) C D1" (space_chains (delta 1))
    (space_chains (delta 1));;
(* @show 1 *)
let ez = eilenberg_zilber d1 d1 (chains square) t;;
let edge = Absm (Dgop [], Vertices [0; 1]);;
let diagonal = Gmsm (Crpr (edge, edge));;
apply_map_generator (reduction_f ez) 1 diagonal;;
apply_map_generator (reduction_h ez) 1 diagonal;;
apply_map_generator (reduction_g ez) 2
  (Tnpr (Deg (1, Gmsm (Vertices [0; 1])), Deg (1, Gmsm (Vertices [0; 1]))));;

(* Section 6: loop spaces *)
(* @chunk loopgroup *)
let g = loop_group (space_simplicial_set (sphere 3));;
let s = Absm (Dgop [], Loop [(Absm (Dgop [], Cell "s3"), 1)]);;
simplicial_product g 2 s s;;
simplicial_product g 2 s (simplicial_inverse g 2 s);;
face (group_simplicial_set g) 0 2 (Loop [(Absm (Dgop [], Cell "s3"), 1)]);;

(* @chunk loop *)
(* @show 2 *)
let o = loop_space (sphere 3);;
timed (homology o 0) 8;;
let e = efhm_effective (space_efhm o);;
basis e 4;;
(* @show 2 *)
let o2 = loop_space o;;
timed (homology o2 0) 7;;
List.init 9 (fun n -> List.length (basis (efhm_effective (space_efhm o2)) n));;
basis (efhm_effective (space_efhm o2)) 3;;

(* Section 7: classifying spaces and Eilenberg-MacLane spaces *)
(* @chunk nerve *)
(* @show 1 *)
let (Sab z, k1) = nerve_space 0;;
face (group_simplicial_set z) 1 3 (Nerve [2; -5; 4]);;
simplicial_product z 2 (Absm (Dgop [], Nerve [1; 2]))
  (Absm (Dgop [], Nerve [3; -2]));;
homology k1 0 3;;
homology (snd (nerve_space 2)) 0 6;;

(* @chunk kpin *)
(* @show 1 *)
let kz2 = eilenberg_maclane_space 0 2;;
homology kz2 0 8;;
face (space_simplicial_set kz2) 0 3
  (Gbar [Absm (Dgop [], Nerve [1; 2]); Absm (Dgop [], Nerve [3]);
         Absm (Dgop [], Nerve [])]);;
timed (homology (eilenberg_maclane_space 0 3) 0) 10;;
timed (homology (eilenberg_maclane_space 2 3) 0) 9;;

(* Section 8: homotopy groups *)
(* @chunk homotopy *)
homotopy_group (sphere 2) 3;;
timed (homotopy_group (sphere 3)) 4;;
timed (homotopy_group (sphere 3)) 5;;
timed (homotopy_group (sphere 3)) 6;;
timed (homotopy_group (moore 2 4)) 5;;
(* @show 1 *)
let tetrahedron = complex_space [[0; 1; 2]; [0; 1; 3]; [0; 2; 3]; [1; 2; 3]];;
homotopy_group tetrahedron 4;;

(* @chunk tower *)
(* @show 3 *)
let (tau, k) = whitehead_fibration (sphere 3) 3;;
simplicial_set_name (space_simplicial_set k);;
twist tau 3 (Absm (Dgop [], Cell "s3"));;
(* @show 1 *)
let x4 = whitehead_stage (sphere 3) 3;;
homology x4 0 6;;
(* @show 1 *)
let x5 = whitehead_stage x4 4;;
homology x5 0 6;;
(* @show 1 *)
let x6 = whitehead_stage x5 5;;
timed (homology x6 0) 6;;
(* @show 1 *)
let x7 = whitehead_stage x6 6;;
timed (space_homology x7) 6;;
timed (homotopy_group (moore 3 4)) 5;;

(* Section 9: when things go wrong *)
(* @chunk errors *)
moore 3 3;;
homotopy_group (sphere 1) 3;;
homotopy_group rp2_space 2;;
loop_space (sphere 1);;
apply_map_generator (reduction_f ez) 1 (Gmsm (Cell "s3"));;
smith_homology_group
  (symbolic_complex "big" [(1, "a"); (1, "b"); (2, "x"); (2, "y")]
     [(2, "x", [(1 lsl 40, "a"); (3, "b")]);
      (2, "y", [(5, "a"); (1 lsl 40, "b")])]) 1;;

(* @chunk tables *)
(* @show 1 *)
let wrong_table =
  [(0, "p", []); (0, "q", []);
   (1, "a", [Absm (Dgop [], Cell "q"); Absm (Dgop [], Cell "p")]);
   (2, "t", [a; a; a])];;
valid_table wrong_table;;
finite_space "wrong" wrong_table;;
symbolic_complex "wrong" [(0, "v"); (1, "e"); (2, "t")]
  [(1, "e", [(1, "v")]); (2, "t", [(1, "e")])];;
