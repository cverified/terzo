(*@ - *)
(*-*) #print_depth 3;;
let s2 = sphere 2 and s3 = sphere 3;;
(*-*) #print_depth 100;;
let homology s m n =
  List.init (n - m + 1)
    (fun k -> abelian_group_string (space_homology s (m + k)));;
let time f =
  let t = Sys.time () in
  let r = f () in
  Printf.printf "%.2f s\n" (Sys.time () -. t); r;;
(*@ ht-basic *)
time (fun () -> homotopy_group s2 3);;
time (fun () -> homotopy_group s3 5);;
time (fun () -> homotopy_group s3 6);;
time (fun () -> homotopy_group (moore 2 4) 5);;
(*@ ht-more *)
let tetrahedron = [[0; 1; 2]; [0; 1; 3]; [0; 2; 3]; [1; 2; 3]];;
homotopy_group (complex_space tetrahedron) 3;;
(*-*) #print_depth 3;;
let wedge =
  finite_space "S2vS3"
    [(0, "*", []);
     (2, "s2", List.init 3 (fun _ -> degenerate_vertex 1 "*"));
     (3, "s3", List.init 4 (fun _ -> degenerate_vertex 2 "*"))];;
(*-*) #print_depth 100;;
homotopy_group wedge 3;;
time (fun () -> homotopy_group wedge 4);;
time (fun () -> homotopy_group (product_space s2 s3) 4);;
(*@ ht-errors *)
homotopy_group (sphere 1) 3;;
homotopy_group (complex_space (tetrahedron @ [[4]])) 3;;
homotopy_group s3 1;;
(*@ ht-tower *)
(*-*) #print_depth 3;;
let tau = fst (whitehead_fibration s3 3);;
(*-*) #print_depth 100;;
simplicial_set_name (group_simplicial_set (twisting_group tau));;
twist tau 3 (Absm (Dgop [], Cell "s3"));;
(*-*) #print_depth 3;;
let x4 = whitehead_stage s3 3;;
(*-*) #print_depth 100;;
homology x4 0 6;;
(*-*) #print_depth 3;;
let x5 = whitehead_stage x4 4;;
(*-*) #print_depth 100;;
homology x5 0 6;;
(*@ ht-cohomology *)
let messy =
  symbolic_complex "messy"
    [(1, "u"); (2, "a"); (2, "b"); (2, "c"); (2, "e"); (2, "f");
     (3, "p"); (3, "q"); (3, "r")]
    [(2, "a", [(1, "u")]); (2, "b", [(1, "u")]); (2, "e", [(2, "u")]);
     (3, "p", [(2, "a"); (-2, "b"); (4, "c")]); (3, "q", [(6, "c")]);
     (3, "r", [(2, "f"); (4, "c")])];;
smith_homology_group messy 2;;
let (m, Coch (_, n, v)) = cohomology_class messy 2;;
List.map (fun g -> (g, v g)) (basis messy 2);;
(*@ ht-cohomology-s3 *)
let (m3, Coch (_, _, v3)) =
  cohomology_class (efhm_effective (space_efhm s3)) 3;;
v3 (Gmsm (Cell "s3"));;
