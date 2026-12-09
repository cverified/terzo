(*@ ss-faces *)
(*-*) #print_depth 3;;
let s3 = sphere 3;;
(*-*) #print_depth 100;;
let x3 = space_simplicial_set s3;;
simplicial_member x3 3 (Cell "s3");;
base_point x3;;
List.map (fun i -> face x3 i 3 (Cell "s3")) [0; 1; 2; 3];;
abstract_member x3 4 (Absm (Dgop [3], Cell "s3"));;
abstract_member x3 4 (Absm (Dgop [4], Cell "s3"));;
(*@ ss-torus *)
let v = Absm (Dgop [], Cell "*");;
let edge name = Absm (Dgop [], Cell name);;
let torus_table =
  [(0, "*", []);
   (1, "a", [v; v]); (1, "b", [v; v]); (1, "c", [v; v]);
   (2, "u", [edge "a"; edge "c"; edge "b"]);
   (2, "l", [edge "b"; edge "c"; edge "a"])];;
(*-*) #print_depth 3;;
let torus = finite_space "T2" torus_table;;
(*-*) #print_depth 100;;
List.map (space_homology torus) [0; 1; 2; 3];;
differential (space_chains torus) 2 (Gmsm (Cell "u"));;
(*@ ss-rp2 *)
(*-*) #print_depth 3;;
let rp2 =
  finite_space "RP2"
    [(0, "*", []); (1, "a", [v; v]);
     (2, "t", [edge "a"; degenerate_vertex 1 "*"; edge "a"])];;
(*-*) #print_depth 100;;
degenerate_vertex 1 "*";;
List.map (space_homology rp2) [0; 1; 2];;
(*@ ss-wedge *)
(*-*) #print_depth 3;;
let wedge =
  finite_space "S2vS3"
    [(0, "*", []);
     (2, "s2", List.init 3 (fun _ -> degenerate_vertex 1 "*"));
     (3, "s3", List.init 4 (fun _ -> degenerate_vertex 2 "*"))];;
(*-*) #print_depth 100;;
List.map abelian_group_string
  (List.map (space_homology wedge) [0; 1; 2; 3; 4]);;
(*@ ss-moore *)
(*-*) #print_depth 3;;
let m = moore 2 4;;
(*-*) #print_depth 100;;
List.map (fun i -> face (space_simplicial_set m) i 5 (Cell "n5"))
  [0; 1; 2; 3; 4; 5];;
differential (space_chains m) 5 (Gmsm (Cell "n5"));;
List.map abelian_group_string
  (List.map (space_homology m) [0; 1; 2; 3; 4; 5]);;
(*@ ss-moore-bad *)
moore 3 2;;
(*@ ss-delta *)
(*-*) #print_depth 3;;
let d2 = delta 2;;
(*-*) #print_depth 100;;
basis (efhm_effective (space_efhm d2)) 1;;
differential (space_chains d2) 2 (Gmsm (Vertices [0; 1; 2]));;
List.map (space_homology d2) [0; 1; 2];;
(*@ ss-complex *)
let rp2_6 =
  [[1; 2; 4]; [1; 2; 6]; [1; 3; 4]; [1; 3; 5]; [1; 5; 6]; [2; 3; 5];
   [2; 3; 6]; [2; 4; 5]; [3; 4; 6]; [4; 5; 6]];;
valid_facets rp2_6;;
(*-*) #print_depth 3;;
let p = complex_space rp2_6;;
(*-*) #print_depth 100;;
List.map (space_homology p) [0; 1; 2];;
List.length (basis (efhm_effective (space_efhm p)) 1);;
(*@ ss-boundary *)
let boundary_set k =
  let member n x =
    match x with
    | Vertices l -> 0 <= n && n < k && List.length l = n + 1
                    && increasing_vertices k l
    | _ -> false in
  let face i _ x =
    match x with
    | Vertices l -> Absm (Dgop [], Vertices (vertices_face i l))
    | _ -> invalid_arg "boundary_set: not a simplex" in
  simplicial_set ("dDelta" ^ string_of_int k) member (Vertices [0]) face;;
let boundary k =
  effective_space (boundary_set k) (fun n ->
      if n < 0 || n >= k then []
      else List.map (fun l -> Vertices l) (vertex_subsets k n));;
(*-*) #print_depth 3;;
let b4 = boundary 4;;
(*-*) #print_depth 100;;
List.map (space_homology b4) [0; 1; 2; 3; 4];;
(*@ ss-product *)
(*-*) #print_depth 3;;
let s2 = sphere 2;;
let s2s3 = product_space s2 s3;;
(*-*) #print_depth 100;;
List.map abelian_group_string
  (List.map (space_homology s2s3) [0; 1; 2; 3; 4; 5; 6]);;
basis (efhm_effective (space_efhm s2s3)) 5;;
(*@ ss-product-rp2 *)
(*-*) #print_depth 3;;
let rp2_rp2 = product_space rp2 rp2;;
(*-*) #print_depth 100;;
List.map abelian_group_string
  (List.map (space_homology rp2_rp2) [0; 1; 2; 3; 4]);;
(*@ ss-ez *)
let d1 = delta_set 1;;
let square = product_set d1 d1;;
let ez =
  eilenberg_zilber d1 d1 (chains square)
    (tensor_product "C(D1) (x) C(D1)" (chains d1) (chains d1));;
let e = Gmsm (Vertices [0; 1]);;
apply_map_generator (reduction_g ez) 2 (Tnpr (Deg (1, e), Deg (1, e)));;
apply_map_generator (reduction_f ez) 1
  (Gmsm (Crpr (Absm (Dgop [], Vertices [0; 1]),
               Absm (Dgop [], Vertices [0; 1]))));;
(*@ ss-map *)
let s1 = space_simplicial_set (sphere 1);;
let collapse =
  Smmr (d1, s1, fun n x ->
      match n, x with
      | 1, Vertices [0; 1] -> Absm (Dgop [], Cell "s1")
      | _ -> degenerate_base_point s1 n);;
apply_simplicial_map collapse 2 (Absm (Dgop [1], Vertices [0; 1]));;
let collapse_chains = simplicial_chain_map (chains d1) (chains s1) collapse;;
apply_map collapse_chains
  (combination_of_terms 1 [(3, Gmsm (Vertices [0; 1]))]);;
