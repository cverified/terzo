(*@ er-overflow *)
add_int max_int 1;;
scale_combination max_int (Cmbn (0, [(2, Symbol "a")]));;
(*@ er-degree *)
let wrong =
  map_on_generators (chains (delta_set 1)) (chains (delta_set 1)) 1
    (fun n x -> generator_combination n x);;
apply_map wrong (generator_combination 0 (Gmsm (Vertices [0])));;
(*@ er-table *)
let v = Absm (Dgop [], Cell "v") and w = Absm (Dgop [], Cell "w");;
(*-*) #print_depth 3;;
let bad =
  finite_space "bad"
    [(0, "v", []); (0, "w", []);
     (1, "a", [w; v]);
     (2, "t", [Absm (Dgop [], Cell "a"); degenerate_vertex 1 "v";
               degenerate_vertex 1 "v"])];;
(*-*) #print_depth 100;;
List.map (space_homology bad) [0; 1; 2];;
let c = space_chains bad;;
differential_combination c (differential c 2 (Gmsm (Cell "t")));;
(*@ er-missing *)
(*-*) #print_depth 3;;
let missing =
  finite_space "missing"
    [(0, "*", []);
     (2, "t", [Absm (Dgop [], Cell "b"); degenerate_vertex 1 "*";
               degenerate_vertex 1 "*"])];;
(*-*) #print_depth 100;;
space_homology missing 1;;
(*@ - *)
let time f =
  let t = Sys.time () in
  let r = f () in
  Printf.printf "%.2f s\n" (Sys.time () -. t); r;;
(*@ er-sharing *)
(*-*) #print_depth 3;;
let o2s3 = loop_space (loop_space (sphere 3));;
(*-*) #print_depth 100;;
time (fun () -> space_homology o2s3 6);;
time (fun () -> space_homology o2s3 6);;
time (fun () -> space_homology (loop_space (loop_space (sphere 3))) 6);;
