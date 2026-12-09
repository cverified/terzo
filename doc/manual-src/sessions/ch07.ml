(*@ - *)
(*-*) #print_depth 3;;
let s2 = sphere 2 and s3 = sphere 3;;
(*-*) #print_depth 100;;
(*@ fib-helpers *)
let homology s m n =
  List.init (n - m + 1) (fun k ->
      abelian_group_string (space_homology s (m + k)));;
let time f =
  let t = Sys.time () in
  let r = f () in
  Printf.printf "%.2f s\n" (Sys.time () -. t);
  r;;
(*@ fib-loopgroup *)
let x3 = space_simplicial_set s3;;
let g = loop_group x3;;
let gx = group_simplicial_set g;;
let w = Absm (Dgop [], Loop [(Absm (Dgop [], Cell "s3"), 1)]);;
simplicial_product g 2 w w;;
simplicial_product g 2 w (simplicial_inverse g 2 w);;
(*@ fib-loopfaces *)
let l =
  Loop [(Absm (Dgop [1], Cell "s3"), 1); (Absm (Dgop [0], Cell "s3"), -1)];;
simplicial_member gx 3 l;;
List.map (fun i -> face gx i 3 l) [0; 1; 2; 3];;
(*@ fib-twist *)
let tau = canonical_twisting x3 g;;
twist tau 3 (Absm (Dgop [], Cell "s3"));;
(*-*) #print_depth 3;;
let os3 = loop_space s3;;
let path = fibration_total_space tau s3 os3;;
(*-*) #print_depth 100;;
space_simplicial_set path;;
homology path 0 6;;
(*@ fib-trivial *)
let trivial =
  Twist (space_simplicial_set s2, g, fun n _ -> simplicial_unit g (n - 1));;
(*-*) #print_depth 3;;
let total = fibration_total_space trivial s2 os3;;
(*-*) #print_depth 100;;
homology total 0 6;;
(*@ fib-loops *)
homology os3 0 6;;
(*-*) #print_depth 3;;
let o2s3 = loop_space os3;;
(*-*) #print_depth 100;;
time (fun () -> homology o2s3 0 6);;
(*@ fib-o3s4 *)
(*-*) #print_depth 3;;
let o3s4 = loop_space (loop_space (loop_space (sphere 4)));;
(*-*) #print_depth 100;;
time (fun () -> homology o3s4 0 4);;
(*@ fib-errors *)
loop_space (loop_space s2);;
loop_space (complex_space [[0; 1; 2; 3]]);;
(*@ fib-cobar *)
let d2 = delta_set 2;;
let c2 = chains d2;;
let clgb = simplicial_coalgebra d2 c2;;
apply_map_generator (coproduct clgb) 2 (Gmsm (Vertices [0; 1; 2]));;
let cob = cobar "Cobar C(Delta2)" clgb;;
differential cob 1 (Allp [Deg (2, Gmsm (Vertices [0; 1; 2]))]);;
