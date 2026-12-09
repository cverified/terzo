(*@ - *)
let time f =
  let t = Sys.time () in
  let r = f () in
  Printf.printf "%.2f s\n" (Sys.time () -. t); r;;
let homology s m n =
  List.init (n - m + 1)
    (fun k -> abelian_group_string (space_homology s (m + k)));;
(*@ km-nerve *)
(*-*) #print_depth 3;;
let (Sab kz1_group, kz1) = nerve_space 0;;
(*-*) #print_depth 100;;
let n1 = group_simplicial_set kz1_group;;
List.map (fun i -> face n1 i 3 (Nerve [2; 3; -1])) [0; 1; 2; 3];;
simplicial_product kz1_group 2 (Absm (Dgop [], Nerve [2; 3]))
  (Absm (Dgop [], Nerve [-2; 1]));;
nerve_simplex [2; 0; 5];;
homology kz1 0 3;;
(*@ km-z2 *)
(*-*) #print_depth 3;;
let (_, rp_infinity) = nerve_space 2;;
(*-*) #print_depth 100;;
basis (efhm_effective (space_efhm rp_infinity)) 3;;
homology rp_infinity 0 6;;
(*@ km-kzn *)
(*-*) #print_depth 3;;
let kz2 = eilenberg_maclane_space 0 2;;
let kz2_2 = eilenberg_maclane_space 2 2;;
let kz3 = eilenberg_maclane_space 0 3;;
(*-*) #print_depth 100;;
homology kz2 0 8;;
homology kz2_2 0 8;;
time (fun () -> homology kz3 0 10);;
(*@ km-gbar *)
(*-*) #print_depth 3;;
let (Sab kz2_group, _) = eilenberg_maclane_group_space 0 2;;
(*-*) #print_depth 100;;
let x =
  Gbar [Absm (Dgop [], Nerve [1; 2]); Absm (Dgop [], Nerve [3]);
        Absm (Dgop [], Nerve [])];;
simplicial_member (group_simplicial_set kz2_group) 3 x;;
face (group_simplicial_set kz2_group) 1 3 x;;
(*@ km-tower *)
List.map (fun (_, s) -> simplicial_set_name (space_simplicial_set s))
  (eilenberg_maclane_tower 2 4);;
(*@ km-classifying *)
let x3 = space_simplicial_set (sphere 3);;
(*-*) #print_depth 3;;
let w = classifying_space (loop_group x3) (loop_space (sphere 3));;
(*-*) #print_depth 100;;
homology w 0 5;;
