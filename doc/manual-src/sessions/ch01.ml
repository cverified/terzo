(*@ intro *)
(*-*) #print_depth 3;;
let s3 = sphere 3;;
(*-*) #print_depth 100;;
List.map (space_homology (loop_space s3)) [0; 1; 2; 3; 4];;
homotopy_group s3 4;;
