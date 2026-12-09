(*@ data-absm *)
Absm (Dgop [3; 1], Cell "s3");;
compose_degeneracies (Dgop [1]) (Dgop [1]);;
degenerate (Dgop [0]) (Absm (Dgop [3; 1], Cell "s3"));;
(*@ - *)
(*-*) #print_depth 3;;
let s3 = sphere 3;;
(*-*) #print_depth 100;;
(*@ data-faces *)
let x = space_simplicial_set s3;;
face x 0 3 (Cell "s3");;
abstract_face x 3 4 (Absm (Dgop [3], Cell "s3"));;
abstract_face x 1 4 (Absm (Dgop [3], Cell "s3"));;
(*@ data-product *)
product_simplex (Absm (Dgop [2; 0], Cell "s2"))
  (Absm (Dgop [2; 1], Cell "s2"));;
(*@ data-gen *)
differential (space_chains s3) 3 (Gmsm (Cell "s3"));;
Tnpr (Deg (2, Gmsm (Cell "s2")), Deg (3, Gmsm (Cell "s3")));;
(*@ data-allp *)
basis (efhm_effective (space_efhm (loop_space s3))) 4;;
(*@ data-cmbn *)
combination_of_terms 2
  [(1, Symbol "b"); (2, Symbol "a"); (-1, Symbol "b"); (3, Symbol "c")];;
(*@ data-ab *)
space_homology (loop_space (loop_space s3)) 6;;
abelian_group_string (Ab (1, [2; 12]));;
(*@ data-order *)
compare_generator (Symbol "z") (Gmsm (Cell "a"));;
compare_degeneracy (Dgop [3]) (Dgop [3; 1]);;
combination_of_terms 0 [(1, Con1 (Symbol "a")); (1, Con0 (Symbol "b"))];;
