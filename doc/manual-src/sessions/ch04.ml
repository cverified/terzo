(*@ ch-comb *)
let a = Symbol "a" and b = Symbol "b";;
let x = combination_of_terms 1 [(2, a); (-1, b)];;
add_combinations x (generator_combination 1 b);;
subtract_combinations x (scale_combination 3 x);;
coefficient x a;;
add_combinations x (zero_combination 2);;
(*@ ch-rp2 *)
let rp2 =
  symbolic_complex "RP2" [(0, "e0"); (1, "e1"); (2, "e2")]
    [(2, "e2", [(2, "e1")])];;
differential (effective_complex rp2) 2 (Symbol "e2");;
smith_homology_groups rp2 0 3;;
List.map abelian_group_string (smith_homology_groups rp2 0 3);;
(*@ ch-matrix *)
differential_matrix rp2 2;;
diagonal_entries (Mtrx (3, [[(0, 2); (1, 4)]; [(0, 6); (2, 8)]]));;
invariant_factors [4; 6; 1; 3];;
(*@ ch-rpinf *)
let rp_infinity =
  let e n = Symbol ("e" ^ string_of_int n) in
  let member n g = n >= 0 && equal_generator g (e n) in
  let d n _ =
    if n > 0 && n mod 2 = 0 then Cmbn (n - 1, [(2, e (n - 1))])
    else zero_combination (n - 1) in
  effective_chain_complex (chain_complex "RP-infinity" member d)
    (fun n -> if n >= 0 then [e n] else []);;
List.map abelian_group_string (smith_homology_groups rp_infinity 0 6);;
(*@ ch-maps *)
let c = effective_complex rp_infinity;;
let d = differential_map c;;
apply_map d (generator_combination 4 (Symbol "e4"));;
apply_map (compose_maps d d) (generator_combination 4 (Symbol "e4"));;
let twice = scale_map 2 (identity_map c);;
apply_map (compose_maps d twice) (generator_combination 2 (Symbol "e2"));;
