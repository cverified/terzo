(*@ eh-complexes *)
let big_e =
  symbolic_complex "C" [(0, "v"); (0, "a"); (1, "b"); (1, "w")]
    [(1, "b", [(1, "a")])];;
let small_e = symbolic_complex "D" [(0, "v"); (1, "w")] [];;
let big = effective_complex big_e and small = effective_complex small_e;;
(*@ eh-reduction *)
let f =
  map_on_generators big small 0 (fun n x ->
      match x with
      | Symbol ("v" | "w") -> generator_combination n x
      | _ -> zero_combination n);;
let g = map_on_generators small big 0 generator_combination;;
let h =
  map_on_generators big big 1 (fun n x ->
      match x with
      | Symbol "a" -> generator_combination (n + 1) (Symbol "b")
      | _ -> zero_combination (n + 1));;
(*-*) #print_depth 3;;
let r = reduction big small f g h;;
(*-*) #print_depth 100;;
(*@ eh-check *)
let homotopy_identity r n x =
  let (Rdct (c, _, f, g, h)) = r in
  let y = generator_combination n x in
  equal_combination
    (add_combinations (differential_combination c (apply_map h y))
       (apply_map h (differential_combination c y)))
    (subtract_combinations y (apply_map g (apply_map f y)));;
List.for_all (fun n -> List.for_all (homotopy_identity r n) (basis big_e n))
  [0; 1];;
(*@ eh-bpl *)
let delta =
  map_on_generators big big (-1) (fun n x ->
      match x with
      | Symbol "w" ->
        combination_of_terms (n - 1) [(1, Symbol "a"); (2, Symbol "v")]
      | _ -> zero_combination (n - 1));;
(*-*) #print_depth 3;;
let (r', delta') =
  basic_perturbation_lemma r (Pert (delta, degree_bound)) degree_bound
    "C'" "D'";;
(*-*) #print_depth 100;;
differential (reduction_top r') 1 (Symbol "w");;
differential (reduction_bottom r') 1 (Symbol "w");;
apply_map_generator (reduction_g r') 1 (Symbol "w");;
smith_homology_groups
  (effective_chain_complex (reduction_bottom r') (basis small_e)) 0 1;;
(*@ eh-bound *)
let (r2, _) =
  basic_perturbation_lemma r (Pert (delta, fun _ _ -> 1)) degree_bound
    "C2" "D2";;
apply_map_generator (reduction_g r2) 1 (Symbol "w");;
(*@ eh-easy *)
let delta_d =
  map_on_generators small small (-1) (fun n x ->
      match x with
      | Symbol "w" -> Cmbn (n - 1, [(3, Symbol "v")])
      | _ -> zero_combination (n - 1));;
(*-*) #print_depth 3;;
let (re, _) =
  easy_perturbation_lemma r (Pert (delta_d, degree_bound)) degree_bound
    "Ce" "De";;
(*-*) #print_depth 100;;
differential (reduction_top re) 1 (Symbol "w");;
(*@ eh-efhm *)
(*-*) #print_depth 3;;
let efhm_c =
  reduction_then_efhm "C" r (effective_homology_of_effective small_e);;
(*-*) #print_depth 100;;
List.map (efhm_homology efhm_c) [0; 1; 2];;
let top = equivalence_top (efhm_equivalence efhm_c);;
differential top 1 (Bcnb (Symbol "w"));;
differential top 0 (Bcnd (Symbol "v"));;
(*@ eh-cone *)
let z = effective_complex unit_complex;;
let cone2 =
  effective_cone "Cone(2)" (scale_map 2 (identity_map z)) unit_complex
    unit_complex;;
basis cone2 1;;
differential (effective_complex cone2) 1 (Con1 (Symbol "Z"));;
smith_homology_groups cone2 0 1;;
(*@ eh-tensor *)
let rp2 =
  symbolic_complex "RP2" [(0, "e0"); (1, "e1"); (2, "e2")]
    [(2, "e2", [(2, "e1")])];;
let rp2_rp2 = effective_tensor_product "RP2 (x) RP2" rp2 rp2;;
basis rp2_rp2 1;;
List.map abelian_group_string (smith_homology_groups rp2_rp2 0 4);;
(*@ eh-tensor-efhm *)
(*-*) #print_depth 3;;
let os3 = loop_space (sphere 3) and s2 = sphere 2;;
let t =
  tensor_product "C(GS3) (x) C(S2)" (space_chains os3) (space_chains s2);;
let efhm_t = tensor_efhm "T" t (space_efhm os3) (space_efhm s2);;
(*-*) #print_depth 100;;
List.map (fun n -> abelian_group_string (efhm_homology efhm_t n))
  [0; 1; 2; 3; 4; 5];;
