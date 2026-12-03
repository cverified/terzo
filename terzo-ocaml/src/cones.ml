(* Cones of chain maps and their effective homology.  Kenzo: cones.lisp.

   The cone of a chain map phi : A -> B is B_n + A_(n-1), with the
   generators Con0 b and Con1 a, and the differential
   d (Con0 b) = Con0 (d b), d (Con1 a) = Con0 (phi a) - Con1 (d a). *)

open Datatypes
open Combinations
open Chain_complexes
open Reductions

(* the parts of an element of a cone: the combination of B_n of the
   Con0 terms and the combination of A_(n-1) of the Con1 terms.  The
   canonical order puts the Con0 terms first, each part sorted.  Partial:
   only cone generators.  Kenzo: cone-cmbn-split *)
let split_cone_combination (Cmbn (n, terms)) : combination * combination =
  let target_terms =
    List.filter_map (fun (a, g) ->
        match g with
        | Con0 b -> Some (a, b)
        | Con1 _ -> None
        | Symbol _ | Gmsm _ | Tnpr _ | Bcnb _ | Bcnc _ | Bcnd _ | Abar _
        | Allp _ -> invalid_arg "split_cone_combination: not a cone generator")
      terms
  and source_terms =
    List.filter_map (fun (a, g) ->
        match g with Con1 x -> Some (a, x) | _ -> None) terms in
  (Cmbn (n, target_terms), Cmbn (n - 1, source_terms))

(* the element Con0 b + Con1 a of the cone in degree n, from b in B_n and
   a in A_(n-1).  Kenzo: cone-2cmbn-append *)
let cone_combination (Cmbn (n, b)) (Cmbn (m, a)) : combination =
  if m <> n - 1 then invalid_arg "cone_combination: degrees"
  else
    Cmbn (n, List.map (fun (c, g) -> (c, Con0 g)) b
             @ List.map (fun (c, g) -> (c, Con1 g)) a)

(* the cone of a chain map phi : A -> B of degree 0.  Kenzo: cone *)
let cone (name : string) (phi : linear_map) : chain_complex =
  let a = map_source phi and b = map_target phi in
  let member n g =
    match g with
    | Con0 x -> complex_member b n x
    | Con1 x -> complex_member a (n - 1) x
    | Symbol _ | Gmsm _ | Tnpr _ | Bcnb _ | Bcnc _ | Bcnd _ | Abar _
    | Allp _ -> false in
  let d n g =
    match g with
    | Con0 x ->
      cone_combination (differential b n x) (zero_combination (n - 2))
    | Con1 x ->
      cone_combination (apply_map_generator phi (n - 1) x)
        (negate_combination (differential a (n - 1) x))
    | Symbol _ | Gmsm _ | Tnpr _ | Bcnb _ | Bcnc _ | Bcnd _ | Abar _
    | Allp _ -> invalid_arg "cone: not a cone generator" in
  chain_complex name member d

(* the effective cone of a chain map between effective complexes *)
let effective_cone (name : string) (phi : linear_map)
    (ea : effective_chain_complex) (eb : effective_chain_complex)
  : effective_chain_complex =
  effective_chain_complex (cone name phi)
    (fun n ->
      List.map (fun g -> Con0 g) (basis eb n)
      @ List.map (fun g -> Con1 g) (basis ea (n - 1)))

(* the map between cones given by m0 on the B parts and m1 on the A
   parts (of the same degree).  Kenzo: cone-2mrph-diag *)
let cone_diagonal_map (source : chain_complex) (target : chain_complex)
    (m0 : linear_map) (m1 : linear_map) : linear_map =
  map_on_combinations source target (map_degree m0) (fun x ->
      let (y, z) = split_cone_combination x in
      cone_combination (apply_map m0 y) (apply_map m1 z))

(* the map between cones given by m0 on the B parts, m1 on the A parts,
   and phi (of one degree more) from the A parts to the B parts.  Kenzo:
   cone-3mrph-triangle *)
let cone_triangle_map (source : chain_complex) (target : chain_complex)
    (m0 : linear_map) (m1 : linear_map) (phi : linear_map) : linear_map =
  let k = map_degree m0 in
  map_on_generators source target k (fun n g ->
      match g with
      | Con0 x ->
        cone_combination (apply_map_generator m0 n x)
          (zero_combination (n + k - 1))
      | Con1 x ->
        cone_combination (apply_map_generator phi (n - 1) x)
          (apply_map_generator m1 (n - 1) x)
      | Symbol _ | Gmsm _ | Tnpr _ | Bcnb _ | Bcnc _ | Bcnd _ | Abar _
      | Allp _ -> invalid_arg "cone_triangle_map: not a cone generator")

(* the effective homology of the cone of phi : A -> B from effective
   homologies of A and B: with the equivalences A <<= DA =>> EA and
   B <<= DB =>> EB, hphi = lg0 phi lf1 : DA -> DB and
   ephi = rf0 hphi rg1 : EA -> EB, and the equivalence
   cone phi <<= cone hphi =>> cone ephi.  Kenzo: cone-efhm *)
let cone_efhm (name : string) (cone_phi : chain_complex) (phi : linear_map)
    (efhm_a : effective_homology) (efhm_b : effective_homology)
  : effective_homology =
  let (Efhm (Hmeq (l1, r1), ea)) = efhm_a
  and (Efhm (Hmeq (l0, r0), eb)) = efhm_b in
  let (Rdct (_, _, lf0, lg0, lh0)) = l0 and (Rdct (_, _, rf0, rg0, rh0)) = r0
  and (Rdct (_, _, lf1, lg1, lh1)) = l1
  and (Rdct (_, _, rf1, rg1, rh1)) = r1 in
  let hphi = compose_maps_memoized lg0 (compose_maps phi lf1) in
  let ephi = compose_maps_memoized rf0 (compose_maps hphi rg1) in
  let hcone = cone (name ^ "-top") hphi in
  let econe = effective_cone (name ^ "-right") ephi ea eb in
  let ec = effective_complex econe in
  let left =
    Rdct (hcone, cone_phi,
          cone_diagonal_map hcone cone_phi lf0 lf1,
          cone_diagonal_map cone_phi hcone lg0 lg1,
          cone_diagonal_map hcone hcone lh0 (negate_map lh1)) in
  let right =
    Rdct (hcone, ec,
          cone_triangle_map hcone ec rf0 rf1
            (compose_maps rf0 (compose_maps hphi rh1)),
          cone_triangle_map ec hcone rg0 rg1
            (negate_map (compose_maps rh0 (compose_maps hphi rg1))),
          cone_triangle_map hcone hcone rh0 (negate_map rh1)
            (compose_maps rh0 (compose_maps hphi rh1))) in
  Efhm (Hmeq (left, right), econe)
