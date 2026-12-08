(* ========================================================================= *)
(* Cones of chain maps and their effective homology                          *)
(* (terzo-ocaml/src/cones.ml).  Kenzo: cones.lisp.                           *)
(*                                                                           *)
(* The cone of a chain map phi : A -> B is B_n + A_(n-1), with the          *)
(* generators Con0 b and Con1 a, and the differential                       *)
(* d (Con0 b) = Con0 (d b), d (Con1 a) = Con0 (phi a) - Con1 (d a).         *)
(* ========================================================================= *)

needs "port/reductions.ml";;

(* the parts of an element of a cone: the combination of B_n of the Con0
   terms and the combination of A_(n-1) of the Con1 terms.  The canonical
   order puts the Con0 terms first, each part sorted.  Partial: only cone
   generators (OCaml raises Invalid_argument on others; here they are
   left out).  Kenzo: cone-cmbn-split *)
let split_cone_combination = new_recursive_definition
  combination_RECURSION
  `split_cone_combination (Cmbn n terms) =
     (Cmbn n (list_filter_map (\(a,g). match g with
                                         Con0 b -> SOME (a,b)
                                       | _ -> NONE) terms),
      Cmbn (n - &1) (list_filter_map (\(a,g). match g with
                                                Con1 x -> SOME (a,x)
                                              | _ -> NONE) terms))`;;

(* the element Con0 b + Con1 a of the cone in degree n, from b in B_n and
   a in A_(n-1).  Partial: the degrees must fit (OCaml raises
   Invalid_argument; here the degree of b is used).  Kenzo:
   cone-2cmbn-append *)
let cone_combination = new_recursive_definition combination_RECURSION
  `cone_combination (Cmbn n b) a =
     match a with
       Cmbn m a' ->
         Cmbn n (APPEND (MAP (\(c,g). (c,Con0 g)) b)
                        (MAP (\(c,g). (c,Con1 g)) a'))`;;

(* the cone of a chain map phi : A -> B of degree 0.  The differential of
   a generator that is not a cone generator is the zero combination
   (OCaml raises Invalid_argument).  Kenzo: cone *)
let cone = new_definition
  `cone phi =
     let a = map_source phi and b = map_target phi in
     let member = \n g. match g with
                          Con0 x -> complex_member b n x
                        | Con1 x -> complex_member a (n - &1) x
                        | _ -> F in
     let d = \n g.
       match g with
         Con0 x ->
           cone_combination (differential b n x)
             (zero_combination (n - &2))
       | Con1 x ->
           cone_combination (apply_map_generator phi (n - &1) x)
             (negate_combination (differential a (n - &1) x))
       | _ -> zero_combination (n - &1) in
     chain_complex member d`;;

(* the effective cone of a chain map between effective complexes *)
let effective_cone = new_definition
  `effective_cone phi ea eb =
     effective_chain_complex (cone phi)
       (\n. APPEND (MAP (\g. Con0 g) (basis eb n))
                   (MAP (\g. Con1 g) (basis ea (n - &1))))`;;

(* the map between cones given by m0 on the B parts and m1 on the A parts
   (of the same degree).  Kenzo: cone-2mrph-diag *)
let cone_diagonal_map = new_definition
  `cone_diagonal_map source target m0 m1 =
     map_on_combinations source target (map_degree m0) (\x.
       let (y,z) = split_cone_combination x in
       cone_combination (apply_map m0 y) (apply_map m1 z))`;;

(* the map between cones given by m0 on the B parts, m1 on the A parts,
   and phi (of one degree more) from the A parts to the B parts.  On a
   generator that is not a cone generator it is the zero combination
   (OCaml raises Invalid_argument).  Kenzo: cone-3mrph-triangle *)
let cone_triangle_map = new_definition
  `cone_triangle_map source target m0 m1 phi =
     let k = map_degree m0 in
     map_on_generators source target k (\n g.
       match g with
         Con0 x ->
           cone_combination (apply_map_generator m0 n x)
             (zero_combination ((n + k) - &1))
       | Con1 x ->
           cone_combination (apply_map_generator phi (n - &1) x)
             (apply_map_generator m1 (n - &1) x)
       | _ -> zero_combination (n + k))`;;

(* the effective homology of the cone of phi : A -> B from effective
   homologies of A and B: with the equivalences A <<= DA =>> EA and
   B <<= DB =>> EB, hphi = lg0 phi lf1 : DA -> DB and
   ephi = rf0 hphi rg1 : EA -> EB, and the equivalence
   cone phi <<= cone hphi =>> cone ephi.  Kenzo: cone-efhm *)
let cone_efhm = new_definition
  `cone_efhm cone_phi phi efhm_a efhm_b =
     match efhm_a with
       Efhm (Hmeq (Rdct ta ba lf1 lg1 lh1) (Rdct ta' ea' rf1 rg1 rh1))
         ea ->
       match efhm_b with
         Efhm (Hmeq (Rdct tb bb lf0 lg0 lh0) (Rdct tb' eb' rf0 rg0 rh0))
           eb ->
           let hphi = compose_maps_memoized lg0 (compose_maps
             phi lf1) in
           let ephi = compose_maps_memoized rf0 (compose_maps
             hphi rg1) in
           let hcone = cone hphi in
           let econe = effective_cone ephi ea eb in
           let ec = effective_complex econe in
           let left =
             Rdct hcone cone_phi
               (cone_diagonal_map hcone cone_phi lf0 lf1)
               (cone_diagonal_map cone_phi hcone lg0 lg1)
               (cone_diagonal_map hcone hcone lh0 (negate_map lh1)) in
           let right =
             Rdct hcone ec
               (cone_triangle_map hcone ec rf0 rf1
                  (compose_maps rf0 (compose_maps hphi rh1)))
               (cone_triangle_map ec hcone rg0 rg1
                  (negate_map (compose_maps rh0 (compose_maps
                    hphi rg1))))
               (cone_triangle_map hcone hcone rh0 (negate_map rh1)
                  (compose_maps rh0 (compose_maps hphi rh1))) in
           Efhm (Hmeq left right) econe`;;
