(* Tensor products of chain complexes, linear maps, reductions,
   equivalences and effective homologies.  Kenzo: tensor-products.lisp.

   The generators of C (x) D in degree n are Tnpr (Deg (p, a), Deg (q, b))
   with a in C_p, b in D_q, p + q = n.  The differential is
   d (a (x) b) = d a (x) b + (-1)^p a (x) d b, and a tensor product of
   maps has the Koszul sign (f (x) g)(a (x) b) = (-1)^(|g| p) f a (x) g b. *)

open Integers
open Datatypes
open Combinations
open Chain_complexes
open Reductions

(* the tensor product of combinations x in C_p and y in D_q, in degree
   p + q; the terms come out sorted, since the canonical order compares
   the left factor first.  Kenzo: 2cmbn-tnpr *)
let tensor_combinations (Cmbn (p, l)) (Cmbn (q, m)) : combination =
  Cmbn (p + q,
        List.concat_map (fun (a, x) ->
            List.map (fun (b, y) ->
                (multiply_int a b, Tnpr (Deg (p, x), Deg (q, y)))) m) l)

(* the tensor product of two chain complexes.  Kenzo: tnsr-prdc *)
let tensor_product (name : string) (c : chain_complex) (d : chain_complex)
  : chain_complex =
  let member n g =
    match g with
    | Tnpr (Deg (p, x), Deg (q, y)) ->
      p + q = n && complex_member c p x && complex_member d q y
    | Symbol _ | Gmsm _ | Con0 _ | Con1 _ | Bcnb _ | Bcnc _ | Bcnd _
    | Abar _ | Allp _ -> false in
  let dif n g =
    match g with
    | Tnpr (Deg (p, x), Deg (q, y)) ->
      if p + q <> n then invalid_arg "tensor_product: degree"
      else
        add_combinations
          (tensor_combinations (differential c p x)
             (generator_combination q y))
          (scale_combination (sign_power p)
             (tensor_combinations (generator_combination p x)
                (differential d q y)))
    | Symbol _ | Gmsm _ | Con0 _ | Con1 _ | Bcnb _ | Bcnc _ | Bcnd _
    | Abar _ | Allp _ -> invalid_arg "tensor_product: not a tensor" in
  chain_complex name member dif

(* the effective tensor product: the basis of degree n is made of the
   tensors of the bases of degrees p and n - p, 0 <= p <= n (the
   complexes are nonnegatively graded).  Kenzo: tnsr-prdc-basis *)
let effective_tensor_product (name : string) (e1 : effective_chain_complex)
    (e2 : effective_chain_complex) : effective_chain_complex =
  effective_chain_complex
    (tensor_product name (effective_complex e1) (effective_complex e2))
    (fun n ->
      List.concat
        (List.init (max 0 (n + 1)) (fun p ->
             List.concat_map (fun x ->
                 List.map (fun y -> Tnpr (Deg (p, x), Deg (n - p, y)))
                   (basis e2 (n - p)))
               (basis e1 p))))

(* the tensor product of linear maps f : C -> C', g : D -> D', from the
   given complex C (x) D to the given complex C' (x) D'.  Kenzo:
   tnsr-prdc of morphisms *)
let tensor_maps (source : chain_complex) (target : chain_complex)
    (f : linear_map) (g : linear_map) : linear_map =
  let k = map_degree f + map_degree g in
  if map_is_zero f || map_is_zero g then zero_map source target k
  else
    let s = map_degree g in
    map_on_generators source target k (fun _ t ->
        match t with
        | Tnpr (Deg (p, x), Deg (q, y)) ->
          scale_combination (sign_power (s * p))
            (tensor_combinations (apply_map_generator f p x)
               (apply_map_generator g q y))
        | Symbol _ | Gmsm _ | Con0 _ | Con1 _ | Bcnb _ | Bcnc _ | Bcnd _
        | Abar _ | Allp _ -> invalid_arg "tensor_maps: not a tensor")

(* the tensor product of reductions r1 : C => D and r2 : C' => D', from
   the given complex C (x) C' to the given complex D (x) D':
   f = f1 (x) f2, g = g1 (x) g2, h = h1 (x) g2 f2 + id (x) h2.  Kenzo:
   tnsr-prdc of reductions *)
let tensor_reductions (top : chain_complex) (bottom : chain_complex)
    (r1 : reduction) (r2 : reduction) : reduction =
  let (Rdct (c1, _, f1, g1, h1)) = r1 and (Rdct (_, _, f2, g2, h2)) = r2 in
  Rdct (top, bottom,
        tensor_maps top bottom f1 f2,
        tensor_maps bottom top g1 g2,
        memoize_map
          (add_maps
             (tensor_maps top top h1 (compose_maps g2 f2))
             (tensor_maps top top (identity_map c1) h2)))

(* the tensor product of equivalences A <<= B =>> C and A' <<= B' =>> C',
   with the given complexes A (x) A' and C (x) C'.  Kenzo: tnsr-prdc of
   homotopy equivalences *)
let tensor_equivalences (name : string) (left : chain_complex)
    (right : chain_complex) (e1 : equivalence) (e2 : equivalence)
  : equivalence =
  let (Hmeq (l1, r1)) = e1 and (Hmeq (l2, r2)) = e2 in
  let top =
    tensor_product (name ^ "-top") (reduction_top l1) (reduction_top l2) in
  Hmeq (tensor_reductions top left l1 l2, tensor_reductions top right r1 r2)

(* the effective homology of the given complex C (x) D, from effective
   homologies of C and D *)
let tensor_efhm (name : string) (cd : chain_complex)
    (efhm1 : effective_homology) (efhm2 : effective_homology)
  : effective_homology =
  let (Efhm (e1, b1)) = efhm1 and (Efhm (e2, b2)) = efhm2 in
  let eb = effective_tensor_product (name ^ "-effective") b1 b2 in
  Efhm (tensor_equivalences name cd (effective_complex eb) e1 e2, eb)
