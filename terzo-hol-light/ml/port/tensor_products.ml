(* ========================================================================= *)
(* Tensor products of chain complexes, linear maps, reductions,             *)
(* equivalences and effective homologies                                     *)
(* (terzo-ocaml/src/tensor_products.ml).  Kenzo: tensor-products.lisp.      *)
(*                                                                           *)
(* The generators of C (x) D in degree n are Tnpr (Deg p a) (Deg q b) with  *)
(* a in C_p, b in D_q, p + q = n.  The differential is                      *)
(* d (a (x) b) = d a (x) b + (-1)^p a (x) d b, and a tensor product of      *)
(* maps has the Koszul sign (f (x) g)(a (x) b) = (-1)^(|g| p) f a (x) g b.  *)
(* ========================================================================= *)

needs "port/reductions.ml";;

(* the tensor product of combinations x in C_p and y in D_q, in degree
   p + q; the terms come out sorted, since the canonical order compares
   the left factor first.  Kenzo: 2cmbn-tnpr *)
let tensor_combinations = new_recursive_definition combination_RECURSION
  `tensor_combinations (Cmbn p l) y =
     match y with
       Cmbn q m ->
         Cmbn (p + q)
           (list_concat_map (\(a,x).
              MAP (\(b,y). (multiply_int a b,Tnpr (Deg p x) (Deg q y)))
                m) l)`;;

(* the tensor product of two chain complexes.  The differential of a
   generator that is not a tensor is the zero combination (OCaml raises
   Invalid_argument).  Kenzo: tnsr-prdc *)
let tensor_product = new_definition
  `tensor_product c d =
     let member = \n g.
       match g with
         Tnpr (Deg p x) (Deg q y) ->
           p + q = n /\ complex_member c p x /\ complex_member d q y
       | _ -> F in
     let dif = \n g.
       match g with
         Tnpr (Deg p x) (Deg q y) ->
           if ~(p + q = n) then zero_combination (n - &1)
           else
             add_combinations
               (tensor_combinations (differential c p x)
                  (generator_combination q y))
               (scale_combination (sign_power p)
                  (tensor_combinations (generator_combination p x)
                     (differential d q y)))
       | _ -> zero_combination (n - &1) in
     chain_complex member dif`;;

(* the effective tensor product: the basis of degree n is made of the
   tensors of the bases of degrees p and n - p, 0 <= p <= n (the
   complexes are nonnegatively graded).  Kenzo: tnsr-prdc-basis *)
let effective_tensor_product = new_definition
  `effective_tensor_product e1 e2 =
     effective_chain_complex
       (tensor_product (effective_complex e1) (effective_complex e2))
       (\n. list_concat
              (list_init (max (&0) (n + &1)) (\p.
                 list_concat_map (\x.
                   MAP (\y. Tnpr (Deg p x) (Deg (n - p) y))
                     (basis e2 (n - p)))
                   (basis e1 p))))`;;

(* the tensor product of linear maps f : C -> C', g : D -> D', from the
   given complex C (x) D to the given complex C' (x) D'.  On a generator
   that is not a tensor it is the zero combination (OCaml raises
   Invalid_argument).  Kenzo: tnsr-prdc of morphisms *)
let tensor_maps = new_definition
  `tensor_maps source target f g =
     let k = map_degree f + map_degree g in
     if map_is_zero f \/ map_is_zero g then zero_map source target k
     else
       let s = map_degree g in
       map_on_generators source target k (\n t.
         match t with
           Tnpr (Deg p x) (Deg q y) ->
             scale_combination (sign_power (s * p))
               (tensor_combinations (apply_map_generator f p x)
                  (apply_map_generator g q y))
         | _ -> zero_combination (n + k))`;;

(* the tensor product of reductions r1 : C => D and r2 : C' => D', from
   the given complex C (x) C' to the given complex D (x) D':
   f = f1 (x) f2, g = g1 (x) g2, h = h1 (x) g2 f2 + id (x) h2.  Kenzo:
   tnsr-prdc of reductions *)
let tensor_reductions = new_definition
  `tensor_reductions top bottom r1 r2 =
     match r1 with
       Rdct c1 d1 f1 g1 h1 ->
         match r2 with
           Rdct c2 d2 f2 g2 h2 ->
             Rdct top bottom
               (tensor_maps top bottom f1 f2)
               (tensor_maps bottom top g1 g2)
               (memoize_map
                  (add_maps
                     (tensor_maps top top h1 (compose_maps g2 f2))
                     (tensor_maps top top (identity_map c1) h2)))`;;

(* the tensor product of equivalences A <<= B =>> C and
   A' <<= B' =>> C', with the given complexes A (x) A' and C (x) C'.
   Kenzo: tnsr-prdc of homotopy equivalences *)
let tensor_equivalences = new_definition
  `tensor_equivalences left right e1 e2 =
     match e1 with
       Hmeq l1 r1 ->
         match e2 with
           Hmeq l2 r2 ->
             let top = tensor_product (reduction_top l1)
                         (reduction_top l2) in
             Hmeq (tensor_reductions top left l1 l2)
                  (tensor_reductions top right r1 r2)`;;

(* the effective homology of the given complex C (x) D, from effective
   homologies of C and D *)
let tensor_efhm = new_definition
  `tensor_efhm cd efhm1 efhm2 =
     match efhm1 with
       Efhm e1 b1 ->
         match efhm2 with
           Efhm e2 b2 ->
             let eb = effective_tensor_product b1 b2 in
             Efhm (tensor_equivalences cd (effective_complex eb) e1 e2)
               eb`;;
