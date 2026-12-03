(* ========================================================================= *)
(* Tensor products (blueprint, section "M4", subsection "Tensor            *)
(* products").                                                               *)
(* ========================================================================= *)

needs "proof/reductions.ml";;
needs "port/tensor_products.ml";;

(* ------------------------------------------------------------------------- *)
(* Definition "Tensors of chains".                                           *)
(* ------------------------------------------------------------------------- *)

(* the tensor u (x) v of chains u of degree p and v of degree q: the
   bilinear extension of the tensors of generators *)
let tensor_frag = new_definition
  `tensor_frag p q u v =
     frag_extend (\a. frag_extend (\b. frag_of (Tnpr (Deg p a)
       (Deg q b)))
                        v) u`;;

(* ------------------------------------------------------------------------- *)
(* Theorem "Tensor products".                                                *)
(* ------------------------------------------------------------------------- *)

(* (a) tensor_combinations of valid combinations is valid, with chain the
   tensor of the chains *)
let TENSOR_COMBINATIONS = prove
 (`!c d p q x y.
     combination_in (complex_member c) p x /\
     combination_in (complex_member d) q y
     ==> combination_in (complex_member (tensor_product c d)) (p + q)
           (tensor_combinations x y) /\
         chain_of (tensor_combinations x y) =
         tensor_frag p q (chain_of x) (chain_of y)`,
  HOLE_TAC);;

(* (b) the differential of the tensor product on tensors of chains:
   d (u (x) v) = d u (x) v + (-1)^p u (x) d v *)
let TENSOR_PRODUCT_DIFFERENTIAL = prove
 (`!c d p q u v.
     valid_complex c /\ valid_complex d /\
     u IN group_carrier (FST (complex_of c) p) /\
     v IN group_carrier (FST (complex_of d) q)
     ==> SND (complex_of (tensor_product c d)) (p + q)
       (tensor_frag p q u v) =
         frag_add (tensor_frag (p - &1) q (SND (complex_of c) p u) v)
           (frag_cmul (sign_power p)
              (tensor_frag p (q - &1) u (SND (complex_of d) q v)))`,
  HOLE_TAC);;

(* (b) the tensor product of valid complexes is valid *)
let VALID_TENSOR_PRODUCT = prove
 (`!c d. valid_complex c /\ valid_complex d
         ==> valid_complex (tensor_product c d)`,
  HOLE_TAC);;

(* (c) the tensor product of valid maps is valid on the tensor products
   of their sources and targets, with the Koszul sign *)
let VALID_TENSOR_MAPS = prove
 (`!s t f g.
     valid_map f /\ valid_map g /\
     s = tensor_product (map_source f) (map_source g) /\
     t = tensor_product (map_target f) (map_target g)
     ==> valid_map (tensor_maps s t f g) /\
         map_source (tensor_maps s t f g) = s /\
         map_target (tensor_maps s t f g) = t /\
         map_degree (tensor_maps s t f g) = map_degree f + map_degree g
           /\
         !p q u v.
           u IN group_carrier (FST (complex_of (map_source f)) p) /\
           v IN group_carrier (FST (complex_of (map_source g)) q)
           ==> map_frag (tensor_maps s t f g) (p + q)
             (tensor_frag p q u v) =
               frag_cmul (sign_power (map_degree g * p))
                 (tensor_frag (p + map_degree f) (q + map_degree g)
                    (map_frag f p u) (map_frag g q v))`,
  HOLE_TAC);;

(* (c) (F (x) G)(F' (x) G') = (-1)^(|G| |F'|) F F' (x) G G' *)
let TENSOR_MAPS_COMPOSE = prove
 (`!s t w f g f' g'.
     valid_map f /\ valid_map g /\ valid_map f' /\ valid_map g' /\
     map_source f = map_target f' /\ map_source g = map_target g' /\
     s = tensor_product (map_source f') (map_source g') /\
     t = tensor_product (map_target f') (map_target g') /\
     w = tensor_product (map_target f) (map_target g)
     ==> !n x.
           x IN group_carrier (FST (complex_of s) n)
           ==> map_frag (tensor_maps t w f g)
                 (n + map_degree f' + map_degree g')
                 (map_frag (tensor_maps s t f' g') n x) =
               frag_cmul (sign_power (map_degree g * map_degree f'))
                 (map_frag (tensor_maps s w (compose_maps f f')
                              (compose_maps g g')) n x)`,
  HOLE_TAC);;

(* (c) d (F (x) G) - (-1)^(|F| + |G|) (F (x) G) d =
   (d F - (-1)^|F| F d) (x) G + (-1)^|F| F (x) (d G - (-1)^|G| G d),
   on tensors of chains *)
let TENSOR_MAPS_DIFFERENTIAL = prove
 (`!s t f g p q u v.
     valid_map f /\ valid_map g /\
     valid_complex (map_source f) /\ valid_complex (map_target f) /\
     valid_complex (map_source g) /\ valid_complex (map_target g) /\
     s = tensor_product (map_source f) (map_source g) /\
     t = tensor_product (map_target f) (map_target g) /\
     u IN group_carrier (FST (complex_of (map_source f)) p) /\
     v IN group_carrier (FST (complex_of (map_source g)) q)
     ==> frag_sub
           (SND (complex_of t) ((p + q) + map_degree f + map_degree g)
              (map_frag (tensor_maps s t f g) (p + q)
                (tensor_frag p q u v)))
           (frag_cmul (sign_power (map_degree f + map_degree g))
              (map_frag (tensor_maps s t f g) ((p + q) - &1)
                 (SND (complex_of s) (p + q) (tensor_frag p q u v)))) =
         frag_cmul (sign_power (map_degree g * p))
           (frag_add
              (tensor_frag ((p + map_degree f) - &1) (q + map_degree g)
                 (frag_sub
                    (SND (complex_of (map_target f)) (p + map_degree f)
                       (map_frag f p u))
                    (frag_cmul (sign_power (map_degree f))
                       (map_frag f (p - &1)
                          (SND (complex_of (map_source f)) p u))))
                 (map_frag g q v))
              (frag_cmul (sign_power (p + map_degree f))
                 (tensor_frag (p + map_degree f)
                   ((q + map_degree g) - &1)
                    (map_frag f p u)
                    (frag_sub
                       (SND (complex_of (map_target g))
                         (q + map_degree g)
                          (map_frag g q v))
                       (frag_cmul (sign_power (map_degree g))
                          (map_frag g (q - &1)
                             (SND (complex_of (map_source g))
                               q v)))))))`,
  HOLE_TAC);;

(* (d) the tensor product of valid reductions is a valid reduction between
   the tensor products of the tops and of the bottoms *)
let VALID_TENSOR_REDUCTIONS = prove
 (`!top bottom r1 r2.
     valid_reduction r1 /\ valid_reduction r2 /\
     top = tensor_product (reduction_top r1) (reduction_top r2) /\
     bottom = tensor_product (reduction_bottom r1) (reduction_bottom r2)
     ==> valid_reduction (tensor_reductions top bottom r1 r2)`,
  HOLE_TAC);;

(* (e) the tensor product of valid equivalences is a valid equivalence
   between the tensor products of the left and of the right bottoms *)
let VALID_TENSOR_EQUIVALENCES = prove
 (`!left right e1 e2.
     valid_equivalence e1 /\ valid_equivalence e2 /\
     left = tensor_product (equivalence_left e1) (equivalence_left e2)
       /\
     right = tensor_product (equivalence_right e1)
       (equivalence_right e2)
     ==> valid_equivalence (tensor_equivalences left right e1 e2) /\
         equivalence_left (tensor_equivalences left right e1 e2) = left
           /\
         equivalence_right (tensor_equivalences left right e1
           e2) = right`,
  HOLE_TAC);;

(* (e) the effective tensor product of valid effective complexes without
   generators in negative degrees is valid *)
let VALID_EFFECTIVE_TENSOR_PRODUCT = prove
 (`!e1 e2.
     valid_effective e1 /\ valid_effective e2 /\
     (!n g. complex_member (effective_complex e1) n g ==> &0 <= n) /\
     (!n g. complex_member (effective_complex e2) n g ==> &0 <= n)
     ==> valid_effective (effective_tensor_product e1 e2) /\
         effective_complex (effective_tensor_product e1 e2) =
         tensor_product (effective_complex e1) (effective_complex e2)`,
  HOLE_TAC);;

(* (e) tensor_efhm of valid effective homologies, whose effective
   complexes have no generators in negative degrees, is a valid effective
   homology of the tensor product of their complexes *)
let VALID_TENSOR_EFHM = prove
 (`!cd q1 q2.
     valid_efhm q1 /\ valid_efhm q2 /\
     cd = tensor_product (efhm_complex q1) (efhm_complex q2) /\
     (!n g. complex_member (effective_complex (efhm_effective q1)) n g
            ==> &0 <= n) /\
     (!n g. complex_member (effective_complex (efhm_effective q2)) n g
            ==> &0 <= n)
     ==> valid_efhm (tensor_efhm cd q1 q2) /\
         efhm_complex (tensor_efhm cd q1 q2) = cd`,
  HOLE_TAC);;
