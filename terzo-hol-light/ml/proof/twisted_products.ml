(* ========================================================================= *)
(* The twisted product, the twisted Eilenberg-Zilber reduction and the      *)
(* total space of a fibration (blueprint, section "M6", subsections "The    *)
(* twisted product", "The twisted Eilenberg-Zilber reduction" and "The      *)
(* total space of a fibration").                                             *)
(* ========================================================================= *)

needs "proof/simplicial_groups.ml";;
needs "proof/filtrations.ml";;
needs "proof/perturbation.ml";;

(* ------------------------------------------------------------------------- *)
(* Lemma "Faces in the twisted product".                                     *)
(* ------------------------------------------------------------------------- *)

(* (a) the twisted product has the members and the base point of the
   product, and its faces are those of the product except the last *)
let TWISTED_PRODUCT_PARTS = prove
 (`(!B G tau.
      simplicial_member (twisted_product (Twist B G tau)) =
      simplicial_member (product_set B (group_simplicial_set G)) /\
      base_point (twisted_product (Twist B G tau)) =
      base_point (product_set B (group_simplicial_set G)) /\
      abstract_member (twisted_product (Twist B G tau)) =
      abstract_member (product_set B (group_simplicial_set G))) /\
   (!B G tau i n u v.
      i < n
      ==> face (twisted_product (Twist B G tau)) i n (Crpr u v) =
          face (product_set B (group_simplicial_set G)) i n (Crpr u v)) /\
   (!B G tau n u v.
      face (twisted_product (Twist B G tau)) n n (Crpr u v) =
      product_simplex (abstract_face B n n u)
        (simplicial_product G (n - &1) (twist (Twist B G tau) n u)
           (abstract_face (group_simplicial_set G) n n v)))`,
  HOLE_TAC);;

(* (b) and (c) the faces of product_simplex u v in the twisted
   product *)
let TWISTED_PRODUCT_FACE = prove
 (`!B G tau n u v.
     valid_twisting_operator (Twist B G tau) /\ abstract_member B n u /\
     abstract_member (group_simplicial_set G) n v /\ &1 <= n
     ==> (!i. &0 <= i /\ i < n
              ==> abstract_face (twisted_product (Twist B G tau)) i n
                    (product_simplex u v) =
                  product_simplex (abstract_face B i n u)
                    (abstract_face (group_simplicial_set G) i n v)) /\
         abstract_face (twisted_product (Twist B G tau)) n n
           (product_simplex u v) =
         product_simplex (abstract_face B n n u)
           (simplicial_product G (n - &1) (twist (Twist B G tau) n u)
              (abstract_face (group_simplicial_set G) n n v))`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Theorem "VALID_TWISTED_PRODUCT".                                          *)
(* ------------------------------------------------------------------------- *)

(* the twisted product of a valid twisting operator is a valid simplicial
   set *)
let VALID_TWISTED_PRODUCT = prove
 (`!t. valid_twisting_operator t
       ==> valid_simplicial_set (twisted_product t)`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Lemma "The twisting perturbation".                                        *)
(* ------------------------------------------------------------------------- *)

(* (a) the twisting perturbation is a valid map of degree -1 on the chains
   of the product *)
let VALID_TWISTING_PERTURBATION_MAP = prove
 (`!B G tau.
     valid_twisting_operator (Twist B G tau)
     ==> valid_map (twisting_perturbation (Twist B G tau)
                      (chains (product_set B (group_simplicial_set G)))) /\
         map_degree (twisting_perturbation (Twist B G tau)
                       (chains (product_set B (group_simplicial_set G)))) =
         -- &1 /\
         map_source (twisting_perturbation (Twist B G tau)
                       (chains (product_set B (group_simplicial_set G)))) =
         chains (product_set B (group_simplicial_set G)) /\
         map_target (twisting_perturbation (Twist B G tau)
                       (chains (product_set B (group_simplicial_set G)))) =
         chains (product_set B (group_simplicial_set G))`,
  HOLE_TAC);;

(* (b) its value on a generator *)
let TWISTING_PERTURBATION_GENERATOR = prove
 (`!B G tau n u v.
     valid_twisting_operator (Twist B G tau) /\
     simplicial_member (product_set B (group_simplicial_set G)) n
       (Crpr u v)
     ==> map_frag (twisting_perturbation (Twist B G tau)
                     (chains (product_set B (group_simplicial_set G)))) n
           (frag_of (Gmsm (Crpr u v))) =
         (if n = &0 then frag_0
          else
            frag_cmul (sign_power n)
              (frag_sub
                 (pair_frag (abstract_face B n n u)
                    (simplicial_product G (n - &1)
                       (twist (Twist B G tau) n u)
                       (abstract_face (group_simplicial_set G) n n v)))
                 (pair_frag (abstract_face B n n u)
                    (abstract_face (group_simplicial_set G) n n v))))`,
  HOLE_TAC);;

(* (c) the differential of the chains of the twisted product is that of
   the product plus the twisting perturbation *)
let TWISTING_PERTURBATION_DIFFERENTIAL = prove
 (`!B G tau n x.
     valid_twisting_operator (Twist B G tau) /\
     complex_member (chains (product_set B (group_simplicial_set G))) n x
     ==> chain_of (differential (chains (twisted_product (Twist B G tau)))
                     n x) =
         frag_add
           (chain_of (differential
              (chains (product_set B (group_simplicial_set G))) n x))
           (chain_of (apply_map_generator
              (twisting_perturbation (Twist B G tau)
                 (chains (product_set B (group_simplicial_set G)))) n x))`,
  HOLE_TAC);;

(* (d) the twisting perturbation lowers the base filtration *)
let TWISTING_PERTURBATION_FILTRATION = prove
 (`!B G tau n k x.
     valid_twisting_operator (Twist B G tau) /\
     x IN group_carrier (FST (complex_of
            (chains (product_set B (group_simplicial_set G)))) n) /\
     x IN base_filtration k n
     ==> map_frag (twisting_perturbation (Twist B G tau)
                     (chains (product_set B (group_simplicial_set G)))) n x
           IN base_filtration (k - &1) (n - &1)`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Theorem "VALID_TWISTING_PERTURBATION".                                    *)
(* ------------------------------------------------------------------------- *)

(* the twisting perturbation with base_dimension_bound is a valid
   perturbation of the Eilenberg-Zilber reduction *)
let VALID_TWISTING_PERTURBATION = prove
 (`!t. valid_twisting_operator t
       ==> valid_perturbation
             (eilenberg_zilber (twisting_base t)
                (group_simplicial_set (twisting_group t))
                (chains (product_set (twisting_base t)
                   (group_simplicial_set (twisting_group t))))
                (tensor_product (chains (twisting_base t))
                   (chains (group_simplicial_set (twisting_group t)))))
             (Pert (twisting_perturbation t
                      (chains (product_set (twisting_base t)
                         (group_simplicial_set (twisting_group t)))))
                base_dimension_bound)`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Lemma "The first term".                                                   *)
(* ------------------------------------------------------------------------- *)

(* for a twisting operator that is trivial on 1-simplices, f delta g
   lowers the left degree of a tensor of simplices by two *)
let TWISTED_FIRST_TERM = prove
 (`!B G tau p q x y.
     valid_twisting_operator (Twist B G tau) /\
     (!a. abstract_member B (&1) a
          ==> twist (Twist B G tau) (&1) a = simplicial_unit G (&0)) /\
     simplicial_member B p x /\ simplicial_member (group_simplicial_set G) q y
     ==> map_frag (alexander_whitney B (group_simplicial_set G)
                     (chains (product_set B (group_simplicial_set G)))
                     (tensor_product (chains B)
                        (chains (group_simplicial_set G))))
           ((p + q) - &1)
           (map_frag (twisting_perturbation (Twist B G tau)
                        (chains (product_set B (group_simplicial_set G))))
              (p + q)
              (map_frag (eilenberg_maclane
                           (tensor_product (chains B)
                              (chains (group_simplicial_set G)))
                           (chains (product_set B
                              (group_simplicial_set G))))
                 (p + q)
                 (frag_of (Tnpr (Deg p (Gmsm x)) (Deg q (Gmsm y))))))
         IN left_filtration (p - &2)`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Theorem "VALID_TWISTED_EILENBERG_ZILBER".                                 *)
(* ------------------------------------------------------------------------- *)

(* the twisted Eilenberg-Zilber reduction is a valid reduction from the
   chains of the twisted product to the tensor product perturbed by dl,
   and dl lowers the left filtration by one, and by two when the twisting
   is trivial on 1-simplices *)
let VALID_TWISTED_EILENBERG_ZILBER = prove
 (`!t. valid_twisting_operator t
       ==> ?r dl.
             twisted_eilenberg_zilber t
               (tensor_product (chains (twisting_base t))
                  (chains (group_simplicial_set (twisting_group t)))) =
             (r,Pert dl left_degree_bound) /\
             valid_reduction r /\
             reduction_top r = chains (twisted_product t) /\
             reduction_bottom r =
             perturbed_complex
               (tensor_product (chains (twisting_base t))
                  (chains (group_simplicial_set (twisting_group t)))) dl /\
             valid_map dl /\ map_degree dl = -- &1 /\
             complex_member (map_source dl) =
             complex_member
               (tensor_product (chains (twisting_base t))
                  (chains (group_simplicial_set (twisting_group t)))) /\
             complex_member (map_target dl) =
             complex_member
               (tensor_product (chains (twisting_base t))
                  (chains (group_simplicial_set (twisting_group t)))) /\
             (!n k x.
                x IN group_carrier (FST (complex_of
                  (tensor_product (chains (twisting_base t))
                     (chains (group_simplicial_set (twisting_group t)))))
                  n) /\
                x IN left_filtration k
                ==> map_frag dl n x IN left_filtration (k - &1)) /\
             ((!a. abstract_member (twisting_base t) (&1) a
                   ==> twist t (&1) a =
                       simplicial_unit (twisting_group t) (&0))
              ==> !n k x.
                    x IN group_carrier (FST (complex_of
                      (tensor_product (chains (twisting_base t))
                         (chains (group_simplicial_set
                            (twisting_group t))))) n) /\
                    x IN left_filtration k
                    ==> map_frag dl n x IN left_filtration (k - &2))`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Lemma "The bound of a perturbed tensor product".                          *)
(* ------------------------------------------------------------------------- *)

(* left_degree_bound bounds the series of a perturbation of the left
   complex of a tensor product of equivalences that lowers the left
   filtration by two: the last hypothesis of
   VALID_PERTURB_EQUIVALENCE_WITH_LEFT *)
let TENSOR_LEFT_DEGREE_BOUND = prove
 (`!e1 e2 left right dl.
     valid_equivalence e1 /\ valid_equivalence e2 /\
     (!n g. complex_member (equivalence_left e1) n g ==> &0 <= n) /\
     left = tensor_product (equivalence_left e1) (equivalence_left e2) /\
     right = tensor_product (equivalence_right e1) (equivalence_right e2) /\
     valid_map dl /\ map_degree dl = -- &1 /\
     complex_member (map_source dl) = complex_member left /\
     complex_member (map_target dl) = complex_member left /\
     (!n k x. x IN group_carrier (FST (complex_of left) n) /\
              x IN left_filtration k
              ==> map_frag dl n x IN left_filtration (k - &2))
     ==> !n x.
           complex_member
             (equivalence_top (tensor_equivalences left right e1 e2)) n x
           ==> &0 <= left_degree_bound n x /\
               ITER (num_of_int (left_degree_bound n x))
                 (\y. map_frag (reduction_h (right_reduction
                         (tensor_equivalences left right e1 e2)))
                        (n - &1)
                        (map_frag (reduction_g (left_reduction
                           (tensor_equivalences left right e1 e2)))
                           (n - &1)
                           (map_frag dl n
                              (map_frag (reduction_f (left_reduction
                                 (tensor_equivalences left right e1 e2)))
                                 n y))))
                 (frag_of x) = frag_0`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Theorem "IS_SPACE_FIBRATION_TOTAL_SPACE".                                 *)
(* ------------------------------------------------------------------------- *)

(* the total space of the fibration of a valid twisting operator that is
   trivial on 1-simplices, with spaces of its base and of its group, is a
   space, and its simplicial set is the twisted product *)
let IS_SPACE_FIBRATION_TOTAL_SPACE = prove
 (`!t sb sg.
     valid_twisting_operator t /\ is_space sb /\ is_space sg /\
     space_simplicial_set sb = twisting_base t /\
     space_simplicial_set sg = group_simplicial_set (twisting_group t) /\
     (!a. abstract_member (twisting_base t) (&1) a
          ==> twist t (&1) a = simplicial_unit (twisting_group t) (&0))
     ==> is_space (fibration_total_space t sb sg) /\
         space_simplicial_set (fibration_total_space t sb sg) =
         twisted_product t`,
  HOLE_TAC);;
