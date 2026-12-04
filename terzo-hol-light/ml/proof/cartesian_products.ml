(* ========================================================================= *)
(* The Eilenberg-Zilber reduction and the effective homology of products   *)
(* (blueprint, section "M5", subsection "The Eilenberg-Zilber reduction"). *)
(* ========================================================================= *)

needs "proof/operators.ml";;
needs "proof/tensor_products.ml";;
needs "proof/bicones.ml";;

(* ------------------------------------------------------------------------- *)
(* Definition "Evaluation".                                                  *)
(* ------------------------------------------------------------------------- *)

(* the chain of C(X x Y) of a pair of abstract simplices of the same
   dimension: 0 when they have a common degeneracy *)
let pair_frag = new_definition
  `pair_frag u v = abstract_frag (product_simplex u v)`;;

(* the chain of C(X) (x) C(Y) of a pair of abstract simplices of
   dimensions p and q: 0 when one of them is degenerate *)
let tensor_pair_frag = new_definition
  `tensor_pair_frag p q u v =
     tensor_frag p q (abstract_frag u) (abstract_frag v)`;;

(* the evaluation of an operator on a pair (u, v) of abstract simplices
   of dimensions p and q, in C(X x Y) *)
let product_eval = new_definition
  `product_eval X Y p q (theta:(int list#int list)frag) u v =
     frag_extend (\(alpha,beta).
         pair_frag (abstract_action X p u alpha)
           (abstract_action Y q v beta))
       theta`;;

(* the evaluation of an operator on a pair (u, v) of abstract simplices
   of dimensions p and q, in C(X) (x) C(Y) *)
let tensor_eval = new_definition
  `tensor_eval X Y p q (theta:(int list#int list)frag) u v =
     frag_extend (\(alpha,beta).
         tensor_pair_frag (list_length alpha - &1)
           (list_length beta - &1)
           (abstract_action X p u alpha) (abstract_action Y q v beta))
       theta`;;

(* ------------------------------------------------------------------------- *)
(* The remarks after Definition "Evaluation".                                *)
(* ------------------------------------------------------------------------- *)

(* a D-degenerate term contributes 0 to product_eval, and a
   tensor-degenerate one 0 to tensor_eval *)
let EVAL_DEGENERATE_TERMS = prove
 (`(!X Y p q u v alpha beta.
      valid_simplicial_set X /\ valid_simplicial_set Y /\
      abstract_member X p u /\ abstract_member Y q v /\
      monotone_list p alpha /\ monotone_list q beta /\
      list_length alpha = list_length beta /\ common_repeat alpha beta
      ==> pair_frag (abstract_action X p u alpha)
            (abstract_action Y q v beta) = frag_0) /\
   (!X Y p q u v alpha beta.
      valid_simplicial_set X /\ valid_simplicial_set Y /\
      abstract_member X p u /\ abstract_member Y q v /\
      monotone_list p alpha /\ monotone_list q beta /\
      tensor_degenerate alpha beta
      ==> tensor_pair_frag (list_length alpha - &1)
            (list_length beta - &1)
            (abstract_action X p u alpha)
            (abstract_action Y q v beta) = frag_0)`,
  HOLE_TAC);;

(* the generators of C(X x Y) and of C(X) (x) C(Y) as pairs *)
let GENERATORS_AS_PAIRS = prove
 (`(!X Y n a b.
      valid_simplicial_set X /\ valid_simplicial_set Y /\
      simplicial_member (product_set X Y) n (Crpr a b)
      ==> frag_of (Gmsm (Crpr a b)) = pair_frag a b) /\
   (!p q x y.
      frag_of (Tnpr (Deg p (Gmsm x)) (Deg q (Gmsm y))) =
      tensor_pair_frag p q (abstract_simplex x) (abstract_simplex y))`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Lemma "Evaluating composites".                                            *)
(* ------------------------------------------------------------------------- *)

(* the terms of theta are pairs of monotone lists into [p] and [q] *)
let operator_into = new_definition
  `operator_into p q (theta:(int list#int list)frag) <=>
     !alpha beta. (alpha,beta) IN frag_support theta
                  ==> monotone_list p alpha /\ monotone_list q beta`;;

(* (a) the evaluation of theta . Phi *)
let EVAL_OPERATOR_THEN = prove
 (`!X Y p q theta phi u v.
     valid_simplicial_set X /\ valid_simplicial_set Y /\
     abstract_member X p u /\ abstract_member Y q v /\
     operator_into p q theta /\ operator_fits theta phi
     ==> product_eval X Y p q (operator_then theta phi) u v =
         frag_extend (\(alpha,beta).
             product_eval X Y (list_length alpha - &1)
               (list_length beta - &1)
               (phi (list_length alpha - &1) (list_length beta - &1))
               (abstract_action X p u alpha)
               (abstract_action Y q v beta))
           theta /\
         tensor_eval X Y p q (operator_then theta phi) u v =
         frag_extend (\(alpha,beta).
             tensor_eval X Y (list_length alpha - &1)
               (list_length beta - &1)
               (phi (list_length alpha - &1) (list_length beta - &1))
               (abstract_action X p u alpha)
               (abstract_action Y q v beta))
           theta`,
  HOLE_TAC);;

(* (b) a linear map (a frag_extend, such as map_frag or a differential)
   that evaluates Phi on pairs, applied to the evaluation of theta,
   evaluates theta . Phi; for the four kinds of input and output *)
let EVAL_MAP_THEN = prove
 (`(!X Y f phi m p q theta u v.
      valid_simplicial_set X /\ valid_simplicial_set Y /\
      abstract_member X p u /\ abstract_member Y q v /\
      operator_type m m p q theta /\ operator_fits theta phi /\
      (!u' v'. abstract_member X m u' /\ abstract_member Y m v'
               ==> frag_extend f (pair_frag u' v') =
                   product_eval X Y m m (phi m m) u' v')
      ==> frag_extend f (product_eval X Y p q theta u v) =
          product_eval X Y p q (operator_then theta phi) u v) /\
   (!X Y f phi m p q theta u v.
      valid_simplicial_set X /\ valid_simplicial_set Y /\
      abstract_member X p u /\ abstract_member Y q v /\
      operator_type m m p q theta /\ operator_fits theta phi /\
      (!u' v'. abstract_member X m u' /\ abstract_member Y m v'
               ==> frag_extend f (pair_frag u' v') =
                   tensor_eval X Y m m (phi m m) u' v')
      ==> frag_extend f (product_eval X Y p q theta u v) =
          tensor_eval X Y p q (operator_then theta phi) u v) /\
   (!X Y f phi n p q theta u v.
      valid_simplicial_set X /\ valid_simplicial_set Y /\
      abstract_member X p u /\ abstract_member Y q v /\
      operator_into p q theta /\ operator_fits theta phi /\
      (!alpha beta. (alpha,beta) IN frag_support theta
                    ==> (list_length alpha - &1) +
                        (list_length beta - &1) = n) /\
      (!p' q' u' v'. &0 <= p' /\ &0 <= q' /\ p' + q' = n /\
                     abstract_member X p' u' /\ abstract_member Y q' v'
                     ==> frag_extend f (tensor_pair_frag p' q' u' v') =
                         product_eval X Y p' q' (phi p' q') u' v')
      ==> frag_extend f (tensor_eval X Y p q theta u v) =
          product_eval X Y p q (operator_then theta phi) u v) /\
   (!X Y f phi n p q theta u v.
      valid_simplicial_set X /\ valid_simplicial_set Y /\
      abstract_member X p u /\ abstract_member Y q v /\
      operator_into p q theta /\ operator_fits theta phi /\
      (!alpha beta. (alpha,beta) IN frag_support theta
                    ==> (list_length alpha - &1) +
                        (list_length beta - &1) = n) /\
      (!p' q' u' v'. &0 <= p' /\ &0 <= q' /\ p' + q' = n /\
                     abstract_member X p' u' /\ abstract_member Y q' v'
                     ==> frag_extend f (tensor_pair_frag p' q' u' v') =
                         tensor_eval X Y p' q' (phi p' q') u' v')
      ==> frag_extend f (tensor_eval X Y p q theta u v) =
          tensor_eval X Y p q (operator_then theta phi) u v)`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Lemma "Terzo's maps are the operators".                                   *)
(* ------------------------------------------------------------------------- *)

(* (a) the differential of C(X x Y) is P_n *)
let PRODUCT_DIFFERENTIAL_EVAL = prove
 (`!X Y n u v.
     valid_simplicial_set X /\ valid_simplicial_set Y /\
     abstract_member X n u /\ abstract_member Y n v
     ==> SND (complex_of (chains (product_set X Y))) n (pair_frag u v) =
         product_eval X Y n n (product_boundary_operator n) u v`,
  HOLE_TAC);;

(* (b) the differential of C(X) (x) C(Y) is T_(p,q) *)
let TENSOR_DIFFERENTIAL_EVAL = prove
 (`!X Y p q u v.
     valid_simplicial_set X /\ valid_simplicial_set Y /\
     abstract_member X p u /\ abstract_member Y q v
     ==> SND (complex_of (tensor_product (chains X) (chains Y))) (p + q)
           (tensor_pair_frag p q u v) =
         tensor_eval X Y p q (tensor_boundary_operator p q) u v`,
  HOLE_TAC);;

(* (c) alexander_whitney is AW_n *)
let ALEXANDER_WHITNEY_EVAL = prove
 (`!X Y n u v.
     valid_simplicial_set X /\ valid_simplicial_set Y /\
     abstract_member X n u /\ abstract_member Y n v
     ==> map_frag (alexander_whitney X Y (chains (product_set X Y))
                     (tensor_product (chains X) (chains Y))) n
           (pair_frag u v) =
         tensor_eval X Y n n (aw_operator n) u v`,
  HOLE_TAC);;

(* (d) eilenberg_maclane is E_(p,q) *)
let EILENBERG_MACLANE_EVAL = prove
 (`!X Y p q u v.
     valid_simplicial_set X /\ valid_simplicial_set Y /\
     abstract_member X p u /\ abstract_member Y q v
     ==> map_frag (eilenberg_maclane (tensor_product (chains X)
       (chains Y))
                     (chains (product_set X Y))) (p + q)
           (tensor_pair_frag p q u v) =
         product_eval X Y p q (shuffle_family p q) u v`,
  HOLE_TAC);;

(* (e) shih_homotopy is h_n *)
let SHIH_HOMOTOPY_EVAL = prove
 (`!X Y n u v.
     valid_simplicial_set X /\ valid_simplicial_set Y /\
     abstract_member X n u /\ abstract_member Y n v
     ==> map_frag (shih_homotopy X Y (chains (product_set X Y))) n
           (pair_frag u v) =
         product_eval X Y n n (shih_recursion n) u v`,
  HOLE_TAC);;

(* the three maps are valid, with the sources, targets and degrees of a
   reduction from C(X x Y) to C(X) (x) C(Y) *)
let VALID_EILENBERG_ZILBER_MAPS = prove
 (`!X Y. valid_simplicial_set X /\ valid_simplicial_set Y
         ==> let c = chains (product_set X Y) in
             let t = tensor_product (chains X) (chains Y) in
             valid_map (alexander_whitney X Y c t) /\
             map_source (alexander_whitney X Y c t) = c /\
             map_target (alexander_whitney X Y c t) = t /\
             map_degree (alexander_whitney X Y c t) = &0 /\
             valid_map (eilenberg_maclane t c) /\
             map_source (eilenberg_maclane t c) = t /\
             map_target (eilenberg_maclane t c) = c /\
             map_degree (eilenberg_maclane t c) = &0 /\
             valid_map (shih_homotopy X Y c) /\
             map_source (shih_homotopy X Y c) = c /\
             map_target (shih_homotopy X Y c) = c /\
             map_degree (shih_homotopy X Y c) = &1`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Theorem "VALID_EILENBERG_ZILBER".                                         *)
(* ------------------------------------------------------------------------- *)

let VALID_EILENBERG_ZILBER = prove
 (`!X Y. valid_simplicial_set X /\ valid_simplicial_set Y
         ==> valid_reduction
               (eilenberg_zilber X Y (chains (product_set X Y))
                  (tensor_product (chains X) (chains Y)))`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Theorem "IS_SPACE_PRODUCT_SPACE".                                         *)
(* ------------------------------------------------------------------------- *)

let IS_SPACE_PRODUCT_SPACE = prove
 (`!sx sy. is_space sx /\ is_space sy
   ==> is_space (product_space sx sy)`,
  HOLE_TAC);;
