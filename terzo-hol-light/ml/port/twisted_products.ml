(* ========================================================================= *)
(* Twisted Cartesian products (total spaces of fibrations with a simplicial *)
(* group as fibre), the twisted Eilenberg-Zilber reduction by the basic     *)
(* perturbation lemma (Brown, Shih), and the effective homology of total    *)
(* spaces (Serre) (terzo-ocaml/src/twisted_products.ml).  Kenzo:            *)
(* fibrations.lisp, serre.lisp.                                              *)
(* ========================================================================= *)

needs "port/simplicial_groups.ml";;
needs "port/cartesian_products.ml";;

(* the twisted product B x_tau G of a twisting operator tau : B -> G:
   the simplices are those of B x G, with the faces d_i (b, g) =
   (d_i b, d_i g) for i < n and d_n (b, g) = (d_n b, tau(b) . d_n g).
   Base first.  The face of a simplex that is not a product (OCaml
   raises Invalid_argument) is the simplex itself, as an abstract
   simplex.  Kenzo: fibration-total *)
let twisted_product = new_definition
  `twisted_product t =
     let b = twisting_base t in
     let g = twisting_group t in
     let f = group_simplicial_set g in
     let p = product_set b f in
     let total_face = \i n s.
       match s with
         Crpr x y ->
           if i < n then face p i n s
           else
             product_simplex (abstract_face b n n x)
               (simplicial_product g (n - &1) (twist t n x)
                  (abstract_face f n n y))
       | _ -> Absm (Dgop []) s in
     simplicial_set (simplicial_member p) (base_point p) total_face`;;

(* the perturbation of the differential of C(B x G) that gives the
   differential of C(B x_tau G): (-1)^n (d_n^tau - d_n) on the
   non-degenerate faces.  It lowers the dimension of the non-degenerate
   part of the base component (it vanishes when n - 1 is a degeneracy
   index of b, and otherwise d_n b has a smaller non-degenerate part).
   On a generator that is not a product simplex (OCaml raises
   Invalid_argument) it is the zero combination.  Kenzo:
   fibration-dtau-d, dtau-d *)
let twisting_perturbation = new_definition
  `twisting_perturbation t cbg =
     let b = twisting_base t in
     let g = twisting_group t in
     let f = group_simplicial_set g in
     let total = twisted_product t in
     map_on_generators cbg cbg (-- &1) (\n x.
       match x with
         Gmsm (Crpr (Absm d z) y) ->
           if n = &0 \/ MEM (n - &1) (degeneracy_indices d)
           then zero_combination (n - &1)
           else
             scale_combination (sign_power n)
               (subtract_combinations
                  (abstract_chain (n - &1)
                     (face total n n (Crpr (Absm d z) y)))
                  (abstract_chain (n - &1)
                     (product_simplex (abstract_face b n n (Absm d z))
                        (abstract_face f n n y))))
       | _ -> zero_combination (n - &1))`;;

(* the bound of a perturbation that lowers the non-degenerate dimension
   of the base component of a product simplex (and of a homotopy that
   does not raise it): that dimension plus one.  For a generator that
   is not a product simplex (OCaml raises Invalid_argument) it is 0 *)
let base_dimension_bound = new_definition
  `base_dimension_bound n x =
     match x with
       Gmsm (Crpr (Absm d z) y) -> n - degeneracy_length d + &1
     | _ -> &0`;;

(* the bound of a perturbation of a tensor product that lowers the left
   degree by at least two while the homotopy raises it by at most one
   (the twisted tensor products of a reduced fibre): the left degree
   plus one, and 1 for a negative left degree (the generators Bcnc and
   Bcnd of a bicone, which the perturbation of the top of
   fibration_total_space sends to 0).  For a generator that is not a
   tensor (OCaml raises Invalid_argument) it is 0 *)
let left_degree_bound = new_definition
  `left_degree_bound (n:int) x =
     match x with
       Tnpr (Deg p a) w -> max (&0) p + &1
     | _ -> &0`;;

(* the twisted Eilenberg-Zilber reduction C(B x_tau G) => C B (x)_t C G,
   from the Eilenberg-Zilber reduction of B x G perturbed by the
   twisting perturbation, with the bottom perturbation that makes the
   twisted tensor product.  The untwisted tensor product C B (x) C G is
   given.  Kenzo: brown-reduction, szczarba *)
let twisted_eilenberg_zilber = new_definition
  `twisted_eilenberg_zilber t cbf =
     let b = twisting_base t in
     let f = group_simplicial_set (twisting_group t) in
     let cbg = chains (product_set b f) in
     let ez = eilenberg_zilber b f cbg cbf in
     let total = chains (twisted_product t) in
     basic_perturbation_lemma_with_top ez
       (Pert (twisting_perturbation t cbg) base_dimension_bound)
       total left_degree_bound`;;

(* the total space of the fibration of a twisting operator tau : B -> G,
   with the spaces of B and G: the effective homology is the twisted
   Eilenberg-Zilber reduction followed by the tensor product of the
   effective homologies, perturbed by the twisting.  Precondition: tau
   is trivial on 1-simplices (tau of an edge is the unit, as when G has
   one vertex); otherwise the perturbation of the tensor product lowers
   the left degree by one only, and left_degree_bound is not a bound.
   Kenzo: fibration-total-efhm (left-serre-efhm, right-serre-efhm) *)
let fibration_total_space = new_definition
  `fibration_total_space t sb sg =
     match sb with
       Space xb eb ->
         match sg with
           Space xg eg ->
             match eb with
               Efhm e1 b1 ->
                 match eg with
                   Efhm e2 b2 ->
                     let total = twisted_product t in
                     let cbcg = tensor_product (efhm_complex eb)
                                  (efhm_complex eg) in
                     match twisted_eilenberg_zilber t cbcg with
                       (brown,Pert dl bb) ->
                         let ebeg = effective_tensor_product b1 b2 in
                         let tensor =
                           tensor_equivalences cbcg
                             (effective_complex ebeg) e1 e2 in
                         let perturbed =
                           perturb_equivalence_with_left tensor
                             (Pert dl left_degree_bound)
                             (reduction_bottom brown)
                             left_degree_bound left_degree_bound in
                         let right = equivalence_right perturbed in
                         Space total
                           (reduction_then_efhm brown
                              (Efhm perturbed
                                 (effective_chain_complex right
                                    (basis ebeg))))`;;
