(* Twisted Cartesian products (total spaces of fibrations with a
   simplicial group as fibre), the twisted Eilenberg-Zilber reduction by
   the basic perturbation lemma (Brown, Shih), and the effective
   homology of total spaces (Serre).  Kenzo: fibrations.lisp,
   serre.lisp. *)

open Integers
open Datatypes
open Combinations
open Chain_complexes
open Reductions
open Tensor_products
open Bicones
open Simplicial_sets
open Simplicial_groups
open Spaces
open Cartesian_products

(* the twisted product B x_tau G of a twisting operator tau : B -> G:
   the simplices are those of B x G, with the faces d_i (b, g) =
   (d_i b, d_i g) for i < n and d_n (b, g) = (d_n b, tau(b) . d_n g).
   Base first.  Kenzo: fibration-total *)
let twisted_product (t : twisting_operator) : simplicial_set =
  let b = twisting_base t and g = twisting_group t in
  let f = group_simplicial_set g in
  let p = product_set b f in
  let total_face i n s =
    match s with
    | Crpr (x, y) ->
      if i < n then face p i n s
      else
        product_simplex (abstract_face b n n x)
          (simplicial_product g (n - 1) (twist t n x) (abstract_face f n n y))
    | Cell _ | Vertices _ | Nerve _ | Loop _ | Gbar _ ->
      invalid_arg "twisted_product: not a product simplex" in
  simplicial_set
    ("(" ^ simplicial_set_name b ^ " x_tau " ^ simplicial_set_name f ^ ")")
    (simplicial_member p) (base_point p) total_face

(* the perturbation of the differential of C(B x G) that gives the
   differential of C(B x_tau G): (-1)^n (d_n^tau - d_n) on the
   non-degenerate faces.  It lowers the dimension of the non-degenerate
   part of the base component (it vanishes when n - 1 is a degeneracy
   index of b, and otherwise d_n b has a smaller non-degenerate part).
   Kenzo: fibration-dtau-d, dtau-d *)
let twisting_perturbation (t : twisting_operator) (cbg : chain_complex)
  : linear_map =
  let b = twisting_base t and g = twisting_group t in
  let f = group_simplicial_set g in
  let total = twisted_product t in
  map_on_generators cbg cbg (-1) (fun n x ->
      match x with
      | Gmsm (Crpr ((Absm (d, _) as bx), y) as s) ->
        if n = 0 || List.mem (n - 1) (degeneracy_indices d) then
          zero_combination (n - 1)
        else
          scale_combination (sign_power n)
            (subtract_combinations
               (abstract_chain (n - 1) (face total n n s))
               (abstract_chain (n - 1)
                  (product_simplex (abstract_face b n n bx)
                     (abstract_face f n n y))))
      | _ -> invalid_arg "twisting_perturbation: not a product simplex")

(* the bound of a perturbation that lowers the non-degenerate dimension
   of the base component of a product simplex (and of a homotopy that
   does not raise it): that dimension plus one *)
let base_dimension_bound (n : int) (x : generator) : int =
  match x with
  | Gmsm (Crpr (Absm (d, _), _)) -> n - degeneracy_length d + 1
  | _ -> invalid_arg "base_dimension_bound: not a product simplex"

(* the bound of a perturbation of a tensor product that lowers the left
   degree by at least two while the homotopy raises it by at most one
   (the twisted tensor products of a reduced fibre): the left degree
   plus one, and 1 for a negative left degree (the generators Bcnc and
   Bcnd of a bicone, which the perturbation of the top of
   fibration_total_space sends to 0) *)
let left_degree_bound (_ : int) (x : generator) : int =
  match x with
  | Tnpr (Deg (p, _), _) -> max 0 p + 1
  | _ -> invalid_arg "left_degree_bound: not a tensor"

(* the twisted Eilenberg-Zilber reduction C(B x_tau G) => C B (x)_t C G,
   from the Eilenberg-Zilber reduction of B x G perturbed by the
   twisting perturbation, with the bottom perturbation that makes the
   twisted tensor product.  The untwisted tensor product C B (x) C G is
   given.  Kenzo: brown-reduction, szczarba *)
let twisted_eilenberg_zilber (t : twisting_operator) (cbf : chain_complex)
  : reduction * perturbation =
  let b = twisting_base t and f = group_simplicial_set (twisting_group t) in
  let cbg = chains (product_set b f) in
  let ez = eilenberg_zilber b f cbg cbf in
  let total = chains (twisted_product t) in
  basic_perturbation_lemma_with_top ez
    (Pert (twisting_perturbation t cbg, base_dimension_bound))
    total left_degree_bound
    ("C" ^ simplicial_set_name b ^ " (x)_t C" ^ simplicial_set_name f)

(* the total space of the fibration of a twisting operator tau : B -> G,
   with the spaces of B and G: the effective homology is the twisted
   Eilenberg-Zilber reduction followed by the tensor product of the
   effective homologies, perturbed by the twisting.  Precondition: tau
   is trivial on 1-simplices (tau of an edge is the unit, as when G has
   one vertex); otherwise the perturbation of the tensor product lowers
   the left degree by one only, and left_degree_bound is not a bound.
   Kenzo: fibration-total-efhm (left-serre-efhm, right-serre-efhm) *)
let fibration_total_space (t : twisting_operator) (sb : space) (sg : space)
  : space =
  let (Space (_, eb)) = sb and (Space (_, eg)) = sg in
  let (Efhm (e1, b1)) = eb and (Efhm (e2, b2)) = eg in
  let total = twisted_product t in
  let name = simplicial_set_name total in
  let cbcg =
    tensor_product (name ^ "-untwisted") (efhm_complex eb) (efhm_complex eg)
  in
  let (brown, Pert (delta, _)) = twisted_eilenberg_zilber t cbcg in
  let ebeg = effective_tensor_product (name ^ "-effective") b1 b2 in
  let tensor =
    tensor_equivalences name cbcg (effective_complex ebeg) e1 e2 in
  let perturbed =
    perturb_equivalence_with_left tensor
      (Pert (delta, left_degree_bound)) (reduction_bottom brown)
      left_degree_bound left_degree_bound name in
  let right = equivalence_right perturbed in
  Space (total,
         reduction_then_efhm name brown
           (Efhm (perturbed, effective_chain_complex right (basis ebeg))))
