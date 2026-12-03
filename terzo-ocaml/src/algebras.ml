(* Algebras, and the algebra of the chains of a simplicial group (the
   Eilenberg-MacLane map followed by the group law).  Kenzo:
   algebras.lisp, simplicial-groups.lisp (smgr-aprd). *)

open Datatypes
open Combinations
open Chain_complexes
open Tensor_products
open Simplicial_sets
open Simplicial_groups

(* Algb (a, mu) is an algebra: a chain complex a with a product
   mu : A (x) A -> A of degree 0.  Invariants (proof obligations): mu is
   a chain map and associative, with the base point as unit.  Kenzo:
   algebra, with its aprd slot *)
type algebra = Algb of chain_complex * linear_map

(* the chain complex of an algebra *)
let algebra_complex (Algb (a, _)) : chain_complex = a

(* the product of an algebra *)
let algebra_product (Algb (_, mu)) : linear_map = mu

(* the algebra of the given chain complex of a simplicial group G: the
   product of x (x) y is the sum over the shuffles of
   sign(S, T) (s_T x) . (s_S y), the degenerate products omitted.
   Kenzo: smgr-aprd (cmps grml eml) *)
let simplicial_group_algebra (g : simplicial_group) (c : chain_complex)
  : algebra =
  let cc = tensor_product (complex_name c ^ " (x) " ^ complex_name c) c c in
  Algb (c,
        map_on_generators cc c 0 (fun n t ->
            match t with
            | Tnpr (Deg (_, Gmsm u), Deg (q, Gmsm v)) ->
              sum_combinations n
                (List.map (fun tt ->
                     let s = complement_indices n tt in
                     scale_combination (shuffle_sign s tt)
                       (abstract_chain n
                          (simplicial_product g n (Absm (Dgop tt, u))
                             (Absm (Dgop s, v)))))
                    (subsets_of_size n q))
            | _ -> invalid_arg "simplicial_group_algebra: not a tensor"))
