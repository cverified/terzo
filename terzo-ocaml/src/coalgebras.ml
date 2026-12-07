(* Coalgebras, and the coalgebra of the chains of a simplicial set
   (the Alexander-Whitney diagonal).  Kenzo: coalgebras.lisp,
   simplicial-sets.lisp (face-dgnl). *)

open Datatypes
open Combinations
open Chain_complexes
open Tensor_products
open Simplicial_sets
open Cartesian_products

(* Clgb (c, delta) is a coalgebra: a chain complex c with a coproduct
   delta : C -> C (x) C of degree 0.  Invariants (proof obligations):
   delta is a chain map and coassociative.  (The counit, given by the
   base point for the chains of a reduced simplicial set, is not used:
   the cobar construction needs only the coproduct.)  Kenzo: coalgebra,
   with its cprd slot *)
type coalgebra = Clgb of chain_complex * linear_map

(* the chain complex of a coalgebra *)
let coalgebra_complex (Clgb (c, _)) : chain_complex = c

(* the coproduct of a coalgebra *)
let coproduct (Clgb (_, delta)) : linear_map = delta

(* the Alexander-Whitney diagonal C X -> C X (x) C X of the given chain
   complex of X: x -> sum_p (front p-face of x) (x) (back (n-p)-face of
   x), degenerate faces omitted.  Kenzo: face-dgnl *)
let simplicial_coalgebra (x : simplicial_set) (c : chain_complex)
  : coalgebra =
  let cc = tensor_product (complex_name c ^ " (x) " ^ complex_name c) c c in
  Clgb (c,
        map_on_generators c cc 0 (fun n g ->
            match g with
            | Gmsm s ->
              let a = abstract_simplex s in
              let fronts = front_faces x n a in
              let backs = List.rev (back_faces x n a) in
              (* fronts: dimensions n, ..., 0; backs: 0, ..., n; the
                 front of dimension n - k goes with the back of
                 dimension k *)
              combination_of_terms n
                (List.concat
                   (List.map2 (fun front back ->
                        match front, back with
                        | (p, Absm (Dgop [], u)), Absm (Dgop [], v) ->
                          [(1, Tnpr (Deg (p, Gmsm u), Deg (n - p, Gmsm v)))]
                        | _ -> [])
                       (List.mapi (fun k f -> (n - k, f)) fronts)
                       backs))
            | _ -> invalid_arg "simplicial_coalgebra: not a simplex"))
