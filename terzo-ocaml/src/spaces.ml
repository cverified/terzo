(* Spaces: simplicial sets with effective homology.  Constructions of
   algebraic topology take and return spaces: the constructive reading
   of "if X has effective homology, then so has F(X)". *)

open Datatypes
open Chain_complexes
open Reductions
open Simplicial_sets

(* Space (x, efhm) is the simplicial set x with the effective homology
   efhm of its normalized chain complex: the left complex of the
   equivalence of efhm is chains x (built once, and shared), and its
   effective complex, like the chains, has no generators in negative
   degrees.  Kenzo: a simplicial set with its efhm slot. *)
type space = Space of simplicial_set * effective_homology

(* the simplicial set of a space *)
let space_simplicial_set (Space (x, _)) : simplicial_set = x

(* the effective homology of a space *)
let space_efhm (Space (_, e)) : effective_homology = e

(* the normalized chain complex of a space, as it occurs in its
   effective homology *)
let space_chains (Space (_, e)) : chain_complex =
  efhm_complex e

(* the n-th homology group of a space *)
let space_homology (Space (_, e)) (n : int) : abelian_group =
  efhm_homology e n

(* the space of a simplicial set with a basis of non-degenerate simplices
   in each dimension (an effective simplicial set): the effective
   homology is the trivial equivalence *)
let effective_space (x : simplicial_set) (simplex_basis : int -> simplex list)
  : space =
  Space (x,
         effective_homology_of_effective (effective_chains x simplex_basis))
