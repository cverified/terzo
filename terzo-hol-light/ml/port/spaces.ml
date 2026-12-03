(* ========================================================================= *)
(* Spaces: simplicial sets with effective homology                          *)
(* (terzo-ocaml/src/spaces.ml).  Constructions of algebraic topology take   *)
(* and return spaces: the constructive reading of "if X has effective        *)
(* homology, then so has F(X)".                                              *)
(* ========================================================================= *)

needs "port/reductions.ml";;
needs "port/simplicial_sets.ml";;

(* Space x efhm is the simplicial set x with the effective homology efhm
   of its normalized chain complex: the left complex of the equivalence
   of efhm is chains x, and its effective complex, like the chains, has
   no generators in negative degrees.  Kenzo: a simplicial set with its
   efhm slot *)
let space_INDUCT,space_RECURSION = define_type
  "space = Space simplicial_set effective_homology";;

(* the simplicial set of a space *)
let space_simplicial_set = new_recursive_definition space_RECURSION
  `space_simplicial_set (Space x e) = x`;;

(* the effective homology of a space *)
let space_efhm = new_recursive_definition space_RECURSION
  `space_efhm (Space x e) = e`;;

(* the normalized chain complex of a space, as it occurs in its
   effective homology *)
let space_chains = new_recursive_definition space_RECURSION
  `space_chains (Space x e) = efhm_complex e`;;

(* the n-th homology group of a space *)
let space_homology = new_recursive_definition space_RECURSION
  `space_homology (Space x e) n = efhm_homology e n`;;

(* the space of a simplicial set with a basis of non-degenerate simplices
   in each dimension (an effective simplicial set): the effective
   homology is the trivial equivalence *)
let effective_space = new_definition
  `effective_space x simplex_basis =
     Space x
       (effective_homology_of_effective (effective_chains x
         simplex_basis))`;;
