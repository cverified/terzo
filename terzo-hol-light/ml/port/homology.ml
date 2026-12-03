(* ========================================================================= *)
(* Homology groups of effective chain complexes                             *)
(* (terzo-ocaml/src/homology.ml).  abelian_group_string, which only prints, *)
(* is not ported.  Kenzo: homology-groups.lisp, chcm-mat and homology.       *)
(* ========================================================================= *)

needs "port/chain_complexes.ml";;
needs "port/matrices.ml";;

(* the positions in a sorted basis of the generators of a sorted term
   list, as a sparse row (position, coefficient); by recursion on the
   basis (called gens here: basis is a constant).  Every generator of the
   terms must occur in the basis (OCaml raises Invalid_argument
   otherwise; here the row ends there) *)
let terms_row = define
  `(terms_row [] (gens:generator list)
    (position:int) = []:(int#int)list) /\
   (terms_row (CONS (t:int#generator) terms) [] position = []) /\
   (terms_row (CONS (a,g) terms) (CONS h gens) position =
      let c = compare_generator g h in
      if c = &0 then CONS (position,
        a) (terms_row terms gens (position + &1))
      else if c > &0 then terms_row (CONS (a,
        g) terms) gens (position + &1)
      else [])`;;

(* the matrix of the differential C_n -> C_(n-1) of an effective complex,
   with a row for each generator of C_n (the transpose of the usual
   matrix, which has the same Smith normal form).  Kenzo: chcm-mat *)
let differential_matrix = new_definition
  `differential_matrix e n =
     let source = basis e n and target = basis e (n - &1) in
     let c = effective_complex e in
     Mtrx (list_length target)
          (MAP (\g. terms_row (combination_terms (differential c n g))
                      target (&0))
               source)`;;

(* the n-th homology group of an effective chain complex: the rank is
   dim C_n - rank d_n - rank d_(n+1), and the torsion is given by the
   diagonal of the Smith normal form of d_(n+1).  Kenzo: homology *)
let smith_homology_group = new_definition
  `smith_homology_group e n =
     let dimension = list_length (basis e n) in
     let rank_in = matrix_rank (differential_matrix e n) in
     let diagonal = diagonal_entries (differential_matrix e (n + &1)) in
     Ab (dimension - rank_in - list_length diagonal)
        (invariant_factors diagonal)`;;

(* the homology groups in degrees m to n *)
let smith_homology_groups = new_definition
  `smith_homology_groups e m n =
     list_init (int_max (&0) (n - m + &1))
               (\i. smith_homology_group e (m + i))`;;
