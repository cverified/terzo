(* Homology groups of effective chain complexes.  Kenzo:
   homology-groups.lisp, chcm-mat and homology. *)

open Datatypes
open Order
open Chain_complexes
open Matrices

(* the positions in a sorted basis of the generators of a sorted term
   list, as a sparse row (position, coefficient); by recursion on the
   basis.  Every generator of the terms must occur in the basis. *)
let rec terms_row (terms : (int * generator) list) (basis : generator list)
    (position : int) : (int * int) list =
  match terms, basis with
  | [], _ -> []
  | _ :: _, [] -> invalid_arg "terms_row: generator not in the basis"
  | (a, g) :: terms', h :: basis' ->
    let c = compare_generator g h in
    if c = 0 then (position, a) :: terms_row terms' basis' (position + 1)
    else if c > 0 then terms_row terms basis' (position + 1)
    else invalid_arg "terms_row: generator not in the basis"

(* the matrix of the differential C_n -> C_(n-1) of an effective complex,
   with a row for each generator of C_n (the transpose of the usual
   matrix, which has the same Smith normal form).  Kenzo: chcm-mat *)
let differential_matrix (e : effective_chain_complex) (n : int) : matrix =
  let source = basis e n and target = basis e (n - 1) in
  let c = effective_complex e in
  Mtrx (List.length target,
        List.map
          (fun g ->
            let (Cmbn (_, terms)) = differential c n g in
            terms_row terms target 0)
          source)

(* the n-th homology group of an effective chain complex: the rank is
   dim C_n - rank d_n - rank d_(n+1), and the torsion is given by the
   diagonal of the Smith normal form of d_(n+1).  Kenzo: homology *)
let smith_homology_group (e : effective_chain_complex) (n : int)
  : abelian_group =
  let dimension = List.length (basis e n) in
  let rank_in = matrix_rank (differential_matrix e n) in
  let diagonal = diagonal_entries (differential_matrix e (n + 1)) in
  Ab (dimension - rank_in - List.length diagonal,
      invariant_factors diagonal)

(* the homology groups in degrees m to n *)
let smith_homology_groups (e : effective_chain_complex) (m : int) (n : int)
  : abelian_group list =
  List.init (max 0 (n - m + 1)) (fun i -> smith_homology_group e (m + i))

(* the abelian group as a readable string, such as "Z + Z/2 + Z/12" *)
let abelian_group_string (Ab (r, torsion)) : string =
  let parts =
    List.init r (fun _ -> "Z")
    @ List.map (fun t -> "Z/" ^ string_of_int t) torsion in
  match parts with [] -> "0" | _ :: _ -> String.concat " + " parts
