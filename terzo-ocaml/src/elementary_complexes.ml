(* Elementary chain complexes: the zero complex, the unit complex Z, and
   finite complexes given by tables of their generators and
   differentials.  Kenzo: chcm-elementary-op.lisp, z-chcm. *)

open Datatypes
open Order
open Combinations
open Chain_complexes

(* the zero chain complex, without generators *)
let zero_complex : effective_chain_complex =
  effective_chain_complex
    (chain_complex "Zero" (fun _ _ -> false)
       (fun n _ -> invalid_arg ("zero complex: no generator in degree "
                                ^ string_of_int n)))
    (fun _ -> [])

(* the unit complex Z: one generator Symbol "Z" in degree 0.  Kenzo:
   z-chcm *)
let unit_complex : effective_chain_complex =
  let member n g =
    n = 0 && (match g with Symbol "Z" -> true | _ -> false) in
  effective_chain_complex
    (chain_complex "Z" member (fun n _ -> zero_combination (n - 1)))
    (fun n -> if n = 0 then [Symbol "Z"] else [])

(* the differential given by a table: Symbol s of degree n goes to the
   combination of the terms (coefficient, t) of the entry (n, s, terms)
   of the table (Symbol t of degree n - 1), and to zero if the table has
   no entry (n, s); defined on symbols only *)
let symbolic_differential
    (differential_table : (int * string * (int * string) list) list)
    (n : int) (g : generator) : combination =
  match g with
  | Symbol s ->
    (match
       List.find_opt (fun (m, t, _) -> m = n && compare_string s t = 0)
         differential_table
     with
     | Some (_, _, terms) ->
       combination_of_terms (n - 1)
         (List.map (fun (a, t) -> (a, Symbol t)) terms)
     | None -> zero_combination (n - 1))
  | Gmsm _ | Tnpr _ | Con0 _ | Con1 _ | Bcnb _ | Bcnc _ | Bcnd _ | Abar _
  | Allp _ -> invalid_arg "symbolic_differential: not a symbol"

(* whether a basis table and a differential table give a chain complex:
   no two entries of either table are about the same generator, the
   entries of the differential table are about generators of the basis
   table and their terms are generators of the basis table of one degree
   less, and d o d = 0 on the generators of the basis table *)
let valid_symbolic_tables (basis_table : (int * string) list)
    (differential_table : (int * string * (int * string) list) list)
  : bool =
  let in_basis n s =
    List.exists (fun (m, t) -> m = n && compare_string s t = 0)
      basis_table in
  for_all_pairs
    (fun (m, s) (n, t) -> not (m = n && compare_string s t = 0))
    basis_table
  && for_all_pairs
       (fun (m, s, _) (n, t, _) -> not (m = n && compare_string s t = 0))
       differential_table
  && List.for_all
       (fun (n, s, terms) ->
         in_basis n s && List.for_all (fun (_, t) -> in_basis (n - 1) t) terms)
       differential_table
  && List.for_all
       (fun (n, s) ->
         combination_is_zero
           (linear_extension (-1) (symbolic_differential differential_table)
              (symbolic_differential differential_table n (Symbol s))))
       basis_table

(* the finite chain complex with generators Symbol s for (n, s) in the
   basis table, and the differential of the differential table
   (symbolic_differential); generators that are not in the differential
   table are cycles.  The tables must be valid (valid_symbolic_tables) *)
let symbolic_complex (name : string) (basis_table : (int * string) list)
    (differential_table : (int * string * (int * string) list) list)
  : effective_chain_complex =
  if not (valid_symbolic_tables basis_table differential_table) then
    invalid_arg "symbolic_complex: the tables are not valid"
  else
    let member n g =
      match g with
      | Symbol s ->
        List.exists (fun (m, t) -> m = n && compare_string s t = 0)
          basis_table
      | Gmsm _ | Tnpr _ | Con0 _ | Con1 _ | Bcnb _ | Bcnc _ | Bcnd _
      | Abar _ | Allp _ -> false in
    effective_chain_complex
      (chain_complex name member (symbolic_differential differential_table))
      (fun n ->
        List.filter_map
          (fun (m, s) -> if m = n then Some (Symbol s) else None)
          basis_table)
