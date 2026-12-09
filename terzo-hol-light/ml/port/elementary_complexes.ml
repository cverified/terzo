(* ========================================================================= *)
(* Elementary chain complexes (terzo-ocaml/src/elementary_complexes.ml):    *)
(* the zero complex, the unit complex Z, and finite complexes given by      *)
(* tables of their generators and differentials.  Kenzo:                     *)
(* chcm-elementary-op.lisp, z-chcm.                                          *)
(* ========================================================================= *)

needs "port/chain_complexes.ml";;

(* the zero chain complex, without generators (the differential, which
   OCaml does not define, is the zero combination) *)
let zero_complex = new_definition
  `zero_complex =
     effective_chain_complex
       (chain_complex (\n g. F) (\n g. zero_combination (n - &1)))
       (\n. [])`;;

(* the unit complex Z: one generator Symbol "Z" in degree 0.  Kenzo:
   z-chcm *)
let unit_complex = new_definition
  `unit_complex =
     let member = \n g. n = &0 /\ (match g with Symbol s -> s = "Z"
                                             | _ -> F) in
     effective_chain_complex
       (chain_complex member (\n g. zero_combination (n - &1)))
       (\n. if n = &0 then [Symbol "Z"] else [])`;;

(* the differential given by a table: Symbol s of degree n goes to the
   combination of the terms (coefficient, t) of the entry (n, s, terms)
   of the table (Symbol t of degree n - 1), and to zero if the table has
   no entry (n, s); defined on symbols only (for a generator that is not
   a symbol, where OCaml raises Invalid_argument, the zero combination) *)
let symbolic_differential = new_definition
  `symbolic_differential
     (differential_table:(int#string#(int#string)list)list) n g =
     match g with
       Symbol s ->
         (match list_find_opt
                  (\(m,t,terms). m = n /\ compare_string s t = &0)
                  differential_table with
            SOME (m,t,terms) ->
              combination_of_terms (n - &1)
                (MAP (\(a,t). (a,Symbol t)) terms)
          | NONE -> zero_combination (n - &1))
     | _ -> zero_combination (n - &1)`;;

(* whether a basis table and a differential table give a chain complex:
   no two entries of either table are about the same generator, the
   entries of the differential table are about generators of the basis
   table and their terms are generators of the basis table of one degree
   less, and d o d = 0 on the generators of the basis table *)
let valid_symbolic_tables = new_definition
  `valid_symbolic_tables (basis_table:(int#string)list)
     (differential_table:(int#string#(int#string)list)list) <=>
     let in_basis = \n s.
       EX (\(m,t). m = n /\ compare_string s t = &0) basis_table in
     for_all_pairs
       (\(m,s) (n,t). ~(m = n /\ compare_string s t = &0))
       basis_table /\
     for_all_pairs
       (\(m,s,u) (n,t,v). ~(m = n /\ compare_string s t = &0))
       differential_table /\
     ALL (\(n,s,terms). in_basis n s /\
                        ALL (\(a,t). in_basis (n - &1) t) terms)
       differential_table /\
     ALL (\(n,s).
            combination_is_zero
              (linear_extension (-- &1)
                 (symbolic_differential differential_table)
                 (symbolic_differential differential_table n
                    (Symbol s))))
       basis_table`;;

(* the finite chain complex with generators Symbol s for (n, s) in the
   basis table, and the differential of the differential table
   (symbolic_differential); generators that are not in the differential
   table are cycles.  The tables must be valid (valid_symbolic_tables;
   where they are not, OCaml raises Invalid_argument, and here the
   complex is the same expression) *)
let symbolic_complex = new_definition
  `symbolic_complex (basis_table:(int#string)list)
     (differential_table:(int#string#(int#string)list)list) =
     let member = \n g.
       match g with
         Symbol s ->
           EX (\(m,t). m = n /\ compare_string s t = &0) basis_table
       | _ -> F in
     effective_chain_complex
       (chain_complex member (symbolic_differential differential_table))
       (\n. list_filter_map
              (\(m,s). if m = n then SOME (Symbol s) else NONE)
              basis_table)`;;
