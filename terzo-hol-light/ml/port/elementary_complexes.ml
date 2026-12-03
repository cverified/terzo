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

(* the finite chain complex with generators Symbol s for (n, s) in the
   basis table, and differential of Symbol s of degree n given by the
   terms (coefficient, t) of the differential table (Symbol t of degree
   n - 1); generators that are not in the differential table are cycles.
   Invariant (not checked here): d o d = 0.  The differential of a
   generator that is not a symbol is the zero combination (OCaml raises
   Invalid_argument) *)
let symbolic_complex = new_definition
  `symbolic_complex (basis_table:(int#string)list)
     (differential_table:(int#string#(int#string)list)list) =
     let member = \n g.
       match g with
         Symbol s ->
           EX (\(m,t). m = n /\ compare_string s t = &0) basis_table
       | _ -> F in
     let d = \n g.
       match g with
         Symbol s ->
           (match list_find_opt
                    (\(m,t,terms). m = n /\ compare_string s t = &0)
                    differential_table with
              SOME (m,t,terms) ->
                combination_of_terms (n - &1)
                  (MAP (\(a,t). (a,Symbol t)) terms)
            | NONE -> zero_combination (n - &1))
       | _ -> zero_combination (n - &1) in
     effective_chain_complex (chain_complex member d)
       (\n. list_filter_map
              (\(m,s). if m = n then SOME (Symbol s) else NONE)
              basis_table)`;;
