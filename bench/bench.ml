(* Timing of computations, to compare with Lisp Kenzo.  Usage:
   bench <name> <first degree> <last degree>, with name one of the
   spaces below. *)

open Homology
open Spaces
open Finite_simplicial_sets
open Loop_spaces
open Eilenberg_maclane_spaces

let space (name : string) : space =
  match name with
  | "omega-s3" -> loop_space (sphere 3)
  | "omega2-s3" -> loop_space (loop_space (sphere 3))
  | "kz2" -> eilenberg_maclane_space 0 2
  | "kz3" -> eilenberg_maclane_space 0 3
  | "kz4" -> eilenberg_maclane_space 0 4
  | "kz2-2" -> eilenberg_maclane_space 2 2
  | "kz2-3" -> eilenberg_maclane_space 2 3
  | "kz2-4" -> eilenberg_maclane_space 2 4
  | _ -> invalid_arg ("bench: unknown space " ^ name)

let () =
  let name = Sys.argv.(1) in
  let first = int_of_string Sys.argv.(2)
  and last = int_of_string Sys.argv.(3) in
  let s = space name in
  let t0 = Sys.time () in
  List.iter (fun n ->
      Printf.printf "%s H_%d = %s  (%.2fs)\n%!" name n
        (abelian_group_string (space_homology s n)) (Sys.time () -. t0))
    (List.init (last - first + 1) (fun k -> first + k))
