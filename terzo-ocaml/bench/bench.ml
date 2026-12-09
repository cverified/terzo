(* Timing of computations, to compare with Lisp Kenzo.  Usage:
   bench <name> <first degree> <last degree>, with name one of the
   spaces below, which prints each homology group with the CPU time of
   its computation and the total CPU time so far; or bench pi <space>
   <k>, which prints the homotopy group pi_k with its CPU time. *)

open Homology
open Spaces
open Finite_simplicial_sets
open Loop_spaces
open Eilenberg_maclane_spaces
open Whitehead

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

let homotopy (name : string) (s : space) (k : int) : unit =
  let t0 = Sys.time () in
  let g = abelian_group_string (homotopy_group s k) in
  Printf.printf "pi_%d(%s) = %s  (%.2fs)\n%!" k name g (Sys.time () -. t0)

let () =
  match Sys.argv.(1) with
  | "pi" ->
    let k = int_of_string Sys.argv.(3) in
    (match Sys.argv.(2) with
     | "s2" -> homotopy "S2" (sphere 2) k
     | "s3" -> homotopy "S3" (sphere 3) k
     | "s4" -> homotopy "S4" (sphere 4) k
     | "m24" -> homotopy "M(Z/2,4)" (moore 2 4) k
     | other -> invalid_arg ("bench: unknown space " ^ other))
  | _ ->
  let name = Sys.argv.(1) in
  let first = int_of_string Sys.argv.(2)
  and last = int_of_string Sys.argv.(3) in
  let s = space name in
  let t0 = Sys.time () in
  List.iter (fun n ->
      let t = Sys.time () in
      let g = abelian_group_string (space_homology s n) in
      let t' = Sys.time () in
      Printf.printf "%s H_%d = %s  (%.2fs, total %.2fs)\n%!" name n g
        (t' -. t) (t' -. t0))
    (List.init (last - first + 1) (fun k -> first + k))
