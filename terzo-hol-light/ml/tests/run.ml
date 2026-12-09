(* ========================================================================= *)
(* The tests by evaluation (blueprint, Remark "The guards of the             *)
(* correspondence"): every term of tests/expected.ml, written by the OCaml   *)
(* text, is evaluated in the logic, and the theorem |- tm = v must have the  *)
(* value that OCaml computed.  Prints one line per test and a total; fails   *)
(* if a test fails.                                                          *)
(* ========================================================================= *)

(* the library first, so that a session in which it is loaded can be
   saved and reused *)
needs "Library/grouptheory.ml";;
needs "tests/eval.ml";;
needs "tests/expected.ml";;

let terzo_run_tests () =
  let check (tm,v) =
    let ok =
      try rand (concl (terzo_eval tm)) = v with Failure _ -> false in
    Format.print_string ((if ok then "ok      " else "FAILED  ") ^
                         string_of_term tm);
    Format.print_newline ();
    ok in
  let results = map check terzo_expected in
  let failed = length (filter not results) in
  Format.print_string
    (Stdlib.string_of_int (length results) ^ " tests, " ^
     Stdlib.string_of_int failed ^ " failed");
  Format.print_newline ();
  if failed > 0 then failwith "terzo_run_tests";;

terzo_run_tests ();;
