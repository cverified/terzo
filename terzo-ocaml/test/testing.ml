(* A minimal test harness: a test is a name and a boolean; a test suite
   prints the failures and exits with status 1 if there is any. *)

(* the result of a test *)
type test = Test of string * bool

(* the test with the given name and outcome *)
let check (name : string) (outcome : bool) : test = Test (name, outcome)

(* a test whose evaluation may raise an exception, which counts as a
   failure *)
let check_raises_not (name : string) (f : unit -> bool) : test =
  Test (name, (try f () with e -> (print_endline (Printexc.to_string e);
                                   false)))

(* a test that f raises some exception *)
let check_raises (name : string) (f : unit -> 'a) : test =
  Test (name, (try ignore (f ()); false with _ -> true))

(* run a suite: print the failures and a summary, and exit with status 1
   on failure *)
let run_suite (suite : string) (tests : test list) : unit =
  let failures =
    List.filter_map (fun (Test (n, ok)) -> if ok then None else Some n) tests
  in
  List.iter (fun n -> Printf.printf "FAIL  %s: %s\n" suite n) failures;
  Printf.printf "%s: %d tests, %d failures\n%!" suite (List.length tests)
    (List.length failures);
  if failures <> [] then exit 1

(* the time taken by f (), in seconds, with its result *)
let timed (f : unit -> 'a) : 'a * float =
  let t = Sys.time () in
  let v = f () in
  (v, Sys.time () -. t)
