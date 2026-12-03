(* ========================================================================= *)
(* Integer arithmetic (terzo-ocaml/src/integers.ml).  The integers are those *)
(* of HOL, so there is no Overflow (rule 3); quotient_int and remainder_int  *)
(* truncate towards zero, as OCaml's / and mod do.                           *)
(* ========================================================================= *)

needs "port/prelude.ml";;

(* a + b *)
let add_int = new_definition
  `add_int (a:int) b = a + b`;;

(* -a *)
let negate_int = new_definition
  `negate_int (a:int) = --a`;;

(* a - b *)
let subtract_int = new_definition
  `subtract_int a b = add_int a (negate_int b)`;;

(* a * b *)
let multiply_int = new_definition
  `multiply_int (a:int) b = a * b`;;

(* the quotient of a by b, rounded towards zero; b <> 0 is a
   precondition (the value for b = 0 is 0) *)
let quotient_int = new_definition
  `quotient_int (a:int) b =
     if b = &0 then &0
     else if (a < &0) <=> (b < &0) then abs a div abs b
     else --(abs a div abs b)`;;

(* the remainder of a by b, with the sign of a, so that
   a = quotient_int a b * b + remainder_int a b; b <> 0 (the value for
   b = 0 is 0).  OCaml: if b = -1 then 0 else a mod b, where a mod b is
   a - (a / b) * b *)
let remainder_int = new_definition
  `remainder_int (a:int) b =
     if b = &0 then &0
     else if b = -- &1 then &0
     else a - quotient_int a b * b`;;

(* |a| *)
let absolute_int = new_definition
  `absolute_int (a:int) = if a < &0 then negate_int a else a`;;

(* the greatest common divisor, nonnegative; terminates because the
   absolute value of the second argument decreases *)
(* the greatest common divisor, nonnegative; terminates because the
   absolute value of the second argument decreases.  The recursion is a
   tail call, so the function exists without a termination proof; that
   it is the gcd is GCD_INT in proof/integers.ml *)
let gcd_int = new_specification ["gcd_int"]
  (prove_general_recursive_function_exists
    `?gcd_int. !a b. gcd_int a b =
       if b = &0 then absolute_int a
       else gcd_int b (remainder_int a b)`);;

(* (-1)^k *)
let sign_power = new_definition
  `sign_power k = if remainder_int k (&2) = &0 then &1 else -- &1`;;
