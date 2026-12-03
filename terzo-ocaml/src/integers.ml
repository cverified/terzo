(* Checked integer arithmetic.

   Coefficients are native OCaml integers, which wrap around silently on
   overflow.  All arithmetic on coefficients goes through the functions of
   this file, which raise [Overflow] instead.  In the proof assistants the
   integers are unbounded, and these functions are the ordinary
   operations; an [Overflow] corresponds to a failed computation. *)

(* raised when the exact result does not fit in a native integer *)
exception Overflow

(* a + b; overflow iff a and b have the same sign and the sum has the
   other sign *)
let add_int (a : int) (b : int) : int =
  let s = a + b in
  if (a >= 0) = (b >= 0) && (s >= 0) <> (a >= 0) then raise Overflow
  else s

(* -a; overflow only for min_int *)
let negate_int (a : int) : int =
  if a = min_int then raise Overflow else - a

(* a - b *)
let subtract_int (a : int) (b : int) : int = add_int a (negate_int b)

(* a * b; overflow iff a <> 0 and (p / a <> b, or a = -1 and
   b = min_int) *)
let multiply_int (a : int) (b : int) : int =
  let p = a * b in
  if a <> 0 && (p / a <> b || (a = -1 && b = min_int)) then raise Overflow
  else p

(* the quotient of a by b, rounded towards zero; b <> 0 is a
   precondition; overflow only for min_int / -1 *)
let quotient_int (a : int) (b : int) : int =
  if b = 0 then invalid_arg "quotient_int: division by zero"
  else if a = min_int && b = -1 then raise Overflow
  else a / b

(* the remainder of a by b, with the sign of a, so that
   a = quotient_int a b * b + remainder_int a b; b <> 0 *)
let remainder_int (a : int) (b : int) : int =
  if b = 0 then invalid_arg "remainder_int: division by zero"
  else if b = -1 then 0
  else a mod b

(* |a| *)
let absolute_int (a : int) : int = if a < 0 then negate_int a else a

(* the greatest common divisor, nonnegative; terminates because the
   absolute value of the second argument decreases *)
let rec gcd_int (a : int) (b : int) : int =
  if b = 0 then absolute_int a else gcd_int b (remainder_int a b)

(* (-1)^k *)
let sign_power (k : int) : int = if remainder_int k 2 = 0 then 1 else -1
