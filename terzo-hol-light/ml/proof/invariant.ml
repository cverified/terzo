(* ========================================================================= *)
(* Invariant factors and the cancellation of free factors (blueprint:       *)
(* Lemmas "Two cyclic groups", "invariant_factors", "Cancellation of free   *)
(* factors").                                                                *)
(* ========================================================================= *)

needs "proof/smith.ml";;

type_invention_error := true;;
prioritize_int ();;

(* a chain of invariant factors: 1 < t1 | t2 | ... *)
let divisor_chain = new_definition
  `divisor_chain ts <=>
     ALL (\t. &1 < t) ts /\
     !i. i + 1 < LENGTH ts ==> EL i ts divides EL (i + 1) ts`;;

(* lcm_int is the least common multiple *)
let LCM_INT = prove
 (`!d t. &1 <= d /\ &1 <= t
         ==> &1 <= lcm_int d t /\ lcm_int d t * gcd_int d t = d * t`,
  HOLE_TAC);;

(* Z/d x Z/t is Z/gcd x Z/lcm *)
let TWO_CYCLIC_GROUPS = prove
 (`!d t. &1 <= d /\ &1 <= t
         ==> prod_group (integer_mod_group (num_of_int d))
                        (integer_mod_group (num_of_int t))
             isomorphic_group
             prod_group (integer_mod_group (num_of_int (gcd_int d t)))
                        (integer_mod_group (num_of_int (lcm_int d t)))`,
  HOLE_TAC);;

(* inserting one factor into a chain *)
let INSERT_INVARIANT_FACTOR = prove
 (`!d ts. &1 <= d /\ divisor_chain ts
          ==> divisor_chain (insert_invariant_factor d ts) /\
              cyclic_product (insert_invariant_factor d ts)
              isomorphic_group
              prod_group (integer_mod_group (num_of_int d))
                         (cyclic_product ts)`,
  HOLE_TAC);;

(* Lemma "invariant_factors" *)
let INVARIANT_FACTORS = prove
 (`!l. ALL (\d. &1 <= d) l
       ==> divisor_chain (invariant_factors l) /\
           cyclic_product (invariant_factors l) isomorphic_group
           cyclic_product l`,
  HOLE_TAC);;

(* Lemma "Cancellation of free factors" *)
let CANCEL_FREE_FACTORS = prove
 (`!(A:A group) (U:B group) a b.
     abelian_group A /\ finitely_generated_group A /\
     abelian_group U /\ FINITE (group_carrier U) /\
     prod_group A (free_power a) isomorphic_group
     prod_group U (free_power b)
     ==> a <= b /\ A isomorphic_group prod_group U (free_power (b - a))`,
  HOLE_TAC);;
