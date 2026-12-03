(* ========================================================================= *)
(* The integers, the canonical orders and sorting (blueprint: Lemma         *)
(* "Division", Lemma "The canonical orders are total orders", Remark        *)
(* "Sorting").                                                               *)
(* ========================================================================= *)

needs "port/simplicial_complexes.ml";;

type_invention_error := true;;
prioritize_int ();;

(* ------------------------------------------------------------------------- *)
(* Division (Lemma "Division").                                              *)
(* ------------------------------------------------------------------------- *)

(* truncated division: a = q b + r, |r| < |b|, r = 0 or r has the sign
   of a *)
let QUOTIENT_REMAINDER_INT = prove
 (`!a b. ~(b = &0)
         ==> a = quotient_int a b * b + remainder_int a b /\
             abs (remainder_int a b) < abs b /\
             (remainder_int a b = &0 \/
              (&0 < a <=> &0 < remainder_int a b))`,
  HOLE_TAC);;

(* gcd_int a b is a nonnegative greatest common divisor, zero only for
   a = b = 0 *)
let GCD_INT = prove
 (`!a b. &0 <= gcd_int a b /\
         gcd_int a b divides a /\ gcd_int a b divides b /\
         (!d. d divides a /\ d divides b ==> d divides gcd_int a b) /\
         (gcd_int a b = &0 <=> a = &0 /\ b = &0)`,
  HOLE_TAC);;

(* sign_power k is (-1)^k *)
let SIGN_POWER = prove
 (`!k. &0 <= k ==> sign_power k = (-- &1) pow (num_of_int k)`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Comparisons and sorted lists.                                             *)
(* ------------------------------------------------------------------------- *)

(* a comparison that is a total order: zero exactly on equal arguments,
   antisymmetric in sign, and transitive *)
let total_order_by = new_definition
  `total_order_by (cmp:A->A->int) <=>
     (!x y. cmp x y = &0 <=> x = y) /\
     (!x y. cmp x y < &0 <=> cmp y x > &0) /\
     (!x y z. cmp x y < &0 /\ cmp y z < &0 ==> cmp x z < &0)`;;

(* a comparison that is a total preorder: antisymmetric in sign, and
   "at most" (cmp x y <= 0) is transitive *)
let total_preorder_by = new_definition
  `total_preorder_by (cmp:A->A->int) <=>
     (!x y. cmp x y < &0 <=> cmp y x > &0) /\
     (!x y z. cmp x y <= &0 /\ cmp y z <= &0 ==> cmp x z <= &0)`;;

(* a list is sorted by cmp: consecutive elements are in order *)
let sorted_by = new_definition
  `sorted_by (cmp:A->A->int) l <=>
     !i. i + 1 < LENGTH l ==> cmp (EL i l) (EL (i + 1) l) <= &0`;;

(* a list is strictly increasing for cmp *)
let strictly_sorted_by = new_definition
  `strictly_sorted_by (cmp:A->A->int) l <=>
     !i. i + 1 < LENGTH l ==> cmp (EL i l) (EL (i + 1) l) < &0`;;

(* two lists are permutations of each other: every element occurs
   equally often *)
let list_permutation = new_definition
  `list_permutation (l:A list) m <=>
     !x. LENGTH (FILTER (\y. y = x) l) = LENGTH (FILTER (\y. y = x) m)`;;

(* a total order is a total preorder *)
let TOTAL_ORDER_IMP_PREORDER = prove
 (`!cmp:A->A->int. total_order_by cmp ==> total_preorder_by cmp`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* The canonical orders are total orders (Lemma "The canonical orders").     *)
(* ------------------------------------------------------------------------- *)

let TOTAL_ORDER_COMPARE_INT = prove
 (`total_order_by compare_int`,
  HOLE_TAC);;

let TOTAL_ORDER_COMPARE_STRING = prove
 (`total_order_by compare_string`,
  HOLE_TAC);;

(* the lexicographic extension of a total order is one *)
let TOTAL_ORDER_COMPARE_LIST = prove
 (`!cmp:A->A->int. total_order_by cmp ==> total_order_by (compare_list cmp)`,
  HOLE_TAC);;

(* the lexicographic order of pairs of total orders is one *)
let TOTAL_ORDER_COMPARE_PAIR = prove
 (`!(cmp1:A->A->int) (cmp2:B->B->int).
     total_order_by cmp1 /\ total_order_by cmp2
     ==> total_order_by (compare_pair cmp1 cmp2)`,
  HOLE_TAC);;

let TOTAL_ORDER_COMPARE_DEGENERACY = prove
 (`total_order_by compare_degeneracy`,
  HOLE_TAC);;

(* simplices and abstract simplices, by the mutual induction *)
let TOTAL_ORDER_COMPARE_SIMPLEX = prove
 (`total_order_by compare_simplex /\
   total_order_by compare_abstract_simplex`,
  HOLE_TAC);;

(* generators and graded generators, by the mutual induction *)
let TOTAL_ORDER_COMPARE_GENERATOR = prove
 (`total_order_by compare_generator /\
   total_order_by compare_graded_generator`,
  HOLE_TAC);;

let TOTAL_ORDER_COMPARE_COMBINATION = prove
 (`total_order_by compare_combination`,
  HOLE_TAC);;

(* the equalities of order.ml are equality *)
let EQUAL_DATA = prove
 (`(!x y. equal_simplex x y <=> x = y) /\
   (!x y. equal_abstract_simplex x y <=> x = y) /\
   (!d e. equal_degeneracy d e <=> d = e) /\
   (!g h. equal_generator g h <=> g = h) /\
   (!a b. equal_combination a b <=> a = b) /\
   (!a b. equal_abelian_group a b <=> a = b)`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Sorting (Remark "Sorting").                                               *)
(* ------------------------------------------------------------------------- *)

(* the stable sort is a permutation, and sorted for a total preorder *)
let LIST_STABLE_SORT = prove
 (`!(cmp:A->A->int) l.
     list_permutation (list_stable_sort cmp l) l /\
     (total_preorder_by cmp ==> sorted_by cmp (list_stable_sort cmp l))`,
  HOLE_TAC);;

(* sort_uniq for a total order: the strictly increasing list of the
   elements *)
let LIST_SORT_UNIQ = prove
 (`!(cmp:A->A->int) l.
     total_order_by cmp
     ==> strictly_sorted_by cmp (list_sort_uniq cmp l) /\
         (!x. MEM x (list_sort_uniq cmp l) <=> MEM x l)`,
  HOLE_TAC);;

(* a strictly sorted list for a total order is determined by its
   elements *)
let STRICTLY_SORTED_UNIQUE = prove
 (`!(cmp:A->A->int) l m.
     total_order_by cmp /\ strictly_sorted_by cmp l /\
     strictly_sorted_by cmp m /\ (!x. MEM x l <=> MEM x m)
     ==> l = m`,
  HOLE_TAC);;
