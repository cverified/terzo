(* ========================================================================= *)
(* Combinations and their chains (blueprint: Definition "Terms and their    *)
(* chains", Lemmas "Valid term lists", "The operations on combinations",    *)
(* "Linear extension").                                                      *)
(* ========================================================================= *)

needs "proof/basics.ml";;

type_invention_error := true;;
prioritize_int ();;

(* the chain of a term list: the element of the free abelian group on the
   generators *)
let terms_chain = new_recursive_definition list_RECURSION
  `(terms_chain [] = frag_0) /\
   (terms_chain (CONS t l) =
      frag_add (frag_cmul (FST t) (frag_of (SND t:generator)))
               (terms_chain l))`;;

(* the chain of a combination *)
let chain_of = new_recursive_definition combination_RECURSION
  `chain_of (Cmbn n l) = terms_chain l`;;

(* a valid term list: generators strictly increasing, coefficients
   nonzero *)
let valid_terms = new_definition
  `valid_terms (l:(int#generator)list) <=>
     strictly_sorted_by compare_generator (MAP SND l) /\
     ALL (\t. ~(FST t = &0)) l`;;

(* a combination lies in C_n of the membership predicate m *)
let combination_in = new_recursive_definition combination_RECURSION
  `combination_in m n (Cmbn k l) <=>
     k = n /\ valid_terms l /\ (!a g. MEM (a,g) l ==> m n g)`;;

(* (a) the support and the coefficients of the chain of a valid term
   list *)
let VALID_TERMS_CHAIN = prove
 (`!l. valid_terms l
       ==> frag_support (terms_chain l) = set_of_list (MAP SND l) /\
           (!a g. MEM (a,g) l ==> dest_frag (terms_chain l) g = a) /\
           (!g. ~MEM g (MAP SND l) ==> dest_frag (terms_chain l) g = &0)`,
  HOLE_TAC);;

(* (b) a valid term list is determined by its chain *)
let VALID_TERMS_CHAIN_INJECTIVE = prove
 (`!l m. valid_terms l /\ valid_terms m /\ terms_chain l = terms_chain m
         ==> l = m`,
  HOLE_TAC);;

(* (c) the chain of a term list does not depend on the order, and is
   additive *)
let TERMS_CHAIN_PERMUTATION = prove
 (`!l m. list_permutation l m ==> terms_chain l = terms_chain m`,
  HOLE_TAC);;

let TERMS_CHAIN_APPEND = prove
 (`!l m. terms_chain (APPEND l m) = frag_add (terms_chain l) (terms_chain m)`,
  HOLE_TAC);;

(* the operations on combinations: each result lies in C_n, with the
   chain given (Lemma "The operations on combinations") *)
let COMBINATION_ZERO = prove
 (`!m n. combination_in m n (zero_combination n) /\
         chain_of (zero_combination n) = frag_0`,
  HOLE_TAC);;

let COMBINATION_GENERATOR = prove
 (`!m n g. m n g
           ==> combination_in m n (generator_combination n g) /\
               chain_of (generator_combination n g) = frag_of g`,
  HOLE_TAC);;

let COMBINATION_ADD = prove
 (`!m n x y. combination_in m n x /\ combination_in m n y
             ==> combination_in m n (add_combinations x y) /\
                 chain_of (add_combinations x y) =
                 frag_add (chain_of x) (chain_of y)`,
  HOLE_TAC);;

let COMBINATION_SCALE = prove
 (`!m n c x. combination_in m n x
             ==> combination_in m n (scale_combination c x) /\
                 chain_of (scale_combination c x) =
                 frag_cmul c (chain_of x)`,
  HOLE_TAC);;

let COMBINATION_NEGATE = prove
 (`!m n x. combination_in m n x
           ==> combination_in m n (negate_combination x) /\
               chain_of (negate_combination x) = frag_neg (chain_of x)`,
  HOLE_TAC);;

let COMBINATION_SUBTRACT = prove
 (`!m n x y. combination_in m n x /\ combination_in m n y
             ==> combination_in m n (subtract_combinations x y) /\
                 chain_of (subtract_combinations x y) =
                 frag_sub (chain_of x) (chain_of y)`,
  HOLE_TAC);;

(* normalize_terms gives a valid term list with the same chain *)
let NORMALIZE_TERMS = prove
 (`!l. valid_terms (normalize_terms l) /\
       terms_chain (normalize_terms l) = terms_chain l /\
       (!a g. MEM (a,g) (normalize_terms l) ==> ?b. MEM (b,g) l)`,
  HOLE_TAC);;

let COMBINATION_OF_TERMS = prove
 (`!m n l. (!a g. MEM (a,g) l ==> m n g)
           ==> combination_in m n (combination_of_terms n l) /\
               chain_of (combination_of_terms n l) = terms_chain l`,
  HOLE_TAC);;

let COMBINATION_SUM = prove
 (`!m n xs. ALL (combination_in m n) xs
            ==> combination_in m n (sum_combinations n xs) /\
                chain_of (sum_combinations n xs) =
                ITLIST (\x c. frag_add (chain_of x) c) xs frag_0`,
  HOLE_TAC);;

(* the coefficient of a generator, and the test for zero *)
let COMBINATION_COEFFICIENT = prove
 (`!m n x g. combination_in m n x
             ==> coefficient x g = dest_frag (chain_of x) g`,
  HOLE_TAC);;

let COMBINATION_IS_ZERO = prove
 (`!m n x. combination_in m n x
           ==> (combination_is_zero x <=> chain_of x = frag_0)`,
  HOLE_TAC);;

(* the generators of a combination in C_n are in C_n, and a combination
   in C_n of m is in C_n of a larger predicate *)
let COMBINATION_IN_MONO = prove
 (`!m m' n x. combination_in m n x /\ (!g. m n g ==> m' n g)
              ==> combination_in m' n x`,
  HOLE_TAC);;

let COMBINATION_DEGREE = prove
 (`!m n x. combination_in m n x ==> combination_degree x = n`,
  HOLE_TAC);;

(* the chain of a combination in C_n has support in C_n *)
let COMBINATION_SUPPORT = prove
 (`!m n x. combination_in m n x ==> frag_support (chain_of x) SUBSET m n`,
  HOLE_TAC);;

(* a chain with support in C_n is the chain of a combination in C_n *)
let CHAIN_OF_SURJECTIVE = prove
 (`!m n c. frag_support c SUBSET m n
           ==> ?x. combination_in m n x /\ chain_of x = c`,
  HOLE_TAC);;

(* Lemma "Linear extension" *)
let LINEAR_EXTENSION = prove
 (`!m m' k f n x.
     combination_in m n x /\
     (!g. m n g ==> combination_in m' (n + k) (f n g))
     ==> combination_in m' (n + k) (linear_extension k f x) /\
         chain_of (linear_extension k f x) =
         frag_extend (\g. chain_of (f n g)) (chain_of x)`,
  HOLE_TAC);;
