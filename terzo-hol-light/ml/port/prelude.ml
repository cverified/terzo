(* ========================================================================= *)
(* The functions of OCaml's library that the OCaml text of Terzo uses, with  *)
(* their OCaml meanings and indices in :int (rule 6 of section 2 of          *)
(* PLAN.md).  Where HOL Light has the function under another name, the HOL  *)
(* Light text uses that name directly:                                       *)
(*                                                                           *)
(*   List.map MAP, List.filter FILTER, List.exists EX, List.for_all ALL,     *)
(*   List.mem MEM, List.rev REVERSE, List.fold_right ITLIST, (@) APPEND,     *)
(*   (^) APPEND, snd SND, not ~, max int_max.                                *)
(*                                                                           *)
(* The other dotted names become list_init, list_nth, and so on.            *)
(* ========================================================================= *)

needs "Library/grouptheory.ml";;

type_invention_error := true;;
prioritize_int ();;

(* ------------------------------------------------------------------------- *)
(* A tool: a recursive definition whose termination comes from a measure.   *)
(* measured_definition names meas tm proves the equations tm of a function  *)
(* (an existential statement ?f. ...) with prove_general_recursive_function_  *)
(* exists, discharges its termination condition with the measure meas (a   *)
(* function to :num of the tuple of the arguments), and introduces the       *)
(* constants names.                                                          *)
(* ------------------------------------------------------------------------- *)

let measured_definition names meas tm =
  let th = prove_general_recursive_function_exists tm in
  let th' = itlist (fun h th ->
    PROVE_HYP (prove(h,
      EXISTS_TAC meas THEN REWRITE_TAC[WF_MEASURE] THEN
      REWRITE_TAC[MEASURE; FORALL_PAIR_THM] THEN
      REPEAT STRIP_TAC THEN
      RULE_ASSUM_TAC(REWRITE_RULE[MEASURE; FORALL_PAIR_THM; LENGTH]) THEN
      ASM_REWRITE_TAC[LENGTH] THEN ASM_ARITH_TAC)) th) (hyp th) th in
  new_specification names th';;

(* ------------------------------------------------------------------------- *)
(* Int.compare and String.compare.                                           *)
(* ------------------------------------------------------------------------- *)

(* Int.compare: -1, 0 or 1 *)
let int_compare = new_definition
  `int_compare (a:int) b =
     if a < b then -- &1 else if a = b then &0 else &1`;;

(* the code of a character, 0 to 255: the first argument of ASCII is the
   most significant bit, as in mk_char of lists.ml *)
let char_code = new_recursive_definition char_RECURSION
  `char_code (ASCII b7 b6 b5 b4 b3 b2 b1 b0) =
     (if b7 then &128 else &0) + (if b6 then &64 else &0) +
     (if b5 then &32 else &0) + (if b4 then &16 else &0) +
     (if b3 then &8 else &0) + (if b2 then &4 else &0) +
     (if b1 then &2 else &0) + (if b0 then &1 else &0):int`;;

(* String.compare: lexicographic on the codes of the characters, a proper
   prefix first; by recursion on the first string *)
let string_compare = new_recursive_definition list_RECURSION
  `(string_compare [] m =
      (if m = [] then &0 else -- &1)) /\
   (string_compare (CONS c l) m =
      (if m = [] then &1
       else let k = int_compare (char_code c) (char_code (HD m)) in
            if ~(k = &0) then k else string_compare l (TL m)))`;;

(* ------------------------------------------------------------------------- *)
(* Lists.                                                                    *)
(* ------------------------------------------------------------------------- *)

(* List.length *)
let list_length = new_definition
  `list_length (l:A list) = &(LENGTH l):int`;;

(* the list [f 0; ...; f (k - 1)] for a number k *)
let list_init_num = new_recursive_definition num_RECURSION
  `(list_init_num 0 (f:int->A) = []) /\
   (list_init_num (SUC k) f = APPEND (list_init_num k f) [f (&k)])`;;

(* List.init n f = [f 0; ...; f (n - 1)]; OCaml raises Invalid_argument
   for n < 0, here it is the empty list *)
let list_init = new_definition
  `list_init (n:int) (f:int->A) =
     if n < &0 then [] else list_init_num (num_of_int n) f`;;

(* List.nth l n, the element at position n; OCaml raises an exception
   outside the list, here it is EL of an arbitrary position *)
let list_nth = new_definition
  `list_nth (l:A list) (n:int) = EL (num_of_int n) l`;;

(* List.nth_opt *)
let list_nth_opt = new_definition
  `list_nth_opt (l:A list) (n:int) =
     if &0 <= n /\ n < &(LENGTH l) then SOME (EL (num_of_int n) l)
     else NONE`;;

(* List.filteri, with the index of the first element given *)
let list_filteri_from = new_recursive_definition list_RECURSION
  `(list_filteri_from (k:int) (p:int->A->bool) [] = []) /\
   (list_filteri_from k p (CONS x l) =
      if p k x then CONS x (list_filteri_from (k + &1) p l)
      else list_filteri_from (k + &1) p l)`;;

(* List.filteri: the elements whose index and value satisfy p *)
let list_filteri = new_definition
  `list_filteri (p:int->A->bool) l = list_filteri_from (&0) p l`;;

(* List.find_opt: the first element that satisfies p *)
let list_find_opt = new_recursive_definition list_RECURSION
  `(list_find_opt (p:A->bool) [] = NONE) /\
   (list_find_opt p (CONS x l) =
      if p x then SOME x else list_find_opt p l)`;;

(* List.filter_map *)
let list_filter_map = new_recursive_definition list_RECURSION
  `(list_filter_map (f:A->B option) [] = []) /\
   (list_filter_map f (CONS x l) =
      match f x with
        SOME y -> CONS y (list_filter_map f l)
      | NONE -> list_filter_map f l)`;;

(* List.concat_map *)
let list_concat_map = new_recursive_definition list_RECURSION
  `(list_concat_map (f:A->B list) [] = []) /\
   (list_concat_map f (CONS x l) = APPEND (f x) (list_concat_map f l))`;;

(* List.fold_left f a [x1; ...; xn] = f (... (f a x1) ...) xn *)
let list_fold_left = new_recursive_definition list_RECURSION
  `(list_fold_left (f:B->A->B) a [] = a) /\
   (list_fold_left f a (CONS x l) = list_fold_left f (f a x) l)`;;

(* List.rev_append l m = REVERSE l followed by m *)
let list_rev_append = new_definition
  `list_rev_append (l:A list) m = APPEND (REVERSE l) m`;;

(* List.rev_map f l = REVERSE (MAP f l) *)
let list_rev_map = new_definition
  `list_rev_map (f:A->B) l = REVERSE (MAP f l)`;;

(* the insertion of x into a list sorted by cmp, after the elements that
   compare equal to it *)
let insert_sorted = new_recursive_definition list_RECURSION
  `(insert_sorted (cmp:A->A->int) x [] = [x]) /\
   (insert_sorted cmp x (CONS y l) =
      if cmp x y < &0 then CONS x (CONS y l)
      else CONS y (insert_sorted cmp x l))`;;

(* List.stable_sort: a stable sort is determined by its specification
   (Remark "Sorting" of the blueprint), so it is insertion sort here *)
let list_stable_sort = new_definition
  `list_stable_sort (cmp:A->A->int) l =
     list_fold_left (\s x. insert_sorted cmp x s) [] l`;;

(* the list without an element that compares equal to the one before
   it *)
let remove_adjacent = new_recursive_definition list_RECURSION
  `(remove_adjacent (cmp:A->A->int) [] = []) /\
   (remove_adjacent cmp (CONS x l) =
      if ~(l = []) /\ cmp x (HD l) = &0 then remove_adjacent cmp l
      else CONS x (remove_adjacent cmp l))`;;

(* List.sort_uniq: sorted, and of the elements that compare equal only
   one *)
let list_sort_uniq = new_definition
  `list_sort_uniq (cmp:A->A->int) l =
     remove_adjacent cmp (list_stable_sort cmp l)`;;

(* ------------------------------------------------------------------------- *)
(* string_of_int.                                                            *)
(* ------------------------------------------------------------------------- *)

(* the decimal digits of a number, the empty string for 0 *)
let digits_of_num = define
  `digits_of_num n =
     if n = 0 then []
     else APPEND (digits_of_num (n DIV 10)) [EL (n MOD 10) "0123456789"]`;;

(* string_of_int: the decimal digits, with a minus sign *)
let string_of_int = new_definition
  `string_of_int (n:int) =
     if n = &0 then "0"
     else if n < &0 then APPEND "-" (digits_of_num (num_of_int (--n)))
     else digits_of_num (num_of_int n)`;;
