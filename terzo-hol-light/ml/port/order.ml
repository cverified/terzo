(* ========================================================================= *)
(* The canonical orders of the data (terzo-ocaml/src/order.ml), defined by   *)
(* structural recursion: constructors in the order of the type definition,  *)
(* then the arguments lexicographically, with integers by value, strings as  *)
(* by String.compare, and lists lexicographically with a proper prefix       *)
(* first.  A comparison returns a negative number, zero or a positive        *)
(* number.  These orders are total, and equality of data is "compares to     *)
(* zero".                                                                    *)
(*                                                                           *)
(* The recursion of compare_simplex and compare_generator goes through       *)
(* compare_list, a higher-order function, which new_recursive_definition    *)
(* does not accept.  So they are defined with auxiliary functions on the    *)
(* nested lists (the ones of simplex_RECURSION and generator_RECURSION),     *)
(* and the equations of the OCaml text are the theorems COMPARE_SIMPLEX and  *)
(* COMPARE_GENERATOR at the end of this file.                                *)
(* ========================================================================= *)

needs "port/datatypes.ml";;

(* the order of the integers *)
let compare_int = new_definition
  `compare_int (a:int) b = int_compare a b`;;

(* the order of the strings *)
let compare_string = new_definition
  `compare_string (a:string) b = string_compare a b`;;

(* lexicographic extension of an order to lists, a proper prefix first;
   by recursion on the first list (the clauses of the OCaml text are
   COMPARE_LIST below) *)
let compare_list_def = new_recursive_definition list_RECURSION
  `(compare_list (cmp:A->A->int) [] m =
      (if m = [] then &0 else -- &1)) /\
   (compare_list cmp (CONS x l) m =
      (if m = [] then &1
       else let c = cmp x (HD m) in
            if ~(c = &0) then c else compare_list cmp l (TL m)))`;;

(* the clauses of compare_list as in the OCaml text *)
let COMPARE_LIST = prove
 (`(!cmp:A->A->int. compare_list cmp [] [] = &0) /\
   (!cmp y m:A list. compare_list cmp [] (CONS y m) = -- &1) /\
   (!cmp x l:A list. compare_list cmp (CONS x l) [] = &1) /\
   (!cmp x l y m:A list.
      compare_list cmp (CONS x l) (CONS y m) =
      let c = cmp x y in if ~(c = &0) then c else
        compare_list cmp l m)`,
  REWRITE_TAC[compare_list_def; NOT_CONS_NIL; HD; TL]);;

(* lexicographic order of pairs *)
let compare_pair = new_definition
  `compare_pair (cmp1:A->A->int) (cmp2:B->B->int) (x1,y1) (x2,y2) =
     let c = cmp1 x1 x2 in if ~(c = &0) then c else cmp2 y1 y2`;;

(* the order of degeneracy operators: on the decreasing index lists this
   is the numeric order of Kenzo's bit masks *)
let compare_degeneracy = new_recursive_definition degeneracy_RECURSION
  `compare_degeneracy (Dgop l) d =
     compare_list compare_int l (match d with Dgop m -> m)`;;

(* the position of a constructor of simplex in the type definition *)
let simplex_constructor_index = new_recursive_definition
  simplex_RECURSION
  `(simplex_constructor_index (Cell s) = &0) /\
   (simplex_constructor_index (Vertices l) = &1) /\
   (simplex_constructor_index (Nerve l) = &2) /\
   (simplex_constructor_index (Crpr a b) = &3) /\
   (simplex_constructor_index (Loop w) = &4) /\
   (simplex_constructor_index (Gbar g) = &5)`;;

(* the cases of a simplex *)
let simplex_CASES = prove_cases_thm simplex_INDUCT;;

(* the canonical order of simplices and of abstract simplices (degeneracy
   first), with the auxiliary functions on the lists of abstract
   simplices (compare_list compare_abstract_simplex), on the letters of a
   loop (compare_pair compare_abstract_simplex compare_int) and on their
   lists.  simplex_RECURSION instantiated by hand; the clauses are
   compare_simplex_def below *)

let compare_simplex_spec = new_specification
  ["compare_abstract_simplex"; "compare_abstract_simplex_list";
   "compare_letter_list"; "compare_letter"; "compare_simplex"]
  (BETA_RULE (ISPECL
   [`\s:string y. match y with
                    Cell t -> compare_string s t
                  | _ -> compare_int (&0)
                    (simplex_constructor_index y)`;
    `\l:int list y. match y with
                      Vertices m -> compare_list compare_int l m
                    | _ -> compare_int (&1)
                      (simplex_constructor_index y)`;
    `\l:int list y. match y with
                      Nerve m -> compare_list compare_int l m
                    | _ -> compare_int (&2)
                      (simplex_constructor_index y)`;
    `\(a1:abstract_simplex) (b1:abstract_simplex)
      (r1:abstract_simplex->int) (s1:abstract_simplex->int) y.
       match y with
         Crpr a2 b2 -> (let c = r1 a2 in if ~(c = &0) then c else s1 b2)
       | _ -> compare_int (&3) (simplex_constructor_index y)`;
    `\(w:(abstract_simplex#int)list)
      (r:(abstract_simplex#int)list->int) y.
       match y with
         Loop w' -> r w'
       | _ -> compare_int (&4) (simplex_constructor_index y)`;
    `\(g:abstract_simplex list) (r:abstract_simplex list->int) y.
       match y with
         Gbar g' -> r g'
       | _ -> compare_int (&5) (simplex_constructor_index y)`;
    `\(d1:degeneracy) (x1:simplex) (r:simplex->int) z.
       match z with
         Absm d2 x2 ->
           (let c = compare_degeneracy d1 d2 in
            if ~(c = &0) then c else r x2)`;
    `\g':abstract_simplex list. if g' = [] then &0 else -- &1`;
    `\(u:abstract_simplex) (g:abstract_simplex list)
      (r:abstract_simplex->int) (s:abstract_simplex list->int) g'.
       if g' = [] then &1
       else let c = r (HD g') in if ~(c = &0) then c else s (TL g')`;
    `\w':(abstract_simplex#int)list. if w' = [] then &0 else -- &1`;
    `\(q:abstract_simplex#int) (w:(abstract_simplex#int)list)
      (r:abstract_simplex#int->int) (s:(abstract_simplex#int)list->int)
      w'.
       if w' = [] then &1
       else let c = r (HD w') in if ~(c = &0) then c else s (TL w')`;
    `\(e1:int) (a1:abstract_simplex) (r:abstract_simplex->int)
      (p:abstract_simplex#int).
       let c = r (FST p) in if ~(c = &0) then c else compare_int
         e1 (SND p)`]
   simplex_RECURSION));;

(* the auxiliary functions are the ones of the OCaml text *)
let COMPARE_LETTER = prove
 (`compare_letter = compare_pair compare_abstract_simplex compare_int`,
  REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; compare_simplex_spec;
              compare_pair]);;

(* the auxiliary function on lists of abstract simplices is
   compare_list compare_abstract_simplex *)
let COMPARE_ABSTRACT_SIMPLEX_LIST = prove
 (`compare_abstract_simplex_list = compare_list
   compare_abstract_simplex`,
  REWRITE_TAC[FUN_EQ_THM] THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[compare_simplex_spec; compare_list_def]);;

(* the auxiliary function on the words of a loop is compare_list of
   compare_letter *)
let COMPARE_LETTER_LIST = prove
 (`compare_letter_list =
   compare_list (compare_pair compare_abstract_simplex compare_int)`,
  REWRITE_TAC[FUN_EQ_THM] THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[compare_simplex_spec; compare_list_def;
    COMPARE_LETTER]);;

(* the clauses of compare_simplex in the OCaml text *)
let COMPARE_SIMPLEX = prove
 (`(!s t. compare_simplex (Cell s) (Cell t) = compare_string s t) /\
   (!l m. compare_simplex (Vertices l) (Vertices m) =
          compare_list compare_int l m) /\
   (!l m. compare_simplex (Nerve l) (Nerve m) =
          compare_list compare_int l m) /\
   (!a1 b1 a2 b2.
      compare_simplex (Crpr a1 b1) (Crpr a2 b2) =
      let c = compare_abstract_simplex a1 a2 in
      if ~(c = &0) then c else compare_abstract_simplex b1 b2) /\
   (!l m. compare_simplex (Loop l) (Loop m) =
          compare_list (compare_pair compare_abstract_simplex
            compare_int)
            l m) /\
   (!l m. compare_simplex (Gbar l) (Gbar m) =
          compare_list compare_abstract_simplex l m) /\
   (!x y. ~(simplex_constructor_index x = simplex_constructor_index y)
          ==> compare_simplex x y =
              compare_int (simplex_constructor_index x)
                (simplex_constructor_index y))`,
  REWRITE_TAC[compare_simplex_spec; COMPARE_ABSTRACT_SIMPLEX_LIST;
              COMPARE_LETTER_LIST] THEN
  REPEAT GEN_TAC THEN
  MAP_EVERY (fun t -> STRUCT_CASES_TAC
    (SPEC t (CONJUNCT1 simplex_CASES))) [`x:simplex`;
    `y:simplex`] THEN
  REWRITE_TAC[compare_simplex_spec; simplex_constructor_index;
              distinctness "simplex"] THEN
  CONV_TAC INT_REDUCE_CONV);;

(* the clause of compare_abstract_simplex in the OCaml text *)
let COMPARE_ABSTRACT_SIMPLEX = prove
 (`!d1 x1 d2 x2.
     compare_abstract_simplex (Absm d1 x1) (Absm d2 x2) =
     let c = compare_degeneracy d1 d2 in
     if ~(c = &0) then c else compare_simplex x1 x2`,
  REWRITE_TAC[compare_simplex_spec]);;

(* the position of a constructor of generator in the type definition *)
let generator_constructor_index = new_recursive_definition
  generator_RECURSION
  `(generator_constructor_index (Symbol s) = &0) /\
   (generator_constructor_index (Gmsm x) = &1) /\
   (generator_constructor_index (Tnpr p q) = &2) /\
   (generator_constructor_index (Con0 g) = &3) /\
   (generator_constructor_index (Con1 g) = &4) /\
   (generator_constructor_index (Bcnb g) = &5) /\
   (generator_constructor_index (Bcnc g) = &6) /\
   (generator_constructor_index (Bcnd g) = &7) /\
   (generator_constructor_index (Abar l) = &8) /\
   (generator_constructor_index (Allp l) = &9)`;;

(* the cases of a generator *)
let generator_CASES = prove_cases_thm generator_INDUCT;;

(* the canonical order of generators and of graded generators (degree
   first), with the auxiliary function on the lists of graded generators
   (compare_list compare_graded_generator).  generator_RECURSION
   instantiated by hand; the clauses of the OCaml text are
   COMPARE_GENERATOR below *)
let compare_generator_spec = new_specification
  ["compare_generator"; "compare_graded_generator";
   "compare_graded_generator_list"]
  (BETA_RULE (ISPECL
   [`\s:string h. match h with
                    Symbol t -> compare_string s t
                  | _ -> compare_int (&0)
                    (generator_constructor_index h)`;
    `\x:simplex h. match h with
                     Gmsm y -> compare_simplex x y
                   | _ -> compare_int (&1)
                     (generator_constructor_index h)`;
    `\(a1:graded_generator) (b1:graded_generator)
      (r1:graded_generator->int) (s1:graded_generator->int) h.
       match h with
         Tnpr a2 b2 -> (let c = r1 a2 in if ~(c = &0) then c else s1 b2)
       | _ -> compare_int (&2) (generator_constructor_index h)`;
    `\(a:generator) (r:generator->int) h.
       match h with
         Con0 b -> r b
       | _ -> compare_int (&3) (generator_constructor_index h)`;
    `\(a:generator) (r:generator->int) h.
       match h with
         Con1 b -> r b
       | _ -> compare_int (&4) (generator_constructor_index h)`;
    `\(a:generator) (r:generator->int) h.
       match h with
         Bcnb b -> r b
       | _ -> compare_int (&5) (generator_constructor_index h)`;
    `\(a:generator) (r:generator->int) h.
       match h with
         Bcnc b -> r b
       | _ -> compare_int (&6) (generator_constructor_index h)`;
    `\(a:generator) (r:generator->int) h.
       match h with
         Bcnd b -> r b
       | _ -> compare_int (&7) (generator_constructor_index h)`;
    `\(l:graded_generator list) (r:graded_generator list->int) h.
       match h with
         Abar m -> r m
       | _ -> compare_int (&8) (generator_constructor_index h)`;
    `\(l:graded_generator list) (r:graded_generator list->int) h.
       match h with
         Allp m -> r m
       | _ -> compare_int (&9) (generator_constructor_index h)`;
    `\(m:int) (g:generator) (r:generator->int) p.
       match p with
         Deg n h -> (let c = compare_int m n in
                     if ~(c = &0) then c else r h)`;
    `\l':graded_generator list. if l' = [] then &0 else -- &1`;
    `\(u:graded_generator) (l:graded_generator list)
      (r:graded_generator->int) (s:graded_generator list->int) l'.
       if l' = [] then &1
       else let c = r (HD l') in if ~(c = &0) then c else s (TL l')`]
   generator_RECURSION));;

(* the auxiliary function on lists of graded generators is
   compare_list compare_graded_generator *)
let COMPARE_GRADED_GENERATOR_LIST = prove
 (`compare_graded_generator_list =
   compare_list compare_graded_generator`,
  REWRITE_TAC[FUN_EQ_THM] THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[compare_generator_spec; compare_list_def]);;

(* the clauses of compare_generator in the OCaml text *)
let COMPARE_GENERATOR = prove
 (`(!s t. compare_generator (Symbol s) (Symbol t) = compare_string s t)
   /\
   (!x y. compare_generator (Gmsm x) (Gmsm y) = compare_simplex x y) /\
   (!a1 b1 a2 b2.
      compare_generator (Tnpr a1 b1) (Tnpr a2 b2) =
      let c = compare_graded_generator a1 a2 in
      if ~(c = &0) then c else compare_graded_generator b1 b2) /\
   (!a b. compare_generator (Con0 a) (Con0 b) = compare_generator a b)
     /\
   (!a b. compare_generator (Con1 a) (Con1 b) = compare_generator a b)
     /\
   (!a b. compare_generator (Bcnb a) (Bcnb b) = compare_generator a b)
     /\
   (!a b. compare_generator (Bcnc a) (Bcnc b) = compare_generator a b)
     /\
   (!a b. compare_generator (Bcnd a) (Bcnd b) = compare_generator a b)
     /\
   (!l m. compare_generator (Abar l) (Abar m) =
          compare_list compare_graded_generator l m) /\
   (!l m. compare_generator (Allp l) (Allp m) =
          compare_list compare_graded_generator l m) /\
   (!g h. ~(generator_constructor_index
     g = generator_constructor_index h)
          ==> compare_generator g h =
              compare_int (generator_constructor_index g)
                (generator_constructor_index h))`,
  REWRITE_TAC[compare_generator_spec;
    COMPARE_GRADED_GENERATOR_LIST] THEN
  REPEAT GEN_TAC THEN
  MAP_EVERY (fun t -> STRUCT_CASES_TAC
    (SPEC t (CONJUNCT1 generator_CASES))) [`g:generator`;
      `h:generator`] THEN
  REWRITE_TAC[compare_generator_spec; generator_constructor_index;
              distinctness "generator"] THEN
  CONV_TAC INT_REDUCE_CONV);;

(* the clause of compare_graded_generator in the OCaml text *)
let COMPARE_GRADED_GENERATOR = prove
 (`!m g n h.
     compare_graded_generator (Deg m g) (Deg n h) =
     let c = compare_int m n in if ~(c = &0) then c else
       compare_generator g h`,
  REWRITE_TAC[compare_generator_spec]);;

(* equality of simplices *)
let equal_simplex = new_definition
  `equal_simplex x y <=> compare_simplex x y = &0`;;

(* equality of abstract simplices *)
let equal_abstract_simplex = new_definition
  `equal_abstract_simplex x y <=> compare_abstract_simplex x y = &0`;;

(* equality of degeneracy operators *)
let equal_degeneracy = new_definition
  `equal_degeneracy d e <=> compare_degeneracy d e = &0`;;

(* equality of generators *)
let equal_generator = new_definition
  `equal_generator g h <=> compare_generator g h = &0`;;

(* the order of combinations: degree, then the term lists, with terms
   compared generator first *)
let compare_combination = new_recursive_definition combination_RECURSION
  `compare_combination (Cmbn m l) y =
     match y with
       Cmbn n k ->
         (let c = compare_int m n in
          if ~(c = &0) then c
          else compare_list
                 (\(a,g) (b,h). let c = compare_generator g h in
                                if ~(c = &0) then c else
                                  compare_int a b)
                 l k)`;;

(* equality of combinations *)
let equal_combination = new_definition
  `equal_combination a b <=> compare_combination a b = &0`;;

(* equality of abelian groups *)
let equal_abelian_group = new_recursive_definition
  abelian_group_RECURSION
  `equal_abelian_group (Ab r t) y <=>
     match y with
       Ab s u -> r = s /\ compare_list compare_int t u = &0`;;

(* whether r x y holds for every element x of a list and every element y
   after it (PAIRWISE in HOL Light); by recursion on the list *)
let for_all_pairs = new_recursive_definition list_RECURSION
  `(for_all_pairs (r:A->A->bool) [] <=> T) /\
   (for_all_pairs r (CONS x rest) <=>
      ALL (r x) rest /\ for_all_pairs r rest)`;;
