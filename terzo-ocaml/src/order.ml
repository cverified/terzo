(* The canonical orders of the data, defined by structural recursion:
   constructors in the order of the type definition, then the arguments
   lexicographically, with integers by value, strings as by
   String.compare, and lists lexicographically with a proper prefix
   first.  A comparison returns a negative number, zero or a positive
   number.  These orders are total, and equality of data is "compares to
   zero". *)

open Datatypes

(* the order of the integers *)
let compare_int (a : int) (b : int) : int = Int.compare a b

(* the order of the strings *)
let compare_string (a : string) (b : string) : int = String.compare a b

(* lexicographic extension of an order to lists, a proper prefix first;
   by recursion on the first list *)
let rec compare_list (cmp : 'a -> 'a -> int) (l : 'a list) (m : 'a list)
  : int =
  match l, m with
  | [], [] -> 0
  | [], _ :: _ -> -1
  | _ :: _, [] -> 1
  | x :: l', y :: m' ->
    let c = cmp x y in if c <> 0 then c else compare_list cmp l' m'

(* lexicographic order of pairs *)
let compare_pair (cmp1 : 'a -> 'a -> int) (cmp2 : 'b -> 'b -> int)
    ((x1, y1) : 'a * 'b) ((x2, y2) : 'a * 'b) : int =
  let c = cmp1 x1 x2 in if c <> 0 then c else cmp2 y1 y2

(* the order of degeneracy operators: on the decreasing index lists this
   is the numeric order of Kenzo's bit masks *)
let compare_degeneracy (Dgop l) (Dgop m) : int = compare_list compare_int l m

(* the position of a constructor of simplex in the type definition *)
let simplex_constructor_index (x : simplex) : int =
  match x with
  | Cell _ -> 0
  | Vertices _ -> 1
  | Nerve _ -> 2
  | Crpr _ -> 3
  | Loop _ -> 4
  | Gbar _ -> 5

(* the canonical order of simplices; by structural recursion *)
let rec compare_simplex (x : simplex) (y : simplex) : int =
  match x, y with
  | Cell a, Cell b -> compare_string a b
  | Vertices a, Vertices b -> compare_list compare_int a b
  | Nerve a, Nerve b -> compare_list compare_int a b
  | Crpr (a1, b1), Crpr (a2, b2) ->
    let c = compare_abstract_simplex a1 a2 in
    if c <> 0 then c else compare_abstract_simplex b1 b2
  | Loop l, Loop m ->
    compare_list (compare_pair compare_abstract_simplex compare_int) l m
  | Gbar l, Gbar m -> compare_list compare_abstract_simplex l m
  | (Cell _ | Vertices _ | Nerve _ | Crpr _ | Loop _ | Gbar _), _ ->
    compare_int (simplex_constructor_index x) (simplex_constructor_index y)

(* the canonical order of abstract simplices: degeneracy first *)
and compare_abstract_simplex (Absm (d1, x1)) (Absm (d2, x2)) : int =
  let c = compare_degeneracy d1 d2 in
  if c <> 0 then c else compare_simplex x1 x2

(* the position of a constructor of generator in the type definition *)
let generator_constructor_index (g : generator) : int =
  match g with
  | Symbol _ -> 0
  | Gmsm _ -> 1
  | Tnpr _ -> 2
  | Con0 _ -> 3
  | Con1 _ -> 4
  | Bcnb _ -> 5
  | Bcnc _ -> 6
  | Bcnd _ -> 7
  | Abar _ -> 8
  | Allp _ -> 9

(* the canonical order of generators; by structural recursion *)
let rec compare_generator (g : generator) (h : generator) : int =
  match g, h with
  | Symbol a, Symbol b -> compare_string a b
  | Gmsm x, Gmsm y -> compare_simplex x y
  | Tnpr (a1, b1), Tnpr (a2, b2) ->
    let c = compare_graded_generator a1 a2 in
    if c <> 0 then c else compare_graded_generator b1 b2
  | Con0 a, Con0 b | Con1 a, Con1 b
  | Bcnb a, Bcnb b | Bcnc a, Bcnc b | Bcnd a, Bcnd b ->
    compare_generator a b
  | Abar l, Abar m | Allp l, Allp m ->
    compare_list compare_graded_generator l m
  | (Symbol _ | Gmsm _ | Tnpr _ | Con0 _ | Con1 _ | Bcnb _ | Bcnc _
    | Bcnd _ | Abar _ | Allp _), _ ->
    compare_int (generator_constructor_index g)
      (generator_constructor_index h)

(* the canonical order of graded generators: degree first *)
and compare_graded_generator (Deg (m, g)) (Deg (n, h)) : int =
  let c = compare_int m n in if c <> 0 then c else compare_generator g h

(* equality of simplices *)
let equal_simplex (x : simplex) (y : simplex) : bool =
  compare_simplex x y = 0

(* equality of abstract simplices *)
let equal_abstract_simplex (x : abstract_simplex) (y : abstract_simplex)
  : bool =
  compare_abstract_simplex x y = 0

(* equality of degeneracy operators *)
let equal_degeneracy (d : degeneracy) (e : degeneracy) : bool =
  compare_degeneracy d e = 0

(* equality of generators *)
let equal_generator (g : generator) (h : generator) : bool =
  compare_generator g h = 0

(* the order of combinations: degree, then the term lists, with terms
   compared generator first *)
let compare_combination (Cmbn (m, l)) (Cmbn (n, k)) : int =
  let c = compare_int m n in
  if c <> 0 then c
  else
    compare_list
      (fun (a, g) (b, h) ->
        let c = compare_generator g h in
        if c <> 0 then c else compare_int a b)
      l k

(* equality of combinations *)
let equal_combination (a : combination) (b : combination) : bool =
  compare_combination a b = 0

(* equality of abelian groups *)
let equal_abelian_group (Ab (r, t)) (Ab (s, u)) : bool =
  r = s && compare_list compare_int t u = 0

(* whether r x y holds for every element x of a list and every element y
   after it (PAIRWISE in HOL Light); by recursion on the list *)
let rec for_all_pairs (r : 'a -> 'a -> bool) (l : 'a list) : bool =
  match l with
  | [] -> true
  | x :: rest -> List.for_all (r x) rest && for_all_pairs r rest
