(* Memoization by lazy memo tries (Hinze, "Memo functions,
   polytypically!").

   Every memoizer here has the type (key -> 'v) -> key -> 'v, and is
   specified as the identity: memo f k = f k for all k.  It returns a
   function that computes f k only the first time that k is asked for,
   and afterwards looks the result up.  The cache is an infinite lazy
   tree that follows the structure of the keys: a lazy binary tree for
   integers, one branch per constructor, nested tries for tuples and
   recursive tries for lists.  It is never evicted, and lives as long as
   the closure returned by the memoizer.

   This is the only file in which Lazy.t occurs.  The memoizers need
   polymorphic recursion (the 'v. annotations): the trie for a key type
   at result type 'v contains tries at other result types.  In the proof
   assistants every memoizer is the identity. *)

open Datatypes

(* An infinite binary tree holding f n for every n >= 0: the root holds
   f 0, the first subtree f (2 m + 1) and the second f (2 m + 2) at
   position m. *)
type 'v natural_trie =
  | Node of 'v Lazy.t * 'v natural_trie Lazy.t * 'v natural_trie Lazy.t

(* the trie of f; lazy, so that only the visited part is built *)
let rec natural_trie : 'v. (int -> 'v) -> 'v natural_trie = fun f ->
  Node (lazy (f 0),
        lazy (natural_trie (fun m -> f (2 * m + 1))),
        lazy (natural_trie (fun m -> f (2 * m + 2))))

(* the value at n >= 0 in a trie; by recursion on n, which halves *)
let rec natural_trie_lookup (Node (v, odd, even) : 'v natural_trie)
    (n : int) : 'v =
  if n = 0 then Lazy.force v
  else if n land 1 = 1 then natural_trie_lookup (Lazy.force odd) (n / 2)
  else natural_trie_lookup (Lazy.force even) (n / 2 - 1)

(* memoization of a function on the integers: the integer n is looked up
   at position 2 n for n >= 0 and -2 n - 1 for n < 0 (the zigzag
   bijection from Z to N) *)
let memo_int (f : int -> 'v) : int -> 'v =
  let t =
    natural_trie (fun z -> f (if z land 1 = 0 then z / 2 else - (z / 2) - 1))
  in
  fun n -> natural_trie_lookup t (if n >= 0 then 2 * n else - 2 * n - 1)

(* memoization of a function of two integers *)
let memo_int_int (f : int -> int -> 'v) : int -> int -> 'v =
  memo_int (fun m -> memo_int (f m))

(* memoization on lists of integers: one branch for the empty list, and
   for a nonempty list a trie on the head of tries on the tail *)
let rec memo_int_list : 'v. (int list -> 'v) -> int list -> 'v = fun f ->
  let nil = lazy (f []) in
  let cons = lazy (memo_int (fun x -> memo_int_list (fun l -> f (x :: l))))
  in
  fun l ->
    match l with
    | [] -> Lazy.force nil
    | x :: l' -> Lazy.force cons x l'

(* the character codes of a string *)
let string_codes (s : string) : int list =
  List.init (String.length s) (fun i -> Char.code (String.get s i))

(* the string with the given character codes (all between 0 and 255) *)
let string_of_codes (l : int list) : string =
  String.concat "" (List.map (fun c -> String.make 1 (Char.chr c)) l)

(* memoization on strings, through their character codes *)
let memo_string (f : string -> 'v) : string -> 'v =
  let m = memo_int_list (fun l -> f (string_of_codes l)) in
  fun s -> m (string_codes s)

(* memoization on degeneracy operators *)
let memo_degeneracy (f : degeneracy -> 'v) : degeneracy -> 'v =
  let m = memo_int_list (fun l -> f (Dgop l)) in
  fun (Dgop l) -> m l

(* memoization on simplices: one branch per constructor *)
let rec memo_simplex : 'v. (simplex -> 'v) -> simplex -> 'v = fun f ->
  let cell = lazy (memo_string (fun s -> f (Cell s))) in
  let vertices = lazy (memo_int_list (fun l -> f (Vertices l))) in
  let nerve = lazy (memo_int_list (fun l -> f (Nerve l))) in
  let crpr =
    lazy (memo_abstract_simplex (fun a ->
        memo_abstract_simplex (fun b -> f (Crpr (a, b))))) in
  let loop = lazy (memo_letter_list (fun l -> f (Loop l))) in
  let gbar = lazy (memo_abstract_simplex_list (fun l -> f (Gbar l))) in
  fun x ->
    match x with
    | Cell s -> Lazy.force cell s
    | Vertices l -> Lazy.force vertices l
    | Nerve l -> Lazy.force nerve l
    | Crpr (a, b) -> Lazy.force crpr a b
    | Loop l -> Lazy.force loop l
    | Gbar l -> Lazy.force gbar l

(* memoization on abstract simplices: degeneracy, then simplex *)
and memo_abstract_simplex :
  'v. (abstract_simplex -> 'v) -> abstract_simplex -> 'v = fun f ->
  let m =
    memo_degeneracy (fun d -> memo_simplex (fun x -> f (Absm (d, x)))) in
  fun (Absm (d, x)) -> m d x

(* memoization on lists of abstract simplices *)
and memo_abstract_simplex_list :
  'v. (abstract_simplex list -> 'v) -> abstract_simplex list -> 'v =
  fun f ->
  let nil = lazy (f []) in
  let cons =
    lazy (memo_abstract_simplex (fun a ->
        memo_abstract_simplex_list (fun l -> f (a :: l)))) in
  fun l ->
    match l with
    | [] -> Lazy.force nil
    | a :: l' -> Lazy.force cons a l'

(* memoization on the letter lists of loops *)
and memo_letter_list :
  'v. ((abstract_simplex * int) list -> 'v)
  -> (abstract_simplex * int) list -> 'v = fun f ->
  let nil = lazy (f []) in
  let cons =
    lazy (memo_abstract_simplex (fun a -> memo_int (fun e ->
        memo_letter_list (fun l -> f ((a, e) :: l))))) in
  fun l ->
    match l with
    | [] -> Lazy.force nil
    | (a, e) :: l' -> Lazy.force cons a e l'

(* memoization on generators: one branch per constructor *)
let rec memo_generator : 'v. (generator -> 'v) -> generator -> 'v = fun f ->
  let symbol = lazy (memo_string (fun s -> f (Symbol s))) in
  let gmsm = lazy (memo_simplex (fun x -> f (Gmsm x))) in
  let tnpr =
    lazy (memo_graded_generator (fun a ->
        memo_graded_generator (fun b -> f (Tnpr (a, b))))) in
  let con0 = lazy (memo_generator (fun g -> f (Con0 g))) in
  let con1 = lazy (memo_generator (fun g -> f (Con1 g))) in
  let bcnb = lazy (memo_generator (fun g -> f (Bcnb g))) in
  let bcnc = lazy (memo_generator (fun g -> f (Bcnc g))) in
  let bcnd = lazy (memo_generator (fun g -> f (Bcnd g))) in
  let abar = lazy (memo_graded_generator_list (fun l -> f (Abar l))) in
  let allp = lazy (memo_graded_generator_list (fun l -> f (Allp l))) in
  fun g ->
    match g with
    | Symbol s -> Lazy.force symbol s
    | Gmsm x -> Lazy.force gmsm x
    | Tnpr (a, b) -> Lazy.force tnpr a b
    | Con0 h -> Lazy.force con0 h
    | Con1 h -> Lazy.force con1 h
    | Bcnb h -> Lazy.force bcnb h
    | Bcnc h -> Lazy.force bcnc h
    | Bcnd h -> Lazy.force bcnd h
    | Abar l -> Lazy.force abar l
    | Allp l -> Lazy.force allp l

(* memoization on graded generators: degree, then generator *)
and memo_graded_generator :
  'v. (graded_generator -> 'v) -> graded_generator -> 'v = fun f ->
  let m = memo_int (fun d -> memo_generator (fun g -> f (Deg (d, g)))) in
  fun (Deg (d, g)) -> m d g

(* memoization on lists of graded generators *)
and memo_graded_generator_list :
  'v. (graded_generator list -> 'v) -> graded_generator list -> 'v =
  fun f ->
  let nil = lazy (f []) in
  let cons =
    lazy (memo_graded_generator (fun a ->
        memo_graded_generator_list (fun l -> f (a :: l)))) in
  fun l ->
    match l with
    | [] -> Lazy.force nil
    | a :: l' -> Lazy.force cons a l'

(* memoization of a function of a degree and a generator, the form of
   the differentials and of the linear maps given on generators *)
let memo_int_generator (f : int -> generator -> 'v) : int -> generator -> 'v
  =
  memo_int (fun n -> memo_generator (f n))

(* memoization of a function of a dimension and a simplex *)
let memo_int_simplex (f : int -> simplex -> 'v) : int -> simplex -> 'v =
  memo_int (fun n -> memo_simplex (f n))

(* memoization of a function of an index, a dimension and a simplex, the
   form of the face operators *)
let memo_int_int_simplex (f : int -> int -> simplex -> 'v)
  : int -> int -> simplex -> 'v =
  memo_int (fun i -> memo_int (fun n -> memo_simplex (f i n)))

(* memoization of a function of a dimension and an abstract simplex *)
let memo_int_abstract_simplex (f : int -> abstract_simplex -> 'v)
  : int -> abstract_simplex -> 'v =
  memo_int (fun n -> memo_abstract_simplex (f n))
