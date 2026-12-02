(* Memoization by hash tables, with eviction: the same interface as the
   lazy memo tries of memo_tries/memo.ml, of which this is the second
   implementation allowed by the design (see "Caching" in CLAUDE.md).
   The dune file of src chooses one of the two.

   Every memoizer here has the type (key -> 'v) -> key -> 'v, and is
   specified as the identity: memo f k = f k for all k.  It returns a
   function that computes f k only the first time that k is asked for
   (as long as the table holding it was not cleared), and afterwards
   looks the result up.

   This is the only file with mutable state (hash tables and counters,
   hidden in the closures returned by the memoizers); the interface is
   still extensionally the identity.  The tables are standard library
   hash tables from integers (the hash of the key, by structural
   recursion as the canonical order) to buckets of keys and values, so
   that the keys are compared with the canonical equality.  A table that
   reaches table_limit entries is cleared, which costs recomputation but
   never changes a result. *)

open Datatypes
open Order

(* the number of entries at which a table is cleared *)
let table_limit : int = 1_000_000

(* the hash of an integer combined with a hash: a polynomial hash,
   kept nonnegative *)
let combine_hash (h : int) (x : int) : int = (h * 65599 + x) land max_int

(* the hash of a list, from the hash of its elements *)
let hash_list (hash : 'a -> int) (l : 'a list) : int =
  List.fold_left (fun h x -> combine_hash h (hash x)) 7 l

(* the hash of a string *)
let hash_string (s : string) : int =
  let rec go i h =
    if i >= String.length s then h
    else go (i + 1) (combine_hash h (Char.code (String.get s i))) in
  go 0 11

(* the hash of an integer *)
let hash_int (x : int) : int = combine_hash 13 x

(* the hash of a degeneracy *)
let hash_degeneracy (Dgop l) : int = hash_list hash_int l

(* the hash of a simplex, by structural recursion *)
let rec hash_simplex (x : simplex) : int =
  match x with
  | Cell s -> combine_hash 1 (hash_string s)
  | Vertices l -> combine_hash 2 (hash_list hash_int l)
  | Nerve l -> combine_hash 3 (hash_list hash_int l)
  | Crpr (a, b) ->
    combine_hash (combine_hash 4 (hash_abstract_simplex a))
      (hash_abstract_simplex b)
  | Loop l ->
    combine_hash 5
      (hash_list (fun (a, e) -> combine_hash (hash_abstract_simplex a) e) l)
  | Gbar l -> combine_hash 6 (hash_list hash_abstract_simplex l)

(* the hash of an abstract simplex *)
and hash_abstract_simplex (Absm (d, x)) : int =
  combine_hash (hash_degeneracy d) (hash_simplex x)

(* the hash of a generator, by structural recursion *)
let rec hash_generator (g : generator) : int =
  match g with
  | Symbol s -> combine_hash 1 (hash_string s)
  | Gmsm x -> combine_hash 2 (hash_simplex x)
  | Tnpr (a, b) ->
    combine_hash (combine_hash 3 (hash_graded_generator a))
      (hash_graded_generator b)
  | Con0 h -> combine_hash 4 (hash_generator h)
  | Con1 h -> combine_hash 5 (hash_generator h)
  | Bcnb h -> combine_hash 6 (hash_generator h)
  | Bcnc h -> combine_hash 7 (hash_generator h)
  | Bcnd h -> combine_hash 8 (hash_generator h)
  | Abar l -> combine_hash 9 (hash_list hash_graded_generator l)
  | Allp l -> combine_hash 10 (hash_list hash_graded_generator l)

(* the hash of a graded generator *)
and hash_graded_generator (Deg (d, g)) : int =
  combine_hash (hash_int d) (hash_generator g)

(* memoization with a hash table, for keys with the given hash and
   equality.  The bucket is read again after f k is computed, because
   f k may have used the memoized function itself. *)
let memo_with (hash : 'k -> int) (equal : 'k -> 'k -> bool) (f : 'k -> 'v)
  : 'k -> 'v =
  let table = Hashtbl.create 64 and count = ref 0 in
  let bucket h = match Hashtbl.find_opt table h with Some b -> b | None -> []
  in
  fun k ->
    let h = hash k in
    match List.find_opt (fun (k', _) -> equal k k') (bucket h) with
    | Some (_, v) -> v
    | None ->
      let v = f k in
      if !count >= table_limit then (Hashtbl.reset table; count := 0);
      Hashtbl.replace table h ((k, v) :: bucket h);
      incr count;
      v

(* memoization of a function on the integers *)
let memo_int (f : int -> 'v) : int -> 'v =
  memo_with hash_int (fun a b -> compare_int a b = 0) f

(* memoization of a function of two integers *)
let memo_int_int (f : int -> int -> 'v) : int -> int -> 'v =
  memo_int (fun m -> memo_int (f m))

(* memoization on lists of integers *)
let memo_int_list (f : int list -> 'v) : int list -> 'v =
  memo_with (hash_list hash_int) (fun a b -> compare_list compare_int a b = 0)
    f

(* memoization on strings *)
let memo_string (f : string -> 'v) : string -> 'v =
  memo_with hash_string (fun a b -> compare_string a b = 0) f

(* memoization on degeneracy operators *)
let memo_degeneracy (f : degeneracy -> 'v) : degeneracy -> 'v =
  memo_with hash_degeneracy equal_degeneracy f

(* memoization on simplices *)
let memo_simplex (f : simplex -> 'v) : simplex -> 'v =
  memo_with hash_simplex equal_simplex f

(* memoization on abstract simplices *)
let memo_abstract_simplex (f : abstract_simplex -> 'v)
  : abstract_simplex -> 'v =
  memo_with hash_abstract_simplex equal_abstract_simplex f

(* memoization on lists of abstract simplices *)
let memo_abstract_simplex_list (f : abstract_simplex list -> 'v)
  : abstract_simplex list -> 'v =
  memo_with (hash_list hash_abstract_simplex)
    (fun a b -> compare_list compare_abstract_simplex a b = 0) f

(* memoization on the letter lists of loops *)
let memo_letter_list (f : (abstract_simplex * int) list -> 'v)
  : (abstract_simplex * int) list -> 'v =
  memo_with
    (hash_list (fun (a, e) -> combine_hash (hash_abstract_simplex a) e))
    (fun a b ->
       compare_list (compare_pair compare_abstract_simplex compare_int) a b
       = 0)
    f

(* memoization on generators *)
let memo_generator (f : generator -> 'v) : generator -> 'v =
  memo_with hash_generator equal_generator f

(* memoization on graded generators *)
let memo_graded_generator (f : graded_generator -> 'v)
  : graded_generator -> 'v =
  memo_with hash_graded_generator
    (fun a b -> compare_graded_generator a b = 0) f

(* memoization on lists of graded generators *)
let memo_graded_generator_list (f : graded_generator list -> 'v)
  : graded_generator list -> 'v =
  memo_with (hash_list hash_graded_generator)
    (fun a b -> compare_list compare_graded_generator a b = 0) f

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
