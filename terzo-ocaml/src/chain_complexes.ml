(* Chain complexes, effective chain complexes and linear maps.  Kenzo:
   chain-complexes.lisp. *)

open Datatypes
open Order
open Memo
open Combinations

(* Chcm (name, member, d) is a chain complex: member n g says whether g
   is a generator of C_n (the set C_n), and d n g is the differential of
   a generator g of C_n.  Invariants (proof obligations): d n g is a
   combination of degree n - 1 of generators of C_(n-1), and d o d = 0.
   The differential is memoized.  Kenzo: chain-complex, with cmpr, basis
   and dffr. *)
type chain_complex =
  Chcm of string * (int -> generator -> bool)
          * (int -> generator -> combination)

(* Eff (c, basis) is an effective chain complex: basis n is the finite
   list of the generators of C_n, strictly increasing in the canonical
   order.  Invariant: member n g iff g occurs in basis n. *)
type effective_chain_complex = Eff of chain_complex * (int -> generator list)

(* Mrph (source, target, k, action) is a linear map of degree k from
   source to target: it maps C_n to D_(n+k).  The action says how:
   - Zero: the zero map, as a structural fact;
   - On_generators f: f n g is the image of the generator g of C_n,
     memoized, extended linearly;
   - On_combinations f: f is applied to combinations directly (sums,
     compositions, identities), and is not memoized.
   Kenzo: morphism, with the strategies :gnrt and :cmbn. *)
type linear_map = Mrph of chain_complex * chain_complex * int * action

and action =
  | Zero
  | On_generators of (int -> generator -> combination)
  | On_combinations of (combination -> combination)

(* the chain complex with the given name, membership and differential;
   the differential is memoized.  Kenzo: build-chcm *)
let chain_complex (name : string) (member : int -> generator -> bool)
    (d : int -> generator -> combination) : chain_complex =
  Chcm (name, member, memo_int_generator d)

(* the name of a chain complex *)
let complex_name (Chcm (name, _, _)) : string = name

(* whether g is a generator of C_n *)
let complex_member (Chcm (_, member, _)) (n : int) (g : generator) : bool =
  member n g

(* the differential of a generator of C_n *)
let differential (Chcm (_, _, d)) (n : int) (g : generator) : combination =
  d n g

(* the differential of an element of C_n *)
let differential_combination (Chcm (_, _, d)) (x : combination)
  : combination =
  linear_extension (-1) d x

(* the effective chain complex with the given basis, which is sorted
   into the canonical order (without repetitions) and memoized *)
let effective_chain_complex (c : chain_complex) (basis : int -> generator list)
  : effective_chain_complex =
  Eff (c, memo_int (fun n -> List.sort_uniq compare_generator (basis n)))

(* the underlying chain complex of an effective one *)
let effective_complex (Eff (c, _)) : chain_complex = c

(* the basis of C_n of an effective chain complex *)
let basis (Eff (_, b)) (n : int) : generator list = b n

(* the linear map of degree k given on generators; memoized.  Kenzo:
   build-mrph with :strt :gnrt *)
let map_on_generators (source : chain_complex) (target : chain_complex)
    (k : int) (f : int -> generator -> combination) : linear_map =
  Mrph (source, target, k, On_generators (memo_int_generator f))

(* the linear map of degree k given on combinations; not memoized.
   Kenzo: build-mrph with :strt :cmbn *)
let map_on_combinations (source : chain_complex) (target : chain_complex)
    (k : int) (f : combination -> combination) : linear_map =
  Mrph (source, target, k, On_combinations f)

(* the zero map of degree k.  Kenzo: zero-mrph *)
let zero_map (source : chain_complex) (target : chain_complex) (k : int)
  : linear_map =
  Mrph (source, target, k, Zero)

(* the identity of a chain complex.  Kenzo: idnt-mrph *)
let identity_map (c : chain_complex) : linear_map =
  Mrph (c, c, 0, On_combinations (fun x -> x))

(* the source of a linear map *)
let map_source (Mrph (s, _, _, _)) : chain_complex = s

(* the target of a linear map *)
let map_target (Mrph (_, t, _, _)) : chain_complex = t

(* the degree of a linear map *)
let map_degree (Mrph (_, _, k, _)) : int = k

(* whether a linear map is the zero map by construction *)
let map_is_zero (Mrph (_, _, _, a)) : bool =
  match a with Zero -> true | On_generators _ | On_combinations _ -> false

(* the image of an element of C_n, in D_(n+k).  Kenzo: ? on a cmbn *)
let apply_map (Mrph (_, _, k, a)) (x : combination) : combination =
  match a with
  | Zero -> zero_combination (combination_degree x + k)
  | On_generators f -> linear_extension k f x
  | On_combinations f -> f x

(* the image of a generator of C_n.  The degree of the image is not
   checked here (apply_map checks it, through linear_extension): this is
   evaluated for every generator, and the check made H_0..7(Omega^2 S^3)
   execute 0.01% more instructions.  Kenzo: ? on a degree and a gnrt *)
let apply_map_generator (Mrph (_, _, k, a)) (n : int) (g : generator)
  : combination =
  match a with
  | Zero -> zero_combination (n + k)
  | On_generators f -> f n g
  | On_combinations f -> f (generator_combination n g)

(* the differential of a chain complex as a linear map of degree -1 *)
let differential_map (c : chain_complex) : linear_map =
  let (Chcm (_, _, d)) = c in
  Mrph (c, c, -1, On_generators d)

(* f + g, for maps with the same source, target and degree (the degrees
   are checked).  Kenzo: add *)
let add_maps (f : linear_map) (g : linear_map) : linear_map =
  if map_degree f <> map_degree g then invalid_arg "add_maps: degrees"
  else if map_is_zero f then g
  else if map_is_zero g then f
  else
    map_on_combinations (map_source f) (map_target f) (map_degree f)
      (fun x -> add_combinations (apply_map f x) (apply_map g x))

(* c f *)
let scale_map (c : int) (f : linear_map) : linear_map =
  if c = 0 then zero_map (map_source f) (map_target f) (map_degree f)
  else if map_is_zero f || c = 1 then f
  else
    map_on_combinations (map_source f) (map_target f) (map_degree f)
      (fun x -> scale_combination c (apply_map f x))

(* -f.  Kenzo: opps *)
let negate_map (f : linear_map) : linear_map = scale_map (-1) f

(* f - g.  Kenzo: sbtr *)
let subtract_maps (f : linear_map) (g : linear_map) : linear_map =
  add_maps f (negate_map g)

(* g o f, applied to combinations, not memoized; of degree the sum of
   the degrees.  Kenzo: cmps with :cmbn *)
let compose_maps (g : linear_map) (f : linear_map) : linear_map =
  let k = map_degree f + map_degree g in
  if map_is_zero f || map_is_zero g then
    zero_map (map_source f) (map_target g) k
  else
    map_on_combinations (map_source f) (map_target g) k
      (fun x -> apply_map g (apply_map f x))

(* g o f, given on generators and memoized: for compositions that are
   evaluated often.  Kenzo: cmps with :gnrt *)
let compose_maps_memoized (g : linear_map) (f : linear_map) : linear_map =
  let k = map_degree f + map_degree g in
  if map_is_zero f || map_is_zero g then
    zero_map (map_source f) (map_target g) k
  else
    map_on_generators (map_source f) (map_target g) k
      (fun n x -> apply_map g (apply_map_generator f n x))

(* the same map, given on generators and memoized *)
let memoize_map (f : linear_map) : linear_map =
  match f with
  | Mrph (_, _, _, (Zero | On_generators _)) -> f
  | Mrph (s, t, k, On_combinations _) ->
    map_on_generators s t k (fun n x -> apply_map_generator f n x)

(* the sum of a list of maps from source to target of degree k *)
let sum_maps (source : chain_complex) (target : chain_complex) (k : int)
    (l : linear_map list) : linear_map =
  List.fold_left add_maps (zero_map source target k) l

(* the same complex with another differential (of a perturbation); the
   membership is kept *)
let complex_with_differential (name : string) (c : chain_complex)
    (d : int -> generator -> combination) : chain_complex =
  chain_complex name (complex_member c) d
