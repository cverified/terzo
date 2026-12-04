(* Degeneracy operators, abstract simplices, simplicial sets, simplicial
   maps, and normalized chain complexes.  Kenzo: simplicial-sets.lisp,
   simplicial-mrphs.lisp.

   A degeneracy operator Dgop [i1; ...; ik] (i1 > ... > ik) corresponds
   to the surjection s : [n] -> [n - k] with s j = s (j + 1) exactly for
   j in {i1, ..., ik}; this is the set of Kenzo's bit mask. *)

open Integers
open Datatypes
open Order
open Combinations
open Chain_complexes

(* the indices of a degeneracy operator *)
let degeneracy_indices (Dgop l) : int list = l

(* the number of degeneracies *)
let degeneracy_length (Dgop l) : int = List.length l

(* whether a degeneracy operator is the identity *)
let degeneracy_is_identity (Dgop l) : bool =
  match l with [] -> true | _ :: _ -> false

(* whether a decreasing index list is a degeneracy operator on simplices
   of dimension n: strictly decreasing, all indices in [0, n - 1] *)
let rec decreasing_nonnegative (l : int list) : bool =
  (* whether a list is strictly decreasing with a nonnegative last
     element; by recursion on the list *)
  match l with
  | a :: (b :: _ as l') -> a > b && decreasing_nonnegative l'
  | [a] -> a >= 0
  | [] -> true

let degeneracy_valid (n : int) (Dgop l) : bool =
  decreasing_nonnegative l && (match l with [] -> true | a :: _ -> a < n)

(* the normal form of s_j o s_K: the indices of K that are >= j are
   raised by one, and j is added.  Kenzo: 1dgop*dgop *)
let rec insert_index (j : int) (k : int list) : int list =
  (* the index list of s_j o s_K; by recursion on k *)
  match k with
  | [] -> [j]
  | i :: k' -> if j > i then j :: k else (i + 1) :: insert_index j k'

let insert_degeneracy (j : int) (Dgop k) : degeneracy =
  Dgop (insert_index j k)

(* the normal form of s_J o s_K: the indices of J are applied from the
   last (innermost) to the first.  Kenzo: dgop*dgop *)
let compose_degeneracies (Dgop j) (d : degeneracy) : degeneracy =
  List.fold_right insert_degeneracy j d

(* the face operator d_i applied to the degeneracy s_K, on a simplex of
   dimension n = m + |K|: d_i s_K = s_K' when d_i is absorbed (i or i - 1
   in K), and d_i s_K = s_K' d_i' otherwise.  The result is (K', None)
   or (K', Some i').  Kenzo: 1dlop-dgop *)
let face_of_degeneracy (i : int) (Dgop k) : degeneracy * int option =
  let lower_above c l = List.filter_map (fun x ->
      if x = c then None else if x > c then Some (x - 1) else Some x) l in
  if List.mem i k then (Dgop (lower_above i k), None)
  else if i > 0 && List.mem (i - 1) k then (Dgop (lower_above (i - 1) k), None)
  else
    let below = List.length (List.filter (fun x -> x < i) k) in
    (Dgop (List.map (fun x -> if x > i then x - 1 else x) k),
     Some (i - below))

(* the indices common to two degeneracies, and the rest of each, so that
   s_K1 x = s_C s_R1 x and s_K2 y = s_C s_R2 y: an index j of Ki outside
   C becomes j minus the number of indices of C below j.  Kenzo:
   extract-common-dgop *)
let extract_common_degeneracy (Dgop k1) (Dgop k2)
  : degeneracy * degeneracy * degeneracy =
  let common = List.filter (fun x -> List.mem x k2) k1 in
  let rest k =
    List.filter_map (fun x ->
        if List.mem x common then None
        else Some (x - List.length (List.filter (fun c -> c < x) common)))
      k in
  (Dgop common, Dgop (rest k1), Dgop (rest k2))

(* the dimension of an abstract simplex whose non-degenerate part has
   dimension m *)
let abstract_dimension (m : int) (Absm (d, _)) : int = m + degeneracy_length d

(* the non-degenerate simplex as an abstract simplex *)
let abstract_simplex (x : simplex) : abstract_simplex = Absm (Dgop [], x)

(* whether an abstract simplex is degenerate *)
let abstract_is_degenerate (Absm (d, _)) : bool =
  not (degeneracy_is_identity d)

(* the degeneracy s_i of an abstract simplex.  Kenzo: 1dgnr *)
let degenerate_once (i : int) (Absm (d, x)) : abstract_simplex =
  Absm (insert_degeneracy i d, x)

(* the degeneracy operator d applied to an abstract simplex.  Kenzo:
   ndgnr *)
let degenerate (d : degeneracy) (Absm (e, x)) : abstract_simplex =
  Absm (compose_degeneracies d e, x)

(* Smst (name, member, base, face) is a simplicial set: member n x says
   whether x is a non-degenerate n-simplex, base is the base point (a
   non-degenerate 0-simplex), and face i n x is the i-th face
   (0 <= i <= n) of the non-degenerate n-simplex x, as an abstract
   (n-1)-simplex.  Invariants (proof obligations): the faces of members
   are members (in their non-degenerate parts), and the simplicial
   identities d_i d_j = d_(j-1) d_i for i < j hold, with the faces of
   degenerate simplices given by face_of_degeneracy.  Kenzo:
   simplicial-set, with cmpr, basis, bspn and face. *)
type simplicial_set =
  Smst of string * (int -> simplex -> bool) * simplex
          * (int -> int -> simplex -> abstract_simplex)

(* the simplicial set with the given data.  Kenzo: build-smst *)
let simplicial_set (name : string) (member : int -> simplex -> bool)
    (base : simplex) (face : int -> int -> simplex -> abstract_simplex)
  : simplicial_set =
  Smst (name, member, base, face)

(* the name of a simplicial set *)
let simplicial_set_name (Smst (name, _, _, _)) : string = name

(* whether x is a non-degenerate n-simplex *)
let simplicial_member (Smst (_, member, _, _)) (n : int) (x : simplex)
  : bool =
  member n x

(* the base point *)
let base_point (Smst (_, _, base, _)) : simplex = base

(* the i-th face of a non-degenerate n-simplex *)
let face (Smst (_, _, _, f)) (i : int) (n : int) (x : simplex)
  : abstract_simplex =
  f i n x

(* the i-th face of an abstract n-simplex.  Kenzo: a-face4 *)
let abstract_face (s : simplicial_set) (i : int) (n : int)
    (Absm (d, x) : abstract_simplex) : abstract_simplex =
  match face_of_degeneracy i d with
  | (d', None) -> Absm (d', x)
  | (d', Some i') ->
    let (Absm (e, y)) = face s i' (n - degeneracy_length d) x in
    Absm (compose_degeneracies d' e, y)

(* whether an abstract n-simplex is a simplex of the simplicial set *)
let abstract_member (s : simplicial_set) (n : int) (Absm (d, x)) : bool =
  degeneracy_valid n d && simplicial_member s (n - degeneracy_length d) x

(* Monotone maps.  A monotone map mu : [m] -> [n] is the list
   [mu 0; ...; mu m] of its values.  It acts on the abstract simplices
   of a simplicial set: an abstract n-simplex a gives the abstract
   m-simplex a . mu, with a . delta_i = d_i a, a . sigma_j = s_j a and
   (a . mu) . nu = a . (mu o nu), where delta_i : [n - 1] -> [n] is the
   face map, which misses i, and sigma_j : [n + 1] -> [n] the degeneracy
   map, which hits j twice.  For a surjection mu, a . mu is the
   degeneracy of the repeats of mu applied to a. *)

(* the composite mu o nu of monotone maps nu : [k] -> [m] and
   mu : [m] -> [n] *)
let compose_monotone (mu : int list) (nu : int list) : int list =
  List.map (fun i -> List.nth mu i) nu

(* the identity of [n] *)
let identity_monotone (n : int) : int list = List.init (n + 1) (fun k -> k)

(* the degeneracy map sigma_j : [n + 1] -> [n] *)
let degeneracy_monotone (n : int) (j : int) : int list =
  List.init (n + 2) (fun k -> if k <= j then k else k - 1)

(* the positions k with mu k = mu (k + 1), as a decreasing list, for a
   list mu that starts at position j: the degeneracy operator of the
   surjective part of mu; by recursion on the list *)
let rec monotone_repeats (j : int) (mu : int list) : int list =
  match mu with
  | a :: (b :: _ as rest) ->
    monotone_repeats (j + 1) rest @ (if a = b then [j] else [])
  | [_] | [] -> []

(* the abstract n-simplex s_(n-1) ... s_0 of the base point *)
let degenerate_base_point (s : simplicial_set) (n : int)
  : abstract_simplex =
  Absm (Dgop (List.init n (fun k -> n - 1 - k)), base_point s)

(* the normalized chain complex of a simplicial set: its generators in
   degree n are the Gmsm x for the non-degenerate n-simplices x, and
   d x = sum (-1)^i d_i x over the non-degenerate faces.  Kenzo: the
   chain complex structure of a simplicial set, face-bndr *)
let chains (s : simplicial_set) : chain_complex =
  let member n g =
    match g with
    | Gmsm x -> simplicial_member s n x
    | Symbol _ | Tnpr _ | Con0 _ | Con1 _ | Bcnb _ | Bcnc _ | Bcnd _
    | Abar _ | Allp _ -> false in
  let d n g =
    match g with
    | Gmsm x ->
      if n <= 0 then zero_combination (n - 1)
      else
        combination_of_terms (n - 1)
          (List.filter_map (fun i ->
               match face s i n x with
               | Absm (Dgop [], y) -> Some (sign_power i, Gmsm y)
               | Absm (Dgop (_ :: _), _) -> None)
              (List.init (n + 1) (fun i -> i)))
    | Symbol _ | Tnpr _ | Con0 _ | Con1 _ | Bcnb _ | Bcnc _ | Bcnd _
    | Abar _ | Allp _ -> invalid_arg "chains: not a simplex" in
  chain_complex (simplicial_set_name s) member d

(* the normalized chain complex with a basis of non-degenerate simplices
   in each dimension *)
let effective_chains (s : simplicial_set) (simplex_basis : int -> simplex list)
  : effective_chain_complex =
  effective_chain_complex (chains s)
    (fun n -> List.map (fun x -> Gmsm x) (simplex_basis n))

(* the generator of an abstract n-simplex in the normalized chain
   complex: zero if it is degenerate *)
let abstract_chain (n : int) (Absm (d, x)) : combination =
  if degeneracy_is_identity d then generator_combination n (Gmsm x)
  else zero_combination n

(* Smmr (source, target, f) is a simplicial map: f n x is the image of
   the non-degenerate n-simplex x, an abstract n-simplex of target.
   Invariant: f commutes with the faces, and maps the base point to the
   base point.  Kenzo: simplicial-mrph *)
type simplicial_map =
  Smmr of simplicial_set * simplicial_set
          * (int -> simplex -> abstract_simplex)

(* the image of an abstract n-simplex under a simplicial map *)
let apply_simplicial_map (Smmr (_, _, f)) (n : int) (Absm (d, x))
  : abstract_simplex =
  degenerate d (f (n - degeneracy_length d) x)

(* the chain map of a simplicial map between the normalized chain
   complexes, with the given chain complexes of source and target *)
let simplicial_chain_map (source : chain_complex) (target : chain_complex)
    (Smmr (_, _, f)) : linear_map =
  map_on_generators source target 0 (fun n g ->
      match g with
      | Gmsm x -> abstract_chain n (f n x)
      | Symbol _ | Tnpr _ | Con0 _ | Con1 _ | Bcnb _ | Bcnc _ | Bcnd _
      | Abar _ | Allp _ -> invalid_arg "simplicial_chain_map: not a simplex")

(* the shuffle sign of a set S of degeneracy indices against its
   complement T in [0, top]: (-1) to the number of pairs s in S, t in T
   with s > t.  Kenzo: shuffle-sign *)
let shuffle_sign (s : int list) (t : int list) : int =
  sign_power
    (List.fold_left (fun acc x ->
         acc + List.length (List.filter (fun y -> y < x) t)) 0 s)

(* the subsets of [0, n - 1] with k elements, as decreasing lists *)
let rec subsets_of_size (n : int) (k : int) : int list list =
  (* by recursion on n *)
  if k = 0 then [[]]
  else if k < 0 || n < k then []
  else
    List.map (fun l -> (n - 1) :: l) (subsets_of_size (n - 1) (k - 1))
    @ subsets_of_size (n - 1) k

(* the complement of a subset (a decreasing list) of [0, n - 1], as a
   decreasing list *)
let complement_indices (n : int) (s : int list) : int list =
  List.filter (fun x -> not (List.mem x s)) (List.init n (fun k -> n - 1 - k))

(* the canonical comparison of simplices, re-exported for the
   constructions that sort simplices *)
let sort_simplices (l : simplex list) : simplex list =
  List.sort_uniq compare_simplex l
