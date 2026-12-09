(* The Eilenberg-MacLane spaces K(Z, n) and K(Z/m, n): K(pi, 1) as the
   nerve of the cyclic group pi, an abelian simplicial group, and
   K(pi, n + 1) = W-bar K(pi, n).  K(Z, 1) has the effective homology of
   the circle.  Kenzo: k-pi-n.lisp.

   The modulus m is 0 for Z.  An n-simplex of the nerve is a list
   [a1; ...; an] of elements of pi (bar notation), with
     d_0 [a1; ...; an] = [a2; ...; an],
     d_i [a1; ...; an] = [a1; ...; ai + a(i+1); ...; an]   (0 < i < n),
     d_n [a1; ...; an] = [a1; ...; a(n-1)],
     s_i [a1; ...; an] = [a1; ...; ai; 0; a(i+1); ...; an];
   the non-degenerate ones are the Nerve lists without zeros, and the
   group law is the componentwise sum. *)

open Integers
open Datatypes
open Combinations
open Chain_complexes
open Reductions
open Simplicial_sets
open Simplicial_groups
open Spaces
open Finite_simplicial_sets
open Classifying_spaces

(* the representative in [0, m) of an integer modulo m (m > 0), or the
   integer itself for m = 0 *)
let reduce_modulo (m : int) (a : int) : int =
  if m = 0 then a
  else
    let r = remainder_int a m in
    if r < 0 then add_int r m else r

(* the abstract simplex of a list of elements: the zeros at the
   (0-based) positions j are the degeneracy indices j.  Kenzo:
   z-bar-absm *)
let nerve_simplex (l : int list) : abstract_simplex =
  let zeros =
    List.filter_map (fun (j, a) -> if a = 0 then Some j else None)
      (List.mapi (fun j a -> (j, a)) l) in
  Absm (Dgop (List.rev zeros), Nerve (List.filter (fun a -> a <> 0) l))

(* the loop of nerve_list over the positions j, j + 1, ..., n - 1: a
   zero at the positions in k, and otherwise the next element of l.  By
   recursion on n - j *)
let rec nerve_list_loop (n : int) (k : int list) (j : int) (l : int list)
  : int list =
  if j >= n then []
  else if List.mem j k then 0 :: nerve_list_loop n k (j + 1) l
  else
    match l with
    | a :: l' -> a :: nerve_list_loop n k (j + 1) l'
    | [] -> invalid_arg "nerve_list: too short"

(* the list of elements of an abstract n-simplex of the nerve.  Kenzo:
   z-absm-bar *)
let nerve_list (n : int) (Absm (Dgop k, x)) : int list =
  match x with
  | Nerve l -> nerve_list_loop n k 0 l
  | Cell _ | Vertices _ | Crpr _ | Loop _ | Gbar _ ->
    invalid_arg "nerve_list: not a nerve simplex"

(* the list l, which starts at position j, with the elements of the
   positions i - 1 and i added modulo m.  By recursion on l *)
let rec nerve_merge (m : int) (i : int) (j : int) (l : int list)
  : int list =
  match l with
  | a :: b :: l' when j = i - 1 -> reduce_modulo m (add_int a b) :: l'
  | a :: l' -> a :: nerve_merge m i (j + 1) l'
  | [] -> []

(* the nerve K(pi, 1) of the cyclic group pi = Z/m (Z for m = 0, m >= 0),
   as an abelian simplicial group.  Kenzo: k-z-1, k-z2-1 *)
let nerve_group (m : int) : abelian_simplicial_group =
  if m < 0 then invalid_arg "nerve_group: negative modulus"
  else
    let member n x =
      match x with
      | Nerve l ->
        List.length l = n
        && List.for_all (fun a -> a <> 0 && (m = 0 || (0 < a && a < m))) l
      | Cell _ | Vertices _ | Crpr _ | Loop _ | Gbar _ -> false in
    let face i n x =
      match x with
      | Nerve l ->
        if i = 0 then nerve_simplex (List.tl l)
        else if i = n then
          nerve_simplex (List.filteri (fun j _ -> j < n - 1) l)
        else nerve_simplex (nerve_merge m i 0 l)
      | Cell _ | Vertices _ | Crpr _ | Loop _ | Gbar _ ->
        invalid_arg "nerve_group: not a nerve simplex" in
    let name = if m = 0 then "K(Z,1)" else "K(Z/" ^ string_of_int m ^ ",1)" in
    let x = simplicial_set name member (Nerve []) face in
    let product n a b =
      nerve_simplex
        (List.map2 (fun u v -> reduce_modulo m (add_int u v))
           (nerve_list n a) (nerve_list n b)) in
    let inverse n a =
      nerve_simplex
        (List.map (fun u -> reduce_modulo m (negate_int u))
           (nerve_list n a)) in
    Sab (simplicial_group x product inverse)

(* the reduction of C K(Z, 1) to the chains of the circle S^1 (Cell "*"
   and Cell "s1"): f [a] = a s1, g s1 = [1], and
     h [k | w] = - sum_(0 < i < k) [1 | i | w]    (k > 0),
     h [k | w] = sum_(k <= i < 0) [1 | i | w]     (k < 0).
   Kenzo: kz1-rdct *)
let circle_reduction (ckz : chain_complex) (circle : chain_complex)
  : reduction =
  let f =
    map_on_generators ckz circle 0 (fun n x ->
        match n, x with
        | 0, _ -> generator_combination 0 (Gmsm (Cell "*"))
        | 1, Gmsm (Nerve [a]) ->
          scale_combination a (generator_combination 1 (Gmsm (Cell "s1")))
        | _ -> zero_combination n) in
  let g =
    map_on_generators circle ckz 0 (fun n x ->
        match n, x with
        | 0, _ -> generator_combination 0 (Gmsm (Nerve []))
        | 1, _ -> generator_combination 1 (Gmsm (Nerve [1]))
        | _ -> zero_combination n) in
  let h =
    map_on_generators ckz ckz 1 (fun n x ->
        match x with
        | Gmsm (Nerve (k :: w)) ->
          combination_of_terms (n + 1)
            (if k > 0 then
               List.init (k - 1) (fun j ->
                   (-1, Gmsm (Nerve (1 :: (j + 1) :: w))))
             else
               List.init (- k) (fun j ->
                   (1, Gmsm (Nerve (1 :: (k + j) :: w)))))
        | _ -> zero_combination (n + 1)) in
  reduction ckz circle f g h

(* the lists of n nonzero elements of Z/m, m > 0: the (m - 1)^n
   non-degenerate n-simplices of the nerve (for n >= 0; [[]] for
   n < 0, so that the recursion ends).  By recursion on n *)
let rec nerve_lists (m : int) (n : int) : int list list =
  if n <= 0 then [[]]
  else
    List.concat_map (fun l -> List.init (m - 1) (fun a -> (a + 1) :: l))
      (nerve_lists m (n - 1))

(* the space K(Z/m, 1) (K(Z, 1) for m = 0) and its group: for m = 0 with
   the effective homology of the circle, for m > 0 effective, with the
   (m - 1)^n lists of nonzero elements as basis in dimension n.
   Kenzo: k-z-1 with kz1-efhm, k-z2-1 (r-proj-space) *)
let nerve_space (m : int) : abelian_simplicial_group * space =
  let (Sab g) as ag = nerve_group m in
  let x = group_simplicial_set g in
  if m = 0 then
    let ckz = chains x in
    let circle = space_chains (sphere 1) in
    let ecircle = efhm_effective (space_efhm (sphere 1)) in
    (ag,
     Space (x, Efhm (equivalence_of_reduction (circle_reduction ckz circle),
                     ecircle)))
  else
    (ag,
     effective_space x (fun n ->
         if n < 0 then []
         else sort_simplices (List.map (fun l -> Nerve l) (nerve_lists m n))))

(* the Eilenberg-MacLane spaces K(Z/m, 1), ..., K(Z/m, n) (K(Z, i) for
   m = 0), n >= 1, with their abelian simplicial groups: iterated
   classifying spaces of the nerve.  By recursion on n.  Kenzo: k-z,
   k-z2 *)
let rec eilenberg_maclane_tower (m : int) (n : int)
  : (abelian_simplicial_group * space) list =
  if n < 1 then invalid_arg "eilenberg_maclane_tower: n < 1"
  else if n = 1 then [nerve_space m]
  else
    let tower = eilenberg_maclane_tower m (n - 1) in
    let ((Sab g) as ag, s) = List.nth tower (n - 2) in
    tower @ [(classifying_group ag, classifying_space g s)]

(* the space K(Z/m, n) with its group (m >= 0, n >= 1) *)
let eilenberg_maclane_group_space (m : int) (n : int)
  : abelian_simplicial_group * space =
  if m < 0 || n < 1 then
    invalid_arg "eilenberg_maclane_group_space: arguments"
  else List.nth (eilenberg_maclane_tower m n) (n - 1)

(* the space K(Z/m, n) (K(Z, n) for m = 0; m >= 0, n >= 1) *)
let eilenberg_maclane_space (m : int) (n : int) : space =
  if m < 0 || n < 1 then invalid_arg "eilenberg_maclane_space: arguments"
  else snd (eilenberg_maclane_group_space m n)
