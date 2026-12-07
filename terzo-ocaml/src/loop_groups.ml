(* Kan's loop group G X of a simplicial set X (a model of the loop space
   when X is reduced), and its canonical twisting operator X -> G X.
   Kenzo: loop-spaces.lisp, ls-twisted-products.lisp.

   An n-simplex of G X is a word x1^e1 ... xk^ek in the free group on the
   (n+1)-simplices of X that are not in the image of s_n, with s_n of the
   base point as the unit.  A non-degenerate n-simplex is Loop l with l
   such a reduced word whose letters have no degeneracy index in common;
   any n-simplex is Absm (s_C, Loop l). *)

open Integers
open Datatypes
open Order
open Simplicial_sets
open Simplicial_groups

(* whether two letters are equal *)
let equal_letter (a : abstract_simplex) (b : abstract_simplex) : bool =
  equal_abstract_simplex a b

(* the reversed reduced word rev with the letter x^e appended at its end
   (the head of rev), cancelling with the last letter: the free group
   reduction as a stack.  Kenzo: apowr-niloop *)
let push_letter (rev : (abstract_simplex * int) list)
    ((x, e) : abstract_simplex * int) : (abstract_simplex * int) list =
  if e = 0 then rev
  else
    match rev with
    | (y, f) :: rest when equal_letter x y ->
      let s = add_int e f in
      if s = 0 then rest else (y, s) :: rest
    | _ -> (x, e) :: rev

(* the reduced word of a list of letters, by pushing them one by one *)
let reduce_word (l : (abstract_simplex * int) list)
  : (abstract_simplex * int) list =
  List.rev (List.fold_left push_letter [] l)

(* the abstract n-simplex of G X of a reduced word of (n+1)-simplices:
   the degeneracy common to all letters is extracted.  Kenzo:
   normalize-loop *)
let normalize_loop (n : int) (l : (abstract_simplex * int) list)
  : abstract_simplex =
  match l with
  | [] -> Absm (Dgop (List.init n (fun k -> n - 1 - k)), Loop [])
  | (Absm (Dgop d0, _), _) :: _ ->
    let common =
      List.filter (fun i ->
          List.for_all (fun (Absm (Dgop d, _), _) -> List.mem i d) l)
        d0 in
    let rest d =
      List.filter_map (fun x ->
          if List.mem x common then None
          else Some (x - List.length (List.filter (fun c -> c < x) common)))
        d in
    Absm (Dgop common,
          Loop (List.map (fun (Absm (Dgop d, x), e) ->
              (Absm (Dgop (rest d), x), e)) l))

(* the word of an abstract n-simplex of G X, with the degeneracy applied
   to each letter.  Kenzo: unnormalize-loop *)
let loop_word (Absm (d, x)) : (abstract_simplex * int) list =
  match x with
  | Loop l -> List.map (fun (a, e) -> (degenerate d a, e)) l
  | Cell _ | Vertices _ | Nerve _ | Crpr _ | Gbar _ ->
    invalid_arg "loop_word: not a loop"

(* whether the abstract (n+1)-simplex a is in the image of s_n *)
let last_degenerate (n : int) (Absm (d, _)) : bool =
  List.mem n (degeneracy_indices d)

(* the letters of the i-th face (i < n) of the letter x^e of a loop of
   dimension n: d_i x, or nothing if it is in the image of s_(n-1).
   Kenzo: apowr-face4 *)
let letter_face (x : simplicial_set) (i : int) (n : int)
    ((a, e) : abstract_simplex * int) : (abstract_simplex * int) list =
  let b = abstract_face x i (n + 1) a in
  if last_degenerate (n - 1) b then [] else [(b, e)]

(* the letters of the n-th face of the letter a^e of a loop of dimension
   n: (d_(n+1) a)^-1 (d_n a), to the power e, with the letters in the
   image of s_(n-1) omitted.  Kenzo: apowr-lastface4 *)
let letter_last_face (x : simplicial_set) (n : int)
    ((a, e) : abstract_simplex * int) : (abstract_simplex * int) list =
  let a1 = abstract_face x n (n + 1) a
  and a2 = abstract_face x (n + 1) (n + 1) a in
  let unit1 = last_degenerate (n - 1) a1
  and unit2 = last_degenerate (n - 1) a2 in
  if unit1 && unit2 then []
  else if unit1 then [(a2, - e)]
  else if unit2 then [(a1, e)]
  else if equal_letter a1 a2 then []
  else if e > 0 then
    List.concat (List.init e (fun _ -> [(a2, -1); (a1, 1)]))
  else List.concat (List.init (- e) (fun _ -> [(a1, -1); (a2, 1)]))

(* whether neighbouring letters of a word differ; by recursion on the
   word *)
let rec word_is_reduced (l : (abstract_simplex * int) list) : bool =
  match l with
  | (a, _) :: ((b, _) :: _ as l') ->
    not (equal_letter a b) && word_is_reduced l'
  | [_] | [] -> true

(* the loop group G X of a simplicial set X.  Membership:
   Loop l in dimension n, l a reduced word of abstract (n+1)-simplices
   of X not in the image of s_n, with nonzero exponents and no
   degeneracy index common to all letters.  Faces: d_i on each letter
   for i < n, and the last face as in letter_last_face.  Kenzo:
   loop-space *)
let loop_group (x : simplicial_set) : simplicial_group =
  let member n s =
    match s with
    | Loop l ->
      n >= 0
      && List.for_all (fun ((Absm (d, _) as a), e) ->
          e <> 0 && abstract_member x (n + 1) a
          && not (List.mem n (degeneracy_indices d))) l
      && word_is_reduced l
      && not (List.exists (fun i ->
          List.for_all (fun (Absm (d, _), _) ->
              List.mem i (degeneracy_indices d)) l)
          (List.init n (fun i -> i)))
    | Cell _ | Vertices _ | Nerve _ | Crpr _ | Gbar _ -> false in
  let face i n s =
    match s with
    | Loop l ->
      let letters =
        if i < n then List.concat_map (letter_face x i n) l
        else List.concat_map (letter_last_face x n) l in
      normalize_loop (n - 1) (reduce_word letters)
    | Cell _ | Vertices _ | Nerve _ | Crpr _ | Gbar _ ->
      invalid_arg "loop_group: not a loop" in
  let set = simplicial_set ("G" ^ simplicial_set_name x) member (Loop []) face
  in
  (* the product of words reduces at the junction; by recursion on the
     length of the first word.  Kenzo: loop-space-grml-sintr *)
  let product n a b =
    normalize_loop n (reduce_word (loop_word a @ loop_word b)) in
  let inverse n a =
    normalize_loop n
      (List.rev_map (fun (y, e) -> (y, negate_int e)) (loop_word a))
  in
  simplicial_group set product inverse

(* the canonical twisting operator X -> G X: tau x is the one-letter word
   x of dimension n - 1.  Kenzo: the twisting of twisted-crts-prdc
   (absm-loopabsm) *)
let canonical_twisting (x : simplicial_set) (g : simplicial_group)
  : twisting_operator =
  Twist (x, g, fun _ y -> Absm (Dgop [], Loop [(Absm (Dgop [], y), 1)]))
