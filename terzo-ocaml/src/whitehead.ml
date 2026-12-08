(* The fibrations of the Whitehead tower and the homotopy groups of simply
   connected spaces with effective homology.  Kenzo: whitehead.lisp,
   k-pi-n.lisp (gmsm-cocycle, z-cocycle-gbar, z-cocycle-gbar-head and the
   Z/2 versions).

   A d-simplex of K(pi, n) = W-bar K(pi, n - 1) is determined by a
   normalized n-cocycle on the standard simplex Delta^d with values in
   pi, and the cocycle by its values on the n-faces whose first two
   vertices are consecutive (Kenzo's "interesting faces").  Faces of
   Delta^d are increasing lists of vertices. *)

open Integers
open Datatypes
open Order
open Memo
open Chain_complexes
open Reductions
open Simplicial_sets
open Simplicial_groups
open Spaces
open Twisted_products
open Classifying_spaces
open Eilenberg_maclane_spaces
open Cohomology

(* the fundamental n-simplex of K(Z/m, n) (n >= 1) with the value v
   (v <> 0): [v] for n = 1, and otherwise the list of the fundamental
   (n-1)-simplex followed by the units.  By recursion on n.  Kenzo:
   z-fundamental-gmsm, z2-fundamental-gmsm *)
let rec fundamental_simplex (n : int) (v : int) : simplex =
  if n <= 1 then Nerve [v]
  else
    let base = if n = 2 then Nerve [] else Gbar [] in
    Gbar (Absm (Dgop [], fundamental_simplex (n - 1) v)
          :: List.init (n - 1) (fun i ->
              let k = n - 2 - i in
              Absm (Dgop (List.init k (fun t -> k - 1 - t)), base)))

(* the (n-1)-cocycle on Delta^(d-1) that gives the first element of the
   list of the simplex of the n-cocycle c on Delta^d:
   c2 s = c (s @ [d]) when d - 1 is in s, and
   c2 s = c (s @ [d]) - c (s @ [d - 1]) otherwise *)
let head_cocycle (m : int) (d : int) (c : int list -> int) (s : int list)
  : int =
  let up = c (s @ [d]) in
  if List.mem (d - 1) s then up
  else reduce_modulo m (subtract_int up (c (s @ [d - 1])))

(* the d-simplex of K(Z/m, n) (1 <= n <= d; Invalid_argument
   otherwise) of the n-cocycle c on Delta^d, given on the faces whose
   first two vertices are consecutive; group i is the simplicial group
   K(Z/m, i).  By recursion on d.  Kenzo: z-cocycle-gbar,
   z2-cocycle-gbar *)
let rec cocycle_simplex (group : int -> simplicial_group) (m : int) (n : int)
    (d : int) (c : int list -> int) : abstract_simplex =
  if n < 1 || d < n then invalid_arg "cocycle_simplex: n < 1 or d < n"
  else if n = 1 then
    nerve_simplex (List.init d (fun j -> reduce_modulo m (c [j; j + 1])))
  else if n = d then
    let v = reduce_modulo m (c (List.init (d + 1) (fun i -> i))) in
    if v = 0 then Absm (Dgop (List.init d (fun k -> d - 1 - k)), Gbar [])
    else Absm (Dgop [], fundamental_simplex n v)
  else
    let g = group (n - 1) in
    let head = cocycle_simplex group m (n - 1) (d - 1) (head_cocycle m d c) in
    let tail = cocycle_simplex group m n (d - 1) c in
    normalize_gbar g (head :: gbar_list g (d - 1) tail)

(* the first element of the list of the d-simplex of K(Z/m, n) (n >= 2)
   of the n-cocycle c on Delta^d, an abstract (d-1)-simplex of
   K(Z/m, n - 1).  Kenzo: z-cocycle-gbar-head, z2-cocycle-gbar-head *)
let cocycle_head (group : int -> simplicial_group) (m : int) (n : int)
    (d : int) (c : int list -> int) : abstract_simplex =
  if n = d then
    let v = reduce_modulo m (c (List.init (d + 1) (fun i -> i))) in
    if v = 0 then simplicial_unit (group (n - 1)) (d - 1)
    else Absm (Dgop [], fundamental_simplex (d - 1) v)
  else cocycle_simplex group m (n - 1) (d - 1) (head_cocycle m d c)

(* the face of an abstract d-simplex of x with the given vertices: the
   other vertices are removed from the highest down, so that the face
   index of a vertex is the vertex *)
let simplex_face (x : simplicial_set) (d : int) (a : abstract_simplex)
    (vertices : int list) : abstract_simplex =
  let missing =
    List.filter (fun v -> not (List.mem v vertices))
      (List.init (d + 1) (fun k -> d - k)) in
  fst (List.fold_left (fun (a, k) v -> (abstract_face x v k a, k - 1))
         (a, d) missing)

(* the twisting operator X -> K(Z/m, n - 1) of the cohomology class of
   the n-cocycle c of X with values in Z/m (n >= 2): tau x is the first
   element of the list of the simplex of K(Z/m, n) of the cocycle
   induced on the simplex x (the values of c on its faces), and the unit
   in dimensions below n.  Kenzo: z-whitehead, z2-whitehead *)
let whitehead_twisting (x : simplicial_set) (group : int -> simplicial_group)
    (m : int) (n : int) (c : simplex -> int) : twisting_operator =
  let g = group (n - 1) in
  Twist (x, g, memo_int_simplex (fun d s ->
      if d < n then simplicial_unit g (d - 1)
      else
        cocycle_head group m n d (fun vertices ->
            match simplex_face x d (Absm (Dgop [], s)) vertices with
            | Absm (Dgop [], y) -> c y
            | Absm (Dgop (_ :: _), _) -> 0)))

(* the fibration of the Whitehead tower that kills a cyclic summand of
   the first nonzero homology group H_n(X) in positive degrees of a
   space X (n >= 2; X is (n - 1)-connected, so that H_n(X) = pi_n(X)):
   a cyclic summand Z/m of H_n(X) (Z for m = 0) is given by a cohomology
   class, and its cocycle on X, c (rf (lg x)) with the reductions of the
   effective homology of X, gives the twisting operator
   X -> K(Z/m, n - 1).  Returns the twisting operator and the space
   K(Z/m, n - 1) (n >= 2).  Kenzo: chml-clss, z-whitehead,
   z2-whitehead *)
let whitehead_fibration (sx : space) (n : int)
  : twisting_operator * space =
  let (Space (x, Efhm (Hmeq (l, r), b))) = sx in
  let (m, coch) = cohomology_class b n in
  let tower = eilenberg_maclane_tower m (n - 1) in
  let group i = let (Sab g, _) = List.nth tower (i - 1) in g in
  let (_, kspace) = List.nth tower (n - 2) in
  let lg = reduction_g l and rf = reduction_f r in
  let c =
    memo_simplex (fun y ->
        evaluate_cochain coch
          (apply_map rf (apply_map_generator lg n (Gmsm y)))) in
  (whitehead_twisting x group m n c, kspace)

(* the next stage of the Whitehead tower: the total space
   X x_tau K(Z/m, n - 1) of the fibration of whitehead_fibration, which
   has the homotopy groups of X except that the summand Z/m of
   pi_n(X) is killed.  Kenzo: fibration-total *)
let whitehead_stage (sx : space) (n : int) : space =
  let (tau, kspace) = whitehead_fibration sx n in
  fibration_total_space tau sx kspace

(* whether an abelian group is zero *)
let is_zero_group (Ab (r, t)) : bool =
  r = 0 && (match t with [] -> true | _ :: _ -> false)

(* the climb of homotopy_group up to degree k: from the given stage, in
   degree j, the stage is replaced by its next stage in degree j as long
   as H_j is not zero, and then j goes up, until j = k.  Termination (for
   a simply connected stage): in each degree j, every stage lowers (rank
   of H_j, order of the torsion of H_j) lexicographically; the recursion
   is a tail call *)
let rec whitehead_climb (k : int) (stage : space) (j : int) : space =
  if j >= k then stage
  else if is_zero_group (space_homology stage j) then
    whitehead_climb k stage (j + 1)
  else whitehead_climb k (whitehead_stage stage j) j

(* the homotopy group pi_k(X) (k >= 2) of a simply connected space X
   with effective homology: the Whitehead tower is climbed, killing the
   homology in degrees 2, ..., k - 1 one cyclic summand at a time, and
   then pi_k(X) = H_k of the stage reached (Hurewicz).  That X is simply
   connected is a hypothesis; the necessary conditions H_0(X) = Z (X is
   connected: otherwise the climb need not end) and H_1(X) = 0 are
   checked (Invalid_argument otherwise).  Termination: in each degree j,
   every stage lowers (rank of H_j, order of the torsion of H_j)
   lexicographically.  Kenzo: the procedure of the handbook, chapter
   "Homotopy groups" *)
let homotopy_group (sx : space) (k : int) : abelian_group =
  if k < 2 then invalid_arg "homotopy_group: k < 2"
  else if not (equal_abelian_group (space_homology sx 0) (Ab (1, []))) then
    invalid_arg "homotopy_group: X is not connected"
  else if not (is_zero_group (space_homology sx 1)) then
    invalid_arg "homotopy_group: H_1 is not zero"
  else space_homology (whitehead_climb k sx 2) k
