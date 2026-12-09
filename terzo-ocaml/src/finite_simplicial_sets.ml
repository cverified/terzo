(* Finite simplicial sets given by tables, spheres, Moore spaces and the
   standard simplices.  Kenzo: special-smsts.lisp, delta.lisp. *)

open Integers
open Datatypes
open Order
open Simplicial_sets
open Spaces

(* the simplicial set given by a table of entries (n, name, faces): the
   non-degenerate n-simplex Cell name with the faces d_0, ..., d_n (for
   n >= 1; vertices have no faces).  The base point is the first vertex
   of the table.  Invariant (valid_table, checked by finite_space, not
   here): the dimensions are nonnegative, no two entries have the same
   dimension and name, there is a vertex, a vertex has the empty list of
   faces and an n-simplex n + 1 faces, the faces are abstract
   (n-1)-simplices of the table, and the simplicial identities hold.
   Kenzo: build-finite-ss *)
let finite_simplicial_set (name : string)
    (table : (int * string * abstract_simplex list) list) : simplicial_set =
  let base =
    match List.find_opt (fun (n, _, _) -> n = 0) table with
    | Some (_, v, _) -> Cell v
    | None -> invalid_arg "finite_simplicial_set: no vertex" in
  let lookup n x =
    match x with
    | Cell c ->
      List.find_opt (fun (m, d, _) -> m = n && compare_string c d = 0) table
    | Vertices _ | Nerve _ | Crpr _ | Loop _ | Gbar _ -> None in
  let member n x =
    match lookup n x with Some _ -> true | None -> false in
  let face i n x =
    match lookup n x with
    | Some (_, _, faces) ->
      (match List.nth_opt faces i with
       | Some a -> a
       | None -> invalid_arg "finite_simplicial_set: face index")
    | None -> invalid_arg "finite_simplicial_set: not a simplex" in
  simplicial_set name member base face

(* whether a table gives a simplicial set: the dimensions are
   nonnegative, there is a vertex, no two entries have the same
   dimension and name, a vertex has the empty list of faces and an
   n-simplex n + 1 faces, the faces of an n-simplex are abstract
   (n-1)-simplices of the table, and d_i d_j = d_(j-1) d_i on each
   n-simplex for i < j (n >= 2; the other simplicial identities hold by
   the definition of the faces of degenerate simplices).  The conditions
   are tested in this order, so that the simplicial set of the table is
   only built when it has a vertex, and faces are only computed for
   simplices of the table *)
let valid_table (table : (int * string * abstract_simplex list) list)
  : bool =
  List.for_all (fun (n, _, _) -> n >= 0) table
  && List.exists (fun (n, _, _) -> n = 0) table
  && for_all_pairs
       (fun (m, c, _) (n, d, _) -> not (m = n && compare_string c d = 0))
       table
  && List.for_all
       (fun (n, _, faces) ->
         if n = 0 then (match faces with [] -> true | _ :: _ -> false)
         else List.length faces = n + 1)
       table
  && (let x = finite_simplicial_set "" table in
      List.for_all
        (fun (n, _, faces) -> List.for_all (abstract_member x (n - 1)) faces)
        table
      && List.for_all
           (fun (n, _, faces) ->
             n < 2
             || List.for_all
                  (fun j ->
                    List.for_all
                      (fun i ->
                        equal_abstract_simplex
                          (abstract_face x i (n - 1) (List.nth faces j))
                          (abstract_face x (j - 1) (n - 1)
                             (List.nth faces i)))
                      (List.init j (fun i -> i)))
                  (List.init (n + 1) (fun j -> j)))
           table)

(* the basis of non-degenerate n-simplices of a table *)
let table_basis (table : (int * string * abstract_simplex list) list)
    (n : int) : simplex list =
  sort_simplices
    (List.filter_map (fun (m, c, _) -> if m = n then Some (Cell c) else None)
       table)

(* the space of a finite simplicial set given by a table, which must be
   valid (valid_table) *)
let finite_space (name : string)
    (table : (int * string * abstract_simplex list) list) : space =
  if not (valid_table table) then
    invalid_arg "finite_space: the table is not valid (valid_table)"
  else
    effective_space (finite_simplicial_set name table) (table_basis table)

(* the abstract n-simplex s_(n-1) ... s_0 of a vertex *)
let degenerate_vertex (n : int) (v : string) : abstract_simplex =
  Absm (Dgop (List.init n (fun k -> n - 1 - k)), Cell v)

(* the sphere S^n (n >= 1): the base point Cell "*" and one
   non-degenerate n-simplex Cell ("s" ^ n), all of whose faces are the
   degenerate base point.  Kenzo: sphere *)
let sphere (n : int) : space =
  if n < 1 then invalid_arg "sphere: dimension"
  else
    finite_space ("S" ^ string_of_int n)
      [(0, "*", []);
       (n, "s" ^ string_of_int n,
        List.init (n + 1) (fun _ -> degenerate_vertex (n - 1) "*"))]

(* the Moore space M(Z/m, n) (n >= 2, 2 <= 2m <= n + 2): the base point,
   an n-simplex Cell ("m" ^ n) whose faces are the base point, and an
   (n+1)-simplex Cell ("n" ^ (n+1)) whose faces of even index < 2m are
   Cell ("m" ^ n) and whose other faces are the base point, so that
   d n = m m.  Kenzo: moore *)
let moore (m : int) (n : int) : space =
  if n < 2 || m < 1 || 2 * m > n + 2 then invalid_arg "moore: arguments"
  else
    let mn = "m" ^ string_of_int n and nn = "n" ^ string_of_int (n + 1) in
    finite_space ("M(Z/" ^ string_of_int m ^ "," ^ string_of_int n ^ ")")
      [(0, "*", []);
       (n, mn, List.init (n + 1) (fun _ -> degenerate_vertex (n - 1) "*"));
       (n + 1, nn,
        List.init (n + 2) (fun i ->
            if remainder_int i 2 = 0 && i < 2 * m then Absm (Dgop [], Cell mn)
            else degenerate_vertex n "*"))]

(* whether a list is strictly increasing with a last element at most k;
   by recursion on the list *)
let rec increasing_bounded (k : int) (l : int list) : bool =
  match l with
  | a :: (b :: _ as l') -> a < b && increasing_bounded k l'
  | [a] -> a <= k
  | [] -> true

(* whether a list of vertices is strictly increasing, nonnegative and at
   most k *)
let increasing_vertices (k : int) (l : int list) : bool =
  increasing_bounded k l && (match l with [] -> true | a :: _ -> a >= 0)

(* the i-th face of a simplex of Delta: the i-th vertex removed *)
let vertices_face (i : int) (l : int list) : int list =
  List.filteri (fun j _ -> j <> i) l

(* the standard simplex Delta^k: the non-degenerate n-simplices are the
   Vertices [v0; ...; vn] with 0 <= v0 < ... < vn <= k and n >= 0.
   Kenzo: delta (with a bound on the vertices).  Precondition: k >= 0 *)
let delta_set (k : int) : simplicial_set =
  let member n x =
    match x with
    | Vertices l ->
      n >= 0 && List.length l = n + 1 && increasing_vertices k l
    | Cell _ | Nerve _ | Crpr _ | Loop _ | Gbar _ -> false in
  let face i _ x =
    match x with
    | Vertices l -> Absm (Dgop [], Vertices (vertices_face i l))
    | Cell _ | Nerve _ | Crpr _ | Loop _ | Gbar _ ->
      invalid_arg "delta: not a simplex of Delta" in
  if k < 0 then invalid_arg "delta_set: negative dimension"
  else simplicial_set ("Delta" ^ string_of_int k) member (Vertices [0]) face

(* the subsets of [0, k] with n + 1 elements, increasing *)
let vertex_subsets (k : int) (n : int) : int list list =
  List.map List.rev (subsets_of_size (k + 1) (n + 1))

(* the standard simplex Delta^k as a space *)
let delta (k : int) : space =
  effective_space (delta_set k)
    (fun n ->
      if n < 0 || n > k then []
      else
        sort_simplices
          (List.map (fun l -> Vertices l) (vertex_subsets k n)))
