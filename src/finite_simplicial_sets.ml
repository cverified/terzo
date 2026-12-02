(* Finite simplicial sets given by tables, spheres, Moore spaces and the
   standard simplices.  Kenzo: special-smsts.lisp, delta.lisp. *)

open Datatypes
open Order
open Simplicial_sets
open Spaces

(* the simplicial set given by a table of entries (n, name, faces): the
   non-degenerate n-simplex Cell name with the faces d_0, ..., d_n (for
   n >= 1; vertices have no faces).  The base point is the first vertex
   of the table.  Invariant (checked by the tests, not here): the faces
   are abstract simplices of the table, and the simplicial identities
   hold.  Kenzo: build-finite-ss *)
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

(* the basis of non-degenerate n-simplices of a table *)
let table_basis (table : (int * string * abstract_simplex list) list)
    (n : int) : simplex list =
  sort_simplices
    (List.filter_map (fun (m, c, _) -> if m = n then Some (Cell c) else None)
       table)

(* the space of a finite simplicial set given by a table *)
let finite_space (name : string)
    (table : (int * string * abstract_simplex list) list) : space =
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
            if i land 1 = 0 && i < 2 * m then Absm (Dgop [], Cell mn)
            else degenerate_vertex n "*"))]

(* whether a list of vertices is strictly increasing, nonnegative and at
   most k *)
let increasing_vertices (k : int) (l : int list) : bool =
  let rec increasing l =
    match l with
    | a :: (b :: _ as l') -> a < b && increasing l'
    | [a] -> a <= k
    | [] -> true in
  increasing l && (match l with [] -> true | a :: _ -> a >= 0)

(* the i-th face of a simplex of Delta: the i-th vertex removed *)
let vertices_face (i : int) (l : int list) : int list =
  List.filteri (fun j _ -> j <> i) l

(* the standard simplex Delta^k: the non-degenerate n-simplices are the
   Vertices [v0; ...; vn] with 0 <= v0 < ... < vn <= k.  Kenzo: delta
   (with a bound on the vertices) *)
let standard_simplex_set (k : int) : simplicial_set =
  let member n x =
    match x with
    | Vertices l -> List.length l = n + 1 && increasing_vertices k l
    | Cell _ | Nerve _ | Crpr _ | Loop _ | Gbar _ -> false in
  let face i _ x =
    match x with
    | Vertices l -> Absm (Dgop [], Vertices (vertices_face i l))
    | Cell _ | Nerve _ | Crpr _ | Loop _ | Gbar _ ->
      invalid_arg "standard_simplex: not a simplex of Delta" in
  simplicial_set ("Delta" ^ string_of_int k) member (Vertices [0]) face

(* the subsets of [0, k] with n + 1 elements, increasing *)
let vertex_subsets (k : int) (n : int) : int list list =
  List.map List.rev (subsets_of_size (k + 1) (n + 1))

(* the standard simplex Delta^k as a space *)
let standard_simplex (k : int) : space =
  effective_space (standard_simplex_set k)
    (fun n ->
      if n < 0 || n > k then []
      else
        sort_simplices
          (List.map (fun l -> Vertices l) (vertex_subsets k n)))
