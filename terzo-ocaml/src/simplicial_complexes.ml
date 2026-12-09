(* Finite simplicial complexes, given by their facets: subcomplexes of
   Delta with Vertices simplices, so that simplicial homology can be
   compared with the singular homology of the polyhedron; Kenzo has no
   such file. *)

open Datatypes
open Simplicial_sets
open Spaces
open Finite_simplicial_sets

(* whether a list of facets describes a finite simplicial complex: it is
   not empty, and every facet is a nonempty strictly increasing list of
   nonnegative vertices *)
let valid_facets (fs : int list list) : bool =
  (match fs with [] -> false | _ :: _ -> true)
  && List.for_all
       (fun f ->
         (match f with [] -> false | _ :: _ -> true)
         && increasing_vertices (List.fold_left max 0 f) f)
       fs

(* the largest vertex of a list of facets (0 for none) *)
let largest_vertex (fs : int list list) : int =
  List.fold_left (fun m f -> List.fold_left max m f) 0 fs

(* whether a list of vertices is a simplex of the complex with the given
   facets: strictly increasing, nonnegative, and every vertex in one
   facet *)
let complex_simplex (fs : int list list) (l : int list) : bool =
  increasing_vertices (largest_vertex fs) l
  && List.exists (fun f -> List.for_all (fun v -> List.mem v f) l) fs

(* the simplicial set of the complex with the given facets: the
   non-degenerate n-simplices are the Vertices l with l a strictly
   increasing list of n + 1 vertices of one facet; the faces are those
   of Delta, and the base point is the first vertex of the first facet.
   Precondition: valid_facets fs *)
let complex_set (fs : int list list) : simplicial_set =
  let member n x =
    match x with
    | Vertices l -> n >= 0 && List.length l = n + 1 && complex_simplex fs l
    | Cell _ | Nerve _ | Crpr _ | Loop _ | Gbar _ -> false in
  let face i _ x =
    match x with
    | Vertices l -> Absm (Dgop [], Vertices (vertices_face i l))
    | Cell _ | Nerve _ | Crpr _ | Loop _ | Gbar _ ->
      invalid_arg "complex_set: not a simplex of the complex" in
  match fs with
  | (v :: _) :: _ -> simplicial_set "complex" member (Vertices [v]) face
  | _ -> invalid_arg "complex_set: no vertex"

(* the increasing sublists of length k of a list (the subsequences); by
   recursion on l *)
let rec sublists_of_length (k : int) (l : int list) : int list list =
  if k = 0 then [[]]
  else
    match l with
    | [] -> []
    | v :: l' ->
      List.map (fun s -> v :: s) (sublists_of_length (k - 1) l')
      @ sublists_of_length k l'

(* the space of the complex with the given facets; its basis in degree
   n: the sublists of length n + 1 of the facets, sorted without
   repetitions.  Precondition: valid_facets fs (checked) *)
let complex_space (fs : int list list) : space =
  if not (valid_facets fs) then
    invalid_arg "complex_space: the facets are not valid (valid_facets)"
  else
    effective_space (complex_set fs) (fun n ->
        if n < 0 then []
        else
          sort_simplices
            (List.concat_map
               (fun f ->
                 List.map (fun l -> Vertices l)
                   (sublists_of_length (n + 1) f))
               fs))
