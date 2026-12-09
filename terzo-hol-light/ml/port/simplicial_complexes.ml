(* ========================================================================= *)
(* Finite simplicial complexes, given by their facets: subcomplexes of       *)
(* Delta with Vertices simplices (terzo-ocaml/src/simplicial_complexes.ml),  *)
(* so that simplicial homology can be compared with the singular homology   *)
(* of the polyhedron; Kenzo has no such file.                                *)
(* ========================================================================= *)

needs "port/finite_simplicial_sets.ml";;

(* whether a list of facets describes a finite simplicial complex: it is
   not empty, and every facet is a nonempty strictly increasing list of
   nonnegative vertices *)
let valid_facets = new_definition
  `valid_facets fs <=>
     ~(fs = []) /\
     ALL (\f. ~(f = []) /\
              increasing_vertices (list_fold_left int_max (&0)
                f) f) fs`;;

(* the largest vertex of a list of facets (0 for none) *)
let largest_vertex = new_definition
  `largest_vertex fs =
     list_fold_left (\m f. list_fold_left int_max m f) (&0) fs`;;

(* whether a list of vertices is a simplex of the complex with the given
   facets: strictly increasing, nonnegative, and every vertex in one
   facet *)
let complex_simplex = new_definition
  `complex_simplex fs l <=>
     increasing_vertices (largest_vertex fs) l /\
     EX (\f. ALL (\v. MEM v f) l) fs`;;

(* the simplicial set of the complex with the given facets: the
   non-degenerate n-simplices are the Vertices l with l a strictly
   increasing list of n + 1 vertices of one facet; the faces are those
   of Delta, and the base point is the first vertex of the first facet.
   The face of a simplex that is not a Vertices is the simplex itself,
   and without a vertex (OCaml raises Invalid_argument) the base point
   is Vertices [].  Precondition: valid_facets fs *)
let complex_set = new_definition
  `complex_set fs =
     let member = \n x.
       match x with
         Vertices l ->
           n >= &0 /\ list_length l = n + &1 /\ complex_simplex fs l
       | _ -> F in
     let face_map = \i (n:int) x.
       match x with
         Vertices l -> Absm (Dgop []) (Vertices (vertices_face i l))
       | _ -> Absm (Dgop []) x in
     match fs with
       CONS (CONS v f) gs -> simplicial_set member (Vertices
         [v]) face_map
     | _ -> simplicial_set member (Vertices []) face_map`;;

(* the increasing sublists of length k of a list (the subsequences); by
   recursion on l *)
let sublists_of_length = define
  `sublists_of_length k (l:int list) =
     if k = &0 then [[]]
     else match l with
            [] -> []
          | CONS v l' ->
              APPEND (MAP (\s. CONS v s) (sublists_of_length
                (k - &1) l'))
                     (sublists_of_length k l')`;;

(* the space of the complex with the given facets; its basis in degree
   n: the sublists of length n + 1 of the facets, sorted without
   repetitions.  Precondition: valid_facets fs (checked in OCaml, which
   raises Invalid_argument; here the space is the same expression) *)
let complex_space = new_definition
  `complex_space fs =
     effective_space (complex_set fs) (\n.
       if n < &0 then []
       else sort_simplices
              (list_concat_map
                 (\f. MAP (\l. Vertices l) (sublists_of_length
                   (n + &1) f))
                 fs))`;;
