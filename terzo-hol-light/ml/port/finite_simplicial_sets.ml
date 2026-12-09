(* ========================================================================= *)
(* Finite simplicial sets given by tables, spheres, Moore spaces and the    *)
(* standard simplices (terzo-ocaml/src/finite_simplicial_sets.ml).  Kenzo:  *)
(* special-smsts.lisp, delta.lisp.                                           *)
(* ========================================================================= *)

needs "port/spaces.ml";;

(* the simplicial set given by a table of entries (n, name, faces): the
   non-degenerate n-simplex Cell name with the faces d_0, ..., d_n (for
   n >= 1; vertices have no faces).  The base point is the first vertex
   of the table.  Invariant (valid_table, checked by finite_space, not
   here): the dimensions are nonnegative, no two entries have the same
   dimension and name, there is a vertex, a vertex has the empty list of
   faces and an n-simplex n + 1 faces, the faces are abstract
   (n-1)-simplices of the table, and the simplicial identities hold.
   Where
   OCaml raises Invalid_argument, the base point is Cell "" and a face is
   the simplex itself.  Kenzo: build-finite-ss *)
let finite_simplicial_set = new_definition
  `finite_simplicial_set (table:(int#string#abstract_simplex
    list)list) =
     let base =
       match list_find_opt (\(n,v,faces). n = &0) table with
         SOME (n,v,faces) -> Cell v
       | NONE -> Cell "" in
     let lookup = \n x.
       match x with
         Cell c -> list_find_opt
                     (\(m,d,faces). m = n
                       /\ compare_string c d = &0) table
       | _ -> NONE in
     let member = \n x. match lookup n x with SOME e -> T | NONE -> F in
     let face_map = \i n x.
       match lookup n x with
         SOME (m,d,faces) ->
           (match list_nth_opt faces i with
              SOME a -> a
            | NONE -> Absm (Dgop []) x)
       | NONE -> Absm (Dgop []) x in
     simplicial_set member base face_map`;;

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
let valid_table = new_definition
  `valid_table (table:(int#string#abstract_simplex list)list) <=>
     ALL (\(n,c,faces). &0 <= n) table /\
     EX (\(n,c,faces). n = &0) table /\
     for_all_pairs
       (\(m,c,u) (n,d,v). ~(m = n /\ compare_string c d = &0)) table /\
     ALL (\(n,c,faces). if n = &0 then faces = []
                        else list_length faces = n + &1) table /\
     (let x = finite_simplicial_set table in
      ALL (\(n,c,faces). ALL (abstract_member x (n - &1)) faces)
        table /\
      ALL (\(n,c,faces).
             n < &2 \/
             ALL (\j. ALL (\i.
                    equal_abstract_simplex
                      (abstract_face x i (n - &1) (list_nth faces j))
                      (abstract_face x (j - &1) (n - &1)
                         (list_nth faces i)))
                    (list_init j (\i. i)))
               (list_init (n + &1) (\j. j)))
        table)`;;

(* the basis of non-degenerate n-simplices of a table *)
let table_basis = new_definition
  `table_basis (table:(int#string#abstract_simplex list)list) n =
     sort_simplices
       (list_filter_map (\(m,c,faces). if m = n then SOME (Cell
         c) else NONE)
          table)`;;

(* the space of a finite simplicial set given by a table, which must be
   valid (valid_table; where it is not, OCaml raises Invalid_argument,
   and here the space is the same expression) *)
let finite_space = new_definition
  `finite_space table =
     effective_space (finite_simplicial_set table)
       (table_basis table)`;;

(* the abstract n-simplex s_(n-1) ... s_0 of a vertex *)
let degenerate_vertex = new_definition
  `degenerate_vertex n v = Absm (Dgop (list_init n (\k. n - &1 - k)))
    (Cell v)`;;

(* the sphere S^n (n >= 1): the base point Cell "*" and one
   non-degenerate n-simplex Cell ("s" ^ n), all of whose faces are the
   degenerate base point.  For n < 1, where OCaml raises
   Invalid_argument, the same table.  Kenzo: sphere *)
let sphere = new_definition
  `sphere n =
     finite_space
       [(&0,"*",[]);
        (n,APPEND "s" (string_of_int n),
         list_init (n + &1) (\i. degenerate_vertex (n - &1) "*"))]`;;

(* the Moore space M(Z/m, n) (n >= 2, 2 <= 2m <= n + 2): the base point,
   an n-simplex Cell ("m" ^ n) whose faces are the base point, and an
   (n+1)-simplex Cell ("n" ^ (n+1)) whose faces of even index < 2m are
   Cell ("m" ^ n) and whose other faces are the base point, so that
   d n = m m.  Outside the preconditions, where OCaml raises
   Invalid_argument, the same table.  Kenzo: moore *)
let moore = new_definition
  `moore m n =
     let mn = APPEND "m" (string_of_int n)
     and nn = APPEND "n" (string_of_int (n + &1)) in
     finite_space
       [(&0,"*",[]);
        (n,mn,list_init (n + &1) (\i. degenerate_vertex (n - &1) "*"));
        (n + &1,nn,
         list_init (n + &2) (\i.
           if remainder_int i (&2) = &0 /\ i < &2 * m
           then Absm (Dgop []) (Cell mn)
           else degenerate_vertex n "*"))]`;;

(* whether a list is strictly increasing with a last element at most k;
   by recursion on the list *)
let increasing_bounded = define
  `(increasing_bounded k (CONS a (CONS b l)) <=>
      a < b /\ increasing_bounded k (CONS b l)) /\
   (increasing_bounded k [a] <=> a <= k) /\
   (increasing_bounded k [] <=> T)`;;

(* whether a list of vertices is strictly increasing, nonnegative and at
   most k *)
let increasing_vertices = new_definition
  `increasing_vertices k l <=>
     increasing_bounded k l /\ (l = [] \/ HD l >= &0)`;;

(* the i-th face of a simplex of Delta: the i-th vertex removed *)
let vertices_face = new_definition
  `vertices_face i (l:int list) = list_filteri (\j v. ~(j = i)) l`;;

(* the standard simplex Delta^k: the non-degenerate n-simplices are the
   Vertices [v0; ...; vn] with 0 <= v0 < ... < vn <= k and n >= 0.  The
   face of a simplex that is not a Vertices is the simplex itself, and
   for k < 0, where OCaml raises Invalid_argument, the same simplicial
   set.  Kenzo: delta.  Precondition: k >= 0 *)
let delta_set = new_definition
  `delta_set k =
     let member = \n x.
       match x with
         Vertices l ->
           n >= &0 /\ list_length l = n + &1 /\ increasing_vertices k l
       | _ -> F in
     let face_map = \i (n:int) x.
       match x with
         Vertices l -> Absm (Dgop []) (Vertices (vertices_face i l))
       | _ -> Absm (Dgop []) x in
     simplicial_set member (Vertices [&0]) face_map`;;

(* the subsets of [0, k] with n + 1 elements, increasing *)
let vertex_subsets = new_definition
  `vertex_subsets k n = MAP REVERSE (subsets_of_size (k + &1)
    (n + &1))`;;

(* the standard simplex Delta^k as a space *)
let delta = new_definition
  `delta k =
     effective_space (delta_set k)
       (\n. if n < &0 \/ n > k then []
            else sort_simplices
                   (MAP (\l. Vertices l) (vertex_subsets k n)))`;;
