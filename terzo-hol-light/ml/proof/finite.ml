(* ========================================================================= *)
(* The finite simplicial sets of Terzo (blueprint: Lemma "Degenerate        *)
(* vertices", Definition "Valid tables", Theorem "The finite simplicial      *)
(* sets").                                                                   *)
(* ========================================================================= *)

needs "proof/simplicial.ml";;

type_invention_error := true;;
prioritize_int ();;

(* ------------------------------------------------------------------------- *)
(* Lemma "Degenerate vertices".                                              *)
(* ------------------------------------------------------------------------- *)

let DEGENERATE_VERTEX_FACE = prove
 (`!X m i v. &1 <= m /\ &0 <= i /\ i <= m
             ==> abstract_face X i m (degenerate_vertex m v) =
                 degenerate_vertex (m - &1) v`,
  HOLE_TAC);;

let DEGENERATE_VERTEX_MEMBER = prove
 (`!X m v. &0 <= m /\ simplicial_member X (&0) (Cell v)
           ==> abstract_member X m (degenerate_vertex m v)`,
  HOLE_TAC);;

let DEGENERATE_BASE_POINT = prove
 (`(!X m i. &1 <= m /\ &0 <= i /\ i <= m
           ==> abstract_face X i m (degenerate_base_point X m) =
               degenerate_base_point X (m - &1)) /\
   (!X m. &0 <= m /\ simplicial_member X (&0) (base_point X)
          ==> abstract_member X m (degenerate_base_point X m))`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Valid tables.                                                             *)
(* ------------------------------------------------------------------------- *)

(* a table of entries (n, name, faces) that gives a simplicial set *)
let valid_table = new_definition
  `valid_table (t:(int#string#abstract_simplex list)list) <=>
     ALL (\e. &0 <= FST e) t /\
     PAIRWISE (\e e'. ~(FST e = FST e' /\ FST (SND e) = FST (SND e'))) t /\
     EX (\e. FST e = &0) t /\
     ALL (\e. if FST e = &0 then SND (SND e) = []
              else list_length (SND (SND e)) = FST e + &1) t /\
     ALL (\e. ALL (abstract_member (finite_simplicial_set t) (FST e - &1))
                  (SND (SND e))) t /\
     (!n c faces i j.
        MEM (n,c,faces) t /\ &2 <= n /\ &0 <= i /\ i < j /\ j <= n
        ==> abstract_face (finite_simplicial_set t) i (n - &1)
              (list_nth faces j) =
            abstract_face (finite_simplicial_set t) (j - &1) (n - &1)
              (list_nth faces i))`;;

(* (a) *)
let FINITE_SIMPLICIAL_SET = prove
 (`!t. valid_table t
       ==> valid_simplicial_set (finite_simplicial_set t) /\
           !n x. MEM x (table_basis t n) <=>
                 simplicial_member (finite_simplicial_set t) n x`,
  HOLE_TAC);;

(* (b) *)
let SPHERE_TABLE = prove
 (`!n. &1 <= n ==> ?t. valid_table t /\ sphere n = finite_space t`,
  HOLE_TAC);;

let MOORE_TABLE = prove
 (`!m n. &2 <= n /\ &1 <= m /\ &2 * m <= n + &2
         ==> ?t. valid_table t /\ moore m n = finite_space t`,
  HOLE_TAC);;

(* (c) list lemmas *)
let VERTICES_FACE_FACE = prove
 (`!l i j. &0 <= i /\ i < j /\ j < list_length l
           ==> vertices_face i (vertices_face j l) =
               vertices_face (j - &1) (vertices_face i l)`,
  HOLE_TAC);;

let SUBSETS_OF_SIZE = prove
 (`!n k l. MEM l (subsets_of_size n k) <=>
           list_length l = k /\ strictly_sorted_by (\a b. compare_int b a) l /\
           ALL (\x. &0 <= x /\ x < n) l`,
  HOLE_TAC);;

let SUBLISTS_OF_LENGTH = prove
 (`!k l s. strictly_sorted_by compare_int l
           ==> (MEM s (sublists_of_length k l) <=>
                list_length s = k /\ strictly_sorted_by compare_int s /\
                ALL (\v. MEM v l) s)`,
  HOLE_TAC);;

(* (c) the standard simplices and the simplicial complexes *)
let DELTA_SPACE = prove
 (`!k. &0 <= k
       ==> ?b. delta k = effective_space (delta_set k) b /\
               valid_simplicial_set (delta_set k) /\
               !n x. MEM x (b n) <=> simplicial_member (delta_set k) n x`,
  HOLE_TAC);;

let COMPLEX_SPACE = prove
 (`!fs. valid_facets fs
        ==> complex_space fs = effective_space (complex_set fs)
              (\n. if n < &0 then []
                   else sort_simplices
                          (list_concat_map
                             (\f. MAP (\l. Vertices l)
                                    (sublists_of_length (n + &1) f))
                             fs)) /\
            valid_simplicial_set (complex_set fs) /\
            !n x. MEM x (if n < &0 then []
                         else sort_simplices
                                (list_concat_map
                                   (\f. MAP (\l. Vertices l)
                                          (sublists_of_length (n + &1) f))
                                   fs)) <=>
                  simplicial_member (complex_set fs) n x`,
  HOLE_TAC);;

(* so the homology computed for these spaces is their simplicial
   homology *)
let TERZO_FINITE_SPACE_HOMOLOGY = prove
 (`(!t n. valid_table t
          ==> group_of (space_homology (finite_space t) n) isomorphic_group
              simplicial_homology (finite_simplicial_set t) n) /\
   (!k n. &1 <= k
          ==> group_of (space_homology (sphere k) n) isomorphic_group
              simplicial_homology (space_simplicial_set (sphere k)) n) /\
   (!m k n. &2 <= k /\ &1 <= m /\ &2 * m <= k + &2
            ==> group_of (space_homology (moore m k) n) isomorphic_group
                simplicial_homology (space_simplicial_set (moore m k)) n) /\
   (!k n. &0 <= k
          ==> group_of (space_homology (delta k) n) isomorphic_group
              simplicial_homology (delta_set k) n) /\
   (!fs n. valid_facets fs
           ==> group_of (space_homology (complex_space fs) n)
               isomorphic_group simplicial_homology (complex_set fs) n)`,
  HOLE_TAC);;
