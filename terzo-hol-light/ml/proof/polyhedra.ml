(* ========================================================================= *)
(* The polyhedron of a vertex complex and the comparison with singular      *)
(* homology (blueprint: Definitions "The polyhedron", "The comparison map", *)
(* Lemmas "Closed simplices", "The comparison is natural").                  *)
(* ========================================================================= *)

needs "Multivariate/homology.ml";;
needs "proof/relative.ml";;

type_invention_error := true;;
prioritize_int ();;

(* the vertex v as a point: the v-th unit vector *)
let vertex_point = new_definition
  `vertex_point (v:int) = \i:num. if &i = v then (&1:real) else &0`;;

(* the closed simplex of a vertex list *)
let closed_simplex = new_definition
  `closed_simplex (l:int list) =
     {x:num->real | (!i. &0 <= x i) /\ (!i. ~MEM (&i) l ==> x i = &0) /\
                    sum {i | MEM (&i) l} x = &1}`;;

(* the polyhedron of a vertex complex *)
let realization = new_definition
  `realization K = UNIONS {closed_simplex l | l IN K}`;;

(* its topology, as a subspace of the product of the reals *)
let realization_topology = new_definition
  `realization_topology K =
     subtopology (product_topology (:num) (\i. euclideanreal))
                 (realization K)`;;

(* the singular simplex of a vertex list: the affine map from the
   standard simplex onto its closed simplex *)
let vertex_simplex = new_definition
  `vertex_simplex l =
     oriented_simplex (LENGTH l - 1) (\j. vertex_point (EL j l))`;;

(* the comparison of chains: each simplex to its singular simplex *)
let comparison_chain = new_definition
  `comparison_chain =
     frag_extend (\g. frag_of (vertex_simplex (generator_vertices g)))`;;

(* the comparison on relative homology: the class of x goes to the class
   of its singular chain; in negative degrees to the unique element *)
let relative_comparison = new_definition
  `relative_comparison K L n x =
     if &0 <= n
     then homologous_rel (num_of_int n,realization_topology K,realization L)
            (comparison_chain (@z. z IN x))
     else group_id (relative_homology_group
                      (n,realization_topology K,realization L))`;;

(* ------------------------------------------------------------------------- *)
(* Lemma "Closed simplices".                                                 *)
(* ------------------------------------------------------------------------- *)

(* (a) *)
let CLOSED_SIMPLEX_IMAGE = prove
 (`!l. vertex_list l
       ==> closed_simplex l =
           IMAGE (vertex_simplex l) (standard_simplex (LENGTH l - 1))`,
  HOLE_TAC);;

let CLOSED_SIMPLEX_CONVEX = prove
 (`!l x y t. x IN closed_simplex l /\ y IN closed_simplex l /\
             &0 <= t /\ t <= &1
             ==> (\i. (&1 - t) * x i + t * y i) IN closed_simplex l`,
  HOLE_TAC);;

let CLOSED_IN_CLOSED_SIMPLEX = prove
 (`!l. vertex_list l
       ==> closed_in (product_topology (:num) (\i. euclideanreal))
                     (closed_simplex l)`,
  HOLE_TAC);;

let CLOSED_IN_REALIZATION = prove
 (`!K. vertex_complex K
       ==> closed_in (product_topology (:num) (\i. euclideanreal))
                     (realization K)`,
  HOLE_TAC);;

(* (b) *)
let CLOSED_SIMPLEX_INTER = prove
 (`!l m. vertex_list l /\ vertex_list m
         ==> closed_simplex l INTER closed_simplex m =
             if FILTER (\v. MEM v m) l = [] then {}
             else closed_simplex (FILTER (\v. MEM v m) l)`,
  HOLE_TAC);;

let CLOSED_SIMPLEX_SUBSEQUENCE = prove
 (`!l m. subsequence l m ==> closed_simplex l SUBSET closed_simplex m`,
  HOLE_TAC);;

(* (c) *)
let REALIZATION_INTER = prove
 (`!K L. vertex_complex K /\ vertex_complex L
         ==> realization K INTER realization L = realization (K INTER L)`,
  HOLE_TAC);;

let REALIZATION_UNION = prove
 (`!K L. realization (K UNION L) = realization K UNION realization L`,
  HOLE_TAC);;

let REALIZATION_SUBTOPOLOGY = prove
 (`!K L. L SUBSET K
         ==> realization L SUBSET realization K /\
             subtopology (realization_topology K) (realization L) =
             realization_topology L`,
  HOLE_TAC);;

let REALIZATION_EMPTY = prove
 (`realization {} = {}`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Lemma "The comparison is natural".                                        *)
(* ------------------------------------------------------------------------- *)

(* (a) *)
let VERTEX_SINGULAR_SIMPLEX = prove
 (`!K l. vertex_complex K /\ l IN K
         ==> singular_simplex (LENGTH l - 1,realization_topology K)
               (vertex_simplex l)`,
  HOLE_TAC);;

(* (b) *)
let SINGULAR_FACE_VERTEX_SIMPLEX = prove
 (`!l k. vertex_list l /\ 2 <= LENGTH l /\ k <= LENGTH l - 1
         ==> singular_face (LENGTH l - 1) k (vertex_simplex l) =
             vertex_simplex (vertices_face (&k) l)`,
  HOLE_TAC);;

let COMPARISON_CHAIN_SINGULAR = prove
 (`!K n x. vertex_complex K /\ &0 <= n /\
           x IN group_carrier (FST (vertex_chains K) n)
           ==> singular_chain (num_of_int n,realization_topology K)
                 (comparison_chain x)`,
  HOLE_TAC);;

let COMPARISON_CHAIN_BOUNDARY = prove
 (`!K n x. vertex_complex K /\ &0 <= n /\
           x IN group_carrier (FST (vertex_chains K) n)
           ==> chain_boundary (num_of_int n) (comparison_chain x) =
               comparison_chain (SND (vertex_chains K) n x)`,
  HOLE_TAC);;

(* (c) the comparison is a well-defined homomorphism *)
let RELATIVE_COMPARISON = prove
 (`!K L n.
     vertex_complex K /\ vertex_complex L /\ L SUBSET K
     ==> group_homomorphism
           (relative_complex_homology (vertex_chains K)
              (vertex_subcomplex L) n,
            relative_homology_group (n,realization_topology K,realization L))
           (relative_comparison K L n) /\
         !z. &0 <= n /\
             z IN relative_cycles (vertex_chains K) (vertex_subcomplex L) n
             ==> relative_comparison K L n
                   (right_coset (FST (vertex_chains K) n)
                      (relative_boundaries (vertex_chains K)
                         (vertex_subcomplex L) n) z) =
                 homologous_rel
                   (num_of_int n,realization_topology K,realization L)
                   (comparison_chain z)`,
  HOLE_TAC);;

(* the absolute comparison *)
let ABSOLUTE_COMPARISON = prove
 (`!K n. vertex_complex K
         ==> group_homomorphism
               (complex_homology (vertex_chains K) n,
                homology_group (n,realization_topology K))
               (relative_comparison K {} n)`,
  HOLE_TAC);;

(* (d) inclusions *)
let COMPARISON_INCLUSION = prove
 (`!K L K' L' n x.
     vertex_complex K /\ vertex_complex L /\ vertex_complex K' /\
     vertex_complex L' /\ L SUBSET K /\ L' SUBSET K' /\ K' SUBSET K /\
     L' SUBSET L /\
     x IN group_carrier (relative_complex_homology (vertex_chains K')
                           (vertex_subcomplex L') n)
     ==> relative_comparison K L n
           (relative_complex_induced (vertex_chains K') (vertex_subcomplex L')
              (vertex_chains K) (vertex_subcomplex L) (\n x. x) n x) =
         hom_induced n (realization_topology K',realization L')
           (realization_topology K,realization L) (\x. x)
           (relative_comparison K' L' n x)`,
  HOLE_TAC);;

(* (e) connecting maps *)
let COMPARISON_CONNECTING = prove
 (`!K L n x.
     vertex_complex K /\ vertex_complex L /\ L SUBSET K /\
     x IN group_carrier (relative_complex_homology (vertex_chains K)
                           (vertex_subcomplex L) n)
     ==> relative_comparison L {} (n - &1)
           (relative_connecting (vertex_chains K) (vertex_subcomplex L) n x) =
         hom_boundary n (realization_topology K,realization L)
           (relative_comparison K L n x)`,
  HOLE_TAC);;
