(* ========================================================================= *)
(* Simplicial homology is singular homology, for finite simplicial          *)
(* complexes (blueprint: Lemmas "The comparison for a simplex", "Excision   *)
(* of a maximal simplex", Theorems "Simplicial and singular homology",       *)
(* SIMPLICIAL_EQ_SINGULAR and TERZO_SINGULAR_HOMOLOGY).                      *)
(* ========================================================================= *)

needs "proof/polyhedra.ml";;

type_invention_error := true;;
prioritize_int ();;

(* the polyhedron of a simplex is its closed simplex, which is
   contractible *)
let REALIZATION_SIMPLEX_FACES = prove
 (`!l. vertex_list l ==> realization (simplex_faces l) = closed_simplex l`,
  HOLE_TAC);;

let CONTRACTIBLE_REALIZATION_SIMPLEX = prove
 (`!l. vertex_list l
       ==> contractible_space (realization_topology (simplex_faces l))`,
  HOLE_TAC);;

(* Lemma "The comparison for a simplex" *)
let FULL_SIMPLEX_COMPARISON = prove
 (`!l n. vertex_list l
         ==> group_isomorphism
               (complex_homology (vertex_chains (simplex_faces l)) n,
                homology_group (n,realization_topology (simplex_faces l)))
               (relative_comparison (simplex_faces l) {} n)`,
  HOLE_TAC);;

(* Lemma "Excision of a maximal simplex" *)
let MAXIMAL_SIMPLEX_EXCISION = prove
 (`!K s n.
     vertex_complex K /\ s IN K /\
     (!t. t IN K /\ subsequence s t ==> t = s)
     ==> group_isomorphism
           (relative_homology_group
              (n,realization_topology (simplex_faces s),
               realization (simplex_faces s DELETE s)),
            relative_homology_group
              (n,realization_topology K,realization (K DELETE s)))
           (hom_induced n
              (realization_topology (simplex_faces s),
               realization (simplex_faces s DELETE s))
              (realization_topology K,realization (K DELETE s)) (\x. x))`,
  HOLE_TAC);;

(* Theorem "Simplicial and singular homology" *)
let VERTEX_COMPLEX_COMPARISON = prove
 (`!K n. vertex_complex K
         ==> group_isomorphism
               (complex_homology (vertex_chains K) n,
                homology_group (n,realization_topology K))
               (relative_comparison K {} n)`,
  HOLE_TAC);;

(* Theorem SIMPLICIAL_EQ_SINGULAR *)
let SIMPLICIAL_EQ_SINGULAR = prove
 (`!fs n. valid_facets fs
          ==> simplicial_homology (complex_set fs) n isomorphic_group
              homology_group (n,realization_topology (facet_simplices fs))`,
  HOLE_TAC);;

(* Theorem TERZO_SINGULAR_HOMOLOGY *)
let TERZO_SINGULAR_HOMOLOGY = prove
 (`!fs n. valid_facets fs
          ==> group_of (space_homology (complex_space fs) n)
              isomorphic_group
              homology_group (n,realization_topology (facet_simplices fs))`,
  HOLE_TAC);;
