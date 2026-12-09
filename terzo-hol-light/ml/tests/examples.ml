(* ========================================================================= *)
(* Examples of TERZO_SINGULAR_HOMOLOGY (blueprint, Remark "Examples"): the   *)
(* singular homology of the polyhedra of two finite simplicial complexes,    *)
(* the boundary of the tetrahedron and the projective plane with six         *)
(* vertices, from smith_homology_group evaluated in the logic.  The torus    *)
(* with seven vertices is left out: its homology is among the tests of       *)
(* tests/run.ml, where its H_1 alone takes more than a minute.               *)
(* ========================================================================= *)

(* the libraries first, so that a session in which they are loaded can
   be saved and reused *)
needs "Library/grouptheory.ml";;
needs "Multivariate/homology.ml";;
needs "tests/eval.ml";;
needs "proof/singular.ml";;

type_invention_error := true;;
prioritize_int ();;

(* the facets of the boundary of the tetrahedron *)
let tetrahedron_facets = new_definition
  `tetrahedron_facets =
     [[&0; &1; &2]; [&0; &1; &3]; [&0; &2; &3]; [&1; &2; &3]]`;;

(* the facets of the projective plane with six vertices *)
let projective_plane_facets = new_definition
  `projective_plane_facets =
     [[&1; &2; &4]; [&1; &2; &6]; [&1; &3; &4]; [&1; &3; &5];
      [&1; &5; &6]; [&2; &3; &5]; [&2; &3; &6]; [&2; &4; &5];
      [&3; &4; &6]; [&4; &5; &6]]`;;

(* the group of Ab 1 [] is Z *)
let GROUP_OF_INTEGER = prove
 (`group_of (Ab (&1) []) isomorphic_group integer_group`,
  REWRITE_TAC[group_of; LENGTH; NUM_OF_INT_OF_NUM; ADD_CLAUSES] THEN
  REWRITE_TAC[ARITH_RULE `i < 1 <=> i:num = 0`; SING_GSPEC] THEN
  MP_TAC(ISPECL [`\i:num. integer_mod_group
                    (if i = 0 then 0 else num_of_int (EL (i - 1) []))`;
                 `0`] ISOMORPHIC_PRODUCT_GROUP_SING) THEN
  REWRITE_TAC[INTEGER_MOD_GROUP_TRIVIAL]);;

(* the group of Ab 0 [2] is Z/2 *)
let GROUP_OF_INTEGER_MOD_2 = prove
 (`group_of (Ab (&0) [&2]) isomorphic_group integer_mod_group 2`,
  REWRITE_TAC[group_of; LENGTH; NUM_OF_INT_OF_NUM; ADD_CLAUSES; LT] THEN
  REWRITE_TAC[ARITH_RULE `i < SUC 0 <=> i:num = 0`; SING_GSPEC] THEN
  MP_TAC(ISPECL [`\i:num. integer_mod_group
                    (num_of_int (EL (i - 0) [&2]))`;
                 `0`] ISOMORPHIC_PRODUCT_GROUP_SING) THEN
  REWRITE_TAC[SUB_0; EL; HD; NUM_OF_INT_OF_NUM]);;

(* the group of Ab 0 [] is trivial *)
let TRIVIAL_GROUP_OF_ZERO = prove
 (`trivial_group (group_of (Ab (&0) []))`,
  REWRITE_TAC[group_of; TRIVIAL_PRODUCT_GROUP; LENGTH;
    NUM_OF_INT_OF_NUM;
              ADD_CLAUSES; LT; IN_ELIM_THM]);;

(* the theorem
     |- group_of v isomorphic_group
        homology_group (n,realization_topology (facet_simplices fs))
   for the facets fs given by a definition, with the value v of
   space_homology (complex_space fs) n computed in the logic *)
let terzo_singular_homology fsdef n =
  let fs = rhs (concl fsdef) in
  let valid = EQT_ELIM (terzo_eval (mk_comb (`valid_facets`,fs))) in
  let value = terzo_eval
    (list_mk_comb (`space_homology`,[mk_comb (`complex_space`,
      fs); n])) in
  let th = MP (SPECL [fs; n] TERZO_SINGULAR_HOMOLOGY) valid in
  GEN_REWRITE_RULE ONCE_DEPTH_CONV [GSYM fsdef]
    (GEN_REWRITE_RULE ONCE_DEPTH_CONV [value] th);;

(* a group isomorphic to the group of a value *)
let terzo_isomorphic_group th gth =
  MATCH_MP ISOMORPHIC_GROUP_TRANS
    (CONJ (ONCE_REWRITE_RULE [ISOMORPHIC_GROUP_SYM] th) gth);;

(* a group isomorphic to the group of the trivial value *)
let terzo_trivial_group th =
  EQ_MP (MATCH_MP ISOMORPHIC_GROUP_TRIVIALITY th)
    TRIVIAL_GROUP_OF_ZERO;;

(* the homology of the boundary of the tetrahedron, the 2-sphere: Z, 0,
   Z (each evaluation takes a few seconds) *)
let TETRAHEDRON_SINGULAR_HOMOLOGY_0 = terzo_isomorphic_group
  (terzo_singular_homology tetrahedron_facets `&0`) GROUP_OF_INTEGER;;

let TETRAHEDRON_SINGULAR_HOMOLOGY_1 = terzo_trivial_group
  (terzo_singular_homology tetrahedron_facets `&1`);;

let TETRAHEDRON_SINGULAR_HOMOLOGY_2 = terzo_isomorphic_group
  (terzo_singular_homology tetrahedron_facets `&2`) GROUP_OF_INTEGER;;

(* H_1 of the projective plane is Z/2 (the evaluation takes about half a
   minute) *)
let PROJECTIVE_PLANE_SINGULAR_HOMOLOGY_1 = terzo_isomorphic_group
  (terzo_singular_homology projective_plane_facets `&1`)
  GROUP_OF_INTEGER_MOD_2;;
