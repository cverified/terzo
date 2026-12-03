(* ========================================================================= *)
(* Relative homology, the exact sequence of a pair and algebraic excision   *)
(* (blueprint: Definitions "Relative homology", "Relative induced maps",    *)
(* Theorem "The exact sequence of a pair", Lemma "Algebraic excision").      *)
(* ========================================================================= *)

needs "proof/vertex_complexes.ml";;

type_invention_error := true;;
prioritize_int ();;

(* a subcomplex of a group complex: subgroups D n of C n with
   d n (D n) SUBSET D (n - 1) *)
let group_subcomplex = new_definition
  `group_subcomplex ((C:int->A group),(d:int->A->A)) D <=>
     !n. D n subgroup_of C n /\ (!x. x IN D n
       ==> d n x IN D (n - &1))`;;

(* the subcomplex as a group complex *)
let subcomplex_complex = new_definition
  `subcomplex_complex ((C:int->A group),(d:int->A->A)) D =
     (\n. subgroup_generated (C n) (D n)),d`;;

(* the relative cycles: d x in D *)
let relative_cycles = new_definition
  `relative_cycles ((C:int->A group),(d:int->A->A)) D n =
     {x | x IN group_carrier (C n) /\ d n x IN D (n - &1)}`;;

(* the relative boundaries: d y + x with x in D *)
let relative_boundaries = new_definition
  `relative_boundaries ((C:int->A group),(d:int->A->A)) D n =
     {z | ?y x. y IN group_carrier (C (n + &1)) /\ x IN D n /\
                z = group_mul (C n) (d (n + &1) y) x}`;;

(* the relative homology group H_n(C,D) *)
let relative_complex_homology = new_definition
  `relative_complex_homology ((C:int->A group),(d:int->A->A)) D n =
     quotient_group (subgroup_generated (C n) (relative_cycles
       (C,d) D n))
                    (relative_boundaries (C,d) D n)`;;

(* the map induced on relative homology *)
let relative_complex_induced = new_definition
  `relative_complex_induced ((C:int->A group),(d:int->A->A))
                            (D:int->A->bool)
                            ((C':int->B group),
                              (d':int->B->B)) D' f n x =
     right_coset (C' n) (relative_boundaries (C',d') D' n)
                 ((f:int->A->B) n (@z. z IN x))`;;

(* the connecting map H_n(C,D) -> H_(n-1)(D): the class of x goes to the
   class of d x *)
let relative_connecting = new_definition
  `relative_connecting ((C:int->A group),(d:int->A->A)) D n x =
     right_coset (C (n - &1))
       (group_image (subgroup_generated (C n) (D n),
                     subgroup_generated (C (n - &1)) (D
                       (n - &1))) (d n))
       (d n (@z. z IN x))`;;

(* the zero subcomplex *)
let zero_subcomplex = new_definition
  `zero_subcomplex (C:int->A group) = \n. {group_id (C n)}`;;

(* the hypotheses of a relative chain map *)
let relative_chain_map = new_definition
  `relative_chain_map ((C:int->A group),(d:int->A->A)) D
                      ((C':int->B group),(d':int->B->B)) D' f <=>
     complex_chain_map (C,d) (C',d') f /\
     group_subcomplex (C,d) D /\ group_subcomplex (C',d') D' /\
     (!n x. x IN D n ==> f n x IN D' n)`;;

(* the subcomplex is a group complex *)
let GROUP_COMPLEX_SUBCOMPLEX = prove
 (`!(C:int->A group) d D.
     group_complex (C,d) /\ group_subcomplex (C,d) D
     ==> group_complex (subcomplex_complex (C,d) D)`,
  HOLE_TAC);;

(* with the zero subcomplex, relative homology is homology *)
let RELATIVE_HOMOLOGY_ZERO = prove
 (`!(C:int->A group) d n.
     group_complex (C,d)
     ==> group_subcomplex (C,d) (zero_subcomplex C) /\
         relative_complex_homology (C,d) (zero_subcomplex C) n =
         complex_homology (C,d) n`,
  HOLE_TAC);;

let RELATIVE_INDUCED_ZERO = prove
 (`!(C:int->A group) d (C':int->B group) d' f n x.
     complex_chain_map (C,d) (C',d') f /\
     x IN group_carrier (complex_homology (C,d) n)
     ==> relative_complex_induced (C,d) (zero_subcomplex C)
           (C',d') (zero_subcomplex C') f n x =
         complex_induced (C,d) (C',d') f n x`,
  HOLE_TAC);;

(* the relative induced map is a homomorphism, and maps the class of a
   relative cycle to the class of its image *)
let RELATIVE_COMPLEX_INDUCED = prove
 (`!(C:int->A group) d D (C':int->B group) d' D' f n.
     relative_chain_map (C,d) D (C',d') D' f
     ==> group_homomorphism
           (relative_complex_homology (C,d) D n,
            relative_complex_homology (C',d') D' n)
           (relative_complex_induced (C,d) D (C',d') D' f n) /\
         !z. z IN relative_cycles (C,d) D n
             ==> relative_complex_induced (C,d) D (C',d') D' f n
                   (right_coset (C n) (relative_boundaries (C,
                     d) D n) z) =
                 right_coset (C' n) (relative_boundaries (C',d') D' n)
                   (f n z)`,
  HOLE_TAC);;

let RELATIVE_COMPLEX_INDUCED_ID = prove
 (`!(C:int->A group) d D n x.
     group_complex (C,d) /\ group_subcomplex (C,d) D /\
     x IN group_carrier (relative_complex_homology (C,d) D n)
     ==> relative_complex_induced (C,d) D (C,d) D (\n x. x) n x = x`,
  HOLE_TAC);;

let RELATIVE_COMPLEX_INDUCED_COMPOSE = prove
 (`!(C:int->A group) d D (C':int->B group) d' D'
    (C'':int->C group) d'' D'' f g n x.
     relative_chain_map (C,d) D (C',d') D' f /\
     relative_chain_map (C',d') D' (C'',d'') D'' g /\
     x IN group_carrier (relative_complex_homology (C,d) D n)
     ==> relative_complex_induced (C,d) D (C'',d'') D''
           (\n x. g n (f n x)) n x =
         relative_complex_induced (C',d') D' (C'',d'') D'' g n
           (relative_complex_induced (C,d) D (C',d') D' f n x)`,
  HOLE_TAC);;

(* the connecting map is a homomorphism, and natural *)
let RELATIVE_CONNECTING = prove
 (`!(C:int->A group) d D n.
     group_complex (C,d) /\ group_subcomplex (C,d) D
     ==> group_homomorphism
           (relative_complex_homology (C,d) D n,
            complex_homology (subcomplex_complex (C,d) D) (n - &1))
           (relative_connecting (C,d) D n) /\
         !z. z IN relative_cycles (C,d) D n
             ==> relative_connecting (C,d) D n
                   (right_coset (C n) (relative_boundaries (C,
                     d) D n) z) =
                 right_coset (C (n - &1))
                   (group_image (subgroup_generated (C n) (D n),
                                 subgroup_generated (C (n - &1))
                                   (D (n - &1))) (d n))
                   (d n z)`,
  HOLE_TAC);;

let RELATIVE_CONNECTING_NATURAL = prove
 (`!(C:int->A group) d D (C':int->B group) d' D' f n x.
     relative_chain_map (C,d) D (C',d') D' f /\
     x IN group_carrier (relative_complex_homology (C,d) D n)
     ==> relative_connecting (C',d') D' n
           (relative_complex_induced (C,d) D (C',d') D' f n x) =
         complex_induced (subcomplex_complex (C,d) D)
           (subcomplex_complex (C',d') D') f (n - &1)
           (relative_connecting (C,d) D n x)`,
  HOLE_TAC);;

(* Theorem "The exact sequence of a pair" *)
let EXACT_SEQUENCE_OF_PAIR = prove
 (`!(C:int->A group) d D n.
     group_complex (C,d) /\ group_subcomplex (C,d) D
     ==> group_exactness
           (complex_homology (subcomplex_complex (C,d) D) n,
            complex_homology (C,d) n,
            relative_complex_homology (C,d) D n)
           (complex_induced (subcomplex_complex (C,d) D) (C,
             d) (\n x. x) n,
            relative_complex_induced (C,d) (zero_subcomplex C) (C,d) D
              (\n x. x) n) /\
         group_exactness
           (complex_homology (C,d) n,
            relative_complex_homology (C,d) D n,
            complex_homology (subcomplex_complex (C,d) D) (n - &1))
           (relative_complex_induced (C,d) (zero_subcomplex C) (C,d) D
              (\n x. x) n,
            relative_connecting (C,d) D n) /\
         group_exactness
           (relative_complex_homology (C,d) D n,
            complex_homology (subcomplex_complex (C,d) D) (n - &1),
            complex_homology (C,d) (n - &1))
           (relative_connecting (C,d) D n,
            complex_induced (subcomplex_complex (C,d) D) (C,d) (\n x. x)
              (n - &1))`,
  HOLE_TAC);;

(* the chains of a subcomplex of a vertex complex as a subcomplex *)
let vertex_subcomplex = new_definition
  `vertex_subcomplex L = \n. group_carrier (FST (vertex_chains L) n)`;;

let GROUP_SUBCOMPLEX_VERTEX = prove
 (`!K L. vertex_complex K /\ vertex_complex L /\ L SUBSET K
         ==> group_subcomplex (vertex_chains K) (vertex_subcomplex L) /\
             subcomplex_complex (vertex_chains K)
               (vertex_subcomplex L) =
             vertex_chains L`,
  HOLE_TAC);;

(* Lemma "Algebraic excision" *)
let ALGEBRAIC_EXCISION = prove
 (`!K L S n.
     vertex_complex K /\ vertex_complex L /\ vertex_complex S /\
     L UNION S = K
     ==> group_isomorphism
           (relative_complex_homology (vertex_chains S)
              (vertex_subcomplex (L INTER S)) n,
            relative_complex_homology (vertex_chains K)
              (vertex_subcomplex L) n)
           (relative_complex_induced (vertex_chains S)
              (vertex_subcomplex (L INTER S)) (vertex_chains K)
              (vertex_subcomplex L) (\n x. x) n)`,
  HOLE_TAC);;
