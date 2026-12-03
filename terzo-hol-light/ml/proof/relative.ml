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

(* a homomorphism f : G -> G' with f z SUBSET z' and f b SUBSET b'
   induces a homomorphism of the quotients z/b -> z'/b' that maps the
   class of x to the class of f x *)
let REL_QUOTIENT_INDUCED = prove
 (`!(G:A group) z b (G':B group) z' b' f.
     abelian_group G /\ z subgroup_of G /\ b subgroup_of G
       /\ b SUBSET z /\
     abelian_group G' /\ z' subgroup_of G' /\ b' subgroup_of G' /\
     b' SUBSET z' /\
     group_homomorphism (G,G') f /\
     (!x. x IN z ==> f x IN z') /\ (!x. x IN b ==> f x IN b')
     ==> group_homomorphism
           (quotient_group (subgroup_generated G z) b,
            quotient_group (subgroup_generated G' z') b')
           (\c. right_coset G' b' (f (@x. x IN c))) /\
         (!x. x IN z
              ==> right_coset G' b' (f (@y. y IN right_coset G b x)) =
                  right_coset G' b' (f x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `z:A->bool`; `b:A->bool`]
    VCX_QUOTIENT_COSETS) THEN
  MP_TAC(ISPECL [`G':B group`; `z':B->bool`; `b':B->bool`]
    VCX_QUOTIENT_COSETS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  SUBGOAL_THEN `(z:A->bool) SUBSET group_carrier G /\
                (z':B->bool) SUBSET group_carrier G'`
                  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN z
        ==> right_coset G' b' ((f:A->B) (@y. y IN right_coset G b x)) =
            right_coset G' b' (f x)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `right_coset (G:A group) b x IN
                  group_carrier (quotient_group
                    (subgroup_generated G z) b)`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[];
                      ALL_TAC] THEN
    SUBGOAL_THEN `(@y. y IN right_coset (G:A group) b x) IN z /\
                  right_coset G b (@y. y IN right_coset G b x) =
                  right_coset G b x` MP_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    SPEC_TAC(`@y:A. y IN right_coset G b x`,`w:A`) THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `group_div (G:A group) w x IN b` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(f:A->B) (group_div G w x) = group_div G' (f w) (f x)`
    ASSUME_TAC THENL [ASM_MESON_TAC[GROUP_HOMOMORPHISM_DIV; SUBSET];
                      ALL_TAC] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
  ASM_REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE;
                  IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN X_GEN_TAC `y:A` THEN
    DISCH_TAC THEN
  SUBGOAL_THEN `group_mul (G:A group) x y IN z` ASSUME_TAC THENL
   [ASM_MESON_TAC[subgroup_of]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN AP_TERM_TAC THEN
  ASM_MESON_TAC[GROUP_HOMOMORPHISM_MUL; SUBSET]);;

(* the subcomplex is a group complex *)
let GROUP_COMPLEX_SUBCOMPLEX = prove
 (`!(C:int->A group) d D.
     group_complex (C,d) /\ group_subcomplex (C,d) D
     ==> group_complex (subcomplex_complex (C,d) D)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[subcomplex_complex] THEN
  REWRITE_TAC[group_complex; group_subcomplex] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ABELIAN_SUBGROUP_GENERATED;
    GROUP_HOMOMORPHISM_INTO_SUBGROUP_EQ;
    GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED;
    CARRIER_SUBGROUP_GENERATED_SUBGROUP;
      CONJUNCT2 SUBGROUP_GENERATED] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[] THEN
  ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]);;

(* the relative boundaries are the products of the boundaries of C
   and the elements of D *)
let REL_BOUNDARIES_SETMUL = prove
 (`!(C:int->A group) d D n.
     relative_boundaries (C,d) D n =
     group_setmul (C n) (group_image (C (n + &1),
       C n) (d (n + &1))) (D n)`,
  REWRITE_TAC[relative_boundaries; group_setmul; group_image; EXTENSION;
              IN_ELIM_THM; IN_IMAGE] THEN
  MESON_TAC[]);;

(* the cycles and the boundaries of the subcomplex D in degree n, and
   the relative cycles and boundaries, are subgroups of C n, the
   boundaries in the cycles; the cycles of C are relative cycles, and
   the boundaries of C and the elements of D relative boundaries *)
let REL_SUBCOMPLEX_SETS = prove
 (`!(C:int->A group) d D n.
     group_complex (C,d) /\ group_subcomplex (C,d) D
     ==> (group_kernel (C n,C (n - &1)) (d n) INTER D n) subgroup_of C n
       /\
         IMAGE (d (n + &1)) (D (n + &1)) subgroup_of C n /\
         IMAGE (d (n + &1)) (D (n + &1)) SUBSET
         group_kernel (C n,C (n - &1)) (d n) INTER D n /\
         relative_cycles (C,d) D n subgroup_of C n /\
         relative_boundaries (C,d) D n subgroup_of C n /\
         relative_boundaries (C,
           d) D n SUBSET relative_cycles (C,d) D n /\
         group_kernel (C n,C (n - &1)) (d n) SUBSET
         relative_cycles (C,d) D n /\
         group_image (C (n + &1),C n) (d (n + &1)) SUBSET
         relative_boundaries (C,d) D n /\
         D n SUBSET relative_boundaries (C,d) D n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[group_complex; group_subcomplex] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `abelian_group ((C:int->A group) n) /\
    group_homomorphism (C n,C (n - &1)) ((d:int->A->A) n) /\
    group_homomorphism (C (n + &1),C n) (d (n + &1)) /\
    D n subgroup_of C n /\ D (n - &1) subgroup_of C (n - &1) /\
    D (n + &1) subgroup_of C (n + &1) /\
    (!x. x IN D (n + &1) ==> d (n + &1) x IN D n) /\
    (!x. x IN D n ==> d n x IN D (n - &1)) /\
    (!x. x IN group_carrier (C (n + &1))
         ==> d n (d (n + &1) x) = group_id (C (n - &1)))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `n + &1`)) THEN
    REWRITE_TAC[INT_ARITH `(n + &1) - &1 = n
      /\ (n + &1) - &2 = n - &1`] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!y. y IN group_carrier ((C:int->A group) (n + &1))
         ==> (d:int->A->A) (n + &1) y IN group_carrier (C n)) /\
    (!x. x IN D n ==> x IN group_carrier (C n)) /\
    (!x. x IN D (n + &1) ==> x IN group_carrier (C (n + &1))) /\
    (!x y. x IN group_carrier (C n) /\ y IN group_carrier (C n)
           ==> d n (group_mul (C n) x y) =
               group_mul (C (n - &1)) (d n x) (d n y))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[group_homomorphism; SUBSET;
        FORALL_IN_IMAGE]) THEN ASM_SIMP_TAC[];
      ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET];
      ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET];
      ASM_MESON_TAC[GROUP_HOMOMORPHISM_MUL]];
    ALL_TAC] THEN
  REWRITE_TAC[REL_BOUNDARIES_SETMUL; relative_cycles] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_INTER THEN
    ASM_SIMP_TAC[SUBGROUP_GROUP_KERNEL];
    MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN ASM_MESON_TAC[];
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_INTER; group_kernel;
                IN_ELIM_THM] THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_PREIMAGE THEN
    EXISTS_TAC `(C:int->A group) (n - &1)` THEN ASM_REWRITE_TAC[ETA_AX];
    MATCH_MP_TAC SUBGROUP_SETMUL THEN ASM_REWRITE_TAC[group_image] THEN
    ASM_MESON_TAC[SUBGROUP_OF_HOMOMORPHIC_IMAGE; CARRIER_SUBGROUP_OF];
    REWRITE_TAC[SUBSET; group_setmul; group_image; IN_ELIM_THM;
                IN_IMAGE] THEN
    GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(d:int->A->A) n y IN D (n - &1) /\
                  d n y IN group_carrier ((C:int->A group) (n - &1))`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_MUL_LID; GROUP_ID] THEN
    SUBGOAL_THEN `(d:int->A->A) n (group_mul (C n) (d (n + &1) x'') y) =
                  d n y` SUBST1_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_ID]; ASM_SIMP_TAC[]];
    REWRITE_TAC[SUBSET; group_kernel; IN_ELIM_THM] THEN
    ASM_MESON_TAC[subgroup_of];
    REWRITE_TAC[SUBSET; group_setmul; group_image; IN_ELIM_THM;
                IN_IMAGE] THEN
    X_GEN_TAC `z:A` THEN
    DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC [`z:A`; `group_id ((C:int->A group) n)`] THEN
    ASM_SIMP_TAC[GROUP_MUL_RID] THEN ASM_MESON_TAC[subgroup_of];
    REWRITE_TAC[SUBSET; group_setmul; group_image; IN_ELIM_THM;
                IN_IMAGE] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC [`group_id ((C:int->A group) n)`; `x:A`] THEN
    ASM_SIMP_TAC[GROUP_MUL_LID] THEN
    EXISTS_TAC `group_id ((C:int->A group) (n + &1))` THEN
    MP_TAC(ASSUME `group_homomorphism ((C:int->A group) (n + &1),C n)
                     ((d:int->A->A) (n + &1))`) THEN
    SIMP_TAC[group_homomorphism; GROUP_ID]]);;

(* the facts about a group complex in degrees n and n + 1 that are used
   below *)
let REL_COMPLEX_FACTS = prove
 (`!(C:int->A group) d n.
     group_complex (C,d)
     ==> abelian_group (C n) /\
         group_homomorphism (C n,C (n - &1)) (d n) /\
         group_homomorphism (C (n + &1),C n) (d (n + &1)) /\
         (!x. x IN group_carrier (C n)
              ==> d n x IN group_carrier (C (n - &1))) /\
         (!y. y IN group_carrier (C (n + &1))
              ==> d (n + &1) y IN group_carrier (C n)) /\
         (!y. y IN group_carrier (C (n + &1))
              ==> d n (d (n + &1) y) = group_id (C (n - &1)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[group_complex] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o SPEC `n:int`)
    (CONJUNCTS_THEN2
      (fun th -> MP_TAC(SPEC `n:int` th) THEN MP_TAC(SPEC `n + &1` th))
      (MP_TAC o SPEC `n + &1`))) THEN
  REWRITE_TAC[INT_ARITH `(n + &1) - &1 = n
    /\ (n + &1) - &2 = n - &1`] THEN
  REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[group_homomorphism; SUBSET;
    FORALL_IN_IMAGE]) THEN
  ASM_SIMP_TAC[]);;

(* the facts about a chain map in degrees n and n + 1 that are used
   below *)
let REL_CHAIN_MAP_FACTS = prove
 (`!(C:int->A group) d (C':int->B group) d' f n.
     complex_chain_map (C,d) (C',d') f
     ==> group_homomorphism (C n,C' n) (f n) /\
         (!x. x IN group_carrier (C n)
           ==> f n x IN group_carrier (C' n)) /\
         (!y. y IN group_carrier (C (n + &1))
              ==> f (n + &1) y IN group_carrier (C' (n + &1))) /\
         (!x. x IN group_carrier (C n)
              ==> d' n (f n x) = f (n - &1) (d n x)) /\
         (!y. y IN group_carrier (C (n + &1))
              ==> d' (n + &1) (f (n + &1) y) = f n (d (n + &1) y))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[complex_chain_map] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[INT_ARITH `(n + &1) - &1 = n`] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[group_homomorphism; SUBSET;
    FORALL_IN_IMAGE]) THEN
  ASM_SIMP_TAC[]);;

(* the zero subcomplex is a subcomplex, and its relative cycles and
   boundaries are the cycles and the boundaries *)
let REL_ZERO_SETS = prove
 (`!(C:int->A group) d n.
     group_complex (C,d)
     ==> group_subcomplex (C,d) (zero_subcomplex C) /\
         relative_cycles (C,d) (zero_subcomplex C) n =
         group_kernel (C n,C (n - &1)) (d n) /\
         relative_boundaries (C,d) (zero_subcomplex C) n =
         group_image (C (n + &1),C n) (d (n + &1))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `n:int` o
    MATCH_MP REL_COMPLEX_FACTS) THEN
  REWRITE_TAC[group_subcomplex; relative_cycles; relative_boundaries;
              zero_subcomplex; group_kernel; group_image; IN_SING;
              TRIVIAL_SUBGROUP_OF; FORALL_UNWIND_THM2] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `m:int` THEN
    FIRST_ASSUM(MP_TAC o SPEC `m:int` o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [group_complex]) THEN
    SIMP_TAC[group_homomorphism];
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN
    ASM_MESON_TAC[GROUP_MUL_RID]]);;

(* with the zero subcomplex, relative homology is homology *)
let RELATIVE_HOMOLOGY_ZERO = prove
 (`!(C:int->A group) d n.
     group_complex (C,d)
     ==> group_subcomplex (C,d) (zero_subcomplex C) /\
         relative_complex_homology (C,d) (zero_subcomplex C) n =
         complex_homology (C,d) n`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[REL_ZERO_SETS; relative_complex_homology;
               complex_homology]);;

let RELATIVE_INDUCED_ZERO = prove
 (`!(C:int->A group) d (C':int->B group) d' f n x.
     complex_chain_map (C,d) (C',d') f /\
     x IN group_carrier (complex_homology (C,d) n)
     ==> relative_complex_induced (C,d) (zero_subcomplex C)
           (C',d') (zero_subcomplex C') f n x =
         complex_induced (C,d) (C',d') f n x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [complex_chain_map]) THEN
  ASM_SIMP_TAC[relative_complex_induced; complex_induced;
    REL_ZERO_SETS]);;

(* a relative chain map maps relative cycles to relative cycles and
   relative boundaries to relative boundaries *)
let REL_CHAIN_MAP_SETS = prove
 (`!(C:int->A group) d D (C':int->B group) d' D' f n.
     relative_chain_map (C,d) D (C',d') D' f
     ==> (!x. x IN relative_cycles (C,d) D n
              ==> f n x IN relative_cycles (C',d') D' n) /\
         (!x. x IN relative_boundaries (C,d) D n
              ==> f n x IN relative_boundaries (C',d') D' n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[relative_chain_map] THEN
    STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `n:int` o
    MATCH_MP REL_CHAIN_MAP_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [complex_chain_map]) THEN
  MP_TAC(ISPECL [`C:int->A group`; `d:int->A->A`; `n:int`]
    REL_COMPLEX_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x. x IN (D:int->A->bool) n
                    ==> x IN group_carrier ((C:int->A group) n)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[group_subcomplex; SUBGROUP_OF_IMP_SUBSET; SUBSET];
    ALL_TAC] THEN
  REWRITE_TAC[relative_cycles; relative_boundaries; IN_ELIM_THM] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    GEN_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `y:A` (X_CHOOSE_THEN `e:A`
      STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`(f:int->A->B) (n + &1) y`;
                          `(f:int->A->B) n e`] THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(MATCH_MP GROUP_HOMOMORPHISM_MUL (ASSUME
      `group_homomorphism ((C:int->A group) n,(C':int->B group) n)
         ((f:int->A->B) n)`)) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[]]);;

(* the relative homology group as the cosets of the relative boundaries
   in the relative cycles *)
let REL_RELATIVE_COSETS = prove
 (`!(C:int->A group) d D n.
     group_complex (C,d) /\ group_subcomplex (C,d) D
     ==> group_carrier (relative_complex_homology (C,d) D n) =
         {right_coset (C n) (relative_boundaries (C,d) D n) x
          |x| x IN relative_cycles (C,d) D n} /\
         group_id (relative_complex_homology (C,d) D n) =
         relative_boundaries (C,d) D n /\
         (!x y. x IN relative_cycles (C,d) D n /\
                y IN relative_cycles (C,d) D n
                ==> group_mul (relative_complex_homology (C,d) D n)
                      (right_coset (C n) (relative_boundaries
                        (C,d) D n) x)
                      (right_coset (C n) (relative_boundaries (C,
                        d) D n) y) =
                    right_coset (C n) (relative_boundaries (C,d) D n)
                      (group_mul (C n) x y)) /\
         (!x y. x IN relative_cycles (C,d) D n /\
                y IN relative_cycles (C,d) D n
                ==> (right_coset (C n) (relative_boundaries (C,
                  d) D n) x =
                     right_coset (C n) (relative_boundaries (C,
                       d) D n) y <=>
                     group_div (C n) x y IN relative_boundaries (C,
                       d) D n)) /\
         (!x. x IN relative_cycles (C,d) D n
              ==> (right_coset (C n) (relative_boundaries (C,d) D n) x =
                   relative_boundaries (C,d) D n <=>
                   x IN relative_boundaries (C,d) D n)) /\
         (!c. c IN group_carrier (relative_complex_homology (C,d) D n)
              ==> (@x. x IN c) IN relative_cycles (C,d) D n /\
                  right_coset (C n) (relative_boundaries (C,d) D n)
                    (@x. x IN c) = c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[relative_complex_homology] THEN
  MATCH_MP_TAC VCX_QUOTIENT_COSETS THEN
  ASM_SIMP_TAC[REL_SUBCOMPLEX_SETS] THEN ASM_MESON_TAC[group_complex]);;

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
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `n:int` o
    MATCH_MP REL_CHAIN_MAP_SETS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [relative_chain_map]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [complex_chain_map]) THEN
  SUBGOAL_THEN
   `relative_complex_induced (C,d) D (C',d') D' f n =
    (\c. right_coset ((C':int->B group) n)
           (relative_boundaries (C',d') D' n)
           ((f:int->A->B) n (@x. x IN c)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; relative_complex_induced]; ALL_TAC] THEN
  REWRITE_TAC[relative_complex_homology] THEN
  MATCH_MP_TAC REL_QUOTIENT_INDUCED THEN
  ASM_SIMP_TAC[REL_SUBCOMPLEX_SETS; ETA_AX] THEN
  ASM_MESON_TAC[group_complex]);;

let RELATIVE_COMPLEX_INDUCED_ID = prove
 (`!(C:int->A group) d D n x.
     group_complex (C,d) /\ group_subcomplex (C,d) D /\
     x IN group_carrier (relative_complex_homology (C,d) D n)
     ==> relative_complex_induced (C,d) D (C,d) D (\n x. x) n x = x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[relative_complex_induced] THEN
  MP_TAC(ISPECL [`C:int->A group`; `d:int->A->A`; `D:int->A->bool`;
                 `n:int`] REL_RELATIVE_COSETS) THEN
  ASM_SIMP_TAC[]);;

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
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(@z:A. z IN x) IN relative_cycles (C,d) D n`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`C:int->A group`; `d:int->A->A`; `D:int->A->bool`;
                   `n:int`] REL_RELATIVE_COSETS) THEN
    ANTS_TAC THENL
     [ASM_MESON_TAC[relative_chain_map; complex_chain_map];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`C':int->B group`; `d':int->B->B`; `D':int->B->bool`;
                 `C'':int->C group`; `d'':int->C->C`;
                   `D'':int->C->bool`;
                 `g:int->B->C`; `n:int`] RELATIVE_COMPLEX_INDUCED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `(f:int->A->B) n (@z:A. z IN x)` o
    CONJUNCT2) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[REL_CHAIN_MAP_SETS]; ALL_TAC] THEN
  REWRITE_TAC[relative_complex_induced] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]));;

(* the homology of the subcomplex D, its boundaries and its cycles, in
   terms of subsets of C *)
let REL_SUBCOMPLEX_HOMOLOGY = prove
 (`!(C:int->A group) d D m.
     group_complex (C,d) /\ group_subcomplex (C,d) D
     ==> complex_homology (subcomplex_complex (C,d) D) m =
         quotient_group
           (subgroup_generated (C m)
              (group_kernel (C m,C (m - &1)) (d m) INTER D m))
           (IMAGE (d (m + &1)) (D (m + &1))) /\
         (!(H:A group).
            group_image (subgroup_generated (C m) (D m),H) (d m) =
            IMAGE (d m) (D m)) /\
         group_kernel (subgroup_generated (C m) (D m),
                       subgroup_generated (C (m - &1)) (D (m - &1)))
                      (d m) =
         group_kernel (C m,C (m - &1)) (d m) INTER D m`,
  REPEAT GEN_TAC THEN REWRITE_TAC[group_subcomplex] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[group_image; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               GROUP_KERNEL_TO_SUBGROUP_GENERATED;
               GROUP_KERNEL_FROM_SUBGROUP_GENERATED] THEN
  REWRITE_TAC[subcomplex_complex; complex_homology] THEN
  ASM_SIMP_TAC[group_image; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               GROUP_KERNEL_TO_SUBGROUP_GENERATED;
               GROUP_KERNEL_FROM_SUBGROUP_GENERATED] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC SUBGROUP_GENERATED_IDEMPOT THEN
    REWRITE_TAC[INTER_SUBSET]);;

(* the differential maps relative cycles to cycles of D, and relative
   boundaries to boundaries of D *)
let REL_CONNECTING_SETS = prove
 (`!(C:int->A group) d D n.
     group_complex (C,d) /\ group_subcomplex (C,d) D
     ==> (!x. x IN relative_cycles (C,d) D n
              ==> d n x IN
                  group_kernel (C (n - &1),C (n - &1 - &1)) (d (n - &1))
                  INTER D (n - &1)) /\
         (!x. x IN relative_boundaries (C,d) D n
              ==> d n x IN IMAGE (d n) (D n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`C:int->A group`; `d:int->A->A`; `n:int`]
    REL_COMPLEX_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `n:int` o
    GEN_REWRITE_RULE I [group_subcomplex]) THEN
  REWRITE_TAC[relative_cycles; relative_boundaries; IN_ELIM_THM;
              group_kernel; IN_INTER; IN_IMAGE] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:A` THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`n:int`; `x:A`] o CONJUNCT2 o
      CONJUNCT2 o GEN_REWRITE_RULE I [group_complex]) THEN
    ASM_REWRITE_TAC[INT_ARITH `n - &1 - &1 = n - &2`];
    X_GEN_TAC `z:A` THEN
    DISCH_THEN(X_CHOOSE_THEN `y:A` (X_CHOOSE_THEN `e:A`
      STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `e:A` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `e IN group_carrier ((C:int->A group) n)`
      ASSUME_TAC THENL
     [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    MP_TAC(MATCH_MP GROUP_HOMOMORPHISM_MUL (ASSUME
      `group_homomorphism ((C:int->A group) n,C (n - &1))
         ((d:int->A->A) n)`)) THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
    ASM_SIMP_TAC[GROUP_MUL_LID]]);;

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
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`C:int->A group`; `d:int->A->A`; `D:int->A->bool`;
                 `n:int`] REL_CONNECTING_SETS) THEN
  MP_TAC(ISPECL [`C:int->A group`; `d:int->A->A`; `D:int->A->bool`;
                 `n - &1`] REL_SUBCOMPLEX_HOMOLOGY) THEN
  MP_TAC(ISPECL [`C:int->A group`; `d:int->A->A`; `D:int->A->bool`;
                 `n:int`] REL_SUBCOMPLEX_HOMOLOGY) THEN
  MP_TAC(ISPECL [`C:int->A group`; `d:int->A->A`; `D:int->A->bool`;
                 `n - &1`] REL_SUBCOMPLEX_SETS) THEN
  MP_TAC(ISPECL [`C:int->A group`; `d:int->A->A`; `D:int->A->bool`;
                 `n:int`] REL_SUBCOMPLEX_SETS) THEN
  MP_TAC(ISPECL [`C:int->A group`; `d:int->A->A`; `n - &1`]
    REL_COMPLEX_FACTS) THEN
  MP_TAC(ISPECL [`C:int->A group`; `d:int->A->A`; `n:int`]
    REL_COMPLEX_FACTS) THEN
  ASM_REWRITE_TAC[INT_ARITH `(n - &1) + &1 = n`] THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `relative_connecting (C,d) D n =
    (\c. right_coset ((C:int->A group) (n - &1))
           (IMAGE ((d:int->A->A) n) (D n)) (d n (@x. x IN c)))`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM; relative_connecting]; ALL_TAC] THEN
  ASM_REWRITE_TAC[relative_complex_homology] THEN
  MATCH_MP_TAC REL_QUOTIENT_INDUCED THEN ASM_REWRITE_TAC[ETA_AX]);;

(* the chain map of a relative chain map restricts to the subcomplexes *)
let REL_SUBCOMPLEX_CHAIN_MAP = prove
 (`!(C:int->A group) d D (C':int->B group) d' D' f.
     relative_chain_map (C,d) D (C',d') D' f
     ==> complex_chain_map (subcomplex_complex (C,d) D)
                           (subcomplex_complex (C',d') D') f`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [relative_chain_map]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [complex_chain_map]) THEN
  SUBGOAL_THEN
   `group_complex (subcomplex_complex ((C:int->A group),
     (d:int->A->A)) D) /\
    group_complex (subcomplex_complex ((C':int->B group),(d':int->B->B))
                     D')`
  MP_TAC THENL [ASM_SIMP_TAC[GROUP_COMPLEX_SUBCOMPLEX]; ALL_TAC] THEN
  REWRITE_TAC[subcomplex_complex; complex_chain_map] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[group_subcomplex]) THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_INTO_SUBGROUP_EQ;
               GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP; SUBSET;
               FORALL_IN_IMAGE] THEN
  ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]);;

let RELATIVE_CONNECTING_NATURAL = prove
 (`!(C:int->A group) d D (C':int->B group) d' D' f n x.
     relative_chain_map (C,d) D (C',d') D' f /\
     x IN group_carrier (relative_complex_homology (C,d) D n)
     ==> relative_connecting (C',d') D' n
           (relative_complex_induced (C,d) D (C',d') D' f n x) =
         complex_induced (subcomplex_complex (C,d) D)
           (subcomplex_complex (C',d') D') f (n - &1)
           (relative_connecting (C,d) D n x)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [relative_chain_map]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [complex_chain_map]) THEN
  SUBGOAL_THEN `(@z:A. z IN x) IN relative_cycles (C,d) D n`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`C:int->A group`; `d:int->A->A`; `D:int->A->bool`;
                   `n:int`] REL_RELATIVE_COSETS) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[relative_complex_induced] THEN
  MP_TAC(ISPECL [`C':int->B group`; `d':int->B->B`; `D':int->B->bool`;
                 `n:int`] RELATIVE_CONNECTING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `(f:int->A->B) n (@z:A.
    z IN x)` o CONJUNCT2) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[REL_CHAIN_MAP_SETS];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[relative_connecting] THEN
  MP_TAC(ISPECL [`\n. subgroup_generated ((C:int->A group) n) (D n)`;
                 `d:int->A->A`;
                 `\n. subgroup_generated ((C':int->B group) n) (D' n)`;
                 `d':int->B->B`; `f:int->A->B`; `n - &1`]
    COMPLEX_INDUCED) THEN
  MP_TAC(ISPECL [`C:int->A group`; `d:int->A->A`; `D:int->A->bool`;
                 `C':int->B group`; `d':int->B->B`; `D':int->B->bool`;
                 `f:int->A->B`] REL_SUBCOMPLEX_CHAIN_MAP) THEN
  ASM_REWRITE_TAC[subcomplex_complex] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `(d:int->A->A) n (@z:A.
    z IN x)` o CONJUNCT2) THEN
  MP_TAC(ISPECL [`C:int->A group`; `d:int->A->A`; `D:int->A->bool`;
                 `n - &1`] REL_SUBCOMPLEX_HOMOLOGY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[RIGHT_COSET_SUBGROUP_GENERATED;
              INT_ARITH `(n - &1) + &1 = n`] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[REL_CONNECTING_SETS]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[relative_cycles; IN_ELIM_THM]) THEN
  ASM_SIMP_TAC[]);;

(* exactness of the induced maps of quotients z1/b1 -> z2/b2 -> z3/b3,
   from f, g mapping cycles to cycles and boundaries to boundaries, with
   g (f x) a boundary for every cycle x, and every cycle y with g y a
   boundary equal to some f x up to a boundary *)
let REL_QUOTIENT_EXACT = prove
 (`!(G1:A group) z1 b1 (G2:B group) z2 b2 (G3:C group) z3 b3 f g.
     abelian_group G1 /\ z1 subgroup_of G1 /\ b1 subgroup_of G1 /\
     b1 SUBSET z1 /\
     abelian_group G2 /\ z2 subgroup_of G2 /\ b2 subgroup_of G2 /\
     b2 SUBSET z2 /\
     abelian_group G3 /\ z3 subgroup_of G3 /\ b3 subgroup_of G3 /\
     b3 SUBSET z3 /\
     group_homomorphism (G1,G2) f /\ group_homomorphism (G2,G3) g /\
     (!x. x IN z1 ==> f x IN z2) /\ (!x. x IN b1 ==> f x IN b2) /\
     (!x. x IN z2 ==> g x IN z3) /\ (!x. x IN b2 ==> g x IN b3) /\
     (!x. x IN z1 ==> g (f x) IN b3) /\
     (!y. y IN z2 /\ g y IN b3
          ==> ?x. x IN z1 /\ group_div G2 y (f x) IN b2)
     ==> group_exactness
           (quotient_group (subgroup_generated G1 z1) b1,
            quotient_group (subgroup_generated G2 z2) b2,
            quotient_group (subgroup_generated G3 z3) b3)
           ((\c. right_coset G2 b2 (f (@x. x IN c))),
            (\c. right_coset G3 b3 (g (@x. x IN c))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G1:A group`; `z1:A->bool`; `b1:A->bool`; `G2:B group`;
                 `z2:B->bool`; `b2:B->bool`; `f:A->B`]
    REL_QUOTIENT_INDUCED) THEN
  MP_TAC(ISPECL [`G2:B group`; `z2:B->bool`; `b2:B->bool`; `G3:C group`;
                 `z3:C->bool`; `b3:C->bool`; `g:B->C`]
    REL_QUOTIENT_INDUCED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "g")) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "f")) THEN
  ASM_REWRITE_TAC[group_exactness] THEN
  MP_TAC(ISPECL [`G1:A group`; `z1:A->bool`; `b1:A->bool`]
    VCX_QUOTIENT_COSETS) THEN
  MP_TAC(ISPECL [`G2:B group`; `z2:B->bool`; `b2:B->bool`]
    VCX_QUOTIENT_COSETS) THEN
  MP_TAC(ISPECL [`G3:C group`; `z3:C->bool`; `b3:C->bool`]
    VCX_QUOTIENT_COSETS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> LABEL_TAC "id3" (el 1 (CONJUNCTS th)) THEN
                       LABEL_TAC "eqB3" (el 4 (CONJUNCTS th))) THEN
  DISCH_THEN(fun th -> LABEL_TAC "car2" (el 0 (CONJUNCTS th)) THEN
                       LABEL_TAC "eq2" (el 3 (CONJUNCTS th))) THEN
  DISCH_THEN(LABEL_TAC "car1" o CONJUNCT1) THEN
  REWRITE_TAC[group_image; group_kernel] THEN
  USE_THEN "car1" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "car2" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "id3" (fun th -> REWRITE_TAC[th]) THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `c:B->bool` THEN EQ_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "f" (fun th -> ASM_SIMP_TAC[th]) THEN
    USE_THEN "g" (fun th -> ASM_SIMP_TAC[th]) THEN
    USE_THEN "eqB3" (fun th -> ASM_SIMP_TAC[th]) THEN
    ASM_MESON_TAC[];
    REWRITE_TAC[LEFT_AND_EXISTS_THM; LEFT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `y:B` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)
      MP_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "g" (fun th -> ASM_SIMP_TAC[th]) THEN
    USE_THEN "eqB3" (fun th -> ASM_SIMP_TAC[th]) THEN DISCH_TAC THEN
    SUBGOAL_THEN `?x:A. x IN z1 /\ group_div G2 y ((f:A->B) x) IN b2`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `right_coset (G1:A group) b1 x` THEN
    CONJ_TAC THENL [ALL_TAC; EXISTS_TAC `x:A` THEN
      ASM_REWRITE_TAC[]] THEN
    USE_THEN "f" (fun th -> ASM_SIMP_TAC[th]) THEN
    USE_THEN "eq2" (fun th -> ASM_SIMP_TAC[th])]);;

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
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`C:int->A group`; `d:int->A->A`; `D:int->A->bool`;
                 `n:int`] REL_CONNECTING_SETS) THEN
  MP_TAC(ISPECL [`C:int->A group`; `d:int->A->A`; `D:int->A->bool`;
                 `n - &1`] REL_SUBCOMPLEX_HOMOLOGY) THEN
  MP_TAC(ISPECL [`C:int->A group`; `d:int->A->A`; `D:int->A->bool`;
                 `n:int`] REL_SUBCOMPLEX_HOMOLOGY) THEN
  MP_TAC(ISPECL [`C:int->A group`; `d:int->A->A`; `D:int->A->bool`;
                 `n - &1`] REL_SUBCOMPLEX_SETS) THEN
  MP_TAC(ISPECL [`C:int->A group`; `d:int->A->A`; `D:int->A->bool`;
                 `n:int`] REL_SUBCOMPLEX_SETS) THEN
  MP_TAC(ISPECL [`C:int->A group`; `d:int->A->A`; `n - &1`]
    COMPLEX_HOMOLOGY_COSETS) THEN
  MP_TAC(ISPECL [`C:int->A group`; `d:int->A->A`; `n:int`]
    COMPLEX_HOMOLOGY_COSETS) THEN
  MP_TAC(ISPECL [`C:int->A group`; `d:int->A->A`; `n - &1`]
    REL_COMPLEX_FACTS) THEN
  MP_TAC(ISPECL [`C:int->A group`; `d:int->A->A`; `n:int`]
    REL_COMPLEX_FACTS) THEN
  ASM_REWRITE_TAC[INT_ARITH `(n - &1) + &1 = n`] THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_subcomplex]) THEN
  DISCH_THEN(fun th -> MP_TAC(SPEC `n:int` th) THEN
                       MP_TAC(SPEC `n + &1` th)) THEN
  REWRITE_TAC[INT_ARITH `(n + &1) - &1 = n`] THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `group_id ((C:int->A group) n) IN D n /\
    (d:int->A->A) n (group_id (C n)) = group_id (C (n - &1)) /\
    (!x. x IN D n ==> x IN group_carrier (C n)) /\
    (!x. x IN D (n + &1) ==> x IN group_carrier (C (n + &1)))`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[subgroup_of; SUBSET; GROUP_HOMOMORPHISM_OF_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!m. complex_induced (subcomplex_complex (C,d) D) (C,
     d) (\n x. x) m =
         (\c. right_coset ((C:int->A group) m)
                (group_image (C (m + &1),C m) ((d:int->A->A) (m + &1)))
                (@x. x IN c))) /\
    relative_complex_induced (C,d) (zero_subcomplex C) (C,d) D
      (\n x. x) n =
    (\c. right_coset (C n) (relative_boundaries (C,
      d) D n) (@x. x IN c)) /\
    relative_connecting (C,d) D n =
    (\c. right_coset (C (n - &1)) (IMAGE (d n) (D n))
           (d n (@x. x IN c)))`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM; subcomplex_complex; complex_induced;
                    relative_complex_induced; relative_connecting];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[complex_homology; relative_complex_homology;
                  INT_ARITH `(n - &1) + &1 = n`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC(BETA_RULE(ISPECL
     [`(C:int->A group) n`;
      `group_kernel ((C:int->A group) n,C (n - &1)) ((d:int->A->A) n)
       INTER (D:int->A->bool) n`;
      `IMAGE ((d:int->A->A) (n + &1)) ((D:int->A->bool) (n + &1))`;
      `(C:int->A group) n`;
      `group_kernel ((C:int->A group) n,C (n - &1)) ((d:int->A->A) n)`;
      `group_image ((C:int->A group) (n + &1),
        C n) ((d:int->A->A) (n + &1))`;
      `(C:int->A group) n`;
      `relative_cycles ((C:int->A group),(d:int->A->A)) D n`;
      `relative_boundaries ((C:int->A group),(d:int->A->A)) D n`;
      `\x:A. x`; `\x:A. x`] REL_QUOTIENT_EXACT)) THEN
    ASM_REWRITE_TAC[GROUP_HOMOMORPHISM_ID] THEN
    REWRITE_TAC[GSYM SUBSET] THEN ASM_REWRITE_TAC[INTER_SUBSET] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[group_image] THEN MATCH_MP_TAC IMAGE_SUBSET THEN
      ASM_REWRITE_TAC[SUBSET];
      MATCH_MP_TAC SUBSET_TRANS THEN
        EXISTS_TAC `(D:int->A->bool) n` THEN
      ASM_REWRITE_TAC[INTER_SUBSET];
      X_GEN_TAC `y:A` THEN
      REWRITE_TAC[relative_boundaries; IN_ELIM_THM; group_kernel;
                  IN_INTER; group_image; IN_IMAGE] THEN
      DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
        (X_CHOOSE_THEN `w:A` (X_CHOOSE_THEN `e:A`
          STRIP_ASSUME_TAC))) THEN
      EXISTS_TAC `e:A` THEN
      SUBGOAL_THEN `e IN group_carrier ((C:int->A group) n) /\
                    (d:int->A->A) (n + &1) w IN group_carrier (C n)`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC `(d:int->A->A) n y = group_id (C (n - &1))` THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(MATCH_MP GROUP_HOMOMORPHISM_MUL (ASSUME
        `group_homomorphism ((C:int->A group) n,C (n - &1))
           ((d:int->A->A) n)`)) THEN
      DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
      ASM_SIMP_TAC[GROUP_MUL_LID] THEN DISCH_TAC THEN
      EXISTS_TAC `w:A` THEN
      ASM_SIMP_TAC[group_div; GSYM GROUP_MUL_ASSOC; GROUP_MUL_RINV;
                   GROUP_MUL_RID; GROUP_INV]];
    MATCH_MP_TAC(BETA_RULE(ISPECL
     [`(C:int->A group) n`;
      `group_kernel ((C:int->A group) n,C (n - &1)) ((d:int->A->A) n)`;
      `group_image ((C:int->A group) (n + &1),
        C n) ((d:int->A->A) (n + &1))`;
      `(C:int->A group) n`;
      `relative_cycles ((C:int->A group),(d:int->A->A)) D n`;
      `relative_boundaries ((C:int->A group),(d:int->A->A)) D n`;
      `(C:int->A group) (n - &1)`;
      `group_kernel ((C:int->A group) (n - &1),C (n - &1 - &1))
         ((d:int->A->A) (n - &1)) INTER (D:int->A->bool) (n - &1)`;
      `IMAGE ((d:int->A->A) n) ((D:int->A->bool) n)`;
      `\x:A. x`; `(d:int->A->A) n`] REL_QUOTIENT_EXACT)) THEN
    ASM_REWRITE_TAC[GROUP_HOMOMORPHISM_ID] THEN
    REWRITE_TAC[GSYM SUBSET] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[group_kernel; IN_ELIM_THM; IN_IMAGE] THEN
      REPEAT STRIP_TAC THEN
        EXISTS_TAC `group_id ((C:int->A group) n)` THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `y:A` THEN
      REWRITE_TAC[relative_cycles; IN_ELIM_THM; IN_IMAGE] THEN
      DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
        (X_CHOOSE_THEN `e:A` STRIP_ASSUME_TAC)) THEN
      EXISTS_TAC `group_mul ((C:int->A group) n) (group_inv (C
        n) e) y` THEN
      SUBGOAL_THEN `e IN group_carrier ((C:int->A group) n)`
        ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[group_div; GROUP_INV_MUL; GROUP_INV_INV;
        GROUP_MUL_ASSOC;
                   GROUP_MUL_RINV; GROUP_MUL_LID; GROUP_INV;
                     GROUP_MUL] THEN
      REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[GROUP_INV; GROUP_MUL] THEN
      MP_TAC(MATCH_MP GROUP_HOMOMORPHISM_MUL (ASSUME
        `group_homomorphism ((C:int->A group) n,C (n - &1))
           ((d:int->A->A) n)`)) THEN
      MP_TAC(MATCH_MP GROUP_HOMOMORPHISM_INV (ASSUME
        `group_homomorphism ((C:int->A group) n,C (n - &1))
           ((d:int->A->A) n)`)) THEN
      ASM_SIMP_TAC[GROUP_INV] THEN REPEAT DISCH_TAC THEN
      ASM_SIMP_TAC[GROUP_MUL_LINV] THEN ASM_MESON_TAC[SUBSET]];
    MATCH_MP_TAC(BETA_RULE(ISPECL
     [`(C:int->A group) n`;
      `relative_cycles ((C:int->A group),(d:int->A->A)) D n`;
      `relative_boundaries ((C:int->A group),(d:int->A->A)) D n`;
      `(C:int->A group) (n - &1)`;
      `group_kernel ((C:int->A group) (n - &1),C (n - &1 - &1))
         ((d:int->A->A) (n - &1)) INTER (D:int->A->bool) (n - &1)`;
      `IMAGE ((d:int->A->A) n) ((D:int->A->bool) n)`;
      `(C:int->A group) (n - &1)`;
      `group_kernel ((C:int->A group) (n - &1),C (n - &1 - &1))
         ((d:int->A->A) (n - &1))`;
      `group_image ((C:int->A group) n,C (n - &1)) ((d:int->A->A) n)`;
      `(d:int->A->A) n`; `\x:A. x`] REL_QUOTIENT_EXACT)) THEN
    ASM_REWRITE_TAC[GROUP_HOMOMORPHISM_ID] THEN
    REWRITE_TAC[GSYM SUBSET; INTER_SUBSET] THEN
    REWRITE_TAC[relative_cycles; group_image; IN_ELIM_THM; IN_IMAGE;
                IN_INTER] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC IMAGE_SUBSET THEN ASM_REWRITE_TAC[SUBSET];
      MESON_TAC[];
      X_GEN_TAC `y:A` THEN
      DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
        (X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC)) THEN
      EXISTS_TAC `x:A` THEN
      SUBGOAL_THEN `y IN group_carrier ((C:int->A group) (n - &1))`
      ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC `y = (d:int->A->A) n x` THEN
      DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
      ASM_SIMP_TAC[GROUP_DIV_REFL] THEN
      EXISTS_TAC `group_id ((C:int->A group) n)` THEN
        ASM_REWRITE_TAC[]]]);;

(* the chains of a subcomplex of a vertex complex as a subcomplex *)
let vertex_subcomplex = new_definition
  `vertex_subcomplex L = \n. group_carrier (FST (vertex_chains L) n)`;;

let GROUP_SUBCOMPLEX_VERTEX = prove
 (`!K L. vertex_complex K /\ vertex_complex L /\ L SUBSET K
         ==> group_subcomplex (vertex_chains K) (vertex_subcomplex L) /\
             subcomplex_complex (vertex_chains K)
               (vertex_subcomplex L) =
             vertex_chains L`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `L:(int list)->bool` GROUP_COMPLEX_VERTEX_CHAINS) THEN
  ASM_REWRITE_TAC[vertex_chains] THEN
  DISCH_THEN(ASSUME_TAC o BETA_RULE o MATCH_MP REL_COMPLEX_FACTS) THEN
  REWRITE_TAC[vertex_subcomplex; vertex_chains; group_subcomplex;
              subcomplex_complex; PAIR_EQ] THEN
  ASM_SIMP_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP VCX_GENERATORS_MONO) THEN
  ASM_SIMP_TAC[VCX_FREE_ABELIAN_SUBGROUP; FUN_EQ_THM]);;

(* the intersection of two vertex complexes is one *)
let REL_VERTEX_COMPLEX_INTER = prove
 (`!L S. vertex_complex L /\ vertex_complex S
         ==> vertex_complex (L INTER S)`,
  REWRITE_TAC[vertex_complex; IN_INTER] THEN
  MESON_TAC[FINITE_INTER]);;

(* the generators of a union and of an intersection of complexes *)
let REL_GENERATORS_UNION_INTER = prove
 (`!L S n. vertex_generators (L UNION S) n =
           vertex_generators L n UNION vertex_generators S n /\
           vertex_generators (L INTER S) n =
           vertex_generators L n INTER vertex_generators S n`,
  REWRITE_TAC[vertex_generators; EXTENSION; IN_UNION; IN_INTER;
              IN_ELIM_THM] THEN
  MESON_TAC[GENERATOR_VERTICES]);;

(* the identity is a relative chain map from (S,M) to (K,L) when
   M SUBSET S SUBSET K and M SUBSET L SUBSET K *)
let REL_VERTEX_CHAIN_MAP = prove
 (`!S M K L.
     vertex_complex S /\ vertex_complex M /\ vertex_complex K /\
     vertex_complex L /\ M SUBSET S /\ S SUBSET K /\ M SUBSET L /\
     L SUBSET K
     ==> relative_chain_map (vertex_chains S) (vertex_subcomplex M)
           (vertex_chains K) (vertex_subcomplex L) (\n x. x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`K:(int list)->bool`; `L:(int list)->bool`]
    GROUP_SUBCOMPLEX_VERTEX) THEN
  MP_TAC(SPECL [`S:(int list)->bool`; `M:(int list)->bool`]
    GROUP_SUBCOMPLEX_VERTEX) THEN
  MP_TAC(SPEC `K:(int list)->bool` GROUP_COMPLEX_VERTEX_CHAINS) THEN
  MP_TAC(SPEC `S:(int list)->bool` GROUP_COMPLEX_VERTEX_CHAINS) THEN
  ASM_REWRITE_TAC[vertex_chains; vertex_subcomplex] THEN
  REPEAT DISCH_TAC THEN
  ASM_REWRITE_TAC[relative_chain_map; complex_chain_map] THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; FREE_ABELIAN_GROUP; SUBSET;
              FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  MP_TAC(SPECL [`K:(int list)->bool`; `S:(int list)->bool`]
    VCX_GENERATORS_MONO) THEN
  MP_TAC(SPECL [`L:(int list)->bool`; `M:(int list)->bool`]
    VCX_GENERATORS_MONO) THEN
  ASM_REWRITE_TAC[SUBSET] THEN MESON_TAC[]);;

(* the relative cycles and boundaries of vertex chains *)
let REL_VERTEX_RELATIVE_SETS = prove
 (`!X Y n.
     relative_cycles (vertex_chains X) (vertex_subcomplex Y) n =
     {c | frag_support c SUBSET vertex_generators X n /\
          frag_support
            (frag_extend (\g. vertex_boundary n
              (generator_vertices g)) c)
          SUBSET vertex_generators Y (n - &1)} /\
     relative_boundaries (vertex_chains X) (vertex_subcomplex Y) n =
     {z | ?y x. frag_support y SUBSET vertex_generators X (n + &1) /\
                frag_support x SUBSET vertex_generators Y n /\
                z = frag_add
                      (frag_extend
                         (\g. vertex_boundary (n + &1)
                           (generator_vertices g))
                         y) x}`,
  REWRITE_TAC[vertex_chains; vertex_subcomplex; relative_cycles;
              relative_boundaries; FREE_ABELIAN_GROUP; IN_ELIM_THM]);;

(* the boundary of a chain of a vertex complex is a chain of it *)
let REL_VERTEX_BOUNDARY_SUPPORT = prove
 (`!Y m c.
     vertex_complex Y /\ frag_support c SUBSET vertex_generators Y m
     ==> frag_support
           (frag_extend (\g. vertex_boundary m
             (generator_vertices g)) c)
         SUBSET vertex_generators Y (m - &1)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_COMPLEX_VERTEX_CHAINS) THEN
  REWRITE_TAC[vertex_chains] THEN
  DISCH_THEN(MP_TAC o SPEC `m:int` o MATCH_MP REL_COMPLEX_FACTS) THEN
  REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[]);;

(* sums and differences of chains with support in s have support in s *)
let REL_SUPPORT_ADD_SUB = prove
 (`!x y (s:A->bool).
     frag_support x SUBSET s /\ frag_support y SUBSET s
     ==> frag_support (frag_add x y) SUBSET s /\
         frag_support (frag_sub x y) SUBSET s`,
  MESON_TAC[FRAG_SUPPORT_ADD; FRAG_SUPPORT_SUB; UNION_SUBSET;
            SUBSET_TRANS]);;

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
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `vertex_complex (L INTER S) /\ L SUBSET K
    /\ S SUBSET K /\
                L INTER S SUBSET L /\ L INTER S SUBSET S`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REL_VERTEX_COMPLEX_INTER] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`S:(int list)->bool`; `L INTER S:(int list)->bool`;
                 `K:(int list)->bool`; `L:(int list)->bool`]
    REL_VERTEX_CHAIN_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(REWRITE_RULE[PAIR] (ISPECL
   [`FST (vertex_chains S)`; `SND (vertex_chains S)`;
    `vertex_subcomplex (L INTER S)`;
    `FST (vertex_chains K)`; `SND (vertex_chains K)`;
    `vertex_subcomplex L`; `\n:int x:generator frag. x`; `n:int`]
   REL_CHAIN_MAP_SETS)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "maps" o CONJUNCT1) THEN
  MP_TAC(REWRITE_RULE[PAIR] (ISPECL
   [`FST (vertex_chains S)`; `SND (vertex_chains S)`;
    `vertex_subcomplex (L INTER S)`;
    `FST (vertex_chains K)`; `SND (vertex_chains K)`;
    `vertex_subcomplex L`; `\n:int x:generator frag. x`; `n:int`]
   RELATIVE_COMPLEX_INDUCED)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ind")) THEN
  MP_TAC(REWRITE_RULE[PAIR] (ISPECL
   [`FST (vertex_chains S)`; `SND (vertex_chains S)`;
    `vertex_subcomplex (L INTER S)`; `n:int`] REL_RELATIVE_COSETS)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_COMPLEX_VERTEX_CHAINS; GROUP_SUBCOMPLEX_VERTEX];
    DISCH_THEN(fun th -> LABEL_TAC "carS" (el 0 (CONJUNCTS th)) THEN
                         LABEL_TAC "idS" (el 1 (CONJUNCTS th)) THEN
                         LABEL_TAC "eqBS" (el 4 (CONJUNCTS th)))] THEN
  MP_TAC(REWRITE_RULE[PAIR] (ISPECL
   [`FST (vertex_chains K)`; `SND (vertex_chains K)`;
    `vertex_subcomplex L`; `n:int`] REL_RELATIVE_COSETS)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_COMPLEX_VERTEX_CHAINS; GROUP_SUBCOMPLEX_VERTEX];
    DISCH_THEN(fun th -> LABEL_TAC "carK" (el 0 (CONJUNCTS th)) THEN
                         LABEL_TAC "idK" (el 1 (CONJUNCTS th)) THEN
                         LABEL_TAC "eqK" (el 3 (CONJUNCTS th)) THEN
                         LABEL_TAC "eqBK" (el 4 (CONJUNCTS th)))] THEN
  REWRITE_TAC[GROUP_ISOMORPHISM_EPIMORPHISM_ALT; GROUP_EPIMORPHISM;
              group_image] THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "carS" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "carK" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "idS" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "idK" (fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN
    X_GEN_TAC `u:generator frag->bool` THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `v:generator frag->bool`
        (CONJUNCTS_THEN2 SUBST1_TAC
          (X_CHOOSE_THEN `c:generator frag` STRIP_ASSUME_TAC))) THEN
      ASM_REWRITE_TAC[] THEN EXISTS_TAC `c:generator frag` THEN
      CONJ_TAC THENL
       [USE_THEN "maps" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "ind" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      DISCH_THEN(X_CHOOSE_THEN `c:generator frag` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN
       `?c'. c' IN relative_cycles (vertex_chains S)
                     (vertex_subcomplex (L INTER S)) n /\
             group_div (FST (vertex_chains K) n) c c' IN
             relative_boundaries (vertex_chains K)
               (vertex_subcomplex L) n`
      STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC `c IN relative_cycles (vertex_chains K)
                          (vertex_subcomplex L) n` THEN
        SUBST1_TAC(SYM(ASSUME `L UNION S:(int list)->bool = K`)) THEN
        REWRITE_TAC[REL_VERTEX_RELATIVE_SETS; IN_ELIM_THM;
          vertex_chains;
                    FREE_ABELIAN_GROUP; group_div;
                      REL_GENERATORS_UNION_INTER;
                    FST] THEN
        STRIP_TAC THEN
        MP_TAC(ISPECL [`c:generator frag`; `vertex_generators S n`;
                       `vertex_generators L n`] FRAG_SPLIT) THEN
        ANTS_TAC THENL
         [ONCE_REWRITE_TAC[UNION_COMM] THEN ASM_REWRITE_TAC[];
          REWRITE_TAC[LEFT_IMP_EXISTS_THM]] THEN
        MAP_EVERY X_GEN_TAC [`c':generator frag`;
          `e:generator frag`] THEN
        STRIP_TAC THEN EXISTS_TAC `c':generator frag` THEN
        SUBGOAL_THEN
         `frag_extend (\g. vertex_boundary n
           (generator_vertices g)) c' =
          frag_sub (frag_extend (\g. vertex_boundary n
            (generator_vertices g))
                      c)
                   (frag_extend (\g. vertex_boundary n
                     (generator_vertices g))
                      e)`
        ASSUME_TAC THENL
         [EXPAND_TAC "c" THEN REWRITE_TAC[FRAG_EXTEND_ADD] THEN
          CONV_TAC FRAG_MODULE;
          ALL_TAC] THEN
        MP_TAC(ISPECL [`S:(int list)->bool`; `n:int`;
          `c':generator frag`]
          REL_VERTEX_BOUNDARY_SUPPORT) THEN
        MP_TAC(ISPECL [`L:(int list)->bool`; `n:int`;
          `e:generator frag`]
          REL_VERTEX_BOUNDARY_SUPPORT) THEN
        ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
        ASM_SIMP_TAC[SUBSET_INTER; REL_SUPPORT_ADD_SUB] THEN
        MAP_EVERY EXISTS_TAC [`frag_0:generator frag`;
          `e:generator frag`] THEN
        ASM_REWRITE_TAC[FRAG_SUPPORT_0; EMPTY_SUBSET;
          FRAG_EXTEND_0] THEN
        EXPAND_TAC "c" THEN CONV_TAC FRAG_MODULE;
        ALL_TAC] THEN
      EXISTS_TAC `right_coset (FST (vertex_chains S) n)
                    (relative_boundaries (vertex_chains S)
                       (vertex_subcomplex (L INTER S)) n) c'` THEN
      CONJ_TAC THENL [ALL_TAC; EXISTS_TAC `c':generator frag` THEN
                               ASM_REWRITE_TAC[]] THEN
      ASM_REWRITE_TAC[] THEN
        USE_THEN "ind" (fun th -> ASM_SIMP_TAC[th]) THEN
      USE_THEN "eqK" (fun th -> ASM_SIMP_TAC[th]) THEN
      USE_THEN "maps" (fun th -> ASM_SIMP_TAC[th])];
    REWRITE_TAC[IN_ELIM_THM; LEFT_AND_EXISTS_THM;
      LEFT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `x:generator frag->bool` THEN
      X_GEN_TAC `c:generator frag` THEN
    DISCH_THEN(fun th -> MP_TAC(CONJUNCT2 th) THEN
      ASSUME_TAC(CONJUNCT1(CONJUNCT1 th)) THEN
      SUBST1_TAC(CONJUNCT2(CONJUNCT1 th))) THEN
    USE_THEN "ind" (fun th -> ASM_SIMP_TAC[th]) THEN
    USE_THEN "maps" (fun th -> ASM_SIMP_TAC[th]) THEN
    USE_THEN "eqBK" (fun th -> ASM_SIMP_TAC[th]) THEN
    USE_THEN "eqBS" (fun th -> ASM_SIMP_TAC[th]) THEN
    UNDISCH_TAC `c IN relative_cycles (vertex_chains S)
                        (vertex_subcomplex (L INTER S)) n` THEN
    SUBST1_TAC(SYM(ASSUME `L UNION S:(int list)->bool = K`)) THEN
    REWRITE_TAC[REL_VERTEX_RELATIVE_SETS; IN_ELIM_THM;
                REL_GENERATORS_UNION_INTER] THEN
    STRIP_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `b:generator frag`
      (X_CHOOSE_THEN `x':generator frag` (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM))))) THEN
    MP_TAC(ISPECL [`b:generator frag`; `vertex_generators S (n + &1)`;
                   `vertex_generators L (n + &1)`] FRAG_SPLIT) THEN
    ANTS_TAC THENL
     [ONCE_REWRITE_TAC[UNION_COMM] THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[LEFT_IMP_EXISTS_THM]] THEN
    MAP_EVERY X_GEN_TAC [`b':generator frag`; `e:generator frag`] THEN
    STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`b':generator frag`;
      `frag_sub c (frag_extend
         (\g. vertex_boundary (n + &1) (generator_vertices
           g)) b')`] THEN
    MP_TAC(ISPECL [`S:(int list)->bool`; `n + &1`; `b':generator frag`]
      REL_VERTEX_BOUNDARY_SUPPORT) THEN
    MP_TAC(ISPECL [`L:(int list)->bool`; `n + &1`; `e:generator frag`]
      REL_VERTEX_BOUNDARY_SUPPORT) THEN
    ASM_REWRITE_TAC[INT_ARITH `(n + &1) - &1 = n`] THEN
      REPEAT DISCH_TAC THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    TRY(CONV_TAC FRAG_MODULE THEN NO_TAC) THEN
    REWRITE_TAC[SUBSET_INTER] THEN CONJ_TAC THENL
     [SUBGOAL_THEN
       `frag_sub c (frag_extend
          (\g. vertex_boundary (n + &1) (generator_vertices g)) b') =
        frag_add (frag_extend
          (\g. vertex_boundary (n + &1) (generator_vertices g)) e) x'`
      SUBST1_TAC THENL
       [EXPAND_TAC "c" THEN EXPAND_TAC "b" THEN
        REWRITE_TAC[FRAG_EXTEND_ADD] THEN CONV_TAC FRAG_MODULE;
        ASM_SIMP_TAC[REL_SUPPORT_ADD_SUB]];
      ASM_SIMP_TAC[REL_SUPPORT_ADD_SUB]]]);;
