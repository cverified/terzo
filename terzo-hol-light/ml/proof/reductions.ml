(* ========================================================================= *)
(* Reductions, equivalences, effective homology and spaces (blueprint,      *)
(* section "Reductions, equivalences and the perturbation lemmas",           *)
(* subsection "Reductions and equivalences").                                *)
(* ========================================================================= *)

needs "proof/finite.ml";;

(* the simplifier with conditional rewrites nested up to depth 20, not
   3: the side conditions say that a chain lies in a carrier, and they
   are proved by the rules for the maps, one for each map applied; used
   in perturbation.ml and bicones.ml *)
let DEEP_SIMP_CONV thl = GEN_SIMPLIFY_CONV TOP_DEPTH_SQCONV (basic_ss
  []) 20 thl;;

(* the same, as a tactic *)
let DEEP_SIMP_TAC thl = CONV_TAC(DEEP_SIMP_CONV thl);;

(* the chain of a generator, as a combination of any degree *)
let CHAIN_OF_GENERATOR_COMBINATION = prove
 (`!n g. chain_of (generator_combination n g) = frag_of g`,
  REWRITE_TAC[generator_combination; chain_of; terms_chain] THEN
  CONV_TAC FRAG_MODULE);;

(* ------------------------------------------------------------------------- *)
(* Definition "Valid reductions, equivalences, effective homology, spaces". *)
(* ------------------------------------------------------------------------- *)

(* the comment of reduction: c and d are valid complexes, f a chain map
   from c to d, g one from d to c, h a map of degree 1 from c to c, and
   f g = 1, d h + h d = 1 - g f, f h = 0, h g = 0, h h = 0 on the
   carriers *)
let valid_reduction = new_recursive_definition reduction_RECURSION
  `valid_reduction (Rdct c d f g h) <=>
     valid_complex c /\ valid_complex d /\
     valid_chain_map f /\ map_source f = c /\ map_target f = d /\
     valid_chain_map g /\ map_source g = d /\ map_target g = c /\
     valid_map h /\ map_degree h = &1 /\
     map_source h = c /\ map_target h = c /\
     (!n x. x IN group_carrier (FST (complex_of d) n)
            ==> map_frag f n (map_frag g n x) = x) /\
     (!n x. x IN group_carrier (FST (complex_of c) n)
            ==> frag_add (SND (complex_of c) (n + &1) (map_frag h n x))
                  (map_frag h (n - &1) (SND (complex_of c) n x)) =
                frag_sub x (map_frag g n (map_frag f n x))) /\
     (!n x. x IN group_carrier (FST (complex_of c) n)
            ==> map_frag f (n + &1) (map_frag h n x) = frag_0) /\
     (!n x. x IN group_carrier (FST (complex_of d) n)
            ==> map_frag h n (map_frag g n x) = frag_0) /\
     (!n x. x IN group_carrier (FST (complex_of c) n)
            ==> map_frag h (n + &1) (map_frag h n x) = frag_0)`;;

(* the comment of equivalence: two valid reductions with the same top *)
let valid_equivalence = new_recursive_definition equivalence_RECURSION
  `valid_equivalence (Hmeq l r) <=>
     valid_reduction l /\ valid_reduction r /\
     reduction_top l = reduction_top r`;;

(* the comment of effective_homology: a valid equivalence whose right
   bottom is the complex of a valid effective complex *)
let valid_efhm = new_recursive_definition effective_homology_RECURSION
  `valid_efhm (Efhm q e) <=>
     valid_equivalence q /\ valid_effective e /\
     equivalence_right q = effective_complex e`;;

(* the comment of space: a valid simplicial set with valid effective
   homology of its normalized chain complex, whose effective complex,
   like the chains, has no generators in negative degrees (the effective
   tensor product of two spaces needs this) *)
let is_space = new_recursive_definition space_RECURSION
  `is_space (Space x q) <=>
     valid_simplicial_set x /\ valid_efhm q
       /\ efhm_complex q = chains x /\
     (!n g. complex_member (effective_complex (efhm_effective q)) n g
            ==> &0 <= n)`;;

(* ------------------------------------------------------------------------- *)
(* Helpers: the group complexes of valid complexes and maps.                 *)
(* ------------------------------------------------------------------------- *)

(* an equation between chains that follows linearly from the given
   equations between chains (each without free universal quantifiers):
   the chains are compared at every generator, by integer arithmetic *)
let FRAG_LINEAR_TAC ths =
  let fun_eq = MESON[CONJUNCT1 frag_tybij; FUN_EQ_THM]
    `!x y:A frag. x = y <=> !a. dest_frag x a = dest_frag y a` in
  MAP_EVERY MP_TAC (rev ths) THEN
  GEN_REWRITE_TAC ONCE_DEPTH_CONV [fun_eq] THEN
  GEN_REWRITE_TAC TOP_DEPTH_CONV
    [DEST_FRAG_0; DEST_FRAG_NEG; DEST_FRAG_ADD; DEST_FRAG_SUB;
     BETA_THM] THEN
  REWRITE_TAC[IMP_IMP; AND_FORALL_THM] THEN
  TRY(MATCH_MP_TAC MONO_FORALL) THEN GEN_TAC THEN INT_ARITH_TAC;;

(* the meaning of a map is additive on all chains *)
let MAP_FRAG_ADDITIVE = prove
 (`!m n x y.
     map_frag m n frag_0 = frag_0 /\
     map_frag m n (frag_add x y) =
     frag_add (map_frag m n x) (map_frag m n y) /\
     map_frag m n (frag_sub x y) =
     frag_sub (map_frag m n x) (map_frag m n y) /\
     map_frag m n (frag_neg x) = frag_neg (map_frag m n x)`,
  REWRITE_TAC[map_frag; FRAG_EXTEND_0; FRAG_EXTEND_ADD;
              FRAG_EXTEND_SUB; FRAG_EXTEND_NEG]);;

(* the differentials of the group complex of a chain complex are
   additive on all chains *)
let COMPLEX_DIFFERENTIAL_ADDITIVE = prove
 (`!c n x y.
     SND (complex_of c) n frag_0 = frag_0 /\
     SND (complex_of c) n (frag_add x y) =
     frag_add (SND (complex_of c) n x) (SND (complex_of c) n y) /\
     SND (complex_of c) n (frag_sub x y) =
     frag_sub (SND (complex_of c) n x) (SND (complex_of c) n y) /\
     SND (complex_of c) n (frag_neg x) =
     frag_neg (SND (complex_of c) n x)`,
  REWRITE_TAC[SND_COMPLEX_OF; FRAG_EXTEND_0; FRAG_EXTEND_ADD;
              FRAG_EXTEND_SUB; FRAG_EXTEND_NEG]);;

(* the groups of the group complex of a chain complex are closed under
   the operations on chains *)
let CARRIER_COMPLEX_OF_CLOSED = prove
 (`!c n x y.
     frag_0 IN group_carrier (FST (complex_of c) n) /\
     (x IN group_carrier (FST (complex_of c) n) /\
      y IN group_carrier (FST (complex_of c) n)
      ==> frag_add x y IN group_carrier (FST (complex_of c) n) /\
          frag_sub x y IN group_carrier (FST (complex_of c) n)) /\
     (x IN group_carrier (FST (complex_of c) n)
      ==> frag_neg x IN group_carrier (FST (complex_of c) n))`,
  REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM] THEN
  REWRITE_TAC[FRAG_SUPPORT_0; EMPTY_SUBSET; FRAG_SUPPORT_NEG] THEN
  MESON_TAC[FRAG_SUPPORT_ADD; FRAG_SUPPORT_SUB; SUBSET_TRANS;
            UNION_SUBSET]);;

(* a valid map sends C_n of its source into C_(n+k) of its target *)
let MAP_FRAG_IN_CARRIER = prove
 (`!m n x.
     valid_map m /\
     x IN group_carrier (FST (complex_of (map_source m)) n)
     ==> map_frag m n x IN
         group_carrier (FST (complex_of (map_target m))
           (n + map_degree m))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `n:int` o MATCH_MP
    MAP_FRAG_HOMOMORPHISM) THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[]);;

(* the differential of a valid complex sends C_n into C_(n-1) *)
let DIFFERENTIAL_IN_CARRIER = prove
 (`!c n x.
     valid_complex c /\ x IN group_carrier (FST (complex_of c) n)
     ==> SND (complex_of c) n x IN
         group_carrier (FST (complex_of c) (n - &1))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_COMPLEX_COMPLEX_OF) THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM PAIR] THEN
  REWRITE_TAC[group_complex] THEN
  DISCH_THEN(MP_TAC o SPEC `n:int` o CONJUNCT1 o CONJUNCT2) THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[]);;

(* a chain map is a valid map of degree 0 whose meaning commutes with
   the differentials of the group complexes *)
let VALID_CHAIN_MAP_ALT = prove
 (`!f. valid_chain_map f <=>
       valid_map f /\ map_degree f = &0 /\
       !n x. x IN group_carrier (FST (complex_of (map_source f)) n)
             ==> SND (complex_of (map_target f)) n (map_frag f n x) =
                 map_frag f (n - &1)
                   (SND (complex_of (map_source f)) n x)`,
  GEN_TAC THEN REWRITE_TAC[valid_chain_map] THEN
  MATCH_MP_TAC(TAUT `(a ==> (b <=> c)) ==> (a /\ b <=> a /\ c)`) THEN
  DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `(a ==> (b <=> c)) ==> (a /\ b <=> a /\ c)`) THEN
  DISCH_TAC THEN
  REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM; SND_COMPLEX_OF] THEN
  EQ_TAC THEN DISCH_TAC THEN X_GEN_TAC `n:int` THENL
   [MATCH_MP_TAC FRAG_INDUCTION THEN
    REWRITE_TAC[map_frag; FRAG_EXTEND_0; FRAG_EXTEND_SUB;
                FRAG_EXTEND_OF; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[GSYM map_frag];
    X_GEN_TAC `g:generator` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`n:int`;
      `frag_of (g:generator)`]) THEN
    ASM_REWRITE_TAC[FRAG_SUPPORT_OF; SING_SUBSET; IN_ELIM_THM] THEN
    REWRITE_TAC[map_frag; FRAG_EXTEND_OF] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC]);;

(* the carriers and the chain map identities of a valid reduction *)
let REDUCTION_CARRIER_FACTS = prove
 (`!c d f g h.
     valid_reduction (Rdct c d f g h)
     ==> (!n x. x IN group_carrier (FST (complex_of c) n)
                ==> map_frag f n x IN group_carrier (FST
                  (complex_of d) n))
         /\
         (!n x. x IN group_carrier (FST (complex_of d) n)
                ==> map_frag g n x IN group_carrier (FST
                  (complex_of c) n))
         /\
         (!n x. x IN group_carrier (FST (complex_of c) n)
                ==> map_frag h n x IN
                    group_carrier (FST (complex_of c) (n + &1))) /\
         (!n x. x IN group_carrier (FST (complex_of c) n)
                ==> SND (complex_of c) n x IN
                    group_carrier (FST (complex_of c) (n - &1))) /\
         (!n x. x IN group_carrier (FST (complex_of d) n)
                ==> SND (complex_of d) n x IN
                    group_carrier (FST (complex_of d) (n - &1))) /\
         (!n x. x IN group_carrier (FST (complex_of c) n)
                ==> SND (complex_of d) n (map_frag f n x) =
                    map_frag f (n - &1) (SND (complex_of c) n x)) /\
         (!n x. x IN group_carrier (FST (complex_of d) n)
                ==> SND (complex_of c) n (map_frag g n x) =
                    map_frag g (n - &1) (SND (complex_of d) n x))`,
  REPEAT GEN_TAC THEN
    REWRITE_TAC[valid_reduction; VALID_CHAIN_MAP_ALT] THEN
  STRIP_TAC THEN
  MAP_EVERY (fun m -> MP_TAC(ISPEC m MAP_FRAG_IN_CARRIER))
    [`f:linear_map`; `g:linear_map`; `h:linear_map`] THEN
  ASM_REWRITE_TAC[INT_ADD_RID] THEN REPEAT DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM SUBST_ALL_TAC) THEN
  ASM_SIMP_TAC[DIFFERENTIAL_IN_CARRIER]);;

(* the group operations of the group complex of a chain complex *)
let COMPLEX_OF_GROUP_OPS = prove
 (`!c n. group_id (FST (complex_of c) n) = frag_0 /\
         group_inv (FST (complex_of c) n) = frag_neg /\
         group_mul (FST (complex_of c) n) = frag_add`,
  REWRITE_TAC[FST_COMPLEX_OF; FREE_ABELIAN_GROUP]);;

(* a valid reduction gives the hypotheses of Lemma "Functoriality and
   homotopy" (d): f and g are chain maps of the group complexes, g f is
   homotopic to the identity through -h, and f g is the identity *)
let REDUCTION_GROUP_HOMOTOPY = prove
 (`!c d f g h.
     valid_reduction (Rdct c d f g h)
     ==> complex_chain_map (FST (complex_of c),SND (complex_of c))
           (FST (complex_of d),SND (complex_of d)) (map_frag f) /\
         complex_chain_map (FST (complex_of d),SND (complex_of d))
           (FST (complex_of c),SND (complex_of c)) (map_frag g) /\
         (!n. group_homomorphism
                (FST (complex_of c) n,FST (complex_of c) (n + &1))
                (\x. frag_neg (map_frag h n x))) /\
         (!n x. x IN group_carrier (FST (complex_of c) n)
                ==> group_div (FST (complex_of c) n)
                      (map_frag g n (map_frag f n x)) x =
                    group_mul (FST (complex_of c) n)
                      (SND (complex_of c) (n + &1)
                         (frag_neg (map_frag h n x)))
                      (frag_neg (map_frag h (n - &1)
                         (SND (complex_of c) n x)))) /\
         (!n. group_homomorphism
                (FST (complex_of d) n,FST (complex_of d) (n + &1))
                (\x. frag_0)) /\
         (!n x. x IN group_carrier (FST (complex_of d) n)
                ==> group_div (FST (complex_of d) n)
                      (map_frag f n (map_frag g n x)) x =
                    group_mul (FST (complex_of d) n)
                      (SND (complex_of d) (n + &1) frag_0) frag_0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP REDUCTION_CARRIER_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [valid_reduction]) THEN
  REWRITE_TAC[complex_chain_map; PAIR] THEN
  ASM_SIMP_TAC[GROUP_COMPLEX_COMPLEX_OF;
    GROUP_HOMOMORPHISM_TRIVIAL] THEN
  REWRITE_TAC[group_div; COMPLEX_OF_GROUP_OPS] THEN
  REWRITE_TAC[COMPLEX_DIFFERENTIAL_ADDITIVE; MAP_FRAG_ADDITIVE] THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`f:linear_map`; `n:int`] MAP_FRAG_HOMOMORPHISM) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[valid_chain_map]) THEN
    ASM_REWRITE_TAC[INT_ADD_RID];
    GEN_TAC THEN
    MP_TAC(ISPECL [`g:linear_map`; `n:int`] MAP_FRAG_HOMOMORPHISM) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[valid_chain_map]) THEN
    ASM_REWRITE_TAC[INT_ADD_RID];
    GEN_TAC THEN REWRITE_TAC[group_homomorphism; SUBSET;
      FORALL_IN_IMAGE]
    THEN ASM_SIMP_TAC[CARRIER_COMPLEX_OF_CLOSED] THEN
    REWRITE_TAC[COMPLEX_OF_GROUP_OPS; MAP_FRAG_ADDITIVE] THEN
    REPEAT STRIP_TAC THEN CONV_TAC FRAG_MODULE;
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`n:int`; `x:generator frag`] o
      check (fun th -> can (find_term ((=) `frag_sub:generator frag
        ->generator frag->generator frag`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FRAG_LINEAR_TAC[ASSUME `frag_add (SND (complex_of c) (n + &1)
      (map_frag h n x)) (map_frag h (n - &1) (SND (complex_of c) n x)) =
      frag_sub x (map_frag g n (map_frag f n x))`];
    GEN_TAC THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    REWRITE_TAC[CARRIER_COMPLEX_OF_CLOSED; COMPLEX_OF_GROUP_OPS] THEN
    CONV_TAC FRAG_MODULE;
    ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN CONV_TAC FRAG_MODULE]);;

(* ------------------------------------------------------------------------- *)
(* Lemma "A reduction is an isomorphism on homology".                        *)
(* ------------------------------------------------------------------------- *)

(* f of a valid reduction induces isomorphisms on homology *)
let REDUCTION_HOMOLOGY = prove
 (`!c d f g h n.
     valid_reduction (Rdct c d f g h)
     ==> group_isomorphism
           (complex_homology (complex_of c) n,
            complex_homology (complex_of d) n)
           (complex_induced (complex_of c) (complex_of d)
             (map_frag f) n)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP REDUCTION_GROUP_HOMOTOPY) THEN
  MP_TAC(ISPECL [`FST (complex_of c)`; `SND (complex_of c)`;
    `FST (complex_of d)`; `SND (complex_of d)`; `map_frag f`;
    `map_frag g`; `\n x. frag_neg (map_frag h n x)`;
    `\n:int x:generator frag. frag_0:generator frag`; `n:int`]
    COMPLEX_INDUCED_ISOMORPHISM) THEN
  ASM_REWRITE_TAC[PAIR]);;

(* g of a valid reduction induces the inverse isomorphisms *)
let REDUCTION_HOMOLOGY_INVERSE = prove
 (`!c d f g h n x.
     valid_reduction (Rdct c d f g h) /\
     x IN group_carrier (complex_homology (complex_of c) n)
     ==> complex_induced (complex_of d) (complex_of c) (map_frag g) n
           (complex_induced (complex_of c) (complex_of d) (map_frag f) n
              x) = x`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2
    (STRIP_ASSUME_TAC o MATCH_MP REDUCTION_GROUP_HOMOTOPY)
    MP_TAC) THEN
  MP_TAC(ISPECL [`FST (complex_of c)`; `SND (complex_of c)`;
    `FST (complex_of d)`; `SND (complex_of d)`; `map_frag f`;
    `map_frag g`; `\n x. frag_neg (map_frag h n x)`; `n:int`;
    `x:generator frag->bool`]
    COMPLEX_INDUCED_HOMOTOPIC_ID) THEN
  ASM_REWRITE_TAC[PAIR]);;

(* the left and right bottom complexes of a valid equivalence have
   isomorphic homology groups *)
let EQUIVALENCE_HOMOLOGY = prove
 (`!q n. valid_equivalence q
         ==> complex_homology (complex_of (equivalence_left q)) n
             isomorphic_group
             complex_homology (complex_of (equivalence_right q)) n`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPEC `q:equivalence` (cases "equivalence")) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`l:reduction`; `r:reduction`] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPEC `l:reduction` (cases "reduction")) THEN
  MP_TAC(ISPEC `r:reduction` (cases "reduction")) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`c':chain_complex`; `e:chain_complex`;
    `f':linear_map`; `g':linear_map`; `h':linear_map`] THEN
  DISCH_THEN SUBST1_TAC THEN
  MAP_EVERY X_GEN_TAC [`c:chain_complex`; `d:chain_complex`;
    `f:linear_map`; `g:linear_map`; `h:linear_map`] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[valid_equivalence; equivalence_left; equivalence_right;
              reduction_top; reduction_bottom] THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  MATCH_MP_TAC(ISPECL [`complex_homology (complex_of d) n`;
    `complex_homology (complex_of c') n`;
    `complex_homology (complex_of e) n`] ISOMORPHIC_GROUP_TRANS) THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [ISOMORPHIC_GROUP_SYM]
  THEN REWRITE_TAC[isomorphic_group] THEN
  ASM_MESON_TAC[REDUCTION_HOMOLOGY]);;

(* ------------------------------------------------------------------------- *)
(* Lemma "Trivial and composite reductions".                                 *)
(* ------------------------------------------------------------------------- *)

(* the meaning of the identity is the identity, on all chains *)
let MAP_FRAG_IDENTITY = prove
 (`!c n x. map_frag (identity_map c) n x = x`,
  REWRITE_TAC[map_frag; identity_map; APPLY_MAP_ACTION] THEN
  MP_TAC(ISPEC `\n:int g:generator. T` COMBINATION_GENERATOR) THEN
  SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
  REWRITE_TAC[ETA_AX; GSYM FRAG_EXPANSION]);;

(* the trivial reduction of a valid complex is valid *)
let VALID_TRIVIAL_REDUCTION = prove
 (`!c. valid_complex c ==> valid_reduction (trivial_reduction c)`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[trivial_reduction; valid_reduction; VALID_CHAIN_MAP_ALT;
              MAP_FRAG_IDENTITY; VALID_IDENTITY_MAP;
                VALID_ZERO_MAP] THEN
  SIMP_TAC[MAP_FRAG_IS_ZERO; zero_map; map_is_zero] THEN
  ASM_REWRITE_TAC[identity_map; map_source; map_target; map_degree;
                  COMPLEX_DIFFERENTIAL_ADDITIVE] THEN
  CONV_TAC FRAG_MODULE);;

(* the trivial equivalence of a valid complex is valid *)
let VALID_TRIVIAL_EQUIVALENCE = prove
 (`!c. valid_complex c ==> valid_equivalence (trivial_equivalence c)`,
  SIMP_TAC[trivial_equivalence; valid_equivalence;
           VALID_TRIVIAL_REDUCTION]);;

(* the equivalence of a valid reduction is valid *)
let VALID_EQUIVALENCE_OF_REDUCTION = prove
 (`!r. valid_reduction r
   ==> valid_equivalence (equivalence_of_reduction r)`,
  MATCH_MP_TAC reduction_INDUCT THEN
  REWRITE_TAC[equivalence_of_reduction; valid_equivalence] THEN
  REWRITE_TAC[reduction_top; trivial_reduction] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REWRITE_RULE[trivial_reduction] VALID_TRIVIAL_REDUCTION)
  THEN ASM_MESON_TAC[valid_reduction]);;

(* composites of valid maps, the target of the first being the source
   of the second, given on combinations or on generators *)
let COMPOSE_MAP_FACTS = prove
 (`!g f. valid_map f /\ valid_map g /\ map_source g = map_target f
         ==> valid_map (compose_maps g f) /\
             map_source (compose_maps g f) = map_source f /\
             map_target (compose_maps g f) = map_target g /\
             map_degree (compose_maps g f) =
             map_degree f + map_degree g /\
             (!n x. x IN group_carrier (FST (complex_of
                      (map_source f)) n)
                    ==> map_frag (compose_maps g f) n x =
                        map_frag g (n + map_degree f) (map_frag f n x))
                          /\
             valid_map (compose_maps_memoized g f) /\
             map_source (compose_maps_memoized g f) = map_source f /\
             map_target (compose_maps_memoized g f) = map_target g /\
             map_degree (compose_maps_memoized g f) =
             map_degree f + map_degree g /\
             (!n x. x IN group_carrier (FST (complex_of
                      (map_source f)) n)
                    ==> map_frag (compose_maps_memoized g f) n x =
                        map_frag g (n + map_degree f)
                          (map_frag f n x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`g:linear_map`; `f:linear_map`]
    VALID_COMPOSE_MAPS) THEN
  MP_TAC(ISPECL [`g:linear_map`; `f:linear_map`]
    VALID_COMPOSE_MAPS_MEMOIZED) THEN
  ASM_SIMP_TAC[]);;

(* the maps of the composite of valid reductions from c to d and from d
   to e: f = f2 f1, g = g1 g2 and h = h1 + g1 h2 f1 on the carriers *)
let COMPOSE_REDUCTION_MAPS = prove
 (`!c d e f1 g1 h1 f2 g2 h2.
     valid_reduction (Rdct c d f1 g1 h1) /\
     valid_reduction (Rdct d e f2 g2 h2)
     ==> valid_map (compose_maps_memoized f2 f1) /\
         map_source (compose_maps_memoized f2 f1) = c /\
         map_target (compose_maps_memoized f2 f1) = e /\
         map_degree (compose_maps_memoized f2 f1) = &0 /\
         (!n x. x IN group_carrier (FST (complex_of c) n)
                ==> map_frag (compose_maps_memoized f2 f1) n x =
                    map_frag f2 n (map_frag f1 n x)) /\
         valid_map (compose_maps_memoized g1 g2) /\
         map_source (compose_maps_memoized g1 g2) = e /\
         map_target (compose_maps_memoized g1 g2) = c /\
         map_degree (compose_maps_memoized g1 g2) = &0 /\
         (!n x. x IN group_carrier (FST (complex_of e) n)
                ==> map_frag (compose_maps_memoized g1 g2) n x =
                    map_frag g1 n (map_frag g2 n x)) /\
         valid_map (memoize_map (add_maps h1 (compose_maps g1
           (compose_maps h2 f1)))) /\
         map_source (memoize_map (add_maps h1 (compose_maps g1
           (compose_maps h2 f1)))) = c /\
         map_target (memoize_map (add_maps h1 (compose_maps g1
           (compose_maps h2 f1)))) = c /\
         map_degree (memoize_map (add_maps h1 (compose_maps g1
           (compose_maps h2 f1)))) = &1 /\
         (!n x. x IN group_carrier (FST (complex_of c) n)
                ==> map_frag (memoize_map (add_maps h1 (compose_maps g1
                      (compose_maps h2 f1)))) n x =
                    frag_add (map_frag h1 n x)
                      (map_frag g1 (n + &1)
                         (map_frag h2 n (map_frag f1 n x))))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[valid_reduction; valid_chain_map] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`f2:linear_map`; `f1:linear_map`]
    COMPOSE_MAP_FACTS) THEN
  MP_TAC(ISPECL [`g1:linear_map`; `g2:linear_map`]
    COMPOSE_MAP_FACTS) THEN
  MP_TAC(ISPECL [`h2:linear_map`; `f1:linear_map`]
    COMPOSE_MAP_FACTS) THEN
  ASM_REWRITE_TAC[INT_ADD_LID; INT_ADD_RID] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`g1:linear_map`; `compose_maps h2 f1`]
    COMPOSE_MAP_FACTS) THEN
  ASM_REWRITE_TAC[INT_ADD_LID; INT_ADD_RID] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h1:linear_map`;
    `compose_maps g1 (compose_maps h2 f1)`] VALID_ADD_MAPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `add_maps h1 (compose_maps g1 (compose_maps h2 f1))`
    VALID_MEMOIZE_MAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[]);;

(* the composite of valid reductions from c to d and from d to e is a
   valid reduction from c to e *)
let VALID_COMPOSE_REDUCTIONS = prove
 (`!r1 r2. valid_reduction r1 /\ valid_reduction r2 /\
           reduction_bottom r1 = reduction_top r2
           ==> valid_reduction (compose_reductions r2 r1) /\
               reduction_top (compose_reductions r2 r1) =
               reduction_top r1 /\
               reduction_bottom (compose_reductions r2 r1) =
               reduction_bottom r2`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPEC `r1:reduction` (cases "reduction")) THEN
  MP_TAC(ISPEC `r2:reduction` (cases "reduction")) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`d':chain_complex`; `e:chain_complex`;
    `f2:linear_map`; `g2:linear_map`; `h2:linear_map`] THEN
  DISCH_THEN SUBST1_TAC THEN
  MAP_EVERY X_GEN_TAC [`c:chain_complex`; `d:chain_complex`;
    `f1:linear_map`; `g1:linear_map`; `h1:linear_map`] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[reduction_top; reduction_bottom] THEN
  REWRITE_TAC[compose_reductions] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  REWRITE_TAC[reduction_top; reduction_bottom] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  MP_TAC(SPECL [`c:chain_complex`; `d:chain_complex`; `e:chain_complex`;
    `f1:linear_map`; `g1:linear_map`; `h1:linear_map`; `f2:linear_map`;
    `g2:linear_map`; `h2:linear_map`] COMPOSE_REDUCTION_MAPS) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY ABBREV_TAC [`fc = compose_maps_memoized f2 f1`;
    `gc = compose_maps_memoized g1 g2`;
    `hc = memoize_map (add_maps h1 (compose_maps g1
           (compose_maps h2 f1)))`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP REDUCTION_CARRIER_FACTS o
    check (fun th -> rand(rator(rand(concl
      th))) = `g1:linear_map`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP REDUCTION_CARRIER_FACTS o
    check (fun th -> rand(rator(rand(concl
      th))) = `g2:linear_map`)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[valid_reduction]) THEN
  POP_ASSUM_LIST(MAP_EVERY STRIP_ASSUME_TAC) THEN
  POP_ASSUM_LIST(MAP_EVERY ASSUME_TAC o filter (fun th ->
    not (is_eq (concl th) && is_var (rhs (concl th)) &&
         mem (rhs (concl th)) [`fc:linear_map`; `gc:linear_map`;
                               `hc:linear_map`]) &&
    not (can (find_term ((=) `valid_chain_map`)) (concl th)))) THEN
  SUBGOAL_THEN
   `(!n x. x IN group_carrier (FST (complex_of c) n)
           ==> map_frag g1 (n + &1) (map_frag h2 n (map_frag f1 n x)) IN
               group_carrier (FST (complex_of c) (n + &1)))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!n x. x IN group_carrier (FST (complex_of c) n)
           ==> map_frag hc n x IN
               group_carrier (FST (complex_of c) (n + &1))) /\
    (!n x. x IN group_carrier (FST (complex_of e) n)
           ==> map_frag gc n x IN group_carrier (FST (complex_of c) n))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[CARRIER_COMPLEX_OF_CLOSED];
    ALL_TAC] THEN
  REWRITE_TAC[valid_reduction; VALID_CHAIN_MAP_ALT] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THENL
   [ASM_SIMP_TAC[];
    ASM_SIMP_TAC[];
    ASM_SIMP_TAC[];
    MP_TAC(SPECL [`n:int`; `map_frag f1 n x`] (ASSUME
     `!n x. x IN group_carrier (FST (complex_of d) n)
            ==> frag_add (SND (complex_of d) (n + &1) (map_frag h2 n x))
                  (map_frag h2 (n - &1) (SND (complex_of d) n x)) =
                frag_sub x (map_frag g2 n (map_frag f2 n x))`)) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o AP_TERM `map_frag g1 n`) THEN
    MP_TAC(SPECL [`n:int`; `x:generator frag`] (ASSUME
     `!n x. x IN group_carrier (FST (complex_of c) n)
            ==> frag_add (SND (complex_of c) (n + &1) (map_frag h1 n x))
                  (map_frag h1 (n - &1) (SND (complex_of c) n x)) =
                frag_sub x (map_frag g1 n (map_frag f1 n x))`)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASSUM_LIST(fun ths -> SIMP_TAC(MAP_FRAG_ADDITIVE ::
      COMPLEX_DIFFERENTIAL_ADDITIVE :: INT_SUB_ADD ::
      INT_ARITH `!n. (n + &1) - &1 = n` ::
      filter (fun th -> not (can (find_term (fun t ->
        t = `frag_0:generator frag` ||
        t = `frag_sub:generator frag->generator frag->generator frag`))
        (concl th))) ths)) THEN
    FRAG_LINEAR_TAC[];
    ASM_SIMP_TAC[MAP_FRAG_ADDITIVE; CARRIER_COMPLEX_OF_CLOSED] THEN
    CONV_TAC FRAG_MODULE;
    ASM_SIMP_TAC[MAP_FRAG_ADDITIVE; CARRIER_COMPLEX_OF_CLOSED] THEN
    CONV_TAC FRAG_MODULE;
    ASM_SIMP_TAC[MAP_FRAG_ADDITIVE; CARRIER_COMPLEX_OF_CLOSED] THEN
    CONV_TAC FRAG_MODULE]);;

(* ------------------------------------------------------------------------- *)
(* Lemma "Validity is extensional".                                          *)
(* ------------------------------------------------------------------------- *)

(* a valid reduction stays valid when its complexes are replaced by valid
   ones with the same memberships and the same chains of the
   differentials on members, and its maps by valid ones between the new
   complexes with the same degrees and the same map_frag on the carriers *)
let VALID_REDUCTION_EXTENSIONAL = prove
 (`!c d f g h c' d' f' g' h'.
     valid_reduction (Rdct c d f g h) /\
     valid_complex c' /\ valid_complex d' /\
     complex_member c' = complex_member c /\
     complex_member d' = complex_member d /\
     (!n x. complex_member c n x
            ==> chain_of (differential c' n x) =
                chain_of (differential c n x)) /\
     (!n x. complex_member d n x
            ==> chain_of (differential d' n x) =
                chain_of (differential d n x)) /\
     valid_map f' /\ map_source f' = c' /\ map_target f' = d' /\
     map_degree f' = &0 /\
     valid_map g' /\ map_source g' = d' /\ map_target g' = c' /\
     map_degree g' = &0 /\
     valid_map h' /\ map_source h' = c' /\ map_target h' = c' /\
     map_degree h' = &1 /\
     (!n x. x IN group_carrier (FST (complex_of c) n)
            ==> map_frag f' n x = map_frag f n x) /\
     (!n x. x IN group_carrier (FST (complex_of d) n)
            ==> map_frag g' n x = map_frag g n x) /\
     (!n x. x IN group_carrier (FST (complex_of c) n)
            ==> map_frag h' n x = map_frag h n x)
     ==> valid_reduction (Rdct c' d' f' g' h')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP REDUCTION_CARRIER_FACTS) THEN
  SUBGOAL_THEN `FST (complex_of c') = FST (complex_of c) /\
                FST (complex_of d') = FST (complex_of d)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM; FST_COMPLEX_OF]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!n x. x IN group_carrier (FST (complex_of c) n)
           ==> SND (complex_of c') n x = SND (complex_of c) n x) /\
    (!n x. x IN group_carrier (FST (complex_of d) n)
           ==> SND (complex_of d') n x = SND (complex_of d) n x)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM; SND_COMPLEX_OF] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC FRAG_EXTEND_EQ THEN
    REPEAT STRIP_TAC THEN BETA_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [valid_reduction] o
    check (fun th -> rator(concl th) = `valid_reduction`)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[VALID_CHAIN_MAP_ALT]) THEN
  REWRITE_TAC[valid_reduction; VALID_CHAIN_MAP_ALT] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Theorem TERZO_SPACE_HOMOLOGY.                                             *)
(* ------------------------------------------------------------------------- *)

(* the homology that a valid effective homology computes is that of its
   complex *)
let TERZO_EFHM_HOMOLOGY = prove
 (`!q n. valid_efhm q
         ==> group_of (efhm_homology q n) isomorphic_group
             complex_homology (complex_of (efhm_complex q)) n`,
  MATCH_MP_TAC effective_homology_INDUCT THEN
  MAP_EVERY X_GEN_TAC [`q:equivalence`; `e:effective_chain_complex`;
    `n:int`] THEN
  REWRITE_TAC[valid_efhm; efhm_homology; efhm_complex] THEN
    STRIP_TAC THEN
  MP_TAC(SPECL [`e:effective_chain_complex`; `n:int`]
    TERZO_COMPLEX_HOMOLOGY) THEN
  MP_TAC(SPECL [`q:equivalence`; `n:int`] EQUIVALENCE_HOMOLOGY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN STRIP_TAC THEN
  ONCE_REWRITE_TAC[ISOMORPHIC_GROUP_SYM] THEN
  MATCH_MP_TAC(ISPECL
   [`complex_homology (complex_of (equivalence_left q)) n`;
    `complex_homology (complex_of (effective_complex e)) n`;
    `group_of (smith_homology_group e n)`] ISOMORPHIC_GROUP_TRANS) THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ONCE_REWRITE_TAC[ISOMORPHIC_GROUP_SYM] THEN ASM_REWRITE_TAC[]]);;

(* goal 1: the homology that Terzo computes for a space is the homology
   of the normalized chain complex of its simplicial set *)
let TERZO_SPACE_HOMOLOGY = prove
 (`!X n. is_space X
         ==> group_of (space_homology X n) isomorphic_group
             simplicial_homology (space_simplicial_set X) n`,
  MATCH_MP_TAC space_INDUCT THEN
  MAP_EVERY X_GEN_TAC [`x:simplicial_set`; `q:effective_homology`;
    `n:int`] THEN
  REWRITE_TAC[is_space; space_homology; space_simplicial_set;
              simplicial_homology] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[TERZO_EFHM_HOMOLOGY]);;

(* an effective space, under the hypotheses of
   TERZO_EFFECTIVE_SPACE_HOMOLOGY, is a space *)
let IS_SPACE_EFFECTIVE_SPACE = prove
 (`!X b. valid_simplicial_set X /\
         (!k x. MEM x (b k) <=> simplicial_member X k x)
         ==> is_space (effective_space X b)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP VALID_EFFECTIVE_CHAINS o
    CONJ (ASSUME `valid_simplicial_set X`)) THEN
  REWRITE_TAC[effective_space; is_space;
    effective_homology_of_effective;
              valid_efhm; efhm_complex] THEN
  REWRITE_TAC[effective_chains; effective_chain_complex;
              effective_complex; valid_effective] THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[VALID_TRIVIAL_EQUIVALENCE; trivial_equivalence;
               equivalence_left; equivalence_right; trivial_reduction;
               reduction_bottom; efhm_effective; CHAINS_MEMBER] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [VALID_SIMPLICIAL_SET_ALT]) THEN
  REWRITE_TAC[effective_complex; CHAINS_MEMBER] THEN MESON_TAC[]);;

(* the space of a valid table is a space *)
let IS_SPACE_FINITE_SPACE = prove
 (`!t. valid_table t ==> is_space (finite_space t)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[finite_space] THEN
  MATCH_MP_TAC IS_SPACE_EFFECTIVE_SPACE THEN
  ASM_SIMP_TAC[FINITE_SIMPLICIAL_SET]);;

(* the spheres are spaces *)
let IS_SPACE_SPHERE = prove
 (`!n. &1 <= n ==> is_space (sphere n)`,
  MESON_TAC[SPHERE_TABLE; IS_SPACE_FINITE_SPACE]);;

(* the Moore spaces are spaces *)
let IS_SPACE_MOORE = prove
 (`!m n. &2 <= n /\ &1 <= m /\ &2 * m <= n + &2
         ==> is_space (moore m n)`,
  MESON_TAC[MOORE_TABLE; IS_SPACE_FINITE_SPACE]);;

(* the standard simplices are spaces *)
let IS_SPACE_DELTA = prove
 (`!k. &0 <= k ==> is_space (delta k)`,
  MESON_TAC[DELTA_SPACE; IS_SPACE_EFFECTIVE_SPACE]);;

(* the finite simplicial complexes are spaces *)
let IS_SPACE_COMPLEX_SPACE = prove
 (`!fs. valid_facets fs ==> is_space (complex_space fs)`,
  GEN_TAC THEN
    DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP COMPLEX_SPACE) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IS_SPACE_EFFECTIVE_SPACE THEN
  ASM_REWRITE_TAC[]);;
