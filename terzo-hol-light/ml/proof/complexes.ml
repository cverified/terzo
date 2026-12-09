(* ========================================================================= *)
(* Group complexes, chain complexes and linear maps (blueprint: Definitions *)
(* "Group complexes and their homology", "The group complex of a chain       *)
(* complex", "Linear maps and their meaning", "Valid chain complexes",       *)
(* "Valid linear maps and chain maps", "Induced maps"; Lemmas "The group     *)
(* complex of a valid complex", "Elementary complexes", "Operations on       *)
(* maps", "Functoriality and homotopy").                                     *)
(* ========================================================================= *)

needs "proof/combinations.ml";;
needs "port/elementary_complexes.ml";;

type_invention_error := true;;
prioritize_int ();;

(* ------------------------------------------------------------------------- *)
(* Group complexes and their homology.                                       *)
(* ------------------------------------------------------------------------- *)

(* a group complex: abelian groups C n, homomorphisms d n : C n ->
   C (n - 1), and d o d = 0 *)
let group_complex = new_definition
  `group_complex ((C:int->A group),(d:int->A->A)) <=>
     (!n. abelian_group (C n)) /\
     (!n. group_homomorphism (C n,C (n - &1)) (d n)) /\
     (!n x. x IN group_carrier (C n)
            ==> d (n - &1) (d n x) = group_id (C (n - &2)))`;;

(* the n-th homology group of a group complex: the cycles modulo the
   boundaries *)
let complex_homology = new_definition
  `complex_homology ((C:int->A group),(d:int->A->A)) n =
     quotient_group
       (subgroup_generated (C n) (group_kernel (C n,C (n - &1)) (d n)))
       (group_image (C (n + &1),C n) (d (n + &1)))`;;

(* the group complex of a chain complex: the free abelian groups on the
   generators of each degree, and the linear extension of the
   differential *)
let complex_of = new_recursive_definition chain_complex_RECURSION
  `complex_of (Chcm m d) =
     (\n. free_abelian_group {g | m n g}),
     (\n. frag_extend (\g. chain_of (d n g)))`;;

(* the meaning of a linear map on C_n: the linear extension of its values
   on generators *)
let map_frag = new_definition
  `map_frag m n = frag_extend (\g. chain_of
    (apply_map_generator m n g))`;;

(* ------------------------------------------------------------------------- *)
(* Valid chain complexes.                                                    *)
(* ------------------------------------------------------------------------- *)

(* the comment of chain_complex: the differential of a generator of C_n
   is a combination of generators of C_(n-1), and d o d = 0 *)
let valid_complex = new_recursive_definition chain_complex_RECURSION
  `valid_complex (Chcm m d) <=>
     (!n g. m n g ==> combination_in m (n - &1) (d n g)) /\
     (!n g. m n g ==> frag_extend (\h. chain_of (d (n - &1) h))
                                  (chain_of (d n g)) = frag_0)`;;

(* a list of generators is strictly increasing in the canonical order *)
let strictly_increasing = new_definition
  `strictly_increasing l <=> strictly_sorted_by compare_generator l`;;

(* a valid effective complex: a valid complex, and a strictly increasing
   basis of each C_n *)
let valid_effective = new_recursive_definition
  effective_chain_complex_RECURSION
  `valid_effective (Eff c b) <=>
     valid_complex c /\
     (!n. strictly_increasing (b n)) /\
     (!n g. MEM g (b n) <=> complex_member c n g)`;;

(* ========================================================================= *)
(* The proofs, each after the helper lemmas it needs.                        *)
(* ========================================================================= *)

(* a linear map of chains, zero on frag_0 and preserving differences,
   is the linear extension of its values on generators *)
let FRAG_EXTEND_OF_LINEAR = prove
 (`!L:A frag->B frag.
     L frag_0 = frag_0 /\ (!x y. L (frag_sub x y) = frag_sub
       (L x) (L y))
     ==> !c. L c = frag_extend (\a. L (frag_of a)) c`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\c:A frag. L c = frag_extend (\a. L (frag_of
    a):B frag) c`;
                 `(:A)`] FRAG_INDUCTION) THEN
  ASM_REWRITE_TAC[SUBSET_UNIV; FRAG_EXTEND_0; FRAG_EXTEND_OF;
                  FRAG_EXTEND_SUB] THEN
  MESON_TAC[]);;

(* the linear extension of a composite with a linear extension *)
let FRAG_EXTEND_FRAG_EXTEND = prove
 (`!(f:B->C frag) (g:A->B frag) c.
     frag_extend f (frag_extend g c) =
     frag_extend (\a. frag_extend f (g a)) c`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPEC `\c. frag_extend (f:B->C frag) (frag_extend
    (g:A->B frag) c)`
    FRAG_EXTEND_OF_LINEAR) THEN
  REWRITE_TAC[FRAG_EXTEND_0; FRAG_EXTEND_SUB; FRAG_EXTEND_OF] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]));;

(* the support of a linear extension, when each value has its support
   in t *)
let FRAG_SUPPORT_FRAG_EXTEND_SUBSET = prove
 (`!(f:A->B frag) c s t.
     frag_support c SUBSET s /\
     (!a. a IN s ==> frag_support (f a) SUBSET t)
     ==> frag_support (frag_extend f c) SUBSET t`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC SUBSET_TRANS THEN
  EXISTS_TAC `UNIONS {frag_support((f:A->B frag) a) |
    a IN frag_support c}` THEN
  REWRITE_TAC[FRAG_SUPPORT_FRAG_EXTEND; UNIONS_SUBSET;
    FORALL_IN_GSPEC] THEN
  ASM SET_TAC[]);;

(* a linear extension whose values have support in t is a homomorphism
   of the free abelian groups *)
let FRAG_EXTEND_HOMOMORPHISM = prove
 (`!(f:A->B frag) s t.
     (!a. a IN s ==> frag_support (f a) SUBSET t)
     ==> group_homomorphism (free_abelian_group s,free_abelian_group t)
           (frag_extend f)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[group_homomorphism; FREE_ABELIAN_GROUP; SUBSET;
              FORALL_IN_IMAGE; IN_ELIM_THM; FRAG_EXTEND_0;
              FRAG_EXTEND_NEG; FRAG_EXTEND_ADD] THEN
  REWRITE_TAC[GSYM SUBSET] THEN
  ASM_MESON_TAC[FRAG_SUPPORT_FRAG_EXTEND_SUBSET]);;

(* the groups of the group complex of a chain complex *)
let FST_COMPLEX_OF = prove
 (`!c n. FST (complex_of c) n =
         free_abelian_group {g | complex_member c n g}`,
  MATCH_MP_TAC chain_complex_INDUCT THEN
  REWRITE_TAC[complex_of; complex_member]);;

(* the differentials of the group complex of a chain complex *)
let SND_COMPLEX_OF = prove
 (`!c n. SND (complex_of c) n =
         frag_extend (\g. chain_of (differential c n g))`,
  MATCH_MP_TAC chain_complex_INDUCT THEN
  REWRITE_TAC[complex_of; differential]);;

(* the membership of a chain complex Chcm m d is m *)
let COMPLEX_MEMBER_CHCM = prove
 (`!m d. complex_member (Chcm m d) = m`,
  REWRITE_TAC[FUN_EQ_THM; complex_member]);;

(* the support of a combination in C_n as a subset of {g | m n g} *)
let COMBINATION_SUPPORT_GSPEC = prove
 (`!m n x. combination_in m n x
           ==> frag_support (chain_of x) SUBSET {g | m n g}`,
  REPEAT GEN_TAC THEN
    DISCH_THEN(MP_TAC o MATCH_MP COMBINATION_SUPPORT) THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN REWRITE_TAC[IN]);;

(* the group complex of a valid complex *)
let GROUP_COMPLEX_COMPLEX_OF = prove
 (`!c. valid_complex c ==> group_complex (complex_of c)`,
  MATCH_MP_TAC chain_complex_INDUCT THEN
  MAP_EVERY X_GEN_TAC [`m:int->generator->bool`;
                       `d:int->generator->combination`] THEN
  REWRITE_TAC[valid_complex; complex_of; group_complex] THEN
    STRIP_TAC THEN
  REWRITE_TAC[ABELIAN_FREE_ABELIAN_GROUP] THEN CONJ_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC FRAG_EXTEND_HOMOMORPHISM THEN
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC COMBINATION_SUPPORT_GSPEC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL
   [`\x. frag_extend (\h. chain_of (d (n - &1) h))
           (frag_extend (\g. chain_of ((d:int->generator->combination) n
             g)) x) = frag_0`;
    `{g | (m:int->generator->bool) n g}`] FRAG_INDUCTION) THEN
  REWRITE_TAC[FRAG_EXTEND_0; FRAG_EXTEND_OF; FRAG_EXTEND_SUB;
              IN_ELIM_THM] THEN
  ASM_SIMP_TAC[FRAG_MODULE `frag_sub frag_0 frag_0:generator
    frag = frag_0`]);;

(* the differential of a combination has the chain of the differential
   of the group complex *)
let DIFFERENTIAL_COMBINATION = prove
 (`!c n x.
     valid_complex c /\ combination_in (complex_member c) n x
     ==> combination_in (complex_member c) (n - &1)
           (differential_combination c x) /\
         chain_of (differential_combination c x) =
         SND (complex_of c) n (chain_of x)`,
  MATCH_MP_TAC chain_complex_INDUCT THEN
  MAP_EVERY X_GEN_TAC [`m:int->generator->bool`;
                       `d:int->generator->combination`] THEN
  REWRITE_TAC[valid_complex; complex_of; COMPLEX_MEMBER_CHCM;
              differential_combination] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBST1_TAC(INT_ARITH `n - &1 = n + -- &1`) THEN
  MATCH_MP_TAC LINEAR_EXTENSION THEN
  EXISTS_TAC `m:int->generator->bool` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[INT_ARITH `n + -- &1 = n - &1`] THEN ASM_SIMP_TAC[]);;

(* the carrier of C_n of the group complex: the chains with support in
   C_n *)
let CARRIER_COMPLEX_OF = prove
 (`!c n. group_carrier (FST (complex_of c) n) =
         {x | frag_support x SUBSET {g | complex_member c n g}}`,
  REWRITE_TAC[FST_COMPLEX_OF; FREE_ABELIAN_GROUP]);;

(* effective_chain_complex sorts the basis *)
let VALID_EFFECTIVE_CHAIN_COMPLEX = prove
 (`!c b. valid_complex c /\ (!n g. MEM g (b n) <=> complex_member c n g)
         ==> valid_effective (effective_chain_complex c b)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[effective_chain_complex; valid_effective;
              strictly_increasing] THEN
  ASM_SIMP_TAC[LIST_SORT_UNIQ; TOTAL_ORDER_COMPARE_GENERATOR]);;

(* Lemma "Elementary complexes" *)
let VALID_ZERO_COMPLEX = prove
 (`valid_effective zero_complex`,
  REWRITE_TAC[zero_complex] THEN
  MATCH_MP_TAC VALID_EFFECTIVE_CHAIN_COMPLEX THEN
  REWRITE_TAC[chain_complex; valid_complex; complex_member; MEM]);;

(* a generator is Symbol "Z" iff the test of unit_complex holds *)
let SYMBOL_Z_MATCH = prove
 (`!g. (match g with Symbol s -> s = "Z" | _ -> F) <=> g = Symbol "Z"`,
  GEN_TAC THEN
  MP_TAC(SPEC `g:generator` (CONJUNCT1(cases "generator"))) THEN
  STRIP_TAC THEN
  ASM_REWRITE_TAC[distinctness "generator";
    injectivity "generator"] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN REWRITE_TAC[]);;

let VALID_UNIT_COMPLEX = prove
 (`valid_effective unit_complex`,
  REWRITE_TAC[unit_complex] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  MATCH_MP_TAC VALID_EFFECTIVE_CHAIN_COMPLEX THEN
  REWRITE_TAC[chain_complex; valid_complex; complex_member] THEN
  SIMP_TAC[COMBINATION_ZERO; FRAG_EXTEND_0] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[MEM; SYMBOL_Z_MATCH] THEN MESON_TAC[]);;

(* an element found by list_find_opt is in the list and satisfies the
   test *)
let LIST_FIND_OPT_SOME = prove
 (`!(p:A->bool) l x. list_find_opt p l = SOME x ==> MEM x l /\ p x`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[list_find_opt; MEM; option_DISTINCT] THEN
  GEN_TAC THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[option_INJ] THEN ASM_MESON_TAC[]);;

(* the elements of list_filter_map f l *)
let MEM_LIST_FILTER_MAP = prove
 (`!(f:A->B option) l y.
     MEM y (list_filter_map f l) <=> ?x. MEM x l /\ f x = SOME y`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
    REWRITE_TAC[list_filter_map; MEM] THEN
  GEN_TAC THEN
  MP_TAC(ISPEC `(f:A->B option) h` (cases "option")) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[option_DISTINCT; option_INJ] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN ASM_REWRITE_TAC[MEM] THEN
  ASM_MESON_TAC[option_DISTINCT; option_INJ]);;

(* the membership of symbolic_complex: the symbols of the basis table
   in degree n *)
let SYMBOLIC_COMPLEX_MEMBER = prove
 (`!(bt:(int#string)list) n g.
     (match g with
        Symbol s -> EX (\(m,t). m = n /\ compare_string s t = &0) bt
      | _ -> F) <=>
     ?s. g = Symbol s /\ MEM (n,s) bt`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPEC `g:generator` (CONJUNCT1(cases "generator"))) THEN
  STRIP_TAC THEN
  ASM_REWRITE_TAC[distinctness "generator";
    injectivity "generator"] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  REWRITE_TAC[GSYM EX_MEM; EXISTS_PAIR_THM] THEN
  REWRITE_TAC[REWRITE_RULE[total_order_by]
    TOTAL_ORDER_COMPARE_STRING] THEN
  MESON_TAC[]);;

(* a match on an option of a triple *)
let MATCH_OPTION_TRIPLE = prove
 (`!(f:A->B->C->D) z p1 p2 p3.
     (match SOME (p1,p2,p3) with SOME (m,t,u) -> f m t u | NONE -> z) =
     f p1 p2 p3 /\
     (match NONE with SOME (m,t,u) -> f m t u | NONE -> z) = z`,
  REPEAT GEN_TAC THEN CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  REWRITE_TAC[option_DISTINCT; option_INJ; PAIR_EQ] THEN MESON_TAC[]);;

(* the differential of a symbol in a symbolic complex *)
let SYMBOLIC_DIFFERENTIAL_SYMBOL = prove
 (`!(dt:(int#string#(int#string)list)list) n s.
     symbolic_differential dt n (Symbol s) =
     match list_find_opt
             (\(m,t,terms). m = n /\ compare_string s t = &0) dt with
       SOME (m,t,terms) ->
         combination_of_terms (n - &1)
           (MAP (\(a,t). (a,Symbol t)) terms)
     | NONE -> zero_combination (n - &1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[symbolic_differential] THEN
  CONV_TAC(LAND_CONV MATCH_CONV) THEN REWRITE_TAC[]);;

(* symbolic_complex gives a valid effective complex when the terms of
   the differential table are generators of the basis table and
   d o d = 0 on the generators *)
let VALID_SYMBOLIC_COMPLEX = prove
 (`!(bt:(int#string)list) (dt:(int#string#(int#string)list)list).
     let c = effective_complex (symbolic_complex bt dt) in
     (!n s t a s'. MEM (n,s,t) dt /\ MEM (a,s') t
                   ==> MEM (n - &1,s') bt) /\
     (!n g. complex_member c n g
            ==> frag_extend (\h. chain_of (differential c (n - &1) h))
                  (chain_of (differential c n g)) = frag_0)
     ==> valid_effective (symbolic_complex bt dt)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[symbolic_complex] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[effective_chain_complex; effective_complex; chain_complex;
              complex_member; differential] THEN
  REWRITE_TAC[GSYM effective_chain_complex] THEN STRIP_TAC THEN
  MATCH_MP_TAC VALID_EFFECTIVE_CHAIN_COMPLEX THEN
  ASM_REWRITE_TAC[valid_complex; complex_member] THEN
  REWRITE_TAC[SYMBOLIC_COMPLEX_MEMBER; MEM_LIST_FILTER_MAP] THEN
  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_THEN(X_CHOOSE_THEN `s:string`
      (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
    REWRITE_TAC[SYMBOLIC_DIFFERENTIAL_SYMBOL] THEN
    MP_TAC(ISPEC `list_find_opt
      (\(m,t,terms). m = (n:int) /\ compare_string s t = &0)
      (dt:(int#string#(int#string)list)list)` (cases "option")) THEN
    REWRITE_TAC[EXISTS_PAIR_THM] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[MATCH_OPTION_TRIPLE;
      COMBINATION_ZERO] THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP LIST_FIND_OPT_SOME) THEN
    CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN STRIP_TAC THEN
    MATCH_MP_TAC(MESON[COMBINATION_OF_TERMS]
     `!m n l. (!a g. MEM (a,g) l ==> m n g)
              ==> combination_in m n (combination_of_terms n l)`) THEN
    REWRITE_TAC[MEM_MAP; EXISTS_PAIR_THM; PAIR_EQ] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
    REWRITE_TAC[injectivity "generator"] THEN ASM_MESON_TAC[];
    REWRITE_TAC[EXISTS_PAIR_THM] THEN
    CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
    REPEAT GEN_TAC THEN EQ_TAC THEN STRIP_TAC THENL
     [POP_ASSUM MP_TAC THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[option_DISTINCT; option_INJ] THEN ASM_MESON_TAC[];
      ASM_MESON_TAC[]]]);;

(* the differential of a symbolic complex has degree n - 1 *)
let SYMBOLIC_DIFFERENTIAL_DEGREE = prove
 (`!(dt:(int#string#(int#string)list)list) n g.
     combination_in (\n g. T) (n - &1) (symbolic_differential dt n g)`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `?s. g = Symbol s` THENL
   [FIRST_X_ASSUM(CHOOSE_THEN SUBST1_TAC) THEN
    REWRITE_TAC[SYMBOLIC_DIFFERENTIAL_SYMBOL] THEN
    MP_TAC(ISPEC `list_find_opt
        (\(m,t,terms). m = (n:int) /\ compare_string s t = &0)
        (dt:(int#string#(int#string)list)list)` (cases "option")) THEN
    REWRITE_TAC[EXISTS_PAIR_THM] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[MATCH_OPTION_TRIPLE; COMBINATION_ZERO] THEN
    MESON_TAC[COMBINATION_OF_TERMS];
    MP_TAC(SPEC `g:generator` (CONJUNCT1(cases "generator"))) THEN
    STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[injectivity "generator";
      distinctness "generator"]) THEN
    TRY(FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
        MESON_TAC[] THEN NO_TAC) THEN
    REWRITE_TAC[symbolic_differential] THEN
    CONV_TAC(ONCE_DEPTH_CONV MATCH_CONV) THEN
    REWRITE_TAC[COMBINATION_ZERO]]);;

(* the tables that symbolic_complex accepts give a valid effective
   complex *)
let VALID_SYMBOLIC_TABLES = prove
 (`!(bt:(int#string)list) (dt:(int#string#(int#string)list)list).
     valid_symbolic_tables bt dt
     ==> valid_effective (symbolic_complex bt dt)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[valid_symbolic_tables] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
  CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
  REWRITE_TAC[MESON[TOTAL_ORDER_COMPARE_STRING; total_order_by]
    `!s t. compare_string s t = &0 <=> s = t`] THEN
  REWRITE_TAC[GSYM EX_MEM; EXISTS_PAIR_THM] THEN
  CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
  REWRITE_TAC[GSYM PAIR_EQ; UNWIND_THM2; GSYM CONJ_ASSOC] THEN
  STRIP_TAC THEN
  MP_TAC(CONV_RULE(TOP_DEPTH_CONV let_CONV)
    (SPECL [`bt:(int#string)list`;
            `dt:(int#string#(int#string)list)list`]
       VALID_SYMBOLIC_COMPLEX)) THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[symbolic_complex] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    REWRITE_TAC[effective_chain_complex; effective_complex;
      chain_complex; complex_member; differential;
      SYMBOLIC_COMPLEX_MEMBER] THEN
    REPEAT GEN_TAC THEN DISCH_THEN(X_CHOOSE_THEN `s:string`
      (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))] THENL
   [ASM_MESON_TAC[];
    FIRST_X_ASSUM(MP_TAC o SPECL [`n:int`; `s:string`]) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`\(n:int) (g:generator). T`;
      `\(n:int) (g:generator). T`;
      `-- &1`; `symbolic_differential dt`; `n - &1`;
      `symbolic_differential dt n (Symbol s)`] LINEAR_EXTENSION) THEN
    REWRITE_TAC[INT_ARITH `n - &1 + -- &1 = (n - &1) - &1`;
      SYMBOLIC_DIFFERENTIAL_DEGREE] THEN
    MESON_TAC[COMBINATION_IS_ZERO]]);;

(* ------------------------------------------------------------------------- *)
(* Linear maps.                                                              *)
(* ------------------------------------------------------------------------- *)

(* a valid linear map: it maps generators and combinations of C_n of its
   source to combinations of C_(n+k) of its target, linearly *)
let valid_map = new_recursive_definition linear_map_RECURSION
  `valid_map (Mrph s t k a) <=>
     (!n g. complex_member s n g
            ==> combination_in (complex_member t) (n + k)
                  (apply_map_generator (Mrph s t k a) n g)) /\
     (!n x. combination_in (complex_member s) n x
            ==> combination_in (complex_member t) (n + k)
                  (apply_map (Mrph s t k a) x) /\
                chain_of (apply_map (Mrph s t k a) x) =
                map_frag (Mrph s t k a) n (chain_of x))`;;

(* a chain map: a valid map of degree 0 that commutes with the
   differentials *)
let valid_chain_map = new_definition
  `valid_chain_map f <=>
     valid_map f /\ map_degree f = &0 /\
     !n g. complex_member (map_source f) n g
           ==> map_frag f (n - &1)
                 (chain_of (differential (map_source f) n g)) =
               frag_extend
                 (\h. chain_of (differential (map_target f) n h))
                 (chain_of (apply_map_generator f n g))`;;

(* apply_map and apply_map_generator on each kind of action *)
let APPLY_MAP_ACTION = prove
 (`(!s t k x. apply_map (Mrph s t k Zero) x =
              zero_combination (combination_degree x + k)) /\
   (!s t k f x. apply_map (Mrph s t k (On_generators f)) x =
                linear_extension k f x) /\
   (!s t k h x. apply_map (Mrph s t k (On_combinations h)) x = h x) /\
   (!s t k n g. apply_map_generator (Mrph s t k Zero) n g =
                zero_combination (n + k)) /\
   (!s t k f n g. apply_map_generator (Mrph s t k
     (On_generators f)) n g =
                  f n g) /\
   (!s t k h n g.
      apply_map_generator (Mrph s t k (On_combinations h)) n g =
      h (generator_combination n g))`,
  REWRITE_TAC[apply_map; apply_map_generator] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  REWRITE_TAC[distinctness "action"; injectivity "action"] THEN
  REWRITE_TAC[UNWIND_THM1; UNWIND_THM2; EXISTS_UNIQUE_REFL; SELECT_REFL;
              GSYM FUN_EQ_THM; EXISTS_REFL; ETA_AX] THEN MESON_TAC[]);;

(* the meaning of a map that is zero by construction is zero *)
let MAP_FRAG_IS_ZERO = prove
 (`!f n c. map_is_zero f ==> map_frag f n c = frag_0`,
  MATCH_MP_TAC linear_map_INDUCT THEN REWRITE_TAC[map_is_zero] THEN
  REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[map_frag; APPLY_MAP_ACTION] THEN
  MATCH_MP_TAC FRAG_EXTEND_EQ_0 THEN
  REWRITE_TAC[CONJUNCT2(SPEC_ALL COMBINATION_ZERO)]);;

(* a map given on combinations by F is valid when F is, on chains, a
   linear L; then its meaning is L *)
let VALID_MAP_ON_COMBINATIONS_LINEAR = prove
 (`!s t k F L.
     (!n x. combination_in (complex_member s) n x
            ==> combination_in (complex_member t) (n + k) (F x) /\
                chain_of (F x) = L n (chain_of x)) /\
     (!n. L n frag_0 = frag_0 /\
          !x y. L n (frag_sub x y) = frag_sub (L n x) (L n y))
     ==> valid_map (map_on_combinations s t k F) /\
         !n c. frag_support c SUBSET {g | complex_member s n g}
               ==> map_frag (map_on_combinations s t k F) n c = L n c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `b /\ (b ==> a) ==> a /\ b`) THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    REWRITE_TAC[map_frag; map_on_combinations; APPLY_MAP_ACTION] THEN
    MP_TAC(ISPEC `(L:int->generator frag->generator frag) n`
      FRAG_EXTEND_OF_LINEAR) THEN
    ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> ONCE_REWRITE_TAC[th]) THEN
    MATCH_MP_TAC FRAG_EXTEND_EQ THEN X_GEN_TAC `g:generator` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `complex_member s n g` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`complex_member s`; `n:int`; `g:generator`]
      COMBINATION_GENERATOR) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`n:int`;
      `generator_combination n g`]) THEN
    ASM_SIMP_TAC[];
    DISCH_TAC THEN
    REWRITE_TAC[map_on_combinations; valid_map; APPLY_MAP_ACTION] THEN
    REWRITE_TAC[GSYM map_on_combinations] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`n:int`;
        `generator_combination n g`]) THEN
      ASM_SIMP_TAC[COMBINATION_GENERATOR];
      REPEAT GEN_TAC THEN DISCH_TAC THEN
      FIRST_X_ASSUM(fun th -> MP_TAC(MATCH_MP th
        (MATCH_MP COMBINATION_SUPPORT_GSPEC (ASSUME
         `combination_in (complex_member s) n x`)))) THEN
      ASM_SIMP_TAC[]]]);;

(* (a) the elementary maps are valid *)
let VALID_ZERO_MAP = prove
 (`!s t k. valid_map (zero_map s t k)`,
  REWRITE_TAC[zero_map; valid_map; APPLY_MAP_ACTION] THEN
  REWRITE_TAC[COMBINATION_ZERO] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP COMBINATION_DEGREE) THEN
  REWRITE_TAC[COMBINATION_ZERO] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC MAP_FRAG_IS_ZERO THEN REWRITE_TAC[map_is_zero]);;

let VALID_IDENTITY_MAP = prove
 (`!c. valid_map (identity_map c)`,
  GEN_TAC THEN REWRITE_TAC[identity_map; GSYM map_on_combinations] THEN
  MP_TAC(ISPECL [`c:chain_complex`; `c:chain_complex`; `&0`;
    `\x:combination. x`;
                 `\n:int c:generator frag. c`]
    VALID_MAP_ON_COMBINATIONS_LINEAR) THEN
  REWRITE_TAC[INT_ADD_RID] THEN SIMP_TAC[]);;

let VALID_DIFFERENTIAL_MAP = prove
 (`!c. valid_complex c ==> valid_map (differential_map c)`,
  MATCH_MP_TAC chain_complex_INDUCT THEN
  MAP_EVERY X_GEN_TAC [`m:int->generator->bool`;
                       `d:int->generator->combination`] THEN
  REWRITE_TAC[valid_complex; differential_map; valid_map; map_frag;
              APPLY_MAP_ACTION; COMPLEX_MEMBER_CHCM] THEN
  REWRITE_TAC[INT_ARITH `n + -- &1 = n - &1`] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[INT_ARITH `n - &1 = n + -- &1`] THEN
  MATCH_MP_TAC LINEAR_EXTENSION THEN
  EXISTS_TAC `m:int->generator->bool` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[INT_ARITH `n + -- &1 = n - &1`] THEN ASM_SIMP_TAC[]);;

let VALID_MAP_ON_GENERATORS = prove
 (`!s t k f.
     (!n x. complex_member s n x
            ==> combination_in (complex_member t) (n + k) (f n x))
     ==> valid_map (map_on_generators s t k f)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[map_on_generators; valid_map; map_frag;
    APPLY_MAP_ACTION] THEN
  ASM_SIMP_TAC[] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC LINEAR_EXTENSION THEN
  EXISTS_TAC `complex_member s` THEN ASM_SIMP_TAC[]);;

(* (b) a map on a generator is the map on its combination *)
let APPLY_MAP_GENERATOR = prove
 (`!m n x. valid_map m /\ complex_member (map_source m) n x
           ==> apply_map_generator m n x =
               apply_map m (generator_combination n x)`,
  MATCH_MP_TAC linear_map_INDUCT THEN
  MAP_EVERY X_GEN_TAC [`s:chain_complex`; `t:chain_complex`;
    `k:int`] THEN
  MATCH_MP_TAC action_INDUCT THEN
  REWRITE_TAC[APPLY_MAP_ACTION; generator_combination;
              combination_degree; linear_extension] THEN
  REWRITE_TAC[NOT_CONS_NIL; HD]);;

(* valid_map in terms of map_source, map_target and map_degree *)
let VALID_MAP_ALT = prove
 (`!f. valid_map f <=>
       (!n g. complex_member (map_source f) n g
              ==> combination_in (complex_member (map_target f))
                    (n + map_degree f) (apply_map_generator f n g)) /\
       (!n x. combination_in (complex_member (map_source f)) n x
              ==> combination_in (complex_member (map_target f))
                    (n + map_degree f) (apply_map f x) /\
                  chain_of (apply_map f x) = map_frag f n
                    (chain_of x))`,
  MATCH_MP_TAC linear_map_INDUCT THEN
  REWRITE_TAC[valid_map; map_source; map_target; map_degree]);;

(* the meaning of a map on C_n is linear *)
let MAP_FRAG_LINEAR = prove
 (`!f n. map_frag f n frag_0 = frag_0 /\
         !x y. map_frag f n (frag_sub x y) =
               frag_sub (map_frag f n x) (map_frag f n y)`,
  REWRITE_TAC[map_frag; FRAG_EXTEND_0; FRAG_EXTEND_SUB]);;

(* the source, target and degree of map_on_combinations *)
let MAP_ON_COMBINATIONS_PARTS = prove
 (`!s t k F. map_source (map_on_combinations s t k F) = s /\
             map_target (map_on_combinations s t k F) = t /\
             map_degree (map_on_combinations s t k F) = k`,
  REWRITE_TAC[map_on_combinations; map_source; map_target;
    map_degree]);;

(* (c) sums and multiples of maps with the same source, target and
   degree *)
let VALID_ADD_MAPS = prove
 (`!f g. valid_map f /\ valid_map g /\ map_source g = map_source f /\
         map_target g = map_target f /\ map_degree g = map_degree f
         ==> valid_map (add_maps f g) /\
             map_source (add_maps f g) = map_source f /\
             map_target (add_maps f g) = map_target f /\
             map_degree (add_maps f g) = map_degree f /\
             !n x. x IN group_carrier (FST (complex_of
               (map_source f)) n)
                   ==> map_frag (add_maps f g) n x =
                       frag_add (map_frag f n x) (map_frag g n x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[add_maps] THEN
  COND_CASES_TAC THENL
   [ASM_SIMP_TAC[MAP_FRAG_IS_ZERO] THEN
     CONV_TAC FRAG_MODULE; ALL_TAC] THEN
  COND_CASES_TAC THENL
   [ASM_SIMP_TAC[MAP_FRAG_IS_ZERO] THEN
     CONV_TAC FRAG_MODULE; ALL_TAC] THEN
  REWRITE_TAC[MAP_ON_COMBINATIONS_PARTS; CARRIER_COMPLEX_OF;
              IN_ELIM_THM] THEN
  MATCH_MP_TAC VALID_MAP_ON_COMBINATIONS_LINEAR THEN
  REWRITE_TAC[MAP_FRAG_LINEAR] THEN
  CONJ_TAC THENL [ALL_TAC; REPEAT GEN_TAC THEN
    CONV_TAC FRAG_MODULE] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[VALID_MAP_ALT]) THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`complex_member (map_target f)`;
                 `n + map_degree f`; `apply_map f x`; `apply_map g x`]
    COMBINATION_ADD) THEN
  ASM_MESON_TAC[]);;

(* the source, target and degree of zero_map *)
let ZERO_MAP_PARTS = prove
 (`!s t k. map_source (zero_map s t k) = s /\
           map_target (zero_map s t k) = t /\
           map_degree (zero_map s t k) = k /\
           map_is_zero (zero_map s t k)`,
  REWRITE_TAC[zero_map; map_source; map_target; map_degree;
              map_is_zero]);;

let VALID_SCALE_MAP = prove
 (`!c f. valid_map f
         ==> valid_map (scale_map c f) /\
             map_source (scale_map c f) = map_source f /\
             map_target (scale_map c f) = map_target f /\
             map_degree (scale_map c f) = map_degree f /\
             !n x. x IN group_carrier (FST (complex_of
               (map_source f)) n)
                   ==> map_frag (scale_map c f) n x =
                       frag_cmul c (map_frag f n x)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[scale_map] THEN
  COND_CASES_TAC THENL
   [ASM_SIMP_TAC[MAP_FRAG_IS_ZERO; ZERO_MAP_PARTS; VALID_ZERO_MAP] THEN
    CONV_TAC FRAG_MODULE; ALL_TAC] THEN
  COND_CASES_TAC THENL
   [FIRST_X_ASSUM(DISJ_CASES_TAC) THEN
    ASM_SIMP_TAC[MAP_FRAG_IS_ZERO] THEN
      CONV_TAC FRAG_MODULE; ALL_TAC] THEN
  REWRITE_TAC[MAP_ON_COMBINATIONS_PARTS; CARRIER_COMPLEX_OF;
              IN_ELIM_THM] THEN
  MATCH_MP_TAC VALID_MAP_ON_COMBINATIONS_LINEAR THEN
  REWRITE_TAC[MAP_FRAG_LINEAR] THEN
  CONJ_TAC THENL [ALL_TAC; REPEAT GEN_TAC THEN
    CONV_TAC FRAG_MODULE] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[VALID_MAP_ALT]) THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`complex_member (map_target f)`;
                 `n + map_degree f`; `c:int`; `apply_map f x`]
    COMBINATION_SCALE) THEN
  ASM_MESON_TAC[]);;

let VALID_NEGATE_MAP = prove
 (`!f. valid_map f
       ==> valid_map (negate_map f) /\
           map_source (negate_map f) = map_source f /\
           map_target (negate_map f) = map_target f /\
           map_degree (negate_map f) = map_degree f /\
           !n x. x IN group_carrier (FST (complex_of (map_source f)) n)
                 ==> map_frag (negate_map f) n x = frag_neg
                   (map_frag f n x)`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o SPEC `-- &1` o
    MATCH_MP VALID_SCALE_MAP) THEN
  SIMP_TAC[negate_map; FRAG_MODULE `frag_cmul (-- &1) (x:generator
    frag) = frag_neg x`]);;

let VALID_SUBTRACT_MAPS = prove
 (`!f g. valid_map f /\ valid_map g /\ map_source g = map_source f /\
         map_target g = map_target f /\ map_degree g = map_degree f
         ==> valid_map (subtract_maps f g) /\
             map_source (subtract_maps f g) = map_source f /\
             map_target (subtract_maps f g) = map_target f /\
             map_degree (subtract_maps f g) = map_degree f /\
             !n x. x IN group_carrier (FST (complex_of
               (map_source f)) n)
                   ==> map_frag (subtract_maps f g) n x =
                       frag_sub (map_frag f n x) (map_frag g n x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `g:linear_map` VALID_NEGATE_MAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`f:linear_map`; `negate_map g`] VALID_ADD_MAPS) THEN
  ASM_REWRITE_TAC[subtract_maps] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `x IN group_carrier (FST (complex_of (map_source g)) n)`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN CONV_TAC FRAG_MODULE);;

(* folding add_maps over a list of valid maps with the same source,
   target and degree, from a valid accumulator *)
let LIST_FOLD_LEFT_ADD_MAPS = prove
 (`!s t k fs acc.
     valid_map acc /\ map_source acc = s /\ map_target acc = t /\
     map_degree acc = k /\
     ALL (\f. valid_map f /\ map_source f = s /\ map_target f = t /\
              map_degree f = k) fs
     ==> valid_map (list_fold_left add_maps acc fs) /\
         map_source (list_fold_left add_maps acc fs) = s /\
         map_target (list_fold_left add_maps acc fs) = t /\
         map_degree (list_fold_left add_maps acc fs) = k /\
         !n x. x IN group_carrier (FST (complex_of s) n)
               ==> map_frag (list_fold_left add_maps acc fs) n x =
                   frag_add (map_frag acc n x)
                     (ITLIST (\f c. frag_add (map_frag f n x) c) fs
                        frag_0)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[list_fold_left; ALL; ITLIST] THENL
   [SIMP_TAC[] THEN REPEAT STRIP_TAC THEN CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  X_GEN_TAC `acc:linear_map` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`acc:linear_map`; `h:linear_map`] VALID_ADD_MAPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `add_maps acc h`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `x IN group_carrier (FST (complex_of
    (map_source acc)) n)`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN CONV_TAC FRAG_MODULE);;

let VALID_SUM_MAPS = prove
 (`!s t k fs.
     ALL (\f. valid_map f /\ map_source f = s /\ map_target f = t /\
              map_degree f = k) fs
     ==> valid_map (sum_maps s t k fs) /\
         map_source (sum_maps s t k fs) = s /\
         map_target (sum_maps s t k fs) = t /\
         map_degree (sum_maps s t k fs) = k /\
         !n x. x IN group_carrier (FST (complex_of s) n)
               ==> map_frag (sum_maps s t k fs) n x =
                   ITLIST (\f c. frag_add (map_frag f n x) c)
                     fs frag_0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`s:chain_complex`; `t:chain_complex`; `k:int`;
                `fs:linear_map list`; `zero_map s t k`]
    LIST_FOLD_LEFT_ADD_MAPS) THEN
  ASM_REWRITE_TAC[ZERO_MAP_PARTS; VALID_ZERO_MAP; sum_maps] THEN
  SIMP_TAC[MAP_FRAG_IS_ZERO; ZERO_MAP_PARTS] THEN
  REPEAT STRIP_TAC THEN CONV_TAC FRAG_MODULE);;

(* (d) composites, when the source of g has the generators of the target
   of f *)
let VALID_COMPOSE_MAPS = prove
 (`!g f. valid_map f /\ valid_map g /\
         (!n x. complex_member (map_source g) n x <=>
                complex_member (map_target f) n x)
         ==> valid_map (compose_maps g f) /\
             map_source (compose_maps g f) = map_source f /\
             map_target (compose_maps g f) = map_target g /\
             map_degree (compose_maps g f) = map_degree f + map_degree g
               /\
             !n x. x IN group_carrier (FST (complex_of
               (map_source f)) n)
                   ==> map_frag (compose_maps g f) n x =
                       map_frag g (n + map_degree f) (map_frag f n x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[compose_maps] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  COND_CASES_TAC THENL
   [REWRITE_TAC[VALID_ZERO_MAP; ZERO_MAP_PARTS] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM DISJ_CASES_TAC THEN
    ASM_SIMP_TAC[MAP_FRAG_IS_ZERO; MAP_FRAG_LINEAR; ZERO_MAP_PARTS];
    ALL_TAC] THEN
  REWRITE_TAC[MAP_ON_COMBINATIONS_PARTS; CARRIER_COMPLEX_OF;
              IN_ELIM_THM] THEN
  MATCH_MP_TAC VALID_MAP_ON_COMBINATIONS_LINEAR THEN
  REWRITE_TAC[MAP_FRAG_LINEAR] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[VALID_MAP_ALT]) THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `complex_member (map_source g) = complex_member
    (map_target f)`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[FUN_EQ_THM]; ALL_TAC] THEN
  REWRITE_TAC[INT_ADD_ASSOC] THEN ASM_MESON_TAC[]);;

(* the source, target, degree and meaning of map_on_generators *)
let MAP_ON_GENERATORS_PARTS = prove
 (`!s t k F n. map_source (map_on_generators s t k F) = s /\
               map_target (map_on_generators s t k F) = t /\
               map_degree (map_on_generators s t k F) = k /\
               map_frag (map_on_generators s t k F) n =
               frag_extend (\g. chain_of (F n g))`,
  REWRITE_TAC[map_on_generators; map_source; map_target; map_degree;
              map_frag; APPLY_MAP_ACTION] THEN
  REWRITE_TAC[ETA_AX]);;

let VALID_COMPOSE_MAPS_MEMOIZED = prove
 (`!g f. valid_map f /\ valid_map g /\
         (!n x. complex_member (map_source g) n x <=>
                complex_member (map_target f) n x)
         ==> valid_map (compose_maps_memoized g f) /\
             map_source (compose_maps_memoized g f) = map_source f /\
             map_target (compose_maps_memoized g f) = map_target g /\
             map_degree (compose_maps_memoized g f) =
             map_degree f + map_degree g /\
             !n x. x IN group_carrier (FST (complex_of
               (map_source f)) n)
                   ==> map_frag (compose_maps_memoized g f) n x =
                       map_frag g (n + map_degree f) (map_frag f n x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[compose_maps_memoized] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  COND_CASES_TAC THENL
   [REWRITE_TAC[VALID_ZERO_MAP; ZERO_MAP_PARTS] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM DISJ_CASES_TAC THEN
    ASM_SIMP_TAC[MAP_FRAG_IS_ZERO; MAP_FRAG_LINEAR; ZERO_MAP_PARTS];
    ALL_TAC] THEN
  SUBGOAL_THEN `complex_member (map_source g) = complex_member
    (map_target f)`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[FUN_EQ_THM]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[VALID_MAP_ALT]) THEN
  REWRITE_TAC[MAP_ON_GENERATORS_PARTS; CARRIER_COMPLEX_OF;
              IN_ELIM_THM] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VALID_MAP_ON_GENERATORS THEN
    REWRITE_TAC[INT_ADD_ASSOC] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC (RAND_CONV o ONCE_DEPTH_CONV) [map_frag] THEN
  REWRITE_TAC[FRAG_EXTEND_FRAG_EXTEND] THEN
  MATCH_MP_TAC FRAG_EXTEND_EQ THEN X_GEN_TAC `a:generator` THEN
  DISCH_TAC THEN REWRITE_TAC[GSYM map_frag] THEN
  SUBGOAL_THEN `complex_member (map_source f) n a` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_MESON_TAC[]);;

let VALID_MEMOIZE_MAP = prove
 (`!f. valid_map f
       ==> valid_map (memoize_map f) /\
           map_source (memoize_map f) = map_source f /\
           map_target (memoize_map f) = map_target f /\
           map_degree (memoize_map f) = map_degree f /\
           !n x. x IN group_carrier (FST (complex_of (map_source f)) n)
                 ==> map_frag (memoize_map f) n x = map_frag f n x`,
  MATCH_MP_TAC linear_map_INDUCT THEN
  MAP_EVERY X_GEN_TAC [`s:chain_complex`; `t:chain_complex`;
    `k:int`] THEN
  MATCH_MP_TAC action_INDUCT THEN REWRITE_TAC[memoize_map] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  REWRITE_TAC[distinctness "action"; injectivity "action"] THEN
  REWRITE_TAC[UNWIND_THM1; UNWIND_THM2; EXISTS_UNIQUE_REFL; SELECT_REFL;
              EXISTS_REFL] THEN
  REWRITE_TAC[MAP_ON_GENERATORS_PARTS; map_source; map_target;
              map_degree] THEN
  X_GEN_TAC `h:combination->combination` THEN DISCH_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VALID_MAP_ON_GENERATORS THEN
    RULE_ASSUM_TAC(REWRITE_RULE[valid_map]) THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[map_frag; ETA_AX]]);;

(* the source and target of Mrph matter for valid_map only through
   their memberships *)
let VALID_MAP_MRPH_ENDS = prove
 (`!s t s' t' k a.
     valid_map (Mrph s t k a) /\
     complex_member s' = complex_member s /\
     complex_member t' = complex_member t
     ==> valid_map (Mrph s' t' k a) /\
         map_frag (Mrph s' t' k a) = map_frag (Mrph s t k a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[valid_map; map_frag; apply_map;
                                apply_map_generator]) THEN
    ASM_REWRITE_TAC[valid_map; map_frag; apply_map;
      apply_map_generator];
    REWRITE_TAC[FUN_EQ_THM; map_frag; apply_map_generator]]);;

(* (e) the same map between complexes with the same generators *)
let VALID_RETARGET_MAP = prove
 (`!m s t. valid_map m /\
           (!n x. complex_member s n x <=>
                  complex_member (map_source m) n x) /\
           (!n x. complex_member t n x <=>
                  complex_member (map_target m) n x)
           ==> valid_map (retarget_map m s t) /\
               map_source (retarget_map m s t) = s /\
               map_target (retarget_map m s t) = t /\
               map_degree (retarget_map m s t) = map_degree m /\
               !n. map_frag (retarget_map m s t) n = map_frag m n`,
  MATCH_MP_TAC linear_map_INDUCT THEN
  MAP_EVERY X_GEN_TAC [`s0:chain_complex`; `t0:chain_complex`; `k:int`;
                       `a:action`; `s:chain_complex`;
                         `t:chain_complex`] THEN
  REWRITE_TAC[retarget_map; map_source; map_target; map_degree] THEN
  REWRITE_TAC[GSYM FUN_EQ_THM; ETA_AX] THEN
  DISCH_THEN(MP_TAC o MATCH_MP VALID_MAP_MRPH_ENDS) THEN SIMP_TAC[]);;

(* the meaning of a valid map is a homomorphism C_n -> C_(n+k) *)
let MAP_FRAG_HOMOMORPHISM = prove
 (`!m n. valid_map m
         ==> group_homomorphism
               (FST (complex_of (map_source m)) n,
                FST (complex_of (map_target m)) (n + map_degree m))
               (map_frag m n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[VALID_MAP_ALT] THEN STRIP_TAC THEN
  REWRITE_TAC[FST_COMPLEX_OF; map_frag] THEN
  MATCH_MP_TAC FRAG_EXTEND_HOMOMORPHISM THEN
  REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC COMBINATION_SUPPORT_GSPEC THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Induced maps on homology (Lemma "Functoriality and homotopy").            *)
(* ------------------------------------------------------------------------- *)

(* the map on homology induced by a family of homomorphisms: the class of
   a cycle goes to the class of its image *)
let complex_induced = new_definition
  `complex_induced ((C:int->A group),(d:int->A->A))
                   ((C':int->B group),(d':int->B->B)) f n x =
     right_coset (C' n) (group_image (C' (n + &1),C' n) (d' (n + &1)))
                 ((f:int->A->B) n (@z. z IN x))`;;

(* the hypotheses of the lemma: two group complexes and a chain map
   between them *)
let complex_chain_map = new_definition
  `complex_chain_map ((C:int->A group),(d:int->A->A))
                     ((C':int->B group),(d':int->B->B)) f <=>
     group_complex (C,d) /\ group_complex (C',d') /\
     (!n. group_homomorphism (C n,C' n) (f n)) /\
     (!n x. x IN group_carrier (C n)
            ==> d' n (f n x) = f (n - &1) (d n x))`;;

(* the boundaries and the cycles of a group complex, and the homology
   group as the cosets of the boundaries in the cycles *)
let COMPLEX_HOMOLOGY_COSETS = prove
 (`!(C:int->A group) d n.
     group_complex (C,d)
     ==> group_kernel (C n,C (n - &1)) (d n) subgroup_of C n /\
         group_image (C (n + &1),C n) (d (n + &1)) subgroup_of C n /\
         group_image (C (n + &1),C n) (d (n + &1)) SUBSET
         group_kernel (C n,C (n - &1)) (d n) /\
         group_carrier (complex_homology (C,d) n) =
         {right_coset (C n) (group_image (C (n + &1),
           C n) (d (n + &1))) z
          |z| z IN group_kernel (C n,C (n - &1)) (d n)} /\
         (!z w. z IN group_kernel (C n,C (n - &1)) (d n) /\
                w IN group_kernel (C n,C (n - &1)) (d n)
                ==> group_mul (complex_homology (C,d) n)
                      (right_coset (C n)
                         (group_image (C (n + &1),C n) (d (n + &1))) z)
                      (right_coset (C n)
                         (group_image (C (n + &1),
                           C n) (d (n + &1))) w) =
                    right_coset (C n)
                      (group_image (C (n + &1),C n) (d (n + &1)))
                      (group_mul (C n) z w)) /\
         (!z w. z IN group_kernel (C n,C (n - &1)) (d n) /\
                w IN group_kernel (C n,C (n - &1)) (d n)
                ==> (right_coset (C n)
                       (group_image (C (n + &1),C n) (d (n + &1))) z =
                     right_coset (C n)
                       (group_image (C (n + &1),C n) (d (n + &1))) w <=>
                     group_div (C n) z w IN
                     group_image (C (n + &1),C n) (d (n + &1)))) /\
         (!x. x IN group_carrier (complex_homology (C,d) n)
              ==> (@z. z IN x) IN group_kernel (C n,C (n - &1)) (d n) /\
                  right_coset (C n)
                    (group_image (C (n + &1),C n) (d (n + &1)))
                    (@z. z IN x) = x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[group_complex] THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN
    MP_TAC(SPEC `n + &1` (CONJUNCT1(CONJUNCT2 th)))) THEN
  REWRITE_TAC[INT_ARITH `(n + &1) - &1 = n`] THEN DISCH_TAC THEN
  ABBREV_TAC `K = group_kernel ((C:int->A group) n,
    C (n - &1)) ((d:int->A->A) n)` THEN
  ABBREV_TAC `B = group_image ((C:int->A group) (n + &1),
    C n) ((d:int->A->A) (n + &1))` THEN
  ABBREV_TAC `G = subgroup_generated ((C:int->A group) n)
    (K:A->bool)` THEN
  SUBGOAL_THEN `(K:A->bool) subgroup_of (C:int->A group) n`
    ASSUME_TAC THENL
   [EXPAND_TAC "K" THEN MATCH_MP_TAC SUBGROUP_GROUP_KERNEL THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(B:A->bool) subgroup_of (C:int->A group) n`
    ASSUME_TAC THENL
   [EXPAND_TAC "B" THEN MATCH_MP_TAC SUBGROUP_GROUP_IMAGE THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(B:A->bool) SUBSET K` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["B"; "K"] THEN
    REWRITE_TAC[group_image; group_kernel; SUBSET; FORALL_IN_IMAGE;
                IN_ELIM_THM] THEN
    X_GEN_TAC `w:A` THEN DISCH_TAC THEN CONJ_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[group_homomorphism; SUBSET;
        FORALL_IN_IMAGE]) THEN ASM_SIMP_TAC[];
      FIRST_X_ASSUM(MP_TAC o SPECL [`n + &1`; `w:A`]) THEN
      ASM_REWRITE_TAC[INT_ARITH `(n + &1) - &1 = n`;
                      INT_ARITH `(n + &1) - &2 = n - &1`]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `group_carrier G = (K:A->bool) /\
                group_mul G = group_mul ((C:int->A group) n) /\
                group_inv G = group_inv (C n) /\
                group_div G = group_div (C n) /\
                right_coset G = right_coset (C n:A group)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN
    SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
             ASSUME `(K:A->bool) subgroup_of (C:int->A group) n`] THEN
    REWRITE_TAC[SUBGROUP_GENERATED; GROUP_DIV_SUBGROUP_GENERATED;
                FUN_EQ_THM; RIGHT_COSET_SUBGROUP_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `(B:A->bool) subgroup_of G` ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN MATCH_MP_TAC SUBGROUP_OF_SUBGROUP_GENERATED THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(B:A->bool) normal_subgroup_of G` ASSUME_TAC THENL
   [SUBGOAL_THEN `abelian_group (G:A group)` ASSUME_TAC THENL
     [EXPAND_TAC "G" THEN MATCH_MP_TAC ABELIAN_SUBGROUP_GENERATED THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP]];
    ALL_TAC] THEN
  SUBGOAL_THEN `complex_homology ((C:int->A group),
    d) n = quotient_group G (B:A->bool)`
  SUBST1_TAC THENL
   [REWRITE_TAC[complex_homology] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `a /\ b /\ c /\ (a /\ c ==> d) ==> a /\ b /\ c
    /\ d`) THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[QUOTIENT_GROUP] THEN ASM SET_TAC[];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `B:A->bool`; `z:A`; `w:A`]
      QUOTIENT_GROUP_MUL) THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `B:A->bool`; `z:A`; `w:A`]
      RIGHT_COSET_EQ) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  STRIP_TAC THEN X_GEN_TAC `x:A->bool` THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(z:A) IN x` ASSUME_TAC THENL
   [ASM_MESON_TAC[IN_RIGHT_COSET_SELF]; ALL_TAC] THEN
  SUBGOAL_THEN `(@z. z IN x) IN (x:A->bool)` MP_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SPEC_TAC(`@z:A. z IN x`,`y:A`) THEN GEN_TAC THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(y:A) IN K` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:A group`; `B:A->bool`; `z:A`] RIGHT_COSET) THEN
    ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`G:A group`; `B:A->bool`; `y:A`;
    `z:A`] IN_RIGHT_COSET) THEN
  ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET; group_div]);;

(* a chain map of group complexes maps cycles to cycles and boundaries
   to boundaries *)
let COMPLEX_CHAIN_MAP_CYCLES = prove
 (`!(C:int->A group) d (C':int->B group) d' f n.
     complex_chain_map (C,d) (C',d') f
     ==> (!z. z IN group_kernel (C n,C (n - &1)) (d n)
              ==> f n z IN group_kernel (C' n,C' (n - &1)) (d' n)) /\
         (!b. b IN group_image (C (n + &1),C n) (d (n + &1))
              ==> f n b IN group_image (C' (n + &1),
                C' n) (d' (n + &1)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[complex_chain_map; group_complex] THEN
  STRIP_TAC THEN
  REWRITE_TAC[group_kernel; group_image; IN_ELIM_THM; IN_IMAGE] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `z:A` THEN STRIP_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[group_homomorphism; SUBSET;
      FORALL_IN_IMAGE]) THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `b:A` THEN
      DISCH_THEN(X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `(f:int->A->B) (n + &1) w` THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`n + &1`; `w:A`]) THEN
    ASM_REWRITE_TAC[INT_ARITH `(n + &1) - &1 = n`] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[group_homomorphism; SUBSET;
      FORALL_IN_IMAGE]) THEN
    ASM_SIMP_TAC[]]);;

(* the induced map on the class of a cycle *)
let COMPLEX_INDUCED_COSET = prove
 (`!(C:int->A group) d (C':int->B group) d' f n z.
     complex_chain_map (C,d) (C',d') f /\
     z IN group_kernel (C n,C (n - &1)) (d n)
     ==> complex_induced (C,d) (C',d') f n
           (right_coset (C n)
              (group_image (C (n + &1),C n) (d (n + &1))) z) =
         right_coset (C' n)
           (group_image (C' (n + &1),C' n) (d' (n + &1)))
           (f n z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `n:int` o MATCH_MP
    COMPLEX_CHAIN_MAP_CYCLES) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [complex_chain_map]) THEN
  MP_TAC(ISPECL [`C:int->A group`; `d:int->A->A`; `n:int`]
    COMPLEX_HOMOLOGY_COSETS) THEN
  MP_TAC(ISPECL [`C':int->B group`; `d':int->B->B`; `n:int`]
    COMPLEX_HOMOLOGY_COSETS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[complex_induced] THEN
  ABBREV_TAC `x = right_coset ((C:int->A group) n)
    (group_image (C (n + &1),C n) ((d:int->A->A) (n + &1))) z` THEN
  SUBGOAL_THEN `x IN group_carrier (complex_homology
    ((C:int->A group),(d:int->A->A)) n)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(@z:A. z IN x) IN
    group_kernel ((C:int->A group) n,C (n - &1)) ((d:int->A->A) n) /\
    right_coset ((C:int->A group) n)
      (group_image (C (n + &1),C n) ((d:int->A->A) (n + &1)))
      (@z. z IN x) = right_coset (C n)
      (group_image (C (n + &1),C n) (d (n + &1))) z` MP_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SPEC_TAC(`@z:A. z IN x`,`y:A`) THEN GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(y:A) IN group_carrier ((C:int->A group) n) /\
                (z:A) IN group_carrier (C n)`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[group_kernel; IN_ELIM_THM]) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `group_div ((C:int->A group) n) y z IN
                group_image (C (n + &1),C n) ((d:int->A->A) (n + &1))`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(f:int->A->B) n (group_div ((C:int->A group) n) y z) =
                group_div ((C':int->B group) n) (f n y) (f n z)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[GROUP_HOMOMORPHISM_DIV]; ALL_TAC] THEN
  ASM_MESON_TAC[]);;

(* (a) the induced map is a homomorphism, and maps the class of a cycle
   to the class of its image *)
let COMPLEX_INDUCED = prove
 (`!(C:int->A group) d (C':int->B group) d' f n.
     complex_chain_map (C,d) (C',d') f
     ==> group_homomorphism
           (complex_homology (C,d) n,complex_homology (C',d') n)
           (complex_induced (C,d) (C',d') f n) /\
         !z. z IN group_kernel (C n,C (n - &1)) (d n)
             ==> complex_induced (C,d) (C',d') f n
                   (right_coset (C n)
                      (group_image (C (n + &1),C n) (d (n + &1))) z) =
                 right_coset (C' n)
                   (group_image (C' (n + &1),C' n) (d' (n + &1)))
                   (f n z)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[COMPLEX_INDUCED_COSET] THEN
  FIRST_ASSUM(MP_TAC o SPEC `n:int` o MATCH_MP
    COMPLEX_CHAIN_MAP_CYCLES) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [complex_chain_map]) THEN
  MP_TAC(ISPECL [`C:int->A group`; `d:int->A->A`; `n:int`]
    COMPLEX_HOMOLOGY_COSETS) THEN
  MP_TAC(ISPECL [`C':int->B group`; `d':int->B->B`; `n:int`]
    COMPLEX_HOMOLOGY_COSETS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE;
                  IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
  ASM_SIMP_TAC[COMPLEX_INDUCED_COSET] THEN CONJ_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `z:A` THEN DISCH_TAC THEN X_GEN_TAC `w:A` THEN
    DISCH_TAC THEN
  SUBGOAL_THEN `group_mul ((C:int->A group) n) z w IN
                group_kernel (C n,C (n - &1)) ((d:int->A->A) n)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[subgroup_of]; ALL_TAC] THEN
  ASM_SIMP_TAC[COMPLEX_INDUCED_COSET] THEN
  AP_TERM_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_MUL o
    SPEC `n:int`) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[group_kernel; IN_ELIM_THM]) THEN
  ASM_REWRITE_TAC[]);;

(* (b) the identity induces the identity, a composite the composite *)
let COMPLEX_INDUCED_ID = prove
 (`!(C:int->A group) d n x.
     group_complex (C,d) /\
     x IN group_carrier (complex_homology (C,d) n)
     ==> complex_induced (C,d) (C,d) (\n x. x) n x = x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[complex_induced] THEN
  MP_TAC(ISPECL [`C:int->A group`; `d:int->A->A`; `n:int`]
    COMPLEX_HOMOLOGY_COSETS) THEN
  ASM_SIMP_TAC[]);;

(* the composite of chain maps of group complexes is one *)
let COMPLEX_CHAIN_MAP_COMPOSE = prove
 (`!(C:int->A group) d (C':int->B group) d' (C'':int->C group) d'' f g.
     complex_chain_map (C,d) (C',d') f /\
     complex_chain_map (C',d') (C'',d'') g
     ==> complex_chain_map (C,d) (C'',d'') (\n x. g n (f n x))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[complex_chain_map] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`(C:int->A group) n`; `(C':int->B group) n`;
                   `(C'':int->C group) n`; `(f:int->A->B) n`;
                   `(g:int->B->C) n`] GROUP_HOMOMORPHISM_COMPOSE) THEN
    ASM_REWRITE_TAC[o_DEF];
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(f:int->A->B) n x IN group_carrier
      ((C':int->B group) n)`
    ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[group_homomorphism; SUBSET;
        FORALL_IN_IMAGE]) THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[]]]);;

let COMPLEX_INDUCED_COMPOSE = prove
 (`!(C:int->A group) d (C':int->B group) d' (C'':int->C group)
   d'' f g n x.
     complex_chain_map (C,d) (C',d') f /\
     complex_chain_map (C',d') (C'',d'') g /\
     x IN group_carrier (complex_homology (C,d) n)
     ==> complex_induced (C,d) (C'',d'') (\n x. g n (f n x)) n x =
         complex_induced (C',d') (C'',d'') g n
           (complex_induced (C,d) (C',d') f n x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`C:int->A group`; `d:int->A->A`; `n:int`]
    COMPLEX_HOMOLOGY_COSETS) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[complex_chain_map]; STRIP_TAC] THEN
  UNDISCH_TAC `x IN group_carrier (complex_homology
    ((C:int->A group),(d:int->A->A)) n)` THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`C:int->A group`; `d:int->A->A`; `C'':int->C group`;
    `d'':int->C->C`; `\n x. (g:int->B->C) n ((f:int->A->B) n x)`;
    `n:int`; `z:A`] COMPLEX_INDUCED_COSET) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[COMPLEX_CHAIN_MAP_COMPOSE];
     DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[COMPLEX_INDUCED_COSET] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC COMPLEX_INDUCED_COSET THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o SPEC `n:int` o MATCH_MP
    COMPLEX_CHAIN_MAP_CYCLES o
    check (fun th -> rand(concl th) = `f:int->A->B`)) THEN
  ASM_SIMP_TAC[]);;

(* (c) homotopic chain maps induce the same map *)
let COMPLEX_INDUCED_HOMOTOPIC = prove
 (`!(C:int->A group) d (C':int->B group) d' f g k n x.
     complex_chain_map (C,d) (C',d') f /\
     complex_chain_map (C,d) (C',d') g /\
     (!n. group_homomorphism (C n,C' (n + &1)) (k n)) /\
     (!n x. x IN group_carrier (C n)
            ==> group_div (C' n) (f n x) (g n x) =
                group_mul (C' n) (d' (n + &1) (k n x))
                  (k (n - &1) (d n x))) /\
     x IN group_carrier (complex_homology (C,d) n)
     ==> complex_induced (C,d) (C',d') f n x =
         complex_induced (C,d) (C',d') g n x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [complex_chain_map]) THEN
  MP_TAC(ISPECL [`C:int->A group`; `d:int->A->A`; `n:int`]
    COMPLEX_HOMOLOGY_COSETS) THEN
  MP_TAC(ISPECL [`C':int->B group`; `d':int->B->B`; `n:int`]
    COMPLEX_HOMOLOGY_COSETS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  UNDISCH_TAC `x IN group_carrier (complex_homology
    ((C:int->A group),(d:int->A->A)) n)` THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[COMPLEX_INDUCED_COSET] THEN
  MP_TAC(ISPECL [`C:int->A group`; `d:int->A->A`; `C':int->B group`;
    `d':int->B->B`; `f:int->A->B`;
      `n:int`] COMPLEX_CHAIN_MAP_CYCLES) THEN
  MP_TAC(ISPECL [`C:int->A group`; `d:int->A->A`; `C':int->B group`;
    `d':int->B->B`; `g:int->A->B`;
      `n:int`] COMPLEX_CHAIN_MAP_CYCLES) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `(z:A) IN group_carrier (C n) /\
                (d:int->A->A) n z = group_id ((C:int->A
                  group) (n - &1))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(z:A) IN group_kernel ((C:int->A group) n,C (n - &1))
                   ((d:int->A->A) n)` THEN
    REWRITE_TAC[group_kernel; IN_ELIM_THM]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `(k:int->A->B) (n - &1) (group_id ((C:int->A
    group) (n - &1)))
                = group_id ((C':int->B group) n)` SUBST1_TAC THENL
   [MP_TAC(ISPECL [`(k:int->A->B) (n - &1)`;
     `(C:int->A group) (n - &1)`;
      `(C':int->B group) ((n - &1) + &1)`]
        GROUP_HOMOMORPHISM_OF_ID) THEN
    ASM_REWRITE_TAC[INT_ARITH `(n - &1) + &1 = n`]; ALL_TAC] THEN
  SUBGOAL_THEN `(k:int->A->B) n z IN group_carrier ((C':int->B
    group) (n + &1))`
  ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[group_homomorphism; SUBSET;
      FORALL_IN_IMAGE]) THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `group_homomorphism ((C':int->B group) (n + &1),C' n)
                  ((d':int->B->B) (n + &1))` ASSUME_TAC THENL
   [UNDISCH_TAC `group_complex ((C':int->B group),(d':int->B->B))` THEN
    REWRITE_TAC[group_complex] THEN
    DISCH_THEN(MP_TAC o SPEC `n + &1` o CONJUNCT1 o CONJUNCT2) THEN
    REWRITE_TAC[INT_ARITH `(n + &1) - &1 = n`]; ALL_TAC] THEN
  SUBGOAL_THEN `(d':int->B->B) (n + &1) (k n (z:A)) IN
                group_carrier ((C':int->B group) n)` ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[group_homomorphism; SUBSET;
      FORALL_IN_IMAGE]) THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_MUL_RID] THEN
  REWRITE_TAC[group_image; IN_IMAGE] THEN ASM_MESON_TAC[]);;

(* the identity is a chain map of a group complex *)
let COMPLEX_CHAIN_MAP_ID = prove
 (`!(C:int->A group) d.
     group_complex (C,d) ==> complex_chain_map (C,d) (C,d) (\n x. x)`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[complex_chain_map; GROUP_HOMOMORPHISM_ID]);;

(* a chain map that is homotopic to the identity induces the identity *)
let COMPLEX_INDUCED_HOMOTOPIC_ID = prove
 (`!(C:int->A group) d (C':int->B group) d' f g k n x.
     complex_chain_map (C,d) (C',d') f /\
     complex_chain_map (C',d') (C,d) g /\
     (!n. group_homomorphism (C n,C (n + &1)) (k n)) /\
     (!n x. x IN group_carrier (C n)
            ==> group_div (C n) (g n (f n x)) x =
                group_mul (C n) (d (n + &1) (k n x))
                  (k (n - &1) (d n x))) /\
     x IN group_carrier (complex_homology (C,d) n)
     ==> complex_induced (C',d') (C,d) g n
           (complex_induced (C,d) (C',d') f n x) = x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `group_complex ((C:int->A group),(d:int->A->A))`
  ASSUME_TAC THENL [ASM_MESON_TAC[complex_chain_map]; ALL_TAC] THEN
  MP_TAC(ISPECL [`C:int->A group`; `d:int->A->A`; `C':int->B group`;
    `d':int->B->B`; `C:int->A group`; `d:int->A->A`; `f:int->A->B`;
    `g:int->B->A`; `n:int`; `x:A->bool`] COMPLEX_INDUCED_COMPOSE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`C:int->A group`; `d:int->A->A`; `C:int->A group`;
    `d:int->A->A`; `\n x. (g:int->B->A) n ((f:int->A->B) n x)`;
    `\n:int x:A. x`; `k:int->A->A`; `n:int`; `x:A->bool`]
    COMPLEX_INDUCED_HOMOTOPIC) THEN
  ASM_SIMP_TAC[COMPLEX_CHAIN_MAP_ID; COMPLEX_INDUCED_ID] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_MESON_TAC[COMPLEX_CHAIN_MAP_COMPOSE]);;

(* (d) a homotopy equivalence induces an isomorphism *)
let COMPLEX_INDUCED_ISOMORPHISM = prove
 (`!(C:int->A group) d (C':int->B group) d' f g k k' n.
     complex_chain_map (C,d) (C',d') f /\
     complex_chain_map (C',d') (C,d) g /\
     (!n. group_homomorphism (C n,C (n + &1)) (k n)) /\
     (!n x. x IN group_carrier (C n)
            ==> group_div (C n) (g n (f n x)) x =
                group_mul (C n) (d (n + &1) (k n x))
                  (k (n - &1) (d n x))) /\
     (!n. group_homomorphism (C' n,C' (n + &1)) (k' n)) /\
     (!n x. x IN group_carrier (C' n)
            ==> group_div (C' n) (f n (g n x)) x =
                group_mul (C' n) (d' (n + &1) (k' n x))
                  (k' (n - &1) (d' n x)))
     ==> group_isomorphism
           (complex_homology (C,d) n,complex_homology (C',d') n)
           (complex_induced (C,d) (C',d') f n)`,
  REPEAT STRIP_TAC THEN
    MATCH_MP_TAC GROUP_ISOMORPHISMS_IMP_ISOMORPHISM THEN
  EXISTS_TAC `complex_induced ((C':int->B group),(d':int->B->B))
                ((C:int->A group),(d:int->A->A)) g n` THEN
  REWRITE_TAC[group_isomorphisms] THEN
  ASM_SIMP_TAC[COMPLEX_INDUCED] THEN CONJ_TAC THEN
    REPEAT STRIP_TAC THENL
   [MP_TAC(ISPECL [`C:int->A group`; `d:int->A->A`; `C':int->B group`;
      `d':int->B->B`; `f:int->A->B`; `g:int->B->A`; `k:int->A->A`;
      `n:int`; `x:A->bool`] COMPLEX_INDUCED_HOMOTOPIC_ID);
    MP_TAC(ISPECL [`C':int->B group`; `d':int->B->B`; `C:int->A group`;
      `d:int->A->A`; `g:int->B->A`; `f:int->A->B`; `k':int->B->B`;
      `n:int`; `y:B->bool`] COMPLEX_INDUCED_HOMOTOPIC_ID)] THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[COMPLEX_INDUCED]);;
