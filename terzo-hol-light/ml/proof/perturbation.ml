(* ========================================================================= *)
(* The perturbation lemmas (blueprint, section "Reductions, equivalences and *)
(* the perturbation lemmas", subsection "The perturbation lemmas").          *)
(* Throughout, a perturbation is called dl, not delta, which is the constant *)
(* of the standard simplices.                                                *)
(* ========================================================================= *)

needs "proof/reductions.ml";;

(* ITER, the iterates of a function; the library invents type variables,
   which the files of the port do not allow *)
type_invention_error := false;;
needs "Library/iter.ml";;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Definition "Valid perturbations".                                         *)
(* ------------------------------------------------------------------------- *)

(* the comment of perturbation, for the reduction it is used with: dl is a
   valid map of degree -1 on the generators of the top c, the perturbed
   complex is valid ((d + dl)^2 = 0), and for every generator x of C_n,
   bound n x >= 0 and (h dl)^(bound n x) x = 0 *)
let valid_perturbation = define
  `valid_perturbation (Rdct c d f g h) (Pert dl b) <=>
     valid_map dl /\ map_degree dl = -- &1 /\
     complex_member (map_source dl) = complex_member c /\
     complex_member (map_target dl) = complex_member c /\
     valid_complex (perturbed_complex c dl) /\
     !n x. complex_member c n x
           ==> &0 <= b n x /\
               ITER (num_of_int (b n x))
                 (\y. map_frag h (n - &1) (map_frag dl n y))
                 (frag_of x) = frag_0`;;

(* the map sigma = sum_i (-h dl)^i of the basic perturbation lemma, as
   basic_perturbation_lemma_with_top builds it from the top c, the
   homotopy h, the perturbation dl and its bound b *)
let perturbation_sigma = new_definition
  `perturbation_sigma c h dl b =
     map_on_generators c c (&0) (\n x.
       alternating_series (apply_map (compose_maps h dl)) (b n x)
         (generator_combination n x) (zero_combination n))`;;

(* the partial sum sum_(i<k) (-u)^i x of the series of the perturbation
   lemma *)
let perturbation_series = define
  `perturbation_series (u:generator frag->generator frag) 0 x = frag_0
    /\
   perturbation_series u (SUC k) x =
   frag_sub x (perturbation_series u k (u x))`;;

(* ------------------------------------------------------------------------- *)
(* Iterates and partial sums of an additive map of chains.                  *)
(* ------------------------------------------------------------------------- *)

(* a map of chains that preserves differences preserves zero, negation
   and sums *)
let FRAG_SUB_LINEAR = prove
 (`!u:generator frag->generator frag.
     (!x y. u (frag_sub x y) = frag_sub (u x) (u y))
     ==> u frag_0 = frag_0 /\
         (!x. u (frag_neg x) = frag_neg (u x)) /\
         (!x y. u (frag_add x y) = frag_add (u x) (u y))`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(u:generator frag->generator frag) frag_0 = frag_0`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`frag_0:generator frag`;
      `frag_0:generator frag`]) THEN
    REWRITE_TAC[FRAG_MODULE `frag_sub frag_0 frag_0:generator frag =
      frag_0`] THEN
    DISCH_THEN SUBST1_TAC THEN CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. (u:generator frag->generator frag) (frag_neg x) =
    frag_neg (u x)` ASSUME_TAC THENL
   [GEN_TAC THEN
    ONCE_REWRITE_TAC[FRAG_MODULE `frag_neg x:generator frag =
      frag_sub frag_0 x`] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN
  ONCE_REWRITE_TAC[FRAG_MODULE `frag_add x y:generator frag =
    frag_sub x (frag_neg y)`] THEN
  ASM_REWRITE_TAC[]);;

(* the iterates of a map that preserves differences preserve them *)
let ITER_FRAG_SUB = prove
 (`!u:generator frag->generator frag.
     (!x y. u (frag_sub x y) = frag_sub (u x) (u y))
     ==> !k x y. ITER k u (frag_sub x y) =
                 frag_sub (ITER k u x) (ITER k u y)`,
  GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[ITER]);;

(* once an iterate kills x, all later ones do *)
let ITER_FRAG_0_MONO = prove
 (`!u:generator frag->generator frag k k' x.
     u frag_0 = frag_0 /\ ITER k u x = frag_0 /\ k <= k'
     ==> ITER k' u x = frag_0`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(CHOOSE_THEN SUBST1_TAC o GEN_REWRITE_RULE I
    [LE_EXISTS]) THEN
  ONCE_REWRITE_TAC[ADD_SYM] THEN ASM_REWRITE_TAC[GSYM ITER_ADD] THEN
  SPEC_TAC(`d:num`,`d:num`) THEN INDUCT_TAC THEN
    ASM_REWRITE_TAC[ITER]);;

(* the partial sums of the series of a map that preserves differences
   preserve differences *)
let PERTURBATION_SERIES_FRAG_SUB = prove
 (`!u:generator frag->generator frag.
     (!x y. u (frag_sub x y) = frag_sub (u x) (u y))
     ==> !k x y. perturbation_series u k (frag_sub x y) =
                 frag_sub (perturbation_series u k x)
                   (perturbation_series u k y)`,
  GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[perturbation_series] THENL
   [CONV_TAC FRAG_MODULE; REPEAT GEN_TAC THEN CONV_TAC FRAG_MODULE]);;

(* the partial sums of the series, once the k-th power kills x, do not
   depend on k *)
let PERTURBATION_SERIES_STABLE = prove
 (`!u:generator frag->generator frag k k' x.
     (!x y. u (frag_sub x y) = frag_sub (u x) (u y)) /\
     ITER k u x = frag_0 /\ k <= k'
     ==> perturbation_series u k' x = perturbation_series u k x`,
  GEN_TAC THEN
  ASM_CASES_TAC `!x y. (u:generator frag->generator frag)
    (frag_sub x y) =
                       frag_sub (u x) (u y)` THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP FRAG_SUB_LINEAR) THEN
  SUBGOAL_THEN
   `!k x. ITER k (u:generator frag->generator frag) x = frag_0
          ==> perturbation_series u (SUC k) x =
              perturbation_series u k x`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN REWRITE_TAC[ITER_ALT] THENL
     [GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
      ASM_REWRITE_TAC[perturbation_series] THEN CONV_TAC FRAG_MODULE;
      GEN_TAC THEN DISCH_TAC THEN
      ONCE_REWRITE_TAC[perturbation_series] THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  GEN_TAC THEN INDUCT_TAC THEN GEN_TAC THEN STRIP_TAC THENL
   [SUBGOAL_THEN `k = 0` SUBST1_TAC THENL
     [UNDISCH_TAC `k <= 0` THEN ARITH_TAC; REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_CASES_TAC `k = SUC k'` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `k <= k':num` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `perturbation_series u k' (x:generator frag)` THEN
  CONJ_TAC THENL [ALL_TAC; ASM_MESON_TAC[]] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC ITER_FRAG_0_MONO THEN
  EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[]);;

(* the telescoping sums: when the k-th power kills x, the k-th partial
   sum S of the series satisfies S (1 + u) x = x and (1 + u) S x = x *)
let PERTURBATION_SERIES_TELESCOPE = prove
 (`!u:generator frag->generator frag k x.
     (!x y. u (frag_sub x y) = frag_sub (u x) (u y)) /\
     ITER k u x = frag_0
     ==> perturbation_series u k (frag_add x (u x)) = x /\
         frag_add (perturbation_series u k x)
           (u (perturbation_series u k x)) = x`,
  GEN_TAC THEN
  ASM_CASES_TAC `!x y. (u:generator frag->generator frag)
    (frag_sub x y) =
                       frag_sub (u x) (u y)` THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP FRAG_SUB_LINEAR) THEN
  INDUCT_TAC THEN REWRITE_TAC[ITER_ALT] THENL
   [GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[perturbation_series] THEN CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  X_GEN_TAC `x:generator frag` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(u:generator frag->generator
    frag) x`) THEN
  ASM_REWRITE_TAC[perturbation_series] THEN
  ABBREV_TAC `P = perturbation_series u k
    ((u:generator frag->generator frag) x)` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [CONV_TAC FRAG_MODULE; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN CONV_TAC FRAG_MODULE);;

(* an iterate commutes with a map that intertwines the iterated maps *)
let ITER_INTERTWINE = prove
 (`!f g (h:A->B) k x.
     (!z. h (f z) = g (h z)) ==> h (ITER k f x) = ITER k g (h x)`,
  REPLICATE_TAC 3 GEN_TAC THEN INDUCT_TAC THEN ASM_SIMP_TAC[ITER]);;

(* the iterates of -u are the iterates of u up to sign *)
let ITER_NEGATED = prove
 (`!u:generator frag->generator frag k x.
     (!x. u (frag_neg x) = frag_neg (u x))
     ==> ITER k (\y. frag_neg (u y)) x = ITER k u x \/
         ITER k (\y. frag_neg (u y)) x = frag_neg (ITER k u x)`,
  GEN_TAC THEN
  ASM_CASES_TAC `!x. (u:generator frag->generator frag) (frag_neg x) =
                     frag_neg (u x)` THEN
  ASM_REWRITE_TAC[] THEN INDUCT_TAC THEN GEN_TAC THEN
  REWRITE_TAC[ITER] THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC o SPEC `x:generator frag`) THEN
  ASM_REWRITE_TAC[FRAG_MODULE `frag_neg (frag_neg x):generator frag =
    x`]);;

(* ------------------------------------------------------------------------- *)
(* Identities between maps at shifted degrees, as rewrite rules.             *)
(* ------------------------------------------------------------------------- *)

(* INDEX_GEN_RULE turns |- !n x. P ==> l = r (or ==> t IN s) into a rule
   where each degree in l that is not a variable, such as n + &1 or
   n - &1, is a new variable m with the hypothesis m = n + &1: then l
   matches the same map at the degree written as (n - &1) + &1, say,
   and the simplifier checks the degrees with INDEX_RULES *)
let INDEX_GEN_RULE =
  let int_ty = `:int` in
  let rec generalize ms pat =
    let cands = find_terms (fun t -> type_of t = int_ty &&
                                     not (is_var t) && frees t
                                       <> []) pat in
    let minimal = filter (fun t -> not (exists (fun u -> u <> t &&
                                     free_in u t) cands)) cands in
    match minimal with
      [] -> ms,pat
    | t::_ ->
        let m = variant (frees pat @ map fst ms) (mk_var("m",int_ty)) in
        generalize ((m,t)::ms) (subst [m,t] pat) in
  fun th ->
    let vs,body = strip_forall (concl th) in
    if not (is_imp body) then th else
    let ant,con = dest_imp body in
    if not (is_eq con || is_binary "IN" con) then th else
    let pat = if is_eq con then lhs con else con in
    let ms,pat' = generalize [] pat in
    if ms = [] then th else
    let con' = if is_eq con then mk_eq(pat',rhs con) else pat' in
    let eqs = list_mk_conj (map (fun (m,t) -> mk_eq(m,t)) (rev ms)) in
    let ant' = mk_conj(eqs,ant) in
    let tm = list_mk_forall(vs @ map fst (rev ms),mk_imp(ant',con')) in
    let tac =
      DISCH_THEN(fun th0 ->
        REPEAT GEN_TAC THEN STRIP_TAC THEN
        REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun e ->
          is_eq(concl e) && mem (lhs(concl e)) (map fst ms)))) THEN
        MATCH_MP_TAC th0 THEN ASM_REWRITE_TAC[]) in
    MP (prove(mk_imp(concl th,tm),tac)) th;;

(* the arithmetic of degrees for the side conditions *)
let INDEX_RULES = prove
 (`(!n:int. n - &1 + &1 = n) /\ (!n:int. (n + &1) - &1 = n)`,
  CONV_TAC INT_ARITH);;

(* the consequences of FRAG_SUB_LINEAR for a family of maps, one for
   each degree *)
let LINEAR_FAMILY_RULE th =
  let n = fst(dest_forall(concl th)) in
  GEN n (MATCH_MP FRAG_SUB_LINEAR (SPEC n th));;

(* the theorems of the labelled assumptions *)
let LABELS_THEN names (ttac:thm list->tactic) (asl,w) =
  ttac (map (fun s -> assoc s asl) names) (asl,w);;

(* labels the conjuncts of the antecedent, in order *)
let LABEL_CONJUNCTS_TAC names =
  DISCH_THEN(fun th -> MAP_EVERY (fun (s,t) -> LABEL_TAC s t)
                         (zip names (CONJUNCTS th)));;

(* moving a term across an equation of chains *)
let FRAG_EQ_MOVE = prove
 (`(!a b c:generator frag. frag_add a b = c ==> a = frag_sub c b) /\
   (!a b c:generator frag. a = frag_sub b c ==> c = frag_sub b a) /\
   (!a b c:generator frag.
      frag_add (frag_add a b) c = frag_0
        ==> a = frag_sub (frag_neg b) c)`,
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
   [DISCH_THEN(SUBST1_TAC o SYM); DISCH_THEN SUBST1_TAC;
    DISCH_THEN(fun th ->
      GEN_REWRITE_TAC LAND_CONV
        [FRAG_MODULE `a:generator frag = frag_sub a frag_0`] THEN
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM th])] THEN
  CONV_TAC FRAG_MODULE);;

(* applies a rule to the conclusion of |- !x1 .. xk. P ==> Q *)
let IMP_RULE r th =
  let vs,body = strip_forall (concl th) in
  let ant = fst(dest_imp body) in
  GENL vs (DISCH ant (r (UNDISCH (SPECL vs th))));;

(* ------------------------------------------------------------------------- *)
(* The groups and maps of chain complexes, on the carriers.                  *)
(* ------------------------------------------------------------------------- *)

(* two maps of chains that preserve differences and agree on the
   generators in s agree on the chains with support in s *)
let FRAG_SUB_LINEAR_EQ = prove
 (`!L M:generator frag->generator frag s x.
     (!x y. L (frag_sub x y) = frag_sub (L x) (L y)) /\
     (!x y. M (frag_sub x y) = frag_sub (M x) (M y)) /\
     (!a. a IN s ==> L (frag_of a) = M (frag_of a)) /\
     frag_support x SUBSET s
     ==> L x = M x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\x:generator frag. L x:generator frag = M x`;
                 `s:generator->bool`] FRAG_INDUCTION) THEN
  ANTS_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[FRAG_SUB_LINEAR]; ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]]);;

(* the carriers of the group complex of a chain complex are closed under
   the group operations *)
let COMPLEX_CARRIER_CLOSED = prove
 (`(!c n. frag_0 IN group_carrier (FST (complex_of c) n)) /\
   (!c n x. x IN group_carrier (FST (complex_of c) n)
            ==> frag_neg x IN group_carrier (FST (complex_of c) n)) /\
   (!c n x y. x IN group_carrier (FST (complex_of c) n) /\
              y IN group_carrier (FST (complex_of c) n)
              ==> frag_add x y IN group_carrier (FST (complex_of c) n)
                /\
                  frag_sub x y IN group_carrier (FST
                    (complex_of c) n))`,
  REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM; FRAG_SUPPORT_0;
              EMPTY_SUBSET; FRAG_SUPPORT_NEG] THEN
  MESON_TAC[FRAG_SUPPORT_ADD; FRAG_SUPPORT_SUB; UNION_SUBSET;
            SUBSET_TRANS]);;

(* the groups of the group complex depend only on the membership *)
let FST_COMPLEX_OF_MEMBER = prove
 (`!c c'. complex_member c' = complex_member c
          ==> FST (complex_of c') = FST (complex_of c)`,
  SIMP_TAC[FUN_EQ_THM; FST_COMPLEX_OF]);;

(* a valid map maps the carrier of C_n of (a complex with the membership
   of) its source to that of C_(n+k) of its target *)
let MAP_FRAG_CARRIER_ENDS = prove
 (`!m s t n x.
     valid_map m /\
     complex_member (map_source m) = complex_member s /\
     complex_member (map_target m) = complex_member t /\
     x IN group_carrier (FST (complex_of s) n)
     ==> map_frag m n x IN
         group_carrier (FST (complex_of t) (n + map_degree m))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `n:int` o MATCH_MP
    MAP_FRAG_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[group_homomorphism; FST_COMPLEX_OF] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[FST_COMPLEX_OF]) THEN ASM SET_TAC[]);;

(* the differential of a generator of a valid complex *)
let VALID_COMPLEX_DIFFERENTIAL_COMBINATION = prove
 (`!c n g. valid_complex c /\ complex_member c n g
           ==> combination_in (complex_member c) (n - &1)
                 (differential c n g)`,
  MATCH_MP_TAC chain_complex_INDUCT THEN
  SIMP_TAC[valid_complex; complex_member; differential;
           COMPLEX_MEMBER_CHCM]);;

(* the differential of the group complex of a valid complex maps C_n to
   C_(n-1), and d d = 0 *)
let COMPLEX_DIFFERENTIAL_CARRIER = prove
 (`!c n x.
     valid_complex c /\ x IN group_carrier (FST (complex_of c) n)
     ==> SND (complex_of c) n x IN
         group_carrier (FST (complex_of c) (n - &1)) /\
         SND (complex_of c) (n - &1) (SND (complex_of c) n x) = frag_0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_COMPLEX_COMPLEX_OF) THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM PAIR] THEN
  REWRITE_TAC[group_complex] THEN STRIP_TAC THEN CONJ_TAC THENL
   [SUBGOAL_THEN `group_homomorphism (FST (complex_of c) n,
      FST (complex_of c) (n - &1)) (SND (complex_of c) n)` MP_TAC
    THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[group_homomorphism] THEN ASM SET_TAC[];
    FIRST_X_ASSUM(MP_TAC o SPECL [`n:int`; `x:generator frag`]) THEN
    ASM_REWRITE_TAC[FST_COMPLEX_OF; FREE_ABELIAN_GROUP]]);;

(* the differential of the group complex preserves differences *)
let COMPLEX_DIFFERENTIAL_SUB = prove
 (`!c n x y. SND (complex_of c) n (frag_sub x y) =
             frag_sub (SND (complex_of c) n x) (SND
               (complex_of c) n y)`,
  REWRITE_TAC[SND_COMPLEX_OF; FRAG_EXTEND_SUB]);;

(* a complex c' with the membership of c whose differential has the
   chain of d + dl on members has the differential d + dl on the
   carriers *)
let PERTURBED_DIFFERENTIAL = prove
 (`!c c' dl n x.
     complex_member c' = complex_member c /\
     (!n x. complex_member c n x
            ==> chain_of (differential c' n x) =
                frag_add (chain_of (differential c n x))
                  (chain_of (apply_map_generator dl n x))) /\
     x IN group_carrier (FST (complex_of c) n)
     ==> SND (complex_of c') n x =
         frag_add (SND (complex_of c) n x) (map_frag dl n x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`SND (complex_of c') n`;
    `\x. frag_add (SND (complex_of c) n x) (map_frag dl n x)`;
    `{g | complex_member c n g}`; `x:generator frag`]
    FRAG_SUB_LINEAR_EQ) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[CARRIER_COMPLEX_OF; IN_ELIM_THM]) THEN
  ASM_REWRITE_TAC[COMPLEX_DIFFERENTIAL_SUB; MAP_FRAG_LINEAR] THEN
  REWRITE_TAC[SND_COMPLEX_OF; map_frag; FRAG_EXTEND_OF;
    IN_ELIM_THM] THEN
  ASM_SIMP_TAC[] THEN REPEAT GEN_TAC THEN CONV_TAC FRAG_MODULE);;

(* the perturbed complex has the membership of c, and on members its
   differential is a combination of C_(n-1) with the chain of d + dl *)
let PERTURBED_COMPLEX_PARTS = prove
 (`!c dl.
     complex_member (perturbed_complex c dl) = complex_member c /\
     (valid_complex c /\ valid_map dl /\
      complex_member (map_source dl) = complex_member c /\
      complex_member (map_target dl) = complex_member c /\
      map_degree dl = -- &1
      ==> !n x. complex_member c n x
                ==> combination_in (complex_member c) (n - &1)
                      (differential (perturbed_complex c dl) n x) /\
                    chain_of (differential (perturbed_complex
                      c dl) n x) =
                    frag_add (chain_of (differential c n x))
                      (chain_of (apply_map_generator dl n x)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[perturbed_complex] THEN
  COND_CASES_TAC THENL
   [REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[VALID_COMPLEX_DIFFERENTIAL_COMBINATION] THEN
    SUBGOAL_THEN `chain_of (apply_map_generator dl n x) = frag_0`
      (fun th -> REWRITE_TAC[th; FRAG_MODULE
        `frag_add x frag_0:generator frag = x`]) THEN
    MP_TAC(SPECL [`dl:linear_map`; `n:int`; `frag_of (x:generator)`]
      MAP_FRAG_IS_ZERO) THEN
    ASM_REWRITE_TAC[map_frag; FRAG_EXTEND_OF];
    ALL_TAC] THEN
  REWRITE_TAC[complex_with_differential; chain_complex; complex_member;
              differential; COMPLEX_MEMBER_CHCM; ETA_AX] THEN
  STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`complex_member c`; `n - &1`; `differential c n x`;
                 `apply_map_generator dl n x`] COMBINATION_ADD) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_SIMP_TAC[VALID_COMPLEX_DIFFERENTIAL_COMBINATION] THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [VALID_MAP_ALT])
  THEN ASM_REWRITE_TAC[INT_ARITH `n + -- &1 = n - &1`] THEN
  ASM_SIMP_TAC[]);;

(* a complex is valid when its differentials are combinations of the
   right degree and d d = 0 on the carriers *)
let VALID_COMPLEX_CARRIER = prove
 (`!c. (!n g. complex_member c n g
              ==> combination_in (complex_member c) (n - &1)
                    (differential c n g)) /\
       (!n x. x IN group_carrier (FST (complex_of c) n)
              ==> SND (complex_of c) (n - &1) (SND (complex_of c) n x) =
                  frag_0)
       ==> valid_complex c`,
  MATCH_MP_TAC chain_complex_INDUCT THEN
  REWRITE_TAC[valid_complex; COMPLEX_MEMBER_CHCM; differential;
              complex_of; CARRIER_COMPLEX_OF] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`n:int`; `frag_of (g:generator)`]) THEN
  REWRITE_TAC[FST_COMPLEX_OF; FREE_ABELIAN_GROUP; IN_ELIM_THM;
              FRAG_SUPPORT_OF; FRAG_EXTEND_OF; complex_of] THEN
  ASM_REWRITE_TAC[SING_SUBSET; IN_ELIM_THM; COMPLEX_MEMBER_CHCM]);;

(* the perturbed complex is valid when (d + dl)^2 = 0 on the carriers *)
let VALID_PERTURBED_COMPLEX = prove
 (`!c dl.
     valid_complex c /\ valid_map dl /\
     complex_member (map_source dl) = complex_member c /\
     complex_member (map_target dl) = complex_member c /\
     map_degree dl = -- &1 /\
     (!n x. x IN group_carrier (FST (complex_of c) n)
            ==> SND (complex_of (perturbed_complex c dl)) (n - &1)
                  (SND (complex_of (perturbed_complex c dl)) n x) =
                frag_0)
     ==> valid_complex (perturbed_complex c dl)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC VALID_COMPLEX_CARRIER THEN
  MP_TAC(SPECL [`c:chain_complex`; `dl:linear_map`]
    PERTURBED_COMPLEX_PARTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  ASM_MESON_TAC[FST_COMPLEX_OF_MEMBER]);;

(* a valid map of degree 0 that commutes with the differentials on the
   carriers is a chain map *)
let VALID_CHAIN_MAP_FROM_CARRIERS = prove
 (`!f. valid_map f /\ map_degree f = &0 /\
       (!n x. x IN group_carrier (FST (complex_of (map_source f)) n)
              ==> map_frag f (n - &1)
                    (SND (complex_of (map_source f)) n x) =
                  SND (complex_of (map_target f)) n (map_frag f n x))
       ==> valid_chain_map f`,
  GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[valid_chain_map] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`n:int`; `frag_of (g:generator)`]) THEN
  REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM; FRAG_SUPPORT_OF;
              SING_SUBSET] THEN
  ASM_REWRITE_TAC[SND_COMPLEX_OF; FRAG_EXTEND_OF; map_frag]);;

(* the map h dl on combinations: it maps C_n to C_n, with the chain
   U = H Delta *)
let APPLY_COMPOSE_H_DL = prove
 (`!c d f g h dl b n t.
     valid_reduction (Rdct c d f g h) /\
     valid_perturbation (Rdct c d f g h) (Pert dl b) /\
     combination_in (complex_member c) n t
     ==> combination_in (complex_member c) n
           (apply_map (compose_maps h dl) t) /\
         chain_of (apply_map (compose_maps h dl) t) =
         map_frag h (n - &1) (map_frag dl n (chain_of t))`,
  REWRITE_TAC[valid_reduction; valid_perturbation; valid_chain_map] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`h:linear_map`; `dl:linear_map`]
    VALID_COMPOSE_MAPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`n:int`; `chain_of t`]) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`n:int`; `t:combination`] o CONJUNCT2 o
    GEN_REWRITE_RULE I [VALID_MAP_ALT]) THEN
  ASM_REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[COMBINATION_SUPPORT_GSPEC] THEN
  REWRITE_TAC[INT_ARITH `n + -- &1 + &1 = n`;
              INT_ARITH `n + -- &1 = n - &1`] THEN
  SIMP_TAC[]);;

(* the partial sums of the series of a chain 0 are 0 *)
let PERTURBATION_SERIES_0 = prove
 (`!u:generator frag->generator frag k.
     (!x y. u (frag_sub x y) = frag_sub (u x) (u y))
     ==> perturbation_series u k frag_0 = frag_0`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`k:num`; `frag_0:generator frag`;
    `frag_0:generator frag`] o MATCH_MP
      PERTURBATION_SERIES_FRAG_SUB) THEN
  REWRITE_TAC[FRAG_MODULE `frag_sub frag_0 frag_0:generator frag =
    frag_0`] THEN
  DISCH_THEN SUBST1_TAC THEN CONV_TAC FRAG_MODULE);;

(* ------------------------------------------------------------------------- *)
(* Lemma "The series".                                                       *)
(* ------------------------------------------------------------------------- *)

(* alternating_series computes acc plus a partial sum of the series, when
   the k-th power of h dl kills its argument *)
let ALTERNATING_SERIES = prove
 (`!c d f g h dl b n t acc k.
     valid_reduction (Rdct c d f g h) /\
     valid_perturbation (Rdct c d f g h) (Pert dl b) /\
     combination_in (complex_member c) n t /\
     combination_in (complex_member c) n acc /\ &0 <= k /\
     ITER (num_of_int k) (\y. map_frag h (n - &1) (map_frag dl n y))
       (chain_of t) = frag_0
     ==> combination_in (complex_member c) n
           (alternating_series (apply_map (compose_maps h dl))
             k t acc) /\
         chain_of
           (alternating_series (apply_map (compose_maps h
             dl)) k t acc) =
         frag_add (chain_of acc)
           (perturbation_series
              (\y. map_frag h (n - &1) (map_frag dl n y))
              (num_of_int k) (chain_of t))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?m. k = &m` (X_CHOOSE_THEN `m:num` SUBST_ALL_TAC) THENL
   [ASM_MESON_TAC[INT_OF_NUM_OF_INT]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[NUM_OF_INT_OF_NUM]) THEN
  REWRITE_TAC[NUM_OF_INT_OF_NUM] THEN
  ABBREV_TAC `U = \y. map_frag h (n - &1) (map_frag dl n y)` THEN
  SUBGOAL_THEN `!x y. (U:generator frag->generator frag)
    (frag_sub x y) =
                      frag_sub (U x) (U y)` ASSUME_TAC THENL
   [EXPAND_TAC "U" THEN REWRITE_TAC[MAP_FRAG_LINEAR]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. combination_in (complex_member c) n t
        ==> combination_in (complex_member c) n
              (apply_map (compose_maps h dl) t) /\
            chain_of (apply_map (compose_maps h dl) t) = U (chain_of t)`
  ASSUME_TAC THENL
   [EXPAND_TAC "U" THEN REWRITE_TAC[] THEN
    ASM_MESON_TAC[APPLY_COMPOSE_H_DL];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP FRAG_SUB_LINEAR) THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
    free_in `t:combination` (concl th) ||
    free_in `acc:combination` (concl th) ||
    free_in `m:num` (concl th)))) THEN
  SPEC_TAC(`acc:combination`,`acc:combination`) THEN
  SPEC_TAC(`t:combination`,`t:combination`) THEN
  SPEC_TAC(`m:num`,`m:num`) THEN
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  ONCE_REWRITE_TAC[alternating_series] THENL
   [ASM_REWRITE_TAC[INT_LE_REFL; COND_ID; perturbation_series] THEN
    CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  COND_CASES_TAC THENL
   [SUBGOAL_THEN `chain_of t = frag_0` SUBST1_TAC THENL
     [ASM_MESON_TAC[COMBINATION_IS_ZERO]; ALL_TAC] THEN
    ASM_SIMP_TAC[PERTURBATION_SERIES_0] THEN CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  REWRITE_TAC[INT_OF_NUM_LE; ARITH_RULE `~(SUC m <= 0)`] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_SUC;
    INT_ARITH `(x + &1) - &1:int = x`] THEN
  ABBREV_TAC `t' = negate_combination (apply_map (compose_maps h dl) t)`
  THEN
  SUBGOAL_THEN `combination_in (complex_member c) n t' /\
                chain_of t' = frag_neg (U (chain_of t))`
                  STRIP_ASSUME_TAC
  THENL [EXPAND_TAC "t'" THEN ASM_MESON_TAC[COMBINATION_NEGATE];
         ALL_TAC] THEN
  MP_TAC(ISPECL [`complex_member c`; `n:int`; `acc:combination`;
    `t:combination`] COMBINATION_ADD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC `ITER m (U:generator frag->generator frag)`
    FRAG_SUB_LINEAR) THEN
  MP_TAC(SPEC `perturbation_series (U:generator frag->generator frag) m`
    FRAG_SUB_LINEAR) THEN
  ASM_SIMP_TAC[ITER_FRAG_SUB; PERTURBATION_SERIES_FRAG_SUB] THEN
  REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`t':combination`;
    `add_combinations acc t`]) THEN
  REWRITE_TAC[IMP_IMP] THEN ANTS_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[ITER_ALT]) THEN
    ASM_REWRITE_TAC[INT_POS; FRAG_MODULE `frag_neg
      frag_0:generator frag =
      frag_0`];
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[perturbation_series] THEN
  CONV_TAC FRAG_MODULE);;

(* sigma is a valid map of degree 0 from c to c *)
let VALID_PERTURBATION_SIGMA = prove
 (`!c d f g h dl b.
     valid_reduction (Rdct c d f g h) /\
     valid_perturbation (Rdct c d f g h) (Pert dl b)
     ==> valid_map (perturbation_sigma c h dl b) /\
         map_source (perturbation_sigma c h dl b) = c /\
         map_target (perturbation_sigma c h dl b) = c /\
         map_degree (perturbation_sigma c h dl b) = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[perturbation_sigma; MAP_ON_GENERATORS_PARTS] THEN
  MATCH_MP_TAC VALID_MAP_ON_GENERATORS THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[INT_ADD_RID] THEN
  MP_TAC(SPECL [`c:chain_complex`; `d:chain_complex`; `f:linear_map`;
    `g:linear_map`; `h:linear_map`; `dl:linear_map`;
    `b:int->generator->int`; `n:int`; `generator_combination n x`;
    `zero_combination n`; `(b:int->generator->int) n x`]
    ALTERNATING_SERIES) THEN
  ASM_SIMP_TAC[COMBINATION_GENERATOR; COMBINATION_ZERO;
               CHAIN_OF_GENERATOR_COMBINATION] THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [valid_perturbation]) THEN
  ASM_SIMP_TAC[]);;

(* the chain of sigma on a generator x of C_n: the partial sum of the
   series with bound n x terms *)
let MAP_FRAG_PERTURBATION_SIGMA_OF = prove
 (`!c d f g h dl b n x.
     valid_reduction (Rdct c d f g h) /\
     valid_perturbation (Rdct c d f g h) (Pert dl b) /\
     complex_member c n x
     ==> map_frag (perturbation_sigma c h dl b) n (frag_of x) =
         perturbation_series (\y. map_frag h (n - &1) (map_frag dl n y))
           (num_of_int (b n x)) (frag_of x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[perturbation_sigma; MAP_ON_GENERATORS_PARTS;
              FRAG_EXTEND_OF] THEN
  MP_TAC(SPECL [`c:chain_complex`; `d:chain_complex`; `f:linear_map`;
    `g:linear_map`; `h:linear_map`; `dl:linear_map`;
    `b:int->generator->int`; `n:int`; `generator_combination n x`;
    `zero_combination n`; `(b:int->generator->int) n x`]
    ALTERNATING_SERIES) THEN
  ASM_SIMP_TAC[COMBINATION_GENERATOR; COMBINATION_ZERO;
               CHAIN_OF_GENERATOR_COMBINATION] THEN
  ANTS_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [valid_perturbation]) THEN
    ASM_SIMP_TAC[];
    SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN CONV_TAC FRAG_MODULE]);;

(* every chain is killed by a power of h dl, and from there on the
   partial sums are map_frag sigma: Phi x does not depend on k *)
let PERTURBATION_SERIES_SUM = prove
 (`!c d f g h dl b n x.
     valid_reduction (Rdct c d f g h) /\
     valid_perturbation (Rdct c d f g h) (Pert dl b) /\
     x IN group_carrier (FST (complex_of c) n)
     ==> ?k. !k'. k <= k'
                  ==> ITER k' (\y. map_frag h (n - &1)
                    (map_frag dl n y))
                        x = frag_0 /\
                      map_frag (perturbation_sigma c h dl b) n x =
                      perturbation_series
                        (\y. map_frag h (n - &1) (map_frag dl
                          n y)) k' x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `U = \y. map_frag h (n - &1) (map_frag dl n y)` THEN
  SUBGOAL_THEN `!x y. (U:generator frag->generator frag)
    (frag_sub x y) =
                      frag_sub (U x) (U y)` ASSUME_TAC THENL
   [EXPAND_TAC "U" THEN REWRITE_TAC[MAP_FRAG_LINEAR]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP FRAG_SUB_LINEAR) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ITER_FRAG_SUB) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PERTURBATION_SERIES_FRAG_SUB) THEN
  MP_TAC(ISPECL
   [`\x. ?k. !k'. k <= k'
                  ==> ITER k' (U:generator frag->generator frag) x =
                      frag_0 /\
                      map_frag (perturbation_sigma c h dl b) n x =
                      perturbation_series U k' x`;
    `{g | complex_member c n g}`] FRAG_INDUCTION) THEN
  ANTS_TAC THENL
   [ALL_TAC;
    DISCH_THEN(MP_TAC o SPEC `x:generator frag`) THEN BETA_TAC THEN
    DISCH_THEN MATCH_MP_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[CARRIER_COMPLEX_OF; IN_ELIM_THM]) THEN
    ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
   [EXISTS_TAC `0` THEN REPEAT STRIP_TAC THEN
    MP_TAC(SPEC `ITER k' (U:generator frag->generator frag)`
      FRAG_SUB_LINEAR) THEN
    MP_TAC(SPEC `perturbation_series (U:generator frag->generator frag)
      k'` FRAG_SUB_LINEAR) THEN
    ASM_SIMP_TAC[MAP_FRAG_LINEAR];
    X_GEN_TAC `a:generator` THEN DISCH_TAC THEN
    EXISTS_TAC `num_of_int ((b:int->generator->int) n a)` THEN
    X_GEN_TAC `k':num` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`c:chain_complex`; `d:chain_complex`; `f:linear_map`;
      `g:linear_map`; `h:linear_map`; `dl:linear_map`;
      `b:int->generator->int`; `n:int`; `a:generator`]
      MAP_FRAG_PERTURBATION_SIGMA_OF) THEN
    FIRST_ASSUM(MP_TAC o SPECL [`n:int`; `a:generator`] o el 5 o
      CONJUNCTS o GEN_REWRITE_RULE I [valid_perturbation]) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC ITER_FRAG_0_MONO THEN
      EXISTS_TAC `num_of_int ((b:int->generator->int) n a)` THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC PERTURBATION_SERIES_STABLE THEN ASM_REWRITE_TAC[]];
    MAP_EVERY X_GEN_TAC [`x1:generator frag`; `x2:generator frag`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `k1:num`)
      (X_CHOOSE_TAC `k2:num`)) THEN
    EXISTS_TAC `k1 + k2:num` THEN X_GEN_TAC `k':num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `k1 <= k' /\ k2 <= k':num` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `k1 + k2 <= k':num` THEN ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `k':num`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `k':num`) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[MAP_FRAG_LINEAR] THEN CONV_TAC FRAG_MODULE]);;

(* the maps of a valid reduction on the carriers: f and g of degree 0, h
   of degree 1, and the differentials of degree -1 with d d = 0 *)
let REDUCTION_CARRIERS = prove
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
                ==> SND (complex_of c) (n - &1) (SND
                  (complex_of c) n x) =
                    frag_0) /\
         (!n x. x IN group_carrier (FST (complex_of d) n)
                ==> SND (complex_of d) (n - &1) (SND
                  (complex_of d) n x) =
                    frag_0)`,
  REWRITE_TAC[valid_reduction; valid_chain_map] THEN
    REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[COMPLEX_DIFFERENTIAL_CARRIER] THENL
   [MP_TAC(ISPECL [`f:linear_map`; `c:chain_complex`; `d:chain_complex`]
      MAP_FRAG_CARRIER_ENDS);
    MP_TAC(ISPECL [`g:linear_map`; `d:chain_complex`; `c:chain_complex`]
      MAP_FRAG_CARRIER_ENDS);
    MP_TAC(ISPECL [`h:linear_map`; `c:chain_complex`; `c:chain_complex`]
      MAP_FRAG_CARRIER_ENDS)] THEN
  ASM_SIMP_TAC[INT_ADD_RID]);;

(* the perturbation dl, of degree -1, and sigma, of degree 0, on the
   carriers of the top *)
let PERTURBATION_CARRIERS = prove
 (`!c d f g h dl b.
     valid_reduction (Rdct c d f g h) /\
     valid_perturbation (Rdct c d f g h) (Pert dl b)
     ==> (!n x. x IN group_carrier (FST (complex_of c) n)
                ==> map_frag dl n x IN
                    group_carrier (FST (complex_of c) (n - &1))) /\
         (!n x. x IN group_carrier (FST (complex_of c) n)
                ==> map_frag (perturbation_sigma c h dl b) n x IN
                    group_carrier (FST (complex_of c) n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:chain_complex`; `d:chain_complex`; `f:linear_map`;
    `g:linear_map`; `h:linear_map`; `dl:linear_map`;
    `b:int->generator->int`] VALID_PERTURBATION_SIGMA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[valid_perturbation]) THEN
  REPEAT STRIP_TAC THENL
   [MP_TAC(ISPECL [`dl:linear_map`; `c:chain_complex`;
     `c:chain_complex`]
      MAP_FRAG_CARRIER_ENDS);
    MP_TAC(ISPECL [`perturbation_sigma c h dl b`; `c:chain_complex`;
      `c:chain_complex`] MAP_FRAG_CARRIER_ENDS)] THEN
  ASM_SIMP_TAC[INT_ADD_RID; INT_ARITH `n + -- &1 = n - &1`]);;

(* Phi (1 + U) = 1 = (1 + U) Phi, with U = h dl *)
let PERTURBATION_SIGMA_INVERSE = prove
 (`!c d f g h dl b n x.
     valid_reduction (Rdct c d f g h) /\
     valid_perturbation (Rdct c d f g h) (Pert dl b) /\
     x IN group_carrier (FST (complex_of c) n)
     ==> map_frag (perturbation_sigma c h dl b) n
           (frag_add x (map_frag h (n - &1) (map_frag dl n x))) = x /\
         frag_add (map_frag (perturbation_sigma c h dl b) n x)
           (map_frag h (n - &1) (map_frag dl n
              (map_frag (perturbation_sigma c h dl b) n x))) = x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:chain_complex`; `d:chain_complex`; `f:linear_map`;
    `g:linear_map`; `h:linear_map`; `dl:linear_map`;
    `b:int->generator->int`] PERTURBATION_CARRIERS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `map_frag h (n - &1) (map_frag dl n x) IN
                group_carrier (FST (complex_of c) n)` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> MP_TAC(SPECL [`n - &1`; `map_frag dl n x`]
      (el 2 (CONJUNCTS(MATCH_MP REDUCTION_CARRIERS th))))) THEN
    ASM_SIMP_TAC[INT_SUB_ADD];
    ALL_TAC] THEN
  SUBGOAL_THEN `frag_add x (map_frag h (n - &1) (map_frag dl n x)) IN
                group_carrier (FST (complex_of c) n)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[COMPLEX_CARRIER_CLOSED]; ALL_TAC] THEN
  MP_TAC(SPECL [`c:chain_complex`; `d:chain_complex`; `f:linear_map`;
    `g:linear_map`; `h:linear_map`; `dl:linear_map`;
    `b:int->generator->int`; `n:int`] PERTURBATION_SERIES_SUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `x:generator frag`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_TAC `k1:num`)]
  THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
    `frag_add x (map_frag h (n - &1) (map_frag dl n x))`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_TAC `k2:num`)]
  THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `k1 + k2:num`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `k1 + k2:num`) THEN
  REWRITE_TAC[LE_ADD; ARITH_RULE `k2 <= k1 + k2:num`] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`\y. map_frag h (n - &1) (map_frag dl n y)`;
    `k1 + k2:num`; `x:generator frag`]
      PERTURBATION_SERIES_TELESCOPE) THEN
  ASM_REWRITE_TAC[MAP_FRAG_LINEAR] THEN SIMP_TAC[]);;

(* Lemma "The key identity" for abstract families of maps: dc is the
   differential of the top, dl the perturbation, f, g, h the maps of the
   reduction, p is Phi and ee n x is E x = d A x + A d x + A g f A x
   with A = dl Phi; cc and cd are the carriers of the top and the
   bottom.  The maps preserve differences, the carriers are subgroups,
   and the maps and the identities are those of a reduction and a
   perturbation on the carriers; Phi (1 + U) = 1 = (1 + U) Phi and U is
   nilpotent on each chain *)
let PERTURBATION_KEY_IDENTITY_ABSTRACT = prove
 (`!(dc:int->generator frag->generator frag) dl f g h p ee
    (cc:int->generator frag->bool) (cd:int->generator frag->bool).
     (!n x y. dc n (frag_sub x y) = frag_sub (dc n x) (dc n y)) /\
     (!n x y. dl n (frag_sub x y) = frag_sub (dl n x) (dl n y)) /\
     (!n x y. f n (frag_sub x y) = frag_sub (f n x) (f n y)) /\
     (!n x y. g n (frag_sub x y) = frag_sub (g n x) (g n y)) /\
     (!n x y. h n (frag_sub x y) = frag_sub (h n x) (h n y)) /\
     (!n x y. p n (frag_sub x y) = frag_sub (p n x) (p n y)) /\
     (!n. frag_0 IN cc n) /\
     (!n x y. x IN cc n /\ y IN cc n
              ==> frag_add x y IN cc n /\ frag_sub x y IN cc n) /\
     (!n x. x IN cc n ==> frag_neg x IN cc n) /\
     (!n x. x IN cc n ==> dc n x IN cc (n - &1)) /\
     (!n x. x IN cc n ==> dl n x IN cc (n - &1)) /\
     (!n x. x IN cc n ==> h n x IN cc (n + &1)) /\
     (!n x. x IN cc n ==> f n x IN cd n) /\
     (!n x. x IN cd n ==> g n x IN cc n) /\
     (!n x. x IN cc n ==> p n x IN cc n) /\
     (!n x. x IN cc n
            ==> frag_add (dc (n + &1) (h n x)) (h (n - &1) (dc n x)) =
                frag_sub x (g n (f n x))) /\
     (!n x. x IN cc n ==> h (n + &1) (h n x) = frag_0) /\
     (!n x. x IN cc n
            ==> frag_add (dc (n - &1) (dl n x))
                  (frag_add (dl (n - &1) (dc n x))
                     (dl (n - &1) (dl n x))) = frag_0) /\
     (!n x. x IN cc n ==> p n (frag_add x (h (n - &1) (dl n x))) = x) /\
     (!n x. x IN cc n
            ==> frag_add (p n x) (h (n - &1) (dl n (p n x))) = x) /\
     (!n x. x IN cc n ==> ?k. ITER k (\y. h (n - &1) (dl n y)) x =
                              frag_0) /\
     (!n x. ee n x =
            frag_add
              (frag_add (dc (n - &1) (dl n (p n x)))
                 (dl (n - &1) (p (n - &1) (dc n x))))
              (dl (n - &1) (p (n - &1) (g (n - &1) (f (n - &1)
                 (dl n (p n x)))))))
     ==> (!n x. x IN cc n
                ==> dl n (p n x) =
                    frag_sub (dl n x) (dl n (h (n - &1) (dl n
                      (p n x)))))
         /\
         (!n x. x IN cc n
                ==> dl n (p n x) =
                    frag_sub (dl n x) (dl n (p n (h (n - &1)
                      (dl n x)))))
         /\
         (!n x. x IN cc n ==> h n (p n x) = h n x) /\
         (!n x. x IN cc n ==> ee n x = frag_0)`,
  REPEAT GEN_TAC THEN
  LABEL_CONJUNCTS_TAC
   ["ldc"; "ldl"; "lf"; "lg"; "lh"; "lp"; "c0"; "cadd"; "cneg"; "mdc";
    "mdl"; "mh"; "mf"; "mg"; "mp"; "red"; "hh"; "pert"; "pinv1";
    "pinv2"; "nil"; "edef"] THEN
  (* the rules: linearity, carriers and degrees *)
  LABELS_THEN ["ldc"; "ldl"; "lf"; "lg"; "lh"; "lp"] (fun ths ->
    LABEL_TAC "linear" (end_itlist CONJ
      (ths @ map LINEAR_FAMILY_RULE ths))) THEN
  LABELS_THEN ["c0"; "cadd"; "cneg"; "mdc"; "mdl"; "mh"; "mf";
    "mg"; "mp"]
   (fun ths -> LABEL_TAC "carriers"
      (end_itlist CONJ (map INDEX_GEN_RULE ths))) THEN
  (* A = dl - dl h A *)
  SUBGOAL_THEN
   `!n x. x IN (cc:int->generator frag->bool) n
          ==> (dl:int->generator frag->generator frag) n (p n x) =
              frag_sub (dl n x) (dl n (h (n - &1) (dl n (p n x))))`
  (LABEL_TAC "k1") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "pinv2" (MP_TAC o SPECL [`n:int`; `x:generator frag`]) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP (CONJUNCT1 FRAG_EQ_MOVE)) THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th])
    THEN USE_THEN "linear" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  (* A = dl - A h dl *)
  SUBGOAL_THEN
   `!n x. x IN (cc:int->generator frag->bool) n
          ==> (dl:int->generator frag->generator frag) n (p n x) =
              frag_sub (dl n x) (dl n (p n (h (n - &1) (dl n x))))`
  (LABEL_TAC "k2") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "pinv1" (MP_TAC o SPECL [`n:int`; `x:generator frag`]) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "linear" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(MP_TAC o MATCH_MP (CONJUNCT1 FRAG_EQ_MOVE)) THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th])
    THEN USE_THEN "linear" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  (* h Phi = h *)
  SUBGOAL_THEN `!n x. x IN (cc:int->generator frag->bool) n
                     ==> (h:int->generator frag->generator frag) n
                           (p n x) = h n x` (LABEL_TAC "k3")
  THENL
   [REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "hx") THEN
    USE_THEN "pinv2" (MP_TAC o SPECL [`n:int`; `x:generator frag`]) THEN
    ANTS_TAC THENL [USE_THEN "hx" ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP (CONJUNCT1 FRAG_EQ_MOVE)) THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th])
    THEN
    LABELS_THEN ["hx"; "hh"; "carriers"; "linear"] (fun ths ->
      DEEP_SIMP_TAC(INDEX_RULES :: map INDEX_GEN_RULE ths)) THEN
    CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "k1" ACCEPT_TAC; USE_THEN "k2" ACCEPT_TAC;
    USE_THEN "k3" ACCEPT_TAC; ALL_TAC] THEN
  (* the rules: dl h A = dl - A, A h dl = dl - A, d h = 1 - g f - h d *)
  LABELS_THEN ["k1"; "k2"; "red"] (fun ths ->
    match ths with
      [k1;k2;red] ->
        LABEL_TAC "dha" (IMP_RULE (MATCH_MP (CONJUNCT1(CONJUNCT2
          FRAG_EQ_MOVE))) k1)
        THEN
        LABEL_TAC "ahd" (IMP_RULE (MATCH_MP (CONJUNCT1(CONJUNCT2
          FRAG_EQ_MOVE))) k2)
        THEN
        LABEL_TAC "dho" (IMP_RULE (MATCH_MP (CONJUNCT1
          FRAG_EQ_MOVE)) red)
    | _ -> failwith "rules") THEN
  (* (1 + dl h) E (1 + h dl) = 0 *)
  SUBGOAL_THEN
   `!n y. y IN (cc:int->generator frag->bool) n
          ==> frag_add
                ((ee:int->generator frag->generator frag) n
                   (frag_add y (h (n - &1) (dl n y))))
                (dl (n - &1) (h (n - &1 - &1)
                   (ee n (frag_add y (h (n - &1) (dl n y)))))) =
              frag_0`
  (LABEL_TAC "s1") THENL
   [REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "hy") THEN
    USE_THEN "edef" (fun th -> REWRITE_TAC[th]) THEN
    LABELS_THEN ["hy"; "linear"; "carriers"; "dha"; "ahd"; "dho"]
      (fun ths -> DEEP_SIMP_TAC(INDEX_RULES :: map
        INDEX_GEN_RULE ths)) THEN
    USE_THEN "pert" (MP_TAC o SPECL [`n:int`; `y:generator frag`]) THEN
    ANTS_TAC THENL [USE_THEN "hy" ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [GSYM th]) THEN
    CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  (* (1 + dl h) E = 0, multiplying by Phi on the right *)
  SUBGOAL_THEN
   `!n x. x IN (cc:int->generator frag->bool) n
          ==> frag_add ((ee:int->generator frag->generator frag) n x)
                ((dl:int->generator frag->generator frag) (n - &1)
                   ((h:int->generator frag->generator frag)
                     (n - &1 - &1)
                      (ee n x))) = frag_0`
  (LABEL_TAC "s2") THENL
   [REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "hx") THEN
    USE_THEN "s1" (MP_TAC o SPECL [`n:int`;
      `(p:int->generator frag->generator frag) n x`]) THEN
    ANTS_TAC THENL
     [USE_THEN "mp" MATCH_MP_TAC THEN USE_THEN "hx" ACCEPT_TAC;
      ALL_TAC] THEN
    USE_THEN "pinv2" (MP_TAC o SPECL [`n:int`; `x:generator frag`]) THEN
    ANTS_TAC THENL [USE_THEN "hx" ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
    ALL_TAC] THEN
  (* E = (-dl h)^(k+1) E = -dl (-U)^k h E, and U^k h E = 0 for some k *)
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "hx") THEN
  SUBGOAL_THEN `(ee:int->generator frag->generator frag) n x IN
                (cc:int->generator frag->bool) (n - &1 - &1)`
  (LABEL_TAC "he") THENL
   [USE_THEN "edef" (fun th -> REWRITE_TAC[th]) THEN
    LABELS_THEN ["hx"; "carriers"]
      (fun ths -> DEEP_SIMP_TAC(INDEX_RULES :: map INDEX_GEN_RULE ths));
    ALL_TAC] THEN
  USE_THEN "s2" (MP_TAC o SPECL [`n:int`; `x:generator frag`]) THEN
  ANTS_TAC THENL [USE_THEN "hx" ACCEPT_TAC; ALL_TAC] THEN
  ABBREV_TAC `e = (ee:int->generator frag->generator frag) n x` THEN
  DISCH_THEN(MP_TAC o MATCH_MP (CONJUNCT1 FRAG_EQ_MOVE)) THEN
  REWRITE_TAC[FRAG_MODULE `frag_sub frag_0 x:generator frag =
    frag_neg x`] THEN
  ABBREV_TAC `W = \z. frag_neg ((dl:int->generator frag->generator frag)
    (n - &1) ((h:int->generator frag->generator frag) (n - &1 - &1) z))`
  THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `!k. ITER k W (e:generator frag) = e` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC ITER_FIXPOINT THEN EXPAND_TAC "W" THEN
    BETA_TAC THEN
      FIRST_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [th]) THEN
    REFL_TAC;
    ALL_TAC] THEN
  USE_THEN "nil" (MP_TAC o SPECL [`n - &1`;
    `(h:int->generator frag->generator frag) (n - &1 - &1) e`]) THEN
  ANTS_TAC THENL
   [LABELS_THEN ["he"; "carriers"]
      (fun ths -> DEEP_SIMP_TAC(INDEX_RULES :: map INDEX_GEN_RULE ths));
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` (LABEL_TAC "hk")) THEN
  MP_TAC(ISPECL [`W:generator frag->generator frag`;
    `\z. frag_neg ((h:int->generator frag->generator frag) (n - &1 - &1)
      ((dl:int->generator frag->generator frag) (n - &1) z))`;
    `(h:int->generator frag->generator frag) (n - &1 - &1)`;
    `k:num`; `e:generator frag`] ITER_INTERTWINE) THEN
  ANTS_TAC THENL
   [EXPAND_TAC "W" THEN USE_THEN "linear" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`\z. (h:int->generator frag->generator frag) (n - &1 - &1)
      ((dl:int->generator frag->generator frag) (n - &1) z)`;
    `k:num`; `(h:int->generator frag->generator frag) (n - &1 - &1) e`]
    ITER_NEGATED)) THEN
  ANTS_TAC THENL
    [USE_THEN "linear" (fun th -> REWRITE_TAC[th]); ALL_TAC]
  THEN
  DISCH_TAC THEN DISCH_THEN(LABEL_TAC "intw") THEN
  FIRST_X_ASSUM(fun th -> ONCE_REWRITE_TAC[GSYM(SPEC `SUC k` th)]) THEN
  REWRITE_TAC[ITER] THEN
  FIRST_X_ASSUM(fun th ->
    if rhs(concl th) = `W:generator frag->generator frag`
    then GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV) [SYM th] else NO_TAC)
  THEN BETA_TAC THEN
  USE_THEN "intw" (fun th -> REWRITE_TAC[th]) THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THEN
  USE_THEN "hk" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "linear" (fun th -> REWRITE_TAC[th]) THEN
  CONV_TAC FRAG_MODULE);;

(* the meanings of maps and the differentials of group complexes
   preserve zero, negation and sums *)
let MAP_FRAG_DIFFERENTIAL_ADDITIVE = prove
 (`(!m n. map_frag m n frag_0 = frag_0) /\
   (!m n x. map_frag m n (frag_neg x) = frag_neg (map_frag m n x)) /\
   (!m n x y. map_frag m n (frag_add x y) =
              frag_add (map_frag m n x) (map_frag m n y)) /\
   (!c n. SND (complex_of c) n frag_0 = frag_0) /\
   (!c n x. SND (complex_of c) n (frag_neg x) =
            frag_neg (SND (complex_of c) n x)) /\
   (!c n x y. SND (complex_of c) n (frag_add x y) =
              frag_add (SND (complex_of c) n x) (SND
                (complex_of c) n y))`,
  REWRITE_TAC[map_frag; SND_COMPLEX_OF; FRAG_EXTEND_0; FRAG_EXTEND_NEG;
              FRAG_EXTEND_ADD]);;

(* (d + dl)^2 = 0 and d d = 0 on the carriers give
   d dl + dl d + dl dl = 0 *)
let PERTURBATION_SQUARE = prove
 (`!c d f g h dl b n x.
     valid_reduction (Rdct c d f g h) /\
     valid_perturbation (Rdct c d f g h) (Pert dl b) /\
     x IN group_carrier (FST (complex_of c) n)
     ==> frag_add (SND (complex_of c) (n - &1) (map_frag dl n x))
           (frag_add (map_frag dl (n - &1) (SND (complex_of c) n x))
              (map_frag dl (n - &1) (map_frag dl n x))) = frag_0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP REDUCTION_CARRIERS) THEN
  MP_TAC(SPECL [`c:chain_complex`; `d:chain_complex`; `f:linear_map`;
    `g:linear_map`; `h:linear_map`; `dl:linear_map`;
    `b:int->generator->int`] PERTURBATION_CARRIERS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[valid_perturbation; valid_reduction]) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`c:chain_complex`; `dl:linear_map`]
    PERTURBED_COMPLEX_PARTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`perturbed_complex c dl`; `n:int`; `x:generator frag`]
    COMPLEX_DIFFERENTIAL_CARRIER) THEN
  ASM_SIMP_TAC[FST_COMPLEX_OF_MEMBER] THEN
  MP_TAC(SPECL [`c:chain_complex`; `perturbed_complex c dl`;
    `dl:linear_map`] PERTURBED_DIFFERENTIAL) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[COMPLEX_CARRIER_CLOSED] THEN
  ASM_SIMP_TAC[MAP_FRAG_DIFFERENTIAL_ADDITIVE] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [GSYM th]) THEN
  CONV_TAC FRAG_MODULE);;

(* ------------------------------------------------------------------------- *)
(* Lemma "The key identity", with A = dl Phi.                                *)
(* ------------------------------------------------------------------------- *)

(* A = dl - dl h A = dl - A h dl, h Phi = h, and d A + A d + A g f A = 0 *)
let PERTURBATION_KEY_IDENTITY = prove
 (`!c d f g h dl b.
     valid_reduction (Rdct c d f g h) /\
     valid_perturbation (Rdct c d f g h) (Pert dl b)
     ==> (!n x.
            x IN group_carrier (FST (complex_of c) n)
            ==> map_frag dl n (map_frag (perturbation_sigma c h
              dl b) n x) =
                frag_sub (map_frag dl n x)
                  (map_frag dl n (map_frag h (n - &1)
                     (map_frag dl n
                        (map_frag (perturbation_sigma c h dl b)
                          n x))))) /\
         (!n x.
            x IN group_carrier (FST (complex_of c) n)
            ==> map_frag dl n (map_frag (perturbation_sigma c h
              dl b) n x) =
                frag_sub (map_frag dl n x)
                  (map_frag dl n
                     (map_frag (perturbation_sigma c h dl b) n
                        (map_frag h (n - &1) (map_frag dl n x))))) /\
         (!n x.
            x IN group_carrier (FST (complex_of c) n)
            ==> map_frag h n (map_frag (perturbation_sigma c h
              dl b) n x) =
                map_frag h n x) /\
         (!n x.
            x IN group_carrier (FST (complex_of c) n)
            ==> frag_add
                  (frag_add
                     (SND (complex_of c) (n - &1)
                        (map_frag dl n
                           (map_frag (perturbation_sigma c h
                             dl b) n x)))
                     (map_frag dl (n - &1)
                        (map_frag (perturbation_sigma c h dl b) (n - &1)
                           (SND (complex_of c) n x))))
                  (map_frag dl (n - &1)
                     (map_frag (perturbation_sigma c h dl b) (n - &1)
                        (map_frag g (n - &1) (map_frag f (n - &1)
                           (map_frag dl n
                              (map_frag (perturbation_sigma c h dl b) n
                                 x)))))) =
                frag_0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`SND (complex_of c)`; `map_frag dl`; `map_frag f`; `map_frag g`;
    `map_frag h`; `map_frag (perturbation_sigma c h dl b)`;
    `\n x. frag_add
             (frag_add (SND (complex_of c) (n - &1)
                          (map_frag dl n
                             (map_frag (perturbation_sigma c h
                               dl b) n x)))
                (map_frag dl (n - &1)
                   (map_frag (perturbation_sigma c h dl b) (n - &1)
                      (SND (complex_of c) n x))))
             (map_frag dl (n - &1)
                (map_frag (perturbation_sigma c h dl b) (n - &1)
                   (map_frag g (n - &1) (map_frag f (n - &1)
                      (map_frag dl n
                         (map_frag (perturbation_sigma c h dl b)
                           n x))))))`;
    `\n. group_carrier (FST (complex_of c) n)`;
    `\n. group_carrier (FST (complex_of d) n)`]
    PERTURBATION_KEY_IDENTITY_ABSTRACT) THEN
  BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP REDUCTION_CARRIERS) THEN
  MP_TAC(SPECL [`c:chain_complex`; `d:chain_complex`; `f:linear_map`;
    `g:linear_map`; `h:linear_map`; `dl:linear_map`;
    `b:int->generator->int`] PERTURBATION_CARRIERS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY (fun th -> MP_TAC(SPECL [`c:chain_complex`;
    `d:chain_complex`;
    `f:linear_map`; `g:linear_map`; `h:linear_map`; `dl:linear_map`;
    `b:int->generator->int`] th) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC)
   [PERTURBATION_SIGMA_INVERSE; PERTURBATION_SQUARE;
    PERTURBATION_SERIES_SUM] THEN
  ASM_SIMP_TAC[MAP_FRAG_LINEAR; COMPLEX_DIFFERENTIAL_SUB;
               COMPLEX_CARRIER_CLOSED] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[valid_reduction]) THEN
  ASM_SIMP_TAC[] THEN ASM_MESON_TAC[LE_REFL]);;

(* Theorem "The basic perturbation lemma" for abstract families of maps:
   dc, dd are the differentials of the top and the bottom, dl the
   perturbation, f, g, h the maps of the reduction, a is A = dl Phi,
   and f', g', h', dc', dd' are the new maps and differentials on the
   carriers cc, cd, given in terms of A: f' = f - f A h, g' = g - h A g,
   h' = h - h A h, d + dl on the top and d + f A g on the bottom.  The
   hypotheses are the reduction identities, f and g chain maps, d d = 0
   on the bottom, and the key identity; the conclusions are the
   identities of the new reduction *)
let BASIC_PERTURBATION_ABSTRACT = prove
 (`!(dc:int->generator frag->generator frag) dd dl f g h a f'
   g' h' dc' dd'
    (cc:int->generator frag->bool) (cd:int->generator frag->bool).
     (!n x y. dc n (frag_sub x y) = frag_sub (dc n x) (dc n y)) /\
     (!n x y. dd n (frag_sub x y) = frag_sub (dd n x) (dd n y)) /\
     (!n x y. dl n (frag_sub x y) = frag_sub (dl n x) (dl n y)) /\
     (!n x y. f n (frag_sub x y) = frag_sub (f n x) (f n y)) /\
     (!n x y. g n (frag_sub x y) = frag_sub (g n x) (g n y)) /\
     (!n x y. h n (frag_sub x y) = frag_sub (h n x) (h n y)) /\
     (!n x y. a n (frag_sub x y) = frag_sub (a n x) (a n y)) /\
     (!n. frag_0 IN cc n) /\
     (!n x y. x IN cc n /\ y IN cc n
              ==> frag_add x y IN cc n /\ frag_sub x y IN cc n) /\
     (!n x. x IN cc n ==> frag_neg x IN cc n) /\
     (!n. frag_0 IN cd n) /\
     (!n x y. x IN cd n /\ y IN cd n
              ==> frag_add x y IN cd n /\ frag_sub x y IN cd n) /\
     (!n x. x IN cd n ==> frag_neg x IN cd n) /\
     (!n x. x IN cc n ==> dc n x IN cc (n - &1)) /\
     (!n x. x IN cd n ==> dd n x IN cd (n - &1)) /\
     (!n x. x IN cc n ==> dl n x IN cc (n - &1)) /\
     (!n x. x IN cc n ==> a n x IN cc (n - &1)) /\
     (!n x. x IN cc n ==> f n x IN cd n) /\
     (!n x. x IN cd n ==> g n x IN cc n) /\
     (!n x. x IN cc n ==> h n x IN cc (n + &1)) /\
     (!n x. x IN cd n ==> f n (g n x) = x) /\
     (!n x. x IN cc n
            ==> frag_add (dc (n + &1) (h n x)) (h (n - &1) (dc n x)) =
                frag_sub x (g n (f n x))) /\
     (!n x. x IN cc n ==> f (n + &1) (h n x) = frag_0) /\
     (!n x. x IN cd n ==> h n (g n x) = frag_0) /\
     (!n x. x IN cc n ==> h (n + &1) (h n x) = frag_0) /\
     (!n x. x IN cc n ==> f (n - &1) (dc n x) = dd n (f n x)) /\
     (!n x. x IN cd n ==> g (n - &1) (dd n x) = dc n (g n x)) /\
     (!n x. x IN cd n ==> dd (n - &1) (dd n x) = frag_0) /\
     (!n x. x IN cc n
            ==> dl n (h (n - &1) (a n x)) = frag_sub (dl n x)
              (a n x)) /\
     (!n x. x IN cc n
            ==> a n (h (n - &1) (dl n x)) = frag_sub (dl n x)
              (a n x)) /\
     (!n x. x IN cc n
            ==> frag_add (frag_add (dc (n - &1) (a n x))
                                   (a (n - &1) (dc n x)))
                  (a (n - &1) (g (n - &1) (f (n - &1) (a n x)))) =
                frag_0) /\
     (!n x. x IN cc n
            ==> f' n x = frag_sub (f n x) (f n (a (n + &1) (h n x)))) /\
     (!n x. x IN cd n
            ==> g' n x = frag_sub (g n x) (h (n - &1) (a n (g n x)))) /\
     (!n x. x IN cc n
            ==> h' n x = frag_sub (h n x) (h n (a (n + &1) (h n x)))) /\
     (!n x. x IN cc n ==> dc' n x = frag_add (dc n x) (dl n x)) /\
     (!n x. x IN cd n
            ==> dd' n x = frag_add (dd n x) (f (n - &1) (a n (g n x))))
     ==> (!n x. x IN cd n ==> f' n (g' n x) = x) /\
         (!n x. x IN cc n
                ==> frag_add (dc' (n + &1) (h' n x)) (h' (n - &1)
                      (dc' n x)) =
                    frag_sub x (g' n (f' n x))) /\
         (!n x. x IN cc n ==> f' (n + &1) (h' n x) = frag_0) /\
         (!n x. x IN cd n ==> h' n (g' n x) = frag_0) /\
         (!n x. x IN cc n ==> h' (n + &1) (h' n x) = frag_0) /\
         (!n x. x IN cd n ==> dd' (n - &1) (dd' n x) = frag_0) /\
         (!n x. x IN cc n ==> f' (n - &1) (dc' n x) = dd' n (f' n x)) /\
         (!n x. x IN cd n ==> g' (n - &1) (dd' n x) = dc' n (g' n x))`,
  REPEAT GEN_TAC THEN
  LABEL_CONJUNCTS_TAC
   ["ldc"; "ldd"; "ldl"; "lf"; "lg"; "lh"; "la"; "c0"; "cadd"; "cneg";
    "d0"; "dadd"; "dneg"; "mdc"; "mdd"; "mdl"; "ma"; "mf"; "mg"; "mh";
    "fg"; "red"; "fh"; "hg"; "hh"; "fchain"; "gchain"; "ddd"; "dha";
    "ahd"; "key"; "df"; "dg"; "dh"; "ddc"; "ddd'"] THEN
  LABELS_THEN ["ldc"; "ldd"; "ldl"; "lf"; "lg"; "lh"; "la"] (fun ths ->
    LABEL_TAC "linear" (end_itlist CONJ
      (ths @ map LINEAR_FAMILY_RULE ths))) THEN
  LABELS_THEN ["c0"; "cadd"; "cneg"; "d0"; "dadd"; "dneg"; "mdc"; "mdd";
               "mdl"; "ma"; "mf"; "mg"; "mh"; "df"; "dg"; "dh"; "ddc";
               "ddd'"]
   (fun ths -> LABEL_TAC "basic"
      (end_itlist CONJ (map INDEX_GEN_RULE ths))) THEN
  (* the oriented rules: d h = 1 - g f - h d, h d = 1 - g f - d h,
     d A = - A d - A g f A, and f, g chain maps *)
  LABELS_THEN ["red"; "key"; "fchain"; "gchain"] (fun ths ->
    match ths with
      [red;key;fchain;gchain] ->
        LABEL_TAC "dho" (IMP_RULE (MATCH_MP (CONJUNCT1
          FRAG_EQ_MOVE)) red)
        THEN
        LABEL_TAC "hdo" (IMP_RULE (MATCH_MP (CONJUNCT1 FRAG_EQ_MOVE) o
          ONCE_REWRITE_RULE[FRAG_MODULE `frag_add a b:generator frag =
            frag_add b a`]) red) THEN
        LABEL_TAC "dao"
          (IMP_RULE (MATCH_MP (CONJUNCT2(CONJUNCT2 FRAG_EQ_MOVE))) key)
        THEN
        LABEL_TAC "efo" (IMP_RULE SYM fchain) THEN
        LABEL_TAC "dgo" (IMP_RULE SYM gchain)
    | _ -> failwith "rules") THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "hx")
  THENL
   [(* f' g' = 1 *)
    LABELS_THEN ["hx"; "linear"; "basic"; "fg"; "fh"; "hg"; "hh"]
      (fun ths -> DEEP_SIMP_TAC(INDEX_RULES :: map INDEX_GEN_RULE ths))
    THEN CONV_TAC FRAG_MODULE;
    (* d h' + h' d = 1 - g' f' *)
    LABELS_THEN ["hx"; "linear"; "basic"; "dho"; "dao"; "dha"; "ahd"]
      (fun ths -> DEEP_SIMP_TAC(INDEX_RULES :: map INDEX_GEN_RULE ths))
    THEN CONV_TAC FRAG_MODULE;
    (* f' h' = 0 *)
    LABELS_THEN ["hx"; "linear"; "basic"; "fh"; "hh"]
      (fun ths -> DEEP_SIMP_TAC(INDEX_RULES :: map INDEX_GEN_RULE ths))
    THEN CONV_TAC FRAG_MODULE;
    (* h' g' = 0 *)
    LABELS_THEN ["hx"; "linear"; "basic"; "hg"; "hh"]
      (fun ths -> DEEP_SIMP_TAC(INDEX_RULES :: map INDEX_GEN_RULE ths))
    THEN CONV_TAC FRAG_MODULE;
    (* h' h' = 0 *)
    LABELS_THEN ["hx"; "linear"; "basic"; "hh"]
      (fun ths -> DEEP_SIMP_TAC(INDEX_RULES :: map INDEX_GEN_RULE ths))
    THEN CONV_TAC FRAG_MODULE;
    (* (d + f A g)^2 = 0 *)
    LABELS_THEN ["hx"; "linear"; "basic"; "ddd"; "efo"; "gchain"; "dao"]
      (fun ths -> DEEP_SIMP_TAC(INDEX_RULES :: map INDEX_GEN_RULE ths))
    THEN CONV_TAC FRAG_MODULE;
    (* f' (d + dl) = (d + f A g) f' *)
    LABELS_THEN ["hx"; "linear"; "basic"; "efo"; "ahd"; "hdo"; "dao"]
      (fun ths -> DEEP_SIMP_TAC(INDEX_RULES :: map INDEX_GEN_RULE ths))
    THEN CONV_TAC FRAG_MODULE;
    (* g' (d + f A g) = (d + dl) g' *)
    LABELS_THEN ["hx"; "linear"; "basic"; "dgo"; "dha"; "dho"; "dao"]
      (fun ths -> DEEP_SIMP_TAC(INDEX_RULES :: map INDEX_GEN_RULE ths))
    THEN CONV_TAC FRAG_MODULE]);;

(* a chain map commutes with the differentials on the carriers *)
let CHAIN_MAP_CARRIER = prove
 (`!f n x.
     valid_chain_map f /\
     x IN group_carrier (FST (complex_of (map_source f)) n)
     ==> map_frag f (n - &1) (SND (complex_of (map_source f)) n x) =
         SND (complex_of (map_target f)) n (map_frag f n x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[valid_chain_map] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\x. map_frag f (n - &1) (SND (complex_of (map_source f)) n x)`;
    `\x. SND (complex_of (map_target f)) n (map_frag f n x)`;
    `{g | complex_member (map_source f) n g}`; `x:generator frag`]
    FRAG_SUB_LINEAR_EQ) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[CARRIER_COMPLEX_OF; IN_ELIM_THM]) THEN
  ASM_REWRITE_TAC[MAP_FRAG_LINEAR; COMPLEX_DIFFERENTIAL_SUB;
    IN_ELIM_THM]
  THEN REWRITE_TAC[SND_COMPLEX_OF; FRAG_EXTEND_OF; map_frag] THEN
  REWRITE_TAC[GSYM map_frag] THEN ASM_SIMP_TAC[]);;

(* the perturbed complex depends only on the action and the degree of
   the perturbation, not on its source and target *)
let PERTURBED_COMPLEX_RETARGET = prove
 (`!c m s t. perturbed_complex c (retarget_map m s t) =
             perturbed_complex c m`,
  GEN_TAC THEN MATCH_MP_TAC linear_map_INDUCT THEN
  REWRITE_TAC[retarget_map; perturbed_complex; map_is_zero;
              apply_map_generator]);;

(* the assembly of the basic perturbation lemma: maps f', g', h' and a
   perturbation dl' of the bottom that are valid, with the right sources,
   targets and degrees, and that are f - f A h, g - h A g, h - h A h and
   f A g on the carriers, form a valid reduction from new_c (the top with
   the differential d + dl) to the bottom perturbed by dl' *)
let BASIC_PERTURBATION_ASSEMBLE = prove
 (`!c d f g h dl b new_c dl' f' g' h'.
     valid_reduction (Rdct c d f g h) /\
     valid_perturbation (Rdct c d f g h) (Pert dl b) /\
     valid_complex new_c /\ complex_member new_c = complex_member c /\
     (!n x. complex_member c n x
            ==> chain_of (differential new_c n x) =
                frag_add (chain_of (differential c n x))
                  (chain_of (apply_map_generator dl n x))) /\
     valid_map dl' /\ map_degree dl' = -- &1 /\
     complex_member (map_source dl') = complex_member d /\
     complex_member (map_target dl') = complex_member d /\
     valid_map f' /\ map_source f' = new_c /\
     map_target f' = perturbed_complex d dl' /\ map_degree f' = &0 /\
     valid_map g' /\ map_source g' = perturbed_complex d dl' /\
     map_target g' = new_c /\ map_degree g' = &0 /\
     valid_map h' /\ map_source h' = new_c /\ map_target h' = new_c /\
     map_degree h' = &1 /\
     (!n x.
        x IN group_carrier (FST (complex_of c) n)
        ==> map_frag f' n x =
            frag_sub (map_frag f n x)
              (map_frag f n (map_frag dl (n + &1)
                 (map_frag (perturbation_sigma c h dl b) (n + &1)
                    (map_frag h n x))))) /\
     (!n x.
        x IN group_carrier (FST (complex_of d) n)
        ==> map_frag g' n x =
            frag_sub (map_frag g n x)
              (map_frag h (n - &1) (map_frag dl n
                 (map_frag (perturbation_sigma c h dl b) n
                    (map_frag g n x))))) /\
     (!n x.
        x IN group_carrier (FST (complex_of c) n)
        ==> map_frag h' n x =
            frag_sub (map_frag h n x)
              (map_frag h n (map_frag dl (n + &1)
                 (map_frag (perturbation_sigma c h dl b) (n + &1)
                    (map_frag h n x))))) /\
     (!n x.
        x IN group_carrier (FST (complex_of d) n)
        ==> map_frag dl' n x =
            map_frag f (n - &1) (map_frag dl n
              (map_frag (perturbation_sigma c h dl b) n
                 (map_frag g n x))))
     ==> valid_reduction (Rdct new_c (perturbed_complex d dl')
       f' g' h')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP REDUCTION_CARRIERS) THEN
  MP_TAC(SPECL [`c:chain_complex`; `d:chain_complex`;
    `f:linear_map`; `g:linear_map`; `h:linear_map`; `dl:linear_map`;
    `b:int->generator->int`] PERTURBATION_CARRIERS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:chain_complex`; `d:chain_complex`;
    `f:linear_map`; `g:linear_map`; `h:linear_map`; `dl:linear_map`;
    `b:int->generator->int`] PERTURBATION_KEY_IDENTITY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> match CONJUNCTS th with
      [k1;k2;_;k4] ->
        ASSUME_TAC(IMP_RULE (MATCH_MP (CONJUNCT1(CONJUNCT2
          FRAG_EQ_MOVE)))
          k1) THEN
        ASSUME_TAC(IMP_RULE (MATCH_MP (CONJUNCT1(CONJUNCT2
          FRAG_EQ_MOVE)))
          k2) THEN
        ASSUME_TAC k4
    | _ -> failwith "key") THEN

  STRIP_ASSUME_TAC(REWRITE_RULE[valid_reduction]
    (ASSUME `valid_reduction (Rdct c d f g h)`)) THEN
  MP_TAC(SPECL [`d:chain_complex`; `dl':linear_map`]
    PERTURBED_COMPLEX_PARTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `f:linear_map` CHAIN_MAP_CARRIER) THEN
  MP_TAC(ISPEC `g:linear_map` CHAIN_MAP_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(SPECL [`c:chain_complex`; `new_c:chain_complex`;
    `dl:linear_map`]
    PERTURBED_DIFFERENTIAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`d:chain_complex`; `perturbed_complex d dl'`;
    `dl':linear_map`] PERTURBED_DIFFERENTIAL) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`SND (complex_of c)`; `SND (complex_of d)`; `map_frag dl`;
    `map_frag f`; `map_frag g`; `map_frag h`;
    `\n x. map_frag dl n (map_frag (perturbation_sigma c h dl b) n x)`;
    `map_frag f'`; `map_frag g'`; `map_frag h'`;
    `SND (complex_of new_c)`; `SND (complex_of
      (perturbed_complex d dl'))`;
    `\n. group_carrier (FST (complex_of c) n)`;
    `\n. group_carrier (FST (complex_of d) n)`]
    BASIC_PERTURBATION_ABSTRACT) THEN
  BETA_TAC THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM MATCH_ACCEPT_TAC;
           REWRITE_TAC[MAP_FRAG_LINEAR; COMPLEX_DIFFERENTIAL_SUB] THEN
           NO_TAC;
           SIMP_TAC[COMPLEX_CARRIER_CLOSED] THEN NO_TAC;
           ASM_SIMP_TAC[] THEN NO_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `FST (complex_of new_c) = FST (complex_of c) /\
                FST (complex_of (perturbed_complex d dl')) =
                FST (complex_of d)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC FST_COMPLEX_OF_MEMBER THEN
    ASM_REWRITE_TAC[PERTURBED_COMPLEX_PARTS];
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[valid_reduction] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC VALID_PERTURBED_COMPLEX THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC VALID_CHAIN_MAP_FROM_CARRIERS THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC VALID_CHAIN_MAP_FROM_CARRIERS THEN
      ASM_REWRITE_TAC[]]);;

(* the arithmetic of the degrees of composed maps *)
let MAP_DEGREE_ARITH = INT_ARITH
  `&1 + &0 = &1 /\ &0 + &0 = &0 /\ &1 + -- &1 = &0 /\
   &0 + -- &1 = -- &1 /\ -- &1 + &0 = -- &1 /\
   (!n:int. n + &0 = n) /\ (!n:int. n + -- &1 = n - &1)`;;

(* the new f of the basic perturbation lemma, f - f dl sigma h, given on
   generators as basic_perturbation_lemma_with_top builds it, is valid,
   and is f - f A h on the carriers, with A = dl sigma *)
let BASIC_PERTURBATION_NEW_F = prove
 (`!c d f g h dl b s t.
     valid_reduction (Rdct c d f g h) /\
     valid_perturbation (Rdct c d f g h) (Pert dl b) /\
     complex_member s = complex_member c /\
     complex_member t = complex_member d
     ==> valid_map (map_on_generators s t (&0)
           (\n x. apply_map f
             (subtract_combinations (generator_combination n x)
               (apply_map (compose_maps dl
                  (compose_maps (perturbation_sigma c h dl b) h))
                (generator_combination n x))))) /\
         !n x. x IN group_carrier (FST (complex_of c) n)
               ==> map_frag (map_on_generators s t (&0)
                     (\n x. apply_map f
                       (subtract_combinations
                         (generator_combination n x)
                         (apply_map (compose_maps dl
                            (compose_maps (perturbation_sigma c
                              h dl b) h))
                          (generator_combination n x))))) n x =
                   frag_sub (map_frag f n x)
                     (map_frag f n (map_frag dl (n + &1)
                        (map_frag (perturbation_sigma c h dl b) (n + &1)
                           (map_frag h n x))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:chain_complex`; `d:chain_complex`; `f:linear_map`;
    `g:linear_map`; `h:linear_map`; `dl:linear_map`;
    `b:int->generator->int`] VALID_PERTURBATION_SIGMA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[valid_reduction; valid_chain_map;
    valid_perturbation]) THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl))) THEN
  ABBREV_TAC `sg = perturbation_sigma c h dl b` THEN
  MP_TAC(ISPECL [`sg:linear_map`; `h:linear_map`]
    VALID_COMPOSE_MAPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MAP_DEGREE_ARITH]) THEN
  MP_TAC(ISPECL [`dl:linear_map`; `compose_maps sg h`]
    VALID_COMPOSE_MAPS) THEN
  ASM_REWRITE_TAC[MAP_DEGREE_ARITH] THEN STRIP_TAC THEN
  ABBREV_TAC `k = compose_maps dl (compose_maps sg h)` THEN
  (* on a generator of C_n, the combination and its chain *)
  SUBGOAL_THEN
   `!n x. complex_member c n x
          ==> combination_in (complex_member d) n
                (apply_map f (subtract_combinations
                  (generator_combination n x)
                  (apply_map k (generator_combination n x)))) /\
              chain_of (apply_map f (subtract_combinations
                  (generator_combination n x)
                  (apply_map k (generator_combination n x)))) =
              map_frag f n (frag_sub (frag_of x)
                (map_frag k n (frag_of x)))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`complex_member c`; `n:int`; `x:generator`]
      COMBINATION_GENERATOR) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`n:int`; `generator_combination n x`] o
      CONJUNCT2 o GEN_REWRITE_RULE I [VALID_MAP_ALT] o
      check (fun th -> concl th = `valid_map k`)) THEN
    ASM_REWRITE_TAC[MAP_DEGREE_ARITH] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`complex_member c`; `n:int`;
      `generator_combination n x`;
      `apply_map k (generator_combination n x)`]
      COMBINATION_SUBTRACT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`n:int`; `subtract_combinations
      (generator_combination n x)
      (apply_map k (generator_combination n x))`] o
      CONJUNCT2 o GEN_REWRITE_RULE I [VALID_MAP_ALT] o
      check (fun th -> concl th = `valid_map f`)) THEN
    ASM_REWRITE_TAC[MAP_DEGREE_ARITH];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VALID_MAP_ON_GENERATORS THEN
    ASM_SIMP_TAC[MAP_DEGREE_ARITH];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[MAP_ON_GENERATORS_PARTS] THEN
  MP_TAC(ISPECL
   [`frag_extend (\g. chain_of (apply_map f (subtract_combinations
      (generator_combination n g)
      (apply_map k (generator_combination n g)))))`;
    `\x. frag_sub (map_frag f n x)
           (map_frag f n (map_frag dl (n + &1)
              (map_frag sg (n + &1) (map_frag h n x))))`;
    `{g | complex_member c n g}`; `x:generator frag`]
    FRAG_SUB_LINEAR_EQ) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[CARRIER_COMPLEX_OF; IN_ELIM_THM]) THEN
  ASM_REWRITE_TAC[FRAG_EXTEND_SUB; MAP_FRAG_LINEAR; FRAG_EXTEND_OF;
                  IN_ELIM_THM] THEN
  CONJ_TAC THENL [REPEAT GEN_TAC THEN
    CONV_TAC FRAG_MODULE; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  ASM_SIMP_TAC[FRAG_SUPPORT_OF; SING_SUBSET; IN_ELIM_THM;
               MAP_FRAG_LINEAR]);;

(* ------------------------------------------------------------------------- *)
(* Theorem "The basic perturbation lemma".                                   *)
(* ------------------------------------------------------------------------- *)

(* the basic perturbation lemma with the perturbed top given: a valid
   reduction from new_c to the bottom perturbed by dl', with
   f' = f - f A h, g' = g - h A g, h' = h - h A h and dl' = f A g *)
let VALID_BASIC_PERTURBATION_LEMMA_WITH_TOP = prove
 (`!c d f g h dl b new_c bb.
     valid_reduction (Rdct c d f g h) /\
     valid_perturbation (Rdct c d f g h) (Pert dl b) /\
     valid_complex new_c /\ complex_member new_c = complex_member c /\
     (!n x. complex_member c n x
            ==> chain_of (differential new_c n x) =
                frag_add (chain_of (differential c n x))
                  (chain_of (apply_map_generator dl n x)))
     ==> ?f' g' h' dl'.
           basic_perturbation_lemma_with_top (Rdct c d f g h)
             (Pert dl b)
             new_c bb =
           (Rdct new_c (perturbed_complex d dl') f' g' h',
             Pert dl' bb) /\
           valid_reduction (Rdct new_c (perturbed_complex d dl')
             f' g' h') /\
           valid_map dl' /\ map_degree dl' = -- &1 /\
           complex_member (map_source dl') = complex_member d /\
           complex_member (map_target dl') = complex_member d /\
           (!n x.
              x IN group_carrier (FST (complex_of c) n)
              ==> map_frag f' n x =
                  frag_sub (map_frag f n x)
                    (map_frag f n (map_frag dl (n + &1)
                       (map_frag (perturbation_sigma c h dl b) (n + &1)
                          (map_frag h n x))))) /\
           (!n x.
              x IN group_carrier (FST (complex_of d) n)
              ==> map_frag g' n x =
                  frag_sub (map_frag g n x)
                    (map_frag h (n - &1) (map_frag dl n
                       (map_frag (perturbation_sigma c h dl b) n
                          (map_frag g n x))))) /\
           (!n x.
              x IN group_carrier (FST (complex_of c) n)
              ==> map_frag h' n x =
                  frag_sub (map_frag h n x)
                    (map_frag h n (map_frag dl (n + &1)
                       (map_frag (perturbation_sigma c h dl b) (n + &1)
                          (map_frag h n x))))) /\
           (!n x.
              x IN group_carrier (FST (complex_of d) n)
              ==> map_frag dl' n x =
                  map_frag f (n - &1) (map_frag dl n
                    (map_frag (perturbation_sigma c h dl b) n
                       (map_frag g n x))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP REDUCTION_CARRIERS) THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[valid_reduction; valid_chain_map]
    (ASSUME `valid_reduction (Rdct c d f g h)`)) THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[valid_perturbation]
    (ASSUME `valid_perturbation (Rdct c d f g h) (Pert dl b)`)) THEN
  REWRITE_TAC[basic_perturbation_lemma_with_top] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  REWRITE_TAC[UNWIND_THM1; UNWIND_THM2; EXISTS_UNIQUE_REFL; SELECT_REFL;
              EXISTS_REFL; injectivity "reduction";
              injectivity "perturbation"] THEN
  COND_CASES_TAC THENL
   [(* the perturbation is zero: everything is retargeted *)
    MAP_EVERY EXISTS_TAC
     [`retarget_map f new_c d`; `retarget_map g d new_c`;
      `retarget_map h new_c new_c`; `zero_map d d (-- &1)`] THEN
    MP_TAC(ISPECL [`f:linear_map`; `new_c:chain_complex`;
      `d:chain_complex`] VALID_RETARGET_MAP) THEN
    MP_TAC(ISPECL [`g:linear_map`; `d:chain_complex`;
      `new_c:chain_complex`] VALID_RETARGET_MAP) THEN
    MP_TAC(ISPECL [`h:linear_map`; `new_c:chain_complex`;
      `new_c:chain_complex`] VALID_RETARGET_MAP) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`c:chain_complex`; `d:chain_complex`; `f:linear_map`;
      `g:linear_map`; `h:linear_map`; `dl:linear_map`;
      `b:int->generator->int`; `new_c:chain_complex`;
      `zero_map d d (-- &1)`; `retarget_map f new_c d`;
      `retarget_map g d new_c`; `retarget_map h new_c new_c`]
      BASIC_PERTURBATION_ASSEMBLE) THEN
    REWRITE_TAC[perturbed_complex; ZERO_MAP_PARTS; PAIR_EQ] THEN
    ASM_SIMP_TAC[VALID_ZERO_MAP; MAP_FRAG_IS_ZERO; ZERO_MAP_PARTS;
                 MAP_FRAG_DIFFERENTIAL_ADDITIVE;
                 FRAG_MODULE `frag_sub x frag_0:generator frag = x`];
    ALL_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[GSYM perturbation_sigma] THEN
  (* the witnesses are the maps of the OCaml text *)
  W(fun (_,w) ->
    let body = snd(strip_exists w) in
    let pr = lhs(hd(conjuncts body)) in
    let r,p = dest_pair pr in
    let args = snd(strip_comb r) in
    MAP_EVERY EXISTS_TAC [el 2 args; el 3 args; el 4 args;
                          hd(snd(strip_comb p))]) THEN
  REWRITE_TAC[PERTURBED_COMPLEX_RETARGET] THEN
  MP_TAC(SPECL [`c:chain_complex`; `d:chain_complex`; `f:linear_map`;
    `g:linear_map`; `h:linear_map`; `dl:linear_map`;
    `b:int->generator->int`] VALID_PERTURBATION_SIGMA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `sg = perturbation_sigma c h dl b` THEN
  ABBREV_TAC `ng = compose_maps_memoized sg g` THEN
  ABBREV_TAC `nh = compose_maps_memoized sg h` THEN
  ABBREV_TAC `dl0 = compose_maps_memoized f (compose_maps dl ng)` THEN
  ABBREV_TAC `nd = perturbed_complex d dl0` THEN
  MP_TAC(SPECL [`c:chain_complex`; `d:chain_complex`; `f:linear_map`;
    `g:linear_map`; `h:linear_map`; `dl:linear_map`;
    `b:int->generator->int`; `new_c:chain_complex`; `nd:chain_complex`]
    BASIC_PERTURBATION_NEW_F) THEN
  SUBGOAL_THEN `complex_member nd = complex_member d` ASSUME_TAC THENL
   [EXPAND_TAC "nd" THEN REWRITE_TAC[PERTURBED_COMPLEX_PARTS];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `nf = map_on_generators new_c nd (&0)
    (\n x. apply_map f
      (subtract_combinations (generator_combination n x)
        (apply_map (compose_maps dl (compose_maps sg h))
          (generator_combination n x))))` THEN
  MP_TAC(ISPECL [`sg:linear_map`; `g:linear_map`]
    VALID_COMPOSE_MAPS_MEMOIZED) THEN
  ASM_REWRITE_TAC[MAP_DEGREE_ARITH] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`sg:linear_map`; `h:linear_map`]
    VALID_COMPOSE_MAPS_MEMOIZED) THEN
  ASM_REWRITE_TAC[MAP_DEGREE_ARITH] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`dl:linear_map`; `ng:linear_map`]
    VALID_COMPOSE_MAPS) THEN
  ASM_REWRITE_TAC[MAP_DEGREE_ARITH] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:linear_map`; `compose_maps dl ng`]
    VALID_COMPOSE_MAPS_MEMOIZED) THEN
  ASM_REWRITE_TAC[MAP_DEGREE_ARITH] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`dl0:linear_map`; `nd:chain_complex`;
    `nd:chain_complex`] VALID_RETARGET_MAP) THEN
  MP_TAC(ISPECL [`ng:linear_map`; `nd:chain_complex`;
    `new_c:chain_complex`] VALID_RETARGET_MAP) THEN
  MP_TAC(ISPECL [`nh:linear_map`; `new_c:chain_complex`;
    `new_c:chain_complex`] VALID_RETARGET_MAP) THEN
  ASM_REWRITE_TAC[MAP_DEGREE_ARITH] THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MAP_DEGREE_ARITH]) THEN
  MP_TAC(SPECL [`c:chain_complex`; `d:chain_complex`; `f:linear_map`;
    `g:linear_map`; `h:linear_map`; `dl:linear_map`;
    `b:int->generator->int`; `new_c:chain_complex`;
    `retarget_map dl0 nd nd`; `nf:linear_map`;
    `retarget_map ng nd new_c`; `retarget_map nh new_c new_c`]
    BASIC_PERTURBATION_ASSEMBLE) THEN
  ASM_REWRITE_TAC[PERTURBED_COMPLEX_RETARGET] THEN
  MATCH_MP_TAC(TAUT `a /\ (a /\ b ==> c) ==> (a ==> b) ==> c`) THEN
  CONJ_TAC THENL
   [ALL_TAC;
    DISCH_THEN(fun th -> REPEAT CONJ_TAC THEN
      FIRST(map ACCEPT_TAC (CONJUNCTS th)))] THEN
  EXPAND_TAC "nf" THEN REWRITE_TAC[MAP_ON_GENERATORS_PARTS] THEN
  (* Phi = 1 - U Phi on the carriers of the top *)
  SUBGOAL_THEN
   `!n x. x IN group_carrier (FST (complex_of c) n)
          ==> map_frag sg n x =
              frag_sub x (map_frag h (n - &1) (map_frag dl n
                (map_frag sg n x)))`
  (LABEL_TAC "sgr") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC(CONJUNCT1 FRAG_EQ_MOVE) THEN
    MP_TAC(SPECL [`c:chain_complex`; `d:chain_complex`; `f:linear_map`;
      `g:linear_map`; `h:linear_map`; `dl:linear_map`;
      `b:int->generator->int`; `n:int`; `x:generator frag`]
      PERTURBATION_SIGMA_INVERSE) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[] THEN
  (W(fun (_,w) -> let l = lhs w in
     USE_THEN "sgr" (MP_TAC o SPECL [rand(rator l); rand l])) THEN
   ANTS_TAC THENL
    [FIRST_ASSUM(fun th -> MATCH_MP_TAC th THEN FIRST_ASSUM ACCEPT_TAC);
     DISCH_THEN(fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THEN
     REWRITE_TAC[INDEX_RULES]]));;

(* the basic perturbation lemma: a valid reduction from the top perturbed
   by dl to the bottom perturbed by dl', with the maps as above *)
let VALID_BASIC_PERTURBATION_LEMMA = prove
 (`!c d f g h dl b bb.
     valid_reduction (Rdct c d f g h) /\
     valid_perturbation (Rdct c d f g h) (Pert dl b)
     ==> ?f' g' h' dl'.
           basic_perturbation_lemma (Rdct c d f g h) (Pert dl b) bb =
           (Rdct (perturbed_complex c dl) (perturbed_complex d dl')
              f' g' h',Pert dl' bb) /\
           valid_reduction (Rdct (perturbed_complex c dl)
                              (perturbed_complex d dl') f' g' h') /\
           valid_map dl' /\ map_degree dl' = -- &1 /\
           complex_member (map_source dl') = complex_member d /\
           complex_member (map_target dl') = complex_member d /\
           (!n x.
              x IN group_carrier (FST (complex_of c) n)
              ==> map_frag f' n x =
                  frag_sub (map_frag f n x)
                    (map_frag f n (map_frag dl (n + &1)
                       (map_frag (perturbation_sigma c h dl b) (n + &1)
                          (map_frag h n x))))) /\
           (!n x.
              x IN group_carrier (FST (complex_of d) n)
              ==> map_frag g' n x =
                  frag_sub (map_frag g n x)
                    (map_frag h (n - &1) (map_frag dl n
                       (map_frag (perturbation_sigma c h dl b) n
                          (map_frag g n x))))) /\
           (!n x.
              x IN group_carrier (FST (complex_of c) n)
              ==> map_frag h' n x =
                  frag_sub (map_frag h n x)
                    (map_frag h n (map_frag dl (n + &1)
                       (map_frag (perturbation_sigma c h dl b) (n + &1)
                          (map_frag h n x))))) /\
           (!n x.
              x IN group_carrier (FST (complex_of d) n)
              ==> map_frag dl' n x =
                  map_frag f (n - &1) (map_frag dl n
                    (map_frag (perturbation_sigma c h dl b) n
                       (map_frag g n x))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[basic_perturbation_lemma; reduction_top;
              perturbation_map] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  MATCH_MP_TAC VALID_BASIC_PERTURBATION_LEMMA_WITH_TOP THEN
  ASM_REWRITE_TAC[] THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[valid_reduction]
    (ASSUME `valid_reduction (Rdct c d f g h)`)) THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[valid_perturbation]
    (ASSUME `valid_perturbation (Rdct c d f g h) (Pert dl b)`)) THEN
  MP_TAC(SPECL [`c:chain_complex`; `dl:linear_map`]
    PERTURBED_COMPLEX_PARTS) THEN
  ASM_SIMP_TAC[]);;

(* Theorem "The other perturbation lemmas" (a) for abstract families of
   maps: a reduction f, g, h from (cc, dc) to (cd, dd), and a
   perturbation dl of the bottom with (dd + dl)^2 = 0, give a reduction
   with the same maps from (cc, dc + g dl f) to (cd, dd + dl): the new
   differential squares to 0, f and g are chain maps for the new
   differentials, and h is a homotopy for them *)
let EASY_PERTURBATION_ABSTRACT = prove
 (`!(dc:int->generator frag->generator frag) dd dl f g h dc' dd'
    (cc:int->generator frag->bool) (cd:int->generator frag->bool).
     (!n x y. dc n (frag_sub x y) = frag_sub (dc n x) (dc n y)) /\
     (!n x y. dd n (frag_sub x y) = frag_sub (dd n x) (dd n y)) /\
     (!n x y. dl n (frag_sub x y) = frag_sub (dl n x) (dl n y)) /\
     (!n x y. f n (frag_sub x y) = frag_sub (f n x) (f n y)) /\
     (!n x y. g n (frag_sub x y) = frag_sub (g n x) (g n y)) /\
     (!n x y. h n (frag_sub x y) = frag_sub (h n x) (h n y)) /\
     (!n. frag_0 IN cc n) /\
     (!n x y. x IN cc n /\ y IN cc n
              ==> frag_add x y IN cc n /\ frag_sub x y IN cc n) /\
     (!n x. x IN cc n ==> frag_neg x IN cc n) /\
     (!n. frag_0 IN cd n) /\
     (!n x y. x IN cd n /\ y IN cd n
              ==> frag_add x y IN cd n /\ frag_sub x y IN cd n) /\
     (!n x. x IN cd n ==> frag_neg x IN cd n) /\
     (!n x. x IN cc n ==> dc n x IN cc (n - &1)) /\
     (!n x. x IN cd n ==> dd n x IN cd (n - &1)) /\
     (!n x. x IN cd n ==> dl n x IN cd (n - &1)) /\
     (!n x. x IN cc n ==> f n x IN cd n) /\
     (!n x. x IN cd n ==> g n x IN cc n) /\
     (!n x. x IN cc n ==> h n x IN cc (n + &1)) /\
     (!n x. x IN cd n ==> f n (g n x) = x) /\
     (!n x. x IN cc n
            ==> frag_add (dc (n + &1) (h n x)) (h (n - &1) (dc n x)) =
                frag_sub x (g n (f n x))) /\
     (!n x. x IN cc n ==> f (n + &1) (h n x) = frag_0) /\
     (!n x. x IN cd n ==> h n (g n x) = frag_0) /\
     (!n x. x IN cc n ==> f (n - &1) (dc n x) = dd n (f n x)) /\
     (!n x. x IN cd n ==> g (n - &1) (dd n x) = dc n (g n x)) /\
     (!n x. x IN cc n ==> dc (n - &1) (dc n x) = frag_0) /\
     (!n x. x IN cd n ==> dd (n - &1) (dd n x) = frag_0) /\
     (!n x. x IN cd n ==> dd' (n - &1) (dd' n x) = frag_0) /\
     (!n x. x IN cc n
            ==> dc' n x = frag_add (dc n x) (g (n - &1) (dl n (f n x))))
     /\
     (!n x. x IN cd n ==> dd' n x = frag_add (dd n x) (dl n x))
     ==> (!n x. x IN cc n ==> dc' (n - &1) (dc' n x) = frag_0) /\
         (!n x. x IN cc n ==> f (n - &1) (dc' n x) = dd' n (f n x)) /\
         (!n x. x IN cd n ==> g (n - &1) (dd' n x) = dc' n (g n x)) /\
         (!n x. x IN cc n
                ==> frag_add (dc' (n + &1) (h n x))
                      (h (n - &1) (dc' n x)) =
                    frag_sub x (g n (f n x)))`,
  REPEAT GEN_TAC THEN
  LABEL_CONJUNCTS_TAC
   ["ldc"; "ldd"; "ldl"; "lf"; "lg"; "lh"; "c0"; "cadd"; "cneg";
    "d0"; "dadd"; "dneg"; "mdc"; "mdd"; "mdl"; "mf"; "mg"; "mh";
    "fg"; "red"; "fh"; "hg"; "fchain"; "gchain"; "ccc"; "ddd"; "nd2";
    "ddc"; "ddd'"] THEN
  LABELS_THEN ["ldc"; "ldd"; "ldl"; "lf"; "lg"; "lh"] (fun ths ->
    LABEL_TAC "linear" (end_itlist CONJ
      (ths @ map LINEAR_FAMILY_RULE ths))) THEN
  LABELS_THEN ["c0"; "cadd"; "cneg"; "d0"; "dadd"; "dneg"; "mdc"; "mdd";
               "mdl"; "mf"; "mg"; "mh"; "ddc"; "ddd'"]
   (fun ths -> LABEL_TAC "basic"
      (end_itlist CONJ (map INDEX_GEN_RULE ths))) THEN
  (* the oriented rules: d h = 1 - g f - h d, d g = g d, and from
     (d + dl)^2 = 0 on the bottom, d dl = - dl d - dl dl *)
  LABELS_THEN ["red"; "gchain"] (fun ths ->
    match ths with
      [red;gchain] ->
        LABEL_TAC "dho" (IMP_RULE (MATCH_MP (CONJUNCT1
          FRAG_EQ_MOVE)) red)
        THEN LABEL_TAC "dgo" (IMP_RULE SYM gchain)
    | _ -> failwith "rules") THEN
  SUBGOAL_THEN
   `!n x. x IN (cd:int->generator frag->bool) n
          ==> (dd:int->generator frag->generator frag) (n - &1)
                ((dl:int->generator frag->generator frag) n x) =
              frag_sub (frag_neg (dl (n - &1) (dd n x)))
                (dl (n - &1) (dl n x))`
  (LABEL_TAC "dao") THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(CONJUNCT2(CONJUNCT2 FRAG_EQ_MOVE)) THEN
    USE_THEN "nd2" (MP_TAC o SPECL [`n:int`; `x:generator frag`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [GSYM th]) THEN
    LABELS_THEN ["linear"; "basic"; "ddd"]
      (fun ths -> DEEP_SIMP_TAC(INDEX_RULES :: ASSUME
        `(x:generator frag) IN (cd:int->generator frag->bool) n` :: map
          INDEX_GEN_RULE ths)) THEN
    CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "hx")
  THENL
   [(* (d + g dl f)^2 = g (d dl + dl d + dl dl) f = 0 *)
    LABELS_THEN ["hx"; "linear"; "basic"; "ccc"; "dgo"; "fchain"; "fg";
                 "dao"]
      (fun ths -> DEEP_SIMP_TAC(INDEX_RULES :: map INDEX_GEN_RULE ths))
    THEN CONV_TAC FRAG_MODULE;
    (* f (d + g dl f) = (d + dl) f *)
    LABELS_THEN ["hx"; "linear"; "basic"; "fchain"; "fg"]
      (fun ths -> DEEP_SIMP_TAC(INDEX_RULES :: map INDEX_GEN_RULE ths))
    THEN CONV_TAC FRAG_MODULE;
    (* g (d + dl) = (d + g dl f) g *)
    LABELS_THEN ["hx"; "linear"; "basic"; "dgo"; "fg"]
      (fun ths -> DEEP_SIMP_TAC(INDEX_RULES :: map INDEX_GEN_RULE ths))
    THEN CONV_TAC FRAG_MODULE;
    (* (d + g dl f) h + h (d + g dl f) = d h + h d *)
    LABELS_THEN ["hx"; "linear"; "basic"; "dho"; "fh"; "hg"]
      (fun ths -> DEEP_SIMP_TAC(INDEX_RULES :: map INDEX_GEN_RULE ths))
    THEN CONV_TAC FRAG_MODULE]);;

(* the assembly of the easy perturbation lemma: maps f', g', h' with the
   meaning of f, g, h, and a perturbation tdl of the top that is g dl f
   on the carriers, form a valid reduction from the top perturbed by tdl
   to new_d (the bottom with the differential d + dl) *)
let EASY_PERTURBATION_ASSEMBLE = prove
 (`!c d f g h dl new_d tdl f' g' h'.
     valid_reduction (Rdct c d f g h) /\
     valid_map dl /\ map_degree dl = -- &1 /\
     complex_member (map_source dl) = complex_member d /\
     complex_member (map_target dl) = complex_member d /\
     valid_complex new_d /\ complex_member new_d = complex_member d /\
     (!n x. complex_member d n x
            ==> chain_of (differential new_d n x) =
                frag_add (chain_of (differential d n x))
                  (chain_of (apply_map_generator dl n x))) /\
     valid_map tdl /\ map_degree tdl = -- &1 /\
     complex_member (map_source tdl) = complex_member c /\
     complex_member (map_target tdl) = complex_member c /\
     (!n x. x IN group_carrier (FST (complex_of c) n)
            ==> map_frag tdl n x =
                map_frag g (n - &1) (map_frag dl n (map_frag f n x))) /\
     valid_map f' /\ map_source f' = perturbed_complex c tdl /\
     map_target f' = new_d /\ map_degree f' = &0 /\
     valid_map g' /\ map_source g' = new_d /\
     map_target g' = perturbed_complex c tdl /\ map_degree g' = &0 /\
     valid_map h' /\ map_source h' = perturbed_complex c tdl /\
     map_target h' = perturbed_complex c tdl /\ map_degree h' = &1 /\
     (!n. map_frag f' n = map_frag f n) /\
     (!n. map_frag g' n = map_frag g n) /\
     (!n. map_frag h' n = map_frag h n)
     ==> valid_reduction
           (Rdct (perturbed_complex c tdl) new_d f' g' h')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP REDUCTION_CARRIERS) THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[valid_reduction]
    (ASSUME `valid_reduction (Rdct c d f g h)`)) THEN
  MP_TAC(ISPEC `f:linear_map` CHAIN_MAP_CARRIER) THEN
  MP_TAC(ISPEC `g:linear_map` CHAIN_MAP_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(SPECL [`c:chain_complex`; `tdl:linear_map`]
    PERTURBED_COMPLEX_PARTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:chain_complex`; `perturbed_complex c tdl`;
    `tdl:linear_map`] PERTURBED_DIFFERENTIAL) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`d:chain_complex`; `new_d:chain_complex`;
    `dl:linear_map`] PERTURBED_DIFFERENTIAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `FST (complex_of (perturbed_complex c tdl)) =
                FST (complex_of c) /\
                FST (complex_of new_d) = FST (complex_of d)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC FST_COMPLEX_OF_MEMBER THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n x. x IN group_carrier (FST (complex_of d) n)
          ==> map_frag dl n x IN
              group_carrier (FST (complex_of d) (n - &1))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`dl:linear_map`; `d:chain_complex`;
      `d:chain_complex`]
      MAP_FRAG_CARRIER_ENDS) THEN
    ASM_SIMP_TAC[INT_ARITH `n + -- &1 = n - &1`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n x. x IN group_carrier (FST (complex_of d) n)
          ==> SND (complex_of new_d) (n - &1) (SND (complex_of
            new_d) n x) =
              frag_0`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`new_d:chain_complex`; `n:int`; `x:generator frag`]
      COMPLEX_DIFFERENTIAL_CARRIER) THEN
    REWRITE_TAC[ASSUME `FST (complex_of new_d) = FST (complex_of d)`;
      ASSUME `valid_complex new_d`;
      ASSUME `x IN group_carrier (FST (complex_of d) n)`] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`SND (complex_of c)`; `SND (complex_of d)`; `map_frag dl`;
    `map_frag f`; `map_frag g`; `map_frag h`;
    `SND (complex_of (perturbed_complex c tdl))`;
    `SND (complex_of new_d)`;
    `\n. group_carrier (FST (complex_of c) n)`;
    `\n. group_carrier (FST (complex_of d) n)`]
    EASY_PERTURBATION_ABSTRACT) THEN
  BETA_TAC THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM MATCH_ACCEPT_TAC;
           REWRITE_TAC[MAP_FRAG_LINEAR; COMPLEX_DIFFERENTIAL_SUB] THEN
           NO_TAC;
           SIMP_TAC[COMPLEX_CARRIER_CLOSED] THEN NO_TAC;
           ASM_SIMP_TAC[] THEN NO_TAC];
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[valid_reduction] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC VALID_PERTURBED_COMPLEX THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC VALID_CHAIN_MAP_FROM_CARRIERS THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC VALID_CHAIN_MAP_FROM_CARRIERS THEN
      ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Theorem "The other perturbation lemmas".                                  *)
(* ------------------------------------------------------------------------- *)

(* (a) the easy perturbation lemma with the perturbed bottom given: a
   valid reduction from the top perturbed by g dl f to new_d, with the
   same f, g, h; no bound is needed *)
let VALID_EASY_PERTURBATION_LEMMA_WITH_BOTTOM = prove
 (`!c d f g h dl b new_d tb.
     valid_reduction (Rdct c d f g h) /\
     valid_map dl /\ map_degree dl = -- &1 /\
     complex_member (map_source dl) = complex_member d /\
     complex_member (map_target dl) = complex_member d /\
     valid_complex new_d /\ complex_member new_d = complex_member d /\
     (!n x. complex_member d n x
            ==> chain_of (differential new_d n x) =
                frag_add (chain_of (differential d n x))
                  (chain_of (apply_map_generator dl n x)))
     ==> ?f' g' h' tdl.
           easy_perturbation_lemma_with_bottom (Rdct c d f g h)
             (Pert dl b)
             new_d tb =
           (Rdct (perturbed_complex c tdl) new_d f' g' h',
             Pert tdl tb) /\
           valid_reduction (Rdct (perturbed_complex c tdl) new_d
             f' g' h') /\
           valid_map tdl /\ map_degree tdl = -- &1 /\
           complex_member (map_source tdl) = complex_member c /\
           complex_member (map_target tdl) = complex_member c /\
           (!n x.
              x IN group_carrier (FST (complex_of c) n)
              ==> map_frag tdl n x =
                  map_frag g (n - &1) (map_frag dl n (map_frag
                    f n x))) /\
           (!n. map_frag f' n = map_frag f n) /\
           (!n. map_frag g' n = map_frag g n) /\
           (!n. map_frag h' n = map_frag h n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[valid_reduction; valid_chain_map]
    (ASSUME `valid_reduction (Rdct c d f g h)`)) THEN
  REWRITE_TAC[easy_perturbation_lemma_with_bottom] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  REWRITE_TAC[UNWIND_THM1; UNWIND_THM2; EXISTS_UNIQUE_REFL; SELECT_REFL;
              EXISTS_REFL; injectivity "reduction";
              injectivity "perturbation"] THEN
  COND_CASES_TAC THENL
   [(* the perturbation is zero: everything is retargeted *)
    MAP_EVERY EXISTS_TAC
     [`retarget_map f c new_d`; `retarget_map g new_d c`;
      `h:linear_map`; `zero_map c c (-- &1)`] THEN
    MP_TAC(ISPECL [`f:linear_map`; `c:chain_complex`;
      `new_d:chain_complex`] VALID_RETARGET_MAP) THEN
    MP_TAC(ISPECL [`g:linear_map`; `new_d:chain_complex`;
      `c:chain_complex`] VALID_RETARGET_MAP) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
    REWRITE_TAC[perturbed_complex; ZERO_MAP_PARTS; map_is_zero;
                zero_map] THEN
    REWRITE_TAC[GSYM zero_map] THEN
    ASM_SIMP_TAC[VALID_ZERO_MAP; MAP_FRAG_IS_ZERO; ZERO_MAP_PARTS;
                 MAP_FRAG_LINEAR] THEN
    MP_TAC(SPECL [`c:chain_complex`; `d:chain_complex`; `f:linear_map`;
      `g:linear_map`; `h:linear_map`; `dl:linear_map`;
      `new_d:chain_complex`; `zero_map c c (-- &1)`;
      `retarget_map f c new_d`; `retarget_map g new_d c`;
      `h:linear_map`] EASY_PERTURBATION_ASSEMBLE) THEN
    REWRITE_TAC[perturbed_complex; ZERO_MAP_PARTS; map_is_zero;
                zero_map] THEN
    REWRITE_TAC[GSYM zero_map] THEN
    ASM_SIMP_TAC[VALID_ZERO_MAP; MAP_FRAG_IS_ZERO; ZERO_MAP_PARTS;
                 MAP_FRAG_LINEAR];
    ALL_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  W(fun (_,w) ->
    let body = snd(strip_exists w) in
    let pr = lhs(hd(conjuncts body)) in
    let r,p = dest_pair pr in
    let args = snd(strip_comb r) in
    MAP_EVERY EXISTS_TAC [el 2 args; el 3 args; el 4 args;
                          hd(snd(strip_comb p))]) THEN
  REWRITE_TAC[PERTURBED_COMPLEX_RETARGET] THEN
  ABBREV_TAC `td = compose_maps_memoized g (compose_maps dl f)` THEN
  ABBREV_TAC `nc = perturbed_complex c td` THEN
  SUBGOAL_THEN `complex_member nc = complex_member c` ASSUME_TAC THENL
   [EXPAND_TAC "nc" THEN REWRITE_TAC[PERTURBED_COMPLEX_PARTS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`dl:linear_map`; `f:linear_map`]
    VALID_COMPOSE_MAPS) THEN
  ASM_REWRITE_TAC[MAP_DEGREE_ARITH] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`g:linear_map`; `compose_maps dl f`]
    VALID_COMPOSE_MAPS_MEMOIZED) THEN
  ASM_REWRITE_TAC[MAP_DEGREE_ARITH] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`td:linear_map`; `nc:chain_complex`;
    `nc:chain_complex`] VALID_RETARGET_MAP) THEN
  MP_TAC(ISPECL [`f:linear_map`; `nc:chain_complex`;
    `new_d:chain_complex`] VALID_RETARGET_MAP) THEN
  MP_TAC(ISPECL [`g:linear_map`; `new_d:chain_complex`;
    `nc:chain_complex`] VALID_RETARGET_MAP) THEN
  MP_TAC(ISPECL [`h:linear_map`; `nc:chain_complex`;
    `nc:chain_complex`] VALID_RETARGET_MAP) THEN
  ASM_REWRITE_TAC[MAP_DEGREE_ARITH] THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(SPECL [`c:chain_complex`; `d:chain_complex`; `f:linear_map`;
    `g:linear_map`; `h:linear_map`; `dl:linear_map`;
    `new_d:chain_complex`; `retarget_map td nc nc`;
    `retarget_map f nc new_d`; `retarget_map g new_d nc`;
    `retarget_map h nc nc`] EASY_PERTURBATION_ASSEMBLE) THEN
  ASM_SIMP_TAC[PERTURBED_COMPLEX_RETARGET]);;

(* (a) the easy perturbation lemma *)
let VALID_EASY_PERTURBATION_LEMMA = prove
 (`!c d f g h dl b tb.
     valid_reduction (Rdct c d f g h) /\
     valid_map dl /\ map_degree dl = -- &1 /\
     complex_member (map_source dl) = complex_member d /\
     complex_member (map_target dl) = complex_member d /\
     valid_complex (perturbed_complex d dl)
     ==> ?f' g' h' tdl.
           easy_perturbation_lemma (Rdct c d f g h) (Pert dl b) tb =
           (Rdct (perturbed_complex c tdl) (perturbed_complex d dl)
              f' g' h',Pert tdl tb) /\
           valid_reduction (Rdct (perturbed_complex c tdl)
                              (perturbed_complex d dl) f' g' h') /\
           valid_map tdl /\ map_degree tdl = -- &1 /\
           complex_member (map_source tdl) = complex_member c /\
           complex_member (map_target tdl) = complex_member c /\
           (!n x.
              x IN group_carrier (FST (complex_of c) n)
              ==> map_frag tdl n x =
                  map_frag g (n - &1) (map_frag dl n (map_frag
                    f n x))) /\
           (!n. map_frag f' n = map_frag f n) /\
           (!n. map_frag g' n = map_frag g n) /\
           (!n. map_frag h' n = map_frag h n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[easy_perturbation_lemma; reduction_bottom;
              perturbation_map] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  MATCH_MP_TAC VALID_EASY_PERTURBATION_LEMMA_WITH_BOTTOM THEN
  ASM_REWRITE_TAC[] THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[valid_reduction]
    (ASSUME `valid_reduction (Rdct c d f g h)`)) THEN
  MP_TAC(SPECL [`d:chain_complex`; `dl:linear_map`]
    PERTURBED_COMPLEX_PARTS) THEN
  ASM_SIMP_TAC[]);;

(* the special perturbation lemmas, by Lemma "Extensional validity" on
   the reduction of the basic perturbation lemma: when the perturbation
   f dl sigma g of the bottom is 0 on the carriers, maps f1, g1, h1 from
   new_c to d with the meaning of the new maps of the basic perturbation
   lemma form a valid reduction *)
let SPECIAL_PERTURBATION_EXTENSIONAL = prove
 (`!c d f g h dl b new_c f1 g1 h1.
     valid_reduction (Rdct c d f g h) /\
     valid_perturbation (Rdct c d f g h) (Pert dl b) /\
     valid_complex new_c /\ complex_member new_c = complex_member c /\
     (!n x. complex_member c n x
            ==> chain_of (differential new_c n x) =
                frag_add (chain_of (differential c n x))
                  (chain_of (apply_map_generator dl n x))) /\
     (!n x. x IN group_carrier (FST (complex_of d) n)
            ==> map_frag f (n - &1) (map_frag dl n
                  (map_frag (perturbation_sigma c h dl b) n
                     (map_frag g n x))) = frag_0) /\
     valid_map f1 /\ map_source f1 = new_c /\ map_target f1 = d /\
     map_degree f1 = &0 /\
     valid_map g1 /\ map_source g1 = d /\ map_target g1 = new_c /\
     map_degree g1 = &0 /\
     valid_map h1 /\ map_source h1 = new_c /\ map_target h1 = new_c /\
     map_degree h1 = &1 /\
     (!n x.
        x IN group_carrier (FST (complex_of c) n)
        ==> map_frag f1 n x =
            frag_sub (map_frag f n x)
              (map_frag f n (map_frag dl (n + &1)
                 (map_frag (perturbation_sigma c h dl b) (n + &1)
                    (map_frag h n x))))) /\
     (!n x.
        x IN group_carrier (FST (complex_of d) n)
        ==> map_frag g1 n x =
            frag_sub (map_frag g n x)
              (map_frag h (n - &1) (map_frag dl n
                 (map_frag (perturbation_sigma c h dl b) n
                    (map_frag g n x))))) /\
     (!n x.
        x IN group_carrier (FST (complex_of c) n)
        ==> map_frag h1 n x =
            frag_sub (map_frag h n x)
              (map_frag h n (map_frag dl (n + &1)
                 (map_frag (perturbation_sigma c h dl b) (n + &1)
                    (map_frag h n x)))))
     ==> valid_reduction (Rdct new_c d f1 g1 h1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:chain_complex`; `d:chain_complex`; `f:linear_map`;
    `g:linear_map`; `h:linear_map`; `dl:linear_map`;
    `b:int->generator->int`; `new_c:chain_complex`;
    `b:int->generator->int`]
    VALID_BASIC_PERTURBATION_LEMMA_WITH_TOP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[valid_reduction]
    (ASSUME `valid_reduction (Rdct c d f g h)`)) THEN
  SUBGOAL_THEN
   `!n x. x IN group_carrier (FST (complex_of d) n)
          ==> map_frag dl' n x = frag_0`
  (LABEL_TAC "dl'0") THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`d:chain_complex`; `dl':linear_map`]
    PERTURBED_COMPLEX_PARTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `FST (complex_of new_c) = FST (complex_of c) /\
    FST (complex_of (perturbed_complex d dl')) = FST (complex_of d)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC FST_COMPLEX_OF_MEMBER THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC VALID_REDUCTION_EXTENSIONAL THEN
  MAP_EVERY EXISTS_TAC [`new_c:chain_complex`;
    `perturbed_complex d dl'`;
    `f':linear_map`; `g':linear_map`; `h':linear_map`] THEN
  ASM_SIMP_TAC[] THEN
  (* the bottom d has the differential of d + dl', as dl' is 0 *)
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `map_frag dl' n (frag_of x) = frag_0` MP_TAC THENL
   [USE_THEN "dl'0" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM; FRAG_SUPPORT_OF;
                    SING_SUBSET];
    REWRITE_TAC[map_frag; FRAG_EXTEND_OF] THEN
    DISCH_THEN SUBST1_TAC THEN CONV_TAC FRAG_MODULE]);;

(* Phi = 1 - h dl Phi on the carriers of the top, also with the degree
   written as n + 1 *)
let PERTURBATION_SIGMA_FIXPOINT = prove
 (`!c d f g h dl b.
     valid_reduction (Rdct c d f g h) /\
     valid_perturbation (Rdct c d f g h) (Pert dl b)
     ==> (!n x.
            x IN group_carrier (FST (complex_of c) n)
            ==> map_frag (perturbation_sigma c h dl b) n x =
                frag_sub x (map_frag h (n - &1) (map_frag dl n
                  (map_frag (perturbation_sigma c h dl b) n x)))) /\
         (!n x.
            x IN group_carrier (FST (complex_of c) (n + &1))
            ==> map_frag (perturbation_sigma c h dl b) (n + &1) x =
                frag_sub x (map_frag h n (map_frag dl (n + &1)
                  (map_frag (perturbation_sigma c h dl b) (n + &1)
                     x))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC(CONJUNCT1 FRAG_EQ_MOVE) THEN
    MP_TAC(SPECL [`c:chain_complex`; `d:chain_complex`; `f:linear_map`;
      `g:linear_map`; `h:linear_map`; `dl:linear_map`;
      `b:int->generator->int`; `n:int`; `x:generator frag`]
      PERTURBATION_SIGMA_INVERSE) THEN
    ASM_SIMP_TAC[];
    DISCH_THEN(fun th -> REPEAT STRIP_TAC THEN
      MP_TAC(SPECL [`n + &1`; `x:generator frag`] th)) THEN
    ASM_REWRITE_TAC[INDEX_RULES]]);;

(* (b) the special perturbation lemma: when dl g = 0, a valid reduction
   from new_c to the same bottom *)
let VALID_SPECIAL_PERTURBATION_LEMMA = prove
 (`!c d f g h dl b new_c.
     valid_reduction (Rdct c d f g h) /\
     valid_perturbation (Rdct c d f g h) (Pert dl b) /\
     valid_complex new_c /\ complex_member new_c = complex_member c /\
     (!n x. complex_member c n x
            ==> chain_of (differential new_c n x) =
                frag_add (chain_of (differential c n x))
                  (chain_of (apply_map_generator dl n x))) /\
     (!n x. x IN group_carrier (FST (complex_of d) n)
            ==> map_frag dl n (map_frag g n x) = frag_0)
     ==> valid_reduction
           (special_perturbation_lemma (Rdct c d f g h) (Pert dl
             b) new_c) /\
         reduction_top
           (special_perturbation_lemma (Rdct c d f g h) (Pert dl
             b) new_c) =
         new_c /\
         reduction_bottom
           (special_perturbation_lemma (Rdct c d f g h) (Pert dl
             b) new_c) =
         d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  STRIP_ASSUME_TAC(MATCH_MP REDUCTION_CARRIERS
    (ASSUME `valid_reduction (Rdct c d f g h)`)) THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[valid_reduction; valid_chain_map]
    (ASSUME `valid_reduction (Rdct c d f g h)`)) THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[valid_perturbation]
    (ASSUME `valid_perturbation (Rdct c d f g h) (Pert dl b)`)) THEN
  MP_TAC(SPECL [`c:chain_complex`; `d:chain_complex`; `f:linear_map`;
    `g:linear_map`; `h:linear_map`; `dl:linear_map`;
    `b:int->generator->int`] VALID_PERTURBATION_SIGMA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:chain_complex`; `d:chain_complex`; `f:linear_map`;
    `g:linear_map`; `h:linear_map`; `dl:linear_map`;
    `b:int->generator->int`] PERTURBATION_CARRIERS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* dl g = 0 gives Phi g = g *)
  SUBGOAL_THEN
   `!n x. x IN group_carrier (FST (complex_of d) n)
          ==> map_frag (perturbation_sigma c h dl b) n
            (map_frag g n x) =
              map_frag g n x`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`c:chain_complex`; `d:chain_complex`; `f:linear_map`;
      `g:linear_map`; `h:linear_map`; `dl:linear_map`;
      `b:int->generator->int`; `n:int`; `map_frag g n x`]
      PERTURBATION_SIGMA_INVERSE) THEN
    ASM_SIMP_TAC[MAP_FRAG_LINEAR;
                 FRAG_MODULE `frag_add x frag_0:generator frag = x`];
    ALL_TAC] THEN
  REWRITE_TAC[special_perturbation_lemma] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  REWRITE_TAC[UNWIND_THM1; UNWIND_THM2; EXISTS_UNIQUE_REFL; SELECT_REFL;
              EXISTS_REFL; injectivity "reduction";
              injectivity "perturbation"] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[GSYM perturbation_sigma] THEN
  COND_CASES_TAC THEN REWRITE_TAC[reduction_top; reduction_bottom] THEN
  MATCH_MP_TAC SPECIAL_PERTURBATION_EXTENSIONAL THEN
  MAP_EVERY EXISTS_TAC [`c:chain_complex`; `f:linear_map`;
    `g:linear_map`; `h:linear_map`; `dl:linear_map`;
    `b:int->generator->int`] THEN
  ASM_SIMP_TAC[MAP_FRAG_LINEAR;
               FRAG_MODULE `frag_sub x frag_0:generator frag = x`] THEN
  MP_TAC(SPECL [`c:chain_complex`; `d:chain_complex`; `f:linear_map`;
    `g:linear_map`; `h:linear_map`; `dl:linear_map`;
    `b:int->generator->int`] PERTURBATION_SIGMA_FIXPOINT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "fix") THEN
  MP_TAC(ISPECL [`perturbation_sigma c h dl b`; `h:linear_map`]
    VALID_COMPOSE_MAPS_MEMOIZED) THEN
  MP_TAC(ISPECL [`perturbation_sigma c h dl b`; `g:linear_map`]
    VALID_COMPOSE_MAPS_MEMOIZED) THEN
  ASM_REWRITE_TAC[MAP_DEGREE_ARITH] THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`c:chain_complex`; `d:chain_complex`; `f:linear_map`;
    `g:linear_map`; `h:linear_map`; `dl:linear_map`;
    `b:int->generator->int`; `new_c:chain_complex`; `d:chain_complex`]
    BASIC_PERTURBATION_NEW_F) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY (fun (m,s,t) -> MP_TAC(ISPECL [m;s;t] VALID_RETARGET_MAP))
   [`f:linear_map`,`new_c:chain_complex`,`d:chain_complex`;
    `g:linear_map`,`d:chain_complex`,`new_c:chain_complex`;
    `h:linear_map`,`new_c:chain_complex`,`new_c:chain_complex`;
    `compose_maps_memoized (perturbation_sigma c h dl b) g`,
    `d:chain_complex`,`new_c:chain_complex`;
    `compose_maps_memoized (perturbation_sigma c h dl b) h`,
    `new_c:chain_complex`,`new_c:chain_complex`] THEN
  ASM_REWRITE_TAC[MAP_DEGREE_ARITH] THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[MAP_FRAG_IS_ZERO; MAP_FRAG_LINEAR;
               FRAG_MODULE `frag_sub x frag_0:generator frag = x`] THEN
  REWRITE_TAC[map_on_generators; map_source; map_target;
              map_degree] THEN
  REPEAT STRIP_TAC THEN USE_THEN "fix" (fun th ->
    FIRST (map MATCH_MP_TAC (CONJUNCTS th))) THEN
  ASM_SIMP_TAC[]);;

(* (c) the second special perturbation lemma: when f dl = 0, a valid
   reduction from new_c to the same bottom *)
let VALID_SPECIAL_PERTURBATION_LEMMA_2 = prove
 (`!c d f g h dl b new_c.
     valid_reduction (Rdct c d f g h) /\
     valid_perturbation (Rdct c d f g h) (Pert dl b) /\
     valid_complex new_c /\ complex_member new_c = complex_member c /\
     (!n x. complex_member c n x
            ==> chain_of (differential new_c n x) =
                frag_add (chain_of (differential c n x))
                  (chain_of (apply_map_generator dl n x))) /\
     (!n x. x IN group_carrier (FST (complex_of c) n)
            ==> map_frag f (n - &1) (map_frag dl n x) = frag_0)
     ==> valid_reduction
           (special_perturbation_lemma_2 (Rdct c d f g h) (Pert dl b)
              new_c) /\
         reduction_top
           (special_perturbation_lemma_2 (Rdct c d f g h) (Pert dl b)
              new_c) = new_c /\
         reduction_bottom
           (special_perturbation_lemma_2 (Rdct c d f g h) (Pert dl b)
              new_c) = d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  STRIP_ASSUME_TAC(MATCH_MP REDUCTION_CARRIERS
    (ASSUME `valid_reduction (Rdct c d f g h)`)) THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[valid_reduction; valid_chain_map]
    (ASSUME `valid_reduction (Rdct c d f g h)`)) THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[valid_perturbation]
    (ASSUME `valid_perturbation (Rdct c d f g h) (Pert dl b)`)) THEN
  MP_TAC(SPECL [`c:chain_complex`; `d:chain_complex`; `f:linear_map`;
    `g:linear_map`; `h:linear_map`; `dl:linear_map`;
    `b:int->generator->int`] VALID_PERTURBATION_SIGMA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:chain_complex`; `d:chain_complex`; `f:linear_map`;
    `g:linear_map`; `h:linear_map`; `dl:linear_map`;
    `b:int->generator->int`] PERTURBATION_CARRIERS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* f dl = 0, also with the degree written as n + 1 *)
  SUBGOAL_THEN
   `!n x. x IN group_carrier (FST (complex_of c) (n + &1))
          ==> map_frag f n (map_frag dl (n + &1) x) = frag_0`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPECL [`n + &1`;
      `x:generator frag`] o check (fun th ->
        can (find_term ((=) `frag_0:generator frag`)) (concl th) &&
        can (find_term ((=) `dl:linear_map`)) (concl th) &&
        can (find_term ((=) `f:linear_map`)) (concl th))) THEN
    ASM_REWRITE_TAC[INDEX_RULES];
    ALL_TAC] THEN
  REWRITE_TAC[special_perturbation_lemma_2] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  REWRITE_TAC[UNWIND_THM1; UNWIND_THM2; EXISTS_UNIQUE_REFL; SELECT_REFL;
              EXISTS_REFL; injectivity "reduction";
              injectivity "perturbation"] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[GSYM perturbation_sigma] THEN
  COND_CASES_TAC THEN REWRITE_TAC[reduction_top; reduction_bottom] THEN
  MATCH_MP_TAC SPECIAL_PERTURBATION_EXTENSIONAL THEN
  MAP_EVERY EXISTS_TAC [`c:chain_complex`; `f:linear_map`;
    `g:linear_map`; `h:linear_map`; `dl:linear_map`;
    `b:int->generator->int`] THEN
  ASM_SIMP_TAC[MAP_FRAG_LINEAR;
               FRAG_MODULE `frag_sub x frag_0:generator frag = x`] THEN
  MP_TAC(SPECL [`c:chain_complex`; `d:chain_complex`; `f:linear_map`;
    `g:linear_map`; `h:linear_map`; `dl:linear_map`;
    `b:int->generator->int`] PERTURBATION_SIGMA_FIXPOINT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "fix") THEN
  MP_TAC(ISPECL [`perturbation_sigma c h dl b`; `h:linear_map`]
    VALID_COMPOSE_MAPS_MEMOIZED) THEN
  MP_TAC(ISPECL [`perturbation_sigma c h dl b`; `g:linear_map`]
    VALID_COMPOSE_MAPS_MEMOIZED) THEN
  ASM_REWRITE_TAC[MAP_DEGREE_ARITH] THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`c:chain_complex`; `d:chain_complex`; `f:linear_map`;
    `g:linear_map`; `h:linear_map`; `dl:linear_map`;
    `b:int->generator->int`; `new_c:chain_complex`; `d:chain_complex`]
    BASIC_PERTURBATION_NEW_F) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY (fun (m,s,t) -> MP_TAC(ISPECL [m;s;t] VALID_RETARGET_MAP))
   [`f:linear_map`,`new_c:chain_complex`,`d:chain_complex`;
    `g:linear_map`,`d:chain_complex`,`new_c:chain_complex`;
    `h:linear_map`,`new_c:chain_complex`,`new_c:chain_complex`;
    `compose_maps_memoized (perturbation_sigma c h dl b) g`,
    `d:chain_complex`,`new_c:chain_complex`;
    `compose_maps_memoized (perturbation_sigma c h dl b) h`,
    `new_c:chain_complex`,`new_c:chain_complex`] THEN
  ASM_REWRITE_TAC[MAP_DEGREE_ARITH] THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[MAP_FRAG_IS_ZERO; MAP_FRAG_LINEAR;
               FRAG_MODULE `frag_sub x frag_0:generator frag = x`] THEN
  REWRITE_TAC[map_on_generators; map_source; map_target;
              map_degree] THEN
  REPEAT STRIP_TAC THEN USE_THEN "fix" (fun th ->
    FIRST (map MATCH_MP_TAC (CONJUNCTS th))) THEN
  ASM_SIMP_TAC[]);;

(* iterations of two maps that agree on a set, which the first maps into
   itself, agree on that set *)
let ITER_AGREE_ON = prove
 (`!(u:A->A) v s y.
     (!z. z IN s ==> u z = v z /\ u z IN s) /\ y IN s
     ==> !k. ITER k u y = ITER k v y /\ ITER k u y IN s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[ITER] THEN ASM_MESON_TAC[]);;

(* the right bound of perturb_equivalence_with_left, for the perturbation
   tdl of the top that the easy lemma makes, as a valid perturbation of
   the right reduction: tdl agrees with g dl f on chains, and the top
   with tdl is valid *)
let EASY_TOP_PERTURBATION = prove
 (`!c f g e f2 g2 h2 dl tdl tb.
     valid_reduction (Rdct c e f2 g2 h2) /\
     valid_map tdl /\ map_degree tdl = -- &1 /\
     complex_member (map_source tdl) = complex_member c /\
     complex_member (map_target tdl) = complex_member c /\
     valid_complex (perturbed_complex c tdl) /\
     (!n x.
        x IN group_carrier (FST (complex_of c) n)
        ==> map_frag tdl n x =
            map_frag g (n - &1) (map_frag dl n (map_frag f n x))) /\
     (!n x. complex_member c n x
            ==> &0 <= tb n x /\
                ITER (num_of_int (tb n x))
                  (\y. map_frag h2 (n - &1)
                         (map_frag g (n - &1)
                            (map_frag dl n (map_frag f n y))))
                  (frag_of x) = frag_0)
     ==> valid_perturbation (Rdct c e f2 g2 h2) (Pert tdl tb)`,
  REPEAT GEN_TAC THEN
    REWRITE_TAC[valid_perturbation; valid_reduction] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`n:int`; `x:generator`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
    [`\y. map_frag h2 (n - &1) (map_frag tdl n y)`;
     `\y. map_frag h2 (n - &1)
            (map_frag g (n - &1) (map_frag dl n (map_frag f n y)))`;
     `group_carrier (FST (complex_of c) n)`; `frag_of x:generator frag`]
    ITER_AGREE_ON) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM;
      FRAG_SUPPORT_OF] THEN
    ASM SET_TAC[]] THEN
  X_GEN_TAC `z:generator frag` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`tdl:linear_map`; `c:chain_complex`; `c:chain_complex`;
    `n:int`; `z:generator frag`] MAP_FRAG_CARRIER_ENDS) THEN
  ASM_REWRITE_TAC[INT_ARITH `n + -- &1:int = n - &1`] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`h2:linear_map`; `c:chain_complex`; `c:chain_complex`;
    `n - &1`; `map_frag tdl n z`] MAP_FRAG_CARRIER_ENDS) THEN
  ASM_SIMP_TAC[INT_ARITH `n - &1 + &1:int = n`]);;

(* (d) a perturbation of the left bottom of a valid equivalence, with the
   perturbed left complex given, gives a valid equivalence, when the
   bound tb of the top bounds the series of h G dl F there, for the
   homotopy h of the right reduction and the maps F, G of the left one:
   the left complex is the given one, and the right complex is the right
   complex of e, perturbed *)
let VALID_PERTURB_EQUIVALENCE_WITH_LEFT = prove
 (`!e dl b new_left tb rb.
     valid_equivalence e /\
     valid_map dl /\ map_degree dl = -- &1 /\
     complex_member (map_source dl) =
     complex_member (equivalence_left e) /\
     complex_member (map_target dl) =
     complex_member (equivalence_left e) /\
     valid_complex new_left /\
     complex_member new_left = complex_member (equivalence_left e) /\
     (!n x. complex_member (equivalence_left e) n x
            ==> chain_of (differential new_left n x) =
                frag_add (chain_of (differential
                  (equivalence_left e) n x))
                  (chain_of (apply_map_generator dl n x))) /\
     (!n x. complex_member (equivalence_top e) n x
            ==> &0 <= tb n x /\
                ITER (num_of_int (tb n x))
                  (\y. map_frag (reduction_h (right_reduction e))
                         (n - &1)
                         (map_frag (reduction_g (left_reduction e))
                            (n - &1)
                            (map_frag dl n
                               (map_frag (reduction_f
                                 (left_reduction e))
                                  n y))))
                  (frag_of x) = frag_0)
     ==> valid_equivalence
           (perturb_equivalence_with_left e (Pert dl b) new_left tb rb)
             /\
         equivalence_left
           (perturb_equivalence_with_left e (Pert dl b)
             new_left tb rb) =
         new_left /\
         ?dl'. equivalence_right
                 (perturb_equivalence_with_left e (Pert dl b)
                    new_left tb rb) =
               perturbed_complex (equivalence_right e) dl' /\
               valid_map dl' /\ map_degree dl' = -- &1 /\
               complex_member (map_source dl') =
               complex_member (equivalence_right e) /\
               complex_member (map_target dl') =
               complex_member (equivalence_right e)`,
  GEN_TAC THEN
  X_CHOOSE_THEN `l:reduction` (X_CHOOSE_THEN `r:reduction` SUBST1_TAC)
    (ISPEC `e:equivalence` (cases "equivalence")) THEN
  MAP_EVERY (fun (t,vs) ->
    X_CHOOSE_THEN (el 0 vs) (X_CHOOSE_THEN (el 1 vs) (X_CHOOSE_THEN
      (el 2 vs) (X_CHOOSE_THEN (el 3 vs) (X_CHOOSE_THEN (el 4 vs)
        SUBST1_TAC)))) (ISPEC t (cases "reduction")))
   [`l:reduction`, [`c:chain_complex`; `d:chain_complex`;
     `f:linear_map`;
                    `g:linear_map`; `h:linear_map`];
    `r:reduction`, [`c':chain_complex`; `e:chain_complex`;
                    `f2:linear_map`; `g2:linear_map`;
                      `h2:linear_map`]] THEN
  REWRITE_TAC[valid_equivalence; equivalence_left; equivalence_right;
              equivalence_top; reduction_top; reduction_bottom;
              reduction_f; reduction_g; reduction_h; left_reduction;
              right_reduction] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o
    check (fun th -> concl th = `c:chain_complex = c'`)) THEN
  MP_TAC(SPECL [`c:chain_complex`; `d:chain_complex`; `f:linear_map`;
    `g:linear_map`; `h:linear_map`; `dl:linear_map`;
    `b:int->generator->int`; `new_left:chain_complex`;
    `tb:int->generator->int`]
    VALID_EASY_PERTURBATION_LEMMA_WITH_BOTTOM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f':linear_map` (X_CHOOSE_THEN
    `g':linear_map`
    (X_CHOOSE_THEN `h':linear_map` (X_CHOOSE_THEN `tdl:linear_map`
      STRIP_ASSUME_TAC)))) THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[valid_reduction]
    (ASSUME `valid_reduction (Rdct c d f g h)`)) THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[valid_reduction]
    (ASSUME `valid_reduction
               (Rdct (perturbed_complex c tdl) new_left f' g'
                 h')`)) THEN
  SUBGOAL_THEN `valid_perturbation (Rdct c e f2 g2 h2) (Pert tdl tb)`
    ASSUME_TAC THENL
   [MATCH_MP_TAC EASY_TOP_PERTURBATION THEN
    MAP_EVERY EXISTS_TAC [`f:linear_map`; `g:linear_map`;
      `dl:linear_map`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[perturb_equivalence_with_left] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  REWRITE_TAC[UNWIND_THM1; UNWIND_THM2; EXISTS_UNIQUE_REFL; SELECT_REFL;
              EXISTS_REFL; injectivity "equivalence"] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ASM_REWRITE_TAC[reduction_top; valid_equivalence; equivalence_left;
                  equivalence_right; reduction_bottom] THEN
  MP_TAC(SPECL [`c:chain_complex`; `tdl:linear_map`]
    PERTURBED_COMPLEX_PARTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "parts")) THEN
  MP_TAC(SPECL [`c:chain_complex`; `e:chain_complex`; `f2:linear_map`;
    `g2:linear_map`; `h2:linear_map`; `tdl:linear_map`;
    `tb:int->generator->int`; `perturbed_complex c tdl`;
    `rb:int->generator->int`]
    VALID_BASIC_PERTURBATION_LEMMA_WITH_TOP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "parts" (fun th -> MESON_TAC[th]);
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f3:linear_map` (X_CHOOSE_THEN
    `g3:linear_map`
    (X_CHOOSE_THEN `h3:linear_map` (X_CHOOSE_THEN `dl3:linear_map`
      STRIP_ASSUME_TAC)))) THEN
  ASM_REWRITE_TAC[reduction_top; reduction_bottom] THEN
  EXISTS_TAC `dl3:linear_map` THEN ASM_REWRITE_TAC[]);;

(* (d) a perturbation of the left bottom of a valid equivalence gives a
   valid equivalence, under the same bound as for the one above: the left
   complex is the perturbed one, and the right complex is the right
   complex of e, perturbed *)
let VALID_PERTURB_EQUIVALENCE = prove
 (`!e dl b tb rb.
     valid_equivalence e /\
     valid_map dl /\ map_degree dl = -- &1 /\
     complex_member (map_source dl) =
     complex_member (equivalence_left e) /\
     complex_member (map_target dl) =
     complex_member (equivalence_left e) /\
     valid_complex (perturbed_complex (equivalence_left e) dl) /\
     (!n x. complex_member (equivalence_top e) n x
            ==> &0 <= tb n x /\
                ITER (num_of_int (tb n x))
                  (\y. map_frag (reduction_h (right_reduction e))
                         (n - &1)
                         (map_frag (reduction_g (left_reduction e))
                            (n - &1)
                            (map_frag dl n
                               (map_frag (reduction_f
                                 (left_reduction e))
                                  n y))))
                  (frag_of x) = frag_0)
     ==> valid_equivalence (perturb_equivalence e (Pert dl b) tb rb) /\
         equivalence_left (perturb_equivalence e (Pert dl b) tb rb) =
         perturbed_complex (equivalence_left e) dl /\
         ?dl'. equivalence_right (perturb_equivalence e (Pert dl
           b) tb rb) =
               perturbed_complex (equivalence_right e) dl' /\
               valid_map dl' /\ map_degree dl' = -- &1 /\
               complex_member (map_source dl') =
               complex_member (equivalence_right e) /\
               complex_member (map_target dl') =
               complex_member (equivalence_right e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[perturb_equivalence; perturbation_map] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  MATCH_MP_TAC VALID_PERTURB_EQUIVALENCE_WITH_LEFT THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `valid_complex (equivalence_left e)` ASSUME_TAC THENL
   [X_CHOOSE_THEN `l:reduction` (X_CHOOSE_THEN `r:reduction`
     SUBST_ALL_TAC)
      (ISPEC `e:equivalence` (cases "equivalence")) THEN
    X_CHOOSE_THEN `c:chain_complex` (X_CHOOSE_THEN `d:chain_complex`
      (X_CHOOSE_THEN `f:linear_map` (X_CHOOSE_THEN `g:linear_map`
        (X_CHOOSE_THEN `h:linear_map` SUBST_ALL_TAC))))
      (ISPEC `l:reduction` (cases "reduction")) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[valid_equivalence;
      valid_reduction]) THEN
    ASM_REWRITE_TAC[equivalence_left; reduction_bottom];
    ALL_TAC] THEN
  MP_TAC(SPECL [`equivalence_left e`; `dl:linear_map`]
    PERTURBED_COMPLEX_PARTS) THEN
  ASM_SIMP_TAC[]);;
