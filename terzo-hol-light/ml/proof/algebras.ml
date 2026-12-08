(* ========================================================================= *)
(* The algebra of a simplicial group (blueprint, section "Classifying spaces *)
(* and Eilenberg-MacLane spaces", subsection "The algebra of a simplicial    *)
(* group"): valid algebras, shuffle products, the product and the two        *)
(* actions, the linearity of the Alexander-Whitney map and of the            *)
(* Eilenberg-Zilber reduction, the algebra C(G), the naturality of the       *)
(* perturbation lemma and the linearity of the reduction of Brown.           *)
(* ========================================================================= *)

needs "proof/classifying_sets.ml";;

(* ------------------------------------------------------------------------- *)
(* Definition "Valid algebras".                                              *)
(* ------------------------------------------------------------------------- *)

(* the comment of algebra: the product is a chain map of degree 0 from
   a (x) a to a, and it is associative; the unit of the comment is not
   part of the predicate (the type has no unit; where one is used it is
   the base point of the group) *)
let valid_algebra = new_recursive_definition algebra_RECURSION
  `valid_algebra (Algb a mu) <=>
     valid_complex a /\ valid_chain_map mu /\
     map_source mu = tensor_product a a /\ map_target mu = a /\
     (!p q r x y z.
        x IN group_carrier (FST (complex_of a) p) /\
        y IN group_carrier (FST (complex_of a) q) /\
        z IN group_carrier (FST (complex_of a) r)
        ==> map_frag mu ((p + q) + r)
              (tensor_frag (p + q) r
                 (map_frag mu (p + q) (tensor_frag p q x y)) z) =
            map_frag mu (p + (q + r))
              (tensor_frag p (q + r) x
                 (map_frag mu (q + r) (tensor_frag q r y z))))`;;

(* ------------------------------------------------------------------------- *)
(* Lemma "Shuffle products".                                                 *)
(* ------------------------------------------------------------------------- *)

(* kappa_m: the additive map from the chains of C(X x Y) of degree n to
   those of C(Z) that sends Gmsm (Crpr u v) to abstract_frag (m n u v) *)
let pair_map_frag = new_definition
  `pair_map_frag (m:int->abstract_simplex->abstract_simplex->
                    abstract_simplex) (n:int) =
     frag_extend (\t. match t with
                        Gmsm x ->
                          (match x with
                             Crpr u v -> abstract_frag (m n u v)
                           | _ -> frag_0)
                      | _ -> frag_0)`;;

(* psi_m = kappa_m o g, with g the shuffle map eilenberg_maclane of X
   and Y *)
let shuffle_map_frag = new_definition
  `shuffle_map_frag X Y m n c =
     pair_map_frag m n
       (map_frag (eilenberg_maclane (tensor_product (chains X)
         (chains Y))
                    (chains (product_set X Y))) n c)`;;

(* kappa_m on a generator Gmsm (Crpr u v) *)
let PAIR_MAP_FRAG_OF = prove
 (`!m n u v. pair_map_frag m n (frag_of (Gmsm (Crpr u v))) =
             abstract_frag (m n u v)`,
  REWRITE_TAC[pair_map_frag; FRAG_EXTEND_OF] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  REWRITE_TAC[injectivity "simplex"; injectivity "generator";
    UNWIND_THM1; UNWIND_THM2; EXISTS_UNIQUE_REFL; SELECT_REFL;
    EXISTS_REFL; GSYM CONJ_ASSOC] THEN
  REWRITE_TAC[RIGHT_EXISTS_AND_THM; LEFT_EXISTS_AND_THM; EXISTS_REFL;
    UNWIND_THM1; UNWIND_THM2] THEN
  MESON_TAC[]);;

(* (a) kappa_m on pairs, and kappa_m is a chain map; (b) psi_m on
   tensors of abstract members, and the rule of Leibniz for psi_m *)
let SHUFFLE_PRODUCTS = prove
 (`!X Y Z m.
     valid_simplicial_set X /\ valid_simplicial_set Y /\
     valid_simplicial_set Z /\
     (!n u v. abstract_member X n u /\ abstract_member Y n v
              ==> abstract_member Z n (m n u v)) /\
     (!n u v i. abstract_member X n u /\ abstract_member Y n v /\
                &1 <= n /\ &0 <= i /\ i <= n
                ==> abstract_face Z i n (m n u v) =
                    m (n - &1) (abstract_face X i n u)
                      (abstract_face Y i n v)) /\
     (!n u v j. abstract_member X n u /\ abstract_member Y n v /\
                &0 <= j /\ j <= n
                ==> degenerate_once j (m n u v) =
                    m (n + &1) (degenerate_once j u)
                      (degenerate_once j v))
     ==> (!n u v. abstract_member X n u /\ abstract_member Y n v
                  ==> pair_map_frag m n (pair_frag u v) =
                      abstract_frag (m n u v)) /\
         (!n c. c IN group_carrier
                       (FST (complex_of (chains (product_set X Y))) n)
                ==> pair_map_frag m n c IN
                    group_carrier (FST (complex_of (chains Z)) n) /\
                    SND (complex_of (chains Z)) n
                      (pair_map_frag m n c) =
                    pair_map_frag m (n - &1)
                      (SND (complex_of (chains (product_set X Y))) n c))
                        /\
         (!p q u v.
            abstract_member X p u /\ abstract_member Y q v
            ==> shuffle_map_frag X Y m (p + q)
              (tensor_pair_frag p q u v) =
                frag_extend (\(alpha,beta).
                    abstract_frag (m (p + q) (abstract_action
                      X p u alpha)
                                     (abstract_action Y q v beta)))
                  (shuffle_family p q)) /\
         (!p q x y.
            x IN group_carrier (FST (complex_of (chains X)) p) /\
            y IN group_carrier (FST (complex_of (chains Y)) q)
            ==> SND (complex_of (chains Z)) (p + q)
                  (shuffle_map_frag X Y m (p + q) (tensor_frag
                    p q x y)) =
                frag_add
                  (shuffle_map_frag X Y m ((p + q) - &1)
                     (tensor_frag (p - &1) q
                        (SND (complex_of (chains X)) p x) y))
                  (frag_cmul (sign_power p)
                     (shuffle_map_frag X Y m ((p + q) - &1)
                        (tensor_frag p (q - &1) x
                           (SND (complex_of (chains Y)) q y)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `valid_simplicial_set (product_set X Y)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[VALID_PRODUCT_SET]; ALL_TAC] THEN
  (* (a) kappa_m on pairs *)
  SUBGOAL_THEN
   `!n u v. abstract_member X n u /\ abstract_member Y n v
            ==> pair_map_frag m n (pair_frag u v) =
                abstract_frag (m n u v)`
  (LABEL_TAC "A") THENL
   [REPEAT STRIP_TAC THEN
    ASM_CASES_TAC `abstract_is_degenerate (product_simplex u v)` THENL
     [MP_TAC(SPECL [`X:simplicial_set`; `Y:simplicial_set`; `n:int`;
        `u:abstract_simplex`; `v:abstract_simplex`]
        DEGENERATE_PAIR_ACTION) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[pair_frag; ABSTRACT_FRAG_DEGENERATE; pair_map_frag;
        FRAG_EXTEND_0] THEN
      MP_TAC(SPECL [`X:simplicial_set`; `n - &1`; `u0:abstract_simplex`]
        ACTION_ELEMENTARY) THEN
      MP_TAC(SPECL [`Y:simplicial_set`; `n - &1`; `v0:abstract_simplex`]
        ACTION_ELEMENTARY) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `j:int` o CONJUNCT1 o CONJUNCT2 o
        CONJUNCT2) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `j:int` o CONJUNCT1 o CONJUNCT2 o
        CONJUNCT2) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`n - &1`; `u0:abstract_simplex`;
        `v0:abstract_simplex`; `j:int`] o check (fun th ->
          can (find_term ((=) `degenerate_once`)) (concl th))) THEN
      ASM_REWRITE_TAC[INT_ARITH `n - &1 + &1 = n`] THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[ABSTRACT_FRAG_DEGENERATE_ONCE];
      MP_TAC(SPECL [`X:simplicial_set`; `Y:simplicial_set`; `n:int`;
        `u:abstract_simplex`; `v:abstract_simplex`]
        PRODUCT_SIMPLEX_PARTS) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      UNDISCH_TAC `~abstract_is_degenerate (product_simplex u v)` THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(SPEC `c:degeneracy` DGOP_CASES) THEN
      DISCH_THEN(X_CHOOSE_THEN `l:int list` SUBST_ALL_TAC) THEN
      REWRITE_TAC[abstract_is_degenerate; degeneracy_is_identity] THEN
      DISCH_THEN SUBST_ALL_TAC THEN
      SUBGOAL_THEN `!w. degenerate (Dgop []) w = w`
        (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN
          REWRITE_TAC[th]) THENL
       [GEN_TAC THEN STRUCT_CASES_TAC(SPEC `w:abstract_simplex`
          ABSM_CASES) THEN
        REWRITE_TAC[degenerate; compose_degeneracies; ITLIST];
        ALL_TAC] THEN
      REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
        is_eq(concl th) && is_var(lhs(concl th))))) THEN
      ASM_REWRITE_TAC[pair_frag; abstract_frag; degeneracy_is_identity;
        PAIR_MAP_FRAG_OF]];
    ALL_TAC] THEN
  (* (a) kappa_m is a chain map *)
  SUBGOAL_THEN
   `!n c. c IN group_carrier
                 (FST (complex_of (chains (product_set X Y))) n)
          ==> pair_map_frag m n c IN
              group_carrier (FST (complex_of (chains Z)) n) /\
              SND (complex_of (chains Z)) n (pair_map_frag m n c) =
              pair_map_frag m (n - &1)
                (SND (complex_of (chains (product_set X Y))) n c)`
  (LABEL_TAC "B") THENL
   [GEN_TAC THEN X_GEN_TAC `c:generator frag` THEN
    DISCH_THEN(ASSUME_TAC o REWRITE_RULE[CARRIER_COMPLEX_OF;
      IN_ELIM_THM]) THEN
    MP_TAC(BETA_RULE(ISPECL [`\c. pair_map_frag m n c IN
              group_carrier (FST (complex_of (chains Z)) n) /\
              SND (complex_of (chains Z)) n (pair_map_frag m n c) =
              pair_map_frag m (n - &1)
                (SND (complex_of (chains (product_set X Y))) n c)`;
      `{a | complex_member (chains (product_set X Y)) n a}`]
      FRAG_INDUCTION)) THEN
    ANTS_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[pair_map_frag; FRAG_EXTEND_0;
        COMPLEX_DIFFERENTIAL_ADDITIVE; CARRIER_COMPLEX_OF_CLOSED];
      ALL_TAC] THEN
    CONJ_TAC THENL [
      X_GEN_TAC `a:generator` THEN DISCH_TAC THEN
      MP_TAC(SPECL [`X:simplicial_set`; `Y:simplicial_set`; `n:int`;
        `a:generator`] PRODUCT_GENERATOR_PAIR) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `u:abstract_simplex` (X_CHOOSE_THEN
        `v:abstract_simplex` STRIP_ASSUME_TAC)) THEN
      ASM_SIMP_TAC[ABSTRACT_FRAG_CARRIER] THEN
      MP_TAC(SPECL [`X:simplicial_set`; `Y:simplicial_set`; `n:int`;
        `u:abstract_simplex`; `v:abstract_simplex`]
        PRODUCT_SIMPLEX_FACE) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[SND_COMPLEX_OF; pair_frag; FRAG_EXTEND_ABSTRACT_FRAG]
      THEN REWRITE_TAC[face_sum] THEN COND_CASES_TAC THEN
      REWRITE_TAC[pair_map_frag; FRAG_EXTEND_0; FRAG_EXTEND_ITLIST_SUM;
        FRAG_EXTEND_CMUL] THEN
      REWRITE_TAC[GSYM pair_map_frag] THEN
      MATCH_MP_TAC ITLIST_FRAG_SUM_EQ THEN
      REWRITE_TAC[MEM_LIST_INIT_ID] THEN REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `&1 <= n /\ &0 <= i /\ i <= n` STRIP_ASSUME_TAC
      THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      AP_TERM_TAC THEN ASM_SIMP_TAC[GSYM pair_frag] THEN
      CONV_TAC SYM_CONV THEN USE_THEN "A" MATCH_MP_TAC THEN
      ASM_MESON_TAC[ABSTRACT_FACE_AS_ACTION];
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      REWRITE_TAC[pair_map_frag; FRAG_EXTEND_SUB;
        COMPLEX_DIFFERENTIAL_ADDITIVE] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[pair_map_frag]) THEN
      ASM_SIMP_TAC[CARRIER_COMPLEX_OF_CLOSED]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "A" ACCEPT_TAC;
    USE_THEN "B" ACCEPT_TAC;
    (* (b) psi_m on tensors of abstract members *)
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`X:simplicial_set`; `p:int`; `u:abstract_simplex`]
      ABSTRACT_MEMBER_DIMENSION) THEN
    MP_TAC(SPECL [`Y:simplicial_set`; `q:int`; `v:abstract_simplex`]
      ABSTRACT_MEMBER_DIMENSION) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    ASM_SIMP_TAC[shuffle_map_frag; EILENBERG_MACLANE_EVAL] THEN
    REWRITE_TAC[product_eval] THEN
    REWRITE_TAC[pair_map_frag; FRAG_EXTEND_FRAG_EXTEND] THEN
    MATCH_MP_TAC FRAG_EXTEND_EQ THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`alpha:int list`; `beta:int list`] THEN
    DISCH_TAC THEN CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
    REWRITE_TAC[GSYM pair_map_frag] THEN
    MP_TAC(SPECL [`p:int`; `q:int`] SHUFFLE_FAMILY_TYPE) THEN
    ASM_REWRITE_TAC[operator_type] THEN
    DISCH_THEN(MP_TAC o SPECL [`alpha:int list`; `beta:int list`]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    USE_THEN "A" MATCH_MP_TAC THEN
    MP_TAC(SPECL [`X:simplicial_set`; `p:int`; `u:abstract_simplex`;
      `alpha:int list`] ACTION_MEMBER) THEN
    MP_TAC(SPECL [`Y:simplicial_set`; `q:int`; `v:abstract_simplex`;
      `beta:int list`] ACTION_MEMBER) THEN
    ASM_REWRITE_TAC[INT_ARITH `(a + &1) - &1 = a`] THEN SIMP_TAC[];
    (* (b) the rule of Leibniz for psi_m *)
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`X:simplicial_set`; `Y:simplicial_set`]
      VALID_EILENBERG_ZILBER) THEN
    ASM_REWRITE_TAC[eilenberg_zilber; reduction] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP REDUCTION_CARRIER_FACTS) THEN
    SUBGOAL_THEN `tensor_frag p q x y IN
      group_carrier (FST (complex_of (tensor_product (chains X)
        (chains Y))) (p + q))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[TENSOR_FRAG_CARRIER]; ALL_TAC] THEN
    REWRITE_TAC[shuffle_map_frag] THEN ASM_SIMP_TAC[] THEN
    ASM_SIMP_TAC[TENSOR_PRODUCT_DIFFERENTIAL; VALID_CHAINS] THEN
    REWRITE_TAC[map_frag; pair_map_frag; FRAG_EXTEND_ADD;
      FRAG_EXTEND_CMUL]]);;

(* ------------------------------------------------------------------------- *)
(* Definition "The product and the two actions".                             *)
(* ------------------------------------------------------------------------- *)

(* the components z_1, z_2 of an abstract simplex Absm C (Crpr u v):
   degenerate C u and degenerate C v *)
let product_first = new_definition
  `product_first z =
     match z with
       Absm c x -> (match x with Crpr u v -> degenerate c u | _ -> z)`;;

let product_second = new_definition
  `product_second z =
     match z with
       Absm c x -> (match x with Crpr u v -> degenerate c v | _ -> z)`;;

(* z <| y = product_simplex z_1 (z_2 * y): the group acts on the fibre
   from the right *)
let right_translate = new_definition
  `right_translate g n z y =
     product_simplex (product_first z)
       (simplicial_product g n (product_second z) y)`;;

(* rho: psi_m for X = P = product_set B F, Y = F, Z = P and m the right
   translation, from the chains of C(P) (x) A to those of C(P) *)
let product_action = new_definition
  `product_action g B n c =
     shuffle_map_frag (product_set B (group_simplicial_set g))
       (group_simplicial_set g) (right_translate g) n c`;;

(* R: the additive map from the chains of M (x) A to those of M with
   R ((w (x) x) (x) y) = w (x) (x . y) *)
let module_action = new_definition
  `module_action g =
     frag_extend (\t.
       match t with
         Tnpr (Deg k z) (Deg q y) ->
           (match z with
              Tnpr (Deg r w) (Deg s x) ->
                tensor_frag r (s + q) (frag_of w)
                  (map_frag (algebra_product
                               (simplicial_group_algebra g
                                  (chains (group_simplicial_set g))))
                     (s + q) (tensor_frag s q (frag_of x) (frag_of y)))
            | _ -> frag_0)
       | _ -> frag_0)`;;

(* the components of a product simplex, and an abstract member of the
   product as the product simplex of its components *)
let PRODUCT_COMPONENTS = prove
 (`(!X Y n u v.
      valid_simplicial_set X /\ valid_simplicial_set Y /\
      abstract_member X n u /\ abstract_member Y n v
      ==> product_first (product_simplex u v) = u /\
          product_second (product_simplex u v) = v) /\
   (!X Y n z.
      valid_simplicial_set X /\ valid_simplicial_set Y /\
      abstract_member (product_set X Y) n z
      ==> abstract_member X n (product_first z) /\
          abstract_member Y n (product_second z) /\
          z = product_simplex (product_first z) (product_second z))`,
  CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [MP_TAC(SPECL [`X:simplicial_set`; `Y:simplicial_set`; `n:int`;
      `u:abstract_simplex`; `v:abstract_simplex`]
      PRODUCT_SIMPLEX_PARTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[product_first; product_second] THEN
    CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ABSTRACT_MEMBER_DIMENSION o
    CONJ (MATCH_MP VALID_PRODUCT_SET (CONJ
      (ASSUME `valid_simplicial_set X`)
      (ASSUME `valid_simplicial_set Y`)))) THEN
  MP_TAC(SPEC `z:abstract_simplex` ABSM_CASES) THEN
  DISCH_THEN(X_CHOOSE_THEN `d:degeneracy` (X_CHOOSE_THEN `s:simplex`
    SUBST_ALL_TAC)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ABSTRACT_MEMBER_ABSM;
    PRODUCT_SET_PARTS]) THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN
    `u:abstract_simplex` (X_CHOOSE_THEN `v:abstract_simplex`
      STRIP_ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[product_first; product_second] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  ASM_SIMP_TAC[DEGENERATE_ACTION_MEMBER] THEN
  MP_TAC(SPECL [`X:simplicial_set`; `Y:simplicial_set`; `n:int`;
    `d:degeneracy`; `u:abstract_simplex`; `v:abstract_simplex`]
    PRODUCT_SIMPLEX_DEGENERATE) THEN
  ASM_SIMP_TAC[PRODUCT_SIMPLEX_DISJOINT; degenerate] THEN
  DISCH_THEN(K ALL_TAC) THEN
  REWRITE_TAC[injectivity "simplex"] THEN
  CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC COMPOSE_DEGENERACIES_RIGHT_IDENTITY THEN
  ASM_MESON_TAC[]);;

(* the right translation of a product simplex: (u, v) <| y = (u, v * y) *)
let RIGHT_TRANSLATE_PAIR = prove
 (`!g B n u v y.
     valid_simplicial_group g /\ valid_simplicial_set B /\
     abstract_member B n u /\
     abstract_member (group_simplicial_set g) n v /\
     abstract_member (group_simplicial_set g) n y
     ==> right_translate g n (product_simplex u v) y =
         product_simplex u (simplicial_product g n v y)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[right_translate] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    VALID_SIMPLICIAL_GROUP_LAWS) THEN
  MP_TAC(SPECL [`B:simplicial_set`; `group_simplicial_set g`; `n:int`;
    `u:abstract_simplex`; `v:abstract_simplex`]
    (CONJUNCT1 PRODUCT_COMPONENTS)) THEN
  ASM_SIMP_TAC[]);;

(* s_j of abstract members of dimension n are abstract members of
   dimension n + 1, and s_j commutes with product_simplex (Lemma
   "Product simplices" (c) for J = [j]) *)
let DEGENERATE_ONCE_PRODUCT = prove
 (`!X Y n j u v.
     valid_simplicial_set X /\ valid_simplicial_set Y /\
     abstract_member X n u /\ abstract_member Y n v /\
     &0 <= j /\ j <= n
     ==> abstract_member X (n + &1) (degenerate_once j u) /\
         abstract_member Y (n + &1) (degenerate_once j v) /\
         product_simplex (degenerate_once j u) (degenerate_once j v) =
         degenerate_once j (product_simplex u v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!w. degenerate_once j w = degenerate (Dgop [j]) w`
    (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN STRUCT_CASES_TAC(SPEC `w:abstract_simplex` ABSM_CASES)
    THEN REWRITE_TAC[degenerate; degenerate_once; compose_degeneracies;
      ITLIST];
    ALL_TAC] THEN
  SUBGOAL_THEN `degeneracy_valid (n + &1) (Dgop [j]) /\
    (n + &1) - degeneracy_length (Dgop [j]) = n` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[degeneracy_valid; decreasing_nonnegative; NOT_CONS_NIL;
      HD; degeneracy_length; list_length; LENGTH; GSYM ONE] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC DEGENERATE_ACTION_MEMBER THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC DEGENERATE_ACTION_MEMBER THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC PRODUCT_SIMPLEX_DEGENERATE THEN
    MAP_EVERY EXISTS_TAC [`X:simplicial_set`; `Y:simplicial_set`;
      `n + &1`] THEN ASM_REWRITE_TAC[]]);;

(* the hypotheses of Lemma "Shuffle products" for the right translation,
   with Z = X = P *)
let RIGHT_TRANSLATE_PRODUCT = prove
 (`!g B.
     valid_simplicial_group g /\ valid_simplicial_set B
     ==> (!n z y.
            abstract_member (product_set B (group_simplicial_set g)) n z
              /\
            abstract_member (group_simplicial_set g) n y
            ==> abstract_member (product_set B
              (group_simplicial_set g)) n
                  (right_translate g n z y)) /\
         (!n z y i.
            abstract_member (product_set B (group_simplicial_set g)) n z
              /\
            abstract_member (group_simplicial_set g) n y /\
            &1 <= n /\ &0 <= i /\ i <= n
            ==> abstract_face (product_set B
              (group_simplicial_set g)) i n
                  (right_translate g n z y) =
                right_translate g (n - &1)
                  (abstract_face (product_set B
                    (group_simplicial_set g))
                     i n z)
                  (abstract_face (group_simplicial_set g) i n y)) /\
         (!n z y j.
            abstract_member (product_set B (group_simplicial_set g)) n z
              /\
            abstract_member (group_simplicial_set g) n y /\
            &0 <= j /\ j <= n
            ==> degenerate_once j (right_translate g n z y) =
                right_translate g (n + &1) (degenerate_once j z)
                  (degenerate_once j y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    VALID_SIMPLICIAL_GROUP_LAWS) THEN
  MP_TAC(SPECL [`g:simplicial_group`; `B:simplicial_set`]
    RIGHT_TRANSLATE_PAIR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "RT") THEN
  SUBGOAL_THEN
   `!n z. abstract_member (product_set B (group_simplicial_set g)) n z
          ==> ?u v. abstract_member B n u /\
                    abstract_member (group_simplicial_set g) n v /\
                    z = product_simplex u v`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`B:simplicial_set`; `group_simplicial_set g`; `n:int`;
      `z:abstract_simplex`] (CONJUNCT2 PRODUCT_COMPONENTS)) THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (fun th ->
    FIRST_X_ASSUM(MP_TAC o C MATCH_MP
    th)) STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `u:abstract_simplex` (X_CHOOSE_THEN
    `v:abstract_simplex` STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_SIMP_TAC[] THENL
   [MP_TAC(SPECL [`B:simplicial_set`; `group_simplicial_set g`; `n:int`;
      `u:abstract_simplex`; `simplicial_product g n v y`]
      PRODUCT_SIMPLEX_FACE) THEN
    ASM_SIMP_TAC[];
    MP_TAC(SPECL [`B:simplicial_set`; `group_simplicial_set g`; `n:int`;
      `u:abstract_simplex`; `simplicial_product g n v y`]
      PRODUCT_SIMPLEX_FACE) THEN
    MP_TAC(SPECL [`B:simplicial_set`; `group_simplicial_set g`; `n:int`;
      `u:abstract_simplex`; `v:abstract_simplex`]
      PRODUCT_SIMPLEX_FACE) THEN
    ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
    CONV_TAC SYM_CONV THEN USE_THEN "RT" MATCH_MP_TAC THEN
    ASM_MESON_TAC[ABSTRACT_FACE_AS_ACTION];
    MP_TAC(SPECL [`B:simplicial_set`; `group_simplicial_set g`; `n:int`;
      `j:int`; `u:abstract_simplex`; `simplicial_product g n v y`]
      DEGENERATE_ONCE_PRODUCT) THEN
    MP_TAC(SPECL [`B:simplicial_set`; `group_simplicial_set g`; `n:int`;
      `j:int`; `u:abstract_simplex`; `v:abstract_simplex`]
      DEGENERATE_ONCE_PRODUCT) THEN
    MP_TAC(SPECL [`B:simplicial_set`; `group_simplicial_set g`; `n:int`;
      `j:int`; `u:abstract_simplex`; `y:abstract_simplex`]
      DEGENERATE_ONCE_PRODUCT) THEN
    ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
    CONV_TAC SYM_CONV THEN
    REWRITE_TAC[GSYM(ASSUME `product_simplex (degenerate_once j u)
      (degenerate_once j v) = degenerate_once j (product_simplex u v)`)]
    THEN USE_THEN "RT" (fun th -> SIMP_TAC[th;
      ASSUME `abstract_member B (n + &1) (degenerate_once j u)`;
      ASSUME `abstract_member (group_simplicial_set g) (n + &1)
        (degenerate_once j v)`;
      ASSUME `abstract_member (group_simplicial_set g) (n + &1)
        (degenerate_once j y)`]) THEN
    ASM_REWRITE_TAC[]]);;

(* the faces of the right translation in the twisted product *)
let RIGHT_TRANSLATE_TWISTED = prove
 (`!B g tau n z y i.
     valid_twisting_operator (Twist B g tau) /\
     abstract_member (product_set B (group_simplicial_set g)) n z /\
     abstract_member (group_simplicial_set g) n y /\
     &1 <= n /\ &0 <= i /\ i <= n
     ==> abstract_face (twisted_product (Twist B g tau)) i n
           (right_translate g n z y) =
         right_translate g (n - &1)
           (abstract_face (twisted_product (Twist B g tau)) i n z)
           (abstract_face (group_simplicial_set g) i n y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP VALID_TWISTING_PARTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    VALID_SIMPLICIAL_GROUP_LAWS) THEN
  MP_TAC(SPECL [`B:simplicial_set`; `group_simplicial_set g`; `n:int`;
    `z:abstract_simplex`] (CONJUNCT2 PRODUCT_COMPONENTS)) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `u = product_first z` THEN
  ABBREV_TAC `v = product_second z` THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  MP_TAC(SPECL [`g:simplicial_group`; `B:simplicial_set`]
    RIGHT_TRANSLATE_PAIR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "RT") THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(SPECL [`B:simplicial_set`; `g:simplicial_group`;
    `tau:int->simplex->abstract_simplex`; `n:int`;
    `u:abstract_simplex`; `simplicial_product g n v y`]
    TWISTED_PRODUCT_FACE) THEN
  MP_TAC(SPECL [`B:simplicial_set`; `g:simplicial_group`;
    `tau:int->simplex->abstract_simplex`; `n:int`;
    `u:abstract_simplex`; `v:abstract_simplex`]
    TWISTED_PRODUCT_FACE) THEN
  ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `abstract_member B (n - &1) (abstract_face B i n u) /\
    abstract_member (group_simplicial_set g) (n - &1)
      (abstract_face (group_simplicial_set g) i n v) /\
    abstract_member (group_simplicial_set g) (n - &1)
      (abstract_face (group_simplicial_set g) i n y)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ABSTRACT_FACE_AS_ACTION]; ALL_TAC] THEN
  ASM_CASES_TAC `i < n:int` THEN ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `i = n:int` SUBST_ALL_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[TWIST_MEMBER] THEN
  MATCH_MP_TAC SIMPLICIAL_PRODUCT_ASSOC THEN
  ASM_SIMP_TAC[TWIST_MEMBER]);;

(* two additive maps of two chains that agree on the generators agree
   on the carriers *)
let CARRIER_BILINEAR_EQ = prove
 (`!c d k q (L:generator frag->generator frag->A frag) R.
     (!x x' y. L (frag_sub x x') y = frag_sub (L x y) (L x' y)) /\
     (!x y y'. L x (frag_sub y y') = frag_sub (L x y) (L x y')) /\
     (!x x' y. R (frag_sub x x') y = frag_sub (R x y) (R x' y)) /\
     (!x y y'. R x (frag_sub y y') = frag_sub (R x y) (R x y')) /\
     (!a b. complex_member c k a /\ complex_member d q b
            ==> L (frag_of a) (frag_of b) = R (frag_of a) (frag_of b))
     ==> !x y. x IN group_carrier (FST (complex_of c) k) /\
               y IN group_carrier (FST (complex_of d) q)
               ==> L x y = R x y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x y. (L:generator frag->generator frag->A frag) frag_0 y = frag_0
     /\
          L x frag_0 = frag_0 /\ R frag_0 y = frag_0 /\
          (R:generator frag->generator frag->A frag) x frag_0 = frag_0`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    ONCE_REWRITE_TAC[FRAG_MODULE `frag_0:generator frag =
      frag_sub frag_0 frag_0`] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FRAG_INDUCTION THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `a:generator` THEN DISCH_TAC THEN
    MATCH_MP_TAC FRAG_INDUCTION THEN ASM_SIMP_TAC[IN_ELIM_THM];
    ASM_SIMP_TAC[]]);;

(* rho maps the chains of C(P) (x) A of degree n to chains of C(P) of
   degree n *)
let PRODUCT_ACTION_CARRIER = prove
 (`!g B n x.
     valid_simplicial_group g /\ valid_simplicial_set B /\
     x IN group_carrier
            (FST (complex_of (tensor_product
                    (chains (product_set B (group_simplicial_set g)))
                    (chains (group_simplicial_set g)))) n)
     ==> product_action g B n x IN
         group_carrier
           (FST (complex_of (chains (product_set B
                                       (group_simplicial_set g)))) n)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    VALID_SIMPLICIAL_GROUP_LAWS) THEN
  SUBGOAL_THEN `valid_simplicial_set (product_set B
    (group_simplicial_set g))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[VALID_PRODUCT_SET]; ALL_TAC] THEN
  MP_TAC(SPECL [`product_set B (group_simplicial_set g)`;
    `group_simplicial_set g`] VALID_EILENBERG_ZILBER) THEN
  ASM_REWRITE_TAC[eilenberg_zilber; reduction] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP REDUCTION_CARRIER_FACTS) THEN
  MP_TAC(SPECL [`product_set B (group_simplicial_set g)`;
    `group_simplicial_set g`; `product_set B (group_simplicial_set g)`;
    `right_translate g`] SHUFFLE_PRODUCTS) THEN
  MP_TAC(SPECL [`g:simplicial_group`; `B:simplicial_set`]
    RIGHT_TRANSLATE_PRODUCT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  REWRITE_TAC[product_action; shuffle_map_frag] THEN ASM_SIMP_TAC[]);;

(* the product of C(G) on a generator: a combination of members, with
   the chain of the shuffles *)
let GROUP_ALGEBRA_GENERATOR = prove
 (`!g p q x y.
     valid_simplicial_group g /\
     simplicial_member (group_simplicial_set g) p x /\
     simplicial_member (group_simplicial_set g) q y
     ==> combination_in (complex_member (chains
       (group_simplicial_set g)))
           (p + q)
           (apply_map_generator (algebra_product
             (simplicial_group_algebra
              g (chains (group_simplicial_set g)))) (p + q)
              (Tnpr (Deg p (Gmsm x)) (Deg q (Gmsm y)))) /\
         chain_of
           (apply_map_generator (algebra_product
             (simplicial_group_algebra
              g (chains (group_simplicial_set g)))) (p + q)
              (Tnpr (Deg p (Gmsm x)) (Deg q (Gmsm y)))) =
         frag_extend (\(alpha,beta).
             abstract_frag
               (simplicial_product g (p + q)
                  (abstract_action (group_simplicial_set g) p
                     (abstract_simplex x) alpha)
                  (abstract_action (group_simplicial_set g) q
                     (abstract_simplex y) beta)))
           (shuffle_family p q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    VALID_SIMPLICIAL_GROUP_LAWS) THEN
  SUBGOAL_THEN `abstract_member (group_simplicial_set g) p
      (abstract_simplex x) /\
    abstract_member (group_simplicial_set g) q (abstract_simplex y)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ABSTRACT_SIMPLEX_MEMBER]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= p /\ &0 <= q` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ABSTRACT_MEMBER_DIMENSION]; ALL_TAC] THEN
  (* the terms of the shuffle operator *)
  SUBGOAL_THEN
   `!c mu nu. MEM (c,(mu,nu)) (shuffle_operator p q)
      ==> Absm (Dgop (monotone_repeats (&0) mu)) x =
          abstract_action (group_simplicial_set g) p
            (abstract_simplex x) mu /\
          Absm (Dgop (monotone_repeats (&0) nu)) y =
          abstract_action (group_simplicial_set g) q
            (abstract_simplex y) nu /\
          abstract_member (group_simplicial_set g) (p + q)
            (simplicial_product g (p + q)
               (abstract_action (group_simplicial_set g) p
                  (abstract_simplex x) mu)
               (abstract_action (group_simplicial_set g) q
                  (abstract_simplex y) nu))`
  (LABEL_TAC "T") THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(SPECL [`p:int`; `q:int`; `c:int`; `mu:int list`;
      `nu:int list`] SHUFFLE_OPERATOR_TERMS) THEN
    ASM_REWRITE_TAC[shuffle_pair] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2) THEN
    MP_TAC(SPECL [`group_simplicial_set g`; `p:int`;
      `abstract_simplex x`; `mu:int list`] ACTION_MEMBER) THEN
    MP_TAC(SPECL [`group_simplicial_set g`; `q:int`;
      `abstract_simplex y`; `nu:int list`] ACTION_MEMBER) THEN
    ASM_REWRITE_TAC[INT_ARITH `(a + &1) - &1 = a`] THEN
    DISCH_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC ACTION_SURJECTION THEN
      ASM_REWRITE_TAC[];
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC ACTION_SURJECTION THEN
      ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        can (find_term ((=) `simplicial_product g`)) (concl th) &&
        not (can (find_term ((=) `abstract_face`)) (concl th)) &&
        not (can (find_term ((=) `degenerate_once`)) (concl th)) &&
        is_imp(snd(strip_forall(concl th))) &&
        not (is_eq(rand(snd(strip_forall(concl th))))))) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[simplicial_group_algebra; LET_DEF; LET_END_DEF;
    algebra_product; map_on_generators; APPLY_MAP_ACTION] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  REWRITE_TAC[injectivity "generator"; injectivity "graded_generator";
    UNWIND_THM1; UNWIND_THM2; EXISTS_UNIQUE_REFL; SELECT_REFL;
    EXISTS_REFL; RIGHT_EXISTS_AND_THM; LEFT_EXISTS_AND_THM] THEN
  REWRITE_TAC[MAP_OPERATOR_DEGENERACIES] THEN
  W(fun (_,w) -> MP_TAC(ISPECL
    [`complex_member (chains (group_simplicial_set g))`; `p + q:int`;
     rand(rand(lhand w))] COMBINATION_SUM)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ALL_MAP; GSYM ALL_MEM; FORALL_PAIR_THM; o_THM] THEN
    MAP_EVERY X_GEN_TAC [`c:int`; `mu:int list`; `nu:int list`] THEN
    DISCH_TAC THEN CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
    USE_THEN "T" (MP_TAC o SPECL [`c:int`; `mu:int list`;
      `nu:int list`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC (CONJUNCTS_THEN2 SUBST1_TAC
      ASSUME_TAC)) THEN
    MATCH_MP_TAC(MESON[COMBINATION_SCALE]
      `!m n c x. combination_in m n x
                 ==> combination_in m n (scale_combination c x)`) THEN
    MATCH_MP_TAC(CONJUNCT2 ABSTRACT_CHAIN_PARTS) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  REWRITE_TAC[shuffle_family; FRAG_EXTEND_OPERATOR_FRAG] THEN
  SUBGOAL_THEN
   `!l. (!c mu nu. MEM (c,(mu,nu)) l ==> MEM (c,(mu,nu))
          (shuffle_operator p q))
        ==> ITLIST (\x c. frag_add (chain_of x) c)
              (MAP (\(c,(mu,nu)).
                 scale_combination c
                   (abstract_chain (p + q)
                      (simplicial_product g (p + q)
                         (Absm (Dgop (monotone_repeats (&0) mu)) x)
                         (Absm (Dgop (monotone_repeats (&0) nu)) y))))
                 l) frag_0 =
            ITLIST (\h c. frag_add (frag_cmul (FST h)
              ((\(alpha,beta).
                  abstract_frag
                    (simplicial_product g (p + q)
                       (abstract_action (group_simplicial_set g) p
                          (abstract_simplex x) alpha)
                       (abstract_action (group_simplicial_set g) q
                          (abstract_simplex y) beta))) (SND h))) c)
              l frag_0`
  (fun th -> MATCH_MP_TAC th THEN REWRITE_TAC[]) THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[MAP; ITLIST; MEM] THEN
  STRUCT_CASES_TAC(ISPEC `h:int#int list#int list` PAIR_SURJECTIVE) THEN
  STRUCT_CASES_TAC(ISPEC `y':int list#int list` PAIR_SURJECTIVE) THEN
  DISCH_TAC THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  REWRITE_TAC[CHAIN_OF_SCALE_COMBINATION; ABSTRACT_CHAIN_PARTS] THEN
  USE_THEN "T" (MP_TAC o SPECL [`x':int`; `x'':int list`;
    `y'':int list`]) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[PAIR_EQ]; STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[]);;

(* the repeats of the constant list [0, ..., 0] with N + 1 entries,
   counted from j: j + N - 1, ..., j *)
let CONSTANT_LIST_REPEATS = prove
 (`!N j. monotone_repeats j (list_init_num (SUC N) (\k. &0)) =
         list_init_num N (\k. ((j + &N) - &1) - k)`,
  INDUCT_TAC THENL
   [REWRITE_TAC[list_init_num; APPEND; monotone_repeats];
    ALL_TAC] THEN
  GEN_TAC THEN
  SUBGOAL_THEN `list_init_num (SUC N) (\k. &0) =
    CONS (&0) (list_init_num N (\k. &0))` ASSUME_TAC THENL
   [REWRITE_TAC[LIST_INIT_NUM_CONS]; ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [LIST_INIT_NUM_CONS] THEN
  ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC LAND_CONV [monotone_repeats] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[list_init_num; GSYM INT_OF_NUM_SUC] THEN
  BINOP_TAC THENL
   [AP_TERM_TAC THEN ABS_TAC THEN INT_ARITH_TAC;
    REWRITE_TAC[CONS_11] THEN INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Lemma "The product and the actions".                                      *)
(* ------------------------------------------------------------------------- *)

(* (a) the product of C(G) is a valid chain map, given on abstract
   members by the shuffles, with the unit e of degree 0 *)
let GROUP_ALGEBRA_PRODUCT = prove
 (`!g. valid_simplicial_group g
       ==> valid_chain_map
             (algebra_product (simplicial_group_algebra g
                (chains (group_simplicial_set g)))) /\
           map_source
             (algebra_product (simplicial_group_algebra g
                (chains (group_simplicial_set g)))) =
           tensor_product (chains (group_simplicial_set g))
             (chains (group_simplicial_set g)) /\
           map_target
             (algebra_product (simplicial_group_algebra g
                (chains (group_simplicial_set g)))) =
           chains (group_simplicial_set g) /\
           (!p q u v.
              abstract_member (group_simplicial_set g) p u /\
              abstract_member (group_simplicial_set g) q v
              ==> map_frag (algebra_product (simplicial_group_algebra g
                             (chains (group_simplicial_set g))))
                    (p + q) (tensor_pair_frag p q u v) =
                  frag_extend (\(alpha,beta).
                      abstract_frag
                        (simplicial_product g (p + q)
                           (abstract_action (group_simplicial_set g) p u
                              alpha)
                           (abstract_action (group_simplicial_set g) q v
                              beta)))
                    (shuffle_family p q)) /\
           (!q x. x IN group_carrier
                         (FST (complex_of (chains
                           (group_simplicial_set g)))
                            q)
                  ==> map_frag (algebra_product
                    (simplicial_group_algebra g
                                 (chains (group_simplicial_set g))))
                        (&0 + q)
                        (tensor_frag (&0) q
                           (frag_of (Gmsm (base_point
                                             (group_simplicial_set g))))
                           x) = x)`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    VALID_SIMPLICIAL_GROUP_LAWS) THEN
  ABBREV_TAC `FF = group_simplicial_set g` THEN
  ABBREV_TAC `MU = algebra_product (simplicial_group_algebra g
    (chains FF))` THEN
  (* Lemma "Shuffle products" for X = Y = Z = FF and m = * *)
  MP_TAC(SPECL [`FF:simplicial_set`; `FF:simplicial_set`;
    `FF:simplicial_set`; `simplicial_product g`] SHUFFLE_PRODUCTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (LABEL_TAC "C") (LABEL_TAC "D")))) THEN
  SUBGOAL_THEN `map_source MU = tensor_product (chains FF) (chains FF)
    /\
    map_target MU = chains FF /\ map_degree MU = &0`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "MU" THEN
    REWRITE_TAC[simplicial_group_algebra; LET_DEF; LET_END_DEF;
      algebra_product; MAP_ON_GENERATORS_PARTS];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  (* the values of mu on generators are the shuffle products *)
  SUBGOAL_THEN
   `!n t. complex_member (tensor_product (chains FF) (chains FF)) n t
          ==> combination_in (complex_member (chains FF)) n
                (apply_map_generator MU n t) /\
              chain_of (apply_map_generator MU n t) =
              shuffle_map_frag FF FF (simplicial_product g) n
                (frag_of t)`
  (LABEL_TAC "G") THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP (CONJUNCT1(CONJUNCT2
      TENSOR_PRODUCT_CLAUSES))) THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`p:int`; `q:int`; `a:generator`;
      `b:generator`] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[TENSOR_PRODUCT_CLAUSES]) THEN
    REWRITE_TAC[CHAINS_MEMBER] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (SUBST_ALL_TAC o SYM) (CONJUNCTS_THEN2
      (X_CHOOSE_THEN `x:simplex` STRIP_ASSUME_TAC)
      (X_CHOOSE_THEN `y:simplex` STRIP_ASSUME_TAC))) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`g:simplicial_group`; `p:int`; `q:int`; `x:simplex`;
      `y:simplex`] GROUP_ALGEBRA_GENERATOR) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[CONJUNCT2 GENERATORS_AS_PAIRS] THEN
    CONV_TAC SYM_CONV THEN USE_THEN "C" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[ABSTRACT_SIMPLEX_MEMBER];
    ALL_TAC] THEN
  (* map_frag mu is psi_* on the carriers *)
  SUBGOAL_THEN
   `!m c. c IN group_carrier
             (FST (complex_of (tensor_product (chains FF)
               (chains FF))) m)
          ==> map_frag MU m c =
              shuffle_map_frag FF FF (simplicial_product g) m c`
  (LABEL_TAC "M") THENL
   [GEN_TAC THEN REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM] THEN
    MATCH_MP_TAC FRAG_INDUCTION THEN
    REWRITE_TAC[IN_ELIM_THM; shuffle_map_frag; pair_map_frag;
      MAP_FRAG_ADDITIVE; FRAG_EXTEND_0; FRAG_EXTEND_SUB] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `t:generator` THEN DISCH_TAC THEN
      REWRITE_TAC[GSYM pair_map_frag; GSYM shuffle_map_frag] THEN
      REWRITE_TAC[map_frag; FRAG_EXTEND_OF] THEN
      USE_THEN "G" (MP_TAC o SPECL [`m:int`; `t:generator`]) THEN
      ASM_SIMP_TAC[GSYM map_frag];
      SIMP_TAC[]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [(* mu is a valid chain map *)
    REWRITE_TAC[VALID_CHAIN_MAP_ALT] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [EXPAND_TAC "MU" THEN
      REWRITE_TAC[simplicial_group_algebra; LET_DEF; LET_END_DEF;
        algebra_product] THEN
      MATCH_MP_TAC VALID_MAP_ON_GENERATORS THEN
      USE_THEN "G" MP_TAC THEN EXPAND_TAC "MU" THEN
      REWRITE_TAC[simplicial_group_algebra; LET_DEF; LET_END_DEF;
        algebra_product; map_on_generators; APPLY_MAP_ACTION;
        INT_ADD_RID] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    GEN_TAC THEN MATCH_MP_TAC TENSOR_CARRIER_INDUCT THEN
    REWRITE_TAC[MAP_FRAG_ADDITIVE; COMPLEX_DIFFERENTIAL_ADDITIVE] THEN
    CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`p:int`; `q:int`; `u:generator frag`;
      `v:generator frag`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `valid_complex (chains FF)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[VALID_CHAINS]; ALL_TAC] THEN
    SUBGOAL_THEN `tensor_frag p q u v IN group_carrier (FST (complex_of
      (tensor_product (chains FF) (chains FF))) (p + q))`
        ASSUME_TAC THENL
     [ASM_SIMP_TAC[TENSOR_FRAG_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN `SND (complex_of (tensor_product (chains FF)
      (chains FF)))
      (p + q) (tensor_frag p q u v) IN group_carrier (FST (complex_of
      (tensor_product (chains FF) (chains FF))) ((p + q) - &1))`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[DIFFERENTIAL_IN_CARRIER; VALID_TENSOR_PRODUCT];
      ALL_TAC] THEN
    USE_THEN "M" (fun th -> ASM_SIMP_TAC[th]) THEN
    USE_THEN "D" (fun th -> ASM_SIMP_TAC[th]) THEN
    ASM_SIMP_TAC[TENSOR_PRODUCT_DIFFERENTIAL] THEN
    REWRITE_TAC[shuffle_map_frag; pair_map_frag; map_frag;
      FRAG_EXTEND_ADD; FRAG_EXTEND_CMUL];
    (* mu on abstract members *)
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `tensor_pair_frag p q u v IN group_carrier (FST
      (complex_of (tensor_product (chains FF) (chains FF))) (p + q))`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[tensor_pair_frag; TENSOR_FRAG_CARRIER;
        ABSTRACT_FRAG_CARRIER];
      ALL_TAC] THEN
    USE_THEN "M" (fun th -> ASM_SIMP_TAC[th]) THEN
    USE_THEN "C" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    (* the unit *)
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `simplicial_member FF (&0) (base_point FF)` ASSUME_TAC
    THENL [ASM_SIMP_TAC[VALID_SIMPLICIAL_SET_BASE_POINT]; ALL_TAC] THEN
    SUBGOAL_THEN `frag_of (Gmsm (base_point FF)) IN group_carrier
      (FST (complex_of (chains FF)) (&0))` ASSUME_TAC THENL
     [REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM; FRAG_SUPPORT_OF;
        SING_SUBSET; CHAINS_MEMBER] THEN
      ASM_MESON_TAC[];
      ALL_TAC] THEN
    USE_THEN "M" (fun th -> ASM_SIMP_TAC[th; TENSOR_FRAG_CARRIER]) THEN
    UNDISCH_TAC `x IN group_carrier (FST (complex_of (chains
      FF)) q)` THEN
    REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM] THEN
    SPEC_TAC(`x:generator frag`,`x:generator frag`) THEN
    MATCH_MP_TAC FRAG_INDUCTION THEN
    REWRITE_TAC[IN_ELIM_THM; TENSOR_FRAG_CLAUSES; shuffle_map_frag;
      pair_map_frag; MAP_FRAG_ADDITIVE; FRAG_EXTEND_0;
        FRAG_EXTEND_SUB] THEN
    CONJ_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    REWRITE_TAC[GSYM pair_map_frag; GSYM shuffle_map_frag] THEN
    X_GEN_TAC `a:generator` THEN
    REWRITE_TAC[CHAINS_MEMBER] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:simplex` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&0 <= q` ASSUME_TAC THENL
     [ASM_MESON_TAC[ABSTRACT_SIMPLEX_MEMBER; ABSTRACT_MEMBER_DIMENSION];
      ALL_TAC] THEN
    SUBGOAL_THEN `!z. frag_of (Gmsm z) = abstract_frag
      (abstract_simplex z)`
      (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[abstract_simplex; abstract_frag;
       degeneracy_is_identity];
      ALL_TAC] THEN
    REWRITE_TAC[CONJUNCT2 GENERATORS_AS_PAIRS] THEN
    USE_THEN "C" (fun th -> ASM_SIMP_TAC[th;
      ABSTRACT_SIMPLEX_MEMBER]) THEN
    ASM_SIMP_TAC[shuffle_family; SHUFFLE_OPERATOR_ZERO;
      FRAG_EXTEND_OF] THEN
    CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
    (* (0_q, 1_q), e_0 . 0_q = e_q and e_q * v = v *)
    MP_TAC(SPECL [`&0`; `q:int`; `&1`;
      `list_init (q + &1) (\k:int. &0)`; `identity_monotone q`]
      SHUFFLE_OPERATOR_TERMS) THEN
    ASM_SIMP_TAC[SHUFFLE_OPERATOR_ZERO_LIST; MEM; INT_LE_REFL] THEN
    REWRITE_TAC[shuffle_pair] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[ACTION_ELEMENTARY; ABSTRACT_SIMPLEX_MEMBER;
      INT_ADD_LID] THEN
    ASM_SIMP_TAC[ACTION_SURJECTION] THEN
    SUBGOAL_THEN `Absm (Dgop (monotone_repeats (&0)
        (list_init (q + &1) (\k. &0)))) (base_point FF) =
      simplicial_unit g q` SUBST1_TAC THENL
     [UNDISCH_TAC `group_simplicial_set g = FF` THEN
      STRUCT_CASES_TAC(SPEC `g:simplicial_group`
        (cases "simplicial_group")) THEN
      REWRITE_TAC[group_simplicial_set; simplicial_unit] THEN
      DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[degenerate_base_point] THEN
      UNDISCH_TAC `&0 <= q` THEN
      SPEC_TAC(`q:int`,`q:int`) THEN
        REWRITE_TAC[GSYM INT_FORALL_POS] THEN
      X_GEN_TAC `N:num` THEN
      REWRITE_TAC[INT_OF_NUM_ADD; LIST_INIT_OF_NUM; GSYM ADD1;
        CONSTANT_LIST_REPEATS; INT_ADD_LID];
      ALL_TAC] THEN
    ASM_SIMP_TAC[SIMPLICIAL_GROUP_UNIT_INVERSE;
      ABSTRACT_SIMPLEX_MEMBER]]);;

(* the pairs in the support of E_(p,q) are shuffle pairs *)
let SHUFFLE_FAMILY_SUPPORT = prove
 (`!p q alpha beta.
     &0 <= p /\ &0 <= q /\
     (alpha,beta) IN frag_support (shuffle_family p q)
     ==> shuffle_pair p q alpha beta`,
  REWRITE_TAC[shuffle_family] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP (last(CONJUNCTS
    OPERATOR_FRAG_LISTS))) THEN
  ASM_MESON_TAC[SHUFFLE_OPERATOR_TERMS]);;

(* a monotone surjection acts on a product simplex componentwise
   (Lemma "Product simplices" (c) and the action of a surjection as the
   degeneracy of its repeats) *)
let ACTION_PRODUCT_SIMPLEX = prove
 (`!X Y n u v mu.
     valid_simplicial_set X /\ valid_simplicial_set Y /\
     abstract_member X n u /\ abstract_member Y n v /\
     monotone_list n mu /\ surjective_onto n mu
     ==> abstract_action (product_set X Y) n (product_simplex u v) mu =
         product_simplex (abstract_action X n u mu)
           (abstract_action Y n v mu)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `valid_simplicial_set (product_set X Y) /\
    abstract_member (product_set X Y) n (product_simplex u v)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[VALID_PRODUCT_SET; PRODUCT_SIMPLEX_FACE]; ALL_TAC] THEN
  ASM_SIMP_TAC[ACTION_SURJECTION_DEGENERATE] THEN
  MP_TAC(SPECL [`n:int`; `mu:int list`] SURJECTION_REPEATS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC PRODUCT_SIMPLEX_DEGENERATE THEN
  MAP_EVERY EXISTS_TAC [`X:simplicial_set`; `Y:simplicial_set`;
    `list_length (mu:int list) - &1`] THEN
  ASM_REWRITE_TAC[degeneracy_length] THEN
  ASM_REWRITE_TAC[INT_ARITH `a - (a - b - c) = b + c:int`] THEN
  REWRITE_TAC[INT_ARITH `(a - &1) - ((a - &1) - n) = n:int`] THEN
  ASM_REWRITE_TAC[]);;

(* (b) rho on a pair and an abstract member *)
let PRODUCT_ACTION_PAIRS = prove
 (`!g B p q u v y.
     valid_simplicial_group g /\ valid_simplicial_set B /\
     abstract_member B p u /\
     abstract_member (group_simplicial_set g) p v /\
     abstract_member (group_simplicial_set g) q y
     ==> product_action g B (p + q)
           (tensor_frag p q (pair_frag u v) (abstract_frag y)) =
         frag_extend (\(alpha,beta).
             pair_frag (abstract_action B p u alpha)
               (simplicial_product g (p + q)
                  (abstract_action (group_simplicial_set g) p v alpha)
                  (abstract_action (group_simplicial_set g) q y beta)))
           (shuffle_family p q)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    VALID_SIMPLICIAL_GROUP_LAWS) THEN
  SUBGOAL_THEN `valid_simplicial_set (product_set B
    (group_simplicial_set g))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[VALID_PRODUCT_SET]; ALL_TAC] THEN
  SUBGOAL_THEN `abstract_member (product_set B
    (group_simplicial_set g)) p
    (product_simplex u v)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRODUCT_SIMPLEX_FACE]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= p /\ &0 <= q` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ABSTRACT_MEMBER_DIMENSION]; ALL_TAC] THEN
  MP_TAC(SPECL [`product_set B (group_simplicial_set g)`;
    `group_simplicial_set g`; `product_set B (group_simplicial_set g)`;
    `right_translate g`] SHUFFLE_PRODUCTS) THEN
  MP_TAC(SPECL [`g:simplicial_group`; `B:simplicial_set`]
    RIGHT_TRANSLATE_PRODUCT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`p:int`; `q:int`; `product_simplex u v`;
    `y:abstract_simplex`] o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[tensor_pair_frag; GSYM pair_frag] THEN
  REWRITE_TAC[GSYM product_action] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC FRAG_EXTEND_EQ THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`alpha:int list`; `beta:int list`] THEN
  DISCH_TAC THEN CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  MP_TAC(SPECL [`p:int`; `q:int`; `alpha:int list`; `beta:int list`]
    SHUFFLE_FAMILY_SUPPORT) THEN
  ASM_REWRITE_TAC[shuffle_pair] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ACTION_PRODUCT_SIMPLEX] THEN
  REWRITE_TAC[pair_frag] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC RIGHT_TRANSLATE_PAIR THEN
    EXISTS_TAC `B:simplicial_set` THEN
  MAP_EVERY (fun (x,n,a,l) ->
    MP_TAC(ISPECL [x; n; a; l] ACTION_MEMBER))
   [`B:simplicial_set`,`p:int`,`u:abstract_simplex`,`alpha:int list`;
    `group_simplicial_set g`,`p:int`,`v:abstract_simplex`,
      `alpha:int list`;
    `group_simplicial_set g`,`q:int`,`y:abstract_simplex`,
      `beta:int list`] THEN
  ASM_REWRITE_TAC[INT_ARITH `(a + &1) - &1 = a`] THEN SIMP_TAC[]);;

(* (c) the rule of Leibniz for rho, for the differential of the chains
   of the product and for that of the twisted product; so rho commutes
   with the twisting perturbation *)
let PRODUCT_ACTION_DERIVATION = prove
 (`!B g tau k q z y.
     valid_twisting_operator (Twist B g tau) /\
     z IN group_carrier
            (FST (complex_of (chains (product_set B
                                        (group_simplicial_set
                                          g)))) k) /\
     y IN group_carrier (FST (complex_of (chains
       (group_simplicial_set g)))
                           q)
     ==> SND (complex_of (chains (product_set B
       (group_simplicial_set g))))
           (k + q) (product_action g B (k + q) (tensor_frag k q z y)) =
         frag_add
           (product_action g B ((k + q) - &1)
              (tensor_frag (k - &1) q
                 (SND (complex_of (chains (product_set B
                                             (group_simplicial_set g))))
                    k z) y))
           (frag_cmul (sign_power k)
              (product_action g B ((k + q) - &1)
                 (tensor_frag k (q - &1) z
                    (SND (complex_of (chains
                      (group_simplicial_set g))) q
                       y)))) /\
         SND (complex_of (chains (twisted_product (Twist B g tau))))
           (k + q) (product_action g B (k + q) (tensor_frag k q z y)) =
         frag_add
           (product_action g B ((k + q) - &1)
              (tensor_frag (k - &1) q
                 (SND (complex_of (chains (twisted_product
                                             (Twist B g tau)))) k z) y))
           (frag_cmul (sign_power k)
              (product_action g B ((k + q) - &1)
                 (tensor_frag k (q - &1) z
                    (SND (complex_of (chains
                      (group_simplicial_set g))) q
                       y)))) /\
         map_frag (twisting_perturbation (Twist B g tau)
                     (chains (product_set B (group_simplicial_set g))))
           (k + q) (product_action g B (k + q) (tensor_frag k q z y)) =
         product_action g B ((k + q) - &1)
           (tensor_frag (k - &1) q
              (map_frag (twisting_perturbation (Twist B g tau)
                           (chains (product_set B
                                      (group_simplicial_set
                                        g)))) k z) y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP VALID_TWISTING_PARTS) THEN
  ABBREV_TAC `T' = twisted_product (Twist B g tau)` THEN
  ABBREV_TAC `P = product_set B (group_simplicial_set g)` THEN
  SUBGOAL_THEN `valid_simplicial_set P /\ valid_simplicial_set T'`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["P"; "T'"] THEN
    ASM_SIMP_TAC[VALID_PRODUCT_SET; VALID_TWISTED_PRODUCT];
    ALL_TAC] THEN
  SUBGOAL_THEN `abstract_member T' = abstract_member P /\
    complex_member (chains T') = complex_member (chains P)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["P"; "T'"] THEN
    REWRITE_TAC[FUN_EQ_THM; CHAINS_MEMBER; TWISTED_PRODUCT_PARTS];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. group_carrier (FST (complex_of (chains T')) n) =
    group_carrier (FST (complex_of (chains P)) n)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[CARRIER_COMPLEX_OF]; ALL_TAC] THEN
  (* psi_<| for T is rho: the shuffle map does not depend on the faces *)
  SUBGOAL_THEN `!n c. shuffle_map_frag T' (group_simplicial_set g)
      (right_translate g) n c = product_action g B n c`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[product_action; shuffle_map_frag; eilenberg_maclane;
      LET_DEF; LET_END_DEF; MAP_ON_GENERATORS_PARTS];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n c. shuffle_map_frag P (group_simplicial_set g)
      (right_translate g) n c = product_action g B n c`
  ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN REWRITE_TAC[product_action]; ALL_TAC] THEN
  MP_TAC(SPECL [`g:simplicial_group`; `B:simplicial_set`]
    RIGHT_TRANSLATE_PRODUCT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* Lemma "Shuffle products" (b) for Z = X = P *)
  MP_TAC(SPECL [`P:simplicial_set`; `group_simplicial_set g`;
    `P:simplicial_set`; `right_translate g`] SHUFFLE_PRODUCTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`k:int`; `q:int`; `z:generator frag`;
    `y:generator frag`] o last o CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  (* and for Z = X = T *)
  MP_TAC(SPECL [`T':simplicial_set`; `group_simplicial_set g`;
    `T':simplicial_set`; `right_translate g`] SHUFFLE_PRODUCTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "T'" THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RIGHT_TRANSLATE_TWISTED THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`k:int`; `q:int`; `z:generator frag`;
    `y:generator frag`] o last o CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN
  (* the twisting perturbation is the difference of the differentials *)
  SUBGOAL_THEN
   `!n x. x IN group_carrier (FST (complex_of (chains P)) n)
          ==> map_frag (twisting_perturbation (Twist B g tau)
            (chains P))
                n x =
              frag_sub (SND (complex_of (chains T')) n x)
                (SND (complex_of (chains P)) n x)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`chains P`; `chains T'`;
      `twisting_perturbation (Twist B g tau) (chains P)`; `n:int`;
      `x:generator frag`] PERTURBED_DIFFERENTIAL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MAP_EVERY EXPAND_TAC ["P"; "T'"] THEN
      ASM_SIMP_TAC[TWISTING_PERTURBATION_DIFFERENTIAL];
      DISCH_THEN SUBST1_TAC THEN CONV_TAC FRAG_MODULE];
    ALL_TAC] THEN
  SUBGOAL_THEN `product_action g B (k + q) (tensor_frag k q z y) IN
    group_carrier (FST (complex_of (chains P)) (k + q))` ASSUME_TAC
  THENL
   [EXPAND_TAC "P" THEN MATCH_MP_TAC PRODUCT_ACTION_CARRIER THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "P" THEN
    MATCH_MP_TAC TENSOR_FRAG_CARRIER THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n x x'. product_action g B n (frag_sub x x') =
    frag_sub (product_action g B n x) (product_action g B n x')`
  ASSUME_TAC THENL
   [REWRITE_TAC[product_action; shuffle_map_frag; pair_map_frag;
      MAP_FRAG_ADDITIVE; FRAG_EXTEND_SUB];
    ALL_TAC] THEN
  ASM_SIMP_TAC[TENSOR_FRAG_CLAUSES] THEN CONV_TAC FRAG_MODULE);;

(* Lemma "The product and the actions" (c) for the differential of the
   chains of P alone, which needs no twisting operator *)
let PRODUCT_ACTION_LEIBNIZ = prove
 (`!g B k q z y.
     valid_simplicial_group g /\ valid_simplicial_set B /\
     z IN group_carrier
            (FST (complex_of (chains (product_set B
                                        (group_simplicial_set
                                          g)))) k) /\
     y IN group_carrier (FST (complex_of (chains
       (group_simplicial_set g)))
                           q)
     ==> SND (complex_of (chains (product_set B
       (group_simplicial_set g))))
           (k + q) (product_action g B (k + q) (tensor_frag k q z y)) =
         frag_add
           (product_action g B ((k + q) - &1)
              (tensor_frag (k - &1) q
                 (SND (complex_of (chains (product_set B
                                             (group_simplicial_set g))))
                    k z) y))
           (frag_cmul (sign_power k)
              (product_action g B ((k + q) - &1)
                 (tensor_frag k (q - &1) z
                    (SND (complex_of (chains
                      (group_simplicial_set g))) q
                       y))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    VALID_SIMPLICIAL_GROUP_LAWS) THEN
  MP_TAC(SPECL [`g:simplicial_group`; `B:simplicial_set`]
    RIGHT_TRANSLATE_PRODUCT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`product_set B (group_simplicial_set g)`;
    `group_simplicial_set g`; `product_set B (group_simplicial_set g)`;
    `right_translate g`] SHUFFLE_PRODUCTS) THEN
  ASM_SIMP_TAC[VALID_PRODUCT_SET] THEN
  DISCH_THEN(MP_TAC o SPECL [`k:int`; `q:int`; `z:generator frag`;
    `y:generator frag`] o last o CONJUNCTS) THEN
  ASM_REWRITE_TAC[product_action]);;

(* FRAG_LINEAR_IN_TAC v: for a goal l = r between chains that are
   additive in the chain variable v, reduce it to the goal for
   v = frag_of a, with a new variable a; the additivity is shown by
   rewriting with ths *)
let FRAG_LINEAR_IN_TAC v ths =
  fun (asl,w as gl) ->
    let l,r = dest_eq w in
    let a = genvar (hd(snd(dest_type(type_of v)))) in
    let lin t =
      let th = BETA_RULE(ISPEC (mk_abs(v,t)) FRAG_EXTEND_OF_LINEAR) in
      MP th (prove(lhand(concl th),REWRITE_TAC ths)) in
    (MP_TAC(lin l) THEN MP_TAC(lin r) THEN
     DISCH_THEN(fun thr -> DISCH_THEN(fun thl ->
       GEN_REWRITE_TAC LAND_CONV [thl] THEN
       GEN_REWRITE_TAC RAND_CONV [thr])) THEN
     AP_THM_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN
     SPEC_TAC(a,a) THEN GEN_TAC) gl;;

(* R on tensors of chains: R ((w (x) x) (x) y) = w (x) (x . y) *)
let MODULE_ACTION_TENSOR = prove
 (`!g k q r s w x y.
     module_action g (tensor_frag k q (tensor_frag r s w x) y) =
     tensor_frag r (s + q) w
       (map_frag (algebra_product (simplicial_group_algebra g
                    (chains (group_simplicial_set g))))
          (s + q) (tensor_frag s q x y))`,
  let ths = [module_action; TENSOR_FRAG_CLAUSES; MAP_FRAG_ADDITIVE;
             FRAG_EXTEND_0; FRAG_EXTEND_SUB] in
  REPEAT GEN_TAC THEN
  FRAG_LINEAR_IN_TAC `w:generator frag` ths THEN
  FRAG_LINEAR_IN_TAC `x:generator frag` ths THEN
  FRAG_LINEAR_IN_TAC `y:generator frag` ths THEN
  REWRITE_TAC[TENSOR_FRAG_CLAUSES; module_action; FRAG_EXTEND_OF] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN REWRITE_TAC[]);;

(* R maps the chains of M (x) A of degree k + q to chains of M *)
let MODULE_ACTION_CARRIER = prove
 (`!g B k q z y.
     valid_simplicial_group g /\ valid_simplicial_set B /\
     z IN group_carrier
            (FST (complex_of (tensor_product (chains B)
                                (chains (group_simplicial_set
                                  g)))) k) /\
     y IN group_carrier (FST (complex_of (chains
       (group_simplicial_set g)))
                           q)
     ==> module_action g (tensor_frag k q z y) IN
         group_carrier
           (FST (complex_of (tensor_product (chains B)
                               (chains (group_simplicial_set
                                 g)))) (k + q))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    VALID_SIMPLICIAL_GROUP_LAWS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_ALGEBRA_PRODUCT) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (find_term ((=) `z:generator frag`)) (concl th))) THEN
  SPEC_TAC(`z:generator frag`,`z:generator frag`) THEN
  MATCH_MP_TAC TENSOR_CARRIER_INDUCT THEN
  SUBGOAL_THEN `!c c'. module_action g (frag_sub c c') =
    frag_sub (module_action g c) (module_action g c') /\
    module_action g frag_0 = frag_0`
  (fun th -> REWRITE_TAC[TENSOR_FRAG_CLAUSES; th]) THENL
   [REWRITE_TAC[module_action; FRAG_EXTEND_0; FRAG_EXTEND_SUB];
    ALL_TAC] THEN
  REPEAT(CONJ_TAC THENL [SIMP_TAC[CARRIER_COMPLEX_OF_CLOSED];
    ALL_TAC]) THEN
  MAP_EVERY X_GEN_TAC [`r:int`; `s:int`; `w:generator frag`;
    `x:generator frag`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[MODULE_ACTION_TENSOR; GSYM INT_ADD_ASSOC] THEN
  MATCH_MP_TAC TENSOR_FRAG_CARRIER THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`algebra_product (simplicial_group_algebra g
    (chains (group_simplicial_set g)))`; `s + q:int`;
    `tensor_frag s q x y`] MAP_FRAG_IN_CARRIER) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[valid_chain_map]) THEN
  ASM_SIMP_TAC[TENSOR_FRAG_CARRIER; INT_ADD_RID]);;

(* (d) the rule of Leibniz for R *)
let MODULE_ACTION_DERIVATION = prove
 (`!g B k q z y.
     valid_simplicial_group g /\ valid_simplicial_set B /\
     z IN group_carrier
            (FST (complex_of (tensor_product (chains B)
                                (chains (group_simplicial_set
                                  g)))) k) /\
     y IN group_carrier (FST (complex_of (chains
       (group_simplicial_set g)))
                           q)
     ==> SND (complex_of (tensor_product (chains B)
                            (chains (group_simplicial_set g))))
           (k + q) (module_action g (tensor_frag k q z y)) =
         frag_add
           (module_action g
              (tensor_frag (k - &1) q
                 (SND (complex_of (tensor_product (chains B)
                                     (chains
                                       (group_simplicial_set g)))) k z)
                 y))
           (frag_cmul (sign_power k)
              (module_action g
                 (tensor_frag k (q - &1) z
                    (SND (complex_of (chains
                      (group_simplicial_set g))) q
                       y))))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    VALID_SIMPLICIAL_GROUP_LAWS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_ALGEBRA_PRODUCT) THEN
  SUBGOAL_THEN `valid_complex (chains B) /\
    valid_complex (chains (group_simplicial_set g))` STRIP_ASSUME_TAC
  THENL [ASM_SIMP_TAC[VALID_CHAINS]; ALL_TAC] THEN
  SUBGOAL_THEN `!c c' k'. module_action g (frag_sub c c') =
    frag_sub (module_action g c) (module_action g c') /\
    module_action g frag_0 = frag_0 /\
    module_action g (frag_add c c') =
    frag_add (module_action g c) (module_action g c') /\
    module_action g (frag_cmul k' c) = frag_cmul k' (module_action g c)`
  (LABEL_TAC "L") THENL
   [REWRITE_TAC[module_action; FRAG_EXTEND_0; FRAG_EXTEND_SUB;
      FRAG_EXTEND_ADD; FRAG_EXTEND_CMUL];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (find_term ((=) `z:generator frag`)) (concl th))) THEN
  SPEC_TAC(`z:generator frag`,`z:generator frag`) THEN
  MATCH_MP_TAC TENSOR_CARRIER_INDUCT THEN
  USE_THEN "L" (fun th -> REWRITE_TAC[TENSOR_FRAG_CLAUSES;
    SND_COMPLEX_OF_CLAUSES; th]) THEN
  REPEAT(CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC FRAG_MODULE;
    ALL_TAC]) THEN
  MAP_EVERY X_GEN_TAC [`r:int`; `s:int`; `w:generator frag`;
    `x:generator frag`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (SUBST_ALL_TAC o SYM)
    STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `tensor_frag s q x y IN group_carrier (FST (complex_of
    (tensor_product (chains (group_simplicial_set g))
       (chains (group_simplicial_set g)))) (s + q))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[TENSOR_FRAG_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `map_frag (algebra_product (simplicial_group_algebra g
      (chains (group_simplicial_set g)))) (s + q) (tensor_frag
        s q x y) IN
    group_carrier (FST (complex_of (chains (group_simplicial_set g)))
      (s + q))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`algebra_product (simplicial_group_algebra g
      (chains (group_simplicial_set g)))`; `s + q:int`;
      `tensor_frag s q x y`] MAP_FRAG_IN_CARRIER) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[valid_chain_map]) THEN
    ASM_SIMP_TAC[INT_ADD_RID];
    ALL_TAC] THEN
  (* the rule of Leibniz for the product, which is (a) *)
  SUBGOAL_THEN
   `SND (complex_of (chains (group_simplicial_set g))) (s + q)
      (map_frag (algebra_product (simplicial_group_algebra g
         (chains (group_simplicial_set g)))) (s + q)
         (tensor_frag s q x y)) =
    map_frag (algebra_product (simplicial_group_algebra g
         (chains (group_simplicial_set g)))) ((s + q) - &1)
      (frag_add
         (tensor_frag (s - &1) q
            (SND (complex_of (chains (group_simplicial_set g))) s x) y)
         (frag_cmul (sign_power s)
            (tensor_frag s (q - &1) x
               (SND (complex_of (chains (group_simplicial_set g))) q
                  y))))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (find_term ((=) `valid_chain_map`)) (concl th))) THEN
    REWRITE_TAC[VALID_CHAIN_MAP_ALT] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`s + q:int`; `tensor_frag s q x y`] o
      CONJUNCT2 o CONJUNCT2) THEN
    ASM_SIMP_TAC[TENSOR_PRODUCT_DIFFERENTIAL];
    ALL_TAC] THEN
  REWRITE_TAC[MODULE_ACTION_TENSOR; GSYM INT_ADD_ASSOC] THEN
  ASM_SIMP_TAC[TENSOR_PRODUCT_DIFFERENTIAL] THEN
  USE_THEN "L" (fun th -> REWRITE_TAC[TENSOR_FRAG_CLAUSES; th]) THEN
  REWRITE_TAC[MODULE_ACTION_TENSOR; MAP_FRAG_CLAUSES;
    TENSOR_FRAG_CLAUSES; SIGN_POWER_ADD] THEN
  REWRITE_TAC[INT_ARITH `(s - &1) + q:int = (s + q) - &1 /\
    s + (q - &1):int = (s + q) - &1`] THEN
  CONV_TAC FRAG_MODULE);;

(* the j-th derivative of a monotone list into [n] is a monotone list
   into [n + j], j longer, and it repeats at t + j where the list
   repeats at t *)
let ITER_DERIVATIVE_MONOTONE = prove
 (`!j n mu.
     monotone_list n mu
     ==> monotone_list (n + &j) (ITER j derivative_monotone mu) /\
         list_length (ITER j derivative_monotone mu) =
         list_length mu + &j /\
         (!t. repeats_at mu t
              ==> repeats_at (ITER j derivative_monotone mu) (t + j))`,
  INDUCT_TAC THEN
  REWRITE_TAC[ITER; INT_ADD_RID; ADD_CLAUSES] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`n:int`; `mu:int list`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM INT_OF_NUM_SUC; INT_ADD_ASSOC] THEN
  ASM_SIMP_TAC[MONOTONE_LIST_DERIVATIVE;
    LIST_LENGTH_DERIVATIVE_MONOTONE] THEN
  REPEAT STRIP_TAC THEN
    REWRITE_TAC[derivative_monotone; REPEATS_AT_CONS] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:num`) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[repeats_at; LENGTH_MAP] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[EL_MAP; ARITH_RULE `SUC t < n ==> t < n`]);;

(* a term of a tensor whose first simplex comes from a list that repeats
   is 0 (Lemma "Actions" (e)) *)
let ACTION_REPEATS_TENSOR_ZERO = prove
 (`!X n u alpha t a b w.
     valid_simplicial_set X /\ abstract_member X n u /\
     monotone_list n alpha /\ repeats_at alpha t
     ==> tensor_pair_frag a b (abstract_action X n u alpha) w = frag_0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `u:abstract_simplex`;
    `alpha:int list`; `t:num`] ACTION_REPEATS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[tensor_pair_frag; ABSTRACT_FRAG_DEGENERATE_ONCE;
    TENSOR_FRAG_CLAUSES]);;

(* the j-th derivative of [0] is [0, ..., j] *)
let ITER_DERIVATIVE_IDENTITY = prove
 (`!j. ITER j derivative_monotone (identity_monotone (&0)) =
       identity_monotone (&j)`,
  INDUCT_TAC THEN REWRITE_TAC[ITER] THEN
  ASM_SIMP_TAC[DERIVATIVE_ELEMENTARY_MONOTONE; INT_POS;
    INT_OF_NUM_SUC]);;

(* phi_(n,r) = phi_(n-1,r-1)': mu' o [0, ..., N + 1] is
   (mu o [0, ..., N])' *)
let DERIVATIVE_FRONT_COMPOSE = prove
 (`!a N. &0 <= N /\ N < list_length a
         ==> compose_monotone (derivative_monotone a)
               (identity_monotone (N + &1)) =
             derivative_monotone (compose_monotone a
               (identity_monotone N))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM DERIVATIVE_ELEMENTARY_MONOTONE] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC DERIVATIVE_MONOTONE_COMPOSE THEN
  REWRITE_TAC[GSYM ALL_MEM; identity_monotone;
    LIST_INIT_PROPERTIES] THEN
  ASM_MESON_TAC[INT_ARITH `k < N + &1 /\ N < l ==> k < l:int`]);;

(* psi_(n,r) = delta^0 o psi_(n-1,r-1): mu' o [s + 1, ..., s + m] is
   mu o [s, ..., s + m - 1] with every value raised by one *)
let DERIVATIVE_BACK_COMPOSE = prove
 (`!a m s. &0 <= s /\ &0 <= m /\ s + m <= list_length a
           ==> compose_monotone (derivative_monotone a)
                 (list_init m (\k. (s + &1) + k)) =
               MAP (\x. x + &1)
                 (compose_monotone a (list_init m (\k. s + k)))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[compose_monotone; MAP_LIST_INIT] THEN
  MATCH_MP_TAC LIST_INIT_EQ THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[derivative_monotone] THEN
  REWRITE_TAC[INT_ARITH `(s + &1) + k = (s + k) + &1`] THEN
  ASM_SIMP_TAC[LIST_NTH_CONS; INT_LE_ADD] THEN
  MATCH_MP_TAC LIST_NTH_MAP THEN ASM_ARITH_TAC);;

(* sigma^0 o nu' o psi_(n,r) = nu o psi_(n-1,r-1) *)
let DEGENERACY_DERIVATIVE_BACK = prove
 (`!b q m s.
     monotone_list q b /\ &0 <= s /\ &0 <= m /\ s + m <= list_length b
     ==> compose_monotone
           (compose_monotone (degeneracy_monotone q (&0))
              (derivative_monotone b))
           (list_init m (\k. (s + &1) + k)) =
         compose_monotone b (list_init m (\k. s + k))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[compose_monotone; MAP_LIST_INIT] THEN
  MATCH_MP_TAC LIST_INIT_EQ THEN X_GEN_TAC `k:int` THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= s + k /\ s + k < list_length (b:int list)`
  STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `list_nth (derivative_monotone b) ((s + &1) + k) =
    list_nth b (s + k) + &1` ASSUME_TAC THENL
   [REWRITE_TAC[derivative_monotone;
      INT_ARITH `(s + &1) + k = (s + k) + &1`] THEN
    ASM_SIMP_TAC[LIST_NTH_CONS; LIST_NTH_MAP];
    ALL_TAC] THEN
  BETA_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) LIST_NTH_MAP o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[LIST_LENGTH_DERIVATIVE_MONOTONE] THEN ASM_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_binary "monotone_list" o concl)) THEN
  REWRITE_TAC[MONOTONE_LIST_INT] THEN
  DISCH_THEN(MP_TAC o SPEC `s + k:int` o CONJUNCT1 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[degeneracy_monotone] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) (CONJUNCT1(CONJUNCT2
    (SPEC_ALL LIST_INIT_PROPERTIES))) o lhand o snd) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_ARITH_TAC);;

(* 0_q o phi_(n,r) repeats at 0 for r >= 1 *)
let CONSTANT_FRONT_REPEATS = prove
 (`!q r. &1 <= r /\ r <= q
         ==> monotone_list (&0)
               (compose_monotone (list_init (q + &1) (\k. &0))
                  (identity_monotone r)) /\
             repeats_at
               (compose_monotone (list_init (q + &1) (\k. &0))
                  (identity_monotone r)) 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[identity_monotone] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) COMPOSE_LIST_INIT o
    rand o lhand o snd) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  BETA_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`&0:int`; `r + &1:int`; `\k:int. &0:int`]
      MONOTONE_LIST_INIT_RANGE) THEN
    REWRITE_TAC[INT_LE_REFL] THEN ANTS_TAC THENL
     [ASM_ARITH_TAC; SIMP_TAC[]];
    REWRITE_TAC[REPEATS_AT_INT] THEN
    SUBGOAL_THEN `&0 <= r + &1 /\ &0 + &1 < r + &1 /\ &0 < r + &1 /\
      &0 <= &0 /\ &0 <= &0 + &1` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ASM_SIMP_TAC[LIST_INIT_PROPERTIES]]]);;

(* (sigma^0 o mu') o phi_(n,r) repeats at 0 for r >= 1, for a
   surjection mu *)
let DEGENERACY_FRONT_REPEATS = prove
 (`!p a r.
     &0 <= p /\ monotone_list p a /\ surjective_onto p a /\
     &1 <= r /\ r <= list_length a
     ==> monotone_list p
           (compose_monotone
              (compose_monotone (degeneracy_monotone p (&0))
                 (derivative_monotone a))
              (identity_monotone r)) /\
         repeats_at
           (compose_monotone
              (compose_monotone (degeneracy_monotone p (&0))
                 (derivative_monotone a))
              (identity_monotone r)) 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:int`; `&0`] DEGENERACY_MONOTONE_LIST) THEN
  ASM_REWRITE_TAC[INT_LE_REFL] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:int`; `a:int list`] MONOTONE_LIST_DERIVATIVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `monotone_list p (compose_monotone
    (degeneracy_monotone p (&0)) (derivative_monotone a))` ASSUME_TAC
  THENL
   [MATCH_MP_TAC MONOTONE_LIST_COMPOSE THEN
    ASM_REWRITE_TAC[INT_ARITH `(p + &2) - &1 = p + &1`];
    ALL_TAC] THEN
  MP_TAC(SPECL [`list_length (a:int list)`; `r:int`]
    IDENTITY_MONOTONE_FACTS) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MONOTONE_LIST_COMPOSE THEN
    ASM_REWRITE_TAC[COMPOSE_MONOTONE_INT;
      LIST_LENGTH_DERIVATIVE_MONOTONE;
      INT_ARITH `(a + &1) - &1 = a`];
    ALL_TAC] THEN
  SUBGOAL_THEN `list_nth (a:int list) (&0) = &0` ASSUME_TAC THENL
   [REWRITE_TAC[list_nth; NUM_OF_INT_OF_NUM] THEN
    ASM_MESON_TAC[SURJECTIVE_HEAD_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= list_length (a:int list)` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REPEATS_AT_INT; COMPOSE_MONOTONE_INT] THEN
  ASM_SIMP_TAC[COMPOSE_MONOTONE_INT; identity_monotone;
    LIST_INIT_PROPERTIES; LIST_LENGTH_DERIVATIVE_MONOTONE;
    INT_ARITH `&1 <= r ==> &0 <= r + &1 /\ &0 + &1 < r + &1 /\
      &0 < r + &1`;
    INT_ARITH `&1 <= l ==> &0 < l + &1 /\ &0 + &1 < l + &1`;
    INT_LE_REFL; INT_ARITH `&0 <= &0 + &1`] THEN
  REWRITE_TAC[derivative_monotone] THEN
  SIMP_TAC[LIST_NTH_CONS; INT_LE_REFL] THEN
  ASM_SIMP_TAC[LIST_NTH_MAP; INT_LE_REFL;
    INT_ARITH `&1 <= l ==> &0 < l`] THEN
  REWRITE_TAC[degeneracy_monotone; INT_ADD_LID] THEN
  ASM_SIMP_TAC[LIST_INIT_PROPERTIES; INT_LE_REFL; INT_POS;
    INT_ARITH `&0 <= p ==> &0 < p + &2 /\ &1 < p + &2`] THEN
  CONV_TAC INT_REDUCE_CONV);;

(* the linear extension of a finite sum of functions is the sum of the
   linear extensions *)
let FRAG_EXTEND_ITLIST_SWAP = prove
 (`!(G:A->B->C frag) l c.
     frag_extend (\x. ITLIST (\i d. frag_add (G x i) d) l frag_0) c =
     ITLIST (\i d. frag_add (frag_extend (\x. G x i) c) d) l frag_0`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ITLIST] THENL
   [GEN_TAC THEN MATCH_MP_TAC FRAG_EXTEND_EQ_0 THEN REWRITE_TAC[];
    ASM_REWRITE_TAC[FRAG_EXTEND_POINTWISE]]);;

(* an additive map of chains commutes with finite sums *)
let ADDITIVE_ITLIST_SUM = prove
 (`!(L:A frag->B frag).
     L frag_0 = frag_0 /\ (!a b. L (frag_add a b) = frag_add
       (L a) (L b))
     ==> !(h:C->A frag) l.
           L (ITLIST (\i c. frag_add (h i) c) l frag_0) =
           ITLIST (\i c. frag_add (L (h i)) c) l frag_0`,
  GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[ITLIST]);;

(* a sum over [0, ..., m] whose terms above p are 0 is the sum over
   [0, ..., p] *)
let ITLIST_LIST_INIT_TRUNCATE = prove
 (`!(g:int->A frag) p m.
     &0 <= p /\ p <= m /\ (!r. p < r /\ r <= m ==> g r = frag_0)
     ==> ITLIST (\r c. frag_add (g r) c) (list_init (m + &1) (\r. r))
           frag_0 =
         ITLIST (\r c. frag_add (g r) c) (list_init (p + &1) (\r. r))
           frag_0`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  REWRITE_TAC[GSYM INT_FORALL_POS] THEN
  X_GEN_TAC `P:num` THEN REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `?M. m = &M` (CHOOSE_THEN SUBST_ALL_TAC) THENL
   [EXISTS_TAC `num_of_int m` THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC INT_OF_NUM_OF_INT THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_OF_NUM_LE; IMP_IMP]) THEN
  REWRITE_TAC[INT_OF_NUM_ADD; LIST_INIT_OF_NUM] THEN
  POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN
  SPEC_TAC(`M:num`,`M:num`) THEN INDUCT_TAC THENL
   [SIMP_TAC[ARITH_RULE `P <= 0 ==> P = 0`]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `P = SUC M` THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ARITH_RULE `SUC M + 1 = SUC (M + 1)`] THEN
  REWRITE_TAC[list_init_num; ITLIST_APPEND; ITLIST] THEN
  FIRST_X_ASSUM(fun th -> MP_TAC th THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC]) THEN
  ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `&(M + 1):int`) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_LT; INT_OF_NUM_LE] THEN ASM_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[FRAG_MODULE `frag_add frag_0 frag_0 = frag_0:A frag`]);;

(* the identity of operators of Lemma "The Alexander-Whitney map is
   linear": with phi_(n,r) = [0, ..., r], psi_(n,r) = [r, ..., n], the
   j-th derivative as ITER j derivative_monotone and the raise by j as
   MAP (\x. x + &j) *)
let AW_SHUFFLE_IDENTITY = prove
 (`!g B j p q r u v y.
     valid_simplicial_group g /\ valid_simplicial_set B /\
     &0 <= p /\ &0 <= q /\ &0 <= r /\ r <= p + q /\
     abstract_member B (p + &j) u /\
     abstract_member (group_simplicial_set g) (p + &j) v /\
     abstract_member (group_simplicial_set g) q y
     ==> frag_extend (\(mu,nu).
           tensor_pair_frag (r + &j) ((p + q) - r)
             (abstract_action B (p + &j) u
                (ITER j derivative_monotone
                   (compose_monotone mu (identity_monotone r))))
             (simplicial_product g ((p + q) - r)
                (abstract_action (group_simplicial_set g) (p + &j) v
                   (MAP (\x. x + &j)
                      (compose_monotone mu
                         (list_init (((p + q) - r) + &1) (\k. r + k)))))
                (abstract_action (group_simplicial_set g) q y
                   (compose_monotone nu
                      (list_init (((p + q) - r) + &1) (\k. r + k))))))
           (shuffle_family p q) =
         frag_extend (\(kap,lam).
           tensor_pair_frag (r + &j) ((p + q) - r)
             (abstract_action B (p + &j) u (identity_monotone (r + &j)))
             (simplicial_product g ((p + q) - r)
                (abstract_action (group_simplicial_set g) (p + &j) v
                   (compose_monotone
                      (list_init ((p - r) + &1) (\k. (r + &j) + k))
                      kap))
                (abstract_action (group_simplicial_set g) q y lam)))
           (shuffle_family (p - r) q)`,
  GEN_TAC THEN GEN_TAC THEN
  SUBGOAL_THEN
   `!q y. valid_simplicial_group g /\ valid_simplicial_set B /\
          &0 <= q /\ abstract_member (group_simplicial_set g) q y
          ==> !N j p u v.
       &0 <= p /\ (&N) <= p + q /\
       abstract_member B (p + &j) u /\
       abstract_member (group_simplicial_set g) (p + &j) v
       ==> frag_extend (\(mu,nu).
               tensor_pair_frag ((&N) + &j) ((p + q) - (&N))
                 (abstract_action B (p + &j) u
                    (ITER j derivative_monotone
                       (compose_monotone mu (identity_monotone (&N)))))
                 (simplicial_product g ((p + q) - (&N))
                    (abstract_action (group_simplicial_set g) (p + &j) v
                       (MAP (\x. x + &j)
                          (compose_monotone mu
                             (list_init (((p + q) - (&N)) + &1) (\k.
                               (&N) + k)))))
                    (abstract_action (group_simplicial_set g) q y
                       (compose_monotone nu
                          (list_init (((p + q) - (&N)) + &1) (\k.
                            (&N) + k))))))
               (shuffle_family p q) =
             frag_extend (\(kap,lam).
               tensor_pair_frag ((&N) + &j) ((p + q) - (&N))
                 (abstract_action B (p + &j) u (identity_monotone
                   ((&N) + &j)))
                 (simplicial_product g ((p + q) - (&N))
                    (abstract_action (group_simplicial_set g) (p + &j) v
                       (compose_monotone
                          (list_init ((p - (&N)) + &1) (\k.
                            ((&N) + &j) + k))
                          kap))
                    (abstract_action (group_simplicial_set g) q y lam)))
               (shuffle_family (p - (&N)) q)`
  (fun th -> REPEAT GEN_TAC THEN STRIP_TAC THEN
     MP_TAC(SPECL [`q:int`; `y:abstract_simplex`] th) THEN
     ASM_REWRITE_TAC[] THEN
     DISCH_THEN(MP_TAC o SPECL [`num_of_int r`; `j:num`; `p:int`;
       `u:abstract_simplex`; `v:abstract_simplex`]) THEN
     ASM_SIMP_TAC[INT_OF_NUM_OF_INT]) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    VALID_SIMPLICIAL_GROUP_LAWS) THEN
  INDUCT_TAC THENL
   [(* r = 0: the two sums are equal term by term *)
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[INT_ADD_LID; INT_SUB_RZERO; GSYM identity_monotone] THEN
    MATCH_MP_TAC FRAG_EXTEND_EQ THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`mu:int list`; `nu:int list`] THEN
      DISCH_TAC THEN
    CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
    MP_TAC(SPECL [`p:int`; `q:int`; `mu:int list`; `nu:int list`]
      SHUFFLE_FAMILY_SUPPORT) THEN
    ASM_REWRITE_TAC[shuffle_pair] THEN STRIP_TAC THEN
    SUBGOAL_THEN `compose_monotone mu (identity_monotone (p + q)) = mu
      /\
      compose_monotone nu (identity_monotone (p + q)) = nu`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[COMPOSE_MONOTONE_IDENTITY;
        INT_ARITH `(a + &1) - &1 = a`];
      ALL_TAC] THEN
    SUBGOAL_THEN `compose_monotone mu (identity_monotone (&0)) =
      identity_monotone (&0)` ASSUME_TAC THENL
     [REWRITE_TAC[identity_monotone; compose_monotone;
       MAP_LIST_INIT] THEN
      MATCH_MP_TAC LIST_INIT_EQ THEN X_GEN_TAC `k:int` THEN
      DISCH_THEN(fun th -> SUBST1_TAC(INT_ARITH
        (mk_imp(concl th,`k:int = &0`)) |> C MP th)) THEN
      REWRITE_TAC[list_nth; NUM_OF_INT_OF_NUM] THEN
      ASM_MESON_TAC[SURJECTIVE_HEAD_ZERO];
      ALL_TAC] THEN
    SUBGOAL_THEN `MAP (\x. x + &j) mu =
      compose_monotone (list_init (p + &1) (\k. &j + k)) mu`
    ASSUME_TAC THENL
     [REWRITE_TAC[compose_monotone] THEN MATCH_MP_TAC MAP_EQ THEN
      UNDISCH_TAC `monotone_list p mu` THEN
        REWRITE_TAC[monotone_list] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
      MATCH_MP_TAC MONO_ALL THEN REPEAT STRIP_TAC THEN
      RULE_ASSUM_TAC BETA_RULE THEN BETA_TAC THEN
      W(MP_TAC o PART_MATCH (lhand o rand) (CONJUNCT1(CONJUNCT2
        (SPEC_ALL LIST_INIT_PROPERTIES))) o rand o snd) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
      INT_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[ITER_DERIVATIVE_IDENTITY];
    ALL_TAC] THEN
  POP_ASSUM(LABEL_TAC "IH") THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN
    STRIP_TAC THEN
  ASM_CASES_TAC `p = &0` THENL
   [(* r >= 1, p = 0: both sides are 0 *)
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    ASM_SIMP_TAC[SHUFFLE_FAMILY_NEGATIVE; FRAG_EXTEND_0;
      INT_ARITH `&0 - (&N + &1) < &0`] THEN
    ASM_SIMP_TAC[shuffle_family; SHUFFLE_OPERATOR_ZERO;
      FRAG_EXTEND_OF] THEN
    CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
    MATCH_MP_TAC ACTION_REPEATS_TENSOR_ZERO THEN
    EXISTS_TAC `0 + j` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`q:int`; `&N + &1`] CONSTANT_FRONT_REPEATS) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
    MP_TAC(SPECL [`j:num`; `&0`; `compose_monotone
      (list_init (q + &1) (\k. &0)) (identity_monotone (&N + &1))`]
      ITER_DERIVATIVE_MONOTONE) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= p` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`p:int`; `q:int`] SHUFFLE_FAMILY_RECURSION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC
    (LAND_CONV o RAND_CONV) [th]) THEN
  REWRITE_TAC[FRAG_EXTEND_ADD; FRAG_EXTEND_CMUL] THEN
  MATCH_MP_TAC(prove
   (`!a b r s. a = r /\ b = frag_0
               ==> frag_add a (frag_cmul s b) = (r:generator frag)`,
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC FRAG_MODULE)) THEN
  REWRITE_TAC[operator_then; FRAG_EXTEND_OF] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  REWRITE_TAC[operator_derivative; FRAG_EXTEND_FRAG_EXTEND] THEN
  CONJ_TAC THENL
   [(* the first kind: the left side for (r - 1, j + 1, p - 1) *)
    USE_THEN "IH" (MP_TAC o SPECL [`SUC j`; `p - &1`;
      `u:abstract_simplex`; `v:abstract_simplex`]) THEN
    REWRITE_TAC[GSYM INT_OF_NUM_SUC;
      INT_ARITH `(p - &1) + (&j + &1) = p + &j`;
      INT_ARITH `&N + (&j + &1) = (&N + &1) + &j`;
      INT_ARITH `((p - &1) + q) - &N = (p + q) - (&N + &1)`;
      INT_ARITH `(p - &1) - &N = p - (&N + &1)`] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC FRAG_EXTEND_EQ THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`a:int list`; `b:int list`] THEN DISCH_TAC THEN
    CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
    REWRITE_TAC[FRAG_EXTEND_OF] THEN
    CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
    MP_TAC(SPECL [`p - &1`; `q:int`; `a:int list`; `b:int list`]
      SHUFFLE_FAMILY_SUPPORT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[shuffle_pair;
      INT_ARITH `((p - &1) + q) + &1 = p + q`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `compose_monotone (identity_monotone p)
      (derivative_monotone a) = derivative_monotone a` SUBST1_TAC THENL
     [MP_TAC(SPECL [`p - &1`;
       `a:int list`] MONOTONE_LIST_DERIVATIVE) THEN
      ASM_REWRITE_TAC[INT_SUB_ADD] THEN
      MESON_TAC[COMPOSE_MONOTONE_IDENTITY];
      ALL_TAC] THEN
    (* phi_(n,r) = phi_(n-1,r-1)' *)
    MP_TAC(SPECL [`a:int list`; `&N`] DERIVATIVE_FRONT_COMPOSE) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[ITER_ALT] THEN
    (* psi_(n,r) = delta^0 o psi_(n-1,r-1) *)
    MP_TAC(SPECL [`a:int list`; `((p + q) - (&N + &1)) + &1`; `&N`]
      DERIVATIVE_BACK_COMPOSE) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(SPECL [`b:int list`; `q:int`; `((p + q) - (&N + &1)) + &1`;
      `&N`] DEGENERACY_DERIVATIVE_BACK) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[GSYM MAP_o; o_DEF;
      INT_ARITH `(x + &1) + y = x + y + &1`];
    (* the second kind: the first list begins with 0, 0 *)
    MATCH_MP_TAC FRAG_EXTEND_EQ_0 THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`a:int list`; `b:int list`] THEN DISCH_TAC THEN
    CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
    REWRITE_TAC[FRAG_EXTEND_OF] THEN
    CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
    ASM_CASES_TAC `q = &0` THENL
     [UNDISCH_TAC `(a,b) IN frag_support (shuffle_family p
       (q - &1))` THEN
      ASM_SIMP_TAC[SHUFFLE_FAMILY_NEGATIVE; FRAG_SUPPORT_0;
        NOT_IN_EMPTY;
        INT_ARITH `&0 - &1 < &0`];
      ALL_TAC] THEN
    MP_TAC(SPECL [`p:int`; `q - &1`; `a:int list`; `b:int list`]
      SHUFFLE_FAMILY_SUPPORT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[shuffle_pair;
      INT_ARITH `(p + (q - &1)) + &1 = p + q`] THEN
    STRIP_TAC THEN
    MATCH_MP_TAC ACTION_REPEATS_TENSOR_ZERO THEN
    EXISTS_TAC `0 + j` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`p:int`; `a:int list`; `&N + &1`]
      DEGENERACY_FRONT_REPEATS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN
      ASM_ARITH_TAC; STRIP_TAC] THEN
    MP_TAC(SPECL [`j:num`; `p:int`; `compose_monotone
      (compose_monotone (degeneracy_monotone p (&0))
         (derivative_monotone a)) (identity_monotone (&N + &1))`]
      ITER_DERIVATIVE_MONOTONE) THEN
    ASM_SIMP_TAC[]]);;

(* Lemma "The Alexander-Whitney map is linear" on a pair and an
   abstract member: f rho (z (x) y) = R (f z (x) y) *)
let AW_LINEAR_PAIRS = prove
 (`!g B p q u v y.
     valid_simplicial_group g /\ valid_simplicial_set B /\
     abstract_member B p u /\
     abstract_member (group_simplicial_set g) p v /\
     abstract_member (group_simplicial_set g) q y
     ==> map_frag (alexander_whitney B (group_simplicial_set g)
                     (chains (product_set B (group_simplicial_set g)))
                     (tensor_product (chains B)
                        (chains (group_simplicial_set g))))
           (p + q)
           (product_action g B (p + q)
              (tensor_frag p q (pair_frag u v) (abstract_frag y))) =
         module_action g
           (tensor_frag p q
              (map_frag (alexander_whitney B (group_simplicial_set g)
                           (chains (product_set B
                             (group_simplicial_set g)))
                           (tensor_product (chains B)
                              (chains (group_simplicial_set g)))) p
                 (pair_frag u v))
              (abstract_frag y))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    VALID_SIMPLICIAL_GROUP_LAWS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_ALGEBRA_PRODUCT) THEN
  SUBGOAL_THEN `&0 <= p /\ &0 <= q` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ABSTRACT_MEMBER_DIMENSION]; ALL_TAC] THEN
  (* the right side: the sum over r <= p *)
  ASM_SIMP_TAC[ALEXANDER_WHITNEY_EVAL] THEN
  REWRITE_TAC[tensor_eval; aw_operator; FRAG_EXTEND_ITLIST_SUM;
    FRAG_EXTEND_OF] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  MP_TAC(INST_TYPE [`:int`,`:C`] (ISPECL [`\x. module_action g
    (tensor_frag p q x (abstract_frag y))`] ADDITIVE_ITLIST_SUM)) THEN
  BETA_TAC THEN ANTS_TAC THENL
   [REWRITE_TAC[TENSOR_FRAG_CLAUSES; module_action; FRAG_EXTEND_0;
      FRAG_EXTEND_ADD];
    DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  (* the left side, as the sum over r of the left sides for j = 0 *)
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `ITLIST (\r c. frag_add
      (frag_extend (\(mu,nu).
         tensor_pair_frag r ((p + q) - r)
           (abstract_action B p u
              (compose_monotone mu (identity_monotone r)))
           (simplicial_product g ((p + q) - r)
              (abstract_action (group_simplicial_set g) p v
                 (compose_monotone mu
                    (list_init (((p + q) - r) + &1) (\k. r + k))))
              (abstract_action (group_simplicial_set g) q y
                 (compose_monotone nu
                    (list_init (((p + q) - r) + &1) (\k. r + k))))))
         (shuffle_family p q)) c)
      (list_init ((p + q) + &1) (\r. r)) frag_0` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[PRODUCT_ACTION_PAIRS; MAP_FRAG_FRAG_EXTEND] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `frag_extend (\x. ITLIST (\r c. frag_add
        ((\(mu,nu).
           tensor_pair_frag r ((p + q) - r)
             (abstract_action B p u
                (compose_monotone mu (identity_monotone r)))
             (simplicial_product g ((p + q) - r)
                (abstract_action (group_simplicial_set g) p v
                   (compose_monotone mu
                      (list_init (((p + q) - r) + &1) (\k. r + k))))
                (abstract_action (group_simplicial_set g) q y
                   (compose_monotone nu
                      (list_init (((p + q) - r) + &1) (\k.
                        r + k)))))) x) c)
      (list_init ((p + q) + &1) (\r. r)) frag_0)
        (shuffle_family p q)` THEN
    CONJ_TAC THENL
     [ALL_TAC; REWRITE_TAC[FRAG_EXTEND_ITLIST_SWAP; ETA_AX]] THEN
    MATCH_MP_TAC FRAG_EXTEND_EQ THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`alpha:int list`; `beta:int list`] THEN
    DISCH_TAC THEN CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
    MP_TAC(SPECL [`p:int`; `q:int`; `alpha:int list`; `beta:int list`]
      SHUFFLE_FAMILY_SUPPORT) THEN
    ASM_REWRITE_TAC[shuffle_pair] THEN STRIP_TAC THEN
    MAP_EVERY (fun (x,n,a,l) ->
      MP_TAC(ISPECL [x; n; a; l] ACTION_MEMBER))
     [`B:simplicial_set`,`p:int`,`u:abstract_simplex`,`alpha:int list`;
      `group_simplicial_set g`,`p:int`,`v:abstract_simplex`,
        `alpha:int list`;
      `group_simplicial_set g`,`q:int`,`y:abstract_simplex`,
        `beta:int list`] THEN
    ASM_REWRITE_TAC[INT_ARITH `(a + &1) - &1 = a`] THEN
    REPEAT DISCH_TAC THEN
    ASM_SIMP_TAC[ALEXANDER_WHITNEY_EVAL] THEN
    REWRITE_TAC[tensor_eval; aw_operator; FRAG_EXTEND_ITLIST_SUM;
      FRAG_EXTEND_OF] THEN
    CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
    MATCH_MP_TAC ITLIST_FRAG_SUM_EQ THEN
      REWRITE_TAC[MEM_LIST_INIT_ID] THEN
    X_GEN_TAC `r:int` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`p + q:int`; `r:int`] IDENTITY_MONOTONE_FACTS) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
    MP_TAC(ISPECL [`p + q:int`; `((p + q) - r) + &1`; `\k:int. r + k`]
      MONOTONE_LIST_INIT_RANGE) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
    ASM_REWRITE_TAC[INT_ARITH `(a + &1) - &1 = a`] THEN
    MP_TAC(SPECL [`B:simplicial_set`; `p:int`; `u:abstract_simplex`;
      `alpha:int list`; `identity_monotone r`] ACTION_COMPOSE) THEN
    ASM_REWRITE_TAC[INT_ARITH `(a + &1) - &1 = a`] THEN
    DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[SIMPLICIAL_GROUP_ACTION_PRODUCT] THEN
    ASM_REWRITE_TAC[INT_ARITH `(a + &1) - &1 = a`] THEN
    MAP_EVERY (fun (n,a,l) ->
      MP_TAC(ISPECL [`group_simplicial_set g`; n; a; l;
        `list_init (((p + q) - r) + &1) (\k:int. r + k)`]
          ACTION_COMPOSE))
     [`p:int`,`v:abstract_simplex`,`alpha:int list`;
      `q:int`,`y:abstract_simplex`,`beta:int list`] THEN
    ASM_REWRITE_TAC[INT_ARITH `(a + &1) - &1 = a`] THEN
    REPEAT(DISCH_THEN SUBST1_TAC) THEN REFL_TAC;
    (* the identity of operators for j = 0, for every r *)
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `ITLIST (\r c. frag_add
      (frag_extend (\(kap,lam).
           tensor_pair_frag r ((p + q) - r)
             (abstract_action B p u (identity_monotone r))
             (simplicial_product g ((p + q) - r)
                (abstract_action (group_simplicial_set g) p v
                   (compose_monotone
                      (list_init ((p - r) + &1) (\k. r + k)) kap))
                (abstract_action (group_simplicial_set g) q y lam)))
         (shuffle_family (p - r) q)) c)
      (list_init ((p + q) + &1) (\r. r)) frag_0` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ITLIST_FRAG_SUM_EQ THEN
       REWRITE_TAC[MEM_LIST_INIT_ID] THEN
      X_GEN_TAC `r:int` THEN STRIP_TAC THEN
      MP_TAC(SPECL [`g:simplicial_group`; `B:simplicial_set`; `0`;
        `p:int`; `q:int`; `r:int`; `u:abstract_simplex`;
        `v:abstract_simplex`; `y:abstract_simplex`]
          AW_SHUFFLE_IDENTITY) THEN
      ASM_REWRITE_TAC[ITER; INT_ADD_RID; MAP_ID] THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[]];
      ALL_TAC] THEN
    (* the terms r > p are 0 *)
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `ITLIST (\r c. frag_add
      (frag_extend (\(kap,lam).
           tensor_pair_frag r ((p + q) - r)
             (abstract_action B p u (identity_monotone r))
             (simplicial_product g ((p + q) - r)
                (abstract_action (group_simplicial_set g) p v
                   (compose_monotone
                      (list_init ((p - r) + &1) (\k. r + k)) kap))
                (abstract_action (group_simplicial_set g) q y lam)))
         (shuffle_family (p - r) q)) c)
      (list_init (p + &1) (\r. r)) frag_0` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ITLIST_LIST_INIT_TRUNCATE THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[SHUFFLE_FAMILY_NEGATIVE; FRAG_EXTEND_0;
        INT_ARITH `p < r ==> p - r < &0`];
      ALL_TAC] THEN
    (* R (f z (x) y) by Lemma "The product and the actions" (a) *)
    MATCH_MP_TAC ITLIST_FRAG_SUM_EQ THEN
      REWRITE_TAC[MEM_LIST_INIT_ID] THEN
    X_GEN_TAC `r:int` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`p:int`; `r:int`] IDENTITY_MONOTONE_FACTS) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
    MP_TAC(ISPECL [`p:int`; `(p - r) + &1`; `\k:int. r + k`]
      MONOTONE_LIST_INIT_RANGE) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
    ASM_REWRITE_TAC[INT_ARITH `(a + &1) - &1 = a`] THEN
    REWRITE_TAC[tensor_pair_frag; MODULE_ACTION_TENSOR] THEN
    REWRITE_TAC[GSYM tensor_pair_frag] THEN
    MP_TAC(ISPECL [`group_simplicial_set g`; `p:int`;
      `v:abstract_simplex`; `list_init ((p - r) + &1) (\k:int. r + k)`]
      ACTION_MEMBER) THEN
    ASM_REWRITE_TAC[INT_ARITH `(a + &1) - &1 = a`] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN
    REWRITE_TAC[tensor_pair_frag; TENSOR_FRAG_CLAUSES] THEN
    MATCH_MP_TAC FRAG_EXTEND_EQ THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`kap:int list`; `lam:int list`] THEN
    DISCH_TAC THEN CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
    MP_TAC(SPECL [`p - r:int`; `q:int`; `kap:int list`; `lam:int list`]
      SHUFFLE_FAMILY_SUPPORT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[shuffle_pair] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(p - r) + q:int = (p + q) - r` SUBST1_TAC THENL
     [INT_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`group_simplicial_set g`; `p:int`;
      `v:abstract_simplex`;
      `list_init ((p - r) + &1) (\k:int. r + k)`; `kap:int list`]
      ACTION_COMPOSE) THEN
    ASM_REWRITE_TAC[INT_ARITH `(a + &1) - &1 = a`] THEN
    DISCH_THEN SUBST1_TAC THEN REFL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Lemma "The Alexander-Whitney map is linear".                              *)
(* ------------------------------------------------------------------------- *)

(* f rho (z (x) y) = R (f z (x) y), with f the Alexander-Whitney map of B
   and F (the identity of operators of the blueprint is proved on the
   way) *)
let ALEXANDER_WHITNEY_LINEAR = prove
 (`!g B k q z y.
     valid_simplicial_group g /\ valid_simplicial_set B /\
     z IN group_carrier
            (FST (complex_of (chains (product_set B
                                        (group_simplicial_set
                                          g)))) k) /\
     y IN group_carrier (FST (complex_of (chains
       (group_simplicial_set g)))
                           q)
     ==> map_frag (alexander_whitney B (group_simplicial_set g)
                     (chains (product_set B (group_simplicial_set g)))
                     (tensor_product (chains B)
                        (chains (group_simplicial_set g))))
           (k + q) (product_action g B (k + q) (tensor_frag k q z y)) =
         module_action g
           (tensor_frag k q
              (map_frag (alexander_whitney B (group_simplicial_set g)
                           (chains (product_set B
                             (group_simplicial_set g)))
                           (tensor_product (chains B)
                              (chains (group_simplicial_set g)))) k z)
              y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    VALID_SIMPLICIAL_GROUP_LAWS) THEN
  MP_TAC(ISPECL
   [`chains (product_set B (group_simplicial_set g))`;
    `chains (group_simplicial_set g)`; `k:int`; `q:int`;
    `\x y. map_frag (alexander_whitney B (group_simplicial_set g)
                       (chains (product_set B (group_simplicial_set g)))
                       (tensor_product (chains B)
                          (chains (group_simplicial_set g))))
             (k + q) (product_action g B (k + q) (tensor_frag
               k q x y))`;
    `\x y. module_action g
             (tensor_frag k q
                (map_frag (alexander_whitney B (group_simplicial_set g)
                             (chains (product_set B
                                        (group_simplicial_set g)))
                             (tensor_product (chains B)
                                (chains (group_simplicial_set g)))) k x)
                y)`] CARRIER_BILINEAR_EQ) THEN
  BETA_TAC THEN ANTS_TAC THENL
   [ALL_TAC; DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `!n x x'. product_action g B n (frag_sub x x') =
    frag_sub (product_action g B n x) (product_action g B n x') /\
    module_action g (frag_sub x x') =
    frag_sub (module_action g x) (module_action g x')`
  (fun th -> REWRITE_TAC[th; TENSOR_FRAG_CLAUSES;
    MAP_FRAG_CLAUSES]) THENL
   [REWRITE_TAC[product_action; shuffle_map_frag; pair_map_frag;
      module_action; MAP_FRAG_ADDITIVE; FRAG_EXTEND_SUB];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:generator`; `b:generator`] THEN
  REWRITE_TAC[CHAINS_MEMBER; PRODUCT_SET_PARTS] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `s:simplex` (CONJUNCTS_THEN2 SUBST1_TAC
      (X_CHOOSE_THEN `u:abstract_simplex` (X_CHOOSE_THEN
        `v:abstract_simplex` STRIP_ASSUME_TAC))))
    (X_CHOOSE_THEN `t:simplex` STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[GSYM(CONJUNCT1 TENSOR_FRAG_CLAUSES)] THEN
  SUBGOAL_THEN `frag_of (Gmsm (Crpr u v)) = pair_frag u v` SUBST1_TAC
  THENL
   [MATCH_MP_TAC(CONJUNCT1 GENERATORS_AS_PAIRS) THEN
    MAP_EVERY EXISTS_TAC [`B:simplicial_set`; `group_simplicial_set g`;
      `k:int`] THEN
    ASM_REWRITE_TAC[PRODUCT_SET_PARTS; injectivity "simplex"] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `frag_of (Gmsm t) = abstract_frag (abstract_simplex t)`
  SUBST1_TAC THENL
   [REWRITE_TAC[abstract_simplex; abstract_frag;
     degeneracy_is_identity];
    ALL_TAC] THEN
  MATCH_MP_TAC AW_LINEAR_PAIRS THEN
  ASM_REWRITE_TAC[ABSTRACT_SIMPLEX_MEMBER]);;

(* where gamma . mu does not repeat, for a shuffle pair (mu, nu): nu
   repeats, mu steps by one, and gamma does not repeat at the value of
   mu (the "only if" of the proof of Lemma "Triples with a common
   repeat") *)
let COMPOSE_SHUFFLE_NOT_REPEATS = prove
 (`!p q gam mu nu t.
     shuffle_pair p q mu nu /\ &t < p + q /\
     ~repeats_at (compose_monotone gam mu) t
     ==> repeats_at nu t /\ &0 <= EL t mu /\
         EL (SUC t) mu = EL t mu + &1 /\
         ~repeats_at gam (num_of_int (EL t mu))`,
  REWRITE_TAC[shuffle_pair; list_length] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~repeats_at mu t` ASSUME_TAC THENL
   [ASM_MESON_TAC[REPEATS_AT_COMPOSE]; ALL_TAC] THEN
  SUBGOAL_THEN `SUC t < LENGTH (mu:int list)` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`&t < p + q:int`;
      `&(LENGTH (mu:int list)) = (p + q) + &1`] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_LT; GSYM INT_OF_NUM_SUC] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= EL t (mu:int list)` ASSUME_TAC THENL
   [ASM_MESON_TAC[MONOTONE_LIST_EL; ARITH_RULE `SUC t < n ==> t < n`];
    ALL_TAC] THEN
  SUBGOAL_THEN `EL (SUC t) mu = EL t mu + &1` ASSUME_TAC THENL
   [MP_TAC(SPECL [`p:int`; `mu:int list`; `t:num`]
      SURJECTIVE_UNIT_STEPS) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~repeats_at mu t` THEN ASM_REWRITE_TAC[repeats_at] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_TAC THEN
    UNDISCH_TAC `~repeats_at (compose_monotone gam mu) t` THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC(CONJUNCT2 REPEATS_AT_COMPOSE) THEN
  ASM_REWRITE_TAC[]);;

(* (a) of the proof of Lemma "Triples with a common repeat": at a position
   where kap . mu does not repeat, lam . mu and nu repeat *)
let SHUFFLE_SHUFFLE_STEPS = prove
 (`!r s q kap lam mu nu t.
     &0 <= r /\ &0 <= s /\ shuffle_pair r s kap lam /\
     shuffle_pair (r + s) q mu nu /\ &t < (r + s) + q /\
     ~repeats_at (compose_monotone kap mu) t
     ==> repeats_at (compose_monotone lam mu) t /\ repeats_at nu t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`r + s:int`; `q:int`; `kap:int list`; `mu:int list`;
    `nu:int list`; `t:num`] COMPOSE_SHUFFLE_NOT_REPEATS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(CONJUNCT2 REPEATS_AT_COMPOSE) THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `shuffle_pair (r + s) q mu nu` THEN
    REWRITE_TAC[shuffle_pair; list_length] THEN STRIP_TAC THEN
    MAP_EVERY UNDISCH_TAC [`&t < (r + s) + q:int`;
      `&(LENGTH (mu:int list)) = ((r + s) + q) + &1`] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_LT; GSYM INT_OF_NUM_SUC] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC `shuffle_pair r s kap lam` THEN
  REWRITE_TAC[shuffle_pair] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `num_of_int (EL t (mu:int list))`) THEN
  ASM_SIMP_TAC[INT_OF_NUM_OF_INT] THEN DISCH_THEN MATCH_MP_TAC THEN
  UNDISCH_TAC `shuffle_pair (r + s) q mu nu` THEN
  REWRITE_TAC[shuffle_pair; monotone_list; GSYM ALL_MEM;
    list_length] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `MEM (EL (SUC t) mu) (mu:int list)` MP_TAC THENL
   [MATCH_MP_TAC MEM_EL THEN
    MAP_EVERY UNDISCH_TAC [`&t < (r + s) + q:int`;
      `&(LENGTH (mu:int list)) = ((r + s) + q) + &1`] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_LT; GSYM INT_OF_NUM_SUC] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o C MATCH_MP th o check (fun
    th -> can (find_term ((=) `MEM:int->int list->bool`)) (concl th) &&
    can (find_term ((=) `r + s:int`)) (concl th)))) THEN
  ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

(* the integer variable x, with &0 <= x among the assumptions, as &X *)
let INT_AS_NUM_TAC x X : tactic =
  SUBGOAL_THEN (mk_exists(X, mk_eq(x, mk_comb(`(&):num->int`, X))))
    (CHOOSE_THEN SUBST_ALL_TAC) THENL
   [EXISTS_TAC (mk_comb(`num_of_int`, x)) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC INT_OF_NUM_OF_INT THEN
    ASM_ARITH_TAC;
    ALL_TAC];;

(* the values of a Shih term of h_n are positions of a list of length
   n + 1 *)
let SHIH_TERM_RANGE = prove
 (`!n k p alpha beta (mu:int list).
     shih_term n k p alpha beta /\ list_length mu = n + &1
     ==> ALL (\i. &0 <= i /\ i < list_length mu) alpha /\
         ALL (\i. &0 <= i /\ i < list_length mu) beta`,
  REWRITE_TAC[shih_term; monotone_list; GSYM ALL_MEM] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[INT_ARITH `x <= n ==> x < n + &1`]);;

(* Lemma "Triples with a common repeat" (a): a shuffle pair of E_(r,s),
   one of E_(r+s,q) and a Shih term of h_(r+s+q) *)
let SHUFFLE_SHUFFLE_SHIH_REPEAT = prove
 (`!r s q kap lam mu nu n k p' alpha beta.
     &0 <= r /\ &0 <= s /\ &0 <= q /\
     shuffle_pair r s kap lam /\
     shuffle_pair (r + s) q mu nu /\
     n = (r + s) + q /\ shih_term n k p' alpha beta
     ==> ?t. repeats_at (compose_monotone kap
                           (compose_monotone mu alpha)) t /\
             repeats_at (compose_monotone lam
                           (compose_monotone mu beta)) t /\
             repeats_at (compose_monotone nu beta) t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`r:int`; `s:int`; `q:int`; `kap:int list`;
    `lam:int list`; `mu:int list`; `nu:int list`]
    SHUFFLE_SHUFFLE_STEPS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "S") THEN
  MP_TAC(ISPECL [`n:int`; `k:int`; `p':int`; `alpha:int list`;
    `beta:int list`; `mu:int list`] SHIH_TERM_RANGE) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `shuffle_pair (r + s) q mu nu` THEN
    ASM_SIMP_TAC[shuffle_pair];
    STRIP_TAC] THEN
  ASM_SIMP_TAC[GSYM COMPOSE_MONOTONE_ASSOC] THEN
  SUBGOAL_THEN `&1 <= k /\ k <= n /\ &0 <= p' /\ p' <= (n + &1) - k`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `shih_term n k p' alpha beta` THEN SIMP_TAC[shih_term];
    ALL_TAC] THEN
  UNDISCH_TAC `n = (r + s) + q:int` THEN
    DISCH_THEN(ASSUME_TAC o SYM) THEN
  INT_AS_NUM_TAC `n:int` `N:num` THEN
    INT_AS_NUM_TAC `k:int` `K:num` THEN
  INT_AS_NUM_TAC `p':int` `P:num` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SHIH_TERM_STEPS) THEN
  SUBGOAL_THEN `&K - &1 = &(K - 1)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[INT_OF_NUM_SUB]; ALL_TAC] THEN
  SUBGOAL_THEN `(K - 1) + P <= N` ASSUME_TAC THENL
   [UNDISCH_TAC `&P <= (&N + &1) - &K` THEN
    REWRITE_TAC[INT_LE_SUB_LADD; INT_OF_NUM_ADD; INT_OF_NUM_LE] THEN
    LIST_FREE_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `P = 0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN EXISTS_TAC `K - 1` THEN
    ASM_SIMP_TAC[CONJUNCT1 REPEATS_AT_COMPOSE];
    ALL_TAC] THEN
  ASM_CASES_TAC `?v. K - 1 <= v /\ v < (K - 1) + P /\
    repeats_at (compose_monotone kap mu) v` THENL
   [(* the composites repeat at the alpha-step at v *)
    FIRST_X_ASSUM(X_CHOOSE_THEN `v:num` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `&v:int` o check (fun th ->
      can (find_term ((=) `repeats_at beta`)) (concl th) &&
      is_forall (concl th))) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[INT_OF_NUM_ADD; INT_OF_NUM_LE; INT_OF_NUM_LT];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:num` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[CONJUNCT1 REPEATS_AT_COMPOSE] THEN
    MATCH_MP_TAC REPEATS_AT_STEP THEN EXISTS_TAC `v:num` THEN
    ASM_REWRITE_TAC[] THEN LIST_FREE_ARITH_TAC;
    ALL_TAC] THEN
  (* otherwise lam . mu and nu are constant on [k - 1, k + p' - 1] *)
  EXISTS_TAC `K - 1` THEN
  ASM_SIMP_TAC[CONJUNCT1 REPEATS_AT_COMPOSE] THEN
  SUBGOAL_THEN `!v. K - 1 <= v /\ v < (K - 1) + P
    ==> repeats_at (compose_monotone lam mu) v /\ repeats_at nu v`
  ASSUME_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN
     USE_THEN "S" (MP_TAC o SPEC `v:num`) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[INT_OF_NUM_LT] THEN LIST_FREE_ARITH_TAC;
      UNDISCH_TAC `~(?v. K - 1 <= v /\ v < (K - 1) + P /\
        repeats_at (compose_monotone kap mu) v)` THEN
      REWRITE_TAC[NOT_EXISTS_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `v:num`) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THEN MATCH_MP_TAC REPEATS_AT_EQUAL_VALUES THEN
  MAP_EVERY EXISTS_TAC [`K - 1`; `(K - 1) + P`] THEN
  ASM_SIMP_TAC[ARITH_RULE `1 <= K ==> SUC (K - 1) = K`;
    ARITH_RULE `1 <= K ==> K - 1 < K`; GSYM INT_OF_NUM_ADD] THEN
  (CONJ_TAC THENL [LIST_FREE_ARITH_TAC; ALL_TAC]) THEN
  (fun (asl,w) ->
    let l = rand(lhs w) in
    MATCH_MP_TAC(BETA_RULE(ISPEC (mk_abs(`t:num`,
      mk_comb(mk_comb(`EL:num->int list->int`,`t:num`), l)))
      CONSTANT_THROUGH)) (asl,w)) THEN
  REWRITE_TAC[LE_ADD] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `t:num` o check (fun th ->
    can (find_term ((=) `repeats_at nu`)) (concl th) &&
    is_forall (concl th))) THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  REWRITE_TAC[repeats_at] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* Lemma "Triples with a common repeat" (b): a Shih term of h_p, a
   shuffle pair of E_(p+1,q) and a Shih term of h_(p+1+q) *)
let SHIH_SHUFFLE_SHIH_REPEAT = prove
 (`!p q k1 p1 alpha1 beta1 mu nu n k p' alpha2 beta2.
     &0 <= q /\ shih_term p k1 p1 alpha1 beta1 /\
     shuffle_pair (p + &1) q mu nu /\
     n = (p + &1) + q /\ shih_term n k p' alpha2 beta2
     ==> ?t. repeats_at (compose_monotone alpha1
                           (compose_monotone mu alpha2)) t /\
             repeats_at (compose_monotone beta1
                           (compose_monotone mu beta2)) t /\
             repeats_at (compose_monotone nu beta2) t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p + &1`; `q:int`; `alpha1:int list`; `mu:int list`;
    `nu:int list`] COMPOSE_SHUFFLE_NOT_REPEATS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "S") THEN
  MP_TAC(ISPECL [`n:int`; `k:int`; `p':int`; `alpha2:int list`;
    `beta2:int list`; `mu:int list`] SHIH_TERM_RANGE) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `shuffle_pair (p + &1) q mu nu` THEN
    ASM_SIMP_TAC[shuffle_pair];
    STRIP_TAC] THEN
  ASM_SIMP_TAC[GSYM COMPOSE_MONOTONE_ASSOC] THEN
  SUBGOAL_THEN `&1 <= k /\ k <= n /\ &0 <= p' /\ p' <= (n + &1) - k /\
    &1 <= k1 /\ k1 <= p /\ &0 <= p1`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`shih_term n k p' alpha2 beta2`;
      `shih_term p k1 p1 alpha1 beta1`] THEN
    SIMP_TAC[shih_term];
    ALL_TAC] THEN
  UNDISCH_TAC `n = (p + &1) + q:int` THEN
    DISCH_THEN(ASSUME_TAC o SYM) THEN
  INT_AS_NUM_TAC `n:int` `N:num` THEN
    INT_AS_NUM_TAC `k:int` `K:num` THEN
  INT_AS_NUM_TAC `p':int` `P:num` THEN
    INT_AS_NUM_TAC `p:int` `P1:num` THEN
  INT_AS_NUM_TAC `k1:int` `K1:num` THEN
    INT_AS_NUM_TAC `p1:int` `R1:num` THEN
  INT_AS_NUM_TAC `q:int` `Q:num` THEN
  FIRST_ASSUM(ASSUME_TAC o last o CONJUNCTS o
    REWRITE_RULE[shih_term; NUM_OF_INT_OF_NUM] o check (fun th ->
    concl th = `shih_term (&P1) (&K1) (&R1) alpha1 beta1`)) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `U:num` STRIP_ASSUME_TAC o
    MATCH_MP SHIH_TERM_BETA_REPEATS o check (fun th ->
    concl th = `shih_term (&P1) (&K1) (&R1) alpha1 beta1`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SHIH_TERM_STEPS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SHIH_TERM_STEPS o check (fun
    th -> concl th = `shih_term (&P1) (&K1) (&R1) alpha1 beta1`)) THEN
  SUBGOAL_THEN `LENGTH (mu:int list) = N + 1 /\
    (!i. i < LENGTH mu ==> EL i mu <= &P1 + &1) /\
    (!i j. i <= j /\ j < LENGTH mu ==> EL i mu <= EL j mu)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `shuffle_pair (&P1 + &1) (&Q) mu nu` THEN
    REWRITE_TAC[shuffle_pair; MONOTONE_LIST_EL; list_length] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_ADD] THEN
    MAP_EVERY UNDISCH_TAC
     [`&(LENGTH (mu:int list)) = ((&P1 + &1) + &Q) + &1`;
      `(&P1 + &1) + &Q = &N`] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&K - &1 = &(K - 1)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[INT_OF_NUM_SUB]; ALL_TAC] THEN
  SUBGOAL_THEN `&K1 - &1 = &(K1 - 1)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[INT_OF_NUM_SUB]; ALL_TAC] THEN
  SUBGOAL_THEN `(K - 1) + P <= N` ASSUME_TAC THENL
   [UNDISCH_TAC `&P <= (&N + &1) - &K` THEN
    REWRITE_TAC[INT_LE_SUB_LADD; INT_OF_NUM_ADD; INT_OF_NUM_LE] THEN
    LIST_FREE_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `P = 0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN EXISTS_TAC `K - 1` THEN
    ASM_SIMP_TAC[CONJUNCT1 REPEATS_AT_COMPOSE];
    ALL_TAC] THEN
  ASM_CASES_TAC `?v. K - 1 <= v /\ v < (K - 1) + P /\
    repeats_at (compose_monotone alpha1 mu) v` THENL
   [(* the composites repeat at the alpha_2-step at v *)
    FIRST_X_ASSUM(X_CHOOSE_THEN `v:num` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `&v:int` o check (fun th ->
      can (find_term ((=) `repeats_at beta2`)) (concl th) &&
      is_forall (concl th))) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[INT_OF_NUM_ADD; INT_OF_NUM_LE; INT_OF_NUM_LT];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:num` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[CONJUNCT1 REPEATS_AT_COMPOSE] THEN
    MATCH_MP_TAC REPEATS_AT_STEP THEN EXISTS_TAC `v:num` THEN
    ASM_REWRITE_TAC[] THEN LIST_FREE_ARITH_TAC;
    ALL_TAC] THEN
  (* otherwise mu steps on W, nu repeats there, and alpha_1 repeats at
     none of the positions mu (W) *)
  SUBGOAL_THEN `!v. K - 1 <= v /\ v < (K - 1) + P
    ==> repeats_at nu v /\ &0 <= EL v mu /\
        EL (SUC v) mu = EL v mu + &1 /\
        ~repeats_at alpha1 (num_of_int (EL v mu))`
  ASSUME_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN
     USE_THEN "S" (MP_TAC o SPEC `v:num`) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[INT_OF_NUM_LT; INT_OF_NUM_ADD] THEN
      LIST_FREE_ARITH_TAC;
      UNDISCH_TAC `~(?v. K - 1 <= v /\ v < (K - 1) + P /\
        repeats_at (compose_monotone alpha1 mu) v)` THEN
      REWRITE_TAC[NOT_EXISTS_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `v:num`) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_CASES_TAC `&K1 <= EL (K - 1) (mu:int list)` THENL
   [(* mu (W) lies in [k_1, p]: beta_1 . mu is constant on
       [k - 1, k + p' - 1], as in (a) *)
    EXISTS_TAC `K - 1` THEN
      ASM_SIMP_TAC[CONJUNCT1 REPEATS_AT_COMPOSE] THEN
    SUBGOAL_THEN `!v. K - 1 <= v /\ v < (K - 1) + P
      ==> repeats_at (compose_monotone beta1 mu) v /\ repeats_at nu v`
    ASSUME_TAC THENL
     [GEN_TAC THEN STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o SPEC `v:num` o check (fun th ->
        can (find_term ((=) `repeats_at alpha1`)) (concl th) &&
        is_forall (concl th))) THEN
      (ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC]) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `SUC v < LENGTH (mu:int list)` ASSUME_TAC THENL
       [UNDISCH_TAC `LENGTH (mu:int list) = N + 1` THEN
        LIST_FREE_ARITH_TAC;
        ALL_TAC] THEN
      MATCH_MP_TAC(CONJUNCT2 REPEATS_AT_COMPOSE) THEN
        ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `&K1 <= EL v (mu:int list) /\ EL v mu <= &P1`
      STRIP_ASSUME_TAC THENL
       [SUBGOAL_THEN `EL (K - 1) (mu:int list) <= EL v mu /\
          EL (SUC v) mu <= &P1 + &1` MP_TAC THENL
         [CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
          MAP_EVERY UNDISCH_TAC [`SUC v < LENGTH (mu:int list)`;
            `K - 1 <= v`] THEN ARITH_TAC;
          ALL_TAC] THEN
        UNDISCH_TAC `EL (SUC v) mu = EL v mu + &1` THEN
        UNDISCH_TAC `&K1 <= EL (K - 1) (mu:int list)` THEN
          INT_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `?M. EL v (mu:int list) = &M`
        (CHOOSE_THEN SUBST_ALL_TAC) THENL
       [EXISTS_TAC `num_of_int (EL v (mu:int list))` THEN
        CONV_TAC SYM_CONV THEN MATCH_MP_TAC INT_OF_NUM_OF_INT THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[NUM_OF_INT_OF_NUM;
        INT_OF_NUM_LE]) THEN
      REWRITE_TAC[NUM_OF_INT_OF_NUM] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `M:num` o check (fun th ->
        is_forall (concl th) && can (find_term is_disj) (concl th) &&
        can (find_term ((=) `alpha1:int list`)) (concl th))) THEN
      UNDISCH_TAC `~repeats_at alpha1 M` THEN
      ASM_REWRITE_TAC[repeats_at; ARITH_RULE `SUC M < P1 + 2
        <=> M <= P1`]
      THEN MESON_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THEN MATCH_MP_TAC REPEATS_AT_EQUAL_VALUES THEN
    MAP_EVERY EXISTS_TAC [`K - 1`; `(K - 1) + P`] THEN
    ASM_SIMP_TAC[ARITH_RULE `1 <= K ==> SUC (K - 1) = K`;
      ARITH_RULE `1 <= K ==> K - 1 < K`; GSYM INT_OF_NUM_ADD] THEN
    (CONJ_TAC THENL [LIST_FREE_ARITH_TAC; ALL_TAC]) THEN
    (fun (asl,w) ->
      let l = rand(lhs w) in
      MATCH_MP_TAC(BETA_RULE(ISPEC (mk_abs(`t:num`,
        mk_comb(mk_comb(`EL:num->int list->int`,`t:num`), l)))
        CONSTANT_THROUGH)) (asl,w)) THEN
    REWRITE_TAC[LE_ADD] THEN REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `t:num` o check (fun th ->
      can (find_term ((=) `repeats_at (compose_monotone beta1 mu)`))
        (concl th) && is_forall (concl th))) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    REWRITE_TAC[repeats_at] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* mu (W) lies in [0, k_1 - 2] *)
  SUBGOAL_THEN `EL ((K - 1) + P) (mu:int list) <= &K1 - &1` ASSUME_TAC
  THENL
   [REWRITE_TAC[GSYM INT_NOT_LT] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`\t. EL t (mu:int list)`; `K - 1`; `(K - 1) + P`;
      `&K1 - &1`] STEP_THROUGH_VALUE) THEN BETA_TAC THEN
    ANTS_TAC THENL
     [REWRITE_TAC[LE_ADD; ASSUME
        `&K1 - &1 < EL ((K - 1) + P) (mu:int list)`] THEN
      CONJ_TAC THENL
       [UNDISCH_TAC `~(&K1 <= EL (K - 1) (mu:int list))` THEN
        SIMP_TAC[GSYM INT_OF_NUM_SUB; ASSUME `1 <= K1`] THEN
        INT_ARITH_TAC;
        ALL_TAC] THEN
      REPEAT STRIP_TAC THEN DISJ2_TAC THEN
      FIRST_ASSUM(MP_TAC o SPEC `t:num` o check (fun th ->
        can (find_term ((=) `repeats_at alpha1`)) (concl th) &&
        is_forall (concl th))) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `v:num` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `v:num` o check (fun th ->
      can (find_term ((=) `repeats_at alpha1`)) (concl th) &&
      is_forall (concl th))) THEN
    ASM_REWRITE_TAC[NUM_OF_INT_OF_NUM];
    ALL_TAC] THEN
  (* beta_1 repeats at U in [k_1 - 1, p]; mu steps from U to U + 1 at
     some v >= k - 1 + p', a value of the second staircase of beta_2 *)
  SUBGOAL_THEN `monotone_list (&P1 + &1) mu /\
    surjective_onto (&P1 + &1) mu` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `shuffle_pair (&P1 + &1) (&Q) mu nu` THEN
    SIMP_TAC[shuffle_pair];
    ALL_TAC] THEN
  MP_TAC(SPECL [`&P1 + &1`; `mu:int list`; `&U:int`]
    SURJECTIVE_STEP_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[INT_OF_NUM_ADD; INT_OF_NUM_LE; INT_OF_NUM_LT] THEN
    LIST_FREE_ARITH_TAC;
    DISCH_THEN(X_CHOOSE_THEN `v:num` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `(K - 1) + P <= v` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`SUC v`; `(K - 1) + P`] (ASSUME `!i j. i <= j /\
      j < LENGTH (mu:int list) ==> EL i mu <= EL j mu`)) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `LENGTH (mu:int list) = N + 1` THEN
      LIST_FREE_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `EL ((K - 1) + P) (mu:int list) <= &K1 - &1` THEN
    UNDISCH_TAC `K1 - 1 <= U` THEN UNDISCH_TAC `1 <= K1` THEN
    REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN
    SIMP_TAC[GSYM INT_OF_NUM_SUB; ASSUME `1 <= K1`] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `&v:int` o check (fun th ->
    can (find_term ((=) `repeats_at alpha2`)) (concl th) &&
    is_forall (concl th))) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[INT_OF_NUM_ADD; INT_OF_NUM_LE; INT_OF_NUM_LT] THEN
    UNDISCH_TAC `SUC v < LENGTH (mu:int list)` THEN
    UNDISCH_TAC `LENGTH (mu:int list) = N + 1` THEN
    LIST_FREE_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[CONJUNCT1 REPEATS_AT_COMPOSE] THEN
  CONJ_TAC THEN MATCH_MP_TAC REPEATS_AT_STEP THEN
    EXISTS_TAC `v:num` THEN
  ASM_REWRITE_TAC[] THEN
  (CONJ_TAC THENL [LIST_FREE_ARITH_TAC; ALL_TAC]) THENL
   [MATCH_MP_TAC(CONJUNCT2 REPEATS_AT_COMPOSE) THEN
    ASM_REWRITE_TAC[NUM_OF_INT_OF_NUM; INT_POS];
    UNDISCH_TAC `shuffle_pair (&P1 + &1) (&Q) mu nu` THEN
    REWRITE_TAC[shuffle_pair] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `v:num` o check (fun th ->
      can (find_term ((=) `repeats_at mu`)) (concl th) &&
      is_forall (concl th))) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[INT_OF_NUM_ADD; INT_OF_NUM_LT] THEN
      UNDISCH_TAC `SUC v < LENGTH (mu:int list)` THEN
      ASM_REWRITE_TAC[] THEN UNDISCH_TAC `(&P1 + &1) + &Q = &N` THEN
      REWRITE_TAC[INT_OF_NUM_ADD; INT_OF_NUM_EQ] THEN ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `~a ==> (a <=> ~b) ==> b`) THEN
    ASM_REWRITE_TAC[repeats_at] THEN INT_ARITH_TAC]);;

(* rho commutes with linear extensions *)
let PRODUCT_ACTION_FRAG_EXTEND = prove
 (`!g B n (f:A->generator frag) c.
     product_action g B n (frag_extend f c) =
     frag_extend (\a. product_action g B n (f a)) c`,
  REWRITE_TAC[product_action; shuffle_map_frag; pair_map_frag;
    MAP_FRAG_FRAG_EXTEND; FRAG_EXTEND_FRAG_EXTEND]);;

(* a pair (w . l1, (x . l2) * (y . l3)) whose three lists repeat at a
   common position is 0 (Lemma "The action" (e), the degeneracies
   preserve products, and Lemma "Product simplices" (d)) *)
let TRIPLE_PAIR_ZERO = prove
 (`!g B m n1 n2 n3 w x y l1 l2 l3 t.
     valid_simplicial_group g /\ valid_simplicial_set B /\
     abstract_member B n1 w /\
     abstract_member (group_simplicial_set g) n2 x /\
     abstract_member (group_simplicial_set g) n3 y /\
     monotone_list n1 l1 /\ monotone_list n2 l2 /\
     monotone_list n3 l3 /\
     list_length l1 = m + &1 /\ list_length l2 = m + &1 /\
     list_length l3 = m + &1 /\
     repeats_at l1 t /\ repeats_at l2 t /\ repeats_at l3 t
     ==> pair_frag (abstract_action B n1 w l1)
           (simplicial_product g m
              (abstract_action (group_simplicial_set g) n2 x l2)
              (abstract_action (group_simplicial_set g) n3 y l3)) =
         frag_0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    VALID_SIMPLICIAL_GROUP_LAWS) THEN
  MP_TAC(ISPECL [`B:simplicial_set`; `n1:int`; `w:abstract_simplex`;
    `l1:int list`; `t:num`] ACTION_REPEATS) THEN
  MP_TAC(ISPECL [`group_simplicial_set g`; `n2:int`;
    `x:abstract_simplex`;
    `l2:int list`; `t:num`] ACTION_REPEATS) THEN
  MP_TAC(ISPECL [`group_simplicial_set g`; `n3:int`;
    `y:abstract_simplex`;
    `l3:int list`; `t:num`] ACTION_REPEATS) THEN
  ASM_REWRITE_TAC[INT_ARITH `(m + &1) - &2 = m - &1`] THEN
  DISCH_THEN(X_CHOOSE_THEN `b3:abstract_simplex` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `b2:abstract_simplex` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `b1:abstract_simplex` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP REPEATS_AT_POSITION o check (fun th ->
    concl th = `repeats_at l1 t`)) THEN
  ASM_REWRITE_TAC[INT_ARITH `(m + &1) - &1 = m`] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[pair_frag] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`m - &1`; `b2:abstract_simplex`;
    `b3:abstract_simplex`; `&t:int`] o check (fun th ->
    can (find_term ((=) `degenerate_once`)) (concl th) &&
    is_forall (concl th))) THEN
  ASM_REWRITE_TAC[INT_SUB_ADD] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(ISPECL [`B:simplicial_set`; `group_simplicial_set g`; `m:int`;
    `&t:int`; `b1:abstract_simplex`;
    `simplicial_product g (m - &1) b2 b3`]
    PRODUCT_SIMPLEX_COMMON_REPEAT) THEN
  ASM_SIMP_TAC[]);;

(* h rho (pair_frag a b (x) y) is 0 when every term
   (a . (mu o alpha), (b . (mu o beta)) * (y . (nu o beta))) is, for the
   shuffle pairs (mu, nu) of E_(m,q) and the Shih terms (alpha, beta) of
   h_(m+q) (Lemma "The product and the actions" (b), Lemma "Terzo's maps
   are the operators" (e), Lemma "The action on a simplicial group" (b)) *)
let SHIH_ACTION_PAIR_ZERO = prove
 (`!g B m q a b y.
     valid_simplicial_group g /\ valid_simplicial_set B /\
     abstract_member B m a /\
     abstract_member (group_simplicial_set g) m b /\
     abstract_member (group_simplicial_set g) q y /\
     (!mu nu N K p' alpha beta.
        shuffle_pair m q mu nu /\ m + q = &N /\
        shih_term (&N) (&K) p' alpha beta
        ==> pair_frag (abstract_action B m a
          (compose_monotone mu alpha))
              (simplicial_product g ((m + q) + &1)
                 (abstract_action (group_simplicial_set g) m b
                    (compose_monotone mu beta))
                 (abstract_action (group_simplicial_set g) q y
                    (compose_monotone nu beta))) = frag_0)
     ==> map_frag (shih_homotopy B (group_simplicial_set g)
                     (chains (product_set B (group_simplicial_set g))))
           (m + q)
           (product_action g B (m + q)
              (tensor_frag m q (pair_frag a b) (abstract_frag y))) =
         frag_0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    VALID_SIMPLICIAL_GROUP_LAWS) THEN
  SUBGOAL_THEN `&0 <= m /\ &0 <= q` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ABSTRACT_MEMBER_DIMENSION]; ALL_TAC] THEN
  ASM_SIMP_TAC[PRODUCT_ACTION_PAIRS; MAP_FRAG_FRAG_EXTEND] THEN
  MATCH_MP_TAC FRAG_EXTEND_EQ_0 THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`mu:int list`; `nu:int list`] THEN DISCH_TAC THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  MP_TAC(SPECL [`m:int`; `q:int`; `mu:int list`; `nu:int list`]
    SHUFFLE_FAMILY_SUPPORT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[shuffle_pair]) THEN
  MAP_EVERY (fun (x,n,a,l) ->
    MP_TAC(ISPECL [x; n; a; l] ACTION_MEMBER))
   [`B:simplicial_set`,`m:int`,`a:abstract_simplex`,`mu:int list`;
    `group_simplicial_set g`,`m:int`,`b:abstract_simplex`,`mu:int list`;
    `group_simplicial_set g`,`q:int`,`y:abstract_simplex`,`nu:int list`]
  THEN ASM_REWRITE_TAC[INT_ARITH `(a + &1) - &1 = a`] THEN
  REPEAT DISCH_TAC THEN
  ASM_SIMP_TAC[SHIH_HOMOTOPY_EVAL; product_eval] THEN
  MATCH_MP_TAC FRAG_EXTEND_EQ_0 THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`alpha:int list`; `beta:int list`] THEN
  DISCH_THEN(MP_TAC o MATCH_MP SHIH_RECURSION_SUPPORT) THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` (X_CHOOSE_THEN `K:num`
    (X_CHOOSE_THEN `p':int` STRIP_ASSUME_TAC))) THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[shih_term;
    NUM_OF_INT_OF_NUM]) THEN
  SUBGOAL_THEN `monotone_list (m + q) alpha /\
    monotone_list (m + q) beta /\
    list_length (beta:int list) - &1 = (m + q) + &1` STRIP_ASSUME_TAC
  THENL
   [ASM_REWRITE_TAC[list_length; GSYM INT_OF_NUM_ADD] THEN
     INT_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[SIMPLICIAL_GROUP_ACTION_PRODUCT] THEN
  MAP_EVERY (fun (x,n,a,l,l') ->
    MP_TAC(ISPECL [x; n; a; l; l'] ACTION_COMPOSE))
   [`B:simplicial_set`,`m:int`,`a:abstract_simplex`,`mu:int list`,
      `alpha:int list`;
    `group_simplicial_set g`,`m:int`,`b:abstract_simplex`,`mu:int list`,
      `beta:int list`;
    `group_simplicial_set g`,`q:int`,`y:abstract_simplex`,`nu:int list`,
      `beta:int list`] THEN
  ASM_REWRITE_TAC[INT_ARITH `(a + &1) - &1 = a`] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    concl th = `m + q = &N`)) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  MAP_EVERY EXISTS_TAC [`N:num`; `K:num`; `p':int`] THEN
  ASM_REWRITE_TAC[]);;

(* Lemma "The Eilenberg-Zilber reduction is linear" (a), first claim, on
   generators: h rho (g (w (x) x) (x) y) = 0 *)
let SHIH_ACTION_SHUFFLE_ZERO = prove
 (`!g B r s q w x y.
     valid_simplicial_group g /\ valid_simplicial_set B /\
     abstract_member B r w /\
     abstract_member (group_simplicial_set g) s x /\
     abstract_member (group_simplicial_set g) q y
     ==> map_frag (shih_homotopy B (group_simplicial_set g)
                     (chains (product_set B (group_simplicial_set g))))
           ((r + s) + q)
           (product_action g B ((r + s) + q)
              (tensor_frag (r + s) q
                 (map_frag (eilenberg_maclane
                              (tensor_product (chains B)
                                 (chains (group_simplicial_set g)))
                              (chains (product_set B
                                         (group_simplicial_set g))))
                    (r + s) (tensor_pair_frag r s w x))
                 (abstract_frag y))) = frag_0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    VALID_SIMPLICIAL_GROUP_LAWS) THEN
  SUBGOAL_THEN `&0 <= r /\ &0 <= s /\ &0 <= q` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ABSTRACT_MEMBER_DIMENSION]; ALL_TAC] THEN
  ASM_SIMP_TAC[EILENBERG_MACLANE_EVAL; product_eval;
    TENSOR_FRAG_CLAUSES;
    PRODUCT_ACTION_FRAG_EXTEND; MAP_FRAG_FRAG_EXTEND] THEN
  MATCH_MP_TAC FRAG_EXTEND_EQ_0 THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`kap:int list`; `lam:int list`] THEN
    DISCH_TAC THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  MP_TAC(SPECL [`r:int`; `s:int`; `kap:int list`; `lam:int list`]
    SHUFFLE_FAMILY_SUPPORT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[shuffle_pair]) THEN
  MAP_EVERY (fun (x,n,a,l) ->
    MP_TAC(ISPECL [x; n; a; l] ACTION_MEMBER))
   [`B:simplicial_set`,`r:int`,`w:abstract_simplex`,`kap:int list`;
    `group_simplicial_set g`,`s:int`,`x:abstract_simplex`,
      `lam:int list`] THEN
  ASM_REWRITE_TAC[INT_ARITH `(a + &1) - &1 = a`] THEN
  REPEAT DISCH_TAC THEN
  MATCH_MP_TAC SHIH_ACTION_PAIR_ZERO THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`mu:int list`; `nu:int list`; `N:num`; `K:num`;
    `p':int`; `alpha:int list`; `beta:int list`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`r:int`; `s:int`; `q:int`; `kap:int list`;
    `lam:int list`; `mu:int list`; `nu:int list`; `&N:int`; `&K:int`;
    `p':int`; `alpha:int list`; `beta:int list`]
    SHUFFLE_SHUFFLE_SHIH_REPEAT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `t:num`) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[shuffle_pair] o check
    (fun th -> concl th = `shuffle_pair (r + s) q mu nu`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[shih_term;
    NUM_OF_INT_OF_NUM] o check (fun th ->
    concl th = `shih_term (&N) (&K) p' alpha beta`)) THEN
  SUBGOAL_THEN `monotone_list (r + s) (compose_monotone mu alpha) /\
    monotone_list (r + s) (compose_monotone mu beta)` STRIP_ASSUME_TAC
  THENL
   [CONJ_TAC THEN MATCH_MP_TAC MONOTONE_LIST_COMPOSE THEN
    ASM_REWRITE_TAC[INT_ARITH `(a + &1) - &1 = a`];
    ALL_TAC] THEN
  MAP_EVERY (fun (x,n,a,l,l') ->
    MP_TAC(ISPECL [x; n; a; l; l'] ACTION_COMPOSE))
   [`B:simplicial_set`,`r:int`,`w:abstract_simplex`,`kap:int list`,
      `compose_monotone mu alpha`;
    `group_simplicial_set g`,`s:int`,`x:abstract_simplex`,
      `lam:int list`,
      `compose_monotone mu beta`] THEN
  ASM_REWRITE_TAC[INT_ARITH `(a + &1) - &1 = a`] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  MATCH_MP_TAC TRIPLE_PAIR_ZERO THEN
  EXISTS_TAC `t:num` THEN
  ASM_REWRITE_TAC[LENGTH_COMPOSE_MONOTONE] THEN
  REWRITE_TAC[list_length] THEN
    ASM_REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN
  REPEAT CONJ_TAC THEN TRY INT_ARITH_TAC THEN
  MATCH_MP_TAC MONOTONE_LIST_COMPOSE THEN
  ASM_REWRITE_TAC[INT_ARITH `(a + &1) - &1 = a`;
    LENGTH_COMPOSE_MONOTONE;
    list_length] THEN
  ASM_REWRITE_TAC[GSYM INT_OF_NUM_ADD; INT_ARITH `(a + &1) - &1 = a`]);;

(* Lemma "The Eilenberg-Zilber reduction is linear" (a), second claim, on
   generators: h rho (h (pair_frag u v) (x) y) = 0 *)
let SHIH_ACTION_SHIH_ZERO = prove
 (`!g B k q u v y.
     valid_simplicial_group g /\ valid_simplicial_set B /\
     abstract_member B k u /\
     abstract_member (group_simplicial_set g) k v /\
     abstract_member (group_simplicial_set g) q y
     ==> map_frag (shih_homotopy B (group_simplicial_set g)
                     (chains (product_set B (group_simplicial_set g))))
           ((k + &1) + q)
           (product_action g B ((k + &1) + q)
              (tensor_frag (k + &1) q
                 (map_frag (shih_homotopy B (group_simplicial_set g)
                              (chains (product_set B
                                         (group_simplicial_set g))))
                    k (pair_frag u v))
                 (abstract_frag y))) = frag_0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    VALID_SIMPLICIAL_GROUP_LAWS) THEN
  SUBGOAL_THEN `&0 <= q` ASSUME_TAC THENL
   [ASM_MESON_TAC[ABSTRACT_MEMBER_DIMENSION]; ALL_TAC] THEN
  ASM_SIMP_TAC[SHIH_HOMOTOPY_EVAL; product_eval; TENSOR_FRAG_CLAUSES;
    PRODUCT_ACTION_FRAG_EXTEND; MAP_FRAG_FRAG_EXTEND] THEN
  MATCH_MP_TAC FRAG_EXTEND_EQ_0 THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`alpha1:int list`; `beta1:int list`] THEN
  DISCH_THEN(MP_TAC o MATCH_MP SHIH_RECURSION_SUPPORT) THEN
  DISCH_THEN(X_CHOOSE_THEN `N1:num` (X_CHOOSE_THEN `K1:num`
    (X_CHOOSE_THEN `p1:int` (CONJUNCTS_THEN2 SUBST_ALL_TAC
      ASSUME_TAC)))) THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[shih_term;
    NUM_OF_INT_OF_NUM] o check (fun th ->
    concl th = `shih_term (&N1) (&K1) p1 alpha1 beta1`)) THEN
  SUBGOAL_THEN `list_length (alpha1:int list) - &1 = &N1 + &1 /\
    list_length (beta1:int list) - &1 = &N1 + &1` STRIP_ASSUME_TAC
  THENL
   [ASM_REWRITE_TAC[list_length; GSYM INT_OF_NUM_ADD] THEN
     INT_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY (fun (x,a,l) ->
    MP_TAC(ISPECL [x; `&N1:int`; a; l] ACTION_MEMBER))
   [`B:simplicial_set`,`u:abstract_simplex`,`alpha1:int list`;
    `group_simplicial_set g`,`v:abstract_simplex`,`beta1:int list`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MATCH_MP_TAC SHIH_ACTION_PAIR_ZERO THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`mu:int list`; `nu:int list`; `N:num`; `K:num`;
    `p':int`; `alpha:int list`; `beta:int list`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`&N1:int`; `q:int`; `&K1:int`; `p1:int`;
    `alpha1:int list`; `beta1:int list`; `mu:int list`; `nu:int list`;
    `&N:int`; `&K:int`; `p':int`; `alpha:int list`; `beta:int list`]
    SHIH_SHUFFLE_SHIH_REPEAT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `t:num`) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[shuffle_pair] o check
    (fun th -> concl th = `shuffle_pair (&N1 + &1) q mu nu`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[shih_term;
    NUM_OF_INT_OF_NUM] o check (fun th ->
    concl th = `shih_term (&N) (&K) p' alpha beta`)) THEN
  SUBGOAL_THEN `monotone_list (&N1 + &1) (compose_monotone mu alpha) /\
    monotone_list (&N1 + &1) (compose_monotone mu beta)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC MONOTONE_LIST_COMPOSE THEN
    ASM_REWRITE_TAC[INT_ARITH `(a + &1) - &1 = a`];
    ALL_TAC] THEN
  MAP_EVERY (fun (x,a,l,l') ->
    MP_TAC(ISPECL [x; `&N1:int`; a; l; l'] ACTION_COMPOSE))
   [`B:simplicial_set`,`u:abstract_simplex`,`alpha1:int list`,
      `compose_monotone mu alpha`;
    `group_simplicial_set g`,`v:abstract_simplex`,`beta1:int list`,
      `compose_monotone mu beta`] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  MATCH_MP_TAC TRIPLE_PAIR_ZERO THEN EXISTS_TAC `t:num` THEN
  ASM_REWRITE_TAC[LENGTH_COMPOSE_MONOTONE] THEN
  REWRITE_TAC[list_length] THEN
    ASM_REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN
  REPEAT CONJ_TAC THEN TRY INT_ARITH_TAC THEN
  MATCH_MP_TAC MONOTONE_LIST_COMPOSE THEN
  ASM_REWRITE_TAC[INT_ARITH `(a + &1) - &1 = a`;
    LENGTH_COMPOSE_MONOTONE;
    list_length] THEN
  ASM_REWRITE_TAC[GSYM INT_OF_NUM_ADD; INT_ARITH `(a + &1) - &1 = a`]);;

(* ------------------------------------------------------------------------- *)
(* Lemma "The Eilenberg-Zilber reduction is linear" (with Lemma "Triples    *)
(* with a common repeat" on the way).                                        *)
(* ------------------------------------------------------------------------- *)

(* (a) h rho (g z' (x) y) = 0 and h rho (h z (x) y) = 0; (b) rho (g z'
   (x) y) = g R (z' (x) y); (c) h rho (z (x) y) = rho (h z (x) y), with
   the maps g and h of the Eilenberg-Zilber reduction of B and F *)
let EILENBERG_ZILBER_LINEAR = prove
 (`!g B k q z z' y.
     valid_simplicial_group g /\ valid_simplicial_set B /\
     z IN group_carrier
            (FST (complex_of (chains (product_set B
                                        (group_simplicial_set
                                          g)))) k) /\
     z' IN group_carrier
             (FST (complex_of (tensor_product (chains B)
                                 (chains (group_simplicial_set
                                   g)))) k) /\
     y IN group_carrier (FST (complex_of (chains
       (group_simplicial_set g)))
                           q)
     ==> map_frag (shih_homotopy B (group_simplicial_set g)
                     (chains (product_set B (group_simplicial_set g))))
           (k + q)
           (product_action g B (k + q)
              (tensor_frag k q
                 (map_frag (eilenberg_maclane
                              (tensor_product (chains B)
                                 (chains (group_simplicial_set g)))
                              (chains (product_set B
                                         (group_simplicial_set
                                           g)))) k z')
                 y)) = frag_0 /\
         map_frag (shih_homotopy B (group_simplicial_set g)
                     (chains (product_set B (group_simplicial_set g))))
           ((k + &1) + q)
           (product_action g B ((k + &1) + q)
              (tensor_frag (k + &1) q
                 (map_frag (shih_homotopy B (group_simplicial_set g)
                              (chains (product_set B
                                         (group_simplicial_set g)))) k
                                           z)
                 y)) = frag_0 /\
         product_action g B (k + q)
           (tensor_frag k q
              (map_frag (eilenberg_maclane
                           (tensor_product (chains B)
                              (chains (group_simplicial_set g)))
                           (chains (product_set B
                                      (group_simplicial_set g)))) k z')
              y) =
         map_frag (eilenberg_maclane
                     (tensor_product (chains B)
                        (chains (group_simplicial_set g)))
                     (chains (product_set B (group_simplicial_set g))))
           (k + q) (module_action g (tensor_frag k q z' y)) /\
         map_frag (shih_homotopy B (group_simplicial_set g)
                     (chains (product_set B (group_simplicial_set g))))
           (k + q) (product_action g B (k + q) (tensor_frag k q z y)) =
         product_action g B ((k + &1) + q)
           (tensor_frag (k + &1) q
              (map_frag (shih_homotopy B (group_simplicial_set g)
                           (chains (product_set B
                                      (group_simplicial_set g)))) k z)
              y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    VALID_SIMPLICIAL_GROUP_LAWS) THEN
  SUBGOAL_THEN `valid_complex (chains (group_simplicial_set g))`
    ASSUME_TAC THENL
   [ASM_SIMP_TAC[VALID_CHAINS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`B:simplicial_set`; `group_simplicial_set g`]
    VALID_EILENBERG_ZILBER) THEN
  ASM_REWRITE_TAC[eilenberg_zilber; reduction] THEN
  DISCH_THEN(fun th ->
    STRIP_ASSUME_TAC(MATCH_MP REDUCTION_CARRIER_FACTS th) THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[valid_reduction] th)) THEN
  SUBGOAL_THEN `!n x x' c.
      product_action g B (n) (frag_sub x x') = frag_sub (product_action
        g B (n) (x)) (product_action g B (n) (x')) /\
      product_action g B (n) (frag_add x x') = frag_add (product_action
        g B (n) (x)) (product_action g B (n) (x')) /\
      product_action g B (n) (frag_cmul c x) = frag_cmul c
        (product_action g B (n) (x)) /\
      product_action g B (n) (frag_0) = frag_0 /\
      module_action g (frag_sub x x') = frag_sub (module_action g (x))
        (module_action g (x')) /\
      module_action g (frag_add x x') = frag_add (module_action g (x))
        (module_action g (x')) /\
      module_action g (frag_cmul c x) = frag_cmul c
        (module_action g (x)) /\
      module_action g (frag_0) = frag_0`
  (LABEL_TAC "LIN") THENL
   [REWRITE_TAC[product_action; shuffle_map_frag; pair_map_frag;
      module_action; MAP_FRAG_CLAUSES; FRAG_EXTEND_SUB; FRAG_EXTEND_ADD;
      FRAG_EXTEND_CMUL; FRAG_EXTEND_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `!k1 q1 n1 z1 y1. n1 = k1 + q1
    /\ z1 IN group_carrier (FST (complex_of (chains (product_set B
    (group_simplicial_set g)))) (k1))
    /\ y1 IN group_carrier (FST (complex_of (chains
    (group_simplicial_set g))) (q1))
    ==> product_action g B (n1) (tensor_frag (k1) (q1) (z1)
    (y1)) IN group_carrier (FST (complex_of (chains (product_set B
    (group_simplicial_set g)))) (n1))`
  (LABEL_TAC "RC") THENL
   [REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC
      STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC PRODUCT_ACTION_CARRIER THEN
    ASM_SIMP_TAC[TENSOR_FRAG_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `!k1 q1 n1 z1 y1. n1 = k1 + q1
    /\ z1 IN group_carrier (FST (complex_of (tensor_product (chains B)
    (chains (group_simplicial_set g)))) (k1))
    /\ y1 IN group_carrier (FST (complex_of (chains
    (group_simplicial_set g))) (q1)) ==> module_action g (tensor_frag
    (k1) (q1) (z1) (y1)) IN group_carrier (FST (complex_of
    (tensor_product (chains B) (chains (group_simplicial_set
    g)))) (n1))`
  (LABEL_TAC "MC") THENL
   [REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC
      STRIP_ASSUME_TAC) THEN
    ASM_SIMP_TAC[MODULE_ACTION_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `!k1 q1 n1 z1 y1. n1 = k1 + q1
    /\ z1 IN group_carrier (FST (complex_of (chains (product_set B
    (group_simplicial_set g)))) (k1))
    /\ y1 IN group_carrier (FST (complex_of (chains
    (group_simplicial_set g))) (q1))
    ==> SND (complex_of (chains (product_set B (group_simplicial_set
    g)))) (n1) (product_action g B (n1) (tensor_frag (k1) (q1) (z1)
    (y1))) = frag_add (product_action g B (n1 - &1) (tensor_frag
    (k1 - &1) (q1) (SND (complex_of (chains (product_set B
    (group_simplicial_set g)))) (k1) (z1)) (y1))) (frag_cmul (sign_power
    k1) (product_action g B (n1 - &1) (tensor_frag (k1) (q1 - &1) (z1)
    (SND (complex_of (chains (group_simplicial_set g))) (q1) (y1)))))`
  (LABEL_TAC "PL") THENL
   [REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC
      STRIP_ASSUME_TAC) THEN
    ASM_SIMP_TAC[PRODUCT_ACTION_LEIBNIZ];
    ALL_TAC] THEN
  SUBGOAL_THEN `!k1 q1 n1 z1 y1. n1 = k1 + q1
    /\ z1 IN group_carrier (FST (complex_of (tensor_product (chains B)
    (chains (group_simplicial_set g)))) (k1))
    /\ y1 IN group_carrier (FST (complex_of (chains
    (group_simplicial_set g))) (q1)) ==> SND (complex_of (tensor_product
    (chains B) (chains (group_simplicial_set g)))) (n1) (module_action g
    (tensor_frag (k1) (q1) (z1) (y1))) = frag_add (module_action g
    (tensor_frag (k1 - &1) (q1) (SND (complex_of (tensor_product (chains
    B) (chains (group_simplicial_set g)))) (k1) (z1)) (y1))) (frag_cmul
    (sign_power k1) (module_action g (tensor_frag (k1) (q1 - &1) (z1)
    (SND (complex_of (chains (group_simplicial_set g))) (q1) (y1)))))`
  (LABEL_TAC "ML") THENL
   [REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC
      STRIP_ASSUME_TAC) THEN
    ASM_SIMP_TAC[MODULE_ACTION_DERIVATION];
    ALL_TAC] THEN
  SUBGOAL_THEN `!k1 q1 n1 z1 y1. n1 = k1 + q1
    /\ z1 IN group_carrier (FST (complex_of (chains (product_set B
    (group_simplicial_set g)))) (k1))
    /\ y1 IN group_carrier (FST (complex_of (chains
    (group_simplicial_set g))) (q1)) ==> map_frag (alexander_whitney B
    (group_simplicial_set g) (chains (product_set B
    (group_simplicial_set g))) (tensor_product (chains B) (chains
    (group_simplicial_set g)))) (n1) (product_action g B (n1)
    (tensor_frag (k1) (q1) (z1) (y1))) = module_action g (tensor_frag
    (k1) (q1) (map_frag (alexander_whitney B (group_simplicial_set g)
    (chains (product_set B (group_simplicial_set g))) (tensor_product
    (chains B) (chains (group_simplicial_set g)))) (k1) (z1)) (y1))`
  (LABEL_TAC "AWL") THENL
   [REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC
      STRIP_ASSUME_TAC) THEN
    ASM_SIMP_TAC[ALEXANDER_WHITNEY_LINEAR];
    ALL_TAC] THEN
  SUBGOAL_THEN `!k1 q1 n1 z1 y1. n1 = k1 + q1
    /\ z1 IN group_carrier (FST (complex_of (tensor_product (chains B)
    (chains (group_simplicial_set g)))) (k1))
    /\ y1 IN group_carrier (FST (complex_of (chains
    (group_simplicial_set g))) (q1))
    ==> map_frag (shih_homotopy B (group_simplicial_set g) (chains
    (product_set B (group_simplicial_set g)))) (n1) (product_action g B
    (n1) (tensor_frag (k1) (q1) (map_frag (eilenberg_maclane
    (tensor_product (chains B) (chains (group_simplicial_set g)))
    (chains (product_set B (group_simplicial_set g)))) (k1) (z1))
    (y1))) = frag_0`
  (LABEL_TAC "A1") THENL
   [REPEAT GEN_TAC THEN
     DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC MP_TAC) THEN
    MP_TAC(ISPECL [`tensor_product (chains B) (chains
      (group_simplicial_set g))`; `chains (group_simplicial_set g)`;
      `k1:int`; `q1:int`;
      `\x y1. map_frag (shih_homotopy B (group_simplicial_set g) (chains
        (product_set B (group_simplicial_set g)))) (k1 + q1)
        (product_action g B (k1 + q1) (tensor_frag (k1) (q1) (map_frag
        (eilenberg_maclane (tensor_product (chains B) (chains
        (group_simplicial_set g))) (chains (product_set B
        (group_simplicial_set g)))) (k1) (x)) (y1)))`;
        `\x:generator frag y1:generator frag. frag_0:generator frag`]
      CARRIER_BILINEAR_EQ) THEN
    BETA_TAC THEN ANTS_TAC THENL
     [ALL_TAC; DISCH_THEN MATCH_ACCEPT_TAC] THEN
    USE_THEN "LIN" (fun th -> REWRITE_TAC[th; TENSOR_FRAG_CLAUSES;
      MAP_FRAG_CLAUSES; prove(`frag_sub (frag_0:generator frag)
        frag_0 = frag_0`, CONV_TAC FRAG_MODULE)]) THEN
    MAP_EVERY X_GEN_TAC [`a:generator`; `b:generator`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP
      (CONJUNCT1(CONJUNCT2 TENSOR_PRODUCT_CLAUSES))) THEN
    DISCH_THEN(X_CHOOSE_THEN `r:int` (X_CHOOSE_THEN `s:int`
      (X_CHOOSE_THEN `a1:generator` (X_CHOOSE_THEN `b1:generator`
        SUBST_ALL_TAC)))) THEN
    FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[CONJUNCT1
      TENSOR_PRODUCT_CLAUSES;
      CHAINS_MEMBER]) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (SUBST_ALL_TAC o SYM) (CONJUNCTS_THEN2
      (X_CHOOSE_THEN `w0:simplex` STRIP_ASSUME_TAC)
      (X_CHOOSE_THEN `x0:simplex` STRIP_ASSUME_TAC))) THEN
    REWRITE_TAC[CHAINS_MEMBER] THEN
    DISCH_THEN(X_CHOOSE_THEN `y0:simplex` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[CONJUNCT2 GENERATORS_AS_PAIRS] THEN
    SUBGOAL_THEN `frag_of (Gmsm y0) = abstract_frag
      (abstract_simplex y0)`
    SUBST1_TAC THENL
     [REWRITE_TAC[abstract_simplex; abstract_frag;
       degeneracy_is_identity];
      ALL_TAC] THEN
    MATCH_MP_TAC SHIH_ACTION_SHUFFLE_ZERO THEN
    ASM_REWRITE_TAC[ABSTRACT_SIMPLEX_MEMBER];
    ALL_TAC] THEN
  SUBGOAL_THEN `!k1 q1 n1 z1 y1. n1 = (k1 + &1) + q1
    /\ z1 IN group_carrier (FST (complex_of (chains (product_set B
    (group_simplicial_set g)))) (k1))
    /\ y1 IN group_carrier (FST (complex_of (chains
    (group_simplicial_set g))) (q1))
    ==> map_frag (shih_homotopy B (group_simplicial_set g) (chains
    (product_set B (group_simplicial_set g)))) (n1) (product_action g B
    (n1) (tensor_frag (k1 + &1) (q1) (map_frag (shih_homotopy B
    (group_simplicial_set g) (chains (product_set B
    (group_simplicial_set g)))) (k1) (z1)) (y1))) = frag_0`
  (LABEL_TAC "A2") THENL
   [REPEAT GEN_TAC THEN
     DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC MP_TAC) THEN
    MP_TAC(ISPECL [`chains (product_set B (group_simplicial_set g))`;
      `chains (group_simplicial_set g)`; `k1:int`; `q1:int`;
      `\x y1. map_frag (shih_homotopy B (group_simplicial_set g) (chains
        (product_set B (group_simplicial_set g)))) ((k1 + &1) + q1)
        (product_action g B ((k1 + &1) + q1) (tensor_frag (k1 + &1) (q1)
        (map_frag (shih_homotopy B (group_simplicial_set g) (chains
        (product_set B (group_simplicial_set g)))) (k1) (x)) (y1)))`;
        `\x:generator frag y1:generator frag. frag_0:generator frag`]
      CARRIER_BILINEAR_EQ) THEN
    BETA_TAC THEN ANTS_TAC THENL
     [ALL_TAC; DISCH_THEN MATCH_ACCEPT_TAC] THEN
    USE_THEN "LIN" (fun th -> REWRITE_TAC[th; TENSOR_FRAG_CLAUSES;
      MAP_FRAG_CLAUSES; prove(`frag_sub (frag_0:generator frag)
        frag_0 = frag_0`, CONV_TAC FRAG_MODULE)]) THEN
    MAP_EVERY X_GEN_TAC [`a:generator`; `b:generator`] THEN
    REWRITE_TAC[CHAINS_MEMBER; PRODUCT_SET_PARTS] THEN
    DISCH_THEN(CONJUNCTS_THEN2
      (X_CHOOSE_THEN `s:simplex` (CONJUNCTS_THEN2 SUBST1_TAC
        (X_CHOOSE_THEN `u:abstract_simplex` (X_CHOOSE_THEN
          `v:abstract_simplex` STRIP_ASSUME_TAC))))
      (X_CHOOSE_THEN `t:simplex` STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `frag_of (Gmsm (Crpr u v)) = pair_frag u v` SUBST1_TAC
    THENL
     [MATCH_MP_TAC(CONJUNCT1 GENERATORS_AS_PAIRS) THEN
      MAP_EVERY EXISTS_TAC [`B:simplicial_set`;
        `group_simplicial_set g`;
        `k1:int`] THEN
      ASM_REWRITE_TAC[PRODUCT_SET_PARTS; injectivity "simplex"] THEN
      ASM_MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `frag_of (Gmsm t) = abstract_frag (abstract_simplex t)`
    SUBST1_TAC THENL
     [REWRITE_TAC[abstract_simplex; abstract_frag;
       degeneracy_is_identity];
      ALL_TAC] THEN
    MATCH_MP_TAC SHIH_ACTION_SHIH_ZERO THEN
    ASM_REWRITE_TAC[ABSTRACT_SIMPLEX_MEMBER];
    ALL_TAC] THEN
  (* (b): Gamma_y (z') = rho (g z' (x) y) - g R (z' (x) y) is 0 *)
  SUBGOAL_THEN `!k1 q1 z1 y1. z1 IN group_carrier (FST (complex_of
    (tensor_product (chains B) (chains (group_simplicial_set g)))) (k1))
    /\ y1 IN group_carrier (FST (complex_of (chains
    (group_simplicial_set g))) (q1))
    ==> product_action g B (k1 + q1) (tensor_frag (k1) (q1) (map_frag
      (eilenberg_maclane (tensor_product (chains B) (chains
      (group_simplicial_set g))) (chains (product_set B
      (group_simplicial_set g)))) (k1) (z1)) (y1)) = map_frag
      (eilenberg_maclane (tensor_product (chains B) (chains
      (group_simplicial_set g))) (chains (product_set B
      (group_simplicial_set g)))) (k1 + q1) (module_action g
      (tensor_frag (k1) (q1) (z1) (y1)))` (LABEL_TAC "BB") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `product_action g B (k1 + q1) (tensor_frag (k1) (q1)
      (map_frag (eilenberg_maclane (tensor_product (chains B) (chains
      (group_simplicial_set g))) (chains (product_set B
      (group_simplicial_set g)))) (k1) (z1)) (y1)) IN group_carrier (FST
      (complex_of (chains (product_set B (group_simplicial_set g))))
      (k1 + q1))` (LABEL_TAC "c1") THENL
     [USE_THEN "RC" MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN
      (INT_ARITH_TAC ORELSE ASM_SIMP_TAC[DIFFERENTIAL_IN_CARRIER]);
      ALL_TAC] THEN
    SUBGOAL_THEN `map_frag (eilenberg_maclane (tensor_product (chains B)
      (chains (group_simplicial_set g))) (chains (product_set B
      (group_simplicial_set g)))) (k1 + q1) (module_action g
      (tensor_frag (k1) (q1) (z1) (y1))) IN group_carrier (FST
      (complex_of (chains (product_set B (group_simplicial_set g))))
      (k1 + q1))` (LABEL_TAC "c3") THENL
     [ASM_SIMP_TAC[] THEN USE_THEN "MC" MATCH_MP_TAC THEN
       REPEAT CONJ_TAC THEN
      (INT_ARITH_TAC ORELSE ASM_SIMP_TAC[DIFFERENTIAL_IN_CARRIER]);
      ALL_TAC] THEN
    SUBGOAL_THEN `map_frag (shih_homotopy B (group_simplicial_set g)
      (chains (product_set B (group_simplicial_set g)))) (k1 + q1)
      (product_action g B (k1 + q1) (tensor_frag (k1) (q1) (map_frag
      (eilenberg_maclane (tensor_product (chains B) (chains
      (group_simplicial_set g))) (chains (product_set B
      (group_simplicial_set g)))) (k1) (z1)) (y1))) = frag_0` (LABEL_TAC
      "e1") THENL
     [USE_THEN "A1" MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN
      (INT_ARITH_TAC ORELSE ASM_SIMP_TAC[DIFFERENTIAL_IN_CARRIER]);
      ALL_TAC] THEN
    SUBGOAL_THEN `map_frag (shih_homotopy B (group_simplicial_set g)
      (chains (product_set B (group_simplicial_set g)))) (k1 + q1)
      (map_frag (eilenberg_maclane (tensor_product (chains B) (chains
      (group_simplicial_set g))) (chains (product_set B
      (group_simplicial_set g)))) (k1 + q1) (module_action g
      (tensor_frag (k1) (q1) (z1) (y1)))) = frag_0` (LABEL_TAC
      "e2") THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN USE_THEN "MC" MATCH_MP_TAC THEN
       REPEAT CONJ_TAC THEN
      (INT_ARITH_TAC ORELSE ASM_SIMP_TAC[DIFFERENTIAL_IN_CARRIER]);
      ALL_TAC] THEN
    SUBGOAL_THEN `map_frag (alexander_whitney B (group_simplicial_set g)
      (chains (product_set B (group_simplicial_set g))) (tensor_product
      (chains B) (chains (group_simplicial_set g)))) (k1 + q1)
      (product_action g B (k1 + q1) (tensor_frag (k1) (q1) (map_frag
      (eilenberg_maclane (tensor_product (chains B) (chains
      (group_simplicial_set g))) (chains (product_set B
      (group_simplicial_set g)))) (k1) (z1)) (y1))) = module_action g
      (tensor_frag (k1) (q1) (z1) (y1))` (LABEL_TAC "e3") THENL
     [USE_THEN "AWL" (MP_TAC o SPECL [`k1:int`; `q1:int`; `k1 + q1`;
        `map_frag (eilenberg_maclane (tensor_product (chains B) (chains
          (group_simplicial_set g))) (chains (product_set B
          (group_simplicial_set g)))) (k1) (z1)`;
          `y1:generator frag`]) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `map_frag (alexander_whitney B (group_simplicial_set g)
      (chains (product_set B (group_simplicial_set g))) (tensor_product
      (chains B) (chains (group_simplicial_set g)))) (k1 + q1) (map_frag
      (eilenberg_maclane (tensor_product (chains B) (chains
      (group_simplicial_set g))) (chains (product_set B
      (group_simplicial_set g)))) (k1 + q1) (module_action g
      (tensor_frag (k1) (q1) (z1) (y1)))) = module_action g (tensor_frag
      (k1) (q1) (z1) (y1))` (LABEL_TAC "e4") THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN USE_THEN "MC" MATCH_MP_TAC THEN
       REPEAT CONJ_TAC THEN
      (INT_ARITH_TAC ORELSE ASM_SIMP_TAC[DIFFERENTIAL_IN_CARRIER]);
      ALL_TAC] THEN
    SUBGOAL_THEN `SND (complex_of (chains (product_set B
      (group_simplicial_set g)))) (k1 + q1) (product_action g B
      (k1 + q1) (tensor_frag (k1) (q1) (map_frag (eilenberg_maclane
      (tensor_product (chains B) (chains (group_simplicial_set g)))
      (chains (product_set B (group_simplicial_set g)))) (k1) (z1))
      (y1))) = frag_add (product_action g B ((k1 + q1) - &1)
      (tensor_frag (k1 - &1) (q1) (map_frag (eilenberg_maclane
      (tensor_product (chains B) (chains (group_simplicial_set g)))
      (chains (product_set B (group_simplicial_set g)))) (k1 - &1) (SND
      (complex_of (tensor_product (chains B) (chains
      (group_simplicial_set g)))) (k1) (z1))) (y1))) (frag_cmul
      (sign_power k1) (product_action g B ((k1 + q1) - &1) (tensor_frag
      (k1) (q1 - &1) (map_frag (eilenberg_maclane (tensor_product
      (chains B) (chains (group_simplicial_set g))) (chains (product_set
      B (group_simplicial_set g)))) (k1) (z1)) (SND (complex_of (chains
      (group_simplicial_set g))) (q1) (y1)))))` (LABEL_TAC "e5") THENL
     [USE_THEN "PL" (MP_TAC o SPECL [`k1:int`; `q1:int`; `k1 + q1`;
        `map_frag (eilenberg_maclane (tensor_product (chains B) (chains
          (group_simplicial_set g))) (chains (product_set B
          (group_simplicial_set g)))) (k1) (z1)`;
          `y1:generator frag`]) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `SND (complex_of (chains (product_set B
      (group_simplicial_set g)))) (k1 + q1) (map_frag (eilenberg_maclane
      (tensor_product (chains B) (chains (group_simplicial_set g)))
      (chains (product_set B (group_simplicial_set g)))) (k1 + q1)
      (module_action g (tensor_frag (k1) (q1) (z1) (y1)))) = map_frag
      (eilenberg_maclane (tensor_product (chains B) (chains
      (group_simplicial_set g))) (chains (product_set B
      (group_simplicial_set g)))) ((k1 + q1) - &1) (frag_add
      (module_action g (tensor_frag (k1 - &1) (q1) (SND (complex_of
      (tensor_product (chains B) (chains (group_simplicial_set g))))
      (k1) (z1)) (y1))) (frag_cmul (sign_power k1) (module_action g
      (tensor_frag (k1) (q1 - &1) (z1) (SND (complex_of (chains
      (group_simplicial_set g))) (q1) (y1))))))` (LABEL_TAC "e6") THENL
     [SUBGOAL_THEN `module_action g (tensor_frag (k1) (q1) (z1)
       (y1)) IN group_carrier (FST (complex_of (tensor_product (chains
       B) (chains (group_simplicial_set g)))) (k1 + q1))`
       ASSUME_TAC THENL
       [USE_THEN "MC" MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN
      (INT_ARITH_TAC ORELSE ASM_SIMP_TAC[DIFFERENTIAL_IN_CARRIER]);
        ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN AP_TERM_TAC THEN
      USE_THEN "ML" (MP_TAC o SPECL [`k1:int`; `q1:int`; `k1 + q1`;
        `z1:generator frag`; `y1:generator frag`]) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `map_frag (shih_homotopy B (group_simplicial_set g)
      (chains (product_set B (group_simplicial_set g))))
      ((k1 + q1) - &1) (product_action g B ((k1 + q1) - &1) (tensor_frag
      (k1 - &1) (q1) (map_frag (eilenberg_maclane (tensor_product
      (chains B) (chains (group_simplicial_set g))) (chains (product_set
      B (group_simplicial_set g)))) (k1 - &1) (SND (complex_of
      (tensor_product (chains B) (chains (group_simplicial_set g))))
      (k1) (z1))) (y1))) = frag_0` (LABEL_TAC "e7") THENL
     [USE_THEN "A1" MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN
      (INT_ARITH_TAC ORELSE ASM_SIMP_TAC[DIFFERENTIAL_IN_CARRIER]);
      ALL_TAC] THEN
    SUBGOAL_THEN `map_frag (shih_homotopy B (group_simplicial_set g)
      (chains (product_set B (group_simplicial_set g))))
      ((k1 + q1) - &1) (product_action g B ((k1 + q1) - &1) (tensor_frag
      (k1) (q1 - &1) (map_frag (eilenberg_maclane (tensor_product
      (chains B) (chains (group_simplicial_set g))) (chains (product_set
      B (group_simplicial_set g)))) (k1) (z1)) (SND (complex_of (chains
      (group_simplicial_set g))) (q1) (y1)))) = frag_0` (LABEL_TAC
      "e8") THENL
     [USE_THEN "A1" MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN
      (INT_ARITH_TAC ORELSE ASM_SIMP_TAC[DIFFERENTIAL_IN_CARRIER]);
      ALL_TAC] THEN
    SUBGOAL_THEN `map_frag (shih_homotopy B (group_simplicial_set g)
      (chains (product_set B (group_simplicial_set g))))
      ((k1 + q1) - &1) (map_frag (eilenberg_maclane (tensor_product
      (chains B) (chains (group_simplicial_set g))) (chains (product_set
      B (group_simplicial_set g)))) ((k1 + q1) - &1) (module_action g
      (tensor_frag (k1 - &1) (q1) (SND (complex_of (tensor_product
      (chains B) (chains (group_simplicial_set g)))) (k1) (z1))
      (y1)))) = frag_0` (LABEL_TAC "e9") THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN USE_THEN "MC" MATCH_MP_TAC THEN
       REPEAT CONJ_TAC THEN
      (INT_ARITH_TAC ORELSE ASM_SIMP_TAC[DIFFERENTIAL_IN_CARRIER]);
      ALL_TAC] THEN
    SUBGOAL_THEN `map_frag (shih_homotopy B (group_simplicial_set g)
      (chains (product_set B (group_simplicial_set g))))
      ((k1 + q1) - &1) (map_frag (eilenberg_maclane (tensor_product
      (chains B) (chains (group_simplicial_set g))) (chains (product_set
      B (group_simplicial_set g)))) ((k1 + q1) - &1) (module_action g
      (tensor_frag (k1) (q1 - &1) (z1) (SND (complex_of (chains
      (group_simplicial_set g))) (q1) (y1))))) = frag_0` (LABEL_TAC
      "e10") THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN USE_THEN "MC" MATCH_MP_TAC THEN
       REPEAT CONJ_TAC THEN
      (INT_ARITH_TAC ORELSE ASM_SIMP_TAC[DIFFERENTIAL_IN_CARRIER]);
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`k1 + q1`; `frag_sub (product_action g B
      (k1 + q1) (tensor_frag (k1) (q1) (map_frag (eilenberg_maclane
      (tensor_product (chains B) (chains (group_simplicial_set g)))
      (chains (product_set B (group_simplicial_set g)))) (k1) (z1))
      (y1))) (map_frag (eilenberg_maclane (tensor_product (chains B)
      (chains (group_simplicial_set g))) (chains (product_set B
      (group_simplicial_set g)))) (k1 + q1) (module_action g
      (tensor_frag (k1) (q1) (z1) (y1))))`] o
      check (fun th -> let has c = can (find_term (fun t ->
        is_const t &&
      fst(dest_const t) = c)) (concl th) in
      has "frag_add" && has "shih_homotopy" && has
        "alexander_whitney")) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[CARRIER_COMPLEX_OF_CLOSED]; ALL_TAC] THEN
    REWRITE_TAC[MAP_FRAG_CLAUSES; SND_COMPLEX_OF_CLAUSES] THEN
    MAP_EVERY (fun l -> USE_THEN l (fun th -> REWRITE_TAC[th]))
     ["e1"; "e2"; "e3"; "e4"; "e5"; "e6"] THEN
    REWRITE_TAC[MAP_FRAG_CLAUSES; SND_COMPLEX_OF_CLAUSES] THEN
    MAP_EVERY (fun l -> USE_THEN l (fun th -> REWRITE_TAC[th]))
     ["e7"; "e8"; "e9"; "e10"] THEN
    CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `!n1 m1 x. m1 = n1 + &1
    /\ x IN group_carrier (FST (complex_of (chains (product_set B
    (group_simplicial_set g)))) (n1))
    ==> map_frag (shih_homotopy B (group_simplicial_set g) (chains
      (product_set B (group_simplicial_set g)))) (m1) (map_frag
      (shih_homotopy B (group_simplicial_set g) (chains (product_set B
      (group_simplicial_set g)))) (n1) (x)) = frag_0` (LABEL_TAC
      "HH") THENL
   [REPEAT GEN_TAC THEN
     DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)
    THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!k1 kk q1 n1 z1 y1. kk = k1 + &1 /\ n1 = kk + q1 /\
    z1 IN group_carrier (FST (complex_of (chains (product_set B
      (group_simplicial_set g)))) (k1))
      /\ y1 IN group_carrier (FST (complex_of (chains
      (group_simplicial_set g))) (q1))
    ==> map_frag (shih_homotopy B (group_simplicial_set g) (chains
      (product_set B (group_simplicial_set g)))) (n1) (product_action g
      B (n1) (tensor_frag (kk) (q1) (map_frag (shih_homotopy B
      (group_simplicial_set g) (chains (product_set B
      (group_simplicial_set g)))) (k1) (z1)) (y1))) = frag_0`
  (LABEL_TAC "A2F") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      concl th = `kk = k1 + &1`)) THEN
    USE_THEN "A2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* (c): Theta_y (z) = h rho (z (x) y) - rho (h z (x) y) is 0 *)
  SUBGOAL_THEN `!k1 q1 z1 y1. z1 IN group_carrier (FST (complex_of
    (chains (product_set B (group_simplicial_set g)))) (k1))
    /\ y1 IN group_carrier (FST (complex_of (chains
    (group_simplicial_set g))) (q1))
    ==> map_frag (shih_homotopy B (group_simplicial_set g) (chains
      (product_set B (group_simplicial_set g)))) (k1 + q1)
      (product_action g B (k1 + q1) (tensor_frag (k1) (q1) (z1)
      (y1))) = product_action g B ((k1 + &1) + q1) (tensor_frag
      (k1 + &1) (q1) (map_frag (shih_homotopy B (group_simplicial_set g)
      (chains (product_set B (group_simplicial_set g)))) (k1)
      (z1)) (y1))`
  (LABEL_TAC "CC") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(k1 + &1) + q1 = (k1 + q1) + &1` SUBST1_TAC THENL
     [INT_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `product_action g B (k1 + q1) (tensor_frag (k1) (q1)
      (z1) (y1)) IN group_carrier (FST (complex_of (chains (product_set
      B (group_simplicial_set g)))) (k1 + q1))` (LABEL_TAC "g1") THENL
     [USE_THEN "RC" MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN
      (INT_ARITH_TAC ORELSE ASM_SIMP_TAC[DIFFERENTIAL_IN_CARRIER]);
      ALL_TAC] THEN
    SUBGOAL_THEN `product_action g B ((k1 + q1) + &1) (tensor_frag
      (k1 + &1) (q1) (map_frag (shih_homotopy B (group_simplicial_set g)
      (chains (product_set B (group_simplicial_set g)))) (k1) (z1))
      (y1)) IN group_carrier (FST (complex_of (chains (product_set B
      (group_simplicial_set g)))) ((k1 + q1) + &1))` (LABEL_TAC
      "g2") THENL
     [USE_THEN "RC" MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN
      (INT_ARITH_TAC ORELSE ASM_SIMP_TAC[DIFFERENTIAL_IN_CARRIER]);
      ALL_TAC] THEN
    SUBGOAL_THEN `map_frag (shih_homotopy B (group_simplicial_set g)
      (chains (product_set B (group_simplicial_set g)))) (k1 + q1)
      (product_action g B (k1 + q1) (tensor_frag (k1) (q1) (z1)
      (y1))) IN group_carrier (FST (complex_of (chains (product_set B
      (group_simplicial_set g)))) ((k1 + q1) + &1))` (LABEL_TAC
      "g3") THENL
     [ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `map_frag (shih_homotopy B (group_simplicial_set g)
      (chains (product_set B (group_simplicial_set g))))
      ((k1 + q1) + &1) (map_frag (shih_homotopy B (group_simplicial_set
      g) (chains (product_set B (group_simplicial_set g)))) (k1 + q1)
      (product_action g B (k1 + q1) (tensor_frag (k1) (q1) (z1)
      (y1)))) = frag_0` (LABEL_TAC "t1") THENL
     [ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `map_frag (shih_homotopy B (group_simplicial_set g)
      (chains (product_set B (group_simplicial_set g))))
      ((k1 + q1) + &1) (product_action g B ((k1 + q1) + &1) (tensor_frag
      (k1 + &1) (q1) (map_frag (shih_homotopy B (group_simplicial_set g)
      (chains (product_set B (group_simplicial_set g)))) (k1) (z1))
      (y1))) = frag_0` (LABEL_TAC "t2") THENL
     [USE_THEN "A2F" MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN
      (INT_ARITH_TAC ORELSE ASM_SIMP_TAC[DIFFERENTIAL_IN_CARRIER]);
      ALL_TAC] THEN
    SUBGOAL_THEN `map_frag (alexander_whitney B (group_simplicial_set g)
      (chains (product_set B (group_simplicial_set g))) (tensor_product
      (chains B) (chains (group_simplicial_set g)))) ((k1 + q1) + &1)
      (map_frag (shih_homotopy B (group_simplicial_set g) (chains
      (product_set B (group_simplicial_set g)))) (k1 + q1)
      (product_action g B (k1 + q1) (tensor_frag (k1) (q1) (z1)
      (y1)))) = frag_0` (LABEL_TAC "t3") THENL
     [ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `map_frag (alexander_whitney B (group_simplicial_set g)
      (chains (product_set B (group_simplicial_set g))) (tensor_product
      (chains B) (chains (group_simplicial_set g)))) ((k1 + q1) + &1)
      (product_action g B ((k1 + q1) + &1) (tensor_frag (k1 + &1) (q1)
      (map_frag (shih_homotopy B (group_simplicial_set g) (chains
      (product_set B (group_simplicial_set g)))) (k1) (z1))
      (y1))) = frag_0` (LABEL_TAC "t4") THENL
     [USE_THEN "AWL" (MP_TAC o SPECL [`k1 + &1`; `q1:int`;
       `(k1 + q1) + &1`;
        `map_frag (shih_homotopy B (group_simplicial_set g) (chains
          (product_set B (group_simplicial_set g)))) (k1) (z1)`;
          `y1:generator frag`]) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[] THEN INT_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
      ASM_SIMP_TAC[TENSOR_FRAG_CLAUSES] THEN
      USE_THEN "LIN" (fun th -> REWRITE_TAC[th]);
      ALL_TAC] THEN
    SUBGOAL_THEN `SND (complex_of (chains (product_set B
      (group_simplicial_set g)))) ((k1 + q1) + &1) (map_frag
      (shih_homotopy B (group_simplicial_set g) (chains (product_set B
      (group_simplicial_set g)))) (k1 + q1) (product_action g B
      (k1 + q1) (tensor_frag (k1) (q1) (z1) (y1)))) = frag_sub (frag_sub
      (product_action g B (k1 + q1) (tensor_frag (k1) (q1) (z1) (y1)))
      (map_frag (eilenberg_maclane (tensor_product (chains B) (chains
      (group_simplicial_set g))) (chains (product_set B
      (group_simplicial_set g)))) (k1 + q1) (map_frag (alexander_whitney
      B (group_simplicial_set g) (chains (product_set B
      (group_simplicial_set g))) (tensor_product (chains B) (chains
      (group_simplicial_set g)))) (k1 + q1) (product_action g B
      (k1 + q1) (tensor_frag (k1) (q1) (z1) (y1)))))) (map_frag
      (shih_homotopy B (group_simplicial_set g) (chains (product_set B
      (group_simplicial_set g)))) ((k1 + q1) - &1) (SND (complex_of
      (chains (product_set B (group_simplicial_set g)))) (k1 + q1)
      (product_action g B (k1 + q1) (tensor_frag (k1) (q1) (z1)
      (y1)))))` (LABEL_TAC "t5") THENL
     [FIRST_ASSUM(MP_TAC o SPECL [`k1 + q1:int`; `product_action g B
       (k1 + q1) (tensor_frag (k1) (q1) (z1) (y1))`] o check (fun th ->
       let has c = can (find_term (fun t -> is_const t &&
      fst(dest_const t) = c)) (concl th) in
      has "frag_add" && has "shih_homotopy" && has
        "alexander_whitney")) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        CONV_TAC FRAG_MODULE;
      ALL_TAC] THEN
    SUBGOAL_THEN `SND (complex_of (chains (product_set B
      (group_simplicial_set g)))) (k1 + q1) (product_action g B
      (k1 + q1) (tensor_frag (k1) (q1) (z1) (y1))) = frag_add
      (product_action g B ((k1 + q1) - &1) (tensor_frag (k1 - &1) (q1)
      (SND (complex_of (chains (product_set B (group_simplicial_set
      g)))) (k1) (z1)) (y1))) (frag_cmul (sign_power k1) (product_action
      g B ((k1 + q1) - &1) (tensor_frag (k1) (q1 - &1) (z1) (SND
      (complex_of (chains (group_simplicial_set g))) (q1) (y1)))))`
      (LABEL_TAC "t6") THENL
     [USE_THEN "PL" (MP_TAC o SPECL [`k1:int`; `q1:int`; `k1 + q1`;
        `z1:generator frag`; `y1:generator frag`]) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `map_frag (alexander_whitney B (group_simplicial_set g)
      (chains (product_set B (group_simplicial_set g))) (tensor_product
      (chains B) (chains (group_simplicial_set g)))) (k1 + q1)
      (product_action g B (k1 + q1) (tensor_frag (k1) (q1) (z1)
      (y1))) = module_action g (tensor_frag (k1) (q1) (map_frag
      (alexander_whitney B (group_simplicial_set g) (chains (product_set
      B (group_simplicial_set g))) (tensor_product (chains B) (chains
      (group_simplicial_set g)))) (k1) (z1)) (y1))` (LABEL_TAC
      "t7") THENL
     [USE_THEN "AWL" (MP_TAC o SPECL [`k1:int`; `q1:int`; `k1 + q1`;
        `z1:generator frag`; `y1:generator frag`]) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `map_frag (eilenberg_maclane (tensor_product (chains B)
      (chains (group_simplicial_set g))) (chains (product_set B
      (group_simplicial_set g)))) (k1 + q1) (module_action g
      (tensor_frag (k1) (q1) (map_frag (alexander_whitney B
      (group_simplicial_set g) (chains (product_set B
      (group_simplicial_set g))) (tensor_product (chains B) (chains
      (group_simplicial_set g)))) (k1) (z1)) (y1))) = product_action g B
      (k1 + q1) (tensor_frag (k1) (q1) (map_frag (eilenberg_maclane
      (tensor_product (chains B) (chains (group_simplicial_set g)))
      (chains (product_set B (group_simplicial_set g)))) (k1) (map_frag
      (alexander_whitney B (group_simplicial_set g) (chains (product_set
      B (group_simplicial_set g))) (tensor_product (chains B) (chains
      (group_simplicial_set g)))) (k1) (z1))) (y1))` (LABEL_TAC
      "t8") THENL
     [CONV_TAC SYM_CONV THEN USE_THEN "BB" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `SND (complex_of (chains (product_set B
      (group_simplicial_set g)))) ((k1 + q1) + &1) (product_action g B
      ((k1 + q1) + &1) (tensor_frag (k1 + &1) (q1) (map_frag
      (shih_homotopy B (group_simplicial_set g) (chains (product_set B
      (group_simplicial_set g)))) (k1) (z1)) (y1))) = frag_add
      (product_action g B (k1 + q1) (tensor_frag (k1) (q1) (SND
      (complex_of (chains (product_set B (group_simplicial_set g))))
      (k1 + &1) (map_frag (shih_homotopy B (group_simplicial_set g)
      (chains (product_set B (group_simplicial_set g)))) (k1) (z1)))
      (y1))) (frag_cmul (sign_power (k1 + &1)) (product_action g B
      (k1 + q1) (tensor_frag (k1 + &1) (q1 - &1) (map_frag
      (shih_homotopy B (group_simplicial_set g) (chains (product_set B
      (group_simplicial_set g)))) (k1) (z1)) (SND (complex_of (chains
      (group_simplicial_set g))) (q1) (y1)))))` (LABEL_TAC "t9") THENL
     [USE_THEN "PL" (MP_TAC o SPECL [`k1 + &1`; `q1:int`;
       `(k1 + q1) + &1`;
        `map_frag (shih_homotopy B (group_simplicial_set g) (chains
          (product_set B (group_simplicial_set g)))) (k1) (z1)`;
          `y1:generator frag`]) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[] THEN INT_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[INT_ARITH `(x + &1) - &1 = x`];
      ALL_TAC] THEN
    SUBGOAL_THEN `SND (complex_of (chains (product_set B
      (group_simplicial_set g)))) (k1 + &1) (map_frag (shih_homotopy B
      (group_simplicial_set g) (chains (product_set B
      (group_simplicial_set g)))) (k1) (z1)) = frag_sub (frag_sub
      (z1:generator frag) (map_frag (eilenberg_maclane (tensor_product
      (chains B) (chains (group_simplicial_set g))) (chains (product_set
      B (group_simplicial_set g)))) (k1) (map_frag (alexander_whitney B
      (group_simplicial_set g) (chains (product_set B
      (group_simplicial_set g))) (tensor_product (chains B) (chains
      (group_simplicial_set g)))) (k1) (z1)))) (map_frag (shih_homotopy
      B (group_simplicial_set g) (chains (product_set B
      (group_simplicial_set g)))) (k1 - &1) (SND (complex_of (chains
      (product_set B (group_simplicial_set g)))) (k1) (z1)))` (LABEL_TAC
      "t10") THENL
     [FIRST_ASSUM(MP_TAC o SPECL [`k1:int`; `z1:generator frag`] o check
       (fun th -> let has c = can (find_term (fun t -> is_const t &&
      fst(dest_const t) = c)) (concl th) in
      has "frag_add" && has "shih_homotopy" && has
        "alexander_whitney")) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        CONV_TAC FRAG_MODULE;
      ALL_TAC] THEN
    SUBGOAL_THEN `sign_power (k1 + &1) = -- sign_power k1` (LABEL_TAC
      "t11") THENL
     [REWRITE_TAC[SIGN_POWER_ADD; SIGN_POWER_VALUES] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `product_action g B ((k1 + q1) - &1) (tensor_frag
      (k1 - &1) (q1) (SND (complex_of (chains (product_set B
      (group_simplicial_set g)))) (k1) (z1)) (y1)) IN group_carrier (FST
      (complex_of (chains (product_set B (group_simplicial_set g))))
      ((k1 + q1) - &1))` (LABEL_TAC "g4") THENL
     [USE_THEN "RC" MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN
      (INT_ARITH_TAC ORELSE ASM_SIMP_TAC[DIFFERENTIAL_IN_CARRIER]);
      ALL_TAC] THEN
    SUBGOAL_THEN `product_action g B ((k1 + q1) - &1) (tensor_frag (k1)
      (q1 - &1) (z1) (SND (complex_of (chains (group_simplicial_set g)))
      (q1) (y1))) IN group_carrier (FST (complex_of (chains (product_set
      B (group_simplicial_set g)))) ((k1 + q1) - &1))` (LABEL_TAC
      "g5") THENL
     [USE_THEN "RC" MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN
      (INT_ARITH_TAC ORELSE ASM_SIMP_TAC[DIFFERENTIAL_IN_CARRIER]);
      ALL_TAC] THEN
    SUBGOAL_THEN `map_frag (shih_homotopy B (group_simplicial_set g)
      (chains (product_set B (group_simplicial_set g)))) (k1 + q1)
      (map_frag (shih_homotopy B (group_simplicial_set g) (chains
      (product_set B (group_simplicial_set g)))) ((k1 + q1) - &1)
      (product_action g B ((k1 + q1) - &1) (tensor_frag (k1 - &1) (q1)
      (SND (complex_of (chains (product_set B (group_simplicial_set
      g)))) (k1) (z1)) (y1)))) = frag_0` (LABEL_TAC "t12") THENL
     [USE_THEN "HH" MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN
      (INT_ARITH_TAC ORELSE ASM_SIMP_TAC[DIFFERENTIAL_IN_CARRIER]);
      ALL_TAC] THEN
    SUBGOAL_THEN `map_frag (shih_homotopy B (group_simplicial_set g)
      (chains (product_set B (group_simplicial_set g)))) (k1 + q1)
      (map_frag (shih_homotopy B (group_simplicial_set g) (chains
      (product_set B (group_simplicial_set g)))) ((k1 + q1) - &1)
      (product_action g B ((k1 + q1) - &1) (tensor_frag (k1) (q1 - &1)
      (z1) (SND (complex_of (chains (group_simplicial_set g))) (q1)
      (y1))))) = frag_0` (LABEL_TAC "t13") THENL
     [USE_THEN "HH" MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN
      (INT_ARITH_TAC ORELSE ASM_SIMP_TAC[DIFFERENTIAL_IN_CARRIER]);
      ALL_TAC] THEN
    SUBGOAL_THEN `map_frag (shih_homotopy B (group_simplicial_set g)
      (chains (product_set B (group_simplicial_set g)))) (k1 + q1)
      (product_action g B (k1 + q1) (tensor_frag (k1) (q1) (map_frag
      (shih_homotopy B (group_simplicial_set g) (chains (product_set B
      (group_simplicial_set g)))) (k1 - &1) (SND (complex_of (chains
      (product_set B (group_simplicial_set g)))) (k1) (z1)))
      (y1))) = frag_0` (LABEL_TAC "t14") THENL
     [USE_THEN "A2F" MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN
      (INT_ARITH_TAC ORELSE ASM_SIMP_TAC[DIFFERENTIAL_IN_CARRIER]);
      ALL_TAC] THEN
    SUBGOAL_THEN `map_frag (shih_homotopy B (group_simplicial_set g)
      (chains (product_set B (group_simplicial_set g)))) (k1 + q1)
      (product_action g B (k1 + q1) (tensor_frag (k1 + &1) (q1 - &1)
      (map_frag (shih_homotopy B (group_simplicial_set g) (chains
      (product_set B (group_simplicial_set g)))) (k1) (z1)) (SND
      (complex_of (chains (group_simplicial_set g))) (q1)
      (y1)))) = frag_0` (LABEL_TAC "t15") THENL
     [USE_THEN "A2F" MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN
      (INT_ARITH_TAC ORELSE ASM_SIMP_TAC[DIFFERENTIAL_IN_CARRIER]);
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`(k1 + q1) + &1`; `frag_sub (map_frag
      (shih_homotopy B (group_simplicial_set g) (chains (product_set B
      (group_simplicial_set g)))) (k1 + q1) (product_action g B
      (k1 + q1) (tensor_frag (k1) (q1) (z1) (y1)))) (product_action g B
      ((k1 + q1) + &1) (tensor_frag (k1 + &1) (q1) (map_frag
      (shih_homotopy B (group_simplicial_set g) (chains (product_set B
      (group_simplicial_set g)))) (k1) (z1)) (y1)))`] o
      check (fun th -> let has c = can (find_term (fun t ->
        is_const t &&
      fst(dest_const t) = c)) (concl th) in
      has "frag_add" && has "shih_homotopy" && has
        "alexander_whitney")) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[CARRIER_COMPLEX_OF_CLOSED]; ALL_TAC] THEN
    REWRITE_TAC[INT_ARITH `(x + &1) - &1 = x`] THEN
    REWRITE_TAC[MAP_FRAG_CLAUSES; SND_COMPLEX_OF_CLAUSES] THEN
    MAP_EVERY (fun l -> USE_THEN l (fun th -> REWRITE_TAC[th]))
     ["t1"; "t2"; "t3"; "t4"; "t5"; "t9"] THEN
    MAP_EVERY (fun l -> USE_THEN l (fun th -> REWRITE_TAC[th]))
     ["t6"; "t7"; "t10"; "t11"] THEN
    USE_THEN "t8" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "LIN" (fun th -> REWRITE_TAC[th; TENSOR_FRAG_CLAUSES;
      MAP_FRAG_CLAUSES; SND_COMPLEX_OF_CLAUSES]) THEN
    MAP_EVERY (fun l -> USE_THEN l (fun th -> REWRITE_TAC[th]))
     ["t12"; "t13"; "t14"; "t15"] THEN
    CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "A1" MATCH_MP_TAC; USE_THEN "A2" MATCH_MP_TAC;
    USE_THEN "BB" MATCH_MP_TAC; USE_THEN "CC" MATCH_MP_TAC] THEN
  ASM_REWRITE_TAC[]);;

(* on the chains of A (x) A the product of C(G) is psi_* = kappa_* o g,
   the shuffle map followed by the group law (Lemma "The product and
   the actions" (a)) *)
let GROUP_ALGEBRA_SHUFFLE_MAP = prove
 (`!g n x.
     valid_simplicial_group g /\
     x IN group_carrier
            (FST (complex_of (tensor_product
                    (chains (group_simplicial_set g))
                    (chains (group_simplicial_set g)))) n)
     ==> map_frag (algebra_product (simplicial_group_algebra g
                    (chains (group_simplicial_set g)))) n x =
         shuffle_map_frag (group_simplicial_set g)
           (group_simplicial_set g)
           (simplicial_product g) n x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    VALID_SIMPLICIAL_GROUP_LAWS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_ALGEBRA_PRODUCT) THEN
  MP_TAC(ISPECL [`group_simplicial_set g`; `group_simplicial_set g`;
    `group_simplicial_set g`; `simplicial_product g`]
      SHUFFLE_PRODUCTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!n a b. shuffle_map_frag (group_simplicial_set g)
      (group_simplicial_set g) (simplicial_product g) n (frag_sub a b) =
    frag_sub (shuffle_map_frag (group_simplicial_set g)
      (group_simplicial_set g) (simplicial_product g) n a)
      (shuffle_map_frag (group_simplicial_set g)
      (group_simplicial_set g) (simplicial_product g) n b) /\
    shuffle_map_frag (group_simplicial_set g)
      (group_simplicial_set g) (simplicial_product g) n frag_0 = frag_0`
  ASSUME_TAC THENL
   [REWRITE_TAC[shuffle_map_frag; pair_map_frag; MAP_FRAG_CLAUSES;
      FRAG_EXTEND_SUB; FRAG_EXTEND_0];
    ALL_TAC] THEN
  UNDISCH_TAC `x IN group_carrier
            (FST (complex_of (tensor_product
                    (chains (group_simplicial_set g))
                    (chains (group_simplicial_set g)))) n)` THEN
  SPEC_TAC(`x:generator frag`,`x:generator frag`) THEN
  REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM] THEN
  MATCH_MP_TAC FRAG_INDUCTION THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; MAP_FRAG_CLAUSES] THEN
  CONJ_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  X_GEN_TAC `a:generator` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP
    (CONJUNCT1(CONJUNCT2 TENSOR_PRODUCT_CLAUSES))) THEN
  DISCH_THEN(X_CHOOSE_THEN `p:int` (X_CHOOSE_THEN `q:int`
    (X_CHOOSE_THEN `a1:generator` (X_CHOOSE_THEN `b1:generator`
      SUBST_ALL_TAC)))) THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[CONJUNCT1 TENSOR_PRODUCT_CLAUSES;
    CHAINS_MEMBER]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (SUBST_ALL_TAC o SYM) (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `u0:simplex` STRIP_ASSUME_TAC)
    (X_CHOOSE_THEN `v0:simplex` STRIP_ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[CONJUNCT2 GENERATORS_AS_PAIRS] THEN
  ASM_SIMP_TAC[ABSTRACT_SIMPLEX_MEMBER]);;

(* kappa_* rho (z (x) y) = kappa_* z . y for chains z of C(F x F) and y
   of A (the proof of Theorem "The algebra of a simplicial group", by
   Lemma "The product and the actions" (a), (b), Lemma "The action on a
   simplicial group" (b) and the associativity of the group) *)
let PRODUCT_ACTION_GROUP_PRODUCT = prove
 (`!g n q z y.
     valid_simplicial_group g /\
     z IN group_carrier
            (FST (complex_of (chains (product_set
              (group_simplicial_set g)
                                        (group_simplicial_set
                                          g)))) n) /\
     y IN group_carrier (FST (complex_of (chains
       (group_simplicial_set g)))
                           q)
     ==> pair_map_frag (simplicial_product g) (n + q)
           (product_action g (group_simplicial_set g) (n + q)
              (tensor_frag n q z y)) =
         map_frag (algebra_product (simplicial_group_algebra g
                     (chains (group_simplicial_set g)))) (n + q)
           (tensor_frag n q (pair_map_frag (simplicial_product
             g) n z) y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    VALID_SIMPLICIAL_GROUP_LAWS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_ALGEBRA_PRODUCT) THEN
  MP_TAC(ISPECL [`group_simplicial_set g`; `group_simplicial_set g`;
    `group_simplicial_set g`; `simplicial_product g`]
      SHUFFLE_PRODUCTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`chains (product_set (group_simplicial_set g)
      (group_simplicial_set g))`; `chains (group_simplicial_set g)`;
    `n:int`; `q:int`;
    `\x y. pair_map_frag (simplicial_product g) (n + q)
             (product_action g (group_simplicial_set g) (n + q)
                (tensor_frag n q x y))`;
    `\x y. map_frag (algebra_product (simplicial_group_algebra g
                     (chains (group_simplicial_set g)))) (n + q)
           (tensor_frag n q (pair_map_frag (simplicial_product
             g) n x) y)`]
    CARRIER_BILINEAR_EQ) THEN
  BETA_TAC THEN ANTS_TAC THENL
   [ALL_TAC; DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `!n x x'. product_action g (group_simplicial_set g) n
      (frag_sub x x') =
    frag_sub (product_action g (group_simplicial_set g) n x)
      (product_action g (group_simplicial_set g) n x')`
  ASSUME_TAC THENL
   [REWRITE_TAC[product_action; shuffle_map_frag; pair_map_frag;
      MAP_FRAG_CLAUSES; FRAG_EXTEND_SUB];
    ALL_TAC] THEN
  REPLICATE_TAC 4 (CONJ_TAC THENL
   [ASM_REWRITE_TAC[pair_map_frag; FRAG_EXTEND_SUB; TENSOR_FRAG_CLAUSES;
      MAP_FRAG_CLAUSES];
    ALL_TAC]) THEN
  MAP_EVERY X_GEN_TAC [`a:generator`; `b:generator`] THEN
  REWRITE_TAC[CHAINS_MEMBER; PRODUCT_SET_PARTS] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `s:simplex` (CONJUNCTS_THEN2 SUBST1_TAC
      (X_CHOOSE_THEN `u:abstract_simplex` (X_CHOOSE_THEN
        `v:abstract_simplex` STRIP_ASSUME_TAC))))
    (X_CHOOSE_THEN `t:simplex` STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `frag_of (Gmsm (Crpr u v)) = pair_frag u v` SUBST1_TAC
  THENL
   [MATCH_MP_TAC(CONJUNCT1 GENERATORS_AS_PAIRS) THEN
    MAP_EVERY EXISTS_TAC [`group_simplicial_set g`;
      `group_simplicial_set g`; `n:int`] THEN
    ASM_REWRITE_TAC[PRODUCT_SET_PARTS; injectivity "simplex"] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `frag_of (Gmsm t) = abstract_frag (abstract_simplex t)`
  SUBST1_TAC THENL
   [REWRITE_TAC[abstract_simplex; abstract_frag;
     degeneracy_is_identity];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM ABSTRACT_SIMPLEX_MEMBER]) THEN
  ABBREV_TAC `y0 = abstract_simplex t` THEN
  ASM_SIMP_TAC[PRODUCT_ACTION_PAIRS] THEN
  ASM_SIMP_TAC[GSYM tensor_pair_frag] THEN
  REWRITE_TAC[pair_map_frag; FRAG_EXTEND_FRAG_EXTEND] THEN
  REWRITE_TAC[GSYM pair_map_frag] THEN
  MATCH_MP_TAC FRAG_EXTEND_EQ THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`alpha:int list`; `beta:int list`] THEN
  DISCH_TAC THEN CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  SUBGOAL_THEN `&0 <= n /\ &0 <= q` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ABSTRACT_MEMBER_DIMENSION]; ALL_TAC] THEN
  MP_TAC(SPECL [`n:int`; `q:int`; `alpha:int list`; `beta:int list`]
    SHUFFLE_FAMILY_SUPPORT) THEN
  ASM_REWRITE_TAC[shuffle_pair] THEN STRIP_TAC THEN
  MAP_EVERY (fun (n,a,l) ->
    MP_TAC(ISPECL [`group_simplicial_set g`; n; a; l] ACTION_MEMBER))
   [`n:int`,`u:abstract_simplex`,`alpha:int list`;
    `n:int`,`v:abstract_simplex`,`alpha:int list`;
    `q:int`,`y0:abstract_simplex`,`beta:int list`] THEN
  ASM_REWRITE_TAC[INT_ARITH `(a + &1) - &1 = a`] THEN
  REPEAT DISCH_TAC THEN
  ASM_SIMP_TAC[SIMPLICIAL_GROUP_ACTION_PRODUCT;
    INT_ARITH `(a + &1) - &1 = a`]);;

(* ------------------------------------------------------------------------- *)
(* Theorem "The algebra of a simplicial group".                              *)
(* ------------------------------------------------------------------------- *)

(* C(G) with the product of simplicial_group_algebra is a valid algebra,
   and R (R (z' (x) y) (x) y') = R (z' (x) (y . y')) *)
let VALID_SIMPLICIAL_GROUP_ALGEBRA = prove
 (`!g. valid_simplicial_group g
       ==> valid_algebra (simplicial_group_algebra g
                            (chains (group_simplicial_set g))) /\
           (!B k q r z y y'.
              valid_simplicial_set B /\
              z IN group_carrier
                     (FST (complex_of (tensor_product (chains B)
                        (chains (group_simplicial_set g)))) k) /\
              y IN group_carrier
                     (FST (complex_of (chains
                       (group_simplicial_set g))) q)
                /\
              y' IN group_carrier
                      (FST (complex_of (chains
                        (group_simplicial_set g))) r)
              ==> module_action g
                    (tensor_frag (k + q) r
                       (module_action g (tensor_frag k q z y)) y') =
                  module_action g
                    (tensor_frag k (q + r) z
                       (map_frag (algebra_product
                                    (simplicial_group_algebra g
                                       (chains
                                         (group_simplicial_set g))))
                          (q + r) (tensor_frag q r y y'))))`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    VALID_SIMPLICIAL_GROUP_LAWS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_ALGEBRA_PRODUCT) THEN
  MP_TAC(ISPECL [`group_simplicial_set g`; `group_simplicial_set g`]
    VALID_EILENBERG_ZILBER) THEN
  ASM_REWRITE_TAC[eilenberg_zilber; reduction] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP REDUCTION_CARRIER_FACTS) THEN
  (* the associativity: (x . x') . y = kappa rho (g (x (x) x') (x) y) =
     kappa g R ((x (x) x') (x) y) = x . (x' . y) *)
  SUBGOAL_THEN `!p q r x y z.
      x IN group_carrier (FST (complex_of (chains (group_simplicial_set
        g))) (p)) /\ y IN group_carrier (FST (complex_of (chains
        (group_simplicial_set g))) (q))
        /\ z IN group_carrier (FST (complex_of (chains
        (group_simplicial_set g))) (r))
      ==> map_frag (algebra_product (simplicial_group_algebra g (chains
        (group_simplicial_set g)))) ((p + q) + r)
            (tensor_frag (p + q) r
               (map_frag (algebra_product (simplicial_group_algebra g
                 (chains (group_simplicial_set g)))) (p + q)
                 (tensor_frag p q x y)) z) =
          map_frag (algebra_product (simplicial_group_algebra g (chains
            (group_simplicial_set g)))) (p + (q + r))
            (tensor_frag p (q + r) x
               (map_frag (algebra_product (simplicial_group_algebra g
                 (chains (group_simplicial_set g)))) (q + r)
                 (tensor_frag q r y z)))`
  (LABEL_TAC "AS") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `tensor_frag p q x y IN
      group_carrier (FST (complex_of (tensor_product (chains
        (group_simplicial_set g)) (chains (group_simplicial_set g))))
        (p + q))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[TENSOR_FRAG_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN `map_frag (eilenberg_maclane (tensor_product (chains
      (group_simplicial_set g)) (chains (group_simplicial_set g)))
      (chains (product_set (group_simplicial_set g)
      (group_simplicial_set g)))) (p + q) (tensor_frag p q x y) IN
      group_carrier (FST (complex_of (chains (product_set
        (group_simplicial_set g) (group_simplicial_set g)))) (p + q))`
        ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_ALGEBRA_SHUFFLE_MAP] THEN
    REWRITE_TAC[shuffle_map_frag] THEN
    ASM_SIMP_TAC[GSYM PRODUCT_ACTION_GROUP_PRODUCT] THEN
    MP_TAC(ISPECL [`g:simplicial_group`; `group_simplicial_set g`;
      `p + q:int`; `r:int`;
      `frag_0:generator frag`; `tensor_frag p q x y`;
        `z:generator frag`]
      EILENBERG_ZILBER_LINEAR) THEN
    ASM_REWRITE_TAC[CARRIER_COMPLEX_OF_CLOSED] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2
      th))])
    THEN
    REWRITE_TAC[GSYM shuffle_map_frag] THEN
    MP_TAC(ISPECL [`g:simplicial_group`; `group_simplicial_set g`;
      `p + q:int`; `r:int`;
      `tensor_frag p q x y`; `z:generator frag`]
      MODULE_ACTION_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[GSYM GROUP_ALGEBRA_SHUFFLE_MAP] THEN
    REWRITE_TAC[MODULE_ACTION_TENSOR; INT_ADD_ASSOC];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `simplicial_group_algebra g (chains
     (group_simplicial_set g)) =
      Algb (chains (group_simplicial_set g)) (algebra_product
        (simplicial_group_algebra g (chains (group_simplicial_set g))))`
        SUBST1_TAC THENL
     [REWRITE_TAC[simplicial_group_algebra; LET_DEF; LET_END_DEF;
        algebra_product];
      ALL_TAC] THEN
    REWRITE_TAC[valid_algebra] THEN ASM_SIMP_TAC[VALID_CHAINS];
    ALL_TAC] THEN
  (* the last claim, on z' = w (x) x *)
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (find_term ((=) `z:generator frag`)) (concl th))) THEN
  SPEC_TAC(`z:generator frag`,`z:generator frag`) THEN
  MATCH_MP_TAC TENSOR_CARRIER_INDUCT THEN
  SUBGOAL_THEN `!c c'. module_action g (frag_sub c c') =
    frag_sub (module_action g c) (module_action g c') /\
    module_action g frag_0 = frag_0`
  (fun th -> REWRITE_TAC[TENSOR_FRAG_CLAUSES; th]) THENL
   [REWRITE_TAC[module_action; FRAG_EXTEND_0; FRAG_EXTEND_SUB];
    ALL_TAC] THEN
  CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `w:generator frag`;
    `x:generator frag`] THEN STRIP_TAC THEN
  REWRITE_TAC[MODULE_ACTION_TENSOR] THEN
  USE_THEN "AS" (fun th -> ASM_SIMP_TAC[th]) THEN
  REWRITE_TAC[INT_ADD_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* Lemma "The perturbation lemma is natural".                                *)
(* ------------------------------------------------------------------------- *)

(* additive maps rho of the chains of c and R of those of d, raising the
   degree by q, that commute with F, G, H and the perturbation commute
   with Phi and with the maps of the basic perturbation lemma (as
   VALID_BASIC_PERTURBATION_LEMMA_WITH_TOP gives them on the carriers) *)
let PERTURBATION_NATURAL = prove
 (`!c d f g h dl b rho R q.
     valid_reduction (Rdct c d f g h) /\
     valid_perturbation (Rdct c d f g h) (Pert dl b) /\
     (!n x. x IN group_carrier (FST (complex_of c) n)
            ==> rho n x IN group_carrier (FST (complex_of c)
              (n + q))) /\
     (!n x y. rho n (frag_sub x y) = frag_sub (rho n x) (rho n y)) /\
     (!n x. x IN group_carrier (FST (complex_of d) n)
            ==> R n x IN group_carrier (FST (complex_of d) (n + q))) /\
     (!n x y. R n (frag_sub x y) = frag_sub (R n x) (R n y)) /\
     (!n x. x IN group_carrier (FST (complex_of c) n)
            ==> map_frag f (n + q) (rho n x) = R n (map_frag f n x)) /\
     (!n x. x IN group_carrier (FST (complex_of d) n)
            ==> rho n (map_frag g n x) = map_frag g (n + q) (R n x)) /\
     (!n x. x IN group_carrier (FST (complex_of c) n)
            ==> map_frag h (n + q) (rho n x) =
                rho (n + &1) (map_frag h n x)) /\
     (!n x. x IN group_carrier (FST (complex_of c) n)
            ==> map_frag dl (n + q) (rho n x) =
                rho (n - &1) (map_frag dl n x))
     ==> (!n x. x IN group_carrier (FST (complex_of c) n)
                ==> map_frag (perturbation_sigma c h dl b) (n + q)
                      (rho n x) =
                    rho n (map_frag (perturbation_sigma c h dl
                      b) n x)) /\
         (!n x. x IN group_carrier (FST (complex_of c) n)
                ==> frag_sub (map_frag f (n + q) (rho n x))
                      (map_frag f (n + q) (map_frag dl ((n + q) + &1)
                         (map_frag (perturbation_sigma c h dl b)
                            ((n + q) + &1)
                            (map_frag h (n + q) (rho n x))))) =
                    R n (frag_sub (map_frag f n x)
                           (map_frag f n (map_frag dl (n + &1)
                              (map_frag (perturbation_sigma c h dl b)
                                 (n + &1) (map_frag h n x)))))) /\
         (!n x. x IN group_carrier (FST (complex_of d) n)
                ==> rho n (frag_sub (map_frag g n x)
                             (map_frag h (n - &1) (map_frag dl n
                                (map_frag (perturbation_sigma
                                  c h dl b) n
                                   (map_frag g n x))))) =
                    frag_sub (map_frag g (n + q) (R n x))
                      (map_frag h ((n + q) - &1) (map_frag dl (n + q)
                         (map_frag (perturbation_sigma c h dl b) (n + q)
                            (map_frag g (n + q) (R n x)))))) /\
         (!n x. x IN group_carrier (FST (complex_of c) n)
                ==> frag_sub (map_frag h (n + q) (rho n x))
                      (map_frag h (n + q) (map_frag dl ((n + q) + &1)
                         (map_frag (perturbation_sigma c h dl b)
                            ((n + q) + &1)
                            (map_frag h (n + q) (rho n x))))) =
                    rho (n + &1)
                      (frag_sub (map_frag h n x)
                         (map_frag h n (map_frag dl (n + &1)
                            (map_frag (perturbation_sigma c h dl b)
                               (n + &1) (map_frag h n x)))))) /\
         (!n x. x IN group_carrier (FST (complex_of d) n)
                ==> map_frag f ((n + q) - &1) (map_frag dl (n + q)
                      (map_frag (perturbation_sigma c h dl b) (n + q)
                         (map_frag g (n + q) (R n x)))) =
                    R (n - &1)
                      (map_frag f (n - &1) (map_frag dl n
                         (map_frag (perturbation_sigma c h dl b) n
                            (map_frag g n x)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP REDUCTION_CARRIERS) THEN
  MP_TAC(SPECL [`c:chain_complex`; `d:chain_complex`; `f:linear_map`;
    `g:linear_map`; `h:linear_map`; `dl:linear_map`;
    `b:int->generator->int`] PERTURBATION_CARRIERS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `ph = perturbation_sigma c h dl b` THEN
  (* rho and R preserve zero *)
  SUBGOAL_THEN `!n. (rho:int->generator frag->generator frag) n frag_0 =
                    frag_0 /\
                    (R:int->generator frag->generator frag) n frag_0 =
                    frag_0`
  ASSUME_TAC THENL
   [GEN_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPEC `(rho:int->generator frag->generator frag) n`
        FRAG_SUB_LINEAR);
      MP_TAC(ISPEC `(R:int->generator frag->generator frag) n`
        FRAG_SUB_LINEAR)] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* the carriers of U = h dl and of the shifted maps *)
  SUBGOAL_THEN
   `(!n y. y IN group_carrier (FST (complex_of c) n)
           ==> map_frag h (n - &1) (map_frag dl n y) IN
               group_carrier (FST (complex_of c) n)) /\
    (!n y. y IN group_carrier (FST (complex_of c) (n + &1))
           ==> map_frag dl (n + &1) y IN
               group_carrier (FST (complex_of c) n))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [SUBGOAL_THEN `n = (n - &1) + &1` (fun th ->
        GEN_REWRITE_TAC (RAND_CONV o RAND_CONV o RAND_CONV) [th]) THENL
       [INT_ARITH_TAC; ASM_SIMP_TAC[]];
      SUBGOAL_THEN `n = (n + &1) - &1` (fun th ->
        GEN_REWRITE_TAC (RAND_CONV o RAND_CONV o RAND_CONV) [th]) THENL
       [INT_ARITH_TAC; ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  (* U = h dl commutes with rho *)
  SUBGOAL_THEN
   `!n y. y IN group_carrier (FST (complex_of c) n)
          ==> map_frag h ((n + q) - &1) (map_frag dl (n + q)
                (rho n y)) =
              (rho:int->generator frag->generator frag) n
                (map_frag h (n - &1) (map_frag dl n y))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`n - &1`; `map_frag dl n y`] o
      check (fun th -> can (find_term ((=) `map_frag h`)) (concl th) &&
        can (find_term ((=) `rho:int->generator frag->generator frag`))
          (concl th))) THEN
    ASM_SIMP_TAC[INT_ARITH `(n - &1) + q = (n + q) - &1`;
      INT_ARITH `n - &1 + &1 = n`];
    ALL_TAC] THEN
  (* Phi commutes with rho (Lemma "The series") *)
  SUBGOAL_THEN
   `!n x. x IN group_carrier (FST (complex_of c) n)
          ==> map_frag ph (n + q) (rho n x) =
              (rho:int->generator frag->generator frag) n
                (map_frag ph n x)`
  (LABEL_TAC "Hph") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!k y. y IN group_carrier (FST (complex_of c) n)
            ==> perturbation_series
                  (\y. map_frag h ((n + q) - &1) (map_frag dl
                    (n + q) y))
                  k (rho n y) =
                (rho:int->generator frag->generator frag) n
                  (perturbation_series
                     (\y. map_frag h (n - &1) (map_frag dl n y)) k y)`
    ASSUME_TAC THENL
     [INDUCT_TAC THEN ASM_REWRITE_TAC[perturbation_series] THEN
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPECL [`c:chain_complex`; `d:chain_complex`; `f:linear_map`;
      `g:linear_map`; `h:linear_map`; `dl:linear_map`;
      `b:int->generator->int`; `n:int`; `x:generator frag`]
      PERTURBATION_SERIES_SUM) THEN
    MP_TAC(SPECL [`c:chain_complex`; `d:chain_complex`; `f:linear_map`;
      `g:linear_map`; `h:linear_map`; `dl:linear_map`;
      `b:int->generator->int`; `n + q:int`;
      `(rho:int->generator frag->generator frag) n x`]
      PERTURBATION_SERIES_SUM) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `k2:num`) THEN
    DISCH_THEN(X_CHOOSE_TAC `k1:num`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `k1 + k2:num`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `k1 + k2:num`) THEN
    REWRITE_TAC[LE_ADD; ARITH_RULE `k2 <= k1 + k2:num`] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  UNDISCH_THEN
   `!n x. x IN group_carrier (FST (complex_of d) n)
          ==> (rho:int->generator frag->generator frag) n
                (map_frag g n x) = map_frag g (n + q) (R n x)`
   (LABEL_TAC "Hg") THEN
  UNDISCH_THEN
   `!n x. x IN group_carrier (FST (complex_of c) n)
          ==> map_frag dl (n + q) (rho n x) =
              (rho:int->generator frag->generator frag) (n - &1)
                (map_frag dl n x)`
   (LABEL_TAC "Hdl") THEN
  UNDISCH_THEN
   `!n x. x IN group_carrier (FST (complex_of c) n)
          ==> map_frag f (n + q) (rho n x) =
              (R:int->generator frag->generator frag) n
                (map_frag f n x)`
   (LABEL_TAC "Hf") THEN
  UNDISCH_THEN
   `!n x. x IN group_carrier (FST (complex_of c) n)
          ==> map_frag h (n + q) (rho n x) =
              (rho:int->generator frag->generator frag) (n + &1)
                (map_frag h n x)`
   (LABEL_TAC "Hh") THEN
  (* the four identities at shifted degrees *)
  SUBGOAL_THEN
   `(!n x. x IN group_carrier (FST (complex_of c) (n + &1))
           ==> map_frag ph ((n + q) + &1) (rho (n + &1) x) =
               (rho:int->generator frag->generator frag) (n + &1)
                 (map_frag ph (n + &1) x)) /\
    (!n x. x IN group_carrier (FST (complex_of c) (n + &1))
           ==> map_frag dl ((n + q) + &1) (rho (n + &1) x) =
               (rho:int->generator frag->generator frag) n
                 (map_frag dl (n + &1) x)) /\
    (!n x. x IN group_carrier (FST (complex_of c) (n - &1))
           ==> (rho:int->generator frag->generator frag) n
                 (map_frag h (n - &1) x) =
               map_frag h ((n + q) - &1) (rho (n - &1) x)) /\
    (!n x. x IN group_carrier (FST (complex_of c) (n - &1))
           ==> map_frag f ((n + q) - &1) (rho (n - &1) x) =
               (R:int->generator frag->generator frag) (n - &1)
                 (map_frag f (n - &1) x))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [REMOVE_THEN "Hph" (MP_TAC o SPECL [`n + &1`; `x:generator frag`]);
      REMOVE_THEN "Hdl" (MP_TAC o SPECL [`n + &1`; `x:generator frag`]);
      REMOVE_THEN "Hh" (MP_TAC o SPECL [`n - &1`; `x:generator frag`]);
      REMOVE_THEN "Hf" (MP_TAC o SPECL [`n - &1`; `x:generator frag`])]
    THEN ASM_REWRITE_TAC[INT_ARITH `(n + &1) + q = (n + q) + &1`;
      INT_ARITH `(n + &1) - &1 = n`; INT_ARITH `n - &1 + &1 = n`;
      INT_ARITH `(n - &1) + q = (n + q) - &1`] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!n x. x IN group_carrier (FST (complex_of c) n)
           ==> map_frag dl (n + &1) (map_frag ph (n + &1)
                 (map_frag h n x)) IN
               group_carrier (FST (complex_of c) n)) /\
    (!n x. x IN group_carrier (FST (complex_of d) n)
           ==> map_frag dl n (map_frag ph n (map_frag g n x)) IN
               group_carrier (FST (complex_of c) (n - &1)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THENL
   [ASM_SIMP_TAC[];
    REMOVE_THEN "Hh" (fun th -> ASM_SIMP_TAC[th]) THEN
    REMOVE_THEN "Hf" (fun th -> ASM_SIMP_TAC[th]);
    REMOVE_THEN "Hg" (fun th -> ASM_SIMP_TAC[GSYM th]) THEN
    REMOVE_THEN "Hph" (fun th -> ASM_SIMP_TAC[th]) THEN
    REMOVE_THEN "Hdl" (fun th -> ASM_SIMP_TAC[th]) THEN
    AP_TERM_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      can (find_term ((=) `(n:int) - &1`)) (concl th) &&
      can (find_term ((=) `map_frag h`)) (concl th) &&
      not (can (find_term ((=) `map_frag dl`)) (concl th)))) THEN
    ASM_SIMP_TAC[];
    REMOVE_THEN "Hh" (fun th -> ASM_SIMP_TAC[th] THEN
      MP_TAC(SPECL [`n:int`; `map_frag dl (n + &1)
        (map_frag ph (n + &1) (map_frag h n x))`] th)) THEN
    ASM_SIMP_TAC[];
    REMOVE_THEN "Hg" (fun th -> ASM_SIMP_TAC[GSYM th]) THEN
    REMOVE_THEN "Hph" (fun th -> ASM_SIMP_TAC[th]) THEN
    REMOVE_THEN "Hdl" (fun th -> ASM_SIMP_TAC[th]) THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      can (find_term ((=) `R:int->generator frag->generator frag`))
        (concl th) &&
      can (find_term ((=) `(n:int) - &1`)) (concl th))) THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Corollary "The reduction of Brown is linear".                             *)
(* ------------------------------------------------------------------------- *)

(* the maps of the reduction of Brown on the carriers are those of the
   basic perturbation lemma (the proof of VALID_TWISTED_EILENBERG_ZILBER)
   for the Eilenberg-Zilber reduction and the twisting perturbation *)
let TWISTED_EILENBERG_ZILBER_MAPS = prove
 (`!B g tau.
     valid_twisting_operator (Twist B g tau)
     ==> ?r dl.
           twisted_eilenberg_zilber (Twist B g tau)
             (tensor_product (chains B) (chains
               (group_simplicial_set g))) =
           (r,Pert dl left_degree_bound) /\
           (!n x.
              x IN group_carrier (FST (complex_of
                     (chains (product_set B
                       (group_simplicial_set g)))) n)
              ==> map_frag (reduction_f r) n x =
                  frag_sub
                    (map_frag (alexander_whitney B
                      (group_simplicial_set g)
                       (chains (product_set B (group_simplicial_set g)))
                       (tensor_product (chains B)
                          (chains (group_simplicial_set g)))) n x)
                    (map_frag (alexander_whitney B
                      (group_simplicial_set g)
                       (chains (product_set B (group_simplicial_set g)))
                       (tensor_product (chains B)
                          (chains (group_simplicial_set g)))) n
                       (map_frag (twisting_perturbation (Twist B g tau)
                          (chains (product_set B
                            (group_simplicial_set g))))
                          (n + &1)
                          (map_frag (perturbation_sigma
                             (chains (product_set B
                               (group_simplicial_set g)))
                             (shih_homotopy B (group_simplicial_set g)
                                (chains (product_set B
                                   (group_simplicial_set g))))
                             (twisting_perturbation (Twist B g tau)
                                (chains (product_set B
                                   (group_simplicial_set g))))
                             base_dimension_bound) (n + &1)
                             (map_frag (shih_homotopy B
                                (group_simplicial_set g)
                                (chains (product_set B
                                   (group_simplicial_set g))))
                                     n x))))) /\
           (!n x.
              x IN group_carrier (FST (complex_of
                     (tensor_product (chains B)
                        (chains (group_simplicial_set g)))) n)
              ==> map_frag (reduction_g r) n x =
                  frag_sub
                    (map_frag (eilenberg_maclane
                       (tensor_product (chains B)
                          (chains (group_simplicial_set g)))
                       (chains (product_set B
                         (group_simplicial_set g)))) n
                       x)
                    (map_frag (shih_homotopy B (group_simplicial_set g)
                       (chains (product_set B
                         (group_simplicial_set g))))
                       (n - &1)
                       (map_frag (twisting_perturbation (Twist B g tau)
                          (chains (product_set B
                            (group_simplicial_set g))))
                          n
                          (map_frag (perturbation_sigma
                             (chains (product_set B
                               (group_simplicial_set g)))
                             (shih_homotopy B (group_simplicial_set g)
                                (chains (product_set B
                                   (group_simplicial_set g))))
                             (twisting_perturbation (Twist B g tau)
                                (chains (product_set B
                                   (group_simplicial_set g))))
                             base_dimension_bound) n
                             (map_frag (eilenberg_maclane
                                (tensor_product (chains B)
                                   (chains (group_simplicial_set g)))
                                (chains (product_set B
                                   (group_simplicial_set g))))
                                     n x))))) /\
           (!n x.
              x IN group_carrier (FST (complex_of
                     (chains (product_set B
                       (group_simplicial_set g)))) n)
              ==> map_frag (reduction_h r) n x =
                  frag_sub
                    (map_frag (shih_homotopy B (group_simplicial_set g)
                       (chains (product_set B
                         (group_simplicial_set g)))) n
                       x)
                    (map_frag (shih_homotopy B (group_simplicial_set g)
                       (chains (product_set B
                         (group_simplicial_set g)))) n
                       (map_frag (twisting_perturbation (Twist B g tau)
                          (chains (product_set B
                            (group_simplicial_set g))))
                          (n + &1)
                          (map_frag (perturbation_sigma
                             (chains (product_set B
                               (group_simplicial_set g)))
                             (shih_homotopy B (group_simplicial_set g)
                                (chains (product_set B
                                   (group_simplicial_set g))))
                             (twisting_perturbation (Twist B g tau)
                                (chains (product_set B
                                   (group_simplicial_set g))))
                             base_dimension_bound) (n + &1)
                             (map_frag (shih_homotopy B
                                (group_simplicial_set g)
                                (chains (product_set B
                                   (group_simplicial_set g))))
                                     n x))))) /\
           (!n x.
              x IN group_carrier (FST (complex_of
                     (tensor_product (chains B)
                        (chains (group_simplicial_set g)))) n)
              ==> map_frag dl n x =
                  map_frag (alexander_whitney B (group_simplicial_set g)
                    (chains (product_set B (group_simplicial_set g)))
                    (tensor_product (chains B)
                       (chains (group_simplicial_set g)))) (n - &1)
                    (map_frag (twisting_perturbation (Twist B g tau)
                       (chains (product_set B
                         (group_simplicial_set g)))) n
                       (map_frag (perturbation_sigma
                          (chains (product_set B
                            (group_simplicial_set g)))
                          (shih_homotopy B (group_simplicial_set g)
                             (chains (product_set B
                                (group_simplicial_set g))))
                          (twisting_perturbation (Twist B g tau)
                             (chains (product_set B
                                (group_simplicial_set g))))
                          base_dimension_bound) n
                          (map_frag (eilenberg_maclane
                             (tensor_product (chains B)
                                (chains (group_simplicial_set g)))
                             (chains (product_set B
                                (group_simplicial_set g)))) n x))))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP VALID_TWISTING_PARTS) THEN
  MP_TAC(SPECL [`B:simplicial_set`; `group_simplicial_set g`]
    VALID_EILENBERG_ZILBER) THEN
  ASM_REWRITE_TAC[eilenberg_zilber; reduction] THEN DISCH_TAC THEN
  MP_TAC(SPEC `Twist B g tau` VALID_TWISTING_PERTURBATION) THEN
  ASM_REWRITE_TAC[twisting_base; twisting_group; eilenberg_zilber;
    reduction] THEN DISCH_TAC THEN
  REWRITE_TAC[twisted_eilenberg_zilber; LET_DEF; LET_END_DEF;
    twisting_base; twisting_group; eilenberg_zilber; reduction] THEN
  MP_TAC(ISPECL [`chains (product_set B (group_simplicial_set g))`;
    `tensor_product (chains B) (chains (group_simplicial_set g))`;
    `alexander_whitney B (group_simplicial_set g)
       (chains (product_set B (group_simplicial_set g)))
       (tensor_product (chains B) (chains (group_simplicial_set g)))`;
    `eilenberg_maclane
       (tensor_product (chains B) (chains (group_simplicial_set g)))
       (chains (product_set B (group_simplicial_set g)))`;
    `shih_homotopy B (group_simplicial_set g)
       (chains (product_set B (group_simplicial_set g)))`;
    `twisting_perturbation (Twist B g tau)
       (chains (product_set B (group_simplicial_set g)))`;
    `base_dimension_bound`;
    `chains (twisted_product (Twist B g tau))`; `left_degree_bound`]
    VALID_BASIC_PERTURBATION_LEMMA_WITH_TOP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC VALID_CHAINS THEN
      MATCH_MP_TAC VALID_TWISTED_PRODUCT THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[FUN_EQ_THM; CHAINS_MEMBER; TWISTED_PRODUCT_PARTS];
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC TWISTING_PERTURBATION_DIFFERENTIAL THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[PAIR_EQ] THEN
  MAP_EVERY EXISTS_TAC
   [`Rdct (chains (twisted_product (Twist B g tau)))
       (perturbed_complex (tensor_product (chains B)
          (chains (group_simplicial_set g))) dl') f' g' h'`;
    `dl':linear_map`] THEN
  ASM_SIMP_TAC[reduction_f; reduction_g; reduction_h]);;

(* f' rho (z (x) y) = R (f' z (x) y), rho (g' z' (x) y) = g' R (z' (x) y),
   h' rho (z (x) y) = rho (h' z (x) y) and dl R (z' (x) y) = R (dl z' (x)
   y), for the reduction (f', g', h') of Brown and its perturbation dl *)
let BROWN_LINEAR = prove
 (`!B g tau r dl k q z z' y.
     valid_twisting_operator (Twist B g tau) /\
     twisted_eilenberg_zilber (Twist B g tau)
       (tensor_product (chains B) (chains (group_simplicial_set g))) =
     (r,Pert dl left_degree_bound) /\
     z IN group_carrier
            (FST (complex_of (chains (product_set B
                                        (group_simplicial_set
                                          g)))) k) /\
     z' IN group_carrier
             (FST (complex_of (tensor_product (chains B)
                                 (chains (group_simplicial_set
                                   g)))) k) /\
     y IN group_carrier (FST (complex_of (chains
       (group_simplicial_set g)))
                           q)
     ==> map_frag (reduction_f r) (k + q)
           (product_action g B (k + q) (tensor_frag k q z y)) =
         module_action g (tensor_frag k q (map_frag
           (reduction_f r) k z) y)
         /\
         product_action g B (k + q)
           (tensor_frag k q (map_frag (reduction_g r) k z') y) =
         map_frag (reduction_g r) (k + q)
           (module_action g (tensor_frag k q z' y)) /\
         map_frag (reduction_h r) (k + q)
           (product_action g B (k + q) (tensor_frag k q z y)) =
         product_action g B ((k + &1) + q)
           (tensor_frag (k + &1) q (map_frag (reduction_h r) k z) y) /\
         map_frag dl (k + q) (module_action g (tensor_frag k q z' y)) =
         module_action g (tensor_frag (k - &1) q (map_frag dl k z') y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP VALID_TWISTING_PARTS) THEN
  MP_TAC(SPECL [`B:simplicial_set`; `g:simplicial_group`;
    `tau:int->simplex->abstract_simplex`]
    TWISTED_EILENBERG_ZILBER_MAPS) THEN
  ASM_REWRITE_TAC[PAIR_EQ; injectivity "perturbation"] THEN
  DISCH_THEN(X_CHOOSE_THEN `r0:reduction` (X_CHOOSE_THEN
    `dl0:linear_map` (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 SUBST_ALL_TAC
      SUBST_ALL_TAC) STRIP_ASSUME_TAC))) THEN
  MP_TAC(SPECL [`B:simplicial_set`; `group_simplicial_set g`]
    VALID_EILENBERG_ZILBER) THEN
  ASM_REWRITE_TAC[eilenberg_zilber; reduction] THEN DISCH_TAC THEN
  MP_TAC(SPEC `Twist B g tau` VALID_TWISTING_PERTURBATION) THEN
  ASM_REWRITE_TAC[twisting_base; twisting_group; eilenberg_zilber;
    reduction] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`chains (product_set B (group_simplicial_set g))`;
    `tensor_product (chains B) (chains (group_simplicial_set g))`;
    `alexander_whitney B (group_simplicial_set g)
       (chains (product_set B (group_simplicial_set g)))
       (tensor_product (chains B) (chains (group_simplicial_set g)))`;
    `eilenberg_maclane
       (tensor_product (chains B) (chains (group_simplicial_set g)))
       (chains (product_set B (group_simplicial_set g)))`;
    `shih_homotopy B (group_simplicial_set g)
       (chains (product_set B (group_simplicial_set g)))`;
    `twisting_perturbation (Twist B g tau)
       (chains (product_set B (group_simplicial_set g)))`;
    `base_dimension_bound`;
    `\n x. product_action g B (n + q) (tensor_frag n q x y)`;
    `\n x. module_action g (tensor_frag n q x y)`; `q:int`]
    PERTURBATION_NATURAL) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
     [DISCH_TAC THEN MATCH_MP_TAC PRODUCT_ACTION_CARRIER THEN
      ASM_SIMP_TAC[TENSOR_FRAG_CARRIER];
      REWRITE_TAC[product_action; shuffle_map_frag; pair_map_frag;
        TENSOR_FRAG_CLAUSES; MAP_FRAG_ADDITIVE; FRAG_EXTEND_SUB];
      DISCH_TAC THEN MATCH_MP_TAC MODULE_ACTION_CARRIER THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[module_action; TENSOR_FRAG_CLAUSES; FRAG_EXTEND_SUB];
      DISCH_TAC THEN MATCH_MP_TAC ALEXANDER_WHITNEY_LINEAR THEN
      ASM_REWRITE_TAC[];
      DISCH_TAC THEN
      MP_TAC(SPECL [`g:simplicial_group`; `B:simplicial_set`; `n:int`;
        `q:int`; `frag_0:generator frag`; `x:generator frag`;
        `y:generator frag`] EILENBERG_ZILBER_LINEAR) THEN
      ASM_SIMP_TAC[CARRIER_COMPLEX_OF_CLOSED];
      DISCH_TAC THEN
      MP_TAC(SPECL [`g:simplicial_group`; `B:simplicial_set`; `n:int`;
        `q:int`; `x:generator frag`; `frag_0:generator frag`;
        `y:generator frag`] EILENBERG_ZILBER_LINEAR) THEN
      ASM_SIMP_TAC[CARRIER_COMPLEX_OF_CLOSED];
      DISCH_TAC THEN
      MP_TAC(SPECL [`B:simplicial_set`; `g:simplicial_group`;
        `tau:int->simplex->abstract_simplex`; `n:int`; `q:int`;
        `x:generator frag`; `y:generator frag`]
        PRODUCT_ACTION_DERIVATION) THEN
      ASM_SIMP_TAC[INT_ARITH `(n - &1) + q = (n + q) - &1`]];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `product_action g B (k + q) (tensor_frag k q z y) IN
    group_carrier (FST (complex_of
      (chains (product_set B (group_simplicial_set g)))) (k + q)) /\
    module_action g (tensor_frag k q z' y) IN
    group_carrier (FST (complex_of (tensor_product (chains B)
      (chains (group_simplicial_set g)))) (k + q))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC PRODUCT_ACTION_CARRIER THEN
      ASM_SIMP_TAC[TENSOR_FRAG_CARRIER];
      MATCH_MP_TAC MODULE_ACTION_CARRIER THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[]);;
