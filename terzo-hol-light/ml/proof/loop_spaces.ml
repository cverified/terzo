(* ========================================================================= *)
(* The comodule and the effective homology of the loop space (blueprint,    *)
(* section "M8", subsections "The comodule" and "The effective homology of  *)
(* the loop space"): the coaction of C(X) on C(X) (x) C(GX) and its         *)
(* components, the slants, the colinearity of the reduction of Brown, the   *)
(* twisting by the cobar construction, the two reductions of loop_space,    *)
(* IS_SPACE_LOOP_SPACE and IS_SPACE_ITERATED_LOOP_SPACE.                    *)
(*                                                                           *)
(* Notation of the statements, as in contractions.ml: X is a valid          *)
(* simplicial set that is reduced and has no members of dimension 1, gx is  *)
(* group_simplicial_set (loop_group X) (F of the blueprint), C = chains X,  *)
(* A = chains gx, M = tensor_product C A, twisted_eilenberg_zilber t M =    *)
(* (r,Pert dl bb) for t = canonical_twisting X (loop_group X), M_t is       *)
(* reduction_bottom r, clgb is simplicial_coalgebra X C and Delta its       *)
(* coproduct, and cob = cobar clgb (Omega of the blueprint).  * is the      *)
(* generator Gmsm (base_point X) of C and u_0 the generator * (x) Gmsm      *)
(* (Loop []) of M.  The objects are named by equations among the            *)
(* hypotheses.                                                               *)
(* ========================================================================= *)

needs "proof/contractions.ml";;

type_invention_error := true;;
prioritize_int ();;

(* ------------------------------------------------------------------------- *)
(* Definition "The coaction and its components".                             *)
(* ------------------------------------------------------------------------- *)

(* Definition slants, bp-m8.tex: c_a(u), the coefficient of the generator a
   in abstract_frag u: 1 when u is the non-degenerate simplex of a, and 0
   otherwise *)
let abstract_coefficient = new_definition
  `abstract_coefficient a u = dest_frag (abstract_frag u) a`;;

(* Definition slants, bp-m8.tex: the coaction nabla, the additive map from
   the chains of M to the chains of tensor_product C M that sends a
   generator x (x) y to tensor_assoc_frag of Delta x (x) y, for the
   coproduct Delta of the coalgebra clgb *)
let coaction_frag = new_definition
  `coaction_frag clgb =
     frag_extend (\t.
       match t with
         Tnpr (Deg r x) (Deg q y) ->
           tensor_assoc_frag
             (tensor_frag r q (map_frag (coproduct clgb) r (frag_of x))
                (frag_of y))
       | _ -> frag_0)`;;

(* Definition slants, bp-m8.tex: the component pi_a, the additive map from
   the chains of tensor_product C M to the chains of M that sends a
   generator a' (x) z to z when a' = a (of degree p), and to 0
   otherwise *)
let left_component = new_definition
  `left_component p a =
     frag_extend (\t.
       match t with
         Tnpr (Deg p' a') (Deg m z) ->
           if p' = p /\ a' = a then frag_of z else frag_0
       | _ -> frag_0)`;;

(* Definition slants, bp-m8.tex: the slant rho_a of a generator a of degree
   p, from the chains of degree n of chains T (with the members of X x Y)
   to those of degree n - p: on a generator (u,v) of dimension n it is
   (-1)^(pn) c_a(u . phi_(n,p)) (u . psi_(n,p), v . psi_(n,p)), read as 0
   when n < p.  The blueprint writes pair_slant p a n; the simplicial sets
   X and Y (X and F there) are arguments here *)
let pair_slant = new_definition
  `pair_slant X Y p a n =
     frag_extend (\t.
       match t with
         Gmsm s ->
           (match s with
              Crpr u v ->
                if n < p then frag_0
                else frag_cmul
                       (sign_power (p * n) *
                        abstract_coefficient a
                          (abstract_action X n u (identity_monotone p)))
                       (pair_frag
                          (abstract_action X n u
                             (list_init ((n - p) + &1) (\k. p + k)))
                          (abstract_action Y n v
                             (list_init ((n - p) + &1) (\k. p + k))))
            | _ -> frag_0)
       | _ -> frag_0)`;;

(* Definition slants, bp-m8.tex: the slant R_a of a generator a of degree
   p, from the chains of degree n of M to those of degree n - p: on a
   generator u (x) v with |u| = r, |v| = q and r + q = n it is (-1)^(pn)
   c_a(u . phi_(r,p)) tensor_pair_frag (r - p) q (u . psi_(r,p)) v, read
   as 0 when r < p; u and v are the abstract simplices Absm (Dgop []) of
   the generators.  The blueprint writes tensor_slant p a n; X is an
   argument here *)
let tensor_slant = new_definition
  `tensor_slant X p a n =
     frag_extend (\t.
       match t with
         Tnpr (Deg r u) (Deg q v) ->
           (match u with
              Gmsm x ->
                (match v with
                   Gmsm y ->
                     if r < p then frag_0
                     else frag_cmul
                            (sign_power (p * n) *
                             abstract_coefficient a
                               (abstract_action X r (Absm (Dgop []) x)
                                  (identity_monotone p)))
                            (tensor_pair_frag (r - p) q
                               (abstract_action X r (Absm (Dgop []) x)
                                  (list_init ((r - p) + &1)
                                    (\k. p + k)))
                               (Absm (Dgop []) y))
                 | _ -> frag_0)
            | _ -> frag_0)
       | _ -> frag_0)`;;

(* ------------------------------------------------------------------------- *)
(* Lemma "The coaction" (a) to (e), bp-m8.tex, for proof/loop_spaces.ml.    *)
(* ------------------------------------------------------------------------- *)

(* an index j of the degeneracy of an abstract member of dimension n
   satisfies 0 <= j < n *)
let DEGENERACY_INDEX_BOUNDS = prove
 (`!X n u j.
     abstract_member X n u /\
     MEM j (degeneracy_indices (absm_degeneracy u))
     ==> &0 <= j /\ j < n`,
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(SPEC `u:abstract_simplex` ABSM_CASES) THEN
  STRUCT_CASES_TAC(SPEC `d:degeneracy` DGOP_CASES) THEN
  REWRITE_TAC[ABSTRACT_MEMBER_ABSM; absm_degeneracy; degeneracy_indices;
    DEGENERACY_VALID_PAIRWISE; GSYM ALL_MEM] THEN
  MESON_TAC[]);;

(* Lemma coaction (a), the case of a common index (Lemma action (b),
   (c), (e)): an abstract member u = s_j u0 of dimension n, acted on by
   a monotone list init m f that takes the values j and j + 1 at the
   positions i and i + 1, is degenerate, s_i of an abstract member *)
let DEGENERATE_ACTION_REPEATS = prove
 (`!X n u j m f i.
     valid_simplicial_set X /\ abstract_member X n u /\
     MEM j (degeneracy_indices (absm_degeneracy u)) /\
     monotone_list n (list_init m (f:int->int)) /\ &0 <= i
       /\ i + &1 < m /\
     f i = j /\ f (i + &1) = j + &1
     ==> ?b. abstract_member X (m - &2) b /\
             abstract_action X n u (list_init m f) =
             degenerate_once i b`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `u:abstract_simplex`;
    `j:int`] DEGENERACY_INDEX_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `u:abstract_simplex`;
    `j:int`] FACE_OF_DEGENERACY_INDEX) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `u0 = abstract_face X j n u` THEN
  DISCH_THEN(ASSUME_TAC o SYM o CONJUNCT1) THEN
  SUBGOAL_THEN `abstract_member X (n - &1) u0` ASSUME_TAC THENL
   [EXPAND_TAC "u0" THEN MATCH_MP_TAC ABSTRACT_FACE_MEMBER THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n - &1`; `u0:abstract_simplex`]
    ACTION_ELEMENTARY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `j:int` o CONJUNCT1 o CONJUNCT2 o
    CONJUNCT2) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(SPECL [`n - &1`; `n - &1`; `j:int`]
    DEGENERACY_MONOTONE_FACTS) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n - &1`; `u0:abstract_simplex`;
    `degeneracy_monotone (n - &1) j`; `list_init m (f:int->int)`]
    ACTION_COMPOSE) THEN
  ASM_REWRITE_TAC[INT_ARITH `((n - &1) + &2) - &1 = n`] THEN
  DISCH_TAC THEN
  ABBREV_TAC `mu = compose_monotone (degeneracy_monotone (n - &1) j)
                     (list_init m (f:int->int))` THEN
  SUBGOAL_THEN `monotone_list (n - &1) mu` ASSUME_TAC THENL
   [EXPAND_TAC "mu" THEN MATCH_MP_TAC MONOTONE_LIST_COMPOSE THEN
    ASM_REWRITE_TAC[INT_ARITH `((n - &1) + &2) - &1 = n`];
    ALL_TAC] THEN
  SUBGOAL_THEN `list_length (mu:int list) = m` ASSUME_TAC THENL
   [EXPAND_TAC "mu" THEN REWRITE_TAC[LENGTH_COMPOSE_MONOTONE] THEN
    MATCH_MP_TAC(CONJUNCT1(SPEC_ALL LIST_INIT_PROPERTIES)) THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n - &1`; `u0:abstract_simplex`;
    `mu:int list`; `num_of_int i`] ACTION_REPEATS) THEN
  ASM_SIMP_TAC[INT_OF_NUM_OF_INT] THEN ANTS_TAC THENL
   [REWRITE_TAC[REPEATS_AT_INT] THEN
     ASM_SIMP_TAC[INT_OF_NUM_OF_INT] THEN
    EXPAND_TAC "mu" THEN
    REWRITE_TAC[COMPOSE_WITH_LIST_INIT; degeneracy_monotone] THEN
    SUBGOAL_THEN `&0 <= m /\ &0 <= i + &1 /\ i < m /\ &0 <= j + &1 /\
                  j < (n - &1) + &2 /\ j + &1 < (n - &1) + &2`
      STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[LIST_INIT_PROPERTIES] THEN
    REWRITE_TAC[INT_LE_REFL; INT_ARITH `~(j + &1 <= j)`;
      INT_ARITH `(j + &1) - &1 = j`];
    STRIP_TAC THEN EXISTS_TAC `b:abstract_simplex` THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Lemma "The coaction".                                                     *)
(* ------------------------------------------------------------------------- *)

(* Lemma coaction (a), bp-m8.tex: the two formulas of Definition slants
   hold for all abstract members: for u, v of dimension n and the chain
   pair_frag u v, and for u, v of dimensions r, q and the chain
   tensor_pair_frag r q u v *)
let SLANT_FORMULAS = prove
 (`!X p a.
     valid_simplicial_set X /\ reduced_simplicial_set X /\
     (!x. ~simplicial_member X (&1) x) /\
     complex_member (chains X) p a
     ==> (!n u v.
            abstract_member X n u /\
            abstract_member (group_simplicial_set (loop_group X)) n v
            ==> pair_slant X (group_simplicial_set (loop_group X)) p a n
                  (pair_frag u v) =
                (if n < p then frag_0
                 else frag_cmul
                        (sign_power (p * n) *
                         abstract_coefficient a
                           (abstract_action X n u
                             (identity_monotone p)))
                        (pair_frag
                           (abstract_action X n u
                              (list_init ((n - p) + &1) (\k. p + k)))
                           (abstract_action
                              (group_simplicial_set (loop_group X)) n v
                              (list_init ((n - p) + &1) (\k. p + k))))))
                                /\
         (!r q u v.
            abstract_member X r u /\
            abstract_member (group_simplicial_set (loop_group X)) q v
            ==> tensor_slant X p a (r + q) (tensor_pair_frag r q u v) =
                (if r < p then frag_0
                 else frag_cmul
                        (sign_power (p * (r + q)) *
                         abstract_coefficient a
                           (abstract_action X r u
                             (identity_monotone p)))
                        (tensor_pair_frag (r - p) q
                           (abstract_action X r u
                              (list_init ((r - p) + &1) (\k. p + k)))
                           v)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `X:simplicial_set` LOOP_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= p` ASSUME_TAC THENL
   [ASM_MESON_TAC[CHAINS_MEMBER_NONNEG]; ALL_TAC] THEN
  ABBREV_TAC `G = group_simplicial_set (loop_group X)` THEN
  CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [(* the pairs: without a common index it is the definition *)
    ASM_CASES_TAC `disjoint_degeneracies (absm_degeneracy u)
                     (absm_degeneracy v)` THENL
     [SUBGOAL_THEN `pair_frag u v = frag_of (Gmsm (Crpr u v))`
        SUBST1_TAC THENL
       [ASM_SIMP_TAC[pair_frag; PRODUCT_SIMPLEX_DISJOINT; abstract_frag;
          degeneracy_is_identity];
        ALL_TAC] THEN
      REWRITE_TAC[pair_slant; FRAG_EXTEND_OF] THEN
      CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[disjoint_degeneracies;
      GSYM EX_MEM]) THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN X_GEN_TAC `j:int` THEN
    STRIP_TAC THEN
    MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `u:abstract_simplex`;
      `j:int`] DEGENERACY_INDEX_BOUNDS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    (* with a common index j the left side is rho_a 0 *)
    SUBGOAL_THEN `pair_frag u v = frag_0` SUBST1_TAC THENL
     [MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `u:abstract_simplex`;
        `j:int`] FACE_OF_DEGENERACY_INDEX) THEN
      MP_TAC(SPECL [`G:simplicial_set`; `n:int`; `v:abstract_simplex`;
        `j:int`] FACE_OF_DEGENERACY_INDEX) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
      REWRITE_TAC[pair_frag] THEN
      MP_TAC(SPECL [`X:simplicial_set`; `G:simplicial_set`; `n:int`;
        `j:int`; `abstract_face X j n u`; `abstract_face G j n v`]
        PRODUCT_SIMPLEX_COMMON_REPEAT) THEN
      ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
      ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY ASM_ARITH_TAC THEN
      MATCH_MP_TAC ABSTRACT_FACE_MEMBER THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[pair_slant; FRAG_EXTEND_0] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `j < p` THENL
     [(* j < p: phi_(n,p) has the values j and j + 1 *)
      MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `u:abstract_simplex`;
        `j:int`; `p + &1`; `\k:int. k`; `j:int`]
        DEGENERATE_ACTION_REPEATS) THEN
      MP_TAC(SPECL [`n:int`; `p:int`] IDENTITY_MONOTONE_FACTS) THEN
      ANTS_TAC THENL
        [ASM_ARITH_TAC; REWRITE_TAC[identity_monotone]] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [ASM_ARITH_TAC; STRIP_TAC] THEN
      ASM_REWRITE_TAC[abstract_coefficient;
        ABSTRACT_FRAG_DEGENERATE_ONCE; DEST_FRAG_0; INT_MUL_RZERO] THEN
      CONV_TAC FRAG_MODULE;
      (* j >= p: psi_(n,p) has these values, at j - p and j - p + 1 *)
      MP_TAC(SPECL [`n:int`; `p:int`] BACK_FACE_MONOTONE) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
      MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `u:abstract_simplex`;
        `j:int`; `(n - p) + &1`; `\k:int. p + k`; `j - p:int`]
        DEGENERATE_ACTION_REPEATS) THEN
      MP_TAC(SPECL [`G:simplicial_set`; `n:int`; `v:abstract_simplex`;
        `j:int`; `(n - p) + &1`; `\k:int. p + k`; `j - p:int`]
        DEGENERATE_ACTION_REPEATS) THEN
      ASM_REWRITE_TAC[] THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL [`X:simplicial_set`; `G:simplicial_set`; `n - p:int`;
        `j - p:int`; `b':abstract_simplex`; `b:abstract_simplex`]
        PRODUCT_SIMPLEX_COMMON_REPEAT) THEN
      REWRITE_TAC[INT_ARITH `(n - p) - &1 = ((n - p) + &1) - &2`] THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN
        ASM_ARITH_TAC; STRIP_TAC] THEN
      ASM_REWRITE_TAC[pair_frag] THEN CONV_TAC FRAG_MODULE];
    (* the tensors *)
    MP_TAC(SPEC `u:abstract_simplex` ABSM_CASES) THEN
    MP_TAC(SPEC `v:abstract_simplex` ABSM_CASES) THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`e:degeneracy`; `y:simplex`] THEN
      DISCH_TAC THEN
    MAP_EVERY X_GEN_TAC [`d:degeneracy`; `x:simplex`] THEN
      DISCH_TAC THEN
    ASM_CASES_TAC `degeneracy_is_identity e` THENL
     [ALL_TAC;
      (* v degenerate: both sides are 0 *)
      ASM_REWRITE_TAC[tensor_pair_frag; abstract_frag;
        TENSOR_FRAG_CLAUSES; tensor_slant; FRAG_EXTEND_0] THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN CONV_TAC FRAG_MODULE] THEN
    ASM_CASES_TAC `degeneracy_is_identity d` THENL
     [(* both non-degenerate: the definition *)
      SUBGOAL_THEN `d = Dgop [] /\ e = Dgop []` STRIP_ASSUME_TAC THENL
       [MP_TAC(SPEC `d:degeneracy` DGOP_CASES) THEN
        MP_TAC(SPEC `e:degeneracy` DGOP_CASES) THEN
        REPEAT STRIP_TAC THEN
        REPEAT(FIRST_X_ASSUM SUBST_ALL_TAC) THEN
        RULE_ASSUM_TAC(REWRITE_RULE[degeneracy_is_identity]) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `tensor_pair_frag r q (Absm (Dgop []) x)
                      (Absm (Dgop []) y) =
                    frag_of (Tnpr (Deg r (Gmsm x)) (Deg q (Gmsm y)))`
        SUBST1_TAC THENL
       [REWRITE_TAC[tensor_pair_frag; abstract_frag;
          degeneracy_is_identity; TENSOR_FRAG_CLAUSES];
        ALL_TAC] THEN
      REWRITE_TAC[tensor_slant; FRAG_EXTEND_OF] THEN
      CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    (* u degenerate, with an index j: the left side is R_a 0 *)
    MP_TAC(SPEC `d:degeneracy` DGOP_CASES) THEN
    DISCH_THEN(X_CHOOSE_THEN `l:int list` SUBST_ALL_TAC) THEN
    UNDISCH_TAC `~degeneracy_is_identity (Dgop l)` THEN
    REWRITE_TAC[degeneracy_is_identity] THEN DISCH_TAC THEN
    SUBGOAL_THEN `MEM (HD l) (degeneracy_indices (absm_degeneracy u))`
      ASSUME_TAC THENL
     [ASM_REWRITE_TAC[absm_degeneracy; degeneracy_indices] THEN
      UNDISCH_TAC `~(l:int list = [])` THEN
      SPEC_TAC(`l:int list`,`l:int list`) THEN
      LIST_INDUCT_TAC THEN REWRITE_TAC[HD; MEM];
      ALL_TAC] THEN
    ABBREV_TAC `j = HD (l:int list)` THEN
    MP_TAC(SPECL [`X:simplicial_set`; `r:int`; `u:abstract_simplex`;
      `j:int`] DEGENERACY_INDEX_BOUNDS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN `tensor_pair_frag r q u v = frag_0` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[tensor_pair_frag; abstract_frag;
        degeneracy_is_identity; TENSOR_FRAG_CLAUSES];
      ALL_TAC] THEN
    REWRITE_TAC[tensor_slant; FRAG_EXTEND_0] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `j < p` THENL
     [MP_TAC(SPECL [`X:simplicial_set`; `r:int`; `u:abstract_simplex`;
        `j:int`; `p + &1`; `\k:int. k`; `j:int`]
        DEGENERATE_ACTION_REPEATS) THEN
      MP_TAC(SPECL [`r:int`; `p:int`] IDENTITY_MONOTONE_FACTS) THEN
      ANTS_TAC THENL
        [ASM_ARITH_TAC; REWRITE_TAC[identity_monotone]] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [ASM_ARITH_TAC; STRIP_TAC] THEN
      ASM_REWRITE_TAC[abstract_coefficient;
        ABSTRACT_FRAG_DEGENERATE_ONCE; DEST_FRAG_0; INT_MUL_RZERO] THEN
      CONV_TAC FRAG_MODULE;
      MP_TAC(SPECL [`r:int`; `p:int`] BACK_FACE_MONOTONE) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
      MP_TAC(SPECL [`X:simplicial_set`; `r:int`; `u:abstract_simplex`;
        `j:int`; `(r - p) + &1`; `\k:int. p + k`; `j - p:int`]
        DEGENERATE_ACTION_REPEATS) THEN
      ASM_REWRITE_TAC[] THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
      ASM_REWRITE_TAC[tensor_pair_frag; ABSTRACT_FRAG_DEGENERATE_ONCE;
        TENSOR_FRAG_CLAUSES] THEN
      CONV_TAC FRAG_MODULE]]);;

(* the coaction, the components and the slants are additive *)
let COACTION_MAPS_LINEAR = prove
 (`(!clgb. coaction_frag clgb frag_0 = frag_0) /\
   (!clgb x y. coaction_frag clgb (frag_add x y) =
               frag_add (coaction_frag clgb x) (coaction_frag
                 clgb y)) /\
   (!clgb x y. coaction_frag clgb (frag_sub x y) =
               frag_sub (coaction_frag clgb x) (coaction_frag
                 clgb y)) /\
   (!p a. left_component p a frag_0 = frag_0) /\
   (!p a x y. left_component p a (frag_add x y) =
              frag_add (left_component p a x) (left_component p a y)) /\
   (!p a x y. left_component p a (frag_sub x y) =
              frag_sub (left_component p a x) (left_component p a y)) /\
   (!X p a n. tensor_slant X p a n frag_0 = frag_0) /\
   (!X p a n x y.
      tensor_slant X p a n (frag_sub x y) =
      frag_sub (tensor_slant X p a n x) (tensor_slant X p a n y))`,
  REWRITE_TAC[coaction_frag; left_component; tensor_slant;
    FRAG_EXTEND_0; FRAG_EXTEND_ADD; FRAG_EXTEND_SUB]);;

(* the component pi_a of a generator a' (x) z *)
let LEFT_COMPONENT_GENERATOR = prove
 (`!p a s b m w.
     left_component p a (frag_of (Tnpr (Deg s b) (Deg m w))) =
     if s = p /\ b = a then frag_of w else frag_0`,
  REWRITE_TAC[left_component; FRAG_EXTEND_OF] THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV
    GENERATOR_CONSTRUCTORS)) THEN
  REWRITE_TAC[]);;

(* the component pi_a of a tensor u (x) z: the coefficient of a in u
   times z when u has the degree of a, and 0 otherwise *)
let LEFT_COMPONENT_TENSOR = prove
 (`!p a s m u z.
     left_component p a (tensor_frag s m u z) =
     if s = p then frag_cmul (dest_frag u a) z else frag_0`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THENL
   [FIRST_X_ASSUM SUBST1_TAC; ALL_TAC] THEN
  SPEC_TAC(`z:generator frag`,`z:generator frag`) THEN
  SPEC_TAC(`u:generator frag`,`u:generator frag`) THEN
  BILINEAR_INDUCT_TAC [TENSOR_FRAG_CLAUSES; COACTION_MAPS_LINEAR;
    DEST_FRAG_0; DEST_FRAG_SUB; BETA_THM] THEN
  REWRITE_TAC[TENSOR_FRAG_CLAUSES; LEFT_COMPONENT_GENERATOR;
    DEST_FRAG_OF] THEN
  ASM_CASES_TAC `a':generator = a` THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC FRAG_MODULE);;

(* the coaction of a tensor u (x) v of chains, u of degree r:
   tensor_assoc_frag of Delta u (x) v *)
let COACTION_TENSOR = prove
 (`!clgb r q u v.
     coaction_frag clgb (tensor_frag r q u v) =
     tensor_assoc_frag
       (tensor_frag r q (map_frag (coproduct clgb) r u) v)`,
  REPEAT GEN_TAC THEN
  SPEC_TAC(`v:generator frag`,`v:generator frag`) THEN
  SPEC_TAC(`u:generator frag`,`u:generator frag`) THEN
  BILINEAR_INDUCT_TAC [TENSOR_FRAG_CLAUSES; COACTION_MAPS_LINEAR;
    TENSOR_ASSOC_FRAG_LINEAR; MAP_FRAG_ADDITIVE] THEN
  REWRITE_TAC[TENSOR_FRAG_CLAUSES; coaction_frag; FRAG_EXTEND_OF] THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV
    GENERATOR_CONSTRUCTORS)) THEN
  REWRITE_TAC[]);;

(* a sum over [0, ..., m - 1] with the one term p *)
let ITLIST_FRAG_SINGLE = prove
 (`!(g:int->C frag) p m.
     ITLIST (\s c. frag_add (if s = p then g s else frag_0) c)
       (list_init m (\s. s)) frag_0 =
     if &0 <= p /\ p < m then g p else frag_0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ITLIST_LIST_INIT] THEN
  MP_TAC(ISPECL [`g:int->C frag`; `p:int`;
    `{s:int | &0 <= s /\ s < m}`] (MATCH_MP ITERATE_DELTA
      (INST_TYPE [`:C`,`:A`] MONOIDAL_FRAG_ADD))) THEN
  REWRITE_TAC[NEUTRAL_FRAG_ADD; IN_ELIM_THM]);;

(* Lemma coaction (b), the second claim: the generator a (x) z has in y
   the coefficient that z has in pi_a y *)
let LEFT_COMPONENT_COEFFICIENT = prove
 (`!c d n p a z y.
     y IN group_carrier (FST (complex_of (tensor_product c d)) n)
     ==> dest_frag (left_component p a y) z =
         dest_frag y (Tnpr (Deg p a) (Deg (n - p) z))`,
  REPEAT GEN_TAC THEN SPEC_TAC(`y:generator frag`,
    `y:generator frag`) THEN
  MATCH_MP_TAC TENSOR_GENERATOR_INDUCT THEN
  REWRITE_TAC[COACTION_MAPS_LINEAR; DEST_FRAG_0; DEST_FRAG_SUB] THEN
  CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[TENSOR_FRAG_CLAUSES; LEFT_COMPONENT_GENERATOR] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  COND_CASES_TAC THEN
  ASM_REWRITE_TAC[DEST_FRAG_OF; DEST_FRAG_0; injectivity "generator"]
  THENL
   [FIRST_X_ASSUM(CONJUNCTS_THEN SUBST_ALL_TAC) THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `n - p = q:int` SUBST1_TAC THENL
     [ASM_ARITH_TAC; REWRITE_TAC[]];
    ASM_MESON_TAC[]]);;

(* tensor_assoc_frag and the components commute with finite sums *)
let COACTION_ITLIST = prove
 (`!p a (h:int->generator frag) l.
     tensor_assoc_frag (ITLIST (\i c. frag_add (h i) c) l frag_0) =
     ITLIST (\i c. frag_add (tensor_assoc_frag (h i)) c) l frag_0 /\
     left_component p a (ITLIST (\i c. frag_add (h i) c) l frag_0) =
     ITLIST (\i c. frag_add (left_component p a (h i)) c) l frag_0`,
  REPEAT GEN_TAC THEN CONJ_TAC THEN
  SPEC_TAC(`l:int list`,`l:int list`) THEN
  SPEC_TAC(`h:int->generator frag`,`h:int->generator frag`) THEN
  MATCH_MP_TAC ADDITIVE_ITLIST_SUM THEN
  REWRITE_TAC[COACTION_MAPS_LINEAR; TENSOR_ASSOC_FRAG_ADDITIVE]);;

(* Lemma coaction (b), bp-m8.tex: pi_a (nabla z) = (-1)^(pn) R_a z for a
   chain z of M of degree n and a generator a of C of degree p; and a
   chain y of tensor_product C M with pi_a y = 0 for all generators a of
   C is 0 *)
let COACTION_COMPONENTS = prove
 (`!X clgb.
     valid_simplicial_set X /\ reduced_simplicial_set X /\
     (!x. ~simplicial_member X (&1) x) /\
     clgb = simplicial_coalgebra X (chains X)
     ==> (!n p a z.
            complex_member (chains X) p a /\
            z IN group_carrier
                   (FST (complex_of (tensor_product (chains X)
                      (chains (group_simplicial_set
                        (loop_group X))))) n)
            ==> left_component p a (coaction_frag clgb z) =
                frag_cmul (sign_power (p * n)) (tensor_slant X
                  p a n z)) /\
         (!n y.
            y IN group_carrier
                   (FST (complex_of (tensor_product (chains X)
                      (tensor_product (chains X)
                         (chains (group_simplicial_set
                            (loop_group X)))))) n) /\
            (!p a. complex_member (chains X) p a
                   ==> left_component p a y = frag_0)
            ==> y = frag_0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
  CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [SUBGOAL_THEN `&0 <= p` ASSUME_TAC THENL
     [ASM_MESON_TAC[CHAINS_MEMBER_NONNEG]; ALL_TAC] THEN
    UNDISCH_TAC `z IN group_carrier
                   (FST (complex_of (tensor_product (chains X)
                      (chains (group_simplicial_set
                        (loop_group X))))) n)` THEN
    SPEC_TAC(`z:generator frag`,`z:generator frag`) THEN
    MATCH_MP_TAC TENSOR_GENERATOR_INDUCT THEN
    REWRITE_TAC[COACTION_MAPS_LINEAR] THEN REPEAT CONJ_TAC THENL
     [CONV_TAC FRAG_MODULE;
      SIMP_TAC[] THEN CONV_TAC FRAG_MODULE;
      ALL_TAC] THEN
    (* on a generator u (x) v of M, by Theorem simpcoalgebra (a) *)
    MAP_EVERY X_GEN_TAC [`r:int`; `q:int`; `x:generator`;
      `y:generator`] THEN
    REWRITE_TAC[CHAINS_MEMBER] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
      (X_CHOOSE_THEN `u:simplex` STRIP_ASSUME_TAC)
      (X_CHOOSE_THEN `v:simplex` STRIP_ASSUME_TAC))) THEN
    ASM_REWRITE_TAC[COACTION_TENSOR] THEN
    REWRITE_TAC[TENSOR_FRAG_CLAUSES; tensor_slant; FRAG_EXTEND_OF] THEN
    CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV
      GENERATOR_CONSTRUCTORS)) THEN
    MP_TAC(SPECL [`X:simplicial_set`; `r:int`; `abstract_simplex u`]
      SIMPLICIAL_COPRODUCT_EVAL) THEN
    ASM_REWRITE_TAC[ABSTRACT_SIMPLEX_MEMBER] THEN
    REWRITE_TAC[abstract_simplex; abstract_frag;
      degeneracy_is_identity] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    REWRITE_TAC[TENSOR_FRAG_ITLIST_SUM; COACTION_ITLIST] THEN
    (* pi_a of the term r' is c_a(u . phi_(r,r')) times its second factor
       if r' = p, and 0 otherwise *)
    REWRITE_TAC[tensor_pair_frag; TENSOR_ASSOC_FRAG_TENSOR;
      LEFT_COMPONENT_TENSOR; ITLIST_FRAG_SINGLE] THEN
    ASM_CASES_TAC `r < p:int` THEN
    ASM_SIMP_TAC[INT_ARITH `r < p ==> ~(p < r + &1)`;
      INT_ARITH `~(r < p) ==> p < r + &1`] THEN
    REWRITE_TAC[abstract_coefficient; abstract_frag;
      degeneracy_is_identity] THEN
    REWRITE_TAC[FRAG_MODULE `frag_cmul s (frag_cmul (s * c) x) =
                              frag_cmul ((s * s) * c)
                                (x:generator frag)`;
      SIGN_POWER_VALUES; INT_MUL_LID] THEN
    CONV_TAC FRAG_MODULE;
    (* the second claim, by the coefficients (LEFT_COMPONENT_COEFFICIENT)
       *)
    REWRITE_TAC[FRAG_EQ; FUN_EQ_THM; DEST_FRAG_0] THEN
    X_GEN_TAC `g:generator` THEN
    ASM_CASES_TAC `(g:generator) IN frag_support y` THENL
     [ALL_TAC; ASM_MESON_TAC[frag_support; IN_ELIM_THM]] THEN
    UNDISCH_TAC `y IN group_carrier
                   (FST (complex_of (tensor_product (chains X)
                      (tensor_product (chains X)
                         (chains (group_simplicial_set
                            (loop_group X)))))) n)` THEN
    DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o REWRITE_RULE[CARRIER_COMPLEX_OF; IN_ELIM_THM;
      SUBSET]) THEN
    DISCH_THEN(MP_TAC o SPEC `g:generator`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP (CONJUNCT1(CONJUNCT2
      TENSOR_PRODUCT_CLAUSES))) THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`p:int`; `m:int`; `b:generator`;
      `w:generator`] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[TENSOR_PRODUCT_CLAUSES]) THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`chains X`; `tensor_product (chains X)
      (chains (group_simplicial_set (loop_group X)))`; `n:int`; `p:int`;
      `b:generator`; `w:generator`; `y:generator frag`]
      LEFT_COMPONENT_COEFFICIENT) THEN
    ASM_SIMP_TAC[DEST_FRAG_0] THEN
    SUBGOAL_THEN `n - p:int = m` SUBST1_TAC THENL
     [ASM_ARITH_TAC; SIMP_TAC[]]]);;

(* the part of Lemma looplow about C: the one generator * in degree 0,
   and none in degree 1 *)
let LOOP_LOW_CHAINS = prove
 (`!X. valid_simplicial_set X /\ reduced_simplicial_set X /\
       (!x. ~simplicial_member X (&1) x)
       ==> (!x. complex_member (chains X) (&0) x <=>
                x = Gmsm (base_point X)) /\
           (!x. ~complex_member (chains X) (&1) x)`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `twisted_eilenberg_zilber
    (canonical_twisting X (loop_group X))
    (tensor_product (chains X)
       (chains (group_simplicial_set (loop_group X))))`
    PAIR_SURJECTIVE) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`r:reduction`; `pp:perturbation`] THEN
  MP_TAC(ISPEC `pp:perturbation` (cases "perturbation")) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`dl:linear_map`; `bb:int->generator->int`] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`X:simplicial_set`; `r:reduction`; `dl:linear_map`;
    `bb:int->generator->int`] LOOP_LOW_DEGREES) THEN
  ASM_SIMP_TAC[]);;

(* the coefficients of the reassociation of D (x) y for a generator y:
   that of a (x) (b (x) y) is the coefficient of a (x) b in D *)
let TENSOR_ASSOC_RIGHT_COEFFICIENT = prove
 (`!r q D y p a s b.
     dest_frag (tensor_assoc_frag (tensor_frag r q D (frag_of y)))
       (Tnpr (Deg p a) (Deg (s + q) (Tnpr (Deg s b) (Deg q y)))) =
     dest_frag D (Tnpr (Deg p a) (Deg s b))`,
  REPEAT GEN_TAC THEN SPEC_TAC(`D:generator frag`,
    `D:generator frag`) THEN
  MATCH_MP_TAC FRAG_INDUCTION_UNIV THEN
  REWRITE_TAC[TENSOR_FRAG_CLAUSES; TENSOR_ASSOC_FRAG_LINEAR;
    DEST_FRAG_0;
    DEST_FRAG_SUB] THEN
  CONJ_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  X_GEN_TAC `g:generator` THEN
  REWRITE_TAC[tensor_assoc_frag; FRAG_EXTEND_OF] THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV
    GENERATOR_CONSTRUCTORS)) THEN
  MP_TAC(ISPEC `g:generator` (CONJUNCT1 (cases "generator"))) THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN
  TRY GRADED_CASES_TAC THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV
    GENERATOR_CONSTRUCTORS)) THEN
  REWRITE_TAC[DEST_FRAG_0; DEST_FRAG_OF; injectivity "generator";
    distinctness "generator"] THEN
  REWRITE_TAC[INT_ARITH `a + q = b + q <=> a = b:int`] THEN
  REPEAT COND_CASES_TAC THEN ASM_MESON_TAC[]);;

(* the generators of the reassociation of D (x) y for a generator y are
   the a (x) (b (x) y) for the generators a (x) b of D *)
let TENSOR_ASSOC_RIGHT_SUPPORT = prove
 (`!r q D y g.
     g IN frag_support (tensor_assoc_frag (tensor_frag r q D
       (frag_of y)))
     ==> ?p a s b.
           Tnpr (Deg p a) (Deg s b) IN frag_support D /\
           g = Tnpr (Deg p a) (Deg (s + q) (Tnpr (Deg s b) (Deg q y)))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPEC `\D. tensor_assoc_frag (tensor_frag r q D (frag_of y))`
    FRAG_EXTEND_OF_LINEAR) THEN
  REWRITE_TAC[TENSOR_FRAG_CLAUSES; TENSOR_ASSOC_FRAG_LINEAR] THEN
  DISCH_THEN(fun th -> ONCE_REWRITE_TAC[th]) THEN
  DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[SUBSET]
    FRAG_SUPPORT_FRAG_EXTEND)) THEN
  REWRITE_TAC[IN_UNIONS; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:generator->bool` MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `h:generator`
    STRIP_ASSUME_TAC) MP_TAC) THEN
  ASM_REWRITE_TAC[TENSOR_FRAG_CLAUSES; tensor_assoc_frag;
    FRAG_EXTEND_OF] THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV
    GENERATOR_CONSTRUCTORS)) THEN
  UNDISCH_TAC `(h:generator) IN frag_support D` THEN
  MP_TAC(ISPEC `h:generator` (CONJUNCT1 (cases "generator"))) THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN
  TRY GRADED_CASES_TAC THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV
    GENERATOR_CONSTRUCTORS)) THEN
  REWRITE_TAC[FRAG_SUPPORT_0; FRAG_SUPPORT_OF; NOT_IN_EMPTY;
    IN_SING] THEN
  MESON_TAC[]);;

(* the complex of simplicial_coalgebra X c is c *)
let SIMPLICIAL_COALGEBRA_COMPLEX = prove
 (`!X c. coalgebra_complex (simplicial_coalgebra X c) = c`,
  REWRITE_TAC[simplicial_coalgebra; LET_DEF; LET_END_DEF;
    coalgebra_complex]);;

(* the generators of the chain of a combination in C_n are in C_n and are
   generators of its terms, whose coefficients are those of the terms *)
let COMBINATION_TERMS_CHAIN = prove
 (`!m n x.
     combination_in m n x
     ==> (!g. g IN frag_support (chain_of x)
              ==> m n g /\ ?k. MEM (k,g) (combination_terms x)) /\
         (!k g. MEM (k,g) (combination_terms x)
                ==> dest_frag (chain_of x) g = k)`,
  REPEAT GEN_TAC THEN
  COMBINATION_CASES_TAC `x:combination` `p:int`
    `l:(int#generator)list` THEN
  REWRITE_TAC[combination_in; chain_of; combination_terms] THEN
  STRIP_TAC THEN
  MP_TAC(SPEC `l:(int#generator)list` VALID_TERMS_CHAIN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[IN_SET_OF_LIST; MEM_MAP; EXISTS_PAIR_THM] THEN
  GEN_TAC THEN DISCH_THEN(X_CHOOSE_THEN `k:int` (X_CHOOSE_THEN
    `h:generator` STRIP_ASSUME_TAC)) THEN
  ASM_MESON_TAC[]);;

(* Lemma coaction (c), bp-m8.tex: nabla ( * (x) y) = * (x) ( * (x) y) for
   a chain y of A (of degree q); for a generator x (x) y of M with |x| >=
   1, the terms of nabla (x (x) y) whose first factor has a degree of at
   least 1 and whose second factor has left degree 0 are the one term x
   (x) ( * (x) y); and the first factors have a degree that is 0 or at
   least 2 *)
let COACTION_LOW_TERMS = prove
 (`!X clgb.
     valid_simplicial_set X /\ reduced_simplicial_set X /\
     (!x. ~simplicial_member X (&1) x) /\
     clgb = simplicial_coalgebra X (chains X)
     ==> (!q y.
            y IN group_carrier
                   (FST (complex_of
                      (chains (group_simplicial_set (loop_group X)))) q)
            ==> coaction_frag clgb
                  (tensor_frag (&0) q (frag_of (Gmsm
                    (base_point X))) y) =
                tensor_frag (&0) q (frag_of (Gmsm (base_point X)))
                  (tensor_frag (&0) q (frag_of (Gmsm (base_point X)))
                     y)) /\
         (!r q x y.
            &1 <= r /\ complex_member (chains X) r x /\
            complex_member (chains (group_simplicial_set
              (loop_group X)))
              q y
            ==> (!p a m b l c.
                   Tnpr (Deg p a) (Deg m (Tnpr (Deg (&0) b)
                     (Deg l c))) IN
                   frag_support
                     (coaction_frag clgb
                        (frag_of (Tnpr (Deg r x) (Deg q y)))) /\
                   &1 <= p
                   ==> p = r /\ a = x /\ m = q /\
                       b = Gmsm (base_point X) /\ l = q /\ c = y) /\
                dest_frag
                  (coaction_frag clgb
                     (frag_of (Tnpr (Deg r x) (Deg q y))))
                  (Tnpr (Deg r x)
                     (Deg q (Tnpr (Deg (&0) (Gmsm (base_point X)))
                               (Deg q y)))) = &1 /\
                (!p a m w.
                   Tnpr (Deg p a) (Deg m w) IN
                   frag_support
                     (coaction_frag clgb
                        (frag_of (Tnpr (Deg r x) (Deg q y))))
                   ==> p = &0 \/ &2 <= p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
  MP_TAC(SPEC `X:simplicial_set` LOOP_LOW_CHAINS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [(* Delta * = * (x) * (Theorem simpcoalgebra (c)) *)
    MP_TAC(SPECL [`X:simplicial_set`; `&0`; `Gmsm (base_point X)`]
      SIMPLICIAL_COPRODUCT_ENDS) THEN
    ASM_REWRITE_TAC[] THEN
      DISCH_THEN(ASSUME_TAC o last o CONJUNCTS) THEN
    REPEAT GEN_TAC THEN DISCH_THEN(K ALL_TAC) THEN
    SPEC_TAC(`y:generator frag`,`y:generator frag`) THEN
    MATCH_MP_TAC FRAG_INDUCTION_UNIV THEN
    REWRITE_TAC[TENSOR_FRAG_CLAUSES; COACTION_MAPS_LINEAR] THEN
    CONJ_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    X_GEN_TAC `b:generator` THEN
    REWRITE_TAC[coaction_frag; FRAG_EXTEND_OF] THEN
    CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV
      GENERATOR_CONSTRUCTORS)) THEN
    ASM_REWRITE_TAC[map_frag; FRAG_EXTEND_OF; TENSOR_FRAG_CLAUSES] THEN
    REWRITE_TAC[tensor_assoc_frag; FRAG_EXTEND_OF] THEN
    CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV
      GENERATOR_CONSTRUCTORS)) THEN
    REWRITE_TAC[INT_ADD_LID];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM(CONJUNCT1 TENSOR_FRAG_CLAUSES); COACTION_TENSOR] THEN
  REWRITE_TAC[map_frag; FRAG_EXTEND_OF] THEN
  ABBREV_TAC `cmb = apply_map_generator
    (coproduct (simplicial_coalgebra X (chains X))) r x` THEN
  (* the terms of Delta x are members of C (x) C (Theorem simpcoalgebra
     (b)) *)
  SUBGOAL_THEN `combination_in (complex_member
    (tensor_product (chains X) (chains X))) r cmb` MP_TAC THENL
   [EXPAND_TAC "cmb" THEN
    MP_TAC(SPEC `simplicial_coalgebra X (chains X)`
      VALID_COALGEBRA_FACTS) THEN
    ASM_SIMP_TAC[VALID_SIMPLICIAL_COALGEBRA;
      SIMPLICIAL_COALGEBRA_COMPLEX] THEN
    STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP COMBINATION_TERMS_CHAIN) THEN
  MP_TAC(SPECL [`X:simplicial_set`; `r:int`; `x:generator`]
    SIMPLICIAL_COPRODUCT_ENDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP TENSOR_ASSOC_RIGHT_SUPPORT) THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM; injectivity "generator"] THEN
    MAP_EVERY X_GEN_TAC [`p':int`; `a':generator`; `s:int`;
      `b':generator`] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(fun th -> FIRST_ASSUM(STRIP_ASSUME_TAC o C
      MATCH_MP th o
      check (is_imp o snd o strip_forall o concl))) THEN
    UNDISCH_TAC `complex_member (tensor_product (chains X) (chains X)) r
      (Tnpr (Deg p' a') (Deg s b'))` THEN
    REWRITE_TAC[TENSOR_PRODUCT_CLAUSES] THEN STRIP_TAC THEN
    SUBGOAL_THEN `p':int = r` SUBST_ALL_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`k:int`; `r:int`; `a':generator`;
      `s:int`; `b':generator`]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `&0 = s:int` THEN INT_ARITH_TAC;
    MP_TAC(SPECL [`r:int`; `q:int`; `chain_of cmb`; `y:generator`;
      `r:int`; `x:generator`; `&0`; `Gmsm (base_point X)`]
      TENSOR_ASSOC_RIGHT_COEFFICIENT) THEN
    REWRITE_TAC[INT_ADD_LID] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN
    DISCH_THEN(MP_TAC o MATCH_MP TENSOR_ASSOC_RIGHT_SUPPORT) THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM; injectivity "generator"] THEN
    MAP_EVERY X_GEN_TAC [`p':int`; `a':generator`; `s:int`;
      `b':generator`] THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(fun th -> FIRST_ASSUM(STRIP_ASSUME_TAC o C
      MATCH_MP th o
      check (is_imp o snd o strip_forall o concl))) THEN
    UNDISCH_TAC `complex_member (tensor_product (chains X) (chains X)) r
      (Tnpr (Deg p' a') (Deg s b'))` THEN
    REWRITE_TAC[TENSOR_PRODUCT_CLAUSES] THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 <= p' /\ ~(p' = &1)` MP_TAC THENL
     [ASM_MESON_TAC[CHAINS_MEMBER_NONNEG]; ASM_ARITH_TAC]]);;

(* the coaction and tensor_assoc_frag commute with multiples *)
let COACTION_MAPS_CMUL = prove
 (`(!clgb k x. coaction_frag clgb (frag_cmul k x) =
               frag_cmul k (coaction_frag clgb x)) /\
   (!k x. tensor_assoc_frag (frag_cmul k x) =
          frag_cmul k (tensor_assoc_frag x))`,
  REWRITE_TAC[coaction_frag; tensor_assoc_frag; FRAG_EXTEND_CMUL]);;

(* the proof of Lemma coaction (d): for a chain w of c (x) d of degree r
   and a chain v of e of degree q, the differential of the reassociation
   of w (x) v is that of D w (x) v plus (-1)^r that of w (x) d v (on the
   terms x' (x) x'' of w: d x' (x) (x'' (x) v) + (-1)^|x'| x' (x) (d x''
   (x) v) + (-1)^r x' (x) (x'' (x) d v), Theorem tensor (b)) *)
let TENSOR_ASSOC_DIFFERENTIAL = prove
 (`!c d e r q w v.
     valid_complex c /\ valid_complex d /\ valid_complex e /\
     w IN group_carrier (FST (complex_of (tensor_product c d)) r) /\
     v IN group_carrier (FST (complex_of e) q)
     ==> SND (complex_of (tensor_product c (tensor_product d
       e))) (r + q)
           (tensor_assoc_frag (tensor_frag r q w v)) =
         frag_add
           (tensor_assoc_frag
              (tensor_frag (r - &1) q
                 (SND (complex_of (tensor_product c d)) r w) v))
           (frag_cmul (sign_power r)
              (tensor_assoc_frag
                 (tensor_frag r (q - &1) w (SND (complex_of e) q v))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `w IN group_carrier (FST (complex_of
    (tensor_product c d)) r)` THEN
  SPEC_TAC(`w:generator frag`,`w:generator frag`) THEN
  MATCH_MP_TAC TENSOR_CARRIER_INDUCT THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[TENSOR_FRAG_CLAUSES; TENSOR_ASSOC_FRAG_LINEAR;
      SND_COMPLEX_OF_CLAUSES] THEN CONV_TAC FRAG_MODULE;
    REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[TENSOR_FRAG_CLAUSES; TENSOR_ASSOC_FRAG_LINEAR;
      SND_COMPLEX_OF_CLAUSES] THEN CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`p:int`; `p':int`; `u1:generator frag`;
    `u2:generator frag`] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  REWRITE_TAC[TENSOR_ASSOC_FRAG_TENSOR] THEN
  SUBGOAL_THEN `(p + p') + q = p + (p' + q:int)` SUBST1_TAC THENL
   [INT_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`c:chain_complex`; `tensor_product d e`;
    `p + (p' + q:int)`; `p:int`; `p' + q:int`; `u1:generator frag`;
    `tensor_frag p' q u2 v`] TENSOR_DIFFERENTIAL_AT) THEN
  ASM_SIMP_TAC[VALID_TENSOR_PRODUCT; TENSOR_FRAG_CARRIER] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`d:chain_complex`; `e:chain_complex`;
    `p' + q:int`; `p':int`; `q:int`; `u2:generator frag`;
    `v:generator frag`] TENSOR_DIFFERENTIAL_AT) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`c:chain_complex`; `d:chain_complex`;
    `p + p':int`; `p:int`; `p':int`; `u1:generator frag`;
    `u2:generator frag`] TENSOR_DIFFERENTIAL_AT) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[TENSOR_FRAG_CLAUSES; TENSOR_ASSOC_FRAG_ADDITIVE;
    COACTION_MAPS_CMUL; TENSOR_ASSOC_FRAG_TENSOR; SIGN_POWER_ADD] THEN
  REWRITE_TAC[INT_ARITH `(p' + q) - &1 = (p' - &1) + q /\
                         p' + q - &1 = (p' - &1) + q`] THEN
  CONV_TAC FRAG_MODULE);;

(* Lemma coaction (d), bp-m8.tex: nabla is a chain map, nabla D z =
   D_(C (x) M) nabla z *)
let COACTION_CHAIN_MAP = prove
 (`!X clgb n z.
     valid_simplicial_set X /\ reduced_simplicial_set X /\
     (!x. ~simplicial_member X (&1) x) /\
     clgb = simplicial_coalgebra X (chains X) /\
     z IN group_carrier
            (FST (complex_of (tensor_product (chains X)
               (chains (group_simplicial_set (loop_group X))))) n)
     ==> coaction_frag clgb
           (SND (complex_of (tensor_product (chains X)
              (chains (group_simplicial_set (loop_group X))))) n z) =
         SND (complex_of (tensor_product (chains X)
                (tensor_product (chains X)
                   (chains (group_simplicial_set (loop_group X)))))) n
           (coaction_frag clgb z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
  MP_TAC(SPEC `X:simplicial_set` LOOP_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `G = group_simplicial_set (loop_group X)` THEN
  SUBGOAL_THEN `valid_complex (chains X) /\ valid_complex (chains G)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[VALID_CHAINS]; ALL_TAC] THEN
  (* the coproduct is a chain map from C to C (x) C (Definition
     validcoalgebra, Theorem simpcoalgebra (b)) *)
  MP_TAC(SPEC `simplicial_coalgebra X (chains X)`
    VALID_COALGEBRA_FACTS) THEN
  ASM_SIMP_TAC[VALID_SIMPLICIAL_COALGEBRA;
    SIMPLICIAL_COALGEBRA_COMPLEX] THEN
  ABBREV_TAC `dl = coproduct (simplicial_coalgebra X (chains X))` THEN
  STRIP_TAC THEN
  UNDISCH_TAC `z IN group_carrier (FST (complex_of (tensor_product
    (chains X) (chains G))) n)` THEN
  SPEC_TAC(`z:generator frag`,`z:generator frag`) THEN
  MATCH_MP_TAC TENSOR_GENERATOR_INDUCT THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[COACTION_MAPS_LINEAR; SND_COMPLEX_OF_CLAUSES];
    SIMP_TAC[COACTION_MAPS_LINEAR; SND_COMPLEX_OF_CLAUSES];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`r:int`; `q:int`; `x:generator`;
    `y:generator`] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM FRAG_OF_CARRIER]) THEN
  (* nabla D (x (x) y) = A (Delta d x (x) y) + (-1)^r A (Delta x (x) d y)
     *)
  MP_TAC(ISPECL [`chains X`; `chains G`; `r + q:int`; `r:int`; `q:int`;
    `frag_of (x:generator)`; `frag_of (y:generator)`]
    TENSOR_DIFFERENTIAL_AT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[COACTION_MAPS_LINEAR; COACTION_MAPS_CMUL;
    COACTION_TENSOR] THEN
  (* D_(C (x) M) nabla (x (x) y): its first two sums are A of D_(C (x) C)
     Delta x (x) y *)
  MP_TAC(ISPECL [`chains X`; `chains X`; `chains G`; `r:int`; `q:int`;
    `map_frag dl r (frag_of (x:generator))`; `frag_of (y:generator)`]
    TENSOR_ASSOC_DIFFERENTIAL) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  (* and D_(C (x) C) Delta x = Delta d x *)
  MP_TAC(ISPECL [`dl:linear_map`; `r:int`; `frag_of (x:generator)`]
    CHAIN_MAP_CARRIER) THEN
  ASM_SIMP_TAC[]);;

(* the map Delta (x) 1 of Lemma coaction (e), x' (x) z' |-> Delta x' (x)
   z', on a tensor u (x) z of chains *)
let COPRODUCT_LEFT_TENSOR = prove
 (`!clgb p m u z.
     frag_extend (\t.
        match t with
          Tnpr (Deg p x') (Deg m z') ->
            tensor_frag p m (map_frag (coproduct clgb) p (frag_of x'))
              (frag_of z')
        | _ -> frag_0)
       (tensor_frag p m u z) =
     tensor_frag p m (map_frag (coproduct clgb) p u) z`,
  REPEAT GEN_TAC THEN
  SPEC_TAC(`z:generator frag`,`z:generator frag`) THEN
  SPEC_TAC(`u:generator frag`,`u:generator frag`) THEN
  BILINEAR_INDUCT_TAC [TENSOR_FRAG_CLAUSES; FRAG_EXTEND_0;
    FRAG_EXTEND_SUB; MAP_FRAG_ADDITIVE] THEN
  REWRITE_TAC[TENSOR_FRAG_CLAUSES; FRAG_EXTEND_OF] THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV
    GENERATOR_CONSTRUCTORS)) THEN
  REWRITE_TAC[]);;

(* the map 1 (x) nabla of Lemma coaction (e), x' (x) z' |-> x' (x) nabla
   z', on a tensor u (x) z of chains *)
let COACTION_RIGHT_TENSOR = prove
 (`!clgb p m u z.
     frag_extend (\t.
        match t with
          Tnpr (Deg p x') (Deg m z') ->
            tensor_frag p m (frag_of x')
              (coaction_frag clgb (frag_of z'))
        | _ -> frag_0)
       (tensor_frag p m u z) =
     tensor_frag p m u (coaction_frag clgb z)`,
  REPEAT GEN_TAC THEN
  SPEC_TAC(`z:generator frag`,`z:generator frag`) THEN
  SPEC_TAC(`u:generator frag`,`u:generator frag`) THEN
  BILINEAR_INDUCT_TAC [TENSOR_FRAG_CLAUSES; FRAG_EXTEND_0;
    FRAG_EXTEND_SUB; COACTION_MAPS_LINEAR] THEN
  REWRITE_TAC[TENSOR_FRAG_CLAUSES; FRAG_EXTEND_OF] THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV
    GENERATOR_CONSTRUCTORS)) THEN
  REWRITE_TAC[]);;

(* the additive map of the proof of Lemma coaction (e) that sends a (x)
   (b (x) c) to a (x) (b (x) (c (x) y)), for a generator y of degree q,
   on a tensor u (x) w of chains: u (x) A (w (x) y) *)
let APPEND_RIGHT_TENSOR = prove
 (`!q y s k u w.
     frag_extend (\t.
        match t with
          Tnpr (Deg s a) (Deg k v) ->
            tensor_frag s (k + q) (frag_of a)
              (tensor_assoc_frag (tensor_frag k q (frag_of v)
                 (frag_of y)))
        | _ -> frag_0)
       (tensor_frag s k u w) =
     tensor_frag s (k + q) u
       (tensor_assoc_frag (tensor_frag k q w (frag_of y)))`,
  REPEAT GEN_TAC THEN
  SPEC_TAC(`w:generator frag`,`w:generator frag`) THEN
  SPEC_TAC(`u:generator frag`,`u:generator frag`) THEN
  BILINEAR_INDUCT_TAC (tl (CONJUNCTS TENSOR_FRAG_CLAUSES) @
    [FRAG_EXTEND_0; FRAG_EXTEND_SUB; TENSOR_ASSOC_FRAG_LINEAR]) THEN
  REWRITE_TAC[TENSOR_FRAG_CLAUSES; FRAG_EXTEND_OF] THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV
    GENERATOR_CONSTRUCTORS)) THEN
  REWRITE_TAC[]);;

(* the same map on a reassociated tensor: the reassociation of w (x) (u
   (x) y), for chains w of a tensor product and u of degree p' *)
let APPEND_RIGHT_REASSOC = prove
 (`!p p' q y w u.
     tensor_assoc_frag
       (tensor_frag p (p' + q) w (tensor_frag p' q u (frag_of y))) =
     frag_extend (\t.
        match t with
          Tnpr (Deg s a) (Deg k v) ->
            tensor_frag s (k + q) (frag_of a)
              (tensor_assoc_frag (tensor_frag k q (frag_of v)
                 (frag_of y)))
        | _ -> frag_0)
       (tensor_assoc_frag (tensor_frag p p' w u))`,
  REPEAT GEN_TAC THEN
  SPEC_TAC(`u:generator frag`,`u:generator frag`) THEN
  SPEC_TAC(`w:generator frag`,`w:generator frag`) THEN
  BILINEAR_INDUCT_TAC (tl (CONJUNCTS TENSOR_FRAG_CLAUSES) @
    [FRAG_EXTEND_0; FRAG_EXTEND_SUB; TENSOR_ASSOC_FRAG_LINEAR]) THEN
  REWRITE_TAC[TENSOR_FRAG_CLAUSES] THEN
  REWRITE_TAC[tensor_assoc_frag; FRAG_EXTEND_OF] THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV
    GENERATOR_CONSTRUCTORS)) THEN
  MP_TAC(ISPEC `a:generator` (CONJUNCT1 (cases "generator"))) THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN
  TRY GRADED_CASES_TAC THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV
    GENERATOR_CONSTRUCTORS)) THEN
  REWRITE_TAC[FRAG_EXTEND_0; FRAG_EXTEND_OF] THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV
    GENERATOR_CONSTRUCTORS)) THEN
  REWRITE_TAC[TENSOR_FRAG_CLAUSES; FRAG_EXTEND_OF] THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV
    GENERATOR_CONSTRUCTORS)) THEN
  REWRITE_TAC[INT_ADD_ASSOC]);;

(* the left side of Lemma coaction (e) on A (w (x) y), for a chain w of
   degree r of c (x) c and a generator y of degree q: the image of
   tensor_assoc_frag ((Delta (x) 1) w) under the map a (x) (b (x) c) |->
   a (x) (b (x) (c (x) y)) *)
let COACTION_LEFT_SIDE = prove
 (`!clgb r q y w.
     valid_coalgebra clgb /\
     w IN group_carrier (FST (complex_of (tensor_product
       (coalgebra_complex clgb) (coalgebra_complex clgb))) r)
     ==> tensor_assoc_frag
           (frag_extend (\t.
              match t with
                Tnpr (Deg p x') (Deg m z') ->
                  tensor_frag p m
                    (map_frag (coproduct clgb) p (frag_of x'))
                    (frag_of z')
              | _ -> frag_0)
            (tensor_assoc_frag (tensor_frag r q w (frag_of y)))) =
         frag_extend (\t.
            match t with
              Tnpr (Deg s a) (Deg k v) ->
                tensor_frag s (k + q) (frag_of a)
                  (tensor_assoc_frag (tensor_frag k q (frag_of v)
                     (frag_of y)))
            | _ -> frag_0)
           (tensor_assoc_frag
              (map_frag (tensor_maps
                 (tensor_product (coalgebra_complex clgb)
                    (coalgebra_complex clgb))
                 (tensor_product (tensor_product
                    (coalgebra_complex clgb)
                    (coalgebra_complex clgb))
                    (coalgebra_complex clgb))
                 (coproduct clgb)
                 (identity_map (coalgebra_complex clgb))) r w))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `w IN group_carrier (FST (complex_of (tensor_product
    (coalgebra_complex clgb) (coalgebra_complex clgb))) r)` THEN
  SPEC_TAC(`w:generator frag`,`w:generator frag`) THEN
  MATCH_MP_TAC TENSOR_CARRIER_INDUCT THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC(tl (CONJUNCTS TENSOR_FRAG_CLAUSES) @
      [FRAG_EXTEND_0; TENSOR_ASSOC_FRAG_LINEAR; MAP_FRAG_ADDITIVE]);
    SIMP_TAC(tl (CONJUNCTS TENSOR_FRAG_CLAUSES) @
      [FRAG_EXTEND_SUB; TENSOR_ASSOC_FRAG_LINEAR; MAP_FRAG_ADDITIVE]);
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`p:int`; `p':int`; `u1:generator frag`;
    `u2:generator frag`] THEN
  STRIP_TAC THEN
  REWRITE_TAC[TENSOR_ASSOC_FRAG_TENSOR; COPRODUCT_LEFT_TENSOR;
    APPEND_RIGHT_REASSOC] THEN
  MP_TAC(SPECL [`clgb:coalgebra`; `r:int`; `p:int`; `p':int`;
    `u1:generator frag`; `u2:generator frag`]
      COPRODUCT_TENSOR_MAPS) THEN
  ASM_SIMP_TAC[]);;

(* the right side of Lemma coaction (e) on A (w (x) y): the image of (1
   (x) Delta) w under the same map *)
let COACTION_RIGHT_SIDE = prove
 (`!clgb r q y w.
     valid_coalgebra clgb /\
     w IN group_carrier (FST (complex_of (tensor_product
       (coalgebra_complex clgb) (coalgebra_complex clgb))) r)
     ==> frag_extend (\t.
           match t with
             Tnpr (Deg p x') (Deg m z') ->
               tensor_frag p m (frag_of x')
                 (coaction_frag clgb (frag_of z'))
           | _ -> frag_0)
           (tensor_assoc_frag (tensor_frag r q w (frag_of y))) =
         frag_extend (\t.
            match t with
              Tnpr (Deg s a) (Deg k v) ->
                tensor_frag s (k + q) (frag_of a)
                  (tensor_assoc_frag (tensor_frag k q (frag_of v)
                     (frag_of y)))
            | _ -> frag_0)
           (map_frag (tensor_maps
              (tensor_product (coalgebra_complex clgb)
                 (coalgebra_complex clgb))
              (tensor_product (coalgebra_complex clgb)
                 (tensor_product (coalgebra_complex clgb)
                    (coalgebra_complex clgb)))
              (identity_map (coalgebra_complex clgb))
              (coproduct clgb)) r w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `w IN group_carrier (FST (complex_of (tensor_product
    (coalgebra_complex clgb) (coalgebra_complex clgb))) r)` THEN
  SPEC_TAC(`w:generator frag`,`w:generator frag`) THEN
  MATCH_MP_TAC TENSOR_CARRIER_INDUCT THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC(tl (CONJUNCTS TENSOR_FRAG_CLAUSES) @
      [FRAG_EXTEND_0; TENSOR_ASSOC_FRAG_LINEAR; MAP_FRAG_ADDITIVE]);
    SIMP_TAC(tl (CONJUNCTS TENSOR_FRAG_CLAUSES) @
      [FRAG_EXTEND_SUB; TENSOR_ASSOC_FRAG_LINEAR; MAP_FRAG_ADDITIVE]);
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`p:int`; `p':int`; `u1:generator frag`;
    `u2:generator frag`] THEN
  STRIP_TAC THEN
  REWRITE_TAC[TENSOR_ASSOC_FRAG_TENSOR; COACTION_RIGHT_TENSOR;
    COACTION_TENSOR] THEN
  MP_TAC(SPECL [`clgb:coalgebra`; `r:int`; `p:int`; `p':int`;
    `u1:generator frag`; `u2:generator frag`]
      COPRODUCT_TENSOR_MAPS) THEN
  ASM_SIMP_TAC[APPEND_RIGHT_TENSOR]);;

(* Lemma coaction (e), bp-m8.tex: nabla is coassociative,
   tensor_assoc_frag ((Delta (x) 1) nabla z) = (1 (x) nabla) nabla z, with
   the additive maps x' (x) z' |-> Delta x' (x) z' and x' (x) z' |-> x'
   (x) nabla z' on the chains of tensor_product C M *)
let COACTION_COASSOCIATIVE = prove
 (`!X clgb n z.
     valid_simplicial_set X /\ reduced_simplicial_set X /\
     (!x. ~simplicial_member X (&1) x) /\
     clgb = simplicial_coalgebra X (chains X) /\
     z IN group_carrier
            (FST (complex_of (tensor_product (chains X)
               (chains (group_simplicial_set (loop_group X))))) n)
     ==> tensor_assoc_frag
           (frag_extend (\t.
              match t with
                Tnpr (Deg p x') (Deg m z') ->
                  tensor_frag p m
                    (map_frag (coproduct clgb) p (frag_of x'))
                    (frag_of z')
              | _ -> frag_0)
            (coaction_frag clgb z)) =
         frag_extend (\t.
           match t with
             Tnpr (Deg p x') (Deg m z') ->
               tensor_frag p m (frag_of x')
                 (coaction_frag clgb (frag_of z'))
           | _ -> frag_0)
         (coaction_frag clgb z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `valid_coalgebra clgb` ASSUME_TAC THENL
   [ASM_SIMP_TAC[VALID_SIMPLICIAL_COALGEBRA]; ALL_TAC] THEN
  SUBGOAL_THEN `coalgebra_complex clgb = chains X` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SIMPLICIAL_COALGEBRA_COMPLEX]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP VALID_COALGEBRA_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `z IN group_carrier
            (FST (complex_of (tensor_product (chains X)
               (chains (group_simplicial_set (loop_group X))))) n)` THEN
  SPEC_TAC(`z:generator frag`,`z:generator frag`) THEN
  MATCH_MP_TAC TENSOR_GENERATOR_INDUCT THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[COACTION_MAPS_LINEAR; FRAG_EXTEND_0;
      TENSOR_ASSOC_FRAG_LINEAR];
    SIMP_TAC[COACTION_MAPS_LINEAR; FRAG_EXTEND_SUB;
      TENSOR_ASSOC_FRAG_LINEAR];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`r:int`; `q:int`; `x:generator`;
    `y:generator`] THEN
  STRIP_TAC THEN
  (* nabla (x (x) y) = A (Delta x (x) y), and the two sides are the images
     of the two sides of the coassociativity of Delta *)
  REWRITE_TAC[COACTION_TENSOR] THEN
  MP_TAC(SPECL [`clgb:coalgebra`; `r:int`; `q:int`; `y:generator`;
    `map_frag (coproduct clgb) r (frag_of x)`] COACTION_LEFT_SIDE) THEN
  MP_TAC(SPECL [`clgb:coalgebra`; `r:int`; `q:int`; `y:generator`;
    `map_frag (coproduct clgb) r (frag_of x)`] COACTION_RIGHT_SIDE) THEN
  ASM_SIMP_TAC[FRAG_OF_CARRIER] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN AP_TERM_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[FRAG_OF_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* The slants on the carriers (Definition slants: they map the chains of    *)
(* degree n to those of degree n - p, and are additive).                     *)
(* ------------------------------------------------------------------------- *)

(* the integer multiples of a chain of a carrier are in the carrier *)
let CARRIER_FRAG_CMUL = prove
 (`!c n k x. x IN group_carrier (FST (complex_of c) n)
             ==> frag_cmul k x IN group_carrier (FST (complex_of c) n)`,
  REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM] THEN
  MESON_TAC[FRAG_SUPPORT_CMUL; SUBSET_TRANS]);;

(* the chain pair_frag u v of abstract members of dimension n is in the
   carrier of degree n of the chains of the product *)
let PAIR_FRAG_CARRIER = prove
 (`!X Y n u v.
     valid_simplicial_set X /\ valid_simplicial_set Y /\
     abstract_member X n u /\ abstract_member Y n v
     ==> pair_frag u v IN
         group_carrier (FST (complex_of (chains (product_set X Y))) n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[pair_frag] THEN
  MATCH_MP_TAC ABSTRACT_FRAG_CARRIER THEN
  ASM_MESON_TAC[PRODUCT_SIMPLEX_FACE]);;

(* the difference of two chains of a carrier is in the carrier *)
let CARRIER_FRAG_SUB = prove
 (`!c n x y. x IN group_carrier (FST (complex_of c) n) /\
             y IN group_carrier (FST (complex_of c) n)
             ==> frag_sub x y IN group_carrier (FST (complex_of c) n)`,
  MESON_TAC[CARRIER_COMPLEX_OF_CLOSED]);;

(* Definition slants: rho_a on a generator (u,v) of dimension n *)
let PAIR_SLANT_GENERATOR = prove
 (`!X Y p a n u v.
     pair_slant X Y p a n (frag_of (Gmsm (Crpr u v))) =
     (if n < p then frag_0
      else frag_cmul
             (sign_power (p * n) *
              abstract_coefficient a
                (abstract_action X n u (identity_monotone p)))
             (pair_frag
                (abstract_action X n u
                   (list_init ((n - p) + &1) (\k. p + k)))
                (abstract_action Y n v
                   (list_init ((n - p) + &1) (\k. p + k)))))`,
  REWRITE_TAC[pair_slant; FRAG_EXTEND_OF] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN REWRITE_TAC[]);;

(* Definition slants: R_a on a generator u (x) v of degrees r and q *)
let TENSOR_SLANT_GENERATOR = prove
 (`!X p a n r q x y.
     tensor_slant X p a n (frag_of (Tnpr (Deg r (Gmsm x))
       (Deg q (Gmsm y)))) =
     (if r < p then frag_0
      else frag_cmul
             (sign_power (p * n) *
              abstract_coefficient a
                (abstract_action X r (Absm (Dgop []) x)
                   (identity_monotone p)))
             (tensor_pair_frag (r - p) q
                (abstract_action X r (Absm (Dgop []) x)
                   (list_init ((r - p) + &1) (\k. p + k)))
                (Absm (Dgop []) y)))`,
  REWRITE_TAC[tensor_slant; FRAG_EXTEND_OF] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN REWRITE_TAC[]);;

(* Definition slants: the slants are additive *)
let SLANTS_ADDITIVE = prove
 (`(!X Y p a n x y.
      pair_slant X Y p a n (frag_sub x y) =
      frag_sub (pair_slant X Y p a n x) (pair_slant X Y p a n y)) /\
   (!X Y p a n. pair_slant X Y p a n frag_0 = frag_0) /\
   (!X Y p a n k x.
      pair_slant X Y p a n (frag_cmul k x) =
      frag_cmul k (pair_slant X Y p a n x)) /\
   (!X p a n x y.
      tensor_slant X p a n (frag_sub x y) =
      frag_sub (tensor_slant X p a n x) (tensor_slant X p a n y)) /\
   (!X p a n. tensor_slant X p a n frag_0 = frag_0) /\
   (!X p a n k x.
      tensor_slant X p a n (frag_cmul k x) =
      frag_cmul k (tensor_slant X p a n x))`,
  REWRITE_TAC[pair_slant; tensor_slant; FRAG_EXTEND_SUB; FRAG_EXTEND_0;
    FRAG_EXTEND_CMUL]);;

(* Definition slants: rho_a maps the chains of degree n of the product to
   those of degree n - p *)
let PAIR_SLANT_CARRIER = prove
 (`!X Y p a n x.
     valid_simplicial_set X /\ valid_simplicial_set Y /\ &0 <= p /\
     x IN group_carrier (FST (complex_of (chains (product_set X Y))) n)
     ==> pair_slant X Y p a n x IN
         group_carrier (FST (complex_of (chains (product_set X Y)))
           (n - p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `x IN group_carrier (FST (complex_of
    (chains (product_set X Y))) n)` THEN
  SPEC_TAC(`x:generator frag`,`x:generator frag`) THEN
  MATCH_MP_TAC COMPLEX_CARRIER_INDUCT THEN
  REWRITE_TAC[SLANTS_ADDITIVE; CARRIER_COMPLEX_OF_CLOSED] THEN
  CONJ_TAC THENL [ALL_TAC; MESON_TAC[CARRIER_COMPLEX_OF_CLOSED]] THEN
  REWRITE_TAC[CHAINS_MEMBER; PRODUCT_SET_PARTS;
    LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC MP_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `u:abstract_simplex` (X_CHOOSE_THEN
    `v:abstract_simplex` STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[PAIR_SLANT_GENERATOR] THEN
  COND_CASES_TAC THEN REWRITE_TAC[CARRIER_COMPLEX_OF_CLOSED] THEN
  MATCH_MP_TAC CARRIER_FRAG_CMUL THEN
  MP_TAC(SPECL [`n:int`; `p:int`] BACK_FACE_MONOTONE) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  MATCH_MP_TAC PAIR_FRAG_CARRIER THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`X:simplicial_set`; `n:int`; `u:abstract_simplex`;
    `list_init ((n - p) + &1) (\k. p + k)`] ACTION_MEMBER) THEN
  MP_TAC(ISPECL [`Y:simplicial_set`; `n:int`; `v:abstract_simplex`;
    `list_init ((n - p) + &1) (\k. p + k)`] ACTION_MEMBER) THEN
  ASM_REWRITE_TAC[INT_ARITH `((n - p) + &1) - &1 = n - p`] THEN
  MESON_TAC[]);;

(* Definition slants: R_a maps the chains of degree n of the tensor
   product to those of degree n - p *)
let TENSOR_SLANT_CARRIER = prove
 (`!X Y p a n y.
     valid_simplicial_set X /\ &0 <= p /\
     y IN group_carrier (FST (complex_of (tensor_product (chains X)
       (chains Y))) n)
     ==> tensor_slant X p a n y IN
         group_carrier (FST (complex_of (tensor_product (chains X)
           (chains Y))) (n - p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `y IN group_carrier (FST (complex_of (tensor_product
    (chains X) (chains Y))) n)` THEN
  SPEC_TAC(`y:generator frag`,`y:generator frag`) THEN
  MATCH_MP_TAC TENSOR_GENERATOR_INDUCT THEN
  REWRITE_TAC[SLANTS_ADDITIVE; CARRIER_COMPLEX_OF_CLOSED] THEN
  CONJ_TAC THENL [MESON_TAC[CARRIER_COMPLEX_OF_CLOSED]; ALL_TAC] THEN
  REWRITE_TAC[CHAINS_MEMBER] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `x:simplex` STRIP_ASSUME_TAC)
    (X_CHOOSE_THEN `z:simplex` STRIP_ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[TENSOR_FRAG_CLAUSES; TENSOR_SLANT_GENERATOR] THEN
  COND_CASES_TAC THEN REWRITE_TAC[CARRIER_COMPLEX_OF_CLOSED] THEN
  MATCH_MP_TAC CARRIER_FRAG_CMUL THEN
  MP_TAC(SPECL [`p':int`; `p:int`] BACK_FACE_MONOTONE) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `n - p = (p' - p) + q:int` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[tensor_pair_frag] THEN
  MATCH_MP_TAC TENSOR_FRAG_CARRIER THEN CONJ_TAC THEN
  MATCH_MP_TAC ABSTRACT_FRAG_CARRIER THENL
   [MP_TAC(ISPECL [`X:simplicial_set`; `p':int`;
      `Absm (Dgop []) x`;
      `list_init ((p' - p) + &1) (\k. p + k)`] ACTION_MEMBER) THEN
    ASM_REWRITE_TAC[INT_ARITH `((n - p) + &1) - &1 = n - p`] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[GSYM abstract_simplex; ABSTRACT_SIMPLEX_MEMBER];
    ASM_REWRITE_TAC[GSYM abstract_simplex; ABSTRACT_SIMPLEX_MEMBER]]);;

(* ------------------------------------------------------------------------- *)
(* The coaction, its components and the map 1 (x) dl on the carriers.       *)
(* ------------------------------------------------------------------------- *)

(* tensor_assoc_frag maps the carriers of (c1 (x) c2) (x) c3 to those of
   c1 (x) (c2 (x) c3) *)
let TENSOR_ASSOC_CARRIER = prove
 (`!c1 c2 c3 n x.
     x IN group_carrier (FST (complex_of (tensor_product
       (tensor_product c1 c2) c3)) n)
     ==> tensor_assoc_frag x IN
         group_carrier (FST (complex_of (tensor_product c1
           (tensor_product c2 c3))) n)`,
  REPEAT GEN_TAC THEN SPEC_TAC(`x:generator frag`,
    `x:generator frag`) THEN
  MATCH_MP_TAC TENSOR_GENERATOR_INDUCT THEN
  REWRITE_TAC[TENSOR_ASSOC_FRAG_ADDITIVE;
    CARRIER_COMPLEX_OF_CLOSED] THEN
  CONJ_TAC THENL [MESON_TAC[CARRIER_COMPLEX_OF_CLOSED]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP (CONJUNCT1(CONJUNCT2
    TENSOR_PRODUCT_CLAUSES))) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`p1:int`; `q1:int`; `a1:generator`;
    `b1:generator`] THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[TENSOR_PRODUCT_CLAUSES]) THEN
  REWRITE_TAC[TENSOR_FRAG_CLAUSES; tensor_assoc_frag;
    FRAG_EXTEND_OF] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  REWRITE_TAC[FRAG_OF_CARRIER; TENSOR_PRODUCT_CLAUSES] THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

(* Definition slants: the coaction keeps the degree, from the carriers of
   C (x) D to those of C (x) (C (x) D) *)
let COACTION_CARRIER = prove
 (`!clgb d n z.
     valid_coalgebra clgb /\
     z IN group_carrier (FST (complex_of (tensor_product
       (coalgebra_complex clgb) d)) n)
     ==> coaction_frag clgb z IN
         group_carrier (FST (complex_of (tensor_product
           (coalgebra_complex clgb)
           (tensor_product (coalgebra_complex clgb) d))) n)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC MP_TAC) THEN
  DISCH_THEN(fun th -> DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP
    VALID_COALGEBRA_FACTS) THEN MP_TAC th) THEN
  SPEC_TAC(`z:generator frag`,`z:generator frag`) THEN
  MATCH_MP_TAC TENSOR_GENERATOR_INDUCT THEN
  REWRITE_TAC[coaction_frag; FRAG_EXTEND_0; FRAG_EXTEND_SUB;
    CARRIER_COMPLEX_OF_CLOSED] THEN
  REWRITE_TAC[GSYM coaction_frag] THEN
  CONJ_TAC THENL [MESON_TAC[CARRIER_COMPLEX_OF_CLOSED]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM TENSOR_FRAG_CLAUSES; COACTION_TENSOR] THEN
  MATCH_MP_TAC TENSOR_ASSOC_CARRIER THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    concl th = `p + q:int = n`)) THEN
  MATCH_MP_TAC TENSOR_FRAG_CARRIER THEN
  ASM_SIMP_TAC[FRAG_OF_CARRIER]);;

(* Definition slants: the component pi_a of a tensor a' (x) w is w when
   a' = a (of degree p), and 0 otherwise *)
let LEFT_COMPONENT_TENSOR_FRAG = prove
 (`!p a p' k x' w.
     left_component p a (tensor_frag p' k (frag_of x') w) =
     if p' = p /\ x' = a then w else frag_0`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [CONJUNCT2
    TENSOR_FRAG_GENERATORS] THEN
  REWRITE_TAC[left_component; FRAG_EXTEND_FRAG_EXTEND;
    TENSOR_FRAG_CLAUSES; FRAG_EXTEND_OF] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  COND_CASES_TAC THEN REWRITE_TAC[ETA_AX; GSYM FRAG_EXPANSION] THEN
  MATCH_MP_TAC FRAG_EXTEND_EQ_0 THEN REWRITE_TAC[]);;

(* the components commute with multiples *)
let LEFT_COMPONENT_CMUL = prove
 (`!p a k x. left_component p a (frag_cmul k x) =
             frag_cmul k (left_component p a x)`,
  REWRITE_TAC[left_component; FRAG_EXTEND_CMUL]);;

(* the membership of a tensor product depends only on the memberships of
   its factors *)
let TENSOR_PRODUCT_MEMBER_EQ = prove
 (`!c d d'. complex_member d' = complex_member d
            ==> complex_member (tensor_product c d') =
                complex_member (tensor_product c d)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  MAP_EVERY X_GEN_TAC [`n:int`; `g:generator`] THEN
  REWRITE_TAC[tensor_product; LET_DEF; LET_END_DEF; chain_complex;
    complex_member] THEN
  ASM_REWRITE_TAC[]);;

(* the map 1 (x) dl of Corollary browncolinear, x' (x) z' |-> (-1)^|x'|
   x' (x) dl z', on a tensor of generators *)
let ONE_TENSOR_GENERATOR = prove
 (`!dl p m x z.
     frag_extend (\t.
       match t with
         Tnpr (Deg p' x') (Deg m' z') ->
           frag_cmul (sign_power p')
             (tensor_frag p' (m' - &1) (frag_of x')
                (map_frag dl m' (frag_of z')))
       | _ -> frag_0)
       (tensor_frag p m (frag_of x) (frag_of z)) =
     frag_cmul (sign_power p)
       (tensor_frag p (m - &1) (frag_of x) (map_frag dl m
         (frag_of z)))`,
  REWRITE_TAC[TENSOR_FRAG_CLAUSES; FRAG_EXTEND_OF] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN REWRITE_TAC[]);;

(* the proof of Corollary browncolinear: pi_a ((1 (x) dl) y) = (-1)^p dl
   (pi_a y) for a chain y of C (x) D of degree n and a of degree p *)
let LEFT_COMPONENT_ONE_TENSOR = prove
 (`!c d dl n p a y.
     y IN group_carrier (FST (complex_of (tensor_product c d)) n)
     ==> left_component p a
           (frag_extend (\t.
              match t with
                Tnpr (Deg p' x') (Deg m' z') ->
                  frag_cmul (sign_power p')
                    (tensor_frag p' (m' - &1) (frag_of x')
                       (map_frag dl m' (frag_of z')))
              | _ -> frag_0) y) =
         frag_cmul (sign_power p)
           (map_frag dl (n - p) (left_component p a y))`,
  REPEAT GEN_TAC THEN SPEC_TAC(`y:generator frag`,
    `y:generator frag`) THEN
  MATCH_MP_TAC TENSOR_GENERATOR_INDUCT THEN
  REWRITE_TAC[FRAG_EXTEND_0; FRAG_EXTEND_SUB; COACTION_MAPS_LINEAR;
    MAP_FRAG_ADDITIVE] THEN
  CONJ_TAC THENL
   [CONV_TAC FRAG_MODULE;
    CONJ_TAC THENL [REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN
      SUBST1_TAC) THEN CONV_TAC FRAG_MODULE; ALL_TAC]] THEN
  MAP_EVERY X_GEN_TAC [`p':int`; `m:int`; `x:generator`;
    `z:generator`] THEN
  STRIP_TAC THEN
  REWRITE_TAC[ONE_TENSOR_GENERATOR; LEFT_COMPONENT_CMUL;
    LEFT_COMPONENT_TENSOR_FRAG] THEN
  COND_CASES_TAC THEN REWRITE_TAC[MAP_FRAG_ADDITIVE] THENL
   [FIRST_X_ASSUM(CONJUNCTS_THEN SUBST_ALL_TAC) THEN
    SUBGOAL_THEN `n - p:int = m` SUBST1_TAC THENL
     [ASM_ARITH_TAC; REFL_TAC];
    CONV_TAC FRAG_MODULE]);;

(* the map 1 (x) dl lowers the degree by one, for a valid map dl of
   degree -1 on a complex with the members of d *)
let ONE_TENSOR_CARRIER = prove
 (`!c d dl n y.
     valid_map dl /\ map_degree dl = -- &1 /\
     complex_member (map_source dl) = complex_member d /\
     complex_member (map_target dl) = complex_member d /\
     y IN group_carrier (FST (complex_of (tensor_product c d)) n)
     ==> frag_extend (\t.
           match t with
             Tnpr (Deg p' x') (Deg m' z') ->
               frag_cmul (sign_power p')
                 (tensor_frag p' (m' - &1) (frag_of x')
                    (map_frag dl m' (frag_of z')))
           | _ -> frag_0) y IN
         group_carrier (FST (complex_of (tensor_product c d))
           (n - &1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `y IN group_carrier (FST (complex_of
    (tensor_product c d)) n)` THEN
  SPEC_TAC(`y:generator frag`,`y:generator frag`) THEN
  MATCH_MP_TAC TENSOR_GENERATOR_INDUCT THEN
  REWRITE_TAC[FRAG_EXTEND_0; FRAG_EXTEND_SUB;
    CARRIER_COMPLEX_OF_CLOSED] THEN
  CONJ_TAC THENL [MESON_TAC[CARRIER_COMPLEX_OF_CLOSED]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[ONE_TENSOR_GENERATOR] THEN
  MATCH_MP_TAC CARRIER_FRAG_CMUL THEN
  SUBGOAL_THEN `n - &1 = p + (q - &1)` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC TENSOR_FRAG_CARRIER THEN
  ASM_REWRITE_TAC[FRAG_OF_CARRIER] THEN
  MP_TAC(ISPECL [`dl:linear_map`; `q:int`; `frag_of (b:generator)`]
    MAP_FRAG_IN_CARRIER) THEN
  ASM_REWRITE_TAC[CARRIER_COMPLEX_OF; FRAG_SUPPORT_OF; SING_SUBSET;
    IN_ELIM_THM; INT_ARITH `q + -- &1 = q - &1`]);;

(* Theorem tensor (b): for a complex d' with the members of d and the
   differential D + dl on the carriers of d, the differential of
   c (x) d' is that of c (x) d plus 1 (x) dl *)
let TENSOR_PERTURBED_DIFFERENTIAL = prove
 (`!c d d' dl n y.
     valid_complex c /\ valid_complex d /\ valid_complex d' /\
     complex_member d' = complex_member d /\
     (!m z. z IN group_carrier (FST (complex_of d) m)
            ==> SND (complex_of d') m z =
                frag_add (SND (complex_of d) m z) (map_frag dl m z)) /\
     y IN group_carrier (FST (complex_of (tensor_product c d)) n)
     ==> SND (complex_of (tensor_product c d')) n y =
         frag_add (SND (complex_of (tensor_product c d)) n y)
           (frag_extend (\t.
              match t with
                Tnpr (Deg p' x') (Deg m' z') ->
                  frag_cmul (sign_power p')
                    (tensor_frag p' (m' - &1) (frag_of x')
                       (map_frag dl m' (frag_of z')))
              | _ -> frag_0) y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `y IN group_carrier (FST (complex_of
    (tensor_product c d)) n)` THEN
  SPEC_TAC(`y:generator frag`,`y:generator frag`) THEN
  MATCH_MP_TAC TENSOR_GENERATOR_INDUCT THEN
  REWRITE_TAC[FRAG_EXTEND_0; FRAG_EXTEND_SUB;
    COMPLEX_DIFFERENTIAL_ADDITIVE] THEN
  CONJ_TAC THENL
   [CONV_TAC FRAG_MODULE;
    CONJ_TAC THENL [REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN
      SUBST1_TAC) THEN CONV_TAC FRAG_MODULE; ALL_TAC]] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[ONE_TENSOR_GENERATOR] THEN
  SUBGOAL_THEN `frag_of (a:generator) IN group_carrier (FST (complex_of
    c) p) /\ frag_of (b:generator) IN group_carrier (FST (complex_of
    d) q) /\ frag_of (b:generator) IN group_carrier (FST (complex_of
    d') q)` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FRAG_OF_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`c:chain_complex`; `d:chain_complex`; `n:int`; `p:int`;
    `q:int`; `frag_of (a:generator)`; `frag_of (b:generator)`]
    TENSOR_DIFFERENTIAL_AT) THEN
  MP_TAC(ISPECL [`c:chain_complex`; `d':chain_complex`;
    `n:int`; `p:int`;
    `q:int`; `frag_of (a:generator)`; `frag_of (b:generator)`]
    TENSOR_DIFFERENTIAL_AT) THEN
  ASM_SIMP_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  REWRITE_TAC[TENSOR_FRAG_CLAUSES] THEN CONV_TAC FRAG_MODULE);;

(* two chains are equal when their difference is 0 *)
let FRAG_SUB_EQ_ZERO = prove
 (`!x y:A frag. frag_sub x y = frag_0 <=> x = y`,
  REWRITE_TAC[FRAG_EQ; DEST_FRAG_SUB; DEST_FRAG_0; FUN_EQ_THM;
    INT_SUB_0]);;

(* a valid map whose source and target have the members of c and d
   maps the carriers of c to those of d, shifted by its degree *)
let MAP_FRAG_CARRIER_MEMBERS = prove
 (`!m c d n x.
     valid_map m /\ complex_member (map_source m) = complex_member c /\
     complex_member (map_target m) = complex_member d /\
     x IN group_carrier (FST (complex_of c) n)
     ==> map_frag m n x IN
         group_carrier (FST (complex_of d) (n + map_degree m))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`m:linear_map`; `n:int`; `x:generator frag`]
    MAP_FRAG_IN_CARRIER) THEN
  ASM_REWRITE_TAC[CARRIER_COMPLEX_OF] THEN
  ASM_MESON_TAC[CARRIER_COMPLEX_OF]);;

(* ------------------------------------------------------------------------- *)
(* Lemma "The slants commute with the Eilenberg-Zilber maps".                *)
(* ------------------------------------------------------------------------- *)

(* Definition slants: the slants are additive, so they go through sums
   written with ITLIST *)
let SLANTS_ITLIST = prove
 (`(!X Y p a n (g:A->generator frag) l.
      pair_slant X Y p a n (ITLIST (\i c. frag_add (g i) c) l frag_0) =
      ITLIST (\i c. frag_add (pair_slant X Y p a n (g i)) c)
        l frag_0) /\
   (!X p a n (g:A->generator frag) l.
      tensor_slant X p a n (ITLIST (\i c. frag_add (g i) c) l frag_0) =
      ITLIST (\i c. frag_add (tensor_slant X p a n (g i)) c) l
        frag_0)`,
  REWRITE_TAC[pair_slant; tensor_slant; FRAG_EXTEND_ITLIST_SUM]);;

(* the proof of Lemma slants, f: R_a AW (u,v) is the sum over r of R_a
   of the tensor of the front r-face and the back (n - r)-face; for r >=
   p this is (-1)^(pn) c_a(u . phi_(n,p)) times the tensor of u on the
   vertices p, ..., r and v on r, ..., n *)
let SLANT_AW_TERM = prove
 (`!X p a n r u v.
     valid_simplicial_set X /\ reduced_simplicial_set X /\
     (!x. ~simplicial_member X (&1) x) /\
     complex_member (chains X) p a /\
     abstract_member X n u /\
     abstract_member (group_simplicial_set (loop_group X)) n v /\
     &0 <= r /\ r <= n
     ==> tensor_slant X p a n
           (tensor_pair_frag r (n - r)
              (abstract_action X n u (identity_monotone r))
              (abstract_action (group_simplicial_set (loop_group X)) n v
                 (list_init ((n - r) + &1) (\k. r + k)))) =
         (if r < p then frag_0
          else frag_cmul
                 (sign_power (p * n) *
                  abstract_coefficient a
                    (abstract_action X n u (identity_monotone p)))
                 (tensor_pair_frag (r - p) (n - r)
                    (abstract_action X n u
                       (list_init ((r - p) + &1) (\k. p + k)))
                    (abstract_action (group_simplicial_set
                      (loop_group X))
                       n v (list_init ((n - r) + &1) (\k. r + k)))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `X:simplicial_set` LOOP_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `G = group_simplicial_set (loop_group X)` THEN
  SUBGOAL_THEN `&0 <= p` ASSUME_TAC THENL
   [ASM_MESON_TAC[CHAINS_MEMBER_NONNEG]; ALL_TAC] THEN
  MP_TAC(SPECL [`n:int`; `r:int`] IDENTITY_MONOTONE_FACTS) THEN
  MP_TAC(SPECL [`n:int`; `r:int`] BACK_FACE_MONOTONE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`X:simplicial_set`; `n:int`; `u:abstract_simplex`;
    `identity_monotone r`] ACTION_MEMBER) THEN
  MP_TAC(ISPECL [`G:simplicial_set`; `n:int`; `v:abstract_simplex`;
    `list_init ((n - r) + &1) (\k. r + k)`] ACTION_MEMBER) THEN
  ASM_REWRITE_TAC[INT_ARITH `(r + &1) - &1 = r`;
    INT_ARITH `((n - r) + &1) - &1 = n - r`] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`X:simplicial_set`; `p:int`; `a:generator`]
    SLANT_FORMULAS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`r:int`; `n - r:int`;
    `abstract_action X n u (identity_monotone r)`;
    `abstract_action G n v (list_init ((n - r) + &1) (\k. r + k))`] o
    CONJUNCT2) THEN
  ASM_REWRITE_TAC[INT_ARITH `r + (n - r) = n:int`] THEN
  DISCH_THEN SUBST1_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
  (* u . phi_(n,r) . phi_(r,p) = u . phi_(n,p), and u . phi_(n,r) .
     psi_(r,p) is u on the vertices p, ..., r *)
  MP_TAC(SPECL [`r:int`; `p:int`] IDENTITY_MONOTONE_FACTS) THEN
  MP_TAC(SPECL [`r:int`; `p:int`] BACK_FACE_MONOTONE) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(ISPECL [`X:simplicial_set`; `n:int`; `u:abstract_simplex`;
    `identity_monotone r`; `identity_monotone p`] ACTION_COMPOSE) THEN
  MP_TAC(ISPECL [`X:simplicial_set`; `n:int`; `u:abstract_simplex`;
    `identity_monotone r`; `list_init ((r - p) + &1) (\k. p + k)`]
    ACTION_COMPOSE) THEN
  ASM_REWRITE_TAC[INT_ARITH `(r + &1) - &1 = r`] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  REWRITE_TAC[identity_monotone] THEN
  REPEAT LIST_INIT_COMPOSE_TAC THEN REWRITE_TAC[]);;

(* Lemma slants, f, on the chain of a pair (u,v) of abstract members of
   dimension n: f rho_a = R_a f, with f = alexander_whitney (Lemma
   terzoops (c)); the terms r >= p of R_a AW_n are those of AW_(n-p) *)
let SLANT_ALEXANDER_WHITNEY = prove
 (`!X p a n u v.
     valid_simplicial_set X /\ reduced_simplicial_set X /\
     (!x. ~simplicial_member X (&1) x) /\
     complex_member (chains X) p a /\
     abstract_member X n u /\
     abstract_member (group_simplicial_set (loop_group X)) n v
     ==> map_frag (alexander_whitney X
                     (group_simplicial_set (loop_group X))
                     (chains (product_set X
                        (group_simplicial_set (loop_group X))))
                     (tensor_product (chains X)
                        (chains (group_simplicial_set (loop_group X)))))
           (n - p)
           (pair_slant X (group_simplicial_set (loop_group X)) p a n
              (pair_frag u v)) =
         tensor_slant X p a n
           (map_frag (alexander_whitney X
                        (group_simplicial_set (loop_group X))
                        (chains (product_set X
                           (group_simplicial_set (loop_group X))))
                        (tensor_product (chains X)
                           (chains (group_simplicial_set
                              (loop_group X)))))
              n (pair_frag u v))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `X:simplicial_set` LOOP_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= p /\ &0 <= n` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[CHAINS_MEMBER_NONNEG; ABSTRACT_MEMBER_DIMENSION];
    ALL_TAC] THEN
  MP_TAC(SPECL [`X:simplicial_set`; `p:int`; `a:generator`]
    SLANT_FORMULAS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`n:int`; `u:abstract_simplex`;
    `v:abstract_simplex`] o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[ALEXANDER_WHITNEY_EVAL] THEN
  ABBREV_TAC `G = group_simplicial_set (loop_group X)` THEN
  (* R_a AW_n (u,v) as a sum over r of the terms of SLANT_AW_TERM *)
  REWRITE_TAC[tensor_eval; aw_operator; FRAG_EXTEND_ITLIST_SUM;
    FRAG_EXTEND_OF; SLANTS_ITLIST] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  REWRITE_TAC[ITLIST_FRAG_INTERVAL] THEN
  W(fun (_,w) -> MP_TAC(ISPECL [`{r:int | &0 <= r /\ r <= n}`;
    rand(rand w)] FRAG_SUM_EQ)) THEN
  DISCH_THEN(MP_TAC o SPEC `\r. if r < p then frag_0
          else frag_cmul
                 (sign_power (p * n) *
                  abstract_coefficient a
                    (abstract_action X n u (identity_monotone p)))
                 (tensor_pair_frag (r - p) (n - r)
                    (abstract_action X n u
                       (list_init ((r - p) + &1) (\k. p + k)))
                    (abstract_action G n v
                       (list_init ((n - r) + &1) (\k. r + k))))`) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `r:int` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`n:int`; `r:int`] IDENTITY_MONOTONE_FACTS) THEN
    MP_TAC(SPECL [`n:int`; `r:int`] BACK_FACE_MONOTONE) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[INT_ARITH `(r + &1) - &1 = r`;
      INT_ARITH `((n - r) + &1) - &1 = n - r`] THEN
    EXPAND_TAC "G" THEN MATCH_MP_TAC SLANT_AW_TERM THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  COND_CASES_TAC THENL
   [REWRITE_TAC[MAP_FRAG_ADDITIVE] THEN CONV_TAC SYM_CONV THEN
    W(fun (_,w) -> MP_TAC(ISPECL [`{r:int | &0 <= r /\ r <= n}`;
      rand(lhand w); `\r:int. frag_0:generator frag`] FRAG_SUM_EQ)) THEN
    REWRITE_TAC[FRAG_SUM_ZERO; IN_ELIM_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN REPEAT STRIP_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  (* n >= p: the terms r < p vanish, and r = p + r' *)
  SUBGOAL_THEN
   `!f:int->generator frag.
      iterate frag_add {i | &0 <= i /\ i <= n} f =
      frag_add (iterate frag_add {i | &0 <= i /\ i <= p - &1} f)
        (iterate frag_add {i | p <= i /\ i <= n} f)`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`&0`; `n:int`; `p - &1`; `f:int->generator frag`]
      FRAG_SUM_SPLIT) THEN
    REWRITE_TAC[INT_ARITH `p - &1 + &1 = p`] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  W(fun (_,w) -> MP_TAC(ISPECL [`{r:int | &0 <= r /\ r <= p - &1}`;
    rand(lhand(rand w)); `\r:int. frag_0:generator frag`] FRAG_SUM_EQ))
  THEN
  REWRITE_TAC[FRAG_SUM_ZERO; IN_ELIM_THM] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    ASM_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  ONCE_REWRITE_TAC[ISPECL [`p:int`; `n:int`;
    `p:int`] FRAG_SUM_SHIFT] THEN
  REWRITE_TAC[INT_SUB_REFL;
    FRAG_MODULE `frag_add frag_0 x = x:generator frag`] THEN
  (* f rho_a (u,v) = (-1)^(pn) c_a(u . phi_(n,p)) AW_(n-p) (u',v'), with
     u' and v' u and v on the vertices p, ..., n *)
  MP_TAC(SPECL [`n:int`; `p:int`] BACK_FACE_MONOTONE) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(ISPECL [`X:simplicial_set`; `n:int`; `u:abstract_simplex`;
    `list_init ((n - p) + &1) (\k. p + k)`] ACTION_MEMBER) THEN
  MP_TAC(ISPECL [`G:simplicial_set`; `n:int`; `v:abstract_simplex`;
    `list_init ((n - p) + &1) (\k. p + k)`] ACTION_MEMBER) THEN
  ASM_REWRITE_TAC[INT_ARITH `((n - p) + &1) - &1 = n - p`] THEN
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[MAP_FRAG_FRAG_EXTEND] THEN
  EXPAND_TAC "G" THEN ASM_SIMP_TAC[ALEXANDER_WHITNEY_EVAL] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[tensor_eval; aw_operator; FRAG_EXTEND_ITLIST_SUM;
    FRAG_EXTEND_OF] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  REWRITE_TAC[ITLIST_FRAG_INTERVAL; GSYM(el 3 (CONJUNCTS
    FRAG_SUM_LINEAR))] THEN
  MATCH_MP_TAC FRAG_SUM_EQ THEN X_GEN_TAC `r:int` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN BETA_TAC THEN
  ASM_REWRITE_TAC[INT_ARITH `r + p < p
    <=> r < &0`; GSYM INT_NOT_LE] THEN
  AP_TERM_TAC THEN
  MP_TAC(SPECL [`n - p:int`; `r:int`] IDENTITY_MONOTONE_FACTS) THEN
  MP_TAC(SPECL [`n - p:int`; `r:int`] BACK_FACE_MONOTONE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[INT_ARITH `(r + &1) - &1 = r`;
    INT_ARITH `((n - p) - r + &1) - &1 = (n - p) - r`] THEN
  MP_TAC(ISPECL [`X:simplicial_set`; `n:int`; `u:abstract_simplex`;
    `list_init ((n - p) + &1) (\k. p + k)`; `identity_monotone r`]
    ACTION_COMPOSE) THEN
  MP_TAC(ISPECL [`G:simplicial_set`; `n:int`; `v:abstract_simplex`;
    `list_init ((n - p) + &1) (\k. p + k)`;
    `list_init (((n - p) - r) + &1) (\k. r + k)`] ACTION_COMPOSE) THEN
  ASM_REWRITE_TAC[INT_ARITH `((n - p) + &1) - &1 = n - p`] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  REWRITE_TAC[identity_monotone] THEN
  REPEAT LIST_INIT_COMPOSE_TAC THEN REWRITE_TAC[] THEN
  REWRITE_TAC[INT_ARITH `(r + p) - p = r`;
    INT_ARITH `n - (r + p) = (n - p) - r`] THEN
  BINOP_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC LIST_INIT_EQ_GEN THEN
  REWRITE_TAC[] THEN INT_ARITH_TAC);;

(* sigma^0_q o the derivative of a list with values in [0, q] puts a 0
   in front of it *)
let DEGENERACY_ZERO_DERIVATIVE_BOUNDED = prove
 (`!q l. &0 <= q /\ ALL (\i. &0 <= i /\ i <= q) l
         ==> compose_monotone (degeneracy_monotone q (&0))
               (derivative_monotone l) = CONS (&0) l`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[compose_monotone; derivative_monotone; MAP; CONS_11] THEN
  MP_TAC(ISPECL [`q + &2`; `\k:int. if k <= &0 then k else k - &1`]
    LIST_INIT_PROPERTIES) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  REWRITE_TAC[degeneracy_monotone] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `&0`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[INT_LE_REFL]];
    ALL_TAC] THEN
  UNDISCH_TAC `ALL (\i. &0 <= i /\ i <= q) l` THEN
  SPEC_TAC(`l:int list`,`l:int list`) THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[MAP; ALL; CONS_11] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `h + &1`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_ARITH_TAC);;

(* a repeat of a list survives a derivative, one position later *)
let REPEATS_DERIVATIVE = prove
 (`!l t. repeats_at l t ==> repeats_at (derivative_monotone l) (SUC t)`,
  REWRITE_TAC[repeats_at; derivative_monotone; LENGTH; LENGTH_MAP;
    LT_SUC] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[prove(`!n (h:int) t. EL (SUC n) (CONS h t) = EL n t`,
    REWRITE_TAC[EL; TL])] THEN
  ASM_SIMP_TAC[EL_MAP; ARITH_RULE `SUC t < n ==> t < n`]);;

(* the operator 0 has every type *)
let OPERATOR_TYPE_ZERO = prove
 (`!k1 k2 m1 m2. operator_type k1 k2 m1 m2 frag_0`,
  REWRITE_TAC[operator_type; FRAG_SUPPORT_0; NOT_IN_EMPTY]);;

(* the step of equation shufflefront, bp-m8.tex: A . theta' replaces a
   pair (mu^(N), 0^N @ nu) by (mu^(N+1), 0^(N+1) @ nu); mu^(N) is the
   N-th derivative ITER N derivative_monotone mu *)
let SHUFFLE_FRONT_STEP = prove
 (`!N r q.
     &(SUC N) <= r /\ &0 <= q
     ==> operator_then
           (frag_of (identity_monotone r, degeneracy_monotone q (&0)))
           (\a b. operator_derivative
              (frag_extend (\x. frag_of
                 (ITER N derivative_monotone (FST x),
                  APPEND (list_init (&N) (\t. &0)) (SND x)))
                (shuffle_family (r - &(SUC N)) q))) =
         frag_extend (\x. frag_of
             (ITER (SUC N) derivative_monotone (FST x),
              APPEND (list_init (&(SUC N)) (\t. &0)) (SND x)))
           (shuffle_family (r - &(SUC N)) q)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[OPERATOR_THEN_OF; OPERATOR_DERIVATIVE_ALT;
    FRAG_EXTEND_FRAG_EXTEND; FRAG_EXTEND_OF] THEN
  MATCH_MP_TAC FRAG_EXTEND_EQ THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`mu:int list`; `nu:int list`] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`r - &(SUC N)`; `q:int`; `mu:int list`; `nu:int list`]
    SHUFFLE_FAMILY_SUPPORT) THEN
  ASM_REWRITE_TAC[shuffle_pair] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  AP_TERM_TAC THEN REWRITE_TAC[PAIR_EQ; ITER] THEN CONJ_TAC THENL
   [MATCH_MP_TAC IDENTITY_COMPOSE_MONOTONE THEN
    MP_TAC(SPECL [`SUC N`; `r - &(SUC N)`; `mu:int list`]
      ITER_DERIVATIVE_MONOTONE) THEN
    ASM_REWRITE_TAC[ITER; INT_SUB_ADD] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`q:int`; `APPEND (list_init (&N) (\t:int. &0))
    (nu:int list)`] DEGENERACY_ZERO_DERIVATIVE_BOUNDED) THEN
  ANTS_TAC THENL
   [SUBGOAL_THEN `!x. MEM x nu ==> &0 <= x /\ x <= q`
      (LABEL_TAC "B") THENL
     [UNDISCH_TAC `monotone_list q nu` THEN
      REWRITE_TAC[monotone_list; GSYM ALL_MEM] THEN MESON_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[GSYM ALL_MEM; MEM_APPEND; LIST_INIT_PROPERTIES] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[INT_LE_REFL];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN
  SIMP_TAC[LIST_INIT_HEAD; INT_POS; APPEND]);;

(* equation shufflefront, bp-m8.tex: for N <= r and q >= 0, E_(r,q) is
   the sum of the c (mu^(N), 0^N @ nu) over the terms c (mu,nu) of
   E_(r-N,q), and a rest R of the type of E_(r,q) whose first lists
   repeat at a position below N; by induction on N, with the recursion
   of Definition ezops *)
let SHUFFLE_FRONT = prove
 (`!N r q.
     &N <= r /\ &0 <= q
     ==> ?R. shuffle_family r q =
             frag_add
               (frag_extend (\x. frag_of
                  (ITER N derivative_monotone (FST x),
                   APPEND (list_init (&N) (\t. &0)) (SND x)))
                  (shuffle_family (r - &N) q))
               R /\
             operator_type (r + q) (r + q) r q R /\
             (!alpha beta.
                (alpha,beta) IN frag_support R
                ==> ?t. t < N /\ repeats_at alpha t)`,
  INDUCT_TAC THENL
   [REPEAT STRIP_TAC THEN
     EXISTS_TAC `frag_0:(int list#int list)frag` THEN
    REWRITE_TAC[OPERATOR_TYPE_ZERO; FRAG_SUPPORT_0; NOT_IN_EMPTY;
      INT_SUB_RZERO;
      FRAG_MODULE `frag_add x frag_0 = x:(int list#int list)frag`] THEN
    REWRITE_TAC[list_init; INT_LT_REFL; NUM_OF_INT_OF_NUM;
      list_init_num;
      APPEND; ITER; PAIR; ETA_AX] THEN
    REWRITE_TAC[GSYM FRAG_EXPANSION];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= r /\ &N <= r - &1` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `&(SUC N) <= r` THEN
    REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`r - &1`; `q:int`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `R:(int list#int list)frag`
    STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`r:int`; `q:int`] SHUFFLE_FAMILY_RECURSION) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (is_eq o concl)) THEN
  REWRITE_TAC[INT_ARITH `(r - &1) - &N = r - (&N + &1)`;
    GSYM INT_OF_NUM_SUC] THEN
  EXISTS_TAC
   `frag_add
      (operator_then
         (frag_of (identity_monotone r, degeneracy_monotone q (&0)))
         (\a b. operator_derivative R))
      (frag_cmul (sign_power r)
         (operator_then
            (frag_of (degeneracy_monotone r (&0), identity_monotone q))
            (\a b. operator_derivative (shuffle_family r
              (q - &1)))))` THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[OPERATOR_CALCULUS_LINEAR] THEN
    MP_TAC(SPECL [`N:num`; `r:int`; `q:int`] SHUFFLE_FRONT_STEP) THEN
    REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    CONV_TAC FRAG_MODULE;
    MATCH_MP_TAC OPERATOR_TYPE_ADD THEN CONJ_TAC THENL
     [MATCH_MP_TAC OPERATOR_TYPE_THEN THEN
      MAP_EVERY EXISTS_TAC [`r:int`; `q + &1`] THEN CONJ_TAC THENL
       [MATCH_MP_TAC OPERATOR_TYPE_PAIR THEN
        ASM_SIMP_TAC[ELEMENTARY_MONOTONE_LISTS; INT_LE_REFL;
          INT_ARITH `&1 <= r ==> &0 <= r`] THEN INT_ARITH_TAC;
        FIRST_X_ASSUM(MP_TAC o MATCH_MP OPERATOR_TYPE_DERIVATIVE o
          check (can (find_term ((=) `operator_type`)) o concl)) THEN
        REWRITE_TAC[INT_ARITH `((r - &1) + q) + &1 = r + q`;
          INT_ARITH `(r - &1) + &1 = r`]];
      MATCH_MP_TAC OPERATOR_TYPE_CMUL THEN
      MATCH_MP_TAC OPERATOR_TYPE_THEN THEN
      MAP_EVERY EXISTS_TAC [`r + &1`; `q:int`] THEN CONJ_TAC THENL
       [MATCH_MP_TAC OPERATOR_TYPE_PAIR THEN
        ASM_SIMP_TAC[ELEMENTARY_MONOTONE_LISTS; INT_LE_REFL;
          INT_ARITH `&1 <= r ==> &0 <= r`] THEN INT_ARITH_TAC;
        ALL_TAC] THEN
      ASM_CASES_TAC `q = &0` THENL
       [ASM_SIMP_TAC[SHUFFLE_FAMILY_NEGATIVE; INT_ARITH `&0 - &1 < &0`;
          OPERATOR_CALCULUS_LINEAR; OPERATOR_TYPE_ZERO];
        ALL_TAC] THEN
      MP_TAC(SPECL [`r:int`; `q - &1`] SHUFFLE_FAMILY_TYPE) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o MATCH_MP OPERATOR_TYPE_DERIVATIVE) THEN
      REWRITE_TAC[INT_ARITH `(r + (q - &1)) + &1 = r + q`;
        INT_ARITH `(q - &1) + &1 = q`]];
    ALL_TAC] THEN
  (* the repeats: below N + 1 after A, at 0 after B *)
  MAP_EVERY X_GEN_TAC [`alpha:int list`; `beta:int list`] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[SUBSET]
    FRAG_SUPPORT_ADD)) THEN
  REWRITE_TAC[IN_UNION] THEN STRIP_TAC THEN
  TRY(FIRST_X_ASSUM(ASSUME_TAC o MATCH_MP (REWRITE_RULE[SUBSET]
    FRAG_SUPPORT_CMUL))) THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP SUPPORT_OPERATOR_THEN) THEN
  REWRITE_TAC[FRAG_SUPPORT_OF; IN_SING; PAIR_EQ;
    LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a1:int list`; `b1:int list`; `phi1:int list`;
    `phi2:int list`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC
    ASSUME_TAC) (CONJUNCTS_THEN2 MP_TAC (CONJUNCTS_THEN2 SUBST1_TAC
    (K ALL_TAC)))) THEN
  DISCH_THEN(MP_TAC o MATCH_MP SUPPORT_OPERATOR_DERIVATIVE) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`mu:int list`; `nu:int list`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 SUBST1_TAC
    (K ALL_TAC))) THENL
   [FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME
      `(mu,nu) IN frag_support (R:(int list#int list)frag)`) o
      check (fun th -> is_forall (concl th))) THEN
    STRIP_TAC THEN EXISTS_TAC `SUC t` THEN ASM_REWRITE_TAC[LT_SUC] THEN
    MATCH_MP_TAC(CONJUNCT1 REPEATS_AT_COMPOSE) THEN
      MATCH_MP_TAC REPEATS_DERIVATIVE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `q = &0` THENL
   [UNDISCH_TAC `(mu,nu) IN frag_support
      (shuffle_family r (q - &1))` THEN
    ASM_SIMP_TAC[SHUFFLE_FAMILY_NEGATIVE; INT_ARITH `&0 - &1 < &0`;
      FRAG_SUPPORT_0; NOT_IN_EMPTY];
    ALL_TAC] THEN
  MP_TAC(SPECL [`r:int`; `q - &1`; `mu:int list`;
    `nu:int list`] SHUFFLE_FAMILY_SUPPORT) THEN
  ASM_REWRITE_TAC[shuffle_pair] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    lhs(concl th) = `a1:int list`)) THEN
  EXISTS_TAC `0` THEN REWRITE_TAC[LT_0] THEN
  MP_TAC(SPECL [`r:int`; `mu:int list`]
    DEGENERACY_ZERO_DERIVATIVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`r:int`; `mu:int list`] SURJECTIVE_HEAD_ZERO) THEN
  ASM_REWRITE_TAC[EL] THEN DISCH_TAC THEN
  REWRITE_TAC[repeats_at; LENGTH; EL; HD; TL; ONE] THEN
  ASM_REWRITE_TAC[GSYM ONE] THEN
  UNDISCH_TAC `monotone_list r mu` THEN
  REWRITE_TAC[monotone_list; GSYM LENGTH_EQ_NIL] THEN ARITH_TAC);;

(* a monotone list into [r] with more than r + 1 elements repeats *)
let MONOTONE_LONG_REPEATS = prove
 (`!r l. monotone_list r l /\ r + &1 < list_length l
         ==> ?t. repeats_at l t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MONOTONE_LIST_EL; list_length] THEN
  STRIP_TAC THEN REWRITE_TAC[repeats_at] THEN
  REFUTE_THEN(ASSUME_TAC o REWRITE_RULE[NOT_EXISTS_THM;
    DE_MORGAN_THM]) THEN
  SUBGOAL_THEN `!i. i < LENGTH (l:int list)
    ==> &i <= EL i l` MP_TAC THENL
   [INDUCT_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `SUC i`]) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN
    ASM_REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `LENGTH (l:int list) - 1`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `LENGTH (l:int
    list) - 1` o check (fun th ->
    can (find_term ((=) `&0 <= EL i (l:int list)`)) (concl th))) THEN
  SUBGOAL_THEN `~(LENGTH (l:int list) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[LENGTH_EQ_NIL]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB; ARITH_RULE `~(n = 0) ==> n - 1 < n`;
    ARITH_RULE `~(n = 0) ==> 1 <= n`] THEN
  ASM_ARITH_TAC);;

(* Lemma action (e): c_a(u . mu) = 0 when mu repeats *)
let COEFFICIENT_REPEATS = prove
 (`!X a m u l t.
     valid_simplicial_set X /\ abstract_member X m u /\
     monotone_list m l /\ repeats_at l t
     ==> abstract_coefficient a (abstract_action X m u l) = &0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`X:simplicial_set`; `m:int`; `u:abstract_simplex`;
    `l:int list`; `t:num`] ACTION_REPEATS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[abstract_coefficient; ABSTRACT_FRAG_DEGENERATE_ONCE;
    DEST_FRAG_0]);;

(* Lemma action (e), for the front of a list: c_a(u . (alpha o
   phi_(n,N))) = 0 when alpha repeats at a position below N *)
let COEFFICIENT_FRONT_REPEATS = prove
 (`!X a m u alpha n N t.
     valid_simplicial_set X /\ abstract_member X m u /\
     monotone_list m alpha /\ list_length alpha = n + &1 /\ &N <= n /\
     t < N /\ repeats_at alpha t
     ==> abstract_coefficient a
           (abstract_action X m u
              (compose_monotone alpha (identity_monotone (&N)))) = &0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:int`; `&N:int`] IDENTITY_MONOTONE_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[INT_POS]; STRIP_TAC] THEN
  MATCH_MP_TAC COEFFICIENT_REPEATS THEN EXISTS_TAC `t:num` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MONOTONE_LIST_COMPOSE THEN
    ASM_REWRITE_TAC[INT_ARITH `(n + &1) - &1 = n`];
    ALL_TAC] THEN
  MATCH_MP_TAC(CONJUNCT2 REPEATS_AT_COMPOSE) THEN
  REWRITE_TAC[identity_monotone; list_length] THEN
  MP_TAC(ISPECL [`&N + &1`; `\k:int. k`] LIST_INIT_PROPERTIES) THEN
  REWRITE_TAC[list_length; INT_ARITH `&0 <= &N + &1`] THEN
  REWRITE_TAC[INT_OF_NUM_ADD; INT_OF_NUM_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC (MP_TAC o CONJUNCT1)) THEN
  DISCH_THEN(fun th -> MP_TAC(SPEC `&t:int` th) THEN
    MP_TAC(SPEC `&(SUC t):int` th)) THEN
  REWRITE_TAC[list_nth; NUM_OF_INT_OF_NUM; INT_OF_NUM_LT;
    INT_OF_NUM_LE; LE_0] THEN
  ASM_SIMP_TAC[ARITH_RULE `t < N ==> SUC t < N + 1 /\ t < N + 1`] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  ASM_REWRITE_TAC[INT_POS; GSYM INT_OF_NUM_SUC; NUM_OF_INT_OF_NUM]);;

(* phi_(n+N,N) after the N-th derivative of a list mu with mu(0) = 0:
   mu^(N) o [0, ..., N] = [0, ..., N] *)
let ITER_DERIVATIVE_FRONT = prove
 (`!N n mu.
     monotone_list n mu /\ EL 0 mu = &0
     ==> compose_monotone (ITER N derivative_monotone mu)
           (identity_monotone (&N)) =
         identity_monotone (&N)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `compose_monotone mu (identity_monotone (&0)) =
                identity_monotone (&0)` ASSUME_TAC THENL
   [REWRITE_TAC[identity_monotone; COMPOSE_WITH_LIST_INIT] THEN
    MATCH_MP_TAC LIST_INIT_EQ THEN REWRITE_TAC[INT_ADD_LID] THEN
    X_GEN_TAC `k:int` THEN STRIP_TAC THEN
    SUBGOAL_THEN `k = &0` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[list_nth; NUM_OF_INT_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!N. compose_monotone (ITER N derivative_monotone mu)
          (identity_monotone (&N)) =
        ITER N derivative_monotone
          (compose_monotone mu (identity_monotone (&0)))`
  (fun th -> ASM_REWRITE_TAC[th; ITER_DERIVATIVE_IDENTITY]) THEN
  INDUCT_TAC THEN REWRITE_TAC[ITER] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN
  MP_TAC(SPECL [`N:num`; `n:int`; `mu:int list`]
    ITER_DERIVATIVE_MONOTONE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`n:int`; `mu:int list`] MONOTONE_LIST_INT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[DERIVATIVE_FRONT_COMPOSE; INT_POS;
    INT_ARITH `&1 <= l ==> m < l + m:int`]);;

(* psi_(n+N,N) after the N-th derivative: mu^(N) o [N, ..., N + m - 1] is
   mu o [0, ..., m - 1] raised by N *)
let ITER_DERIVATIVE_BACK = prove
 (`!N n mu m.
     monotone_list n mu /\ &0 <= m /\ m <= list_length mu
     ==> compose_monotone (ITER N derivative_monotone mu)
           (list_init m (\k. &N + k)) =
         MAP (\x. x + &N) (compose_monotone mu (list_init m (\k. k)))`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN STRIP_TAC THEN
  SPEC_TAC(`N:num`,`N:num`) THEN
  INDUCT_TAC THEN REWRITE_TAC[ITER; INT_ADD_LID; INT_ADD_RID;
    MAP_ID] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN
  MP_TAC(SPECL [`N:num`; `n:int`; `mu:int list`]
    ITER_DERIVATIVE_MONOTONE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`ITER N derivative_monotone mu`; `m:int`; `&N:int`]
    DERIVATIVE_BACK_COMPOSE) THEN
  ASM_REWRITE_TAC[INT_POS] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[GSYM MAP_o; o_DEF; INT_ADD_ASSOC]);;

(* the back of a list l1 @ l2: (l1 @ l2) o [|l1|, ..., |l1| + m - 1] is
   l2 o [0, ..., m - 1] *)
let COMPOSE_APPEND_BACK = prove
 (`!(l1:int list) l2 m.
     &0 <= m /\ m <= list_length l2
     ==> compose_monotone (APPEND l1 l2)
           (list_init m (\k. list_length l1 + k)) =
         compose_monotone l2 (list_init m (\k. k))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[COMPOSE_WITH_LIST_INIT] THEN
  MATCH_MP_TAC LIST_INIT_EQ THEN X_GEN_TAC `k:int` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th = `&0 <= k`)) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_EXISTS] THEN
  DISCH_THEN(X_CHOOSE_THEN `K:num` SUBST_ALL_TAC) THEN
  REWRITE_TAC[list_nth; list_length; INT_OF_NUM_ADD; NUM_OF_INT_OF_NUM;
    EL_APPEND] THEN
  REWRITE_TAC[ARITH_RULE `~(a + k < a:num)`; ADD_SUB2]);;

(* u . psi_(r,p) . mu: psi_(r,p) o mu is mu raised by p *)
let BACK_FACE_COMPOSE = prove
 (`!r p mu.
     &0 <= p /\ p <= r /\ monotone_list (r - p) mu
     ==> compose_monotone (list_init ((r - p) + &1) (\k. p + k)) mu =
         MAP (\x. x + p) mu`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[compose_monotone] THEN
  MATCH_MP_TAC MAP_EQ THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
    REWRITE_RULE[monotone_list]) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] ALL_IMP) THEN
  X_GEN_TAC `x:int` THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`(r - p) + &1`; `\k:int. p + k`]
    LIST_INIT_PROPERTIES) THEN
  DISCH_THEN(MP_TAC o SPEC `x:int` o CONJUNCT1 o CONJUNCT2) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC);;

(* the slant rho_a goes through linear extensions *)
let PAIR_SLANT_FRAG_EXTEND = prove
 (`!X Y p a n (f:A->generator frag) c.
     pair_slant X Y p a n (frag_extend f c) =
     frag_extend (\x. pair_slant X Y p a n (f x)) c`,
  REWRITE_TAC[pair_slant; FRAG_EXTEND_FRAG_EXTEND]);;

(* Lemma coaction (a) and Lemma action (b), on the evaluation of a term
   (alpha, beta) of an operator of type (n, n) -> (m1, m2): rho_a of
   (u . alpha, v . beta) *)
let PAIR_SLANT_ACTIONS = prove
 (`!X p a n m1 m2 u v alpha beta.
     valid_simplicial_set X /\ reduced_simplicial_set X /\
     (!x. ~simplicial_member X (&1) x) /\
     complex_member (chains X) p a /\
     abstract_member X m1 u /\
     abstract_member (group_simplicial_set (loop_group X)) m2 v /\
     monotone_list m1 alpha /\ list_length alpha = n + &1 /\
     monotone_list m2 beta /\ list_length beta = n + &1
     ==> pair_slant X (group_simplicial_set (loop_group X)) p a n
           (pair_frag (abstract_action X m1 u alpha)
              (abstract_action (group_simplicial_set
                (loop_group X)) m2 v
                 beta)) =
         (if n < p then frag_0
          else frag_cmul
                 (sign_power (p * n) *
                  abstract_coefficient a
                    (abstract_action X m1 u
                       (compose_monotone alpha (identity_monotone p))))
                 (pair_frag
                    (abstract_action X m1 u
                       (compose_monotone alpha
                          (list_init ((n - p) + &1) (\k. p + k))))
                    (abstract_action (group_simplicial_set
                      (loop_group X))
                       m2 v
                       (compose_monotone beta
                          (list_init ((n - p) + &1) (\k. p + k))))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `X:simplicial_set` LOOP_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `G = group_simplicial_set (loop_group X)` THEN
  SUBGOAL_THEN `&0 <= p` ASSUME_TAC THENL
   [ASM_MESON_TAC[CHAINS_MEMBER_NONNEG]; ALL_TAC] THEN
  MP_TAC(ISPECL [`X:simplicial_set`; `m1:int`; `u:abstract_simplex`;
    `alpha:int list`] ACTION_MEMBER) THEN
  MP_TAC(ISPECL [`G:simplicial_set`; `m2:int`; `v:abstract_simplex`;
    `beta:int list`] ACTION_MEMBER) THEN
  ASM_REWRITE_TAC[INT_ARITH `(n + &1) - &1 = n`] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`X:simplicial_set`; `p:int`; `a:generator`]
    SLANT_FORMULAS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`n:int`; `abstract_action X m1 u alpha`;
    `abstract_action G m2 v beta`] o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(SPECL [`n:int`; `p:int`] IDENTITY_MONOTONE_FACTS) THEN
  MP_TAC(SPECL [`n:int`; `p:int`] BACK_FACE_MONOTONE) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  MAP_EVERY (fun (x,m,w,l1,l2) ->
    MP_TAC(ISPECL [x; m; w; l1; l2] ACTION_COMPOSE))
   [`X:simplicial_set`,`m1:int`,`u:abstract_simplex`,`alpha:int list`,
      `identity_monotone p`;
    `X:simplicial_set`,`m1:int`,`u:abstract_simplex`,`alpha:int list`,
      `list_init ((n - p) + &1) (\k. p + k)`;
    `G:simplicial_set`,`m2:int`,`v:abstract_simplex`,`beta:int list`,
      `list_init ((n - p) + &1) (\k. p + k)`] THEN
  ASM_REWRITE_TAC[INT_ARITH `(n + &1) - &1 = n`] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN REFL_TAC);;

(* Lemma coaction (a) on the evaluation of an operator of type (n, n) ->
   (m1, m2): rho_a theta(u, v) is the sum over the terms (alpha, beta) of
   theta of the terms of PAIR_SLANT_ACTIONS *)
let PAIR_SLANT_PRODUCT_EVAL = prove
 (`!X p a n m1 m2 theta u v.
     valid_simplicial_set X /\ reduced_simplicial_set X /\
     (!x. ~simplicial_member X (&1) x) /\
     complex_member (chains X) p a /\
     abstract_member X m1 u /\
     abstract_member (group_simplicial_set (loop_group X)) m2 v /\
     operator_type n n m1 m2 theta
     ==> pair_slant X (group_simplicial_set (loop_group X)) p a n
           (product_eval X (group_simplicial_set (loop_group X)) m1 m2
              theta u v) =
         frag_extend (\x.
           if n < p then frag_0
           else frag_cmul
                  (sign_power (p * n) *
                   abstract_coefficient a
                     (abstract_action X m1 u
                        (compose_monotone (FST x)
                          (identity_monotone p))))
                  (pair_frag
                     (abstract_action X m1 u
                        (compose_monotone (FST x)
                           (list_init ((n - p) + &1) (\k. p + k))))
                     (abstract_action (group_simplicial_set
                       (loop_group X))
                        m2 v
                        (compose_monotone (SND x)
                           (list_init ((n - p) + &1) (\k. p + k))))))
           theta`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[product_eval; PAIR_SLANT_FRAG_EXTEND] THEN
  MATCH_MP_TAC FRAG_EXTEND_EQ THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`alpha:int list`; `beta:int list`] THEN
  DISCH_TAC THEN CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC PAIR_SLANT_ACTIONS THEN
  ASM_MESON_TAC[operator_type]);;

(* mu o [0, ..., |mu| - 1] = mu *)
let COMPOSE_LIST_INIT_IDENTITY = prove
 (`!mu m. m = list_length mu
          ==> compose_monotone mu (list_init m (\k. k)) = mu`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[COMPOSE_WITH_LIST_INIT; LIST_INIT_LIST_NTH]);;

(* Lemma slants, g, on the chain of a tensor u (x) v of abstract members
   of dimensions r and q: rho_a g = g R_a, with g = eilenberg_maclane
   (Lemma terzoops (d)); for r >= p the terms of equation shufflefront
   give g R_a, and those of the rest vanish *)
let SLANT_EILENBERG_MACLANE = prove
 (`!X p a r q u v.
     valid_simplicial_set X /\ reduced_simplicial_set X /\
     (!x. ~simplicial_member X (&1) x) /\
     complex_member (chains X) p a /\
     abstract_member X r u /\
     abstract_member (group_simplicial_set (loop_group X)) q v
     ==> pair_slant X (group_simplicial_set (loop_group X)) p a (r + q)
           (map_frag (eilenberg_maclane
                        (tensor_product (chains X)
                           (chains (group_simplicial_set
                             (loop_group X))))
                        (chains (product_set X
                           (group_simplicial_set (loop_group X)))))
              (r + q) (tensor_pair_frag r q u v)) =
         map_frag (eilenberg_maclane
                     (tensor_product (chains X)
                        (chains (group_simplicial_set (loop_group X))))
                     (chains (product_set X
                        (group_simplicial_set (loop_group X)))))
           ((r + q) - p)
           (tensor_slant X p a (r + q) (tensor_pair_frag r q u v))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `X:simplicial_set` LOOP_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= p /\ &0 <= r /\ &0 <= q` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[CHAINS_MEMBER_NONNEG; ABSTRACT_MEMBER_DIMENSION];
    ALL_TAC] THEN
  MP_TAC(SPECL [`X:simplicial_set`; `p:int`; `a:generator`]
    SLANT_FORMULAS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`r:int`; `q:int`; `u:abstract_simplex`;
    `v:abstract_simplex`] o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[EILENBERG_MACLANE_EVAL] THEN
  MP_TAC(ISPECL [`X:simplicial_set`; `p:int`; `a:generator`;
    `r + q:int`; `r:int`; `q:int`; `shuffle_family r q`;
    `u:abstract_simplex`; `v:abstract_simplex`]
    PAIR_SLANT_PRODUCT_EVAL) THEN
  ASM_SIMP_TAC[SHUFFLE_FAMILY_TYPE] THEN DISCH_THEN SUBST1_TAC THEN
  ABBREV_TAC `G = group_simplicial_set (loop_group X)` THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th = `&0 <= p`)) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_EXISTS] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` SUBST_ALL_TAC) THEN
  COND_CASES_TAC THENL
   [(* r < p: every term has a coefficient c_a(u . (alpha o phi_(n,p)))
       with alpha o phi_(n,p) a list of p + 1 values in [r] *)
    REWRITE_TAC[MAP_FRAG_ADDITIVE] THEN
    MATCH_MP_TAC FRAG_EXTEND_EQ_0 THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`alpha:int list`; `beta:int list`] THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(SPECL [`r:int`; `q:int`; `alpha:int list`; `beta:int list`]
      SHUFFLE_FAMILY_SUPPORT) THEN
    ASM_REWRITE_TAC[shuffle_pair] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`r + q:int`; `&N:int`] IDENTITY_MONOTONE_FACTS) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
    MP_TAC(SPECL [`r:int`; `alpha:int list`;
      `identity_monotone (&N)`] MONOTONE_LIST_COMPOSE) THEN
    ASM_REWRITE_TAC[INT_ARITH `((r + q) + &1) - &1 = r + q`] THEN
    DISCH_TAC THEN
    MP_TAC(SPECL [`r:int`; `compose_monotone alpha (identity_monotone
      (&N))`] MONOTONE_LONG_REPEATS) THEN
    ASM_REWRITE_TAC[LENGTH_COMPOSE_MONOTONE] THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
    MP_TAC(SPECL [`X:simplicial_set`; `a:generator`; `r:int`;
      `u:abstract_simplex`; `compose_monotone alpha (identity_monotone
      (&N))`; `t:num`] COEFFICIENT_REPEATS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[INT_MUL_RZERO] THEN CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  (* r >= p: equation shufflefront *)
  RULE_ASSUM_TAC(REWRITE_RULE[INT_NOT_LT]) THEN
  ASM_REWRITE_TAC[INT_ARITH `r + q < p <=> ~(p <= r + q)`] THEN
  ASM_SIMP_TAC[INT_ARITH `p <= r /\ &0 <= q ==> p <= r + q`] THEN
  MP_TAC(SPECL [`r:int`; `&N:int`] BACK_FACE_MONOTONE) THEN
  ASM_REWRITE_TAC[INT_POS] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`X:simplicial_set`; `r:int`; `u:abstract_simplex`;
    `list_init ((r - &N) + &1) (\k. &N + k)`] ACTION_MEMBER) THEN
  ASM_REWRITE_TAC[INT_ARITH `((r - p) + &1) - &1 = r - p`] THEN
  DISCH_TAC THEN
  REWRITE_TAC[MAP_FRAG_CMUL; INT_ARITH `(r + q) - p = (r - p) + q`] THEN
  ASM_SIMP_TAC[EILENBERG_MACLANE_EVAL] THEN
  MP_TAC(SPECL [`N:num`; `r:int`; `q:int`] SHUFFLE_FRONT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `R:(int list#int list)frag`
    (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC)) THEN
  REWRITE_TAC[FRAG_EXTEND_ADD] THEN
  MATCH_MP_TAC(MESON[FRAG_MODULE `frag_add x frag_0 = x:generator frag`]
    `y = frag_0 /\ x = z ==> frag_add x y = z:generator frag`) THEN
  CONJ_TAC THENL
   [(* the rest: alpha repeats below p, so alpha o phi_(n,p) repeats *)
    MATCH_MP_TAC FRAG_EXTEND_EQ_0 THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`alpha:int list`; `beta:int list`] THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`alpha:int list`;
      `beta:int list`]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`alpha:int list`; `beta:int list`] o
      REWRITE_RULE[operator_type]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`X:simplicial_set`; `a:generator`; `r:int`;
      `u:abstract_simplex`; `alpha:int list`; `r + q:int`; `N:num`;
      `t:num`] COEFFICIENT_FRONT_REPEATS) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    TRY COND_CASES_TAC THEN REWRITE_TAC[INT_MUL_RZERO] THEN
    CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  (* the terms (mu^(p), 0^p @ nu) of the terms (mu,nu) of E_(r-p,q) *)
  ASM_REWRITE_TAC[INT_ARITH `r + q < p <=> ~(p <= r + q)`] THEN
  ASM_SIMP_TAC[INT_ARITH `p <= r /\ &0 <= q ==> p <= r + q`] THEN
  REWRITE_TAC[product_eval; FRAG_EXTEND_FRAG_EXTEND; FRAG_EXTEND_OF;
    GSYM(el 3 (CONJUNCTS FRAG_EXTEND_POINTWISE))] THEN
  MATCH_MP_TAC FRAG_EXTEND_EQ THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`mu:int list`; `nu:int list`] THEN
  DISCH_TAC THEN CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  REWRITE_TAC[] THEN
  ASM_REWRITE_TAC[INT_ARITH `r + q < p <=> ~(p <= r + q)`] THEN
  ASM_SIMP_TAC[INT_ARITH `p <= r /\ &0 <= q ==> p <= r + q`] THEN
  MP_TAC(SPECL [`r - &N:int`; `q:int`; `mu:int list`; `nu:int list`]
    SHUFFLE_FAMILY_SUPPORT) THEN
  ASM_REWRITE_TAC[shuffle_pair; INT_SUB_LE] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`r - &N:int`; `mu:int list`] SURJECTIVE_HEAD_ZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  (* mu^(p) o phi_(n,p) = phi_(r,p) *)
  MP_TAC(SPECL [`N:num`; `r - &N:int`; `mu:int list`]
    ITER_DERIVATIVE_FRONT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  (* mu^(p) o psi_(n,p) = psi_(r,p) o mu *)
  MP_TAC(SPECL [`N:num`; `r - &N:int`; `mu:int list`;
    `((r - &N) + q) + &1`] ITER_DERIVATIVE_BACK) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPECL [`mu:int list`; `((r - &N) + q) + &1`]
    COMPOSE_LIST_INIT_IDENTITY) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPECL [`r:int`; `&N:int`;
    `mu:int list`] BACK_FACE_COMPOSE) THEN
  ASM_REWRITE_TAC[INT_POS] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`X:simplicial_set`; `r:int`; `u:abstract_simplex`;
    `list_init ((r - &N) + &1) (\k. &N + k)`; `mu:int list`]
    ACTION_COMPOSE) THEN
  ASM_REWRITE_TAC[INT_ARITH `((r - p) + &1) - &1 = r - p`] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  (* (0^p @ nu) o psi_(n,p) = nu *)
  MP_TAC(ISPECL [`list_init (&N) (\t:int. &0)`; `nu:int list`;
    `((r - &N) + q) + &1`] COMPOSE_APPEND_BACK) THEN
  MP_TAC(ISPECL [`&N:int`; `\t:int. &0`] LIST_INIT_PROPERTIES) THEN
  REWRITE_TAC[INT_POS] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPECL [`nu:int list`; `((r - &N) + q) + &1`]
    COMPOSE_LIST_INIT_IDENTITY) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  REFL_TAC);;

(* the N-th derivative of an operator derives both lists N times *)
let ITERATED_DERIVATIVE_ITER = prove
 (`!N theta.
     iterated_operator_derivative N theta =
     frag_extend (\x. frag_of (ITER N derivative_monotone (FST x),
                               ITER N derivative_monotone (SND x)))
       theta`,
  INDUCT_TAC THEN REWRITE_TAC[iterated_operator_derivative; ITER] THENL
   [REWRITE_TAC[PAIR; ETA_AX] THEN REWRITE_TAC[GSYM FRAG_EXPANSION];
    ASM_REWRITE_TAC[OPERATOR_DERIVATIVE_ALT; FRAG_EXTEND_FRAG_EXTEND;
      FRAG_EXTEND_OF; FST; SND]]);;

(* Lemma unrolled, with G_m = AW_m . E: the summand k + 1 of h_(n+1),
   (-1)^(k+1) (sigma^k_(n+1), sigma^k_(n+1)) . G_(n+1-k)^(k+1), is minus
   the derivative of the summand k of h_n *)
let SHIH_SUMMAND_STEP = prove
 (`!n k.
     &0 <= n /\ &1 <= k /\ k <= n + &1
     ==> frag_cmul (sign_power (k + &1))
           (operator_then
              (frag_of (degeneracy_monotone (n + &1) k,
                        degeneracy_monotone (n + &1) k))
              (\p q. iterated_operator_derivative (num_of_int (k + &1))
                       (gf_operator ((n + &1) - k)))) =
         frag_neg (operator_derivative
           (frag_cmul (sign_power k)
              (operator_then
                 (frag_of (degeneracy_monotone n (k - &1),
                           degeneracy_monotone n (k - &1)))
                 (\p q. iterated_operator_derivative (num_of_int k)
                          (gf_operator ((n + &1) - k))))))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[OPERATOR_CALCULUS_LINEAR] THEN
  W(fun (_,w) -> MP_TAC(PART_MATCH (lhs o rand) OPERATOR_DERIVATIVE_THEN
    (rand(rand(rand w))))) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[operator_fits; FRAG_SUPPORT_OF; IN_SING; PAIR_EQ] THEN
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN SUBST1_TAC) MP_TAC) THEN
    ASM_SIMP_TAC[LIST_LENGTH_ELEMENTARY; INT_ARITH
      `&0 <= n ==> &0 <= n + &2`;
        INT_ARITH `(n + &2) - &1 = n + &1`] THEN
    MP_TAC(SPECL [`k:int`; `(n + &1) - k`] ITERATED_GF_TYPE) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[operator_type;
      INT_ARITH `((n + &1) - k) + k = n + &1`] THEN
    MESON_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[OPERATOR_DERIVATIVE_OF; family_derivative;
    DERIVATIVE_ELEMENTARY_MONOTONE; INT_ARITH `&1 <= k
      ==> &0 <= k - &1`;
    INT_ARITH `k <= n + &1 ==> k - &1 <= n`; INT_SUB_ADD] THEN
  SUBGOAL_THEN `num_of_int (k + &1) = SUC (num_of_int k)`
    SUBST1_TAC THENL
   [ASM_SIMP_TAC[NUM_OF_INT_ADD; INT_ARITH `&1 <= k ==> &0 <= k`;
      INT_ARITH `&0 <= &1`; NUM_OF_INT_OF_NUM; ADD1];
    ALL_TAC] THEN
  REWRITE_TAC[iterated_operator_derivative; SIGN_POWER_SHIFTS] THEN
  CONV_TAC FRAG_MODULE);;

(* Lemma unrolled: the summand k + N of h_(n+N) is (-1)^N times the N-th
   derivative of the summand k of h_n *)
let SHIH_SUMMAND_ITER = prove
 (`!N n k.
     &0 <= n /\ &1 <= k /\ k <= n + &1
     ==> frag_cmul (sign_power (k + &N))
           (operator_then
              (frag_of (degeneracy_monotone (n + &N) ((k + &N) - &1),
                        degeneracy_monotone (n + &N) ((k + &N) - &1)))
              (\p q. iterated_operator_derivative (num_of_int (k + &N))
                       (gf_operator ((n + &1) - k)))) =
         frag_cmul (sign_power (&N))
           (iterated_operator_derivative N
              (frag_cmul (sign_power k)
                 (operator_then
                    (frag_of (degeneracy_monotone n (k - &1),
                              degeneracy_monotone n (k - &1)))
                    (\p q. iterated_operator_derivative (num_of_int k)
                             (gf_operator ((n + &1) - k))))))`,
  INDUCT_TAC THENL
   [REWRITE_TAC[INT_ADD_RID; iterated_operator_derivative;
      SIGN_POWER_VALUES] THEN
    REWRITE_TAC[FRAG_MODULE
      `frag_cmul (&1) x = x:(int list#int list)frag`];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n + &N:int`; `k + &N:int`] SHIH_SUMMAND_STEP) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[INT_ARITH `((n + N) + &1) - (k + N) = (n + &1) -
    k:int`] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`n:int`; `k:int`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM INT_OF_NUM_SUC; INT_ADD_ASSOC;
    INT_ARITH `(a + &1) - &1 = a:int`] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[iterated_operator_derivative; OPERATOR_CALCULUS_LINEAR;
    SIGN_POWER_SHIFTS] THEN
  CONV_TAC FRAG_MODULE);;

(* the display of the proof of Lemma slants, h: by Lemma unrolled, h_n =
   (-1)^N (h_(n-N))^(N) plus the summands k = 1, ..., N of h_n *)
let SHIH_FRONT = prove
 (`!N n.
     &N <= n
     ==> shih_recursion n =
         frag_add
           (frag_cmul (sign_power (&N))
              (iterated_operator_derivative N (shih_recursion
                (n - &N))))
           (iterate frag_add {k | &1 <= k /\ k <= &N}
              (\k. frag_cmul (sign_power k)
                     (operator_then
                        (frag_of (degeneracy_monotone n (k - &1),
                                  degeneracy_monotone n (k - &1)))
                        (\p q. iterated_operator_derivative
                          (num_of_int k)
                                 (gf_operator ((n + &1) - k))))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= n /\ &0 <= n - &N` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ASM_SIMP_TAC[SHIH_UNROLLED]] THEN
  REWRITE_TAC[ITLIST_FRAG_SHIFTED; ITERATED_GF_OPERATOR] THEN
  W(fun (_,w) -> MP_TAC(ISPECL [`&1:int`; `n:int`; `&N:int`;
    rand(lhs w)] FRAG_SUM_SPLIT)) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  ONCE_REWRITE_TAC[FRAG_MODULE
    `frag_add x y = frag_add z x
      <=> y = z:(int list#int list)frag`] THEN
  ONCE_REWRITE_TAC[ISPECL [`&N + &1`; `n:int`; `&N:int`]
    FRAG_SUM_SHIFT] THEN
  REWRITE_TAC[INT_ARITH `(&N + &1) - &N = &1`] THEN
  SIMP_TAC[ITERATED_DERIVATIVE_SUM; FINITE_INT_SEG;
    GSYM(el 3 (CONJUNCTS FRAG_SUM_LINEAR))] THEN
  MATCH_MP_TAC FRAG_SUM_EQ THEN X_GEN_TAC `k:int` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN BETA_TAC THEN
  MP_TAC(SPECL [`N:num`; `n - &N:int`; `k:int`] SHIH_SUMMAND_ITER) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[INT_SUB_ADD;
    INT_ARITH `((n - N) + &1) - k = (n + &1) - (k + N):int`] THEN
  DISCH_THEN SUBST1_TAC THEN REFL_TAC);;

(* the proof of Lemma shapes, for one summand: the pairs of the summand
   k of h_n are Shih terms with parameter k *)
let SHIH_SUMMAND_SHAPES = prove
 (`!n k alpha beta.
     &1 <= k /\ k <= n /\
     (alpha,beta) IN frag_support
       (frag_cmul (sign_power k)
          (operator_then
             (frag_of (degeneracy_monotone n (k - &1),
                       degeneracy_monotone n (k - &1)))
             (\p q. iterated_operator_derivative (num_of_int k)
                      (gf_operator ((n + &1) - k)))))
     ==> ?p. shih_term n k p alpha beta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP (REWRITE_RULE[SUBSET]
    FRAG_SUPPORT_CMUL)) THEN
  REWRITE_TAC[GSYM ITERATED_GF_OPERATOR] THEN
  W(fun (_,w) -> MP_TAC(PART_MATCH (rand o rand) OPERATOR_THEN_ASSOC
    (rand(rand(lhand w))))) THEN
  REWRITE_TAC[SHUFFLE_FAMILY_FITS] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[SHIH_BLOCKS_OPERATOR] THEN
  SUBST1_TAC(INT_ARITH `(n + &2) - k = ((n + &1) - k) + &1`) THEN
  SIMP_TAC[ITLIST_FRAG_INTERVAL; OPERATOR_SUM; FINITE_INT_SEG] THEN
  DISCH_THEN(MP_TAC o MATCH_MP SUPPORT_FRAG_SUM) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:int` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP SUPPORT_OPERATOR_THEN) THEN
  REWRITE_TAC[FRAG_SUPPORT_OF; IN_SING; PAIR_EQ] THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN (REPEAT_TCL CONJUNCTS_THEN
    ASSUME_TAC)) THEN
  FIRST_X_ASSUM(MP_TAC o check (can (find_term ((=)
    `iterated_family_derivative`)) o concl)) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `list_length (degeneracy_monotone ((k + p) - &1) (k - &1)) - &1 =
    k + p /\
    list_length (shih_right n k p) - &1 = (n + &1) - p`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[shih_right] THEN
    SUBGOAL_THEN `&0 <= (n + &2) - p /\ &0 <= ((k + p) - &1) + &2`
    STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[LIST_LENGTH_ELEMENTARY; LIST_LENGTH_LIST_INIT] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(fun th -> MP_TAC th THEN
    MP_TAC(MATCH_MP ITERATED_FAMILY_SUPPORT th) THEN
    MP_TAC(MATCH_MP SHUFFLE_DERIVATIVE_TERMS th)) THEN
  ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_ARITH `&1 <= k ==> &0 <= k`] THEN
  REWRITE_TAC[INT_ARITH `(k + p) - k = p:int`;
    INT_ARITH `((n + &1) - p) - k = ((n + &1) - k) - p:int`] THEN
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `p:int` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SHIH_BLOCK_SHAPE THEN
  EXISTS_TAC `c:int` THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_OF_NUM_OF_INT]) THEN
  ASM_MESON_TAC[]);;

(* Definition shihterm: a Shih term (alpha, beta) of h_n consists of
   monotone lists [n + 1] -> [n] with alpha(0) = beta(0) = 0, and alpha
   repeats at k - 1 *)
let SHIH_TERM_FACTS = prove
 (`!n k p alpha beta.
     shih_term n k p alpha beta
     ==> monotone_list n alpha /\ list_length alpha = (n + &1) + &1 /\
         EL 0 alpha = &0 /\ EL 0 beta = &0 /\
         ?t. &t < k /\ repeats_at alpha t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[shih_term] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?K M. k = &K /\ n = &M`
   (REPEAT_TCL CHOOSE_THEN (CONJUNCTS_THEN SUBST_ALL_TAC)) THENL
   [MAP_EVERY EXISTS_TAC [`num_of_int k`; `num_of_int n`] THEN
    CONJ_TAC THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC INT_OF_NUM_OF_INT THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[NUM_OF_INT_OF_NUM]) THEN
  SUBGOAL_THEN `1 <= K /\ K <= M` STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[INT_OF_NUM_LE]) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[list_length; INT_OF_NUM_ADD; INT_OF_NUM_EQ] THEN
  FIRST_ASSUM(fun th ->
    if can (find_term ((=) `&t:int`)) (concl th)
    then MP_TAC(SPEC `0` th) THEN
      MP_TAC(SPEC `K - 1` th) else NO_TAC) THEN
  ASM_SIMP_TAC[ARITH_RULE `1 <= K ==> K - 1 < K /\ 0 < K`] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
    [ARITH_TAC; ALL_TAC] THEN
  EXISTS_TAC `K - 1` THEN
  ASM_SIMP_TAC[repeats_at; ARITH_RULE `1 <= K ==> SUC (K - 1) = K`;
    GSYM INT_OF_NUM_SUB; INT_OF_NUM_LT] THEN
  REPEAT(CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC]) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `K - 1` o check (fun th ->
    can (find_term ((=) `&t:int`)) (concl th))) THEN
  ASM_SIMP_TAC[ARITH_RULE `1 <= K ==> K - 1 < K`;
    GSYM INT_OF_NUM_SUB]);;

(* Lemma slants, h, on the chain of a pair (u,v) of abstract members of
   dimension n: h rho_a = rho_a h, with h = shih_homotopy (Lemma
   terzoops (e)); the summands k <= p of h_n vanish under rho_a, and the
   terms of (-1)^p (h_(n-p))^(p) give h rho_a *)
let SLANT_SHIH = prove
 (`!X p a n u v.
     valid_simplicial_set X /\ reduced_simplicial_set X /\
     (!x. ~simplicial_member X (&1) x) /\
     complex_member (chains X) p a /\
     abstract_member X n u /\
     abstract_member (group_simplicial_set (loop_group X)) n v
     ==> map_frag (shih_homotopy X (group_simplicial_set (loop_group X))
                     (chains (product_set X
                        (group_simplicial_set (loop_group X)))))
           (n - p)
           (pair_slant X (group_simplicial_set (loop_group X)) p a n
              (pair_frag u v)) =
         pair_slant X (group_simplicial_set (loop_group X)) p a (n + &1)
           (map_frag (shih_homotopy X
                        (group_simplicial_set (loop_group X))
                        (chains (product_set X
                           (group_simplicial_set (loop_group X)))))
              n (pair_frag u v))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `X:simplicial_set` LOOP_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= p /\ &0 <= n` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[CHAINS_MEMBER_NONNEG; ABSTRACT_MEMBER_DIMENSION];
    ALL_TAC] THEN
  MP_TAC(SPECL [`X:simplicial_set`; `p:int`; `a:generator`]
    SLANT_FORMULAS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`n:int`; `u:abstract_simplex`;
    `v:abstract_simplex`] o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[SHIH_HOMOTOPY_EVAL] THEN
  MP_TAC(ISPECL [`X:simplicial_set`; `p:int`; `a:generator`;
    `n + &1:int`; `n:int`; `n:int`; `shih_recursion n`;
    `u:abstract_simplex`; `v:abstract_simplex`]
    PAIR_SLANT_PRODUCT_EVAL) THEN
  ASM_REWRITE_TAC[SHIH_RECURSION_TYPE] THEN DISCH_THEN SUBST1_TAC THEN
  ABBREV_TAC `G = group_simplicial_set (loop_group X)` THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th = `&0 <= p`)) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_EXISTS] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` SUBST_ALL_TAC) THEN
  COND_CASES_TAC THENL
   [(* n < p: in degree n + 1 = p the first list of a term of h_n, a
       monotone list of p + 1 values in [n], repeats *)
    REWRITE_TAC[MAP_FRAG_ADDITIVE] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC FRAG_EXTEND_EQ_0 THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`alpha:int list`; `beta:int list`] THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(SPEC `n:int` SHIH_RECURSION_TYPE) THEN
    REWRITE_TAC[operator_type] THEN
    DISCH_THEN(MP_TAC o SPECL [`alpha:int list`; `beta:int list`]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`n + &1:int`; `&N:int`] IDENTITY_MONOTONE_FACTS) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
    MP_TAC(SPECL [`n:int`; `alpha:int list`;
      `identity_monotone (&N)`] MONOTONE_LIST_COMPOSE) THEN
    ASM_REWRITE_TAC[INT_ARITH `((n + &1) + &1) - &1 = n + &1`] THEN
    DISCH_TAC THEN
    MP_TAC(SPECL [`n:int`; `compose_monotone alpha (identity_monotone
      (&N))`] MONOTONE_LONG_REPEATS) THEN
    ASM_REWRITE_TAC[LENGTH_COMPOSE_MONOTONE] THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
    MP_TAC(SPECL [`X:simplicial_set`; `a:generator`; `n:int`;
      `u:abstract_simplex`; `compose_monotone alpha (identity_monotone
      (&N))`; `t:num`] COEFFICIENT_REPEATS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[INT_MUL_RZERO] THEN CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_NOT_LT]) THEN
  SUBGOAL_THEN `~(n + &1 < &N)` (fun th -> REWRITE_TAC[th]) THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`n:int`; `&N:int`] BACK_FACE_MONOTONE) THEN
  ASM_REWRITE_TAC[INT_POS] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`X:simplicial_set`; `n:int`; `u:abstract_simplex`;
    `list_init ((n - &N) + &1) (\k. &N + k)`] ACTION_MEMBER) THEN
  MP_TAC(ISPECL [`G:simplicial_set`; `n:int`; `v:abstract_simplex`;
    `list_init ((n - &N) + &1) (\k. &N + k)`] ACTION_MEMBER) THEN
  ASM_REWRITE_TAC[INT_ARITH `((n - p) + &1) - &1 = n - p`] THEN
  REPEAT DISCH_TAC THEN
  REWRITE_TAC[MAP_FRAG_CMUL] THEN ASM_SIMP_TAC[SHIH_HOMOTOPY_EVAL] THEN
  MP_TAC(SPECL [`N:num`; `n:int`] SHIH_FRONT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[FRAG_EXTEND_ADD] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC(MESON[FRAG_MODULE `frag_add x frag_0 = x:generator frag`]
    `y = frag_0 /\ x = z ==> frag_add x y = z:generator frag`) THEN
  CONJ_TAC THENL
   [(* the summands k <= p: the first lists repeat at k - 1 < p *)
    MATCH_MP_TAC FRAG_EXTEND_EQ_0 THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`alpha:int list`; `beta:int list`] THEN
    DISCH_THEN(MP_TAC o MATCH_MP SUPPORT_FRAG_SUM) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `k:int` STRIP_ASSUME_TAC) THEN
    MP_TAC(SPECL [`n:int`; `k:int`; `alpha:int list`; `beta:int list`]
      SHIH_SUMMAND_SHAPES) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:int` (STRIP_ASSUME_TAC o
      MATCH_MP SHIH_TERM_FACTS)) THEN
    REWRITE_TAC[] THEN
    MP_TAC(SPECL [`X:simplicial_set`; `a:generator`; `n:int`;
      `u:abstract_simplex`; `alpha:int list`; `n + &1:int`; `N:num`;
      `t:num`] COEFFICIENT_FRONT_REPEATS) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[INT_MUL_RZERO] THEN
    CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  (* the terms (alpha_0^(p), beta_0^(p)) of the terms (alpha_0, beta_0)
     of h_(n-p) *)
  REWRITE_TAC[FRAG_EXTEND_CMUL; ITERATED_DERIVATIVE_ITER;
    FRAG_EXTEND_FRAG_EXTEND; FRAG_EXTEND_OF; product_eval;
    GSYM(el 3 (CONJUNCTS FRAG_EXTEND_POINTWISE))] THEN
  MATCH_MP_TAC FRAG_EXTEND_EQ THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`alpha:int list`; `beta:int list`] THEN
  DISCH_TAC THEN CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  REWRITE_TAC[FST; SND] THEN
  ASM_CASES_TAC `&1 <= n - &N` THENL
   [ALL_TAC;
    SUBGOAL_THEN `n - &N <= &0` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `(alpha,beta) IN frag_support (shih_recursion (n - &N))`
    THEN ONCE_REWRITE_TAC[shih_recursion] THEN
    ASM_REWRITE_TAC[FRAG_SUPPORT_0; NOT_IN_EMPTY]] THEN
  MP_TAC(SPECL [`n - &N:int`; `alpha:int list`; `beta:int list`]
    SHIH_SHAPES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:int` (X_CHOOSE_THEN `q:int`
    (STRIP_ASSUME_TAC o MATCH_MP SHIH_TERM_FACTS))) THEN
  MP_TAC(SPEC `n - &N:int` SHIH_RECURSION_TYPE) THEN
  REWRITE_TAC[operator_type] THEN
  DISCH_THEN(MP_TAC o SPECL [`alpha:int list`; `beta:int list`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* alpha o phi_(n+1,p) = phi_(n,p) *)
  MP_TAC(SPECL [`N:num`; `n - &N:int`; `alpha:int list`]
    ITER_DERIVATIVE_FRONT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  (* alpha o psi_(n+1,p) = psi_(n,p) o alpha_0, and the same for beta *)
  MAP_EVERY (fun (l,w,y) ->
    MP_TAC(SPECL [`N:num`; `n - &N:int`; l; `((n + &1) - &N) + &1`]
      ITER_DERIVATIVE_BACK) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(SPECL [l; `((n + &1) - &N) + &1`]
      COMPOSE_LIST_INIT_IDENTITY) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(SPECL [`n:int`; `&N:int`; l] BACK_FACE_COMPOSE) THEN
    ASM_REWRITE_TAC[INT_POS] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [y; `n:int`; w;
      `list_init ((n - &N) + &1) (\k. &N + k)`; l] ACTION_COMPOSE) THEN
    ASM_REWRITE_TAC[INT_ARITH `((n - p) + &1) - &1 = n - p`] THEN
    DISCH_THEN(SUBST1_TAC o SYM))
   [`alpha:int list`,`u:abstract_simplex`,`X:simplicial_set`;
    `beta:int list`,`v:abstract_simplex`,`G:simplicial_set`] THEN
  (* the signs: (-1)^p (-1)^(p(n+1)) = (-1)^(pn) *)
  REWRITE_TAC[FRAG_MODULE
    `frag_cmul a (frag_cmul b x) = frag_cmul (a * b) x:generator frag`]
  THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[INT_ARITH `&N * (n + &1) = &N * n + &N`;
    CONJUNCT1 SIGN_POWER_ADD] THEN
  MP_TAC(SPEC `&N:int` (CONJUNCT1 SIGN_POWER_VALUES)) THEN
  CONV_TAC INT_RING);;

(* the indices of the degeneracy of an abstract member of dimension n
   are in [0, n - 1] *)
let DEGENERACY_INDEX_RANGE = prove
 (`!X n a j.
     abstract_member X n a /\
     MEM j (degeneracy_indices (absm_degeneracy a))
     ==> &0 <= j /\ j < n`,
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(SPEC `a:abstract_simplex` ABSM_CASES) THEN
  STRUCT_CASES_TAC(SPEC `d:degeneracy` DGOP_CASES) THEN
  REWRITE_TAC[ABSTRACT_MEMBER_ABSM; DEGENERACY_VALID_PAIRWISE;
    absm_degeneracy; degeneracy_indices; GSYM ALL_MEM] THEN
  MESON_TAC[]);;

(* Definition step: psi_(n,N) = [N, ..., n] ends with a step, and its
   front is psi_(n-1,N) *)
let BACK_FACE_STEP = prove
 (`!n N.
     &0 <= N /\ N < n
     ==> ends_with_step n (list_init ((n - N) + &1) (\k. N + k)) /\
         BUTLAST (list_init ((n - N) + &1) (\k. N + k)) =
         list_init (((n - &1) - N) + &1) (\k. N + k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ENDS_WITH_STEP_INT] THEN
  MP_TAC(ISPECL [`(n - N) + &1`; `\k:int. N + k`]
    LIST_INIT_PROPERTIES) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC `((n - N) + &1) - &1` (CONJUNCT1(CONJUNCT2 th))) THEN
    MP_TAC(SPEC `((n - N) + &1) - &2` (CONJUNCT1(CONJUNCT2 th))) THEN
    MP_TAC(CONJUNCT1 th)) THEN
  REPEAT(ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC]) THEN
  REPEAT CONJ_TAC THEN TRY ASM_ARITH_TAC THEN
  SUBST1_TAC(INT_ARITH `(n - N) + &1 = (((n - &1) - N) + &1) + &1`) THEN
  MATCH_MP_TAC BUTLAST_LIST_INIT THEN ASM_ARITH_TAC);;

(* the identities of lists of the proof of Lemma slants, delta_tau:
   d_n u . phi_(n-1,N) = u . phi_(n,N), and d_n u . psi_(n-1,N) and
   d_(n-N) (u . psi_(n,N)) are both u on the vertices N, ..., n - 1 *)
let FACE_BACK_IDENTITIES = prove
 (`!n N.
     &0 <= N /\ N < n
     ==> compose_monotone (face_monotone n n) (identity_monotone N) =
         identity_monotone N /\
         compose_monotone (face_monotone n n)
           (list_init (((n - &1) - N) + &1) (\k. N + k)) =
         list_init (((n - &1) - N) + &1) (\k. N + k) /\
         compose_monotone (list_init ((n - N) + &1) (\k. N + k))
           (face_monotone (n - N) (n - N)) =
         list_init (((n - &1) - N) + &1) (\k. N + k)`,
  REPEAT STRIP_TAC THEN
    REWRITE_TAC[face_monotone; identity_monotone] THEN
  REPEAT CONJ_TAC THEN LIST_INIT_COMPOSE_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC LIST_INIT_EQ_GEN THEN REWRITE_TAC[] THEN
  TRY(CONJ_TAC THENL [INT_ARITH_TAC; ALL_TAC]) THEN
  REPEAT STRIP_TAC THEN REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC);;

(* the proof of Lemma slants, delta_tau: when u = s_j u' and v = s_j v'
   have the common index j, the two pairs of the formula of Lemma
   twistpert (b) give the same chain: both 0 for j < n - 1 (Lemmas
   facedeg, twist (d) and groupaction (c)), and equal pairs for j =
   n - 1, where tau_n(u) = e_(n-1) (Lemma twist (b)) *)
let TWISTING_FORMULA_COMMON_INDEX = prove
 (`!X n j u v.
     valid_simplicial_set X /\ reduced_simplicial_set X /\
     (!x. ~simplicial_member X (&1) x) /\
     &1 <= n /\ &0 <= j /\ j <= n - &1 /\
     abstract_member X (n - &1) u /\
     abstract_member (group_simplicial_set (loop_group X)) (n - &1) v
     ==> pair_frag (abstract_face X n n (degenerate_once j u))
           (simplicial_product (loop_group X) (n - &1)
              (twist (canonical_twisting X (loop_group X)) n
                 (degenerate_once j u))
              (abstract_face (group_simplicial_set (loop_group X)) n n
                 (degenerate_once j v))) =
         pair_frag (abstract_face X n n (degenerate_once j u))
           (abstract_face (group_simplicial_set (loop_group X)) n n
              (degenerate_once j v))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `X:simplicial_set` LOOP_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?tau. canonical_twisting X (loop_group X) =
                      Twist X (loop_group X) tau`
   (CHOOSE_THEN (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN
                           REWRITE_TAC[th])) THENL
   [REWRITE_TAC[canonical_twisting] THEN MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n - &1`; `u:abstract_simplex`;
    `n:int`; `j:int`] FACES_OF_DEGENERACY_VALID) THEN
  MP_TAC(SPECL [`group_simplicial_set (loop_group X)`; `n - &1`;
    `v:abstract_simplex`; `n:int`;
      `j:int`] FACES_OF_DEGENERACY_VALID) THEN
  ASM_REWRITE_TAC[INT_SUB_ADD] THEN
  REPEAT(ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC]) THEN
  ASM_CASES_TAC `j = n - &1` THENL
   [(* the common index n - 1 *)
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    REWRITE_TAC[INT_ARITH `~(n < n - &1:int)`; INT_SUB_ADD] THEN
    MP_TAC(ISPECL [`X:simplicial_set`; `loop_group X`;
      `tau:int->simplex->abstract_simplex`; `n - &1`;
        `u:abstract_simplex`;
      `degeneracy_monotone (n - &1) (n - &1)`] TWIST_REPEATS) THEN
    SUBGOAL_THEN `?M. n - &1 = &M` (X_CHOOSE_THEN `M:num` (fun th ->
      REWRITE_TAC[th] THEN RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN
      SUBST1_TAC(INT_ARITH `n = (n - &1) + &1`) THEN REWRITE_TAC[th]))
    THENL [REWRITE_TAC[INT_OF_NUM_EXISTS] THEN
      ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`M:num`; `M:num`] DEGENERACY_REPEATS_AT) THEN
    REWRITE_TAC[LE_REFL] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`&M:int`; `&M:int`] DEGENERACY_MONOTONE_LIST) THEN
    REWRITE_TAC[INT_POS; INT_LE_REFL] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[LIST_LENGTH_ELEMENTARY; INT_ARITH `&0 <= &M + &2`] THEN
    ASM_SIMP_TAC[ACTION_ELEMENTARY; INT_POS; INT_LE_REFL] THEN
    ANTS_TAC THENL
     [SUBGOAL_THEN `LENGTH (degeneracy_monotone (&M) (&M)) = M + 2`
        SUBST1_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o check (fun th -> can (find_term ((=)
          `list_length:int list->int`)) (concl th))) THEN
        REWRITE_TAC[list_length; INT_OF_NUM_ADD; INT_OF_NUM_EQ];
        ASM_REWRITE_TAC[ARITH_RULE `2 <= M + 2 /\ (M + 2) - 2 = M`]];
      ALL_TAC] THEN
    REWRITE_TAC[INT_ARITH `(&M + &2) - &1 = &M + &1`;
      INT_ARITH `(&M + &2) - &2 = &M`] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(SPECL [`loop_group X`; `&M:int`; `v:abstract_simplex`]
      SIMPLICIAL_GROUP_UNIT_INVERSE) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* a common index j < n - 1 *)
  SUBGOAL_THEN `~(n < j) /\ ~(n = j \/ n = j + &1)`
    (fun th -> REWRITE_TAC[th]) THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= n - &1 /\ j < n - &1` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!w. degenerate (Dgop [j]) w = degenerate_once j w`
    (LABEL_TAC "D") THENL
   [GEN_TAC THEN STRUCT_CASES_TAC(SPEC `w:abstract_simplex` ABSM_CASES)
    THEN REWRITE_TAC[degenerate; degenerate_once; compose_degeneracies;
      ITLIST];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`X:simplicial_set`; `loop_group X`;
    `tau:int->simplex->abstract_simplex`; `n - &1`;
      `u:abstract_simplex`]
    TWIST_FACES_DEGENERACIES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`n:int`; `Dgop [j]`] o CONJUNCT1 o
    CONJUNCT2) THEN
  REWRITE_TAC[DEGENERACY_VALID_PAIRWISE;
    PAIRWISE; ALL; degeneracy_length; list_length; LENGTH] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; REMOVE_THEN "D" (fun th ->
    REWRITE_TAC[th] THEN LABEL_TAC "D" th) THEN
      DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`X:simplicial_set`; `loop_group X`;
    `tau:int->simplex->abstract_simplex`; `n - &1`;
      `u:abstract_simplex`]
    TWIST_MEMBER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`group_simplicial_set (loop_group X)`; `n - &1`;
    `v:abstract_simplex`; `n - &1`] ABSTRACT_FACE_AS_ACTION) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
    [ASM_ARITH_TAC; DISCH_THEN(ASSUME_TAC o CONJUNCT2)] THEN
  MP_TAC(ISPECL [`X:simplicial_set`; `n - &1`;
    `u:abstract_simplex`; `n - &1`] ABSTRACT_FACE_AS_ACTION) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
    [ASM_ARITH_TAC; DISCH_THEN(ASSUME_TAC o CONJUNCT2)] THEN
  MP_TAC(ISPECL [`loop_group X`; `(n - &1) - &1`;
    `twist (Twist X (loop_group X) tau) (n - &1) u`;
    `abstract_face (group_simplicial_set (loop_group X)) (n - &1)
       (n - &1) v`] SIMPLICIAL_GROUP_FACES_DEGENERACIES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`n - &1`; `Dgop [j]`] o CONJUNCT2) THEN
  REWRITE_TAC[DEGENERACY_VALID_PAIRWISE;
    PAIRWISE; ALL; degeneracy_length; list_length; LENGTH] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; USE_THEN "D" (fun th ->
    REWRITE_TAC[th]) THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1)] THEN
  MP_TAC(ISPECL [`loop_group X`; `(n - &1) - &1`;
    `twist (Twist X (loop_group X) tau) (n - &1) u`;
    `abstract_face (group_simplicial_set (loop_group X)) (n - &1)
       (n - &1) v`] SIMPLICIAL_PRODUCT_MEMBER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[pair_frag] THEN
  MAP_EVERY (fun y ->
    MP_TAC(ISPECL [`X:simplicial_set`;
      `group_simplicial_set (loop_group X)`; `n - &1`; `j:int`;
      `abstract_face X (n - &1) (n - &1) u`; y]
      PRODUCT_SIMPLEX_COMMON_REPEAT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2))
   [`simplicial_product (loop_group X) ((n - &1) - &1)
       (twist (Twist X (loop_group X) tau) (n - &1) u)
       (abstract_face (group_simplicial_set (loop_group X)) (n - &1)
          (n - &1) v)`;
    `abstract_face (group_simplicial_set (loop_group X)) (n - &1)
       (n - &1) v`] THEN
  REFL_TAC);;

(* the proof of Lemma slants, delta_tau: the formula of Lemma twistpert
   (b) holds for all abstract members u, v of dimension n >= 1, and
   delta_tau is 0 in degree 0 *)
let TWISTING_PERTURBATION_PAIR = prove
 (`!X n u v.
     valid_simplicial_set X /\ reduced_simplicial_set X /\
     (!x. ~simplicial_member X (&1) x) /\
     abstract_member X n u /\
     abstract_member (group_simplicial_set (loop_group X)) n v
     ==> map_frag (twisting_perturbation
                     (canonical_twisting X (loop_group X))
                     (chains (product_set X
                        (group_simplicial_set (loop_group X))))) n
           (pair_frag u v) =
         (if n = &0 then frag_0
          else
            frag_cmul (sign_power n)
              (frag_sub
                 (pair_frag (abstract_face X n n u)
                    (simplicial_product (loop_group X) (n - &1)
                       (twist (canonical_twisting X (loop_group X)) n u)
                       (abstract_face
                          (group_simplicial_set (loop_group X)) n n v)))
                 (pair_frag (abstract_face X n n u)
                    (abstract_face (group_simplicial_set (loop_group X))
                       n n v))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `X:simplicial_set` LOOP_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_CASES_TAC `abstract_is_degenerate (product_simplex u v)` THENL
   [ALL_TAC;
    MP_TAC(SPECL [`X:simplicial_set`;
      `group_simplicial_set (loop_group X)`; `n:int`;
      `u:abstract_simplex`; `v:abstract_simplex`]
      NONDEGENERATE_PAIR_FRAG) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[canonical_twisting] THEN
    MATCH_MP_TAC TWISTING_PERTURBATION_GENERATOR THEN
    RULE_ASSUM_TAC(REWRITE_RULE[canonical_twisting]) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`X:simplicial_set`;
      `group_simplicial_set (loop_group X)`; `n:int`;
      `u:abstract_simplex`; `v:abstract_simplex`]
        PRODUCT_SIMPLEX_FACE) THEN
    ASM_REWRITE_TAC[ABSTRACT_MEMBER_ABSM; degeneracy_length;
      list_length;
      LENGTH; INT_SUB_RZERO] THEN
    SIMP_TAC[]] THEN
  (* a common index j: u = s_j d_j u and v = s_j d_j v *)
  SUBGOAL_THEN `pair_frag u v = frag_0` SUBST1_TAC THENL
   [ASM_SIMP_TAC[pair_frag; ABSTRACT_FRAG_DEGENERATE];
    REWRITE_TAC[MAP_FRAG_ADDITIVE]] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `~disjoint_degeneracies (absm_degeneracy u)
                  (absm_degeneracy v)` MP_TAC THENL
   [DISCH_THEN(MP_TAC o MATCH_MP PRODUCT_SIMPLEX_DISJOINT) THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> can (find_term ((=)
      `abstract_is_degenerate`)) (concl th))) THEN
    REWRITE_TAC[abstract_is_degenerate; degeneracy_is_identity];
    ALL_TAC] THEN
  REWRITE_TAC[disjoint_degeneracies; GSYM EX_MEM] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:int` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `u:abstract_simplex`;
    `j:int`] DEGENERACY_INDEX_RANGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `u:abstract_simplex`;
    `j:int`] FACE_OF_DEGENERACY_INDEX) THEN
  MP_TAC(SPECL [`group_simplicial_set (loop_group X)`; `n:int`;
    `v:abstract_simplex`; `j:int`] FACE_OF_DEGENERACY_INDEX) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `&1 <= n` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`group_simplicial_set (loop_group X)`; `n:int`;
    `v:abstract_simplex`; `j:int`] ABSTRACT_FACE_AS_ACTION) THEN
  MP_TAC(ISPECL [`X:simplicial_set`; `n:int`;
    `u:abstract_simplex`; `j:int`] ABSTRACT_FACE_AS_ACTION) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
    [ASM_ARITH_TAC; DISCH_THEN(ASSUME_TAC o CONJUNCT2)] THEN
  ANTS_TAC THENL
    [ASM_ARITH_TAC; DISCH_THEN(ASSUME_TAC o CONJUNCT2)] THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `j:int`;
    `abstract_face X j n u`;
    `abstract_face (group_simplicial_set (loop_group X)) j n v`]
    TWISTING_FORMULA_COMMON_INDEX) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[FRAG_MODULE `frag_sub x x = frag_0:generator frag`;
    FRAG_MODULE `frag_cmul c frag_0 = frag_0:generator frag`]);;

(* the proof of Lemma slants, delta_tau: d_n u . phi_(n-1,N) =
   u . phi_(n,N), and d_n u . psi_(n-1,N) = d_(n-N) (u . psi_(n,N)),
   both u on the vertices N, ..., n - 1 *)
let FACE_ACTION_BACK = prove
 (`!Y n N w.
     valid_simplicial_set Y /\ abstract_member Y n w /\ &0 <= N /\ N < n
     ==> abstract_action Y (n - &1) (abstract_face Y n n w)
           (identity_monotone N) =
         abstract_action Y n w (identity_monotone N) /\
         abstract_action Y (n - &1) (abstract_face Y n n w)
           (list_init (((n - &1) - N) + &1) (\k. N + k)) =
         abstract_face Y (n - N) (n - N)
           (abstract_action Y n w (list_init ((n - N) + &1)
             (\k. N + k)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`n:int`; `N:int`] FACE_BACK_IDENTITIES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`n:int`; `n:int`] FACE_MONOTONE_FACTS) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`n - &1`; `N:int`] IDENTITY_MONOTONE_FACTS) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`n - &1`; `N:int`] BACK_FACE_MONOTONE) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`n:int`; `N:int`] BACK_FACE_MONOTONE) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`n - N:int`; `n - N:int`] FACE_MONOTONE_FACTS) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(ISPECL [`Y:simplicial_set`; `n:int`; `w:abstract_simplex`;
    `list_init ((n - N) + &1) (\k. N + k)`] ACTION_MEMBER) THEN
  ASM_REWRITE_TAC[INT_ARITH `((n - p) + &1) - &1 = n - p`] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`Y:simplicial_set`; `n - N:int`;
    `abstract_action Y n w (list_init ((n - N) + &1) (\k. N + k))`;
    `n - N:int`] ABSTRACT_FACE_AS_ACTION) THEN
  MP_TAC(ISPECL [`Y:simplicial_set`; `n:int`; `w:abstract_simplex`;
    `n:int`] ABSTRACT_FACE_AS_ACTION) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
    [ASM_ARITH_TAC; DISCH_THEN(SUBST1_TAC o CONJUNCT1)] THEN
  ANTS_TAC THENL
    [ASM_ARITH_TAC; DISCH_THEN(SUBST1_TAC o CONJUNCT1)] THEN
  MAP_EVERY (fun (l1,l2) ->
    MP_TAC(ISPECL [`Y:simplicial_set`; `n:int`; `w:abstract_simplex`;
      l1; l2] ACTION_COMPOSE))
   [`face_monotone n n`,`identity_monotone N`;
    `face_monotone n n`,`list_init (((n - &1) - N) + &1) (\k. N + k)`;
    `list_init ((n - N) + &1) (\k. N + k)`,
      `face_monotone (n - N) (n - N)`]
  THEN
  ASM_REWRITE_TAC[INT_ARITH `((n - p) + &1) - &1 = n - p`] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN ASM_REWRITE_TAC[]);;

(* Lemma slants, delta_tau, on the chain of a pair (u,v) of abstract
   members of dimension n: delta_tau rho_a = rho_a delta_tau, by the
   formula of Lemma twistpert (b) for abstract members *)
let SLANT_TWISTING_PERTURBATION = prove
 (`!X p a n u v.
     valid_simplicial_set X /\ reduced_simplicial_set X /\
     (!x. ~simplicial_member X (&1) x) /\
     complex_member (chains X) p a /\
     abstract_member X n u /\
     abstract_member (group_simplicial_set (loop_group X)) n v
     ==> map_frag (twisting_perturbation
                     (canonical_twisting X (loop_group X))
                     (chains (product_set X
                        (group_simplicial_set (loop_group X)))))
           (n - p)
           (pair_slant X (group_simplicial_set (loop_group X)) p a n
              (pair_frag u v)) =
         pair_slant X (group_simplicial_set (loop_group X)) p a (n - &1)
           (map_frag (twisting_perturbation
                        (canonical_twisting X (loop_group X))
                        (chains (product_set X
                           (group_simplicial_set (loop_group X)))))
              n (pair_frag u v))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `X:simplicial_set` LOOP_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= p /\ &0 <= n` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[CHAINS_MEMBER_NONNEG; ABSTRACT_MEMBER_DIMENSION];
    ALL_TAC] THEN
  MP_TAC(SPECL [`X:simplicial_set`; `p:int`; `a:generator`]
    SLANT_FORMULAS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "S" o CONJUNCT1) THEN
  USE_THEN "S" (MP_TAC o SPECL [`n:int`; `u:abstract_simplex`;
    `v:abstract_simplex`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `u:abstract_simplex`;
    `v:abstract_simplex`] TWISTING_PERTURBATION_PAIR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `&1 <= n
    ==> abstract_member X (n - &1) (abstract_face X n n u) /\
        abstract_member (group_simplicial_set (loop_group X)) (n - &1)
          (abstract_face (group_simplicial_set (loop_group X)) n n v) /\
        abstract_member (group_simplicial_set (loop_group X)) (n - &1)
          (simplicial_product (loop_group X) (n - &1)
             (twist (canonical_twisting X (loop_group X)) n u)
             (abstract_face (group_simplicial_set (loop_group
               X)) n n v))`
  (LABEL_TAC "M") THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`X:simplicial_set`; `n:int`; `u:abstract_simplex`;
      `n:int`] ABSTRACT_FACE_AS_ACTION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      DISCH_THEN(ASSUME_TAC o CONJUNCT2)] THEN
    MP_TAC(ISPECL [`group_simplicial_set (loop_group X)`; `n:int`;
      `v:abstract_simplex`; `n:int`] ABSTRACT_FACE_AS_ACTION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      DISCH_THEN(ASSUME_TAC o CONJUNCT2)] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SIMPLICIAL_PRODUCT_MEMBER THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[canonical_twisting] THEN
    MATCH_MP_TAC TWIST_MEMBER THEN
    RULE_ASSUM_TAC(REWRITE_RULE[canonical_twisting]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th = `&0 <= p`)) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_EXISTS] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` SUBST_ALL_TAC) THEN
  ASM_CASES_TAC `n <= &N` THENL
   [(* n <= p: both sides are 0 *)
    MATCH_MP_TAC(MESON[] `x = frag_0 /\ y = frag_0
      ==> x = y:generator frag`)
    THEN CONJ_TAC THENL
     [COND_CASES_TAC THEN
       REWRITE_TAC[MAP_FRAG_ADDITIVE; MAP_FRAG_CMUL] THEN
      SUBGOAL_THEN `n = &N` SUBST_ALL_TAC THENL
        [ASM_ARITH_TAC; ALL_TAC] THEN
      MP_TAC(SPECL [`&N:int`; `&N:int`] BACK_FACE_MONOTONE) THEN
      REWRITE_TAC[INT_POS; INT_LE_REFL] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`X:simplicial_set`; `&N:int`; `u:abstract_simplex`;
        `list_init ((&N - &N) + &1) (\k. &N + k)`] ACTION_MEMBER) THEN
      MP_TAC(ISPECL [`group_simplicial_set (loop_group X)`; `&N:int`;
        `v:abstract_simplex`; `list_init ((&N - &N) + &1) (\k. &N + k)`]
        ACTION_MEMBER) THEN
      ASM_REWRITE_TAC[INT_ARITH `((n - p) + &1) - &1 = n - p`] THEN
      REPEAT DISCH_TAC THEN
      W(fun (_,w) -> MP_TAC(PART_MATCH (lhand o rand)
        TWISTING_PERTURBATION_PAIR (rand(lhs w)))) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[INT_SUB_REFL] THEN CONV_TAC FRAG_MODULE;
      COND_CASES_TAC THEN REWRITE_TAC[SLANTS_ADDITIVE] THEN
      USE_THEN "M" MP_TAC THEN ANTS_TAC THENL
        [ASM_ARITH_TAC; STRIP_TAC] THEN
      MAP_EVERY (fun y ->
        USE_THEN "S" (MP_TAC o SPECL [`n - &1`;
          `abstract_face X n n u`; y]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
        ASM_SIMP_TAC[INT_ARITH `n <= N ==> n - &1 < N`])
       [`simplicial_product (loop_group X) (n - &1)
           (twist (canonical_twisting X (loop_group X)) n u)
           (abstract_face (group_simplicial_set (loop_group X)) n n v)`;
        `abstract_face (group_simplicial_set (loop_group X))
          n n v`] THEN
      CONV_TAC FRAG_MODULE];
    ALL_TAC] THEN
  (* n > p *)
  RULE_ASSUM_TAC(REWRITE_RULE[INT_NOT_LE]) THEN
  SUBGOAL_THEN `~(n < &N) /\ ~(n = &0) /\ ~(n - &1 < &N) /\ &1 <= n /\
                ~(n - &N = &0)` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[SLANTS_ADDITIVE] THEN
  USE_THEN "M" MP_TAC THEN ANTS_TAC THENL
    [ASM_ARITH_TAC; STRIP_TAC] THEN
  MAP_EVERY (fun y ->
    USE_THEN "S" (MP_TAC o SPECL [`n - &1`; `abstract_face X n n u`; y])
    THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[])
   [`simplicial_product (loop_group X) (n - &1)
       (twist (canonical_twisting X (loop_group X)) n u)
       (abstract_face (group_simplicial_set (loop_group X)) n n v)`;
    `abstract_face (group_simplicial_set (loop_group X)) n n v`] THEN
  MP_TAC(SPECL [`n:int`; `&N:int`] BACK_FACE_MONOTONE) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`n - &1`; `&N:int`] BACK_FACE_MONOTONE) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(ISPECL [`X:simplicial_set`; `n:int`; `u:abstract_simplex`;
    `list_init ((n - &N) + &1) (\k. &N + k)`] ACTION_MEMBER) THEN
  MP_TAC(ISPECL [`group_simplicial_set (loop_group X)`; `n:int`;
    `v:abstract_simplex`; `list_init ((n - &N) + &1) (\k. &N + k)`]
    ACTION_MEMBER) THEN
  ASM_REWRITE_TAC[INT_ARITH `((n - p) + &1) - &1 = n - p`] THEN
  REPEAT DISCH_TAC THEN
  REWRITE_TAC[MAP_FRAG_CMUL] THEN
  W(fun (_,w) -> MP_TAC(PART_MATCH (lhand o rand)
    TWISTING_PERTURBATION_PAIR (rand(lhs w)))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `?tau. canonical_twisting X (loop_group X) =
                      Twist X (loop_group X) tau`
   (CHOOSE_THEN (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN
                           REWRITE_TAC[th])) THENL
   [REWRITE_TAC[canonical_twisting] THEN MESON_TAC[]; ALL_TAC] THEN
  (* (tau_n(u) * d_n v) . psi = (tau_n(u) . psi) * (d_n v . psi), with
     tau_n(u) . psi = tau_(n-p)(u . psi_(n,p)) *)
  MP_TAC(ISPECL [`X:simplicial_set`; `loop_group X`;
    `tau:int->simplex->abstract_simplex`; `n:int`; `u:abstract_simplex`]
    TWIST_MEMBER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`loop_group X`; `n - &1`;
    `twist (Twist X (loop_group X) tau) n u`;
    `abstract_face (group_simplicial_set (loop_group X)) n n v`;
    `list_init (((n - &1) - &N) + &1) (\k. &N + k)`]
    SIMPLICIAL_GROUP_ACTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  MP_TAC(SPECL [`n:int`; `&N:int`] BACK_FACE_STEP) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(ISPECL [`X:simplicial_set`; `loop_group X`;
    `tau:int->simplex->abstract_simplex`; `n:int`; `u:abstract_simplex`;
    `list_init ((n - &N) + &1) (\k. &N + k)`] TWIST_ACTION) THEN
  ASM_REWRITE_TAC[INT_ARITH `((n - p) + &1) - &1 = n - p`] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[INT_ARITH `(((n - &1) - N) + &1) - &1 = (n - N)
    - &1`] THEN
  (* d_n u . phi = u . phi, and d_n u . psi = d_(n-p) (u . psi_(n,p)) *)
  MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `&N:int`;
    `u:abstract_simplex`] FACE_ACTION_BACK) THEN
  MP_TAC(SPECL [`group_simplicial_set (loop_group X)`;
    `n:int`; `&N:int`;
    `v:abstract_simplex`] FACE_ACTION_BACK) THEN
  ASM_REWRITE_TAC[INT_POS] THEN
  REPEAT(DISCH_THEN(fun th -> REWRITE_TAC[th])) THEN
  REWRITE_TAC[INT_ARITH `(n - &1) - N = (n - N) - &1:int`] THEN
  (* the signs: (-1)^(pn) (-1)^(n-p) = (-1)^n (-1)^(p(n-1)) *)
  REWRITE_TAC[FRAG_MODULE
    `frag_cmul a (frag_cmul b x) = frag_cmul (a * b) x:generator frag`;
    FRAG_MODULE `frag_cmul a (frag_sub (frag_cmul b x)
      (frag_cmul b y)) =
                 frag_cmul (a * b) (frag_sub x y):generator frag`] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[INT_ARITH `&N * (n - &1) = &N * n - &N`;
    SIGN_POWER_ADD] THEN
  CONV_TAC INT_RING);;

(* ------------------------------------------------------------------------- *)
(* Lemma "The slants commute with the Eilenberg-Zilber maps".                *)
(* ------------------------------------------------------------------------- *)

(* Lemma slants, bp-m8.tex: for the maps (f,g,h) of eilenberg_zilber X F
   (chains P) M and the twisting perturbation delta_tau of t, and every
   generator a of C of degree p, on the chains of every degree n: f rho_a
   = R_a f, rho_a g = g R_a, h rho_a = rho_a h and delta_tau rho_a =
   rho_a delta_tau *)
let SLANTS_EILENBERG_ZILBER = prove
 (`!X gx cp cm ez p a.
     valid_simplicial_set X /\ reduced_simplicial_set X /\
     (!x. ~simplicial_member X (&1) x) /\
     gx = group_simplicial_set (loop_group X) /\
     cp = chains (product_set X gx) /\
     cm = tensor_product (chains X) (chains gx) /\
     ez = eilenberg_zilber X gx cp cm /\
     complex_member (chains X) p a
     ==> (!n x.
            x IN group_carrier (FST (complex_of cp) n)
            ==> map_frag (reduction_f ez) (n - p)
                  (pair_slant X gx p a n x) =
                tensor_slant X p a n (map_frag (reduction_f ez) n x)) /\
         (!n y.
            y IN group_carrier (FST (complex_of cm) n)
            ==> pair_slant X gx p a n (map_frag (reduction_g ez) n y) =
                map_frag (reduction_g ez) (n - p)
                  (tensor_slant X p a n y)) /\
         (!n x.
            x IN group_carrier (FST (complex_of cp) n)
            ==> map_frag (reduction_h ez) (n - p)
                  (pair_slant X gx p a n x) =
                pair_slant X gx p a (n + &1)
                  (map_frag (reduction_h ez) n x)) /\
         (!n x.
            x IN group_carrier (FST (complex_of cp) n)
            ==> map_frag (twisting_perturbation
                            (canonical_twisting X (loop_group X)) cp)
                  (n - p) (pair_slant X gx p a n x) =
                pair_slant X gx p a (n - &1)
                  (map_frag (twisting_perturbation
                               (canonical_twisting X (loop_group X)) cp)
                     n x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun t -> FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      lhs(concl th) = t)))
   [`ez:reduction`; `cm:chain_complex`; `cp:chain_complex`;
    `gx:simplicial_set`] THEN
  MP_TAC(SPEC `X:simplicial_set` LOOP_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[eilenberg_zilber; reduction; reduction_f; reduction_g;
    reduction_h] THEN
  (* all four on generators: the pairs (u,v) of the product and the
     tensors u (x) v *)
  REPEAT CONJ_TAC THEN X_GEN_TAC `n:int` THENL
   [ALL_TAC;
    MATCH_MP_TAC TENSOR_GENERATOR_INDUCT THEN
    REWRITE_TAC[MAP_FRAG_ADDITIVE; SLANTS_ADDITIVE] THEN
    CONJ_TAC THENL [SIMP_TAC[MAP_FRAG_ADDITIVE; SLANTS_ADDITIVE];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`r:int`; `q:int`; `x:generator`;
      `y:generator`] THEN
    REWRITE_TAC[CHAINS_MEMBER] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (CONJUNCTS_THEN2
      (X_CHOOSE_THEN `x':simplex` STRIP_ASSUME_TAC)
      (X_CHOOSE_THEN `y':simplex` STRIP_ASSUME_TAC))) THEN
    ASM_REWRITE_TAC[TENSOR_FRAG_CLAUSES; GENERATORS_AS_PAIRS] THEN
    MATCH_MP_TAC SLANT_EILENBERG_MACLANE THEN
    ASM_REWRITE_TAC[ABSTRACT_SIMPLEX_MEMBER];
    ALL_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC COMPLEX_CARRIER_INDUCT THEN
  REWRITE_TAC[MAP_FRAG_ADDITIVE; SLANTS_ADDITIVE] THEN
  (CONJ_TAC THENL [ALL_TAC; SIMP_TAC[MAP_FRAG_ADDITIVE;
    SLANTS_ADDITIVE]])
  THEN
  REWRITE_TAC[CHAINS_MEMBER; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`g:generator`; `z:simplex`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[PRODUCT_SET_PARTS]) THEN
  DISCH_THEN(X_CHOOSE_THEN `u:abstract_simplex` (X_CHOOSE_THEN
    `v:abstract_simplex` STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  MP_TAC(ISPECL [`X:simplicial_set`;
    `group_simplicial_set (loop_group X)`; `n:int`;
      `u:abstract_simplex`;
    `v:abstract_simplex`] (CONJUNCT1 GENERATORS_AS_PAIRS)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MAP_FIRST (fun l -> MATCH_MP_TAC l THEN ASM_REWRITE_TAC[])
   [SLANT_ALEXANDER_WHITNEY; SLANT_SHIH; SLANT_TWISTING_PERTURBATION]);;

(* ------------------------------------------------------------------------- *)
(* Corollary "The reduction of Brown is colinear".                           *)
(* ------------------------------------------------------------------------- *)

(* the coalgebra of the chains of X has the complex chains X, and that
   complex has no members of degree 1 when X has no members of
   dimension 1 *)
let SIMPLICIAL_COALGEBRA_LOW = prove
 (`!X. (!x. ~simplicial_member X (&1) x)
       ==> coalgebra_complex (simplicial_coalgebra X (chains X)) =
           chains X /\
           (!x. ~complex_member (chains X) (&1) x) /\
           degree_one_cycles (chains X)`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[simplicial_coalgebra; LET_DEF; LET_END_DEF;
    coalgebra_complex] THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[CHAINS_MEMBER; NOT_EXISTS_THM];
    SIMP_TAC[degree_one_cycles]]);;

(* Corollary browncolinear, bp-m8.tex: for every generator a of C, on the
   chains of every degree, f' rho_a = R_a f', rho_a g' = g' R_a, h' rho_a
   = rho_a h' and dl R_a = R_a dl; so nabla (dl z) = (1 (x) dl) nabla z
   for a chain z of M, where 1 (x) dl sends x' (x) z' to (-1)^|x'| x' (x)
   dl z'; and nabla is a chain map for the differential of M_t: nabla D_t
   z = D_(C (x) M_t) nabla z *)
let BROWN_COLINEAR = prove
 (`!X gx cm clgb r dl bb p a.
     valid_simplicial_set X /\ reduced_simplicial_set X /\
     (!x. ~simplicial_member X (&1) x) /\
     gx = group_simplicial_set (loop_group X) /\
     cm = tensor_product (chains X) (chains gx) /\
     twisted_eilenberg_zilber (canonical_twisting X (loop_group X)) cm =
     (r,Pert dl bb) /\
     clgb = simplicial_coalgebra X (chains X) /\
     complex_member (chains X) p a
     ==> (!n x.
            x IN group_carrier (FST (complex_of (reduction_top r)) n)
            ==> map_frag (reduction_f r) (n - p)
                  (pair_slant X gx p a n x) =
                tensor_slant X p a n (map_frag (reduction_f r) n x)) /\
         (!n y.
            y IN group_carrier (FST (complex_of (reduction_bottom r)) n)
            ==> pair_slant X gx p a n (map_frag (reduction_g r) n y) =
                map_frag (reduction_g r) (n - p)
                  (tensor_slant X p a n y)) /\
         (!n x.
            x IN group_carrier (FST (complex_of (reduction_top r)) n)
            ==> map_frag (reduction_h r) (n - p)
                  (pair_slant X gx p a n x) =
                pair_slant X gx p a (n + &1)
                  (map_frag (reduction_h r) n x)) /\
         (!n y.
            y IN group_carrier (FST (complex_of cm) n)
            ==> map_frag dl (n - p) (tensor_slant X p a n y) =
                tensor_slant X p a (n - &1) (map_frag dl n y)) /\
         (!n z.
            z IN group_carrier (FST (complex_of cm) n)
            ==> coaction_frag clgb (map_frag dl n z) =
                frag_extend (\t.
                  match t with
                    Tnpr (Deg p' x') (Deg m z') ->
                      frag_cmul (sign_power p')
                        (tensor_frag p' (m - &1) (frag_of x')
                           (map_frag dl m (frag_of z')))
                  | _ -> frag_0)
                (coaction_frag clgb z)) /\
         (!n z.
            z IN group_carrier (FST (complex_of cm) n)
            ==> coaction_frag clgb
                  (SND (complex_of (reduction_bottom r)) n z) =
                SND (complex_of (tensor_product (chains X)
                                   (reduction_bottom r))) n
                  (coaction_frag clgb z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `X:simplicial_set` LOOP_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?tau. canonical_twisting X (loop_group X) =
                      Twist X (loop_group X) tau`
  (CHOOSE_THEN (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN
    ASSUME_TAC th)) THENL
   [REWRITE_TAC[canonical_twisting] THEN MESON_TAC[]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[twisting_base; twisting_group]) THEN
  SUBGOAL_THEN `&0 <= p` ASSUME_TAC THENL
   [ASM_MESON_TAC[CHAINS_MEMBER_NONNEG]; ALL_TAC] THEN
  MAP_EVERY (fun t -> FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    lhs(concl th) = t)))
   [`gx:simplicial_set`; `cm:chain_complex`; `clgb:coalgebra`] THEN
  MP_TAC(SPECL [`X:simplicial_set`; `loop_group X`;
    `tau:int->simplex->abstract_simplex`]
    TWISTED_EILENBERG_ZILBER_MAPS) THEN
  ASM_REWRITE_TAC[PAIR_EQ; injectivity "perturbation"] THEN
  DISCH_THEN(X_CHOOSE_THEN `r0:reduction` (X_CHOOSE_THEN
    `dl0:linear_map` (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 SUBST_ALL_TAC
      (CONJUNCTS_THEN2 SUBST_ALL_TAC SUBST_ALL_TAC)) STRIP_ASSUME_TAC)))
    THEN
  MP_TAC(SPEC `Twist X (loop_group X) tau`
    VALID_TWISTED_EILENBERG_ZILBER) THEN
  ASM_REWRITE_TAC[twisting_base; twisting_group; PAIR_EQ;
    injectivity "perturbation"] THEN
  DISCH_THEN(X_CHOOSE_THEN `r1:reduction` (X_CHOOSE_THEN
    `dl1:linear_map` (CONJUNCTS_THEN2 ASSUME_TAC
      STRIP_ASSUME_TAC))) THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN (SUBST_ALL_TAC o SYM) o check (fun th ->
    concl th = `r0:reduction = r1 /\ dl0:linear_map = dl1`)) THEN
  SUBGOAL_THEN `valid_simplicial_set gx` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!n. group_carrier (FST (complex_of (reduction_top r0)) n) =
         group_carrier (FST (complex_of (chains (product_set X
           gx))) n)) /\
    (!n. group_carrier (FST (complex_of (reduction_bottom r0)) n) =
         group_carrier (FST (complex_of cm) n))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[CARRIER_COMPLEX_OF; PERTURBED_COMPLEX_PARTS;
      CHAINS_MEMBER] THEN
    UNDISCH_TAC `simplicial_member (twisted_product (Twist X
      (loop_group X)
      tau)) = simplicial_member (product_set X (group_simplicial_set
      (loop_group X)))` THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  (* the first four claims, for every generator *)
  SUBGOAL_THEN
   `!p1 a1. complex_member (chains X) p1 a1
     ==> (!n x.
            x IN group_carrier (FST (complex_of
              (chains (product_set X gx))) n)
            ==> map_frag (reduction_f r0) (n - p1)
                  (pair_slant X gx p1 a1 n x) =
                tensor_slant X p1 a1 n (map_frag (reduction_f
                  r0) n x)) /\
         (!n y.
            y IN group_carrier (FST (complex_of cm) n)
            ==> pair_slant X gx p1 a1 n (map_frag
              (reduction_g r0) n y) =
                map_frag (reduction_g r0) (n - p1)
                  (tensor_slant X p1 a1 n y)) /\
         (!n x.
            x IN group_carrier (FST (complex_of
              (chains (product_set X gx))) n)
            ==> map_frag (reduction_h r0) (n - p1)
                  (pair_slant X gx p1 a1 n x) =
                pair_slant X gx p1 a1 (n + &1)
                  (map_frag (reduction_h r0) n x)) /\
         (!n y.
            y IN group_carrier (FST (complex_of cm) n)
            ==> map_frag dl0 (n - p1) (tensor_slant X p1 a1 n y) =
                tensor_slant X p1 a1 (n - &1) (map_frag dl0 n y))`
  (LABEL_TAC "S") THENL
   [MAP_EVERY X_GEN_TAC [`p1:int`; `a1:generator`] THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 <= p1` ASSUME_TAC THENL
     [ASM_MESON_TAC[CHAINS_MEMBER_NONNEG]; ALL_TAC] THEN
    MP_TAC(ISPECL [`chains (product_set X gx)`; `cm:chain_complex`;
      `alexander_whitney X gx (chains (product_set X gx)) cm`;
      `eilenberg_maclane cm (chains (product_set X gx))`;
      `shih_homotopy X gx (chains (product_set X gx))`;
      `twisting_perturbation (Twist X (loop_group X) tau)
         (chains (product_set X gx))`;
      `base_dimension_bound`;
      `\n x. pair_slant X gx p1 a1 n x`;
      `\n y. tensor_slant X p1 a1 n y`;
      `--p1:int`] PERTURBATION_NATURAL) THEN
    REWRITE_TAC[INT_ARITH `n + --p:int = n - p`] THEN
    ANTS_TAC THENL
     [MP_TAC(SPECL [`X:simplicial_set`; `gx:simplicial_set`]
        VALID_EILENBERG_ZILBER) THEN
      MP_TAC(SPEC `Twist X (loop_group X) tau`
        VALID_TWISTING_PERTURBATION) THEN
      MP_TAC(ISPECL [`X:simplicial_set`; `gx:simplicial_set`;
        `chains (product_set X gx)`; `cm:chain_complex`;
        `eilenberg_zilber X gx (chains (product_set X gx))
          cm`; `p1:int`;
        `a1:generator`] SLANTS_EILENBERG_ZILBER) THEN
      ASM_REWRITE_TAC[twisting_base; twisting_group; eilenberg_zilber;
        reduction; reduction_f; reduction_g; reduction_h] THEN
      REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[SLANTS_ADDITIVE] THEN
      CONJ_TAC THEN REPEAT STRIP_TAC THENL
       [MATCH_MP_TAC PAIR_SLANT_CARRIER THEN ASM_REWRITE_TAC[];
        EXPAND_TAC "cm" THEN MATCH_MP_TAC TENSOR_SLANT_CARRIER THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC
      "N2") (CONJUNCTS_THEN2 (LABEL_TAC "N3") (CONJUNCTS_THEN2
      (LABEL_TAC "N4") (LABEL_TAC "N5"))))) THEN
    REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [SUBGOAL_THEN `pair_slant X gx p1 a1 n x IN group_carrier (FST
        (complex_of (chains (product_set X gx))) (n - p1))` ASSUME_TAC
      THENL [MATCH_MP_TAC PAIR_SLANT_CARRIER THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      FIRST_X_ASSUM((fun th -> SIMP_TAC[th; ASSUME `x IN group_carrier
        (FST (complex_of (chains (product_set X gx))) n)`; ASSUME
        `pair_slant X gx p1 a1 n x IN group_carrier (FST
        (complex_of (chains (product_set X gx))) (n - p1))`]) o check
        (fun th -> can (find_term ((=) `reduction_f r0`)) (concl th)))
        THEN
      USE_THEN "N2" (fun th -> ASM_SIMP_TAC[th]);
      SUBGOAL_THEN `tensor_slant X p1 a1 n y IN group_carrier (FST
        (complex_of cm) (n - p1))` ASSUME_TAC
      THENL [EXPAND_TAC "cm" THEN MATCH_MP_TAC TENSOR_SLANT_CARRIER THEN
        ASM_REWRITE_TAC[]; ALL_TAC] THEN
      FIRST_X_ASSUM((fun th -> SIMP_TAC[th; ASSUME `y IN group_carrier
        (FST (complex_of cm) n)`; ASSUME
        `tensor_slant X p1 a1 n y IN group_carrier (FST
        (complex_of cm) (n - p1))`]) o check
        (fun th -> can (find_term ((=) `reduction_g r0`)) (concl th)))
        THEN
      USE_THEN "N3" (fun th -> ASM_SIMP_TAC[th]);
      SUBGOAL_THEN `pair_slant X gx p1 a1 n x IN group_carrier (FST
        (complex_of (chains (product_set X gx))) (n - p1))` ASSUME_TAC
      THENL [MATCH_MP_TAC PAIR_SLANT_CARRIER THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      FIRST_X_ASSUM((fun th -> SIMP_TAC[th; ASSUME `x IN group_carrier
        (FST (complex_of (chains (product_set X gx))) n)`; ASSUME
        `pair_slant X gx p1 a1 n x IN group_carrier (FST
        (complex_of (chains (product_set X gx))) (n - p1))`]) o check
        (fun th -> can (find_term ((=) `reduction_h r0`)) (concl th)))
        THEN
      USE_THEN "N4" (fun th -> ASM_SIMP_TAC[th]);
      SUBGOAL_THEN `tensor_slant X p1 a1 n y IN group_carrier (FST
        (complex_of cm) (n - p1))` ASSUME_TAC
      THENL [EXPAND_TAC "cm" THEN MATCH_MP_TAC TENSOR_SLANT_CARRIER THEN
        ASM_REWRITE_TAC[]; ALL_TAC] THEN
      FIRST_X_ASSUM((fun th -> SIMP_TAC[th; ASSUME `y IN group_carrier
        (FST (complex_of cm) n)`; ASSUME
        `tensor_slant X p1 a1 n y IN group_carrier (FST
        (complex_of cm) (n - p1))`]) o check
        (fun th -> can (find_term ((=) `dl0:linear_map`)) (lhs(snd(
          dest_imp(snd(strip_forall(concl th))))))))
        THEN
      USE_THEN "N5" (fun th -> ASM_SIMP_TAC[th])];
    ALL_TAC] THEN
  USE_THEN "S" (fun th -> REWRITE_TAC[MP (SPECL [`p:int`; `a:generator`]
    th) (ASSUME `complex_member (chains X) p a`)]) THEN
  (* the facts on C, M and the coaction *)
  MP_TAC(SPEC `X:simplicial_set` SIMPLICIAL_COALGEBRA_LOW) THEN
  MP_TAC(SPEC `X:simplicial_set` VALID_SIMPLICIAL_COALGEBRA) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `valid_complex (chains X) /\ valid_complex cm /\
                valid_complex (reduction_bottom r0)` STRIP_ASSUME_TAC
  THENL
   [ASM_SIMP_TAC[VALID_CHAINS] THEN CONJ_TAC THENL
     [EXPAND_TAC "cm" THEN MATCH_MP_TAC VALID_TENSOR_PRODUCT THEN
      ASM_SIMP_TAC[VALID_CHAINS];
      ASM_MESON_TAC[VALID_REDUCTION_COMPLEXES]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`X:simplicial_set`; `clgb:coalgebra`]
    COACTION_COMPONENTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "B1") (LABEL_TAC "B2")) THEN
  SUBGOAL_THEN
   `!n z. z IN group_carrier (FST (complex_of cm) n)
          ==> coaction_frag clgb z IN group_carrier (FST (complex_of
                (tensor_product (chains X) cm)) n)`
  (LABEL_TAC "CC") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`clgb:coalgebra`; `chains gx`; `n:int`;
      `z:generator frag`] COACTION_CARRIER) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [(* nabla (dl z) = (1 (x) dl) nabla z *)
    REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[GSYM FRAG_SUB_EQ_ZERO] THEN
    SUBGOAL_THEN `map_frag dl0 n z IN group_carrier (FST (complex_of cm)
                    (n - &1))` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`dl0:linear_map`; `cm:chain_complex`;
        `cm:chain_complex`; `n:int`; `z:generator frag`]
        MAP_FRAG_CARRIER_MEMBERS) THEN
      ASM_REWRITE_TAC[INT_ARITH `n + -- &1 = n - &1`];
      ALL_TAC] THEN
    USE_THEN "B2" (MATCH_MP_TAC o SPEC `n - &1`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC CARRIER_FRAG_SUB THEN CONJ_TAC THENL
       [USE_THEN "CC" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC ONE_TENSOR_CARRIER THEN ASM_REWRITE_TAC[] THEN
        USE_THEN "CC" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`p1:int`; `a1:generator`] THEN DISCH_TAC THEN
    REWRITE_TAC[COACTION_MAPS_LINEAR] THEN
    MP_TAC(ISPECL [`chains X`; `cm:chain_complex`; `dl0:linear_map`;
      `n:int`; `p1:int`; `a1:generator`; `coaction_frag clgb z`]
      LEFT_COMPONENT_ONE_TENSOR) THEN
    ANTS_TAC THENL [USE_THEN "CC" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "B1" (fun th -> MP_TAC(SPECL [`n:int`; `p1:int`;
      `a1:generator`; `z:generator frag`] th) THEN
      MP_TAC(SPECL [`n - &1`; `p1:int`; `a1:generator`;
        `map_frag dl0 n z`] th)) THEN
    REPEAT(ANTS_TAC THENL
      [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC]) THEN
    USE_THEN "S" (fun th -> MP_TAC(SPECL [`n:int`; `z:generator frag`]
      (CONJUNCT2(CONJUNCT2(CONJUNCT2(MP (SPECL [`p1:int`;
        `a1:generator`]
      th) (ASSUME `complex_member (chains X) p1 a1`))))))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[MAP_FRAG_CMUL; FRAG_CMUL_CMUL;
      FRAG_SUB_EQ_ZERO] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[INT_ARITH `p * (n - &1) = p * n - p:int`;
      SIGN_POWER_ADD] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  (* nabla D_t z = D_(C (x) M_t) nabla z *)
  DISCH_THEN(LABEL_TAC "C5") THEN
  SUBGOAL_THEN `valid_complex (perturbed_complex cm dl0)`
    ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!m z. z IN group_carrier (FST (complex_of cm) m)
          ==> SND (complex_of (perturbed_complex cm dl0)) m z =
              frag_add (SND (complex_of cm) m z) (map_frag dl0 m z)`
  (LABEL_TAC "DT") THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC PERTURBED_DIFFERENTIAL THEN
    MP_TAC(ISPECL [`cm:chain_complex`; `dl0:linear_map`]
      PERTURBED_COMPLEX_PARTS) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  USE_THEN "DT" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME
    `z IN group_carrier (FST (complex_of cm) n)`)]) THEN
  USE_THEN "C5" (fun th -> REWRITE_TAC[COACTION_MAPS_LINEAR; MATCH_MP th
    (ASSUME `z IN group_carrier (FST (complex_of cm) n)`)]) THEN
  MP_TAC(ISPECL [`chains X`; `cm:chain_complex`;
    `perturbed_complex cm dl0`; `dl0:linear_map`; `n:int`;
    `coaction_frag clgb z`] TENSOR_PERTURBED_DIFFERENTIAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[PERTURBED_COMPLEX_PARTS] THEN
    USE_THEN "CC" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`X:simplicial_set`; `clgb:coalgebra`; `n:int`;
    `z:generator frag`] COACTION_CHAIN_MAP) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The cobar construction of C, and the maps and filtrations on the chains  *)
(* of Omega (x) N (running text of "The effective homology of the loop      *)
(* space").                                                                  *)
(* ------------------------------------------------------------------------- *)

(* running text, bp-m8.tex: w |> y, the bilinear map that sends a word w
   (of degree e) and a generator x' (x) z' of tensor_product C M to [w |
   x'] (x) z' when |x'| >= 1, and to 0 otherwise *)
let cobar_append_frag = new_definition
  `cobar_append_frag w y =
     frag_extend (\v.
       match v with
         Allp l ->
           frag_extend (\t.
             match t with
               Tnpr (Deg p x') (Deg m z') ->
                 if &1 <= p
                 then tensor_frag (cobar_word_degree l + (p - &1)) m
                        (cobar_suffix_frag p (frag_of x')
                           (frag_of (Allp l)))
                        (frag_of z')
                 else frag_0
             | _ -> frag_0) y
       | _ -> frag_0) w`;;

(* running text, bp-m8.tex: w |>_2 y, the bilinear map that sends a word
   w and a generator a (x) (b (x) z') of tensor_product C (tensor_product
   C M) to [w | a | b] (x) z' when |a| >= 1 and |b| >= 1, and to 0
   otherwise *)
let cobar_append2_frag = new_definition
  `cobar_append2_frag w y =
     frag_extend (\v.
       match v with
         Allp l ->
           frag_extend (\t.
             match t with
               Tnpr (Deg p a) (Deg k u) ->
                 (match u with
                    Tnpr (Deg q b) (Deg m z') ->
                      if &1 <= p /\ &1 <= q
                      then tensor_frag
                             ((cobar_word_degree l + (p - &1)) +
                              (q - &1)) m
                             (cobar_suffix_frag q (frag_of b)
                                (cobar_suffix_frag p (frag_of a)
                                   (frag_of (Allp l))))
                             (frag_of z')
                      else frag_0
                  | _ -> frag_0)
             | _ -> frag_0) y
       | _ -> frag_0) w`;;

(* running text, bp-m8.tex: the chains of Omega (x) N whose support
   consists of generators [c_1 | ... | c_j] (x) z with j <= k *)
let cobar_length_filtration = new_definition
  `cobar_length_filtration k =
     {c | !t. t IN frag_support c
              ==> ?e l m z. t = Tnpr (Deg e (Allp l)) (Deg m z) /\
                            &(LENGTH l) <= k}`;;

(* running text, bp-m8.tex: the chains of Omega (x) N whose support
   consists of generators w (x) z with |z| <= k (the members of N have a
   degree of at least 0, which is part of the condition here, so that a
   chain in the filtration with k < 0 is 0) *)
let right_degree_filtration = new_definition
  `right_degree_filtration k =
     {c | !t. t IN frag_support c
              ==> ?e w m z. t = Tnpr (Deg e w) (Deg m z) /\
                            &0 <= m /\ m <= k}`;;

(* running text, bp-m8.tex: cobar_length_filtration has the properties of
   Lemma filtration (a) (as LEFT_FILTRATION_CLOSED), and a chain in it
   with k < 0 is 0 *)
let COBAR_LENGTH_FILTRATION_CLOSED = prove
 (`(!k. frag_0 IN cobar_length_filtration k) /\
   (!k x y. x IN cobar_length_filtration k /\
            y IN cobar_length_filtration k
            ==> frag_add x y IN cobar_length_filtration k /\
                frag_sub x y IN cobar_length_filtration k) /\
   (!k c x. x IN cobar_length_filtration k
            ==> frag_cmul c x IN cobar_length_filtration k /\
                frag_neg x IN cobar_length_filtration k) /\
   (!k k' x. k <= k' /\ x IN cobar_length_filtration k
             ==> x IN cobar_length_filtration k') /\
   (!k (f:A->generator frag) c.
      (!g. g IN frag_support c ==> f g IN cobar_length_filtration k)
      ==> frag_extend f c IN cobar_length_filtration k) /\
   (!k x. k < &0 /\ x IN cobar_length_filtration k ==> x = frag_0)`,
  REWRITE_TAC[cobar_length_filtration; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[FRAG_SUPPORT_0; NOT_IN_EMPTY];
    MP_TAC(ISPEC `\t. ?e l m z. t = Tnpr (Deg e (Allp l)) (Deg m z) /\
                                &(LENGTH l) <= k`
      FRAG_SUPPORT_PREDICATE_CLOSED) THEN
    REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_ACCEPT_TAC o el 1 o CONJUNCTS);
    MP_TAC(ISPEC `\t. ?e l m z. t = Tnpr (Deg e (Allp l)) (Deg m z) /\
                                &(LENGTH l) <= k`
      FRAG_SUPPORT_PREDICATE_CLOSED) THEN
    REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_ACCEPT_TAC o el 2 o CONJUNCTS);
    MESON_TAC[INT_LE_TRANS];
    MP_TAC(ISPEC `\t. ?e l m z. t = Tnpr (Deg e (Allp l)) (Deg m z) /\
                                &(LENGTH l) <= k`
      FRAG_SUPPORT_PREDICATE_CLOSED) THEN
    REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_ACCEPT_TAC o el 3 o CONJUNCTS);
    STRIP_TAC THEN REWRITE_TAC[GSYM FRAG_SUPPORT_EQ_EMPTY] THEN
    REWRITE_TAC[EXTENSION; NOT_IN_EMPTY] THEN
      X_GEN_TAC `t:generator` THEN
    DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `t:generator`) THEN
    ASM_REWRITE_TAC[NOT_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`e:int`; `l:graded_generator list`; `m:int`;
                         `z:generator`] THEN
    MP_TAC(SPEC `LENGTH (l:graded_generator list)` INT_POS) THEN
    ASM_ARITH_TAC]);;

(* running text, bp-m8.tex: right_degree_filtration has the properties of
   Lemma filtration (a) (as LEFT_FILTRATION_CLOSED), and a chain in it
   with k < 0 is 0 *)
let RIGHT_DEGREE_FILTRATION_CLOSED = prove
 (`(!k. frag_0 IN right_degree_filtration k) /\
   (!k x y. x IN right_degree_filtration k /\
            y IN right_degree_filtration k
            ==> frag_add x y IN right_degree_filtration k /\
                frag_sub x y IN right_degree_filtration k) /\
   (!k c x. x IN right_degree_filtration k
            ==> frag_cmul c x IN right_degree_filtration k /\
                frag_neg x IN right_degree_filtration k) /\
   (!k k' x. k <= k' /\ x IN right_degree_filtration k
             ==> x IN right_degree_filtration k') /\
   (!k (f:A->generator frag) c.
      (!g. g IN frag_support c ==> f g IN right_degree_filtration k)
      ==> frag_extend f c IN right_degree_filtration k) /\
   (!k x. k < &0 /\ x IN right_degree_filtration k ==> x = frag_0)`,
  REWRITE_TAC[right_degree_filtration; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[FRAG_SUPPORT_0; NOT_IN_EMPTY];
    MP_TAC(ISPEC `\t. ?e w m z. t = Tnpr (Deg e w) (Deg m z) /\
                                &0 <= m /\ m <= k`
      FRAG_SUPPORT_PREDICATE_CLOSED) THEN
    REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_ACCEPT_TAC o el 1 o CONJUNCTS);
    MP_TAC(ISPEC `\t. ?e w m z. t = Tnpr (Deg e w) (Deg m z) /\
                                &0 <= m /\ m <= k`
      FRAG_SUPPORT_PREDICATE_CLOSED) THEN
    REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_ACCEPT_TAC o el 2 o CONJUNCTS);
    MESON_TAC[INT_LE_TRANS];
    MP_TAC(ISPEC `\t. ?e w m z. t = Tnpr (Deg e w) (Deg m z) /\
                                &0 <= m /\ m <= k`
      FRAG_SUPPORT_PREDICATE_CLOSED) THEN
    REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_ACCEPT_TAC o el 3 o CONJUNCTS);
    STRIP_TAC THEN REWRITE_TAC[GSYM FRAG_SUPPORT_EQ_EMPTY] THEN
    REWRITE_TAC[EXTENSION; NOT_IN_EMPTY] THEN
      X_GEN_TAC `t:generator` THEN
    DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `t:generator`) THEN
    ASM_REWRITE_TAC[NOT_EXISTS_THM] THEN ASM_ARITH_TAC]);;

(* ========================================================================= *)
(* Proofs for proof/loop_spaces.ml: SLANTS_EILENBERG_ZILBER,                 *)
(* BROWN_COLINEAR, LOOP_COBAR_DIFFERENTIAL, COBAR_TWISTING_PERTURBATION and  *)
(* COBAR_TWISTED_COMPLEXES, with their helpers.                              *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The cobar construction of C (running text of "The effective homology of  *)
(* the loop space").                                                         *)
(* ------------------------------------------------------------------------- *)

(* running text, bp-m8.tex: clgb is a valid coalgebra and Omega a valid
   complex, with the differential d_v + d_h; its words have letters of a
   degree of at least 2, so [] is the only word of degree 0; and for a
   word w of degree e and a chain x of C of a degree d of at least 2,
   d_Omega [w | x] = - [d_Omega w | x] - (-1)^e [w | d x] - [w | Delta x]
   (equation dcobar) *)
let LOOP_COBAR_DIFFERENTIAL = prove
 (`!X clgb cob.
     valid_simplicial_set X /\ reduced_simplicial_set X /\
     (!x. ~simplicial_member X (&1) x) /\
     clgb = simplicial_coalgebra X (chains X) /\ cob = cobar clgb
     ==> valid_coalgebra clgb /\ valid_complex cob /\
         (!n x. x IN group_carrier (FST (complex_of cob) n)
                ==> SND (complex_of cob) n x =
                    frag_add
                      (SND (complex_of (vertical_cobar (chains X))) n x)
                      (map_frag (horizontal_cobar_differential
                                   (vertical_cobar (chains X)) clgb) n
                         x)) /\
         (!n l. complex_member cob n (Allp l)
                ==> ALL (\y. match y with Deg d u -> &2 <= d) l) /\
         (!w. complex_member cob (&0) w <=> w = Allp []) /\
         (!d e x l.
            &2 <= d /\ x IN group_carrier (FST (complex_of
              (chains X)) d) /\
            complex_member cob e (Allp l)
            ==> SND (complex_of cob) (e + (d - &1))
                  (cobar_suffix_frag d x (frag_of (Allp l))) =
                frag_sub
                  (frag_sub
                     (frag_neg (cobar_suffix_frag d x
                        (SND (complex_of cob) e (frag_of (Allp l)))))
                     (frag_cmul (sign_power e)
                        (cobar_suffix_frag (d - &1)
                           (SND (complex_of (chains X)) d x)
                           (frag_of (Allp l)))))
                  (cobar_suffix2_frag (map_frag (coproduct clgb) d x)
                     (frag_of (Allp l))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SIMPLICIAL_COALGEBRA_LOW) THEN
  SUBGOAL_THEN `valid_coalgebra clgb /\
                coalgebra_complex clgb = chains X`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[VALID_SIMPLICIAL_COALGEBRA]; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    lhs(concl th) = `clgb:coalgebra`)) THEN
  SUBGOAL_THEN `valid_complex (chains X)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[VALID_CHAINS]; ALL_TAC] THEN
  SUBGOAL_THEN `valid_complex cob` ASSUME_TAC THENL
   [ASM_MESON_TAC[VALID_COBAR]; ALL_TAC] THEN
  SUBGOAL_THEN `perturbed_complex (vertical_cobar (chains X))
                  (horizontal_cobar_differential
                     (vertical_cobar (chains X)) clgb) = cob`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[cobar; cobar_of_vertical]; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    concl th = `cob = cobar clgb`)) THEN
  MP_TAC(SPEC `clgb:coalgebra` HORIZONTAL_COBAR_MAP) THEN
  MP_TAC(SPEC `chains X` VALID_VERTICAL_COBAR) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`vertical_cobar (chains X)`;
    `horizontal_cobar_differential (vertical_cobar (chains X)) clgb`]
    PERTURBED_COMPLEX_PARTS) THEN
  ASM_REWRITE_TAC[HORIZONTAL_COBAR_CLAUSES] THEN STRIP_TAC THEN
  SUBGOAL_THEN `complex_member cob = complex_member (vertical_cobar
                  (chains X))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n x. x IN group_carrier (FST (complex_of cob) n)
          ==> SND (complex_of cob) n x =
              frag_add
                (SND (complex_of (vertical_cobar (chains X))) n x)
                (map_frag (horizontal_cobar_differential
                             (vertical_cobar (chains X)) clgb) n x)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV)
      [SYM(check (fun th -> rhs(concl th) = `cob:chain_complex`) th)])
      THEN
    MATCH_MP_TAC PERTURBED_DIFFERENTIAL THEN
    ASM_SIMP_TAC[] THEN
    UNDISCH_TAC `x IN group_carrier (FST (complex_of cob) n)` THEN
    ASM_REWRITE_TAC[CARRIER_COMPLEX_OF];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n l. complex_member cob n (Allp l)
                ==> ALL (\y. match y with Deg d u -> &2 <= d) l`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VERTICAL_COBAR_MEMBER; injectivity "generator"] THEN
    REPEAT GEN_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `l':graded_generator list`
      (CONJUNCTS_THEN2 SUBST_ALL_TAC MP_TAC)) THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    MATCH_MP_TAC MONO_ALL THEN
    MATCH_MP_TAC(MESON[cases "graded_generator"]
     `(!d u. P (Deg d u) ==> Q (Deg d u)) ==> !y. P y ==> Q y`) THEN
    REWRITE_TAC[] THEN REPEAT GEN_TAC THEN
    ASM_CASES_TAC `d = &1` THEN ASM_REWRITE_TAC[] THEN
    POP_ASSUM MP_TAC THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [GEN_TAC THEN EQ_TAC THENL
     [DISCH_TAC THEN
      FIRST_ASSUM(X_CHOOSE_THEN `l:graded_generator list`
        (CONJUNCTS_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC) o
        REWRITE_RULE[VERTICAL_COBAR_MEMBER]) THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`&0`; `l:graded_generator
        list`]) THEN
      ASM_REWRITE_TAC[VERTICAL_COBAR_MEMBER;
        injectivity "generator"] THEN
      TRY(ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC]) THEN
      DISCH_THEN(MP_TAC o CONJUNCT1 o MATCH_MP
        COBAR_WORD_LETTER_BOUND) THEN
      ASM_REWRITE_TAC[INT_OF_NUM_LE; LE; LENGTH_EQ_NIL];
      DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[VERTICAL_COBAR_MEMBER; injectivity "generator";
        UNWIND_THM1; ALL; COBAR_WORD_DEGREE_CLAUSES]];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `frag_of (Allp l) IN group_carrier (FST
    (complex_of cob) e)
                /\ &1 <= d /\ complex_member (vertical_cobar
                  (chains X)) e
                  (Allp l)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FRAG_OF_CARRIER] THEN
    UNDISCH_TAC `&2 <= d` THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`chains X`; `d:int`; `e:int`; `x:generator frag`;
    `l:graded_generator list`] COBAR_SUFFIX_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!k y. y IN group_carrier (FST (complex_of
                  (vertical_cobar (chains X))) k)
                ==> y IN group_carrier (FST (complex_of cob) k)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[CARRIER_COMPLEX_OF]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(CONJUNCT1 COBAR_WORDS_SUFFIX) THEN
  DISCH_THEN(MP_TAC o SPECL [`chains X`; `d:int`; `e:int`;
    `x:generator frag`; `l:graded_generator list`]) THEN
  MP_TAC(CONJUNCT2 COBAR_WORDS_SUFFIX) THEN
  DISCH_THEN(MP_TAC o SPECL [`clgb:coalgebra`; `d:int`; `e:int`;
    `x:generator frag`; `l:graded_generator list`]) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  REWRITE_TAC[COBAR_SUFFIX_FRAG_LINEAR] THEN CONV_TAC FRAG_MODULE);;

(* ------------------------------------------------------------------------- *)
(* Lemma "The twisting by the cobar construction".                           *)
(* ------------------------------------------------------------------------- *)

(* the definition of cobar_twisting_perturbation: its action on the
   chains does not depend on the complex c *)
let COBAR_TWISTING_PERTURBATION_FRAG = prove
 (`!clgb c c'. map_frag (cobar_twisting_perturbation clgb c) =
               map_frag (cobar_twisting_perturbation clgb c')`,
  REWRITE_TAC[cobar_twisting_perturbation; FUN_EQ_THM] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[MAP_ON_GENERATORS_PARTS]);;

(* the cobar construction has the members of the vertical cobar complex *)
let COBAR_MEMBER_VERTICAL = prove
 (`!clgb. complex_member (cobar clgb) =
          complex_member (vertical_cobar (coalgebra_complex clgb))`,
  REWRITE_TAC[cobar; cobar_of_vertical; PERTURBED_COMPLEX_PARTS]);;

(* running text before Lemma cobarpert, bp-m8.tex: w |> y is bilinear *)
let COBAR_APPEND_LINEAR = prove
 (`(!w. cobar_append_frag w frag_0 = frag_0) /\
   (!y. cobar_append_frag frag_0 y = frag_0) /\
   (!w y1 y2. cobar_append_frag w (frag_add y1 y2) =
              frag_add (cobar_append_frag w y1)
                (cobar_append_frag w y2)) /\
   (!w y1 y2. cobar_append_frag w (frag_sub y1 y2) =
              frag_sub (cobar_append_frag w y1)
                (cobar_append_frag w y2)) /\
   (!w k y. cobar_append_frag w (frag_cmul k y) =
            frag_cmul k (cobar_append_frag w y)) /\
   (!w1 w2 y. cobar_append_frag (frag_add w1 w2) y =
              frag_add (cobar_append_frag w1 y)
                (cobar_append_frag w2 y)) /\
   (!w1 w2 y. cobar_append_frag (frag_sub w1 w2) y =
              frag_sub (cobar_append_frag w1 y)
                (cobar_append_frag w2 y)) /\
   (!k w y. cobar_append_frag (frag_cmul k w) y =
            frag_cmul k (cobar_append_frag w y))`,
  SUBGOAL_THEN
   `!w y. cobar_append_frag w y =
          frag_extend (\v. frag_extend (\t.
            match v with
              Allp l ->
                (match t with
                   Tnpr (Deg p x') (Deg m z') ->
                     if &1 <= p
                     then tensor_frag (cobar_word_degree l + (p - &1)) m
                            (cobar_suffix_frag p (frag_of x')
                               (frag_of (Allp l)))
                            (frag_of z')
                     else frag_0
                 | _ -> frag_0)
            | _ -> frag_0) y) w`
  (fun th -> REWRITE_TAC[th]) THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[cobar_append_frag] THEN
    MATCH_MP_TAC FRAG_EXTEND_EQ THEN X_GEN_TAC `v:generator` THEN
    DISCH_TAC THEN BETA_TAC THEN
    MP_TAC(ISPEC `v:generator` (CONJUNCT1 (cases "generator"))) THEN
    STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN
    CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV
      GENERATOR_CONSTRUCTORS)) THEN
    REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC FRAG_EXTEND_EQ_0 THEN REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[FRAG_EXTEND_0; FRAG_EXTEND_ADD; FRAG_EXTEND_SUB;
    FRAG_EXTEND_CMUL; FRAG_EXTEND_POINTWISE] THEN
  GEN_TAC THEN MATCH_MP_TAC FRAG_EXTEND_EQ_0 THEN REWRITE_TAC[]);;

(* running text before Lemma cobarpert, bp-m8.tex: w |>_2 y is
   bilinear *)
let COBAR_APPEND2_LINEAR = prove
 (`(!w. cobar_append2_frag w frag_0 = frag_0) /\
   (!y. cobar_append2_frag frag_0 y = frag_0) /\
   (!w y1 y2. cobar_append2_frag w (frag_add y1 y2) =
              frag_add (cobar_append2_frag w y1)
                (cobar_append2_frag w y2)) /\
   (!w y1 y2. cobar_append2_frag w (frag_sub y1 y2) =
              frag_sub (cobar_append2_frag w y1)
                (cobar_append2_frag w y2)) /\
   (!w k y. cobar_append2_frag w (frag_cmul k y) =
            frag_cmul k (cobar_append2_frag w y)) /\
   (!w1 w2 y. cobar_append2_frag (frag_add w1 w2) y =
              frag_add (cobar_append2_frag w1 y)
                (cobar_append2_frag w2 y)) /\
   (!w1 w2 y. cobar_append2_frag (frag_sub w1 w2) y =
              frag_sub (cobar_append2_frag w1 y)
                (cobar_append2_frag w2 y)) /\
   (!k w y. cobar_append2_frag (frag_cmul k w) y =
            frag_cmul k (cobar_append2_frag w y))`,
  SUBGOAL_THEN
   `!w y. cobar_append2_frag w y =
          frag_extend (\v. frag_extend (\t.
            match v with
              Allp l ->
                (match t with
                   Tnpr (Deg p a) (Deg k u) ->
                     (match u with
                        Tnpr (Deg q b) (Deg m z') ->
                          if &1 <= p /\ &1 <= q
                          then tensor_frag
                                 ((cobar_word_degree l + (p - &1)) +
                                  (q - &1)) m
                                 (cobar_suffix_frag q (frag_of b)
                                    (cobar_suffix_frag p (frag_of a)
                                       (frag_of (Allp l))))
                                 (frag_of z')
                          else frag_0
                      | _ -> frag_0)
                 | _ -> frag_0)
            | _ -> frag_0) y) w`
  (fun th -> REWRITE_TAC[th]) THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[cobar_append2_frag] THEN
    MATCH_MP_TAC FRAG_EXTEND_EQ THEN X_GEN_TAC `v:generator` THEN
    DISCH_TAC THEN BETA_TAC THEN
    MP_TAC(ISPEC `v:generator` (CONJUNCT1 (cases "generator"))) THEN
    STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN
    CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV
      GENERATOR_CONSTRUCTORS)) THEN
    REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC FRAG_EXTEND_EQ_0 THEN REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[FRAG_EXTEND_0; FRAG_EXTEND_ADD; FRAG_EXTEND_SUB;
    FRAG_EXTEND_CMUL; FRAG_EXTEND_POINTWISE] THEN
  GEN_TAC THEN MATCH_MP_TAC FRAG_EXTEND_EQ_0 THEN REWRITE_TAC[]);;

(* running text before Lemma cobarpert, bp-m8.tex: for a chain w of
   words of degree e and a chain u of degree p, w |> (u (x) v) =
   [w | u] (x) v when p >= 1, and 0 otherwise *)
let COBAR_APPEND_TENSOR = prove
 (`!c e w p m u v.
     w IN group_carrier (FST (complex_of (vertical_cobar c)) e)
     ==> cobar_append_frag w (tensor_frag p m u v) =
         if &1 <= p
         then tensor_frag (e + (p - &1)) m (cobar_suffix_frag p u w) v
         else frag_0`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN
  SPEC_TAC(`w:generator frag`,`w:generator frag`) THEN
  MATCH_MP_TAC COMPLEX_CARRIER_INDUCT THEN
  REWRITE_TAC[COBAR_APPEND_LINEAR; COBAR_SUFFIX_FRAG_CLAUSES;
    TENSOR_FRAG_CLAUSES] THEN
  (CONJ_TAC THENL [ALL_TAC; SIMP_TAC[] THEN CONV_TAC FRAG_MODULE]) THEN
  REWRITE_TAC[VERTICAL_COBAR_MEMBER] THEN X_GEN_TAC `g:generator` THEN
  DISCH_THEN(X_CHOOSE_THEN `l:graded_generator list`
    STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`v:generator frag`,`v:generator frag`) THEN
  SPEC_TAC(`u:generator frag`,`u:generator frag`) THEN
  BILINEAR_INDUCT_TAC [COBAR_APPEND_LINEAR; COBAR_SUFFIX_FRAG_CLAUSES;
    TENSOR_FRAG_CLAUSES] THEN
  REWRITE_TAC[TENSOR_FRAG_CLAUSES; cobar_append_frag;
    FRAG_EXTEND_OF] THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV
    GENERATOR_CONSTRUCTORS)) THEN
  ASM_REWRITE_TAC[]);;

(* running text before Lemma cobarpert, bp-m8.tex: [w | D], for a chain D
   of c (x) c' of degree p < 2, is 0 (it has no terms a (x) b with |a| >=
   1 and |b| >= 1) *)
let COBAR_SUFFIX2_LOW = prove
 (`!c c' p D w.
     D IN group_carrier (FST (complex_of (tensor_product c c')) p) /\
     p < &2
     ==> cobar_suffix2_frag D w = frag_0`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  SPEC_TAC(`D:generator frag`,`D:generator frag`) THEN
  MATCH_MP_TAC TENSOR_GENERATOR_INDUCT THEN
  REWRITE_TAC[COBAR_PREFIX2_FRAG_LINEAR] THEN
  CONJ_TAC THENL [SIMP_TAC[] THEN CONV_TAC FRAG_MODULE; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[TENSOR_FRAG_CLAUSES; cobar_suffix2_frag;
    FRAG_EXTEND_OF] THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV
    GENERATOR_CONSTRUCTORS)) THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_ARITH_TAC);;

(* running text before Lemma cobarpert, bp-m8.tex: for a chain w of
   words of degree e and a chain D of c (x) c' of degree p, w |>_2
   A (D (x) z) = [w | D] (x) z *)
let COBAR_APPEND2_TENSOR = prove
 (`!c c' c'' e w p m D z.
     w IN group_carrier (FST (complex_of (vertical_cobar c)) e) /\
     D IN group_carrier (FST (complex_of (tensor_product c' c'')) p)
     ==> cobar_append2_frag w (tensor_assoc_frag (tensor_frag
       p m D z)) =
         tensor_frag (e + (p - &2)) m (cobar_suffix2_frag D w) z`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  SPEC_TAC(`D:generator frag`,`D:generator frag`) THEN
  MATCH_MP_TAC TENSOR_GENERATOR_INDUCT THEN
  REWRITE_TAC[COBAR_APPEND2_LINEAR; COBAR_PREFIX2_FRAG_LINEAR;
    TENSOR_FRAG_CLAUSES; TENSOR_ASSOC_FRAG_ADDITIVE] THEN
  CONJ_TAC THENL [SIMP_TAC[] THEN CONV_TAC FRAG_MODULE; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`p1:int`; `q1:int`; `a:generator`;
    `b:generator`] THEN STRIP_TAC THEN
  REWRITE_TAC[TENSOR_FRAG_CLAUSES; cobar_suffix2_frag;
    FRAG_EXTEND_OF] THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV
    GENERATOR_CONSTRUCTORS)) THEN
  COND_CASES_TAC THEN REWRITE_TAC[TENSOR_FRAG_CLAUSES] THEN
  UNDISCH_TAC `w IN group_carrier (FST (complex_of
    (vertical_cobar c)) e)`
    THEN
  SPEC_TAC(`w:generator frag`,`w:generator frag`) THEN
  MATCH_MP_TAC COMPLEX_CARRIER_INDUCT THEN
  REWRITE_TAC[COBAR_APPEND2_LINEAR; COBAR_SUFFIX_FRAG_CLAUSES;
    TENSOR_FRAG_CLAUSES] THEN
  (CONJ_TAC THENL [ALL_TAC; SIMP_TAC[] THEN CONV_TAC FRAG_MODULE]) THEN
  REWRITE_TAC[VERTICAL_COBAR_MEMBER] THEN X_GEN_TAC `g:generator` THEN
  DISCH_THEN(X_CHOOSE_THEN `l:graded_generator list`
    STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`z:generator frag`,`z:generator frag`) THEN
  MATCH_MP_TAC FRAG_INDUCTION_UNIV THEN
  REWRITE_TAC[COBAR_APPEND2_LINEAR; TENSOR_FRAG_CLAUSES;
    TENSOR_ASSOC_FRAG_ADDITIVE] THEN
  (CONJ_TAC THENL [ALL_TAC; SIMP_TAC[] THEN CONV_TAC FRAG_MODULE]) THEN
  X_GEN_TAC `z0:generator` THEN
  REWRITE_TAC[tensor_assoc_frag; FRAG_EXTEND_OF] THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV
    GENERATOR_CONSTRUCTORS)) THEN
  REWRITE_TAC[cobar_append2_frag; FRAG_EXTEND_OF] THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV
    GENERATOR_CONSTRUCTORS)) THEN
  ASM_REWRITE_TAC[COBAR_SUFFIX_FRAG_CLAUSES; TENSOR_FRAG_CLAUSES] THEN
  REPEAT(AP_TERM_TAC ORELSE AP_THM_TAC) THEN ASM_ARITH_TAC);;

(* running text before Lemma cobarpert, bp-m8.tex: w |>_2 (x (x) v) for a
   word w and a generator x of degree p is [w | x] |> v when p >= 1, and
   0 otherwise *)
let COBAR_APPEND2_LETTER = prove
 (`!l p k x v.
     cobar_append2_frag (frag_of (Allp l)) (tensor_frag p k
       (frag_of x) v) =
     if &1 <= p then cobar_append_frag (frag_of (Allp (APPEND l
       [Deg p x])))
                       v
     else frag_0`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN
  SPEC_TAC(`v:generator frag`,`v:generator frag`) THEN
  MATCH_MP_TAC FRAG_INDUCTION_UNIV THEN
  REWRITE_TAC[COBAR_APPEND_LINEAR; COBAR_APPEND2_LINEAR;
    TENSOR_FRAG_CLAUSES] THEN
  (CONJ_TAC THENL [ALL_TAC; SIMP_TAC[] THEN CONV_TAC FRAG_MODULE]) THEN
  X_GEN_TAC `v0:generator` THEN
  REWRITE_TAC[cobar_append2_frag; cobar_append_frag;
    FRAG_EXTEND_OF] THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV
    GENERATOR_CONSTRUCTORS)) THEN
  MP_TAC(ISPEC `v0:generator` (CONJUNCT1 (cases "generator"))) THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN TRY GRADED_CASES_TAC THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV
    GENERATOR_CONSTRUCTORS)) THEN
  ASM_REWRITE_TAC[FRAG_EXTEND_OF; COBAR_SUFFIX_FRAG_CLAUSES;
    COBAR_WORD_DEGREE_APPEND; COBAR_WORD_DEGREE_CLAUSES; INT_ADD_RID]);;

(* Lemma cobarpert (a), the definition: the terms that
   cobar_twisting_perturbation makes from the terms L of Delta x, on a
   generator w (x) (x (x) m) with w the word l of degree d1, have the
   chain w |> A (Delta x (x) m); and each of them comes from a term
   k x' (x) x'' of L with |x'| >= 1 *)
let COBAR_PERTURBATION_TERMS = prove
 (`!d1 l d21 d22 m' L.
     cobar_word_degree l = d1
     ==> terms_chain
           (list_filter_map (\(a,t).
              match t with
                Tnpr (Deg p x1) (Deg q x2) ->
                  if p >= &1 then
                    SOME (a,
                          Tnpr (Deg (d1 + p - &1)
                                  (Allp (APPEND l [Deg p x1])))
                            (Deg (q + d22)
                               (Tnpr (Deg q x2) (Deg d22 m'))))
                  else NONE
              | _ -> NONE) L) =
         cobar_append_frag (frag_of (Allp l))
           (tensor_assoc_frag
              (tensor_frag d21 d22 (terms_chain L) (frag_of m'))) /\
         (!b g. MEM (b,g)
                  (list_filter_map (\(a,t).
                     match t with
                       Tnpr (Deg p x1) (Deg q x2) ->
                         if p >= &1 then
                           SOME (a,
                                 Tnpr (Deg (d1 + p - &1)
                                         (Allp (APPEND l [Deg p x1])))
                                   (Deg (q + d22)
                                      (Tnpr (Deg q x2) (Deg d22 m'))))
                         else NONE
                     | _ -> NONE) L)
                ==> ?p x1 q x2.
                      MEM (b,Tnpr (Deg p x1) (Deg q x2)) L /\ &1 <= p /\
                      g = Tnpr (Deg (d1 + p - &1)
                                  (Allp (APPEND l [Deg p x1])))
                            (Deg (q + d22)
                               (Tnpr (Deg q x2) (Deg d22 m'))))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[MEM_LIST_FILTER_MAP; EXISTS_PAIR_THM] THEN
    REPEAT GEN_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `a:int` (X_CHOOSE_THEN `t:generator`
      STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPEC `t:generator` (CONJUNCT1 (cases "generator"))) THEN
    STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
      GRADED_CASES_TAC THEN
    RULE_ASSUM_TAC(CONV_RULE(TOP_DEPTH_CONV(GEN_BETA_CONV ORELSEC
      MATCH_CONV))) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[distinctness "option"]) THEN
    TRY(FIRST_ASSUM CONTR_TAC) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[injectivity "generator";
      injectivity "graded_generator"]) THEN
    RULE_ASSUM_TAC(CONV_RULE(TOP_DEPTH_CONV UNWIND_CONV)) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[EXISTS_UNIQUE_REFL; SELECT_REFL]) THEN
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    COND_CASES_TAC THEN
    REWRITE_TAC[distinctness "option"; injectivity "option";
      PAIR_EQ] THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      rhs(concl th) = `g:generator`)) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
      rhs(concl th) = `b:int`)) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[INT_GE]) THEN ASM_MESON_TAC[]] THEN
  SPEC_TAC(`L:(int#generator)list`,`L:(int#generator)list`) THEN
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[list_filter_map; terms_chain; TENSOR_FRAG_CLAUSES;
    TENSOR_ASSOC_FRAG_ADDITIVE; COBAR_APPEND_LINEAR] THEN
  POP_ASSUM MP_TAC THEN
  STRUCT_CASES_TAC(ISPEC `h:int#generator` PAIR_SURJECTIVE) THEN
  DISCH_TAC THEN
  MP_TAC(ISPEC `y:generator` (CONJUNCT1 (cases "generator"))) THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  TRY GRADED_CASES_TAC THEN
  CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV
    GENERATOR_CONSTRUCTORS))
  THEN TRY COND_CASES_TAC THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV ["SOME";
    "NONE"])) THEN
  ASM_REWRITE_TAC[terms_chain; TENSOR_FRAG_CLAUSES; COACTION_MAPS_CMUL;
    TENSOR_ASSOC_FRAG_ADDITIVE; COBAR_APPEND_LINEAR] THEN
  REWRITE_TAC[tensor_assoc_frag; FRAG_EXTEND_OF] THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV
    GENERATOR_CONSTRUCTORS)) THEN
  REWRITE_TAC[cobar_append_frag; FRAG_EXTEND_OF;
    COBAR_APPEND_LINEAR] THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV
    GENERATOR_CONSTRUCTORS)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_GE]) THEN
  ASM_REWRITE_TAC[COBAR_SUFFIX_FRAG_CLAUSES; TENSOR_FRAG_CLAUSES;
    INT_ARITH `d1 + p - &1 = d1 + (p - &1):int`] THEN
  CONV_TAC FRAG_MODULE);;

(* Lemma cobarpert (a), the definition: on a generator w (x) (x (x) m)
   with w a word of degree d1, delta is w |> nabla (x (x) m) *)
let COBAR_PERTURBATION_GENERATOR = prove
 (`!clgb c n d1 l d2 d21 x d22 m'.
     cobar_word_degree l = d1
     ==> map_frag (cobar_twisting_perturbation clgb c) n
           (frag_of (Tnpr (Deg d1 (Allp l))
                       (Deg d2 (Tnpr (Deg d21 x) (Deg d22 m'))))) =
         cobar_append_frag (frag_of (Allp l))
           (coaction_frag clgb
              (frag_of (Tnpr (Deg d21 x) (Deg d22 m'))))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[cobar_twisting_perturbation] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[MAP_ON_GENERATORS_PARTS; FRAG_EXTEND_OF] THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV
    GENERATOR_CONSTRUCTORS)) THEN
  REWRITE_TAC[GSYM TENSOR_FRAG_CLAUSES; COACTION_TENSOR] THEN
  REWRITE_TAC[map_frag; FRAG_EXTEND_OF] THEN
  COMBINATION_CASES_TAC `apply_map_generator (coproduct clgb) d21 x`
    `k:int` `L:(int#generator)list` THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV ["Cmbn"])) THEN
  REWRITE_TAC[CHAIN_OF_COMBINATION_OF_TERMS; chain_of] THEN
  MP_TAC(SPECL [`d1:int`; `l:graded_generator list`; `d21:int`;
    `d22:int`; `m':generator`; `L:(int#generator)list`]
    COBAR_PERTURBATION_TERMS) THEN
  ASM_SIMP_TAC[]);;

(* Lemma cobarpert (a): delta (w (x) z) = w |> nabla z for a chain w of
   words of degree e and a chain z of N (with the members of a tensor
   product) of degree m *)
let COBAR_PERTURBATION_TENSOR = prove
 (`!clgb c cob N a b b' e m w z.
     complex_member cob = complex_member (vertical_cobar a) /\
     complex_member N = complex_member (tensor_product b b') /\
     w IN group_carrier (FST (complex_of cob) e) /\
     z IN group_carrier (FST (complex_of N) m)
     ==> map_frag (cobar_twisting_perturbation clgb c) (e + m)
           (tensor_frag e m w z) =
         cobar_append_frag w (coaction_frag clgb z)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  SPEC_TAC(`z:generator frag`,`z:generator frag`) THEN
  MATCH_MP_TAC COMPLEX_CARRIER_INDUCT THEN
  REWRITE_TAC[MAP_FRAG_ADDITIVE; TENSOR_FRAG_CLAUSES;
    COBAR_APPEND_LINEAR;
    COACTION_MAPS_LINEAR] THEN
  (CONJ_TAC THENL [ALL_TAC; SIMP_TAC[] THEN CONV_TAC FRAG_MODULE]) THEN
  X_GEN_TAC `t:generator` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP (CONJUNCT1(CONJUNCT2
    TENSOR_PRODUCT_CLAUSES)) o check (fun th -> concl
      th = `complex_member
      (tensor_product b b') m t`) o REWRITE_RULE[ASSUME
        `complex_member N =
      complex_member (tensor_product b b')`]) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`r:int`; `q:int`; `x:generator`;
    `y:generator`] THEN
  DISCH_THEN SUBST1_TAC THEN
  UNDISCH_TAC `w IN group_carrier (FST (complex_of cob) e)` THEN
  SPEC_TAC(`w:generator frag`,`w:generator frag`) THEN
  MATCH_MP_TAC COMPLEX_CARRIER_INDUCT THEN
  REWRITE_TAC[MAP_FRAG_ADDITIVE; TENSOR_FRAG_CLAUSES;
    COBAR_APPEND_LINEAR;
    COACTION_MAPS_LINEAR] THEN
  (CONJ_TAC THENL [ALL_TAC; SIMP_TAC[] THEN CONV_TAC FRAG_MODULE]) THEN
  ASM_REWRITE_TAC[VERTICAL_COBAR_MEMBER] THEN
    X_GEN_TAC `g:generator` THEN
  DISCH_THEN(X_CHOOSE_THEN `l:graded_generator list`
    STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[TENSOR_FRAG_CLAUSES] THEN
  MATCH_MP_TAC COBAR_PERTURBATION_GENERATOR THEN ASM_REWRITE_TAC[]);;

(* Lemma cobarpert (b), the term delta delta: for a word w = [l] of
   degree e and a chain y of a (x) N of degree j, delta (w |> y) =
   w |>_2 (1 (x) nabla) y *)
let COBAR_PERTURBATION_APPEND = prove
 (`!clgb c cob N a b b' l e j y.
     complex_member cob = complex_member (vertical_cobar a) /\
     complex_member N = complex_member (tensor_product b b') /\
     complex_member cob e (Allp l) /\
     y IN group_carrier (FST (complex_of (tensor_product a N)) j)
     ==> map_frag (cobar_twisting_perturbation clgb c) ((e + j) - &1)
           (cobar_append_frag (frag_of (Allp l)) y) =
         cobar_append2_frag (frag_of (Allp l))
           (frag_extend (\t.
              match t with
                Tnpr (Deg p x') (Deg m z') ->
                  tensor_frag p m (frag_of x')
                    (coaction_frag clgb (frag_of z'))
              | _ -> frag_0) y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  SPEC_TAC(`y:generator frag`,`y:generator frag`) THEN
  MATCH_MP_TAC TENSOR_GENERATOR_INDUCT THEN
  REWRITE_TAC[MAP_FRAG_ADDITIVE; COBAR_APPEND_LINEAR;
    COBAR_APPEND2_LINEAR;
    FRAG_EXTEND_0; FRAG_EXTEND_SUB] THEN
  CONJ_TAC THENL [SIMP_TAC[] THEN CONV_TAC FRAG_MODULE; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`p:int`; `q:int`; `x:generator`;
    `z:generator`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `frag_of (Allp l) IN group_carrier (FST (complex_of
                  (vertical_cobar a)) e)` ASSUME_TAC THENL
   [REWRITE_TAC[FRAG_OF_CARRIER] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`a:chain_complex`; `e:int`;
    `frag_of (Allp l)`; `p:int`;
    `q:int`; `frag_of (x:generator)`; `frag_of (z:generator)`]
    COBAR_APPEND_TENSOR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  GEN_REWRITE_TAC (RAND_CONV o RAND_CONV o RAND_CONV)
    [CONJUNCT1 TENSOR_FRAG_CLAUSES] THEN
  REWRITE_TAC[FRAG_EXTEND_OF] THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV
    GENERATOR_CONSTRUCTORS)) THEN
  REWRITE_TAC[COBAR_APPEND2_LETTER] THEN
  COND_CASES_TAC THEN REWRITE_TAC[MAP_FRAG_ADDITIVE] THEN
  MP_TAC(ISPECL [`a:chain_complex`; `p:int`; `e:int`;
    `frag_of (x:generator)`; `l:graded_generator list`]
    COBAR_SUFFIX_CARRIER) THEN
  ASM_REWRITE_TAC[FRAG_OF_CARRIER] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; STRIP_TAC] THEN
  POP_ASSUM(K ALL_TAC) THEN POP_ASSUM MP_TAC THEN
  REWRITE_TAC[COBAR_SUFFIX_FRAG_CLAUSES] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(e + j) - &1 = (e + (p - &1)) + q` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`clgb:coalgebra`; `c:chain_complex`;
    `cob:chain_complex`;
    `N:chain_complex`; `a:chain_complex`; `b:chain_complex`;
    `b':chain_complex`; `e + (p - &1)`; `q:int`;
    `frag_of (Allp (APPEND l [Deg p x]))`; `frag_of (z:generator)`]
    COBAR_PERTURBATION_TENSOR) THEN
  ASM_REWRITE_TAC[FRAG_OF_CARRIER] THEN DISCH_THEN MATCH_MP_TAC THEN
  UNDISCH_TAC `frag_of (Allp (APPEND l [Deg p x])) IN
    group_carrier (FST (complex_of (vertical_cobar a)) (e + (p - &1)))`
    THEN
  ASM_REWRITE_TAC[FRAG_OF_CARRIER]);;

(* the proof of Lemma cobarpert (b), equation dappend: for a word w = [l]
   of degree e and a chain y of C (x) N of degree j, D (w |> y) =
   - (d w) |> y - (-1)^e w |> D y - w |>_2 A ((Delta (x) 1) y) *)
let COBAR_APPEND_DIFFERENTIAL = prove
 (`!X clgb cob N c l e j y.
     valid_simplicial_set X /\ reduced_simplicial_set X /\
     (!x. ~simplicial_member X (&1) x) /\
     clgb = simplicial_coalgebra X (chains X) /\ cob = cobar clgb /\
     valid_complex N /\
     complex_member N =
     complex_member (tensor_product (chains X)
                       (chains (group_simplicial_set (loop_group X))))
                         /\
     c = tensor_product cob N /\
     complex_member cob e (Allp l) /\
     y IN group_carrier (FST (complex_of (tensor_product
       (chains X) N)) j)
     ==> SND (complex_of c) ((e + j) - &1)
           (cobar_append_frag (frag_of (Allp l)) y) =
         frag_sub
           (frag_sub
              (frag_neg (cobar_append_frag
                 (SND (complex_of cob) e (frag_of (Allp l))) y))
              (frag_cmul (sign_power e)
                 (cobar_append_frag (frag_of (Allp l))
                    (SND (complex_of (tensor_product (chains X) N)) j
                       y))))
           (cobar_append2_frag (frag_of (Allp l))
              (tensor_assoc_frag
                 (frag_extend (\t.
                    match t with
                      Tnpr (Deg p x') (Deg m z') ->
                        tensor_frag p m
                          (map_frag (coproduct clgb) p (frag_of x'))
                          (frag_of z')
                    | _ -> frag_0) y)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun t -> FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    lhs(concl th) = t)))
   [`clgb:coalgebra`; `cob:chain_complex`; `c:chain_complex`] THEN
  MP_TAC(SPECL [`X:simplicial_set`; `clgb:coalgebra`;
    `cob:chain_complex`]
    LOOP_COBAR_DIFFERENTIAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "DC")))))) THEN
  SUBGOAL_THEN `coalgebra_complex clgb = chains X` ASSUME_TAC THENL
   [EXPAND_TAC "clgb" THEN REWRITE_TAC[SIMPLICIAL_COALGEBRA_COMPLEX];
    ALL_TAC] THEN
  MP_TAC(SPEC `X:simplicial_set` LOOP_LOW_CHAINS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `valid_complex (chains X)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[VALID_CHAINS]; ALL_TAC] THEN
  MP_TAC(MATCH_MP VALID_COALGEBRA_FACTS (ASSUME `valid_coalgebra clgb`))
    THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!k u. u IN group_carrier (FST (complex_of cob) k) <=>
                      u IN group_carrier (FST (complex_of
                        (vertical_cobar (chains X))) k)`
  (LABEL_TAC "CV") THENL
   [SUBGOAL_THEN `complex_member cob = complex_member (vertical_cobar
                    (chains X))` MP_TAC THENL
     [EXPAND_TAC "cob" THEN ASM_REWRITE_TAC[COBAR_MEMBER_VERTICAL];
      SIMP_TAC[CARRIER_COMPLEX_OF]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `frag_of (Allp l) IN group_carrier (FST (complex_of cob) e) /\
    frag_of (Allp l) IN group_carrier (FST (complex_of
      (vertical_cobar (chains X))) e) /\
    SND (complex_of cob) e (frag_of (Allp l)) IN
    group_carrier (FST (complex_of (vertical_cobar (chains X)))
      (e - &1))`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `a /\ (a ==> b /\ c) ==> a /\ b /\ c`) THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[FRAG_OF_CARRIER]; ALL_TAC] THEN
    DISCH_TAC THEN USE_THEN "CV" (fun th -> REWRITE_TAC[GSYM th]) THEN
    ASM_SIMP_TAC[COMPLEX_DIFFERENTIAL_CARRIER];
    ALL_TAC] THEN
  UNDISCH_TAC `y IN group_carrier (FST (complex_of
    (tensor_product (chains X) N)) j)` THEN
  SPEC_TAC(`y:generator frag`,`y:generator frag`) THEN
  MATCH_MP_TAC TENSOR_GENERATOR_INDUCT THEN
  REWRITE_TAC[COMPLEX_DIFFERENTIAL_ADDITIVE; COBAR_APPEND_LINEAR;
    COBAR_APPEND2_LINEAR; TENSOR_ASSOC_FRAG_ADDITIVE; FRAG_EXTEND_0;
    FRAG_EXTEND_SUB] THEN
  CONJ_TAC THENL
   [CONV_TAC FRAG_MODULE;
    CONJ_TAC THENL [REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN
      SUBST1_TAC) THEN CONV_TAC FRAG_MODULE; ALL_TAC]] THEN
  MAP_EVERY X_GEN_TAC [`p:int`; `q:int`; `x:generator`;
    `z:generator`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `frag_of (x:generator) IN group_carrier (FST (complex_of
                  (chains X)) p) /\
                frag_of (z:generator) IN group_carrier (FST (complex_of
                  N) q)` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FRAG_OF_CARRIER]; ALL_TAC] THEN
  (* D (x (x) z) in C (x) N, Theorem tensor (b) *)
  MP_TAC(ISPECL [`chains X`; `N:chain_complex`; `j:int`; `p:int`;
    `q:int`; `frag_of (x:generator)`; `frag_of (z:generator)`]
    TENSOR_DIFFERENTIAL_AT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[COBAR_APPEND_LINEAR] THEN
  (* the values of |> on tensors *)
  MP_TAC(ISPECL [`chains X`; `e - &1`;
    `SND (complex_of cob) e (frag_of (Allp l))`]
      COBAR_APPEND_TENSOR) THEN
  MP_TAC(ISPECL [`chains X`; `e:int`; `frag_of (Allp l)`]
    COBAR_APPEND_TENSOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  (* A ((Delta (x) 1) (x (x) z)) = A (Delta x (x) z) *)
  REWRITE_TAC[CONJUNCT1 TENSOR_FRAG_CLAUSES; FRAG_EXTEND_OF] THEN
  CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV
    GENERATOR_CONSTRUCTORS)) THEN
  MP_TAC(ISPECL [`chains X`; `chains X`; `chains X`; `e:int`;
    `frag_of (Allp l)`; `p:int`; `q:int`;
    `map_frag (coproduct clgb) p (frag_of x)`; `frag_of (z:generator)`]
    COBAR_APPEND2_TENSOR) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_CASES_TAC `&1 <= p` THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[INT_ARITH `&1 <= p - &1 <=> &2 <= p`] THEN
    ASM_SIMP_TAC[INT_ARITH `~(&1 <= p) ==> ~(&2 <= p)`] THEN
    MP_TAC(ISPECL [`chains X`; `chains X`; `p:int`;
      `map_frag (coproduct clgb) p (frag_of x)`; `frag_of (Allp l)`]
      COBAR_SUFFIX2_LOW) THEN
    ASM_SIMP_TAC[INT_ARITH `~(&1 <= p) ==> p < &2`] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[COMPLEX_DIFFERENTIAL_ADDITIVE; TENSOR_FRAG_CLAUSES] THEN
    CONV_TAC FRAG_MODULE] THEN
  (* |x| >= 2, since C has no generators of degree 1 *)
  SUBGOAL_THEN `&2 <= p` ASSUME_TAC THENL
   [ASM_CASES_TAC `p = &1` THENL [ASM_MESON_TAC[]; ASM_ARITH_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[INT_ARITH `&1 <= p - &1 <=> &2 <= p`] THEN
  (* D ([w | x] (x) z), Theorem tensor (b) and equation dcobar *)
  MP_TAC(ISPECL [`chains X`; `p:int`; `e:int`; `frag_of (x:generator)`;
    `l:graded_generator list`] COBAR_SUFFIX_CARRIER) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `frag_of (Allp l) IN group_carrier (FST (complex_of
      (vertical_cobar (chains X))) e)` THEN
    REWRITE_TAC[FRAG_OF_CARRIER];
    DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
  USE_THEN "CV" (fun th -> REWRITE_TAC[GSYM th]) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`cob:chain_complex`; `N:chain_complex`;
    `(e + j) - &1`; `e + (p - &1)`; `q:int`;
    `cobar_suffix_frag p (frag_of x) (frag_of (Allp l))`;
    `frag_of (z:generator)`] TENSOR_DIFFERENTIAL_AT) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "DC" (fun th -> MP_TAC(SPECL [`p:int`; `e:int`;
    `frag_of (x:generator)`; `l:graded_generator list`] th)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[INT_ARITH `(e + (p - &1)) - &1 = e + (p - &2)`;
    INT_ARITH `(e - &1) + (p - &1) = e + (p - &2)`;
    INT_ARITH `e + ((p - &1) - &1) = e + (p - &2)`] THEN
  REWRITE_TAC[TENSOR_FRAG_CLAUSES; SIGN_POWER_ADD;
    SIGN_POWER_VALUES] THEN
  CONV_TAC FRAG_MODULE);;

(* ------------------------------------------------------------------------- *)
(* Lemma "The twisting by the cobar construction".                           *)
(* ------------------------------------------------------------------------- *)

(* Lemma cobarpert (a), (b), bp-m8.tex: for a valid complex N with the
   members of M, for whose differential the coaction is a chain map, c =
   tensor_product Omega N and dt = cobar_twisting_perturbation clgb c:
   (a) dt is a valid map of degree -1 on c, with dt (w (x) z) = w |>
   nabla z for chains w of words and z of M; it maps
   right_degree_filtration k into right_degree_filtration (k - 2), and
   dt (w (x) u_0) = 0; (b) perturbed_complex c dt is a valid complex *)
let COBAR_TWISTING_PERTURBATION = prove
 (`!X clgb cob N c dt.
     valid_simplicial_set X /\ reduced_simplicial_set X /\
     (!x. ~simplicial_member X (&1) x) /\
     clgb = simplicial_coalgebra X (chains X) /\ cob = cobar clgb /\
     valid_complex N /\
     complex_member N =
     complex_member (tensor_product (chains X)
                       (chains (group_simplicial_set (loop_group X))))
                         /\
     (!n z. z IN group_carrier
                   (FST (complex_of (tensor_product (chains X)
                      (chains (group_simplicial_set
                        (loop_group X))))) n)
            ==> coaction_frag clgb (SND (complex_of N) n z) =
                SND (complex_of (tensor_product (chains X) N)) n
                  (coaction_frag clgb z)) /\
     c = tensor_product cob N /\
     dt = cobar_twisting_perturbation clgb c
     ==> (valid_map dt /\ map_source dt = c /\ map_target dt = c /\
          map_degree dt = -- &1 /\
          (!e m w z.
             w IN group_carrier (FST (complex_of cob) e) /\
             z IN group_carrier (FST (complex_of N) m)
             ==> map_frag dt (e + m) (tensor_frag e m w z) =
                 cobar_append_frag w (coaction_frag clgb z)) /\
          (!n k x.
             x IN group_carrier (FST (complex_of c) n) /\
             x IN right_degree_filtration k
             ==> map_frag dt n x IN right_degree_filtration (k - &2)) /\
          (!e w.
             w IN group_carrier (FST (complex_of cob) e)
             ==> map_frag dt e
                   (tensor_frag e (&0) w
                      (frag_of (Tnpr (Deg (&0) (Gmsm (base_point X)))
                                  (Deg (&0) (Gmsm (Loop [])))))) =
                 frag_0)) /\
         valid_complex (perturbed_complex c dt)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun t -> FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    lhs(concl th) = t)))
   [`clgb:coalgebra`; `cob:chain_complex`; `c:chain_complex`;
    `dt:linear_map`] THEN
  (* the setting: C, Omega and the coalgebra (Theorem simpcoalgebra,
     Lemma looplow, the running text) *)
  MP_TAC(SPECL [`X:simplicial_set`; `clgb:coalgebra`;
    `cob:chain_complex`]
    LOOP_COBAR_DIFFERENTIAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (K ALL_TAC))) THEN
  SUBGOAL_THEN `coalgebra_complex clgb = chains X` ASSUME_TAC THENL
   [EXPAND_TAC "clgb" THEN REWRITE_TAC[SIMPLICIAL_COALGEBRA_COMPLEX];
    ALL_TAC] THEN
  MP_TAC(SPEC `X:simplicial_set` LOOP_LOW_CHAINS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC `X:simplicial_set` LOOP_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `valid_complex (chains X) /\
                valid_complex (chains (group_simplicial_set
                  (loop_group X)))` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[VALID_CHAINS]; ALL_TAC] THEN
  MP_TAC(MATCH_MP VALID_COALGEBRA_FACTS (ASSUME `valid_coalgebra clgb`))
    THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `complex_member cob = complex_member (vertical_cobar
                  (chains X))` (LABEL_TAC "MV") THENL
   [EXPAND_TAC "cob" THEN ASM_REWRITE_TAC[COBAR_MEMBER_VERTICAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `valid_complex c` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN MATCH_MP_TAC VALID_TENSOR_PRODUCT THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* (a): the parts of delta, by its definition *)
  SUBGOAL_THEN `map_source dt = c /\ map_target dt = c /\
                map_degree dt = -- &1` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "dt" THEN REWRITE_TAC[cobar_twisting_perturbation] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    REWRITE_TAC[MAP_ON_GENERATORS_PARTS];
    ALL_TAC] THEN
  (* (a): delta (w (x) z) = w |> nabla z *)
  MP_TAC(ISPECL [`clgb:coalgebra`; `c:chain_complex`;
    `cob:chain_complex`;
    `N:chain_complex`; `chains X`; `chains X`;
    `chains (group_simplicial_set (loop_group X))`]
    COBAR_PERTURBATION_TENSOR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "PT") THEN
  ASM_REWRITE_TAC[] THEN
  (* (a): delta is valid; the terms k x' (x) x'' of Delta x with |x'| >=
     1 give generators [w | x'] (x) (x'' (x) m) of degree n - 1 *)
  SUBGOAL_THEN `valid_map dt` ASSUME_TAC THENL
   [EXPAND_TAC "dt" THEN REWRITE_TAC[cobar_twisting_perturbation] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    MATCH_MP_TAC VALID_MAP_ON_GENERATORS THEN
    REWRITE_TAC[INT_ARITH `n + -- &1 = n - &1`] THEN
    MAP_EVERY X_GEN_TAC [`n:int`; `g:generator`] THEN
    REWRITE_TAC[SYM(ASSUME `tensor_product cob N = c`)] THEN
      DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP (CONJUNCT1(CONJUNCT2
      TENSOR_PRODUCT_CLAUSES))) THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`d1:int`; `d2:int`; `w:generator`;
      `z:generator`] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[TENSOR_PRODUCT_CLAUSES]) THEN
    USE_THEN "MV" (fun th -> REWRITE_TAC[th]) THEN
      ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[VERTICAL_COBAR_MEMBER] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
      (X_CHOOSE_THEN `l:graded_generator list` STRIP_ASSUME_TAC)
      ASSUME_TAC)) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP (CONJUNCT1(CONJUNCT2
      TENSOR_PRODUCT_CLAUSES)) o check (fun th -> concl th =
      `complex_member (tensor_product (chains X)
         (chains (group_simplicial_set (loop_group X)))) d2 z`)) THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`d21:int`; `d22:int`; `x:generator`;
      `m':generator`] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o
      REWRITE_RULE[TENSOR_PRODUCT_CLAUSES] o
      check (fun th -> can (find_term ((=) `d22:int`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV
      GENERATOR_CONSTRUCTORS)) THEN
    MP_TAC(MP (SPECL [`d21:int`; `x:generator`] (ASSUME `!d a.
      complex_member (chains X) d a
      ==> combination_in (complex_member (tensor_product (chains X)
            (chains X))) d (apply_map_generator (coproduct clgb) d a)`))
      (ASSUME `complex_member (chains X) d21 x`)) THEN
    COMBINATION_CASES_TAC `apply_map_generator (coproduct clgb) d21 x`
      `k:int` `L:(int#generator)list` THEN
    DISCH_TAC THEN
    CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV ["Cmbn"])) THEN
    MATCH_MP_TAC(MESON[COMBINATION_OF_TERMS]
     `!m n l. (!a g. MEM (a,g) l ==> m n g)
              ==> combination_in m n (combination_of_terms n l)`) THEN
    MAP_EVERY X_GEN_TAC [`b:int`; `g:generator`] THEN
    MP_TAC(SPECL [`d1:int`; `l:graded_generator list`; `d21:int`;
      `d22:int`; `m':generator`; `L:(int#generator)list`]
      COBAR_PERTURBATION_TERMS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`b:int`; `g:generator`] o CONJUNCT2) THEN
    DISCH_THEN(fun th -> DISCH_THEN(MP_TAC o MATCH_MP th)) THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`p:int`; `x1:generator`; `q:int`;
      `x2:generator`] THEN
    STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN
    MP_TAC(ISPECL [`complex_member (tensor_product (chains X)
      (chains X))`;
      `d21:int`; `Cmbn k L`; `b:int`; `Tnpr (Deg p x1) (Deg q x2)`]
      COMBINATION_IN_TERMS) THEN
    ASM_REWRITE_TAC[combination_terms; TENSOR_PRODUCT_CLAUSES] THEN
    STRIP_TAC THEN
    REWRITE_TAC[SYM(ASSUME `tensor_product cob N = c`);
      TENSOR_PRODUCT_CLAUSES] THEN
    USE_THEN "MV" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[ASSUME `complex_member N = complex_member
      (tensor_product
      (chains X) (chains (group_simplicial_set (loop_group X))))`;
      TENSOR_PRODUCT_CLAUSES] THEN
    REWRITE_TAC[VERTICAL_COBAR_MEMBER; injectivity "generator";
      UNWIND_THM1; ALL_APPEND; ALL_COBAR_LETTERS; ALL;
      COBAR_WORD_DEGREE_APPEND; COBAR_WORD_DEGREE_CLAUSES; INT_GE;
      INT_ADD_RID] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[INT_GE]) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  (* (a): the filtration; by Lemma coaction (c), |x'| >= 2 in the terms
     of nabla z that delta keeps *)
  REWRITE_TAC[GSYM CONJ_ASSOC] THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    ONCE_REWRITE_TAC[MAP_FRAG_ON_GENERATORS] THEN
    MATCH_MP_TAC(el 4 (CONJUNCTS RIGHT_DEGREE_FILTRATION_CLOSED)) THEN
    X_GEN_TAC `g:generator` THEN DISCH_TAC THEN
    SUBGOAL_THEN `complex_member c n g` MP_TAC THENL
     [UNDISCH_TAC `x IN group_carrier (FST (complex_of c) n)` THEN
      REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM; SUBSET] THEN
      ASM_MESON_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:generator` o REWRITE_RULE
      [right_degree_filtration; IN_ELIM_THM] o check (fun th ->
      concl th = `x IN right_degree_filtration k`)) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`e:int`; `w:generator`; `m:int`;
      `z:generator`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC) THEN
    REWRITE_TAC[SYM(ASSUME `tensor_product cob N = c`);
      TENSOR_PRODUCT_CLAUSES] THEN
    USE_THEN "MV" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[ASSUME `complex_member N = complex_member
      (tensor_product
      (chains X) (chains (group_simplicial_set (loop_group X))))`] THEN
    REWRITE_TAC[VERTICAL_COBAR_MEMBER] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
      (X_CHOOSE_THEN `l:graded_generator list` STRIP_ASSUME_TAC)
      ASSUME_TAC)) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      lhs(concl th) = `w:generator`)) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP (CONJUNCT1(CONJUNCT2
      TENSOR_PRODUCT_CLAUSES)) o check (fun th -> concl th =
      `complex_member (tensor_product (chains X)
         (chains (group_simplicial_set (loop_group X)))) m z`)) THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`r:int`; `q:int`; `x0:generator`;
      `y0:generator`] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o
      REWRITE_RULE[TENSOR_PRODUCT_CLAUSES] o
      check (fun th -> can (find_term ((=) `y0:generator`))
        (concl th) &&
                       not (is_imp (concl th)))) THEN
    MP_TAC(ISPECL [`clgb:coalgebra`; `c:chain_complex`;
      `n:int`; `e:int`;
      `l:graded_generator list`; `m:int`; `r:int`; `x0:generator`;
      `q:int`; `y0:generator`] COBAR_PERTURBATION_GENERATOR) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    (* the generators of nabla z: members of C (x) M of degree m, whose
       first factor has degree 0 or at least 2 *)
    MP_TAC(ISPECL [`clgb:coalgebra`;
      `chains (group_simplicial_set (loop_group X))`; `m:int`;
      `frag_of (Tnpr (Deg r x0) (Deg q y0))`] COACTION_CARRIER) THEN
    ASM_REWRITE_TAC[FRAG_OF_CARRIER; TENSOR_PRODUCT_CLAUSES] THEN
    REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM; SUBSET] THEN
    DISCH_THEN(LABEL_TAC "SU") THEN
    SUBGOAL_THEN
     `!p a m' z'. Tnpr (Deg p a) (Deg m' z') IN
                  frag_support (coaction_frag clgb
                    (frag_of (Tnpr (Deg r x0) (Deg q y0))))
                  ==> p = &0 \/ &2 <= p`
    (LABEL_TAC "LT") THENL
     [ASM_CASES_TAC `&1 <= r` THENL
       [MP_TAC(SPECL [`X:simplicial_set`; `clgb:coalgebra`]
          COACTION_LOW_TERMS) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o SPECL [`r:int`; `q:int`; `x0:generator`;
          `y0:generator`] o CONJUNCT2) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MATCH_ACCEPT_TAC o CONJUNCT2 o CONJUNCT2);
        ALL_TAC] THEN
      SUBGOAL_THEN `r = &0` SUBST_ALL_TAC THENL
       [MP_TAC(SPECL [`X:simplicial_set`; `r:int`; `x0:generator`]
          CHAINS_MEMBER_NONNEG) THEN
        ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `x0 = Gmsm (base_point X)` SUBST_ALL_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      MP_TAC(SPECL [`X:simplicial_set`; `clgb:coalgebra`]
        COACTION_LOW_TERMS) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL [`q:int`; `frag_of (y0:generator)`] o
        CONJUNCT1) THEN
      ASM_REWRITE_TAC[FRAG_OF_CARRIER; GSYM TENSOR_FRAG_CLAUSES] THEN
      DISCH_THEN SUBST1_TAC THEN REPEAT GEN_TAC THEN
      DISCH_THEN(MP_TAC o MATCH_MP TENSOR_FRAG_SUPPORT) THEN
      REWRITE_TAC[injectivity "generator"; injectivity
        "graded_generator"] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[cobar_append_frag; FRAG_EXTEND_OF] THEN
    CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV
      GENERATOR_CONSTRUCTORS)) THEN
    MATCH_MP_TAC(el 4 (CONJUNCTS RIGHT_DEGREE_FILTRATION_CLOSED)) THEN
    X_GEN_TAC `t:generator` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun a -> USE_THEN "SU" (fun th ->
      ASSUME_TAC(MATCH_MP th a))) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP (CONJUNCT1(CONJUNCT2
      TENSOR_PRODUCT_CLAUSES))) THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`p:int`; `m'':int`; `a:generator`;
      `z'':generator`] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    FIRST_ASSUM(fun a -> USE_THEN "LT" (fun th ->
      ASSUME_TAC(MATCH_MP th a))) THEN
    FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[TENSOR_PRODUCT_CLAUSES] o
      check (fun th -> can (find_term ((=) `z'':generator`))
        (concl th) &&
        can (find_term ((=) `tensor_product (chains X) (tensor_product
          (chains X) (chains (group_simplicial_set (loop_group X))))`))
          (concl th))) THEN
    STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP (CONJUNCT1(CONJUNCT2
      TENSOR_PRODUCT_CLAUSES)) o check (fun th -> can (find_term ((=)
        `z'':generator`)) (concl th))) THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`i:int`; `i':int`; `b0:generator`;
      `c0:generator`] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o
      REWRITE_RULE[TENSOR_PRODUCT_CLAUSES] o
      check (fun th -> can (find_term ((=) `c0:generator`))
        (concl th))) THEN
    SUBGOAL_THEN `&0 <= m''` ASSUME_TAC THENL
     [MP_TAC(SPECL [`X:simplicial_set`; `i:int`; `b0:generator`]
        CHAINS_MEMBER_NONNEG) THEN
      MP_TAC(SPECL [`group_simplicial_set (loop_group X)`; `i':int`;
        `c0:generator`] CHAINS_MEMBER_NONNEG) THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV
      GENERATOR_CONSTRUCTORS)) THEN
    COND_CASES_TAC THEN
    REWRITE_TAC[RIGHT_DEGREE_FILTRATION_CLOSED;
      COBAR_SUFFIX_FRAG_CLAUSES;
      TENSOR_FRAG_CLAUSES] THEN
    REWRITE_TAC[right_degree_filtration; IN_ELIM_THM; FRAG_SUPPORT_OF;
      IN_SING] THEN
    GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
    MAP_EVERY EXISTS_TAC [`cobar_word_degree l + (p - &1)`;
      `Allp (APPEND l [Deg p a])`; `m'':int`;
      `Tnpr (Deg i b0) (Deg i' c0)`] THEN
    REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  (* (a): delta (w (x) u_0) = 0, since nabla u_0 = * (x) u_0 (Lemma
     coaction (c)) *)
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `frag_of (Tnpr (Deg (&0) (Gmsm (base_point X)))
                 (Deg (&0) (Gmsm (Loop [])))) =
      tensor_frag (&0) (&0) (frag_of (Gmsm (base_point X)))
        (frag_of (Gmsm (Loop [])))` SUBST1_TAC THENL
     [REWRITE_TAC[TENSOR_FRAG_CLAUSES]; ALL_TAC] THEN
    SUBGOAL_THEN
     `frag_of (Gmsm (Loop [])) IN group_carrier (FST (complex_of
        (chains (group_simplicial_set (loop_group X)))) (&0))`
    ASSUME_TAC THENL
     [REWRITE_TAC[FRAG_OF_CARRIER; CHAINS_MEMBER;
       injectivity "generator";
        UNWIND_THM1] THEN
      UNDISCH_TAC `base_point (group_simplicial_set (loop_group X)) =
        Loop []` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_MESON_TAC[VALID_SIMPLICIAL_SET_ALT];
      ALL_TAC] THEN
    USE_THEN "PT" (MP_TAC o SPECL [`e:int`; `&0`; `w:generator frag`;
      `tensor_frag (&0) (&0) (frag_of (Gmsm (base_point X)))
         (frag_of (Gmsm (Loop [])))`]) THEN
    REWRITE_TAC[INT_ADD_RID] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[TENSOR_FRAG_CLAUSES; FRAG_OF_CARRIER;
        TENSOR_PRODUCT_CLAUSES; INT_ADD_RID] THEN
      UNDISCH_TAC `frag_of (Gmsm (Loop [])) IN group_carrier (FST
        (complex_of (chains (group_simplicial_set (loop_group
          X)))) (&0))`
        THEN
      REWRITE_TAC[FRAG_OF_CARRIER];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(SPECL [`X:simplicial_set`; `clgb:coalgebra`]
      COACTION_LOW_TERMS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`&0`; `frag_of (Gmsm (Loop []))`] o
      CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`chains X`; `e:int`; `w:generator frag`; `&0`; `&0`;
      `frag_of (Gmsm (base_point X))`;
      `tensor_frag (&0) (&0) (frag_of (Gmsm (base_point X)))
         (frag_of (Gmsm (Loop [])))`] COBAR_APPEND_TENSOR) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `w IN group_carrier (FST (complex_of cob) e)` THEN
      USE_THEN "MV" (fun th -> REWRITE_TAC[CARRIER_COMPLEX_OF; th]);
      DISCH_THEN SUBST1_TAC THEN CONV_TAC INT_REDUCE_CONV];
    ALL_TAC] THEN
  (* (b), by VALID_PERTURBED_COMPLEX: (D + delta)^2 = 0 *)
  MATCH_MP_TAC VALID_PERTURBED_COMPLEX THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!k u. u IN group_carrier (FST (complex_of c) k)
          ==> SND (complex_of (perturbed_complex c dt)) k u =
              frag_add (SND (complex_of c) k u) (map_frag dt k u)`
  (LABEL_TAC "DP") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC PERTURBED_DIFFERENTIAL THEN
    MP_TAC(ISPECL [`c:chain_complex`; `dt:linear_map`]
      PERTURBED_COMPLEX_PARTS) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n x. x IN group_carrier (FST (complex_of c) n)
          ==> frag_add
                (frag_add (SND (complex_of c) (n - &1)
                  (map_frag dt n x))
                   (map_frag dt (n - &1) (SND (complex_of c) n x)))
                (map_frag dt (n - &1) (map_frag dt n x)) =
              frag_0`
  (LABEL_TAC "KEY") THENL
   [GEN_TAC THEN
     REWRITE_TAC[SYM(ASSUME `tensor_product cob N = c`)] THEN
    MATCH_MP_TAC TENSOR_GENERATOR_INDUCT THEN
    REWRITE_TAC[COMPLEX_DIFFERENTIAL_ADDITIVE; MAP_FRAG_ADDITIVE] THEN
    CONJ_TAC THENL
     [CONV_TAC FRAG_MODULE;
      CONJ_TAC THENL
       [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC(prove
         (`!a b c d e f:generator frag.
             frag_add (frag_add a b) c = frag_0 /\
             frag_add (frag_add d e) f = frag_0
             ==> frag_add (frag_add (frag_sub a d) (frag_sub b e))
                   (frag_sub c f) = frag_0`,
          REPEAT GEN_TAC THEN REWRITE_TAC[FRAG_MODULE
           `frag_add (frag_add (frag_sub a d) (frag_sub b e))
              (frag_sub c f):generator frag =
            frag_sub (frag_add (frag_add a b) c)
              (frag_add (frag_add d e) f)`] THEN
          SIMP_TAC[FRAG_MODULE
            `frag_sub frag_0 frag_0 = frag_0:generator frag`]));
        ALL_TAC]] THEN
    MAP_EVERY X_GEN_TAC [`e:int`; `m:int`; `w0:generator`;
      `z0:generator`] THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
      concl th = `e + m:int = n`)) THEN
    UNDISCH_TAC `complex_member cob e w0` THEN
    USE_THEN "MV" (fun th -> REWRITE_TAC[th;
      VERTICAL_COBAR_MEMBER]) THEN
    DISCH_THEN(X_CHOOSE_THEN `l:graded_generator list`
      (CONJUNCTS_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC)) THEN
    (* the chains w (x) z, d w, D z and nabla z *)
    SUBGOAL_THEN
     `frag_of (Allp l) IN group_carrier (FST (complex_of cob) e) /\
      frag_of (z0:generator) IN group_carrier (FST (complex_of N) m) /\
      frag_of (z0:generator) IN group_carrier (FST (complex_of
        (tensor_product (chains X)
           (chains (group_simplicial_set (loop_group X))))) m)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[FRAG_OF_CARRIER] THEN
      USE_THEN "MV" (fun th -> REWRITE_TAC[th;
        VERTICAL_COBAR_MEMBER]) THEN
      ASM_MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `SND (complex_of cob) e (frag_of (Allp l)) IN
      group_carrier (FST (complex_of cob) (e - &1)) /\
      SND (complex_of N) m (frag_of z0) IN
      group_carrier (FST (complex_of N) (m - &1)) /\
      coaction_frag clgb (frag_of z0) IN
      group_carrier (FST (complex_of (tensor_product (chains X) N)) m)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[COMPLEX_DIFFERENTIAL_CARRIER] THEN
      MP_TAC(ISPECL [`clgb:coalgebra`;
        `chains (group_simplicial_set (loop_group X))`; `m:int`;
        `frag_of (z0:generator)`] COACTION_CARRIER) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`chains X`; `tensor_product (chains X)
        (chains (group_simplicial_set (loop_group X)))`;
        `N:chain_complex`] TENSOR_PRODUCT_MEMBER_EQ) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[CARRIER_COMPLEX_OF];
      ALL_TAC] THEN
    (* delta (w (x) z) = w |> nabla z, and D (w (x) z) *)
    USE_THEN "PT" (fun th -> REWRITE_TAC[MATCH_MP th (CONJ
      (ASSUME `frag_of (Allp l) IN group_carrier (FST (complex_of cob)
         e)`)
      (ASSUME `frag_of (z0:generator) IN group_carrier (FST (complex_of
         N) m)`))]) THEN
    MP_TAC(ISPECL [`cob:chain_complex`; `N:chain_complex`; `e + m:int`;
      `e:int`; `m:int`; `frag_of (Allp l)`; `frag_of (z0:generator)`]
      TENSOR_DIFFERENTIAL_AT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[MAP_FRAG_ADDITIVE; MAP_FRAG_CMUL] THEN
    USE_THEN "PT" (MP_TAC o SPECL [`e - &1`; `m:int`;
      `SND (complex_of cob) e (frag_of (Allp l))`;
      `frag_of (z0:generator)`]) THEN
    USE_THEN "PT" (MP_TAC o SPECL [`e:int`; `m - &1`;
      `frag_of (Allp l)`; `SND (complex_of N) m (frag_of z0)`]) THEN
    REWRITE_TAC[INT_ARITH `(e - &1) + m = (e + m) - &1`;
      INT_ARITH `e + (m - &1) = (e + m) - &1`] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    (* equation dappend, delta delta, and Lemma coaction (d), (e) *)
    MP_TAC(ISPECL [`X:simplicial_set`; `clgb:coalgebra`;
      `cob:chain_complex`; `N:chain_complex`; `c:chain_complex`;
      `l:graded_generator list`; `e:int`; `m:int`;
      `coaction_frag clgb (frag_of z0)`] COBAR_APPEND_DIFFERENTIAL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      USE_THEN "MV" (fun th -> REWRITE_TAC[th;
        VERTICAL_COBAR_MEMBER]) THEN
      ASM_MESON_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`clgb:coalgebra`; `c:chain_complex`;
      `cob:chain_complex`; `N:chain_complex`; `chains X`; `chains X`;
      `chains (group_simplicial_set (loop_group X))`;
      `l:graded_generator list`; `e:int`; `m:int`;
      `coaction_frag clgb (frag_of z0)`] COBAR_PERTURBATION_APPEND) THEN
    REWRITE_TAC[ASSUME `cobar_twisting_perturbation clgb c = dt`] THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      USE_THEN "MV" (fun th -> REWRITE_TAC[th;
        VERTICAL_COBAR_MEMBER]) THEN
      ASM_MESON_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `frag_of (z0:generator) IN
      group_carrier (FST (complex_of (tensor_product (chains X)
        (chains (group_simplicial_set (loop_group X))))) m)`) o check
      (fun th -> can (find_term ((=) `SND (complex_of N)`))
        (concl th) &&
                 is_forall (concl th))) THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(SPECL [`X:simplicial_set`; `clgb:coalgebra`; `m:int`;
      `frag_of (z0:generator)`] COACTION_COASSOCIATIVE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    (* the two terms w ||> (1 (x) nabla) nabla z have their matches
       built differently, which FRAG_MODULE does not see through *)
    W(fun (_,w) -> match find_terms (fun t -> let f,a = strip_comb t in
        f = `cobar_append2_frag` && length a = 2) w with
       t1::t2::_ ->
         SUBGOAL_THEN (mk_eq(t1,t2)) SUBST1_TAC THENL
          [REPEAT(AP_TERM_TAC ORELSE AP_THM_TAC) THEN
           REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `t:generator` THEN
           MP_TAC(ISPEC `t:generator` (CONJUNCT1 (cases
             "generator"))) THEN
           STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN
           TRY GRADED_CASES_TAC THEN
           CONV_TAC(TOP_DEPTH_CONV(MATCH_ON_CONSTANTS_CONV
             GENERATOR_CONSTRUCTORS)) THEN
           REFL_TAC;
           ALL_TAC]
     | _ -> NO_TAC) THEN
    REWRITE_TAC[COBAR_APPEND_LINEAR] THEN CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `SND (complex_of c) n x IN group_carrier (FST (complex_of
     c) (n - &1))
    /\ SND (complex_of c) (n - &1) (SND (complex_of c) n x) = frag_0 /\
    map_frag dt n x IN group_carrier (FST (complex_of c) (n - &1))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[COMPLEX_DIFFERENTIAL_CARRIER] THEN
    MP_TAC(ISPECL [`dt:linear_map`; `c:chain_complex`;
      `c:chain_complex`;
      `n:int`; `x:generator frag`] MAP_FRAG_CARRIER_MEMBERS) THEN
    ASM_REWRITE_TAC[INT_ARITH `n + -- &1 = n - &1`];
    ALL_TAC] THEN
  USE_THEN "DP" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME
    `x IN group_carrier (FST (complex_of c) n)`)]) THEN
  SUBGOAL_THEN `frag_add (SND (complex_of c) n x) (map_frag dt n x) IN
                group_carrier (FST (complex_of c) (n - &1))` ASSUME_TAC
  THENL [ASM_MESON_TAC[CARRIER_COMPLEX_OF_CLOSED]; ALL_TAC] THEN
  USE_THEN "DP" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME
    `frag_add (SND (complex_of c) n x) (map_frag dt n x) IN
     group_carrier (FST (complex_of c) (n - &1))`)]) THEN
  REWRITE_TAC[COMPLEX_DIFFERENTIAL_ADDITIVE; MAP_FRAG_ADDITIVE; ASSUME
    `SND (complex_of c) (n - &1) (SND (complex_of c) n
      x) = frag_0`] THEN
  USE_THEN "KEY" (MP_TAC o C MATCH_MP (ASSUME
    `x IN group_carrier (FST (complex_of c) n)`)) THEN
  CONV_TAC FRAG_MODULE);;

(* Lemma cobarpert (c), bp-m8.tex: N = M and N = M_t are such complexes;
   so tu and hat of loop_space are valid complexes, with the same
   members, and the differential of hat is that of tu plus the map w (x)
   z |-> (-1)^e w (x) dl z (e the degree of w) *)
let COBAR_TWISTED_COMPLEXES = prove
 (`!X gx cm r dl bb clgb cob uu ut tu hat.
     valid_simplicial_set X /\ reduced_simplicial_set X /\
     (!x. ~simplicial_member X (&1) x) /\
     gx = group_simplicial_set (loop_group X) /\
     cm = tensor_product (chains X) (chains gx) /\
     twisted_eilenberg_zilber (canonical_twisting X (loop_group X)) cm =
     (r,Pert dl bb) /\
     clgb = simplicial_coalgebra X (chains X) /\ cob = cobar clgb /\
     uu = tensor_product cob cm /\
     ut = tensor_product cob (reduction_bottom r) /\
     tu = perturbed_complex uu (cobar_twisting_perturbation clgb uu) /\
     hat = perturbed_complex ut (cobar_twisting_perturbation clgb ut)
     ==> (valid_complex cm /\
          (!n z. z IN group_carrier (FST (complex_of cm) n)
                 ==> coaction_frag clgb (SND (complex_of cm) n z) =
                     SND (complex_of (tensor_product (chains X) cm)) n
                       (coaction_frag clgb z))) /\
         (valid_complex (reduction_bottom r) /\
          complex_member (reduction_bottom r) = complex_member cm /\
          (!n z. z IN group_carrier (FST (complex_of cm) n)
                 ==> coaction_frag clgb
                       (SND (complex_of (reduction_bottom r)) n z) =
                     SND (complex_of (tensor_product (chains X)
                                        (reduction_bottom r))) n
                       (coaction_frag clgb z))) /\
         valid_complex tu /\ valid_complex hat /\
         complex_member hat = complex_member tu /\
         (!n x.
            x IN group_carrier (FST (complex_of tu) n)
            ==> SND (complex_of hat) n x =
                frag_add (SND (complex_of tu) n x)
                  (frag_extend (\t.
                     match t with
                       Tnpr (Deg e w) (Deg m z) ->
                         frag_cmul (sign_power e)
                           (tensor_frag e (m - &1) (frag_of w)
                              (map_frag dl m (frag_of z)))
                     | _ -> frag_0) x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `X:simplicial_set` LOOP_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY (fun t -> FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    lhs(concl th) = t)))
   [`gx:simplicial_set`; `cm:chain_complex`; `clgb:coalgebra`;
    `cob:chain_complex`; `uu:chain_complex`; `ut:chain_complex`;
    `tu:chain_complex`; `hat:chain_complex`] THEN
  (* the facts on M_t from the reduction of Brown (Theorem brown) *)
  MP_TAC(SPEC `canonical_twisting X (loop_group X)`
    VALID_TWISTED_EILENBERG_ZILBER) THEN
  ASM_REWRITE_TAC[PAIR_EQ; injectivity "perturbation"] THEN
  DISCH_THEN(X_CHOOSE_THEN `r1:reduction` (X_CHOOSE_THEN
    `dl1:linear_map` (CONJUNCTS_THEN2 ASSUME_TAC
      STRIP_ASSUME_TAC))) THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 (SUBST_ALL_TAC o SYM) MP_TAC o
    check (fun th -> concl th =
      `r:reduction = r1 /\ dl:linear_map = dl1 /\
       bb:int->generator->int = left_degree_bound`)) THEN
  DISCH_THEN(SUBST_ALL_TAC o SYM o CONJUNCT1) THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    lhs(concl th) = `reduction_bottom r`)) THEN
  SUBGOAL_THEN `valid_complex (chains X) /\ valid_complex cm`
    STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[VALID_CHAINS] THEN
    REWRITE_TAC[SYM(ASSUME `tensor_product (chains X) (chains
      gx) = cm`);
      SYM(ASSUME `group_simplicial_set (loop_group X) = gx`)] THEN
    MATCH_MP_TAC VALID_TENSOR_PRODUCT THEN ASM_SIMP_TAC[VALID_CHAINS];
    ALL_TAC] THEN
  SUBGOAL_THEN `valid_complex (reduction_bottom r) /\
                complex_member (reduction_bottom r) = complex_member cm`
    STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[VALID_REDUCTION_COMPLEXES] THEN
    REWRITE_TAC[SYM(ASSUME `perturbed_complex cm dl =
      reduction_bottom r`); PERTURBED_COMPLEX_PARTS];
    ALL_TAC] THEN
  (* Lemma coaction (d) for M *)
  SUBGOAL_THEN
   `!n z. z IN group_carrier (FST (complex_of cm) n)
          ==> coaction_frag clgb (SND (complex_of cm) n z) =
              SND (complex_of (tensor_product (chains X) cm)) n
                (coaction_frag clgb z)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`X:simplicial_set`; `clgb:coalgebra`; `n:int`;
      `z:generator frag`] COACTION_CHAIN_MAP) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* Corollary browncolinear for M_t, with the generator * of degree 0 *)
  SUBGOAL_THEN
   `!n z. z IN group_carrier (FST (complex_of cm) n)
          ==> coaction_frag clgb
                (SND (complex_of (reduction_bottom r)) n z) =
              SND (complex_of (tensor_product (chains X)
                                 (reduction_bottom r))) n
                (coaction_frag clgb z)`
  ASSUME_TAC THENL
   [MP_TAC(SPEC `X:simplicial_set` LOOP_LOW_CHAINS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`X:simplicial_set`; `gx:simplicial_set`;
      `cm:chain_complex`; `clgb:coalgebra`; `r:reduction`;
      `dl:linear_map`; `bb:int->generator->int`; `&0`;
      `Gmsm (base_point X)`] BROWN_COLINEAR) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  (* (b) for N = M and N = M_t *)
  MP_TAC(SPECL [`X:simplicial_set`; `clgb:coalgebra`;
    `cob:chain_complex`;
    `cm:chain_complex`; `uu:chain_complex`;
    `cobar_twisting_perturbation clgb uu`]
    COBAR_TWISTING_PERTURBATION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`X:simplicial_set`; `clgb:coalgebra`;
    `cob:chain_complex`;
    `reduction_bottom r`; `ut:chain_complex`;
    `cobar_twisting_perturbation clgb ut`]
    COBAR_TWISTING_PERTURBATION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `complex_member ut = complex_member uu` ASSUME_TAC THENL
   [REWRITE_TAC[SYM(ASSUME `tensor_product cob cm = uu`);
      SYM(ASSUME `tensor_product cob (reduction_bottom r) = ut`)] THEN
    MATCH_MP_TAC TENSOR_PRODUCT_MEMBER_EQ THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [EXPAND_TAC "hat" THEN EXPAND_TAC "tu" THEN
    ASM_REWRITE_TAC[PERTURBED_COMPLEX_PARTS];
    ALL_TAC] THEN
  (* the differential: D_ut = D_uu + 1 (x) dl (the differential of M_t is
     D + dl), and the two perturbations agree *)
  SUBGOAL_THEN `valid_complex cob` ASSUME_TAC THENL
   [MP_TAC(SPECL [`X:simplicial_set`; `clgb:coalgebra`;
      `cob:chain_complex`] LOOP_COBAR_DIFFERENTIAL) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `valid_complex uu /\ valid_complex ut` STRIP_ASSUME_TAC
  THENL
   [REWRITE_TAC[SYM(ASSUME `tensor_product cob cm = uu`);
      SYM(ASSUME `tensor_product cob (reduction_bottom r) = ut`)] THEN
    ASM_SIMP_TAC[VALID_TENSOR_PRODUCT];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `x IN group_carrier (FST (complex_of uu) n) /\
                x IN group_carrier (FST (complex_of ut) n)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `x IN group_carrier (FST (complex_of tu) n)` THEN
    EXPAND_TAC "tu" THEN
    ASM_REWRITE_TAC[CARRIER_COMPLEX_OF; PERTURBED_COMPLEX_PARTS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `SND (complex_of tu) n x =
    frag_add (SND (complex_of uu) n x)
      (map_frag (cobar_twisting_perturbation clgb uu) n x) /\
    SND (complex_of hat) n x =
    frag_add (SND (complex_of ut) n x)
      (map_frag (cobar_twisting_perturbation clgb ut) n x)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [EXPAND_TAC "tu" THEN EXPAND_TAC "hat" THEN CONJ_TAC THEN
    MATCH_MP_TAC PERTURBED_DIFFERENTIAL THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `a /\ b ==> a /\ b`) THENL
     [MP_TAC(ISPECL [`uu:chain_complex`;
        `cobar_twisting_perturbation clgb uu`] PERTURBED_COMPLEX_PARTS);
      MP_TAC(ISPECL [`ut:chain_complex`;
        `cobar_twisting_perturbation clgb ut`] PERTURBED_COMPLEX_PARTS)]
    THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`cob:chain_complex`; `cm:chain_complex`;
    `reduction_bottom r`; `dl:linear_map`; `n:int`; `x:generator frag`]
    TENSOR_PERTURBED_DIFFERENTIAL) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN
    REWRITE_TAC[SYM(ASSUME `perturbed_complex cm dl =
      reduction_bottom r`)] THEN
    MATCH_MP_TAC PERTURBED_DIFFERENTIAL THEN
    MP_TAC(ISPECL [`cm:chain_complex`; `dl:linear_map`]
      PERTURBED_COMPLEX_PARTS) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  SUBST1_TAC(ISPECL [`clgb:coalgebra`; `ut:chain_complex`;
    `uu:chain_complex`] COBAR_TWISTING_PERTURBATION_FRAG) THEN
  GEN_REWRITE_TAC LAND_CONV [FRAG_MODULE
    `!a b c:generator frag. frag_add (frag_add a b) c =
                           frag_add (frag_add a c) b`] THEN
  REFL_TAC);;

(* a map that lowers a filtration F by one on the chains of degree n of
   a complex, and is 0 on those in F (&0), is nilpotent on F (&m): its
   m + 1-st power is 0 there (for the bounds of Lemmas loopreda and
   loopredb) *)
let FILTRATION_ITER_NILPOTENT = prove
 (`!F U c n.
     (!k y. y IN group_carrier (FST (complex_of c) n) /\ y IN F k
            ==> U y IN group_carrier (FST (complex_of c) n) /\
                U y IN F (k - &1)) /\
     (!y. y IN group_carrier (FST (complex_of c) n) /\ y IN F (&0)
          ==> U y = frag_0)
     ==> !m y. y IN group_carrier (FST (complex_of c) n) /\
               y IN F (&m)
               ==> ITER (SUC m) U y = frag_0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[ITER_ALT] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[CONJUNCT2 ITER_ALT] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  SUBGOAL_THEN `&m:int = &(SUC m) - &1` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN INT_ARITH_TAC;
    ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The reduction (f_a, g_a, h_a) before the perturbation.                    *)
(* ------------------------------------------------------------------------- *)

(* FRAG_LINEAR_ON_SUPPORT_TAC v ths: for a goal l = r between chains
   that are additive in the chain variable v, reduce it to the goal
   for v = frag_of a, for every generator a in the support of v (a
   variant of FRAG_LINEAR_IN_TAC, algebras.ml); the additivity is shown
   by rewriting with ths *)
let FRAG_LINEAR_ON_SUPPORT_TAC v ths =
  fun (asl,w as gl) ->
    let l,r = dest_eq w in
    let lin t =
      let th = BETA_RULE(ISPEC (mk_abs(v,t)) FRAG_EXTEND_OF_LINEAR) in
      SPEC v (MP th (prove(lhand(concl th),REWRITE_TAC ths))) in
    (GEN_REWRITE_TAC LAND_CONV [lin l] THEN
     GEN_REWRITE_TAC RAND_CONV [lin r] THEN
     MATCH_MP_TAC FRAG_EXTEND_EQ THEN BETA_TAC) gl;;

(* the map f_a of loop_space on tensors of chains: 0 on w (x) (x (x) y)
   when the degree of x is not 0 or the words of w are not empty, and y
   on [] (x) (x (x) y) for a generator x of degree 0 *)
let LOOP_LEFT_F_TENSOR = prove
 (`!S T n q m p s W X Y Z x.
     (~(p = &0)
      ==> map_frag (map_on_generators S T (&0) (\n t.
            match t with
              Tnpr (Deg d1 (Allp [])) (Deg d2 (Tnpr (Deg p y)
                (Deg q l)))
              -> if d1 = &0 /\ p = &0 then generator_combination n l
                 else zero_combination n
            | _ -> zero_combination n)) n
            (tensor_frag q m W (tensor_frag p s X Y)) = frag_0) /\
     ((!v. v IN frag_support W ==> ?h l. v = Allp (CONS h l))
      ==> map_frag (map_on_generators S T (&0) (\n t.
            match t with
              Tnpr (Deg d1 (Allp [])) (Deg d2 (Tnpr (Deg p y)
                (Deg q l)))
              -> if d1 = &0 /\ p = &0 then generator_combination n l
                 else zero_combination n
            | _ -> zero_combination n)) n
            (tensor_frag q m W Z) = frag_0) /\
     map_frag (map_on_generators S T (&0) (\n t.
       match t with
         Tnpr (Deg d1 (Allp [])) (Deg d2 (Tnpr (Deg p y)
           (Deg q l)))
         -> if d1 = &0 /\ p = &0 then generator_combination n l
            else zero_combination n
       | _ -> zero_combination n)) n
       (tensor_frag (&0) m (frag_of (Allp []))
          (tensor_frag (&0) s (frag_of x) Y)) = Y`,
  let ths = [MAP_ON_GENERATORS_PARTS; TENSOR_FRAG_CLAUSES;
             FRAG_EXTEND_0; FRAG_EXTEND_SUB; FRAG_MODULE
               `frag_sub frag_0 frag_0:generator frag = frag_0`] in
  REPEAT GEN_TAC THEN REPEAT CONJ_TAC THENL
   [DISCH_TAC THEN
    FRAG_ZERO_IN_TAC `W:generator frag` ths THEN
    FRAG_ZERO_IN_TAC `X:generator frag` ths THEN
    FRAG_ZERO_IN_TAC `Y:generator frag` ths THEN
    REWRITE_TAC[TENSOR_FRAG_CLAUSES; MAP_ON_GENERATORS_PARTS;
      FRAG_EXTEND_OF] THEN
    W(fun (_,w) ->
      let t = find_term (fun t ->
        try fst(dest_const(fst(strip_comb t))) = "Tnpr" &&
            is_var(rand(rand(rator t)))
        with Failure _ -> false) w in
      STRUCT_CASES_TAC(SPEC (rand(rand(rator t)))
        (CONJUNCT1 generator_CASES))) THEN
    TRY(STRUCT_CASES_TAC(ISPEC `a:graded_generator list`
      list_CASES)) THEN
    CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
    ASM_REWRITE_TAC[COMBINATION_ZERO];
    DISCH_TAC THEN
    FRAG_ZERO_IN_TAC `Z:generator frag` ths THEN
    FRAG_ZERO_IN_TAC `W:generator frag` ths THEN
    FIRST_X_ASSUM(fun th -> FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP th))
    THEN ASM_REWRITE_TAC[TENSOR_FRAG_CLAUSES; MAP_ON_GENERATORS_PARTS;
      FRAG_EXTEND_OF] THEN
    CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
    REWRITE_TAC[COMBINATION_ZERO];
    FRAG_LINEAR_IN_TAC `Y:generator frag` ths THEN
    REWRITE_TAC[TENSOR_FRAG_CLAUSES; MAP_ON_GENERATORS_PARTS;
      FRAG_EXTEND_OF] THEN
    CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
    REWRITE_TAC[CHAIN_OF_GENERATOR_COMBINATION]]);;

(* the map g_a of loop_space on chains: y goes to [] (x) (e (x) y) *)
let LOOP_LEFT_G_CHAIN = prove
 (`!S T e n Y.
     map_frag (map_on_generators S T (&0) (\n l.
       generator_combination n
         (Tnpr (Deg (&0) (Allp []))
            (Deg n (Tnpr (Deg (&0) e) (Deg n l)))))) n Y =
     tensor_frag (&0) n (frag_of (Allp []))
       (tensor_frag (&0) n (frag_of e) Y)`,
  let ths = [MAP_ON_GENERATORS_PARTS; TENSOR_FRAG_CLAUSES;
             FRAG_EXTEND_0; FRAG_EXTEND_SUB] in
  REPEAT GEN_TAC THEN
  FRAG_LINEAR_IN_TAC `Y:generator frag` ths THEN
  REWRITE_TAC[TENSOR_FRAG_CLAUSES; MAP_ON_GENERATORS_PARTS;
    FRAG_EXTEND_OF; CHAIN_OF_GENERATOR_COMBINATION]);;

(* a word with a last letter is a word with a first letter *)
let APPEND_SING_CONS = prove
 (`!l (h:A). APPEND l [h] = CONS (HD (APPEND l [h])) (TL
   (APPEND l [h]))`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[APPEND; HD; TL]);;

(* the map h_a of loop_space on tensors of chains: 0 on w (x) (x (x) y)
   when the degree of x is not 0 or w is the empty word, and on
   [w | c] (x) (x (x) y) with x of degree 0 it takes the last letter c
   off the word and puts it in the place of x *)
let LOOP_LEFT_H_TENSOR = prove
 (`!S T n q m p s d W X Y C x.
     (~(p = &0)
      ==> map_frag (map_on_generators S T (&1) (\n t.
            match t with
              Tnpr (Deg d1 (Allp (CONS a w0)))
                   (Deg d2 (Tnpr (Deg p y) (Deg d22 l))) ->
                if p = &0 then
                  let rw = REVERSE (CONS a w0) in
                  match HD rw with
                    Deg e c ->
                      generator_combination (n + &1)
                        (Tnpr (Deg (d1 - e + &1)
                                 (Allp (REVERSE (TL rw))))
                           (Deg (d2 + e)
                              (Tnpr (Deg e c) (Deg d22 l))))
                else zero_combination (n + &1)
            | _ -> zero_combination (n + &1))) n
            (tensor_frag q m W (tensor_frag p s X Y)) = frag_0) /\
     map_frag (map_on_generators S T (&1) (\n t.
       match t with
         Tnpr (Deg d1 (Allp (CONS a w0)))
              (Deg d2 (Tnpr (Deg p y) (Deg d22 l))) ->
           if p = &0 then
             let rw = REVERSE (CONS a w0) in
             match HD rw with
               Deg e c ->
                 generator_combination (n + &1)
                   (Tnpr (Deg (d1 - e + &1)
                            (Allp (REVERSE (TL rw))))
                      (Deg (d2 + e)
                         (Tnpr (Deg e c) (Deg d22 l))))
           else zero_combination (n + &1)
       | _ -> zero_combination (n + &1))) n
       (tensor_frag q m (frag_of (Allp [])) (tensor_frag p s X Y)) =
     frag_0 /\
     ((!v. v IN frag_support W ==> ?l. v = Allp l)
      ==> map_frag (map_on_generators S T (&1) (\n t.
       match t with
         Tnpr (Deg d1 (Allp (CONS a w0)))
              (Deg d2 (Tnpr (Deg p y) (Deg d22 l))) ->
           if p = &0 then
             let rw = REVERSE (CONS a w0) in
             match HD rw with
               Deg e c ->
                 generator_combination (n + &1)
                   (Tnpr (Deg (d1 - e + &1)
                            (Allp (REVERSE (TL rw))))
                      (Deg (d2 + e)
                         (Tnpr (Deg e c) (Deg d22 l))))
           else zero_combination (n + &1)
       | _ -> zero_combination (n + &1))) n
       (tensor_frag q m (cobar_suffix_frag d C W)
          (tensor_frag (&0) s (frag_of x) Y)) =
     tensor_frag (q - d + &1) (m + d) W (tensor_frag d s C Y))`,
  let ths = [MAP_ON_GENERATORS_PARTS; TENSOR_FRAG_CLAUSES;
             FRAG_EXTEND_0; FRAG_EXTEND_SUB; COBAR_SUFFIX_FRAG_CLAUSES;
             FRAG_MODULE
               `frag_sub frag_0 frag_0:generator frag = frag_0`] in
  REPEAT GEN_TAC THEN REPEAT CONJ_TAC THENL
   [DISCH_TAC THEN
    FRAG_ZERO_IN_TAC `W:generator frag` ths THEN
    FRAG_ZERO_IN_TAC `X:generator frag` ths THEN
    FRAG_ZERO_IN_TAC `Y:generator frag` ths THEN
    REWRITE_TAC[TENSOR_FRAG_CLAUSES; MAP_ON_GENERATORS_PARTS;
      FRAG_EXTEND_OF] THEN
    W(fun (_,w) ->
      let t = find_term (fun t ->
        try fst(dest_const(fst(strip_comb t))) = "Tnpr" &&
            is_var(rand(rand(rator t)))
        with Failure _ -> false) w in
      STRUCT_CASES_TAC(SPEC (rand(rand(rator t)))
        (CONJUNCT1 generator_CASES))) THEN
    TRY(STRUCT_CASES_TAC(ISPEC `a:graded_generator list`
      list_CASES)) THEN
    CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
    ASM_REWRITE_TAC[COMBINATION_ZERO];
    FRAG_ZERO_IN_TAC `X:generator frag` ths THEN
    FRAG_ZERO_IN_TAC `Y:generator frag` ths THEN
    REWRITE_TAC[TENSOR_FRAG_CLAUSES; MAP_ON_GENERATORS_PARTS;
      FRAG_EXTEND_OF] THEN
    CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
    REWRITE_TAC[COMBINATION_ZERO];
    DISCH_TAC THEN
    FRAG_LINEAR_ON_SUPPORT_TAC `W:generator frag` ths THEN
    X_GEN_TAC `v:generator` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `v:generator`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `l:graded_generator
      list` SUBST1_TAC) THEN
    FRAG_LINEAR_IN_TAC `C:generator frag` ths THEN
    FRAG_LINEAR_IN_TAC `Y:generator frag` ths THEN
    REWRITE_TAC[COBAR_SUFFIX_FRAG_CLAUSES; TENSOR_FRAG_CLAUSES;
      MAP_ON_GENERATORS_PARTS; FRAG_EXTEND_OF] THEN
    ONCE_REWRITE_TAC[APPEND_SING_CONS] THEN
    CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
    REWRITE_TAC[GSYM APPEND_SING_CONS; LET_DEF; LET_END_DEF] THEN
    REWRITE_TAC[REVERSE_APPEND; REVERSE; APPEND; HD; TL;
      REVERSE_REVERSE] THEN
    CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
    REWRITE_TAC[injectivity "graded_generator"] THEN
    CONV_TAC(TOP_DEPTH_CONV UNWIND_CONV) THEN
    REWRITE_TAC[EXISTS_UNIQUE_REFL; SELECT_REFL;
      CHAIN_OF_GENERATOR_COMBINATION]]);;

(* an extension that vanishes on the support of a chain except at one
   generator t0 is the coefficient of t0 times its value there *)
let FRAG_EXTEND_SINGLE = prove
 (`!(f:A->B frag) z t0.
     (!t. t IN frag_support z /\ ~(t = t0) ==> f t = frag_0)
     ==> frag_extend f z = frag_cmul (dest_frag z t0) (f t0)`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `frag_extend (\t. if t = t0 then (f:A->B frag) t0 else
     frag_0) z` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FRAG_EXTEND_EQ THEN X_GEN_TAC `t:A` THEN DISCH_TAC THEN
    BETA_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[FRAG_EXTEND] THEN
  REWRITE_TAC[COND_RAND; FRAG_MODULE `frag_cmul c frag_0:B frag =
    frag_0`] THEN
  REWRITE_TAC[MESON[]
   `(if t = t0 then frag_cmul (dest_frag z t) (f t0) else frag_0) =
    (if t = t0 then frag_cmul (dest_frag z t0) ((f:A->B frag) t0)
     else frag_0)`] THEN
  REWRITE_TAC[GSYM NEUTRAL_FRAG_ADD] THEN
  SIMP_TAC[MATCH_MP ITERATE_DELTA MONOIDAL_FRAG_ADD; IN_UNIV]);;

(* the generators of the coaction of x (x) y, for a generator x of C of
   degree r: they are a (x) (b (x) y) with generators a and b of C of
   the degrees p and r - p (the coaction is A (Delta x (x) y)) *)
let COACTION_GENERATOR_SUPPORT = prove
 (`!clgb r q x y t.
     valid_coalgebra clgb /\
     complex_member (coalgebra_complex clgb) r x /\
     t IN frag_support
            (coaction_frag clgb (frag_of (Tnpr (Deg r x) (Deg q y))))
     ==> ?p a b.
           t = Tnpr (Deg p a)
                 (Deg ((r - p) + q) (Tnpr (Deg (r - p) b) (Deg q y))) /\
           complex_member (coalgebra_complex clgb) p a /\
           complex_member (coalgebra_complex clgb) (r - p) b`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[coaction_frag; FRAG_EXTEND_OF] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP VALID_COALGEBRA_FACTS) THEN
  SUBGOAL_THEN
   `map_frag (coproduct clgb) r (frag_of x) IN
    group_carrier (FST (complex_of (tensor_product (coalgebra_complex
      clgb) (coalgebra_complex clgb))) r)`
  MP_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[FRAG_OF_CARRIER];
    ALL_TAC] THEN
  REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM; SUBSET] THEN
  DISCH_TAC THEN
  UNDISCH_TAC `t IN frag_support (tensor_assoc_frag
    (tensor_frag r q (map_frag (coproduct clgb) r (frag_of x))
       (frag_of y)))` THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV o RAND_CONV)
    [CONJUNCT1 TENSOR_FRAG_GENERATORS] THEN
  REWRITE_TAC[tensor_assoc_frag; FRAG_EXTEND_FRAG_EXTEND] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[SUBSET]
    FRAG_SUPPORT_FRAG_EXTEND)) THEN
  REWRITE_TAC[IN_UNIONS; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:generator->bool` (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `u:generator` STRIP_ASSUME_TAC) MP_TAC)) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `u:generator`) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    (CONJUNCT1(CONJUNCT2 TENSOR_PRODUCT_CLAUSES))) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[TENSOR_PRODUCT_CLAUSES]) THEN
  REWRITE_TAC[TENSOR_FRAG_CLAUSES; FRAG_EXTEND_OF] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  REWRITE_TAC[FRAG_SUPPORT_OF; IN_SING] THEN DISCH_THEN SUBST1_TAC THEN
  MAP_EVERY EXISTS_TAC [`p:int`; `x':generator`; `y':generator`] THEN
  SUBGOAL_THEN `r - p:int = q'` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ASM_REWRITE_TAC[]]);;

(* running text before Lemma cobarpert, bp-m8.tex: w |> y on a word w
   is the sum over the terms of y; it is 0 on y = x' (x) z' with |x'| <
   1; and it is bilinear *)
let COBAR_APPEND_FRAG_CLAUSES = prove
 (`(!l y. cobar_append_frag (frag_of (Allp l)) y =
          frag_extend (\t.
            match t with
              Tnpr (Deg p x') (Deg m z') ->
                if &1 <= p
                then tensor_frag (cobar_word_degree l + (p - &1)) m
                       (frag_of (Allp (APPEND l [Deg p x'])))
                       (frag_of z')
                else frag_0
            | _ -> frag_0) y) /\
   (!w. cobar_append_frag w frag_0 = frag_0) /\
   (!y. cobar_append_frag frag_0 y = frag_0) /\
   (!w y1 y2. cobar_append_frag w (frag_add y1 y2) =
              frag_add (cobar_append_frag w y1)
                (cobar_append_frag w y2)) /\
   (!w y1 y2. cobar_append_frag w (frag_sub y1 y2) =
              frag_sub (cobar_append_frag w y1)
                (cobar_append_frag w y2)) /\
   (!w k y. cobar_append_frag w (frag_cmul k y) =
            frag_cmul k (cobar_append_frag w y)) /\
   (!w1 w2 y. cobar_append_frag (frag_add w1 w2) y =
              frag_add (cobar_append_frag w1 y)
                (cobar_append_frag w2 y)) /\
   (!w1 w2 y. cobar_append_frag (frag_sub w1 w2) y =
              frag_sub (cobar_append_frag w1 y)
                (cobar_append_frag w2 y)) /\
   (!k w y. cobar_append_frag (frag_cmul k w) y =
            frag_cmul k (cobar_append_frag w y)) /\
   (!w p m u z. p < &1 ==> cobar_append_frag w (tensor_frag p m u z) =
                           frag_0)`,
  SUBGOAL_THEN
   `!l y. cobar_append_frag (frag_of (Allp l)) y =
          frag_extend (\t.
            match t with
              Tnpr (Deg p x') (Deg m z') ->
                if &1 <= p
                then tensor_frag (cobar_word_degree l + (p - &1)) m
                       (frag_of (Allp (APPEND l [Deg p x'])))
                       (frag_of z')
                else frag_0
            | _ -> frag_0) y`
  ASSUME_TAC THENL
   [REWRITE_TAC[cobar_append_frag; FRAG_EXTEND_OF] THEN
    CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
    REWRITE_TAC[COBAR_SUFFIX_FRAG_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. frag_extend (\t:generator. frag_0:generator frag) y = frag_0`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC FRAG_EXTEND_EQ_0 THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v y. ~(?l. v = Allp l) ==> cobar_append_frag (frag_of v)
     y = frag_0`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    STRUCT_CASES_TAC(SPEC `v:generator` (CONJUNCT1
      generator_CASES)) THEN
    REWRITE_TAC[cobar_append_frag; FRAG_EXTEND_OF;
      injectivity "generator"; distinctness "generator"] THEN
    CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v. ?f. !y. cobar_append_frag (frag_of v) y =
                frag_extend (f:generator->generator frag) y`
  ASSUME_TAC THENL
   [GEN_TAC THEN ASM_CASES_TAC `?l. (v:generator) = Allp l` THENL
     [FIRST_X_ASSUM(CHOOSE_THEN SUBST1_TAC) THEN ASM_REWRITE_TAC[] THEN
      MESON_TAC[];
      EXISTS_TAC `\t:generator. frag_0:generator frag` THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w y. cobar_append_frag w y =
          frag_extend (\v. cobar_append_frag (frag_of v) y) w`
  (LABEL_TAC "ca") THENL
   [REWRITE_TAC[cobar_append_frag; FRAG_EXTEND_OF; ETA_AX];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  TRY(FIRST_X_ASSUM(fun th -> MATCH_ACCEPT_TAC th) THEN NO_TAC) THENL
   [USE_THEN "ca" (fun th -> ONCE_REWRITE_TAC[th]) THEN
    REMOVE_THEN "ca" (K ALL_TAC) THEN MATCH_MP_TAC FRAG_EXTEND_EQ_0 THEN
    X_GEN_TAC `v:generator` THEN DISCH_TAC THEN BETA_TAC THEN
    FIRST_X_ASSUM(CHOOSE_TAC o SPEC `v:generator`) THEN
    ASM_REWRITE_TAC[FRAG_EXTEND_0];
    USE_THEN "ca" (fun th -> ONCE_REWRITE_TAC[th]) THEN
    REMOVE_THEN "ca" (K ALL_TAC) THEN REWRITE_TAC[FRAG_EXTEND_0];
    USE_THEN "ca" (fun th -> ONCE_REWRITE_TAC[th]) THEN
    REMOVE_THEN "ca" (K ALL_TAC) THEN
    REWRITE_TAC[GSYM FRAG_EXTEND_POINTWISE] THEN
    MATCH_MP_TAC FRAG_EXTEND_EQ THEN X_GEN_TAC `v:generator` THEN
    DISCH_TAC THEN BETA_TAC THEN
    FIRST_X_ASSUM(CHOOSE_TAC o SPEC `v:generator` o check (fun th ->
      is_forall(concl th) && is_exists(snd(dest_forall(concl
        th))))) THEN
    ASM_REWRITE_TAC[FRAG_EXTEND_ADD];
    USE_THEN "ca" (fun th -> ONCE_REWRITE_TAC[th]) THEN
    REMOVE_THEN "ca" (K ALL_TAC) THEN
    REWRITE_TAC[GSYM FRAG_EXTEND_POINTWISE] THEN
    MATCH_MP_TAC FRAG_EXTEND_EQ THEN X_GEN_TAC `v:generator` THEN
    DISCH_TAC THEN BETA_TAC THEN
    FIRST_X_ASSUM(CHOOSE_TAC o SPEC `v:generator` o check (fun th ->
      is_forall(concl th) && is_exists(snd(dest_forall(concl
        th))))) THEN
    ASM_REWRITE_TAC[FRAG_EXTEND_SUB];
    USE_THEN "ca" (fun th -> ONCE_REWRITE_TAC[th]) THEN
    REMOVE_THEN "ca" (K ALL_TAC) THEN
    REWRITE_TAC[GSYM FRAG_EXTEND_POINTWISE] THEN
    MATCH_MP_TAC FRAG_EXTEND_EQ THEN X_GEN_TAC `v:generator` THEN
    DISCH_TAC THEN BETA_TAC THEN
    FIRST_X_ASSUM(CHOOSE_TAC o SPEC `v:generator` o check (fun th ->
      is_forall(concl th) && is_exists(snd(dest_forall(concl
        th))))) THEN
    ASM_REWRITE_TAC[FRAG_EXTEND_CMUL];
    USE_THEN "ca" (fun th -> ONCE_REWRITE_TAC[th]) THEN
    REMOVE_THEN "ca" (K ALL_TAC) THEN REWRITE_TAC[FRAG_EXTEND_ADD];
    USE_THEN "ca" (fun th -> ONCE_REWRITE_TAC[th]) THEN
    REMOVE_THEN "ca" (K ALL_TAC) THEN REWRITE_TAC[FRAG_EXTEND_SUB];
    USE_THEN "ca" (fun th -> ONCE_REWRITE_TAC[th]) THEN
    REMOVE_THEN "ca" (K ALL_TAC) THEN REWRITE_TAC[FRAG_EXTEND_CMUL];
    DISCH_TAC THEN USE_THEN "ca" (fun th -> ONCE_REWRITE_TAC[th]) THEN
    REMOVE_THEN "ca" (K ALL_TAC) THEN
    MATCH_MP_TAC FRAG_EXTEND_EQ_0 THEN
    X_GEN_TAC `v:generator` THEN DISCH_TAC THEN BETA_TAC THEN
    ASM_CASES_TAC `?l. (v:generator) = Allp l` THENL
     [FIRST_X_ASSUM(CHOOSE_THEN SUBST1_TAC) THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]] THEN
    FRAG_ZERO_IN_TAC `u:generator frag`
      [TENSOR_FRAG_CLAUSES; FRAG_EXTEND_0; FRAG_EXTEND_SUB;
       FRAG_MODULE `frag_sub frag_0 frag_0:generator
         frag = frag_0`] THEN
    FRAG_ZERO_IN_TAC `z:generator frag`
      [TENSOR_FRAG_CLAUSES; FRAG_EXTEND_0; FRAG_EXTEND_SUB;
       FRAG_MODULE `frag_sub frag_0 frag_0:generator
         frag = frag_0`] THEN
    REWRITE_TAC[TENSOR_FRAG_CLAUSES; FRAG_EXTEND_OF] THEN
    CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
    ASM_REWRITE_TAC[GSYM INT_NOT_LT]]);;

(* proof of Lemma loopreda, bp-m8.tex, the case [w' | c] (x) ( * (x) y):
   for a map hh that takes the last letter off as h_a does, and a chain
   Z of C (x) C of degree d (in the proof Delta c, so that tensor_assoc_frag
   (Z (x) y) is nabla (c (x) y)), w' |> A (Z (x) y) is hh of [w' | Z] (x)
   ( * (x) y) (the terms a (x) b of Z with |a| >= 1 and |b| >= 1) plus
   the sum of the [w' | a] (x) (b (x) y) over the terms with |a| >= 1 and
   |b| < 1 *)
let LOOP_LEFT_APPEND_SPLIT = prove
 (`!hh cc n d e q l x0 y Z.
     (!n q m d s C W Y.
        (!v. v IN frag_support W ==> ?l. v = Allp l)
        ==> map_frag hh n (tensor_frag q m (cobar_suffix_frag d C W)
              (tensor_frag (&0) s (frag_of x0) Y)) =
            tensor_frag (q - d + &1) (m + d) W (tensor_frag d s C Y)) /\
     e = cobar_word_degree l + (d - &1) /\
     Z IN group_carrier (FST (complex_of (tensor_product cc cc)) d)
     ==> cobar_append_frag (frag_of (Allp l))
           (tensor_assoc_frag (tensor_frag d q Z (frag_of y))) =
         frag_add
           (map_frag hh n
              (tensor_frag (e - &1) q
                 (cobar_suffix2_frag Z (frag_of (Allp l)))
                 (tensor_frag (&0) q (frag_of x0) (frag_of y))))
           (frag_extend (\t.
              match t with
                Tnpr (Deg p a) (Deg m u) ->
                  (match u with
                     Tnpr (Deg p' b) (Deg q' y') ->
                       if &1 <= p /\ ~(&1 <= p')
                       then tensor_frag (cobar_word_degree
                         l + (p - &1)) m
                              (frag_of (Allp (APPEND l [Deg p a])))
                              (frag_of u)
                       else frag_0
                   | _ -> frag_0)
              | _ -> frag_0)
            (tensor_assoc_frag (tensor_frag d q Z (frag_of y))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!n1 q1 m1 d1 s1 b l2 y'.
      map_frag hh n1
        (frag_of (Tnpr (Deg q1 (Allp (APPEND l2 [Deg d1 b])))
                    (Deg m1 (Tnpr (Deg (&0) x0) (Deg s1 y'))))) =
      frag_of (Tnpr (Deg (q1 - d1 + &1) (Allp l2))
                 (Deg (m1 + d1) (Tnpr (Deg d1 b) (Deg s1 y'))))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`n1:int`; `q1:int`;
      `m1:int`; `d1:int`;
      `s1:int`; `frag_of (b:generator)`; `frag_of (Allp l2)`;
      `frag_of (y':generator)`]) THEN
    REWRITE_TAC[COBAR_SUFFIX_FRAG_CLAUSES; TENSOR_FRAG_CLAUSES;
      FRAG_SUPPORT_OF; IN_SING] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `Z IN group_carrier (FST (complex_of
    (tensor_product cc cc))
    d)` THEN
  SPEC_TAC(`Z:generator frag`,`Z:generator frag`) THEN
  MATCH_MP_TAC TENSOR_GENERATOR_INDUCT THEN BETA_TAC THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[TENSOR_FRAG_CLAUSES; TENSOR_ASSOC_FRAG_LINEAR;
      COBAR_APPEND_FRAG_CLAUSES; cobar_suffix2_frag; FRAG_EXTEND_0;
      MAP_FRAG_ADDITIVE] THEN
    CONV_TAC FRAG_MODULE;
    MAP_EVERY X_GEN_TAC [`z1:generator frag`; `z2:generator frag`] THEN
    REWRITE_TAC[TENSOR_FRAG_CLAUSES; TENSOR_ASSOC_FRAG_LINEAR;
      COBAR_APPEND_FRAG_CLAUSES; cobar_suffix2_frag; FRAG_EXTEND_SUB;
      MAP_FRAG_ADDITIVE] THEN
    DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`p:int`; `p':int`; `a:generator`; `b:generator`]
  THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  REWRITE_TAC[TENSOR_FRAG_CLAUSES; tensor_assoc_frag;
    FRAG_EXTEND_OF] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  REWRITE_TAC[COBAR_APPEND_FRAG_CLAUSES; FRAG_EXTEND_OF;
    cobar_suffix2_frag] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  ASM_CASES_TAC `&1 <= p` THEN ASM_CASES_TAC `&1 <= p'` THEN
  ASM_REWRITE_TAC[TENSOR_FRAG_CLAUSES; MAP_FRAG_ADDITIVE;
    COBAR_SUFFIX_FRAG_CLAUSES; FRAG_MODULE
      `frag_add frag_0 x:generator frag = x /\
       frag_add x frag_0:generator frag = x /\
       frag_add frag_0 frag_0:generator frag = frag_0`] THEN
  AP_TERM_TAC THEN
  REWRITE_TAC[injectivity "generator";
    injectivity "graded_generator"] THEN
  ASM_ARITH_TAC);;

(* the tactics of the proof of LOOP_LEFT_BASE, after its setup *)

(* the clauses of TENSOR_FRAG_CLAUSES for 0 and the linear operations *)
let TENSOR_FRAG_LINEAR_CLAUSES = tl(tl(tl(CONJUNCTS
  TENSOR_FRAG_CLAUSES)));;

(* the generator case of TENSOR_GENERATOR_INDUCT on the chains of tu:
   the generator is w (x) (x (x) y) with w = Allp l of degree e, x of
   degree p and y of degree q, and the degree n is e + (p + q) *)
let LOOP_LEFT_GEN_TAC =
  MAP_EVERY X_GEN_TAC [`e:int`; `m:int`; `w:generator`;
    `z:generator`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM)
    (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  REWRITE_TAC[GSYM(ASSUME `tensor_product (chains X) cg = cm`)] THEN
  DISCH_THEN(fun th -> MP_TAC th THEN
    MP_TAC(MATCH_MP (CONJUNCT1(CONJUNCT2
      TENSOR_PRODUCT_CLAUSES)) th)) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`p:int`; `q:int`; `x:generator`;
    `y:generator`] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[TENSOR_PRODUCT_CLAUSES] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o check ((=) `complex_member cob e
    w` o concl)) THEN
  DISCH_THEN(fun th -> MP_TAC th THEN MP_TAC(REWRITE_RULE[ASSUME
    `complex_member cob = complex_member (vertical_cobar (chains X))`;
    VERTICAL_COBAR_MEMBER] th)) THEN
  DISCH_THEN(X_CHOOSE_THEN `l:graded_generator list`
    (SUBST1_TAC o CONJUNCT1)) THEN
  DISCH_TAC THEN REWRITE_TAC[GSYM(CONJUNCT1 TENSOR_FRAG_CLAUSES)];;

(* a member t of tu in the antecedent of the goal: t is
   w (x) (x (x) y), with w = Allp l of degree e, x of degree p and y of
   degree q, and the degree n is e + (p + q) *)
let LOOP_LEFT_MEMBER_TAC =
  REWRITE_TAC[ASSUME
    `complex_member tu = complex_member (tensor_product cob cm)`] THEN
  DISCH_THEN(fun th -> MP_TAC th THEN
    MP_TAC(MATCH_MP (CONJUNCT1(CONJUNCT2
      TENSOR_PRODUCT_CLAUSES)) th)) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`e:int`; `m:int`; `w:generator`;
    `z:generator`] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[TENSOR_PRODUCT_CLAUSES] THEN
  REWRITE_TAC[GSYM(ASSUME `tensor_product (chains X) cg = cm`)] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM)
    (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(fun th -> MP_TAC th THEN
    MP_TAC(MATCH_MP (CONJUNCT1(CONJUNCT2
      TENSOR_PRODUCT_CLAUSES)) th)) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`p:int`; `q:int`; `x:generator`;
    `y:generator`] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[TENSOR_PRODUCT_CLAUSES] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o check ((=) `complex_member cob e
    w` o concl)) THEN
  DISCH_THEN(fun th -> MP_TAC th THEN MP_TAC(REWRITE_RULE[ASSUME
    `complex_member cob = complex_member (vertical_cobar (chains X))`;
    VERTICAL_COBAR_MEMBER] th)) THEN
  DISCH_THEN(X_CHOOSE_THEN `l:graded_generator list`
    (SUBST1_TAC o CONJUNCT1)) THEN
  DISCH_TAC;;

(* the cases l = [] (then e = 0) and l = l' @ [Deg d c] (then d >= 2,
   and e = e' + (d - 1) for the degree e' of l') of a word Allp l of
   degree e among the assumptions *)
let LOOP_LEFT_WORD_CASES_TAC =
  ASM_CASES_TAC `l:graded_generator list = []` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    USE_THEN "deg" (fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th o
      check ((=) `complex_member cob e (Allp [])` o concl))) THEN
    REWRITE_TAC[COBAR_WORD_DEGREE_CLAUSES] THEN
    DISCH_THEN SUBST_ALL_TAC;
    SUBGOAL_THEN `?l' d c. l = APPEND l' [Deg d c]`
      (REPEAT_TCL CHOOSE_THEN SUBST_ALL_TAC) THENL
     [MP_TAC(ISPEC `l:graded_generator list` APPEND_BUTLAST_LAST) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPEC `LAST (l:graded_generator list)`
        (CONJUNCT1(CONJUNCT2(cases "graded_generator")))) THEN
      MESON_TAC[];
      ALL_TAC] THEN
    USE_THEN "last" (fun th -> FIRST_ASSUM(STRIP_ASSUME_TAC o
      MATCH_MP th o
      check (can (term_match [] `complex_member cob e
        (Allp (APPEND l' [Deg d c]))`) o concl))) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `e:int`)) THEN
    ABBREV_TAC `e' = cobar_word_degree l'`];;

(* the first part of the proof of Lemma "The left reduction" (Lemma
   loopreda, bp-m8.tex): (f_a, g_a, h_a) is a valid reduction from tu
   to A (the objects as loop_space defines them) *)
let LOOP_LEFT_BASE = prove
 (`!X gx cg cm r dl bb clgb cob uu tu fa ga ha.
     valid_simplicial_set X /\ reduced_simplicial_set X /\
     (!x. ~simplicial_member X (&1) x) /\
     gx = group_simplicial_set (loop_group X) /\ cg = chains gx /\
     cm = tensor_product (chains X) cg /\
     twisted_eilenberg_zilber (canonical_twisting X (loop_group X)) cm =
     (r,Pert dl bb) /\
     clgb = simplicial_coalgebra X (chains X) /\ cob = cobar clgb /\
     uu = tensor_product cob cm /\
     tu = perturbed_complex uu (cobar_twisting_perturbation clgb uu) /\
     fa = map_on_generators tu cg (&0) (\n t.
            match t with
              Tnpr (Deg d1 (Allp [])) (Deg d2 (Tnpr (Deg p y)
                (Deg q l)))
              -> if d1 = &0 /\ p = &0 then generator_combination n l
                 else zero_combination n
            | _ -> zero_combination n) /\
     ga = map_on_generators cg tu (&0) (\n l.
            generator_combination n
              (Tnpr (Deg (&0) (Allp []))
                 (Deg n (Tnpr (Deg (&0) (Gmsm (base_point X)))
                           (Deg n l))))) /\
     ha = map_on_generators tu tu (&1) (\n t.
            match t with
              Tnpr (Deg d1 (Allp (CONS a w0)))
                   (Deg d2 (Tnpr (Deg p y) (Deg d22 l))) ->
                if p = &0 then
                  let rw = REVERSE (CONS a w0) in
                  match HD rw with
                    Deg e c ->
                      generator_combination (n + &1)
                        (Tnpr (Deg (d1 - e + &1)
                                 (Allp (REVERSE (TL rw))))
                           (Deg (d2 + e)
                              (Tnpr (Deg e c) (Deg d22 l))))
                else zero_combination (n + &1)
            | _ -> zero_combination (n + &1))
     ==> valid_reduction (Rdct tu cg fa ga ha)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (* f_a, g_a and h_a on tensors *)
  SUBGOAL_THEN
   `(!n q m p s W X Y.
       ~(p = &0)
       ==> map_frag fa n (tensor_frag q m W (tensor_frag p s X Y)) =
           frag_0) /\
    (!n q m W Z.
       (!v. v IN frag_support W ==> ?h l. v = Allp (CONS h l))
       ==> map_frag fa n (tensor_frag q m W Z) = frag_0) /\
    (!n m s x Y.
       map_frag fa n (tensor_frag (&0) m (frag_of (Allp []))
         (tensor_frag (&0) s (frag_of x) Y)) = Y) /\
    (!n Y. map_frag ga n Y =
           tensor_frag (&0) n (frag_of (Allp []))
             (tensor_frag (&0) n (frag_of (Gmsm (base_point X))) Y)) /\
    (!n q m p s W X Y.
       ~(p = &0)
       ==> map_frag ha n (tensor_frag q m W (tensor_frag p s X Y)) =
           frag_0) /\
    (!n q m p s X Y.
       map_frag ha n (tensor_frag q m (frag_of (Allp []))
         (tensor_frag p s X Y)) = frag_0) /\
    (!n q m d s C W x Y.
       (!v. v IN frag_support W ==> ?l. v = Allp l)
       ==> map_frag ha n (tensor_frag q m (cobar_suffix_frag d C W)
             (tensor_frag (&0) s (frag_of x) Y)) =
           tensor_frag (q - d + &1) (m + d) W (tensor_frag d s C Y))`
  (fun th -> MAP_EVERY (fun (l,i) -> LABEL_TAC l (el i (CONJUNCTS th)))
     [("fz",0); ("fw",1); ("f1",2); ("g1",3); ("hz",4); ("h0",5);
      ("h1",6)]) THENL
   [MAP_EVERY (fun v -> FIRST_ASSUM(SUBST1_TAC o check ((=) v o lhs o
      concl))) [`fa:linear_map`; `ga:linear_map`; `ha:linear_map`] THEN
    REWRITE_TAC[LOOP_LEFT_G_CHAIN] THEN REPEAT CONJ_TAC THEN
    REPEAT GEN_TAC THEN
    REWRITE_TAC[LOOP_LEFT_F_TENSOR; LOOP_LEFT_H_TENSOR] THEN
    TRY(MATCH_ACCEPT_TAC(el 0 (CONJUNCTS(SPEC_ALL LOOP_LEFT_F_TENSOR))))
    THEN
    TRY(MATCH_ACCEPT_TAC(el 1 (CONJUNCTS(SPEC_ALL LOOP_LEFT_F_TENSOR))))
    THEN
    TRY(MATCH_ACCEPT_TAC(el 0 (CONJUNCTS(SPEC_ALL LOOP_LEFT_H_TENSOR))))
    THEN
    MATCH_ACCEPT_TAC(el 2 (CONJUNCTS(SPEC_ALL LOOP_LEFT_H_TENSOR)));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `map_source fa = tu /\ map_target fa = cg /\ map_degree fa = &0 /\
    map_source ga = cg /\ map_target ga = tu /\ map_degree ga = &0 /\
    map_source ha = tu /\ map_target ha = tu /\ map_degree ha = &1`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY (fun v -> FIRST_ASSUM(SUBST1_TAC o check ((=) v o lhs o
      concl))) [`fa:linear_map`; `ga:linear_map`; `ha:linear_map`] THEN
    REWRITE_TAC[MAP_ON_GENERATORS_PARTS];
    ALL_TAC] THEN
  (* the defining equations, turned around (gx and uu substituted) *)
  MAP_EVERY (fun v -> FIRST_X_ASSUM(SUBST_ALL_TAC o check ((=) v o lhs o
    concl))) [`gx:simplicial_set`; `uu:chain_complex`] THEN
  MAP_EVERY (fun v -> FIRST_X_ASSUM(fun th -> if is_eq(concl th) &&
    lhs(concl th) = v then ASSUME_TAC(SYM th) else failwith ""))
   [`fa:linear_map`; `ga:linear_map`; `ha:linear_map`;
     `tu:chain_complex`;
    `cob:chain_complex`; `clgb:coalgebra`; `cm:chain_complex`;
    `cg:chain_complex`] THEN
  (* Lemma "Low degrees" *)
  MP_TAC(SPECL [`X:simplicial_set`; `r:reduction`; `dl:linear_map`;
    `bb:int->generator->int`] LOOP_LOW_DEGREES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `valid_complex (chains X) /\ valid_complex cg`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[VALID_CHAINS] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check ((=) `cg:chain_complex` o rhs
      o concl)) THEN
    MATCH_MP_TAC VALID_CHAINS THEN
    MP_TAC(SPEC `X:simplicial_set` VALID_LOOP_GROUP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP VALID_SIMPLICIAL_GROUP_LAWS) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n x. complex_member (chains X) n x ==> &0 <= n`
  (LABEL_TAC "cpos") THENL
   [REWRITE_TAC[CHAINS_MEMBER] THEN
    FIRST_ASSUM(MP_TAC o REWRITE_RULE[VALID_SIMPLICIAL_SET_ALT] o check
      ((=) `valid_simplicial_set X` o concl)) THEN
    MESON_TAC[];
    ALL_TAC] THEN
  (* Theorem "The cobar construction" and Lemma "Cobar words" *)
  MP_TAC(SPECL [`X:simplicial_set`; `clgb:coalgebra`;
    `cob:chain_complex`]
    LOOP_COBAR_DIFFERENTIAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> let c = CONJUNCTS th in
    MAP_EVERY (ASSUME_TAC o C el c) [0; 1; 3; 4] THEN
    LABEL_TAC "split" (el 2 c) THEN LABEL_TAC "dcob" (el 5 c)) THEN
  SUBGOAL_THEN `coalgebra_complex clgb = chains X` ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check ((=) `clgb:coalgebra` o rhs
      o concl)) THEN
    REWRITE_TAC[simplicial_coalgebra; LET_DEF; LET_END_DEF;
      coalgebra_complex];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP VALID_COALGEBRA_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `complex_member cob = complex_member (vertical_cobar (chains X))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check ((=)
     `cob:chain_complex` o rhs
      o concl)) THEN
    REWRITE_TAC[cobar; cobar_of_vertical; PERTURBED_COMPLEX_PARTS] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `degree_one_cycles (chains X)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[degree_one_cycles]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!n x. complex_member cob n x ==> &0 <= n) /\
    (!e l. complex_member cob e (Allp l) ==> e = cobar_word_degree l) /\
    (!e l d c.
       complex_member cob e (Allp (APPEND l [Deg d c]))
       ==> complex_member cob (cobar_word_degree l) (Allp l) /\
           complex_member (chains X) d c /\ &2 <= d /\
           e = cobar_word_degree l + (d - &1))`
  (fun th -> ASSUME_TAC(CONJUNCT1 th) THEN
    LABEL_TAC "deg" (CONJUNCT1(CONJUNCT2 th)) THEN
    LABEL_TAC "last" (CONJUNCT2(CONJUNCT2 th))) THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(SPEC `chains X` COBAR_WORDS_MEMBERS) THEN
      ASM_SIMP_TAC[] THEN MESON_TAC[];
      REWRITE_TAC[VERTICAL_COBAR_MEMBER; injectivity "generator"] THEN
      MESON_TAC[];
      REPEAT GEN_TAC THEN
      REWRITE_TAC[VERTICAL_COBAR_MEMBER; injectivity "generator"] THEN
      REWRITE_TAC[UNWIND_THM1; ALL_APPEND; ALL;
        COBAR_WORD_DEGREE_APPEND; COBAR_WORD_DEGREE_CLAUSES] THEN
      CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
      REWRITE_TAC[INT_ADD_RID; INT_GE] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `d = &1` THENL
       [FIRST_X_ASSUM SUBST_ALL_TAC THEN
        FIRST_X_ASSUM(MP_TAC o check (can (term_match []
          `complex_member (chains X) (&1) c`) o concl)) THEN
        ASM_REWRITE_TAC[];
        ASM_ARITH_TAC]];
    ALL_TAC] THEN
  (* Lemma "The twisting by the cobar construction" (c) and (a) *)
  MP_TAC(SPECL [`X:simplicial_set`;
    `group_simplicial_set (loop_group X)`; `cm:chain_complex`;
    `r:reduction`; `dl:linear_map`; `bb:int->generator->int`;
    `clgb:coalgebra`; `cob:chain_complex`;
    `tensor_product cob cm`; `tensor_product cob (reduction_bottom r)`;
    `tu:chain_complex`;
    `perturbed_complex (tensor_product cob (reduction_bottom r))
       (cobar_twisting_perturbation clgb
          (tensor_product cob (reduction_bottom r)))`]
    COBAR_TWISTED_COMPLEXES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MAP_EVERY (ASSUME_TAC o C el (CONJUNCTS th))
    [0; 1; 5]) THEN
  MP_TAC(SPECL [`X:simplicial_set`; `clgb:coalgebra`;
    `cob:chain_complex`;
    `cm:chain_complex`; `tensor_product cob cm`;
    `cobar_twisting_perturbation clgb (tensor_product cob cm)`]
    COBAR_TWISTING_PERTURBATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MAP_EVERY (ASSUME_TAC o C el (CONJUNCTS th))
    [0; 1; 2; 3] THEN LABEL_TAC "dt" (el 4 (CONJUNCTS th))) THEN
  (* Lemma "The coaction" (c) *)
  MP_TAC(SPECL [`X:simplicial_set`; `clgb:coalgebra`]
    COACTION_LOW_TERMS)
  THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> LABEL_TAC "nab0" (CONJUNCT1 th) THEN
    LABEL_TAC "low" (CONJUNCT2 th)) THEN
  (* the members, carriers and differential of tu *)
  SUBGOAL_THEN `complex_member tu = complex_member
    (tensor_product cob cm)`
  (LABEL_TAC "mtu") THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check ((=) `tu:chain_complex` o rhs
      o concl)) THEN
    REWRITE_TAC[PERTURBED_COMPLEX_PARTS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. group_carrier (FST (complex_of tu) n) =
        group_carrier (FST (complex_of (tensor_product cob cm)) n)`
  (LABEL_TAC "ctu") THENL
   [ASM_REWRITE_TAC[CARRIER_COMPLEX_OF]; ALL_TAC] THEN
  SUBGOAL_THEN `valid_complex (tensor_product cob cm)` ASSUME_TAC THENL
   [MATCH_MP_TAC VALID_TENSOR_PRODUCT THEN
     ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!N e m w z.
      N = e + m /\ w IN group_carrier (FST (complex_of cob) e) /\
      z IN group_carrier (FST (complex_of cm) m)
      ==> SND (complex_of tu) N (tensor_frag e m w z) =
          frag_add
            (frag_add
               (tensor_frag (e - &1) m (SND (complex_of cob) e w) z)
               (frag_cmul (sign_power e)
                  (tensor_frag e (m - &1) w (SND (complex_of cm) m z))))
            (cobar_append_frag w (coaction_frag clgb z))`
  (LABEL_TAC "dtu") THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN
    MP_TAC(ISPECL [`tensor_product cob cm`; `tu:chain_complex`;
      `cobar_twisting_perturbation clgb (tensor_product cob cm)`;
      `e + m:int`; `tensor_frag e m w z`] PERTURBED_DIFFERENTIAL) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [USE_THEN "mtu" ACCEPT_TAC;
        FIRST_X_ASSUM(SUBST1_TAC o SYM o check ((=) `tu:chain_complex` o
          rhs o concl)) THEN
        MP_TAC(ISPECL [`tensor_product cob cm`;
          `cobar_twisting_perturbation clgb (tensor_product cob cm)`]
          PERTURBED_COMPLEX_PARTS) THEN
        ASM_REWRITE_TAC[] THEN MESON_TAC[];
        MATCH_MP_TAC TENSOR_FRAG_CARRIER THEN ASM_REWRITE_TAC[]];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`cob:chain_complex`; `cm:chain_complex`; `e + m:int`;
      `e:int`; `m:int`; `w:generator frag`; `z:generator frag`]
      TENSOR_DIFFERENTIAL_AT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "dt" (MP_TAC o SPECL [`e:int`; `m:int`; `w:generator frag`;
      `z:generator frag`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REFL_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!N p q x y.
      N = p + q /\ x IN group_carrier (FST (complex_of (chains X)) p) /\
      y IN group_carrier (FST (complex_of cg) q)
      ==> SND (complex_of cm) N (tensor_frag p q x y) =
          frag_add
            (tensor_frag (p - &1) q (SND (complex_of (chains X)) p x) y)
            (frag_cmul (sign_power p)
               (tensor_frag p (q - &1) x (SND (complex_of cg) q y)))`
  (LABEL_TAC "dm") THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check ((=) `cm:chain_complex` o rhs
      o concl)) THEN
    MATCH_MP_TAC TENSOR_DIFFERENTIAL_AT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the differentials in degree 0 *)
  SUBGOAL_THEN
   `SND (complex_of (chains X)) (&0) (frag_of (Gmsm (base_point X))) =
    frag_0 /\
    SND (complex_of cob) (&0) (frag_of (Allp [])) = frag_0`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC CARRIER_NEGATIVE_DEGREE THENL
     [EXISTS_TAC `chains X`; EXISTS_TAC `cob:chain_complex`] THEN
    EXISTS_TAC `&0 - &1` THEN
    REWRITE_TAC[INT_ARITH `&0 - &1 < &0`] THEN
    (CONJ_TAC THENL
      [FIRST_ASSUM ACCEPT_TAC;
       MATCH_MP_TAC DIFFERENTIAL_IN_CARRIER THEN
       ASM_REWRITE_TAC[FRAG_OF_CARRIER]]);
    ALL_TAC] THEN
  (* words *)
  SUBGOAL_THEN
   `!n x v. x IN group_carrier (FST (complex_of cob) n) /\
            v IN frag_support x ==> ?l. v = Allp l`
  (LABEL_TAC "words") THENL
   [REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM; SUBSET] THEN
    ASM_REWRITE_TAC[VERTICAL_COBAR_MEMBER] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e l v. ~(l = []) /\ complex_member cob e (Allp l) /\
            v IN frag_support (SND (complex_of cob) e
              (frag_of (Allp l)))
            ==> ?h l'. v = Allp (CONS h l')`
  (LABEL_TAC "nonempty") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    UNDISCH_TAC `v IN frag_support (SND (complex_of cob) e
      (frag_of (Allp l)))` THEN
    USE_THEN "split" (MP_TAC o SPECL [`e:int`; `frag_of (Allp l)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[FRAG_OF_CARRIER]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[SUBSET]
      FRAG_SUPPORT_ADD)) THEN
    FIRST_X_ASSUM(MP_TAC o check ((=) `complex_member cob e (Allp l)` o
      concl)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`chains X`; `e:int`; `l:graded_generator list`]
      (CONJUNCT1 COBAR_WORDS_LETTERS)) THEN
    MP_TAC(SPECL [`clgb:coalgebra`; `e:int`; `l:graded_generator list`]
      (CONJUNCT1(CONJUNCT2 COBAR_WORDS_LETTERS))) THEN
    ASM_REWRITE_TAC[cobar_letters; IN_ELIM_THM; IN_UNION] THEN
    SUBGOAL_THEN
     `!l:graded_generator list.
        ~(LENGTH l = (0:num)) ==> ?h t. l = CONS h t`
    MP_TAC THENL
     [LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; NOT_SUC] THEN
       MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(LENGTH (l:graded_generator list) = (0:num)) /\
                  ~(LENGTH (l:graded_generator list) + 1 = (0:num))`
    MP_TAC THENL
     [ASM_REWRITE_TAC[LENGTH_EQ_NIL] THEN ARITH_TAC; ALL_TAC] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  (* f_a is 0 on w |> y (the words of w |> y are not empty) *)
  SUBGOAL_THEN
   `!n l y. map_frag fa n (cobar_append_frag (frag_of (Allp l)) y) =
            frag_0`
  (LABEL_TAC "fA") THENL
   [REPEAT GEN_TAC THEN
    REWRITE_TAC[CONJUNCT1 COBAR_APPEND_FRAG_CLAUSES;
      MAP_FRAG_FRAG_EXTEND]
    THEN MATCH_MP_TAC FRAG_EXTEND_EQ_0 THEN X_GEN_TAC `t:generator` THEN
    DISCH_TAC THEN BETA_TAC THEN
    STRUCT_CASES_TAC(SPEC `t:generator` (CONJUNCT1
      generator_CASES)) THEN
    TRY(MAP_EVERY (fun v -> STRUCT_CASES_TAC(ISPEC v
      (CONJUNCT1(CONJUNCT2(cases "graded_generator")))))
      [`a0:graded_generator`; `a1:graded_generator`]) THEN
    CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
    REWRITE_TAC[MAP_FRAG_ADDITIVE] THEN
    COND_CASES_TAC THEN REWRITE_TAC[MAP_FRAG_ADDITIVE] THEN
    USE_THEN "fw" MATCH_MP_TAC THEN
    REWRITE_TAC[FRAG_SUPPORT_OF; IN_SING] THEN
    MESON_TAC[APPEND_SING_CONS];
    ALL_TAC] THEN
  (* the coaction on a generator x (x) y is A (Delta x (x) y) *)
  SUBGOAL_THEN
   `!d q c y.
      coaction_frag clgb (tensor_frag d q (frag_of c) (frag_of y)) =
      tensor_assoc_frag
        (tensor_frag d q (map_frag (coproduct clgb) d (frag_of c))
           (frag_of y))`
  (LABEL_TAC "nabgen") THENL
   [REWRITE_TAC[CONJUNCT1 TENSOR_FRAG_CLAUSES; coaction_frag;
      FRAG_EXTEND_OF] THEN
    CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
    REWRITE_TAC[injectivity "generator"; injectivity "graded_generator"]
    THEN CONV_TAC(TOP_DEPTH_CONV UNWIND_CONV) THEN
    REWRITE_TAC[EXISTS_UNIQUE_REFL; SELECT_REFL];
    ALL_TAC] THEN
  (* the case |x| >= 1 of D h_a + h_a D: h_a (w |> nabla (x (x) y)) is
     w (x) (x (x) y), by Lemma "The coaction" (c) *)
  SUBGOAL_THEN
   `!k l e p q x y.
      complex_member cob e (Allp l) /\ &1 <= p /\
      complex_member (chains X) p x /\ complex_member cg q y
      ==> map_frag ha k
            (cobar_append_frag (frag_of (Allp l))
               (coaction_frag clgb
                  (tensor_frag p q (frag_of x) (frag_of y)))) =
          tensor_frag e (p + q) (frag_of (Allp l))
            (tensor_frag p q (frag_of x) (frag_of y))`
  (LABEL_TAC "hA") THENL
   [REPEAT STRIP_TAC THEN
    REWRITE_TAC[CONJUNCT1 COBAR_APPEND_FRAG_CLAUSES;
      MAP_FRAG_FRAG_EXTEND]
    THEN REWRITE_TAC[CONJUNCT1 TENSOR_FRAG_CLAUSES] THEN
    W(fun (_,w) -> let fz = lhs w in
      MP_TAC(ISPECL [rand(rator fz); rand fz;
        `Tnpr (Deg p x) (Deg q (Tnpr (Deg (&0) (Gmsm (base_point X)))
           (Deg q y)))`] FRAG_EXTEND_SINGLE)) THEN
    ANTS_TAC THENL
     [X_GEN_TAC `t:generator` THEN STRIP_TAC THEN
      MP_TAC(SPECL [`clgb:coalgebra`; `p:int`; `q:int`; `x:generator`;
        `y:generator`; `t:generator`] COACTION_GENERATOR_SUPPORT) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[ASSUME `coalgebra_complex clgb = chains X`] THEN
      REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`p':int`; `a:generator`; `b:generator`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC) THEN
      BETA_TAC THEN CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
      COND_CASES_TAC THEN REWRITE_TAC[MAP_FRAG_ADDITIVE] THEN
      ASM_CASES_TAC `p - p' = &0` THENL
       [RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `p - p' = &0`]) THEN
        USE_THEN "low" (MP_TAC o SPECL [`p:int`; `q:int`; `x:generator`;
          `y:generator`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(MP_TAC o SPECL [`p':int`; `a:generator`; `&0 + q`;
          `b:generator`; `q:int`; `y:generator`] o CONJUNCT1) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
        FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th) &&
          is_eq(rand(concl th)))) THEN
        ASM_REWRITE_TAC[];
        REWRITE_TAC[GSYM(CONJUNCT1 TENSOR_FRAG_CLAUSES)] THEN
        USE_THEN "hz" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "low" (MP_TAC o SPECL [`p:int`; `q:int`; `x:generator`;
      `y:generator`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2 th)]) THEN
    BETA_TAC THEN CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
    ASM_REWRITE_TAC[FRAG_MODULE `frag_cmul (&1) x:generator frag = x`]
    THEN REWRITE_TAC[GSYM(CONJUNCT1 COBAR_SUFFIX_FRAG_CLAUSES);
      GSYM(CONJUNCT1 TENSOR_FRAG_CLAUSES)] THEN
    USE_THEN "h1" (MP_TAC o SPECL [`k:int`;
      `cobar_word_degree l + (p - &1)`; `q:int`; `p:int`; `q:int`;
      `frag_of (x:generator)`; `frag_of (Allp l)`;
      `Gmsm (base_point X)`; `frag_of (y:generator)`]) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FRAG_SUPPORT_OF; IN_SING] THEN MESON_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "deg" (fun th -> FIRST_ASSUM(SUBST1_TAC o MATCH_MP th o
      check ((=) `complex_member cob e (Allp l)` o concl))) THEN
    CONV_TAC INT_SUBTERMS_POLY_CONV THEN REFL_TAC;
    ALL_TAC] THEN
  (* the case [w' | c] (x) ( * (x) y) of D h_a + h_a D: the terms of w'
     |> nabla (c (x) y) whose second factor has left degree < 1 give
     the generator, by Lemma "The coaction" (c) *)
  SUBGOAL_THEN
   `!l d c q y.
      &1 <= d /\ complex_member (chains X) d c /\ complex_member cg q y
      ==> frag_extend (\t.
            match t with
              Tnpr (Deg p a) (Deg m u) ->
                (match u with
                   Tnpr (Deg p' b) (Deg q' y') ->
                     if &1 <= p /\ ~(&1 <= p')
                     then tensor_frag (cobar_word_degree l + (p - &1)) m
                            (frag_of (Allp (APPEND l [Deg p a])))
                            (frag_of u)
                     else frag_0
                 | _ -> frag_0)
            | _ -> frag_0)
            (coaction_frag clgb (tensor_frag d q (frag_of c)
              (frag_of y)))
          = tensor_frag (cobar_word_degree l + (d - &1)) q
              (frag_of (Allp (APPEND l [Deg d c])))
              (tensor_frag (&0) q (frag_of (Gmsm (base_point X)))
                 (frag_of y))`
  (LABEL_TAC "hC") THENL
   [REPEAT STRIP_TAC THEN
     REWRITE_TAC[CONJUNCT1 TENSOR_FRAG_CLAUSES] THEN
    W(fun (_,w) -> let fz = lhs w in
      MP_TAC(ISPECL [rand(rator fz); rand fz;
        `Tnpr (Deg d c) (Deg q (Tnpr (Deg (&0) (Gmsm (base_point X)))
           (Deg q y)))`] FRAG_EXTEND_SINGLE)) THEN
    ANTS_TAC THENL
     [X_GEN_TAC `t:generator` THEN STRIP_TAC THEN
      MP_TAC(SPECL [`clgb:coalgebra`; `d:int`; `q:int`; `c:generator`;
        `y:generator`; `t:generator`] COACTION_GENERATOR_SUPPORT) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[ASSUME `coalgebra_complex clgb = chains X`] THEN
      REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`p':int`; `a:generator`; `b:generator`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC) THEN
      BETA_TAC THEN CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `d - p' = &0` ASSUME_TAC THENL
       [USE_THEN "cpos" (MP_TAC o SPECL [`d - p'`; `b:generator`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        UNDISCH_TAC `&1 <= p' /\ ~(&1 <= d - p')` THEN INT_ARITH_TAC;
        ALL_TAC] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `d - p' = &0`]) THEN
      USE_THEN "low" (MP_TAC o SPECL [`d:int`; `q:int`; `c:generator`;
        `y:generator`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPECL [`p':int`; `a:generator`; `&0 + q`;
        `b:generator`; `q:int`; `y:generator`] o CONJUNCT1) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th) &&
        is_eq(rand(concl th)))) THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "low" (MP_TAC o SPECL [`d:int`; `q:int`; `c:generator`;
      `y:generator`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2 th)]) THEN
    BETA_TAC THEN CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
    ASM_REWRITE_TAC[FRAG_MODULE `frag_cmul (&1) x:generator frag = x`;
      INT_ARITH `~(&1 <= &0)`; CONJUNCT1 TENSOR_FRAG_CLAUSES];
    ALL_TAC] THEN
  (* h_a on [w' | c] (x) ( * (x) y) *)
  SUBGOAL_THEN
   `!n q m d s C l2 x Y.
      map_frag ha n (tensor_frag q m
        (cobar_suffix_frag d C (frag_of (Allp l2)))
        (tensor_frag (&0) s (frag_of x) Y)) =
      tensor_frag (q - d + &1) (m + d) (frag_of (Allp l2))
        (tensor_frag d s C Y)`
  (LABEL_TAC "h1w") THENL
   [REPEAT GEN_TAC THEN USE_THEN "h1" MATCH_MP_TAC THEN
    REWRITE_TAC[FRAG_SUPPORT_OF; IN_SING] THEN MESON_TAC[];
    ALL_TAC] THEN
  (* f_a h_a = 0 and h_a h_a = 0 *)
  SUBGOAL_THEN
   `!n x. x IN group_carrier (FST (complex_of tu) n)
          ==> map_frag fa (n + &1) (map_frag ha n x) = frag_0 /\
              map_frag ha (n + &1) (map_frag ha n x) = frag_0`
  (LABEL_TAC "fhhh") THENL
   [USE_THEN "ctu" (fun th -> REWRITE_TAC[th]) THEN GEN_TAC THEN
    MATCH_MP_TAC TENSOR_GENERATOR_INDUCT THEN BETA_TAC THEN
    REWRITE_TAC[MAP_FRAG_ADDITIVE] THEN CONJ_TAC THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC FRAG_MODULE;
      ALL_TAC] THEN
    LOOP_LEFT_GEN_TAC THEN
    ASM_CASES_TAC `p = &0` THENL
     [ALL_TAC;
      USE_THEN "hz" (fun th -> REWRITE_TAC[MATCH_MP th
        (ASSUME `~(p = &0)`)]) THEN
      REWRITE_TAC[MAP_FRAG_ADDITIVE]] THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN LOOP_LEFT_WORD_CASES_TAC THENL
     [USE_THEN "h0" (fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[MAP_FRAG_ADDITIVE];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM(CONJUNCT1 COBAR_SUFFIX_FRAG_CLAUSES)] THEN
    USE_THEN "h1w" (fun th -> REWRITE_TAC[th]) THEN
    SUBGOAL_THEN `~(d = &0)` ASSUME_TAC THENL
     [UNDISCH_TAC `&2 <= d` THEN INT_ARITH_TAC; ALL_TAC] THEN
    USE_THEN "fz" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `~(d = &0)`)]) THEN
    USE_THEN "hz" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `~(d = &0)`)]);
    ALL_TAC] THEN
  (* the differential of tu on a generator w (x) (x (x) y) *)
  SUBGOAL_THEN
   `!N e l p q x y.
      N = e + (p + q) /\ complex_member cob e (Allp l) /\
      complex_member (chains X) p x /\ complex_member cg q y
      ==> SND (complex_of tu) N
            (tensor_frag e (p + q) (frag_of (Allp l))
               (tensor_frag p q (frag_of x) (frag_of y))) =
          frag_add
            (frag_add
               (tensor_frag (e - &1) (p + q)
                  (SND (complex_of cob) e (frag_of (Allp l)))
                  (tensor_frag p q (frag_of x) (frag_of y)))
               (frag_cmul (sign_power e)
                  (tensor_frag e ((p + q) - &1) (frag_of (Allp l))
                     (frag_add
                        (tensor_frag (p - &1) q
                           (SND (complex_of (chains X)) p (frag_of x))
                           (frag_of y))
                        (frag_cmul (sign_power p)
                           (tensor_frag p (q - &1) (frag_of x)
                              (SND (complex_of cg) q (frag_of y))))))))
            (cobar_append_frag (frag_of (Allp l))
               (coaction_frag clgb
                  (tensor_frag p q (frag_of x) (frag_of y))))`
  (LABEL_TAC "DG") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "dtu" (MP_TAC o SPECL [`N:int`; `e:int`; `p + q:int`;
      `frag_of (Allp l)`; `tensor_frag p q (frag_of x)
        (frag_of y)`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[FRAG_OF_CARRIER] THEN
      REWRITE_TAC[GSYM(ASSUME `tensor_product (chains X) cg = cm`)] THEN
      MATCH_MP_TAC TENSOR_FRAG_CARRIER THEN
      ASM_REWRITE_TAC[FRAG_OF_CARRIER];
      DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "dm" (MP_TAC o SPECL [`p + q:int`; `p:int`; `q:int`;
      `frag_of (x:generator)`; `frag_of (y:generator)`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[FRAG_OF_CARRIER]; DISCH_THEN SUBST1_TAC] THEN
    REFL_TAC;
    ALL_TAC] THEN
  (* f_a is 0 on tensors with a non-empty word, and with the
     differential of one *)
  SUBGOAL_THEN
   `!n q m l Z. ~(l = [])
      ==> map_frag fa n (tensor_frag q m (frag_of (Allp l)) Z) = frag_0`
  (LABEL_TAC "fN") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "fw" MATCH_MP_TAC THEN
    REWRITE_TAC[FRAG_SUPPORT_OF; IN_SING] THEN
    MP_TAC(ISPEC `l:graded_generator list` list_CASES) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n q m e l Z. ~(l = []) /\ complex_member cob e (Allp l)
      ==> map_frag fa n (tensor_frag q m
            (SND (complex_of cob) e (frag_of (Allp l))) Z) = frag_0`
  (LABEL_TAC "fdN") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "fw" MATCH_MP_TAC THEN
    X_GEN_TAC `v:generator` THEN DISCH_TAC THEN
    USE_THEN "nonempty" (MP_TAC o SPECL [`e:int`;
      `l:graded_generator list`; `v:generator`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[]];
    ALL_TAC] THEN
  (* h_a on [w' | c] (x) ( * (x) y) with w' a differential *)
  SUBGOAL_THEN
   `!n q m d s C e l x Y. complex_member cob e (Allp l)
      ==> map_frag ha n (tensor_frag q m
            (cobar_suffix_frag d C
               (SND (complex_of cob) e (frag_of (Allp l))))
            (tensor_frag (&0) s (frag_of x) Y)) =
          tensor_frag (q - d + &1) (m + d)
            (SND (complex_of cob) e (frag_of (Allp l)))
            (tensor_frag d s C Y)`
  (LABEL_TAC "h1d") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "h1" MATCH_MP_TAC THEN
    GEN_TAC THEN DISCH_TAC THEN USE_THEN "words" MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`e - &1`;
      `SND (complex_of cob) e (frag_of (Allp l))`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC DIFFERENTIAL_IN_CARRIER THEN
    ASM_REWRITE_TAC[FRAG_OF_CARRIER];
    ALL_TAC] THEN
  (* f_a D = d f_a *)
  SUBGOAL_THEN
   `!n x. x IN group_carrier (FST (complex_of tu) n)
          ==> map_frag fa (n - &1) (SND (complex_of tu) n x) =
              SND (complex_of cg) n (map_frag fa n x)`
  (LABEL_TAC "fD") THENL
   [USE_THEN "ctu" (fun th -> REWRITE_TAC[th]) THEN GEN_TAC THEN
    MATCH_MP_TAC TENSOR_GENERATOR_INDUCT THEN BETA_TAC THEN
    REWRITE_TAC[MAP_FRAG_ADDITIVE; SND_COMPLEX_OF_CLAUSES] THEN
    CONJ_TAC THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN
       ASM_REWRITE_TAC[]; ALL_TAC] THEN
    LOOP_LEFT_GEN_TAC THEN
    USE_THEN "DG" (MP_TAC o SPECL [`e + p + q:int`; `e:int`;
      `l:graded_generator list`; `p:int`; `q:int`; `x:generator`;
      `y:generator`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC(MAP_FRAG_ADDITIVE :: MAP_FRAG_CMUL ::
      TENSOR_FRAG_LINEAR_CLAUSES) THEN
    USE_THEN "fA" (fun th -> REWRITE_TAC[th]) THEN
    ASM_CASES_TAC `p = &0` THENL
     [ALL_TAC;
      SUBGOAL_THEN `~(p - &1 = &0)` ASSUME_TAC THENL
       [DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o check ((=)
          `complex_member (chains X) p x` o concl)) THEN
        SUBGOAL_THEN `p = &1` SUBST1_TAC THENL
         [UNDISCH_TAC `p - &1 = &0` THEN INT_ARITH_TAC;
          ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      USE_THEN "fz" (fun th -> REWRITE_TAC[MATCH_MP th
        (ASSUME `~(p = &0)`); MATCH_MP th (ASSUME
          `~(p - &1 = &0)`)]) THEN
      REWRITE_TAC[SND_COMPLEX_OF_CLAUSES] THEN
        CONV_TAC FRAG_MODULE] THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check ((=)
      `complex_member (chains X) (&0) x` o concl)) THEN
    REWRITE_TAC[ASSUME `!x. complex_member (chains X) (&0) x <=>
      x = Gmsm (base_point X)`] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    LOOP_LEFT_WORD_CASES_TAC THENL
     [ASM_REWRITE_TAC(INT_ADD_LID :: MAP_FRAG_CMUL ::
       TENSOR_FRAG_LINEAR_CLAUSES) THEN
      USE_THEN "f1" (fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[MAP_FRAG_ADDITIVE; SIGN_POWER_VALUES] THEN
      CONV_TAC FRAG_MODULE;
      ALL_TAC] THEN
    SUBGOAL_THEN `~(APPEND l' [Deg d c] = [])` ASSUME_TAC THENL
     [REWRITE_TAC[APPEND_EQ_NIL; NOT_CONS_NIL]; ALL_TAC] THEN
    USE_THEN "fN" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `~(APPEND l' [Deg d c] = [])`)]) THEN
    USE_THEN "fdN" (fun th -> REWRITE_TAC[MATCH_MP th (CONJ
      (ASSUME `~(APPEND l' [Deg d c] = [])`)
      (ASSUME `complex_member cob (e' + (d - &1))
         (Allp (APPEND l' [Deg d c]))`))]) THEN
    REWRITE_TAC[SND_COMPLEX_OF_CLAUSES; MAP_FRAG_ADDITIVE] THEN
    CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  (* D h_a + h_a D = 1 - g_a f_a, as D h_a = (1 - g_a f_a) - h_a D *)
  SUBGOAL_THEN
   `!n x. x IN group_carrier (FST (complex_of tu) n)
          ==> SND (complex_of tu) (n + &1) (map_frag ha n x) =
              frag_sub (frag_sub x (map_frag ga n (map_frag fa n x)))
                (map_frag ha (n - &1) (SND (complex_of tu) n x))`
  (LABEL_TAC "Dh") THENL
   [USE_THEN "ctu" (fun th -> REWRITE_TAC[th]) THEN GEN_TAC THEN
    MATCH_MP_TAC TENSOR_GENERATOR_INDUCT THEN BETA_TAC THEN
    REWRITE_TAC[MAP_FRAG_ADDITIVE; SND_COMPLEX_OF_CLAUSES] THEN
    REPEAT CONJ_TAC THENL
     [CONV_TAC FRAG_MODULE;
      REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC FRAG_MODULE;
      ALL_TAC] THEN
    LOOP_LEFT_GEN_TAC THEN
    USE_THEN "DG" (MP_TAC o SPECL [`e + p + q:int`; `e:int`;
      `l:graded_generator list`; `p:int`; `q:int`; `x:generator`;
      `y:generator`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC(MAP_FRAG_ADDITIVE :: MAP_FRAG_CMUL ::
      TENSOR_FRAG_LINEAR_CLAUSES) THEN
    ASM_CASES_TAC `p = &0` THENL
     [ALL_TAC;
      SUBGOAL_THEN `~(p - &1 = &0) /\ &1 <= p` STRIP_ASSUME_TAC THENL
       [USE_THEN "cpos" (MP_TAC o SPECL [`p:int`; `x:generator`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
        ASM_CASES_TAC `p = &1` THENL
         [FIRST_X_ASSUM SUBST_ALL_TAC THEN
          FIRST_X_ASSUM(MP_TAC o check ((=)
            `complex_member (chains X) (&1) x` o concl)) THEN
          ASM_REWRITE_TAC[];
          MAP_EVERY UNDISCH_TAC [`~(p = &1)`; `~(p = &0)`; `&0 <= p`]
          THEN INT_ARITH_TAC];
        ALL_TAC] THEN
      USE_THEN "fz" (fun th -> REWRITE_TAC[MATCH_MP th
        (ASSUME `~(p = &0)`)]) THEN
      USE_THEN "hz" (fun th -> REWRITE_TAC[MATCH_MP th
        (ASSUME `~(p = &0)`); MATCH_MP th (ASSUME
          `~(p - &1 = &0)`)]) THEN
      USE_THEN "hA" (MP_TAC o SPECL [`(e + p + q) - &1:int`;
        `l:graded_generator list`; `e:int`; `p:int`; `q:int`;
        `x:generator`; `y:generator`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "g1" (fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC(SND_COMPLEX_OF_CLAUSES ::
        TENSOR_FRAG_LINEAR_CLAUSES) THEN
      CONV_TAC FRAG_MODULE] THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check ((=)
      `complex_member (chains X) (&0) x` o concl)) THEN
    REWRITE_TAC[ASSUME `!x. complex_member (chains X) (&0) x <=>
      x = Gmsm (base_point X)`] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    REWRITE_TAC[INT_ADD_LID] THEN
    SUBGOAL_THEN
     `!w. cobar_append_frag w (coaction_frag clgb
            (tensor_frag (&0) q (frag_of (Gmsm (base_point X)))
               (frag_of y))) = frag_0`
    (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN
      USE_THEN "nab0" (MP_TAC o SPECL [`q:int`;
        `frag_of (y:generator)`])
      THEN ANTS_TAC THENL
       [ASM_REWRITE_TAC[FRAG_OF_CARRIER]; DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC(last(CONJUNCTS COBAR_APPEND_FRAG_CLAUSES)) THEN
      INT_ARITH_TAC;
      ALL_TAC] THEN
    LOOP_LEFT_WORD_CASES_TAC THENL
     [ASM_REWRITE_TAC(INT_ADD_LID :: MAP_FRAG_CMUL ::
       TENSOR_FRAG_LINEAR_CLAUSES) THEN
      USE_THEN "f1" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "g1" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "h0" (fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[MAP_FRAG_ADDITIVE; SND_COMPLEX_OF_CLAUSES;
        INT_ADD_LID] THEN
      CONV_TAC FRAG_MODULE;
      ALL_TAC] THEN
    (* the generator [w' | c] (x) ( * (x) y), with c of degree d >= 2
       and w' of degree e' *)
    USE_THEN "fN" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `~(APPEND l' [Deg d c] = [])`)]) THEN
    USE_THEN "g1" (fun th -> REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC(MAP_FRAG_ADDITIVE :: MAP_FRAG_CMUL ::
      SIGN_POWER_VALUES :: TENSOR_FRAG_LINEAR_CLAUSES) THEN
    REWRITE_TAC[GSYM(CONJUNCT1 COBAR_SUFFIX_FRAG_CLAUSES)] THEN
    (* the differential of [w' | c], by Lemma "The cobar construction" *)
    USE_THEN "dcob" (MP_TAC o SPECL [`d:int`; `e':int`;
      `frag_of (c:generator)`; `l':graded_generator list`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[FRAG_OF_CARRIER]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC(MAP_FRAG_ADDITIVE :: MAP_FRAG_CMUL ::
      TENSOR_FRAG_LINEAR_CLAUSES) THEN
    USE_THEN "h1w" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "h1d" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `complex_member cob e' (Allp l')`)]) THEN
    SUBST1_TAC(INT_ARITH `(e' + (d - &1)) - d + &1 = e'`) THEN
    SUBST1_TAC(INT_ARITH `q + d:int = d + q`) THEN
    (* D h_a of the generator *)
    USE_THEN "DG" (MP_TAC o SPECL [`((e' + (d - &1)) + q) + &1`;
      `e':int`; `l':graded_generator list`; `d:int`; `q:int`;
      `c:generator`; `y:generator`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN INT_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "nabgen" (fun th -> REWRITE_TAC[th]) THEN
    (* w' |> nabla (c (x) y), by Lemma "The coaction" (c) *)
    MP_TAC(ISPECL [`ha:linear_map`; `chains X`;
      `((e' + (d - &1)) + q) - &1`; `d:int`; `e' + (d - &1)`; `q:int`;
      `l':graded_generator list`; `Gmsm (base_point X)`; `y:generator`;
      `map_frag (coproduct clgb) d (frag_of c)`]
      LOOP_LEFT_APPEND_SPLIT) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [REPEAT STRIP_TAC THEN USE_THEN "h1" MATCH_MP_TAC THEN
        FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[ASSUME `cobar_word_degree l' = e'`];
        MATCH_MP_TAC(ASSUME
         `!n x. x IN group_carrier (FST (complex_of (chains X)) n)
                ==> map_frag (coproduct clgb) n x IN
                    group_carrier (FST (complex_of
                      (tensor_product (chains X) (chains X))) n)`) THEN
        ASM_REWRITE_TAC[FRAG_OF_CARRIER]];
      DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
    USE_THEN "hC" (MP_TAC o SPECL [`l':graded_generator list`; `d:int`;
      `c:generator`; `q:int`; `y:generator`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `&2 <= d` THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    USE_THEN "nabgen" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[ASSUME `cobar_word_degree l' = e'`;
      GSYM(CONJUNCT1 COBAR_SUFFIX_FRAG_CLAUSES)] THEN
    REWRITE_TAC(MAP_FRAG_ADDITIVE :: MAP_FRAG_CMUL ::
      TENSOR_FRAG_LINEAR_CLAUSES) THEN
    CONV_TAC INT_SUBTERMS_POLY_CONV THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC)) THEN SIGN_CASES_TAC;
    ALL_TAC] THEN
  (* D g_a = g_a d *)
  SUBGOAL_THEN
   `!n y. y IN group_carrier (FST (complex_of cg) n)
          ==> SND (complex_of tu) n (map_frag ga n y) =
              map_frag ga (n - &1) (SND (complex_of cg) n y)`
  (LABEL_TAC "Dg") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "g1" (fun th -> REWRITE_TAC[th]) THEN
    SUBGOAL_THEN
     `tensor_frag (&0) n (frag_of (Gmsm (base_point X))) y IN
      group_carrier (FST (complex_of cm) n)`
    ASSUME_TAC THENL
     [REWRITE_TAC[GSYM(ASSUME `tensor_product (chains X) cg = cm`)] THEN
      GEN_REWRITE_TAC (RAND_CONV o ONCE_DEPTH_CONV)
        [INT_ARITH `n:int = &0 + n`] THEN
      MATCH_MP_TAC TENSOR_FRAG_CARRIER THEN
      ASM_REWRITE_TAC[FRAG_OF_CARRIER];
      ALL_TAC] THEN
    USE_THEN "dtu" (MP_TAC o SPECL [`n:int`; `&0`; `n:int`;
      `frag_of (Allp [])`;
      `tensor_frag (&0) n (frag_of (Gmsm (base_point X))) y`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[FRAG_OF_CARRIER; INT_ADD_LID];
      DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "dm" (MP_TAC o SPECL [`n:int`; `&0`; `n:int`;
      `frag_of (Gmsm (base_point X))`; `y:generator frag`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[FRAG_OF_CARRIER; INT_ADD_LID];
      DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "nab0" (MP_TAC o SPECL [`n:int`; `y:generator frag`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    SIMP_TAC[last(CONJUNCTS COBAR_APPEND_FRAG_CLAUSES);
      INT_ARITH `&0 < &1`] THEN
    ASM_REWRITE_TAC(SIGN_POWER_VALUES ::
      TENSOR_FRAG_LINEAR_CLAUSES) THEN
    CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  (* the maps are valid: their values are members *)
  SUBGOAL_THEN `valid_map fa /\ valid_map ga /\ valid_map ha`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [EXPAND_TAC "fa" THEN MATCH_MP_TAC VALID_MAP_ON_GENERATORS THEN
      MAP_EVERY X_GEN_TAC [`n:int`; `t:generator`] THEN
      LOOP_LEFT_MEMBER_TAC THEN
      STRUCT_CASES_TAC(ISPEC `l:graded_generator list` list_CASES) THEN
      CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
      REWRITE_TAC[COMBINATION_ZERO; INT_ADD_RID] THEN
      COND_CASES_TAC THEN REWRITE_TAC[COMBINATION_ZERO] THEN
      FIRST_X_ASSUM(CONJUNCTS_THEN SUBST_ALL_TAC) THEN
      REWRITE_TAC[INT_ADD_LID; INT_ADD_RID] THEN
      MATCH_MP_TAC(GEN_ALL(DISCH_ALL(CONJUNCT1(UNDISCH(SPEC_ALL
        COMBINATION_GENERATOR))))) THEN
      ASM_REWRITE_TAC[];
      EXPAND_TAC "ga" THEN MATCH_MP_TAC VALID_MAP_ON_GENERATORS THEN
      REPEAT STRIP_TAC THEN REWRITE_TAC[INT_ADD_RID] THEN
      MATCH_MP_TAC(GEN_ALL(DISCH_ALL(CONJUNCT1(UNDISCH(SPEC_ALL
        COMBINATION_GENERATOR))))) THEN
      REWRITE_TAC[ASSUME `complex_member tu =
        complex_member (tensor_product cob cm)`] THEN
      REWRITE_TAC[GSYM(ASSUME `tensor_product (chains X) cg = cm`);
        TENSOR_PRODUCT_CLAUSES] THEN
      ASM_REWRITE_TAC[INT_ADD_LID];
      EXPAND_TAC "ha" THEN MATCH_MP_TAC VALID_MAP_ON_GENERATORS THEN
      MAP_EVERY X_GEN_TAC [`n:int`; `t:generator`] THEN
      LOOP_LEFT_MEMBER_TAC THEN
      LOOP_LEFT_WORD_CASES_TAC THENL
       [CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
        REWRITE_TAC[COMBINATION_ZERO; INT_ADD_RID];
        ALL_TAC] THEN
      ONCE_REWRITE_TAC[APPEND_SING_CONS] THEN
      CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
      REWRITE_TAC[GSYM APPEND_SING_CONS; LET_DEF; LET_END_DEF] THEN
      REWRITE_TAC[REVERSE_APPEND; REVERSE; APPEND; HD; TL;
        REVERSE_REVERSE] THEN
      CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
      COND_CASES_TAC THEN REWRITE_TAC[COMBINATION_ZERO] THEN
      FIRST_X_ASSUM SUBST_ALL_TAC THEN
      REWRITE_TAC[injectivity "graded_generator"] THEN
      CONV_TAC(TOP_DEPTH_CONV UNWIND_CONV) THEN
      REWRITE_TAC[EXISTS_UNIQUE_REFL; SELECT_REFL] THEN
      MATCH_MP_TAC(GEN_ALL(DISCH_ALL(CONJUNCT1(UNDISCH(SPEC_ALL
        COMBINATION_GENERATOR))))) THEN
      REWRITE_TAC[ASSUME `complex_member tu =
        complex_member (tensor_product cob cm)`] THEN
      REWRITE_TAC[GSYM(ASSUME `tensor_product (chains X) cg = cm`);
        TENSOR_PRODUCT_CLAUSES] THEN
      SUBST1_TAC(INT_ARITH `(e' + (d - &1)) - d + &1 = e'`) THEN
      REWRITE_TAC[ASSUME `complex_member cob e' (Allp l')`;
        ASSUME `complex_member (chains X) d c`;
        ASSUME `complex_member cg q y`] THEN
      INT_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[valid_reduction; VALID_CHAIN_MAP_ALT] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  REWRITE_TAC(map ASSUME [`map_source fa = tu`; `map_target fa = cg`;
    `map_source ga = cg`; `map_target ga = tu`]) THEN
  REPEAT STRIP_TAC THENL
   [CONV_TAC SYM_CONV THEN USE_THEN "fD" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "Dg" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "g1" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "f1" (fun th -> REWRITE_TAC[th]);
    USE_THEN "Dh" (fun th -> FIRST_ASSUM(fun c ->
      REWRITE_TAC[MATCH_MP th c])) THEN
    CONV_TAC FRAG_MODULE;
    USE_THEN "fhhh" (fun th -> FIRST_ASSUM(fun c ->
      REWRITE_TAC[MATCH_MP th c]));
    USE_THEN "g1" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "h0" (fun th -> REWRITE_TAC[th]);
    USE_THEN "fhhh" (fun th -> FIRST_ASSUM(fun c ->
      REWRITE_TAC[MATCH_MP th c]))]);;

(* ------------------------------------------------------------------------- *)
(* Lemma "The left reduction".                                               *)
(* ------------------------------------------------------------------------- *)

(* Lemma loopreda, bp-m8.tex: red_a of loop_space is a valid reduction
   from hat to A; fa, ga, ha and reda are written as in loop_space, with
   C for cx, bp and empty_word expanded *)
let LOOP_LEFT_REDUCTION = prove
 (`!X gx cg cm r dl bb clgb cob uu ut tu hat fa ga ha reda.
     valid_simplicial_set X /\ reduced_simplicial_set X /\
     (!x. ~simplicial_member X (&1) x) /\
     gx = group_simplicial_set (loop_group X) /\ cg = chains gx /\
     cm = tensor_product (chains X) cg /\
     twisted_eilenberg_zilber (canonical_twisting X (loop_group X)) cm =
     (r,Pert dl bb) /\
     clgb = simplicial_coalgebra X (chains X) /\ cob = cobar clgb /\
     uu = tensor_product cob cm /\
     ut = tensor_product cob (reduction_bottom r) /\
     tu = perturbed_complex uu (cobar_twisting_perturbation clgb uu) /\
     hat = perturbed_complex ut (cobar_twisting_perturbation clgb ut) /\
     fa = map_on_generators tu cg (&0) (\n t.
            match t with
              Tnpr (Deg d1 (Allp [])) (Deg d2 (Tnpr (Deg p y)
                (Deg q l)))
              -> if d1 = &0 /\ p = &0 then generator_combination n l
                 else zero_combination n
            | _ -> zero_combination n) /\
     ga = map_on_generators cg tu (&0) (\n l.
            generator_combination n
              (Tnpr (Deg (&0) (Allp []))
                 (Deg n (Tnpr (Deg (&0) (Gmsm (base_point X)))
                           (Deg n l))))) /\
     ha = map_on_generators tu tu (&1) (\n t.
            match t with
              Tnpr (Deg d1 (Allp (CONS a w0)))
                   (Deg d2 (Tnpr (Deg p y) (Deg d22 l))) ->
                if p = &0 then
                  let rw = REVERSE (CONS a w0) in
                  match HD rw with
                    Deg e c ->
                      generator_combination (n + &1)
                        (Tnpr (Deg (d1 - e + &1)
                                 (Allp (REVERSE (TL rw))))
                           (Deg (d2 + e)
                              (Tnpr (Deg e c) (Deg d22 l))))
                else zero_combination (n + &1)
            | _ -> zero_combination (n + &1)) /\
     reda = special_perturbation_lemma (Rdct tu cg fa ga ha)
              (Pert (tensor_maps tu tu (identity_map cob) dl)
                 cobar_length_bound)
              hat
     ==> valid_reduction reda /\ reduction_top reda = hat /\
         reduction_bottom reda = cg`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (* the defining equations, turned around *)
  MAP_EVERY (fun v -> FIRST_X_ASSUM(fun th ->
      if is_eq(concl th) && lhs(concl th) = v then ASSUME_TAC(SYM th)
      else failwith ""))
   [`gx:simplicial_set`; `cg:chain_complex`; `cm:chain_complex`;
    `clgb:coalgebra`; `cob:chain_complex`; `uu:chain_complex`;
    `ut:chain_complex`; `tu:chain_complex`; `hat:chain_complex`;
    `fa:linear_map`; `ga:linear_map`; `ha:linear_map`;
    `reda:reduction`] THEN
  (* the reduction before the perturbation *)
  MP_TAC(SPECL [`X:simplicial_set`; `gx:simplicial_set`;
    `cg:chain_complex`; `cm:chain_complex`; `r:reduction`;
    `dl:linear_map`; `bb:int->generator->int`; `clgb:coalgebra`;
    `cob:chain_complex`; `uu:chain_complex`; `tu:chain_complex`;
    `fa:linear_map`; `ga:linear_map`; `ha:linear_map`] LOOP_LEFT_BASE)
  THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  (* Lemma "The twisting by the cobar construction" (c) *)
  MP_TAC(SPECL [`X:simplicial_set`; `gx:simplicial_set`;
    `cm:chain_complex`; `r:reduction`; `dl:linear_map`;
    `bb:int->generator->int`; `clgb:coalgebra`; `cob:chain_complex`;
    `uu:chain_complex`; `ut:chain_complex`; `tu:chain_complex`;
    `hat:chain_complex`] COBAR_TWISTED_COMPLEXES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> let c = CONJUNCTS th in
    MAP_EVERY (ASSUME_TAC o C el c) [5; 6; 7] THEN
    LABEL_TAC "dhat" (el 8 c)) THEN
  (* dl is a valid map of degree -1 on cm (Theorem "The twisted
     Eilenberg-Zilber reduction") *)
  MP_TAC(SPEC `X:simplicial_set` LOOP_SETTING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPEC `canonical_twisting X (loop_group X)`
    VALID_TWISTED_EILENBERG_ZILBER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r':reduction` (X_CHOOSE_THEN
    `dl':linear_map`
    (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC))) THEN
  REWRITE_TAC[PAIR_EQ; injectivity "perturbation"] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN (SUBST_ALL_TAC o SYM)) THEN
  (* Lemma "Low degrees" *)
  MP_TAC(SPECL [`X:simplicial_set`; `r:reduction`; `dl:linear_map`;
    `bb:int->generator->int`] LOOP_LOW_DEGREES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[] THEN STRIP_TAC]
  THEN
  (* Lemma "The cobar construction" *)
  MP_TAC(SPECL [`X:simplicial_set`; `clgb:coalgebra`;
    `cob:chain_complex`] LOOP_COBAR_DIFFERENTIAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  (* the members and carriers of tu and hat *)
  SUBGOAL_THEN `complex_member tu = complex_member uu` ASSUME_TAC THENL
   [EXPAND_TAC "tu" THEN REWRITE_TAC[PERTURBED_COMPLEX_PARTS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. group_carrier (FST (complex_of hat) n) =
        group_carrier (FST (complex_of tu) n)`
  (LABEL_TAC "ch") THENL
   [ASM_REWRITE_TAC[CARRIER_COMPLEX_OF]; ALL_TAC] THEN
  (* the perturbation Delta_a = 1 (x) dl, by Theorem "Tensor products"
     (c) *)
  ABBREV_TAC `Da = tensor_maps tu tu (identity_map cob) dl` THEN
  MP_TAC(ISPECL [`tu:chain_complex`; `tu:chain_complex`;
    `identity_map cob`; `dl:linear_map`] VALID_TENSOR_MAPS) THEN
  ASM_REWRITE_TAC[MAP_FRAG_IDENTITY_MAP; VALID_IDENTITY_MAP] THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN EXPAND_TAC "uu" THEN
    MATCH_MP_TAC TENSOR_MEMBER_EXTENSIONAL THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[INT_ADD_LID] THEN STRIP_TAC] THEN
  SUBGOAL_THEN `!e. sign_power (-- &1 * e) = sign_power e`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[INT_ARITH `-- &1 * e = &0 - e`;
      SIGN_POWER_ADD; SIGN_POWER_VALUES; INT_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n x. x IN group_carrier (FST (complex_of tu) n)
          ==> map_frag Da n x =
              frag_extend (\t.
                match t with
                  Tnpr (Deg e w) (Deg m z) ->
                    frag_cmul (sign_power e)
                      (tensor_frag e (m - &1) (frag_of w)
                         (map_frag dl m (frag_of z)))
                | _ -> frag_0) x`
  (LABEL_TAC "Dv") THENL
   [REPEAT STRIP_TAC THEN
    GEN_REWRITE_TAC LAND_CONV [MAP_FRAG_ON_GENERATORS] THEN
    MATCH_MP_TAC FRAG_EXTEND_EQ THEN X_GEN_TAC `t:generator` THEN
    DISCH_TAC THEN BETA_TAC THEN
    SUBGOAL_THEN `complex_member (tensor_product cob cm) n t` MP_TAC
    THENL
     [UNDISCH_TAC `x IN group_carrier (FST (complex_of tu) n)` THEN
      ASM_REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM; SUBSET] THEN
      DISCH_THEN(MP_TAC o SPEC `t:generator`) THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]] THEN
    EXPAND_TAC "uu" THEN
    DISCH_THEN(fun th -> MP_TAC th THEN MP_TAC(MATCH_MP
      (CONJUNCT1(CONJUNCT2 TENSOR_PRODUCT_CLAUSES)) th)) THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`e:int`; `m:int`; `w:generator`;
      `z:generator`] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[TENSOR_PRODUCT_CLAUSES] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) STRIP_ASSUME_TAC) THEN
    CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
    REWRITE_TAC[GSYM(CONJUNCT1 TENSOR_FRAG_CLAUSES)] THEN
    FIRST_X_ASSUM(fun th -> MP_TAC(SPECL [`e:int`; `m:int`;
      `frag_of (w:generator)`; `frag_of (z:generator)`] th) THEN
      check (fun _ -> can (find_term ((=) `Da:linear_map`)) (concl th))
        ALL_TAC) THEN
    ASM_REWRITE_TAC[FRAG_OF_CARRIER] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[INT_ADD_RID; INT_ARITH `m + -- &1 = m - &1`];
    ALL_TAC] THEN
  (* the perturbed complex of tu and Delta_a has the differential of
     hat *)
  SUBGOAL_THEN
   `!n x. x IN group_carrier (FST (complex_of tu) n)
          ==> SND (complex_of (perturbed_complex tu Da)) n x =
              SND (complex_of hat) n x`
  (LABEL_TAC "dper") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`tu:chain_complex`; `perturbed_complex tu Da`;
      `Da:linear_map`; `n:int`; `x:generator frag`]
      PERTURBED_DIFFERENTIAL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[PERTURBED_COMPLEX_PARTS] THEN
      MP_TAC(ISPECL [`tu:chain_complex`; `Da:linear_map`]
        PERTURBED_COMPLEX_PARTS) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "dhat" (fun th ->
      FIRST_ASSUM(SUBST1_TAC o MATCH_MP th)) THEN
    USE_THEN "Dv" (fun th -> FIRST_ASSUM(SUBST1_TAC o MATCH_MP th)) THEN
    REFL_TAC;
    ALL_TAC] THEN
  (* the bound: Delta_a keeps the words, and h_a takes a letter off *)
  SUBGOAL_THEN
   `!e m l Z k. &(LENGTH (l:graded_generator list)) <= k
      ==> tensor_frag e m (frag_of (Allp l)) Z IN
          cobar_length_filtration k`
  (LABEL_TAC "tF") THENL
   [REPEAT STRIP_TAC THEN
    GEN_REWRITE_TAC LAND_CONV [CONJUNCT2 TENSOR_FRAG_GENERATORS] THEN
    MATCH_MP_TAC(el 4 (CONJUNCTS COBAR_LENGTH_FILTRATION_CLOSED)) THEN
    REWRITE_TAC[CONJUNCT1 TENSOR_FRAG_CLAUSES; cobar_length_filtration;
      IN_ELIM_THM; FRAG_SUPPORT_OF; IN_SING] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[injectivity "generator";
      injectivity "graded_generator"] THEN
    UNDISCH_TAC `&(LENGTH (l:graded_generator list)) <= k` THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n k y. y IN group_carrier (FST (complex_of tu) n) /\
            y IN cobar_length_filtration k
            ==> map_frag Da n y IN cobar_length_filtration k`
  (LABEL_TAC "DF") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "Dv" (fun th -> FIRST_ASSUM(SUBST1_TAC o MATCH_MP th)) THEN
    MATCH_MP_TAC(el 4 (CONJUNCTS COBAR_LENGTH_FILTRATION_CLOSED)) THEN
    X_GEN_TAC `t:generator` THEN DISCH_TAC THEN
    UNDISCH_TAC `y IN cobar_length_filtration k` THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
      [cobar_length_filtration] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `t:generator`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
    MATCH_MP_TAC(MESON[COBAR_LENGTH_FILTRATION_CLOSED]
      `!k c x. x IN cobar_length_filtration k
               ==> frag_cmul c x IN cobar_length_filtration k`) THEN
    USE_THEN "tF" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* h_a and g_a on tensors of chains *)
  SUBGOAL_THEN
   `(!n q m p s W X Y.
       ~(p = &0)
       ==> map_frag ha n (tensor_frag q m W (tensor_frag p s X Y)) =
           frag_0) /\
    (!n q m p s X Y.
       map_frag ha n (tensor_frag q m (frag_of (Allp []))
         (tensor_frag p s X Y)) = frag_0) /\
    (!n q m d s C W x Y.
       (!v. v IN frag_support W ==> ?l. v = Allp l)
       ==> map_frag ha n (tensor_frag q m (cobar_suffix_frag d C W)
             (tensor_frag (&0) s (frag_of x) Y)) =
           tensor_frag (q - d + &1) (m + d) W (tensor_frag d s C Y)) /\
    (!n Y. map_frag ga n Y =
           tensor_frag (&0) n (frag_of (Allp []))
             (tensor_frag (&0) n (frag_of (Gmsm (base_point X))) Y))`
  (fun th -> MAP_EVERY (fun (l,i) -> LABEL_TAC l (el i (CONJUNCTS th)))
     [("hz",0); ("h0",1); ("h1",2); ("g1",3)]) THENL
   [EXPAND_TAC "ha" THEN EXPAND_TAC "ga" THEN
    REWRITE_TAC[LOOP_LEFT_G_CHAIN] THEN REPEAT CONJ_TAC THEN
    REPEAT GEN_TAC THEN REWRITE_TAC[LOOP_LEFT_H_TENSOR] THEN
    TRY(MATCH_ACCEPT_TAC(el 0 (CONJUNCTS(SPEC_ALL LOOP_LEFT_H_TENSOR))))
    THEN
      MATCH_ACCEPT_TAC(el 2 (CONJUNCTS(SPEC_ALL LOOP_LEFT_H_TENSOR)));
    ALL_TAC] THEN
  LABEL_TAC "hcar" (el 2 (CONJUNCTS(MATCH_MP REDUCTION_CARRIER_FACTS
    (ASSUME `valid_reduction (Rdct tu cg fa ga ha)`)))) THEN
  SUBGOAL_THEN
   `complex_member cob = complex_member (vertical_cobar (chains X))`
  ASSUME_TAC THENL
   [EXPAND_TAC "cob" THEN
    REWRITE_TAC[cobar; cobar_of_vertical; PERTURBED_COMPLEX_PARTS] THEN
    EXPAND_TAC "clgb" THEN
    REWRITE_TAC[simplicial_coalgebra; LET_DEF; LET_END_DEF;
      coalgebra_complex];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n k y. y IN group_carrier (FST (complex_of tu) n) /\
            y IN cobar_length_filtration k
            ==> map_frag ha n y IN cobar_length_filtration (k - &1)`
  (LABEL_TAC "hF") THENL
   [REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[MAP_FRAG_ON_GENERATORS] THEN
    MATCH_MP_TAC(el 4 (CONJUNCTS COBAR_LENGTH_FILTRATION_CLOSED)) THEN
    X_GEN_TAC `t:generator` THEN DISCH_TAC THEN BETA_TAC THEN
    SUBGOAL_THEN `complex_member (tensor_product cob cm) n t` MP_TAC
    THENL
     [UNDISCH_TAC `y IN group_carrier (FST (complex_of tu) n)` THEN
      ASM_REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM; SUBSET] THEN
      DISCH_THEN(MP_TAC o SPEC `t:generator`) THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]] THEN
    UNDISCH_TAC `y IN cobar_length_filtration k` THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
      [cobar_length_filtration] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `t:generator`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:int` (X_CHOOSE_THEN
      `l:graded_generator list` (X_CHOOSE_THEN `m:int` (X_CHOOSE_THEN
      `z:generator` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))))) THEN
    EXPAND_TAC "uu" THEN REWRITE_TAC[TENSOR_PRODUCT_CLAUSES] THEN
    REWRITE_TAC[GSYM(ASSUME `tensor_product (chains X) cg = cm`)] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      MP_TAC)) THEN
    DISCH_THEN(fun th -> MP_TAC th THEN
      MP_TAC(MATCH_MP (CONJUNCT1(CONJUNCT2 TENSOR_PRODUCT_CLAUSES)) th))
    THEN REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`p:int`; `q:int`; `x:generator`;
      `y':generator`] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[TENSOR_PRODUCT_CLAUSES] THEN
    STRIP_TAC THEN
    REWRITE_TAC[GSYM(CONJUNCT1 TENSOR_FRAG_CLAUSES)] THEN
    ASM_CASES_TAC `p = &0` THENL
     [ALL_TAC;
      USE_THEN "hz" (fun th -> REWRITE_TAC[MATCH_MP th
        (ASSUME `~(p = &0)`)]) THEN
      REWRITE_TAC[COBAR_LENGTH_FILTRATION_CLOSED]] THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    ASM_CASES_TAC `l:graded_generator list = []` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      USE_THEN "h0" (fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[COBAR_LENGTH_FILTRATION_CLOSED];
      ALL_TAC] THEN
    SUBGOAL_THEN `?l' d c. l = APPEND l' [Deg d c]`
      (REPEAT_TCL CHOOSE_THEN SUBST_ALL_TAC) THENL
     [MP_TAC(ISPEC `l:graded_generator list` APPEND_BUTLAST_LAST) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPEC `LAST (l:graded_generator list)`
        (CONJUNCT1(CONJUNCT2(cases "graded_generator")))) THEN
      MESON_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM(CONJUNCT1 COBAR_SUFFIX_FRAG_CLAUSES)] THEN
    USE_THEN "h1" (fun th -> W(fun (_,w) ->
      let t = find_term (can (term_match []
        `map_frag ha n (tensor_frag q m (cobar_suffix_frag d C W)
           (tensor_frag (&0) s (frag_of x) Y))`)) w in
      MP_TAC(PART_MATCH (lhand o rand) th t))) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FRAG_SUPPORT_OF; IN_SING] THEN MESON_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "tF" MATCH_MP_TAC THEN
    UNDISCH_TAC `&(LENGTH (APPEND l' [Deg d c])) <= k` THEN
    REWRITE_TAC[LENGTH_APPEND; LENGTH; GSYM INT_OF_NUM_ADD] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  (* Theorem "Other perturbation lemmas" (b) *)
  EXPAND_TAC "reda" THEN
    MATCH_MP_TAC VALID_SPECIAL_PERTURBATION_LEMMA THEN
  REWRITE_TAC[valid_perturbation] THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [(* the perturbed complex of tu and Delta_a is valid *)
    MATCH_MP_TAC VALID_PERTURBED_COMPLEX THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`hat:chain_complex`; `n:int`; `x:generator frag`]
      COMPLEX_DIFFERENTIAL_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    USE_THEN "dper" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `x IN group_carrier (FST (complex_of tu) n)`)]) THEN
    USE_THEN "dper" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `SND (complex_of hat) n x IN
               group_carrier (FST (complex_of tu) (n - &1))`)]) THEN
    ASM_REWRITE_TAC[];
    (* the bound *)
    MAP_EVERY X_GEN_TAC [`n:int`; `t:generator`] THEN DISCH_TAC THEN
    SUBGOAL_THEN `complex_member (tensor_product cob cm) n t` MP_TAC
    THENL [ASM_REWRITE_TAC[]; EXPAND_TAC "uu"] THEN
    DISCH_THEN(fun th -> MP_TAC th THEN MP_TAC(MATCH_MP
      (CONJUNCT1(CONJUNCT2 TENSOR_PRODUCT_CLAUSES)) th)) THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`e:int`; `m:int`; `w:generator`;
      `z:generator`] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
      REWRITE_TAC[TENSOR_PRODUCT_CLAUSES] THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check ((=) `complex_member cob e w` o concl))
    THEN ASM_REWRITE_TAC[VERTICAL_COBAR_MEMBER] THEN
    DISCH_THEN(X_CHOOSE_THEN `l:graded_generator list`
      (SUBST_ALL_TAC o CONJUNCT1)) THEN
    REWRITE_TAC[cobar_length_bound; list_length] THEN
    CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
    REWRITE_TAC[injectivity "generator"; injectivity "graded_generator"]
    THEN CONV_TAC(TOP_DEPTH_CONV UNWIND_CONV) THEN
    REWRITE_TAC[EXISTS_UNIQUE_REFL; SELECT_REFL] THEN
    REWRITE_TAC[INT_OF_NUM_ADD; NUM_OF_INT_OF_NUM; GSYM ADD1;
      INT_POS] THEN
    MP_TAC(ISPECL [`cobar_length_filtration`;
      `\y. map_frag ha (n - &1) (map_frag Da n y)`;
      `tu:chain_complex`; `n:int`] FILTRATION_ITER_NILPOTENT) THEN
    ANTS_TAC THENL
     [BETA_TAC THEN
      SUBGOAL_THEN
       `!k y. y IN group_carrier (FST (complex_of tu) n) /\
              y IN cobar_length_filtration k
              ==> map_frag Da n y IN
                  group_carrier (FST (complex_of tu) (n - &1)) /\
                  map_frag ha (n - &1) (map_frag Da n y) IN
                  cobar_length_filtration (k - &1)`
      ASSUME_TAC THENL
       [REPEAT GEN_TAC THEN STRIP_TAC THEN
        SUBGOAL_THEN `map_frag Da n y IN
          group_carrier (FST (complex_of tu) (n - &1))` ASSUME_TAC THENL
         [MP_TAC(ISPECL [`Da:linear_map`; `n:int`; `y:generator frag`]
            MAP_FRAG_IN_CARRIER) THEN
          ASM_REWRITE_TAC[INT_ARITH `n + -- &1 = n - &1`];
          ASM_REWRITE_TAC[]] THEN
        USE_THEN "hF" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        USE_THEN "DF" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o SPECL [`k:int`; `y:generator frag`]) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        USE_THEN "hcar" (MP_TAC o SPECL [`n - &1`;
          `map_frag Da n y`]) THEN
        ANTS_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          REWRITE_TAC[INT_ARITH `n - &1 + &1 = n`]];
        FIRST_X_ASSUM(MP_TAC o SPECL [`&0`; `y:generator frag`]) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
        MATCH_MP_TAC(last(CONJUNCTS
          COBAR_LENGTH_FILTRATION_CLOSED)) THEN
        EXISTS_TAC `&0 - &1` THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC];
      ALL_TAC] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[FRAG_OF_CARRIER] THEN
    REWRITE_TAC[cobar_length_filtration; IN_ELIM_THM;
      FRAG_SUPPORT_OF; IN_SING] THEN
    MESON_TAC[INT_LE_REFL];
    (* the differential of hat is that of tu plus Delta_a *)
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[GSYM(CONJUNCT1 SND_COMPLEX_OF_GENERATOR)] THEN
    SUBGOAL_THEN `chain_of (apply_map_generator Da n x) =
                  map_frag Da n (frag_of x)` SUBST1_TAC THENL
     [REWRITE_TAC[map_frag; FRAG_EXTEND_OF]; ALL_TAC] THEN
    SUBGOAL_THEN `frag_of x IN group_carrier (FST (complex_of tu) n)`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[FRAG_OF_CARRIER]; ALL_TAC] THEN
    USE_THEN "dhat" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `frag_of x IN group_carrier (FST (complex_of tu)
        n)`)]) THEN
    USE_THEN "Dv" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `frag_of x IN group_carrier (FST (complex_of tu) n)`)]);
    (* Delta_a g_a = 0, by Lemma "Low degrees" *)
    REPEAT STRIP_TAC THEN USE_THEN "g1" (fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(ISPECL [`tu:chain_complex`; `tu:chain_complex`;
      `identity_map cob`; `dl:linear_map`; `n:int`; `&0`; `n:int`;
      `frag_of (Allp [])`;
      `tensor_frag (&0) n (frag_of (Gmsm (base_point X))) x`]
      TENSOR_MAPS_FRAG) THEN
    REWRITE_TAC[MAP_FRAG_IDENTITY_MAP; VALID_IDENTITY_MAP] THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[FRAG_OF_CARRIER] THEN REPEAT CONJ_TAC THENL
       [EXPAND_TAC "uu" THEN MATCH_MP_TAC TENSOR_MEMBER_EXTENSIONAL THEN
        ASM_REWRITE_TAC[];
        EXPAND_TAC "uu" THEN MATCH_MP_TAC TENSOR_MEMBER_EXTENSIONAL THEN
        ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[CARRIER_COMPLEX_OF] THEN
        REWRITE_TAC[GSYM CARRIER_COMPLEX_OF] THEN
        REWRITE_TAC[GSYM(ASSUME `tensor_product (chains X)
          cg = cm`)] THEN
        GEN_REWRITE_TAC (RAND_CONV o ONCE_DEPTH_CONV)
          [INT_ARITH `n:int = &0 + n`] THEN
        MATCH_MP_TAC TENSOR_FRAG_CARRIER THEN
        ASM_REWRITE_TAC[FRAG_OF_CARRIER]];
      DISCH_THEN(SUBST1_TAC o REWRITE_RULE[ASSUME
        `tensor_maps tu tu (identity_map cob) dl = Da`])] THEN
    FIRST_ASSUM(fun th ->
      if can (find_term ((=) `dl:linear_map`)) (concl th) then
        REWRITE_TAC[MATCH_MP th
          (ASSUME `x IN group_carrier (FST (complex_of cg) n)`)]
      else NO_TAC) THEN
    REWRITE_TAC[TENSOR_FRAG_CLAUSES] THEN CONV_TAC FRAG_MODULE]);;

(* the differentials of the group complex of a chain complex commute
   with integer multiples *)
let COMPLEX_DIFFERENTIAL_CMUL = prove
 (`!c n k x. SND (complex_of c) n (frag_cmul k x) =
             frag_cmul k (SND (complex_of c) n x)`,
  REWRITE_TAC[SND_COMPLEX_OF; FRAG_EXTEND_CMUL]);;

(* f_b of loop_space is 0 on a tensor whose right degree is not 0 *)
let LOOP_RIGHT_F_TENSOR = prove
 (`!s t n p k u v.
     ~(k = &0)
     ==> map_frag
           (map_on_generators s t (&0)
              (\n t.
                 match t with
                   Tnpr (Deg p w) (Deg q z) ->
                     if q = &0 then generator_combination n w
                     else zero_combination n
                 | _ -> zero_combination n))
           n (tensor_frag p k u v) = frag_0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[MAP_ON_GENERATORS_PARTS] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
    [CONJUNCT1 TENSOR_FRAG_GENERATORS] THEN
  REWRITE_TAC[FRAG_EXTEND_FRAG_EXTEND] THEN
  MATCH_MP_TAC FRAG_EXTEND_EQ_0 THEN X_GEN_TAC `a:generator` THEN
  DISCH_TAC THEN BETA_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
    [CONJUNCT2 TENSOR_FRAG_GENERATORS] THEN
  REWRITE_TAC[FRAG_EXTEND_FRAG_EXTEND; TENSOR_FRAG_CLAUSES;
    FRAG_EXTEND_OF] THEN
  MATCH_MP_TAC FRAG_EXTEND_EQ_0 THEN X_GEN_TAC `b:generator` THEN
  DISCH_TAC THEN BETA_TAC THEN CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  REWRITE_TAC[injectivity "generator";
    injectivity "graded_generator"] THEN
  CONV_TAC(TOP_DEPTH_CONV UNWIND_CONV) THEN
  ASM_REWRITE_TAC[EXISTS_UNIQUE_REFL; SELECT_REFL; COMBINATION_ZERO]);;

(* the first part of the proof of Lemma "The right reduction" (Lemma
   loopredb, bp-m8.tex): (f_b, g_b, h_b) is a valid reduction from
   ut = Omega (x) M_t to Omega (the objects ut, chi', f_b, g_b, h_b as
   loop_space defines them) *)
let LOOP_RIGHT_BASE = prove
 (`!X r dl bb clgb cob ut chi' fb gb hb.
     valid_simplicial_set X /\ reduced_simplicial_set X /\
     (!x. ~simplicial_member X (&1) x) /\
     twisted_eilenberg_zilber (canonical_twisting X (loop_group X))
       (tensor_product (chains X)
          (chains (group_simplicial_set (loop_group X)))) =
     (r,Pert dl bb) /\
     clgb = simplicial_coalgebra X (chains X) /\ cob = cobar clgb /\
     ut = tensor_product cob (reduction_bottom r) /\
     chi' = compose_maps_memoized (reduction_f r)
              (compose_maps
                 (twisted_product_contraction X (reduction_top r))
                 (reduction_g r)) /\
     fb = map_on_generators ut cob (&0) (\n t.
            match t with
              Tnpr (Deg p w) (Deg q z) ->
                if q = &0 then generator_combination n w
                else zero_combination n
            | _ -> zero_combination n) /\
     gb = map_on_generators cob ut (&0) (\n w.
            generator_combination n
              (Tnpr (Deg n w)
                 (Deg (&0) (Tnpr (Deg (&0) (Gmsm (base_point X)))
                              (Deg (&0) (Gmsm (Loop []))))))) /\
     hb = tensor_maps ut ut (identity_map cob) chi'
     ==> valid_reduction (Rdct ut cob fb gb hb)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun v -> FIRST_X_ASSUM(SUBST_ALL_TAC o check
    ((=) v o lhs o concl)))
   [`fb:linear_map`; `gb:linear_map`; `hb:linear_map`;
    `ut:chain_complex`] THEN
  (* Lemma "Low degrees" and Theorem "The contraction" (d) *)
  MP_TAC(SPECL [`X:simplicial_set`; `r:reduction`; `dl:linear_map`;
    `bb:int->generator->int`] LOOP_LOW_DEGREES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`X:simplicial_set`; `r:reduction`; `dl:linear_map`;
    `bb:int->generator->int`; `chi':linear_map`]
    LOOP_TENSOR_CONTRACTION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check ((=) `chi':linear_map` o lhs o
    concl)) THEN
  (* Theorem "Brown": r is a valid reduction *)
  SUBGOAL_THEN `valid_complex (reduction_bottom r)` ASSUME_TAC THENL
   [MP_TAC(SPEC `X:simplicial_set` VALID_LOOP_GROUP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(SPEC `X:simplicial_set` VALID_CANONICAL_TWISTING) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(SPEC `canonical_twisting X (loop_group X)`
      VALID_TWISTED_EILENBERG_ZILBER) THEN
    ASM_REWRITE_TAC[canonical_twisting; twisting_base;
      twisting_group] THEN
    REWRITE_TAC[GSYM canonical_twisting] THEN
    ASM_REWRITE_TAC[PAIR_EQ; injectivity "perturbation"] THEN
    MESON_TAC[VALID_REDUCTION_COMPLEXES];
    ALL_TAC] THEN
  ABBREV_TAC `N = reduction_bottom r` THEN
  (* Theorems simpcoalgebra and cobar *)
  MP_TAC(SPEC `X:simplicial_set` VALID_SIMPLICIAL_COALGEBRA) THEN
  REWRITE_TAC[ASSUME `valid_simplicial_set X`] THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o check
    ((=) `clgb:coalgebra` o lhs o concl)) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `coalgebra_complex clgb = chains X` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[simplicial_coalgebra; LET_DEF; LET_END_DEF;
      coalgebra_complex];
    ALL_TAC] THEN
  SUBGOAL_THEN `degree_one_cycles (chains X)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[degree_one_cycles]; ALL_TAC] THEN
  SUBGOAL_THEN
   `valid_complex cob /\ (!n x. complex_member cob n x ==> &0 <= n)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[ASSUME `cob = cobar clgb`] THEN
      MATCH_MP_TAC VALID_COBAR THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[ASSUME `cob = cobar clgb`; cobar; cobar_of_vertical;
      PERTURBED_COMPLEX_PARTS] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `chains X` COBAR_WORDS_MEMBERS) THEN
    ASM_SIMP_TAC[VALID_CHAINS] THEN MESON_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check ((=) `cob:chain_complex` o lhs o
    concl)) THEN
  ABBREV_TAC `u0 = Tnpr (Deg (&0) (Gmsm (base_point X)))
    (Deg (&0) (Gmsm (Loop [])))` THEN
  ABBREV_TAC `fm = map_on_generators (tensor_product cob N) cob (&0)
    (\n t. match t with
             Tnpr (Deg p w) (Deg q z) ->
               if q = &0 then generator_combination n w
               else zero_combination n
           | _ -> zero_combination n)` THEN
  ABBREV_TAC `gm = map_on_generators cob (tensor_product cob N) (&0)
    (\n w. generator_combination n (Tnpr (Deg n w) (Deg (&0) u0)))` THEN
  ABBREV_TAC `hm = tensor_maps (tensor_product cob N)
    (tensor_product cob N) (identity_map cob) chi'` THEN
  (* f_b, g_b and h_b on tensors *)
  SUBGOAL_THEN
   `!n p k u v. ~(k = &0)
                ==> map_frag fm n (tensor_frag p k u v) = frag_0`
  (LABEL_TAC "fz") THENL
   [EXPAND_TAC "fm" THEN REWRITE_TAC[LOOP_RIGHT_F_TENSOR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n p w. map_frag fm n (tensor_frag p (&0) w (frag_of u0)) = w`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN EXPAND_TAC "fm" THEN
    REWRITE_TAC[MAP_ON_GENERATORS_PARTS] THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
      [CONJUNCT1 TENSOR_FRAG_GENERATORS] THEN
    REWRITE_TAC[FRAG_EXTEND_FRAG_EXTEND; TENSOR_FRAG_CLAUSES;
      FRAG_EXTEND_OF] THEN
    CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
    REWRITE_TAC[injectivity "generator";
      injectivity "graded_generator"] THEN
    CONV_TAC(TOP_DEPTH_CONV UNWIND_CONV) THEN
    REWRITE_TAC[EXISTS_UNIQUE_REFL; SELECT_REFL;
      CHAIN_OF_GENERATOR_COMBINATION] THEN
    REWRITE_TAC[ETA_AX; GSYM FRAG_EXPANSION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n w. map_frag gm n w = tensor_frag n (&0) w (frag_of u0)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN EXPAND_TAC "gm" THEN
    REWRITE_TAC[MAP_ON_GENERATORS_PARTS;
      CHAIN_OF_GENERATOR_COMBINATION] THEN
    REWRITE_TAC[GSYM(CONJUNCT1 TENSOR_FRAG_CLAUSES)] THEN
    REWRITE_TAC[GSYM(CONJUNCT1 TENSOR_FRAG_GENERATORS)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n p q u v.
      u IN group_carrier (FST (complex_of cob) p) /\
      v IN group_carrier (FST (complex_of N) q)
      ==> map_frag hm n (tensor_frag p q u v) =
          frag_cmul (sign_power p)
            (tensor_frag p (q + &1) u (map_frag chi' q v))`
  (LABEL_TAC "hv") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN EXPAND_TAC "hm" THEN
    MP_TAC(ISPECL [`tensor_product cob N`; `tensor_product cob N`;
      `identity_map cob`; `chi':linear_map`; `n:int`; `p:int`; `q:int`;
      `u:generator frag`; `v:generator frag`] TENSOR_MAPS_FRAG) THEN
    ASM_REWRITE_TAC[VALID_IDENTITY_MAP; MAP_FRAG_IDENTITY_MAP] THEN
    REWRITE_TAC[INT_MUL_LID; INT_ADD_RID; identity_map;
      map_source; map_target; map_degree];
    ALL_TAC] THEN
  (* facts about M_t *)
  ASSUME_TAC FRAG_OF_CARRIER THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier (FST (complex_of N) (&0))
        ==> SND (complex_of N) (&0) x = frag_0`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CARRIER_NEGATIVE_DEGREE THEN
    EXISTS_TAC `N:chain_complex` THEN EXISTS_TAC `&0 - &1` THEN
    ASM_SIMP_TAC[DIFFERENTIAL_IN_CARRIER] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; INT_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. complex_member N (&1) g
        ==> SND (complex_of N) (&1) (frag_of g) = frag_0`
  ASSUME_TAC THENL
   [UNDISCH_TAC `degree_one_cycles N` THEN
    REWRITE_TAC[degree_one_cycles] THEN
    SIMP_TAC[SND_COMPLEX_OF_GENERATOR];
    ALL_TAC] THEN
  SUBGOAL_THEN `valid_complex (tensor_product cob N)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[VALID_TENSOR_PRODUCT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!p q a b. complex_member cob p a /\ complex_member N q b
              ==> SND (complex_of (tensor_product cob N)) (p + q)
                    (tensor_frag p q (frag_of a) (frag_of b)) =
                  frag_add
                    (tensor_frag (p - &1) q
                       (SND (complex_of cob) p (frag_of a))
                       (frag_of b))
                    (frag_cmul (sign_power p)
                       (tensor_frag p (q - &1) (frag_of a)
                          (SND (complex_of N) q (frag_of b))))`
  (LABEL_TAC "tdiff") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC TENSOR_DIFFERENTIAL_AT THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the maps, their sources, targets and degrees *)
  SUBGOAL_THEN
   `map_source fm = tensor_product cob N /\ map_target fm = cob /\
    map_degree fm = &0 /\
    map_source gm = cob /\ map_target gm = tensor_product cob N /\
    map_degree gm = &0`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["fm"; "gm"] THEN
    REWRITE_TAC[MAP_ON_GENERATORS_PARTS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `valid_map hm /\ map_source hm = tensor_product cob N /\
    map_target hm = tensor_product cob N /\ map_degree hm = &1`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "hm" THEN
    MP_TAC(ISPECL [`tensor_product cob N`; `tensor_product cob N`;
      `identity_map cob`; `chi':linear_map`] VALID_TENSOR_MAPS) THEN
    ASM_REWRITE_TAC[VALID_IDENTITY_MAP; MAP_FRAG_IDENTITY_MAP] THEN
    REWRITE_TAC[identity_map; map_source; map_target; map_degree] THEN
    SIMP_TAC[INT_ADD_LID];
    ALL_TAC] THEN
  (* f_b g_b = 1 is solved here *)
  REWRITE_TAC[valid_reduction] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!q x. x IN group_carrier (FST (complex_of N) q) /\ &1 <= q
          ==> frag_add (SND (complex_of N) (q + &1)
                          (map_frag chi' q x))
                (map_frag chi' (q - &1) (SND (complex_of N) q x)) = x`
  (LABEL_TAC "chi1") THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!p q a b. complex_member cob p a /\ complex_member N q b
              ==> frag_of a IN group_carrier (FST (complex_of cob) p) /\
                  frag_of b IN group_carrier (FST (complex_of N) q) /\
                  map_frag chi' q (frag_of b) IN
                  group_carrier (FST (complex_of N) (q + &1)) /\
                  SND (complex_of cob) p (frag_of a) IN
                  group_carrier (FST (complex_of cob) (p - &1)) /\
                  SND (complex_of N) q (frag_of b) IN
                  group_carrier (FST (complex_of N) (q - &1)) /\
                  &0 <= q`
  (LABEL_TAC "car") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`chi':linear_map`; `q:int`;
        `frag_of (b:generator)`] MAP_FRAG_IN_CARRIER) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC DIFFERENTIAL_IN_CARRIER THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC DIFFERENTIAL_IN_CARRIER THEN ASM_REWRITE_TAC[];
      ASM_MESON_TAC[]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [(* f_b is a chain map *)
    REWRITE_TAC[VALID_CHAIN_MAP_ALT] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [EXPAND_TAC "fm" THEN MATCH_MP_TAC VALID_MAP_ON_GENERATORS THEN
      MAP_EVERY X_GEN_TAC [`n:int`; `t:generator`] THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP (CONJUNCT1(CONJUNCT2
        TENSOR_PRODUCT_CLAUSES))) THEN
      REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`p:int`; `q:int`; `a:generator`;
        `b:generator`] THEN
      DISCH_THEN SUBST_ALL_TAC THEN
      RULE_ASSUM_TAC(REWRITE_RULE[TENSOR_PRODUCT_CLAUSES]) THEN
      CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
      REWRITE_TAC[injectivity "generator";
        injectivity "graded_generator"] THEN
      CONV_TAC(TOP_DEPTH_CONV UNWIND_CONV) THEN
      REWRITE_TAC[EXISTS_UNIQUE_REFL; SELECT_REFL; INT_ADD_RID] THEN
      COND_CASES_TAC THEN REWRITE_TAC[COMBINATION_ZERO] THEN
      MATCH_MP_TAC(MESON[COMBINATION_GENERATOR]
        `!m n g. m n g
                 ==> combination_in m n (generator_combination
                   n g)`) THEN
      ASM_MESON_TAC[INT_ADD_RID];
      ALL_TAC] THEN
    GEN_TAC THEN MATCH_MP_TAC TENSOR_GENERATOR_INDUCT THEN
    BETA_TAC THEN
    REWRITE_TAC[MAP_FRAG_ADDITIVE; COMPLEX_DIFFERENTIAL_ADDITIVE;
      CONJUNCT2 TENSOR_FRAG_CLAUSES] THEN
    REPEAT CONJ_TAC THEN
    TRY(REPEAT GEN_TAC THEN CONV_TAC FRAG_MODULE THEN NO_TAC) THEN
    MAP_EVERY X_GEN_TAC [`p:int`; `q:int`; `a:generator`;
      `b:generator`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) STRIP_ASSUME_TAC) THEN
    USE_THEN "car" (MP_TAC o SPECL [`p:int`; `q:int`; `a:generator`;
      `b:generator`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "tdiff" (MP_TAC o SPECL [`p:int`; `q:int`; `a:generator`;
      `b:generator`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[MAP_FRAG_ADDITIVE; MAP_FRAG_FRAG_EXTEND] THEN
    ASM_CASES_TAC `q = &0` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      SUBGOAL_THEN `b:generator = u0` SUBST_ALL_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[CONJUNCT2 TENSOR_FRAG_CLAUSES; MAP_FRAG_ADDITIVE;
        INT_ADD_RID] THEN
      CONV_TAC FRAG_MODULE;
      ALL_TAC] THEN
    USE_THEN "fz" (fun th -> ASM_SIMP_TAC[th]) THEN
    REWRITE_TAC[COMPLEX_DIFFERENTIAL_ADDITIVE] THEN
    ASM_CASES_TAC `q = &1` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      ASM_SIMP_TAC[CONJUNCT2 TENSOR_FRAG_CLAUSES;
        MAP_FRAG_ADDITIVE] THEN
      CONV_TAC FRAG_MODULE;
      ALL_TAC] THEN
    USE_THEN "fz" (fun th -> ASM_SIMP_TAC[th;
      INT_ARITH `~(q = &1) ==> ~(q - &1 = &0)`]) THEN
    CONV_TAC FRAG_MODULE;
    (* g_b is a chain map *)
    REWRITE_TAC[VALID_CHAIN_MAP_ALT] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [EXPAND_TAC "gm" THEN MATCH_MP_TAC VALID_MAP_ON_GENERATORS THEN
      REPEAT STRIP_TAC THEN REWRITE_TAC[INT_ADD_RID] THEN
      MATCH_MP_TAC(MESON[COMBINATION_GENERATOR]
        `!m n g. m n g
                 ==> combination_in m n (generator_combination
                   n g)`) THEN
      ASM_REWRITE_TAC[TENSOR_PRODUCT_CLAUSES; INT_ADD_RID];
      ALL_TAC] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`cob:chain_complex`; `N:chain_complex`; `n:int`;
      `n:int`; `&0`; `x:generator frag`; `frag_of (u0:generator)`]
      TENSOR_DIFFERENTIAL_AT) THEN
    ASM_REWRITE_TAC[INT_ADD_RID] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[CONJUNCT2 TENSOR_FRAG_CLAUSES] THEN
    CONV_TAC FRAG_MODULE;
    (* D h_b + h_b D = 1 - g_b f_b *)
    GEN_TAC THEN MATCH_MP_TAC TENSOR_GENERATOR_INDUCT THEN
    BETA_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[MAP_FRAG_ADDITIVE; COMPLEX_DIFFERENTIAL_ADDITIVE;
      CONJUNCT2 TENSOR_FRAG_CLAUSES] THEN
    REPEAT CONJ_TAC THEN
    TRY(REPEAT GEN_TAC THEN CONV_TAC FRAG_MODULE THEN NO_TAC) THEN
    MAP_EVERY X_GEN_TAC [`p:int`; `q:int`; `a:generator`;
      `b:generator`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) STRIP_ASSUME_TAC) THEN
    USE_THEN "car" (MP_TAC o SPECL [`p:int`; `q:int`; `a:generator`;
      `b:generator`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "tdiff" (MP_TAC o SPECL [`p:int`; `q:int`; `a:generator`;
      `b:generator`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "hv" (MP_TAC o SPECL [`p + q:int`; `p:int`; `q:int`;
      `frag_of (a:generator)`; `frag_of (b:generator)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[COMPLEX_DIFFERENTIAL_CMUL] THEN
    MP_TAC(ISPECL [`cob:chain_complex`; `N:chain_complex`;
      `(p + q) + &1`; `p:int`; `q + &1`; `frag_of (a:generator)`;
      `map_frag chi' q (frag_of b)`] TENSOR_DIFFERENTIAL_AT) THEN
    ASM_REWRITE_TAC[INT_ADD_ASSOC] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[MAP_FRAG_ADDITIVE; MAP_FRAG_FRAG_EXTEND; MAP_FRAG_CMUL;
      COMPLEX_DIFFERENTIAL_ADDITIVE] THEN
    USE_THEN "hv" (fun th -> ASM_SIMP_TAC[th;
      COMPLEX_DIFFERENTIAL_CMUL]) THEN
    REWRITE_TAC[INT_ARITH `(q + &1) - &1 = q /\ (q - &1) + &1 = q`;
      SIGN_POWER_ADD; SIGN_POWER_VALUES] THEN
    ASM_CASES_TAC `q = &0` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      SUBGOAL_THEN `b:generator = u0` SUBST_ALL_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[CONJUNCT2 TENSOR_FRAG_CLAUSES; MAP_FRAG_ADDITIVE;
        INT_ADD_RID; COMPLEX_DIFFERENTIAL_ADDITIVE;
        FRAG_MODULE `frag_cmul k (frag_0:generator frag) = frag_0`] THEN
      CONV_TAC FRAG_MODULE;
      ALL_TAC] THEN
    USE_THEN "fz" (fun th -> ASM_SIMP_TAC[th]) THEN
    USE_THEN "chi1" (MP_TAC o SPECL [`q:int`;
      `frag_of (b:generator)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o AP_TERM `tensor_frag (p:int) (q:int)
      (frag_of (a:generator))`) THEN
    REWRITE_TAC[CONJUNCT2 TENSOR_FRAG_CLAUSES] THEN
    DISJ_CASES_THEN SUBST1_TAC (SPEC `p:int` SIGN_POWER_CASES) THEN
    CONV_TAC FRAG_MODULE;
    (* f_b h_b = 0 *)
    GEN_TAC THEN MATCH_MP_TAC TENSOR_GENERATOR_INDUCT THEN
    BETA_TAC THEN
    REWRITE_TAC[MAP_FRAG_ADDITIVE] THEN
    REPEAT CONJ_TAC THEN
    TRY(REPEAT GEN_TAC THEN CONV_TAC FRAG_MODULE THEN NO_TAC) THEN
    MAP_EVERY X_GEN_TAC [`p:int`; `q:int`; `a:generator`;
      `b:generator`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) STRIP_ASSUME_TAC) THEN
    USE_THEN "car" (MP_TAC o SPECL [`p:int`; `q:int`; `a:generator`;
      `b:generator`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "hv" (fun th -> ASM_SIMP_TAC[th]) THEN
    REWRITE_TAC[MAP_FRAG_CMUL] THEN
    MATCH_MP_TAC(FRAG_MODULE
      `x = frag_0 ==> frag_cmul k x = (frag_0:generator frag)`) THEN
    USE_THEN "fz" MATCH_MP_TAC THEN ASM_ARITH_TAC;
    (* h_b g_b = 0 *)
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "hv" (fun th -> ASM_SIMP_TAC[th]) THEN
    ASM_SIMP_TAC[CONJUNCT2 TENSOR_FRAG_CLAUSES] THEN
    CONV_TAC FRAG_MODULE;
    (* h_b h_b = 0 *)
    GEN_TAC THEN MATCH_MP_TAC TENSOR_GENERATOR_INDUCT THEN
    BETA_TAC THEN
    REWRITE_TAC[MAP_FRAG_ADDITIVE] THEN
    REPEAT CONJ_TAC THEN
    TRY(REPEAT GEN_TAC THEN CONV_TAC FRAG_MODULE THEN NO_TAC) THEN
    MAP_EVERY X_GEN_TAC [`p:int`; `q:int`; `a:generator`;
      `b:generator`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) STRIP_ASSUME_TAC) THEN
    USE_THEN "car" (MP_TAC o SPECL [`p:int`; `q:int`; `a:generator`;
      `b:generator`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "hv" (fun th -> ASM_SIMP_TAC[th]) THEN
    REWRITE_TAC[MAP_FRAG_CMUL] THEN
    USE_THEN "hv" (fun th -> ASM_SIMP_TAC[th]) THEN
    ASM_SIMP_TAC[CONJUNCT2 TENSOR_FRAG_CLAUSES] THEN
    CONV_TAC FRAG_MODULE]);;

(* a tensor whose right factor has a degree m with 0 <= m <= k lies in
   right_degree_filtration k *)
let TENSOR_FRAG_RIGHT_DEGREE = prove
 (`!e m u v k. &0 <= m /\ m <= k
               ==> tensor_frag e m u v IN right_degree_filtration k`,
  REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[CONJUNCT1 TENSOR_FRAG_GENERATORS] THEN
  MATCH_MP_TAC(el 4 (CONJUNCTS RIGHT_DEGREE_FILTRATION_CLOSED)) THEN
  X_GEN_TAC `a:generator` THEN DISCH_TAC THEN BETA_TAC THEN
  ONCE_REWRITE_TAC[CONJUNCT2 TENSOR_FRAG_GENERATORS] THEN
  MATCH_MP_TAC(el 4 (CONJUNCTS RIGHT_DEGREE_FILTRATION_CLOSED)) THEN
  X_GEN_TAC `b:generator` THEN DISCH_TAC THEN BETA_TAC THEN
  REWRITE_TAC[TENSOR_FRAG_CLAUSES; right_degree_filtration; IN_ELIM_THM;
    FRAG_SUPPORT_OF; IN_SING] THEN
  ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Lemma "The right reduction".                                              *)
(* ------------------------------------------------------------------------- *)

(* Lemma loopredb, bp-m8.tex: red_b of loop_space is a valid reduction
   from hat to Omega; chi', fb, gb, hb and redb are written as in
   loop_space (chi' is tensor_contraction there), with bp and unit
   expanded *)
let LOOP_RIGHT_REDUCTION = prove
 (`!X gx cm r dl bb clgb cob ut hat chi' fb gb hb redb.
     valid_simplicial_set X /\ reduced_simplicial_set X /\
     (!x. ~simplicial_member X (&1) x) /\
     gx = group_simplicial_set (loop_group X) /\
     cm = tensor_product (chains X) (chains gx) /\
     twisted_eilenberg_zilber (canonical_twisting X (loop_group X)) cm =
     (r,Pert dl bb) /\
     clgb = simplicial_coalgebra X (chains X) /\ cob = cobar clgb /\
     ut = tensor_product cob (reduction_bottom r) /\
     hat = perturbed_complex ut (cobar_twisting_perturbation clgb ut) /\
     chi' = compose_maps_memoized (reduction_f r)
              (compose_maps
                 (twisted_product_contraction X (reduction_top r))
                 (reduction_g r)) /\
     fb = map_on_generators ut cob (&0) (\n t.
            match t with
              Tnpr (Deg p w) (Deg q z) ->
                if q = &0 then generator_combination n w
                else zero_combination n
            | _ -> zero_combination n) /\
     gb = map_on_generators cob ut (&0) (\n w.
            generator_combination n
              (Tnpr (Deg n w)
                 (Deg (&0) (Tnpr (Deg (&0) (Gmsm (base_point X)))
                              (Deg (&0) (Gmsm (Loop []))))))) /\
     hb = tensor_maps ut ut (identity_map cob) chi' /\
     redb = special_perturbation_lemma (Rdct ut cob fb gb hb)
              (Pert (cobar_twisting_perturbation clgb ut)
                 right_degree_bound)
              hat
     ==> valid_reduction redb /\ reduction_top redb = hat /\
         reduction_bottom redb = cob`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun v -> FIRST_X_ASSUM(SUBST_ALL_TAC o check
    ((=) v o lhs o concl)))
   [`redb:reduction`; `cm:chain_complex`; `gx:simplicial_set`] THEN
  (* the reduction (f_b, g_b, h_b) *)
  MP_TAC(SPECL [`X:simplicial_set`; `r:reduction`; `dl:linear_map`;
    `bb:int->generator->int`; `clgb:coalgebra`; `cob:chain_complex`;
    `ut:chain_complex`; `chi':linear_map`; `fb:linear_map`;
    `gb:linear_map`; `hb:linear_map`] LOOP_RIGHT_BASE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  (* Lemma "The twisting by the cobar construction" for N = M_t *)
  MP_TAC(SPECL [`X:simplicial_set`;
    `group_simplicial_set (loop_group X)`;
    `tensor_product (chains X)
       (chains (group_simplicial_set (loop_group X)))`;
    `r:reduction`; `dl:linear_map`; `bb:int->generator->int`;
    `clgb:coalgebra`; `cob:chain_complex`;
    `tensor_product cob (tensor_product (chains X)
       (chains (group_simplicial_set (loop_group X))))`;
    `ut:chain_complex`;
    `perturbed_complex (tensor_product cob (tensor_product (chains X)
       (chains (group_simplicial_set (loop_group X)))))
       (cobar_twisting_perturbation clgb (tensor_product cob
         (tensor_product (chains X)
           (chains (group_simplicial_set (loop_group X))))))`;
    `hat:chain_complex`] COBAR_TWISTED_COMPLEXES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`X:simplicial_set`; `clgb:coalgebra`;
    `cob:chain_complex`; `reduction_bottom r`; `ut:chain_complex`;
    `cobar_twisting_perturbation clgb ut`]
    COBAR_TWISTING_PERTURBATION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`X:simplicial_set`; `r:reduction`; `dl:linear_map`;
    `bb:int->generator->int`] LOOP_LOW_DEGREES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`X:simplicial_set`; `r:reduction`; `dl:linear_map`;
    `bb:int->generator->int`; `chi':linear_map`]
    LOOP_TENSOR_CONTRACTION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ABBREV_TAC `N = reduction_bottom r` THEN
  ABBREV_TAC `dt = cobar_twisting_perturbation clgb ut` THEN
  (* the equations of ut, hat, f_b, g_b and h_b, turned around *)
  MAP_EVERY (fun v -> FIRST_X_ASSUM(fun th ->
      if is_eq(concl th) && lhs(concl th) = v then ASSUME_TAC(SYM th)
      else failwith "")) [`ut:chain_complex`; `hat:chain_complex`;
    `fb:linear_map`; `gb:linear_map`; `hb:linear_map`;
    `chi':linear_map`; `cob:chain_complex`; `clgb:coalgebra`] THEN
  SUBGOAL_THEN
   `valid_map hb /\ map_source hb = ut /\ map_target hb = ut /\
    map_degree hb = &1 /\ valid_complex ut`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `valid_reduction (Rdct ut cob fb gb hb)` THEN
    REWRITE_TAC[valid_reduction] THEN SIMP_TAC[];
    ALL_TAC] THEN
  (* h_b on tensors *)
  SUBGOAL_THEN
   `!n p q u v.
      u IN group_carrier (FST (complex_of cob) p) /\
      v IN group_carrier (FST (complex_of N) q)
      ==> map_frag hb n (tensor_frag p q u v) =
          frag_cmul (sign_power p)
            (tensor_frag p (q + &1) u (map_frag chi' q v))`
  (LABEL_TAC "hv") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN EXPAND_TAC "hb" THEN
    SUBST1_TAC(SYM(ASSUME `tensor_product cob N = ut`)) THEN
    MP_TAC(ISPECL [`tensor_product cob N`; `tensor_product cob N`;
      `identity_map cob`; `chi':linear_map`; `n:int`; `p:int`; `q:int`;
      `u:generator frag`; `v:generator frag`] TENSOR_MAPS_FRAG) THEN
    ASM_REWRITE_TAC[VALID_IDENTITY_MAP; MAP_FRAG_IDENTITY_MAP] THEN
    REWRITE_TAC[INT_MUL_LID; INT_ADD_RID; identity_map;
      map_source; map_target; map_degree];
    ALL_TAC] THEN
  (* h_b raises the degree of the right factor by at most one *)
  SUBGOAL_THEN
   `!n j y. y IN group_carrier (FST (complex_of ut) n) /\
            y IN right_degree_filtration j
            ==> map_frag hb n y IN right_degree_filtration (j + &1)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[MAP_FRAG_ON_GENERATORS] THEN
    MATCH_MP_TAC(el 4 (CONJUNCTS RIGHT_DEGREE_FILTRATION_CLOSED)) THEN
    X_GEN_TAC `t:generator` THEN DISCH_TAC THEN BETA_TAC THEN
    SUBGOAL_THEN `complex_member ut n t` MP_TAC THENL
     [UNDISCH_TAC `y IN group_carrier (FST (complex_of ut) n)` THEN
      REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM; SUBSET] THEN
      ASM_MESON_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC `y IN right_degree_filtration j` THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
      [right_degree_filtration] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `t:generator`) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`p:int`; `w:generator`; `q:int`;
      `z:generator`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
    SUBST1_TAC(SYM(ASSUME `tensor_product cob N = ut`)) THEN
      REWRITE_TAC[TENSOR_PRODUCT_CLAUSES] THEN
    STRIP_TAC THEN
    REWRITE_TAC[GSYM(CONJUNCT1 TENSOR_FRAG_CLAUSES)] THEN
    USE_THEN "hv" (fun th -> ASM_SIMP_TAC[th; FRAG_OF_CARRIER]) THEN
    MATCH_MP_TAC(MESON[RIGHT_DEGREE_FILTRATION_CLOSED]
      `!k c x. x IN right_degree_filtration k
               ==> frag_cmul c x IN right_degree_filtration k`) THEN
    MATCH_MP_TAC TENSOR_FRAG_RIGHT_DEGREE THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ut:chain_complex`; `cob:chain_complex`;
    `fb:linear_map`; `gb:linear_map`; `hb:linear_map`; `dt:linear_map`;
    `right_degree_bound`; `hat:chain_complex`]
    VALID_SPECIAL_PERTURBATION_LEMMA) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[valid_perturbation; PERTURBED_COMPLEX_PARTS] THEN
    REPEAT CONJ_TAC THENL
     [(* the bound *)
      MAP_EVERY X_GEN_TAC [`n:int`; `t:generator`] THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o check (fun th -> concl th =
        `complex_member ut n t`)) THEN
      SUBST1_TAC(SYM(ASSUME `tensor_product cob N = ut`)) THEN
      DISCH_THEN(fun th -> MP_TAC th THEN MP_TAC(MATCH_MP
        (CONJUNCT1(CONJUNCT2 TENSOR_PRODUCT_CLAUSES)) th)) THEN
      REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`p:int`; `q:int`; `w:generator`;
        `z:generator`] THEN
      DISCH_THEN SUBST_ALL_TAC THEN
      REWRITE_TAC[TENSOR_PRODUCT_CLAUSES] THEN STRIP_TAC THEN
      SUBGOAL_THEN `&0 <= q` ASSUME_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[right_degree_bound] THEN
      CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
      REWRITE_TAC[injectivity "generator";
        injectivity "graded_generator"] THEN
      CONV_TAC(TOP_DEPTH_CONV UNWIND_CONV) THEN
      REWRITE_TAC[EXISTS_UNIQUE_REFL; SELECT_REFL] THEN
      CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      FIRST_X_ASSUM(X_CHOOSE_THEN `m:num` SUBST_ALL_TAC o
        GEN_REWRITE_RULE I [GSYM INT_OF_NUM_EXISTS] o check
        (fun th -> concl th = `&0 <= q`)) THEN
      REWRITE_TAC[INT_OF_NUM_ADD; NUM_OF_INT_OF_NUM; GSYM ADD1] THEN
      MP_TAC(ISPECL [`right_degree_filtration`;
        `\y. map_frag hb (n - &1) (map_frag dt n y)`;
        `ut:chain_complex`; `n:int`] FILTRATION_ITER_NILPOTENT) THEN
      ANTS_TAC THENL
       [BETA_TAC THEN
        SUBGOAL_THEN
         `!k y. y IN group_carrier (FST (complex_of ut) n) /\
                y IN right_degree_filtration k
                ==> map_frag dt n y IN
                    group_carrier (FST (complex_of ut) (n - &1)) /\
                    map_frag dt n y IN right_degree_filtration (k - &2)`
        ASSUME_TAC THENL
         [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
          MP_TAC(ISPECL [`dt:linear_map`; `n:int`; `y:generator frag`]
            MAP_FRAG_IN_CARRIER) THEN
          ASM_REWRITE_TAC[INT_ARITH `n + -- &1 = n - &1`];
          ALL_TAC] THEN
        CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
         [FIRST_X_ASSUM(MP_TAC o SPECL [`k:int`;
           `y:generator frag`]) THEN
          ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
           [MP_TAC(ISPECL [`hb:linear_map`; `n - &1`;
              `map_frag dt n y`] MAP_FRAG_IN_CARRIER) THEN
            ASM_REWRITE_TAC[INT_ARITH `n - &1 + &1 = n`];
            SUBST1_TAC(INT_ARITH `k - &1 = (k - &2) + &1`) THEN
            FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
          FIRST_X_ASSUM(MP_TAC o SPECL [`&0`; `y:generator frag`]) THEN
          ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
          SUBGOAL_THEN `map_frag dt n y = frag_0` SUBST1_TAC THENL
           [MATCH_MP_TAC(last(CONJUNCTS
              RIGHT_DEGREE_FILTRATION_CLOSED)) THEN
            EXISTS_TAC `&0 - &2` THEN ASM_REWRITE_TAC[] THEN
            INT_ARITH_TAC;
            REWRITE_TAC[MAP_FRAG_ADDITIVE]]];
        ALL_TAC] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[FRAG_OF_CARRIER] THEN
      REWRITE_TAC[right_degree_filtration; IN_ELIM_THM;
        FRAG_SUPPORT_OF; IN_SING] THEN
      MESON_TAC[INT_LE_REFL; INT_POS];
      (* the members of hat (that hat is valid is solved above) *)
      SUBST1_TAC(SYM(ASSUME `tensor_product cob N = ut`)) THEN
      MATCH_MP_TAC TENSOR_MEMBER_EXTENSIONAL THEN ASM_REWRITE_TAC[];
      (* the differential of hat is d + delta *)
      MP_TAC(CONJUNCT2(ISPECL [`ut:chain_complex`; `dt:linear_map`]
        PERTURBED_COMPLEX_PARTS)) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      (* delta g_b = 0 *)
      REPEAT STRIP_TAC THEN EXPAND_TAC "gb" THEN
      REWRITE_TAC[MAP_ON_GENERATORS_PARTS;
        CHAIN_OF_GENERATOR_COMBINATION] THEN
      REWRITE_TAC[GSYM(CONJUNCT1 TENSOR_FRAG_CLAUSES)] THEN
      REWRITE_TAC[GSYM(CONJUNCT1 TENSOR_FRAG_GENERATORS)] THEN
      REWRITE_TAC[CONJUNCT1 TENSOR_FRAG_CLAUSES] THEN
      ASM_SIMP_TAC[]];
    SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Theorem "IS_SPACE_LOOP_SPACE".                                            *)
(* ------------------------------------------------------------------------- *)

(* the hypotheses of loop_space, in the degrees 1 to m (bp-m8.tex, "The
   hypotheses"), with X for space_simplicial_set s: s is a space, X is
   reduced and has no members in the dimensions 1 to m, the differential
   of space_top s vanishes in the degrees 1 to m, and the effective
   complex has no generators in the degrees 1 to m *)
let reduced_space = new_definition
  `reduced_space m s <=>
     is_space s /\ reduced_simplicial_set (space_simplicial_set s) /\
     (!n x. &1 <= n /\ n <= m
            ==> ~simplicial_member (space_simplicial_set s) n x) /\
     (!n x. &1 <= n /\ n <= m /\ complex_member (space_top s) n x
            ==> chain_of (differential (space_top s) n x) = frag_0) /\
     (!n. &1 <= n /\ n <= m
          ==> basis (efhm_effective (space_efhm s)) n = [])`;;

(* a cobar word whose letters have degrees of at least m + 1 (m >= 1):
   if it is not empty, its degree is at least m, and if its degree is at
   most m, it is a single letter of degree m + 1 (each letter adds its
   degree minus 1) *)
let COBAR_WORD_DEGREE_HIGH = prove
 (`!m l. &1 <= m /\ ALL (\y. match y with Deg d u -> m + &1 <= d) l
         ==> &0 <= cobar_word_degree l /\
             (~(l = []) ==> m <= cobar_word_degree l) /\
             (~(l = []) /\ cobar_word_degree l <= m
              ==> ?u. l = [Deg (m + &1) u])`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[COBAR_WORD_DEGREE_CLAUSES; NOT_CONS_NIL; ALL] THEN
  REWRITE_TAC[INT_LE_REFL] THEN
  MP_TAC(ISPEC `h:graded_generator` (CONJUNCT1 (CONJUNCT2 (cases
    "generator")))) THEN
  DISCH_THEN(X_CHOOSE_THEN `d:int` (X_CHOOSE_THEN `u:generator`
    SUBST1_TAC)) THEN
  REWRITE_TAC[COBAR_WORD_DEGREE_CLAUSES] THEN
  CONV_TAC(TOP_DEPTH_CONV (MATCH_ON_CONSTRUCTOR_CONV [`Deg`])) THEN
  STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL [ASM_ARITH_TAC; ASM_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN ASM_CASES_TAC `t:graded_generator list = []` THENL
   [EXISTS_TAC `u:generator` THEN ASM_REWRITE_TAC[CONS_11] THEN
    REWRITE_TAC[injectivity "graded_generator"] THEN
    UNDISCH_TAC `(d - &1) + cobar_word_degree t <= m` THEN
    ASM_REWRITE_TAC[COBAR_WORD_DEGREE_CLAUSES] THEN ASM_ARITH_TAC;
    UNDISCH_TAC `~(t:graded_generator list = [])
                 ==> m <= cobar_word_degree t` THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

(* the bicone of two reductions has no differential in degree j when the
   top b of the first has none there and its map f1 is 0 there, the
   common bottom c has none in degree j + 1, and the top d of the second
   has none in degree j and its map f2 is 0 there (the generalization of
   BICONE_DEGREE_ONE_CYCLES to every degree) *)
let BICONE_CYCLES = prove
 (`!b c d f1 g1 h1 c' f2 g2 h2 j.
     (!y. complex_member b j y
          ==> chain_of (differential b j y) = frag_0 /\
              chain_of (apply_map_generator f1 j y) = frag_0) /\
     (!y. complex_member c (j + &1) y
          ==> chain_of (differential c (j + &1) y) = frag_0) /\
     (!y. complex_member d j y
          ==> chain_of (differential d j y) = frag_0 /\
              chain_of (apply_map_generator f2 j y) = frag_0)
     ==> !y. complex_member
               (bicone (Rdct b c f1 g1 h1) (Rdct d c' f2 g2 h2)) j y
             ==> chain_of (differential
                   (bicone (Rdct b c f1 g1 h1) (Rdct d c' f2 g2 h2))
                   j y) = frag_0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[BICONE_MEMBER] THEN GEN_TAC THEN
  ONCE_REWRITE_TAC[BICONE_MEMBER_CLAUSES] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[BICONE_DIFFERENTIAL; BICONE_COMBINATION_CHAIN;
    COMBINATION_ZERO; CHAIN_OF_SCALE_COMBINATION] THEN
  ASM_SIMP_TAC[FRAG_EXTEND_0; FRAG_MODULE `frag_neg frag_0:generator
    frag = frag_0`] THEN
  FIRST [CONV_TAC FRAG_MODULE; ASM_MESON_TAC[]]);;

(* the letters of a cobar word on a complex c without members in the
   degrees 1 to m have a degree of at least m + 1: for the words of the
   vertical cobar complex (letters of degree at least 1), and for those
   of the basis of the effective cobar complex (at least 2) *)
let ALL_LETTERS_HIGH = prove
 (`!c m l.
     (!d u. &1 <= d /\ d <= m ==> ~complex_member c d u)
     ==> (ALL (\x. match x with Deg d y -> d >= &1
                                          /\ complex_member c d y) l
          ==> ALL (\y. match y with Deg d u -> m + &1 <= d) l) /\
         (!n. ALL (\y. match y with
                         Deg d u -> &2 <= d /\ d <= n + &1 /\
                                    complex_member c d u) l
              ==> ALL (\y. match y with Deg d u -> m + &1 <= d) l)`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ALL] THEN
  DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `h:graded_generator` (CONJUNCT1 (CONJUNCT2 (cases
    "generator")))) THEN
  DISCH_THEN(X_CHOOSE_THEN `d:int` (X_CHOOSE_THEN `u:generator`
    SUBST1_TAC)) THEN
  CONV_TAC(TOP_DEPTH_CONV (MATCH_ON_CONSTRUCTOR_CONV [`Deg`])) THEN
  REWRITE_TAC[GE] THEN CONJ_TAC THEN REPEAT STRIP_TAC THEN
  FIRST
   [FIRST_X_ASSUM(MP_TAC o SPECL [`d:int`; `u:generator`] o check
      (fun th -> is_forall(concl th) &&
                 can (find_term ((=) `m:int`)) (concl th) &&
                 not (can (find_term ((=)
                   `ALL:(graded_generator->bool)->
                    graded_generator list->bool`)) (concl th)))) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ASM_MESON_TAC[]]);;

(* the vertical cobar complex of a complex c without members in the
   degrees 1 to m (m >= 1) has members of a degree 0 or at least m only,
   and those of degree m are the single letters of degree m + 1 *)
let VERTICAL_COBAR_HIGH = prove
 (`!c m p w.
     &1 <= m /\ (!d u. &1 <= d /\ d <= m ==> ~complex_member c d u) /\
     complex_member (vertical_cobar c) p w
     ==> &0 <= p /\ (p = &0 \/ m <= p) /\
         (~(p = &0) /\ p <= m
          ==> ?u. w = Allp [Deg (m + &1) u] /\
                  complex_member c (m + &1) u)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[VERTICAL_COBAR_MEMBER] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `l:graded_generator list` STRIP_ASSUME_TAC))) THEN
  MP_TAC(SPECL [`c:chain_complex`; `m:int`; `l:graded_generator list`]
    ALL_LETTERS_HIGH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`m:int`; `l:graded_generator list`]
    COBAR_WORD_DEGREE_HIGH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_CASES_TAC `l:graded_generator list = []` THENL
   [UNDISCH_TAC `cobar_word_degree l = p` THEN
    ASM_REWRITE_TAC[COBAR_WORD_DEGREE_CLAUSES] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[INT_LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `m <= p` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?u. l = [Deg (m + &1) u]`
    (X_CHOOSE_THEN `u:generator` SUBST_ALL_TAC) THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `u:generator` THEN REWRITE_TAC[] THEN
  UNDISCH_TAC `ALL (\x. match x with Deg d y -> d >= &1
                                     /\ complex_member c d y)
                 [Deg (m + &1) u]` THEN
  REWRITE_TAC[ALL] THEN
  CONV_TAC(TOP_DEPTH_CONV (MATCH_ON_CONSTRUCTOR_CONV [`Deg`])) THEN
  SIMP_TAC[]);;

(* the vertical differential of a cobar word of degree n is 0 when the
   differential of c is 0 on the generators of the degrees 1 to n + 1,
   to which the letters belong (proof of Theorem loopspace: by induction
   on the word, Lemma cobarwords (b)) *)
let VERTICAL_COBAR_LOW_CYCLES = prove
 (`!c l n.
     valid_complex c /\ degree_one_cycles c /\
     complex_member (vertical_cobar c) n (Allp l) /\
     (!d u. &1 <= d /\ d <= n + &1 /\ complex_member c d u
            ==> chain_of (differential c d u) = frag_0)
     ==> SND (complex_of (vertical_cobar c)) n (frag_of (Allp l)) =
         frag_0`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[VERTICAL_COBAR_MEMBER; injectivity "generator";
    UNWIND_THM1] THEN
  REWRITE_TAC[ALL; COBAR_WORD_DEGREE_CLAUSES] THENL
   [MESON_TAC[COBAR_WORDS_MAPS];
    ALL_TAC] THEN
  MP_TAC(ISPEC `h:graded_generator` (CONJUNCT1 (CONJUNCT2 (cases
    "generator")))) THEN
  DISCH_THEN(X_CHOOSE_THEN `d:int` (X_CHOOSE_THEN `u:generator`
    SUBST1_TAC)) THEN
  CONV_TAC(TOP_DEPTH_CONV (MATCH_ON_CONSTRUCTOR_CONV [`Deg`])) THEN
  REWRITE_TAC[COBAR_WORD_DEGREE_CLAUSES] THEN
  GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `d >= &1` THEN REWRITE_TAC[INT_GE] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  MP_TAC(SPECL [`c:chain_complex`; `t:graded_generator list`]
    COBAR_WORD_DEGREE_LOWER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `complex_member (vertical_cobar c) (cobar_word_degree t) (Allp t)`
  ASSUME_TAC THENL
   [REWRITE_TAC[VERTICAL_COBAR_MEMBER] THEN
    EXISTS_TAC `t:graded_generator list` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM(CONJUNCT1 COBAR_PREFIX_FRAG_CLAUSES)] THEN
  MP_TAC(ISPECL [`c:chain_complex`; `d:int`; `cobar_word_degree t`;
    `frag_of (u:generator)`; `t:graded_generator list`]
    (CONJUNCT1 COBAR_WORDS_MAPS)) THEN
  ASM_REWRITE_TAC[FRAG_OF_CARRIER] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `cobar_word_degree t` o check
    (fun th -> is_forall(concl th) &&
               can (find_term ((=) `valid_complex c`)) (concl th))) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `SND (complex_of c) d (frag_of u) = frag_0`
  SUBST1_TAC THENL
   [REWRITE_TAC[SND_COMPLEX_OF_GENERATOR] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[COBAR_PREFIX_FRAG_CLAUSES] THEN CONV_TAC FRAG_MODULE);;

(* a word of one letter is the suffix of the empty word by that letter,
   and cobar_suffix_frag is 0 when either argument is 0 *)
let COBAR_SUFFIX_SINGLE = prove
 (`(!d u. frag_of (Allp [Deg d u]) =
          cobar_suffix_frag d (frag_of u) (frag_of (Allp []))) /\
   (!d x. cobar_suffix_frag d x frag_0 = frag_0) /\
   (!d w. cobar_suffix_frag d frag_0 w = frag_0)`,
  REWRITE_TAC[cobar_suffix_frag; FRAG_EXTEND_OF; FRAG_EXTEND_0] THEN
  CONV_TAC(TOP_DEPTH_CONV (MATCH_ON_CONSTRUCTOR_CONV [`Allp`])) THEN
  REWRITE_TAC[APPEND] THEN REPEAT GEN_TAC THEN
  MATCH_MP_TAC FRAG_EXTEND_EQ_0 THEN REWRITE_TAC[]);;

(* cobar_suffix2_frag z w is 0 when the generators of z are tensors whose
   factors do not both have a degree of at least 1 *)
let COBAR_SUFFIX2_ZERO = prove
 (`!z w. (!t. t IN frag_support z
              ==> ?p a q b. t = Tnpr (Deg p a) (Deg q b) /\
                            ~(&1 <= p /\ &1 <= q))
         ==> cobar_suffix2_frag z w = frag_0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cobar_suffix2_frag] THEN
  MATCH_MP_TAC FRAG_EXTEND_EQ_0 THEN X_GEN_TAC `t:generator` THEN
  DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o C MATCH_MP th)) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(TOP_DEPTH_CONV (MATCH_ON_CONSTRUCTOR_CONV [`Tnpr`])) THEN
  ASM_REWRITE_TAC[]);;

(* the coproduct of a valid coalgebra is a valid map of degree 0 from its
   complex c to c (x) c *)
let VALID_COALGEBRA_COPRODUCT = prove
 (`!clgb. valid_coalgebra clgb
          ==> valid_map (coproduct clgb) /\
              map_source (coproduct clgb) = coalgebra_complex clgb /\
              map_target (coproduct clgb) =
              tensor_product (coalgebra_complex clgb)
                (coalgebra_complex clgb) /\
              map_degree (coproduct clgb) = &0`,
  MATCH_MP_TAC coalgebra_INDUCT THEN
  SIMP_TAC[valid_coalgebra; valid_chain_map; coproduct;
    coalgebra_complex]);;

(* Theorem loopspace, bp-m8.tex: loop_space takes an m-reduced space to
   an (m - 1)-reduced one, for m >= 1, with the simplicial set G X *)
let IS_SPACE_LOOP_SPACE = prove
 (`!m s. &1 <= m /\ reduced_space m s
         ==> reduced_space (m - &1) (loop_space s) /\
             space_simplicial_set (loop_space s) =
             group_simplicial_set (loop_group
               (space_simplicial_set s))`,
  GEN_TAC THEN MATCH_MP_TAC space_INDUCT THEN
  MAP_EVERY X_GEN_TAC [`X:simplicial_set`; `ex:effective_homology`] THEN
  MP_TAC(ISPEC `ex:effective_homology` (cases
    "effective_homology")) THEN
  DISCH_THEN(X_CHOOSE_THEN `e:equivalence` (X_CHOOSE_THEN
    `b:effective_chain_complex` SUBST1_TAC)) THEN
  REWRITE_TAC[reduced_space; is_space; space_simplicial_set; space_top;
    space_efhm; efhm_equivalence; efhm_effective] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `!x. ~simplicial_member X (&1) x` ASSUME_TAC THENL
   [GEN_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[INT_LE_REFL];
    ALL_TAC] THEN
  (* Theorems loopgroup and canonical *)
  MP_TAC(SPEC `X:simplicial_set` VALID_LOOP_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC `X:simplicial_set` VALID_CANONICAL_TWISTING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`X:simplicial_set`; `m:int`] LOOP_GROUP_REDUCED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* Theorem brown *)
  MP_TAC(SPEC `canonical_twisting X (loop_group X)`
    VALID_TWISTED_EILENBERG_ZILBER) THEN
  ASM_REWRITE_TAC[canonical_twisting; twisting_base;
    twisting_group] THEN
  REWRITE_TAC[GSYM canonical_twisting] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:reduction` (X_CHOOSE_THEN
    `dl:linear_map` STRIP_ASSUME_TAC)) THEN
  REWRITE_TAC[loop_space] THEN
  CONV_TAC(TOP_DEPTH_CONV (MATCH_ON_CONSTANTS_CONV ["Space"])) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  ASM_REWRITE_TAC[] THEN
  CONV_TAC(TOP_DEPTH_CONV (MATCH_ON_CONSTANTS_CONV [","])) THEN
  REWRITE_TAC[PAIR_EQ; injectivity "perturbation"] THEN
  CONV_TAC(TOP_DEPTH_CONV UNWIND_CONV) THEN
  REWRITE_TAC[EXISTS_UNIQUE_REFL; SELECT_REFL] THEN
  (* Theorem simpcoalgebra and Lemma looplow *)
  MP_TAC(SPEC `X:simplicial_set` VALID_SIMPLICIAL_COALGEBRA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `coalgebra_complex (simplicial_coalgebra X (chains X)) = chains X`
  ASSUME_TAC THENL
   [REWRITE_TAC[simplicial_coalgebra; LET_DEF; LET_END_DEF;
      coalgebra_complex];
    ALL_TAC] THEN
  MP_TAC(SPECL [`X:simplicial_set`; `r:reduction`; `dl:linear_map`;
    `left_degree_bound`] LOOP_LOW_DEGREES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[valid_efhm] o check
    (fun th -> concl th = `valid_efhm (Efhm e b)`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [VALID_EFFECTIVE_ALT] o check (fun th ->
      concl th = `valid_effective b`)) THEN
  (* Theorem cobarefhm *)
  MP_TAC(SPECL [`simplicial_coalgebra X (chains X)`; `e:equivalence`;
    `b:effective_chain_complex`] VALID_COBAR_EFHM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[degree_one_cycles] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[INT_LE_REFL];
      GEN_TAC THEN FIRST_X_ASSUM(fun th ->
        REWRITE_TAC[GSYM th]) THEN
      ASM_SIMP_TAC[INT_LE_REFL; MEM]];
    ALL_TAC] THEN
  MP_TAC(ISPEC `cobar_efhm (simplicial_coalgebra X (chains X))
    (cobar (simplicial_coalgebra X (chains X))) (Efhm e b)`
    (cases "effective_homology")) THEN
  DISCH_THEN(X_CHOOSE_THEN `ce:equivalence` (X_CHOOSE_THEN
    `cb:effective_chain_complex` SUBST1_TAC)) THEN
  REWRITE_TAC[valid_efhm; efhm_complex; efhm_effective;
    efhm_equivalence] THEN
  STRIP_TAC THEN
  CONV_TAC(TOP_DEPTH_CONV (MATCH_ON_CONSTANTS_CONV ["Efhm"])) THEN
  REWRITE_TAC[EXISTS_UNIQUE_REFL; SELECT_REFL;
    injectivity "effective_homology"] THEN
  CONV_TAC(TOP_DEPTH_CONV UNWIND_CONV) THEN
  REWRITE_TAC[EXISTS_UNIQUE_REFL; SELECT_REFL] THEN
  (* Lemma loopreda *)
  MP_TAC(SPECL [`X:simplicial_set`; `group_simplicial_set
    (loop_group X)`;
    `chains (group_simplicial_set (loop_group X))`;
    `tensor_product (chains X)
       (chains (group_simplicial_set (loop_group X)))`;
    `r:reduction`; `dl:linear_map`; `left_degree_bound`]
    LOOP_LEFT_REDUCTION) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_UNWIND_THM2] THEN
  DISCH_THEN(ABBREV_REDUCTION_TAC "ra") THEN REPEAT DISCH_TAC THEN
  (* Lemma loopredb *)
  MP_TAC(SPECL [`X:simplicial_set`; `group_simplicial_set
    (loop_group X)`;
    `tensor_product (chains X)
       (chains (group_simplicial_set (loop_group X)))`;
    `r:reduction`; `dl:linear_map`; `left_degree_bound`]
    LOOP_RIGHT_REDUCTION) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_UNWIND_THM2] THEN
  DISCH_THEN(ABBREV_REDUCTION_TAC "rb") THEN REPEAT DISCH_TAC THEN
  (* the composite equivalence (Theorem bicones) *)
  MP_TAC(SPECL [`Hmeq ra rb`; `ce:equivalence`]
    VALID_COMPOSE_EQUIVALENCES) THEN
  ASM_REWRITE_TAC[valid_equivalence; equivalence_left;
    equivalence_right] THEN
  STRIP_TAC THEN
  ASM_REWRITE_TAC[is_space; space_simplicial_set; space_efhm;
    space_top; efhm_equivalence; valid_efhm; efhm_complex;
    efhm_effective; equivalence_left] THEN
  (* the generators of C and of the effective complex of s in the degrees
     1 to m: there are none *)
  SUBGOAL_THEN `!d u. &1 <= d /\ d <= m
    ==> ~complex_member (chains X) d u`
  ASSUME_TAC THENL
   [REWRITE_TAC[CHAINS_MEMBER] THEN
    MESON_TAC[ASSUME `!n x. &1 <= n /\ n <= m
      ==> ~simplicial_member X n x`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d u. &1 <= d /\ d <= m
     ==> ~complex_member (effective_complex b) d u`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `basis b d = []` MP_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM((fun th -> REWRITE_TAC[GSYM th]) o check (fun th ->
      can (find_term ((=) `MEM:generator->generator list->bool`))
        (concl th) &&
      can (find_term ((=) `basis b`)) (concl th))) THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[MEM];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[VALID_SIMPLICIAL_GROUP_LAWS];
    REPEAT GEN_TAC THEN
    FIRST_X_ASSUM((fun th -> REWRITE_TAC[GSYM th]) o CONJUNCT2 o
      CONJUNCT2 o GEN_REWRITE_RULE I [VALID_EFFECTIVE_ALT] o check
        (fun th -> concl th = `valid_effective cb`)) THEN
    ASM_SIMP_TAC[];
    MESON_TAC[ASSUME `!n x. &1 <= n /\ n <= m - &1
               ==> ~simplicial_member (group_simplicial_set
                 (loop_group X))
                     n x`];
    ALL_TAC;
    (* the effective complex: no words of a degree from 1 to m - 1 *)
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(MESON[list_CASES; MEM]
      `!l:generator list. (!x. ~MEM x l) ==> l = []`) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:generator` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`effective_complex b`; `m:int`;
      `l:graded_generator list`] ALL_LETTERS_HIGH) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `n:int` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_CASES_TAC `l:graded_generator list = []` THENL
     [UNDISCH_TAC `cobar_word_degree l = n` THEN
      ASM_REWRITE_TAC[COBAR_WORD_DEGREE_CLAUSES] THEN
      UNDISCH_TAC `&1 <= n` THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPECL [`m:int`; `l:graded_generator list`]
      COBAR_WORD_DEGREE_HIGH) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    UNDISCH_TAC `m <= n` THEN UNDISCH_TAC `n <= m - &1` THEN
    INT_ARITH_TAC] THEN
  (* the top complex of the composite equivalence: the bicone of red_b and
     the left reduction of ce (Theorem bicones) *)
  SUBGOAL_THEN
   `valid_complex (equivalence_top e) /\
    degree_one_cycles (equivalence_top e)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[degree_one_cycles] THEN CONJ_TAC THENL
     [UNDISCH_TAC `valid_equivalence e` THEN
      MP_TAC(ISPEC `e:equivalence` (cases "equivalence")) THEN
      DISCH_THEN(X_CHOOSE_THEN `l:reduction` (X_CHOOSE_THEN
        `rr:reduction` SUBST1_TAC)) THEN
      REWRITE_TAC[valid_equivalence; equivalence_top] THEN
      MESON_TAC[VALID_REDUCTION_COMPLEXES];
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[INT_LE_REFL]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `complex_member (cobar (simplicial_coalgebra X (chains X))) =
    complex_member (vertical_cobar (chains X))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[cobar; cobar_of_vertical; PERTURBED_COMPLEX_PARTS];
    ALL_TAC] THEN
  MP_TAC(ISPEC `rb:reduction` (cases "reduction")) THEN
  DISCH_THEN(X_CHOOSE_THEN `b':chain_complex` (X_CHOOSE_THEN
    `c:chain_complex` (X_CHOOSE_THEN `f2:linear_map` (X_CHOOSE_THEN
    `g2:linear_map` (X_CHOOSE_THEN `h2:linear_map`
    SUBST_ALL_TAC))))) THEN
  MP_TAC(ISPEC `ce:equivalence` (cases "equivalence")) THEN
  DISCH_THEN(X_CHOOSE_THEN `l2:reduction` (X_CHOOSE_THEN
    `r2:reduction` SUBST_ALL_TAC)) THEN
  MP_TAC(ISPEC `l2:reduction` (cases "reduction")) THEN
  DISCH_THEN(X_CHOOSE_THEN `d:chain_complex` (X_CHOOSE_THEN
    `c':chain_complex` (X_CHOOSE_THEN `f3:linear_map` (X_CHOOSE_THEN
    `g3:linear_map` (X_CHOOSE_THEN `h3:linear_map`
    SUBST_ALL_TAC))))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[reduction_top; reduction_bottom;
    reduction_f; equivalence_top; equivalence_left; left_reduction;
    valid_equivalence]) THEN
  REWRITE_TAC[COMPOSE_EQUIVALENCES_TOP] THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) &&
    mem (lhs(concl th)) [`b':chain_complex`; `c:chain_complex`;
                         `c':chain_complex`]))) THEN
  X_GEN_TAC `n:int` THEN REPEAT DISCH_TAC THEN
  MATCH_MP_TAC BICONE_CYCLES THEN REPEAT CONJ_TAC THENL
   [(* Bcnb y: hat has no generators of a degree from 1 to m - 1 *)
    X_GEN_TAC `y:generator` THEN
      REWRITE_TAC[PERTURBED_COMPLEX_PARTS] THEN
    MP_TAC(ISPECL [`cobar (simplicial_coalgebra X (chains X))`;
      `perturbed_complex (tensor_product (chains X)
         (chains (group_simplicial_set (loop_group X)))) dl`;
      `vertical_cobar (chains X)`;
      `tensor_product (chains X)
         (chains (group_simplicial_set (loop_group X)))`]
      TENSOR_MEMBER_EXTENSIONAL) THEN
    ASM_REWRITE_TAC[PERTURBED_COMPLEX_PARTS] THEN
    DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN(fun th -> MP_TAC th THEN MP_TAC(MATCH_MP
      (CONJUNCT1(CONJUNCT2 TENSOR_PRODUCT_CLAUSES)) th)) THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`p:int`; `q:int`; `w:generator`;
      `z:generator`] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[TENSOR_PRODUCT_CLAUSES] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (fun th -> MP_TAC th THEN MP_TAC(MATCH_MP
        (CONJUNCT1(CONJUNCT2 TENSOR_PRODUCT_CLAUSES)) th)))) THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`a:int`; `a':int`; `x:generator`;
      `v:generator`] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[TENSOR_PRODUCT_CLAUSES] THEN
    STRIP_TAC THEN
    MP_TAC(SPECL [`chains X`; `m:int`; `p:int`; `w:generator`]
      VERTICAL_COBAR_HIGH) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
    MP_TAC(SPECL [`X:simplicial_set`; `a:int`; `x:generator`]
      CHAINS_MEMBER_NONNEG) THEN
    MP_TAC(SPECL [`group_simplicial_set (loop_group X)`; `a':int`;
      `v:generator`] CHAINS_MEMBER_NONNEG) THEN
    ASM_SIMP_TAC[VALID_SIMPLICIAL_GROUP_LAWS] THEN
    REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `~(&1 <= a /\ a <= m)` ASSUME_TAC THENL
     [MESON_TAC[ASSUME `!d u. &1 <= d /\ d <= m
       ==> ~complex_member (chains X) d u`;
        ASSUME `complex_member (chains X) a x`];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(&1 <= a' /\ a' <= m - &1)` ASSUME_TAC THENL
     [UNDISCH_TAC `complex_member
        (chains (group_simplicial_set (loop_group X))) a' v` THEN
      REWRITE_TAC[CHAINS_MEMBER] THEN
      MESON_TAC[ASSUME `!n x. &1 <= n /\ n <= m - &1
               ==> ~simplicial_member (group_simplicial_set
                 (loop_group X)) n x`];
      ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `F ==> p`) THEN INT_ASM_ARITH_TAC;
    (* Bcnc y: a single letter of degree m + 1 *)
    X_GEN_TAC `y:generator` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`chains X`; `m:int`; `n + &1`; `y:generator`]
      VERTICAL_COBAR_HIGH) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
    SUBGOAL_THEN
     `?u. y = Allp [Deg (m + &1) u] /\
          complex_member (chains X) (m + &1) u`
    (X_CHOOSE_THEN `u:generator` STRIP_ASSUME_TAC) THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN INT_ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `n + &1 = &0 + ((m + &1) - &1)` SUBST1_TAC THENL
     [INT_ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[GSYM(CONJUNCT1 SND_COMPLEX_OF_GENERATOR);
      CONJUNCT1 COBAR_SUFFIX_SINGLE] THEN
    MP_TAC(SPECL [`X:simplicial_set`;
      `simplicial_coalgebra X (chains X)`;
      `cobar (simplicial_coalgebra X (chains X))`]
      LOOP_COBAR_DIFFERENTIAL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`m + &1`; `&0`;
      `frag_of (u:generator)`;
      `[]:graded_generator list`] o check (fun th ->
        can (find_term (fun t -> try fst(dest_const t) =
          "cobar_suffix2_frag" with Failure _ -> false))
            (concl th))) THEN
    ASM_REWRITE_TAC[FRAG_OF_CARRIER] THEN
    ANTS_TAC THENL [INT_ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN
     `SND (complex_of (cobar (simplicial_coalgebra X (chains X)))) (&0)
        (frag_of (Allp [])) = frag_0`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPECL [`&0`; `frag_of (Allp [])`] o check
        (fun th -> can (find_term (fun t -> try fst(dest_const t) =
          "horizontal_cobar_differential" with Failure _ -> false))
          (concl th))) THEN
      ASM_REWRITE_TAC[FRAG_OF_CARRIER] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPEC `simplicial_coalgebra X (chains X)`
        (CONJUNCT1(CONJUNCT2(CONJUNCT2(CONJUNCT2
          COBAR_WORDS_MAPS))))) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[COBAR_WORDS_MAPS] THEN CONV_TAC FRAG_MODULE;
      ALL_TAC] THEN
    SUBGOAL_THEN `SND (complex_of (chains X)) (m + &1) (frag_of u) =
                  frag_0`
    SUBST1_TAC THENL
     [MATCH_MP_TAC CARRIER_WITHOUT_MEMBERS THEN
      EXISTS_TAC `chains X` THEN EXISTS_TAC `m:int` THEN
      CONJ_TAC THENL
       [GEN_TAC THEN FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
          concl th = `!d u. &1 <= d /\ d <= m
                            ==> ~complex_member (chains X) d u`)) THEN
        ASM_REWRITE_TAC[INT_LE_REFL];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`chains X`; `m + &1`; `frag_of (u:generator)`]
        COMPLEX_OF_CARRIER) THEN
      ASM_SIMP_TAC[VALID_CHAINS; FRAG_OF_CARRIER;
        INT_ARITH `(m + &1) - &1 = m`];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `cobar_suffix2_frag (map_frag (coproduct (simplicial_coalgebra X
        (chains X))) (m + &1) (frag_of u)) (frag_of (Allp [])) = frag_0`
    SUBST1_TAC THENL
     [MATCH_MP_TAC COBAR_SUFFIX2_ZERO THEN
      MP_TAC(SPEC `simplicial_coalgebra X (chains X)`
        VALID_COALGEBRA_COPRODUCT) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`coproduct (simplicial_coalgebra X (chains X))`;
        `m + &1`; `frag_of (u:generator)`] MAP_FRAG_CARRIER) THEN
      ASM_REWRITE_TAC[FRAG_OF_CARRIER; INT_ADD_RID] THEN
      REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM; SUBSET] THEN
      DISCH_TAC THEN X_GEN_TAC `t:generator` THEN
      DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o C MATCH_MP th)) THEN
      DISCH_THEN(fun th -> MP_TAC th THEN MP_TAC(MATCH_MP
        (CONJUNCT1(CONJUNCT2 TENSOR_PRODUCT_CLAUSES)) th)) THEN
      REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`p:int`; `q:int`; `a:generator`;
        `a':generator`] THEN
      DISCH_THEN SUBST1_TAC THEN
        REWRITE_TAC[TENSOR_PRODUCT_CLAUSES] THEN
      STRIP_TAC THEN MAP_EVERY EXISTS_TAC [`p:int`; `a:generator`;
        `q:int`; `a':generator`] THEN
      REWRITE_TAC[] THEN
      MP_TAC(SPECL [`X:simplicial_set`; `p:int`; `a:generator`]
        CHAINS_MEMBER_NONNEG) THEN
      MP_TAC(SPECL [`X:simplicial_set`; `q:int`; `a':generator`]
        CHAINS_MEMBER_NONNEG) THEN
      ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
      SUBGOAL_THEN `~(&1 <= p /\ p <= m) /\ ~(&1 <= q /\ q <= m)`
      MP_TAC THENL
       [MESON_TAC[ASSUME `!d u. &1 <= d /\ d <= m
         ==> ~complex_member (chains X) d u`;
          ASSUME `complex_member (chains X) p a`;
          ASSUME `complex_member (chains X) q a'`];
        ALL_TAC] THEN
      INT_ASM_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[COBAR_SUFFIX_SINGLE] THEN CONV_TAC FRAG_MODULE;
    (* Bcnd y: f_bar y is 0 and the letters of y are cycles *)
    X_GEN_TAC `y:generator` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `complex_member (vertical_cobar (equivalence_top e)) n y`
    ASSUME_TAC THENL
     [UNDISCH_TAC `complex_member d n y` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `valid_map f3 /\ map_source f3 = d /\
      map_target f3 = cobar (simplicial_coalgebra X (chains X)) /\
      map_degree f3 = &0`
    STRIP_ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o check (fun th ->
        is_conj(concl th) &&
        can (find_term ((=) `f3:linear_map`)) (concl th))) THEN
      REWRITE_TAC[valid_reduction; valid_chain_map] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `map_frag f3 n (frag_of y) = frag_0` ASSUME_TAC THENL
     [MATCH_MP_TAC CARRIER_WITHOUT_MEMBERS THEN
      EXISTS_TAC `cobar (simplicial_coalgebra X (chains X))` THEN
      EXISTS_TAC `n:int` THEN CONJ_TAC THENL
       [ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:generator` THEN
         DISCH_TAC THEN
        MP_TAC(SPECL [`chains X`; `m:int`; `n:int`; `w:generator`]
          VERTICAL_COBAR_HIGH) THEN
        ASM_REWRITE_TAC[] THEN INT_ASM_ARITH_TAC;
        SUBGOAL_THEN `complex_member (reduction_top r2) n y` ASSUME_TAC
        THENL
         [UNDISCH_TAC `complex_member d n y` THEN
          FIRST_X_ASSUM((fun th ->
            REWRITE_TAC[CONJUNCT2(CONJUNCT2 th)]) o
            check (fun th -> is_conj(concl th) &&
              can (find_term ((=) `f3:linear_map`)) (concl th)));
          ALL_TAC] THEN
        MP_TAC(ISPECL [`f3:linear_map`; `n:int`;
          `frag_of (y:generator)`]
          MAP_FRAG_CARRIER) THEN
        ASM_REWRITE_TAC[FRAG_OF_CARRIER; INT_ADD_RID]];
      ALL_TAC] THEN
    CONJ_TAC THENL
      [ALL_TAC; ASM_REWRITE_TAC[GSYM MAP_FRAG_GENERATOR]] THEN
    REWRITE_TAC[GSYM(CONJUNCT1 SND_COMPLEX_OF_GENERATOR)] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`n:int`; `frag_of (y:generator)`] o
      check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `SND (complex_of d)`)) (concl th))) THEN
    ASM_REWRITE_TAC[FRAG_OF_CARRIER] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`n:int`; `frag_of (y:generator)`] o
      check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `map_frag f3`)) (concl th))) THEN
    ASM_REWRITE_TAC[FRAG_OF_CARRIER] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[ASSUME `map_frag f3 n (frag_of y) = frag_0`] THEN
    REWRITE_TAC[map_frag; FRAG_EXTEND_0] THEN
    REWRITE_TAC[FRAG_MODULE `frag_add x frag_0:generator frag = x`] THEN
    UNDISCH_TAC `complex_member (vertical_cobar (equivalence_top
      e)) n y` THEN
    REWRITE_TAC[VERTICAL_COBAR_MEMBER] THEN
    DISCH_THEN(X_CHOOSE_THEN `l:graded_generator list`
      (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
    MATCH_MP_TAC VERTICAL_COBAR_LOW_CYCLES THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[VERTICAL_COBAR_MEMBER] THEN
      EXISTS_TAC `l:graded_generator list` THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN INT_ASM_ARITH_TAC]]);;

(* proof of Corollary iterated, bp-m8.tex, the start of the induction:
   the sphere S^n (n >= 1) is (n - 1)-reduced; its simplices are * and
   s_n, and its effective homology is the trivial equivalence of its
   chain complex (Lemma triv) *)
let SPHERE_REDUCED_SPACE = prove
 (`!n. &1 <= n ==> reduced_space (n - &1) (sphere n)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP IS_SPACE_SPHERE) THEN
  REWRITE_TAC[reduced_space] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th] THEN MP_TAC th) THEN
  REWRITE_TAC[sphere; finite_space; effective_space;
    space_simplicial_set; space_top; space_efhm;
    effective_homology_of_effective; efhm_equivalence; efhm_effective;
    trivial_equivalence; equivalence_top; trivial_reduction;
    reduction_top; effective_chains; effective_chain_complex;
    effective_complex; is_space; valid_efhm; valid_effective] THEN
  ABBREV_TAC `t = [(&0,"*",[]:abstract_simplex list);
                   (n,APPEND "s" (string_of_int n),
                    list_init (n + &1)
                      (\i. degenerate_vertex (n - &1) "*"))]` THEN
  SUBGOAL_THEN
   `!k x. simplicial_member (finite_simplicial_set t) k x
          ==> k = &0 /\ x = Cell "*" \/ k = n`
  ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN
    REWRITE_TAC[FINITE_SIMPLICIAL_SET_MEMBER; MEM; PAIR_EQ] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[reduced_simplicial_set] THEN
    MP_TAC(ISPEC `t:(int#string#abstract_simplex list)list`
      FINITE_SIMPLICIAL_SET_BASE) THEN
    ANTS_TAC THENL
     [EXPAND_TAC "t" THEN REWRITE_TAC[EX];
      ALL_TAC] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `MEM (&0,v,faces:abstract_simplex list)
        (t:(int#string#abstract_simplex list)list)` THEN
    EXPAND_TAC "t" THEN REWRITE_TAC[MEM; PAIR_EQ] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`&0`; `x:simplex`]) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[INT_ARITH `&1 <= n ==> ~(&0 = n)`];
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`n':int`; `x:simplex`]) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    REWRITE_TAC[CHAINS_MEMBER] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`n':int`; `x':simplex`]) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(MESON[list_CASES; MEM]
      `!l:generator list. (!x. ~MEM x l) ==> l = []`) THEN
    ASM_REWRITE_TAC[basis; CHAINS_MEMBER] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`n':int`; `x':simplex`]) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Corollary "IS_SPACE_ITERATED_LOOP_SPACE".                                 *)
(* ------------------------------------------------------------------------- *)

(* Corollary iterated, bp-m8.tex: for n >= 1 and 0 <= k < n, ITER k
   loop_space (sphere n) is (n - 1 - k)-reduced, and its simplicial set
   is G^k S^n, ITER k of loop_group (with group_simplicial_set) on that
   of the sphere *)
let ITERATED_LOOP_SPACE_REDUCED = prove
 (`!n k. &1 <= n /\ &k < n
         ==> reduced_space ((n - &1) - &k) (ITER k loop_space
           (sphere n)) /\
             space_simplicial_set (ITER k loop_space (sphere n)) =
             ITER k (\x. group_simplicial_set (loop_group x))
               (space_simplicial_set (sphere n))`,
  GEN_TAC THEN INDUCT_TAC THENL
   [SIMP_TAC[ITER; INT_SUB_RZERO; SPHERE_REDUCED_SPACE];
    ALL_TAC] THEN
  REWRITE_TAC[ITER; GSYM INT_OF_NUM_SUC] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`(n - &1) - &k`; `ITER k loop_space (sphere n)`]
    IS_SPACE_LOOP_SPACE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[INT_ARITH `(n - &1) - (k + &1) = (n - &1 - k) - &1`]
  THEN SIMP_TAC[]);;

(* Corollary iterated, bp-m8.tex: in particular ITER k loop_space (sphere
   n) is a space *)
let IS_SPACE_ITERATED_LOOP_SPACE = prove
 (`!n k. &1 <= n /\ &k < n
         ==> is_space (ITER k loop_space (sphere n))`,
  MESON_TAC[ITERATED_LOOP_SPACE_REDUCED; reduced_space]);;

(* the remark after Corollary iterated, bp-m8.tex: loop_space applied k
   times to an m-reduced space, with k <= m, gives an (m - k)-reduced
   space, by Theorem loopspace and induction on k *)
let REDUCED_SPACE_ITERATED_LOOP_SPACE = prove
 (`!k m s. reduced_space m s /\ &k <= m
           ==> reduced_space (m - &k) (ITER k loop_space s)`,
  INDUCT_TAC THEN REWRITE_TAC[ITER; INT_SUB_RZERO] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`m:int`; `s:space`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `&(SUC k) <= m` THEN
    REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN INT_ARITH_TAC;
    DISCH_TAC] THEN
  MP_TAC(SPECL [`m - &k`; `ITER k loop_space s`]
    IS_SPACE_LOOP_SPACE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `&(SUC k) <= m` THEN
    REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN INT_ARITH_TAC;
    SIMP_TAC[GSYM INT_OF_NUM_SUC;
      INT_ARITH `(m - &k) - &1 = m - (&k + &1)`]]);;
