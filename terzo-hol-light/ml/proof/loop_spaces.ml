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
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Corollary "The reduction of Brown is colinear".                           *)
(* ------------------------------------------------------------------------- *)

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
  HOLE_TAC);;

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
  HOLE_TAC);;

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
  HOLE_TAC);;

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
  HOLE_TAC);;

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
    MATCH_MP_TAC(TAUT `F ==> p`) THEN ASM_ARITH_TAC;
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
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `n + &1 = &0 + ((m + &1) - &1)` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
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
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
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
      ASM_ARITH_TAC;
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
        ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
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
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]]);;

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
  MP_TAC(SPECL [`m - &k`; `ITER k loop_space s`] IS_SPACE_LOOP_SPACE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `&(SUC k) <= m` THEN
    REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN INT_ARITH_TAC;
    SIMP_TAC[GSYM INT_OF_NUM_SUC;
      INT_ARITH `(m - &k) - &1 = m - (&k + &1)`]]);;
