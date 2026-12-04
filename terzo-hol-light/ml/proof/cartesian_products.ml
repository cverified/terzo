(* ========================================================================= *)
(* The Eilenberg-Zilber reduction and the effective homology of products   *)
(* (blueprint, section "M5", subsection "The Eilenberg-Zilber reduction"). *)
(* ========================================================================= *)

needs "proof/operators.ml";;
needs "proof/tensor_products.ml";;
needs "proof/bicones.ml";;

(* ------------------------------------------------------------------------- *)
(* Definition "Evaluation".                                                  *)
(* ------------------------------------------------------------------------- *)

(* the chain of C(X x Y) of a pair of abstract simplices of the same
   dimension: 0 when they have a common degeneracy *)
let pair_frag = new_definition
  `pair_frag u v = abstract_frag (product_simplex u v)`;;

(* the chain of C(X) (x) C(Y) of a pair of abstract simplices of
   dimensions p and q: 0 when one of them is degenerate *)
let tensor_pair_frag = new_definition
  `tensor_pair_frag p q u v =
     tensor_frag p q (abstract_frag u) (abstract_frag v)`;;

(* the evaluation of an operator on a pair (u, v) of abstract simplices
   of dimensions p and q, in C(X x Y) *)
let product_eval = new_definition
  `product_eval X Y p q (theta:(int list#int list)frag) u v =
     frag_extend (\(alpha,beta).
         pair_frag (abstract_action X p u alpha)
           (abstract_action Y q v beta))
       theta`;;

(* the evaluation of an operator on a pair (u, v) of abstract simplices
   of dimensions p and q, in C(X) (x) C(Y) *)
let tensor_eval = new_definition
  `tensor_eval X Y p q (theta:(int list#int list)frag) u v =
     frag_extend (\(alpha,beta).
         tensor_pair_frag (list_length alpha - &1)
           (list_length beta - &1)
           (abstract_action X p u alpha) (abstract_action Y q v beta))
       theta`;;

(* an abstract simplex s_t b gives the zero chain *)
let ABSTRACT_FRAG_DEGENERATE_ONCE = prove
 (`!t b. abstract_frag (degenerate_once t b) = frag_0`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC ABSTRACT_FRAG_DEGENERATE THEN
  STRUCT_CASES_TAC(SPEC `b:abstract_simplex` ABSM_CASES) THEN
  STRUCT_CASES_TAC(SPEC `d:degeneracy` DGOP_CASES) THEN
  REWRITE_TAC[degenerate_once; insert_degeneracy;
    abstract_is_degenerate;
    degeneracy_is_identity; GSYM LENGTH_EQ_NIL; LENGTH_INSERT_INDEX;
    NOT_SUC]);;

(* the facts that a repeat at t gives: t is a position of mu *)
let REPEATS_AT_POSITION = prove
 (`!mu t. repeats_at mu t
          ==> &0 <= &t /\ &t < list_length (mu:int list) - &1 /\
              list_length mu - &1 - &1 = list_length mu - &2`,
  REWRITE_TAC[repeats_at; list_length; GSYM INT_OF_NUM_LT;
    GSYM INT_OF_NUM_SUC] THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The remarks after Definition "Evaluation".                                *)
(* ------------------------------------------------------------------------- *)

(* a D-degenerate term contributes 0 to product_eval, and a
   tensor-degenerate one 0 to tensor_eval *)
let EVAL_DEGENERATE_TERMS = prove
 (`(!X Y p q u v alpha beta.
      valid_simplicial_set X /\ valid_simplicial_set Y /\
      abstract_member X p u /\ abstract_member Y q v /\
      monotone_list p alpha /\ monotone_list q beta /\
      list_length alpha = list_length beta /\ common_repeat alpha beta
      ==> pair_frag (abstract_action X p u alpha)
            (abstract_action Y q v beta) = frag_0) /\
   (!X Y p q u v alpha beta.
      valid_simplicial_set X /\ valid_simplicial_set Y /\
      abstract_member X p u /\ abstract_member Y q v /\
      monotone_list p alpha /\ monotone_list q beta /\
      tensor_degenerate alpha beta
      ==> tensor_pair_frag (list_length alpha - &1)
            (list_length beta - &1)
            (abstract_action X p u alpha)
            (abstract_action Y q v beta) = frag_0)`,
  CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[common_repeat; tensor_degenerate] THEN STRIP_TAC THENL
   [MP_TAC(SPECL [`X:simplicial_set`; `p:int`; `u:abstract_simplex`;
      `alpha:int list`; `t:num`] ACTION_REPEATS) THEN
    MP_TAC(SPECL [`Y:simplicial_set`; `q:int`; `v:abstract_simplex`;
      `beta:int list`; `t:num`] ACTION_REPEATS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `b2:abstract_simplex`
      STRIP_ASSUME_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `b1:abstract_simplex`
      STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[pair_frag] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP REPEATS_AT_POSITION) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ASSUME
      `list_length (alpha:int list) = list_length (beta:int
        list)`]) THEN
    MP_TAC(SPECL [`X:simplicial_set`; `Y:simplicial_set`;
      `list_length (beta:int list) - &1`; `&t:int`;
      `b1:abstract_simplex`; `b2:abstract_simplex`]
      PRODUCT_SIMPLEX_COMMON_REPEAT) THEN
    ASM_SIMP_TAC[];
    MP_TAC(SPECL [`X:simplicial_set`; `p:int`; `u:abstract_simplex`;
      `alpha:int list`; `t:num`] ACTION_REPEATS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[tensor_pair_frag; ABSTRACT_FRAG_DEGENERATE_ONCE;
      TENSOR_FRAG_CLAUSES];
    MP_TAC(SPECL [`Y:simplicial_set`; `q:int`; `v:abstract_simplex`;
      `beta:int list`; `t:num`] ACTION_REPEATS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[tensor_pair_frag; ABSTRACT_FRAG_DEGENERATE_ONCE;
      TENSOR_FRAG_CLAUSES]]);;

(* the generators of C(X x Y) and of C(X) (x) C(Y) as pairs *)
let GENERATORS_AS_PAIRS = prove
 (`(!X Y n a b.
      valid_simplicial_set X /\ valid_simplicial_set Y /\
      simplicial_member (product_set X Y) n (Crpr a b)
      ==> frag_of (Gmsm (Crpr a b)) = pair_frag a b) /\
   (!p q x y.
      frag_of (Tnpr (Deg p (Gmsm x)) (Deg q (Gmsm y))) =
      tensor_pair_frag p q (abstract_simplex x) (abstract_simplex y))`,
  CONJ_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[PRODUCT_SET_PARTS; injectivity "simplex"] THEN
    STRIP_TAC THEN
      ASM_SIMP_TAC[pair_frag; PRODUCT_SIMPLEX_DISJOINT] THEN
    REWRITE_TAC[abstract_frag; degeneracy_is_identity];
    REWRITE_TAC[tensor_pair_frag; abstract_simplex; abstract_frag;
      degeneracy_is_identity; TENSOR_FRAG_CLAUSES]]);;

(* ------------------------------------------------------------------------- *)
(* Lemma "Evaluating composites".                                            *)
(* ------------------------------------------------------------------------- *)

(* the terms of theta are pairs of monotone lists into [p] and [q] *)
let operator_into = new_definition
  `operator_into p q (theta:(int list#int list)frag) <=>
     !alpha beta. (alpha,beta) IN frag_support theta
                  ==> monotone_list p alpha /\ monotone_list q beta`;;

(* (a) the evaluation of theta . Phi *)
let EVAL_OPERATOR_THEN = prove
 (`!X Y p q theta phi u v.
     valid_simplicial_set X /\ valid_simplicial_set Y /\
     abstract_member X p u /\ abstract_member Y q v /\
     operator_into p q theta /\ operator_fits theta phi
     ==> product_eval X Y p q (operator_then theta phi) u v =
         frag_extend (\(alpha,beta).
             product_eval X Y (list_length alpha - &1)
               (list_length beta - &1)
               (phi (list_length alpha - &1) (list_length beta - &1))
               (abstract_action X p u alpha)
               (abstract_action Y q v beta))
           theta /\
         tensor_eval X Y p q (operator_then theta phi) u v =
         frag_extend (\(alpha,beta).
             tensor_eval X Y (list_length alpha - &1)
               (list_length beta - &1)
               (phi (list_length alpha - &1) (list_length beta - &1))
               (abstract_action X p u alpha)
               (abstract_action Y q v beta))
           theta`,
  REPEAT GEN_TAC THEN REWRITE_TAC[operator_into; operator_fits] THEN
  STRIP_TAC THEN
  REWRITE_TAC[product_eval; tensor_eval; operator_then;
    FRAG_EXTEND_FRAG_EXTEND] THEN
  CONJ_TAC THEN MATCH_MP_TAC FRAG_EXTEND_EQ THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`alpha:int list`; `beta:int list`] THEN
  DISCH_TAC THEN REWRITE_TAC[FRAG_EXTEND_FRAG_EXTEND;
    FRAG_EXTEND_OF] THEN
  MATCH_MP_TAC FRAG_EXTEND_EQ THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`phi1:int list`; `phi2:int list`] THEN
  DISCH_TAC THEN
  (SUBGOAL_THEN `monotone_list p alpha /\ monotone_list q beta /\
                 monotone_list (list_length alpha - &1) phi1 /\
                 monotone_list (list_length beta - &1) phi2`
     STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC]) THEN
  ASM_SIMP_TAC[ACTION_COMPOSE; FRAG_EXTEND_OF] THEN
  REWRITE_TAC[compose_monotone; list_length; LENGTH_MAP]);;

(* an operator of a type (m1, m2) -> (n1, n2) has its terms into [n1]
   and [n2] *)
let OPERATOR_TYPE_INTO = prove
 (`!m1 m2 n1 n2 theta.
     operator_type m1 m2 n1 n2 theta ==> operator_into n1 n2 theta`,
  REWRITE_TAC[operator_type; operator_into] THEN MESON_TAC[]);;

(* (b) a linear map (a frag_extend, such as map_frag or a differential)
   that evaluates Phi on pairs, applied to the evaluation of theta,
   evaluates theta . Phi; for the four kinds of input and output *)
let EVAL_MAP_THEN = prove
 (`(!X Y f phi m p q theta u v.
      valid_simplicial_set X /\ valid_simplicial_set Y /\
      abstract_member X p u /\ abstract_member Y q v /\
      operator_type m m p q theta /\ operator_fits theta phi /\
      (!u' v'. abstract_member X m u' /\ abstract_member Y m v'
               ==> frag_extend f (pair_frag u' v') =
                   product_eval X Y m m (phi m m) u' v')
      ==> frag_extend f (product_eval X Y p q theta u v) =
          product_eval X Y p q (operator_then theta phi) u v) /\
   (!X Y f phi m p q theta u v.
      valid_simplicial_set X /\ valid_simplicial_set Y /\
      abstract_member X p u /\ abstract_member Y q v /\
      operator_type m m p q theta /\ operator_fits theta phi /\
      (!u' v'. abstract_member X m u' /\ abstract_member Y m v'
               ==> frag_extend f (pair_frag u' v') =
                   tensor_eval X Y m m (phi m m) u' v')
      ==> frag_extend f (product_eval X Y p q theta u v) =
          tensor_eval X Y p q (operator_then theta phi) u v) /\
   (!X Y f phi n p q theta u v.
      valid_simplicial_set X /\ valid_simplicial_set Y /\
      abstract_member X p u /\ abstract_member Y q v /\
      operator_into p q theta /\ operator_fits theta phi /\
      (!alpha beta. (alpha,beta) IN frag_support theta
                    ==> (list_length alpha - &1) +
                        (list_length beta - &1) = n) /\
      (!p' q' u' v'. &0 <= p' /\ &0 <= q' /\ p' + q' = n /\
                     abstract_member X p' u' /\ abstract_member Y q' v'
                     ==> frag_extend f (tensor_pair_frag p' q' u' v') =
                         product_eval X Y p' q' (phi p' q') u' v')
      ==> frag_extend f (tensor_eval X Y p q theta u v) =
          product_eval X Y p q (operator_then theta phi) u v) /\
   (!X Y f phi n p q theta u v.
      valid_simplicial_set X /\ valid_simplicial_set Y /\
      abstract_member X p u /\ abstract_member Y q v /\
      operator_into p q theta /\ operator_fits theta phi /\
      (!alpha beta. (alpha,beta) IN frag_support theta
                    ==> (list_length alpha - &1) +
                        (list_length beta - &1) = n) /\
      (!p' q' u' v'. &0 <= p' /\ &0 <= q' /\ p' + q' = n /\
                     abstract_member X p' u' /\ abstract_member Y q' v'
                     ==> frag_extend f (tensor_pair_frag p' q' u' v') =
                         tensor_eval X Y p' q' (phi p' q') u' v')
      ==> frag_extend f (tensor_eval X Y p q theta u v) =
          tensor_eval X Y p q (operator_then theta phi) u v)`,
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  (SUBGOAL_THEN `operator_into p q theta` ASSUME_TAC THENL
    [ASM_MESON_TAC[OPERATOR_TYPE_INTO]; ALL_TAC]) THEN
  MP_TAC(SPECL [`X:simplicial_set`; `Y:simplicial_set`; `p:int`;
    `q:int`; `theta:(int list#int list)frag`;
    `phi:int->int->(int list#int list)frag`; `u:abstract_simplex`;
    `v:abstract_simplex`] EVAL_OPERATOR_THEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[product_eval; tensor_eval; FRAG_EXTEND_FRAG_EXTEND] THEN
  MATCH_MP_TAC FRAG_EXTEND_EQ THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`alpha:int list`; `beta:int list`] THEN
  DISCH_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[operator_type; operator_into]) THEN
  (SUBGOAL_THEN `monotone_list p alpha /\ monotone_list q beta`
     STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC]) THEN
  MP_TAC(SPECL [`X:simplicial_set`; `p:int`; `u:abstract_simplex`;
    `alpha:int list`] ACTION_MEMBER) THEN
  MP_TAC(SPECL [`Y:simplicial_set`; `q:int`; `v:abstract_simplex`;
    `beta:int list`] ACTION_MEMBER) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  REWRITE_TAC[GSYM product_eval; GSYM tensor_eval] THENL
   [SUBGOAL_THEN `list_length (alpha:int list) - &1 = m /\
                  list_length (beta:int list) - &1 = m`
      STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[INT_ARITH `a = m + &1 ==> a - &1 = m`];
       ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_MESON_TAC[];
    SUBGOAL_THEN `list_length (alpha:int list) - &1 = m /\
                  list_length (beta:int list) - &1 = m`
      STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[INT_ARITH `a = m + &1 ==> a - &1 = m`];
       ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_MESON_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
    ASM_MESON_TAC[MONOTONE_LIST_NONEMPTY;
      INT_ARITH `&1 <= a ==> &0 <= a - &1`];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
    ASM_MESON_TAC[MONOTONE_LIST_NONEMPTY;
      INT_ARITH `&1 <= a ==> &0 <= a - &1`]]);;

(* sums of frags over a list: congruence *)
let ITLIST_FRAG_SUM_EQ = prove
 (`!(g:A->B frag) h l.
     (!i. MEM i l ==> g i = h i)
     ==> ITLIST (\i c. frag_add (g i) c) l frag_0 =
         ITLIST (\i c. frag_add (h i) c) l frag_0`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ITLIST; MEM] THEN ASM_MESON_TAC[]);;

(* a sum of zeros is zero *)
let ITLIST_FRAG_SUM_ZERO = prove
 (`!(g:A->B frag) l.
     (!i. MEM i l ==> g i = frag_0)
     ==> ITLIST (\i c. frag_add (g i) c) l frag_0 = frag_0`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ITLIST; MEM] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN CONV_TAC FRAG_MODULE);;

(* a linear extension of a sum over a list *)
let FRAG_EXTEND_ITLIST_SUM = prove
 (`!(f:B->C frag) (g:A->B frag) l.
     frag_extend f (ITLIST (\i c. frag_add (g i) c) l frag_0) =
     ITLIST (\i c. frag_add (frag_extend f (g i)) c) l frag_0`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[ITLIST; FRAG_EXTEND_0; FRAG_EXTEND_ADD]);;

(* a multiple of a sum over a list *)
let FRAG_CMUL_ITLIST_SUM = prove
 (`!k (g:A->B frag) l.
     frag_cmul k (ITLIST (\i c. frag_add (g i) c) l frag_0) =
     ITLIST (\i c. frag_add (frag_cmul k (g i)) c) l frag_0`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ITLIST] THENL
   [CONV_TAC FRAG_MODULE;
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN CONV_TAC FRAG_MODULE]);;

(* the support of a sum over a list *)
let FRAG_SUPPORT_ITLIST_SUM = prove
 (`!(g:A->B frag) l x.
     x IN frag_support (ITLIST (\i c. frag_add (g i) c) l frag_0)
     ==> ?i. MEM i l /\ x IN frag_support (g i)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ITLIST; MEM; FRAG_SUPPORT_0; NOT_IN_EMPTY] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`(g:A->B frag) h`;
    `ITLIST (\i c. frag_add ((g:A->B frag) i) c) t frag_0`]
    FRAG_SUPPORT_ADD) THEN
  ASM SET_TAC[]);;

(* the tensor of a sum over a list with a chain *)
let TENSOR_FRAG_ITLIST_SUM = prove
 (`!p q (g:A->generator frag) l v.
     tensor_frag p q (ITLIST (\i c. frag_add (g i) c) l frag_0) v =
     ITLIST (\i c. frag_add (tensor_frag p q (g i) v) c) l frag_0`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[ITLIST; TENSOR_FRAG_CLAUSES]);;

(* the elements of [1, ..., m] *)
let MEM_LIST_INIT_SHIFT = prove
 (`!m x. MEM x (list_init m (\i. i + &1)) <=> &1 <= x /\ x <= m`,
  REWRITE_TAC[LIST_INIT_PROPERTIES] THEN REPEAT GEN_TAC THEN
  EQ_TAC THENL [STRIP_TAC THEN ASM_ARITH_TAC; STRIP_TAC] THEN
  EXISTS_TAC `x - &1` THEN ASM_ARITH_TAC);;

(* [0, ..., m] is 0 followed by [1, ..., m] *)
let LIST_INIT_ID_CONS = prove
 (`!m. &0 <= m
       ==> list_init (m + &1) (\p. p) =
           CONS (&0) (list_init m (\i. i + &1))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[list_init] THEN
  ASM_SIMP_TAC[INT_ARITH `&0 <= m ==> ~(m + &1 < &0) /\ ~(m < &0)`] THEN
  FIRST_X_ASSUM(CHOOSE_THEN SUBST1_TAC o
    GEN_REWRITE_RULE I [GSYM INT_OF_NUM_EXISTS]) THEN
  REWRITE_TAC[INT_OF_NUM_ADD; NUM_OF_INT_OF_NUM; GSYM ADD1;
    LIST_INIT_NUM_CONS]);;

(* the elements of list_init *)
let EL_LIST_INIT = prove
 (`!m (f:int->A) i. &i < m ==> EL i (list_init m f) = f (&i)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`m:int`; `f:int->A`] LIST_INIT_PROPERTIES) THEN
  DISCH_THEN(MP_TAC o SPEC `&i:int` o CONJUNCT1 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[INT_POS; list_nth; NUM_OF_INT_OF_NUM]);;

(* the length of list_init as a number *)
let LENGTH_LIST_INIT = prove
 (`!m (f:int->A). &0 <= m ==> &(LENGTH (list_init m f)) = m`,
  MESON_TAC[LIST_INIT_PROPERTIES; list_length]);;

(* a list_init of a monotone function with values in [0, n] *)
let MONOTONE_LIST_INIT_RANGE = prove
 (`!n m f.
     &1 <= m /\ (!i. &0 <= i /\ i < m ==> &0 <= f i /\ f i <= n) /\
     (!i. &0 <= i /\ i + &1 < m ==> f i <= f (i + &1))
     ==> monotone_list n (list_init m f) /\
         list_length (list_init m f) = m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&(LENGTH (list_init m (f:int->int))) = m` ASSUME_TAC
  THENL [ASM_MESON_TAC[LENGTH_LIST_INIT; INT_ARITH
    `&1 <= m ==> &0 <= m`]; ALL_TAC] THEN
  ASM_REWRITE_TAC[list_length; monotone_list; GSYM ALL_MEM] THEN
  REPEAT CONJ_TAC THENL
   [ONCE_REWRITE_TAC[GSYM LENGTH_EQ_NIL] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN ASM_ARITH_TAC;
    REWRITE_TAC[LIST_INIT_PROPERTIES] THEN ASM_MESON_TAC[];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `&i < m /\ &(SUC i) < m` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `SUC i < LENGTH (list_init m (f:int->int))` THEN
      REWRITE_TAC[GSYM INT_OF_NUM_LT; GSYM INT_OF_NUM_SUC] THEN
      ASM_ARITH_TAC;
      ASM_SIMP_TAC[EL_LIST_INIT] THEN
      REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN
      REWRITE_TAC[INT_POS] THEN
      ASM_MESON_TAC[INT_OF_NUM_SUC]]]);;

(* a monotone list into [n] is one into every larger [n'] *)
let MONOTONE_LIST_MONO = prove
 (`!n n' mu. monotone_list n mu /\ n <= n' ==> monotone_list n' mu`,
  REWRITE_TAC[monotone_list; GSYM ALL_MEM] THEN
    MESON_TAC[INT_LE_TRANS]);;

(* the face map delta_i : [n - 1] -> [n] is a monotone list of length n,
   for n >= 1 (part of FACE_MONOTONE_FACTS) *)
let FACE_MONOTONE_RANGE = prove
 (`!n i. &1 <= n /\ &0 <= i /\ i <= n
         ==> monotone_list n (face_monotone n i) /\
             list_length (face_monotone n i) = n`,
  MESON_TAC[FACE_MONOTONE_FACTS]);;

(* the identity of [r], as a monotone list into [n] for r <= n *)
let IDENTITY_MONOTONE_FACTS = prove
 (`!n r. &0 <= r /\ r <= n
         ==> monotone_list n (identity_monotone r) /\
             list_length (identity_monotone r) = r + &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[identity_monotone] THEN
  MATCH_MP_TAC MONOTONE_LIST_INIT_RANGE THEN ASM_ARITH_TAC);;

(* the degeneracy map sigma_j : [r + 1] -> [r], as a monotone list into
   [n] for r <= n (as DEGENERACY_MONOTONE_LIST of monotone.ml) *)
let DEGENERACY_MONOTONE_FACTS = prove
 (`!n r j. &0 <= j /\ j <= r /\ r <= n
           ==> monotone_list n (degeneracy_monotone r j) /\
               list_length (degeneracy_monotone r j) = r + &2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[degeneracy_monotone] THEN
  MATCH_MP_TAC MONOTONE_LIST_INIT_RANGE THEN
  REPEAT CONJ_TAC THEN TRY ASM_ARITH_TAC THEN
  REPEAT GEN_TAC THEN REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC);;

(* the terms of a sum of multiples of single terms over a list *)
let FRAG_SUPPORT_ITLIST_TERMS = prove
 (`(!(k:A->int) (t:A->B) l x.
      x IN frag_support
             (ITLIST (\i c. frag_add (frag_cmul (k i)
               (frag_of (t i))) c)
                l frag_0) ==> ?i. MEM i l /\ x = t i) /\
   (!(t:A->B) l x.
      x IN frag_support
             (ITLIST (\i c. frag_add (frag_of (t i)) c) l frag_0)
      ==> ?i. MEM i l /\ x = t i)`,
  CONJ_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP FRAG_SUPPORT_ITLIST_SUM) THEN
  MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
  REWRITE_TAC[FRAG_SUPPORT_OF] THEN TRY(SET_TAC[]) THEN
  MP_TAC(ISPECL [`(k:A->int) i`; `frag_of ((t:A->B) i)`]
    FRAG_SUPPORT_CMUL) THEN
  REWRITE_TAC[FRAG_SUPPORT_OF] THEN SET_TAC[]);;

(* the back (n - r)-face [r, ..., n] is a monotone list into [n] *)
let BACK_FACE_MONOTONE = prove
 (`!n r. &0 <= r /\ r <= n
         ==> monotone_list n (list_init ((n - r) + &1) (\k. r + k)) /\
             list_length (list_init ((n - r) + &1) (\k. r + k)) =
             (n - r) + &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC MONOTONE_LIST_INIT_RANGE THEN
  ASM_ARITH_TAC);;

(* the terms of AW_n: the front r-faces and the back (n - r)-faces *)
let AW_OPERATOR_TERMS = prove
 (`!n alpha beta.
     (alpha,beta) IN frag_support (aw_operator n)
     ==> ?r. &0 <= r /\ r <= n /\ alpha = identity_monotone r /\
             beta = list_init ((n - r) + &1) (\k. r + k)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[aw_operator] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (CONJUNCT2
    FRAG_SUPPORT_ITLIST_TERMS)) THEN
  REWRITE_TAC[MEM_LIST_INIT_ID; PAIR_EQ] THEN
  MESON_TAC[INT_ARITH `r < n + &1 ==> r <= n`]);;

(* AW_n has its terms into [n] and [n], with dimensions adding up to n *)
let AW_OPERATOR_INTO = prove
 (`!n. operator_into n n (aw_operator n) /\
       !alpha beta. (alpha,beta) IN frag_support (aw_operator n)
                    ==> (list_length alpha - &1) +
                        (list_length beta - &1) = n`,
  REWRITE_TAC[operator_into; GSYM FORALL_AND_THM;
    TAUT `(a ==> b) /\ (a ==> c) <=> a ==> b /\ c`] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `r:int` STRIP_ASSUME_TAC o
    MATCH_MP AW_OPERATOR_TERMS) THEN
  MP_TAC(SPECL [`n:int`; `r:int`] IDENTITY_MONOTONE_FACTS) THEN
  MP_TAC(SPECL [`n:int`; `r:int`] BACK_FACE_MONOTONE) THEN
  ASM_SIMP_TAC[] THEN INT_ARITH_TAC);;

(* T_(p,q) has its terms into [p] and [q], with dimensions adding up to
   p + q - 1 *)
let TENSOR_BOUNDARY_INTO = prove
 (`!p q. &0 <= p /\ &0 <= q
         ==> operator_into p q (tensor_boundary_operator p q) /\
             !alpha beta.
               (alpha,
                 beta) IN frag_support (tensor_boundary_operator p q)
               ==> (list_length alpha - &1) + (list_length beta - &1) =
                   (p + q) - &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[operator_into; GSYM FORALL_AND_THM;
    TAUT `(a ==> b) /\ (a ==> c) <=> a ==> b /\ c`] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[tensor_boundary_operator] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[SUBSET]
    FRAG_SUPPORT_ADD)) THEN
  REWRITE_TAC[IN_UNION] THEN STRIP_TAC THEN
  POP_ASSUM MP_TAC THEN COND_CASES_TAC THEN
  REWRITE_TAC[FRAG_SUPPORT_0; NOT_IN_EMPTY] THENL
   [DISCH_THEN(MP_TAC o MATCH_MP (CONJUNCT1
     FRAG_SUPPORT_ITLIST_TERMS)) THEN
    REWRITE_TAC[MEM_LIST_INIT_ID; PAIR_EQ] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`p:int`; `i:int`] FACE_MONOTONE_RANGE) THEN
    MP_TAC(SPECL [`q:int`; `q:int`] IDENTITY_MONOTONE_FACTS) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ASM_SIMP_TAC[]] THEN INT_ARITH_TAC;
    DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[SUBSET]
      FRAG_SUPPORT_CMUL)) THEN
    DISCH_THEN(MP_TAC o MATCH_MP (CONJUNCT1
      FRAG_SUPPORT_ITLIST_TERMS)) THEN
    REWRITE_TAC[MEM_LIST_INIT_ID; PAIR_EQ] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`q:int`; `j:int`] FACE_MONOTONE_RANGE) THEN
    MP_TAC(SPECL [`p:int`; `p:int`] IDENTITY_MONOTONE_FACTS) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ASM_SIMP_TAC[]] THEN
      INT_ARITH_TAC]);;

(* E_(p,q) has type (p + q, p + q) -> (p, q) *)
let SHUFFLE_FAMILY_OPERATOR_TYPE = prove
 (`!p q. operator_type (p + q) (p + q) p q (shuffle_family p q)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[operator_type; shuffle_family] THEN
  ASM_CASES_TAC `p < &0 \/ q < &0` THENL
   [ONCE_REWRITE_TAC[shuffle_operator] THEN
    ASM_REWRITE_TAC[operator_frag; FRAG_SUPPORT_0; NOT_IN_EMPTY];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_TAC `c:int` o MATCH_MP (last (CONJUNCTS
    OPERATOR_FRAG_LISTS))) THEN
  MP_TAC(SPECL [`p:int`; `q:int`; `c:int`; `alpha:int list`;
    `beta:int list`] SHUFFLE_OPERATOR_TERMS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SIMP_TAC[shuffle_pair]);;

(* the families P, AW and h fit every operator of a type (m, m) -> _ *)
let FITS_PRODUCT_FAMILIES = prove
 (`!m n1 n2 theta.
     operator_type m m n1 n2 theta
     ==> operator_fits theta (\p q. product_boundary_operator p) /\
         operator_fits theta (\p q. aw_operator p) /\
         operator_fits theta (\p q. shih_recursion p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[operator_type; operator_fits] THEN
  DISCH_TAC THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`alpha:int list`; `beta:int list`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[INT_ARITH `(m + &1) - &1 = m`] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `list_length (alpha:int list) =
    m + &1`; INT_ARITH `(m + &1) - &1 = m`]) THENL
   [MP_TAC(SPEC `m:int` PRODUCT_BOUNDARY_TYPE) THEN
    REWRITE_TAC[operator_type] THEN ASM_MESON_TAC[];
    MP_TAC(SPEC `m:int` AW_OPERATOR_INTO) THEN
    REWRITE_TAC[operator_into] THEN ASM_MESON_TAC[];
    MP_TAC(SPEC `m:int` SHIH_RECURSION_TYPE) THEN
    REWRITE_TAC[operator_type] THEN ASM_MESON_TAC[]]);;

(* the families E and T fit every operator whose terms are monotone *)
let FITS_TENSOR_FAMILIES = prove
 (`!p q theta.
     operator_into p q theta
     ==> operator_fits theta shuffle_family /\
         operator_fits theta tensor_boundary_operator`,
  REPEAT GEN_TAC THEN REWRITE_TAC[operator_into; operator_fits] THEN
  DISCH_TAC THEN CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`alpha:int list`; `beta:int list`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN (MP_TAC o MATCH_MP
    MONOTONE_LIST_NONEMPTY))
  THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THENL
   [MP_TAC(SPECL [`list_length (alpha:int list) - &1`;
      `list_length (beta:int list) - &1`]
        SHUFFLE_FAMILY_OPERATOR_TYPE) THEN
    REWRITE_TAC[operator_type] THEN ASM_MESON_TAC[];
    MP_TAC(SPECL [`list_length (alpha:int list) - &1`;
      `list_length (beta:int list) - &1`] TENSOR_BOUNDARY_INTO) THEN
    REWRITE_TAC[operator_into] THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ASM_MESON_TAC[]]]);;

(* a composite with a list_init *)
let COMPOSE_WITH_LIST_INIT = prove
 (`!mu m f. compose_monotone mu (list_init m f) =
            list_init m (\i. list_nth mu (f i))`,
  REWRITE_TAC[compose_monotone; MAP_LIST_INIT]);;

(* the values of the face map delta_i *)
let LIST_NTH_FACE_MONOTONE = prove
 (`!n i k. &0 <= k /\ k < n
           ==> list_nth (face_monotone n i) k = if k < i then k
             else k + &1`,
  SIMP_TAC[face_monotone; LIST_INIT_PROPERTIES]);;

(* an abstract member has a nonnegative dimension *)
let ABSTRACT_MEMBER_DIMENSION = prove
 (`!X n a. valid_simplicial_set X /\ abstract_member X n a ==> &0 <= n`,
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(SPEC `a:abstract_simplex` ABSM_CASES) THEN
  REWRITE_TAC[ABSTRACT_MEMBER_ABSM; VALID_SIMPLICIAL_SET_ALT] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP (ASSUME
    `!n x. simplicial_member X n x ==> &0 <= n`)) THEN
  MP_TAC(SPEC `d:degeneracy` DEGENERACY_LENGTH_NONNEG) THEN
  INT_ARITH_TAC);;

(* the face d_i of an abstract member is the action of delta_i, and an
   abstract member *)
let ABSTRACT_FACE_ACTION = prove
 (`!X n a i.
     valid_simplicial_set X /\ abstract_member X n a /\
     &1 <= n /\ &0 <= i /\ i <= n
     ==> abstract_face X i n a = abstract_action X n a
       (face_monotone n i) /\
         abstract_member X (n - &1) (abstract_face X i n a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`n:int`; `i:int`] FACE_MONOTONE_RANGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `a:abstract_simplex`;
    `face_monotone n i`] ACTION_MEMBER) THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `a:abstract_simplex`]
    ACTION_ELEMENTARY) THEN
  ASM_SIMP_TAC[]);;

(* well-founded induction on the nonnegative integers *)
let INT_NONNEG_WF_INDUCT = prove
 (`!P. (!n. &0 <= n /\ (!m. &0 <= m /\ m < n ==> P m) ==> P n)
       ==> !n. &0 <= n ==> P n`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `!k. P (&k:int)` (fun th ->
    MESON_TAC[th; INT_OF_NUM_EXISTS]) THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `k:num` THEN
  DISCH_THEN(LABEL_TAC "ih") THEN
  FIRST_ASSUM(MATCH_MP_TAC o SPEC `&k:int`) THEN
    REWRITE_TAC[INT_POS] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `j:num` SUBST_ALL_TAC o
    GEN_REWRITE_RULE I [GSYM INT_OF_NUM_EXISTS]) THEN
  REMOVE_THEN "ih" MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[GSYM INT_OF_NUM_LT]);;

(* the element at a positive position of a CONS *)
let LIST_NTH_CONS_POS = prove
 (`!(h:A) t k. &1 <= k ==> list_nth (CONS h t) k = list_nth t (k - &1)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[list_nth] THEN
  SUBGOAL_THEN `num_of_int k = SUC (num_of_int (k - &1))` SUBST1_TAC
  THENL [REWRITE_TAC[GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_SUC] THEN
    ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_ARITH `&1 <= k ==> &0 <= k`;
      INT_ARITH `&1 <= k ==> &0 <= k - &1`] THEN INT_ARITH_TAC;
    REWRITE_TAC[EL; TL]]);;

(* element n - r of front_faces X n a is the front r-face a . [0..r] *)
let FRONT_FACES_ACTION = prove
 (`!X n a r.
     valid_simplicial_set X /\ abstract_member X n a /\
     &0 <= r /\ r <= n
     ==> list_nth (front_faces X n a) (n - r) =
         abstract_action X n a (identity_monotone r)`,
  GEN_TAC THEN
  SUBGOAL_THEN `!n. &0 <= n ==> !a r.
     valid_simplicial_set X /\ abstract_member X n a /\
     &0 <= r /\ r <= n
     ==> list_nth (front_faces X n a) (n - r) =
         abstract_action X n a (identity_monotone r)`
    (fun th -> MESON_TAC[th; INT_LE_TRANS]) THEN
  MATCH_MP_TAC INT_NONNEG_WF_INDUCT THEN X_GEN_TAC `n:int` THEN
  STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ONCE_REWRITE_TAC[front_faces] THEN
  ASM_CASES_TAC `r:int = n` THENL
   [ASM_REWRITE_TAC[INT_SUB_REFL; list_nth; NUM_OF_INT_OF_NUM] THEN
    COND_CASES_TAC THEN REWRITE_TAC[EL; HD] THEN
    ASM_MESON_TAC[ACTION_ELEMENTARY];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(n <= &0) /\ &1 <= n - r` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ASM_SIMP_TAC[LIST_NTH_CONS_POS]] THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `a:abstract_simplex`;
    `n:int`] ABSTRACT_FACE_ACTION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; STRIP_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n - &1`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`abstract_face X n n a`; `r:int`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[INT_ARITH `(n - &1) - r = n - r - &1`] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`n:int`; `n:int`] FACE_MONOTONE_RANGE) THEN
  MP_TAC(SPECL [`n - &1`; `r:int`] IDENTITY_MONOTONE_FACTS) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `a:abstract_simplex`;
    `face_monotone n n`; `identity_monotone r`] ACTION_COMPOSE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[identity_monotone; COMPOSE_WITH_LIST_INIT] THEN
  MATCH_MP_TAC LIST_INIT_EQ THEN X_GEN_TAC `i:int` THEN STRIP_TAC THEN
  SUBGOAL_THEN `i < n` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[LIST_NTH_FACE_MONOTONE]);;

(* element p of back_faces Y n b is the back (n - p)-face b . [p..n] *)
let BACK_FACES_ACTION = prove
 (`!Y n b p.
     valid_simplicial_set Y /\ abstract_member Y n b /\
     &0 <= p /\ p <= n
     ==> list_nth (back_faces Y n b) p =
         abstract_action Y n b (list_init ((n - p) + &1) (\k. p + k))`,
  GEN_TAC THEN
  SUBGOAL_THEN `!n. &0 <= n ==> !b p.
     valid_simplicial_set Y /\ abstract_member Y n b /\
     &0 <= p /\ p <= n
     ==> list_nth (back_faces Y n b) p =
         abstract_action Y n b (list_init ((n - p) + &1) (\k. p + k))`
    (fun th -> MESON_TAC[th; INT_LE_TRANS]) THEN
  MATCH_MP_TAC INT_NONNEG_WF_INDUCT THEN X_GEN_TAC `n:int` THEN
  STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ONCE_REWRITE_TAC[back_faces] THEN
  ASM_CASES_TAC `p = &0` THENL
   [ASM_REWRITE_TAC[list_nth; NUM_OF_INT_OF_NUM; INT_ADD_LID;
      INT_SUB_RZERO; GSYM identity_monotone] THEN
    COND_CASES_TAC THEN REWRITE_TAC[EL; HD] THEN
    ASM_MESON_TAC[ACTION_ELEMENTARY];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(n <= &0) /\ &1 <= p` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ASM_SIMP_TAC[LIST_NTH_CONS_POS]] THEN
  MP_TAC(SPECL [`Y:simplicial_set`; `n:int`; `b:abstract_simplex`;
    `&0:int`] ABSTRACT_FACE_ACTION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; STRIP_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n - &1`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`abstract_face Y (&0) n b`; `p - &1`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[INT_ARITH `(n - &1) - (p - &1) = n - p`] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`n:int`; `&0:int`] FACE_MONOTONE_RANGE) THEN
  MP_TAC(SPECL [`n - &1`; `p - &1`] BACK_FACE_MONOTONE) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_ARITH
    `(n - &1) - (p - &1) = n - p`]) THEN
  MP_TAC(SPECL [`Y:simplicial_set`; `n:int`; `b:abstract_simplex`;
    `face_monotone n (&0)`; `list_init ((n - p) + &1) (\k.
      (p - &1) + k)`]
    ACTION_COMPOSE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[COMPOSE_WITH_LIST_INIT] THEN
  MATCH_MP_TAC LIST_INIT_EQ THEN X_GEN_TAC `i:int` THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= (p - &1) + i /\ (p - &1) + i < n` ASSUME_TAC
  THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[LIST_NTH_FACE_MONOTONE] THEN ASM_ARITH_TAC);;

(* element j of iterated_faces Y i n m b is d_i^j b, the action of
   [0, ..., i - 1, i + j, ..., n] *)
let ITERATED_FACES_ACTION = prove
 (`!Y i n m b j.
     valid_simplicial_set Y /\ abstract_member Y n b /\
     &0 <= i /\ &0 <= j /\ j <= m /\ i + m <= n
     ==> list_nth (iterated_faces Y i n m b) j =
         abstract_action Y n b
           (list_init ((n + &1) - j) (\t. if t < i then t else t + j))`,
  GEN_TAC THEN GEN_TAC THEN
  SUBGOAL_THEN `!j. &0 <= j ==> !n m b.
     valid_simplicial_set Y /\ abstract_member Y n b /\
     &0 <= i /\ j <= m /\ i + m <= n
     ==> list_nth (iterated_faces Y i n m b) j =
         abstract_action Y n b
           (list_init ((n + &1) - j) (\t. if t < i then t else t + j))`
    (fun th -> MESON_TAC[th]) THEN
  MATCH_MP_TAC INT_NONNEG_WF_INDUCT THEN X_GEN_TAC `j:int` THEN
  STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ONCE_REWRITE_TAC[iterated_faces] THEN
  ASM_CASES_TAC `j = &0` THENL
   [ASM_REWRITE_TAC[list_nth; NUM_OF_INT_OF_NUM; INT_ADD_RID;
      INT_SUB_RZERO; COND_ID; GSYM identity_monotone] THEN
    COND_CASES_TAC THEN REWRITE_TAC[EL; HD] THEN
    ASM_MESON_TAC[ACTION_ELEMENTARY];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(m <= &0) /\ &1 <= j /\ &1 <= n /\ i <= n`
    STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ASM_SIMP_TAC[LIST_NTH_CONS_POS]] THEN
  MP_TAC(SPECL [`Y:simplicial_set`; `n:int`; `b:abstract_simplex`;
    `i:int`] ABSTRACT_FACE_ACTION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j - &1`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`n - &1`; `m - &1`;
    `abstract_face Y i n b`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[INT_ARITH `((n - &1) + &1) - (j - &1) = (n +
    &1) - j`] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`n:int`; `i:int`] FACE_MONOTONE_RANGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`n - &1`; `(n + &1) - j`;
    `\t. if t < i then t else t + (j - &1)`]
      MONOTONE_LIST_INIT_RANGE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY ASM_ARITH_TAC THEN
    REPEAT GEN_TAC THEN REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC;
    STRIP_TAC] THEN
  MP_TAC(SPECL [`Y:simplicial_set`; `n:int`; `b:abstract_simplex`;
    `face_monotone n i`;
    `list_init ((n + &1) - j) (\t. if t < i then t else t + (j - &1))`]
    ACTION_COMPOSE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[COMPOSE_WITH_LIST_INIT] THEN
  MATCH_MP_TAC LIST_INIT_EQ THEN X_GEN_TAC `t:int` THEN
    STRIP_TAC THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 <= (if t < i then t else t + (j - &1)) /\
                (if t < i then t else t + (j - &1)) < n`
    ASSUME_TAC THENL
   [COND_CASES_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[LIST_NTH_FACE_MONOTONE] THEN
  REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC);;

(* the first index of a valid degeneracy and the rest *)
let DEGENERACY_VALID_TAIL = prove
 (`!n j rest.
     degeneracy_valid n (Dgop (CONS j rest))
     ==> &0 <= j /\ j < n /\ degeneracy_valid (n - &1) (Dgop rest) /\
         degeneracy_length (Dgop rest) =
         degeneracy_length (Dgop (CONS j rest)) - &1`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[degeneracy_valid; degeneracy_length; list_length; LENGTH;
    NOT_CONS_NIL; HD; GSYM INT_OF_NUM_SUC;
      INT_ARITH `(a + &1) - &1 = a`]
  THEN STRUCT_CASES_TAC(ISPEC `rest:int list` list_CASES) THEN
  REWRITE_TAC[decreasing_nonnegative; NOT_CONS_NIL; HD] THENL
   [INT_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP DECREASING_NONNEGATIVE_CONS) THEN
  ASM_ARITH_TAC);;

(* a degeneracy valid in dimension m of an abstract member of dimension
   m - |d| is an abstract member of dimension m *)
let DEGENERATE_MEMBER = prove
 (`!X m d w.
     valid_simplicial_set X /\ &0 <= m /\ degeneracy_valid m d /\
     abstract_member X (m - degeneracy_length d) w
     ==> abstract_member X m (degenerate d w)`,
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(SPEC `d:degeneracy` DGOP_CASES) THEN STRIP_TAC THEN
  MP_TAC(SPECL [`m:int`; `l:int list`] DEGENERACY_SURJECTION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`X:simplicial_set`; `m - degeneracy_length (Dgop l)`;
    `w:abstract_simplex`] ACTION_ELEMENTARY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`m:int`; `Dgop l`] o last o CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(SPECL [`X:simplicial_set`; `m - degeneracy_length (Dgop l)`;
    `w:abstract_simplex`; `degeneracy_surjection m (Dgop l)`]
    ACTION_MEMBER) THEN
  ASM_REWRITE_TAC[degeneracy_length; INT_ARITH `(m + &1) - &1 = m`]);;

(* s_j of s_rest x, for a decreasing j :: rest *)
let DEGENERATE_ONCE_HEAD = prove
 (`!j rest x.
     decreasing_nonnegative (CONS j rest)
     ==> degenerate_once j (Absm (Dgop rest) x) =
         Absm (Dgop (CONS j rest)) x`,
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `rest:int list` list_CASES) THEN
  REWRITE_TAC[degenerate_once; insert_degeneracy; insert_index;
    decreasing_nonnegative] THEN
  SIMP_TAC[]);;

(* a degenerate abstract member of dimension n is s_j of an abstract
   member of dimension n - 1 *)
let DEGENERATE_SIMPLEX_ACTION = prove
 (`!X n u.
     valid_simplicial_set X /\ abstract_member X n u /\
     abstract_is_degenerate u
     ==> ?j u0. &0 <= j /\ j < n /\ abstract_member X (n - &1) u0 /\
                u = abstract_action X (n - &1) u0
                      (degeneracy_monotone (n - &1) j)`,
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(SPEC `u:abstract_simplex` ABSM_CASES) THEN
  STRUCT_CASES_TAC(SPEC `d:degeneracy` DGOP_CASES) THEN
  STRUCT_CASES_TAC(ISPEC `l:int list` list_CASES) THEN
  REWRITE_TAC[abstract_is_degenerate; degeneracy_is_identity;
    NOT_CONS_NIL] THEN
  REWRITE_TAC[ABSTRACT_MEMBER_ABSM] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP DEGENERACY_VALID_TAIL) THEN
  MAP_EVERY EXISTS_TAC [`h:int`; `Absm (Dgop t) y`] THEN
  ASM_REWRITE_TAC[ABSTRACT_MEMBER_ABSM;
    INT_ARITH `(n - &1) - (a - &1) = n - a`] THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n - &1`; `Absm (Dgop t) y`]
    ACTION_ELEMENTARY) THEN
  ASM_REWRITE_TAC[ABSTRACT_MEMBER_ABSM;
    INT_ARITH `(n - &1) - (a - &1) = n - a`] THEN
  DISCH_THEN(MP_TAC o SPEC `h:int` o CONJUNCT1 o CONJUNCT2 o
    CONJUNCT2) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC DEGENERATE_ONCE_HEAD THEN
  ASM_MESON_TAC[degeneracy_valid]);;

(* a pair of abstract members of dimension n with a common degeneracy is
   s_j of a pair of abstract members of dimension n - 1 *)
let DEGENERATE_PAIR_ACTION = prove
 (`!X Y n u v.
     valid_simplicial_set X /\ valid_simplicial_set Y /\
     abstract_member X n u /\ abstract_member Y n v /\
     abstract_is_degenerate (product_simplex u v)
     ==> ?j u0 v0. &0 <= j /\ j < n /\
                   abstract_member X (n - &1) u0 /\
                   abstract_member Y (n - &1) v0 /\
                   u = abstract_action X (n - &1) u0
                         (degeneracy_monotone (n - &1) j) /\
                   v = abstract_action Y (n - &1) v0
                         (degeneracy_monotone (n - &1) j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`X:simplicial_set`; `Y:simplicial_set`; `n:int`;
    `u:abstract_simplex`; `v:abstract_simplex`]
      PRODUCT_SIMPLEX_PARTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?h t. c = Dgop (CONS h t)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `abstract_is_degenerate (product_simplex u v)` THEN
    ASM_REWRITE_TAC[] THEN
    STRUCT_CASES_TAC(SPEC `c:degeneracy` DGOP_CASES) THEN
    STRUCT_CASES_TAC(ISPEC `l:int list` list_CASES) THEN
    REWRITE_TAC[abstract_is_degenerate; degeneracy_is_identity;
      NOT_CONS_NIL; injectivity "degeneracy"] THEN MESON_TAC[];
    FIRST_X_ASSUM SUBST_ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP DEGENERACY_VALID_TAIL) THEN
  MAP_EVERY EXISTS_TAC [`h:int`; `degenerate (Dgop t) u'`;
    `degenerate (Dgop t) v'`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 <= n - &1` ASSUME_TAC THENL [ASM_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(a /\ b) /\ (a /\ b ==> c /\ d)
                     ==> a /\ b /\ c /\ d`) THEN
  CONJ_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC DEGENERATE_MEMBER THEN
    ASM_REWRITE_TAC[INT_ARITH `(n - &1) - (a - &1) = n - a`];
    STRIP_TAC] THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n - &1`; `degenerate (Dgop t) u'`]
    ACTION_ELEMENTARY) THEN
  MP_TAC(SPECL [`Y:simplicial_set`; `n - &1`; `degenerate (Dgop t) v'`]
    ACTION_ELEMENTARY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `h:int` o CONJUNCT1 o CONJUNCT2 o
    CONJUNCT2) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `h:int` o CONJUNCT1 o CONJUNCT2 o
    CONJUNCT2) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  MAP_EVERY (fun t -> STRUCT_CASES_TAC(SPEC t ABSM_CASES))
    [`u':abstract_simplex`; `v':abstract_simplex`] THEN
  REWRITE_TAC[degenerate; degenerate_once; compose_degeneracies;
    ITLIST]);;

(* the terms of theta . Phi are composites of terms of theta and of the
   family member that follows them *)
let FRAG_SUPPORT_OPERATOR_THEN = prove
 (`!theta phi x.
     x IN frag_support (operator_then theta phi)
     ==> ?alpha beta phi1 phi2.
           (alpha,beta) IN frag_support theta /\
           (phi1,phi2) IN frag_support
             (phi (list_length alpha - &1) (list_length beta - &1)) /\
           x = (compose_monotone alpha phi1,
             compose_monotone beta phi2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[operator_then] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[SUBSET]
    FRAG_SUPPORT_FRAG_EXTEND)) THEN
  REWRITE_TAC[IN_UNIONS; IN_ELIM_THM; EXISTS_PAIR_THM] THEN
  STRIP_TAC THEN UNDISCH_TAC `(x:int list#int list) IN t` THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[SUBSET]
    FRAG_SUPPORT_FRAG_EXTEND)) THEN
  REWRITE_TAC[IN_UNIONS; IN_ELIM_THM; EXISTS_PAIR_THM] THEN
  STRIP_TAC THEN UNDISCH_TAC `(x:int list#int list) IN t'` THEN
  ASM_REWRITE_TAC[FRAG_SUPPORT_OF; IN_SING] THEN ASM_MESON_TAC[]);;

(* theta . Phi has its terms into [p] and [q] when theta has and Phi
   fits theta *)
let OPERATOR_INTO_THEN = prove
 (`!p q theta phi.
     operator_into p q theta /\ operator_fits theta phi
     ==> operator_into p q (operator_then theta phi)`,
  REWRITE_TAC[operator_into; operator_fits] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP FRAG_SUPPORT_OPERATOR_THEN) THEN
  REWRITE_TAC[PAIR_EQ] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONOTONE_LIST_COMPOSE THEN ASM_MESON_TAC[]);;

(* the length of a composite *)
let LIST_LENGTH_COMPOSE = prove
 (`!mu nu. list_length (compose_monotone mu nu) = list_length nu`,
  REWRITE_TAC[compose_monotone; list_length; LENGTH_MAP]);;

(* the type of theta . Phi *)
let OPERATOR_THEN_TYPE = prove
 (`!m1 m2 n1 n2 k1 k2 theta phi.
     operator_type m1 m2 n1 n2 theta /\
     operator_type k1 k2 m1 m2 (phi m1 m2)
     ==> operator_type k1 k2 n1 n2 (operator_then theta phi)`,
  REWRITE_TAC[operator_type] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "th") (LABEL_TAC "ph")) THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP FRAG_SUPPORT_OPERATOR_THEN) THEN
  REWRITE_TAC[PAIR_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:int list` (X_CHOOSE_THEN `b:int list`
    (X_CHOOSE_THEN `f1:int list` (X_CHOOSE_THEN `f2:int list`
      STRIP_ASSUME_TAC)))) THEN
  ASM_REWRITE_TAC[LIST_LENGTH_COMPOSE] THEN
  REMOVE_THEN "th" (MP_TAC o SPECL [`a:int list`; `b:int list`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `(f1,f2) IN frag_support
    ((phi:int->int->(int list#int list)frag)
       (list_length (a:int list) - &1) (list_length (b:int list) - &1))`
  THEN ASM_REWRITE_TAC[INT_ARITH `(m + &1) - &1 = m`] THEN
    DISCH_TAC THEN
  REMOVE_THEN "ph" (MP_TAC o SPECL [`f1:int list`; `f2:int list`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN MATCH_MP_TAC MONOTONE_LIST_COMPOSE THEN
  ASM_REWRITE_TAC[INT_ARITH `(m + &1) - &1 = m`]);;

(* an evaluation is zero when every term vanishes: D-degenerate terms
   of equal lengths in C(X x Y), tensor-degenerate ones in
   C(X) (x) C(Y) *)
let EVAL_ZERO_TERMS = prove
 (`(!X Y m p q theta u v.
      valid_simplicial_set X /\ valid_simplicial_set Y /\
      abstract_member X p u /\ abstract_member Y q v /\
      operator_type m m p q theta /\
      (!alpha beta. (alpha,beta) IN frag_support theta
                    ==> common_repeat alpha beta)
      ==> product_eval X Y p q theta u v = frag_0) /\
   (!X Y p q theta u v.
      valid_simplicial_set X /\ valid_simplicial_set Y /\
      abstract_member X p u /\ abstract_member Y q v /\
      operator_into p q theta /\
      (!alpha beta. (alpha,beta) IN frag_support theta
                    ==> tensor_degenerate alpha beta)
      ==> tensor_eval X Y p q theta u v = frag_0)`,
  REWRITE_TAC[operator_type; operator_into; product_eval;
    tensor_eval] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FRAG_EXTEND_EQ_0 THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[] THEN MP_TAC EVAL_DEGENERATE_TERMS THEN
  DISCH_THEN(fun th -> MATCH_MP_TAC(CONJUNCT1 th) ORELSE
                       MATCH_MP_TAC(CONJUNCT2 th)) THEN
  ASM_MESON_TAC[]);;

(* the evaluation of AW_n and of h_n on a pair with a common degeneracy
   is zero *)
let DEGENERATE_PAIR_EVAL = prove
 (`!X Y n u v.
     valid_simplicial_set X /\ valid_simplicial_set Y /\
     abstract_member X n u /\ abstract_member Y n v /\
     abstract_is_degenerate (product_simplex u v)
     ==> tensor_eval X Y n n (aw_operator n) u v = frag_0 /\
         product_eval X Y n n (shih_recursion n) u v = frag_0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`X:simplicial_set`; `Y:simplicial_set`; `n:int`;
    `u:abstract_simplex`; `v:abstract_simplex`]
      DEGENERATE_PAIR_ACTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:int` (X_CHOOSE_THEN `u0:abstract_simplex`
    (X_CHOOSE_THEN `v0:abstract_simplex` STRIP_ASSUME_TAC))) THEN
  MP_TAC(SPECL [`n - &1`; `n - &1`;
    `j:int`] DEGENERACY_MONOTONE_FACTS) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  ABBREV_TAC `s = degeneracy_monotone (n - &1) j` THEN
  SUBGOAL_THEN `operator_type n n (n - &1) (n - &1) (frag_of (s,s))`
    ASSUME_TAC THENL
   [ASM_REWRITE_TAC[operator_type; FRAG_SUPPORT_OF; IN_SING;
     PAIR_EQ] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP OPERATOR_TYPE_INTO) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP FITS_PRODUCT_FAMILIES) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`X:simplicial_set`; `Y:simplicial_set`; `n - &1`;
      `n - &1`; `frag_of (s:int list,
        s:int list)`; `\p q:int. aw_operator p`;
      `u0:abstract_simplex`; `v0:abstract_simplex`]
        EVAL_OPERATOR_THEN) THEN
    ASM_REWRITE_TAC[FRAG_EXTEND_OF;
      INT_ARITH `(n - &1 + &2) - &1 = n`] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
    MATCH_MP_TAC(CONJUNCT2 EVAL_ZERO_TERMS) THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[OPERATOR_INTO_THEN] THEN REPEAT STRIP_TAC THEN
    MP_TAC(el 5 (CONJUNCTS TERMS_THAT_VANISH)) THEN
    DISCH_THEN MATCH_MP_TAC THEN EXISTS_TAC `n:int` THEN
    EXISTS_TAC `j:int` THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL [`X:simplicial_set`; `Y:simplicial_set`; `n - &1`;
      `n - &1`; `frag_of (s:int list,s:int list)`;
      `\p q:int. shih_recursion p`;
      `u0:abstract_simplex`; `v0:abstract_simplex`]
        EVAL_OPERATOR_THEN) THEN
    ASM_REWRITE_TAC[FRAG_EXTEND_OF;
      INT_ARITH `(n - &1 + &2) - &1 = n`] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
    MATCH_MP_TAC(CONJUNCT1 EVAL_ZERO_TERMS) THEN
    EXISTS_TAC `n + &1` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC OPERATOR_THEN_TYPE THEN
      MAP_EVERY EXISTS_TAC [`n:int`; `n:int`] THEN
      ASM_REWRITE_TAC[SHIH_RECURSION_TYPE];
      REPEAT STRIP_TAC THEN
      MP_TAC(el 4 (CONJUNCTS TERMS_THAT_VANISH)) THEN
      DISCH_THEN MATCH_MP_TAC THEN EXISTS_TAC `n:int` THEN
      EXISTS_TAC `j:int` THEN ASM_REWRITE_TAC[]]]);;

(* a single term followed by a family: only the member at its sources
   matters *)
let OPERATOR_THEN_SINGLE = prove
 (`!alpha beta phi.
     operator_then (frag_of (alpha,beta)) phi =
     operator_then (frag_of (alpha,beta))
       (\a b. phi (list_length alpha - &1) (list_length beta - &1))`,
  REWRITE_TAC[operator_then; FRAG_EXTEND_OF]);;

(* the evaluation of E_(p,q) on a pair with a degenerate factor is
   zero *)
let DEGENERATE_TENSOR_EVAL = prove
 (`!X Y p q u v.
     valid_simplicial_set X /\ valid_simplicial_set Y /\
     abstract_member X p u /\ abstract_member Y q v /\
     (abstract_is_degenerate u \/ abstract_is_degenerate v)
     ==> product_eval X Y p q (shuffle_family p q) u v = frag_0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      MP_TAC)))) THEN
  SUBGOAL_THEN `&0 <= p /\ &0 <= q` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ABSTRACT_MEMBER_DIMENSION]; ALL_TAC] THEN
  STRIP_TAC THENL
   [MP_TAC(SPECL [`X:simplicial_set`; `p:int`; `u:abstract_simplex`]
      DEGENERATE_SIMPLEX_ACTION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:int` (X_CHOOSE_THEN
      `u0:abstract_simplex`
      STRIP_ASSUME_TAC)) THEN
    MP_TAC(SPECL [`p - &1`; `p - &1`; `j:int`]
      DEGENERACY_MONOTONE_FACTS) THEN
    MP_TAC(SPECL [`q:int`; `q:int`] IDENTITY_MONOTONE_FACTS) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
    SUBGOAL_THEN `operator_type p q (p - &1) q
      (frag_of (degeneracy_monotone (p - &1) j,identity_monotone q))`
      ASSUME_TAC THENL
     [ASM_REWRITE_TAC[operator_type; FRAG_SUPPORT_OF; IN_SING; PAIR_EQ]
      THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP OPERATOR_TYPE_INTO) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP FITS_TENSOR_FAMILIES) THEN
    MP_TAC(SPECL [`X:simplicial_set`; `Y:simplicial_set`; `p - &1`;
      `q:int`;
      `frag_of (degeneracy_monotone (p - &1) j,identity_monotone q)`;
      `shuffle_family`; `u0:abstract_simplex`; `v:abstract_simplex`]
      EVAL_OPERATOR_THEN) THEN
    ASM_REWRITE_TAC[FRAG_EXTEND_OF; INT_ARITH `(p - &1 + &2) - &1 = p`;
      INT_ARITH `(q + &1) - &1 = q`] THEN
    ASM_SIMP_TAC[ACTION_ELEMENTARY] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
    MATCH_MP_TAC(CONJUNCT1 EVAL_ZERO_TERMS) THEN
    EXISTS_TAC `p + q:int` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC OPERATOR_THEN_TYPE THEN
      MAP_EVERY EXISTS_TAC [`p:int`; `q:int`] THEN
      ASM_REWRITE_TAC[SHUFFLE_FAMILY_OPERATOR_TYPE];
      ONCE_REWRITE_TAC[OPERATOR_THEN_SINGLE] THEN
      ASM_REWRITE_TAC[INT_ARITH `(p - &1 + &2) - &1 = p`;
        INT_ARITH `(q - &1 + &2) - &1 = q`;
        INT_ARITH `(p + &1) - &1 = p`] THEN REPEAT STRIP_TAC THEN
      MP_TAC(el 6 (CONJUNCTS TERMS_THAT_VANISH)) THEN
      DISCH_THEN MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC [`p:int`; `q:int`; `j:int`] THEN
      ASM_REWRITE_TAC[]];
    MP_TAC(SPECL [`Y:simplicial_set`; `q:int`; `v:abstract_simplex`]
      DEGENERATE_SIMPLEX_ACTION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:int` (X_CHOOSE_THEN
      `v0:abstract_simplex`
      STRIP_ASSUME_TAC)) THEN
    MP_TAC(SPECL [`q - &1`; `q - &1`; `j:int`]
      DEGENERACY_MONOTONE_FACTS) THEN
    MP_TAC(SPECL [`p:int`; `p:int`] IDENTITY_MONOTONE_FACTS) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
    SUBGOAL_THEN `operator_type p q p (q - &1)
      (frag_of (identity_monotone p,degeneracy_monotone (q - &1) j))`
      ASSUME_TAC THENL
     [ASM_REWRITE_TAC[operator_type; FRAG_SUPPORT_OF; IN_SING; PAIR_EQ]
      THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP OPERATOR_TYPE_INTO) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP FITS_TENSOR_FAMILIES) THEN
    MP_TAC(SPECL [`X:simplicial_set`; `Y:simplicial_set`; `p:int`;
      `q - &1`;
      `frag_of (identity_monotone p,degeneracy_monotone (q - &1) j)`;
      `shuffle_family`; `u:abstract_simplex`; `v0:abstract_simplex`]
      EVAL_OPERATOR_THEN) THEN
    ASM_REWRITE_TAC[FRAG_EXTEND_OF; INT_ARITH `(q - &1 + &2) - &1 = q`;
      INT_ARITH `(p + &1) - &1 = p`] THEN
    ASM_SIMP_TAC[ACTION_ELEMENTARY] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
    MATCH_MP_TAC(CONJUNCT1 EVAL_ZERO_TERMS) THEN
    EXISTS_TAC `p + q:int` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC OPERATOR_THEN_TYPE THEN
      MAP_EVERY EXISTS_TAC [`p:int`; `q:int`] THEN
      ASM_REWRITE_TAC[SHUFFLE_FAMILY_OPERATOR_TYPE];
      ONCE_REWRITE_TAC[OPERATOR_THEN_SINGLE] THEN
      ASM_REWRITE_TAC[INT_ARITH `(p - &1 + &2) - &1 = p`;
        INT_ARITH `(q - &1 + &2) - &1 = q`;
        INT_ARITH `(p + &1) - &1 = p`] THEN REPEAT STRIP_TAC THEN
      MP_TAC(el 7 (CONJUNCTS TERMS_THAT_VANISH)) THEN
      DISCH_THEN MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC [`p:int`; `q:int`; `j:int`] THEN
      ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Lemma "Terzo's maps are the operators".                                   *)
(* ------------------------------------------------------------------------- *)

(* (a) the differential of C(X x Y) is P_n *)
let PRODUCT_DIFFERENTIAL_EVAL = prove
 (`!X Y n u v.
     valid_simplicial_set X /\ valid_simplicial_set Y /\
     abstract_member X n u /\ abstract_member Y n v
     ==> SND (complex_of (chains (product_set X Y))) n (pair_frag u v) =
         product_eval X Y n n (product_boundary_operator n) u v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`X:simplicial_set`; `Y:simplicial_set`; `n:int`;
    `u:abstract_simplex`; `v:abstract_simplex`]
      PRODUCT_SIMPLEX_FACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[SND_COMPLEX_OF; pair_frag] THEN
  ASM_SIMP_TAC[FRAG_EXTEND_ABSTRACT_FRAG; VALID_PRODUCT_SET] THEN
  REWRITE_TAC[face_sum; product_eval; product_boundary_operator] THEN
  COND_CASES_TAC THEN
    REWRITE_TAC[FRAG_EXTEND_0; FRAG_EXTEND_ITLIST_SUM] THEN
  MATCH_MP_TAC ITLIST_FRAG_SUM_EQ THEN
  REWRITE_TAC[MEM_LIST_INIT_ID] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[FRAG_EXTEND_CMUL; FRAG_EXTEND_OF] THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `&1 <= n /\ &0 <= i /\ i <= n` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[pair_frag; GSYM ABSTRACT_FACE_ACTION]);;

(* the tensor of a chain with a sum over a list *)
let TENSOR_FRAG_ITLIST_SUM_RIGHT = prove
 (`!p q (g:A->generator frag) l u.
     tensor_frag p q u (ITLIST (\i c. frag_add (g i) c) l frag_0) =
     ITLIST (\i c. frag_add (tensor_frag p q u (g i)) c) l frag_0`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[ITLIST; TENSOR_FRAG_CLAUSES]);;

(* the chain of an abstract member is a chain of its dimension *)
let ABSTRACT_FRAG_CARRIER = prove
 (`!X n a. abstract_member X n a
           ==> abstract_frag a IN group_carrier (FST (complex_of
             (chains X)) n)`,
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(SPEC `a:abstract_simplex` ABSM_CASES) THEN
  STRUCT_CASES_TAC(SPEC `d:degeneracy` DGOP_CASES) THEN
  REWRITE_TAC[ABSTRACT_MEMBER_ABSM; abstract_frag;
    degeneracy_is_identity;
    degeneracy_length] THEN
  COND_CASES_TAC THEN
    ASM_REWRITE_TAC[CARRIER_CLAUSES; list_length; LENGTH;
    INT_SUB_RZERO] THEN
  STRIP_TAC THEN
    MATCH_MP_TAC(el 1 (CONJUNCTS (SPEC_ALL CARRIER_CLAUSES)))
  THEN ASM_REWRITE_TAC[CHAINS_MEMBER] THEN ASM_MESON_TAC[]);;

(* (b) the differential of C(X) (x) C(Y) is T_(p,q) *)
let TENSOR_DIFFERENTIAL_EVAL = prove
 (`!X Y p q u v.
     valid_simplicial_set X /\ valid_simplicial_set Y /\
     abstract_member X p u /\ abstract_member Y q v
     ==> SND (complex_of (tensor_product (chains X) (chains Y))) (p + q)
           (tensor_pair_frag p q u v) =
         tensor_eval X Y p q (tensor_boundary_operator p q) u v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= p /\ &0 <= q` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ABSTRACT_MEMBER_DIMENSION]; ALL_TAC] THEN
  REWRITE_TAC[tensor_pair_frag] THEN
  ASM_SIMP_TAC[TENSOR_PRODUCT_DIFFERENTIAL; VALID_CHAINS;
    ABSTRACT_FRAG_CARRIER] THEN
  ASM_SIMP_TAC[SND_COMPLEX_OF; FRAG_EXTEND_ABSTRACT_FRAG] THEN
  REWRITE_TAC[tensor_eval; tensor_boundary_operator;
    FRAG_EXTEND_ADD] THEN
  BINOP_TAC THENL
   [REWRITE_TAC[face_sum] THEN COND_CASES_TAC THEN
    REWRITE_TAC[FRAG_EXTEND_0; TENSOR_FRAG_CLAUSES] THEN
    REWRITE_TAC[FRAG_EXTEND_ITLIST_SUM; TENSOR_FRAG_ITLIST_SUM] THEN
    MATCH_MP_TAC ITLIST_FRAG_SUM_EQ THEN
    REWRITE_TAC[MEM_LIST_INIT_ID] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[FRAG_EXTEND_CMUL; FRAG_EXTEND_OF;
      TENSOR_FRAG_CLAUSES] THEN
    AP_TERM_TAC THEN
    SUBGOAL_THEN `&1 <= p /\ &0 <= i /\ i <= p` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`p:int`; `i:int`] FACE_MONOTONE_RANGE) THEN
    MP_TAC(SPECL [`q:int`; `q:int`] IDENTITY_MONOTONE_FACTS) THEN
    ASM_SIMP_TAC[INT_LE_REFL; INT_ARITH `(q + &1) - &1 = q`] THEN
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[tensor_pair_frag; GSYM ABSTRACT_FACE_ACTION;
      ACTION_ELEMENTARY];
    REWRITE_TAC[face_sum] THEN COND_CASES_TAC THENL
     [REWRITE_TAC[FRAG_EXTEND_0; TENSOR_FRAG_CLAUSES] THEN
      CONV_TAC FRAG_MODULE;
      ALL_TAC] THEN
    REWRITE_TAC[FRAG_EXTEND_CMUL] THEN AP_TERM_TAC THEN
    REWRITE_TAC[FRAG_EXTEND_ITLIST_SUM;
      TENSOR_FRAG_ITLIST_SUM_RIGHT] THEN
    MATCH_MP_TAC ITLIST_FRAG_SUM_EQ THEN
    REWRITE_TAC[MEM_LIST_INIT_ID] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[FRAG_EXTEND_CMUL; FRAG_EXTEND_OF;
      TENSOR_FRAG_CLAUSES] THEN
    AP_TERM_TAC THEN
    SUBGOAL_THEN `&1 <= q /\ &0 <= j /\ j <= q` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`q:int`; `j:int`] FACE_MONOTONE_RANGE) THEN
    MP_TAC(SPECL [`p:int`; `p:int`] IDENTITY_MONOTONE_FACTS) THEN
    ASM_SIMP_TAC[INT_LE_REFL; INT_ARITH `(p + &1) - &1 = p`] THEN
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[tensor_pair_frag; GSYM ABSTRACT_FACE_ACTION;
      ACTION_ELEMENTARY]]);;

(* the chain of a concatenation of lists of terms *)
let TERMS_CHAIN_CONCAT_MAP = prove
 (`!(f:A->(int#generator)list) l.
     terms_chain (list_concat_map f l) =
     ITLIST (\x c. frag_add (terms_chain (f x)) c) l frag_0`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[list_concat_map; ITLIST; terms_chain;
    TERMS_CHAIN_APPEND]);;

(* the term of alexander_whitney for one p: the tensor of the two faces
   when both are non-degenerate *)
let AW_TERM_CHAIN = prove
 (`!p q a b.
     terms_chain
       (match (a,b) with
          (Absm (Dgop []) u,Absm (Dgop []) v) ->
            [(&1,Tnpr (Deg p (Gmsm u)) (Deg q (Gmsm v)))]
        | _ -> []) =
     tensor_pair_frag p q a b`,
  REPEAT GEN_TAC THEN
  MAP_EVERY (fun t -> STRUCT_CASES_TAC(SPEC t ABSM_CASES))
    [`a:abstract_simplex`; `b:abstract_simplex`] THEN
  MAP_EVERY (fun t -> STRUCT_CASES_TAC(SPEC t DGOP_CASES))
    [`d:degeneracy`; `d':degeneracy`] THEN
  MAP_EVERY (fun t -> STRUCT_CASES_TAC(ISPEC t list_CASES))
    [`l:int list`; `l':int list`] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  REWRITE_TAC[tensor_pair_frag; abstract_frag; degeneracy_is_identity;
    NOT_CONS_NIL; TENSOR_FRAG_CLAUSES; terms_chain] THEN
  CONV_TAC FRAG_MODULE);;

(* the generator Gmsm (Crpr u v) of a non-degenerate pair *)
let NONDEGENERATE_PAIR_FRAG = prove
 (`!X Y n u v.
     valid_simplicial_set X /\ valid_simplicial_set Y /\
     abstract_member X n u /\ abstract_member Y n v /\
     ~abstract_is_degenerate (product_simplex u v)
     ==> product_simplex u v = Absm (Dgop []) (Crpr u v) /\
         disjoint_degeneracies (absm_degeneracy u) (absm_degeneracy v)
           /\
         pair_frag u v = frag_of (Gmsm (Crpr u v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`X:simplicial_set`; `Y:simplicial_set`; `n:int`;
    `u:abstract_simplex`; `v:abstract_simplex`]
      PRODUCT_SIMPLEX_PARTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `c = Dgop []` SUBST_ALL_TAC THENL
   [UNDISCH_TAC `~abstract_is_degenerate (product_simplex u v)` THEN
    ASM_REWRITE_TAC[] THEN
    STRUCT_CASES_TAC(SPEC `c:degeneracy` DGOP_CASES) THEN
    REWRITE_TAC[abstract_is_degenerate; degeneracy_is_identity] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!w. degenerate (Dgop []) w = w`
    (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [GEN_TAC THEN STRUCT_CASES_TAC(SPEC `w:abstract_simplex` ABSM_CASES)
    THEN REWRITE_TAC[degenerate; compose_degeneracies; ITLIST];
    REPEAT(FIRST_X_ASSUM SUBST_ALL_TAC) THEN
    ASM_SIMP_TAC[pair_frag; PRODUCT_SIMPLEX_DISJOINT; abstract_frag;
      degeneracy_is_identity]]);;

(* (c) alexander_whitney is AW_n *)
let ALEXANDER_WHITNEY_EVAL = prove
 (`!X Y n u v.
     valid_simplicial_set X /\ valid_simplicial_set Y /\
     abstract_member X n u /\ abstract_member Y n v
     ==> map_frag (alexander_whitney X Y (chains (product_set X Y))
                     (tensor_product (chains X) (chains Y))) n
           (pair_frag u v) =
         tensor_eval X Y n n (aw_operator n) u v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `abstract_is_degenerate (product_simplex u v)` THENL
   [ASM_SIMP_TAC[pair_frag; ABSTRACT_FRAG_DEGENERATE; MAP_FRAG_ADDITIVE;
      DEGENERATE_PAIR_EVAL];
    ALL_TAC] THEN
  MP_TAC(SPECL [`X:simplicial_set`; `Y:simplicial_set`; `n:int`;
    `u:abstract_simplex`; `v:abstract_simplex`]
      NONDEGENERATE_PAIR_FRAG) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 <= n` ASSUME_TAC THENL
   [ASM_MESON_TAC[ABSTRACT_MEMBER_DIMENSION]; ALL_TAC] THEN
  REWRITE_TAC[map_frag; FRAG_EXTEND_OF; alexander_whitney;
    map_on_generators; APPLY_MAP_ACTION] THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  W(fun (_,w) -> MP_TAC(ISPECL [`\n:int g:generator. T`; `n:int`;
    rand(rand(lhs w))] COMBINATION_OF_TERMS)) THEN
  REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  REWRITE_TAC[TERMS_CHAIN_CONCAT_MAP; AW_TERM_CHAIN] THEN
  REWRITE_TAC[tensor_eval; aw_operator; FRAG_EXTEND_ITLIST_SUM;
    FRAG_EXTEND_OF] THEN
  MATCH_MP_TAC ITLIST_FRAG_SUM_EQ THEN
  REWRITE_TAC[MEM_LIST_INIT_ID] THEN X_GEN_TAC `r:int` THEN
    STRIP_TAC THEN
  SUBGOAL_THEN `r <= n` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`n:int`; `r:int`] IDENTITY_MONOTONE_FACTS) THEN
  MP_TAC(SPECL [`n:int`; `r:int`] BACK_FACE_MONOTONE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[FRONT_FACES_ACTION; BACK_FACES_ACTION] THEN
  REWRITE_TAC[INT_ARITH `(r + &1) - &1 = r`;
    INT_ARITH `((n - r) + &1) - &1 = n - r`]);;

(* a linear extension on the operator of a list of terms *)
let FRAG_EXTEND_OPERATOR_FRAG = prove
 (`!(f:int list#int list->B frag) l.
     frag_extend f (operator_frag l) =
     ITLIST (\h c. frag_add (frag_cmul (FST h) (f (SND h)))
       c) l frag_0`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[operator_frag; ITLIST; FRAG_EXTEND_0; FRAG_EXTEND_ADD;
    FRAG_EXTEND_CMUL; FRAG_EXTEND_OF]);;

(* the chain of a list of terms given by a map *)
let TERMS_CHAIN_MAP = prove
 (`!(g:A->int#generator) l.
     terms_chain (MAP g l) =
     ITLIST (\h c. frag_add (frag_cmul (FST (g h)) (frag_of (SND
       (g h)))) c)
       l frag_0`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[MAP; ITLIST; terms_chain]);;

(* the degeneracies of the repeats of a shuffle pair have no index in
   common *)
let SHUFFLE_PAIR_DISJOINT = prove
 (`!p q mu nu.
     shuffle_pair p q mu nu
     ==> disjoint_degeneracies (Dgop (monotone_repeats (&0) mu))
           (Dgop (monotone_repeats (&0) nu))`,
  REWRITE_TAC[shuffle_pair; disjoint_degeneracies; degeneracy_indices;
    GSYM EX_MEM; MEM_MONOTONE_REPEATS; NOT_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `z:int` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `t1:num`)
    (X_CHOOSE_TAC `t2:num`)) THEN
  SUBGOAL_THEN `t1:num = t2` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[INT_OF_NUM_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN `&t2 < p + q` ASSUME_TAC THENL
   [UNDISCH_TAC `z = &t2 /\ repeats_at mu t2` THEN
    REWRITE_TAC[repeats_at; GSYM INT_OF_NUM_LT;
      GSYM INT_OF_NUM_SUC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[list_length]) THEN
      ASM_REWRITE_TAC[] THEN
    INT_ARITH_TAC;
    ASM_MESON_TAC[]]);;

(* (d) eilenberg_maclane is E_(p,q) *)
let EILENBERG_MACLANE_EVAL = prove
 (`!X Y p q u v.
     valid_simplicial_set X /\ valid_simplicial_set Y /\
     abstract_member X p u /\ abstract_member Y q v
     ==> map_frag (eilenberg_maclane (tensor_product (chains X)
       (chains Y))
                     (chains (product_set X Y))) (p + q)
           (tensor_pair_frag p q u v) =
         product_eval X Y p q (shuffle_family p q) u v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `abstract_is_degenerate u \/ abstract_is_degenerate v`
  THENL
   [ASM_SIMP_TAC[DEGENERATE_TENSOR_EVAL] THEN
    FIRST_X_ASSUM(DISJ_CASES_TAC) THEN
    ASM_SIMP_TAC[tensor_pair_frag; ABSTRACT_FRAG_DEGENERATE;
      TENSOR_FRAG_CLAUSES; MAP_FRAG_ADDITIVE];
    ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DE_MORGAN_THM]) THEN
  SUBGOAL_THEN `?x y. u = abstract_simplex x
    /\ v = abstract_simplex y /\
                      simplicial_member X p x
                        /\ simplicial_member Y q y`
    STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`abstract_member X p u`;
      `abstract_member Y q v`; `~abstract_is_degenerate u`;
      `~abstract_is_degenerate v`] THEN
    MAP_EVERY (fun t -> STRUCT_CASES_TAC(SPEC t ABSM_CASES))
      [`u:abstract_simplex`; `v:abstract_simplex`] THEN
    MAP_EVERY (fun t -> STRUCT_CASES_TAC(SPEC t DGOP_CASES))
      [`d:degeneracy`; `d':degeneracy`] THEN
    REWRITE_TAC[abstract_is_degenerate; degeneracy_is_identity;
      ABSTRACT_MEMBER_ABSM; abstract_simplex] THEN
    REPEAT STRIP_TAC THEN REPEAT(FIRST_X_ASSUM SUBST_ALL_TAC) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[degeneracy_length; list_length; LENGTH;
      INT_SUB_RZERO]) THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[GSYM(CONJUNCT2 GENERATORS_AS_PAIRS)] THEN
  REWRITE_TAC[map_frag; FRAG_EXTEND_OF; eilenberg_maclane;
    map_on_generators; APPLY_MAP_ACTION] THEN
  W(fun (_,w) -> MP_TAC(ISPECL [`\n:int g:generator. T`; `p + q:int`;
    rand(rand(lhs w))] COMBINATION_OF_TERMS)) THEN
  REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  REWRITE_TAC[TERMS_CHAIN_MAP; product_eval; shuffle_family;
    FRAG_EXTEND_OPERATOR_FRAG] THEN
  MATCH_MP_TAC ITLIST_FRAG_SUM_EQ THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`c:int`; `mu:int list`; `nu:int list`] THEN
  DISCH_TAC THEN REWRITE_TAC[] THEN AP_TERM_TAC THEN
  MP_TAC(SPECL [`p:int`; `q:int`; `c:int`; `mu:int list`; `nu:int list`]
    SHUFFLE_OPERATOR_TERMS) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[ABSTRACT_MEMBER_DIMENSION]; STRIP_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SHUFFLE_PAIR_DISJOINT) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[shuffle_pair]) THEN
  ASM_SIMP_TAC[ACTION_SURJECTION; pair_frag] THEN
  ASM_SIMP_TAC[PRODUCT_SIMPLEX_DISJOINT; absm_degeneracy; abstract_frag;
    degeneracy_is_identity]);;

(* the values of a monotone list are in [0, n] *)
let MONOTONE_LIST_EL_RANGE = prove
 (`!n mu i. monotone_list n mu /\ i < LENGTH mu
            ==> &0 <= EL i mu /\ EL i mu <= n`,
  REWRITE_TAC[monotone_list; GSYM ALL_MEM] THEN MESON_TAC[MEM_EL]);;

(* a monotone list never decreases *)
let MONOTONE_LIST_EL_LE = prove
 (`!n mu i j. monotone_list n mu /\ i <= j /\ j < LENGTH mu
              ==> EL i mu <= EL j mu`,
  REPEAT GEN_TAC THEN REWRITE_TAC[monotone_list] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (K ALL_TAC) ASSUME_TAC)) MP_TAC) THEN
  SPEC_TAC(`j:num`,`j:num`) THEN INDUCT_TAC THENL
   [SIMP_TAC[LE; INT_LE_REFL]; ALL_TAC] THEN
  REWRITE_TAC[LE] THEN STRIP_TAC THEN ASM_REWRITE_TAC[INT_LE_REFL] THEN
  MATCH_MP_TAC INT_LE_TRANS THEN EXISTS_TAC `EL j (mu:int list)` THEN
  ASM_SIMP_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

(* a monotone surjection onto [n] starts at 0 *)
let SURJECTIVE_HEAD_ZERO = prove
 (`!n mu. monotone_list n mu /\ surjective_onto n mu ==> EL 0 mu = &0`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MONOTONE_LIST_NONEMPTY) THEN
  STRIP_TAC THEN
  UNDISCH_TAC `surjective_onto n mu` THEN
  REWRITE_TAC[surjective_onto] THEN
  DISCH_THEN(MP_TAC o SPEC `&0:int`) THEN
    ASM_REWRITE_TAC[INT_LE_REFL] THEN
  REWRITE_TAC[MEM_EXISTS_EL] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`n:int`; `mu:int list`; `0`; `i:num`]
    MONOTONE_LIST_EL_LE) THEN
  MP_TAC(SPECL [`n:int`; `mu:int list`;
    `0`] MONOTONE_LIST_EL_RANGE) THEN
  ASM_REWRITE_TAC[LE_0] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN ASM_ARITH_TAC);;

(* a monotone surjection goes up by at most one at each step *)
let SURJECTIVE_UNIT_STEPS = prove
 (`!n mu t. monotone_list n mu /\ surjective_onto n mu /\
            SUC t < LENGTH mu
            ==> EL (SUC t) mu = EL t mu
              \/ EL (SUC t) mu = EL t mu + &1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:int`; `mu:int list`; `t:num`; `SUC t`]
    MONOTONE_LIST_EL_LE) THEN
  MP_TAC(SPECL [`n:int`; `mu:int list`;
    `SUC t`] MONOTONE_LIST_EL_RANGE) THEN
  ASM_REWRITE_TAC[LE_REFL; ARITH_RULE `t <= SUC t`] THEN
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `EL (SUC t) mu = EL t (mu:int list)` THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `EL (SUC t) mu = EL t (mu:int list) + &1` THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `surjective_onto n mu` THEN
    REWRITE_TAC[surjective_onto] THEN
  DISCH_THEN(MP_TAC o SPEC `EL t (mu:int list) + &1`) THEN
  MP_TAC(SPECL [`n:int`; `mu:int list`;
    `t:num`] MONOTONE_LIST_EL_RANGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; STRIP_TAC] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[MEM_EXISTS_EL] THEN DISCH_THEN(X_CHOOSE_THEN `i:num`
    STRIP_ASSUME_TAC) THEN
  DISJ_CASES_TAC(ARITH_RULE `i <= t \/ SUC t <= i`) THENL
   [MP_TAC(SPECL [`n:int`; `mu:int list`; `i:num`; `t:num`]
      MONOTONE_LIST_EL_LE);
    MP_TAC(SPECL [`n:int`; `mu:int list`; `SUC t`; `i:num`]
      MONOTONE_LIST_EL_LE)] THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN
    ASM_ARITH_TAC; ASM_ARITH_TAC]));;

(* a monotone surjection onto [n] that starts at 0 steps from j to
   j + 1 somewhere, for 0 <= j < n *)
let SURJECTIVE_STEP_EXISTS = prove
 (`!n mu j. monotone_list n mu /\ surjective_onto n mu /\
            &0 <= j /\ j < n
            ==> ?t. SUC t < LENGTH mu /\ EL t mu = j /\
                    EL (SUC t) mu = j + &1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?i. i < LENGTH mu /\ EL i mu = j + &1` MP_TAC THENL
   [UNDISCH_TAC `surjective_onto n mu` THEN
    REWRITE_TAC[surjective_onto; MEM_EXISTS_EL] THEN
    DISCH_THEN(MP_TAC o SPEC `j + &1`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; MESON_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o ONCE_REWRITE_RULE[MINIMAL]) THEN
  ABBREV_TAC `i = minimal i. i < LENGTH mu /\ EL i mu = j + &1` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(i = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    MP_TAC(SPECL [`n:int`; `mu:int list`] SURJECTIVE_HEAD_ZERO) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `i - 1` THEN
  ASM_SIMP_TAC[ARITH_RULE `~(i = 0) ==> SUC (i - 1) = i`] THEN
  MP_TAC(SPECL [`n:int`; `mu:int list`;
    `i - 1`] SURJECTIVE_UNIT_STEPS) THEN
  ASM_SIMP_TAC[ARITH_RULE `~(i = 0) ==> SUC (i - 1) = i`] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i - 1`) THEN
  SUBGOAL_THEN `i - 1 < i /\ i - 1 < LENGTH (mu:int list)`
    STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ASM_REWRITE_TAC[]] THEN
  INT_ARITH_TAC);;

(* the derivative of the list 0, ..., k - 1, k + mu *)
let DERIVATIVE_SHIFTED_LIST = prove
 (`!k mu.
     derivative_monotone
       (APPEND (list_init (&k) (\i. i)) (MAP (\v. v + &k) mu)) =
     APPEND (list_init (&(SUC k)) (\i. i)) (MAP (\v. v + &(SUC k)) mu)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[derivative_monotone; GSYM INT_OF_NUM_SUC] THEN
  SIMP_TAC[LIST_INIT_ID_CONS; INT_POS; APPEND; MAP_APPEND] THEN
  REWRITE_TAC[CONS_11; MAP_LIST_INIT; GSYM MAP_o; o_DEF] THEN
  REWRITE_TAC[INT_ARITH `(v + &k) + &1 = v + &k + &1`]);;

(* the k-th derivative of an operator: every term (alpha, beta) becomes
   (0, ..., k - 1, k + alpha; 0, ..., k - 1, k + beta) *)
let ITERATED_DERIVATIVE_EXTEND = prove
 (`!k theta.
     iterated_operator_derivative k theta =
     frag_extend (\(alpha,beta).
         frag_of (APPEND (list_init (&k) (\i. i))
                    (MAP (\v. v + &k) alpha),
                  APPEND (list_init (&k) (\i. i))
                    (MAP (\v. v + &k) beta))) theta`,
  INDUCT_TAC THEN REWRITE_TAC[iterated_operator_derivative] THENL
   [GEN_TAC THEN
    REWRITE_TAC[list_init; INT_LT_REFL; NUM_OF_INT_OF_NUM;
      list_init_num;
      APPEND; INT_ADD_RID; MAP_ID; ETA_AX] THEN
    GEN_REWRITE_TAC LAND_CONV [FRAG_EXPANSION] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM];
    ASM_REWRITE_TAC[operator_derivative; FRAG_EXTEND_FRAG_EXTEND] THEN
    GEN_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; FRAG_EXTEND_OF;
      DERIVATIVE_SHIFTED_LIST]]);;

(* the k-th derivative of a family *)
let ITERATED_FAMILY_DERIVATIVE_AT = prove
 (`!k (phi:int->int->(int list#int list)frag) p q.
     iterated_family_derivative k phi p q =
     iterated_operator_derivative k (phi (p - &k) (q - &k))`,
  INDUCT_TAC THEN
  ASM_REWRITE_TAC[iterated_family_derivative;
    iterated_operator_derivative; family_derivative; INT_SUB_RZERO] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_SUC;
    INT_ARITH `(p - &1) - &k = p - (&k + &1)`]);;

(* the terms of the k-th derivative of a list of terms *)
let MEM_ITERATED_DERIVATIVE = prove
 (`!k l c alpha' beta'.
     MEM (c,(alpha',beta')) (iterated_derivative (&k) l)
     ==> ?alpha beta.
           MEM (c,(alpha,beta)) l /\
           alpha' = APPEND (list_init (&k) (\i. i))
                      (MAP (\v. v + &k) alpha) /\
           beta' = APPEND (list_init (&k) (\i. i))
                     (MAP (\v. v + &k) beta)`,
  INDUCT_TAC THEN ONCE_REWRITE_TAC[iterated_derivative] THEN
  REWRITE_TAC[INT_LE_REFL] THENL
   [REWRITE_TAC[list_init; INT_LT_REFL; NUM_OF_INT_OF_NUM;
     list_init_num;
      APPEND; INT_ADD_RID; MAP_ID] THEN MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[INT_ARITH `~(&(SUC k) <= &0)`; GSYM INT_OF_NUM_SUC;
    INT_ARITH `(&k + &1) - &1 = &k`; derivative_operator; MEM_MAP] THEN
  REWRITE_TAC[EXISTS_PAIR_THM; PAIR_EQ] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`l:(int#(int list#int list))list`;
    `p1:int`; `p1':int list`; `p2:int list`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`alpha:int list`; `beta:int list`] THEN
  ASM_REWRITE_TAC[DERIVATIVE_SHIFTED_LIST; INT_OF_NUM_SUC]);;

(* the length and the elements of 0, ..., k - 1, k + mu *)
let SHIFTED_LIST_EL = prove
 (`(!k mu.
      LENGTH (APPEND (list_init (&k) (\i. i)) (MAP (\v. v + &k) mu)) =
      k + LENGTH mu) /\
   (!k mu t. t < k + LENGTH mu
         ==> EL t (APPEND (list_init (&k) (\i. i))
                     (MAP (\v. v + &k) mu)) =
             if t < k then &t else EL (t - k) mu + &k)`,
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[list_init; INT_ARITH `~(&k < &0)`; NUM_OF_INT_OF_NUM;
    LENGTH_APPEND; LENGTH_LIST_INIT_NUM; LENGTH_MAP] THEN
  REPEAT STRIP_TAC THEN
    REWRITE_TAC[EL_APPEND; LENGTH_LIST_INIT_NUM] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[EL_LIST_INIT_NUM] THEN
  MATCH_MP_TAC EL_MAP THEN ASM_ARITH_TAC);;

(* a monotone surjection mu onto [m]: 0, ..., k - 1, k + mu is one onto
   [k + m] *)
let SHIFTED_LIST_SURJECTION = prove
 (`!k m mu.
     monotone_list m mu /\ surjective_onto m mu
     ==> monotone_list (&k + m)
           (APPEND (list_init (&k) (\i. i)) (MAP (\v. v + &k) mu)) /\
         surjective_onto (&k + m)
           (APPEND (list_init (&k) (\i. i)) (MAP (\v. v + &k) mu))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`m:int`; `mu:int list`] SURJECTIVE_HEAD_ZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(mu:int list = [])` ASSUME_TAC THENL
   [ASM_MESON_TAC[monotone_list]; ALL_TAC] THEN
  SUBGOAL_THEN `0 < LENGTH (mu:int list)` ASSUME_TAC THENL
   [ASM_MESON_TAC[LENGTH_EQ_NIL; LT_NZ]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[monotone_list; APPEND_EQ_NIL; MAP_EQ_NIL] THEN
    ASM_REWRITE_TAC[GSYM ALL_EL] THEN
    REWRITE_TAC[CONJUNCT1 SHIFTED_LIST_EL] THEN
    SIMP_TAC[CONJUNCT2 SHIFTED_LIST_EL; ARITH_RULE
      `SUC i < n ==> i < n`] THEN
    CONJ_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THENL
     [COND_CASES_TAC THENL
       [UNDISCH_TAC `monotone_list m mu` THEN
        REWRITE_TAC[monotone_list] THEN STRIP_TAC THEN
        SUBGOAL_THEN `&0 <= m` MP_TAC THENL
         [MP_TAC(SPECL [`m:int`; `mu:int list`; `0`]
            MONOTONE_LIST_EL_RANGE) THEN
          ASM_REWRITE_TAC[monotone_list] THEN INT_ARITH_TAC;
          UNDISCH_TAC `i:num < k` THEN
            REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN
          INT_ARITH_TAC];
        MP_TAC(SPECL [`m:int`; `mu:int list`; `i - k:num`]
          MONOTONE_LIST_EL_RANGE) THEN
        ASM_REWRITE_TAC[] THEN
        ANTS_TAC THENL [ASM_ARITH_TAC; INT_ARITH_TAC]];
      ASM_CASES_TAC `SUC i < k` THENL
       [ASM_SIMP_TAC[ARITH_RULE `SUC i < k ==> i < k`] THEN
        REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN INT_ARITH_TAC;
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN COND_CASES_TAC THENL
       [SUBGOAL_THEN `SUC i - k = 0` SUBST1_TAC THENL
         [ASM_ARITH_TAC; ASM_REWRITE_TAC[]] THEN
        SUBGOAL_THEN `&i + &1 = &k` MP_TAC THENL
         [REWRITE_TAC[INT_OF_NUM_ADD; INT_OF_NUM_EQ] THEN ASM_ARITH_TAC;
          INT_ARITH_TAC];
        SUBGOAL_THEN `SUC i - k = SUC (i - k)` SUBST1_TAC THENL
         [ASM_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC(INT_ARITH `a <= b ==> a + k <= b + k`) THEN
        MATCH_MP_TAC MONOTONE_LIST_EL_LE THEN EXISTS_TAC `m:int` THEN
        ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]];
    REWRITE_TAC[surjective_onto; MEM_APPEND; MEM_MAP] THEN
    X_GEN_TAC `v:int` THEN STRIP_TAC THEN
    ASM_CASES_TAC `v < &k` THENL
     [DISJ1_TAC THEN REWRITE_TAC[LIST_INIT_PROPERTIES] THEN
      EXISTS_TAC `v:int` THEN ASM_REWRITE_TAC[];
      DISJ2_TAC THEN EXISTS_TAC `v - &k` THEN
      CONJ_TAC THENL [ALL_TAC; INT_ARITH_TAC] THEN
      UNDISCH_TAC `surjective_onto m mu` THEN
      REWRITE_TAC[surjective_onto] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_ARITH_TAC]]);;

(* where 0, ..., k - 1, k + mu repeats, for a list mu that starts at 0 *)
let SHIFTED_LIST_REPEATS = prove
 (`!k mu t.
     ~(mu = []) /\ EL 0 mu = &0
     ==> (repeats_at (APPEND (list_init (&k) (\i. i))
                        (MAP (\v. v + &k) mu)) t <=>
          k <= t /\ repeats_at mu (t - k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `0 < LENGTH (mu:int list)` ASSUME_TAC THENL
   [ASM_MESON_TAC[LENGTH_EQ_NIL; LT_NZ]; ALL_TAC] THEN
  REWRITE_TAC[repeats_at; CONJUNCT1 SHIFTED_LIST_EL] THEN
  ASM_CASES_TAC `SUC t < k + LENGTH (mu:int list)` THENL
   [ALL_TAC; ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC] THEN
  ASM_SIMP_TAC[CONJUNCT2 SHIFTED_LIST_EL;
    ARITH_RULE `SUC t < n ==> t < n`] THEN
  ASM_CASES_TAC `t:num < k` THEN ASM_REWRITE_TAC[] THENL
   [ASM_CASES_TAC `SUC t < k` THEN ASM_REWRITE_TAC[] THENL
     [REWRITE_TAC[INT_OF_NUM_EQ] THEN ASM_SIMP_TAC[ARITH_RULE
        `t:num < k ==> ~(k <= t)`; ARITH_RULE `~(t = SUC t)`];
      SUBGOAL_THEN `SUC t - k = 0` SUBST1_TAC THENL
       [ASM_ARITH_TAC; ASM_REWRITE_TAC[INT_ADD_LID; INT_OF_NUM_EQ]] THEN
      ASM_ARITH_TAC];
    ASM_SIMP_TAC[ARITH_RULE `~(t < k) ==> ~(SUC t < k)`] THEN
    SUBGOAL_THEN `SUC t - k = SUC (t - k)` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[ARITH_RULE `~(t < k) ==> k <= t`] THEN
    REWRITE_TAC[INT_EQ_ADD_RCANCEL] THEN EQ_TAC THEN SIMP_TAC[] THEN
    ASM_ARITH_TAC]);;

(* the repeats of pi_d o mu, for a monotone surjection mu onto [m]: the
   repeats of mu, and the positions where mu takes a value in d (and
   steps from it) *)
let COMPOSE_SURJECTION_REPEATS = prove
 (`!m d mu t.
     monotone_list m mu /\ surjective_onto m mu /\
     degeneracy_valid m (Dgop d)
     ==> (repeats_at (compose_monotone (degeneracy_surjection
       m (Dgop d))
                        mu) t <=>
          repeats_at mu t \/ (SUC t < LENGTH mu /\ MEM (EL t mu) d))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `0 < LENGTH (mu:int list)` ASSUME_TAC THENL
   [ASM_MESON_TAC[monotone_list; LENGTH_EQ_NIL; LT_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= m` ASSUME_TAC THENL
   [MP_TAC(SPECL [`m:int`; `mu:int list`; `0`] MONOTONE_LIST_EL_RANGE)
    THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`m:int`; `d:int list`] DEGENERACY_SURJECTION) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `pi = degeneracy_surjection m (Dgop d)` THEN
  REWRITE_TAC[list_length] THEN STRIP_TAC THEN
  REWRITE_TAC[repeats_at; compose_monotone; LENGTH_MAP] THEN
  ASM_CASES_TAC `SUC t < LENGTH (mu:int list)` THEN
    ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[EL_MAP; ARITH_RULE `SUC t < n ==> t < n`] THEN
  MP_TAC(SPECL [`m:int`; `mu:int list`;
    `t:num`] SURJECTIVE_UNIT_STEPS) THEN
  ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`m:int`; `mu:int list`;
    `SUC t`] MONOTONE_LIST_EL_RANGE) THEN
  MP_TAC(SPECL [`m:int`; `mu:int list`;
    `t:num`] MONOTONE_LIST_EL_RANGE) THEN
  ASM_SIMP_TAC[ARITH_RULE `SUC t < n ==> t < n`] THEN
  ASM_REWRITE_TAC[INT_ARITH `~(x = x + &1)`] THEN
  SPEC_TAC(`EL t (mu:int list)`,`x:int`) THEN
  X_GEN_TAC `x:int` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `j:num` SUBST_ALL_TAC o
    GEN_REWRITE_RULE I [GSYM INT_OF_NUM_EXISTS]) ASSUME_TAC) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `SUC j < LENGTH (pi:int list)` ASSUME_TAC THENL
   [UNDISCH_TAC `&(LENGTH (pi:int list)) = m + &1` THEN
    UNDISCH_TAC `&j + &1 <= m` THEN
    REWRITE_TAC[GSYM INT_OF_NUM_LT; GSYM INT_OF_NUM_SUC] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[list_nth; NUM_OF_INT_OF_NUM; INT_OF_NUM_ADD;
    GSYM ADD1] THEN
  ASM_MESON_TAC[repeats_at]);;

(* a composite of monotone surjections is surjective *)
let COMPOSE_SURJECTIVE = prove
 (`!m k pi mu.
     surjective_onto k pi /\ list_length pi = m + &1 /\
     surjective_onto m mu /\ ALL (\v. &0 <= v) pi
     ==> surjective_onto k (compose_monotone pi mu)`,
  REWRITE_TAC[surjective_onto; compose_monotone; MEM_MAP] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pi") (CONJUNCTS_THEN2
    ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "mu") ASSUME_TAC))) THEN
  X_GEN_TAC `v:int` THEN STRIP_TAC THEN
  REMOVE_THEN "pi" (MP_TAC o SPEC `v:int`) THEN
  ASM_REWRITE_TAC[MEM_EXISTS_EL] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `&i:int` THEN
  ASM_REWRITE_TAC[list_nth; NUM_OF_INT_OF_NUM] THEN
  REWRITE_TAC[GSYM MEM_EXISTS_EL] THEN
    REMOVE_THEN "mu" MATCH_MP_TAC THEN
  UNDISCH_TAC `list_length (pi:int list) = m + &1` THEN
  UNDISCH_TAC `i < LENGTH (pi:int list)` THEN
  REWRITE_TAC[list_length; GSYM INT_OF_NUM_LT] THEN INT_ARITH_TAC);;

(* the top index of a degeneracy is at least each of its indices *)
let DEGENERACY_TOP_MEM = prove
 (`!d x. decreasing_nonnegative d /\ MEM x d
         ==> &0 <= x /\ x <= degeneracy_top (Dgop d)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MEM; degeneracy_top] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN REWRITE_TAC[] THEN
  GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o MATCH_MP
    DECREASING_NONNEGATIVE_CONS)
    ASSUME_TAC) THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN STRIP_TAC THEN
  FIRST_X_ASSUM DISJ_CASES_TAC THEN ASM_REWRITE_TAC[INT_LE_REFL] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:int`) THEN ASM_REWRITE_TAC[] THEN
  INT_ARITH_TAC);;

(* the repeats of pi_d o (0, ..., k - 1, k + mu), for a monotone
   surjection mu onto [m] *)
let SHIFTED_COMPOSE_REPEATS = prove
 (`!k m d mu t.
     monotone_list m mu /\ surjective_onto m mu /\
     degeneracy_valid (&k + m) (Dgop d)
     ==> (repeats_at
            (compose_monotone (degeneracy_surjection (&k + m) (Dgop d))
               (APPEND (list_init (&k) (\i. i)) (MAP (\v. v + &k) mu)))
            t <=>
          (k <= t /\ repeats_at mu (t - k)) \/
          (SUC t < k + LENGTH mu /\
           MEM (if t < k then &t else EL (t - k) mu + &k) d))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:num`; `m:int`;
    `mu:int list`] SHIFTED_LIST_SURJECTION)
  THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[COMPOSE_SURJECTION_REPEATS] THEN
  MP_TAC(SPECL [`m:int`; `mu:int list`] SURJECTIVE_HEAD_ZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(mu:int list = [])` ASSUME_TAC THENL
   [ASM_MESON_TAC[monotone_list]; ALL_TAC] THEN
  ASM_SIMP_TAC[SHIFTED_LIST_REPEATS] THEN
  REWRITE_TAC[CONJUNCT1 SHIFTED_LIST_EL] THEN
  ASM_CASES_TAC `SUC t < k + LENGTH (mu:int list)` THEN
  ASM_SIMP_TAC[CONJUNCT2 SHIFTED_LIST_EL;
    ARITH_RULE `SUC t < n ==> t < n`]);;

(* an index j >= k of d gives a position t >= k where nu repeats (at
   t - k) and pi_d o mu' repeats, mu' = 0, ..., k - 1, k + mu: mu steps
   from j - k to j - k + 1 there *)
let SHUFFLE_TOP_REPEAT = prove
 (`!k p d mu nu.
     monotone_list p mu /\ surjective_onto p mu /\
     (!s. SUC s < LENGTH mu ==> (repeats_at mu s
       <=> ~repeats_at nu s)) /\
     degeneracy_valid (&k + p) (Dgop d) /\
     degeneracy_top (Dgop d) >= &k
     ==> ?t. k <= t /\ repeats_at nu (t - k) /\
             SUC t < k + LENGTH mu /\
             MEM (if t < k then &t else EL (t - k) mu + &k) d`,
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `d:int list` list_CASES) THEN
  REWRITE_TAC[degeneracy_top] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  REWRITE_TAC[degeneracy_valid; NOT_CONS_NIL; HD] THENL
   [INT_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`p:int`; `mu:int list`;
    `h - &k`] SURJECTIVE_STEP_EXISTS)
  THEN ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `s + k:num` THEN
  REWRITE_TAC[ARITH_RULE `k:num <= s + k /\ ~(s + k < k)
    /\ (s + k) - k = s`]
  THEN ASM_REWRITE_TAC[MEM; INT_ARITH `(h - k) + k:int = h`] THEN
  CONJ_TAC THENL [ALL_TAC; ASM_ARITH_TAC] THEN
  SUBGOAL_THEN `~repeats_at mu s` (fun th -> ASM_MESON_TAC[th]) THEN
  ASM_REWRITE_TAC[repeats_at] THEN INT_ARITH_TAC);;

(* the claim of the proof of (e): the condition of shih_block_terms
   holds exactly when pi_d1 o mu' and pi_d2 o nu' repeat at a common
   position, for a term (mu', nu') of E^(k)_(p,q) *)
let SHIH_BLOCK_CONDITION = prove
 (`!k p q mu nu d1 d2.
     shuffle_pair p q mu nu /\
     degeneracy_valid (&k + p) (Dgop d1) /\
     degeneracy_valid (&k + q) (Dgop d2)
     ==> (degeneracy_top (Dgop d1) >= &k \/
          degeneracy_top (Dgop d2) >= &k \/
          ~disjoint_degeneracies (Dgop d1) (Dgop d2) <=>
          common_repeat
            (compose_monotone (degeneracy_surjection (&k + p) (Dgop d1))
               (APPEND (list_init (&k) (\i. i)) (MAP (\v. v + &k) mu)))
            (compose_monotone (degeneracy_surjection (&k + q) (Dgop d2))
               (APPEND (list_init (&k) (\i. i)) (MAP (\v.
                 v + &k) nu))))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[shuffle_pair] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[common_repeat; SHIFTED_COMPOSE_REPEATS] THEN
  SUBGOAL_THEN `LENGTH (nu:int list) = LENGTH (mu:int list)`
    ASSUME_TAC THENL
   [ASM_MESON_TAC[list_length; INT_OF_NUM_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN
    `!s. SUC s < LENGTH (mu:int list)
         ==> (repeats_at mu s <=> ~repeats_at nu s)`
    ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC `list_length (mu:int list) = (p + q) + &1` THEN
    UNDISCH_TAC `SUC s < LENGTH (mu:int list)` THEN
    REWRITE_TAC[list_length; GSYM INT_OF_NUM_LT;
      GSYM INT_OF_NUM_SUC] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `0 < LENGTH (mu:int list)` ASSUME_TAC THENL
   [ASM_MESON_TAC[monotone_list; LENGTH_EQ_NIL; LT_NZ]; ALL_TAC] THEN
  REWRITE_TAC[disjoint_degeneracies; degeneracy_indices;
    GSYM EX_MEM] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[degeneracy_valid]) THEN EQ_TAC THENL
   [ASM_CASES_TAC `degeneracy_top (Dgop d1) >= &k` THENL
     [MP_TAC(SPECL [`k:num`; `p:int`; `d1:int list`; `mu:int list`;
        `nu:int list`] SHUFFLE_TOP_REPEAT) THEN
      ASM_REWRITE_TAC[degeneracy_valid] THEN MESON_TAC[];
      ALL_TAC] THEN
    ASM_CASES_TAC `degeneracy_top (Dgop d2) >= &k` THENL
     [MP_TAC(SPECL [`k:num`; `q:int`; `d2:int list`; `nu:int list`;
        `mu:int list`] SHUFFLE_TOP_REPEAT) THEN
      ASM_REWRITE_TAC[degeneracy_valid] THEN
      ANTS_TAC THENL [ASM_MESON_TAC[]; MESON_TAC[]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:int` STRIP_ASSUME_TAC) THEN
    MP_TAC(SPECL [`d1:int list`; `x:int`] DEGENERACY_TOP_MEM) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(X_CHOOSE_THEN `t:num` SUBST_ALL_TAC o
      GEN_REWRITE_RULE I [GSYM INT_OF_NUM_EXISTS]) THEN
    EXISTS_TAC `t:num` THEN
    SUBGOAL_THEN `t:num < k` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:num` MP_TAC) THEN
  ASM_CASES_TAC `t:num < k` THEN ASM_REWRITE_TAC[] THENL
   [ASM_SIMP_TAC[ARITH_RULE `t:num < k ==> ~(k <= t)`] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ARITH_RULE `~(t:num < k) ==> k <= t`] THEN
  STRIP_TAC THENL
   [ASM_MESON_TAC[repeats_at];
    DISJ2_TAC THEN DISJ1_TAC THEN
    MP_TAC(SPECL [`d2:int list`; `EL (t - k) nu + &k`]
      DEGENERACY_TOP_MEM) THEN
    MP_TAC(SPECL [`q:int`; `nu:int list`; `t - k:num`]
      MONOTONE_LIST_EL_RANGE);
    DISJ1_TAC THEN
    MP_TAC(SPECL [`d1:int list`; `EL (t - k) mu + &k`]
      DEGENERACY_TOP_MEM) THEN
    MP_TAC(SPECL [`p:int`; `mu:int list`; `t - k:num`]
      MONOTONE_LIST_EL_RANGE);
    DISJ1_TAC THEN
    MP_TAC(SPECL [`d1:int list`; `EL (t - k) mu + &k`]
      DEGENERACY_TOP_MEM) THEN
    MP_TAC(SPECL [`p:int`; `mu:int list`; `t - k:num`]
      MONOTONE_LIST_EL_RANGE)] THEN
  ASM_REWRITE_TAC[] THEN
  (ANTS_TAC THENL [ASM_ARITH_TAC; INT_ARITH_TAC]));;

(* Absm d x . mu is the abstract simplex x acted on by pi_d o mu *)
let ACTION_ABSM_COMPOSE = prove
 (`!X n d x mu.
     monotone_list (n - degeneracy_length d)
       (compose_monotone (degeneracy_surjection n d) mu)
     ==> abstract_action X n (Absm d x) mu =
         abstract_action X (n - degeneracy_length d)
           (abstract_simplex x)
           (compose_monotone (degeneracy_surjection n d) mu)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[abstract_action; abstract_simplex; absm_degeneracy;
    absm_simplex; degeneracy_length; degeneracy_surjection; FILTER;
    list_length; LENGTH; INT_SUB_RZERO; GSYM identity_monotone] THEN
  ASM_SIMP_TAC[COMPOSE_MONOTONE_IDENTITY]);;

(* a monotone surjection mu onto [n] acts on an abstract n-simplex as
   the degeneracy of its repeats *)
let ACTION_SURJECTION_DEGENERATE = prove
 (`!X n a mu.
     valid_simplicial_set X /\ abstract_member X n a /\
     monotone_list n mu /\ surjective_onto n mu
     ==> abstract_action X n a mu =
         degenerate (Dgop (monotone_repeats (&0) mu)) a`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:int`; `mu:int list`] SURJECTION_REPEATS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
    [GSYM th]) THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `a:abstract_simplex`]
    ACTION_ELEMENTARY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MATCH_MP_TAC o last o CONJUNCTS) THEN
  ASM_REWRITE_TAC[degeneracy_length] THEN INT_ARITH_TAC);;

(* a term (mu', nu') of E^(k)_(p,q) on (left, right) = (Absm d1 x1,
   Absm d2 x2): zero when the condition of shih_block_terms holds, and
   otherwise the generator that shih_block_terms writes, a member of
   X x Y *)
let SHIH_BLOCK_TERM = prove
 (`!X Y k p q d1 x1 d2 x2 mu nu mu' nu'.
     valid_simplicial_set X /\ valid_simplicial_set Y /\
     abstract_member X (&k + p) (Absm (Dgop d1) x1) /\
     abstract_member Y (&k + q) (Absm (Dgop d2) x2) /\
     shuffle_pair p q mu nu /\
     mu' = APPEND (list_init (&k) (\i. i)) (MAP (\v. v + &k) mu) /\
     nu' = APPEND (list_init (&k) (\i. i)) (MAP (\v. v + &k) nu)
     ==> ((degeneracy_top (Dgop d1) >= &k \/
           degeneracy_top (Dgop d2) >= &k \/
           ~disjoint_degeneracies (Dgop d1) (Dgop d2))
          ==> pair_frag (abstract_action X (&k + p) (Absm (Dgop
            d1) x1) mu')
                (abstract_action Y (&k + q) (Absm (Dgop d2) x2) nu') =
              frag_0) /\
         (~(degeneracy_top (Dgop d1) >= &k \/
            degeneracy_top (Dgop d2) >= &k \/
            ~disjoint_degeneracies (Dgop d1) (Dgop d2))
          ==> abstract_action X (&k + p) (Absm (Dgop d1) x1) mu' =
              degenerate (Dgop (monotone_repeats (&0) mu'))
                (Absm (Dgop d1) x1) /\
              abstract_action Y (&k + q) (Absm (Dgop d2) x2) nu' =
              degenerate (Dgop (monotone_repeats (&0) nu'))
                (Absm (Dgop d2) x2) /\
              pair_frag (abstract_action X (&k + p) (Absm (Dgop
                d1) x1) mu')
                (abstract_action Y (&k + q) (Absm (Dgop d2) x2) nu') =
              frag_of (Gmsm (Crpr
                (abstract_action X (&k + p) (Absm (Dgop d1) x1) mu')
                (abstract_action Y (&k + q) (Absm (Dgop d2) x2) nu')))
                  /\
              simplicial_member (product_set X Y) ((&k + p) + q)
                (Crpr (abstract_action X (&k + p) (Absm (Dgop
                  d1) x1) mu')
                   (abstract_action Y (&k + q) (Absm (Dgop d2)
                     x2) nu')))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ABSTRACT_MEMBER_ABSM] THEN
    STRIP_TAC THEN
  MP_TAC(SPECL [`k:num`; `p:int`; `q:int`; `mu:int list`; `nu:int list`;
    `d1:int list`; `d2:int list`] SHIH_BLOCK_CONDITION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[shuffle_pair]) THEN
  ABBREV_TAC `mu' = APPEND (list_init (&k) (\i. i))
                      (MAP (\v. v + &k) mu)` THEN
  ABBREV_TAC `nu' = APPEND (list_init (&k) (\i. i))
                      (MAP (\v. v + &k) nu)` THEN
  MP_TAC(SPECL [`k:num`; `p:int`;
    `mu:int list`] SHIFTED_LIST_SURJECTION)
  THEN MP_TAC(SPECL [`k:num`; `q:int`; `nu:int list`]
    SHIFTED_LIST_SURJECTION) THEN
  MP_TAC(SPECL [`k:num`; `mu:int list`] (CONJUNCT1
    SHIFTED_LIST_EL)) THEN
  MP_TAC(SPECL [`k:num`; `nu:int list`] (CONJUNCT1
    SHIFTED_LIST_EL)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `list_length (mu':int list) = ((&k + p) + q) + &1 /\
                list_length (nu':int list) = ((&k + p) + q) + &1`
    STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[list_length; GSYM INT_OF_NUM_ADD] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[list_length]) THEN
      ASM_REWRITE_TAC[] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= &k + p /\ &0 <= &k + q` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`&k + p`; `mu':int list`; `0`] MONOTONE_LIST_EL_RANGE)
    THEN MP_TAC(SPECL [`&k + q`; `nu':int list`; `0`]
      MONOTONE_LIST_EL_RANGE) THEN
    SUBGOAL_THEN `0 < LENGTH (mu':int list)
      /\ 0 < LENGTH (nu':int list)`
      (fun th -> REWRITE_TAC[th]) THENL
     [ASM_MESON_TAC[monotone_list; LENGTH_EQ_NIL; LT_NZ];
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`&k + p`; `d1:int list`] DEGENERACY_SURJECTION) THEN
  MP_TAC(SPECL [`&k + q`; `d2:int list`] DEGENERACY_SURJECTION) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `pi1 = degeneracy_surjection (&k + p) (Dgop d1)` THEN
  ABBREV_TAC `pi2 = degeneracy_surjection (&k + q) (Dgop d2)` THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
    `monotone_list ((&k + p) - list_length (d1:int list))
       (compose_monotone pi1 mu') /\
     surjective_onto ((&k + p) - list_length (d1:int list))
       (compose_monotone pi1 mu') /\
     monotone_list ((&k + q) - list_length (d2:int list))
       (compose_monotone pi2 nu') /\
     surjective_onto ((&k + q) - list_length (d2:int list))
       (compose_monotone pi2 nu')`
    STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    TRY(MATCH_MP_TAC MONOTONE_LIST_COMPOSE THEN
        ASM_REWRITE_TAC[INT_ARITH `(x + &1) - &1 = x`] THEN NO_TAC) THEN
    MATCH_MP_TAC COMPOSE_SURJECTIVE THEN
    ASM_MESON_TAC[monotone_list; ALL_IMP];
    ALL_TAC] THEN
  MP_TAC(SPECL [`X:simplicial_set`; `&k + p`; `Dgop d1`; `x1:simplex`;
    `mu':int list`] ACTION_ABSM_COMPOSE) THEN
  MP_TAC(SPECL [`Y:simplicial_set`; `&k + q`; `Dgop d2`; `x2:simplex`;
    `nu':int list`] ACTION_ABSM_COMPOSE) THEN
  ASM_REWRITE_TAC[degeneracy_length] THEN
  DISCH_THEN(LABEL_TAC "eqY") THEN DISCH_THEN(LABEL_TAC "eqX") THEN
  CONJ_TAC THENL
   [DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(CONJUNCT1 EVAL_DEGENERATE_TERMS) THEN
    ASM_REWRITE_TAC[LIST_LENGTH_COMPOSE; abstract_simplex;
      ABSTRACT_MEMBER_ABSM; degeneracy_valid; degeneracy_length;
      list_length; LENGTH; INT_SUB_RZERO] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[degeneracy_length; list_length]) THEN
    ASM_REWRITE_TAC[decreasing_nonnegative];
    DISCH_TAC] THEN
  MP_TAC(SPECL [`X:simplicial_set`; `&k + p`; `Absm (Dgop d1) x1`;
    `mu':int list`] ACTION_SURJECTION_DEGENERATE) THEN
  MP_TAC(SPECL [`Y:simplicial_set`; `&k + q`; `Absm (Dgop d2) x2`;
    `nu':int list`] ACTION_SURJECTION_DEGENERATE) THEN
  MP_TAC(SPECL [`X:simplicial_set`; `&k + p`; `Absm (Dgop d1) x1`;
    `mu':int list`] ACTION_MEMBER) THEN
  MP_TAC(SPECL [`Y:simplicial_set`; `&k + q`; `Absm (Dgop d2) x2`;
    `nu':int list`] ACTION_MEMBER) THEN
  ASM_REWRITE_TAC[ABSTRACT_MEMBER_ABSM;
    INT_ARITH `((x:int) + &1) - &1 = x`] THEN
  REPEAT(DISCH_THEN ASSUME_TAC) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[PRODUCT_SET_PARTS; injectivity "simplex"] THEN
  REWRITE_TAC[RIGHT_EXISTS_AND_THM; UNWIND_THM1] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[degeneracy_length]) THEN
  MP_TAC(SPECL [`X:simplicial_set`; `(&k + p) - list_length
    (d1:int list)`;
    `x1:simplex`; `compose_monotone pi1 mu'`] ACTION_SURJECTION) THEN
  MP_TAC(SPECL [`Y:simplicial_set`; `(&k + q) - list_length
    (d2:int list)`;
    `x2:simplex`; `compose_monotone pi2 nu'`] ACTION_SURJECTION) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN SUBST_ALL_TAC) THEN
  REMOVE_THEN "eqX" SUBST_ALL_TAC THEN
    REMOVE_THEN "eqY" SUBST_ALL_TAC THEN
  ASM_REWRITE_TAC[absm_degeneracy] THEN
  SUBGOAL_THEN
    `disjoint_degeneracies
       (Dgop (monotone_repeats (&0) (compose_monotone pi1 mu')))
       (Dgop (monotone_repeats (&0) (compose_monotone pi2 nu')))`
    ASSUME_TAC THENL
   [REWRITE_TAC[disjoint_degeneracies; degeneracy_indices; GSYM EX_MEM;
      MEM_MONOTONE_REPEATS] THEN
    UNDISCH_TAC `~common_repeat (compose_monotone pi1 mu')
                   (compose_monotone pi2 nu')` THEN
    REWRITE_TAC[common_repeat] THEN MESON_TAC[INT_OF_NUM_EQ];
    ALL_TAC] THEN
  ASM_SIMP_TAC[pair_frag; PRODUCT_SIMPLEX_DISJOINT; absm_degeneracy;
    abstract_frag; degeneracy_is_identity] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME
   `abstract_action X ((&k + p) - list_length (d1:int list))
      (abstract_simplex x1) (compose_monotone pi1 mu') =
    Absm (Dgop (monotone_repeats (&0) (compose_monotone pi1 mu'))) x1`;
    ASSUME
   `abstract_action Y ((&k + q) - list_length (d2:int list))
      (abstract_simplex x2) (compose_monotone pi2 nu') =
    Absm (Dgop (monotone_repeats (&0) (compose_monotone pi2 nu'))) x2`])
  THEN ASM_MESON_TAC[absm_degeneracy]);;

(* the claim of the proof of (e): shih_block_terms k left right gives
   (-1)^k times the evaluation of E^(k)_(p,q) on (left, right), and its
   generators are members of C(X x Y) *)
let SHIH_BLOCK_EVAL = prove
 (`!X Y k p q left right.
     valid_simplicial_set X /\ valid_simplicial_set Y /\
     &0 <= p /\ &0 <= q /\
     abstract_member X (&k + p) left /\ abstract_member Y (&k + q) right
     ==> terms_chain
           (shih_block_terms (&k) left right
              (iterated_derivative (&k) (shuffle_operator p q))) =
         frag_cmul (sign_power (&k))
           (product_eval X Y (&k + p) (&k + q)
              (operator_frag
                 (iterated_derivative (&k) (shuffle_operator p q)))
              left right) /\
         (!c g. MEM (c,g)
                  (shih_block_terms (&k) left right
                     (iterated_derivative (&k) (shuffle_operator p q)))
                ==> complex_member (chains (product_set X Y))
                      ((&k + p) + q) g)`,
  REPEAT GEN_TAC THEN
  MAP_EVERY (fun t -> STRUCT_CASES_TAC(SPEC t ABSM_CASES))
    [`left:abstract_simplex`; `right:abstract_simplex`] THEN
  MAP_EVERY (fun t -> STRUCT_CASES_TAC(SPEC t DGOP_CASES))
    [`d:degeneracy`; `d':degeneracy`] THEN
  STRIP_TAC THEN
  REWRITE_TAC[shih_block_terms] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  REWRITE_TAC[product_eval; FRAG_EXTEND_OPERATOR_FRAG] THEN
  COND_CASES_TAC THENL
   [REWRITE_TAC[terms_chain; MEM] THEN
    MATCH_MP_TAC(MESON[FRAG_MODULE `frag_cmul c (frag_0:A
      frag) = frag_0`]
      `x:A frag = frag_0 ==> frag_0 = frag_cmul c x`) THEN
    MATCH_MP_TAC ITLIST_FRAG_SUM_ZERO THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`c:int`; `mu':int list`; `nu':int list`] THEN
    DISCH_THEN(MP_TAC o MATCH_MP MEM_ITERATED_DERIVATIVE) THEN
    DISCH_THEN(X_CHOOSE_THEN `mu:int list` (X_CHOOSE_THEN `nu:int list`
      STRIP_ASSUME_TAC)) THEN
    MP_TAC(SPECL [`p:int`; `q:int`; `c:int`; `mu:int list`;
      `nu:int list`]
      SHUFFLE_OPERATOR_TERMS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`X:simplicial_set`; `Y:simplicial_set`;
      `k:num`; `p:int`;
      `q:int`; `l:int list`; `y:simplex`; `l':int list`; `y':simplex`;
      `mu:int list`; `nu:int list`; `mu':int list`; `nu':int list`]
      SHIH_BLOCK_TERM) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
    CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  REWRITE_TAC[TERMS_CHAIN_MAP; FRAG_CMUL_ITLIST_SUM; MEM_MAP] THEN
  REWRITE_TAC[FORALL_PAIR_THM; EXISTS_PAIR_THM] THEN
  SUBGOAL_THEN
    `!c mu' nu'.
       MEM (c,(mu',nu'))
         (iterated_derivative (&k) (shuffle_operator p q))
       ==> abstract_action X (&k + p) (Absm (Dgop l) y) mu' =
           degenerate (Dgop (monotone_repeats (&0) mu'))
             (Absm (Dgop l) y) /\
           abstract_action Y (&k + q) (Absm (Dgop l') y') nu' =
           degenerate (Dgop (monotone_repeats (&0) nu'))
             (Absm (Dgop l') y') /\
           pair_frag (abstract_action X (&k + p) (Absm (Dgop l) y) mu')
             (abstract_action Y (&k + q) (Absm (Dgop l') y') nu') =
           frag_of (Gmsm (Crpr
             (abstract_action X (&k + p) (Absm (Dgop l) y) mu')
             (abstract_action Y (&k + q) (Absm (Dgop l') y') nu'))) /\
           simplicial_member (product_set X Y) ((&k + p) + q)
             (Crpr (abstract_action X (&k + p) (Absm (Dgop l) y) mu')
                (abstract_action Y (&k + q) (Absm (Dgop l') y') nu'))`
    ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`c:int`; `mu':int list`; `nu':int list`] THEN
    DISCH_THEN(MP_TAC o MATCH_MP MEM_ITERATED_DERIVATIVE) THEN
    DISCH_THEN(X_CHOOSE_THEN `mu:int list` (X_CHOOSE_THEN `nu:int list`
      STRIP_ASSUME_TAC)) THEN
    MP_TAC(SPECL [`p:int`; `q:int`; `c:int`; `mu:int list`;
      `nu:int list`]
      SHUFFLE_OPERATOR_TERMS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`X:simplicial_set`; `Y:simplicial_set`;
      `k:num`; `p:int`;
      `q:int`; `l:int list`; `y:simplex`; `l':int list`; `y':simplex`;
      `mu:int list`; `nu:int list`; `mu':int list`; `nu':int list`]
      SHIH_BLOCK_TERM) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ITLIST_FRAG_SUM_EQ THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`c:int`; `mu':int list`; `nu':int list`] THEN
    DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o C MATCH_MP th)) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[multiply_int] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    CONV_TAC FRAG_MODULE;
    REPEAT GEN_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `c':int` (X_CHOOSE_THEN `mu':int list`
      (X_CHOOSE_THEN `nu':int list` STRIP_ASSUME_TAC))) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`c':int`; `mu':int list`;
      `nu':int list`]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[PAIR_EQ]) THEN
    ASM_REWRITE_TAC[CHAINS_MEMBER] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    ASM_MESON_TAC[]]);;

(* the derivative of a monotone list into [n] is one into [n + 1] *)
let DERIVATIVE_MONOTONE_LIST = prove
 (`!n mu. monotone_list n mu
          ==> monotone_list (n + &1) (derivative_monotone mu)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `0 < LENGTH (mu:int list)` ASSUME_TAC THENL
   [ASM_MESON_TAC[monotone_list; LENGTH_EQ_NIL; LT_NZ]; ALL_TAC] THEN
  MP_TAC(SPECL [`n:int`; `mu:int list`;
    `0`] MONOTONE_LIST_EL_RANGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [monotone_list]) THEN
  REWRITE_TAC[monotone_list; derivative_monotone; NOT_CONS_NIL; ALL;
    ALL_MAP; o_DEF; LENGTH; LENGTH_MAP] THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [INT_ARITH_TAC;
    ASM_ARITH_TAC;
    UNDISCH_TAC `ALL (\v. &0 <= v /\ v <= n) mu` THEN
    MATCH_MP_TAC MONO_ALL THEN INT_ARITH_TAC;
    INDUCT_TAC THEN REWRITE_TAC[EL; HD; TL; LT_SUC] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[EL_MAP; ARITH_RULE `SUC i < n ==> i < n`] THEN
    REWRITE_TAC[GSYM EL] THEN ASM_SIMP_TAC[EL_MAP; GSYM EL] THEN
    ASM_SIMP_TAC[INT_LE_RADD] THEN ASM_ARITH_TAC]);;

(* a monotone mu into [n]: 0, ..., k - 1, k + mu is monotone into
   [k + n] *)
let SHIFTED_MONOTONE_LIST = prove
 (`!k n mu.
     monotone_list n mu
     ==> monotone_list (&k + n)
           (APPEND (list_init (&k) (\i. i)) (MAP (\v. v + &k) mu))`,
  INDUCT_TAC THENL
   [REWRITE_TAC[list_init; INT_LT_REFL; NUM_OF_INT_OF_NUM;
     list_init_num;
      APPEND; INT_ADD_RID; INT_ADD_LID; MAP_ID];
    REWRITE_TAC[GSYM DERIVATIVE_SHIFTED_LIST] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[GSYM INT_OF_NUM_SUC;
      INT_ARITH `(&k + &1) + n = (&k + n) + &1`] THEN
    MATCH_MP_TAC DERIVATIVE_MONOTONE_LIST THEN ASM_SIMP_TAC[]]);;

(* the k-th derivative of an operator of type (m1, m2) -> (n1, n2) has
   type (k + m1, k + m2) -> (k + n1, k + n2) *)
let ITERATED_DERIVATIVE_OPERATOR_TYPE = prove
 (`!k m1 m2 n1 n2 theta.
     operator_type m1 m2 n1 n2 theta
     ==> operator_type (&k + m1) (&k + m2) (&k + n1) (&k + n2)
           (iterated_operator_derivative k theta)`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[INT_ADD_SYM] THEN
  MATCH_MP_TAC ITERATED_DERIVATIVE_TYPE THEN ASM_REWRITE_TAC[]);;
(* the k-th derivative of the shuffle family, at (a, b), has type
   (a + b - k, a + b - k) -> (a, b) *)
let SHIH_FAMILY_TYPE = prove
 (`!k a b.
     operator_type ((a + b) - &k) ((a + b) - &k) a b
       (iterated_family_derivative k shuffle_family a b)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ITERATED_FAMILY_DERIVATIVE_AT] THEN
  MP_TAC(SPEC `k:num` (MATCH_MP ITERATED_DERIVATIVE_OPERATOR_TYPE
    (SPECL [`a - &k`; `b - &k`] SHUFFLE_FAMILY_OPERATOR_TYPE))) THEN
  REWRITE_TAC[INT_ARITH `&k + (a - &k) + (b - &k) = (a + b) - &k`;
    INT_ARITH `&k + (a - &k) = a`]);;

(* the k-th derivative of the shuffle family fits every operator *)
let FITS_SHIH_FAMILY = prove
 (`!k theta. operator_fits theta (iterated_family_derivative k
                                    shuffle_family)`,
  REWRITE_TAC[operator_fits] THEN MESON_TAC[SHIH_FAMILY_TYPE;
    operator_type]);;

(* theta . Phi for a sum theta over a list *)
let OPERATOR_THEN_ITLIST_SUM = prove
 (`!(g:A->(int list#int list)frag) phi l.
     operator_then (ITLIST (\i c. frag_add (g i) c) l frag_0) phi =
     ITLIST (\i c. frag_add (operator_then (g i) phi) c) l frag_0`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[ITLIST; OPERATOR_CALCULUS_LINEAR]);;

(* the evaluation of a sum over a list *)
let PRODUCT_EVAL_ITLIST_SUM = prove
 (`!X Y p q (g:A->(int list#int list)frag) l u v.
     product_eval X Y p q (ITLIST (\i c. frag_add (g i) c) l
       frag_0) u v =
     ITLIST (\i c. frag_add (product_eval X Y p q (g i) u v)
       c) l frag_0`,
  REWRITE_TAC[product_eval; FRAG_EXTEND_ITLIST_SUM]);;

(* the repeats of a list_init *)
let REPEATS_AT_LIST_INIT = prove
 (`!m (f:int->int) t.
     &(SUC t) < m
     ==> (repeats_at (list_init m f) t <=> f (&t) = f (&t + &1))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[repeats_at] THEN
  SUBGOAL_THEN `&0 <= m` ASSUME_TAC THENL
   [UNDISCH_TAC `&(SUC t) < m` THEN INT_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `SUC t < LENGTH (list_init m (f:int->int))` ASSUME_TAC
  THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN ASM_SIMP_TAC[LENGTH_LIST_INIT];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&t < m` ASSUME_TAC THENL
   [UNDISCH_TAC `&(SUC t) < m` THEN
     REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN
    INT_ARITH_TAC;
    ASM_SIMP_TAC[EL_LIST_INIT; INT_OF_NUM_SUC]]);;

(* rho_(k,p) = shih_right n k p is a monotone list [n + 1 - p] -> [n] *)
let SHIH_RIGHT_FACTS = prove
 (`!n k p.
     &1 <= k /\ k <= n /\ &0 <= p /\ p <= (n + &1) - k
     ==> monotone_list n (shih_right n k p) /\
         list_length (shih_right n k p) = (n + &2) - p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[shih_right] THEN
  MATCH_MP_TAC MONOTONE_LIST_INIT_RANGE THEN
  REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;
    GEN_TAC THEN STRIP_TAC THEN BETA_TAC THEN
    COND_CASES_TAC THEN ASM_ARITH_TAC;
    GEN_TAC THEN STRIP_TAC THEN BETA_TAC THEN
    REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC]);;

(* a . lambda_(k,p) is s_(k-1) of the front (k + p - 1)-face of a, the
   left argument of the block (k, p) of shih_homotopy *)
let SHIH_LEFT_ACTION = prove
 (`!X n a k p.
     valid_simplicial_set X /\ abstract_member X n a /\
     &1 <= k /\ &1 <= p /\ (k + p) - &1 <= n
     ==> abstract_action X n a (degeneracy_monotone ((k + p) - &1)
                                  (k - &1)) =
         degenerate_once (k - &1)
           (list_nth (front_faces X n a) (n - ((k + p) - &1)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `a:abstract_simplex`;
    `(k + p) - &1`] FRONT_FACES_ACTION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`n:int`; `(k + p) - &1`] IDENTITY_MONOTONE_FACTS) THEN
  MP_TAC(SPECL [`(k + p) - &1`; `(k + p) - &1`; `k - &1`]
    DEGENERACY_MONOTONE_FACTS) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `a:abstract_simplex`;
    `identity_monotone ((k + p) - &1)`] ACTION_MEMBER) THEN
  ASM_REWRITE_TAC[INT_ARITH `(x + &1) - &1 = x`] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`X:simplicial_set`; `(k + p) - &1`;
    `abstract_action X n a (identity_monotone ((k + p) - &1))`]
    ACTION_ELEMENTARY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `k - &1` o CONJUNCT1 o CONJUNCT2 o
    CONJUNCT2) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `a:abstract_simplex`;
    `identity_monotone ((k + p) - &1)`;
    `degeneracy_monotone ((k + p) - &1) (k - &1)`] ACTION_COMPOSE) THEN
  ASM_REWRITE_TAC[INT_ARITH `(x + &1) - &1 = x`] THEN
  DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[COMPOSE_MONOTONE_IDENTITY]);;

(* b . rho_(k,p) is d_k^(p-1) b, the right argument of the block (k, p)
   of shih_homotopy *)
let SHIH_RIGHT_ACTION = prove
 (`!Y n b k p.
     valid_simplicial_set Y /\ abstract_member Y n b /\
     &1 <= k /\ &1 <= p /\ p <= (n + &1) - k
     ==> abstract_action Y n b (shih_right n k p) =
         list_nth (iterated_faces Y k n (n - k) b) (p - &1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`Y:simplicial_set`; `k:int`; `n:int`; `n - k`;
    `b:abstract_simplex`; `p - &1`] ITERATED_FACES_ACTION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[shih_right] THEN
  REWRITE_TAC[INT_ARITH `(n + &1) - (p - &1) = (n + &2) - p`;
    INT_ARITH `t + p - &1 = (t + p) - &1`]);;

(* the terms of the k-th derivative of the shuffle family at (a, b) *)
let SHIH_FAMILY_TERMS = prove
 (`!k a b phi1 phi2.
     (phi1,phi2) IN
       frag_support (iterated_family_derivative k shuffle_family a b) /\
     &k <= a /\ &k <= b
     ==> ?mu nu. shuffle_pair (a - &k) (b - &k) mu nu /\
                 phi1 = APPEND (list_init (&k) (\i. i))
                          (MAP (\v. v + &k) mu) /\
                 phi2 = APPEND (list_init (&k) (\i. i))
                          (MAP (\v. v + &k) nu)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ITERATED_FAMILY_DERIVATIVE_AT; ITERATED_DERIVATIVE_EXTEND]
  THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[SUBSET]
    FRAG_SUPPORT_FRAG_EXTEND)) THEN
  REWRITE_TAC[IN_UNIONS; IN_ELIM_THM; EXISTS_PAIR_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:(int list#int list)->bool` MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `x:int list` (X_CHOOSE_THEN
    `y:int list` STRIP_ASSUME_TAC)) MP_TAC) THEN
  ASM_REWRITE_TAC[FRAG_SUPPORT_OF; IN_SING; PAIR_EQ] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`x:int list`; `y:int list`] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP (last (CONJUNCTS
    OPERATOR_FRAG_LISTS)) o
    REWRITE_RULE[shuffle_family]) THEN
  DISCH_THEN(X_CHOOSE_TAC `c:int`) THEN
  MP_TAC(SPECL [`a - &k`; `b - &k`; `c:int`; `x:int list`; `y:int list`]
    SHUFFLE_OPERATOR_TERMS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[]]);;

(* the evaluation of a multiple *)
let PRODUCT_EVAL_CMUL = prove
 (`!X Y p q c theta u v.
     product_eval X Y p q (frag_cmul c theta) u v =
     frag_cmul c (product_eval X Y p q theta u v)`,
  REWRITE_TAC[product_eval; FRAG_EXTEND_CMUL]);;

(* the block p = 0 of the unrolled homotopy vanishes: lambda_(k,0) and
   rho_(k,0) repeat at k - 1, where the terms of E^(k)_(0,q) step from
   k - 1 to k *)
let SHIH_BLOCK_ZERO = prove
 (`!X Y n k a b.
     valid_simplicial_set X /\ valid_simplicial_set Y /\
     abstract_member X n a /\ abstract_member Y n b /\
     &1 <= &k /\ &k <= n
     ==> product_eval X Y n n
           (operator_then
              (frag_of (degeneracy_monotone ((&k + &0) - &1) (&k - &1),
                        shih_right n (&k) (&0)))
              (iterated_family_derivative k shuffle_family)) a b =
         frag_0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:int`; `(&k + &0) - &1`; `&k - &1`]
    DEGENERACY_MONOTONE_FACTS) THEN
  MP_TAC(SPECL [`n:int`; `&k:int`; `&0:int`] SHIH_RIGHT_FACTS) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  MATCH_MP_TAC(CONJUNCT1 EVAL_ZERO_TERMS) THEN
  EXISTS_TAC `n + &1` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC OPERATOR_THEN_TYPE THEN
    MAP_EVERY EXISTS_TAC [`&k:int`; `n + &1`] THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[operator_type; FRAG_SUPPORT_OF; IN_SING; PAIR_EQ]
      THEN REPEAT GEN_TAC THEN
        DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      MP_TAC(SPECL [`k:num`; `&k:int`; `n + &1`] SHIH_FAMILY_TYPE) THEN
      REWRITE_TAC[INT_ARITH `(k + n + &1) - k = n + &1`]];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`alpha:int list`; `beta:int list`] THEN
  DISCH_THEN(MP_TAC o MATCH_MP FRAG_SUPPORT_OPERATOR_THEN) THEN
  REWRITE_TAC[FRAG_SUPPORT_OF; IN_SING; PAIR_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `a1:int list` (X_CHOOSE_THEN `b1:int list`
    (X_CHOOSE_THEN `phi1:int list` (X_CHOOSE_THEN `phi2:int list`
      MP_TAC)))) THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check
    (is_var o lhs o concl))) THEN
  POP_ASSUM MP_TAC THEN
  ASM_REWRITE_TAC[INT_ARITH `((k + &0) - &1 + &2) - &1 = k`;
    INT_ARITH `((n + &2) - &0) - &1 = n + &1`] THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`k:num`; `&k:int`; `n + &1`; `phi1:int list`;
    `phi2:int list`] SHIH_FAMILY_TERMS) THEN
  ASM_REWRITE_TAC[INT_LE_REFL] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `mu:int list` (X_CHOOSE_THEN `nu:int list`
    (CONJUNCTS_THEN2 MP_TAC (CONJUNCTS_THEN SUBST1_TAC)))) THEN
  REWRITE_TAC[shuffle_pair] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`&k - &k`; `mu:int list`] SURJECTIVE_HEAD_ZERO) THEN
  MP_TAC(SPECL [`(n + &1) - &k`;
    `nu:int list`] SURJECTIVE_HEAD_ZERO) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `0 < LENGTH (mu:int list) /\ 0 < LENGTH (nu:int list)`
    STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[monotone_list; LENGTH_EQ_NIL; LT_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `?j. k = SUC j` (X_CHOOSE_THEN `j:num` SUBST_ALL_TAC)
  THENL
   [EXISTS_TAC `k - 1` THEN UNDISCH_TAC `&1 <= &k` THEN
    REWRITE_TAC[INT_OF_NUM_LE] THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[common_repeat] THEN EXISTS_TAC `j:num` THEN
  CONJ_TAC THEN MATCH_MP_TAC(CONJUNCT2 REPEATS_AT_COMPOSE) THEN
  ASM_SIMP_TAC[CONJUNCT1 SHIFTED_LIST_EL; CONJUNCT2 SHIFTED_LIST_EL;
    ARITH_RULE `0 < n ==> SUC j < SUC j + n /\ j < SUC j + n`;
    ARITH_RULE `j < SUC j /\ ~(SUC j < SUC j) /\ SUC j - SUC j = 0`;
    INT_POS; NUM_OF_INT_OF_NUM] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_SUC; INT_ADD_LID] THEN
  REWRITE_TAC[degeneracy_monotone; shih_right] THEN
  W(fun (_,w) -> MP_TAC(PART_MATCH (lhs o rand) REPEATS_AT_LIST_INIT
    w)) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN
  (ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC]) THEN
  REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC);;

(* (e) shih_homotopy is h_n *)
let SHIH_HOMOTOPY_EVAL = prove
 (`!X Y n u v.
     valid_simplicial_set X /\ valid_simplicial_set Y /\
     abstract_member X n u /\ abstract_member Y n v
     ==> map_frag (shih_homotopy X Y (chains (product_set X Y))) n
           (pair_frag u v) =
         product_eval X Y n n (shih_recursion n) u v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `abstract_is_degenerate (product_simplex u v)` THENL
   [ASM_SIMP_TAC[pair_frag; ABSTRACT_FRAG_DEGENERATE; MAP_FRAG_ADDITIVE;
      DEGENERATE_PAIR_EVAL];
    ALL_TAC] THEN
  MP_TAC(SPECL [`X:simplicial_set`; `Y:simplicial_set`; `n:int`;
    `u:abstract_simplex`; `v:abstract_simplex`]
      NONDEGENERATE_PAIR_FRAG) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 <= n` ASSUME_TAC THENL
   [ASM_MESON_TAC[ABSTRACT_MEMBER_DIMENSION]; ALL_TAC] THEN
  REWRITE_TAC[map_frag; FRAG_EXTEND_OF; shih_homotopy;
    map_on_generators; APPLY_MAP_ACTION] THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF; APPLY_MAP_ACTION] THEN
  W(fun (_,w) -> MP_TAC(ISPECL [`\n:int g:generator. T`; `n + &1`;
    rand(rand(lhs w))] COMBINATION_OF_TERMS)) THEN
  REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  REWRITE_TAC[TERMS_CHAIN_CONCAT_MAP] THEN
  ASM_SIMP_TAC[SHIH_UNROLLED; PRODUCT_EVAL_ITLIST_SUM;
    PRODUCT_EVAL_CMUL]
  THEN MATCH_MP_TAC ITLIST_FRAG_SUM_EQ THEN
  REWRITE_TAC[MEM_LIST_INIT_SHIFT] THEN X_GEN_TAC `k:int` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `?K. k = &K` (X_CHOOSE_THEN `K:num` SUBST_ALL_TAC) THENL
   [REWRITE_TAC[INT_OF_NUM_EXISTS] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[NUM_OF_INT_OF_NUM] THEN
  MP_TAC(ISPECL
   [`frag_of (degeneracy_monotone n (&K - &1),
              degeneracy_monotone n (&K - &1))`;
    `\p:int q:int. iterated_operator_derivative K
                 (aw_operator ((n + &1) - &K))`;
    `iterated_family_derivative K shuffle_family`]
      OPERATOR_THEN_ASSOC) THEN
  REWRITE_TAC[FITS_SHIH_FAMILY] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(SPECL [`n:int`; `&K:int`] SHIH_BLOCKS_OPERATOR) THEN
  ASM_REWRITE_TAC[NUM_OF_INT_OF_NUM] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[OPERATOR_THEN_ITLIST_SUM; PRODUCT_EVAL_ITLIST_SUM] THEN
  SUBGOAL_THEN `list_init ((n + &2) - &K) (\p:int. p) =
                CONS (&0) (list_init ((n + &1) - &K) (\i. i + &1))`
    SUBST1_TAC THENL
   [MP_TAC(SPEC `(n + &1) - &K` LIST_INIT_ID_CONS) THEN
    REWRITE_TAC[INT_ARITH `((n + &1) - k) + &1 = (n + &2) - k`] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[ITLIST; SHIH_BLOCK_ZERO] THEN
  REWRITE_TAC[FRAG_MODULE `frag_add frag_0 (x:A frag) = x`;
    FRAG_CMUL_ITLIST_SUM] THEN
  MATCH_MP_TAC ITLIST_FRAG_SUM_EQ THEN
  REWRITE_TAC[MEM_LIST_INIT_SHIFT] THEN X_GEN_TAC `p:int` THEN
  STRIP_TAC THEN BETA_TAC THEN
  MP_TAC(SPECL [`n:int`; `(&K + p) - &1`; `&K - &1`]
    DEGENERACY_MONOTONE_FACTS) THEN
  MP_TAC(SPECL [`n:int`; `&K:int`; `p:int`] SHIH_RIGHT_FACTS) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`X:simplicial_set`; `Y:simplicial_set`;
    `n:int`; `n:int`;
    `frag_of (degeneracy_monotone ((&K + p) - &1) (&K - &1),
              shih_right n (&K) p)`;
    `iterated_family_derivative K shuffle_family`;
    `u:abstract_simplex`; `v:abstract_simplex`] EVAL_OPERATOR_THEN) THEN
  ASM_REWRITE_TAC[FITS_SHIH_FAMILY; operator_into; FRAG_SUPPORT_OF;
    IN_SING; PAIR_EQ] THEN
  ANTS_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(SUBST1_TAC o CONJUNCT1)] THEN
  REWRITE_TAC[FRAG_EXTEND_OF] THEN
    CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  ASM_REWRITE_TAC[ITERATED_FAMILY_DERIVATIVE_AT; shuffle_family;
    GSYM(el 2 (CONJUNCTS OPERATOR_FRAG_LISTS))] THEN
  REWRITE_TAC[INT_ARITH `((k + p) - &1 + &2) - &1 = k + p`;
    INT_ARITH `((n + &2) - p) - &1 = &K + (n + &1) - &K - p`;
    INT_ARITH `(k + p) - k = p:int`] THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `u:abstract_simplex`;
    `degeneracy_monotone ((&K + p) - &1) (&K - &1)`] ACTION_MEMBER) THEN
  MP_TAC(SPECL [`Y:simplicial_set`; `n:int`; `v:abstract_simplex`;
    `shih_right n (&K) p`] ACTION_MEMBER) THEN
  ASM_REWRITE_TAC[INT_ARITH `((k + p) - &1 + &2) - &1 = k + p`;
    INT_ARITH `((n + &2) - p) - &1 = &K + (n + &1) - &K - p`] THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `u:abstract_simplex`;
    `&K:int`; `p:int`] SHIH_LEFT_ACTION) THEN
  MP_TAC(SPECL [`Y:simplicial_set`; `n:int`; `v:abstract_simplex`;
    `&K:int`; `p:int`] SHIH_RIGHT_ACTION) THEN
  SUBGOAL_THEN `(&K + p) - &1 <= n` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ASM_REWRITE_TAC[]] THEN
  REPEAT(DISCH_THEN SUBST_ALL_TAC) THEN
  MP_TAC(SPECL [`X:simplicial_set`; `Y:simplicial_set`;
    `K:num`; `p:int`;
    `(n + &1) - &K - p`;
    `degenerate_once (&K - &1)
       (list_nth (front_faces X n u) (n - ((&K + p) - &1)))`;
    `list_nth (iterated_faces Y (&K) n (n - &K) v) (p - &1)`]
    SHIH_BLOCK_EVAL) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[]]);;

(* a combination of terms whose generators are members is in C_n *)
let COMBINATION_OF_TERMS_IN = prove
 (`!m n l. (!a g. MEM (a,g) l ==> m n g)
           ==> combination_in m n (combination_of_terms n l)`,
  MESON_TAC[COMBINATION_OF_TERMS]);;

(* the term of alexander_whitney for one p is a tensor of the two
   faces, when both are non-degenerate *)
let AW_TERM_MEM = prove
 (`!p q a b c g.
     MEM (c,g)
       (match (a,b) with
          (Absm (Dgop []) u,Absm (Dgop []) v) ->
            [(&1,Tnpr (Deg p (Gmsm u)) (Deg q (Gmsm v)))]
        | _ -> [])
     ==> ?u v. a = Absm (Dgop []) u /\ b = Absm (Dgop []) v /\
               g = Tnpr (Deg p (Gmsm u)) (Deg q (Gmsm v))`,
  REPEAT GEN_TAC THEN
  MAP_EVERY (fun t -> STRUCT_CASES_TAC(SPEC t ABSM_CASES))
    [`a:abstract_simplex`; `b:abstract_simplex`] THEN
  MAP_EVERY (fun t -> STRUCT_CASES_TAC(SPEC t DGOP_CASES))
    [`d:degeneracy`; `d':degeneracy`] THEN
  MAP_EVERY (fun t -> STRUCT_CASES_TAC(ISPEC t list_CASES))
    [`l:int list`; `l':int list`] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  REWRITE_TAC[MEM; PAIR_EQ; injectivity "abstract_simplex";
    injectivity "degeneracy"; NOT_CONS_NIL] THEN
  MESON_TAC[]);;

(* a non-degenerate abstract simplex a . mu is a simplex of the
   dimension of the source of mu *)
let ACTION_NONDEGENERATE_MEMBER = prove
 (`!X n a mu u.
     valid_simplicial_set X /\ abstract_member X n a /\
     monotone_list n mu /\ Absm (Dgop []) u = abstract_action X n a mu
     ==> simplicial_member X (list_length mu - &1) u`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `a:abstract_simplex`;
    `mu:int list`] ACTION_MEMBER) THEN
  ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[ABSTRACT_MEMBER_ABSM; degeneracy_length; list_length;
    LENGTH; INT_SUB_RZERO] THEN SIMP_TAC[]);;

(* the abstract simplex of a simplex is a member when the simplex is *)
let ABSTRACT_SIMPLEX_MEMBER = prove
 (`!X n x. abstract_member X n (abstract_simplex x) <=>
           simplicial_member X n x`,
  REWRITE_TAC[abstract_simplex; ABSTRACT_MEMBER_ABSM; degeneracy_valid;
    decreasing_nonnegative; degeneracy_length; list_length; LENGTH;
    INT_SUB_RZERO]);;

(* the three maps are valid, with the sources, targets and degrees of a
   reduction from C(X x Y) to C(X) (x) C(Y) *)
let VALID_EILENBERG_ZILBER_MAPS = prove
 (`!X Y. valid_simplicial_set X /\ valid_simplicial_set Y
         ==> let c = chains (product_set X Y) in
             let t = tensor_product (chains X) (chains Y) in
             valid_map (alexander_whitney X Y c t) /\
             map_source (alexander_whitney X Y c t) = c /\
             map_target (alexander_whitney X Y c t) = t /\
             map_degree (alexander_whitney X Y c t) = &0 /\
             valid_map (eilenberg_maclane t c) /\
             map_source (eilenberg_maclane t c) = t /\
             map_target (eilenberg_maclane t c) = c /\
             map_degree (eilenberg_maclane t c) = &0 /\
             valid_map (shih_homotopy X Y c) /\
             map_source (shih_homotopy X Y c) = c /\
             map_target (shih_homotopy X Y c) = c /\
             map_degree (shih_homotopy X Y c) = &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF; alexander_whitney;
    eilenberg_maclane;
    shih_homotopy] THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF; MAP_ON_GENERATORS_PARTS] THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC VALID_MAP_ON_GENERATORS THEN
  REPEAT GEN_TAC THENL
   [REWRITE_TAC[CHAINS_MEMBER; PRODUCT_SET_PARTS; INT_ADD_RID] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:simplex` (CONJUNCTS_THEN2 SUBST1_TAC
      (X_CHOOSE_THEN `a:abstract_simplex` (X_CHOOSE_THEN
        `b:abstract_simplex` STRIP_ASSUME_TAC)))) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC COMBINATION_OF_TERMS_IN THEN
    REWRITE_TAC[MEM_LIST_CONCAT_MAP; MEM_LIST_INIT_ID] THEN
    REPEAT GEN_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `p:int` (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
      (MP_TAC o MATCH_MP AW_TERM_MEM))) THEN
    DISCH_THEN(X_CHOOSE_THEN `u':simplex` (X_CHOOSE_THEN `v':simplex`
      STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[TENSOR_PRODUCT_CLAUSES; CHAINS_MEMBER;
      injectivity "generator"; UNWIND_THM1] THEN
    SUBGOAL_THEN `p <= n` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [INT_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `a:abstract_simplex`;
      `p:int`] FRONT_FACES_ACTION) THEN
    MP_TAC(SPECL [`Y:simplicial_set`; `n:int`; `b:abstract_simplex`;
      `p:int`] BACK_FACES_ACTION) THEN
    MP_TAC(SPECL [`n:int`; `p:int`] IDENTITY_MONOTONE_FACTS) THEN
    MP_TAC(SPECL [`n:int`; `p:int`] BACK_FACE_MONOTONE) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THENL
     [MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `a:abstract_simplex`;
        `identity_monotone p`; `u':simplex`]
        ACTION_NONDEGENERATE_MEMBER);
      MP_TAC(SPECL [`Y:simplicial_set`; `n:int`; `b:abstract_simplex`;
        `list_init ((n - p) + &1) (\k. p + k)`; `v':simplex`]
        ACTION_NONDEGENERATE_MEMBER)] THEN
    ASM_REWRITE_TAC[INT_ARITH `(x + &1) - &1 = x`];
    DISCH_THEN(fun th -> MP_TAC th THEN STRIP_ASSUME_TAC(MATCH_MP
      (CONJUNCT1(CONJUNCT2 TENSOR_PRODUCT_CLAUSES)) th)) THEN
    ASM_REWRITE_TAC[TENSOR_PRODUCT_CLAUSES; CHAINS_MEMBER] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
      (X_CHOOSE_THEN `x0:simplex` STRIP_ASSUME_TAC)
      (X_CHOOSE_THEN `y0:simplex` STRIP_ASSUME_TAC))) THEN
    ASM_REWRITE_TAC[INT_ADD_RID] THEN
    MATCH_MP_TAC COMBINATION_OF_TERMS_IN THEN
    REWRITE_TAC[MEM_MAP; EXISTS_PAIR_THM] THEN
    CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
    REWRITE_TAC[PAIR_EQ] THEN REPEAT GEN_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `c:int` (X_CHOOSE_THEN `mu:int list`
      (X_CHOOSE_THEN `nu:int list` STRIP_ASSUME_TAC))) THEN
    ASM_REWRITE_TAC[CHAINS_MEMBER; injectivity "generator"; UNWIND_THM1;
      PRODUCT_SET_PARTS; injectivity "simplex"] THEN
    MP_TAC(SPECL [`p:int`; `q:int`; `c:int`; `mu:int list`;
      `nu:int list`]
      SHUFFLE_OPERATOR_TERMS) THEN
    ANTS_TAC THENL
     [ASM_MESON_TAC[ABSTRACT_MEMBER_DIMENSION; ABSTRACT_SIMPLEX_MEMBER];
      DISCH_THEN(fun th -> let sp = CONJUNCT2 th in
        ASSUME_TAC(MATCH_MP SHUFFLE_PAIR_DISJOINT sp) THEN
        STRIP_ASSUME_TAC(REWRITE_RULE[shuffle_pair] sp))] THEN
    MAP_EVERY EXISTS_TAC
     [`Absm (Dgop (monotone_repeats (&0) mu)) x0`;
      `Absm (Dgop (monotone_repeats (&0) nu)) y0`] THEN
    ASM_REWRITE_TAC[absm_degeneracy] THEN
    MP_TAC(SPECL [`X:simplicial_set`; `p:int`; `x0:simplex`;
      `mu:int list`] ACTION_SURJECTION) THEN
    MP_TAC(SPECL [`Y:simplicial_set`; `q:int`; `y0:simplex`;
      `nu:int list`] ACTION_SURJECTION) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
    MP_TAC(SPECL [`X:simplicial_set`; `p:int`; `abstract_simplex x0`;
      `mu:int list`] ACTION_MEMBER) THEN
    MP_TAC(SPECL [`Y:simplicial_set`; `q:int`; `abstract_simplex y0`;
      `nu:int list`] ACTION_MEMBER) THEN
    ASM_REWRITE_TAC[ABSTRACT_SIMPLEX_MEMBER] THEN
    REWRITE_TAC[INT_ARITH `(n + &1) - &1 = n`] THEN SIMP_TAC[];
    REWRITE_TAC[CHAINS_MEMBER; PRODUCT_SET_PARTS] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:simplex` (CONJUNCTS_THEN2 SUBST1_TAC
      (X_CHOOSE_THEN `a:abstract_simplex` (X_CHOOSE_THEN
        `b:abstract_simplex` STRIP_ASSUME_TAC)))) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC COMBINATION_OF_TERMS_IN THEN
    REWRITE_TAC[MEM_LIST_CONCAT_MAP; MEM_LIST_INIT_SHIFT] THEN
    REPEAT GEN_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `k:int` (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
      (X_CHOOSE_THEN `p:int` STRIP_ASSUME_TAC))) THEN
    SUBGOAL_THEN `?K. k = &K` (X_CHOOSE_THEN `K:num`
      SUBST_ALL_TAC) THENL
     [REWRITE_TAC[INT_OF_NUM_EXISTS] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`n:int`; `(&K + p) - &1`; `&K - &1`]
      DEGENERACY_MONOTONE_FACTS) THEN
    MP_TAC(SPECL [`n:int`; `&K:int`; `p:int`] SHIH_RIGHT_FACTS) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
    MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `a:abstract_simplex`;
      `degeneracy_monotone ((&K + p) - &1) (&K - &1)`]
        ACTION_MEMBER) THEN
    MP_TAC(SPECL [`Y:simplicial_set`; `n:int`; `b:abstract_simplex`;
      `shih_right n (&K) p`] ACTION_MEMBER) THEN
    ASM_REWRITE_TAC[INT_ARITH `((k + p) - &1 + &2) - &1 = k + p`;
      INT_ARITH `((n + &2) - p) - &1 = &K + (n + &1) - &K - p`] THEN
    REPEAT DISCH_TAC THEN
    MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `a:abstract_simplex`;
      `&K:int`; `p:int`] SHIH_LEFT_ACTION) THEN
    MP_TAC(SPECL [`Y:simplicial_set`; `n:int`; `b:abstract_simplex`;
      `&K:int`; `p:int`] SHIH_RIGHT_ACTION) THEN
    SUBGOAL_THEN `(&K + p) - &1 <= n` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ASM_REWRITE_TAC[]] THEN
    REPEAT(DISCH_THEN SUBST_ALL_TAC) THEN
    MP_TAC(SPECL [`X:simplicial_set`; `Y:simplicial_set`; `K:num`;
      `p:int`; `(n + &1) - &K - p`;
      `degenerate_once (&K - &1)
         (list_nth (front_faces X n a) (n - ((&K + p) - &1)))`;
      `list_nth (iterated_faces Y (&K) n (n - &K) b) (p - &1)`]
      SHIH_BLOCK_EVAL) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`a':int`;
      `g:generator`] o CONJUNCT2) THEN
    ASM_REWRITE_TAC[INT_ARITH `(k + p) + (n + &1) - k - p = n + &1`]]);;

(* ------------------------------------------------------------------------- *)
(* Theorem "VALID_EILENBERG_ZILBER".                                         *)
(* ------------------------------------------------------------------------- *)

(* the differential of C(X x Y) on the evaluation of theta is the
   evaluation of theta . P (by Lemma "Evaluating composites" (b) and
   (a) of Lemma "Terzo's maps are the operators") *)
let DIFFERENTIAL_ON_PRODUCT_EVAL = prove
 (`!X Y m p q theta u v.
     valid_simplicial_set X /\ valid_simplicial_set Y /\
     abstract_member X p u /\ abstract_member Y q v /\
     operator_type m m p q theta
     ==> SND (complex_of (chains (product_set X Y))) m
           (product_eval X Y p q theta u v) =
         product_eval X Y p q
           (operator_then theta (\a b.
             product_boundary_operator a)) u v`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SND_COMPLEX_OF] THEN
  MATCH_MP_TAC(CONJUNCT1 EVAL_MAP_THEN) THEN EXISTS_TAC `m:int` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP FITS_PRODUCT_FAMILIES) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM SND_COMPLEX_OF] THEN
  ASM_SIMP_TAC[PRODUCT_DIFFERENTIAL_EVAL]);;

(* alexander_whitney on the evaluation of theta is the evaluation of
   theta . AW *)
let AW_ON_PRODUCT_EVAL = prove
 (`!X Y m p q theta u v.
     valid_simplicial_set X /\ valid_simplicial_set Y /\
     abstract_member X p u /\ abstract_member Y q v /\
     operator_type m m p q theta
     ==> map_frag (alexander_whitney X Y (chains (product_set X Y))
                     (tensor_product (chains X) (chains Y))) m
           (product_eval X Y p q theta u v) =
         tensor_eval X Y p q
           (operator_then theta (\a b. aw_operator a)) u v`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[map_frag] THEN
  MATCH_MP_TAC(CONJUNCT1(CONJUNCT2 EVAL_MAP_THEN)) THEN
  EXISTS_TAC `m:int` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP FITS_PRODUCT_FAMILIES) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM map_frag] THEN
    ASM_SIMP_TAC[ALEXANDER_WHITNEY_EVAL]);;

(* shih_homotopy on the evaluation of theta is the evaluation of
   theta . h *)
let SHIH_ON_PRODUCT_EVAL = prove
 (`!X Y m p q theta u v.
     valid_simplicial_set X /\ valid_simplicial_set Y /\
     abstract_member X p u /\ abstract_member Y q v /\
     operator_type m m p q theta
     ==> map_frag (shih_homotopy X Y (chains (product_set X Y))) m
           (product_eval X Y p q theta u v) =
         product_eval X Y p q
           (operator_then theta (\a b. shih_recursion a)) u v`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[map_frag] THEN
  MATCH_MP_TAC(CONJUNCT1 EVAL_MAP_THEN) THEN EXISTS_TAC `m:int` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP FITS_PRODUCT_FAMILIES) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM map_frag] THEN ASM_SIMP_TAC[SHIH_HOMOTOPY_EVAL]);;

(* the differential of C(X) (x) C(Y) on the evaluation of theta is the
   evaluation of theta . T *)
let DIFFERENTIAL_ON_TENSOR_EVAL = prove
 (`!X Y n p q theta u v.
     valid_simplicial_set X /\ valid_simplicial_set Y /\
     abstract_member X p u /\ abstract_member Y q v /\
     operator_into p q theta /\
     (!alpha beta. (alpha,beta) IN frag_support theta
                   ==> (list_length alpha - &1) +
                       (list_length beta - &1) = n)
     ==> SND (complex_of (tensor_product (chains X) (chains Y))) n
           (tensor_eval X Y p q theta u v) =
         tensor_eval X Y p q
           (operator_then theta tensor_boundary_operator) u v`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SND_COMPLEX_OF] THEN
  MATCH_MP_TAC(last(CONJUNCTS EVAL_MAP_THEN)) THEN
  EXISTS_TAC `n:int` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP FITS_TENSOR_FAMILIES) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[GSYM SND_COMPLEX_OF] THEN
  ASM_SIMP_TAC[TENSOR_DIFFERENTIAL_EVAL]);;

(* eilenberg_maclane on the evaluation of theta is the evaluation of
   theta . E *)
let EML_ON_TENSOR_EVAL = prove
 (`!X Y n p q theta u v.
     valid_simplicial_set X /\ valid_simplicial_set Y /\
     abstract_member X p u /\ abstract_member Y q v /\
     operator_into p q theta /\
     (!alpha beta. (alpha,beta) IN frag_support theta
                   ==> (list_length alpha - &1) +
                       (list_length beta - &1) = n)
     ==> map_frag (eilenberg_maclane (tensor_product (chains X)
       (chains Y))
                     (chains (product_set X Y))) n
           (tensor_eval X Y p q theta u v) =
         product_eval X Y p q (operator_then theta shuffle_family) u v`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[map_frag] THEN
  MATCH_MP_TAC(el 2 (CONJUNCTS EVAL_MAP_THEN)) THEN
  EXISTS_TAC `n:int` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP FITS_TENSOR_FAMILIES) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[GSYM map_frag] THEN
    ASM_SIMP_TAC[EILENBERG_MACLANE_EVAL]);;

(* a generator of C(X x Y) of degree n is pair_frag a b, for abstract
   n-simplices a, b *)
let PRODUCT_GENERATOR_PAIR = prove
 (`!X Y n g.
     valid_simplicial_set X /\ valid_simplicial_set Y /\
     complex_member (chains (product_set X Y)) n g
     ==> ?a b. abstract_member X n a /\ abstract_member Y n b /\
               frag_of g = pair_frag a b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CHAINS_MEMBER] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `x:simplex` STRIP_ASSUME_TAC))) THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[PRODUCT_SET_PARTS]) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:abstract_simplex` (X_CHOOSE_THEN
    `b:abstract_simplex` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`a:abstract_simplex`; `b:abstract_simplex`] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(CONJUNCT1 GENERATORS_AS_PAIRS) THEN
  ASM_MESON_TAC[]);;

(* a generator of C(X) (x) C(Y) of degree n is tensor_pair_frag p q u v,
   for abstract simplices u, v of dimensions p, q >= 0 with p + q = n *)
let TENSOR_GENERATOR_PAIR = prove
 (`!X Y n g.
     valid_simplicial_set X /\ valid_simplicial_set Y /\
     complex_member (tensor_product (chains X) (chains Y)) n g
     ==> ?p q u v. &0 <= p /\ &0 <= q /\ p + q = n /\
                   abstract_member X p u /\ abstract_member Y q v /\
                   frag_of g = tensor_pair_frag p q u v`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(fun th -> MP_TAC th THEN STRIP_ASSUME_TAC(MATCH_MP
    (CONJUNCT1(CONJUNCT2 TENSOR_PRODUCT_CLAUSES)) th)) THEN
  ASM_REWRITE_TAC[TENSOR_PRODUCT_CLAUSES; CHAINS_MEMBER] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `x0:simplex` STRIP_ASSUME_TAC)
    (X_CHOOSE_THEN `y0:simplex` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC [`p:int`; `q:int`; `abstract_simplex x0`;
    `abstract_simplex y0`] THEN
  ASM_REWRITE_TAC[ABSTRACT_SIMPLEX_MEMBER; GENERATORS_AS_PAIRS] THEN
  ASM_MESON_TAC[ABSTRACT_MEMBER_DIMENSION; ABSTRACT_SIMPLEX_MEMBER]);;

(* the evaluation of the identity (1_p, 1_q) is the pair itself *)
let IDENTITY_EVAL = prove
 (`!X Y p q u v.
     valid_simplicial_set X /\ valid_simplicial_set Y /\
     abstract_member X p u /\ abstract_member Y q v
     ==> product_eval X Y p q
           (frag_of (identity_monotone p,identity_monotone q)) u v =
         pair_frag u v /\
         tensor_eval X Y p q
           (frag_of (identity_monotone p,identity_monotone q)) u v =
         tensor_pair_frag p q u v`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[product_eval; tensor_eval; FRAG_EXTEND_OF] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  ASM_SIMP_TAC[ACTION_ELEMENTARY] THEN
  SUBGOAL_THEN `&0 <= p /\ &0 <= q` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ABSTRACT_MEMBER_DIMENSION]; ALL_TAC] THEN
  MP_TAC(SPECL [`p:int`; `p:int`] IDENTITY_MONOTONE_FACTS) THEN
  MP_TAC(SPECL [`q:int`; `q:int`] IDENTITY_MONOTONE_FACTS) THEN
  ASM_SIMP_TAC[INT_LE_REFL; INT_ARITH `(x + &1) - &1 = x`]);;

(* e_n is an operator from [n] to [n] *)
let SHIH_ERROR_TYPE = prove
 (`!n. operator_type n n n n (shih_error n)`,
  GEN_TAC THEN REWRITE_TAC[shih_error] THEN COND_CASES_TAC THEN
  REWRITE_TAC[operator_type; FRAG_SUPPORT_0; NOT_IN_EMPTY;
    FRAG_SUPPORT_OF; IN_SING; PAIR_EQ] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  REWRITE_TAC[LIST_LENGTH_COMPOSE] THEN
  MP_TAC(SPECL [`n:int`; `n:int`] FACE_MONOTONE_RANGE) THEN
  MP_TAC(SPECL [`n - &1`; `n - &1`; `n - &1`]
    DEGENERACY_MONOTONE_FACTS) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  ASM_REWRITE_TAC[INT_ARITH `(n - &1) + &2 = n + &1`] THEN
  MATCH_MP_TAC MONOTONE_LIST_COMPOSE THEN ASM_REWRITE_TAC[]);;

(* reduces an identity between chains of degree n of a complex, linear
   in the chain x (maps and differentials applied to x), to the
   generators of the complex (FRAG_INDUCTION) *)
let ON_GENERATORS_TAC =
  REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM] THEN GEN_TAC THEN
  MATCH_MP_TAC FRAG_INDUCTION THEN REWRITE_TAC[IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[MAP_FRAG_ADDITIVE; COMPLEX_DIFFERENTIAL_ADDITIVE] THEN
    TRY(CONV_TAC FRAG_MODULE);
    ALL_TAC;
    REPEAT GEN_TAC THEN
    REWRITE_TAC[MAP_FRAG_ADDITIVE; COMPLEX_DIFFERENTIAL_ADDITIVE] THEN
    DISCH_THEN(fun th -> FRAG_LINEAR_TAC (CONJUNCTS th))];;

(* takes a generator of C(X x Y) of degree n as pair_frag a b *)
let PRODUCT_GENERATOR_TAC =
  X_GEN_TAC `g:generator` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`X:simplicial_set`; `Y:simplicial_set`; `n:int`;
    `g:generator`] PRODUCT_GENERATOR_PAIR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:abstract_simplex` (X_CHOOSE_THEN
    `b:abstract_simplex` STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 <= n` ASSUME_TAC THENL
   [ASM_MESON_TAC[ABSTRACT_MEMBER_DIMENSION]; ALL_TAC];;

(* takes a generator of C(X) (x) C(Y) of degree n as
   tensor_pair_frag p q u v with n = p + q *)
let TENSOR_GENERATOR_TAC =
  X_GEN_TAC `g:generator` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`X:simplicial_set`; `Y:simplicial_set`; `n:int`;
    `g:generator`] TENSOR_GENERATOR_PAIR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:int` (X_CHOOSE_THEN `q:int`
    (X_CHOOSE_THEN `u:abstract_simplex` (X_CHOOSE_THEN
      `v:abstract_simplex` STRIP_ASSUME_TAC)))) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check
    (fun th -> rhs(concl th) = `n:int`));;

(* the evaluations are additive in the operator *)
let EVAL_ADD_SUB = prove
 (`(!X Y p q theta theta' u v.
      product_eval X Y p q (frag_add theta theta') u v =
      frag_add (product_eval X Y p q theta u v)
        (product_eval X Y p q theta' u v) /\
      product_eval X Y p q (frag_sub theta theta') u v =
      frag_sub (product_eval X Y p q theta u v)
        (product_eval X Y p q theta' u v)) /\
   (!X Y p q theta theta' u v.
      tensor_eval X Y p q (frag_add theta theta') u v =
      frag_add (tensor_eval X Y p q theta u v)
        (tensor_eval X Y p q theta' u v))`,
  REWRITE_TAC[product_eval; tensor_eval; FRAG_EXTEND_ADD;
    FRAG_EXTEND_SUB]);;

(* an operator into ([p], [q]) stays one when a term (alpha, beta) into
   ([p], [q]) is taken away *)
let OPERATOR_INTO_SUMMAND = prove
 (`!p q alpha beta r.
     operator_into p q (frag_add (frag_of (alpha,beta)) r) /\
     monotone_list p alpha /\ monotone_list q beta
     ==> operator_into p q r`,
  REPEAT GEN_TAC THEN REWRITE_TAC[operator_into] THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`frag_add (frag_of (alpha:int list,beta:int list)) r`;
    `frag_of (alpha:int list,beta:int list)`] FRAG_SUPPORT_SUB) THEN
  REWRITE_TAC[FRAG_MODULE
    `frag_sub (frag_add (x:(int list#int list)frag) y) x = y`] THEN
  REWRITE_TAC[SUBSET; IN_UNION; FRAG_SUPPORT_OF; IN_SING] THEN
  DISCH_THEN(MP_TAC o SPEC `alpha':int list,beta':int list`) THEN
  ASM_REWRITE_TAC[PAIR_EQ] THEN ASM_MESON_TAC[]);;

(* the Eilenberg-Zilber reduction is valid *)
let VALID_EILENBERG_ZILBER = prove
 (`!X Y. valid_simplicial_set X /\ valid_simplicial_set Y
         ==> valid_reduction
               (eilenberg_zilber X Y (chains (product_set X Y))
                  (tensor_product (chains X) (chains Y)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`X:simplicial_set`; `Y:simplicial_set`]
    VALID_EILENBERG_ZILBER_MAPS) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[eilenberg_zilber; reduction; valid_reduction;
    VALID_CHAIN_MAP_ALT; VALID_CHAINS; VALID_PRODUCT_SET;
    VALID_TENSOR_PRODUCT] THEN
  REPEAT CONJ_TAC THEN ON_GENERATORS_TAC THENL
   [(* d f = f d: Theorem "Chain maps" (a) *)
    PRODUCT_GENERATOR_TAC THEN
    ASM_SIMP_TAC[ALEXANDER_WHITNEY_EVAL; PRODUCT_DIFFERENTIAL_EVAL] THEN
    MP_TAC(SPEC `n:int` AW_OPERATOR_INTO) THEN
    MP_TAC(SPEC `n:int` PRODUCT_BOUNDARY_TYPE) THEN
      REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[DIFFERENTIAL_ON_TENSOR_EVAL; AW_ON_PRODUCT_EVAL] THEN
    ASM_SIMP_TAC[CHAIN_MAP_OPERATORS];
    (* d g = g d: Theorem "Chain maps" (b) *)
    TENSOR_GENERATOR_TAC THEN
    ASM_SIMP_TAC[EILENBERG_MACLANE_EVAL; TENSOR_DIFFERENTIAL_EVAL] THEN
    MP_TAC(SPECL [`p:int`; `q:int`] TENSOR_BOUNDARY_INTO) THEN
    MP_TAC(SPECL [`p:int`; `q:int`] SHUFFLE_FAMILY_OPERATOR_TYPE) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[EML_ON_TENSOR_EVAL; DIFFERENTIAL_ON_PRODUCT_EVAL] THEN
    ASM_SIMP_TAC[CHAIN_MAP_OPERATORS];
    (* f g = 1: Lemma "Terms that vanish" (a) *)
    TENSOR_GENERATOR_TAC THEN
    ASM_SIMP_TAC[EILENBERG_MACLANE_EVAL] THEN
    MP_TAC(SPECL [`p:int`; `q:int`] SHUFFLE_FAMILY_OPERATOR_TYPE) THEN
    DISCH_TAC THEN ASM_SIMP_TAC[AW_ON_PRODUCT_EVAL] THEN
    MP_TAC(SPECL [`p:int`; `q:int`] (CONJUNCT1 TERMS_THAT_VANISH)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:(int list#int list)frag`
      STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `operator_into p q
      (frag_add (frag_of (identity_monotone p,identity_monotone q)) r)`
      ASSUME_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC OPERATOR_INTO_THEN THEN
      ASM_MESON_TAC[OPERATOR_TYPE_INTO; FITS_PRODUCT_FAMILIES];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[EVAL_ADD_SUB] THEN ASM_SIMP_TAC[IDENTITY_EVAL] THEN
    SUBGOAL_THEN `tensor_eval X Y p q r u v = frag_0` SUBST1_TAC THENL
     [MATCH_MP_TAC(CONJUNCT2 EVAL_ZERO_TERMS) THEN
       ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC OPERATOR_INTO_SUMMAND THEN
      MAP_EVERY EXISTS_TAC [`identity_monotone p`;
        `identity_monotone q`]
      THEN ASM_SIMP_TAC[IDENTITY_MONOTONE_FACTS; INT_LE_REFL];
      CONV_TAC FRAG_MODULE];
    (* d h + h d = 1 - g f: Theorem "The homotopy" *)
    PRODUCT_GENERATOR_TAC THEN
    ASM_SIMP_TAC[SHIH_HOMOTOPY_EVAL; PRODUCT_DIFFERENTIAL_EVAL;
      ALEXANDER_WHITNEY_EVAL] THEN
    MP_TAC(SPEC `n:int` SHIH_RECURSION_TYPE) THEN
    MP_TAC(SPEC `n:int` PRODUCT_BOUNDARY_TYPE) THEN
    MP_TAC(SPEC `n:int` AW_OPERATOR_INTO) THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[DIFFERENTIAL_ON_PRODUCT_EVAL; SHIH_ON_PRODUCT_EVAL;
      EML_ON_TENSOR_EVAL] THEN
    REWRITE_TAC[GSYM EVAL_ADD_SUB] THEN
    ASM_SIMP_TAC[SHIH_HOMOTOPY_OPERATOR] THEN
    ASM_SIMP_TAC[EVAL_ADD_SUB; IDENTITY_EVAL; gf_operator] THEN
    SUBGOAL_THEN `product_eval X Y n n (shih_error n) a b = frag_0`
      SUBST1_TAC THENL
     [MATCH_MP_TAC(CONJUNCT1 EVAL_ZERO_TERMS) THEN
       EXISTS_TAC `n:int` THEN
      ASM_REWRITE_TAC[SHIH_ERROR_TYPE] THEN
      MESON_TAC[TERMS_THAT_VANISH];
      CONV_TAC FRAG_MODULE];
    (* f h = 0: Lemma "Terms that vanish" (b) *)
    PRODUCT_GENERATOR_TAC THEN
    ASM_SIMP_TAC[SHIH_HOMOTOPY_EVAL] THEN
    MP_TAC(SPEC `n:int` SHIH_RECURSION_TYPE) THEN
      DISCH_TAC THEN
    ASM_SIMP_TAC[AW_ON_PRODUCT_EVAL] THEN
    MATCH_MP_TAC(CONJUNCT2 EVAL_ZERO_TERMS) THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC OPERATOR_INTO_THEN THEN
      ASM_MESON_TAC[OPERATOR_TYPE_INTO; FITS_PRODUCT_FAMILIES];
      ASM_MESON_TAC[TERMS_THAT_VANISH]];
    (* h g = 0: Lemma "Terms that vanish" (c) *)
    TENSOR_GENERATOR_TAC THEN
    ASM_SIMP_TAC[EILENBERG_MACLANE_EVAL] THEN
    MP_TAC(SPECL [`p:int`; `q:int`] SHUFFLE_FAMILY_OPERATOR_TYPE) THEN
    DISCH_TAC THEN ASM_SIMP_TAC[SHIH_ON_PRODUCT_EVAL] THEN
    MATCH_MP_TAC(CONJUNCT1 EVAL_ZERO_TERMS) THEN
    EXISTS_TAC `(p + q) + &1` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC OPERATOR_THEN_TYPE THEN
      MAP_EVERY EXISTS_TAC [`p + q:int`; `p + q:int`] THEN
      ASM_REWRITE_TAC[SHIH_RECURSION_TYPE];
      ASM_MESON_TAC[TERMS_THAT_VANISH]];
    (* h h = 0: Lemma "Terms that vanish" (d) *)
    PRODUCT_GENERATOR_TAC THEN
    ASM_SIMP_TAC[SHIH_HOMOTOPY_EVAL] THEN
    MP_TAC(SPEC `n:int` SHIH_RECURSION_TYPE) THEN
      DISCH_TAC THEN
    ASM_SIMP_TAC[SHIH_ON_PRODUCT_EVAL] THEN
    MATCH_MP_TAC(CONJUNCT1 EVAL_ZERO_TERMS) THEN
    EXISTS_TAC `(n + &1) + &1` THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
     [MATCH_MP_TAC OPERATOR_THEN_TYPE THEN
      MAP_EVERY EXISTS_TAC [`n + &1`; `n + &1`] THEN
      ASM_REWRITE_TAC[SHIH_RECURSION_TYPE];
      ASM_MESON_TAC[TERMS_THAT_VANISH]]]);;

(* ------------------------------------------------------------------------- *)
(* Theorem "IS_SPACE_PRODUCT_SPACE".                                         *)
(* ------------------------------------------------------------------------- *)

let IS_SPACE_PRODUCT_SPACE = prove
 (`!sx sy. is_space sx /\ is_space sy
   ==> is_space (product_space sx sy)`,
  MATCH_MP_TAC space_INDUCT THEN X_GEN_TAC `X:simplicial_set` THEN
  MATCH_MP_TAC effective_homology_INDUCT THEN
  MAP_EVERY X_GEN_TAC [`e1:equivalence`;
    `b1:effective_chain_complex`] THEN
  MATCH_MP_TAC space_INDUCT THEN X_GEN_TAC `Y:simplicial_set` THEN
  MATCH_MP_TAC effective_homology_INDUCT THEN
  MAP_EVERY X_GEN_TAC [`e2:equivalence`;
    `b2:effective_chain_complex`] THEN
  REWRITE_TAC[product_space; LET_DEF; LET_END_DEF] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  REWRITE_TAC[is_space] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  (* Theorem "Product simplices are a simplicial set" *)
  ASM_SIMP_TAC[VALID_PRODUCT_SET] THEN
  (* Theorem "Tensor products" (e) *)
  MP_TAC(SPECL [`tensor_product (chains X) (chains Y)`;
    `Efhm e1 b1`; `Efhm e2 b2`]
    VALID_TENSOR_EFHM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* Theorem "Eilenberg-Zilber" *)
  MP_TAC(SPECL [`X:simplicial_set`; `Y:simplicial_set`]
    VALID_EILENBERG_ZILBER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  (* Theorem "Bicones": reduction_then_efhm *)
  MP_TAC(SPECL [`eilenberg_zilber X Y (chains (product_set X Y))
                   (tensor_product (chains X) (chains Y))`;
    `tensor_efhm (tensor_product (chains X) (chains Y)) (Efhm e1 b1)
      (Efhm e2 b2)`]
    VALID_REDUCTION_THEN_EFHM) THEN
  ASM_REWRITE_TAC[eilenberg_zilber; reduction; reduction_bottom;
    reduction_top] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  (* the effective complex is that of tensor_efhm *)
  REWRITE_TAC[reduction_then_efhm; tensor_efhm; LET_DEF;
    LET_END_DEF] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
    REWRITE_TAC[efhm_effective] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[valid_efhm; efhm_effective]) THEN
  MP_TAC(SPECL [`b1:effective_chain_complex`;
    `b2:effective_chain_complex`] VALID_EFFECTIVE_TENSOR_PRODUCT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MP_TAC th THEN STRIP_ASSUME_TAC(MATCH_MP
    (CONJUNCT1(CONJUNCT2 TENSOR_PRODUCT_CLAUSES)) th)) THEN
  ASM_REWRITE_TAC[TENSOR_PRODUCT_CLAUSES] THEN
  ASM_MESON_TAC[INT_LE_ADD]);;
