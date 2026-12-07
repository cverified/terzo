(* ========================================================================= *)
(* Coalgebras (blueprint, section "M8", subsection "Coalgebras"): valid     *)
(* coalgebras, and the coalgebra of the chains of a simplicial set with     *)
(* the Alexander-Whitney diagonal (VALID_SIMPLICIAL_COALGEBRA).              *)
(* ========================================================================= *)

needs "proof/loop_groups.ml";;
needs "port/coalgebras.ml";;

type_invention_error := true;;
prioritize_int ();;

(* ------------------------------------------------------------------------- *)
(* Definition "Valid coalgebras".                                            *)
(* ------------------------------------------------------------------------- *)

(* Definition validcoalgebra, bp-m8.tex: the additive map of chains
   that sends a generator (a (x) b) (x) c,
   Tnpr (Deg k (Tnpr (Deg p a) (Deg q b))) (Deg r c), to a (x) (b (x)
   c), Tnpr (Deg p a) (Deg (q + r) (Tnpr (Deg q b) (Deg r c))), and the
   other generators to 0 *)
let tensor_assoc_frag = new_definition
  `tensor_assoc_frag =
     frag_extend (\t.
       match t with
         Tnpr (Deg k u) (Deg r c) ->
           (match u with
              Tnpr (Deg p a) (Deg q b) ->
                frag_of (Tnpr (Deg p a)
                           (Deg (q + r) (Tnpr (Deg q b) (Deg r c))))
            | _ -> frag_0)
       | _ -> frag_0)`;;

(* Definition validcoalgebra, bp-m8.tex: the comment of coalgebra,
   made precise: the coproduct dl is a chain
   map of degree 0 from c to c (x) c, and it is coassociative:
   (dl (x) 1) dl and (1 (x) dl) dl agree up to tensor_assoc_frag on the
   carriers, with dl (x) 1 and 1 (x) dl as tensor_maps makes them (from
   cc = tensor_product c c to tensor_product cc c and to tensor_product
   c cc).  The counit of the comment is not part of the predicate (as
   the unit of an algebra in valid_algebra); where it is used it is the
   base point *)
let valid_coalgebra = new_recursive_definition coalgebra_RECURSION
  `valid_coalgebra (Clgb c dl) <=>
     valid_complex c /\ valid_chain_map dl /\
     map_source dl = c /\ map_target dl = tensor_product c c /\
     (!n x. x IN group_carrier (FST (complex_of c) n)
            ==> tensor_assoc_frag
                  (map_frag (tensor_maps (tensor_product c c)
                               (tensor_product (tensor_product c c) c)
                               dl (identity_map c)) n
                     (map_frag dl n x)) =
                map_frag (tensor_maps (tensor_product c c)
                            (tensor_product c (tensor_product c c))
                            (identity_map c) dl) n
                  (map_frag dl n x))`;;

(* ------------------------------------------------------------------------- *)
(* Proofs of the lemmas of proof/coalgebras.ml (agent pB).                  *)
(* ------------------------------------------------------------------------- *)

(* the lists of the front and the back faces of an abstract
   n-simplex have n + 1 elements *)
let FRONT_BACK_FACES_LENGTH = prove
 (`!X n a. &0 <= n
           ==> &(LENGTH (front_faces X n a)) = n + &1 /\
               &(LENGTH (back_faces X n a)) = n + &1`,
  GEN_TAC THEN
  SUBGOAL_THEN `!n. &0 <= n ==> !a.
      &(LENGTH (front_faces X n a)) = n + &1 /\
      &(LENGTH (back_faces X n a)) = n + &1`
    (fun th -> MESON_TAC[th]) THEN
  MATCH_MP_TAC INT_NONNEG_WF_INDUCT THEN X_GEN_TAC `n:int` THEN
  STRIP_TAC THEN GEN_TAC THEN
  ONCE_REWRITE_TAC[front_faces; back_faces] THEN COND_CASES_TAC THEN
  REWRITE_TAC[LENGTH; GSYM INT_OF_NUM_SUC] THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n - &1`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN INT_ARITH_TAC);;

(* the length and the elements of list_mapi_from k f l *)
let LIST_MAPI_FROM_EL = prove
 (`!l k (f:int->A->B).
     LENGTH (list_mapi_from k f l) = LENGTH l /\
     !i. i < LENGTH l
         ==> EL i (list_mapi_from k f l) = f (k + &i) (EL i l)`,
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[list_mapi_from; LENGTH; CONJUNCT1 LT] THEN
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[EL; HD; TL; INT_ADD_RID; LT_SUC; LT_0] THEN
  ASM_SIMP_TAC[GSYM INT_OF_NUM_SUC; INT_ADD_AC]);;

(* the list of the terms of simplicial_coalgebra, before the
   concatenation: the element for the index k of the front faces (with
   p = n - k) and the index k of the reversed back faces is the element
   for r = p of the list over the reversed list_init (n + 1) *)
let COPRODUCT_TERMS_REINDEX = prove
 (`!(t:int#A->B->C) n l1 l2.
     &0 <= n /\ &(LENGTH l1) = n + &1 /\ &(LENGTH l2) = n + &1
     ==> MAP2 t (list_mapi (\k f. (n - k,f)) l1) (REVERSE l2) =
         MAP (\r. t (r,list_nth l1 (n - r)) (list_nth l2 r))
           (REVERSE (list_init (n + &1) (\r. r)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_EXISTS] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` SUBST_ALL_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_OF_NUM_ADD; INT_OF_NUM_EQ]) THEN
  MP_TAC(ISPECL [`&N + &1`; `\r:int. r`] LENGTH_LIST_INIT) THEN
  REWRITE_TAC[INT_OF_NUM_ADD; INT_OF_NUM_EQ; INT_POS] THEN
  DISCH_TAC THEN
  REWRITE_TAC[LIST_EQ; list_mapi] THEN
  ASM_SIMP_TAC[LENGTH_MAP2; LENGTH_MAP; LENGTH_REVERSE;
    LIST_MAPI_FROM_EL] THEN
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[EL_MAP2; EL_MAP; LENGTH_REVERSE; LIST_MAPI_FROM_EL;
    EL_REVERSE_INDEX] THEN
  SUBGOAL_THEN `(N + 1) - 1 - k = N - k` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&(N - k) < &(N + 1)` ASSUME_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[EL_LIST_INIT] THEN
  ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB; ARITH_RULE `k < N + 1 ==> k <= N`;
    INT_ARITH `&N - (&N - &k):int = &k`; INT_ADD_LID] THEN
  REWRITE_TAC[list_nth; NUM_OF_INT_OF_NUM] THEN
  ASM_SIMP_TAC[INT_OF_NUM_SUB; ARITH_RULE `k < N + 1 ==> k <= N`;
    NUM_OF_INT_OF_NUM]);;

(* the chain of a concatenation of mapped lists of terms *)
let TERMS_CHAIN_CONCAT_MAPS = prove
 (`!(h:A->(int#generator)list) l.
     terms_chain (list_concat (MAP h l)) =
     ITLIST (\x c. frag_add (terms_chain (h x)) c) l frag_0`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[list_concat; MAP; ITLIST; terms_chain;
    TERMS_CHAIN_APPEND]);;

(* a sum over a list, with an accumulator *)
let ITLIST_FRAG_SUM_ACC = prove
 (`!(g:A->B frag) l acc.
     ITLIST (\x c. frag_add (g x) c) l acc =
     frag_add (ITLIST (\x c. frag_add (g x) c) l frag_0) acc`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ITLIST] THENL
   [CONV_TAC FRAG_MODULE; GEN_TAC] THEN
  FIRST_X_ASSUM(fun th -> ONCE_REWRITE_TAC[th]) THEN
  CONV_TAC FRAG_MODULE);;

(* a sum over a reversed list is the sum over the list *)
let ITLIST_FRAG_SUM_REVERSE = prove
 (`!(g:A->B frag) l.
     ITLIST (\x c. frag_add (g x) c) (REVERSE l) frag_0 =
     ITLIST (\x c. frag_add (g x) c) l frag_0`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[REVERSE; ITLIST; ITLIST_APPEND] THEN
  ONCE_REWRITE_TAC[ITLIST_FRAG_SUM_ACC] THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC FRAG_MODULE);;

(* the term of simplicial_coalgebra for one p: the tensor of the two
   faces when both are non-degenerate *)
let COPRODUCT_TERM_CHAIN = prove
 (`!n r a b.
     terms_chain
       (match ((r,a),b) with
          ((p,Absm (Dgop []) u),Absm (Dgop []) v) ->
            [(&1,Tnpr (Deg p (Gmsm u)) (Deg (n - p) (Gmsm v)))]
        | _ -> []) =
     tensor_pair_frag r (n - r) a b`,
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

(* the evaluation of AW_n on (a, a) is the sum over r of the tensors
   of the front r-face and the back (n - r)-face of a *)
let AW_DIAGONAL_SUM = prove
 (`!X n a.
     tensor_eval X X n n (aw_operator n) a a =
     ITLIST (\r c. frag_add
                     (tensor_pair_frag r (n - r)
                        (abstract_action X n a (identity_monotone r))
                        (abstract_action X n a
                           (list_init ((n - r) + &1) (\k. r + k))))
                     c)
            (list_init (n + &1) (\r. r)) frag_0`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tensor_eval; aw_operator; FRAG_EXTEND_ITLIST_SUM;
    FRAG_EXTEND_OF] THEN
  MATCH_MP_TAC ITLIST_FRAG_SUM_EQ THEN
  REWRITE_TAC[MEM_LIST_INIT_ID] THEN X_GEN_TAC `r:int` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `r <= n` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`n:int`; `r:int`] IDENTITY_MONOTONE_FACTS) THEN
  MP_TAC(SPECL [`n:int`; `r:int`] BACK_FACE_MONOTONE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[INT_ARITH `(r + &1) - &1 = r`;
    INT_ARITH `((n - r) + &1) - &1 = n - r`]);;

(* Theorem simpcoalgebra (a), the degenerate case: for a degenerate
   abstract member a = s_j b of X, the evaluation of AW_n on (a, a) is
   the evaluation of (sigma^j, sigma^j) . AW_n on (b, b) (Lemma
   "Evaluating composites" (a)), whose pairs are all tensor-degenerate
   (Lemma "Terms that vanish" (e)); as the first part of
   DEGENERATE_PAIR_EVAL *)
let DEGENERATE_DIAGONAL_EVAL = prove
 (`!X n a.
     valid_simplicial_set X /\ abstract_member X n a /\
     abstract_is_degenerate a
     ==> tensor_eval X X n n (aw_operator n) a a = frag_0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `a:abstract_simplex`]
    DEGENERATE_SIMPLEX_ACTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:int` (X_CHOOSE_THEN `b:abstract_simplex`
    STRIP_ASSUME_TAC)) THEN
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
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`X:simplicial_set`; `X:simplicial_set`; `n - &1`;
    `n - &1`; `frag_of (s:int list,s:int list)`;
    `\p q:int. aw_operator p`; `b:abstract_simplex`;
    `b:abstract_simplex`] EVAL_OPERATOR_THEN) THEN
  ASM_REWRITE_TAC[FRAG_EXTEND_OF;
    INT_ARITH `(n - &1 + &2) - &1 = n`] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  MATCH_MP_TAC(CONJUNCT2 EVAL_ZERO_TERMS) THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[OPERATOR_INTO_THEN] THEN REPEAT STRIP_TAC THEN
  MP_TAC(el 5 (CONJUNCTS TERMS_THAT_VANISH)) THEN
  DISCH_THEN MATCH_MP_TAC THEN EXISTS_TAC `n:int` THEN
  EXISTS_TAC `j:int` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Theorem "VALID_SIMPLICIAL_COALGEBRA".                                     *)
(* ------------------------------------------------------------------------- *)

(* Theorem simpcoalgebra (a), bp-m8.tex: for every abstract member a of X
   of dimension n, the coproduct of abstract_frag a is the sum over r of
   the tensors of the front face a . [0..r] and the back face a .
   [r..n], the evaluation tensor_eval of AW_n on (a, a) *)
let SIMPLICIAL_COPRODUCT_EVAL = prove
 (`!X n a.
     valid_simplicial_set X /\ abstract_member X n a
     ==> map_frag (coproduct (simplicial_coalgebra X (chains X))) n
           (abstract_frag a) =
         ITLIST (\r c. frag_add
                         (tensor_pair_frag r (n - r)
                            (abstract_action X n a
                              (identity_monotone r))
                            (abstract_action X n a
                               (list_init ((n - r) + &1) (\k. r + k))))
                         c)
                (list_init (n + &1) (\r. r)) frag_0 /\
         map_frag (coproduct (simplicial_coalgebra X (chains X))) n
           (abstract_frag a) =
         tensor_eval X X n n (aw_operator n) a a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM AW_DIAGONAL_SUM] THEN
  SUBGOAL_THEN `&0 <= n` ASSUME_TAC THENL
   [ASM_MESON_TAC[ABSTRACT_MEMBER_DIMENSION]; ALL_TAC] THEN
  ASM_CASES_TAC `abstract_is_degenerate a` THENL
   [ASM_SIMP_TAC[ABSTRACT_FRAG_DEGENERATE; MAP_FRAG_ADDITIVE;
      DEGENERATE_DIAGONAL_EVAL];
    ALL_TAC] THEN
  (* a is the abstract simplex of a non-degenerate simplex s *)
  SUBGOAL_THEN `?s. a = Absm (Dgop []) s` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~abstract_is_degenerate a` THEN
    STRUCT_CASES_TAC(SPEC `a:abstract_simplex` ABSM_CASES) THEN
    STRUCT_CASES_TAC(SPEC `d:degeneracy` DGOP_CASES) THEN
    STRUCT_CASES_TAC(ISPEC `l:int list` list_CASES) THEN
    REWRITE_TAC[abstract_is_degenerate; degeneracy_is_identity;
      NOT_CONS_NIL] THEN MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[AW_DIAGONAL_SUM] THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC
    (LAND_CONV o RAND_CONV o RAND_CONV)
    [th]) THEN
  REWRITE_TAC[abstract_frag; degeneracy_is_identity] THEN
  REWRITE_TAC[map_frag; FRAG_EXTEND_OF; simplicial_coalgebra;
    LET_DEF; LET_END_DEF; coproduct; map_on_generators;
    APPLY_MAP_ACTION] THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF; abstract_simplex] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  W(fun (_,w) -> MP_TAC(ISPECL [`\n:int g:generator. T`; `n:int`;
    rand(rand(lhs w))] COMBINATION_OF_TERMS)) THEN
  REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `a:abstract_simplex`]
    FRONT_BACK_FACES_LENGTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[COPRODUCT_TERMS_REINDEX] THEN
  REWRITE_TAC[TERMS_CHAIN_CONCAT_MAPS; ITLIST_FRAG_SUM_REVERSE;
    COPRODUCT_TERM_CHAIN] THEN
  MATCH_MP_TAC ITLIST_FRAG_SUM_EQ THEN
  REWRITE_TAC[MEM_LIST_INIT_ID] THEN X_GEN_TAC `r:int` THEN
  STRIP_TAC THEN REWRITE_TAC[COPRODUCT_TERM_CHAIN] THEN
  SUBGOAL_THEN `r <= n` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[FRONT_FACES_ACTION; BACK_FACES_ACTION]);;

(* tensor_assoc_frag on the tensors of chains: ((x (x) y) (x) z) goes
   to x (x) (y (x) z), whatever the degree given to x (x) y *)
let TENSOR_ASSOC_FRAG_TENSOR = prove
 (`!k p q r x y z.
     tensor_assoc_frag (tensor_frag k r (tensor_frag p q x y) z) =
     tensor_frag p (q + r) x (tensor_frag q r y z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tensor_assoc_frag] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o LAND_CONV) [tensor_frag] THEN
  GEN_REWRITE_TAC RAND_CONV [tensor_frag] THEN
  REWRITE_TAC[TENSOR_FRAG_CLAUSES; FRAG_EXTEND_FRAG_EXTEND] THEN
  MATCH_MP_TAC FRAG_EXTEND_EQ THEN X_GEN_TAC `a:generator` THEN
  DISCH_TAC THEN REWRITE_TAC[] THEN
  GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [tensor_frag] THEN
  REWRITE_TAC[FRAG_EXTEND_FRAG_EXTEND] THEN
  MATCH_MP_TAC FRAG_EXTEND_EQ THEN X_GEN_TAC `b:generator` THEN
  DISCH_TAC THEN REWRITE_TAC[] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [tensor_frag] THEN
  REWRITE_TAC[FRAG_EXTEND_OF; FRAG_EXTEND_FRAG_EXTEND] THEN
  MATCH_MP_TAC FRAG_EXTEND_EQ THEN X_GEN_TAC `c:generator` THEN
  DISCH_TAC THEN REWRITE_TAC[FRAG_EXTEND_OF] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN REWRITE_TAC[]);;

(* a double sum over the triangle 0 <= q <= r <= n, summed over r
   first or over q first (with r = q + s) *)
let ITLIST_TRIANGLE_SWAP = prove
 (`!(f:int->int->A frag) n.
     ITLIST (\r c. frag_add
                     (ITLIST (\q d. frag_add (f q r) d)
                        (list_init (r + &1) (\q. q)) frag_0) c)
       (list_init (n + &1) (\r. r)) frag_0 =
     ITLIST (\q c. frag_add
                     (ITLIST (\s d. frag_add (f q (q + s)) d)
                        (list_init ((n - q) + &1) (\s. s)) frag_0) c)
       (list_init (n + &1) (\q. q)) frag_0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ITLIST_FRAG_INTERVAL] THEN
  SIMP_TAC[MATCH_MP ITERATE_ITERATE_PRODUCT MONOIDAL_FRAG_ADD;
    FINITE_INT_SEG] THEN
  MATCH_MP_TAC(MATCH_MP ITERATE_EQ_GENERAL_INVERSES
    MONOIDAL_FRAG_ADD) THEN
  MAP_EVERY EXISTS_TAC [`\(r:int,q:int). (q,r - q)`;
    `\(q:int,s:int). (q + s,q)`] THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM] THEN
  REWRITE_TAC[IN_ELIM_THM; PAIR_EQ] THEN
  REPEAT STRIP_TAC THEN TRY ASM_ARITH_TAC THEN AP_TERM_TAC THEN
  INT_ARITH_TAC);;

(* Lemma monotone (a), on the front and back faces: phi_(q+s) o phi_q
   = phi_q, phi_(q+s) o psi_(q+s,q) = psi_(n,q) o phi_s (the list q,
   ..., q + s), and psi_(n,q+s) = psi_(n,q) o psi_(n-q,s) *)
let FRONT_BACK_COMPOSITES = prove
 (`!n q s.
     &0 <= q /\ &0 <= s /\ q + s <= n
     ==> compose_monotone (identity_monotone (q + s))
           (identity_monotone q) = identity_monotone q /\
         compose_monotone (identity_monotone (q + s))
           (list_init (((q + s) - q) + &1) (\k. q + k)) =
         compose_monotone (list_init ((n - q) + &1) (\k. q + k))
           (identity_monotone s) /\
         list_init ((n - (q + s)) + &1) (\k. (q + s) + k) =
         compose_monotone (list_init ((n - q) + &1) (\k. q + k))
           (list_init (((n - q) - s) + &1) (\k. s + k))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[INT_ARITH `(q + s) - q:int = s`;
    INT_ARITH `n - (q + s):int = (n - q) - s`] THEN
  REWRITE_TAC[identity_monotone; COMPOSE_WITH_LIST_INIT] THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC LIST_INIT_EQ THEN
  REPEAT STRIP_TAC THEN
  MAP_EVERY (fun t -> TRY(SUBGOAL_THEN t ASSUME_TAC THENL
      [ASM_ARITH_TAC; ALL_TAC]))
    [`k < (q + s) + &1`; `q + k < (q + s) + &1`; `k < (n - q) + &1`;
     `s + k < (n - q) + &1`; `&0 <= q + k`; `&0 <= s + k`] THEN
  ASM_SIMP_TAC[LIST_NTH_LIST_INIT] THEN INT_ARITH_TAC);;

(* tensor_assoc_frag is additive *)
let TENSOR_ASSOC_FRAG_ADDITIVE = prove
 (`!x y. tensor_assoc_frag frag_0 = frag_0 /\
         tensor_assoc_frag (frag_add x y) =
         frag_add (tensor_assoc_frag x) (tensor_assoc_frag y) /\
         tensor_assoc_frag (frag_sub x y) =
         frag_sub (tensor_assoc_frag x) (tensor_assoc_frag y)`,
  REWRITE_TAC[tensor_assoc_frag; FRAG_EXTEND_0; FRAG_EXTEND_ADD;
    FRAG_EXTEND_SUB]);;

(* a term of the list of simplicial_coalgebra for one p is the tensor
   of the two faces, when both are non-degenerate *)
let COPRODUCT_TERM_MEM = prove
 (`!n r a b c g.
     MEM (c,g)
       (match ((r,a),b) with
          ((p,Absm (Dgop []) u),Absm (Dgop []) v) ->
            [(&1,Tnpr (Deg p (Gmsm u)) (Deg (n - p) (Gmsm v)))]
        | _ -> [])
     ==> ?u v. a = Absm (Dgop []) u /\ b = Absm (Dgop []) v /\
               g = Tnpr (Deg r (Gmsm u)) (Deg (n - r) (Gmsm v))`,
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

(* the faces of the faces in the coassociativity of Theorem
   simpcoalgebra (b), by Lemma action (b) (ACTION_COMPOSE) and
   FRONT_BACK_COMPOSITES: with r = q + s, (a . phi_r) . phi_q =
   a . phi_q, (a . phi_r) . psi_(r,q) = (a . psi_(n,q)) . phi_s, and
   a . psi_(n,r) = (a . psi_(n,q)) . psi_(n-q,s) *)
let FRONT_BACK_ACTIONS = prove
 (`!X n a q s.
     valid_simplicial_set X /\ abstract_member X n a /\
     &0 <= q /\ &0 <= s /\ q + s <= n
     ==> abstract_action X (q + s)
           (abstract_action X n a (identity_monotone (q + s)))
           (identity_monotone q) =
         abstract_action X n a (identity_monotone q) /\
         abstract_action X (q + s)
           (abstract_action X n a (identity_monotone (q + s)))
           (list_init (((q + s) - q) + &1) (\k. q + k)) =
         abstract_action X (n - q)
           (abstract_action X n a
              (list_init ((n - q) + &1) (\k. q + k)))
           (identity_monotone s) /\
         abstract_action X n a
           (list_init ((n - (q + s)) + &1) (\k. (q + s) + k)) =
         abstract_action X (n - q)
           (abstract_action X n a
              (list_init ((n - q) + &1) (\k. q + k)))
           (list_init (((n - q) - s) + &1) (\k. s + k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`n:int`; `q:int`; `s:int`] FRONT_BACK_COMPOSITES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`n:int`; `q + s:int`] IDENTITY_MONOTONE_FACTS) THEN
  MP_TAC(SPECL [`q + s:int`; `q:int`] IDENTITY_MONOTONE_FACTS) THEN
  MP_TAC(SPECL [`n - q:int`; `s:int`] IDENTITY_MONOTONE_FACTS) THEN
  MP_TAC(SPECL [`n:int`; `q:int`] BACK_FACE_MONOTONE) THEN
  MP_TAC(SPECL [`q + s:int`; `q:int`] BACK_FACE_MONOTONE) THEN
  MP_TAC(SPECL [`n - q:int`; `s:int`] BACK_FACE_MONOTONE) THEN
  REPEAT(ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC]) THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `a:abstract_simplex`;
      `identity_monotone (q + s)`; `identity_monotone q`]
      ACTION_COMPOSE);
    MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `a:abstract_simplex`;
      `identity_monotone (q + s)`;
      `list_init (((q + s) - q) + &1) (\k. q + k)`] ACTION_COMPOSE) THEN
    MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `a:abstract_simplex`;
      `list_init ((n - q) + &1) (\k. q + k)`; `identity_monotone s`]
      ACTION_COMPOSE);
    MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `a:abstract_simplex`;
      `list_init ((n - q) + &1) (\k. q + k)`;
      `list_init (((n - q) - s) + &1) (\k. s + k)`]
        ACTION_COMPOSE)] THEN
  ASM_REWRITE_TAC[INT_ARITH `(x + &1) - &1 = x`] THEN
  SIMP_TAC[] THEN ASM_REWRITE_TAC[]);;

(* Theorem simpcoalgebra (b), bp-m8.tex: simplicial_coalgebra X (chains
   X) is a valid coalgebra *)
let VALID_SIMPLICIAL_COALGEBRA = prove
 (`!x. valid_simplicial_set x
       ==> valid_coalgebra (simplicial_coalgebra x (chains x))`,
  X_GEN_TAC `X:simplicial_set` THEN DISCH_TAC THEN
  MP_TAC(SPEC `X:simplicial_set` SIMPLICIAL_COPRODUCT_EVAL) THEN
  SUBGOAL_THEN `simplicial_coalgebra X (chains X) =
    Clgb (chains X) (coproduct (simplicial_coalgebra X (chains X)))`
    SUBST1_TAC THENL
   [REWRITE_TAC[simplicial_coalgebra; LET_DEF; LET_END_DEF; coproduct];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `valid_map (coproduct (simplicial_coalgebra X (chains X))) /\
    map_source (coproduct (simplicial_coalgebra X (chains X))) =
      chains X /\
    map_target (coproduct (simplicial_coalgebra X (chains X))) =
      tensor_product (chains X) (chains X) /\
    map_degree (coproduct (simplicial_coalgebra X (chains X))) = &0`
    MP_TAC THENL
   [REWRITE_TAC[simplicial_coalgebra; LET_DEF; LET_END_DEF; coproduct;
      MAP_ON_GENERATORS_PARTS] THEN
    (* the map is valid: its terms are tensors of simplices *)
    MATCH_MP_TAC VALID_MAP_ON_GENERATORS THEN
    MAP_EVERY X_GEN_TAC [`n:int`; `g:generator`] THEN
    REWRITE_TAC[CHAINS_MEMBER] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:simplex` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
    ABBREV_TAC `a = abstract_simplex s` THEN
    SUBGOAL_THEN `abstract_member X n a` ASSUME_TAC THENL
     [EXPAND_TAC "a" THEN ASM_REWRITE_TAC[ABSTRACT_SIMPLEX_MEMBER];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= n` ASSUME_TAC THENL
     [ASM_MESON_TAC[ABSTRACT_MEMBER_DIMENSION]; ALL_TAC] THEN
    MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `a:abstract_simplex`]
      FRONT_BACK_FACES_LENGTH) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[COPRODUCT_TERMS_REINDEX; INT_ADD_RID] THEN
    MATCH_MP_TAC COMBINATION_OF_TERMS_IN THEN
    REWRITE_TAC[MEM_LIST_CONCAT; MEM_MAP; MEM_REVERSE;
      MEM_LIST_INIT_ID] THEN
    MAP_EVERY X_GEN_TAC [`c:int`; `t:generator`] THEN
    DISCH_THEN(X_CHOOSE_THEN `l:(int#generator)list`
      (CONJUNCTS_THEN2 (X_CHOOSE_THEN `r:int` STRIP_ASSUME_TAC)
        MP_TAC)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP COPRODUCT_TERM_MEM) THEN
    DISCH_THEN(X_CHOOSE_THEN `u:simplex` (X_CHOOSE_THEN `v:simplex`
      STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[TENSOR_PRODUCT_CLAUSES; CHAINS_MEMBER;
      injectivity "generator"; UNWIND_THM1] THEN
    SUBGOAL_THEN `r <= n` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [INT_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `a:abstract_simplex`;
      `r:int`] FRONT_FACES_ACTION) THEN
    MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `a:abstract_simplex`;
      `r:int`] BACK_FACES_ACTION) THEN
    MP_TAC(SPECL [`n:int`; `r:int`] IDENTITY_MONOTONE_FACTS) THEN
    MP_TAC(SPECL [`n:int`; `r:int`] BACK_FACE_MONOTONE) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THENL
     [MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `a:abstract_simplex`;
        `identity_monotone r`; `u:simplex`]
        ACTION_NONDEGENERATE_MEMBER);
      MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `a:abstract_simplex`;
        `list_init ((n - r) + &1) (\k. r + k)`; `v:simplex`]
        ACTION_NONDEGENERATE_MEMBER)] THEN
    ASM_REWRITE_TAC[INT_ARITH `(x + &1) - &1 = x`];
    ALL_TAC] THEN
  REWRITE_TAC[coproduct] THEN
  ABBREV_TAC `D = coproduct (simplicial_coalgebra X (chains X))` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "ev") THEN
  ASM_SIMP_TAC[valid_coalgebra; VALID_CHAINS] THEN CONJ_TAC THENL
   [(* the chain map, by (a), Lemma "Evaluating composites" and
       Theorem "Chain maps" (a) *)
    ASM_REWRITE_TAC[VALID_CHAIN_MAP_ALT] THEN ON_GENERATORS_TAC THEN
    X_GEN_TAC `g:generator` THEN REWRITE_TAC[CHAINS_MEMBER] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:simplex` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `frag_of g = abstract_frag (abstract_simplex s) /\
      abstract_member X n (abstract_simplex s)` STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[ABSTRACT_SIMPLEX_MEMBER] THEN
      REWRITE_TAC[abstract_simplex; abstract_frag;
        degeneracy_is_identity];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `a = abstract_simplex s` THEN
    SUBGOAL_THEN `&0 <= n` ASSUME_TAC THENL
     [ASM_MESON_TAC[ABSTRACT_MEMBER_DIMENSION]; ALL_TAC] THEN
    USE_THEN "ev" (MP_TAC o SPECL [`n:int`; `a:abstract_simplex`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    MP_TAC(SPEC `n:int` AW_OPERATOR_INTO) THEN STRIP_TAC THEN
    ASM_SIMP_TAC[DIFFERENTIAL_ON_TENSOR_EVAL; CHAIN_MAP_OPERATORS] THEN
    MP_TAC(SPEC `n:int` PRODUCT_BOUNDARY_TYPE) THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP OPERATOR_TYPE_INTO) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP FITS_PRODUCT_FAMILIES) THEN
    ASM_SIMP_TAC[EVAL_OPERATOR_THEN] THEN
    REWRITE_TAC[SND_COMPLEX_OF] THEN
    ASM_SIMP_TAC[FRAG_EXTEND_ABSTRACT_FRAG] THEN
    REWRITE_TAC[face_sum; product_boundary_operator] THEN
    COND_CASES_TAC THEN
      REWRITE_TAC[FRAG_EXTEND_0; MAP_FRAG_ADDITIVE] THEN
    REWRITE_TAC[map_frag; FRAG_EXTEND_ITLIST_SUM] THEN
    REWRITE_TAC[GSYM map_frag] THEN
    MATCH_MP_TAC ITLIST_FRAG_SUM_EQ THEN
    REWRITE_TAC[MEM_LIST_INIT_ID] THEN X_GEN_TAC `i:int` THEN
    STRIP_TAC THEN
    REWRITE_TAC[FRAG_EXTEND_CMUL; FRAG_EXTEND_OF; MAP_FRAG_CMUL] THEN
    AP_TERM_TAC THEN
    SUBGOAL_THEN `&1 <= n /\ &0 <= i /\ i <= n` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`n:int`; `i:int`] FACE_MONOTONE_RANGE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `a:abstract_simplex`;
      `i:int`] ABSTRACT_FACE_AS_ACTION) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    USE_THEN "ev" (MP_TAC o SPECL [`n - &1`;
      `abstract_face X i n a`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the coassociativity, by (a) twice, Theorem "Tensor products" (c)
     (TENSOR_MAPS_FRAG) and FRONT_BACK_ACTIONS *)
  SUBGOAL_THEN
   `!n p q u v.
      u IN group_carrier (FST (complex_of (chains X)) p) /\
      v IN group_carrier (FST (complex_of (chains X)) q)
      ==> map_frag (tensor_maps (tensor_product (chains X) (chains X))
                     (tensor_product (tensor_product (chains X)
                       (chains X)) (chains X))
                     D (identity_map (chains X))) n
            (tensor_frag p q u v) =
          tensor_frag p q (map_frag D p u) v /\
          map_frag (tensor_maps (tensor_product (chains X) (chains X))
                     (tensor_product (chains X)
                       (tensor_product (chains X) (chains X)))
                     (identity_map (chains X)) D) n
            (tensor_frag p q u v) =
          tensor_frag p q u (map_frag D q v)`
    (LABEL_TAC "tm") THENL
   [REPEAT STRIP_TAC THENL
     [MP_TAC(ISPECL [`tensor_product (chains X) (chains X)`;
        `tensor_product (tensor_product (chains X) (chains X))
           (chains X)`;
        `D:linear_map`; `identity_map (chains X)`; `n:int`; `p:int`;
        `q:int`; `u:generator frag`; `v:generator frag`]
        TENSOR_MAPS_FRAG);
      MP_TAC(ISPECL [`tensor_product (chains X) (chains X)`;
        `tensor_product (chains X)
           (tensor_product (chains X) (chains X))`;
        `identity_map (chains X)`; `D:linear_map`; `n:int`; `p:int`;
        `q:int`; `u:generator frag`; `v:generator frag`]
        TENSOR_MAPS_FRAG)] THEN
    ASM_REWRITE_TAC[VALID_IDENTITY_MAP; MAP_FRAG_IDENTITY_MAP;
      INT_MUL_LZERO; INT_MUL_RZERO; SIGN_POWER_VALUES; INT_ADD_RID] THEN
    DISCH_THEN SUBST1_TAC THEN CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM] THEN GEN_TAC THEN
  MATCH_MP_TAC FRAG_INDUCTION THEN REWRITE_TAC[IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[MAP_FRAG_ADDITIVE; TENSOR_ASSOC_FRAG_ADDITIVE];
    ALL_TAC;
    REPEAT GEN_TAC THEN
    REWRITE_TAC[MAP_FRAG_ADDITIVE; TENSOR_ASSOC_FRAG_ADDITIVE] THEN
    SIMP_TAC[]] THEN
  X_GEN_TAC `g:generator` THEN REWRITE_TAC[CHAINS_MEMBER] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:simplex` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `frag_of g = abstract_frag (abstract_simplex s) /\
    abstract_member X n (abstract_simplex s)` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ABSTRACT_SIMPLEX_MEMBER] THEN
    REWRITE_TAC[abstract_simplex; abstract_frag;
      degeneracy_is_identity];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `a = abstract_simplex s` THEN
  SUBGOAL_THEN `&0 <= n` ASSUME_TAC THENL
   [ASM_MESON_TAC[ABSTRACT_MEMBER_DIMENSION]; ALL_TAC] THEN
  USE_THEN "ev" (MP_TAC o SPECL [`n:int`; `a:abstract_simplex`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  REWRITE_TAC[map_frag; tensor_assoc_frag; FRAG_EXTEND_ITLIST_SUM] THEN
  REWRITE_TAC[GSYM map_frag; GSYM tensor_assoc_frag] THEN
  (* both sides as double sums over the triangle q <= r *)
  SUBGOAL_THEN
   `!r. &0 <= r /\ r <= n
        ==> abstract_member X r
              (abstract_action X n a (identity_monotone r)) /\
            abstract_member X (n - r)
              (abstract_action X n a
                 (list_init ((n - r) + &1) (\k. r + k)))`
    (LABEL_TAC "fb") THENL
   [REPEAT STRIP_TAC THENL
     [MP_TAC(SPECL [`n:int`; `r:int`] IDENTITY_MONOTONE_FACTS) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `a:abstract_simplex`;
        `identity_monotone r`] ACTION_MEMBER);
      MP_TAC(SPECL [`n:int`; `r:int`] BACK_FACE_MONOTONE) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `a:abstract_simplex`;
        `list_init ((n - r) + &1) (\k. r + k)`] ACTION_MEMBER)] THEN
    ASM_REWRITE_TAC[INT_ARITH `(x + &1) - &1 = x`];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `ITLIST (\r c. frag_add
      (ITLIST (\q d. frag_add
         (tensor_frag q ((r - q) + (n - r))
            (abstract_frag (abstract_action X r
               (abstract_action X n a (identity_monotone r))
               (identity_monotone q)))
            (tensor_frag (r - q) (n - r)
               (abstract_frag (abstract_action X r
                  (abstract_action X n a (identity_monotone r))
                  (list_init ((r - q) + &1) (\k. q + k))))
               (abstract_frag (abstract_action X n a
                  (list_init ((n - r) + &1) (\k. r + k)))))) d)
         (list_init (r + &1) (\q. q)) frag_0) c)
      (list_init (n + &1) (\r. r)) frag_0` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ITLIST_FRAG_SUM_EQ THEN
    REWRITE_TAC[MEM_LIST_INIT_ID] THEN X_GEN_TAC `r:int` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `r <= n` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    USE_THEN "fb" (MP_TAC o SPEC `r:int`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    REWRITE_TAC[tensor_pair_frag] THEN
    USE_THEN "tm" (MP_TAC o SPECL [`n:int`; `r:int`; `n - r:int`;
      `abstract_frag (abstract_action X n a (identity_monotone r))`;
      `abstract_frag (abstract_action X n a
         (list_init ((n - r) + &1) (\k. r + k)))`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[ABSTRACT_FRAG_CARRIER]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    USE_THEN "ev" (MP_TAC o SPECL [`r:int`;
      `abstract_action X n a (identity_monotone r)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    REWRITE_TAC[TENSOR_FRAG_ITLIST_SUM] THEN
    REWRITE_TAC[tensor_assoc_frag; FRAG_EXTEND_ITLIST_SUM] THEN
    REWRITE_TAC[GSYM tensor_assoc_frag] THEN
    REWRITE_TAC[tensor_pair_frag; TENSOR_ASSOC_FRAG_TENSOR];
    ALL_TAC] THEN
  REWRITE_TAC[ITLIST_TRIANGLE_SWAP] THEN
  MATCH_MP_TAC ITLIST_FRAG_SUM_EQ THEN
  REWRITE_TAC[MEM_LIST_INIT_ID] THEN X_GEN_TAC `q:int` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `q <= n` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  USE_THEN "fb" (MP_TAC o SPEC `q:int`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  REWRITE_TAC[tensor_pair_frag] THEN
  USE_THEN "tm" (MP_TAC o SPECL [`n:int`; `q:int`; `n - q:int`;
    `abstract_frag (abstract_action X n a (identity_monotone q))`;
    `abstract_frag (abstract_action X n a
       (list_init ((n - q) + &1) (\k. q + k)))`]) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[ABSTRACT_FRAG_CARRIER]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  USE_THEN "ev" (MP_TAC o SPECL [`n - q:int`;
    `abstract_action X n a
       (list_init ((n - q) + &1) (\k. q + k))`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  REWRITE_TAC[TENSOR_FRAG_ITLIST_SUM_RIGHT] THEN
  MATCH_MP_TAC ITLIST_FRAG_SUM_EQ THEN
  REWRITE_TAC[MEM_LIST_INIT_ID] THEN X_GEN_TAC `s:int` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `q + s <= n` ASSUME_TAC THENL
    [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[tensor_pair_frag] THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `a:abstract_simplex`;
    `q:int`; `s:int`] FRONT_BACK_ACTIONS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[INT_ARITH `((q + s) - q) + (n - (q + s)):int = n - q`;
    INT_ARITH `(q + s) - q:int = s`;
    INT_ARITH `n - (q + s):int = (n - q) - s`]);;

(* the generators of a tensor of chains of degrees p and q are tensors
   of degrees p and q *)
let TENSOR_FRAG_SUPPORT = prove
 (`!p q u v g.
     g IN frag_support (tensor_frag p q u v)
     ==> ?a b. g = Tnpr (Deg p a) (Deg q b)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `frag_support (tensor_frag p q u v) SUBSET
    {g | ?a b. g = Tnpr (Deg p a) (Deg q b)}`
    (fun th -> MP_TAC(REWRITE_RULE[SUBSET; IN_ELIM_THM] th) THEN
               MESON_TAC[]) THEN
  REWRITE_TAC[tensor_frag] THEN
  MATCH_MP_TAC FRAG_SUPPORT_FRAG_EXTEND_SUBSET THEN
  EXISTS_TAC `(:generator)` THEN REWRITE_TAC[SUBSET_UNIV] THEN
  X_GEN_TAC `a:generator` THEN DISCH_TAC THEN
  MATCH_MP_TAC FRAG_SUPPORT_FRAG_EXTEND_SUBSET THEN
  EXISTS_TAC `(:generator)` THEN REWRITE_TAC[SUBSET_UNIV] THEN
  REWRITE_TAC[FRAG_SUPPORT_OF; SING_SUBSET; IN_ELIM_THM] THEN
  MESON_TAC[]);;

(* Theorem simpcoalgebra (c), on chains: for a reduced X, the
   coefficients in the coproduct of an abstract member a of dimension n
   of the tensors with the left degree n are those of the term r = n of
   (a), x (x) *, and those with the left degree 0 are those of the term
   r = 0, * (x) x *)
let COPRODUCT_END_COEFFICIENTS = prove
 (`!X n a.
     valid_simplicial_set X /\ reduced_simplicial_set X /\
     abstract_member X n a
     ==> (!u q v.
            dest_frag (map_frag (coproduct (simplicial_coalgebra X
                         (chains X))) n (abstract_frag a))
              (Tnpr (Deg n u) (Deg q v)) =
            dest_frag (tensor_pair_frag n (&0) a
                         (Absm (Dgop []) (base_point X)))
              (Tnpr (Deg n u) (Deg q v))) /\
         (!u q v.
            dest_frag (map_frag (coproduct (simplicial_coalgebra X
                         (chains X))) n (abstract_frag a))
              (Tnpr (Deg (&0) u) (Deg q v)) =
            dest_frag (tensor_pair_frag (&0) n
                         (Absm (Dgop []) (base_point X)) a)
              (Tnpr (Deg (&0) u) (Deg q v)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= n` ASSUME_TAC THENL
   [ASM_MESON_TAC[ABSTRACT_MEMBER_DIMENSION]; ALL_TAC] THEN
  MP_TAC(SPEC `X:simplicial_set` REDUCED_SIMPLICIAL_SET) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `a:abstract_simplex`]
    SIMPLICIAL_COPRODUCT_EVAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  REWRITE_TAC[ITLIST_FRAG_INTERVAL] THEN
  (* the sum is the term r = p plus the terms of the other left
     degrees r *)
  SUBGOAL_THEN
   `!p g. &0 <= p /\ p <= n /\
          (?u q v. g = Tnpr (Deg p u) (Deg q v))
          ==> dest_frag (iterate frag_add {r | &0 <= r /\ r <= n}
                (\r. tensor_pair_frag r (n - r)
                       (abstract_action X n a (identity_monotone r))
                       (abstract_action X n a
                          (list_init ((n - r) + &1) (\k. r + k))))) g =
              dest_frag (tensor_pair_frag p (n - p)
                (abstract_action X n a (identity_monotone p))
                (abstract_action X n a
                   (list_init ((n - p) + &1) (\k. p + k)))) g`
    (LABEL_TAC "split") THENL
   [REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `u:generator` (X_CHOOSE_THEN `q:int`
        (X_CHOOSE_THEN `v:generator` SUBST1_TAC))))) THEN
    W(fun (_,w) -> let t = rand(rator(lhand w)) in
      MP_TAC(ISPECL [rand t; rand(rator t); `p:int`]
        (MATCH_MP ITERATE_DELETE MONOIDAL_FRAG_ADD))) THEN
    ASM_REWRITE_TAC[FINITE_INT_SEG; IN_ELIM_THM] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[DEST_FRAG_ADD;
      INT_ARITH `a + b:int = a <=> b = &0`] THEN
    W(fun (_,w) -> let t = rand(rator(lhs w)) in
      MP_TAC(ISPECL [rand t; rand(rator t)] FRAG_SUPPORT_SUM)) THEN
    REWRITE_TAC[SUBSET; IN_UNIONS; IN_ELIM_THM; frag_support] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC I
      [TAUT `p <=> ~ ~p`] THEN DISCH_THEN(MP_TAC o MATCH_MP th)) THEN
    REWRITE_TAC[NOT_EXISTS_THM; IN_DELETE; IN_ELIM_THM] THEN
    X_GEN_TAC `t:generator->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `r:int`
      STRIP_ASSUME_TAC) MP_TAC) THEN
    ASM_REWRITE_TAC[GSYM frag_support] THEN
    REWRITE_TAC[tensor_pair_frag] THEN
    DISCH_THEN(MP_TAC o MATCH_MP TENSOR_FRAG_SUPPORT) THEN
    REWRITE_TAC[injectivity "generator"] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  (* the terms r = n and r = 0: a . [n] and a . [0] are abstract
     members of dimension 0, so the base point (Lemma reduced) *)
  MP_TAC(SPECL [`n:int`; `n:int`] BACK_FACE_MONOTONE) THEN
  MP_TAC(SPECL [`n:int`; `&0`] IDENTITY_MONOTONE_FACTS) THEN
  ASM_REWRITE_TAC[INT_LE_REFL] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `abstract_action X n a (list_init ((n - n) + &1) (\k. n + k)) =
    Absm (Dgop []) (base_point X) /\
    abstract_action X n a (identity_monotone (&0)) =
    Absm (Dgop []) (base_point X)`
    STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `a:abstract_simplex`;
        `list_init ((n - n) + &1) (\k. n + k)`] ACTION_MEMBER);
      MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `a:abstract_simplex`;
        `identity_monotone (&0)`] ACTION_MEMBER)] THEN
    ASM_REWRITE_TAC[INT_ARITH `((n - n) + &1) - &1 = &0`;
      INT_ARITH `(&0 + &1) - &1 = &0`];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THENL
   [USE_THEN "split" (MP_TAC o SPECL [`n:int`;
      `Tnpr (Deg n u) (Deg q v)`]);
    USE_THEN "split" (MP_TAC o SPECL [`&0`;
      `Tnpr (Deg (&0) u) (Deg q v)`])] THEN
  (ANTS_TAC THENL
    [ASM_REWRITE_TAC[INT_LE_REFL] THEN MESON_TAC[];
     DISCH_THEN SUBST1_TAC]) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[INT_SUB_REFL; INT_SUB_RZERO; INT_ADD_LID] THEN
  REWRITE_TAC[GSYM identity_monotone] THEN
  ASM_SIMP_TAC[ACTION_ELEMENTARY]);;

(* Theorem simpcoalgebra (c), bp-m8.tex: if X is reduced, with the
   generator * of degree 0, then for a generator x of degree n the terms
   of the coproduct of x with the left degree n are the one term x (x)
   *, and those with the left degree 0 the one term * (x) x; in
   particular the coproduct of * is * (x) * *)
let SIMPLICIAL_COPRODUCT_ENDS = prove
 (`!X n x.
     valid_simplicial_set X /\ reduced_simplicial_set X /\
     complex_member (chains X) n x
     ==> (!c p a q b.
            MEM (c,Tnpr (Deg p a) (Deg q b))
              (combination_terms
                 (apply_map_generator
                    (coproduct (simplicial_coalgebra X
                      (chains X))) n x))
            ==> (p = n ==> c = &1 /\ a = x /\ q = &0 /\
                           b = Gmsm (base_point X)) /\
                (p = &0 ==> c = &1 /\ a = Gmsm (base_point X) /\
                            q = n /\ b = x)) /\
         MEM (&1,Tnpr (Deg n x) (Deg (&0) (Gmsm (base_point X))))
           (combination_terms
              (apply_map_generator
                 (coproduct (simplicial_coalgebra X (chains X))) n x))
                   /\
         MEM (&1,Tnpr (Deg (&0) (Gmsm (base_point X))) (Deg n x))
           (combination_terms
              (apply_map_generator
                 (coproduct (simplicial_coalgebra X (chains X))) n x))
                   /\
         chain_of
           (apply_map_generator
              (coproduct (simplicial_coalgebra X (chains X))) (&0)
              (Gmsm (base_point X))) =
         frag_of (Tnpr (Deg (&0) (Gmsm (base_point X)))
                    (Deg (&0) (Gmsm (base_point X))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `X:simplicial_set` REDUCED_SIMPLICIAL_SET) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `s:simplex` (CONJUNCTS_THEN2 SUBST_ALL_TAC
    ASSUME_TAC) o REWRITE_RULE[CHAINS_MEMBER]) THEN
  SUBGOAL_THEN `frag_of (Gmsm s) = abstract_frag (abstract_simplex s) /\
    abstract_member X n (abstract_simplex s)` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ABSTRACT_SIMPLEX_MEMBER] THEN
    REWRITE_TAC[abstract_simplex; abstract_frag;
      degeneracy_is_identity];
    ALL_TAC] THEN
  ABBREV_TAC `a = abstract_simplex s` THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `a:abstract_simplex`]
    COPRODUCT_END_COEFFICIENTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[tensor_pair_frag; abstract_frag;
    degeneracy_is_identity] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    lhand(concl th) = `frag_of (Gmsm s)`)) THEN
  REWRITE_TAC[TENSOR_FRAG_CLAUSES; DEST_FRAG_OF; map_frag;
    FRAG_EXTEND_OF] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cn") (LABEL_TAC "c0")) THEN
  MP_TAC(SPEC `X:simplicial_set` VALID_SIMPLICIAL_COALGEBRA) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `simplicial_coalgebra X (chains X) =
    Clgb (chains X) (coproduct (simplicial_coalgebra X (chains X)))`
    SUBST1_TAC THENL
   [REWRITE_TAC[simplicial_coalgebra; LET_DEF; LET_END_DEF; coproduct];
    ALL_TAC] THEN
  ABBREV_TAC `D = coproduct (simplicial_coalgebra X (chains X))` THEN
  REWRITE_TAC[valid_coalgebra; valid_chain_map; VALID_MAP_ALT] THEN
  STRIP_TAC THEN
  (* (d) the coproduct of *: the term r = 0 = n of (a) *)
  SUBGOAL_THEN
   `chain_of (apply_map_generator D (&0) (Gmsm (base_point X))) =
    frag_of (Tnpr (Deg (&0) (Gmsm (base_point X)))
               (Deg (&0) (Gmsm (base_point X))))`
    ASSUME_TAC THENL
   [MP_TAC(SPECL [`X:simplicial_set`; `&0`;
      `Absm (Dgop []) (base_point X)`] SIMPLICIAL_COPRODUCT_EVAL) THEN
    ASM_REWRITE_TAC[abstract_frag; degeneracy_is_identity] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[map_frag; FRAG_EXTEND_OF] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[ITLIST_FRAG_INTERVAL] THEN
    SUBGOAL_THEN `{r:int | &0 <= r /\ r <= &0} = {&0}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[MATCH_MP ITERATE_SING MONOIDAL_FRAG_ADD] THEN
    SUBGOAL_THEN `list_init ((&0 - &0) + &1) (\k. &0 + k) =
      identity_monotone (&0)` SUBST1_TAC THENL
     [REWRITE_TAC[identity_monotone; INT_SUB_REFL; INT_ADD_LID];
      REWRITE_TAC[INT_SUB_REFL]] THEN
    MP_TAC(SPECL [`X:simplicial_set`; `&0`;
      `Absm (Dgop []) (base_point X)`] ACTION_ELEMENTARY) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    REWRITE_TAC[tensor_pair_frag; abstract_frag; degeneracy_is_identity;
      TENSOR_FRAG_CLAUSES];
    ASM_REWRITE_TAC[coproduct]] THEN
  ABBREV_TAC `y = apply_map_generator D n (Gmsm s)` THEN
  SUBGOAL_THEN `combination_in
    (complex_member (tensor_product (chains X) (chains X))) n y`
    MP_TAC THENL
   [EXPAND_TAC "y" THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`n:int`; `Gmsm s`] o
      check (fun th -> can (term_match [] `!n g. complex_member s n g
        ==> combination_in m k (apply_map_generator f n g)`)
        (concl th))) THEN
    ASM_REWRITE_TAC[INT_ADD_RID] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC `y:combination` (cases "combination")) THEN
  DISCH_THEN(X_CHOOSE_THEN `k:int` (X_CHOOSE_THEN
    `l:(int#generator)list` SUBST_ALL_TAC)) THEN
  REWRITE_TAC[combination_in; combination_terms] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[chain_of]) THEN
  MP_TAC(SPEC `l:(int#generator)list` VALID_TERMS_CHAIN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "su") (CONJUNCTS_THEN2
    (LABEL_TAC "co") (K ALL_TAC))) THEN
  SUBGOAL_THEN `!c g. MEM (c,g:generator) l ==> ~(c = &0)`
    (LABEL_TAC "nz") THENL
   [UNDISCH_TAC `valid_terms (l:(int#generator)list)` THEN
    REWRITE_TAC[valid_terms; GSYM ALL_MEM] THEN MESON_TAC[FST];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`c:int`; `p:int`; `u:generator`; `q:int`;
      `v:generator`] THEN
    DISCH_TAC THEN CONJ_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
    FIRST_ASSUM(fun th ->
      if can (term_match [] `MEM (c:int,g:generator) l`) (concl th)
      then USE_THEN "co" (MP_TAC o C MATCH_MP th) THEN
           USE_THEN "nz" (MP_TAC o C MATCH_MP th)
      else NO_TAC) THEN
    USE_THEN "cn" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "c0" (fun th -> REWRITE_TAC[th]) THEN
    (COND_CASES_TAC THENL [ALL_TAC; MESON_TAC[]]) THEN
    POP_ASSUM(STRIP_ASSUME_TAC o
      REWRITE_RULE[injectivity "generator"]) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC; ALL_TAC] THEN
  (* the generators x (x) * and * (x) x have the coefficient 1, so they
     are terms, with the coefficient 1 *)
  (W(fun (_,w) -> let t = rand(rand(rator w)) in
    SUBGOAL_THEN (list_mk_icomb "MEM"
      [t; `MAP SND (l:(int#generator)list)`]) MP_TAC) THENL
   [REWRITE_TAC[GSYM IN_SET_OF_LIST] THEN
    USE_THEN "su" (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[frag_support; IN_ELIM_THM] THEN
    USE_THEN "cn" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "c0" (fun th -> REWRITE_TAC[th]) THEN INT_ARITH_TAC;
    REWRITE_TAC[MEM_MAP; EXISTS_PAIR_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:int` (X_CHOOSE_THEN `g:generator`
      (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM)))) THEN
    FIRST_ASSUM(fun th ->
      if can (term_match [] `MEM (c:int,g:generator) l`) (concl th)
      then USE_THEN "co" (MP_TAC o C MATCH_MP th) else NO_TAC) THEN
    USE_THEN "cn" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "c0" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(SUBST_ALL_TAC o SYM) THEN ASM_REWRITE_TAC[]]));;
