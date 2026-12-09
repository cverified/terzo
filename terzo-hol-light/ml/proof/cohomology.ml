(* ========================================================================= *)
(* Cohomology classes (blueprint, section "The Whitehead tower", subsections *)
(* "Cochains and dot products" to "The cohomology class"): the kernel of an  *)
(* integer matrix with dual coordinates, the diagonalization that keeps its  *)
(* column operations, and the cocycle of a cyclic direct summand of H_n.     *)
(* ========================================================================= *)

needs "proof/smith_homology.ml";;
needs "port/cohomology.ml";;
needs "proof/nerves.ml";;

(* ------------------------------------------------------------------------- *)
(* Definition "Cochains".                                                    *)
(* ------------------------------------------------------------------------- *)

(* gamma_v, the linear extension of v : A -> int to chains, read off as the
   coefficient of the one generator of the free abelian group on :1 *)
let cochain_frag = new_definition
  `cochain_frag (v:A->int) x =
     dest_frag (frag_extend (\g. frag_cmul (v g) (frag_of
       one)) x) one`;;

(* the dot product x . y = sum_j x_j y_j of two vectors: gamma of x for
   the function j -> y_j *)
let frag_dot = new_definition
  `frag_dot (x:int frag) (y:int frag) = cochain_frag (\j.
    dest_frag y j) x`;;

(* the homomorphism e_i -> the vector of the row i of rows *)
let rows_map = new_definition
  `rows_map rows = frag_extend (\i. row_frag (list_nth rows i))`;;

(* the map x -> sum_(0 <= j < k) (x . t j) e_j of the columns t j *)
let column_transform = new_definition
  `column_transform k t x =
     group_sum (free_abelian_group (:int)) {j | &0 <= j /\ j < k}
       (\j. frag_cmul (frag_dot x (row_frag (t j))) (frag_of j))`;;

(* v is a cocycle with coefficients in Z/m: gamma_v d = 0 modulo m on
   the generators of C_(n+1) *)
let cocycle_modulo = new_definition
  `cocycle_modulo c m n v <=>
     !g. complex_member c (n + &1) g
         ==> (cochain_frag v (chain_of (differential c
           (n + &1) g)) == &0)
             (mod m)`;;

(* v takes the value 1 modulo m on a cycle z with m z a boundary *)
let unit_class = new_definition
  `unit_class c m n v <=>
     ?z. z IN group_kernel (FST (complex_of c) n,
                            FST (complex_of c) (n - &1))
                (SND (complex_of c) n) /\
         (cochain_frag v z == &1) (mod m) /\
         frag_cmul m z IN group_image (FST (complex_of c) (n + &1),
                                       FST (complex_of c) n)
                            (SND (complex_of c) (n + &1))`;;

(* ========================================================================= *)
(* The proofs, each after the helper lemmas it needs.                        *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Lemma "Evaluation".                                                       *)
(* ------------------------------------------------------------------------- *)

(* gamma_v is additive and takes the value v g on a generator *)
let COCHAIN_FRAG_CLAUSES = prove
 (`(!v:A->int. cochain_frag v frag_0 = &0) /\
   (!v:A->int g. cochain_frag v (frag_of g) = v g) /\
   (!v:A->int x y. cochain_frag v (frag_add x y) =
                   cochain_frag v x + cochain_frag v y) /\
   (!v:A->int x y. cochain_frag v (frag_sub x y) =
                   cochain_frag v x - cochain_frag v y) /\
   (!v:A->int x. cochain_frag v (frag_neg x) = --cochain_frag v x) /\
   (!v:A->int c x. cochain_frag v (frag_cmul c x) =
                   c * cochain_frag v x)`,
  REWRITE_TAC[cochain_frag; FRAG_EXTEND_0; FRAG_EXTEND_OF;
    FRAG_EXTEND_ADD; FRAG_EXTEND_SUB; FRAG_EXTEND_NEG; FRAG_EXTEND_CMUL;
    DEST_FRAG_0; DEST_FRAG_OF; DEST_FRAG_ADD; DEST_FRAG_SUB;
    DEST_FRAG_NEG; DEST_FRAG_CMUL] THEN
  INT_ARITH_TAC);;

(* the fold of evaluate_cochain adds gamma_v of the term list *)
let EVALUATE_COCHAIN_FOLD = prove
 (`!(v:generator->int) l acc.
     list_fold_left (\acc (a,g). add_int acc (multiply_int a (v g)))
       acc l =
     acc + cochain_frag v (terms_chain l)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[list_fold_left; terms_chain; COCHAIN_FRAG_CLAUSES;
    INT_ADD_RID] THEN
  GEN_TAC THEN SUBST1_TAC(ISPEC `h:int#generator` (GSYM PAIR)) THEN
  REWRITE_TAC[add_int; multiply_int] THEN INT_ARITH_TAC);;

(* (a) evaluate_cochain is gamma_v of the chain *)
let EVALUATE_COCHAIN = prove
 (`!c n v l.
     evaluate_cochain (Coch c n v) (Cmbn n l) =
     cochain_frag v (chain_of (Cmbn n l))`,
  REWRITE_TAC[evaluate_cochain; chain_of; EVALUATE_COCHAIN_FOLD] THEN
  INT_ARITH_TAC);;

(* gamma_v is linear in v, and gamma of the indicator of j is the
   coefficient at j *)
let COCHAIN_FRAG_FUNCTION = prove
 (`(!v w (x:A frag). cochain_frag (\g. v g + w g) x =
                     cochain_frag v x + cochain_frag w x) /\
   (!v w (x:A frag). cochain_frag (\g. v g - w g) x =
                     cochain_frag v x - cochain_frag w x) /\
   (!v (x:A frag). cochain_frag (\g. --v g) x = --cochain_frag v x) /\
   (!x:A frag. cochain_frag (\g. &0) x = &0) /\
   (!c v (x:A frag). cochain_frag (\g. c * v g) x =
                     c * cochain_frag v x) /\
   (!j (x:A frag). cochain_frag (\g. if g = j then &1 else &0) x =
                   dest_frag x j)`,
  let induct = prove
   (`!P:A frag->bool.
       P frag_0 /\ (!a. P(frag_of a)) /\
       (!c1 c2. P c1 /\ P c2 ==> P(frag_sub c1 c2)) ==> !c. P c`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`P:A frag->bool`; `(:A)`] FRAG_INDUCTION) THEN
    ASM_SIMP_TAC[SUBSET_UNIV; IN_UNIV]) in
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  SPEC_TAC(`x:A frag`,`x:A frag`) THEN MATCH_MP_TAC induct THEN
  REWRITE_TAC[COCHAIN_FRAG_CLAUSES; DEST_FRAG_0; DEST_FRAG_OF;
    DEST_FRAG_SUB] THEN
  SIMP_TAC[EQ_SYM_EQ] THEN INT_ARITH_TAC);;

(* the dot product is bilinear, with e_i . y = y_i and x . e_j = x_j *)
let FRAG_DOT_CLAUSES = prove
 (`(forall y. frag_dot frag_0 y = &0) /\
   (forall i y. frag_dot (frag_of i) y = dest_frag y i) /\
   (forall x x' y.
        frag_dot (frag_add x x') y = frag_dot x y + frag_dot x' y) /\
   (forall x x' y.
        frag_dot (frag_sub x x') y = frag_dot x y - frag_dot x' y) /\
   (forall x y. frag_dot (frag_neg x) y = --frag_dot x y) /\
   (forall c x y. frag_dot (frag_cmul c x) y = c * frag_dot x y) /\
   (forall x. frag_dot x frag_0 = &0) /\
   (forall x j. frag_dot x (frag_of j) = dest_frag x j) /\
   (forall x y y'.
        frag_dot x (frag_add y y') = frag_dot x y + frag_dot x y') /\
   (forall x y y'.
        frag_dot x (frag_sub y y') = frag_dot x y - frag_dot x y') /\
   (forall x y. frag_dot x (frag_neg y) = --frag_dot x y) /\
   (forall c x y. frag_dot x (frag_cmul c y) = c * frag_dot x y)`,
  REWRITE_TAC[frag_dot; COCHAIN_FRAG_CLAUSES; DEST_FRAG_0;
    DEST_FRAG_OF; DEST_FRAG_ADD; DEST_FRAG_SUB; DEST_FRAG_NEG;
    DEST_FRAG_CMUL; COCHAIN_FRAG_FUNCTION]);;

(* dot_product of valid rows is the dot product of their vectors; by
   induction on the first row, and inside on the second *)
let DOT_PRODUCT_VALID = prove
 (`!a b. valid_row a /\ valid_row b
         ==> dot_product a b = frag_dot (row_frag a) (row_frag b)`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[dot_product; row_frag; FRAG_DOT_CLAUSES] THEN
  SUBST1_TAC(ISPEC `h:int#int` (GSYM PAIR)) THEN
  SPEC_TAC(`FST (h:int#int)`,`i:int`) THEN
  SPEC_TAC(`SND (h:int#int)`,`x:int`) THEN
  X_GEN_TAC `x:int` THEN X_GEN_TAC `i:int` THEN
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[dot_product; row_frag; FRAG_DOT_CLAUSES;
     DEST_FRAG_0] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBST1_TAC(ISPEC `h:int#int` (GSYM PAIR)) THEN
  SPEC_TAC(`FST (h:int#int)`,`j:int`) THEN
  SPEC_TAC(`SND (h:int#int)`,`y:int`) THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[dot_product; VALID_ROW_CONS; row_frag; FRAG_DOT_CLAUSES;
    DEST_FRAG_ADD; DEST_FRAG_CMUL; DEST_FRAG_OF; add_int;
    multiply_int] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `i:int < j` THEN ASM_REWRITE_TAC[] THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `CONS (j:int,y:int) t'` o
      check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[VALID_ROW_CONS; row_frag; FRAG_DOT_CLAUSES] THEN
    DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `dest_frag (row_frag t') i = &0` SUBST1_TAC THENL
     [MATCH_MP_TAC ROW_FRAG_OUTSIDE THEN
      UNDISCH_TAC `ALL (\e:int#int. j < FST e) t'` THEN
      MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] ALL_IMP) THEN
      REWRITE_TAC[] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[DEST_FRAG_ADD; DEST_FRAG_CMUL; DEST_FRAG_OF] THEN
    ASM_SIMP_TAC[INT_ARITH `i:int < j ==> ~(i = j)`] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `i:int > j` THEN ASM_REWRITE_TAC[] THENL
   [FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_REWRITE_TAC[VALID_ROW_CONS; row_frag; FRAG_DOT_CLAUSES] THEN
    DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `dest_frag (row_frag t) j = &0` SUBST1_TAC THENL
     [MATCH_MP_TAC ROW_FRAG_OUTSIDE THEN
      UNDISCH_TAC `ALL (\e:int#int. i < FST e) t` THEN
      MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] ALL_IMP) THEN
      REWRITE_TAC[] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[DEST_FRAG_ADD; DEST_FRAG_CMUL; DEST_FRAG_OF;
      FRAG_DOT_CLAUSES] THEN
    ASM_SIMP_TAC[INT_ARITH `i:int > j ==> ~(j = i)`] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `i:int = j` SUBST_ALL_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t':(int#int)list` o
    check (is_forall o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `dest_frag (row_frag t') j = &0 /\
                dest_frag (row_frag t) j = &0` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC ROW_FRAG_OUTSIDE THENL
     [UNDISCH_TAC `ALL (\e:int#int. j < FST e) t'`;
      UNDISCH_TAC `ALL (\e:int#int. j < FST e) t`] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] ALL_IMP) THEN
    REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[DEST_FRAG_ADD; DEST_FRAG_CMUL; DEST_FRAG_OF;
    FRAG_DOT_CLAUSES] THEN
  INT_ARITH_TAC);;

(* (b) dot_product is the dot product of the vectors; unit_vector i is
   e_i *)
let DOT_PRODUCT = prove
 (`(!a b. valid_row a /\ valid_row b
          ==> dot_product a b = frag_dot (row_frag a) (row_frag b)) /\
   (!i. valid_row (unit_vector i) /\
        row_frag (unit_vector i) = frag_of i)`,
  REWRITE_TAC[DOT_PRODUCT_VALID; unit_vector; VALID_ROW_CONS; ALL;
    row_frag] THEN
  REWRITE_TAC[valid_row; MAP; ALL; strictly_sorted_by; LENGTH] THEN
  GEN_TAC THEN CONJ_TAC THENL [ARITH_TAC; CONV_TAC FRAG_MODULE]);;

(* the lifted loop of basis_position, from any starting position k *)
let BASIS_POSITION_LOOP = prove
 (`!bs g k.
     strictly_increasing bs
     ==> (!n. n < LENGTH bs /\ EL n bs = g
              ==> basis_position_loop g bs k = SOME (k + &n)) /\
         (~MEM g bs ==> basis_position_loop g bs k = NONE)`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[basis_position_loop; LENGTH; CONJUNCT1 LT; MEM;
    EQUAL_DATA] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `strictly_increasing t /\ ~MEM (h:generator) t`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `strictly_increasing (CONS h t)` THEN
    REWRITE_TAC[strictly_increasing; STRICTLY_SORTED_CONS_HD] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC STRICTLY_INCREASING_NOT_MEM THEN
    ASM_REWRITE_TAC[strictly_increasing];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`g:generator`; `k + &1:int`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
   [INDUCT_TAC THEN REWRITE_TAC[EL; HD; TL; LT_SUC; LT_0] THENL
     [DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[INT_ADD_RID];
      STRIP_TAC THEN
      SUBGOAL_THEN `~(g:generator = h)` (fun th ->
        REWRITE_TAC[th]) THENL
       [ASM_MESON_TAC[MEM_EL]; ALL_TAC] THEN
      ASM_SIMP_TAC[GSYM INT_OF_NUM_SUC] THEN
      AP_TERM_TAC THEN INT_ARITH_TAC];
    ASM_SIMP_TAC[DE_MORGAN_THM]]);;

(* (c) basis_position finds the position of an element of a strictly
   increasing list *)
let BASIS_POSITION = prove
 (`!bs g. strictly_increasing bs
          ==> (!i. &0 <= i /\ i < list_length bs /\ list_nth bs i = g
                   ==> basis_position bs g = SOME i) /\
              (~MEM g bs ==> basis_position bs g = NONE)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`bs:generator list`; `g:generator`; `&0:int`]
    BASIS_POSITION_LOOP) THEN
  ASM_REWRITE_TAC[basis_position; INT_ADD_LID] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[list_length; list_nth] THEN
  X_GEN_TAC `i:int` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `n:num` SUBST_ALL_TAC o
    REWRITE_RULE[GSYM INT_OF_NUM_EXISTS]) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_OF_NUM_LT; NUM_OF_INT_OF_NUM]) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Lemma "kernel_with_coordinates".                                          *)
(* ------------------------------------------------------------------------- *)

(* the tactic for an outer let in the goal: a variable is abbreviated,
   a pair or triple is split by its components *)
let OUTER_LET_TAC =
  let pair_exists = prove(`!p:A#B. ?x y. p = x,y`, MESON_TAC[PAIR])
  and triple_exists = prove(`!p:A#B#C. ?x y z. p = x,y,z`,
    MESON_TAC[PAIR]) in
  fun (asl,w as g) ->
    let t = find_term is_let w in
    let v,e = hd(fst(dest_let t)) in
    let fin = CONV_TAC(ONCE_DEPTH_CONV let_CONV) in
    if is_var v then (ABBREV_TAC (mk_eq(v,e)) THEN fin) g else
    match striplist dest_pair v with
      [x;y] ->
        (MP_TAC(ISPEC e pair_exists) THEN
         DISCH_THEN(X_CHOOSE_THEN x (X_CHOOSE_THEN y
           (fun th -> SUBST1_TAC th THEN ASSUME_TAC th))) THEN fin) g
    | [x;y;z] ->
        (MP_TAC(ISPEC e triple_exists) THEN
         DISCH_THEN(X_CHOOSE_THEN x (X_CHOOSE_THEN y (X_CHOOSE_THEN z
           (fun th -> SUBST1_TAC th THEN ASSUME_TAC th)))) THEN fin) g
    | _ -> failwith "OUTER_LET_TAC";;

(* the dot product is symmetric *)
let FRAG_DOT_SYM = prove
 (`!x y. frag_dot x y = frag_dot y x`,
  let induct = prove
   (`!P:int frag->bool.
       P frag_0 /\ (!a. P(frag_of a)) /\
       (!c1 c2. P c1 /\ P c2 ==> P(frag_sub c1 c2)) ==> !c. P c`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`P:int frag->bool`; `(:int)`] FRAG_INDUCTION) THEN
    ASM_SIMP_TAC[SUBSET_UNIV; IN_UNIV]) in
  GEN_TAC THEN MATCH_MP_TAC induct THEN
  SIMP_TAC[FRAG_DOT_CLAUSES]);;

(* w_a . u_b = [a = b] for the positions a, b of a list of pairs whose
   products are 1 on the pairs and 0 between different positions *)
let DUAL_POSITIONS = prove
 (`!V:(int frag#int frag)list.
     ALL (\p. frag_dot (SND p) (FST p) = &1) V /\
     PAIRWISE (\p q. frag_dot (SND p) (FST q) = &0 /\
                     frag_dot (SND q) (FST p) = &0) V
     ==> !a b. a < LENGTH V /\ b < LENGTH V
               ==> frag_dot (SND (EL a V)) (FST (EL b V)) =
                   if a = b then &1 else &0`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; LT] THEN
  REWRITE_TAC[ALL; PAIRWISE] THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM LT] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(SPEC `a:num` num_CASES) THEN
  STRUCT_CASES_TAC(SPEC `b:num` num_CASES) THEN
  REWRITE_TAC[EL; HD; TL; NOT_SUC; SUC_INJ; LT_0; LT_SUC] THEN
  ASM_SIMP_TAC[] THEN
  UNDISCH_TAC `ALL (\q. frag_dot (SND (h:int frag#int frag)) (FST q) =
     &0 /\ frag_dot (SND q) (FST h) = &0) t` THEN
  REWRITE_TAC[GSYM ALL_EL] THEN
  DISCH_THEN(fun th -> DISCH_THEN(MP_TAC o MATCH_MP th)) THEN
    SIMP_TAC[]);;

(* the recursion of a sum: s (LENGTH l) is the sum of the g x for the
   elements x of l when s 0 = 0 and s (n + 1) = s n + g (l_n); by
   induction on l, with s shifted by one *)
let ITLIST_FRAG_ADD_RECURSION = prove
 (`!(g:B->A frag) l s.
     s 0 = frag_0 /\
     (!n. n < LENGTH l ==> s (SUC n) = frag_add (s n) (g (EL n l)))
     ==> s (LENGTH l) = ITLIST frag_add (MAP g l) frag_0`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[LENGTH; MAP; ITLIST] THEN
  GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `\n. frag_sub (s (SUC n):A frag)
    (g (h:B))`) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN
      ASM_REWRITE_TAC[LT_0; EL; HD] THEN DISCH_THEN SUBST1_TAC THEN
      CONV_TAC FRAG_MODULE;
      X_GEN_TAC `n:num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `SUC n`) THEN
      ASM_REWRITE_TAC[LT_SUC; EL; TL] THEN DISCH_THEN SUBST1_TAC THEN
      CONV_TAC FRAG_MODULE];
    DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC FRAG_MODULE]);;

(* the column transformation for k = 0 and k = N + 1 *)
let COLUMN_TRANSFORM_CLAUSES = prove
 (`(forall t x. column_transform (&0) t x = frag_0) /\
   (forall N t x.
        column_transform (&(SUC N)) t x =
        frag_add (column_transform (&N) t x)
        (frag_cmul (frag_dot x (row_frag (t (&N)))) (frag_of (&N))))`,
  REWRITE_TAC[column_transform] THEN CONJ_TAC THENL
   [REWRITE_TAC[INT_ARITH `~(&0 <= j /\ j:int < &0)`; EMPTY_GSPEC;
      GROUP_SUM_CLAUSES_EXISTS; FREE_ABELIAN_GROUP];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `{j:int | &0 <= j /\ j < &(SUC N)} =
                &N INSERT {j | &0 <= j /\ j < &N}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INSERT; IN_ELIM_THM; GSYM INT_OF_NUM_SUC]
    THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ABELIAN_GROUP_SUM_CLAUSES o
    lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ABELIAN_FREE_ABELIAN_GROUP] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{j:int | &0 <= j /\ j < &N}` THEN
    REWRITE_TAC[INT_RANGE_CARD] THEN SET_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET_UNIV;
    INT_LT_REFL] THEN
  CONV_TAC FRAG_MODULE);;

(* the coefficients of the column transformation: x . t_i at i in
   {0, ..., k - 1}, and 0 elsewhere *)
let COLUMN_TRANSFORM_COEFF = prove
 (`!k t x i. &0 <= k
             ==> dest_frag (column_transform k t x) i =
                 if &0 <= i /\ i < k then frag_dot x (row_frag (t i))
                 else &0`,
  REPEAT GEN_TAC THEN DISCH_THEN(X_CHOOSE_THEN `n:num` SUBST1_TAC o
    REWRITE_RULE[GSYM INT_OF_NUM_EXISTS]) THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[COLUMN_TRANSFORM_CLAUSES; DEST_FRAG_0; DEST_FRAG_ADD;
    DEST_FRAG_CMUL; DEST_FRAG_OF] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN
  ASM_CASES_TAC `i:int = &n` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[INT_ARITH `&0 <= &n:int /\ &n < &n + &1`;
    INT_ARITH `~(&n:int < &n)`] THEN
  TRY INT_ARITH_TAC THEN
  ASM_SIMP_TAC[INT_ARITH `~(i:int = &n) ==> (i < &n + &1 <=> i < &n)`]
  THEN INT_ARITH_TAC);;

(* rows_map of the u after column_transform with the w is the sum of
   the (w . x) u *)
let ROWS_MAP_COLUMN_TRANSFORM = prove
 (`forall T x.
       rows_map (MAP FST T)
       (column_transform (list_length T) (\a. SND (list_nth T a)) x) =
       ITLIST frag_add
       (MAP (\p. frag_cmul (frag_dot (SND p) x) (FST p))
       (MAP (\p. row_frag (FST p),row_frag (SND p)) T))
       frag_0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM MAP_o; list_length] THEN
  MATCH_MP_TAC ITLIST_FRAG_ADD_RECURSION THEN
  REWRITE_TAC[COLUMN_TRANSFORM_CLAUSES; rows_map; FRAG_EXTEND_0;
    FRAG_EXTEND_ADD; FRAG_EXTEND_CMUL; FRAG_EXTEND_OF; o_THM] THEN
  REPEAT STRIP_TAC THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[LIST_NTH_OF_NUM; EL_MAP] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_ACCEPT_TAC FRAG_DOT_SYM);;

(* permutations are symmetric and have the same elements *)
let LIST_PERMUTATION_SYM_MEM = prove
 (`!l m:A list.
     list_permutation l m
     ==> list_permutation m l /\ (!x. MEM x l <=> MEM x m)`,
  REWRITE_TAC[list_permutation] THEN ONCE_REWRITE_TAC[MEM_FILTER_LENGTH]
  THEN MESON_TAC[]);;

(* the sum of the images of a list does not depend on the order; by
   induction on the list, taking its head out of the other list *)
let LIST_PERMUTATION_FRAG_SUM = prove
 (`!(f:A->B frag) l m.
     list_permutation l m
     ==> ITLIST frag_add (MAP f l) frag_0 =
         ITLIST frag_add (MAP f m) frag_0`,
  GEN_TAC THEN LIST_INDUCT_TAC THENL
   [MESON_TAC[LIST_PERMUTATION_NIL]; ALL_TAC] THEN
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP LIST_PERMUTATION_CONS_SPLIT)
  THEN REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:A list`; `w:A list`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `APPEND u w:A list`) THEN
  ASM_REWRITE_TAC[MAP; MAP_APPEND; ITLIST; ITLIST_APPEND] THEN
  DISCH_THEN SUBST1_TAC THEN
  ONCE_REWRITE_TAC[ITLIST_FRAG_ADD_ACCUMULATOR] THEN
  CONV_TAC FRAG_MODULE);;

(* PAIRWISE of a symmetric relation does not depend on the order; by
   induction on the list, taking its head out of the other list *)
let LIST_PERMUTATION_PAIRWISE = prove
 (`!(R:A->A->bool) l m.
     (!x y. R x y ==> R y x) /\ list_permutation l m
     ==> (PAIRWISE R l <=> PAIRWISE R m)`,
  GEN_TAC THEN LIST_INDUCT_TAC THENL
   [MESON_TAC[LIST_PERMUTATION_NIL]; ALL_TAC] THEN
  X_GEN_TAC `m:A list` THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LIST_PERMUTATION_CONS_SPLIT) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:A list`; `w:A list`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_eq(concl th) &&
    lhs(concl th) = `m:A list`)) THEN
  MP_TAC(ISPECL [`t:A list`; `APPEND u w:A list`]
    LIST_PERMUTATION_SYM_MEM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `APPEND u w:A list`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[PAIRWISE_APPEND; MEM_APPEND]) THEN
  REWRITE_TAC[PAIRWISE; PAIRWISE_APPEND; GSYM ALL_MEM; MEM; MEM_APPEND]
  THEN ASM_REWRITE_TAC[] THEN EQ_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

(* the dual basis property (ii) depends only on the pairs, not on
   their order *)
let DUAL_PERM = prove
 (`forall P V W.
       list_permutation V W
       ==> (ALL (\p. frag_dot (SND p) (FST p) = &1) V /\
            PAIRWISE
            (\p q.
                 frag_dot (SND p) (FST q) = &0 /\
                 frag_dot (SND q) (FST p) = &0)
            V /\
            (forall x.
                 x IN group_carrier (free_abelian_group P)
                 ==> x =
                     ITLIST frag_add
                     (MAP (\p. frag_cmul (frag_dot (SND p) x) (FST p))
                     V)
                     frag_0) <=>
            ALL (\p. frag_dot (SND p) (FST p) = &1) W /\
            PAIRWISE
            (\p q.
                 frag_dot (SND p) (FST q) = &0 /\
                 frag_dot (SND q) (FST p) = &0)
            W /\
            (forall x.
                 x IN group_carrier (free_abelian_group P)
                 ==> x =
                     ITLIST frag_add
                     (MAP (\p. frag_cmul (frag_dot (SND p) x) (FST p))
                     W)
                     frag_0))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`V:(int frag#int frag)list`; `W:(int frag#int
    frag)list`]
    LIST_PERMUTATION_SYM_MEM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\p q:int frag#int frag.
      frag_dot (SND p) (FST q) = &0 /\ frag_dot (SND q) (FST p) = &0`;
    `V:(int frag#int frag)list`; `W:(int frag#int frag)list`]
    LIST_PERMUTATION_PAIRWISE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[GSYM ALL_MEM] THEN
  SUBGOAL_THEN `!x. ITLIST frag_add
      (MAP (\p. frag_cmul (frag_dot (SND p) x) (FST p))
        (V:(int frag#int frag)list)) frag_0 =
    ITLIST frag_add
      (MAP (\p. frag_cmul (frag_dot (SND p) x) (FST p)) W) frag_0`
  (fun th -> REWRITE_TAC[th]) THEN
  GEN_TAC THEN MATCH_MP_TAC LIST_PERMUTATION_FRAG_SUM THEN
  ASM_REWRITE_TAC[]);;

(* the images of the elements that satisfy Q and of those that do not
   are a permutation of the images of all *)
let LIST_PERMUTATION_FILTER_SPLIT = prove
 (`!(f:A->B) Q l m.
     list_permutation
       (APPEND (MAP f (FILTER Q l))
          (APPEND m (MAP f (FILTER (\x. ~Q x) l))))
       (APPEND (MAP f l) m)`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[list_permutation; FILTER; MAP; APPEND; APPEND_NIL] THEN
  X_GEN_TAC `m:B list` THEN X_GEN_TAC `x:B` THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`m:B list`; `x:B`] o
    REWRITE_RULE[list_permutation]) THEN
  ASM_CASES_TAC `(Q:A->bool) h` THEN ASM_CASES_TAC `(f:A->B) h = x` THEN
  ASM_REWRITE_TAC[MAP; APPEND; FILTER; FILTER_APPEND; LENGTH_APPEND;
    LENGTH] THEN
  ARITH_TAC);;

(* removing the element at position k + n of a list read from position
   k: the list is L, the element, R, and the rest is L followed by R *)
let LIST_FILTERI_FROM_SPLIT = prove
 (`!(l:A list) k n.
     n < LENGTH l
     ==> ?L R. l = APPEND L (CONS (EL n l) R) /\
               list_filteri_from k (\q item. ~(q = k + &n)) l =
               APPEND L R`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; CONJUNCT1 LT] THEN
  GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[list_filteri_from; EL; HD; TL; LT_0; INT_ADD_RID] THENL
   [MAP_EVERY EXISTS_TAC [`[]:A list`; `t:A list`] THEN
    SIMP_TAC[APPEND; LIST_FILTERI_PAST; INT_ARITH `k:int < k + &1`];
    ALL_TAC] THEN
  REWRITE_TAC[LT_SUC] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(k:int = k + &(SUC n)) /\
                k + &(SUC n) = (k + &1) + &n` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`k + &1:int`; `n:num`]) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`L:A list`; `R:A list`] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`CONS (h:A) L`; `R:A list`] THEN
  REWRITE_TAC[APPEND; CONS_11] THEN CONJ_TAC THEN
  FIRST_ASSUM ACCEPT_TAC);;

(* removing the element at position p of a list: the list is L, the
   element, R, and the rest is L followed by R *)
let LIST_FILTERI_SPLIT = prove
 (`!(l:A list) p.
     &0 <= p /\ p < list_length l
     ==> ?L R. l = APPEND L (CONS (list_nth l p) R) /\
               list_filteri (\q item. ~(q = p)) l = APPEND L R`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ; GSYM INT_OF_NUM_EXISTS] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` SUBST1_TAC) THEN
  REWRITE_TAC[list_length; INT_OF_NUM_LT; LIST_NTH_OF_NUM;
    list_filteri] THEN
  DISCH_THEN(MP_TAC o SPEC `&0:int` o MATCH_MP LIST_FILTERI_FROM_SPLIT)
  THEN REWRITE_TAC[INT_ADD_LID]);;

(* (ii) is kept when u_b becomes u_b + c u_a and w_a becomes w_a - c w_b,
   for the first two pairs *)
let DUAL_BASIS_STEP = prove
 (`forall P ua wa ub wb c R.
       ALL (\p. frag_dot (SND p) (FST p) = &1)
       (CONS (ua,wa) (CONS (ub,wb) R)) /\
       PAIRWISE
       (\p q.
            frag_dot (SND p) (FST q) = &0 /\
            frag_dot (SND q) (FST p) = &0)
       (CONS (ua,wa) (CONS (ub,wb) R)) /\
       (forall x.
            x IN group_carrier (free_abelian_group P)
            ==> x =
                ITLIST frag_add
                (MAP (\p. frag_cmul (frag_dot (SND p) x) (FST p))
                (CONS (ua,wa) (CONS (ub,wb) R)))
                frag_0)
       ==> ALL (\p. frag_dot (SND p) (FST p) = &1)
           (CONS (ua,frag_sub wa (frag_cmul c wb))
           (CONS (frag_add ub (frag_cmul c ua),wb) R)) /\
           PAIRWISE
           (\p q.
                frag_dot (SND p) (FST q) = &0 /\
                frag_dot (SND q) (FST p) = &0)
           (CONS (ua,frag_sub wa (frag_cmul c wb))
           (CONS (frag_add ub (frag_cmul c ua),wb) R)) /\
           (forall x.
                x IN group_carrier (free_abelian_group P)
                ==> x =
                    ITLIST frag_add
                    (MAP (\p. frag_cmul (frag_dot (SND p) x) (FST p))
                    (CONS (ua,frag_sub wa (frag_cmul c wb))
                    (CONS (frag_add ub (frag_cmul c ua),wb) R)))
                    frag_0)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ALL; PAIRWISE; MAP; ITLIST; FRAG_DOT_CLAUSES] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM ALL_MEM]) THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN REPEAT CONJ_TAC THENL
   [INT_ARITH_TAC;
    INT_ARITH_TAC;
    ASM_SIMP_TAC[] THEN INT_ARITH_TAC;
    ASM_SIMP_TAC[] THEN INT_ARITH_TAC;
    ASM_SIMP_TAC[] THEN INT_ARITH_TAC;
    GEN_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:int frag`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
      GEN_REWRITE_TAC LAND_CONV [th]) THEN
    CONV_TAC FRAG_MODULE]);;

(* moving the second element of a list behind the next segment l *)
let LIST_PERMUTATION_MOVE_SECOND = prove
 (`!(a:A) x l m.
     list_permutation (CONS a (CONS x (APPEND l m)))
       (CONS a (APPEND l (CONS x m)))`,
  REWRITE_TAC[list_permutation; FILTER; FILTER_APPEND] THEN
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `(a:A) = x'` THEN ASM_CASES_TAC `(x:A) = x'` THEN
  ASM_REWRITE_TAC[LENGTH; LENGTH_APPEND] THEN ARITH_TAC);;

(* (ii) is kept when u_b becomes u_b + c_b u_a for the pairs b of B and
   w_a becomes w_a - sum c_b w_b; by induction on B, one step
   (DUAL_BASIS_STEP) and a permutation (DUAL_PERM) at a time *)
let DUAL_BASIS_ELIMINATION = prove
 (`forall P ua wa B Rest.
       ALL (\p. frag_dot (SND p) (FST p) = &1)
       (CONS (ua,wa) (APPEND (MAP (\b. FST b,FST (SND b)) B) Rest)) /\
       PAIRWISE
       (\p q.
            frag_dot (SND p) (FST q) = &0 /\
            frag_dot (SND q) (FST p) = &0)
       (CONS (ua,wa) (APPEND (MAP (\b. FST b,FST (SND b)) B) Rest)) /\
       (forall x.
            x IN group_carrier (free_abelian_group P)
            ==> x =
                ITLIST frag_add
                (MAP (\p. frag_cmul (frag_dot (SND p) x) (FST p))
                (CONS (ua,wa)
                (APPEND (MAP (\b. FST b,FST (SND b)) B) Rest)))
                frag_0)
       ==> ALL (\p. frag_dot (SND p) (FST p) = &1)
           (CONS
            (ua,
             frag_sub wa
             (ITLIST frag_add
              (MAP (\b. frag_cmul (SND (SND b)) (FST (SND b))) B)
             frag_0))
           (APPEND
            (MAP
             (\b.
                  frag_add (FST b) (frag_cmul (SND (SND b)) ua),
                  FST (SND b))
            B)
           Rest)) /\
           PAIRWISE
           (\p q.
                frag_dot (SND p) (FST q) = &0 /\
                frag_dot (SND q) (FST p) = &0)
           (CONS
            (ua,
             frag_sub wa
             (ITLIST frag_add
              (MAP (\b. frag_cmul (SND (SND b)) (FST (SND b))) B)
             frag_0))
           (APPEND
            (MAP
             (\b.
                  frag_add (FST b) (frag_cmul (SND (SND b)) ua),
                  FST (SND b))
            B)
           Rest)) /\
           (forall x.
                x IN group_carrier (free_abelian_group P)
                ==> x =
                    ITLIST frag_add
                    (MAP (\p. frag_cmul (frag_dot (SND p) x) (FST p))
                    (CONS
                     (ua,
                      frag_sub wa
                      (ITLIST frag_add
                       (MAP (\b. frag_cmul (SND (SND b)) (FST (SND b)))
                       B)
                      frag_0))
                    (APPEND
                     (MAP
                      (\b.
                           frag_add (FST b)
                           (frag_cmul (SND (SND b)) ua),
                           FST (SND b))
                     B)
                    Rest)))
                    frag_0)`,
  GEN_TAC THEN GEN_TAC THEN ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[MAP; ITLIST; APPEND] THEN
    REWRITE_TAC[FRAG_MODULE `frag_sub (wa:int frag) frag_0 = wa`];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`wa:int frag`; `Rest:(int frag#int frag)list`]
  THEN
  MP_TAC(ISPEC `h:int frag#int frag#int` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `ub:int frag` (X_CHOOSE_THEN
    `wc:int frag#int` SUBST1_TAC)) THEN
  MP_TAC(ISPEC `wc:int frag#int` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `wb:int frag` (X_CHOOSE_THEN
    `c:int` SUBST1_TAC)) THEN
  ABBREV_TAC `ub' = frag_add (ub:int frag) (frag_cmul (c:int) ua)` THEN
  ABBREV_TAC `R0 = APPEND (MAP (\b:int frag#int frag#int.
    FST b,FST (SND b)) t) (Rest:(int frag#int frag)list)` THEN
  ABBREV_TAC `R1 = APPEND (MAP (\b:int frag#int frag#int.
    frag_add (FST b) (frag_cmul (SND (SND b)) ua),FST (SND b)) t)
    (Rest:(int frag#int frag)list)` THEN
  ABBREV_TAC `S = ITLIST frag_add (MAP (\b:int frag#int frag#int.
    frag_cmul (SND (SND b)) (FST (SND b))) t) frag_0` THEN
  SUBGOAL_THEN
   `APPEND (MAP (\b:int frag#int frag#int. FST b,FST (SND b))
      (CONS (ub,wb,c) t)) Rest = CONS (ub,wb) R0 /\
    APPEND (MAP (\b:int frag#int frag#int.
      frag_add (FST b) (frag_cmul (SND (SND b)) ua),FST (SND b))
      (CONS (ub,wb,c) t)) Rest = CONS (ub',wb) R1 /\
    ITLIST frag_add (MAP (\b:int frag#int frag#int.
      frag_cmul (SND (SND b)) (FST (SND b))) (CONS (ub,wb,
        c) t)) frag_0 =
    frag_add (frag_cmul c wb) S`
  (fun th -> REWRITE_TAC[th]) THENL
   [MAP_EVERY EXPAND_TAC ["ub'"; "R0"; "R1"; "S"] THEN
    REWRITE_TAC[MAP; APPEND; ITLIST];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `c:int` o MATCH_MP DUAL_BASIS_STEP) THEN
  ASM_REWRITE_TAC[] THEN
  EXPAND_TAC "R0" THEN
  REWRITE_TAC[MATCH_MP (SPEC `P:int->bool` DUAL_PERM)
    (ISPECL [`(ua:int frag,frag_sub (wa:int frag) (frag_cmul
      (c:int) wb))`;
      `(ub':int frag,wb:int frag)`;
      `MAP (\b:int frag#int frag#int. FST b,FST (SND b)) t`;
      `Rest:(int frag#int frag)list`]
        LIST_PERMUTATION_MOVE_SECOND)] THEN
  FIRST_X_ASSUM(fun ih -> DISCH_THEN(MP_TAC o MATCH_MP ih o
    check (fun th -> true))) THEN
  ASM_REWRITE_TAC[] THEN
  EXPAND_TAC "R1" THEN
  REWRITE_TAC[MATCH_MP (SPEC `P:int->bool` DUAL_PERM)
    (ISPECL [`(ua:int frag,frag_sub (wa:int frag)
               (frag_add (frag_cmul (c:int) wb) (S:int frag)))`;
      `(ub':int frag,wb:int frag)`;
      `MAP (\b:int frag#int frag#int.
         frag_add (FST b) (frag_cmul (SND (SND b)) ua),FST (SND b)) t`;
      `Rest:(int frag#int frag)list`]
        LIST_PERMUTATION_MOVE_SECOND)] THEN
  REWRITE_TAC[FRAG_MODULE `frag_sub (frag_sub wa (frag_cmul c wb)) S =
    frag_sub (wa:int frag) (frag_add (frag_cmul c wb) S)`]);;

(* rows in echelon form, the latest pivot first: a combination of them
   plus a vector without entries in the pivot columns is 0 only when
   all coefficients are 0 (by induction on the list: the latest row is
   added to the vector, which keeps it without entries in the older
   pivot columns, and then its pivot column gives its coefficient) *)
let ECHELON_INDEPENDENT = prove
 (`forall S f y.
       (forall i.
            i < LENGTH S
            ==> valid_row (FST (EL i S)) /\
                ~(row_entry (FST (EL i S)) (SND (EL i S)) = &0) /\
                dest_frag y (SND (EL i S)) = &0 /\
                (forall k.
                     k < i
                     ==> ALL (\e. SND (EL i S) < FST e) (FST (EL k S))))
                       /\
       frag_add
       (ITLIST frag_add
        (MAP (\s. frag_cmul (f s) (row_frag (FST s))) S)
       frag_0)
       y =
       frag_0
       ==> ALL (\s. f s = &0) S`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL] THEN
  MAP_EVERY X_GEN_TAC [`f:(int#int)list#int->int`; `y:int frag`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`f:(int#int)list#int->int`;
    `frag_add y (frag_cmul (f (h:(int#int)list#int))
       (row_frag (FST h)))`]) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `SUC i`) THEN
      ASM_REWRITE_TAC[LENGTH; LT_SUC; EL; TL] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[DEST_FRAG_ADD; DEST_FRAG_CMUL] THEN CONJ_TAC THENL
       [SUBGOAL_THEN `dest_frag (row_frag (FST (h:(int#int)list#int)))
                        (SND (EL i (t:((int#int)list#int)list))) = &0`
        SUBST1_TAC THENL
         [MATCH_MP_TAC ROW_FRAG_OUTSIDE THEN
          FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN
          REWRITE_TAC[LT_0; EL; HD] THEN
          MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] ALL_IMP) THEN
          SIMP_TAC[INT_LT_IMP_NE];
          INT_ARITH_TAC];
        X_GEN_TAC `k:num` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `SUC k`) THEN
        ASM_REWRITE_TAC[LT_SUC; EL; TL]];
      UNDISCH_TAC `frag_add (ITLIST frag_add
        (MAP (\s. frag_cmul ((f:(int#int)list#int->int) s)
           (row_frag (FST s))) (CONS h t)) frag_0) y = frag_0` THEN
      REWRITE_TAC[MAP; ITLIST] THEN CONV_TAC FRAG_MODULE];
    DISCH_TAC THEN ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `ITLIST frag_add (MAP (\s. frag_cmul
     ((f:(int#int)list#int->int) s) (row_frag (FST s))) t) frag_0 =
     frag_0` ASSUME_TAC THENL
   [UNDISCH_TAC `ALL (\s. (f:(int#int)list#int->int) s = &0) t` THEN
    SPEC_TAC(`t:((int#int)list#int)list`,`t:((int#int)list#int)list`)
    THEN LIST_INDUCT_TAC THEN ASM_SIMP_TAC[ALL; MAP; ITLIST] THEN
    STRIP_TAC THEN CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN
  REWRITE_TAC[LENGTH; LT_0; EL; HD] THEN STRIP_TAC THEN
  UNDISCH_TAC `frag_add (ITLIST frag_add
    (MAP (\s. frag_cmul ((f:(int#int)list#int->int) s)
       (row_frag (FST s))) (CONS h t)) frag_0) y = frag_0` THEN
  ASM_REWRITE_TAC[MAP; ITLIST; FRAG_EQ; FUN_EQ_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `SND (h:(int#int)list#int)`) THEN
  ASM_SIMP_TAC[DEST_FRAG_ADD; DEST_FRAG_CMUL; DEST_FRAG_0;
    GSYM ROW_ENTRY] THEN
  ASM_REWRITE_TAC[INT_ADD_RID; INT_ENTIRE]);;

(* the pairs of vectors of the first items of kernel_reduce, read from
   the index k, are the (e_i, e_i) *)
let UNIT_ITEMS_VECTORS = prove
 (`!rows k.
     MAP (\p. row_frag (FST p),row_frag (SND p))
       (MAP (\it. FST it,FST (SND it))
          (list_mapi_from k (\i r. unit_vector i,unit_vector i,
            r) rows)) =
     list_mapi_from k (\i (r:(int#int)list). frag_of i,frag_of i) rows`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[list_mapi_from; MAP;
    DOT_PRODUCT]);;

(* the pairs (e_i, e_i) for k <= i < k + n: dual to each other, and the
   sum of the (e_i . x) e_i is x on these i and 0 elsewhere; by
   induction on the list *)
let UNIT_PAIRS_DUAL = prove
 (`!rows k.
     ALL (\p. frag_dot (SND p) (FST p) = &1)
       (list_mapi_from k (\i (r:(int#int)list). frag_of i,
         frag_of i) rows) /\
     (!p. MEM p (list_mapi_from k (\i (r:(int#int)list). frag_of
       i,frag_of i)
                   rows)
          ==> ?i. k <= i /\ p = frag_of i,frag_of i) /\
     PAIRWISE (\p q. frag_dot (SND p) (FST q) = &0 /\
                     frag_dot (SND q) (FST p) = &0)
       (list_mapi_from k (\i (r:(int#int)list). frag_of i,
         frag_of i) rows) /\
     (!x j. dest_frag (ITLIST frag_add
              (MAP (\p. frag_cmul (frag_dot (SND p) x) (FST p))
                (list_mapi_from k (\i (r:(int#int)list). frag_of
                  i,frag_of i)
                   rows)) frag_0) j =
            if k <= j /\ j < k + &(LENGTH rows) then dest_frag x j
            else &0)`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[list_mapi_from; ALL; MEM; PAIRWISE; MAP; ITLIST;
    DEST_FRAG_0; LENGTH; INT_ADD_RID] THEN
  REWRITE_TAC[INT_ARITH `~(k <= j /\ j:int < k)`] THEN
  GEN_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `k + &1:int`) THEN
  STRIP_TAC THEN
  ASM_REWRITE_TAC[FRAG_DOT_CLAUSES; DEST_FRAG_OF; DEST_FRAG_ADD;
    DEST_FRAG_CMUL] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[INT_ARITH `k + &1 <= i ==> k:int <= i`; INT_LE_REFL];
    REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `p:int frag#int frag` THEN
    DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o C MATCH_MP th o
      check (fun th -> is_forall(concl th) &&
        is_imp(snd(dest_forall(concl th)))))) THEN
    DISCH_THEN(X_CHOOSE_THEN `i:int` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[FRAG_DOT_CLAUSES; DEST_FRAG_OF] THEN
    ASM_SIMP_TAC[INT_ARITH `k + &1 <= i ==> ~(i:int = k) /\ ~(k = i)`];
    REPEAT GEN_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN
    ASM_CASES_TAC `j:int = k` THEN ASM_REWRITE_TAC[] THENL
     [REWRITE_TAC[INT_ARITH `~(k + &1 <= k:int)`; INT_LE_REFL] THEN
      REWRITE_TAC[INT_ARITH `k:int < k + &n + &1`] THEN INT_ARITH_TAC;
      ASM_SIMP_TAC[INT_ARITH `~(j:int = k)
        ==> (k + &1 <= j <=> k <= j) /\
            (j < k + &1 + &n <=> j < k + &n + &1)`] THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC]]);;

(* the first state of kernel_reduce is good *)
let KERNEL_INITIAL_GOOD = prove
 (`forall rows P.
       ALL valid_row rows /\ P = {i | &0 <= i /\ i < list_length rows}
       ==> ALL
           (\it.
                rows_over P [FST it; FST (SND it)] /\
                valid_row (SND (SND it)) /\
                row_frag (SND (SND it)) =
                rows_map rows (row_frag (FST it)))
           (APPEND
            (list_mapi (\i r. unit_vector i,unit_vector i,r) rows)
           (MAP FST
             ([]:(((int#int)list#(int#int)list#(int#int)list)#
               int)list)))
             /\
           ALL
           (\p.
                rows_over P [FST p; SND p] /\
                rows_map rows (row_frag (FST p)) = frag_0)
           [] /\
           ALL (\p. frag_dot (SND p) (FST p) = &1)
           (MAP (\p. row_frag (FST p),row_frag (SND p))
           (APPEND
            (MAP (\it. FST it,FST (SND it))
            (APPEND
             (list_mapi (\i r. unit_vector i,unit_vector i,r) rows)
            (MAP FST
              ([]:(((int#int)list#(int#int)list#(int#int)list)#
                int)list))))
           [])) /\
           PAIRWISE
           (\p q.
                frag_dot (SND p) (FST q) = &0 /\
                frag_dot (SND q) (FST p) = &0)
           (MAP (\p. row_frag (FST p),row_frag (SND p))
           (APPEND
            (MAP (\it. FST it,FST (SND it))
            (APPEND
             (list_mapi (\i r. unit_vector i,unit_vector i,r) rows)
            (MAP FST
              ([]:(((int#int)list#(int#int)list#(int#int)list)#
                int)list))))
           [])) /\
           (forall x.
                x IN group_carrier (free_abelian_group P)
                ==> x =
                    ITLIST frag_add
                    (MAP (\p. frag_cmul (frag_dot (SND p) x) (FST p))
                    (MAP (\p. row_frag (FST p),row_frag (SND p))
                    (APPEND
                     (MAP (\it. FST it,FST (SND it))
                     (APPEND
                      (list_mapi (\i r. unit_vector i,unit_vector i,r)
                      rows)
                     (MAP FST
                       ([]:(((int#int)list#(int#int)list#(int#int)list)#
                         int)list))))
                    [])))
                    frag_0) /\
           (forall i.
                i < LENGTH
                  ([]:(((int#int)list#(int#int)list#(int#int)list)#
                    int)list)
                ==> ~(row_entry (SND (SND (FST (EL i
                  ([]:(((int#int)list#(int#int)list#(int#int)list)#
                    int)list)))))
                      (SND (EL i
                        ([]:(((int#int)list#(int#int)list#(int#
                          int)list)#int)list)))
                        =
                      &0) /\
                    ALL
                    (\it.
                         ALL (\e. SND (EL i
                           ([]:(((int#int)list#(int#int)list#(int#
                             int)list)#int)list))
                           < FST e) (SND (SND it)))
                    (list_mapi (\i r. unit_vector i,unit_vector i,r)
                    rows) /\
                    (forall k.
                         k < i
                         ==>
                           ALL (\e. SND (EL i
                           ([]:(((int#int)list#(int#int)list#(int#
                             int)list)#int)list))
                           < FST e)
                             (SND (SND (FST (EL k
                               ([]:(((int#int)list#(int#int)list#(int#
                                 int)list)#int)list)))))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  REWRITE_TAC[MAP; APPEND_NIL; ALL; LENGTH; CONJUNCT1 LT] THEN
  REWRITE_TAC[list_mapi; UNIT_ITEMS_VECTORS; UNIT_PAIRS_DUAL] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM ALL_EL] THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[LIST_MAPI_FROM_EL] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[LIST_MAPI_FROM_EL; INT_ADD_LID] THEN
    REWRITE_TAC[DOT_PRODUCT; rows_over; ALL; IN_ELIM_THM;
      unit_vector; rows_map; FRAG_EXTEND_OF; LIST_NTH_OF_NUM] THEN
    ASM_REWRITE_TAC[INT_POS; list_length; INT_OF_NUM_LT;
      GSYM unit_vector; DOT_PRODUCT] THEN
    UNDISCH_TAC `ALL valid_row (rows:((int#int)list)list)` THEN
    REWRITE_TAC[GSYM ALL_EL] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `x:int frag` THEN
  REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; frag_support; SUBSET]
  THEN DISCH_TAC THEN REWRITE_TAC[FRAG_EQ; FUN_EQ_THM] THEN
  X_GEN_TAC `j:int` THEN
  REWRITE_TAC[UNIT_PAIRS_DUAL; INT_ADD_LID; GSYM list_length] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j:int`) THEN ASM_REWRITE_TAC[] THEN
  MESON_TAC[]);;

(* list_permutation is transitive, invariant under a common prefix, and
   holds between APPEND a b and APPEND b a *)
let LIST_PERMUTATION_APPEND = prove
 (`(!l m n:A list.
      list_permutation l m /\ list_permutation m n
      ==> list_permutation l n) /\
   (!p l m:A list.
      list_permutation l m
      ==> list_permutation (APPEND p l) (APPEND p m)) /\
   (!a b:A list. list_permutation (APPEND a b) (APPEND b a))`,
  REWRITE_TAC[list_permutation; FILTER_APPEND; LENGTH_APPEND] THEN
  MESON_TAC[ADD_SYM]);;

(* moving the items with an empty row to the kernel keeps a state good *)
let KERNEL_PARTITION_GOOD = prove
 (`forall rows P items S kernel.
       ALL valid_row rows /\
       P = {i | &0 <= i /\ i < list_length rows} /\
       ALL
       (\it.
            rows_over P [FST it; FST (SND it)] /\
            valid_row (SND (SND it)) /\
            row_frag (SND (SND it)) = rows_map rows (row_frag (FST it)))
       (APPEND items (MAP FST S)) /\
       ALL
       (\p.
            rows_over P [FST p; SND p] /\
            rows_map rows (row_frag (FST p)) = frag_0)
       kernel /\
       ALL (\p. frag_dot (SND p) (FST p) = &1)
       (MAP (\p. row_frag (FST p),row_frag (SND p))
       (APPEND
        (MAP (\it. FST it,FST (SND it)) (APPEND items (MAP FST S)))
       kernel)) /\
       PAIRWISE
       (\p q.
            frag_dot (SND p) (FST q) = &0 /\
            frag_dot (SND q) (FST p) = &0)
       (MAP (\p. row_frag (FST p),row_frag (SND p))
       (APPEND
        (MAP (\it. FST it,FST (SND it)) (APPEND items (MAP FST S)))
       kernel)) /\
       (forall x.
            x IN group_carrier (free_abelian_group P)
            ==> x =
                ITLIST frag_add
                (MAP (\p. frag_cmul (frag_dot (SND p) x) (FST p))
                (MAP (\p. row_frag (FST p),row_frag (SND p))
                (APPEND
                 (MAP (\it. FST it,FST (SND it))
                 (APPEND items (MAP FST S)))
                kernel)))
                frag_0) /\
       (forall i.
            i < LENGTH S
            ==> ~(row_entry (SND (SND (FST (EL i S)))) (SND (EL i S)) =
                  &0) /\
                ALL
                (\it. ALL (\e. SND (EL i S) < FST e) (SND (SND it)))
                items /\
                (forall k.
                     k < i
                     ==> ALL (\e. SND (EL i S) < FST e)
                         (SND (SND (FST (EL k S))))))
       ==> ALL
           (\it.
                rows_over P [FST it; FST (SND it)] /\
                valid_row (SND (SND it)) /\
                row_frag (SND (SND it)) =
                rows_map rows (row_frag (FST it)))
           (APPEND (FILTER (\it. ~(SND (SND it) = [])) items)
           (MAP FST S)) /\
           ALL
           (\p.
                rows_over P [FST p; SND p] /\
                rows_map rows (row_frag (FST p)) = frag_0)
           (APPEND
            (MAP (\it. FST it,FST (SND it))
            (FILTER (\it. SND (SND it) = []) items))
           kernel) /\
           ALL (\p. frag_dot (SND p) (FST p) = &1)
           (MAP (\p. row_frag (FST p),row_frag (SND p))
           (APPEND
            (MAP (\it. FST it,FST (SND it))
            (APPEND (FILTER (\it. ~(SND (SND it) = [])) items)
            (MAP FST S)))
           (APPEND
            (MAP (\it. FST it,FST (SND it))
            (FILTER (\it. SND (SND it) = []) items))
           kernel))) /\
           PAIRWISE
           (\p q.
                frag_dot (SND p) (FST q) = &0 /\
                frag_dot (SND q) (FST p) = &0)
           (MAP (\p. row_frag (FST p),row_frag (SND p))
           (APPEND
            (MAP (\it. FST it,FST (SND it))
            (APPEND (FILTER (\it. ~(SND (SND it) = [])) items)
            (MAP FST S)))
           (APPEND
            (MAP (\it. FST it,FST (SND it))
            (FILTER (\it. SND (SND it) = []) items))
           kernel))) /\
           (forall x.
                x IN group_carrier (free_abelian_group P)
                ==> x =
                    ITLIST frag_add
                    (MAP (\p. frag_cmul (frag_dot (SND p) x) (FST p))
                    (MAP (\p. row_frag (FST p),row_frag (SND p))
                    (APPEND
                     (MAP (\it. FST it,FST (SND it))
                     (APPEND (FILTER (\it. ~(SND (SND it) = [])) items)
                     (MAP FST S)))
                    (APPEND
                     (MAP (\it. FST it,FST (SND it))
                     (FILTER (\it. SND (SND it) = []) items))
                    kernel))))
                    frag_0) /\
           (forall i.
                i < LENGTH S
                ==> ~(row_entry (SND (SND (FST (EL i S))))
                      (SND (EL i S)) =
                      &0) /\
                    ALL
                    (\it.
                         ALL (\e. SND (EL i S) < FST e) (SND (SND it)))
                    (FILTER (\it. ~(SND (SND it) = [])) items) /\
                    (forall k.
                         k < i
                         ==> ALL (\e. SND (EL i S) < FST e)
                             (SND (SND (FST (EL k S))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_eq(concl th) &&
    lhs(concl th) = `P:int->bool`)) THEN
  SUBGOAL_THEN
   `list_permutation
      (MAP (\p:(int#int)list#(int#int)list. row_frag (FST p),
                                             row_frag (SND p))
        (APPEND (MAP (\it:(int#int)list#(int#int)list#(int#int)list. FST
          it,FST (SND it))
          (APPEND (FILTER
            (\it:(int#int)list#(int#int)list#(int#int)list. ~(SND (SND
            it) = [])) items)
             (MAP FST
               (S:(((int#int)list#(int#int)list#(int#int)list)#
                 int)list))))
         (APPEND (MAP (\it:(int#int)list#(int#int)list#(int#int)list.
           FST it,FST (SND it))
           (FILTER (\it:(int#int)list#(int#int)list#(int#int)list. SND
             (SND it) = []) items)) kernel)))
      (MAP (\p:(int#int)list#(int#int)list. row_frag (FST p),
                                             row_frag (SND p))
        (APPEND (MAP (\it:(int#int)list#(int#int)list#(int#int)list. FST
          it,FST (SND it))
          (APPEND items (MAP FST
            (S:(((int#int)list#(int#int)list#(int#int)list)#int)list))))
            kernel))`
  MP_TAC THENL
   [REWRITE_TAC[MAP_APPEND; GSYM APPEND_ASSOC] THEN
    MATCH_MP_TAC(CONJUNCT1 LIST_PERMUTATION_APPEND) THEN
    W(fun (asl,w) ->
      let x = lhand(lhand(snd(dest_exists w))) in
      let a1 = rand(rator x) and rest = rand x in
      let b = rand(rator rest) and ck = rand rest in
      let c = rand(rator ck) and k = rand ck in
      let app u v = mk_comb(mk_comb(`APPEND:(int frag#int frag)list->
        (int frag#int frag)list->(int frag#int frag)list`,u),v) in
      EXISTS_TAC (app a1 (app (app b k) c))) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(CONJUNCT1(CONJUNCT2 LIST_PERMUTATION_APPEND)) THEN
      REWRITE_TAC[GSYM APPEND_ASSOC] THEN
      MATCH_MP_TAC(CONJUNCT1(CONJUNCT2 LIST_PERMUTATION_APPEND)) THEN
      REWRITE_TAC[CONJUNCT2(CONJUNCT2 LIST_PERMUTATION_APPEND)];
      MP_TAC(ISPECL
       [`(\p:(int#int)list#(int#int)list. row_frag (FST p),
                                           row_frag (SND p)) o
         (\it:(int#int)list#(int#int)list#(int#int)list. FST it,
           FST (SND it))`;
        `\it:(int#int)list#(int#int)list#(int#int)list. ~(SND (SND
          it) = [])`;
          `items:((int#int)list#(int#int)list#(int#int)list)list`;
        `APPEND (MAP (\p:(int#int)list#(int#int)list. row_frag (FST p),
                                           row_frag (SND p))
                  (MAP (\it:(int#int)list#(int#int)list#(int#int)list.
                    FST it,FST (SND it))
                    (MAP FST
                      (S:(((int#int)list#(int#int)list#(int#int)list)#
                        int)list))))
           (MAP (\p:(int#int)list#(int#int)list. row_frag (FST p),
                                           row_frag (SND p)) kernel)`]
        LIST_PERMUTATION_FILTER_SPLIT) THEN
      REWRITE_TAC[MAP_o; GSYM APPEND_ASSOC]];
    DISCH_THEN(MP_TAC o MATCH_MP (SPEC `{i | &0 <= i
      /\ i < list_length (rows:((int#int)list)list)}` DUAL_PERM)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ALL_APPEND; GSYM ALL_MEM]) THEN
  ASM_REWRITE_TAC[ALL_APPEND; GSYM ALL_MEM; MEM_FILTER; MEM_MAP] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o check (fun th ->
     is_conj(concl th) &&
      is_forall(lhand(concl th)))) THEN MESON_TAC[];
    FIRST_ASSUM(MP_TAC o CONJUNCT2 o check (fun th ->
      is_conj(concl th) && is_forall(lhand(concl th)))) THEN
    REWRITE_TAC[MEM_MAP] THEN MESON_TAC[];
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `pr:(int#int)list#(int#int)list` THEN
    X_GEN_TAC `it:(int#int)list#(int#int)list#(int#int)list` THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC) THEN
    FIRST_ASSUM(MP_TAC o C MP (ASSUME `MEM
      (it:(int#int)list#(int#int)list#(int#int)list) items`) o
      SPEC `it:(int#int)list#(int#int)list#(int#int)list` o CONJUNCT1 o
        check (fun th ->
      is_conj(concl th) && is_forall(lhand(concl th)))) THEN
    REWRITE_TAC[ASSUME `SND (SND
      (it:(int#int)list#(int#int)list#(int#int)list)) = []`;
      row_frag] THEN
    MESON_TAC[];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
      is_forall(concl th) &&
      fst(dest_var(fst(dest_forall(concl th)))) = "i")) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;

(* rows_map is additive: on a sum of multiples it is the sum of the
   multiples of the images *)
let ROWS_MAP_SUM = prove
 (`!rows (c:A->int) g l.
     rows_map rows (ITLIST frag_add (MAP (\p. frag_cmul (c p) (g p)) l)
                      frag_0) =
     ITLIST frag_add (MAP (\p. frag_cmul (c p) (rows_map rows (g p))) l)
       frag_0`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[MAP; ITLIST; rows_map; FRAG_EXTEND_0; FRAG_EXTEND_ADD;
    FRAG_EXTEND_CMUL] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[rows_map]) THEN ASM_REWRITE_TAC[]);;

(* a sum of multiples, each with a zero coefficient or of a zero
   vector, is 0 *)
let ITLIST_FRAG_CMUL_ZERO = prove
 (`!(c:A->int) (g:A->B frag) l.
     ALL (\p. c p = &0 \/ g p = frag_0) l
     ==> ITLIST frag_add (MAP (\p. frag_cmul (c p) (g p)) l) frag_0 =
         frag_0`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_SIMP_TAC[ALL; MAP; ITLIST] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC FRAG_MODULE);;

(* in a list of rows with pivots in echelon form, the latest pivot
   first, the pairs at different positions are different *)
let ECHELON_DISTINCT = prove
 (`!S. (!i. i < LENGTH S
            ==> valid_row (FST (EL i S)) /\
                ~(row_entry (FST (EL i S)) (SND (EL i S)) = &0) /\
                (!k. k < i
                     ==> ALL (\e. SND (EL i S) < FST e) (FST (EL k S))))
       ==> !i k. i < LENGTH S /\ k < LENGTH S /\ EL i S = EL k S
                 ==> i = k`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `!i k. k < i /\ i < LENGTH S /\
                  EL i S = EL k (S:((int#int)list#int)list) ==> F`
  (fun th -> MESON_TAC[th; ARITH_RULE `i < k \/ k < i \/ i:num = k`])
  THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `k:num`) THEN
  ASM_REWRITE_TAC[GSYM ALL_MEM] THEN
  DISCH_THEN(MP_TAC o SPEC `(SND (EL i S),row_entry (FST (EL i S))
    (SND (EL i (S:((int#int)list#int)list))))`) THEN
  ASM_SIMP_TAC[ROW_ENTRY_MEM; INT_LT_REFL] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[ROW_ENTRY_MEM]);;

(* a function c on the members of a list factors through a map pr that
   is injective on the positions of the list *)
let LIST_INJECTIVE_FACTOR = prove
 (`!(pr:A->B) (c:A->C) S.
     (!i k. i < LENGTH S /\ k < LENGTH S /\ pr (EL i S) = pr (EL k S)
            ==> i = k)
     ==> ?f. !s. MEM s S ==> f (pr s) = c s`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `\p. (c:A->C) (@s. MEM s S /\ (pr:A->B) s = p)` THEN
  X_GEN_TAC `s:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC SELECT_UNIQUE THEN X_GEN_TAC `t:A` THEN
  REWRITE_TAC[] THEN
  EQ_TAC THENL [ALL_TAC; DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]
  THEN STRIP_TAC THEN
  UNDISCH_TAC `MEM (t:A) S` THEN UNDISCH_TAC `MEM (s:A) S` THEN
  REWRITE_TAC[MEM_EXISTS_EL] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC) THEN
  ASM_MESON_TAC[]);;

(* a good state without items: its kernel has the properties (a) to (c) *)
let KERNEL_FINISH = prove
 (`forall rows P S kernel.
       ALL valid_row rows /\
       P = {i | &0 <= i /\ i < list_length rows} /\
       ALL
       (\it.
            rows_over P [FST it; FST (SND it)] /\
            valid_row (SND (SND it)) /\
            row_frag (SND (SND it)) = rows_map rows (row_frag (FST it)))
       (APPEND [] (MAP FST S)) /\
       ALL
       (\p.
            rows_over P [FST p; SND p] /\
            rows_map rows (row_frag (FST p)) = frag_0)
       kernel /\
       ALL (\p. frag_dot (SND p) (FST p) = &1)
       (MAP (\p. row_frag (FST p),row_frag (SND p))
       (APPEND (MAP (\it. FST it,FST (SND it)) (APPEND [] (MAP FST S)))
       kernel)) /\
       PAIRWISE
       (\p q.
            frag_dot (SND p) (FST q) = &0 /\
            frag_dot (SND q) (FST p) = &0)
       (MAP (\p. row_frag (FST p),row_frag (SND p))
       (APPEND (MAP (\it. FST it,FST (SND it)) (APPEND [] (MAP FST S)))
       kernel)) /\
       (forall x.
            x IN group_carrier (free_abelian_group P)
            ==> x =
                ITLIST frag_add
                (MAP (\p. frag_cmul (frag_dot (SND p) x) (FST p))
                (MAP (\p. row_frag (FST p),row_frag (SND p))
                (APPEND
                 (MAP (\it. FST it,FST (SND it))
                 (APPEND [] (MAP FST S)))
                kernel)))
                frag_0) /\
       (forall i.
            i < LENGTH S
            ==> ~(row_entry (SND (SND (FST (EL i S)))) (SND (EL i S)) =
                  &0) /\
                ALL
                (\it. ALL (\e. SND (EL i S) < FST e) (SND (SND it)))
                ([]:((int#int)list#(int#int)list#(int#int)list)list) /\
                (forall k.
                     k < i
                     ==> ALL (\e. SND (EL i S) < FST e)
                         (SND (SND (FST (EL k S))))))
       ==> rows_over P (MAP FST kernel) /\
           rows_over P (MAP SND kernel) /\
           ALL (\p. rows_map rows (row_frag (FST p)) = frag_0) kernel /\
           ALL (\p. frag_dot (SND p) (FST p) = &1)
           (MAP (\p. row_frag (FST p),row_frag (SND p)) kernel) /\
           PAIRWISE
           (\p q.
                frag_dot (SND p) (FST q) = &0 /\
                frag_dot (SND q) (FST p) = &0)
           (MAP (\p. row_frag (FST p),row_frag (SND p)) kernel) /\
           (forall x.
                x IN group_carrier (free_abelian_group P) /\
                rows_map rows x = frag_0
                ==> x =
                    ITLIST frag_add
                    (MAP (\p. frag_cmul (frag_dot (SND p) x) (FST p))
                    (MAP (\p. row_frag (FST p),row_frag (SND p))
                    kernel))
                    frag_0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_eq(concl th) &&
    lhs(concl th) = `P:int->bool`)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[APPEND; MAP_APPEND; ALL_APPEND;
    PAIRWISE_APPEND; LENGTH; CONJUNCT1 LT; ALL]) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[rows_over; ALL_MAP; o_DEF] THEN
  UNDISCH_TAC `ALL (\p. rows_over {i | &0 <= i /\ i < list_length rows}
      [FST p; SND p] /\ rows_map rows (row_frag (FST p)) = frag_0)
      (kernel:((int#int)list#(int#int)list)list)` THEN
  REWRITE_TAC[rows_over; ALL] THEN DISCH_TAC THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (fun th -> can (find_term ((=)
      `valid_row`)) (concl th) && rand(concl th) =
      `kernel:((int#int)list#(int#int)list)list`)) THEN
    MATCH_MP_TAC MONO_ALL THEN SIMP_TAC[];
    FIRST_ASSUM(MP_TAC o check (fun th -> can (find_term ((=)
      `valid_row`)) (concl th) && rand(concl th) =
      `kernel:((int#int)list#(int#int)list)list`)) THEN
    MATCH_MP_TAC MONO_ALL THEN SIMP_TAC[];
    FIRST_ASSUM(MP_TAC o check (fun th -> can (find_term ((=)
      `valid_row`)) (concl th) && rand(concl th) =
      `kernel:((int#int)list#(int#int)list)list`)) THEN
    MATCH_MP_TAC MONO_ALL THEN SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `x:int frag` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:int frag` o check (fun th ->
    is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
    can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "group_carrier")) (concl th))) THEN
  ASM_REWRITE_TAC[MAP; APPEND; GSYM MAP_o; o_DEF; ITLIST_APPEND] THEN
  CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[FST; SND] THEN
  REWRITE_TAC[ITLIST; FRAG_MODULE `frag_add frag_0 (y:int
    frag) = y`] THEN
  DISCH_THEN(ASSUME_TAC o
    ONCE_REWRITE_RULE[ITLIST_FRAG_ADD_ACCUMULATOR])
  THEN
  ABBREV_TAC `SA = ITLIST frag_add (MAP (\s. frag_cmul
    (frag_dot (row_frag (FST (SND (FST s)))) x)
    (row_frag (FST (FST s))))
    (S:(((int#int)list#(int#int)list#(int#int)list)#int)list))
      frag_0` THEN
  SUBGOAL_THEN `SA = frag_0:int frag` ASSUME_TAC THENL
   [ALL_TAC;
    FIRST_X_ASSUM((fun th -> GEN_REWRITE_TAC LAND_CONV [th]) o check
      (fun th -> is_eq(concl th) && lhs(concl th) = `x:int frag`)) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC FRAG_MODULE] THEN
  FIRST_ASSUM(MP_TAC o AP_TERM `rows_map rows` o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `x:int frag`)) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[rows_map; FRAG_EXTEND_ADD] THEN REWRITE_TAC[GSYM rows_map]
  THEN EXPAND_TAC "SA" THEN REWRITE_TAC[ROWS_MAP_SUM] THEN
  SUBGOAL_THEN `!c:(int#int)list#(int#int)list->int.
    ITLIST frag_add (MAP (\p. frag_cmul (c p)
      (rows_map rows (row_frag (FST p)))) kernel) frag_0 = frag_0`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN MATCH_MP_TAC ITLIST_FRAG_CMUL_ZERO THEN
    FIRST_ASSUM(MP_TAC o check (fun th -> can (find_term ((=)
      `valid_row`)) (concl th) && rand(concl th) =
      `kernel:((int#int)list#(int#int)list)list`)) THEN
    MATCH_MP_TAC MONO_ALL THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!c:((int#int)list#(int#int)list#(int#int)list)#int->int.
    MAP (\s. frag_cmul (c s) (rows_map rows (row_frag (FST
      (FST s))))) S =
    MAP (\s. frag_cmul (c s) (row_frag (SND (SND (FST s))))) S`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN MATCH_MP_TAC MAP_EQ THEN
    FIRST_ASSUM(MP_TAC o check (fun th -> can (find_term ((=)
      `rows_over:(int->bool)->((int#int)list)list->bool`)) (concl th) &&
      can (find_term ((=) `S:(((int#int)list#(int#int)list#
        (int#int)list)#int)list`)) (concl th))) THEN
    REWRITE_TAC[ALL_MAP; o_DEF] THEN
    MATCH_MP_TAC MONO_ALL THEN SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[FRAG_MODULE `frag_add (y:int frag) frag_0 = y`] THEN
  DISCH_TAC THEN
  ABBREV_TAC `SP = MAP
    (\s:((int#int)list#(int#int)list#(int#int)list)#int.
      SND (SND (FST s)),
        SND s)
        (S:(((int#int)list#(int#int)list#(int#int)list)#int)list)` THEN
  SUBGOAL_THEN `!i. i < LENGTH
    (S:(((int#int)list#(int#int)list#(int#int)list)#int)list)
    ==> valid_row (FST (EL i SP)) /\
        ~(row_entry (FST (EL i SP)) (SND (EL i SP)) = &0) /\
        (!k. k < i ==> ALL (\e. SND (EL i SP) < FST e) (FST (EL k SP)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th -> is_eq(concl th)
      && rhs(concl th) = `SP:((int#int)list#int)list`)) THEN
    ASM_SIMP_TAC[EL_MAP] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `i < LENGTH
      (S:(((int#int)list#(int#int)list#(int#int)list)#int)list)`)
      o check (fun th -> is_forall(concl th) && can (find_term (fun t ->
      is_const t && fst(dest_const t) = "row_entry")) (concl th))) THEN
    SUBGOAL_THEN `!k. k < i
      ==>
      ALL (\e. SND (EL i
      (S:(((int#int)list#(int#int)list#(int#int)list)#int)list)) < FST
      e)
      (FST (EL k (MAP
        (\s:((int#int)list#(int#int)list#(int#int)list)#int.
      SND (SND (FST s)),
        SND s)
        (S:(((int#int)list#(int#int)list#(int#int)list)#int)list))))`
        ASSUME_TAC THENL
     [X_GEN_TAC `k:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN `k < LENGTH
        (S:(((int#int)list#(int#int)list#(int#int)list)#int)list)`
        ASSUME_TAC THENL
       [UNDISCH_TAC `k < i:num` THEN
         UNDISCH_TAC `i < LENGTH
         (S:(((int#int)list#(int#int)list#(int#int)list)#int)list)` THEN
        ARITH_TAC;
        ASM_SIMP_TAC[EL_MAP]];
      ALL_TAC] THEN
    SUBGOAL_THEN `valid_row (SND (SND (FST (EL i
      (S:(((int#int)list#(int#int)list#(int#int)list)#int)list)))))`
      ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o check (fun th -> can (find_term ((=)
        `rows_over:(int->bool)->((int#int)list)list->bool`)) (concl th)
        && can (find_term ((=)
          `(S:(((int#int)list#(int#int)list#(int#int)list)#int)list)`))
          (concl th))) THEN
      REWRITE_TAC[GSYM ALL_EL; LENGTH_MAP] THEN
      DISCH_THEN(MP_TAC o SPEC `i:num`) THEN ASM_SIMP_TAC[EL_MAP];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`(\s:((int#int)list#(int#int)list#(int#int)list)#int.
      SND (SND (FST s)),SND s)`;
                 `\s:((int#int)list#(int#int)list#(int#int)list)#int.
                   frag_dot (row_frag (FST (SND (FST s)))) x`;
                 `(S:(((int#int)list#(int#int)list#(int#int)list)#
                   int)list)`]
                   LIST_INJECTIVE_FACTOR) THEN
  ANTS_TAC THENL
   [MP_TAC(ISPEC `SP:((int#int)list#int)list` ECHELON_DISTINCT) THEN
    EXPAND_TAC "SP" THEN REWRITE_TAC[LENGTH_MAP] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[EL_MAP];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `f:(int#int)list#int->int`) THEN
  MP_TAC(ISPECL [`SP:((int#int)list#int)list`;
    `f:(int#int)list#int->int`; `frag_0:int frag`] ECHELON_INDEPENDENT)
  THEN
  SUBGOAL_THEN `LENGTH (SP:((int#int)list#int)list) = LENGTH
    (S:(((int#int)list#(int#int)list#(int#int)list)#int)list)`
  ASSUME_TAC THENL
   [EXPAND_TAC "SP" THEN REWRITE_TAC[LENGTH_MAP]; ALL_TAC] THEN
  ASM_REWRITE_TAC[DEST_FRAG_0;
    FRAG_MODULE `frag_add (y:int frag) frag_0 = y`] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th)
    && rhs(concl th) = `SP:((int#int)list#int)list`)) THEN
  REWRITE_TAC[GSYM MAP_o; ALL_MAP; o_DEF] THEN
  SUBGOAL_THEN `MAP (\s. frag_cmul (f (SND (SND (FST s)),SND s))
      (row_frag (SND (SND (FST s)))))
        (S:(((int#int)list#(int#int)list#(int#int)list)#int)list) =
    MAP (\s. frag_cmul (frag_dot (row_frag (FST (SND (FST s)))) x)
      (row_frag (SND (SND (FST s)))))
        (S:(((int#int)list#(int#int)list#(int#int)list)#int)list) /\
    ALL (\s. f (SND (SND (FST s)),
      SND s) = &0)
      (S:(((int#int)list#(int#int)list#(int#int)list)#int)list) =
    ALL (\s. frag_dot (row_frag (FST (SND (FST s)))) x = &0)
      (S:(((int#int)list#(int#int)list#(int#int)list)#int)list)`
  (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC MAP_EQ THEN REWRITE_TAC[GSYM ALL_MEM] THEN
      ASM_SIMP_TAC[];
      REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[]];
    ALL_TAC] THEN
  ANTS_TAC THENL
   [FIRST_X_ASSUM(ACCEPT_TAC o SYM o check (fun th -> is_eq(concl th) &&
      lhs(concl th) = `frag_0:int frag`));
    ALL_TAC] THEN
  DISCH_TAC THEN EXPAND_TAC "SA" THEN
  MATCH_MP_TAC ITLIST_FRAG_CMUL_ZERO THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_comb(concl th) &&
    is_const(rator(rator(concl th))) &&
    fst(dest_const(rator(rator(concl th)))) = "ALL")) THEN
  MATCH_MP_TAC MONO_ALL THEN SIMP_TAC[]);;

(* the fold of kernel_reduce that computes j, on items with valid
   nonempty rows: no column is smaller than j, and none of the first
   columns; by induction on the list, the first column of a valid row
   being its smallest *)
let KERNEL_SMALLEST_COLUMN = prove
 (`!l j0. ALL (\it:(int#int)list#(int#int)list#(int#int)list.
              valid_row (SND (SND it)) /\ ~(SND (SND it) = [])) l
        ==> list_fold_left
              (\j (u,w,r). match r with
                             CONS (k,a) r' -> int_min j k
                           | [] -> j) j0 l <= j0 /\
            (list_fold_left
               (\j (u,w,r). match r with
                              CONS (k,a) r' -> int_min j k
                            | [] -> j) j0 l = j0 \/
             ?it. MEM it l /\
                  list_fold_left
                    (\j (u,w,r). match r with
                                   CONS (k,a) r' -> int_min j k
                                 | [] -> j) j0 l = FST (HD (SND
                                   (SND it)))) /\
            (!it e. MEM it l /\ MEM e (SND (SND it))
                    ==> list_fold_left
                          (\j (u,w,r). match r with
                                         CONS (k,a) r' -> int_min j k
                                       | [] -> j) j0 l <= FST e)`,
  ABBREV_TAC `f = \j (u:(int#int)list,w:(int#int)list,r:(int#int)list).
    match r with CONS (k,a) r' -> int_min j k | [] -> j` THEN
  SUBGOAL_THEN `!j u w k a r'. (f:int->(int#int)list#(int#int)list#
    (int#int)list->int) j (u,w,CONS (k,
      a) r') = min j k` ASSUME_TAC THENL
   [EXPAND_TAC "f" THEN REPEAT GEN_TAC THEN
    CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
    CONV_TAC(ONCE_DEPTH_CONV CONSTRUCTOR_MATCH_CONV) THEN REFL_TAC;
    ALL_TAC] THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[list_fold_left; ALL; MEM;
    INT_LE_REFL]
  THEN X_GEN_TAC `j0:int` THEN
  MP_TAC(ISPEC `h:(int#int)list#(int#int)list#(int#int)list`
    PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `u:(int#int)list` (X_CHOOSE_THEN
    `wr:(int#int)list#(int#int)list` SUBST1_TAC)) THEN
  MP_TAC(ISPEC `wr:(int#int)list#(int#int)list` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `w:(int#int)list` (X_CHOOSE_THEN
    `r:(int#int)list` SUBST1_TAC)) THEN
  STRUCT_CASES_TAC(ISPEC `r:(int#int)list` list_CASES) THEN
  REWRITE_TAC[NOT_CONS_NIL] THEN
  MP_TAC(ISPEC `h:int#int` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `k:int` (X_CHOOSE_THEN `a:int`
    SUBST1_TAC)) THEN
  ASM_REWRITE_TAC[VALID_ROW_CONS; MEM; FST; SND; HD] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `min j0 k:int`) THEN
    ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `J = list_fold_left
    (f:int->(int#int)list#(int#int)list#(int#int)list->int)
    (min j0 k) t` THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `J <= min j0 k:int` THEN INT_ARITH_TAC;
    UNDISCH_TAC `J = min j0 k:int \/
      (?it. MEM it t /\ J = FST (HD (SND (SND
        (it:(int#int)list#(int#int)list#(int#int)list)))))` THEN
    REWRITE_TAC[INT_MIN] THEN COND_CASES_TAC THEN
    DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN DISJ2_TAC THENL
     [EXISTS_TAC `it:(int#int)list#(int#int)list#(int#int)list` THEN
      ASM_REWRITE_TAC[];
      EXISTS_TAC `(u:(int#int)list,w:(int#int)list,
                   CONS (k:int,a:int) t')` THEN
      REWRITE_TAC[FST; SND; HD];
      EXISTS_TAC `it:(int#int)list#(int#int)list#(int#int)list` THEN
      ASM_REWRITE_TAC[]];
    REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 DISJ_CASES_TAC
      ASSUME_TAC) THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      RULE_ASSUM_TAC(REWRITE_RULE[FST; SND; MEM]) THEN
      FIRST_X_ASSUM DISJ_CASES_TAC THENL
       [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `J <= min j0 k:int` THEN
        INT_ARITH_TAC;
        UNDISCH_TAC `ALL (\e:int#int. k < FST e) t'` THEN
        REWRITE_TAC[GSYM ALL_MEM] THEN
        DISCH_THEN(MP_TAC o SPEC `e:int#int`) THEN
          ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `J <= min j0 k:int` THEN INT_ARITH_TAC];
      ASM_MESON_TAC[]]]);;

(* INT_ARITH_TAC with only the assumptions that are integer equations
   and inequalities, or their negations *)
let INT_FACTS_ARITH_TAC =
  let is_rel t =
    let t = if is_neg t then dest_neg t else t in
    (is_eq t && type_of(lhs t) = `:int`) ||
    (try mem (fst(dest_const(fst(strip_comb t))))
           ["int_le"; "int_lt"; "int_ge"; "int_gt"]
     with Failure _ -> false) in
  fun (asl,w as g) ->
    (MAP_EVERY (fun (_,th) -> if is_rel(concl th) then MP_TAC th
                              else ALL_TAC) asl THEN
     INT_ARITH_TAC) g;;

(* the fold best of kernel_reduce from any start best0, over the items
   numbered from k: NONE exactly when best0 is NONE and no row has an
   entry in column j; otherwise its value is that of best0 or the
   absolute value of a nonzero entry at a position p, and it is at most
   the value of best0 and every nonzero absolute value; by induction on
   the list *)
let KERNEL_BEST_FOLD_FROM = prove
 (`!j l k best0.
     (list_fold_left
        (\best (q,(u,w,r)).
           let x = absolute_int (row_entry r j) in
           if x = &0 then best
           else
             match best with
               SOME (p,y) -> if y <= x then best else SOME (q,x)
             | NONE -> SOME (q,x))
        best0 (list_mapi_from k (\q item. (q,item)) l) = NONE
      <=> best0 = NONE /\
          ALL (\it:(int#int)list#(int#int)list#(int#int)list.
                 row_entry (SND (SND it)) j = &0) l) /\
     (!p x0.
        list_fold_left
          (\best (q,(u,w,r)).
             let x = absolute_int (row_entry r j) in
             if x = &0 then best
             else
               match best with
                 SOME (p,y) -> if y <= x then best else SOME (q,x)
               | NONE -> SOME (q,x))
          best0 (list_mapi_from k (\q item. (q,item)) l) = SOME (p,x0)
        ==> (best0 = SOME (p,x0) \/
             k <= p /\ p < k + &(LENGTH l) /\
             x0 = abs (row_entry (SND (SND (list_nth l (p - k)))) j) /\
             ~(x0 = &0)) /\
            (!p0 y. best0 = SOME (p0,y) ==> x0 <= y) /\
            !it. MEM it l /\ ~(row_entry (SND (SND it)) j = &0)
                 ==> x0 <= abs (row_entry (SND (SND it)) j))`,
  GEN_TAC THEN
  ABBREV_TAC `g = \best (q,(u:(int#int)list,w:(int#int)list,
                           r:(int#int)list)).
    let x = absolute_int (row_entry r j) in
    if x = &0 then best
    else match best with
           SOME (p,y) -> if y <= x then best else SOME (q:int,x)
         | NONE -> SOME (q,x)` THEN
  SUBGOAL_THEN
   `!q:int it:(int#int)list#(int#int)list#(int#int)list.
      (g:(int#int)option->int#(int#int)list#(int#int)list#(int#int)list
         ->(int#int)option) NONE (q,it) =
      (if abs (row_entry (SND (SND it)) j) = &0 then NONE
       else SOME (q,abs (row_entry (SND (SND it)) j))) /\
      !p y. g (SOME (p,y)) (q,it) =
            if abs (row_entry (SND (SND it)) j) = &0 then SOME (p,y)
            else if y <= abs (row_entry (SND (SND it)) j) then SOME (p,
              y)
            else SOME (q,abs (row_entry (SND (SND it)) j))`
  ASSUME_TAC THENL
   [EXPAND_TAC "g" THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
    REPEAT GEN_TAC THEN CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF; ABSOLUTE_INT_ABS] THEN
    CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC(TOP_DEPTH_CONV CONSTRUCTOR_MATCH_CONV) THEN REFL_TAC;
    ALL_TAC] THEN
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[list_mapi_from; list_fold_left; ALL; MEM; LENGTH] THEN
    REPEAT GEN_TAC THEN REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_eq(concl th) &&
      lhs(concl th) = `best0:(int#int)option`)) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[option_INJ; PAIR_EQ]) THEN
    ASM_REWRITE_TAC[INT_LE_REFL];
    ALL_TAC] THEN
  REWRITE_TAC[list_mapi_from; list_fold_left] THEN
  X_GEN_TAC `k:int` THEN X_GEN_TAC `best0:(int#int)option` THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`k + &1:int`;
    `(g:(int#int)option->int#(int#int)list#(int#int)list#(int#int)list
        ->(int#int)option) best0 (k,h)`]) THEN
  ABBREV_TAC `x = abs (row_entry (SND (SND
    (h:(int#int)list#(int#int)list#(int#int)list))) j)` THEN
  SUBGOAL_THEN `&0 <= x:int` ASSUME_TAC THENL
   [EXPAND_TAC "x" THEN REWRITE_TAC[INT_ABS_POS]; ALL_TAC] THEN
  SUBGOAL_THEN `(row_entry (SND (SND
      (h:(int#int)list#(int#int)list#(int#int)list))) j = &0 <=> x = &0)
    /\ list_nth (CONS h t) (k - k) = h /\
    !p. k + &1 <= p
        ==> list_nth (CONS h t) (p - k) = list_nth t (p - (k + &1))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "x" THEN REWRITE_TAC[INT_ABS_ZERO; INT_SUB_REFL;
      LIST_NTH_CONS] THEN
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`h:(int#int)list#(int#int)list#(int#int)list`;
      `t:((int#int)list#(int#int)list#(int#int)list)list`;
      `p - (k + &1):int`] LIST_NTH_CONS) THEN
    ASM_REWRITE_TAC[INT_SUB_LE; INT_ARITH
      `(p - (k + &1)) + &1:int = p - k`] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[TAUT `(a \/ b) /\ c ==> d <=>
                        (a /\ c ==> d) /\ (b /\ c ==> d)`;
    FORALL_AND_THM; IMP_CONJ; FORALL_UNWIND_THM2] THEN
  STRUCT_CASES_TAC(ISPEC `best0:(int#int)option` (cases "option")) THEN
  ASM_REWRITE_TAC[option_DISTINCT; ALL; MEM; LENGTH] THENL
   [ALL_TAC;
    MP_TAC(ISPEC `a:int#int` PAIR_SURJECTIVE) THEN
    DISCH_THEN(X_CHOOSE_THEN `p1:int` (X_CHOOSE_THEN `y1:int`
      SUBST1_TAC)) THEN
    ASM_REWRITE_TAC[option_DISTINCT; option_INJ; PAIR_EQ] THEN
    ASM_CASES_TAC `y1:int <= x` THEN ASM_REWRITE_TAC[]] THEN
  ASM_CASES_TAC `x:int = &0` THEN ASM_REWRITE_TAC[option_DISTINCT] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `p:int` THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `x0:int` THEN
  DISCH_THEN(fun th -> DISCH_THEN(MP_TAC o MATCH_MP th)) THEN
  REWRITE_TAC[option_INJ; PAIR_EQ; GSYM INT_OF_NUM_SUC] THEN
  REPEAT STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IMP_CONJ; RIGHT_FORALL_IMP_THM;
    FORALL_UNWIND_THM1]) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_eq(concl th)
    && (is_var(lhs(concl th)) && is_var(rhs(concl th)) &&
        mem (fst(dest_var(rhs(concl th)))) ["p";"x0"] ||
        is_var(lhs(concl th)) && fst(dest_var(lhs(concl th))) = "it"))))
  THEN
  ASM_SIMP_TAC[] THEN INT_FACTS_ARITH_TAC);;

(* the fold best of kernel_reduce: NONE when no row has an entry in
   column j, and otherwise the position of a row whose entry there has
   the least nonzero absolute value *)
let KERNEL_BEST_FOLD = prove
 (`!nonzero j.
     (list_fold_left
        (\best (q,(u,w,r)).
           let x = absolute_int (row_entry r j) in
           if x = &0 then best
           else
             match best with
               SOME (p,y) -> if y <= x then best else SOME (q,x)
             | NONE -> SOME (q,x))
        NONE (list_mapi (\q item. (q,item)) nonzero) = NONE
      <=> ALL (\it:(int#int)list#(int#int)list#(int#int)list.
                 row_entry (SND (SND it)) j = &0) nonzero) /\
     (!p x0.
        list_fold_left
          (\best (q,(u,w,r)).
             let x = absolute_int (row_entry r j) in
             if x = &0 then best
             else
               match best with
                 SOME (p,y) -> if y <= x then best else SOME (q,x)
               | NONE -> SOME (q,x))
          NONE (list_mapi (\q item. (q,item)) nonzero) = SOME (p,x0)
        ==> &0 <= p /\ p < list_length nonzero /\
            x0 = abs (row_entry (SND (SND (list_nth nonzero p))) j) /\
            ~(x0 = &0) /\
            !it. MEM it nonzero /\ ~(row_entry (SND (SND it)) j = &0)
                 ==> x0 <= abs (row_entry (SND (SND it)) j))`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`j:int`; `nonzero:((int#int)list#(int#int)list#
    (int#int)list)list`; `&0:int`; `NONE:(int#int)option`]
    KERNEL_BEST_FOLD_FROM) THEN
  REWRITE_TAC[list_mapi; option_DISTINCT; INT_SUB_RZERO; INT_ADD_LID;
    list_length] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th] THEN
    MP_TAC(CONJUNCT2 th)) THEN
  MATCH_MP_TAC MONO_FORALL THEN GEN_TAC THEN
  MATCH_MP_TAC MONO_FORALL THEN GEN_TAC THEN
  MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN MESON_TAC[]);;

(* the columns of a row a + c b are columns of a or of b *)
let ADD_SCALED_ROW_OVER = prove
 (`!J a c b. valid_row a /\ valid_row b /\
             ALL (\e. FST e IN J) a /\ ALL (\e. FST e IN J) b
             ==> ALL (\e. FST e IN J) (add_scaled_row a c b)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ROW_COLUMNS_SUPPORT THEN
  ASM_SIMP_TAC[ADD_SCALED_ROW] THEN
  MP_TAC(SPECL [`J:int->bool`; `a:(int#int)list`] ROW_FRAG_OVER) THEN
  MP_TAC(SPECL [`J:int->bool`; `b:(int#int)list`] ROW_FRAG_OVER) THEN
  ASM_REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN
  MP_TAC(ISPECL [`row_frag a`; `frag_cmul c (row_frag b)`]
    FRAG_SUPPORT_ADD) THEN
  MP_TAC(ISPECL [`c:int`; `row_frag b`] FRAG_SUPPORT_CMUL) THEN
  SET_TAC[]);;

(* the head of a nonempty valid row: a nonzero entry at the smallest
   column *)
let VALID_ROW_HEAD = prove
 (`!r. valid_row r /\ ~(r = [])
       ==> ~(row_entry r (FST (HD r)) = &0) /\
           !e. MEM e r ==> FST (HD r) <= FST e`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[NOT_CONS_NIL; HD; MEM] THEN
  SUBST1_TAC(ISPEC `h:int#int` (GSYM PAIR)) THEN
  REWRITE_TAC[VALID_ROW_CONS; row_entry; GSYM ALL_MEM] THEN
  REPEAT STRIP_TAC THEN ASM_MESON_TAC[INT_LE_REFL; INT_LT_IMP_LE]);;

(* items with valid rows, not all empty: a smallest column j of their
   rows, at which one of them has a nonzero entry *)
let KERNEL_SMALLEST_ENTRY = prove
 (`!items:((int#int)list#(int#int)list#(int#int)list)list.
     ALL (\it. valid_row (SND (SND it))) items /\
     ~ALL (\it. SND (SND it) = []) items
     ==> ?j it. (!it' e. MEM it' items /\ MEM e (SND (SND it'))
                         ==> j <= FST e) /\
                MEM it items /\ ~(row_entry (SND (SND it)) j = &0)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL; MEM] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC
   `ALL (\it:(int#int)list#(int#int)list#(int#int)list.
           SND (SND it) = []) t`
  THENL
   [MP_TAC(SPEC `SND (SND
     (h:(int#int)list#(int#int)list#(int#int)list))`
      VALID_ROW_HEAD) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; STRIP_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`FST (HD (SND (SND (h:(int#int)list#(int#int)list#
                            (int#int)list))))`;
      `h:(int#int)list#(int#int)list#(int#int)list`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN
    STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM ALL_MEM]) THEN
    ASM_MESON_TAC[MEM];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j0:int` (X_CHOOSE_THEN
    `it0:(int#int)list#(int#int)list#(int#int)list`
      STRIP_ASSUME_TAC)) THEN
  ASM_CASES_TAC
   `SND (SND (h:(int#int)list#(int#int)list#(int#int)list)) = []`
  THENL
   [MAP_EVERY EXISTS_TAC
     [`j0:int`; `it0:(int#int)list#(int#int)list#(int#int)list`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN
    STRIP_TAC THEN ASM_SIMP_TAC[] THEN ASM_MESON_TAC[MEM];
    ALL_TAC] THEN
  MP_TAC(SPEC `SND (SND (h:(int#int)list#(int#int)list#(int#int)list))`
    VALID_ROW_HEAD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  DISJ_CASES_TAC(INT_ARITH
   `FST (HD (SND (SND (h:(int#int)list#(int#int)list#(int#int)list))))
    <= j0 \/
    j0 <= FST (HD (SND (SND h)))`)
  THENL
   [MAP_EVERY EXISTS_TAC
     [`FST (HD (SND (SND (h:(int#int)list#(int#int)list#
                            (int#int)list))))`;
      `h:(int#int)list#(int#int)list#(int#int)list`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_MESON_TAC[INT_LE_TRANS];
    MAP_EVERY EXISTS_TAC
     [`j0:int`; `it0:(int#int)list#(int#int)list#(int#int)list`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_MESON_TAC[INT_LE_TRANS]]);;

(* items with valid rows: all rows are empty, or the smallest column
   has a nonzero entry, of absolute value at most some m *)
let KERNEL_COLUMN_BOUND = prove
 (`!items:((int#int)list#(int#int)list#(int#int)list)list.
     ALL (\it. valid_row (SND (SND it))) items
     ==> ?m. ALL (\it. SND (SND it) = []) items \/
             ?j. (!it e. MEM it items /\ MEM e (SND (SND it))
                         ==> j <= FST e) /\
                 ?it. MEM it items /\
                      ~(row_entry (SND (SND it)) j = &0) /\
                      abs (row_entry (SND (SND it)) j) <= &m`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC
   `ALL (\it:(int#int)list#(int#int)list#(int#int)list.
           SND (SND it) = []) items`
  THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `items:((int#int)list#(int#int)list#(int#int)list)list`
    KERNEL_SMALLEST_ENTRY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:int` (X_CHOOSE_THEN
    `it:(int#int)list#(int#int)list#(int#int)list`
      STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `num_of_int (abs (row_entry (SND (SND
    (it:(int#int)list#(int#int)list#(int#int)list))) j))` THEN
  EXISTS_TAC `j:int` THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `it:(int#int)list#(int#int)list#(int#int)list` THEN
  ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS; INT_LE_REFL]);;

(* the fold of kernel_reduce that subtracts multiples of the pivot
   item (ua, wa, ra): the item b becomes (u_b + c_b u_a, w_b,
   r_b + c_b r_a) when its entry in column j is not 0, with
   c_b = -(b_j quot a), and w_a becomes w_a - sum c_b w_b *)
let KERNEL_ELIMINATION_FOLD = prove
 (`!j a ua ra wa0 J L.
     valid_row ua /\ valid_row ra /\ valid_row wa0 /\
     ALL (\e. FST e IN J) wa0 /\
     ALL (\it:(int#int)list#(int#int)list#(int#int)list.
            valid_row (FST it) /\ valid_row (FST (SND it)) /\
            valid_row (SND (SND it)) /\
            ALL (\e. FST e IN J) (FST (SND it))) L
     ==> FST (ITLIST (\(ub:(int#int)list,wb:(int#int)list,
       rb:(int#int)list)
          (acc:((int#int)list#(int#int)list#(int#int)list)list,
           wa:(int#int)list).
          let b = row_entry rb j in
          if b = &0 then (CONS (ub,wb,rb) acc,wa)
          else
            let c = negate_int (quotient_int b a) in
            (CONS (add_scaled_row ub c ua,wb,
                   add_scaled_row rb c ra) acc,
             add_scaled_row wa (negate_int c) wb)) L ([],wa0)) =
           MAP (\(ub,wb,rb).
                  if row_entry rb j = &0 then (ub,wb,rb)
                  else (add_scaled_row ub
                          (negate_int (quotient_int (row_entry rb j) a))
                          ua,
                        wb,
                        add_scaled_row rb
                          (negate_int (quotient_int (row_entry rb j) a))
                          ra)) L /\
         valid_row (SND (ITLIST (\(ub:(int#int)list,wb:(int#int)list,
           rb:(int#int)list)
          (acc:((int#int)list#(int#int)list#(int#int)list)list,
           wa:(int#int)list).
          let b = row_entry rb j in
          if b = &0 then (CONS (ub,wb,rb) acc,wa)
          else
            let c = negate_int (quotient_int b a) in
            (CONS (add_scaled_row ub c ua,wb,
                   add_scaled_row rb c ra) acc,
             add_scaled_row wa (negate_int c) wb)) L ([],wa0))) /\
         ALL (\e. FST e IN J) (SND (ITLIST (\(ub:(int#int)list,
           wb:(int#int)list,rb:(int#int)list)
          (acc:((int#int)list#(int#int)list#(int#int)list)list,
           wa:(int#int)list).
          let b = row_entry rb j in
          if b = &0 then (CONS (ub,wb,rb) acc,wa)
          else
            let c = negate_int (quotient_int b a) in
            (CONS (add_scaled_row ub c ua,wb,
                   add_scaled_row rb c ra) acc,
             add_scaled_row wa (negate_int c) wb)) L ([],wa0))) /\
         row_frag (SND (ITLIST (\(ub:(int#int)list,wb:(int#int)list,
           rb:(int#int)list)
          (acc:((int#int)list#(int#int)list#(int#int)list)list,
           wa:(int#int)list).
          let b = row_entry rb j in
          if b = &0 then (CONS (ub,wb,rb) acc,wa)
          else
            let c = negate_int (quotient_int b a) in
            (CONS (add_scaled_row ub c ua,wb,
                   add_scaled_row rb c ra) acc,
             add_scaled_row wa (negate_int c) wb)) L ([],wa0))) =
           frag_sub (row_frag wa0)
             (ITLIST frag_add
               (MAP (\(ub,wb,rb).
                       frag_cmul
                         (if row_entry rb j = &0 then &0
                          else negate_int
                                 (quotient_int (row_entry rb j) a))
                         (row_frag wb)) L) frag_0)`,
  REPEAT GEN_TAC THEN SPEC_TAC(`L:((int#int)list#(int#int)list#
    (int#int)list)list`, `L:((int#int)list#(int#int)list#
    (int#int)list)list`) THEN
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[ITLIST; MAP; ALL] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  SPEC_TAC(`h:(int#int)list#(int#int)list#(int#int)list`,
    `h:(int#int)list#(int#int)list#(int#int)list`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`ub:(int#int)list`; `wb:(int#int)list`;
    `rb:(int#int)list`] THEN
  REWRITE_TAC[ITLIST; MAP; ALL; FST; SND] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SPEC_TAC(`ITLIST (\(ub:(int#int)list,wb:(int#int)list,
    rb:(int#int)list)
          (acc:((int#int)list#(int#int)list#(int#int)list)list,
           wa:(int#int)list).
          let b = row_entry rb j in
          if b = &0 then (CONS (ub,wb,rb) acc,wa)
          else
            let c = negate_int (quotient_int b a) in
            (CONS (add_scaled_row ub c ua,wb,
                   add_scaled_row rb c ra) acc,
             add_scaled_row wa (negate_int c) wb)) t ([],wa0)`,
    `q:((int#int)list#(int#int)list#(int#int)list)list#(int#int)list`)
      THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`acc:((int#int)list#(int#int)list#
    (int#int)list)list`; `wa:(int#int)list`] THEN
  REWRITE_TAC[FST; SND] THEN
  CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[FST; SND; ADD_SCALED_ROW; ADD_SCALED_ROW_OVER] THEN
  REWRITE_TAC[negate_int] THEN CONV_TAC FRAG_MODULE);;

(* a list is a permutation of the list with one of its elements moved
   to the front *)
let LIST_PERMUTATION_MOVE_FRONT = prove
 (`!(a:A) X W. list_permutation (APPEND X (CONS a W))
                                (CONS a (APPEND X W))`,
  REWRITE_TAC[list_permutation; FILTER_APPEND; FILTER;
    LENGTH_APPEND] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN
  REWRITE_TAC[LENGTH; LENGTH_APPEND] THEN ARITH_TAC);;

(* ALL from the members *)
let ALL_OF_MEM = prove
 (`!P (l:A list). (!x. MEM x l ==> P x) ==> ALL P l`,
  REWRITE_TAC[ALL_MEM]);;

(* the entry of a + c b *)
let ROW_ENTRY_ADD_SCALED = prove
 (`!a c b j. valid_row a /\ valid_row b
             ==> row_entry (add_scaled_row a c b) j =
                 row_entry a j + c * row_entry b j`,
  SIMP_TAC[ROW_ENTRY; ADD_SCALED_ROW; DEST_FRAG_ADD; DEST_FRAG_CMUL]);;

(* the step of kernel_reduce on a good state with the pivot item a at
   position p: the new states are good, and the measure decreases *)
let KERNEL_STEP_GOOD = prove
 (`!rows P nonzero S kernel j p ua wa ra a others' wa'.
     ALL valid_row rows /\ P = {i | &0 <= i /\ i < list_length rows} /\
     ALL (\it. rows_over P [FST it; FST (SND it)] /\
               valid_row (SND (SND it)) /\
               row_frag (SND (SND it)) = rows_map rows
                 (row_frag (FST it)))
         (APPEND
           (nonzero:((int#int)list#(int#int)list#(int#int)list)list)
           (MAP FST
           (S:(((int#int)list#(int#int)list#(int#int)list)#int)list)))
           /\
     ALL (\p. rows_over P [FST p; SND p] /\
              rows_map rows (row_frag (FST p)) = frag_0)
                (kernel:((int#int)list#(int#int)list)list) /\
     ALL (\p. frag_dot (SND p) (FST p) = &1) (MAP (\p. row_frag (FST p),
       row_frag (SND p)) (APPEND (MAP (\it. FST it,
       FST (SND it)) (APPEND
       (nonzero:((int#int)list#(int#int)list#(int#int)list)list) (MAP
       FST (S:(((int#int)list#(int#int)list#(int#int)list)#int)list))))
       (kernel:((int#int)list#(int#int)list)list))) /\
     PAIRWISE (\p q. frag_dot (SND p) (FST q) = &0 /\
                     frag_dot (SND q) (FST p) = &0) (MAP (\p. row_frag
                       (FST p),row_frag (SND p)) (APPEND (MAP (\it. FST
                       it,
                       FST (SND it)) (APPEND
                       (nonzero:((int#int)list#(int#int)list#(int#
                         int)list)list)
                       (MAP FST
                       (S:(((int#int)list#(int#int)list#(int#int)list)#
                         int)list))))
                       (kernel:((int#int)list#(int#int)list)list))) /\
     (!x. x IN group_carrier (free_abelian_group P)
          ==> x = ITLIST frag_add
                    (MAP (\p. frag_cmul (frag_dot (SND p) x) (FST p))
                      (MAP (\p. row_frag (FST p),
                        row_frag (SND p)) (APPEND (MAP (\it. FST it,
                        FST (SND it)) (APPEND
                        (nonzero:((int#int)list#(int#int)list#(int#
                          int)list)list)
                        (MAP FST
                        (S:(((int#int)list#(int#int)list#(int#int)list)#
                          int)list))))
                        (kernel:((int#int)list#(int#int)list)list))))
                        frag_0) /\
     (!i. i < LENGTH
       (S:(((int#int)list#(int#int)list#(int#int)list)#int)list)
          ==> ~(row_entry (SND (SND (FST (EL i
            (S:(((int#int)list#(int#int)list#(int#int)list)#
              int)list)))))
            (SND (EL i
            (S:(((int#int)list#(int#int)list#(int#int)list)#int)list)))
            =
                &0) /\
              ALL (\it. ALL (\e. SND (EL i
                (S:(((int#int)list#(int#int)list#(int#int)list)#
                  int)list))
                < FST e) (SND (SND it)))
                (nonzero:((int#int)list#(int#int)list#(int#
                  int)list)list)
                  /\
              (!k. k < i
                   ==>
                     ALL (\e. SND (EL i
                     (S:(((int#int)list#(int#int)list#(int#int)list)#
                       int)list))
                     < FST e)
                         (SND (SND (FST (EL k
                           (S:(((int#int)list#(int#int)list#(int#
                             int)list)#int)list)))))))
                           /\
     ALL (\it. ~(SND (SND it) = [])) nonzero /\
     (!it e. MEM it nonzero /\ MEM e (SND (SND it)) ==> j <= FST e) /\
     &0 <= p /\ p < list_length nonzero /\
     list_nth nonzero p = ua,wa,ra /\ row_entry ra j = a /\ ~(a = &0) /\
     (!it. MEM it nonzero /\ ~(row_entry (SND (SND it)) j = &0)
           ==> abs a <= abs (row_entry (SND (SND it)) j)) /\
     ITLIST
       (\(ub,wb,rb) (acc,wa).
          let b = row_entry rb j in
          if b = &0 then (CONS (ub,wb,rb) acc,wa)
          else
            let c = negate_int (quotient_int b a) in
            (CONS (add_scaled_row ub c ua,wb,
                   add_scaled_row rb c ra) acc,
             add_scaled_row wa (negate_int c) wb))
       (list_filteri (\q item. ~(q = p)) nonzero) ([],wa) =
     others',wa'
     ==>
         ALL (\it. rows_over P [FST it; FST (SND it)] /\
                   valid_row (SND (SND it)) /\
                   row_frag (SND (SND it)) = rows_map rows
                     (row_frag (FST it)))
             (APPEND (CONS (ua,wa',ra) others') (MAP FST S)) /\
         ALL (\p. rows_over P [FST p; SND p] /\
                  rows_map rows (row_frag (FST p)) = frag_0) kernel /\
         ALL (\p. frag_dot (SND p) (FST p) = &1) (MAP (\p. row_frag (FST
           p),row_frag (SND p)) (APPEND (MAP (\it. FST it,
           FST (SND it)) (APPEND (CONS (ua,wa',
           ra) others') (MAP FST S))) kernel)) /\
         PAIRWISE (\p q. frag_dot (SND p) (FST q) = &0 /\
                         frag_dot (SND q) (FST p) = &0) (MAP (\p.
                           row_frag (FST p),
                           row_frag (SND p)) (APPEND (MAP (\it. FST it,
                           FST (SND it)) (APPEND (CONS (ua,wa',
                           ra) others') (MAP FST S))) kernel)) /\
         (!x. x IN group_carrier (free_abelian_group P)
              ==> x = ITLIST frag_add
                        (MAP (\p. frag_cmul (frag_dot (SND p)
                          x) (FST p))
                          (MAP (\p. row_frag (FST p),
                            row_frag (SND p)) (APPEND (MAP (\it. FST it,
                            FST (SND it)) (APPEND (CONS (ua,wa',
                            ra) others') (MAP FST S))) kernel))) frag_0)
                            /\
         (!i. i < LENGTH S
              ==> ~(row_entry (SND (SND (FST (EL i S)))) (SND
                (EL i S)) =
                    &0) /\
                  ALL (\it. ALL (\e. SND (EL i S) < FST e)
                    (SND (SND it)))
                    (CONS (ua,wa',ra) others') /\
                  (!k. k < i
                       ==> ALL (\e. SND (EL i S) < FST e)
                             (SND (SND (FST (EL k S)))))) /\
         (~EX (\(u,w,r). ~(row_entry r j = &0)) others'
          ==>
           ALL (\it. rows_over P [FST it; FST (SND it)] /\
                     valid_row (SND (SND it)) /\
                     row_frag (SND (SND it)) = rows_map rows
                       (row_frag (FST it)))
               (APPEND others' (MAP FST (CONS ((ua,wa',ra),j) S))) /\
           ALL (\p. rows_over P [FST p; SND p] /\
                    rows_map rows (row_frag (FST p)) = frag_0) kernel /\
           ALL (\p. frag_dot (SND p) (FST p) = &1) (MAP (\p. row_frag
             (FST p),row_frag (SND p)) (APPEND (MAP (\it. FST it,
             FST (SND it)) (APPEND others' (MAP FST (CONS ((ua,wa',ra),
             j) S)))) kernel)) /\
           PAIRWISE (\p q. frag_dot (SND p) (FST q) = &0 /\
                           frag_dot (SND q) (FST p) = &0) (MAP (\p.
                             row_frag (FST p),
                             row_frag (SND p)) (APPEND (MAP
                               (\it. FST it,
                             FST (SND it)) (APPEND others' (MAP FST
                             (CONS ((ua,wa',ra),j) S)))) kernel)) /\
           (!x. x IN group_carrier (free_abelian_group P)
                ==> x = ITLIST frag_add
                          (MAP (\p. frag_cmul (frag_dot (SND p)
                            x) (FST p))
                            (MAP (\p. row_frag (FST p),
                              row_frag (SND p)) (APPEND (MAP (\it. FST
                              it,FST (SND it)) (APPEND others' (MAP FST
                              (CONS ((ua,wa',ra),
                              j) S)))) kernel))) frag_0) /\
           (!i. i < LENGTH (CONS ((ua,wa',ra),j) S)
                ==> ~(row_entry (SND (SND (FST (EL i (CONS ((ua,wa',ra),
                  j) S))))) (SND (EL i (CONS ((ua,wa',ra),j) S))) =
                      &0) /\
                    ALL (\it. ALL (\e. SND (EL i (CONS ((ua,wa',ra),
                      j) S)) < FST e) (SND (SND it)))
                      others' /\
                    (!k. k < i
                         ==> ALL (\e. SND (EL i (CONS ((ua,wa',ra),
                           j) S)) < FST e)
                               (SND (SND (FST (EL k (CONS ((ua,wa',ra),
                                 j) S)))))))) /\
         LENGTH others' + 1 = LENGTH nonzero /\
         (!it e. MEM it (CONS (ua,wa',ra) others') /\
                 MEM e (SND (SND it))
                 ==> j <= FST e) /\
         (!it. MEM it others' ==> abs (row_entry (SND (SND it))
           j) < abs a)`,

  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    let h k = el k (CONJUNCTS th) in
    MAP_EVERY (fun k -> ASSUME_TAC(h k))
      [0; 2; 3; 8; 9; 10; 11; 12; 13; 14; 15] THEN
    MP_TAC(ISPECL [`nonzero:((int#int)list#(int#int)list#(int#int)list)
      list`; `p:int`] LIST_FILTERI_SPLIT) THEN
    REWRITE_TAC[h 10; h 11; h 12] THEN
    DISCH_THEN(X_CHOOSE_THEN
      `L:((int#int)list#(int#int)list#(int#int)list) list`
      (X_CHOOSE_THEN `R:((int#int)list#(int#int)list#(int#int)list)
      list`
      (fun th' ->
    let hl, hf = CONJ_PAIR th' in
    let h16 = REWRITE_RULE[hf] (h 16) in
    (* the items of nonzero, Lemma kernel_with_coordinates, "an item" *)
    SUBGOAL_THEN `!ub wb rb. MEM (ub,wb,
      rb) (nonzero:((int#int)list#(int#int)list#(int#int)list) list)
       ==> valid_row ub /\ ALL (\e. FST e IN P) ub /\
           valid_row wb /\ ALL (\e. FST e IN P) wb /\
           valid_row rb /\ row_frag rb = rows_map rows (row_frag ub) /\
           (!e. MEM e rb ==> j <= FST e) /\
           (!i. i < LENGTH
             (S:(((int#int)list#(int#int)list#(int#int)list)#int)list)
                ==> ALL (\e. SND (EL i S) < FST e) rb)` (LABEL_TAC
                  "hm") THENL
     [REPEAT GEN_TAC THEN DISCH_TAC THEN
      MP_TAC(h 2) THEN REWRITE_TAC[ALL_APPEND] THEN
      DISCH_THEN(MP_TAC o SPEC `(ub,wb,
        rb):((int#int)list#(int#int)list#(int#int)list)` o
        GEN_REWRITE_RULE I [GSYM ALL_MEM] o CONJUNCT1) THEN
      ASM_REWRITE_TAC[rows_over; ALL; FST; SND] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THEN REPEAT STRIP_TAC THENL
       [MATCH_MP_TAC(h 9) THEN
         EXISTS_TAC `(ub,wb,
         rb):((int#int)list#(int#int)list#(int#int)list)` THEN
        ASM_REWRITE_TAC[SND];
        MP_TAC(SPEC `i:num` (h 7)) THEN ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
        DISCH_THEN(MP_TAC o SPEC `(ub,wb,
          rb):((int#int)list#(int#int)list#(int#int)list)` o
          GEN_REWRITE_RULE I [GSYM ALL_MEM]) THEN
        ASM_REWRITE_TAC[SND]];
      ALL_TAC] THEN
    SUBGOAL_THEN `MEM (ua,wa,
      ra) (nonzero:((int#int)list#(int#int)list#(int#int)list) list)`
      (LABEL_TAC "mema")
    THENL [REWRITE_TAC[hl; MEM_APPEND; MEM]; ALL_TAC] THEN
    SUBGOAL_THEN `!it:((int#int)list#(int#int)list#(int#int)list). MEM
      it (APPEND L R) ==> MEM it nonzero`
      (LABEL_TAC "memlr") THENL
     [REWRITE_TAC[hl; MEM_APPEND; MEM] THEN MESON_TAC[]; ALL_TAC] THEN
    USE_THEN "hm" (MP_TAC o SPECL [`ua:(int#int)list`;
      `wa:(int#int)list`;
      `ra:(int#int)list`]) THEN
    ANTS_TAC THENL [USE_THEN "mema" ACCEPT_TAC; STRIP_TAC] THEN
    (* the fold: the items of B and w_a' *)
    MP_TAC(ISPECL [`j:int`; `a:int`; `ua:(int#int)list`;
      `ra:(int#int)list`;
      `wa:(int#int)list`; `P:int->bool`;
        `APPEND (L:((int#int)list#(int#int)list#(int#int)list) list) R`]
      KERNEL_ELIMINATION_FOLD) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ALL_OF_MEM THEN BETA_TAC THEN
      REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
      MAP_EVERY X_GEN_TAC [`ub:(int#int)list`; `wb:(int#int)list`;
        `rb:(int#int)list`] THEN DISCH_TAC THEN
      USE_THEN "hm" (MP_TAC o SPECL [`ub:(int#int)list`;
        `wb:(int#int)list`; `rb:(int#int)list`]) THEN
      ANTS_TAC THENL
       [USE_THEN "memlr" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        SIMP_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[h16; FST; SND] THEN
    DISCH_THEN(fun th2 -> let ho = CONJUNCT1 th2 in
    STRIP_ASSUME_TAC (CONJUNCT2 th2) THEN
    (* the new items of B, with (i), (iii), their columns and their
       entries in column j *)
    SUBGOAL_THEN `!it:((int#int)list#(int#int)list#(int#int)list). MEM
      it others' ==> rows_over P [FST it; FST (SND it)] /\
           valid_row (SND (SND it)) /\
           row_frag (SND (SND it)) = rows_map rows (row_frag
             (FST it)) /\
           (!i. i < LENGTH
             (S:(((int#int)list#(int#int)list#(int#int)list)#int)list)
                ==> ALL (\e. SND (EL i S) < FST e) (SND (SND it))) /\
           (!e. MEM e (SND (SND it)) ==> j <= FST e) /\
           abs (row_entry (SND (SND it)) j) < abs a` (LABEL_TAC "q")
    THENL
     [REWRITE_TAC[ho; MEM_MAP] THEN
      REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
        X_GEN_TAC `it:((int#int)list#(int#int)list#(int#int)list)` THEN
      GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN
        X_GEN_TAC `ub:(int#int)list` THEN
      GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN
      MAP_EVERY X_GEN_TAC [`wb:(int#int)list`; `rb:(int#int)list`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
      USE_THEN "hm" (MP_TAC o SPECL [`ub:(int#int)list`;
        `wb:(int#int)list`; `rb:(int#int)list`]) THEN
      ANTS_TAC THENL
       [USE_THEN "memlr" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        STRIP_TAC] THEN
      CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
      COND_CASES_TAC THEN REWRITE_TAC[FST; SND] THENL
       [ASM_REWRITE_TAC[rows_over; ALL; INT_ABS_NUM; GSYM INT_ABS_NZ];
        ALL_TAC] THEN
      ABBREV_TAC `c = negate_int (quotient_int (row_entry rb j) a)` THEN
      REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[rows_over; ALL; ADD_SCALED_ROW;
         ADD_SCALED_ROW_OVER];
        ASM_SIMP_TAC[ADD_SCALED_ROW];
        ASM_SIMP_TAC[ADD_SCALED_ROW] THEN
        REWRITE_TAC[rows_map; FRAG_EXTEND_ADD; FRAG_EXTEND_CMUL];
        REPEAT STRIP_TAC THEN
        MP_TAC(SPECL [`rb:(int#int)list`; `c:int`; `ra:(int#int)list`]
          ADD_SCALED_ROW_BOUND) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MATCH_MP_TAC o last o CONJUNCTS) THEN ASM_SIMP_TAC[];
        REPEAT STRIP_TAC THEN
        MP_TAC(SPECL [`rb:(int#int)list`; `c:int`; `ra:(int#int)list`]
          ADD_SCALED_ROW_BOUND) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o SPEC `j - &1` o last o CONJUNCTS) THEN
        ANTS_TAC THENL
         [CONJ_TAC THEN MATCH_MP_TAC ALL_OF_MEM THEN BETA_TAC THEN
           REPEAT STRIP_TAC THEN
          MATCH_MP_TAC(INT_ARITH `j <= x ==> j - &1 < x`) THEN
          ASM_SIMP_TAC[];
          REWRITE_TAC[GSYM ALL_MEM] THEN
          DISCH_THEN(MP_TAC o SPEC `e:int#int`) THEN
          ASM_REWRITE_TAC[] THEN INT_ARITH_TAC];
        ASM_SIMP_TAC[ROW_ENTRY_ADD_SCALED] THEN EXPAND_TAC "c" THEN
        REWRITE_TAC[negate_int] THEN
        MATCH_MP_TAC(INT_ARITH
         `!b q a r. b = q * a + r /\ abs r < abs a
                    ==> abs (b + --q * a) < abs a`) THEN
        EXISTS_TAC `remainder_int (row_entry rb j) a` THEN
        MP_TAC(SPECL [`row_entry rb j`;
          `a:int`] QUOTIENT_REMAINDER_INT) THEN
        ASM_REWRITE_TAC[] THEN MESON_TAC[]];
      ALL_TAC] THEN
    (* (ii): the dual bases, by Lemma DUAL_BASIS_ELIMINATION *)
    SUBGOAL_THEN
     `MAP (\b:int frag#int frag#int. FST b,
       FST (SND b)) (MAP (\(ub:(int#int)list,wb:(int#int)list,
       rb:(int#int)list). row_frag ub,row_frag wb,
       (if row_entry rb j = &0 then &0 else negate_int (quotient_int
       (row_entry rb j) a))) (APPEND
       (L:((int#int)list#(int#int)list#(int#int)list) list) R)) =
      MAP (\p:(int#int)list#(int#int)list. row_frag (FST p),
        row_frag (SND p)) (MAP
        (\it:((int#int)list#(int#int)list#(int#int)list). FST it,
        FST (SND it)) (APPEND
        (L:((int#int)list#(int#int)list#(int#int)list) list) R))`
    (LABEL_TAC "eq1") THENL
     [REWRITE_TAC[GSYM MAP_o] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; o_THM] THEN
      CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[FST; SND];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `MAP (\b:int frag#int frag#int. frag_cmul (SND (SND b)) (FST (SND
       b))) (MAP (\(ub:(int#int)list,wb:(int#int)list,
       rb:(int#int)list). row_frag ub,row_frag wb,
       (if row_entry rb j = &0 then &0 else negate_int (quotient_int
       (row_entry rb j) a))) (APPEND
       (L:((int#int)list#(int#int)list#(int#int)list) list) R)) =
      MAP (\(ub:(int#int)list,wb:(int#int)list,rb:(int#int)list).
             frag_cmul (if row_entry rb j = &0 then &0 else negate_int
               (quotient_int (row_entry rb j) a)) (row_frag wb)) (APPEND
               (L:((int#int)list#(int#int)list#(int#int)list) list) R)`
    (LABEL_TAC "eq2") THENL
     [REWRITE_TAC[GSYM MAP_o] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; o_THM] THEN
      CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[FST; SND];
      ALL_TAC] THEN
    SUBGOAL_THEN `MAP (\p:(int#int)list#(int#int)list. row_frag (FST p),
      row_frag (SND p)) (MAP
      (\it:((int#int)list#(int#int)list#(int#int)list). FST it,
      FST (SND it)) (others':((int#int)list#(int#int)list#(int#int)list)
      list)) = MAP (\b:int frag#int frag#int. frag_add (FST b)
      (frag_cmul (SND (SND b)) (row_frag ua)),
      FST (SND b)) (MAP (\(ub:(int#int)list,wb:(int#int)list,
      rb:(int#int)list). row_frag ub,row_frag wb,
      (if row_entry rb j = &0 then &0 else negate_int (quotient_int
      (row_entry rb j) a))) (APPEND
      (L:((int#int)list#(int#int)list#(int#int)list) list) R))`
    (LABEL_TAC "eq3") THENL
     [REWRITE_TAC[ho; GSYM MAP_o] THEN
      MATCH_MP_TAC MAP_EQ THEN MATCH_MP_TAC ALL_OF_MEM THEN
        BETA_TAC THEN
      REWRITE_TAC[FORALL_PAIR_THM; o_THM] THEN
      CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
      MAP_EVERY X_GEN_TAC [`ub:(int#int)list`; `wb:(int#int)list`;
        `rb:(int#int)list`] THEN DISCH_TAC THEN
      USE_THEN "hm" (MP_TAC o SPECL [`ub:(int#int)list`;
        `wb:(int#int)list`; `rb:(int#int)list`]) THEN
      ANTS_TAC THENL
       [USE_THEN "memlr" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        STRIP_TAC] THEN
      COND_CASES_TAC THEN
        ASM_SIMP_TAC[FST; SND; PAIR_EQ; ADD_SCALED_ROW] THEN
      CONV_TAC FRAG_MODULE;
      ALL_TAC] THEN
    SUBGOAL_THEN `list_permutation (MAP (\p:(int#int)list#(int#int)list.
      row_frag (FST p),row_frag (SND p)) (APPEND (MAP
      (\it:((int#int)list#(int#int)list#(int#int)list). FST it,
      FST (SND it)) (APPEND
      (nonzero:((int#int)list#(int#int)list#(int#int)list) list) (MAP
      FST (S:(((int#int)list#(int#int)list#(int#int)list)#int)list))))
      (kernel:((int#int)list#(int#int)list)list))) (CONS (row_frag ua,
      row_frag wa) (APPEND (MAP (\b:int frag#int frag#int. FST b,
      FST (SND b)) (MAP (\(ub:(int#int)list,wb:(int#int)list,
      rb:(int#int)list). row_frag ub,row_frag wb,
      (if row_entry rb j = &0 then &0 else negate_int (quotient_int
      (row_entry rb j) a))) (APPEND
      (L:((int#int)list#(int#int)list#(int#int)list) list) R))) (MAP
      (\p:(int#int)list#(int#int)list. row_frag (FST p),
      row_frag (SND p)) (APPEND (MAP
      (\it:((int#int)list#(int#int)list#(int#int)list). FST it,
      FST (SND it)) (MAP FST
      (S:(((int#int)list#(int#int)list#(int#int)list)#int)list)))
      (kernel:((int#int)list#(int#int)list)list)))))` ASSUME_TAC THENL
     [USE_THEN "eq1" (fun th -> REWRITE_TAC[th]) THEN
       REWRITE_TAC[hl] THEN
      REWRITE_TAC[MAP_APPEND; MAP; GSYM APPEND_ASSOC; APPEND] THEN
      CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[FST; SND] THEN
      MATCH_ACCEPT_TAC LIST_PERMUTATION_MOVE_FRONT;
      ALL_TAC] THEN
    SUBGOAL_THEN `MAP (\p:(int#int)list#(int#int)list. row_frag (FST p),
      row_frag (SND p)) (APPEND (MAP
      (\it:((int#int)list#(int#int)list#(int#int)list). FST it,
      FST (SND it)) (APPEND (CONS (ua,wa',
      ra) (others':((int#int)list#(int#int)list#(int#int)list) list))
      (MAP FST
      (S:(((int#int)list#(int#int)list#(int#int)list)#int)list))))
      (kernel:((int#int)list#(int#int)list)list)) = CONS (row_frag ua,
      frag_sub (row_frag wa) (ITLIST frag_add (MAP (\b:int frag#int
      frag#int. frag_cmul (SND (SND b)) (FST (SND b))) (MAP
      (\(ub:(int#int)list,wb:(int#int)list,
      rb:(int#int)list). row_frag ub,row_frag wb,
      (if row_entry rb j = &0 then &0 else negate_int (quotient_int
      (row_entry rb j) a))) (APPEND
      (L:((int#int)list#(int#int)list#(int#int)list) list) R))) frag_0))
      (APPEND (MAP (\b:int frag#int frag#int. frag_add (FST b)
      (frag_cmul (SND (SND b)) (row_frag ua)),
      FST (SND b)) (MAP (\(ub:(int#int)list,wb:(int#int)list,
      rb:(int#int)list). row_frag ub,row_frag wb,
      (if row_entry rb j = &0 then &0 else negate_int (quotient_int
      (row_entry rb j) a))) (APPEND
      (L:((int#int)list#(int#int)list#(int#int)list) list) R))) (MAP
      (\p:(int#int)list#(int#int)list. row_frag (FST p),
      row_frag (SND p)) (APPEND (MAP
      (\it:((int#int)list#(int#int)list#(int#int)list). FST it,
      FST (SND it)) (MAP FST
      (S:(((int#int)list#(int#int)list#(int#int)list)#int)list)))
      (kernel:((int#int)list#(int#int)list)list))))` ASSUME_TAC THENL
     [USE_THEN "eq2" (fun e2 -> USE_THEN "eq3" (fun e3 ->
        REWRITE_TAC[GSYM e3; e2])) THEN
      REWRITE_TAC[MAP_APPEND; MAP; APPEND; GSYM APPEND_ASSOC] THEN
      CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN
      REWRITE_TAC[FST; SND; CONS_11; PAIR_EQ] THEN
      FIRST_ASSUM(fun th ->
        if lhs(concl th) = `row_frag wa'` then REWRITE_TAC[th;
          MAP_APPEND]
        else failwith "");
      ALL_TAC] THEN
    SUBGOAL_THEN `ALL (\p. frag_dot (SND p) (FST p) = &1) (MAP
      (\p:(int#int)list#(int#int)list. row_frag (FST p),
      row_frag (SND p)) (APPEND (MAP
      (\it:((int#int)list#(int#int)list#(int#int)list). FST it,
      FST (SND it)) (APPEND (CONS (ua,wa',
      ra) (others':((int#int)list#(int#int)list#(int#int)list) list))
      (MAP FST
      (S:(((int#int)list#(int#int)list#(int#int)list)#int)list))))
      (kernel:((int#int)list#(int#int)list)list))) /\
     PAIRWISE (\p q. frag_dot (SND p) (FST q) = &0 /\
                     frag_dot (SND q) (FST p) = &0) (MAP
                       (\p:(int#int)list#(int#
                         int)list. row_frag (FST p),
                       row_frag (SND p)) (APPEND (MAP
                       (\it:((int#int)list#(int#int)list#(int#int)list).
                       FST it,FST (SND it)) (APPEND (CONS (ua,wa',
                       ra)
                       (others':((int#int)list#(int#int)list#(int#
                         int)list)
                       list)) (MAP FST
                       (S:(((int#int)list#(int#int)list#(int#int)list)#
                         int)list))))
                       (kernel:((int#int)list#(int#int)list)list))) /\
     (!x. x IN group_carrier (free_abelian_group P)
          ==> x = ITLIST frag_add
                    (MAP (\p. frag_cmul (frag_dot (SND p) x) (FST p))
                      (MAP (\p:(int#int)list#(int#int)list. row_frag
                        (FST p),row_frag (SND p)) (APPEND (MAP
                        (\it:((int#int)list#(int#int)list#(int#
                          int)list).
                        FST it,FST (SND it)) (APPEND (CONS (ua,wa',
                        ra)
                        (others':((int#int)list#(int#int)list#(int#
                          int)list)
                        list)) (MAP FST
                        (S:(((int#int)list#(int#int)list#(int#int)list)#
                          int)list))))
                        (kernel:((int#int)list#(int#int)list)list))))
                        frag_0)` STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`P:int->bool`;
       `MAP (\p:(int#int)list#(int#int)list. row_frag (FST p),
       row_frag (SND p)) (APPEND (MAP
       (\it:((int#int)list#(int#int)list#(int#int)list). FST it,
       FST (SND it)) (APPEND
       (nonzero:((int#int)list#(int#int)list#(int#int)list) list) (MAP
       FST (S:(((int#int)list#(int#int)list#(int#int)list)#int)list))))
       (kernel:((int#int)list#(int#int)list)list))`; `CONS (row_frag ua,
       row_frag wa) (APPEND (MAP (\b:int frag#int frag#int. FST b,
       FST (SND b)) (MAP (\(ub:(int#int)list,wb:(int#int)list,
       rb:(int#int)list). row_frag ub,row_frag wb,
       (if row_entry rb j = &0 then &0 else negate_int (quotient_int
       (row_entry rb j) a))) (APPEND
       (L:((int#int)list#(int#int)list#(int#int)list) list) R))) (MAP
       (\p:(int#int)list#(int#int)list. row_frag (FST p),
       row_frag (SND p)) (APPEND (MAP
       (\it:((int#int)list#(int#int)list#(int#int)list). FST it,
       FST (SND it)) (MAP FST
       (S:(((int#int)list#(int#int)list#(int#int)list)#int)list)))
       (kernel:((int#int)list#(int#int)list)list))))`] DUAL_PERM) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN
      ANTS_TAC THENL [ACCEPT_TAC(CONJ (h 4) (CONJ (h 5) (h 6)));
        ALL_TAC] THEN
      DISCH_THEN(MP_TAC o MATCH_MP DUAL_BASIS_ELIMINATION) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `list_permutation (MAP (\p:(int#int)list#(int#int)list.
      row_frag (FST p),row_frag (SND p)) (APPEND (MAP
      (\it:((int#int)list#(int#int)list#(int#int)list). FST it,
      FST (SND it)) (APPEND
      (others':((int#int)list#(int#int)list#(int#int)list) list) (MAP
      FST (CONS ((ua,wa',ra),
      j) (S:(((int#int)list#(int#int)list#(int#int)list)#int)list)))))
      (kernel:((int#int)list#(int#int)list)list))) (MAP
      (\p:(int#int)list#(int#int)list. row_frag (FST p),
      row_frag (SND p)) (APPEND (MAP
      (\it:((int#int)list#(int#int)list#(int#int)list). FST it,
      FST (SND it)) (APPEND (CONS (ua,wa',
      ra) (others':((int#int)list#(int#int)list#(int#int)list) list))
      (MAP FST
      (S:(((int#int)list#(int#int)list#(int#int)list)#int)list))))
      (kernel:((int#int)list#(int#int)list)list)))` ASSUME_TAC THENL
     [REWRITE_TAC[MAP_APPEND; MAP; APPEND; GSYM APPEND_ASSOC; FST] THEN
      CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[FST; SND] THEN
      MATCH_ACCEPT_TAC LIST_PERMUTATION_MOVE_FRONT;
      ALL_TAC] THEN
    SUBGOAL_THEN `ALL (\p. frag_dot (SND p) (FST p) = &1) (MAP
      (\p:(int#int)list#(int#int)list. row_frag (FST p),
      row_frag (SND p)) (APPEND (MAP
      (\it:((int#int)list#(int#int)list#(int#int)list). FST it,
      FST (SND it)) (APPEND
      (others':((int#int)list#(int#int)list#(int#int)list) list) (MAP
      FST (CONS ((ua,wa',ra),
      j) (S:(((int#int)list#(int#int)list#(int#int)list)#int)list)))))
      (kernel:((int#int)list#(int#int)list)list))) /\
     PAIRWISE (\p q. frag_dot (SND p) (FST q) = &0 /\
                     frag_dot (SND q) (FST p) = &0) (MAP
                       (\p:(int#int)list#(int#
                         int)list. row_frag (FST p),
                       row_frag (SND p)) (APPEND (MAP
                       (\it:((int#int)list#(int#int)list#(int#int)list).
                       FST it,
                       FST (SND it)) (APPEND
                       (others':((int#int)list#(int#int)list#(int#
                         int)list)
                       list) (MAP FST (CONS ((ua,wa',ra),
                       j)
                       (S:(((int#int)list#(int#int)list#(int#int)list)#
                         int)list)))))
                       (kernel:((int#int)list#(int#int)list)list))) /\
     (!x. x IN group_carrier (free_abelian_group P)
          ==> x = ITLIST frag_add
                    (MAP (\p. frag_cmul (frag_dot (SND p) x) (FST p))
                      (MAP (\p:(int#int)list#(int#int)list. row_frag
                        (FST p),row_frag (SND p)) (APPEND (MAP
                        (\it:((int#int)list#(int#int)list#(int#
                          int)list).
                        FST it,
                        FST (SND it)) (APPEND
                        (others':((int#int)list#(int#int)list#(int#
                          int)list)
                        list) (MAP FST (CONS ((ua,wa',ra),
                        j)
                        (S:(((int#int)list#(int#int)list#(int#int)list)#
                          int)list)))))
                        (kernel:((int#int)list#(int#int)list)list))))
                        frag_0)` STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`P:int->bool`;
       `MAP (\p:(int#int)list#(int#int)list. row_frag (FST p),
       row_frag (SND p)) (APPEND (MAP
       (\it:((int#int)list#(int#int)list#(int#int)list). FST it,
       FST (SND it)) (APPEND
       (others':((int#int)list#(int#int)list#(int#int)list) list) (MAP
       FST (CONS ((ua,wa',ra),
       j) (S:(((int#int)list#(int#int)list#(int#int)list)#int)list)))))
       (kernel:((int#int)list#(int#int)list)list))`;
       `MAP (\p:(int#int)list#(int#int)list. row_frag (FST p),
       row_frag (SND p)) (APPEND (MAP
       (\it:((int#int)list#(int#int)list#(int#int)list). FST it,
       FST (SND it)) (APPEND (CONS (ua,wa',
       ra) (others':((int#int)list#(int#int)list#(int#int)list) list))
       (MAP FST
       (S:(((int#int)list#(int#int)list#(int#int)list)#int)list))))
       (kernel:((int#int)list#(int#int)list)list))`] DUAL_PERM) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        DISCH_THEN(MATCH_MP_TAC o snd o EQ_IMP_RULE) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    (* the conclusions *)
    let others_all =
      MATCH_MP_TAC ALL_OF_MEM THEN BETA_TAC THEN
        X_GEN_TAC `it:((int#int)list#(int#int)list#(int#int)list)` THEN
        DISCH_TAC THEN
      USE_THEN "q" (MP_TAC o SPEC
        `it:((int#int)list#(int#int)list#(int#int)list)`) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
      ASM_SIMP_TAC[] in
    let items_tac =
      REWRITE_TAC[ALL_APPEND; MAP; ALL; FST] THEN
      CONV_TAC(DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[FST; SND] THEN
      REPEAT CONJ_TAC THEN
      FIRST [ASM_REWRITE_TAC[rows_over; ALL] THEN NO_TAC;
             others_all;
             MP_TAC(h 2) THEN REWRITE_TAC[ALL_APPEND] THEN
               SIMP_TAC[]] in
    REPEAT CONJ_TAC THENL
     [items_tac;
      ACCEPT_TAC(h 3);
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      (* (iii) for the items with the new rows *)
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MP_TAC(SPEC `i:num` (h 7)) THEN ASM_REWRITE_TAC[] THEN
        STRIP_TAC THEN
      ASM_REWRITE_TAC[ALL] THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[SND]; others_all];
      (* the item a set aside *)
      DISCH_TAC THEN
      SUBGOAL_THEN `!it:((int#int)list#(int#int)list#(int#int)list).
        MEM it others'
                              ==> row_entry (SND (SND it)) j = &0`
      (LABEL_TAC "zero") THENL
       [UNDISCH_TAC `~EX (\(u,w,r). ~(row_entry r j = &0))
                       (others':((int#int)list#(int#int)list#(int#
                         int)list)
                         list)` THEN
        REWRITE_TAC[NOT_EX; GSYM ALL_MEM; FORALL_PAIR_THM] THEN
        CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
          REWRITE_TAC[FST; SND];
        ALL_TAC] THEN
      SUBGOAL_THEN `!it:((int#int)list#(int#int)list#(int#int)list) e.
        MEM it others' /\ MEM e (SND (SND it))
                                ==> j < FST e`
      (LABEL_TAC "z") THENL
       [REPEAT GEN_TAC THEN STRIP_TAC THEN
        USE_THEN "q" (MP_TAC o SPEC
          `it:((int#int)list#(int#int)list#(int#int)list)`) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
        REWRITE_TAC[INT_LT_LE] THEN ASM_SIMP_TAC[] THEN DISCH_TAC THEN
        SUBGOAL_THEN `row_entry (SND (SND
          (it:((int#int)list#(int#int)list#(int#int)list)))) (FST
          (e:int#int)) =
                      SND e /\ ~(SND e = &0)` STRIP_ASSUME_TAC THENL
         [CONJ_TAC THENL
           [MATCH_MP_TAC ROW_ENTRY_MEM_EQ THEN ASM_REWRITE_TAC[PAIR];
            UNDISCH_TAC `valid_row (SND (SND
              (it:((int#int)list#(int#int)list#(int#int)list))))` THEN
            REWRITE_TAC[valid_row; GSYM ALL_MEM] THEN
            DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
            FIRST_ASSUM ACCEPT_TAC];
          ALL_TAC] THEN
        USE_THEN "zero" (MP_TAC o SPEC
          `it:((int#int)list#(int#int)list#(int#int)list)`) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
          is_eq(concl th) && lhs(concl th) = `j:int`)) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      REPEAT CONJ_TAC THENL
       [items_tac;
        ACCEPT_TAC(h 3);
        FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC;
        X_GEN_TAC `i:num` THEN
        STRUCT_CASES_TAC(SPEC `i:num` num_CASES) THEN
        REWRITE_TAC[EL; HD; TL; LENGTH; LT_SUC; LT_0; FST; SND] THENL
         [ASM_REWRITE_TAC[LT] THEN
          MATCH_MP_TAC ALL_OF_MEM THEN BETA_TAC THEN
            X_GEN_TAC
            `it:((int#int)list#(int#int)list#(int#int)list)` THEN
          DISCH_TAC THEN MATCH_MP_TAC ALL_OF_MEM THEN BETA_TAC THEN
          X_GEN_TAC `e:int#int` THEN DISCH_TAC THEN
          USE_THEN "z" MATCH_MP_TAC THEN
            EXISTS_TAC
            `it:((int#int)list#(int#int)list#(int#int)list)` THEN
          ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        DISCH_TAC THEN MP_TAC(SPEC `n:num` (h 7)) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        CONJ_TAC THENL [others_all; ALL_TAC] THEN
        X_GEN_TAC `k:num` THEN
        STRUCT_CASES_TAC(SPEC `k:num` num_CASES) THEN
        REWRITE_TAC[EL; HD; TL; LT_SUC; FST; SND] THEN
        ASM_SIMP_TAC[] THEN
        DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC];
      (* the number of items *)
      REWRITE_TAC[ho; hl; LENGTH_MAP; LENGTH_APPEND; LENGTH] THEN
      ARITH_TAC;
      (* the columns of the new rows are at least j *)
      MAP_EVERY X_GEN_TAC
        [`it:((int#int)list#(int#int)list#(int#int)list)`;
        `e:int#int`] THEN REWRITE_TAC[MEM] THEN
      STRIP_TAC THENL
       [UNDISCH_TAC `MEM (e:int#int) (SND (SND
         (it:((int#int)list#(int#int)list#(int#int)list))))` THEN
        ASM_REWRITE_TAC[SND];
        USE_THEN "q" (MP_TAC o SPEC
          `it:((int#int)list#(int#int)list#(int#int)list)`) THEN
          ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
         ASM_SIMP_TAC[]];
      (* the entries in column j are smaller *)
      X_GEN_TAC `it:((int#int)list#(int#int)list#(int#int)list)` THEN
        DISCH_TAC THEN
      USE_THEN "q" (MP_TAC o SPEC
        `it:((int#int)list#(int#int)list#(int#int)list)`) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
      ASM_SIMP_TAC[]]))))));;

(* a nonempty valid row has a nonzero entry at its first column *)
let ROW_ENTRY_HD = prove
 (`!r. valid_row r /\ ~(r = []) ==> ~(row_entry r (FST (HD r)) = &0)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[NOT_CONS_NIL; HD] THEN
  SUBST1_TAC(ISPEC `h:int#int` (GSYM PAIR)) THEN
  REWRITE_TAC[VALID_ROW_CONS; row_entry] THEN MESON_TAC[]);;

(* the induction of KERNEL_REDUCE_GOOD, on (the number n of items with
   a nonempty row, a bound m on the least absolute value of an entry in
   the smallest column) *)
let KERNEL_REDUCE_INDUCT = prove
 (`forall rows P n m items kernel S.
       ALL valid_row rows /\
       P = {i | &0 <= i /\ i < list_length rows} /\
       ALL
       (\it.
            rows_over P [FST it; FST (SND it)] /\
            valid_row (SND (SND it)) /\
            row_frag (SND (SND it)) = rows_map rows (row_frag (FST it)))
       (APPEND items (MAP FST S)) /\
       ALL
       (\p.
            rows_over P [FST p; SND p] /\
            rows_map rows (row_frag (FST p)) = frag_0)
       kernel /\
       ALL (\p. frag_dot (SND p) (FST p) = &1)
       (MAP (\p. row_frag (FST p),row_frag (SND p))
       (APPEND
        (MAP (\it. FST it,FST (SND it)) (APPEND items (MAP FST S)))
       kernel)) /\
       PAIRWISE
       (\p q.
            frag_dot (SND p) (FST q) = &0 /\
            frag_dot (SND q) (FST p) = &0)
       (MAP (\p. row_frag (FST p),row_frag (SND p))
       (APPEND
        (MAP (\it. FST it,FST (SND it)) (APPEND items (MAP FST S)))
       kernel)) /\
       (forall x.
            x IN group_carrier (free_abelian_group P)
            ==> x =
                ITLIST frag_add
                (MAP (\p. frag_cmul (frag_dot (SND p) x) (FST p))
                (MAP (\p. row_frag (FST p),row_frag (SND p))
                (APPEND
                 (MAP (\it. FST it,FST (SND it))
                 (APPEND items (MAP FST S)))
                kernel)))
                frag_0) /\
       (forall i.
            i < LENGTH S
            ==> ~(row_entry (SND (SND (FST (EL i S)))) (SND (EL i S)) =
                  &0) /\
                ALL
                (\it. ALL (\e. SND (EL i S) < FST e) (SND (SND it)))
                items /\
                (forall k.
                     k < i
                     ==> ALL (\e. SND (EL i S) < FST e)
                         (SND (SND (FST (EL k S)))))) /\
       LENGTH (FILTER (\it. ~(SND (SND it) = [])) items) <= n /\
       (ALL (\it. SND (SND it) = []) items \/
        (exists j.
             (forall it e.
                  MEM it items /\ MEM e (SND (SND it))
                    ==> j <= FST e) /\
             (exists it.
                  MEM it items /\
                  ~(row_entry (SND (SND it)) j = &0) /\
                  abs (row_entry (SND (SND it)) j) <= &m)))
       ==> rows_over P (MAP FST (kernel_reduce items kernel)) /\
           rows_over P (MAP SND (kernel_reduce items kernel)) /\
           ALL (\p. rows_map rows (row_frag (FST p)) = frag_0)
           (kernel_reduce items kernel) /\
           ALL (\p. frag_dot (SND p) (FST p) = &1)
           (MAP (\p. row_frag (FST p),row_frag (SND p))
           (kernel_reduce items kernel)) /\
           PAIRWISE
           (\p q.
                frag_dot (SND p) (FST q) = &0 /\
                frag_dot (SND q) (FST p) = &0)
           (MAP (\p. row_frag (FST p),row_frag (SND p))
           (kernel_reduce items kernel)) /\
           (forall x.
                x IN group_carrier (free_abelian_group P) /\
                rows_map rows x = frag_0
                ==> x =
                    ITLIST frag_add
                    (MAP (\p. frag_cmul (frag_dot (SND p) x) (FST p))
                    (MAP (\p. row_frag (FST p),row_frag (SND p))
                    (kernel_reduce items kernel)))
                    frag_0)`,
  GEN_TAC THEN GEN_TAC THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_eq(concl th) &&
    lhs(concl th) = `P:int->bool`)) THEN
  W(fun (asl,w) ->
    let t = `kernel_reduce items kernel` in
    let r = mk_var("res",type_of t) in
    let q = mk_abs(r,subst [r,t] w) in
    SUBST1_TAC(SYM(BETA_CONV(mk_comb(q,t)))) THEN
    ABBREV_TAC(mk_eq(mk_var("Qk",type_of q),q))) THEN
  GEN_REWRITE_TAC RAND_CONV [kernel_reduce] THEN
  REWRITE_TAC[list_partition] THEN
  LET_TAC THEN CONV_TAC(ONCE_DEPTH_CONV let_CONV) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
    is_pair(lhs(concl th)))) THEN
  REWRITE_TAC[PAIR_EQ] THEN
  SUBGOAL_THEN
   `(\(u:(int#int)list,w:(int#int)list,r:(int#int)list). r = []) =
    (\it. SND (SND it) = []) /\
    (\x. ~(\(u:(int#int)list,w:(int#int)list,r:(int#int)list). r = [])
          x) =
    (\it. ~(SND (SND it) = [])) /\
    (\(u:(int#int)list,w:(int#int)list,r:(int#int)list). u,w) =
    (\it. FST it,FST (SND it))`
  (fun th -> REWRITE_TAC[th] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM]; ALL_TAC] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`rows:((int#int)list)list`;
    `{i | &0 <= i /\ i < list_length (rows:((int#int)list)list)}`;
    `items:((int#int)list#(int#int)list#(int#int)list)list`;
    `S:(((int#int)list#(int#int)list#(int#int)list)#int)list`;
    `kernel:((int#int)list#(int#int)list)list`]
      KERNEL_PARTITION_GOOD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]] THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  SUBGOAL_THEN `ALL (\it:(int#int)list#(int#int)list#(int#int)list.
                  ~(SND (SND it) = [])) nonzero /\
                ALL (\it:(int#int)list#(int#int)list#(int#int)list.
                  valid_row (SND (SND it))) nonzero`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [EXPAND_TAC "nonzero" THEN
       REWRITE_TAC[GSYM ALL_MEM; MEM_FILTER] THEN
      MESON_TAC[];
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        can (find_term ((=) `APPEND nonzero (MAP FST
          (S:(((int#int)list#(int#int)list#(int#int)list)#int)list))`))
        (concl th) && not (is_conj (concl th)) &&
        can (find_term ((=) `valid_row`)) (concl th))) THEN
      REWRITE_TAC[ALL_APPEND] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN
      MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] ALL_IMP) THEN SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPEC `nonzero:((int#int)list#(int#int)list#(int#int)list)list`
    list_CASES) THEN
  STRIP_TAC THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    CONV_TAC(ONCE_DEPTH_CONV CONSTRUCTOR_MATCH_CONV) THEN
    MP_TAC(ISPECL [`rows:((int#int)list)list`;
      `{i | &0 <= i /\ i < list_length (rows:((int#int)list)list)}`;
      `S:(((int#int)list#(int#int)list#(int#int)list)#int)list`;
      `APPEND (MAP (\it:(int#int)list#(int#int)list#(int#int)list.
         FST it,FST (SND it)) zero) kernel`] KERNEL_FINISH) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    EXPAND_TAC "Qk" THEN CONV_TAC(ONCE_DEPTH_CONV BETA_CONV) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  MP_TAC(ISPEC `h:(int#int)list#(int#int)list#(int#int)list`
    PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `u0:(int#int)list` (X_CHOOSE_THEN
    `wr:(int#int)list#(int#int)list` SUBST_ALL_TAC)) THEN
  MP_TAC(ISPEC `wr:(int#int)list#(int#int)list` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `w0:(int#int)list` (X_CHOOSE_THEN
    `first:(int#int)list` SUBST_ALL_TAC)) THEN
  SUBGOAL_THEN `?k0 a0 r0. first = CONS (k0:int,a0:int) r0`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ALL (\it:(int#int)list#(int#int)list#(int#int)list.
                  ~(SND (SND it) = [])) (CONS (u0,w0,first) t)` THEN
    REWRITE_TAC[ALL] THEN
    STRUCT_CASES_TAC(ISPEC `first:(int#int)list` list_CASES) THEN
    REWRITE_TAC[CONS_11; NOT_CONS_NIL] THEN MESON_TAC[PAIR_SURJECTIVE];
    ALL_TAC] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  CONV_TAC(ONCE_DEPTH_CONV CONSTRUCTOR_MATCH_CONV) THEN
  SUBGOAL_THEN `MEM (u0:(int#int)list,w0:(int#int)list,CONS (k0:int,
    a0:int) r0)
    (CONS (u0:(int#int)list,w0:(int#int)list,CONS (k0:int,
      a0:int) r0) t)` ASSUME_TAC THENL
   [REWRITE_TAC[MEM]; ALL_TAC] THEN
  ABBREV_TAC `l = CONS (u0:(int#int)list,w0:(int#int)list,CONS (k0:int,
    a0:int) r0) t` THEN
  POP_ASSUM(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN
    ASSUME_TAC th) THEN
  OUTER_LET_TAC THEN
  MP_TAC(ISPECL [`l:((int#int)list#(int#int)list#(int#int)list)list`;
    `k0:int`] KERNEL_SMALLEST_COLUMN) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `ALL (\it:(int#int)list#(int#int)list#(int#int)list.
                  ~(SND (SND it) = [])) l` THEN
    UNDISCH_TAC `ALL (\it:(int#int)list#(int#int)list#(int#int)list.
                  valid_row (SND (SND it))) l` THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[];
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th))] THEN
  SUBGOAL_THEN
   `?it0. MEM it0 (l:((int#int)list#(int#int)list#(int#int)list)list) /\
          ~(row_entry (SND (SND it0)) j = &0)`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC o check (is_disj o
      concl)) THENL
     [EXISTS_TAC `(u0:(int#int)list,w0:(int#int)list,CONS (k0:int,
       a0:int) r0)` THEN
      ASM_REWRITE_TAC[row_entry] THEN
      UNDISCH_TAC `ALL (\it:(int#int)list#(int#int)list#(int#int)list.
                  valid_row (SND (SND it))) l` THEN
      REWRITE_TAC[GSYM ALL_MEM] THEN DISCH_THEN(MP_TAC o SPEC
        `(u0:(int#int)list,w0:(int#int)list,CONS (k0:int,
          a0:int) r0)`) THEN
      ASM_REWRITE_TAC[VALID_ROW_CONS] THEN MESON_TAC[];
      EXISTS_TAC `it:(int#int)list#(int#int)list#(int#int)list` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ROW_ENTRY_HD THEN
      UNDISCH_TAC `MEM (it:(int#int)list#(int#int)list#(int#int)list)
        l` THEN
      UNDISCH_TAC `ALL (\it:(int#int)list#(int#int)list#(int#int)list.
                  ~(SND (SND it) = [])) l` THEN
      UNDISCH_TAC `ALL (\it:(int#int)list#(int#int)list#(int#int)list.
                  valid_row (SND (SND it))) l` THEN
      REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[]];
    ALL_TAC] THEN
  OUTER_LET_TAC THEN
  MP_TAC(ISPECL [`l:((int#int)list#(int#int)list#(int#int)list)list`;
    `j:int`] KERNEL_BEST_FOLD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `best:(int#int)option` (cases "option")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
    (X_CHOOSE_THEN `px:int#int` SUBST_ALL_TAC)) THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[]) THEN
    UNDISCH_TAC `ALL (\it:(int#int)list#(int#int)list#(int#int)list.
                  row_entry (SND (SND it)) j = &0) l` THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN DISCH_THEN(MP_TAC o SPEC
      `it0:(int#int)list#(int#int)list#(int#int)list`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `px:int#int` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `p:int` (X_CHOOSE_THEN `x0:int`
    SUBST_ALL_TAC)) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`p:int`; `x0:int`]) THEN
  REWRITE_TAC[] THEN STRIP_TAC THEN
  CONV_TAC(ONCE_DEPTH_CONV CONSTRUCTOR_MATCH_CONV) THEN
  OUTER_LET_TAC THEN OUTER_LET_TAC THEN OUTER_LET_TAC THEN
  OUTER_LET_TAC THEN
  SUBGOAL_THEN `x0 = abs a` (fun th ->
    FIRST_X_ASSUM(K ALL_TAC o check (fun th' -> is_eq(concl th') &&
      lhs(concl th') = `x0:int`)) THEN SUBST_ALL_TAC th) THENL
   [UNDISCH_TAC `x0 = abs (row_entry (SND (SND (list_nth
      (l:((int#int)list#(int#int)list#(int#int)list)list) p))) j)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(a = &0)` ASSUME_TAC THENL
   [UNDISCH_TAC `~(abs a = &0)` THEN REWRITE_TAC[INT_ABS_ZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rows:((int#int)list)list`;
    `{i | &0 <= i /\ i < list_length (rows:((int#int)list)list)}`;
    `l:((int#int)list#(int#int)list#(int#int)list)list`;
    `S:(((int#int)list#(int#int)list#(int#int)list)#int)list`;
    `APPEND (MAP (\it:(int#int)list#(int#int)list#(int#int)list.
       FST it,FST (SND it)) zero) kernel`;
    `j:int`; `p:int`; `ua:(int#int)list`; `wa:(int#int)list`;
    `ra:(int#int)list`; `a:int`;
    `others':((int#int)list#(int#int)list#(int#int)list)list`;
    `wa':(int#int)list`] KERNEL_STEP_GOOD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  SUBGOAL_THEN `LENGTH
    (l:((int#int)list#(int#int)list#(int#int)list)list) <= n`
    ASSUME_TAC THENL
   [UNDISCH_TAC `LENGTH (FILTER
     (\it:(int#int)list#(int#int)list#(int#int)list. ~(SND (SND
     it) = [])) items)
                   <= n` THEN
    UNDISCH_TAC `FILTER (\it:(int#int)list#(int#int)list#(int#int)list.
      ~(SND (SND it) = []))
                   items = l` THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!it:(int#int)list#(int#int)list#(int#int)list. MEM it
    items /\ ~(SND (SND it) = []) ==>
                  MEM it l` ASSUME_TAC THENL
   [UNDISCH_TAC `FILTER (\it:(int#int)list#(int#int)list#(int#int)list.
     ~(SND (SND it) = []))
                   items = l` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[MEM_FILTER] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!it:(int#int)list#(int#int)list#(int#int)list. MEM it l
    ==> MEM it items` ASSUME_TAC THENL
   [UNDISCH_TAC `FILTER (\it:(int#int)list#(int#int)list#(int#int)list.
     ~(SND (SND it) = []))
                   items = l` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[MEM_FILTER] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `MEM (it0:(int#int)list#(int#int)list#(int#int)list)
    items` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      concl th = `!it:(int#int)list#(int#int)list#(int#int)list. MEM it
        l ==> MEM it items`)) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs a <= &m` ASSUME_TAC THENL
   [FIRST_X_ASSUM(DISJ_CASES_THEN MP_TAC o check (fun th ->
      is_disj(concl th) && free_in `m:num` (concl th))) THENL
     [REWRITE_TAC[GSYM ALL_MEM] THEN
      DISCH_THEN(MP_TAC o SPEC
        `it0:(int#int)list#(int#int)list#(int#int)list`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      UNDISCH_TAC `~(row_entry (SND (SND
        (it0:(int#int)list#(int#int)list#(int#int)list))) j = &0)` THEN
      ASM_REWRITE_TAC[row_entry];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `j1:int` (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `it1:(int#int)list#(int#int)list#(int#int)list`
        STRIP_ASSUME_TAC))) THEN
    SUBGOAL_THEN `~(SND (SND
      (it1:(int#int)list#(int#int)list#(int#int)list)) = [])`
      ASSUME_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `~(row_entry (SND (SND
        (it1:(int#int)list#(int#int)list#(int#int)list))) j1 = &0)` THEN
      ASM_REWRITE_TAC[row_entry];
      ALL_TAC] THEN
    SUBGOAL_THEN `MEM (it1:(int#int)list#(int#int)list#(int#int)list) l`
      ASSUME_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        concl th = `!it:(int#int)list#(int#int)list#(int#int)list. MEM
          it items /\ ~(SND (SND it) = []) ==>
                      MEM it l`)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `valid_row (SND (SND
      (it0:(int#int)list#(int#int)list#(int#int)list))) /\
                  valid_row (SND (SND
                    (it1:(int#int)list#(int#int)list#(int#int)list)))`
                    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `ALL (\it:(int#int)list#(int#int)list#(int#int)list.
       valid_row (SND (SND it))) l` THEN
      REWRITE_TAC[GSYM ALL_MEM] THEN DISCH_TAC THEN CONJ_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `j1:int = j` SUBST_ALL_TAC THENL
     [MATCH_MP_TAC(INT_ARITH `j1:int <= j /\ j <= j1 ==> j1 = j`) THEN
      CONJ_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o SPECL
         [`it0:(int#int)list#(int#int)list#(int#int)list`;
          `(j:int,
            row_entry (SND (SND
            (it0:(int#int)list#(int#int)list#(int#int)list))) j)`] o
          check (fun th -> free_in `j1:int` (concl th) &&
                           is_forall(concl th))) THEN
        REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
        CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        MATCH_MP_TAC ROW_ENTRY_MEM THEN
        CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        FIRST_X_ASSUM(MP_TAC o SPECL
          [`it1:(int#int)list#(int#int)list#(int#int)list`;
          `(j1:int,
            row_entry (SND (SND
            (it1:(int#int)list#(int#int)list#(int#int)list))) j1)`] o
          check (fun th ->
          concl th = `!it e. MEM it l
            /\
            MEM e (SND (SND
            (it:(int#int)list#(int#int)list#(int#int)list)))
                             ==> j <= FST e`)) THEN
        REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
        CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        MATCH_MP_TAC ROW_ENTRY_MEM THEN
        CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    MATCH_MP_TAC INT_LE_TRANS THEN
    EXISTS_TAC `abs (row_entry (SND (SND
      (it1:(int#int)list#(int#int)list#(int#int)list))) j)` THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `abs a`)) (concl th) &&
      can (find_term ((=)
        `MEM:(int#int)list#(int#int)list#(int#int)list->((int#int)list#
          (int#int)list#(int#int)list)list->bool`))
        (concl th) &&
      can (find_term ((=)
        `l:((int#int)list#(int#int)list#(int#int)list)list`))
        (concl th))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\(u:(int#int)list,w:(int#int)list,r:(int#int)list).
                   ~(row_entry r j = &0)) =
                (\it. ~(row_entry (SND (SND it)) j = &0))`
  (fun th -> REWRITE_TAC[th] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM]; ALL_TAC] THEN
  COND_CASES_TAC THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN
     `it2:(int#int)list#(int#int)list#(int#int)list` STRIP_ASSUME_TAC o
      REWRITE_RULE[GSYM EX_MEM] o check (fun th -> is_comb(concl th) &&
      can (find_term ((=)
        `EX:((int#int)list#(int#int)list#(int#int)list->bool)->((int#
          int)list#(int#int)list#(int#int)list)list->bool`))
        (concl th) && not(is_neg(concl th)) && not(is_imp(concl
          th)))) THEN
    MP_TAC(ISPECL [`row_entry (SND (SND
      (it2:(int#int)list#(int#int)list#(int#int)list))) j`; `m:num`]
      ABS_LT_NUM_PRED) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC INT_LTE_TRANS THEN EXISTS_TAC `abs a` THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        concl th = `!it:(int#int)list#(int#int)list#(int#int)list.
          MEM it others'
          ==> abs (row_entry (SND (SND it)) j) < abs a`)) THEN
      FIRST_ASSUM ACCEPT_TAC;
      STRIP_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `m - 1` o check (fun th ->
      is_forall(concl th) && free_in `m:num` (concl th))) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`CONS (ua,wa',
      ra) (others':((int#int)list#(int#int)list#(int#int)list)list)`;
      `APPEND (MAP (\it:(int#int)list#(int#int)list#(int#int)list. FST
        it,FST (SND it)) zero) kernel`;
      `S:(((int#int)list#(int#int)list#(int#int)list)#int)list`]) THEN
    ANTS_TAC THENL
     [ALL_TAC;
      EXPAND_TAC "Qk" THEN CONV_TAC(ONCE_DEPTH_CONV BETA_CONV) THEN
      SIMP_TAC[]] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC LE_TRANS THEN
      EXISTS_TAC `LENGTH (CONS (ua,wa',
        ra)
        (others':((int#int)list#(int#int)list#(int#int)list)list))` THEN
      REWRITE_TAC[FILTER_LENGTH_LE; LENGTH] THEN
      UNDISCH_TAC `LENGTH
        (others':((int#int)list#(int#int)list#(int#int)list)list) + 1 =
        LENGTH (l:((int#int)list#(int#int)list#(int#int)list)list)`
      THEN
        UNDISCH_TAC `LENGTH
        (l:((int#int)list#(int#int)list#(int#int)list)list) <= n` THEN
        ARITH_TAC;
      DISJ2_TAC THEN EXISTS_TAC `j:int` THEN ASM_REWRITE_TAC[] THEN
      EXISTS_TAC `it2:(int#int)list#(int#int)list#(int#int)list` THEN
        ASM_REWRITE_TAC[MEM]];
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      is_neg(lhand(concl th)))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
    MP_TAC(ISPEC
      `others':((int#int)list#(int#int)list#(int#int)list)list`
      KERNEL_COLUMN_BOUND) THEN
    ANTS_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th -> can (find_term ((=)
        `APPEND
          (others':((int#int)list#(int#int)list#(int#int)list)list) (MAP
          FST (CONS ((ua,wa',ra),j)
          (S:(((int#int)list#(int#int)list#(int#int)list)#int)list)))`))
            (concl th) &&
        not (is_conj(concl th)) && can (find_term ((=) `valid_row`))
        (concl th))) THEN
      REWRITE_TAC[ALL_APPEND] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
      MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] ALL_IMP) THEN SIMP_TAC[];
      DISCH_THEN(X_CHOOSE_TAC `m':num`)] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `LENGTH
      (others':((int#int)list#(int#int)list#(int#int)list)list)` o
      check (fun th -> is_forall(concl th) &&
        (try rand(lhand(snd(dest_forall(concl th)))) = `n:num`
         with Failure _ -> false))) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `LENGTH
       (others':((int#int)list#(int#int)list#(int#int)list)list) + 1 =
       LENGTH (l:((int#int)list#(int#int)list#(int#int)list)list)`
      THEN
        UNDISCH_TAC `LENGTH
        (l:((int#int)list#(int#int)list#(int#int)list)list) <= n` THEN
        ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`m':num`;
      `others':((int#int)list#(int#int)list#(int#int)list)list`;
      `APPEND (MAP (\it:(int#int)list#(int#int)list#(int#int)list. FST
        it,FST (SND it)) zero) kernel`;
      `CONS ((ua,wa',ra),
        j)
        (S:(((int#int)list#(int#int)list#(int#int)list)#int)list)`])
        THEN
    ANTS_TAC THENL
     [ALL_TAC;
      EXPAND_TAC "Qk" THEN CONV_TAC(ONCE_DEPTH_CONV BETA_CONV) THEN
      SIMP_TAC[]] THEN
    ASM_REWRITE_TAC[FILTER_LENGTH_LE]]);;

(* if (I, S, K) is good, kernel_reduce I K has the properties (a) to
   (c); by well-founded induction on (the number of items with a
   nonempty row, the least absolute value of an entry in the smallest
   column) *)
let KERNEL_REDUCE_GOOD = prove
 (`forall rows P items kernel S.
       ALL valid_row rows /\
       P = {i | &0 <= i /\ i < list_length rows} /\
       ALL
       (\it.
            rows_over P [FST it; FST (SND it)] /\
            valid_row (SND (SND it)) /\
            row_frag (SND (SND it)) = rows_map rows (row_frag (FST it)))
       (APPEND items (MAP FST S)) /\
       ALL
       (\p.
            rows_over P [FST p; SND p] /\
            rows_map rows (row_frag (FST p)) = frag_0)
       kernel /\
       ALL (\p. frag_dot (SND p) (FST p) = &1)
       (MAP (\p. row_frag (FST p),row_frag (SND p))
       (APPEND
        (MAP (\it. FST it,FST (SND it)) (APPEND items (MAP FST S)))
       kernel)) /\
       PAIRWISE
       (\p q.
            frag_dot (SND p) (FST q) = &0 /\
            frag_dot (SND q) (FST p) = &0)
       (MAP (\p. row_frag (FST p),row_frag (SND p))
       (APPEND
        (MAP (\it. FST it,FST (SND it)) (APPEND items (MAP FST S)))
       kernel)) /\
       (forall x.
            x IN group_carrier (free_abelian_group P)
            ==> x =
                ITLIST frag_add
                (MAP (\p. frag_cmul (frag_dot (SND p) x) (FST p))
                (MAP (\p. row_frag (FST p),row_frag (SND p))
                (APPEND
                 (MAP (\it. FST it,FST (SND it))
                 (APPEND items (MAP FST S)))
                kernel)))
                frag_0) /\
       (forall i.
            i < LENGTH S
            ==> ~(row_entry (SND (SND (FST (EL i S)))) (SND (EL i S)) =
                  &0) /\
                ALL
                (\it. ALL (\e. SND (EL i S) < FST e) (SND (SND it)))
                items /\
                (forall k.
                     k < i
                     ==> ALL (\e. SND (EL i S) < FST e)
                         (SND (SND (FST (EL k S))))))
       ==> rows_over P (MAP FST (kernel_reduce items kernel)) /\
           rows_over P (MAP SND (kernel_reduce items kernel)) /\
           ALL (\p. rows_map rows (row_frag (FST p)) = frag_0)
           (kernel_reduce items kernel) /\
           ALL (\p. frag_dot (SND p) (FST p) = &1)
           (MAP (\p. row_frag (FST p),row_frag (SND p))
           (kernel_reduce items kernel)) /\
           PAIRWISE
           (\p q.
                frag_dot (SND p) (FST q) = &0 /\
                frag_dot (SND q) (FST p) = &0)
           (MAP (\p. row_frag (FST p),row_frag (SND p))
           (kernel_reduce items kernel)) /\
           (forall x.
                x IN group_carrier (free_abelian_group P) /\
                rows_map rows x = frag_0
                ==> x =
                    ITLIST frag_add
                    (MAP (\p. frag_cmul (frag_dot (SND p) x) (FST p))
                    (MAP (\p. row_frag (FST p),row_frag (SND p))
                    (kernel_reduce items kernel)))
                    frag_0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_eq(concl th) &&
    lhs(concl th) = `P:int->bool`)) THEN
  MP_TAC(ISPEC `items:((int#int)list#(int#int)list#(int#int)list)list`
    KERNEL_COLUMN_BOUND) THEN
  ANTS_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> can (find_term ((=)
      `APPEND (items:((int#int)list#(int#int)list#(int#int)list)list)
        (MAP FST
        (S:(((int#int)list#(int#int)list#(int#int)list)#int)list))`))
      (concl th) && can (find_term ((=) `valid_row`)) (concl th) &&
      not(is_forall(concl th)))) THEN
    REWRITE_TAC[ALL_APPEND] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] ALL_IMP) THEN SIMP_TAC[];
    DISCH_THEN(X_CHOOSE_TAC `m:num`)] THEN
  MP_TAC(SPECL [`rows:((int#int)list)list`;
    `{i | &0 <= i /\ i < list_length (rows:((int#int)list)list)}`;
    `LENGTH (FILTER (\it:(int#int)list#(int#int)list#(int#int)list.
      ~(SND (SND it) = [])) items)`;
    `m:num`; `items:((int#int)list#(int#int)list#(int#int)list)list`;
    `kernel:((int#int)list#(int#int)list)list`;
    `S:(((int#int)list#(int#int)list#(int#int)list)#int)list`]
      KERNEL_REDUCE_INDUCT) THEN
  ASM_REWRITE_TAC[LE_REFL]);;

(* Lemma "kernel_with_coordinates": the z of the kernel with
   coordinates are a basis of the kernel of x -> x A, and the w give the
   coordinates with respect to it (that the z extend to a basis of Z^p,
   as the OCaml comment says, is not stated: nothing uses it) *)
let KERNEL_WITH_COORDINATES = prove
 (`!rows kernel P k.
     ALL valid_row rows /\
     kernel = kernel_with_coordinates rows /\
     P = {i | &0 <= i /\ i < list_length rows} /\
     k = list_length kernel
     ==> rows_over P (MAP FST kernel) /\
         rows_over P (MAP SND kernel) /\
         (!a. &0 <= a /\ a < k
              ==> rows_map rows (row_frag (FST (list_nth kernel a))) =
                  frag_0) /\
         (!a b. &0 <= a /\ a < k /\ &0 <= b /\ b < k
                ==> frag_dot (row_frag (SND (list_nth kernel a)))
                      (row_frag (FST (list_nth kernel b))) =
                    if a = b then &1 else &0) /\
         (!x. x IN group_carrier (free_abelian_group P) /\
              rows_map rows x = frag_0
              ==> x = rows_map (MAP FST kernel)
                        (column_transform k
                           (\a. SND (list_nth kernel a)) x))`,
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  MAP_EVERY (fun v -> FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = v)))
   [`k:int`; `kernel:((int#int)list#(int#int)list)list`;
    `P:int->bool`] THEN
  MP_TAC(SPECL [`rows:((int#int)list)list`;
    `{i | &0 <= i /\ i < list_length (rows:((int#int)list)list)}`]
    KERNEL_INITIAL_GOOD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`rows:((int#int)list)list`;
    `{i | &0 <= i /\ i < list_length (rows:((int#int)list)list)}`;
    `list_mapi (\i r. unit_vector i,unit_vector i,r)
       (rows:((int#int)list)list)`;
    `[]:((int#int)list#(int#int)list)list`;
    `[]:(((int#int)list#(int#int)list#(int#int)list)#int)list`]
      KERNEL_REDUCE_GOOD) THEN
  ASM_REWRITE_TAC[GSYM kernel_with_coordinates] THEN
  ABBREV_TAC `K = kernel_with_coordinates rows` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN TRY(
    REWRITE_TAC[GSYM INT_OF_NUM_EXISTS; list_length; INT_OF_NUM_LT;
      IMP_CONJ; LEFT_IMP_EXISTS_THM; RIGHT_FORALL_IMP_THM] THEN
    NO_TAC) THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_EXISTS; list_length; INT_OF_NUM_LT;
      IMP_CONJ; LEFT_IMP_EXISTS_THM; RIGHT_FORALL_IMP_THM] THEN
    REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
    REWRITE_TAC[LIST_NTH_OF_NUM] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> can (find_term ((=)
      `rows_map rows (row_frag (FST (p:(int#int)list#(int#int)list)))`))
      (concl th))) THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC MEM_EL THEN
    RULE_ASSUM_TAC(REWRITE_RULE[INT_OF_NUM_LT]) THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[GSYM INT_OF_NUM_EXISTS; list_length; INT_OF_NUM_LT;
      IMP_CONJ; LEFT_IMP_EXISTS_THM; RIGHT_FORALL_IMP_THM] THEN
    REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
    REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
    REWRITE_TAC[LIST_NTH_OF_NUM; INT_OF_NUM_EQ] THEN
    MP_TAC(ISPEC `MAP (\p:(int#int)list#(int#int)list.
      row_frag (FST p),row_frag (SND p)) K` DUAL_POSITIONS) THEN
    ASM_REWRITE_TAC[LENGTH_MAP] THEN
    DISCH_THEN(MP_TAC o SPECL [`n:num`; `n':num`]) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[INT_OF_NUM_LT]) THEN
    ASM_SIMP_TAC[EL_MAP];
    GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[ROWS_MAP_COLUMN_TRANSFORM] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Lemma "diagonalize_with_columns".                                         *)
(* ------------------------------------------------------------------------- *)

(* row spaces are monotone in the set of rows *)
let ROW_SPACE_MONO = prove
 (`!A B. (!r. MEM r A ==> MEM r B) ==> row_space A SUBSET row_space B`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[row_space] THEN
  MATCH_MP_TAC SUBGROUP_GENERATED_MONO THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_MESON_TAC[]);;

(* two lists with the same members have the same row space *)
let ROW_SPACE_MEM_EQ = prove
 (`!A B. (!r. MEM r A <=> MEM r B) ==> row_space A = row_space B`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[row_space] THEN
  ASM_REWRITE_TAC[]);;

(* appending the same rows keeps an equality of row spaces *)
let ROW_SPACE_APPEND_EQ = prove
 (`!A A' U. row_space A = row_space A'
            ==> row_space (APPEND A U) = row_space (APPEND A' U)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ROW_SPACE_EQ THEN
  REWRITE_TAC[MEM_APPEND] THEN CONJ_TAC THEN X_GEN_TAC `r:(int#int)list`
  THEN STRIP_TAC THEN ASM_SIMP_TAC[ROW_SPACE_CLOSURE; MEM_APPEND] THENL
   [MP_TAC(ISPECL [`A:((int#int)list)list`;
      `APPEND A (U:((int#int)list)list)`] ROW_SPACE_MONO);
    MP_TAC(ISPECL [`A':((int#int)list)list`;
      `APPEND A' (U:((int#int)list)list)`] ROW_SPACE_MONO)] THEN
  REWRITE_TAC[MEM_APPEND; SUBSET] THEN
  (ANTS_TAC THENL [MESON_TAC[]; DISCH_THEN MATCH_MP_TAC]) THEN
  ASM_MESON_TAC[ROW_SPACE_CLOSURE]);;

(* rows over J are rows over every superset of J *)
let ROWS_OVER_MONO = prove
 (`!J J' rows. J SUBSET J' /\ rows_over J rows ==> rows_over J' rows`,
  REWRITE_TAC[rows_over; GSYM ALL_MEM; SUBSET] THEN MESON_TAC[]);;

(* a column operation x -> x + x_j v (v_j = 0) maps the row space of
   rows onto that of the images of the rows (inside the proof of
   COLUMN_OPERATION) *)
let ROW_SPACE_COLUMN_IMAGE = prove
 (`!J rows rows' j v.
     j IN J /\ v IN group_carrier (free_abelian_group J) /\
     dest_frag v j = &0 /\ rows_over J rows /\ rows_over J rows' /\
     LENGTH rows' = LENGTH rows /\
     (!i. i < LENGTH rows
          ==> row_frag (EL i rows') =
              frag_add (row_frag (EL i rows))
                (frag_cmul (dest_frag (row_frag (EL i rows)) j) v))
     ==> IMAGE (\x. frag_add x (frag_cmul (dest_frag x j) v))
           (row_space rows) =
         row_space rows'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `sigma = \(x:int frag). frag_add x
    (frag_cmul (dest_frag x j) v)` THEN
  SUBGOAL_THEN `group_isomorphism (free_abelian_group J,
    free_abelian_group J) (sigma:int frag->int frag)` ASSUME_TAC THENL
   [EXPAND_TAC "sigma" THEN MATCH_MP_TAC COLUMN_MAP_ISOMORPHISM THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`J:int->bool`; `rows:((int#int)list)list`]
    ROW_SPACE_OVER) THEN
  MP_TAC(ISPECL [`J:int->bool`; `rows':((int#int)list)list`]
    ROW_SPACE_OVER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`free_abelian_group (J:int->bool)`;
    `free_abelian_group (J:int->bool)`; `sigma:int frag->int frag`;
    `{row_frag r | MEM r (rows:((int#int)list)list)}`]
    SUBGROUP_GENERATED_BY_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_MESON_TAC[GROUP_ISOMORPHISM_IMP_HOMOMORPHISM];
      REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC ROW_FRAG_OVER THEN
      RULE_ASSUM_TAC(REWRITE_RULE[rows_over; GSYM ALL_MEM]) THEN
      REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[]];
    DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
    AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM; MEM_EXISTS_EL] THEN
    EXPAND_TAC "sigma" THEN ASM_MESON_TAC[]]);;

(* the column of an updated association list *)
let TRANSFORM_COLUMN_UPDATE = prove
 (`!t k v i.
     transform_column (CONS (k,v) (list_remove_assoc k t)) i =
     if i = k then v else transform_column t i`,
  SUBGOAL_THEN `!t k i. ~(i = k)
     ==> list_assoc_opt i (list_remove_assoc k t) =
         list_assoc_opt i (t:(int#(int#int)list)list)`
  ASSUME_TAC THENL
   [LIST_INDUCT_TAC THEN REWRITE_TAC[list_remove_assoc; list_assoc_opt]
    THEN REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[list_assoc_opt] THEN ASM_MESON_TAC[];
    REPEAT GEN_TAC THEN
      REWRITE_TAC[transform_column; list_assoc_opt] THEN
    ASM_CASES_TAC `i:int = k` THEN ASM_SIMP_TAC[] THEN
    CONV_TAC(TOP_DEPTH_CONV CONSTRUCTOR_MATCH_CONV) THEN
      REWRITE_TAC[]]);;

(* looking up a key in a list with one pair appended *)
let LIST_ASSOC_OPT_SNOC = prove
 (`!l (a:A) (h:A#B).
     list_assoc_opt a (APPEND l [h]) =
     if list_assoc_opt a l = NONE then list_assoc_opt a [h]
     else list_assoc_opt a l`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[APPEND; list_assoc_opt] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[option_DISTINCT; list_assoc_opt]);;

(* the starting columns of column_reduce: unit vectors below k, and the
   empty row elsewhere *)
let TRANSFORM_COLUMN_INIT = prove
 (`!k j. &0 <= k
         ==> transform_column (list_init k (\j. j,unit_vector j)) j =
             if &0 <= j /\ j < k then unit_vector j else []`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` SUBST1_TAC o
    REWRITE_RULE[GSYM INT_OF_NUM_EXISTS]) THEN
  REWRITE_TAC[list_init; INT_ARITH `~(&n:int < &0)`; NUM_OF_INT_OF_NUM;
    transform_column] THEN
  SUBGOAL_THEN `list_assoc_opt j (list_init_num n (\j. j,unit_vector j))
    = if &0 <= j /\ j < &n then SOME (unit_vector j) else NONE`
  SUBST1_TAC THENL
   [SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THEN
    ASM_REWRITE_TAC[list_init_num; list_assoc_opt; LIST_ASSOC_OPT_SNOC]
    THENL [COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN
    ASM_CASES_TAC `&0 <= j /\ j < &n:int` THEN
    ASM_REWRITE_TAC[option_DISTINCT] THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_CASES_TAC `j:int = &n` THEN ASM_REWRITE_TAC[] THEN
    REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    COND_CASES_TAC THEN
    CONV_TAC(TOP_DEPTH_CONV CONSTRUCTOR_MATCH_CONV) THEN
      REWRITE_TAC[]]);;

(* the starting columns are the unit vectors; Theta is the identity on
   F_Q, and the starting triple is good *)
let COLUMN_INITIAL_GOOD = prove
 (`!k Q rows.
     &0 <= k /\ Q = {j | &0 <= j /\ j < k} /\ rows_over Q rows
     ==> (!j. j IN Q
              ==> rows_over Q [transform_column
                    (list_init k (\j. j,unit_vector j)) j]) /\
         group_isomorphism (free_abelian_group Q,free_abelian_group Q)
           (column_transform k (transform_column
              (list_init k (\j. j,unit_vector j)))) /\
         IMAGE (column_transform k (transform_column
                  (list_init k (\j. j,unit_vector j))))
           (row_space rows) =
         row_space (APPEND rows (MAP (\(j,a). [j,a])
                      ([]:(int#int)list)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  SUBGOAL_THEN `transform_column (list_init k (\j. j,unit_vector j)) =
    (\j. if &0 <= j /\ j < k then unit_vector j else [])` SUBST1_TAC
  THENL [ASM_SIMP_TAC[FUN_EQ_THM; TRANSFORM_COLUMN_INIT]; ALL_TAC] THEN
  SIMP_TAC[IN_ELIM_THM] THEN
  REWRITE_TAC[MAP; APPEND_NIL] THEN CONJ_TAC THENL
   [REWRITE_TAC[rows_over; ALL; DOT_PRODUCT; unit_vector; IN_ELIM_THM]
    THEN REWRITE_TAC[GSYM unit_vector; DOT_PRODUCT];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN group_carrier (free_abelian_group
      {j | &0 <= j /\ j < k})
    ==> column_transform k (\j. if &0 <= j /\ j < k then unit_vector j
                                else []) x = x`
  ASSUME_TAC THENL
   [REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET; frag_support]
    THEN REPEAT STRIP_TAC THEN REWRITE_TAC[FRAG_EQ; FUN_EQ_THM] THEN
    X_GEN_TAC `i:int` THEN ASM_SIMP_TAC[COLUMN_TRANSFORM_COEFF] THEN
    COND_CASES_TAC THEN
      ASM_REWRITE_TAC[DOT_PRODUCT; FRAG_DOT_CLAUSES] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_ISOMORPHISM_EQ THEN
    EXISTS_TAC `\x:int frag. x` THEN
    ASM_SIMP_TAC[GROUP_ISOMORPHISM_ID];
    REWRITE_TAC[EXTENSION; IN_IMAGE] THEN X_GEN_TAC `y:int frag` THEN
    MP_TAC(ISPECL [`{j | &0 <= j /\ j < k}`; `rows:((int#int)list)list`]
      ROW_SPACE_SUBSET) THEN
    ASM_REWRITE_TAC[SUBSET] THEN DISCH_TAC THEN EQ_TAC THENL
     [STRIP_TAC THEN ASM_SIMP_TAC[];
      DISCH_TAC THEN EXISTS_TAC `y:int frag` THEN ASM_SIMP_TAC[]]]);;

(* a valid row plus a multiple of a valid row, both over J, is a valid
   row over J *)
let ADD_SCALED_ROWS_OVER = prove
 (`!J a c b. rows_over J [a] /\ rows_over J [b]
             ==> rows_over J [add_scaled_row a c b] /\
                 row_frag (add_scaled_row a c b) =
                 frag_add (row_frag a) (frag_cmul c (row_frag b))`,
  REWRITE_TAC[rows_over; ALL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ADD_SCALED_ROW] THEN
    MATCH_MP_TAC ROW_COLUMNS_SUPPORT THEN
  ASM_SIMP_TAC[ADD_SCALED_ROW] THEN
  MP_TAC(ISPECL [`J:int->bool`; `a:(int#int)list`] ROW_FRAG_OVER) THEN
  MP_TAC(ISPECL [`J:int->bool`; `b:(int#int)list`] ROW_FRAG_OVER) THEN
  ASM_REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN
  MP_TAC(ISPECL [`row_frag a`; `frag_cmul c (row_frag b)`]
    FRAG_SUPPORT_ADD) THEN
  MP_TAC(ISPECL [`c:int`; `row_frag b`] FRAG_SUPPORT_CMUL) THEN
  SET_TAC[]);;

(* reduce_modulo 0 is the identity *)
let REDUCE_MODULO_ZERO = prove
 (`!a. reduce_modulo (&0) a = a`,
  REWRITE_TAC[reduce_modulo]);;

(* add_scaled_row_modulo 0 is add_scaled_row; by induction on the two
   rows, as the recursion goes *)
let ADD_SCALED_ROW_MODULO_ZERO = prove
 (`!a c b. add_scaled_row_modulo (&0) a c b = add_scaled_row a c b`,
  LIST_INDUCT_TAC THEN X_GEN_TAC `c:int` THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[add_scaled_row; add_scaled_row_modulo] THEN
  TRY(MP_TAC(ISPEC `h:int#int` PAIR_SURJECTIVE) THEN
      DISCH_THEN(X_CHOOSE_THEN `i:int` (X_CHOOSE_THEN `x:int`
        SUBST_ALL_TAC))) THEN
  TRY(MP_TAC(ISPEC `h':int#int` PAIR_SURJECTIVE) THEN
      DISCH_THEN(X_CHOOSE_THEN `j:int` (X_CHOOSE_THEN `y:int`
        SUBST_ALL_TAC))) THEN
  ASM_REWRITE_TAC[add_scaled_row; add_scaled_row_modulo;
    add_scaled_modulo; add_int; multiply_int; INT_ADD_LID]);;

(* one step of the fold of column_reduce that builds t': the column kk
   becomes t_kk - q t_j (if kk <> j and q <> 0), and Theta changes by
   (x . t_j) (-q) e_kk *)
let TRANSFORM_COLUMN_STEP = prove
 (`!k Q j a kk c t.
     &0 <= k /\ Q = {j | &0 <= j /\ j < k} /\ j IN Q /\ kk IN Q /\
     (!i. i IN Q ==> rows_over Q [transform_column t i])
     ==> (!i. i IN Q
              ==> rows_over Q [transform_column
                    (if kk = j then t
                     else
                       let q = reduce_modulo (&0)
                                 (negate_int (quotient_int c a)) in
                       if q = &0 then t
                       else CONS (kk,add_scaled_row_modulo (&0)
                              (transform_column t kk) q
                               (transform_column t j))
                           (list_remove_assoc kk t)) i]) /\
         transform_column
           (if kk = j then t
            else
              let q = reduce_modulo (&0)
                        (negate_int (quotient_int c a)) in
              if q = &0 then t
              else CONS (kk,add_scaled_row_modulo (&0)
                     (transform_column t kk) q (transform_column t j))
                  (list_remove_assoc kk t)) j =
         transform_column t j /\
         !x. column_transform k (transform_column
               (if kk = j then t
                else
                  let q = reduce_modulo (&0)
                            (negate_int (quotient_int c a)) in
                  if q = &0 then t
                  else CONS (kk,add_scaled_row_modulo (&0)
                         (transform_column t kk) q
                          (transform_column t j))
                      (list_remove_assoc kk t))) x =
             frag_add (column_transform k (transform_column t) x)
               (frag_cmul (frag_dot x (row_frag (transform_column t j)))
                  (frag_cmul (if kk = j then &0
                              else --(quotient_int c a))
                     (frag_of kk)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_eq(concl th) &&
    lhs(concl th) = `Q:int->bool`)) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  REWRITE_TAC[REDUCE_MODULO_ZERO; ADD_SCALED_ROW_MODULO_ZERO;
    negate_int;
    INT_NEG_EQ_0] THEN
  ASM_CASES_TAC `kk:int = j` THENL
   [ASM_REWRITE_TAC[FRAG_MODULE `frag_cmul (&0) (x:int frag) = frag_0`;
      FRAG_MODULE `frag_cmul c (frag_0:int frag) = frag_0`;
      FRAG_MODULE `frag_add (x:int frag) frag_0 = x`]; ALL_TAC] THEN
  ASM_CASES_TAC `quotient_int c a = &0` THENL
   [ASM_REWRITE_TAC[INT_NEG_0; FRAG_MODULE `frag_cmul (&0) (x:int
     frag) = frag_0`;
      FRAG_MODULE `frag_cmul c (frag_0:int frag) = frag_0`;
      FRAG_MODULE `frag_add (x:int frag) frag_0 = x`]; ALL_TAC] THEN
  ASM_REWRITE_TAC[TRANSFORM_COLUMN_UPDATE; negate_int] THEN
  MP_TAC(ISPECL [`{j | &0 <= j /\ j < k}`; `transform_column t kk`;
    `--(quotient_int c a)`; `transform_column t j`]
    ADD_SCALED_ROWS_OVER) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
  CONJ_TAC THENL
   [GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `x:int frag` THEN
  REWRITE_TAC[FRAG_EQ; FUN_EQ_THM; DEST_FRAG_ADD; DEST_FRAG_CMUL;
    DEST_FRAG_OF] THEN
  X_GEN_TAC `i:int` THEN ASM_SIMP_TAC[COLUMN_TRANSFORM_COEFF] THEN
  ASM_CASES_TAC `i:int = kk` THEN ASM_REWRITE_TAC[] THENL
   [UNDISCH_TAC `kk IN {j | &0 <= j /\ j < k}` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[FRAG_DOT_CLAUSES; TRANSFORM_COLUMN_UPDATE] THEN
    INT_ARITH_TAC;
    ASM_REWRITE_TAC[TRANSFORM_COLUMN_UPDATE] THEN
    COND_CASES_TAC THEN INT_ARITH_TAC]);;

(* the fold of column_reduce that builds t': the columns i of the
   pivot row other than j become t_i - q_i t_j; Theta changes by
   (x . t_j) v, with v the vector of the -q_i; by induction on the
   pivot row *)
let TRANSFORM_COLUMN_FOLD = prove
 (`forall k Q j a P t.
       &0 <= k /\
       Q = {j | &0 <= j /\ j < k} /\
       j IN Q /\
       (forall i. i IN Q ==> rows_over Q [transform_column t i]) /\
       ALL (\e. FST e IN Q) P
       ==> (forall i.
                i IN Q
                ==> rows_over Q
                    [transform_column
                     (list_fold_left
                      (\t (k,c).
                           if k = j
                           then t
                           else let q = reduce_modulo (&0)
                                    (negate_int (quotient_int c a)) in
                                if q = &0 then t
                                else CONS (k,add_scaled_row_modulo (&0)
                                       (transform_column t k) q
                                        (transform_column t j))
                                     (list_remove_assoc k t))
                      t
                     P)
                     i]) /\
           transform_column
           (list_fold_left
            (\t (k,c).
                 if k = j
                 then t
                 else let q = reduce_modulo (&0)
                          (negate_int (quotient_int c a)) in
                      if q = &0 then t
                      else CONS (k,add_scaled_row_modulo (&0)
                             (transform_column t k) q
                              (transform_column t j))
                           (list_remove_assoc k t))
            t
           P)
           j =
           transform_column t j /\
           (forall x.
                column_transform k
                (transform_column
                (list_fold_left
                 (\t (k,c).
                      if k = j
                      then t
                      else let q = reduce_modulo (&0)
                               (negate_int (quotient_int c a)) in
                           if q = &0 then t
                           else CONS (k,add_scaled_row_modulo (&0)
                                  (transform_column t k) q
                                   (transform_column t j))
                                (list_remove_assoc k t))
                 t
                P))
                x =
                frag_add (column_transform k (transform_column t) x)
                (frag_cmul
                 (frag_dot x (row_frag (transform_column t j)))
                (row_frag
                (MAP
                 (\(k,c). k,(if k = j then &0 else --quotient_int c a))
                P))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_eq(concl th) &&
    lhs(concl th) = `Q:int->bool`)) THEN
  UNDISCH_TAC `!i. i IN {j | &0 <= j /\ j < k}
    ==> rows_over {j | &0 <= j /\ j < k} [transform_column t i]` THEN
  UNDISCH_TAC `ALL (\e:int#int. FST e IN {j | &0 <= j /\ j < k}) P` THEN
  SPEC_TAC(`t:(int#(int#int)list)list`,`t:(int#(int#int)list)list`) THEN
  SPEC_TAC(`P:(int#int)list`,`P:(int#int)list`) THEN
  LIST_INDUCT_TAC THENL
   [SIMP_TAC[list_fold_left; MAP; row_frag;
      FRAG_MODULE `frag_cmul c (frag_0:int frag) = frag_0`;
      FRAG_MODULE `frag_add (x:int frag) frag_0 = x`];
    ALL_TAC] THEN
  MP_TAC(ISPEC `h:int#int` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `kk:int` (X_CHOOSE_THEN `c:int`
    SUBST1_TAC)) THEN
  REWRITE_TAC[ALL; list_fold_left; MAP] THEN
  CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
  REWRITE_TAC[FST; SND; row_frag] THEN
  X_GEN_TAC `t:(int#(int#int)list)list` THEN
  DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN DISCH_TAC THEN
  MP_TAC(SPECL [`k:int`; `{j | &0 <= j /\ j < k}`; `j:int`; `a:int`;
    `kk:int`; `c:int`; `t:(int#(int#int)list)list`]
    TRANSFORM_COLUMN_STEP) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `t1 = if kk = j then t:(int#(int#int)list)list
    else let q = reduce_modulo (&0)
             (negate_int (quotient_int c a)) in
         if q = &0 then t
         else CONS (kk,add_scaled_row_modulo (&0)
                (transform_column t kk) q (transform_column t j))
                (list_remove_assoc kk t)` THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t1:(int#(int#int)list)list` o
    check (fun th -> is_forall(concl th) &&
      fst(dest_var(fst(dest_forall(concl th)))) = "t")) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  GEN_TAC THEN CONV_TAC FRAG_MODULE);;

(* the rows [j, a] of the pivots (j, a) are rows over J, and have no
   entry in a column that is not the column of a pivot *)
let PIVOT_ROWS = prove
 (`!J pivots.
     ALL (\(j,a). j IN J /\ ~(a = &0)) pivots
     ==> rows_over J (MAP (\(j,a). [j,a]) pivots) /\
         !r i. MEM r (MAP (\(j,a). [j,a]) pivots) /\
               ALL (\p:int#int. ~(FST p = i)) pivots
               ==> dest_frag (row_frag r) i = &0`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
    REWRITE_TAC[ALL; MAP; MEM; rows_over]
  THEN MP_TAC(ISPEC `h:int#int` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `j:int` (X_CHOOSE_THEN `a:int`
    SUBST1_TAC)) THEN
  CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
  REWRITE_TAC[GSYM rows_over] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[VALID_ROW_CONS; ALL; valid_row; MAP] THEN
  REWRITE_TAC[STRICTLY_SORTED_BY_CLAUSES] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM SUBST1_TAC THEN
  REWRITE_TAC[row_frag; DEST_FRAG_ADD; DEST_FRAG_CMUL; DEST_FRAG_OF;
    DEST_FRAG_0] THEN
  ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

(* a column operation x -> x + x_j v that changes only the head row:
   the image of the row space is the row space with the image of the
   head (from ROW_SPACE_COLUMN_IMAGE) *)
let COLUMN_IMAGE_HEAD = prove
 (`!J L r r' j v.
     j IN J /\ v IN group_carrier (free_abelian_group J) /\
     dest_frag v j = &0 /\ rows_over J (CONS r L) /\ rows_over J [r'] /\
     row_frag r' =
     frag_add (row_frag r) (frag_cmul (dest_frag (row_frag r) j) v) /\
     (!s. MEM s L ==> dest_frag (row_frag s) j = &0)
     ==> IMAGE (\x. frag_add x (frag_cmul (dest_frag x j) v))
           (row_space (CONS r L)) =
         row_space (CONS r' L)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ROW_SPACE_COLUMN_IMAGE THEN
  EXISTS_TAC `J:int->bool` THEN
  UNDISCH_TAC `rows_over J [r']` THEN
  UNDISCH_TAC `rows_over J (CONS r L)` THEN
  REWRITE_TAC[rows_over; ALL] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[LENGTH] THEN
  UNDISCH_TAC `i < LENGTH (CONS (r:(int#int)list) L)` THEN
  SPEC_TAC(`i:num`,`i:num`) THEN
  INDUCT_TAC THEN ASM_REWRITE_TAC[EL; HD; TL; LENGTH; LT_SUC] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `EL i (L:((int#int)list)list)` o
    check (fun th -> is_forall(concl th) && is_imp(snd(dest_forall
      (concl th))) && is_eq(rand(snd(dest_forall(concl th)))))) THEN
  ASM_SIMP_TAC[MEM_EL] THEN DISCH_THEN SUBST1_TAC THEN
  CONV_TAC FRAG_MODULE);;

(* the induction of Lemma "columns": column_reduce from a good triple
   ends with a result whose triple without rows is good *)
let COLUMN_REDUCE_GOOD = prove
 (`!k Q rows pivots t.
     &0 <= k /\ Q = {j | &0 <= j /\ j < k} /\
     (!j. j IN Q ==> rows_over Q [transform_column t j]) /\
     group_isomorphism (free_abelian_group Q,free_abelian_group Q)
       (column_transform k (transform_column t)) /\
     ALL (\(j,a). j IN Q /\ ~(a = &0)) pivots /\
     PAIRWISE (\x y. ~(FST x = FST y)) pivots /\
     rows_over (Q DIFF {FST p | MEM p pivots}) rows
     ==> ?pf tf.
           column_reduce (&0) rows pivots t = REVERSE pf,tf /\
           (!j. j IN Q ==> rows_over Q [transform_column tf j]) /\
           group_isomorphism (free_abelian_group Q,free_abelian_group Q)
             (column_transform k (transform_column tf)) /\
           ALL (\(j,a). j IN Q /\ ~(a = &0)) pf /\
           PAIRWISE (\x y. ~(FST x = FST y)) pf /\
           !M0. IMAGE (column_transform k (transform_column t))
                  (row_space M0) =
                row_space (APPEND rows (MAP (\(j,a). [j,a]) pivots))
                ==> IMAGE (column_transform k (transform_column tf))
                      (row_space M0) =
                    row_space (MAP (\(j,a). [j,a]) pf)`,
  GEN_TAC THEN GEN_TAC THEN
  ASM_CASES_TAC `Q = {j | &0 <= j /\ j < k}` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(K ALL_TAC) THEN
  ASM_CASES_TAC `&0 <= k` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!n m rows pivots t.
     (!j. j IN {j | &0 <= j /\ j < k} ==> rows_over {j | &0 <= j
       /\ j < k} [transform_column (t:(int#(int#int)list)list) j]) /\
     group_isomorphism (free_abelian_group {j | &0 <= j /\ j < k},
       free_abelian_group {j | &0 <= j /\ j < k})
       (column_transform k (transform_column
         (t:(int#(int#int)list)list))) /\
     ALL (\(j,a). j IN {j | &0 <= j /\ j < k}
       /\ ~(a = &0)) (pivots:(int#int)list) /\
     PAIRWISE (\x y. ~(FST x = FST y)) (pivots:(int#int)list) /\
     rows_over ({j | &0 <= j
       /\ j < k} DIFF {FST p | MEM p (pivots:(int#int)list)})
       (rows:((int#int)list)list) /\
     LENGTH (FILTER (\r:(int#int)list. ~(r = [])) rows) <= n /\
     (ALL (\r. r = []) rows \/
      ?r k b. MEM r rows /\ MEM (k,b) r /\ abs b <= &m)
     ==> ?pf tf.
           column_reduce (&0) (rows:((int#int)list)list)
             (pivots:(int#int)list) (t:(int#(int#int)list)list) =
             REVERSE pf,tf /\
           (!j. j IN {j | &0 <= j /\ j < k} ==> rows_over {j | &0 <= j
             /\ j < k} [transform_column tf j]) /\
           group_isomorphism (free_abelian_group {j | &0 <= j /\ j < k},
             free_abelian_group {j | &0 <= j /\ j < k})
             (column_transform k (transform_column tf)) /\
           ALL (\(j,a). j IN {j | &0 <= j /\ j < k} /\ ~(a = &0)) pf /\
           PAIRWISE (\x y. ~(FST x = FST y)) pf /\
           !M0. IMAGE (column_transform k (transform_column
             (t:(int#(int#int)list)list)))
                  (row_space M0) =
                row_space (APPEND (rows:((int#int)list)list) (MAP (\(j,
                  a). [j,a]) (pivots:(int#int)list)))
                ==> IMAGE (column_transform k (transform_column tf))
                      (row_space M0) =
                    row_space (MAP (\(j,a). [j,a]) pf)`
  ASSUME_TAC THENL
   [ALL_TAC;
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`LENGTH (FILTER (\r:(int#int)list. ~(r = [])) rows)`] THEN
    ASM_REWRITE_TAC[LE_REFL; ROWS_ENTRY_BOUND]] THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  ABBREV_TAC `J = {j | &0 <= j
    /\ j < k} DIFF {FST p | MEM p (pivots:(int#int)list)}` THEN
  SUBGOAL_THEN `FINITE (J:int->bool) /\ J SUBSET {j | &0 <= j
    /\ j < k} /\
    !i. i IN J <=> i IN {j | &0 <= j /\ j < k}
      /\ ALL (\p:int#int. ~(FST p = i)) pivots`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "J" THEN SIMP_TAC[FINITE_DIFF; FINITE_INT_SEG] THEN
    REWRITE_TAC[SUBSET; IN_DIFF; IN_ELIM_THM; GSYM ALL_MEM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[column_reduce] THEN LET_TAC THEN
  MP_TAC(ISPECL [`J:int->bool`; `rows:((int#int)list)list`]
    ROWS_FILTER_NONEMPTY) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN `!U. row_space (APPEND rows U) =
                    row_space (APPEND rows' U)` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC ROW_SPACE_APPEND_EQ THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!r:(int#int)list. MEM r rows' <=> MEM r rows
    /\ ~(r = [])`
  ASSUME_TAC THENL
   [EXPAND_TAC "rows'" THEN REWRITE_TAC[MEM_FILTER] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH (rows':((int#int)list)list) <= n`
    ASSUME_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPEC `rows':((int#int)list)list` SMALLEST_ENTRY) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `rows_over J (rows':((int#int)list)list)` THEN
    REWRITE_TAC[rows_over; GSYM ALL_MEM] THEN MESON_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)] THEN
  ASM_CASES_TAC `smallest_entry (rows':((int#int)list)list) =
    NONE` THENL
   [ASM_REWRITE_TAC[] THEN
    MAP_EVERY EXISTS_TAC [`pivots:(int#int)list`;
      `t:(int#(int#int)list)list`] THEN
    SUBGOAL_THEN `rows':((int#int)list)list = []` ASSUME_TAC THENL
     [SUBGOAL_THEN `ALL (\r:(int#int)list. r = []) rows'` MP_TAC THENL
       [REWRITE_TAC[GSYM(ASSUME `smallest_entry
          (rows':((int#int)list)list) = NONE
          <=> ALL (\r:(int#int)list. r = []) rows'`)] THEN
        FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      UNDISCH_TAC `!r:(int#int)list. MEM r rows' <=> MEM r rows /\
        ~(r = [])` THEN
      STRUCT_CASES_TAC(ISPEC `rows':((int#int)list)list`
        list_CASES) THEN
      REWRITE_TAC[ALL; MEM] THEN MESON_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[APPEND];
    ALL_TAC] THEN
  SUBGOAL_THEN `?v len p j a. smallest_entry
    (rows':((int#int)list)list) =
                 SOME (v,len,p,j,a)` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `smallest_entry (rows':((int#int)list)list)`
      (cases "option")) THEN
    UNDISCH_TAC `~(smallest_entry (rows':((int#int)list)list) = NONE)`
    THEN REWRITE_TAC[EXISTS_PAIR_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  LET_TAC THEN LET_TAC THEN LET_TAC THEN
  MP_TAC(ISPECL [`J:int->bool`; `rows':((int#int)list)list`; `v:int`;
    `len:int`; `p:int`; `j:int`; `a:int`; `pivot_row:(int#int)list`;
    `others':((int#int)list)list`] ELIMINATION_STEP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `abs a <= &m` ASSUME_TAC THENL
   [FIRST_X_ASSUM(DISJ_CASES_THEN MP_TAC o check
     (is_disj o concl)) THENL
     [REWRITE_TAC[GSYM ALL_MEM] THEN DISCH_THEN(fun th ->
        UNDISCH_TAC `~(smallest_entry (rows':((int#int)list)list) =
          NONE)` THEN
        ASM_REWRITE_TAC[GSYM ALL_MEM] THEN MP_TAC th) THEN
      MESON_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `r:(int#int)list` (X_CHOOSE_THEN `kk:int`
        (X_CHOOSE_THEN `b:int` STRIP_ASSUME_TAC))) THEN
      MATCH_MP_TAC INT_LE_TRANS THEN EXISTS_TAC `abs b:int` THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`r:(int#int)list`; `kk:int`;
        `b:int`] o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `abs a:int`)) (concl th) &&
        can (find_term ((=) `rows':((int#int)list)list`)) (concl th)))
      THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `MEM (kk:int,b:int) []` THEN REWRITE_TAC[MEM]];
    ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH (FILTER (\r:(int#int)list. ~(r = []))
                  (CONS pivot_row others')) <= n` ASSUME_TAC THENL
   [MATCH_MP_TAC LE_TRANS THEN
    EXISTS_TAC `LENGTH (CONS (pivot_row:(int#int)list) others')` THEN
    REWRITE_TAC[FILTER_LENGTH_LE; LENGTH] THEN
      UNDISCH_TAC `LENGTH (others':((int#int)list)list) + 1 =
        LENGTH (rows':((int#int)list)list)` THEN
      UNDISCH_TAC `LENGTH (rows':((int#int)list)list) <= n` THEN
      ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!U. row_space (APPEND (CONS pivot_row others') U) =
                    row_space (APPEND rows' U)` ASSUME_TAC THENL
   [GEN_TAC THEN
    MATCH_MP_TAC ROW_SPACE_APPEND_EQ THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  COND_CASES_TAC THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `r0:(int#int)list` STRIP_ASSUME_TAC o
      REWRITE_RULE[GSYM EX_MEM]) THEN
    SUBGOAL_THEN `valid_row r0` ASSUME_TAC THENL
     [UNDISCH_TAC `rows_over J (CONS pivot_row others')` THEN
      REWRITE_TAC[rows_over; GSYM ALL_MEM; MEM] THEN
      DISCH_THEN(MP_TAC o SPEC `r0:(int#int)list`) THEN
      ANTS_TAC THENL [DISJ2_TAC THEN
        FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`row_entry r0 j`; `m:num`] ABS_LT_NUM_PRED) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC INT_LTE_TRANS THEN EXISTS_TAC `abs a:int` THEN
      CONJ_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC];
      STRIP_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `m - 1`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`CONS (pivot_row:(int#int)list) others'`;
      `pivots:(int#int)list`; `t:(int#(int#int)list)list`]) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [DISJ2_TAC THEN MAP_EVERY EXISTS_TAC
       [`r0:(int#int)list`; `j:int`; `row_entry r0 j`] THEN
      ASM_SIMP_TAC[MEM; ROW_ENTRY_MEM];
      MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
      MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  LET_TAC THEN LET_TAC THEN
  SUBGOAL_THEN `(j:int) IN {j | &0 <= j /\ j < k} /\
    ALL (\e:int#int. FST e IN {j | &0 <= j /\ j < k}) pivot_row /\
    rows_over {j | &0 <= j /\ j < k} (CONS pivot_row others')`
      STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `c /\ (c ==> b) /\ a ==> a /\ b /\ c`) THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC ROWS_OVER_MONO THEN EXISTS_TAC `J:int->bool` THEN
      ASM_REWRITE_TAC[];
      SIMP_TAC[rows_over; ALL];
      UNDISCH_TAC `J SUBSET {j | &0 <= j /\ j < k}` THEN
        REWRITE_TAC[SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:int`; `{j | &0 <= j /\ j < k}`; `j:int`; `a:int`;
    `pivot_row:(int#int)list`; `t:(int#(int#int)list)list`]
    TRANSFORM_COLUMN_FOLD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`{j | &0 <= j /\ j < k}`; `j:int`; `a:int`;
    `pivot_row:(int#int)list`]
    REDUCED_ROW_FRAG) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `vv = row_frag (MAP (\(k,c). k, if k = j then &0
                                   else --(quotient_int c a))
                                     pivot_row)` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`J:int->bool`; `pivot_row:(int#int)list`;
    `others':((int#int)list)list`; `j:int`; `a:int`;
    `reduced_row:(int#int)list`] REDUCED_ROW_STEP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ABBREV_TAC `sigma = \y:int frag. frag_add y (frag_cmul
    (dest_frag y j) vv)` THEN
  SUBGOAL_THEN `column_transform k (transform_column t') =
    sigma o column_transform k (transform_column t)` ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM] THEN X_GEN_TAC `x:int frag` THEN
    EXPAND_TAC "sigma" THEN
    FIRST_X_ASSUM(fun th -> if is_forall(concl th) &&
      fst(dest_var(fst(dest_forall(concl th)))) = "x" &&
      free_in `t':(int#(int#int)list)list` (concl th)
      then REWRITE_TAC[th] else failwith "") THEN
    MP_TAC(ISPECL [`k:int`; `transform_column t`; `x:int frag`; `j:int`]
      COLUMN_TRANSFORM_COEFF) THEN
    UNDISCH_TAC `(j:int) IN {j | &0 <= j /\ j < k}` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN(fun th -> REWRITE_TAC[th])
    THEN UNDISCH_TAC `&0 <= k` THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN SUBST1_TAC THEN REFL_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `group_isomorphism (free_abelian_group {j |
    &0 <= j /\ j < k},
    free_abelian_group {j | &0 <= j /\ j < k}) (column_transform k
      (transform_column t'))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_ISOMORPHISM_COMPOSE THEN
    EXISTS_TAC `free_abelian_group {j | &0 <= j /\ j < k}` THEN
      ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "sigma" THEN MATCH_MP_TAC COLUMN_MAP_ISOMORPHISM THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "vv" THEN
    MATCH_MP_TAC ROW_FRAG_OVER THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`{j | &0 <= j /\ j < k}`; `pivots:(int#int)list`]
    PIVOT_ROWS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `U = MAP (\(j,a). [j:int,a:int]) pivots` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ALL (\p:int#int. ~(FST p = j)) pivots` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `j:int` o check (fun th ->
      is_forall(concl th) && is_iff(snd(dest_forall(concl th))))) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!s. MEM s (APPEND others' U)
    ==> dest_frag (row_frag s) j
    = &0` ASSUME_TAC THENL
   [X_GEN_TAC `s:(int#int)list` THEN REWRITE_TAC[MEM_APPEND] THEN
    STRIP_TAC THENL
     [SUBGOAL_THEN `valid_row s /\ row_entry s j = &0` STRIP_ASSUME_TAC
      THENL
       [UNDISCH_TAC `~EX (\r. ~(row_entry r j = &0)) others'` THEN
        UNDISCH_TAC `rows_over J (CONS pivot_row others')` THEN
        REWRITE_TAC[NOT_EX; rows_over; ALL; GSYM ALL_MEM] THEN
        DISCH_THEN(MP_TAC o SPEC `s:(int#int)list` o CONJUNCT2) THEN
        DISCH_THEN(fun th -> DISCH_THEN(MP_TAC o SPEC `s:(int#int)list`)
          THEN MP_TAC th) THEN
        ASM_REWRITE_TAC[] THEN SIMP_TAC[];
        MP_TAC(SPECL [`s:(int#int)list`; `j:int`] ROW_ENTRY) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        REFL_TAC];
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th)
        && can (find_term ((=) `i:int`)) (concl th) &&
        can (find_term ((=) `U:((int#int)list)list`)) (concl th))) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `dest_frag (row_frag pivot_row) j = a` ASSUME_TAC THENL
   [MP_TAC(SPECL [`pivot_row:(int#int)list`; `j:int`; `a:int`]
      ROW_ENTRY_MEM_EQ) THEN
    UNDISCH_TAC `rows_over {j | &0 <= j
      /\ j < k} (CONS pivot_row others')` THEN
    SIMP_TAC[rows_over; ALL; GSYM ROW_ENTRY] THEN
    DISCH_TAC THEN DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!M0. IMAGE (column_transform k (transform_column t))
      (row_space M0) = row_space (APPEND rows' U)
    ==> IMAGE (column_transform k (transform_column t'))
      (row_space M0) =
        row_space (APPEND (CONS reduced_row others') U)`
          ASSUME_TAC THENL
   [X_GEN_TAC `M0:((int#int)list)list` THEN DISCH_TAC THEN
    REWRITE_TAC[ASSUME `column_transform k (transform_column t') =
      sigma o column_transform k (transform_column t)`] THEN
    REWRITE_TAC[IMAGE_o] THEN
    FIRST_X_ASSUM(fun th -> if is_eq(concl th) &&
      free_in `M0:((int#int)list)list` (concl th)
      then REWRITE_TAC[th] else failwith "") THEN
    REWRITE_TAC[GSYM(ASSUME `!U. row_space (APPEND (CONS pivot_row
      others') U) = row_space (APPEND rows' U)`); APPEND] THEN
    EXPAND_TAC "sigma" THEN MATCH_MP_TAC COLUMN_IMAGE_HEAD THEN
    EXISTS_TAC `{j | &0 <= j /\ j < k}` THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THENL
     [EXPAND_TAC "vv" THEN MATCH_MP_TAC ROW_FRAG_OVER THEN
      FIRST_ASSUM ACCEPT_TAC;
      UNDISCH_TAC `rows_over {j | &0 <= j
        /\ j < k} (CONS pivot_row others')` THEN
      UNDISCH_TAC `rows_over {j | &0 <= j /\ j < k} U` THEN
      REWRITE_TAC[rows_over; ALL; ALL_APPEND] THEN SIMP_TAC[];
      MATCH_MP_TAC ROWS_OVER_MONO THEN EXISTS_TAC `J:int->bool` THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `rows_over J (CONS reduced_row others')` THEN
      SIMP_TAC[rows_over; ALL]];
    ALL_TAC] THEN
  COND_CASES_TAC THENL
   [SUBGOAL_THEN `reduced_row:(int#int)list = [j,a]` SUBST_ALL_TAC THENL
     [UNDISCH_TAC `LENGTH (reduced_row:(int#int)list) = 1` THEN
      UNDISCH_TAC `MEM (j,a) (reduced_row:(int#int)list)` THEN
      STRUCT_CASES_TAC(ISPEC `reduced_row:(int#int)list`
        list_CASES) THEN
      REWRITE_TAC[MEM; LENGTH; ARITH_RULE `SUC n = 1 <=> n = 0`;
        LENGTH_EQ_NIL] THEN
      DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
      FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[MEM]) THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `rows_over (J DELETE j) others'` ASSUME_TAC THENL
     [MATCH_MP_TAC ROWS_OVER_DELETE THEN
      UNDISCH_TAC `~EX (\r. ~(row_entry r j = &0)) others'` THEN
      UNDISCH_TAC `rows_over J (CONS pivot_row others')` THEN
      SIMP_TAC[rows_over; ALL; NOT_EX];
      ALL_TAC] THEN
    MP_TAC(ISPEC `others':((int#int)list)list` ROWS_ENTRY_BOUND) THEN
    DISCH_THEN(X_CHOOSE_TAC `m':num`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `LENGTH (others':((int#int)list)list)` o
      check (fun th -> is_forall(concl th) &&
             type_of(fst(dest_forall(concl th))) = `:num` &&
             fst(dest_var(fst(dest_forall(concl th)))) = "m")) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `LENGTH (others':((int#int)list)list) + 1 =
        LENGTH (rows':((int#int)list)list)` THEN
      UNDISCH_TAC `LENGTH (rows':((int#int)list)list) <= n` THEN
      ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`m':num`; `others':((int#int)list)list`;
      `CONS (j:int,a:int) pivots`; `t':(int#(int#int)list)list`]) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[ALL; PAIRWISE; FILTER_LENGTH_LE] THEN
      CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [UNDISCH_TAC `ALL (\p:int#int. ~(FST p = j)) pivots` THEN
        MATCH_MP_TAC MONO_ALL THEN MESON_TAC[];
        SUBGOAL_THEN `{j | &0 <= j /\ j < k} DIFF {FST p | MEM p (CONS
          (j:int,a:int) pivots)}
          = J DELETE j` SUBST1_TAC THENL
         [EXPAND_TAC "J" THEN
          REWRITE_TAC[EXTENSION; IN_DIFF; IN_DELETE;
            IN_ELIM_THM; MEM] THEN
          MESON_TAC[FST];
          FIRST_ASSUM ACCEPT_TAC]];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
    MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
    STRIP_TAC THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    X_GEN_TAC `M0:((int#int)list)list` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
      free_in `tf:(int#(int#int)list)list` (concl th))) THEN
    REWRITE_TAC[MAP] THEN CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
    REWRITE_TAC[ASSUME `MAP (\(j,a). [j:int,a:int]) pivots = U`] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `row_space (APPEND (CONS [j:int,a:int] others') U)` THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC ROW_SPACE_MEM_EQ THEN
        REWRITE_TAC[MEM_APPEND; MEM] THEN
      MESON_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`reduced_row:(int#int)list`; `j:int`; `a:int`]
    VALID_ROW_OTHER_ENTRY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `rows_over J (CONS reduced_row others')` THEN
    SIMP_TAC[rows_over; ALL];
    DISCH_THEN(X_CHOOSE_THEN `kk:int` (X_CHOOSE_THEN `c:int`
      STRIP_ASSUME_TAC))] THEN
  MP_TAC(ISPECL [`c:int`; `m:num`] ABS_LT_NUM_PRED) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC INT_LTE_TRANS THEN EXISTS_TAC `abs a:int` THEN
    ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    EXISTS_TAC `kk:int` THEN ASM_REWRITE_TAC[];
    STRIP_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `m - 1`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`CONS (reduced_row:(int#int)list) others'`;
    `pivots:(int#int)list`; `t':(int#(int#int)list)list`]) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC LE_TRANS THEN
      EXISTS_TAC `LENGTH (CONS (reduced_row:(int#int)list)
        others')` THEN
      REWRITE_TAC[FILTER_LENGTH_LE; LENGTH] THEN
      UNDISCH_TAC `LENGTH (others':((int#int)list)list) + 1 =
        LENGTH (rows':((int#int)list)list)` THEN
      UNDISCH_TAC `LENGTH (rows':((int#int)list)list) <= n` THEN
      ARITH_TAC;
      DISJ2_TAC THEN MAP_EVERY EXISTS_TAC
       [`reduced_row:(int#int)list`; `kk:int`; `c:int`] THEN
      ASM_REWRITE_TAC[MEM]];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
  MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  X_GEN_TAC `M0:((int#int)list)list` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
    free_in `tf:(int#(int#int)list)list` (concl th))) THEN
  REWRITE_TAC[GSYM(ASSUME `column_transform k (transform_column t') =
      sigma o column_transform k (transform_column t)`)] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* the column transformation is an automorphism that maps the row space
   onto the subgroup generated by the a e_j of the pivots (j, a) *)
let DIAGONALIZE_WITH_COLUMNS = prove
 (`!k rows pivots t Q.
     &0 <= k /\ Q = {j | &0 <= j /\ j < k} /\ rows_over Q rows /\
     diagonalize_with_columns (&0) (Mtrx k rows) = pivots,t
     ==> (!j. j IN Q ==> rows_over Q [t j]) /\
         group_isomorphism (free_abelian_group Q,free_abelian_group Q)
           (column_transform k t) /\
         ALL (\(j,a). j IN Q /\ ~(a = &0)) pivots /\
         PAIRWISE (\x y. ~(FST x = FST y)) pivots /\
         IMAGE (column_transform k t) (row_space rows) =
         row_space (MAP (\(j,a). [j,a]) pivots)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:int`; `Q:int->bool`; `rows:((int#int)list)list`]
    COLUMN_INITIAL_GOOD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:int`; `Q:int->bool`; `rows:((int#int)list)list`;
    `[]:(int#int)list`; `list_init k (\j. j,unit_vector j)`]
    COLUMN_REDUCE_GOOD) THEN
  SUBGOAL_THEN `(Q:int->bool) DIFF {FST p | MEM p
    ([]:(int#int)list)} = Q`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_DIFF; IN_ELIM_THM; MEM]; ALL_TAC] THEN
  ASM_REWRITE_TAC[ALL; PAIRWISE] THEN
  DISCH_THEN(X_CHOOSE_THEN `pf:(int#int)list` (X_CHOOSE_THEN
    `tf:(int#(int#int)list)list` STRIP_ASSUME_TAC)) THEN
  UNDISCH_TAC `diagonalize_with_columns (&0) (Mtrx k rows) =
    pivots,t` THEN
  ASM_REWRITE_TAC[diagonalize_with_columns; LET_DEF; LET_END_DEF] THEN
  CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
  REWRITE_TAC[PAIR_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN
  ASM_SIMP_TAC[LIST_PERMUTATION_REVERSE] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`\x:int#int y:int#int. ~(FST x = FST y)`;
      `REVERSE pf:(int#int)list`; `pf:(int#int)list`]
      LIST_PERMUTATION_PAIRWISE) THEN
    ASM_SIMP_TAC[LIST_PERMUTATION_REVERSE] THEN MESON_TAC[];
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC ROW_SPACE_MEM_EQ THEN
    REWRITE_TAC[MEM_MAP; MEM_REVERSE]]);;

(* ------------------------------------------------------------------------- *)
(* Lemma "The diagonalization modulo m".                                     *)
(* ------------------------------------------------------------------------- *)

(* the columns of t2 are congruent modulo md to those of t, entry by
   entry *)
let columns_congruent = new_definition
  `columns_congruent md (t:(int#(int#int)list)list) t2 <=>
     !j i. (dest_frag (row_frag (transform_column t2 j)) i ==
            dest_frag (row_frag (transform_column t j)) i) (mod md)`;;

(* the remainder of a nonnegative x by m > 0 is nonnegative and
   congruent to x modulo m *)
let REMAINDER_INT_NONNEG = prove
 (`!m x. &0 < m /\ &0 <= x
         ==> &0 <= remainder_int x m /\
             (remainder_int x m == x) (mod m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[remainder_int; INT_ARITH
    `&0 < m ==> ~(m = &0) /\ ~(m = -- &1)`] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[REMAINDER_INT_ABS; INT_ARITH `&0 < m ==> ~(m = &0)`]
    THEN MP_TAC(SPECL [`abs x:int`; `abs m:int`] INT_DIVISION) THEN
    ASM_SIMP_TAC[INT_ARITH `&0 < m ==> ~(abs m = &0)`];
    INTEGER_TAC]);;

(* halving a positive integer: b = 2 q + r with 0 <= q < b and r the
   remainder 0 or 1 *)
let QUOTIENT_INT_HALF = prove
 (`!b. &0 < b
       ==> &0 <= quotient_int b (&2) /\ quotient_int b (&2) < b /\
           b = &2 * quotient_int b (&2) + remainder_int b (&2) /\
           (remainder_int b (&2) = &0 \/ remainder_int b (&2) = &1)`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`b:int`; `&2:int`] QUOTIENT_REMAINDER_INT) THEN
  REWRITE_TAC[INT_ARITH `~(&2:int = &0)`; INT_ABS_NUM] THEN
  SPEC_TAC(`remainder_int b (&2)`,`r:int`) THEN
  SPEC_TAC(`quotient_int b (&2)`,`q:int`) THEN
  REPEAT GEN_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

(* the product modulo m by halving: nonnegative, and congruent to a b
   for b >= 0; by induction on b *)
let MULTIPLY_MODULO = prove
 (`!m a b. &0 < m /\ &0 <= a
           ==> &0 <= multiply_modulo m a b /\
               (&0 <= b ==> (multiply_modulo m a b == a * b) (mod m))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`b:int`,`b:int`) THEN
  MATCH_MP_TAC(REWRITE_RULE[WF_IND; MEASURE]
    (ISPEC `num_of_int` WF_MEASURE)) THEN
  X_GEN_TAC `b:int` THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[multiply_modulo] THEN
  COND_CASES_TAC THENL
   [REWRITE_TAC[INT_LE_REFL] THEN DISCH_TAC THEN
    SUBGOAL_THEN `b = &0` SUBST1_TAC THENL
     [ASM_ARITH_TAC; INTEGER_TAC];
    ALL_TAC] THEN
  MP_TAC(SPEC `b:int` QUOTIENT_INT_HALF) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SPEC_TAC(`remainder_int b (&2)`,`r:int`) THEN GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `quotient_int b (&2)`) THEN
  ANTS_TAC THENL [MATCH_MP_TAC NUM_OF_INT_LT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `h = multiply_modulo m a (quotient_int b (&2))` THEN
  ABBREV_TAC `q = quotient_int b (&2)` THEN STRIP_TAC THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF; add_int] THEN
  MP_TAC(SPECL [`m:int`; `h + h:int`] REMAINDER_INT_NONNEG) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `d = remainder_int (h + h) m` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  ASM_REWRITE_TAC[INT_ARITH `~(&1:int = &0)`] THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `(d == h + h) (mod m)` THEN
    UNDISCH_TAC `(h == a * q) (mod m)` THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  MP_TAC(SPECL [`m:int`; `d + a:int`] REMAINDER_INT_NONNEG) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  UNDISCH_TAC `(remainder_int (d + a) m == d + a) (mod m)` THEN
  UNDISCH_TAC `(d == h + h) (mod m)` THEN
  UNDISCH_TAC `(h == a * q) (mod m)` THEN CONV_TAC INTEGER_RULE);;

(* the entry x + c y modulo m, exactly for m = 0 *)
let ADD_SCALED_MODULO = prove
 (`!m x c y.
     &0 <= m /\ (&0 < m ==> &0 <= x /\ &0 <= c /\ &0 <= y)
     ==> (&0 < m ==> &0 <= add_scaled_modulo m x c y) /\
         (add_scaled_modulo m x c y == x + c * y) (mod m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[add_scaled_modulo; add_int; multiply_int] THEN
  ASM_CASES_TAC `m:int = &0` THEN
  ASM_REWRITE_TAC[INT_LT_REFL; INTEGER_RULE `(x:int == x) (mod m)`] THEN
  SUBGOAL_THEN `&0 < m` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`m:int`; `c:int`; `y:int`] MULTIPLY_MODULO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`m:int`; `x + multiply_modulo m c y`]
    REMAINDER_INT_NONNEG) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(multiply_modulo m c y == c * y) (mod m)` THEN
  UNDISCH_TAC `(remainder_int (x + multiply_modulo m c y) m ==
    x + multiply_modulo m c y) (mod m)` THEN
  CONV_TAC INTEGER_RULE);;

(* the coefficient at i of the vector of a row with a first entry
   (j,v) *)
let DEST_ROW_FRAG_CONS = prove
 (`!j v r i. dest_frag (row_frag (CONS (j,v) r)) i =
             (if i = j then v else &0) + dest_frag (row_frag r) i`,
  REWRITE_TAC[row_frag; DEST_FRAG_ADD; DEST_FRAG_CMUL;
    DEST_FRAG_OF] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN INT_ARITH_TAC);;

(* the row a + c b modulo m: a valid row, with nonnegative entries for
   m > 0 when a, b and c have them, whose vector is congruent to
   a + c b modulo m, and whose columns are among those of a and b; by
   induction on the two rows, as for add_scaled_row *)
let ADD_SCALED_ROW_MODULO = prove
 (`!m a c b.
     &0 <= m /\ valid_row a /\ valid_row b /\
     (&0 < m ==> &0 <= c /\ ALL (\e. &0 <= SND e) a /\
                 ALL (\e. &0 <= SND e) b)
     ==> valid_row (add_scaled_row_modulo m a c b) /\
         (&0 < m ==> ALL (\e. &0 <= SND e)
                       (add_scaled_row_modulo m a c b)) /\
         (!i. (dest_frag (row_frag (add_scaled_row_modulo m a c b)) i ==
               dest_frag (row_frag a) i + c * dest_frag (row_frag b) i)
              (mod m)) /\
         (!P. ALL (\e. P (FST e)) a /\ ALL (\e. P (FST e)) b
              ==> ALL (\e. P (FST e)) (add_scaled_row_modulo m a c b))`,
  let is_cong tm = can (term_match [] `(x:int == y) (mod m)`) tm in
  let LEAF_TAC =
    FIRST_ASSUM ACCEPT_TAC ORELSE ASM_ARITH_TAC ORELSE
    (MATCH_MP_TAC ALL_AFTER_TRANS THEN
     FIRST_ASSUM(fun th -> EXISTS_TAC(lhand(snd(dest_abs(
       rand(rator(concl th)))))) THEN
       CONJ_TAC THENL [ASM_ARITH_TAC; ACCEPT_TAC th])) in
  let ALL_BOUND_TAC (asl,w as g) =
    let p = rator(body(rand(rator w))) in
    (FIRST_ASSUM(fun th -> let v,_ = dest_forall(concl th) in
        if name_of v = "P" then MATCH_MP_TAC(ISPEC p th)
        else failwith "") THEN
     REWRITE_TAC[ALL; FST] THEN REPEAT CONJ_TAC THEN LEAF_TAC) g in
  let ANTS_SOLVE_TAC =
    ASM_REWRITE_TAC[VALID_ROW_CONS; ALL; INT_LE_REFL] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    DISCH_TAC THEN
    REPEAT(FIRST_X_ASSUM(fun th ->
      if is_imp(concl th) && lhand(concl th) = `&0 < m`
      then MP_TAC(MP th (ASSUME `&0 < m`)) else failwith "")) THEN
    REWRITE_TAC[ALL; SND] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[] in
  let SPLIT_COND_TAC (asl,w as g) =
    let c = find_term is_cond w in
    (ASM_CASES_TAC(lhand(rator c)) THEN ASM_REWRITE_TAC[]) g in
  let FINISH_TAC =
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[VALID_ROW_CONS] THEN REPEAT CONJ_TAC THEN
      (FIRST_ASSUM ACCEPT_TAC ORELSE ALL_BOUND_TAC);
      DISCH_TAC THEN
      REPEAT(FIRST_X_ASSUM(fun th ->
        if is_imp(concl th) && lhand(concl th) = `&0 < m`
        then MP_TAC(MP th (ASSUME `&0 < m`)) else failwith "")) THEN
      REWRITE_TAC[ALL; SND] THEN REPEAT STRIP_TAC THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `i0:int` THEN
      REPEAT(FIRST_X_ASSUM(fun th -> let c = concl th in
        if is_cong c then MP_TAC th
        else if is_forall c && is_cong (snd(dest_forall c))
        then MP_TAC(SPEC `i0:int` th) else failwith "")) THEN
      REWRITE_TAC[DEST_ROW_FRAG_CONS; row_frag; DEST_FRAG_0] THEN
      REPEAT SPLIT_COND_TAC THEN CONV_TAC INTEGER_RULE;
      X_GEN_TAC `P:int->bool` THEN REWRITE_TAC[ALL; FST] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o SPEC `P:int->bool` o
        check (fun th -> is_forall(concl th) &&
          name_of(fst(dest_forall(concl th))) = "P")) THEN
      ASM_REWRITE_TAC[ALL; FST]] in
  GEN_TAC THEN LIST_INDUCT_TAC THEN X_GEN_TAC `c:int` THEN
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[add_scaled_row_modulo; row_frag; DEST_FRAG_0; ALL;
      INT_MUL_RZERO; INT_ADD_RID; INTEGER_RULE `(x:int == x) (mod m)`]
    THEN SIMP_TAC[];
    MP_TAC(ISPEC `h:int#int` PAIR_SURJECTIVE) THEN
    DISCH_THEN(X_CHOOSE_THEN `j:int` (X_CHOOSE_THEN `y:int`
      SUBST_ALL_TAC)) THEN
    REWRITE_TAC[add_scaled_row_modulo; LET_DEF; LET_END_DEF] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[VALID_ROW_CONS]) THEN
    MP_TAC(SPECL [`m:int`; `&0:int`; `c:int`; `y:int`]
      ADD_SCALED_MODULO) THEN
    ANTS_TAC THENL [ANTS_SOLVE_TAC; ALL_TAC] THEN
    ABBREV_TAC `v = add_scaled_modulo m (&0) c y` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      is_conj(lhand(concl th)))) THEN
    ANTS_TAC THENL [ANTS_SOLVE_TAC; STRIP_TAC] THEN
    COND_CASES_TAC THEN FINISH_TAC;
    REWRITE_TAC[add_scaled_row_modulo; row_frag; DEST_FRAG_0; ALL;
      INT_MUL_RZERO; INT_ADD_RID; INTEGER_RULE `(x:int == x) (mod m)`]
    THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `h:int#int` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `i:int` (X_CHOOSE_THEN `x:int`
    SUBST_ALL_TAC)) THEN
  MP_TAC(ISPEC `h':int#int` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `j:int` (X_CHOOSE_THEN `y:int`
    SUBST_ALL_TAC)) THEN
  REWRITE_TAC[add_scaled_row_modulo; LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[VALID_ROW_CONS]) THEN
  ASM_CASES_TAC `i:int < j` THEN ASM_REWRITE_TAC[] THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`c:int`; `CONS (j:int,y:int) t'`] o
      check (is_forall o concl)) THEN
    ANTS_TAC THENL [ANTS_SOLVE_TAC; STRIP_TAC] THEN FINISH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `i:int > j` THEN ASM_REWRITE_TAC[] THENL
   [MP_TAC(SPECL [`m:int`; `&0:int`; `c:int`; `y:int`]
      ADD_SCALED_MODULO) THEN
    ANTS_TAC THENL [ANTS_SOLVE_TAC; ALL_TAC] THEN
    ABBREV_TAC `v = add_scaled_modulo m (&0) c y` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      is_conj(lhand(concl th)))) THEN
    ANTS_TAC THENL [ANTS_SOLVE_TAC; STRIP_TAC] THEN
    COND_CASES_TAC THEN FINISH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `i:int = j` SUBST_ALL_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`m:int`; `x:int`; `c:int`; `y:int`]
    ADD_SCALED_MODULO) THEN
  ANTS_TAC THENL [ANTS_SOLVE_TAC; ALL_TAC] THEN
  ABBREV_TAC `v = add_scaled_modulo m x c y` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`c:int`; `t':(int#int)list`] o
    check (is_forall o concl)) THEN
  ANTS_TAC THENL [ANTS_SOLVE_TAC; STRIP_TAC] THEN
  COND_CASES_TAC THEN FINISH_TAC);;

(* one step of the fold of column_reduce that builds t', modulo md and
   exactly: the column kk becomes t_kk + q t_j, with q = -(c quot a)
   reduced modulo md; the results are congruent modulo md if the
   arguments are, and the one modulo md keeps valid rows over Q with
   nonnegative entries for md > 0 *)
let TRANSFORM_COLUMN_STEP_MODULO = prove
 (`!Q j a kk c md t t2.
     &0 <= md /\ j IN Q /\ kk IN Q /\
     (!i. i IN Q ==> rows_over Q [transform_column t i]) /\
     (!i. i IN Q ==> rows_over Q [transform_column t2 i]) /\
     (&0 < md ==> !i. ALL (\e. &0 <= SND e) (transform_column t2 i)) /\
     columns_congruent md t t2
     ==> (!i. i IN Q
              ==> rows_over Q
                    [transform_column
                      (if kk = j then t2
                       else
                         let q = reduce_modulo md
                                   (negate_int (quotient_int c a)) in
                         if q = &0 then t2
                         else CONS (kk,add_scaled_row_modulo md
                                         (transform_column t2 kk) q
                                         (transform_column t2 j))
                                (list_remove_assoc kk t2)) i]) /\
         (&0 < md
          ==> !i. ALL (\e. &0 <= SND e)
                    (transform_column
                      (if kk = j then t2
                       else
                         let q = reduce_modulo md
                                   (negate_int (quotient_int c a)) in
                         if q = &0 then t2
                         else CONS (kk,add_scaled_row_modulo md
                                         (transform_column t2 kk) q
                                         (transform_column t2 j))
                                (list_remove_assoc kk t2)) i)) /\
         columns_congruent md
           (if kk = j then t
            else
              let q = reduce_modulo (&0)
                        (negate_int (quotient_int c a)) in
              if q = &0 then t
              else CONS (kk,add_scaled_row_modulo (&0)
                              (transform_column t kk) q
                              (transform_column t j))
                     (list_remove_assoc kk t))
           (if kk = j then t2
            else
              let q = reduce_modulo md
                        (negate_int (quotient_int c a)) in
              if q = &0 then t2
              else CONS (kk,add_scaled_row_modulo md
                              (transform_column t2 kk) q
                              (transform_column t2 j))
                     (list_remove_assoc kk t2))`,
  let is_cong tm = can (term_match [] `(x:int == y) (mod m)`) tm in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `kk:int = j` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF; REDUCE_MODULO_ZERO] THEN
  ABBREV_TAC `q = negate_int (quotient_int c a)` THEN
  ABBREV_TAC `q2 = reduce_modulo md q` THEN
  MP_TAC(SPECL [`md:int`; `q:int`] REDUCE_MODULO_CONG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < md ==> &0 <= q2` ASSUME_TAC THENL
   [EXPAND_TAC "q2" THEN DISCH_TAC THEN
    MP_TAC(SPECL [`md:int`; `q:int`; `&0:int`]
      REDUCE_MODULO_PROPERTIES) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY (fun (s,v) ->
    FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[rows_over; ALL] o
      C MP (ASSUME(mk_comb(mk_comb(`(IN):int->(int->bool)->bool`,v),
        `Q:int->bool`))) o SPEC v o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) s)) (concl th) &&
      is_imp(snd(dest_forall(concl th))))))
   [`t:(int#(int#int)list)list`,`kk:int`;
    `t:(int#(int#int)list)list`,`j:int`;
    `t2:(int#(int#int)list)list`,`kk:int`;
    `t2:(int#(int#int)list)list`,`j:int`] THEN
  MP_TAC(ISPECL [`&0:int`; `transform_column t kk`; `q:int`;
    `transform_column t j`] ADD_SCALED_ROW_MODULO) THEN
  ASM_REWRITE_TAC[INT_LE_REFL; INT_LT_REFL] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`md:int`; `transform_column t2 kk`; `q2:int`;
    `transform_column t2 j`] ADD_SCALED_ROW_MODULO) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o BETA_RULE o ISPEC `\x:int. x IN Q` o
    check (fun th -> is_forall(concl th) &&
      name_of(fst(dest_forall(concl th))) = "P")) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_CASES_TAC `q2:int = &0` THEN ASM_CASES_TAC `q:int = &0` THEN
  ASM_REWRITE_TAC[TRANSFORM_COLUMN_UPDATE] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  TRY(GEN_TAC THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[rows_over; ALL] THEN NO_TAC) THEN
  TRY(DISCH_TAC THEN GEN_TAC THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[] THEN NO_TAC) THEN
  UNDISCH_TAC `columns_congruent md t t2` THEN
  REWRITE_TAC[columns_congruent; TRANSFORM_COLUMN_UPDATE] THEN
  DISCH_TAC THEN MAP_EVERY X_GEN_TAC [`j':int`; `i':int`] THEN
  ASM_CASES_TAC `j':int = kk` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`kk:int`; `i':int`] o
    check (is_forall o concl)) THEN
  FIRST_ASSUM(MP_TAC o SPECL [`j:int`; `i':int`] o
    check (is_forall o concl)) THEN
  REPEAT(FIRST_X_ASSUM(fun th -> let c = concl th in
    if is_cong c then MP_TAC th
    else if is_forall c && is_cong (snd(dest_forall c))
    then MP_TAC(SPEC `i':int` th) else failwith "")) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)) &&
    rhs(concl th) = `&0:int`))) THEN
  CONV_TAC INTEGER_RULE);;

(* the fold of column_reduce that builds t', modulo md and exactly: the
   results are congruent modulo md if the arguments are, and the one
   modulo md keeps valid rows over Q with nonnegative entries for
   md > 0; by induction on the pivot row *)
let TRANSFORM_COLUMN_FOLD_MODULO = prove
 (`!k Q j a P md t t2.
     &0 <= k /\ Q = {j | &0 <= j /\ j < k} /\ &0 <= md /\ j IN Q /\
     (!i. i IN Q ==> rows_over Q [transform_column t i]) /\
     (!i. i IN Q ==> rows_over Q [transform_column t2 i]) /\
     (&0 < md ==> !i. ALL (\e. &0 <= SND e) (transform_column t2 i)) /\
     columns_congruent md t t2 /\ ALL (\e. FST e IN Q) P
     ==> (!i. i IN Q
              ==> rows_over Q
                    [transform_column
                      (list_fold_left
                        (\t (k,c).
                           if k = j then t
                           else
                             let q = reduce_modulo md
                                       (negate_int
                                         (quotient_int c a)) in
                             if q = &0 then t
                             else CONS (k,add_scaled_row_modulo md
                                            (transform_column t k) q
                                            (transform_column t j))
                                    (list_remove_assoc k t))
                        t2 P) i]) /\
         (&0 < md
          ==> !i. ALL (\e. &0 <= SND e)
                    (transform_column
                      (list_fold_left
                        (\t (k,c).
                           if k = j then t
                           else
                             let q = reduce_modulo md
                                       (negate_int
                                         (quotient_int c a)) in
                             if q = &0 then t
                             else CONS (k,add_scaled_row_modulo md
                                            (transform_column t k) q
                                            (transform_column t j))
                                    (list_remove_assoc k t))
                        t2 P) i)) /\
         columns_congruent md
           (list_fold_left
              (\t (k,c).
                 if k = j then t
                 else
                   let q = reduce_modulo (&0)
                             (negate_int (quotient_int c a)) in
                   if q = &0 then t
                   else CONS (k,add_scaled_row_modulo (&0)
                                  (transform_column t k) q
                                  (transform_column t j))
                          (list_remove_assoc k t))
              t P)
           (list_fold_left
              (\t (k,c).
                 if k = j then t
                 else
                   let q = reduce_modulo md
                             (negate_int (quotient_int c a)) in
                   if q = &0 then t
                   else CONS (k,add_scaled_row_modulo md
                                  (transform_column t k) q
                                  (transform_column t j))
                          (list_remove_assoc k t))
              t2 P)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `ALL (\e:int#int. FST e IN Q) P` THEN
  UNDISCH_TAC `columns_congruent md t t2` THEN
  UNDISCH_TAC `&0 < md
    ==> !i. ALL (\e:int#int. &0 <= SND e) (transform_column t2 i)` THEN
  UNDISCH_TAC `!i. i IN Q ==> rows_over Q [transform_column t2 i]` THEN
  UNDISCH_TAC `!i. i IN Q ==> rows_over Q [transform_column t i]` THEN
  SPEC_TAC(`t2:(int#(int#int)list)list`,`t2:(int#(int#int)list)list`)
  THEN
  SPEC_TAC(`t:(int#(int#int)list)list`,`t:(int#(int#int)list)list`) THEN
  SPEC_TAC(`P:(int#int)list`,`P:(int#int)list`) THEN
  LIST_INDUCT_TAC THENL [SIMP_TAC[list_fold_left]; ALL_TAC] THEN
  MP_TAC(ISPEC `h:int#int` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `kk:int` (X_CHOOSE_THEN `c:int`
    SUBST1_TAC)) THEN
  REWRITE_TAC[ALL; list_fold_left] THEN
  CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`t:(int#(int#int)list)list`;
    `t2:(int#(int#int)list)list`] THEN
  REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC o
    check (is_conj o concl)) THEN
  MP_TAC(SPECL [`k:int`; `Q:int->bool`; `j:int`; `a:int`;
    `kk:int`; `c:int`; `t:(int#(int#int)list)list`]
    TRANSFORM_COLUMN_STEP) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  MP_TAC(SPECL [`Q:int->bool`; `j:int`; `a:int`; `kk:int`; `c:int`;
    `md:int`; `t:(int#(int#int)list)list`;
    `t2:(int#(int#int)list)list`] TRANSFORM_COLUMN_STEP_MODULO) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    STRIP_TAC] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[IMP_IMP] o
    check (fun th -> is_forall(concl th) &&
      name_of(fst(dest_forall(concl th))) = "t")) THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* a conversion that removes a let whose bound values are variables:
   unfolding the two runs of column_reduce at once gives two copies of
   each let, and LET_TAC on one leaves the other as let x = x' in ... *)
let TRIVIAL_LET_CONV tm =
  let bs,_ = dest_let tm in
  if forall (fun (_,v) -> is_var v) bs then let_CONV tm
  else failwith "TRIVIAL_LET_CONV";;

(* the induction of Lemma "The diagonalization modulo m": column_reduce
   modulo md finds the pivots that it finds exactly, with columns
   congruent modulo md, from congruent columns; the induction is that
   of COLUMN_REDUCE_GOOD *)
let COLUMN_REDUCE_MODULO = prove
 (`!k Q rows pivots md t t2.
     &0 <= k /\ Q = {j | &0 <= j /\ j < k} /\ &0 <= md /\
     (!j. j IN Q ==> rows_over Q [transform_column t j]) /\
     (!j. j IN Q ==> rows_over Q [transform_column t2 j]) /\
     (&0 < md ==> !j. ALL (\e. &0 <= SND e) (transform_column t2 j)) /\
     columns_congruent md t t2 /\
     ALL (\(j,a). j IN Q /\ ~(a = &0)) pivots /\
     PAIRWISE (\x y. ~(FST x = FST y)) pivots /\
     rows_over (Q DIFF {FST p | MEM p pivots}) rows
     ==> FST (column_reduce md rows pivots t2) =
         FST (column_reduce (&0) rows pivots t) /\
         (!j. j IN Q
              ==> rows_over Q
                    [transform_column (SND (column_reduce md rows pivots
                       t2)) j]) /\
         columns_congruent md (SND (column_reduce (&0) rows pivots t))
           (SND (column_reduce md rows pivots t2))`,
  GEN_TAC THEN GEN_TAC THEN
  ASM_CASES_TAC `Q = {j | &0 <= j /\ j < k}` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(K ALL_TAC) THEN
  ASM_CASES_TAC `&0 <= k` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!n m rows pivots md t t2.
     &0 <= md /\
     (!j. j IN {j | &0 <= j /\ j < k} ==> rows_over {j | &0 <= j
       /\ j < k} [transform_column (t:(int#(int#int)list)list) j]) /\
     (!j. j IN {j | &0 <= j /\ j < k} ==> rows_over {j | &0 <= j
       /\ j < k} [transform_column (t2:(int#(int#int)list)list) j]) /\
     (&0 < md ==> !j. ALL (\e:int#int. &0 <= SND e)
                        (transform_column t2 j)) /\
     columns_congruent md t t2 /\
     ALL (\(j,a). j IN {j | &0 <= j /\ j < k}
       /\ ~(a = &0)) (pivots:(int#int)list) /\
     PAIRWISE (\x y. ~(FST x = FST y)) (pivots:(int#int)list) /\
     rows_over ({j | &0 <= j
       /\ j < k} DIFF {FST p | MEM p (pivots:(int#int)list)})
       (rows:((int#int)list)list) /\
     LENGTH (FILTER (\r:(int#int)list. ~(r = [])) rows) <= n /\
     (ALL (\r. r = []) rows \/
      ?r k b. MEM r rows /\ MEM (k,b) r /\ abs b <= &m)
     ==> FST (column_reduce md rows pivots t2) =
         FST (column_reduce (&0) rows pivots t) /\
         (!j. j IN {j | &0 <= j /\ j < k}
              ==> rows_over {j | &0 <= j /\ j < k}
                    [transform_column (SND (column_reduce md rows pivots
                       t2)) j]) /\
         columns_congruent md (SND (column_reduce (&0) rows pivots t))
           (SND (column_reduce md rows pivots t2))`
  ASSUME_TAC THENL
   [ALL_TAC;
    REPEAT GEN_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`LENGTH (FILTER (\r:(int#int)list. ~(r = [])) rows)`] THEN
    ASM_REWRITE_TAC[LE_REFL; ROWS_ENTRY_BOUND]] THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  ABBREV_TAC `J = {j | &0 <= j
    /\ j < k} DIFF {FST p | MEM p (pivots:(int#int)list)}` THEN
  SUBGOAL_THEN `FINITE (J:int->bool) /\ J SUBSET {j | &0 <= j
    /\ j < k} /\
    !i. i IN J <=> i IN {j | &0 <= j /\ j < k}
      /\ ALL (\p:int#int. ~(FST p = i)) pivots`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "J" THEN SIMP_TAC[FINITE_DIFF; FINITE_INT_SEG] THEN
    REWRITE_TAC[SUBSET; IN_DIFF; IN_ELIM_THM; GSYM ALL_MEM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[column_reduce] THEN LET_TAC THEN
  CONV_TAC(TOP_DEPTH_CONV TRIVIAL_LET_CONV) THEN
  MP_TAC(ISPECL [`J:int->bool`; `rows:((int#int)list)list`]
    ROWS_FILTER_NONEMPTY) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN `!r:(int#int)list. MEM r rows' <=> MEM r rows
    /\ ~(r = [])`
  ASSUME_TAC THENL
   [EXPAND_TAC "rows'" THEN REWRITE_TAC[MEM_FILTER] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH (rows':((int#int)list)list) <= n`
    ASSUME_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPEC `rows':((int#int)list)list` SMALLEST_ENTRY) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `rows_over J (rows':((int#int)list)list)` THEN
    REWRITE_TAC[rows_over; GSYM ALL_MEM] THEN MESON_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)] THEN
  ASM_CASES_TAC `smallest_entry (rows':((int#int)list)list) =
    NONE` THENL
   [ASM_REWRITE_TAC[FST; SND]; ALL_TAC] THEN
  SUBGOAL_THEN `?v len p j a. smallest_entry
    (rows':((int#int)list)list) =
                 SOME (v,len,p,j,a)` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `smallest_entry (rows':((int#int)list)list)`
      (cases "option")) THEN
    UNDISCH_TAC `~(smallest_entry (rows':((int#int)list)list) = NONE)`
    THEN REWRITE_TAC[EXISTS_PAIR_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  LET_TAC THEN CONV_TAC(TOP_DEPTH_CONV TRIVIAL_LET_CONV) THEN
  LET_TAC THEN CONV_TAC(TOP_DEPTH_CONV TRIVIAL_LET_CONV) THEN
  LET_TAC THEN CONV_TAC(TOP_DEPTH_CONV TRIVIAL_LET_CONV) THEN
  MP_TAC(ISPECL [`J:int->bool`; `rows':((int#int)list)list`; `v:int`;
    `len:int`; `p:int`; `j:int`; `a:int`; `pivot_row:(int#int)list`;
    `others':((int#int)list)list`] ELIMINATION_STEP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `abs a <= &m` ASSUME_TAC THENL
   [FIRST_X_ASSUM(DISJ_CASES_THEN MP_TAC o check
     (is_disj o concl)) THENL
     [REWRITE_TAC[GSYM ALL_MEM] THEN DISCH_THEN(fun th ->
        UNDISCH_TAC `~(smallest_entry (rows':((int#int)list)list) =
          NONE)` THEN
        ASM_REWRITE_TAC[GSYM ALL_MEM] THEN MP_TAC th) THEN
      MESON_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `r:(int#int)list` (X_CHOOSE_THEN `kk:int`
        (X_CHOOSE_THEN `b:int` STRIP_ASSUME_TAC))) THEN
      MATCH_MP_TAC INT_LE_TRANS THEN EXISTS_TAC `abs b:int` THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`r:(int#int)list`; `kk:int`;
        `b:int`] o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `abs a:int`)) (concl th) &&
        can (find_term ((=) `rows':((int#int)list)list`)) (concl th)))
      THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `MEM (kk:int,b:int) []` THEN REWRITE_TAC[MEM]];
    ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH (FILTER (\r:(int#int)list. ~(r = []))
                  (CONS pivot_row others')) <= n` ASSUME_TAC THENL
   [MATCH_MP_TAC LE_TRANS THEN
    EXISTS_TAC `LENGTH (CONS (pivot_row:(int#int)list) others')` THEN
    REWRITE_TAC[FILTER_LENGTH_LE; LENGTH] THEN
      UNDISCH_TAC `LENGTH (others':((int#int)list)list) + 1 =
        LENGTH (rows':((int#int)list)list)` THEN
      UNDISCH_TAC `LENGTH (rows':((int#int)list)list) <= n` THEN
      ARITH_TAC;
    ALL_TAC] THEN
  COND_CASES_TAC THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `r0:(int#int)list` STRIP_ASSUME_TAC o
      REWRITE_RULE[GSYM EX_MEM]) THEN
    SUBGOAL_THEN `valid_row r0` ASSUME_TAC THENL
     [UNDISCH_TAC `rows_over J (CONS pivot_row others')` THEN
      REWRITE_TAC[rows_over; GSYM ALL_MEM; MEM] THEN
      DISCH_THEN(MP_TAC o SPEC `r0:(int#int)list`) THEN
      ANTS_TAC THENL [DISJ2_TAC THEN
        FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`row_entry r0 j`; `m:num`] ABS_LT_NUM_PRED) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC INT_LTE_TRANS THEN EXISTS_TAC `abs a:int` THEN
      CONJ_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC];
      STRIP_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `m - 1`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`CONS (pivot_row:(int#int)list) others'`;
      `pivots:(int#int)list`; `md:int`; `t:(int#(int#int)list)list`;
      `t2:(int#(int#int)list)list`]) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [DISJ2_TAC THEN MAP_EVERY EXISTS_TAC
       [`r0:(int#int)list`; `j:int`; `row_entry r0 j`] THEN
      ASM_SIMP_TAC[MEM; ROW_ENTRY_MEM];
      SIMP_TAC[]];
    ALL_TAC] THEN
  LET_TAC THEN CONV_TAC(TOP_DEPTH_CONV TRIVIAL_LET_CONV) THEN
  LET_TAC THEN CONV_TAC(TOP_DEPTH_CONV TRIVIAL_LET_CONV) THEN
  LET_TAC THEN CONV_TAC(TOP_DEPTH_CONV TRIVIAL_LET_CONV) THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `(j:int) IN {j | &0 <= j /\ j < k} /\
    ALL (\e:int#int. FST e IN {j | &0 <= j /\ j < k}) pivot_row /\
    rows_over {j | &0 <= j /\ j < k} (CONS pivot_row others')`
      STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `c /\ (c ==> b) /\ a ==> a /\ b /\ c`) THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC ROWS_OVER_MONO THEN EXISTS_TAC `J:int->bool` THEN
      ASM_REWRITE_TAC[];
      SIMP_TAC[rows_over; ALL];
      UNDISCH_TAC `J SUBSET {j | &0 <= j /\ j < k}` THEN
        REWRITE_TAC[SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:int`; `{j | &0 <= j /\ j < k}`; `j:int`; `a:int`;
    `pivot_row:(int#int)list`; `t:(int#(int#int)list)list`]
    TRANSFORM_COLUMN_FOLD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(SPECL [`k:int`; `{j | &0 <= j /\ j < k}`; `j:int`; `a:int`;
    `pivot_row:(int#int)list`; `md:int`; `t:(int#(int#int)list)list`;
    `t2:(int#(int#int)list)list`] TRANSFORM_COLUMN_FOLD_MODULO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`J:int->bool`; `pivot_row:(int#int)list`;
    `others':((int#int)list)list`; `j:int`; `a:int`;
    `reduced_row:(int#int)list`] REDUCED_ROW_STEP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `ALL (\p:int#int. ~(FST p = j)) pivots` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `j:int` o check (fun th ->
      is_forall(concl th) && is_iff(snd(dest_forall(concl th))))) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  COND_CASES_TAC THENL
   [SUBGOAL_THEN `reduced_row:(int#int)list = [j,a]` SUBST_ALL_TAC THENL
     [UNDISCH_TAC `LENGTH (reduced_row:(int#int)list) = 1` THEN
      UNDISCH_TAC `MEM (j,a) (reduced_row:(int#int)list)` THEN
      STRUCT_CASES_TAC(ISPEC `reduced_row:(int#int)list`
        list_CASES) THEN
      REWRITE_TAC[MEM; LENGTH; ARITH_RULE `SUC n = 1 <=> n = 0`;
        LENGTH_EQ_NIL] THEN
      DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
      FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[MEM]) THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `rows_over (J DELETE j) others'` ASSUME_TAC THENL
     [MATCH_MP_TAC ROWS_OVER_DELETE THEN
      UNDISCH_TAC `~EX (\r. ~(row_entry r j = &0)) others'` THEN
      UNDISCH_TAC `rows_over J (CONS pivot_row others')` THEN
      SIMP_TAC[rows_over; ALL; NOT_EX];
      ALL_TAC] THEN
    MP_TAC(ISPEC `others':((int#int)list)list` ROWS_ENTRY_BOUND) THEN
    DISCH_THEN(X_CHOOSE_TAC `m':num`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `LENGTH (others':((int#int)list)list)` o
      check (fun th -> is_forall(concl th) &&
             type_of(fst(dest_forall(concl th))) = `:num` &&
             fst(dest_var(fst(dest_forall(concl th)))) = "m")) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `LENGTH (others':((int#int)list)list) + 1 =
        LENGTH (rows':((int#int)list)list)` THEN
      UNDISCH_TAC `LENGTH (rows':((int#int)list)list) <= n` THEN
      ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`m':num`; `others':((int#int)list)list`;
      `CONS (j:int,a:int) pivots`; `md:int`;
      `t'':(int#(int#int)list)list`; `t':(int#(int#int)list)list`]) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[ALL; PAIRWISE; FILTER_LENGTH_LE] THEN
      CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [UNDISCH_TAC `ALL (\p:int#int. ~(FST p = j)) pivots` THEN
        MATCH_MP_TAC MONO_ALL THEN MESON_TAC[];
        SUBGOAL_THEN `{j | &0 <= j /\ j < k} DIFF {FST p | MEM p (CONS
          (j:int,a:int) pivots)}
          = J DELETE j` SUBST1_TAC THENL
         [EXPAND_TAC "J" THEN
          REWRITE_TAC[EXTENSION; IN_DIFF; IN_DELETE;
            IN_ELIM_THM; MEM] THEN
          MESON_TAC[FST];
          FIRST_ASSUM ACCEPT_TAC]];
      SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`reduced_row:(int#int)list`; `j:int`; `a:int`]
    VALID_ROW_OTHER_ENTRY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `rows_over J (CONS reduced_row others')` THEN
    SIMP_TAC[rows_over; ALL];
    DISCH_THEN(X_CHOOSE_THEN `kk:int` (X_CHOOSE_THEN `c:int`
      STRIP_ASSUME_TAC))] THEN
  MP_TAC(ISPECL [`c:int`; `m:num`] ABS_LT_NUM_PRED) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC INT_LTE_TRANS THEN EXISTS_TAC `abs a:int` THEN
    ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    EXISTS_TAC `kk:int` THEN ASM_REWRITE_TAC[];
    STRIP_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `m - 1`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`CONS (reduced_row:(int#int)list) others'`;
    `pivots:(int#int)list`; `md:int`; `t'':(int#(int#int)list)list`;
    `t':(int#(int#int)list)list`]) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC LE_TRANS THEN
      EXISTS_TAC `LENGTH (CONS (reduced_row:(int#int)list)
        others')` THEN
      REWRITE_TAC[FILTER_LENGTH_LE; LENGTH] THEN
      UNDISCH_TAC `LENGTH (others':((int#int)list)list) + 1 =
        LENGTH (rows':((int#int)list)list)` THEN
      UNDISCH_TAC `LENGTH (rows':((int#int)list)list) <= n` THEN
      ARITH_TAC;
      DISJ2_TAC THEN MAP_EVERY EXISTS_TAC
       [`reduced_row:(int#int)list`; `kk:int`; `c:int`] THEN
      ASM_REWRITE_TAC[MEM]];
    SIMP_TAC[]]);;

(* the diagonalization modulo md has the pivots of the exact one, and
   columns that are valid rows over Q, congruent modulo md to the exact
   ones *)
let DIAGONALIZE_WITH_COLUMNS_MODULO = prove
 (`!k rows md Q.
     &0 <= k /\ &0 <= md /\ Q = {j | &0 <= j /\ j < k} /\
     rows_over Q rows
     ==> FST (diagonalize_with_columns md (Mtrx k rows)) =
         FST (diagonalize_with_columns (&0) (Mtrx k rows)) /\
         (!j. j IN Q
              ==> rows_over Q
                    [SND (diagonalize_with_columns md
                            (Mtrx k rows)) j]) /\
         (!j i. (dest_frag (row_frag
                   (SND (diagonalize_with_columns md
                           (Mtrx k rows)) j)) i
                 ==
                 dest_frag (row_frag
                   (SND (diagonalize_with_columns (&0)
                           (Mtrx k rows)) j))
                   i) (mod md))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:int`; `Q:int->bool`; `rows:((int#int)list)list`]
    COLUMN_INITIAL_GOOD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(SPECL [`k:int`; `Q:int->bool`; `rows:((int#int)list)list`;
    `[]:(int#int)list`; `md:int`; `list_init k (\j. j,unit_vector j)`;
    `list_init k (\j. j,unit_vector j)`] COLUMN_REDUCE_MODULO) THEN
  SUBGOAL_THEN `(Q:int->bool) DIFF {FST p | MEM p
    ([]:(int#int)list)} = Q`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_DIFF; IN_ELIM_THM; MEM]; ALL_TAC] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALL; PAIRWISE; columns_congruent;
      INTEGER_RULE `(x:int == x) (mod m)`] THEN
    DISCH_TAC THEN X_GEN_TAC `j:int` THEN
    ASM_SIMP_TAC[TRANSFORM_COLUMN_INIT] THEN
    COND_CASES_TAC THEN REWRITE_TAC[ALL; unit_vector] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[diagonalize_with_columns; LET_DEF; LET_END_DEF] THEN
  SPEC_TAC(`column_reduce md rows []
    (list_init k (\j. j,unit_vector j))`,
    `r2:(int#int)list#(int#(int#int)list)list`) THEN
  SPEC_TAC(`column_reduce (&0) rows []
    (list_init k (\j. j,unit_vector j))`,
    `r0:(int#int)list#(int#(int#int)list)list`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
  ASM_REWRITE_TAC[columns_congruent] THEN SIMP_TAC[]);;

(* column_reduce and diagonal_reduce do the same row operations on rows
   that are valid over a finite J: the entries that diagonal_reduce
   collects from the absolute values of the pivots so far are the
   absolute values of the pivots that column_reduce returns (in reverse
   order); the induction is that of COLUMN_REDUCE_MODULO, on the number
   of nonempty rows and a bound on the least entry *)
let COLUMN_REDUCE_DIAGONAL = prove
 (`!J rows pivots md t.
     FINITE J /\ rows_over J rows
     ==> diagonal_reduce rows
           (MAP (\(j:int,a:int). absolute_int a) pivots) =
         MAP (\(j:int,a:int). absolute_int a)
           (REVERSE (FST (column_reduce md rows pivots t)))`,
  GEN_TAC THEN ASM_CASES_TAC `FINITE (J:int->bool)` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!n m rows pivots md t.
     rows_over J (rows:((int#int)list)list) /\
     LENGTH (FILTER (\r:(int#int)list. ~(r = [])) rows) <= n /\
     (ALL (\r. r = []) rows \/
      ?r k b. MEM r rows /\ MEM (k,b) r /\ abs b <= &m)
     ==> diagonal_reduce rows
           (MAP (\(j:int,a:int). absolute_int a) pivots) =
         MAP (\(j:int,a:int). absolute_int a)
           (REVERSE (FST (column_reduce md rows pivots
              (t:(int#(int#int)list)list))))`
  ASSUME_TAC THENL
   [ALL_TAC;
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPEC `rows:((int#int)list)list` ROWS_ENTRY_BOUND) THEN
    DISCH_THEN(X_CHOOSE_TAC `m:num`) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`LENGTH (FILTER (\r:(int#int)list. ~(r = [])) rows)`;
      `m:num`] THEN
    ASM_REWRITE_TAC[LE_REFL]] THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  ONCE_REWRITE_TAC[column_reduce; diagonal_reduce] THEN LET_TAC THEN
  CONV_TAC(TOP_DEPTH_CONV TRIVIAL_LET_CONV) THEN
  MP_TAC(ISPECL [`J:int->bool`; `rows:((int#int)list)list`]
    ROWS_FILTER_NONEMPTY) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPEC `rows':((int#int)list)list` SMALLEST_ENTRY) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `rows_over J (rows':((int#int)list)list)` THEN
    REWRITE_TAC[rows_over; GSYM ALL_MEM] THEN MESON_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)] THEN
  ASM_CASES_TAC `smallest_entry (rows':((int#int)list)list) =
    NONE` THENL
   [ASM_REWRITE_TAC[REVERSE_REVERSE]; ALL_TAC] THEN
  SUBGOAL_THEN `?v len p j a. smallest_entry
    (rows':((int#int)list)list) =
                 SOME (v,len,p,j,a)` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `smallest_entry (rows':((int#int)list)list)`
      (cases "option")) THEN
    UNDISCH_TAC `~(smallest_entry (rows':((int#int)list)list) = NONE)`
    THEN REWRITE_TAC[EXISTS_PAIR_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  LET_TAC THEN CONV_TAC(TOP_DEPTH_CONV TRIVIAL_LET_CONV) THEN
  LET_TAC THEN CONV_TAC(TOP_DEPTH_CONV TRIVIAL_LET_CONV) THEN
  LET_TAC THEN CONV_TAC(TOP_DEPTH_CONV TRIVIAL_LET_CONV) THEN
  MP_TAC(ISPECL [`J:int->bool`; `rows':((int#int)list)list`; `v:int`;
    `len:int`; `p:int`; `j:int`; `a:int`; `pivot_row:(int#int)list`;
    `others':((int#int)list)list`] ELIMINATION_STEP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `abs a <= &m` ASSUME_TAC THENL
   [FIRST_X_ASSUM(DISJ_CASES_THEN MP_TAC o check
     (is_disj o concl)) THENL
     [REWRITE_TAC[GSYM ALL_MEM] THEN DISCH_THEN(fun th ->
        UNDISCH_TAC `~(smallest_entry (rows':((int#int)list)list) =
          NONE)` THEN
        ASM_REWRITE_TAC[GSYM ALL_MEM] THEN MP_TAC th) THEN
      EXPAND_TAC "rows'" THEN REWRITE_TAC[MEM_FILTER] THEN
      MESON_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `r:(int#int)list` (X_CHOOSE_THEN `kk:int`
        (X_CHOOSE_THEN `b:int` STRIP_ASSUME_TAC))) THEN
      MATCH_MP_TAC INT_LE_TRANS THEN EXISTS_TAC `abs b:int` THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`r:(int#int)list`; `kk:int`;
        `b:int`] o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `abs a:int`)) (concl th) &&
        can (find_term ((=) `rows':((int#int)list)list`)) (concl th)))
      THEN DISCH_THEN MATCH_MP_TAC THEN
      EXPAND_TAC "rows'" THEN REWRITE_TAC[MEM_FILTER] THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `MEM (kk:int,b:int) []` THEN REWRITE_TAC[MEM]];
    ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH (FILTER (\r:(int#int)list. ~(r = []))
                  (CONS pivot_row others')) <= n` ASSUME_TAC THENL
   [MATCH_MP_TAC LE_TRANS THEN
    EXISTS_TAC `LENGTH (CONS (pivot_row:(int#int)list) others')` THEN
    REWRITE_TAC[FILTER_LENGTH_LE; LENGTH] THEN
    UNDISCH_TAC `LENGTH (others':((int#int)list)list) + 1 =
      LENGTH (rows':((int#int)list)list)` THEN
    UNDISCH_TAC `LENGTH (rows':((int#int)list)list) <= n` THEN
    ARITH_TAC;
    ALL_TAC] THEN
  COND_CASES_TAC THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `r0:(int#int)list` STRIP_ASSUME_TAC o
      REWRITE_RULE[GSYM EX_MEM]) THEN
    SUBGOAL_THEN `valid_row r0` ASSUME_TAC THENL
     [UNDISCH_TAC `rows_over J (CONS pivot_row others')` THEN
      REWRITE_TAC[rows_over; GSYM ALL_MEM; MEM] THEN
      DISCH_THEN(MP_TAC o SPEC `r0:(int#int)list`) THEN
      ANTS_TAC THENL [DISJ2_TAC THEN
        FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`row_entry r0 j`; `m:num`] ABS_LT_NUM_PRED) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC INT_LTE_TRANS THEN EXISTS_TAC `abs a:int` THEN
      CONJ_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC];
      STRIP_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `m - 1`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`CONS (pivot_row:(int#int)list) others'`;
      `pivots:(int#int)list`; `md:int`;
      `t:(int#(int#int)list)list`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    DISJ2_TAC THEN MAP_EVERY EXISTS_TAC
     [`r0:(int#int)list`; `j:int`; `row_entry r0 j`] THEN
    ASM_SIMP_TAC[MEM; ROW_ENTRY_MEM];
    ALL_TAC] THEN
  LET_TAC THEN CONV_TAC(TOP_DEPTH_CONV TRIVIAL_LET_CONV) THEN
  LET_TAC THEN CONV_TAC(TOP_DEPTH_CONV TRIVIAL_LET_CONV) THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`J:int->bool`; `pivot_row:(int#int)list`;
    `others':((int#int)list)list`; `j:int`; `a:int`;
    `reduced_row:(int#int)list`] REDUCED_ROW_STEP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  COND_CASES_TAC THENL
   [MP_TAC(ISPEC `others':((int#int)list)list` ROWS_ENTRY_BOUND) THEN
    DISCH_THEN(X_CHOOSE_TAC `m':num`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `LENGTH (others':((int#int)list)list)` o
      check (fun th -> is_forall(concl th) &&
             type_of(fst(dest_forall(concl th))) = `:num` &&
             fst(dest_var(fst(dest_forall(concl th)))) = "m")) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `LENGTH (others':((int#int)list)list) + 1 =
        LENGTH (rows':((int#int)list)list)` THEN
      UNDISCH_TAC `LENGTH (rows':((int#int)list)list) <= n` THEN
      ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`m':num`; `others':((int#int)list)list`;
      `CONS (j:int,a:int) pivots`; `md:int`;
      `t':(int#(int#int)list)list`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[FILTER_LENGTH_LE] THEN
      UNDISCH_TAC `rows_over J (CONS pivot_row others')` THEN
      SIMP_TAC[rows_over; ALL];
      REWRITE_TAC[MAP] THEN CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
      SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`reduced_row:(int#int)list`; `j:int`; `a:int`]
    VALID_ROW_OTHER_ENTRY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `rows_over J (CONS reduced_row others')` THEN
    SIMP_TAC[rows_over; ALL];
    DISCH_THEN(X_CHOOSE_THEN `kk:int` (X_CHOOSE_THEN `c:int`
      STRIP_ASSUME_TAC))] THEN
  MP_TAC(ISPECL [`c:int`; `m:num`] ABS_LT_NUM_PRED) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC INT_LTE_TRANS THEN EXISTS_TAC `abs a:int` THEN
    ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    EXISTS_TAC `kk:int` THEN ASM_REWRITE_TAC[];
    STRIP_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `m - 1`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`CONS (reduced_row:(int#int)list) others'`;
    `pivots:(int#int)list`; `md:int`;
    `t':(int#(int#int)list)list`]) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC LE_TRANS THEN
    EXISTS_TAC `LENGTH (CONS (reduced_row:(int#int)list) others')` THEN
    REWRITE_TAC[FILTER_LENGTH_LE; LENGTH] THEN
    UNDISCH_TAC `LENGTH (others':((int#int)list)list) + 1 =
      LENGTH (rows':((int#int)list)list)` THEN
    UNDISCH_TAC `LENGTH (rows':((int#int)list)list) <= n` THEN
    ARITH_TAC;
    DISJ2_TAC THEN MAP_EVERY EXISTS_TAC
     [`reduced_row:(int#int)list`; `kk:int`; `c:int`] THEN
    ASM_REWRITE_TAC[MEM]]);;

(* the diagonal entries of a matrix are the absolute values of the
   pivots of diagonalize_with_columns, for every modulus *)
let DIAGONAL_ENTRIES_PIVOTS = prove
 (`!k rows md.
     &0 <= k /\ rows_over {j | &0 <= j /\ j < k} rows
     ==> diagonal_entries (Mtrx k rows) =
         MAP (\(j:int,a:int). absolute_int a)
           (FST (diagonalize_with_columns md (Mtrx k rows)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`{j:int | &0 <= j /\ j < k}`;
    `rows:((int#int)list)list`; `[]:(int#int)list`; `md:int`;
    `list_init k (\j. j,unit_vector j)`] COLUMN_REDUCE_DIAGONAL) THEN
  ASM_REWRITE_TAC[FINITE_INT_SEG; MAP] THEN DISCH_TAC THEN
  REWRITE_TAC[diagonal_entries; diagonalize_with_columns; LET_DEF;
    LET_END_DEF] THEN
  FIRST_X_ASSUM SUBST1_TAC THEN
  SPEC_TAC(`column_reduce md rows []
    (list_init k (\j. j,unit_vector j))`,
    `r:(int#int)list#(int#(int#int)list)list`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
  REWRITE_TAC[MAP_REVERSE; REVERSE_REVERSE]);;

(* ------------------------------------------------------------------------- *)
(* Theorem COHOMOLOGY_CLASS.                                                 *)
(* ------------------------------------------------------------------------- *)

(* the column transformation x -> sum_(0 <= j < k) (x . t j) e_j is
   linear, with values in F_{0..k-1} *)
let COLUMN_TRANSFORM_LINEAR = prove
 (`!k t. &0 <= k
         ==> column_transform k t frag_0 = frag_0 /\
             (!x y. column_transform k t (frag_add x y) =
                    frag_add (column_transform k t x)
                      (column_transform k t y)) /\
             (!x y. column_transform k t (frag_sub x y) =
                    frag_sub (column_transform k t x)
                      (column_transform k t y)) /\
             (!c x. column_transform k t (frag_cmul c x) =
                    frag_cmul c (column_transform k t x)) /\
             (!x. column_transform k t x IN
                  group_carrier (free_abelian_group
                                   {j | &0 <= j /\ j < k}))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[FRAG_EQ; FUN_EQ_THM; COLUMN_TRANSFORM_COEFF;
    DEST_FRAG_ADD;
    DEST_FRAG_SUB; DEST_FRAG_CMUL; DEST_FRAG_0; FRAG_DOT_CLAUSES;
    FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET; frag_support] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  INT_ARITH_TAC);;

(* Theorem COHOMOLOGY_CLASS, step 1: the positions in the basis of
   degree n are an isomorphism pi_n from C_n onto F_P, and the rows of
   differential_matrix e n give alpha = pi_(n-1) d_n pi_n^-1 (the first
   sentence of the proof of Lemma "The matrix of a differential") *)
let CLASS_POSITIONS = prove
 (`!c b n.
     valid_effective (Eff c b)
     ==> group_isomorphism
           (FST (complex_of c) n,
            free_abelian_group {j | &0 <= j /\ j < list_length (b n)})
           (frag_extend (\g. frag_of (generator_position g (b n)))) /\
         !x. x IN group_carrier (FST (complex_of c) n)
             ==> rows_map
                   (MAP (\g. terms_row
                               (combination_terms (differential c n g))
                               (b (n - &1)) (&0)) (b n))
                   (frag_extend (\g. frag_of
                     (generator_position g (b n)))
                      x) =
                 frag_extend
                   (\g. frag_of (generator_position g (b (n - &1))))
                   (SND (complex_of c) n x)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP
    EFFECTIVE_COMPLEX_GROUP th]) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GENERATOR_POSITIONS THEN
     ASM_MESON_TAC[valid_effective];
    ALL_TAC] THEN
  REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SND_COMPLEX_OF] THEN
  MATCH_MP_TAC FRAG_INDUCTION THEN
  REWRITE_TAC[rows_map; FRAG_EXTEND_0; FRAG_EXTEND_OF;
    FRAG_EXTEND_SUB] THEN
  SIMP_TAC[] THEN X_GEN_TAC `g:generator` THEN
  REWRITE_TAC[IN_SET_OF_LIST] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`b (n:int):generator list`; `g:generator`]
    GENERATOR_POSITION_MEM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[LIST_NTH_MAP; list_nth] THEN
  MP_TAC(SPECL [`c:chain_complex`; `b:int->generator list`; `n:int`;
    `g:generator`] DIFFERENTIAL_ROW) THEN
  ASM_SIMP_TAC[]);;

(* Theorem COHOMOLOGY_CLASS, step 1: for the kernel with coordinates
   [(z_a, w_a)] of the rows of d_n and kappa x = sum_a (pi_n x . w_a) e_a,
   every cycle z has pi_n z = sum_a kappa(z)_a z_a, kappa is injective
   on Z_n, and every y in F_Q is kappa of a cycle *)
let CLASS_KERNEL = prove
 (`!c b n kernel.
     valid_effective (Eff c b) /\ kernel = kernel_with_coordinates (MAP
       (\g. terms_row (combination_terms (differential c n g)) (b
       (n - &1)) (&0)) ((b:int->generator list) n))
     ==> (!z. z IN group_kernel (FST (complex_of c) n,
       FST (complex_of c) (n - &1)) (SND (complex_of c) n)
              ==> frag_extend (\g. frag_of (generator_position g
                (b n))) z =
                  rows_map (MAP FST kernel)
                    (column_transform (list_length (kernel:((int#
                      int)list#(int#
                        int)list)list)) (\a. SND (list_nth kernel a))
                          (frag_extend (\g. frag_of (generator_position
                          g (b n))) z))) /\
         (!z z'. z IN group_kernel (FST (complex_of c) n,
           FST (complex_of c) (n - &1)) (SND (complex_of c) n)
           /\ z' IN group_kernel (FST (complex_of c) n,
           FST (complex_of c) (n - &1)) (SND (complex_of c) n) /\
                 column_transform (list_length kernel) (\a. SND
                   (list_nth kernel a)) (frag_extend (\g. frag_of
                   (generator_position g (b n))) z) =
                 column_transform (list_length kernel) (\a. SND
                   (list_nth kernel a)) (frag_extend (\g. frag_of
                   (generator_position g (b n))) z')
                 ==> z = z') /\
         (!y. y IN group_carrier
                     (free_abelian_group {a | &0 <= a
                       /\ a < list_length kernel})
              ==> ?z. z IN group_kernel (FST (complex_of c) n,
                FST (complex_of c) (n - &1)) (SND (complex_of c) n)
                /\ column_transform (list_length kernel) (\a. SND
                (list_nth kernel a)) (frag_extend (\g. frag_of
                (generator_position g (b n))) z) = y)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (fun hk ->
  MP_TAC(SPECL [`c:chain_complex`; `b:int->generator list`; `n:int`]
    CLASS_POSITIONS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "iso") (LABEL_TAC "alpha")) THEN
  MP_TAC(SPECL [`c:chain_complex`; `b:int->generator list`; `n - &1`]
    CLASS_POSITIONS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "iso1" o CONJUNCT1) THEN
  SUBGOAL_THEN `&0 <= list_length (kernel:((int#int)list#(int#
    int)list)list)` ASSUME_TAC THENL
   [REWRITE_TAC[list_length; INT_POS]; ALL_TAC] THEN
  SUBGOAL_THEN `valid_complex c` ASSUME_TAC THENL
   [ASM_MESON_TAC[valid_effective]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN group_kernel (FST (complex_of c) n,
     FST (complex_of c) (n - &1)) (SND (complex_of c) n) <=>
        z IN group_carrier (FST (complex_of c) n) /\
        SND (complex_of c) n z = frag_0`
  (LABEL_TAC "zn") THENL
   [FIRST_ASSUM(fun th -> REWRITE_TAC[group_kernel; IN_ELIM_THM;
      MATCH_MP EFFECTIVE_COMPLEX_GROUP th; FREE_ABELIAN_GROUP]);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`MAP (\g. terms_row (combination_terms (differential c
    n g)) (b (n - &1)) (&0)) ((b:int->generator list) n)`;
    `(kernel:((int#int)list#(int#int)list)list)`; `{j | &0 <= j
    /\ j < list_length ((b:int->generator list) n)}`;
    `list_length (kernel:((int#int)list#(int#int)list)list)`]
    KERNEL_WITH_COORDINATES) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[ALL_MAP; o_DEF; GSYM ALL_MEM] THEN
      X_GEN_TAC `g:generator` THEN DISCH_TAC THEN
      MP_TAC(SPECL [`c:chain_complex`; `b:int->generator list`; `n:int`;
        `g:generator`] DIFFERENTIAL_ROW) THEN
      ASM_SIMP_TAC[];
      ACCEPT_TAC hk;
      REWRITE_TAC[LIST_LENGTH_MAP];
      REFL_TAC];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (s,t) -> LABEL_TAC s t)
    (zip ["k1"; "k2"; "k3"; "k4"; "k5"] (CONJUNCTS th))) THEN
  (* pi_n maps C_n into F_P, d_n maps C_n into C_(n-1) *)
  SUBGOAL_THEN
   `!x. x IN group_carrier (FST (complex_of c) n)
        ==> frag_extend (\g. frag_of (generator_position g
          ((b:int->generator list) n))) x IN group_carrier
          (free_abelian_group ({j | &0 <= j /\ j < list_length (b n)}))`
  (LABEL_TAC "pin") THENL
   [USE_THEN "iso" (MP_TAC o MATCH_MP
     GROUP_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
    SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier (FST (complex_of c) n)
        ==> SND (complex_of c) n x IN
            group_carrier (FST (complex_of c) (n - &1))`
  (LABEL_TAC "dn") THENL
   [MP_TAC(SPECL [`c:chain_complex`;
     `n:int`] COMPLEX_OF_HOMOMORPHISM) THEN
    ASM_SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  (* every cycle is the sum of the z_a with the coordinates kappa *)
  SUBGOAL_THEN
   `!z. z IN group_kernel (FST (complex_of c) n,
     FST (complex_of c) (n - &1)) (SND (complex_of c) n)
        ==> frag_extend (\g. frag_of (generator_position g
          ((b:int->generator list) n))) z =
            rows_map (MAP FST kernel) (column_transform (list_length
              (kernel:((int#int)list#(int#int)list)list)) (\a. SND
              (list_nth kernel a)) (frag_extend (\g. frag_of
              (generator_position g (b n))) z))`
  (LABEL_TAC "a") THENL
   [USE_THEN "zn" (fun th -> REWRITE_TAC[th]) THEN REPEAT STRIP_TAC THEN
    USE_THEN "k5" MATCH_MP_TAC THEN
      USE_THEN "pin" (fun th -> ASM_SIMP_TAC[th]) THEN
    USE_THEN "alpha" (fun th -> ASM_SIMP_TAC[th]) THEN
    REWRITE_TAC[FRAG_EXTEND_0];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "a" ACCEPT_TAC;
    (* injectivity, since pi_n is injective *)
    REPEAT STRIP_TAC THEN
    USE_THEN "a" (fun th ->
      let t1 = MP (SPEC `z:generator frag` th)
                 (ASSUME `(z:generator frag) IN group_kernel (FST
                   (complex_of c) n,FST (complex_of c) (n - &1)) (SND
                   (complex_of c) n)`)
      and t2 = MP (SPEC `z':generator frag` th)
                 (ASSUME `(z':generator frag) IN group_kernel (FST
                   (complex_of c) n,FST (complex_of c) (n - &1)) (SND
                   (complex_of c) n)`)
      and e = AP_TERM `rows_map (MAP FST (kernel:((int#int)list#(int#
        int)list)list))`
                (ASSUME `column_transform (list_length (kernel:((int#
                  int)list#(int#
                    int)list)list)) (\a. SND (list_nth kernel a))
                      (frag_extend (\g. frag_of (generator_position g
                      ((b:int->generator list) n))) z) =
                         column_transform (list_length kernel) (\a. SND
                           (list_nth kernel a)) (frag_extend (\g.
                           frag_of (generator_position g (b
                           n))) z')`) in
      ASSUME_TAC(TRANS t1 (TRANS e (SYM t2)))) THEN
    USE_THEN "iso" (MP_TAC o CONJUNCT2 o CONJUNCT2 o
      GEN_REWRITE_RULE I [GROUP_ISOMORPHISM]) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(z:generator frag) IN group_kernel (FST (complex_of c)
      n,FST (complex_of c) (n - &1)) (SND (complex_of c) n)` THEN
    UNDISCH_TAC `(z':generator frag) IN group_kernel (FST (complex_of c)
      n,FST (complex_of c) (n - &1)) (SND (complex_of c) n)` THEN
    USE_THEN "zn" (fun th -> REWRITE_TAC[th]) THEN SIMP_TAC[];
    ALL_TAC] THEN
  (* every y is kappa of a cycle: the sum of the z_a with coordinates y *)
  X_GEN_TAC `y:int frag` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `rows_map (MAP FST kernel) y IN group_carrier (free_abelian_group ({j
     | &0 <= j /\ j < list_length ((b:int->generator list) n)})) /\
    rows_map (MAP (\g. terms_row (combination_terms (differential c n
      g)) (b (n - &1)) (&0)) (b n)) (rows_map (MAP FST kernel)
      y) = frag_0 /\
    column_transform (list_length (kernel:((int#int)list#(int#
      int)list)list)) (\a. SND (list_nth kernel a)) (rows_map (MAP FST
        kernel) y) = y`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `y IN group_carrier
      (free_abelian_group {a | &0 <= a /\ a < list_length (kernel:((int#
        int)list#(int#int)list)list)})` THEN
    REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN
    SPEC_TAC(`y:int frag`,`y:int frag`) THEN
    MATCH_MP_TAC FRAG_INDUCTION THEN
    ASM_SIMP_TAC[rows_map; FRAG_EXTEND_0; FRAG_EXTEND_OF;
      FRAG_EXTEND_SUB;
      COLUMN_TRANSFORM_LINEAR; FRAG_SUPPORT_0; EMPTY_SUBSET] THEN
    REWRITE_TAC[GSYM rows_map] THEN CONJ_TAC THENL
     [X_GEN_TAC `a:int` THEN REWRITE_TAC[IN_ELIM_THM] THEN
       STRIP_TAC THEN
      SUBGOAL_THEN `&0 <= a /\ a < list_length (MAP FST (kernel:((int#
        int)list#(int#int)list)list))`
        ASSUME_TAC THENL
          [ASM_REWRITE_TAC[LIST_LENGTH_MAP]; ALL_TAC] THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC(REWRITE_RULE[FREE_ABELIAN_GROUP; IN_ELIM_THM]
          ROW_FRAG_OVER) THEN
        USE_THEN "k1" (MP_TAC o REWRITE_RULE[rows_over]) THEN
        REWRITE_TAC[GSYM ALL_MEM] THEN
        DISCH_THEN(MP_TAC o SPEC `list_nth (MAP FST (kernel:((int#
          int)list#(int#int)list)list)) a`) THEN
        ASM_SIMP_TAC[LIST_NTH_MEM];
        ASM_SIMP_TAC[LIST_NTH_MAP] THEN USE_THEN "k3" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[LIST_NTH_MAP; FRAG_EQ; FUN_EQ_THM;
          COLUMN_TRANSFORM_COEFF; DEST_FRAG_OF] THEN
        X_GEN_TAC `i:int` THEN COND_CASES_TAC THENL
         [ONCE_REWRITE_TAC[FRAG_DOT_SYM] THEN
          USE_THEN "k4" (fun th -> ASM_SIMP_TAC[th]);
          ASM_MESON_TAC[]]];
      MAP_EVERY X_GEN_TAC [`y1:int frag`; `y2:int frag`] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[FRAG_EXTEND_SUB] THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL [ALL_TAC; CONV_TAC FRAG_MODULE] THEN
      MATCH_MP_TAC(SET_RULE `!s a b (P:int->bool).
        s SUBSET a UNION b /\ a SUBSET P /\ b SUBSET P
          ==> s SUBSET P`) THEN
      MAP_EVERY EXISTS_TAC [`frag_support (rows_map (MAP FST
        (kernel:((int#int)list#(int#int)list)list)) y1)`;
        `frag_support (rows_map (MAP FST (kernel:((int#int)list#(int#
          int)list)list)) y2)`] THEN
      ASM_REWRITE_TAC[FRAG_SUPPORT_SUB]];
    ALL_TAC] THEN
  USE_THEN "iso" (MP_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [GROUP_ISOMORPHISM]) THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
  DISCH_THEN(MP_TAC o SPEC `rows_map (MAP FST (kernel:((int#int)list#
    (int#int)list)list)) y`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:generator frag` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `z:generator frag` THEN
  USE_THEN "zn" (fun th -> REWRITE_TAC[th]) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && is_comb(lhs(concl th)) &&
    can (find_term ((=) `rows_map`)) (lhs(concl th)))) THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "iso1" (MP_TAC o CONJUNCT2 o CONJUNCT2 o
    GEN_REWRITE_RULE I [GROUP_ISOMORPHISM]) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  USE_THEN "dn" (fun th -> ASM_SIMP_TAC[th]) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP EFFECTIVE_COMPLEX_GROUP th;
    FREE_ABELIAN_GROUP; IN_ELIM_THM; FRAG_SUPPORT_0; EMPTY_SUBSET;
    FRAG_EXTEND_0]) THEN
  USE_THEN "alpha" (fun th -> ASM_SIMP_TAC[GSYM th]))));;

(* Lemma "Evaluation" (b) on a list of pairs: the row of the nonzero
   w_i . v at the positions i, from s on *)
let DOT_PRODUCT_ROW = prove
 (`!l s v.
     valid_row v /\
     ALL (\p:(int#int)list#(int#int)list. valid_row (SND p)) l
     ==> valid_row (list_filter_map (\(i:int,(z:(int#int)list,w:(int#
       int)list)). let x = dot_product w v in if x = &0 then NONE else
         SOME (i,x)) (list_mapi_from s (\i z. (i,z)) l)) /\
         ALL (\e. s <= FST e /\ FST e < s + list_length l)
           (list_filter_map (\(i:int,(z:(int#int)list,w:(int#
             int)list)). let x = dot_product w v in if x = &0 then NONE
               else SOME (i,x)) (list_mapi_from s (\i z. (i,z)) l)) /\
         !i. dest_frag (row_frag (list_filter_map (\(i:int,(z:(int#
           int)list,w:(int#
             int)list)). let x = dot_product w v in if x = &0 then NONE
               else SOME (i,x))
                (list_mapi_from s (\i z. (i,z)) l))) i =
             if s <= i /\ i < s + list_length l
             then frag_dot (row_frag (SND (list_nth l (i - s))))
                    (row_frag v)
             else &0`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[list_mapi_from; list_filter_map; valid_row; MAP; ALL;
      STRICTLY_SORTED_BY_CLAUSES; row_frag; DEST_FRAG_0;
      list_length; LENGTH] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  SPEC_TAC(`h:(int#int)list#(int#int)list`,
    `h:(int#int)list#(int#int)list`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`z0:(int#int)list`; `w0:(int#int)list`;
    `s:int`; `v:(int#int)list`] THEN
  REWRITE_TAC[ALL; list_mapi_from; LIST_LENGTH_CONS] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`s + &1`; `v:(int#int)list`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[list_filter_map] THEN
  CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  RULE_ASSUM_TAC(CONV_RULE(TOP_DEPTH_CONV let_CONV)) THEN
  MP_TAC(CONJUNCT1 DOT_PRODUCT) THEN
  DISCH_THEN(MP_TAC o SPECL [`w0:(int#int)list`; `v:(int#
    int)list`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  COND_CASES_TAC THEN CONV_TAC(ONCE_DEPTH_CONV MATCH_CONV) THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    FIRST_ASSUM(fun th -> MP_TAC th THEN MATCH_MP_TAC MONO_ALL THEN
      REWRITE_TAC[] THEN INT_ARITH_TAC);
    X_GEN_TAC `i:int` THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `i:int = s` THENL
     [ASM_REWRITE_TAC[INT_SUB_REFL; LIST_NTH_CONS; SND] THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    ASM_CASES_TAC `s + &1 <= i /\ i < s + &1 + list_length
      (t:((int#int)list#(int#int)list)list)` THEN
    ASM_REWRITE_TAC[] THENL
     [MP_TAC(ISPECL [`(z0,w0):(int#int)list#(int#int)list`; `t:((int#
       int)list#(int#int)list)list`; `i - (s + &1)`]
        LIST_NTH_CONS) THEN
      REWRITE_TAC[INT_ARITH `i - (s + &1) + &1 = i - s`] THEN
      ASM_SIMP_TAC[INT_ARITH `s + &1 <= i ==> &0 <= i - (s + &1)`] THEN
      DISCH_THEN(K ALL_TAC) THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_ARITH_TAC;
      COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_ARITH_TAC];
    REWRITE_TAC[VALID_ROW_CONS] THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th -> MP_TAC th THEN MATCH_MP_TAC MONO_ALL THEN
      REWRITE_TAC[] THEN INT_ARITH_TAC);
    REWRITE_TAC[ALL] THEN CONJ_TAC THENL
     [REWRITE_TAC[list_length; INT_POS] THEN
       INT_ARITH_TAC; ALL_TAC] THEN
    FIRST_ASSUM(fun th -> MP_TAC th THEN MATCH_MP_TAC MONO_ALL THEN
      REWRITE_TAC[] THEN INT_ARITH_TAC);
    X_GEN_TAC `i:int` THEN
    ASM_REWRITE_TAC[row_frag; DEST_FRAG_ADD; DEST_FRAG_CMUL;
      DEST_FRAG_OF] THEN
    ASM_CASES_TAC `i:int = s` THENL
     [ASM_REWRITE_TAC[INT_SUB_REFL; LIST_NTH_CONS; SND] THEN
      REWRITE_TAC[list_length; INT_POS] THEN
      REWRITE_TAC[INT_ARITH `~(s + &1 <= s)`] THEN
      COND_CASES_TAC THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[INT_MUL_RZERO; INT_ADD_LID] THEN
    ASM_CASES_TAC `s + &1 <= i /\ i < s + &1 + list_length
      (t:((int#int)list#(int#int)list)list)` THEN
    ASM_REWRITE_TAC[] THENL
     [MP_TAC(ISPECL [`(z0,w0):(int#int)list#(int#int)list`; `t:((int#
       int)list#(int#int)list)list`; `i - (s + &1)`]
        LIST_NTH_CONS) THEN
      REWRITE_TAC[INT_ARITH `i - (s + &1) + &1 = i - s`] THEN
      ASM_SIMP_TAC[INT_ARITH `s + &1 <= i ==> &0 <= i - (s + &1)`] THEN
      DISCH_THEN(K ALL_TAC) THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_ARITH_TAC;
      COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_ARITH_TAC]]);;

(* the column transformation is a homomorphism into F_{0..k-1} *)
let COLUMN_TRANSFORM_HOMOMORPHISM = prove
 (`!k t s. &0 <= k
           ==> group_homomorphism
                 (free_abelian_group s,
                  free_abelian_group {j | &0 <= j /\ j < k})
                 (column_transform k t)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[COLUMN_TRANSFORM_LINEAR; FREE_ABELIAN_GROUP] THEN
  REWRITE_TAC[prove(`!x:int frag. frag_neg x = frag_sub frag_0 x`,
    CONV_TAC FRAG_MODULE)] THEN
  ASM_SIMP_TAC[COLUMN_TRANSFORM_LINEAR] THEN CONV_TAC FRAG_MODULE);;

(* Theorem COHOMOLOGY_CLASS, step 2: the row that cohomology_class makes
   of d_(n+1) g is a valid row over Q with the vector kappa(d_(n+1) g)
   (Lemma "Evaluation" (b)), and the row space of these rows is
   kappa(B_n) *)
let CLASS_BOUNDARIES = prove
 (`!c b n kernel.
     valid_effective (Eff c b) /\ kernel = kernel_with_coordinates (MAP
       (\g. terms_row (combination_terms (differential c n g)) (b
       (n - &1)) (&0)) ((b:int->generator list) n))
     ==> (!g. MEM g (b (n + &1))
              ==> valid_row (list_filter_map (\(i:int,(z:(int#
                int)list,w:(int#
                  int)list)). let x = dot_product w (terms_row
                    (combination_terms (differential c (n + &1) g)) (b
                    n) (&0)) in if x = &0 then NONE else SOME (i,
                    x)) (list_mapi (\i z. (i,
                    z)) (kernel:((int#int)list#(int#int)list)list)))
                    /\ ALL (\e. FST e IN {a | &0 <= a
                    /\ a < list_length kernel}) (list_filter_map
                    (\(i:int,(z:(int#int)list,
                    w:(int#int)list)). let x = dot_product w (terms_row
                    (combination_terms (differential c (n + &1) g)) (b
                    n) (&0)) in if x = &0 then NONE else SOME (i,
                    x)) (list_mapi (\i z. (i,z)) kernel)) /\
                  row_frag (list_filter_map (\(i:int,(z:(int#
                    int)list,w:(int#
                      int)list)). let x = dot_product w (terms_row
                        (combination_terms (differential c (n + &1) g))
                        (b n) (&0)) in if x = &0 then NONE else SOME (i,
                        x)) (list_mapi (\i z. (i,z)) kernel)) =
                  column_transform (list_length kernel) (\a. SND
                    (list_nth kernel a))
                    (frag_extend (\g. frag_of (generator_position g (b
                      n))) (chain_of (differential c (n + &1) g)))) /\
         rows_over ({a | &0 <= a /\ a < list_length kernel}) (MAP (\g.
           list_filter_map (\(i:int,(z:(int#int)list,
           w:(int#int)list)). let x = dot_product w (terms_row
           (combination_terms (differential c (n + &1) g)) (b n) (&0))
           in if x = &0 then NONE else SOME (i,x)) (list_mapi (\i z. (i,
           z)) kernel)) (b (n + &1))) /\
         row_space (MAP (\g. list_filter_map (\(i:int,(z:(int#
           int)list,w:(int#
             int)list)). let x = dot_product w (terms_row
               (combination_terms (differential c (n + &1) g)) (b n)
               (&0)) in if x = &0 then NONE else SOME (i,
               x)) (list_mapi (\i z. (i,z)) kernel)) (b (n + &1))) =
         IMAGE (\x. column_transform (list_length kernel) (\a. SND
           (list_nth kernel a)) (frag_extend (\g. frag_of
           (generator_position g (b n))) x)) (group_image (FST
           (complex_of c) (n + &1),
           FST (complex_of c) n) (SND (complex_of c) (n + &1)))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (fun hk ->
  MP_TAC(SPECL [`c:chain_complex`; `b:int->generator list`; `n:int`]
    CLASS_POSITIONS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "iso") (K ALL_TAC)) THEN
  SUBGOAL_THEN `&0 <= list_length (kernel:((int#int)list#(int#
    int)list)list)` ASSUME_TAC THENL
   [REWRITE_TAC[list_length; INT_POS]; ALL_TAC] THEN
  SUBGOAL_THEN `valid_complex c` ASSUME_TAC THENL
   [ASM_MESON_TAC[valid_effective]; ALL_TAC] THEN
  MP_TAC(ISPECL [`MAP (\g. terms_row (combination_terms (differential c
    n g)) (b (n - &1)) (&0)) ((b:int->generator list) n)`;
    `(kernel:((int#int)list#(int#int)list)list)`; `{j | &0 <= j
    /\ j < list_length ((b:int->generator list) n)}`;
    `list_length (kernel:((int#int)list#(int#int)list)list)`]
    KERNEL_WITH_COORDINATES) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[ALL_MAP; o_DEF; GSYM ALL_MEM] THEN
      X_GEN_TAC `g:generator` THEN DISCH_TAC THEN
      MP_TAC(SPECL [`c:chain_complex`; `b:int->generator list`; `n:int`;
        `g:generator`] DIFFERENTIAL_ROW) THEN
      ASM_SIMP_TAC[];
      ACCEPT_TAC hk;
      REWRITE_TAC[LIST_LENGTH_MAP];
      REFL_TAC];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o el 1 o CONJUNCTS) THEN
  DISCH_THEN(ASSUME_TAC o REWRITE_RULE[rows_over; ALL_MAP; o_DEF]) THEN
  (* the row of one boundary *)
  SUBGOAL_THEN
   `!g. MEM g (b (n + &1))
        ==> valid_row (list_filter_map (\(i:int,(z:(int#int)list,w:(int#
          int)list)). let x = dot_product w (terms_row
            (combination_terms (differential c (n + &1) g))
            ((b:int->generator list) n) (&0)) in if x = &0 then NONE
            else SOME (i,x)) (list_mapi (\i z. (i,
            z)) (kernel:((int#int)list#(int#int)list)list)))
            /\ ALL (\e. FST e IN {a | &0 <= a
            /\ a < list_length kernel}) (list_filter_map (\(i:int,
            (z:(int#int)list,w:(int#int)list)). let x = dot_product w
            (terms_row (combination_terms (differential c (n + &1) g))
            (b n) (&0)) in if x = &0 then NONE else SOME (i,
            x)) (list_mapi (\i z. (i,z)) kernel)) /\
            row_frag (list_filter_map (\(i:int,(z:(int#int)list,w:(int#
              int)list)). let x = dot_product w (terms_row
                (combination_terms (differential c (n + &1) g)) (b n)
                (&0)) in if x = &0 then NONE else SOME (i,
                x)) (list_mapi (\i z. (i,z)) kernel)) =
            column_transform (list_length kernel) (\a. SND
              (list_nth kernel a))
              (frag_extend (\g. frag_of (generator_position g (b n)))
                (chain_of (differential c (n + &1) g)))`
  (LABEL_TAC "row") THENL
   [X_GEN_TAC `g:generator` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`c:chain_complex`; `b:int->generator list`; `n + &1`;
      `g:generator`] DIFFERENTIAL_ROW) THEN
    ASM_REWRITE_TAC[INT_ARITH `(n + &1) - &1 = n`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`(kernel:((int#int)list#(int#int)list)list)`; `&0`;
      `terms_row (combination_terms (differential c (n + &1) g))
         ((b:int->generator list) n) (&0)`] DOT_PRODUCT_ROW) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(fun th -> MP_TAC th THEN MATCH_MP_TAC MONO_ALL THEN
        SIMP_TAC[]);
      ALL_TAC] THEN
    REWRITE_TAC[GSYM list_mapi; INT_ADD_LID; INT_SUB_RZERO] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [FIRST_ASSUM(fun th -> MP_TAC th THEN MATCH_MP_TAC MONO_ALL THEN
        REWRITE_TAC[IN_ELIM_THM] THEN NO_TAC) ORELSE
      (FIRST_X_ASSUM(fun th -> MP_TAC th THEN MATCH_MP_TAC MONO_ALL THEN
        REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[]));
      ASM_SIMP_TAC[FRAG_EQ; FUN_EQ_THM; COLUMN_TRANSFORM_COEFF] THEN
      GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
      MATCH_ACCEPT_TAC FRAG_DOT_SYM];
    ALL_TAC] THEN
  USE_THEN "row" (fun th -> REWRITE_TAC[th]) THEN
  SUBGOAL_THEN `rows_over ({a | &0 <= a
    /\ a < list_length (kernel:((int#int)list#(int#int)list)list)}) (MAP
    (\g. list_filter_map (\(i:int,(z:(int#int)list,
    w:(int#int)list)). let x = dot_product w (terms_row
    (combination_terms (differential c (n + &1) g)) ((b:int->generator
    list) n) (&0)) in if x = &0 then NONE else SOME (i,
    x)) (list_mapi (\i z. (i,
    z)) kernel)) (b (n + &1)))` ASSUME_TAC THENL
   [REWRITE_TAC[rows_over; ALL_MAP; o_DEF] THEN
    GEN_REWRITE_TAC I [GSYM ALL_MEM] THEN
    USE_THEN "row" (fun th -> SIMP_TAC[th]);
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(SUBST1_TAC o CONJUNCT1 o MATCH_MP ROW_SPACE_OVER) THEN
  (* B_n is generated by the d_(n+1) g *)
  REWRITE_TAC[group_image] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP
    EFFECTIVE_COMPLEX_GROUP th]) THEN
  REWRITE_TAC[GSYM IMAGE_o] THEN
  GEN_REWRITE_TAC (RAND_CONV o RAND_CONV)
    [GSYM FREE_ABELIAN_GENERATED_CARRIER] THEN
  W(fun (_,w) -> let f = lhand(rand w) in
    MP_TAC(ISPECL [`free_abelian_group (set_of_list
       ((b:int->generator list) (n + &1)))`;
       `free_abelian_group ({a | &0 <= a
         /\
         a < list_length (kernel:((int#int)list#(int#int)list)list)})`;
       f; `IMAGE frag_of (set_of_list ((b:int->generator list)
         (n + &1)))`]
       SUBGROUP_GENERATED_BY_HOMOMORPHIC_IMAGE)) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[o_DEF] THEN
      MATCH_MP_TAC(REWRITE_RULE[o_DEF] GROUP_HOMOMORPHISM_COMPOSE) THEN
      EXISTS_TAC `free_abelian_group ({j | &0 <= j
        /\ j < list_length ((b:int->generator list) n)})` THEN
        CONJ_TAC THENL
       [MATCH_MP_TAC(REWRITE_RULE[o_DEF]
         GROUP_HOMOMORPHISM_COMPOSE) THEN
        EXISTS_TAC `free_abelian_group (set_of_list
          ((b:int->generator list) n))` THEN CONJ_TAC THENL
         [MP_TAC(SPECL [`c:chain_complex`; `n + &1`]
            COMPLEX_OF_HOMOMORPHISM) THEN
          FIRST_ASSUM(fun th -> ASM_REWRITE_TAC[ETA_AX;
            INT_ARITH `(n + &1) - &1 = n`;
            MATCH_MP EFFECTIVE_COMPLEX_GROUP th]);
          USE_THEN "iso" (MP_TAC o MATCH_MP
            GROUP_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
          FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP
            EFFECTIVE_COMPLEX_GROUP
            th])];
        ASM_SIMP_TAC[COLUMN_TRANSFORM_HOMOMORPHISM]];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE;
        FRAG_OF_IN_FREE_ABELIAN_GROUP]];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM; MEM_MAP; IN_SET_OF_LIST;
    o_THM; SND_COMPLEX_OF; FRAG_EXTEND_OF] THEN
  X_GEN_TAC `y:int frag` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `r:(int#int)list` (CONJUNCTS_THEN2
      (X_CHOOSE_THEN `x:generator` STRIP_ASSUME_TAC) SUBST1_TAC)) THEN
    EXISTS_TAC `frag_of (x:generator)` THEN
    ASM_SIMP_TAC[FRAG_EXTEND_OF] THEN
    USE_THEN "row" (fun th -> ASM_SIMP_TAC[th]) THEN
    EXISTS_TAC `x:generator` THEN ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `z:generator frag` (CONJUNCTS_THEN2
      SUBST1_TAC (X_CHOOSE_THEN `x:generator` STRIP_ASSUME_TAC))) THEN
    ASM_REWRITE_TAC[FRAG_EXTEND_OF] THEN
    EXISTS_TAC `list_filter_map (\(i:int,(z:(int#int)list,w:(int#
      int)list)). let x = dot_product w (terms_row (combination_terms
        (differential c (n + &1) x)) ((b:int->generator list) n) (&0))
        in if x = &0 then NONE else SOME (i,x)) (list_mapi (\i z. (i,
        z)) (kernel:((int#int)list#(int#int)list)list))` THEN
        CONJ_TAC THENL
     [EXISTS_TAC `x:generator` THEN ASM_REWRITE_TAC[];
      USE_THEN "row" (fun th -> ASM_SIMP_TAC[th])]])));;

(* the row space of a list of rows is a subgroup that contains the
   vectors of the rows *)
let ROW_SPACE_GROUP = prove
 (`!rows. frag_0 IN row_space rows /\
          (!x. x IN row_space rows ==> frag_neg x IN row_space rows) /\
          (!x y. x IN row_space rows /\ y IN row_space rows
                 ==> frag_add x y IN row_space rows) /\
          (!r. MEM r rows ==> row_frag r IN row_space rows)`,
  GEN_TAC THEN REWRITE_TAC[row_space] THEN
  ABBREV_TAC `G = subgroup_generated (free_abelian_group (:int))
                    {row_frag r | MEM r rows}` THEN
  SUBGOAL_THEN `group_id G = frag_0 /\ group_inv G = frag_neg /\
                group_mul G = (frag_add:int frag->int frag->int frag)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN
     REWRITE_TAC[SUBGROUP_GENERATED; FREE_ABELIAN_GROUP];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[GROUP_ID];
    ASM_MESON_TAC[GROUP_INV];
    ASM_MESON_TAC[GROUP_MUL];
    REPEAT STRIP_TAC THEN EXPAND_TAC "G" THEN
    MATCH_MP_TAC SUBGROUP_GENERATED_INC THEN
    REWRITE_TAC[FREE_ABELIAN_GROUP; SUBSET; IN_ELIM_THM;
      SUBSET_UNIV] THEN
    ASM_MESON_TAC[]]);;

(* in a list whose first components are pairwise different, an element
   is determined by its first component *)
let PAIRWISE_DISTINCT_FST = prove
 (`!l (x:A#B) y.
     PAIRWISE (\x y. ~(FST x = FST y)) l /\ MEM x l /\ MEM y l /\
     FST x = FST y
     ==> x = y`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[PAIRWISE; MEM; GSYM ALL_MEM] THEN
  ASM_MESON_TAC[]);;

(* Theorem COHOMOLOGY_CLASS, step 4: if m divides the pivots in column
   j, it divides the coefficient at j of every element of D *)
let PIVOT_ROWS_COLUMN = prove
 (`!pivots j m.
     (!a. MEM (j,a) pivots ==> m divides a)
     ==> !y. y IN row_space (MAP (\(j:int,a:int). [j,a]) (pivots:(int#
       int)list)) ==> (dest_frag y j == &0) (mod m)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[row_space] THEN
  MATCH_MP_TAC SUBGROUP_GENERATED_INDUCT THEN
  REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; DEST_FRAG_0;
    DEST_FRAG_NEG;
    DEST_FRAG_ADD; MEM_MAP; EXISTS_PAIR_THM] THEN
  CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[row_frag; DEST_FRAG_ADD; DEST_FRAG_CMUL;
      DEST_FRAG_OF;
      DEST_FRAG_0] THEN
    ASM_CASES_TAC `j:int = p1` THEN
    ASM_REWRITE_TAC[INT_MUL_RZERO; INT_ADD_RID; INT_MUL_RID] THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `p2:int`) THEN
      ASM_REWRITE_TAC[] THEN INTEGER_TAC;
      INTEGER_TAC];
    INTEGER_TAC;
    INTEGER_TAC;
    INTEGER_TAC]);;

(* Theorem COHOMOLOGY_CLASS, step 4: if all pivots are 1 or -1, D is
   F_J for the set J of their columns *)
let PIVOT_ROWS_UNIT = prove
 (`!pivots.
     ALL (\(j:int,a:int). a = &1 \/ a = -- &1) pivots
     ==> row_space (MAP (\(j:int,a:int). [j,a]) (pivots:(int#
       int)list)) =
         group_carrier (free_abelian_group {j | ?a. MEM (j,a) pivots})`,
  GEN_TAC THEN REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
  CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN DISCH_TAC THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; row_space] THEN
    MATCH_MP_TAC SUBGROUP_GENERATED_INDUCT THEN
    REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; MEM_MAP;
      EXISTS_PAIR_THM;
      FRAG_SUPPORT_0; FRAG_SUPPORT_NEG; EMPTY_SUBSET] THEN
    CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[row_frag] THENL
     [MP_TAC(ISPECL [`p2:int`; `frag_of (p1:int)`]
       FRAG_SUPPORT_CMUL) THEN
      REWRITE_TAC[FRAG_SUPPORT_OF; prove(`!x:int frag. frag_add x
        frag_0 = x`,
        CONV_TAC FRAG_MODULE)] THEN
      REWRITE_TAC[SUBSET; IN_SING; IN_ELIM_THM] THEN ASM_MESON_TAC[];
      MP_TAC(ISPECL [`x:int frag`; `y:int frag`] FRAG_SUPPORT_ADD) THEN
      ASM SET_TAC[]];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [SUBSET] THEN
  REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN
  MATCH_MP_TAC FRAG_INDUCTION THEN REWRITE_TAC[IN_ELIM_THM] THEN
  REWRITE_TAC[ROW_SPACE_GROUP] THEN CONJ_TAC THENL
   [X_GEN_TAC `i:int` THEN DISCH_THEN(X_CHOOSE_TAC `a:int`) THEN
    SUBGOAL_THEN `row_frag [i,a] IN row_space (MAP (\(j:int,a:int). [j,
      a]) (pivots:(int#int)list))` MP_TAC THENL
     [MATCH_MP_TAC(el 3 (CONJUNCTS (SPEC_ALL ROW_SPACE_GROUP))) THEN
      REWRITE_TAC[MEM_MAP; EXISTS_PAIR_THM] THEN
      CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`i:int`; `a:int`]) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[row_frag] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THENL
     [SUBGOAL_THEN `frag_of (i:int) =
        frag_add (frag_cmul (&1) (frag_of i)) frag_0` SUBST1_TAC THENL
       [CONV_TAC FRAG_MODULE; ASM_REWRITE_TAC[]];
      SUBGOAL_THEN `frag_of (i:int) =
        frag_neg (frag_add (frag_cmul (-- &1) (frag_of i)) frag_0)`
      SUBST1_TAC THENL
       [CONV_TAC FRAG_MODULE; ASM_SIMP_TAC[ROW_SPACE_GROUP]]];
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `frag_sub c1 c2 = frag_add c1 (frag_neg c2):int frag`
    SUBST1_TAC THENL
     [CONV_TAC FRAG_MODULE; ASM_SIMP_TAC[ROW_SPACE_GROUP]]]);;

(* Theorem COHOMOLOGY_CLASS, the torsion case, the choice: the head
   (j, m) of the sorted list of the (j, |a|) for the pivots (j, a) with
   |a| > 1 has m >= 2 and comes from a pivot (j, a) with |a| = m *)
let CLASS_TORSION_CHOICE = prove
 (`!pivots j m rest.
     list_stable_sort (\(j1:int,a:int) (j2:int,b:int). compare_int a b)
       (list_filter_map (\(j:int,a:int).
          if absolute_int a > &1 then SOME (j,absolute_int a) else NONE)
          (pivots:(int#int)list)) = CONS (j,m) rest
     ==> &2 <= m /\ ?a. MEM (j,a) pivots /\ abs a = m`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `trs = list_stable_sort (\(j1:int,a:int) (j2:int,
    b:int). compare_int a b) (list_filter_map (\(j:int,
    a:int). if absolute_int a > &1 then SOME (j,
    absolute_int a) else NONE) (pivots:(int#int)list))` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!i:int a:int. MEM (i,a) (trs:(int#int)list) <=>
          ?a0. MEM (i,a0) (pivots:(int#
            int)list) /\ absolute_int a0 > &1 /\
               a = absolute_int a0`
  (LABEL_TAC "mt") THENL
   [EXPAND_TAC "trs" THEN REPEAT GEN_TAC THEN
    W(fun (_,w) -> let l = rand(rand(lhand w)) in
      MP_TAC(ISPECL [rator(rand(lhand w)) |> rand;
        l] LIST_STABLE_SORT)) THEN
    DISCH_THEN(MP_TAC o CONJUNCT2 o MATCH_MP LIST_PERMUTATION_SYM_MEM o
      CONJUNCT1) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[MEM_LIST_FILTER_MAP; EXISTS_PAIR_THM] THEN
    CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
    REWRITE_TAC[prove(`!b x y:A. (if b then SOME x else NONE) = SOME y
      <=>
                                 b /\ x = y`,
      REPEAT GEN_TAC THEN COND_CASES_TAC THEN
      REWRITE_TAC[distinctness "option"; injectivity "option"])] THEN
    REWRITE_TAC[PAIR_EQ] THEN MESON_TAC[];
    ALL_TAC] THEN
  USE_THEN "mt" (MP_TAC o SPECL [`j:int`; `m:int`]) THEN
  REWRITE_TAC[ASSUME `trs = CONS (j:int,m:int) rest`; MEM] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:int` STRIP_ASSUME_TAC) THEN
  CONJ_TAC THENL
   [ALL_TAC; EXISTS_TAC `a:int` THEN ASM_REWRITE_TAC[]] THEN
  UNDISCH_TAC `absolute_int a > &1` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[absolute_int; negate_int] THEN INT_ARITH_TAC);;

(* Theorem COHOMOLOGY_CLASS, the free case: if no pivot has |a| > 1, all
   pivots are 1 or -1 *)
let CLASS_UNITS = prove
 (`!pivots.
     ALL (\(j:int,a:int). ~(a = &0)) pivots /\
     list_stable_sort (\(j1:int,a:int) (j2:int,b:int). compare_int a b)
       (list_filter_map (\(j:int,a:int).
          if absolute_int a > &1 then SOME (j,absolute_int a) else NONE)
          (pivots:(int#int)list)) = []
     ==> ALL (\(j:int,a:int). a = &1 \/ a = -- &1) pivots`,
  GEN_TAC THEN
  ABBREV_TAC `trs = list_stable_sort (\(j1:int,a:int) (j2:int,
    b:int). compare_int a b) (list_filter_map (\(j:int,
    a:int). if absolute_int a > &1 then SOME (j,
    absolute_int a) else NONE) (pivots:(int#int)list))` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!i:int a:int. MEM (i,a) (trs:(int#int)list) <=>
          ?a0. MEM (i,a0) (pivots:(int#
            int)list) /\ absolute_int a0 > &1 /\
               a = absolute_int a0`
  (LABEL_TAC "mt") THENL
   [EXPAND_TAC "trs" THEN REPEAT GEN_TAC THEN
    W(fun (_,w) -> let l = rand(rand(lhand w)) in
      MP_TAC(ISPECL [rator(rand(lhand w)) |> rand;
        l] LIST_STABLE_SORT)) THEN
    DISCH_THEN(MP_TAC o CONJUNCT2 o MATCH_MP LIST_PERMUTATION_SYM_MEM o
      CONJUNCT1) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[MEM_LIST_FILTER_MAP; EXISTS_PAIR_THM] THEN
    CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
    REWRITE_TAC[prove(`!b x y:A. (if b then SOME x else NONE) = SOME y
      <=>
                                 b /\ x = y`,
      REPEAT GEN_TAC THEN COND_CASES_TAC THEN
      REWRITE_TAC[distinctness "option"; injectivity "option"])] THEN
    REWRITE_TAC[PAIR_EQ] THEN MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
  CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
  MAP_EVERY X_GEN_TAC [`i:int`; `a0:int`] THEN DISCH_TAC THEN
  USE_THEN "mt" (MP_TAC o SPECL [`i:int`; `absolute_int a0`]) THEN
  REWRITE_TAC[ASSUME `trs:(int#int)list = []`; MEM;
    NOT_EXISTS_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `a0:int`) THEN
  SUBGOAL_THEN `~(a0 = &0)` MP_TAC THENL
   [UNDISCH_TAC `ALL (\(j:int,a:int). ~(a = &0)) pivots` THEN
    REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
    CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[absolute_int; negate_int] THEN INT_ARITH_TAC);;

(* Theorem COHOMOLOGY_CLASS, the free case, the choice: if all pivots
   are 1 or -1, then D is F_Q when every column is the column of a
   pivot, and otherwise the first column j that is not has
   Theta(y)_j = 0 for y in D *)
let CLASS_FREE_CHOICE = prove
 (`!k pivots.
     &0 <= k /\
     ALL (\(j,a). j IN {j | &0 <= j /\ j < k} /\ ~(a = &0)) pivots /\
     ALL (\(j:int,a:int). a = &1 \/ a = -- &1) pivots
     ==> (FILTER (\j. ~list_mem_assoc j pivots) (list_init k (\j. j)) =
          []
          ==> row_space (MAP (\(j:int,a:int). [j,a]) pivots) =
              group_carrier
                (free_abelian_group {j | &0 <= j /\ j < k})) /\
         (!j rest.
            FILTER (\j. ~list_mem_assoc j pivots)
              (list_init k (\j. j)) =
            CONS j rest
            ==> (&0 <= j /\ j < k) /\
                !y. y IN row_space (MAP (\(j:int,a:int). [j,a]) pivots)
                    ==> dest_frag y j = &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i a. MEM (i,a) pivots ==> (&0 <= i /\ i < k)
    /\ ~(a = &0)`
  (LABEL_TAC "pv") THENL
   [UNDISCH_TAC `ALL (\(j,a). j IN {j | &0 <= j /\ j < k} /\ ~(a = &0))
      (pivots:(int#int)list)` THEN
    REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
    CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
    REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> let dj = MATCH_MP PIVOT_ROWS_UNIT th in
    CONJ_TAC THENL
     [DISCH_TAC THEN REWRITE_TAC[dj] THEN
      AP_TERM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `i:int` THEN
      EQ_TAC THENL
       [STRIP_TAC THEN USE_THEN "pv" (MP_TAC o SPECL [`i:int`;
         `a:int`]) THEN
        ASM_SIMP_TAC[];
        DISCH_TAC THEN
        UNDISCH_TAC `FILTER (\j. ~list_mem_assoc j (pivots:(int#
          int)list)) (list_init k (\j:int. j)) = []` THEN
        DISCH_THEN(MP_TAC o AP_TERM `MEM (i:int)`) THEN
        ASM_REWRITE_TAC[MEM_FILTER; MEM; MEM_LIST_INIT_ID;
          list_mem_assoc; GSYM EX_MEM; EXISTS_PAIR_THM] THEN
        MESON_TAC[]];
      REPEAT GEN_TAC THEN
      DISCH_THEN(MP_TAC o AP_TERM `MEM (j:int)`) THEN
      REWRITE_TAC[MEM_FILTER; MEM; MEM_LIST_INIT_ID;
        list_mem_assoc; GSYM EX_MEM; EXISTS_PAIR_THM;
          NOT_EXISTS_THM] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL [`pivots:(int#int)list`; `j:int`; `&0:int`]
        PIVOT_ROWS_COLUMN) THEN
      ANTS_TAC THENL [ASM_MESON_TAC[FST]; ALL_TAC] THEN
      REWRITE_TAC[INTEGER_RULE `(x == y) (mod &0) <=> x = y`]]));;

(* Theorem COHOMOLOGY_CLASS, step 5: the fold of cohomology_class adds
   the rows w_i with the coefficients of a row l, so it makes a valid row
   with the vector sum_i l_i w_i *)
let COCYCLE_FOLD = prove
 (`!kernel l acc.
     valid_row acc /\
     ALL (\p:(int#int)list#(int#int)list. valid_row (SND p)) kernel /\
     ALL (\e. &0 <= FST e /\ FST e < list_length kernel) l
     ==> valid_row (list_fold_left (\acc (i:int,x:int). let (z:(int#
       int)list),(w:(int#int)list) = list_nth (kernel:((int#int)list#
         (int#int)list)list) i in add_scaled_row acc x w) acc l) /\
         row_frag (list_fold_left (\acc (i:int,x:int). let (z:(int#
           int)list),(w:(int#
             int)list) = list_nth kernel i in add_scaled_row acc x
               w) acc l) =
         frag_add (row_frag acc) (rows_map (MAP SND kernel)
           (row_frag l))`,
  GEN_TAC THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[list_fold_left; row_frag; rows_map; FRAG_EXTEND_0] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  SPEC_TAC(`h:int#int`,`h:int#
    int`) THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`i:int`; `x:int`; `acc:(int#int)list`] THEN
  REWRITE_TAC[ALL; list_fold_left] THEN STRIP_TAC THEN
  CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
  MP_TAC(ISPEC `list_nth (kernel:((int#int)list#(int#int)list)list) i`
    PAIR_SURJECTIVE) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`z:(int#int)list`; `w:(int#int)list`] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[FST]) THEN
  SUBGOAL_THEN `valid_row w` ASSUME_TAC THENL
   [UNDISCH_TAC `ALL (\p:(int#int)list#(int#int)list. valid_row (SND p))
      kernel` THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN
    DISCH_THEN(MP_TAC o SPEC `list_nth (kernel:((int#int)list#(int#
      int)list)
      list) i`) THEN
    ASM_SIMP_TAC[LIST_NTH_MEM];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `add_scaled_row acc x w`) THEN
  ASM_SIMP_TAC[ADD_SCALED_ROW] THEN DISCH_THEN(K ALL_TAC) THEN
  REWRITE_TAC[row_frag; rows_map; FRAG_EXTEND_ADD; FRAG_EXTEND_CMUL;
    FRAG_EXTEND_OF; FST; SND] THEN
  ASM_SIMP_TAC[LIST_NTH_MAP] THEN REWRITE_TAC[GSYM rows_map] THEN
  CONV_TAC FRAG_MODULE);;

(* Theorem COHOMOLOGY_CLASS, step 5: the dot product with sum_a y_a w_a
   is the dot product of y with the coordinates kappa *)
let ROWS_MAP_DOT = prove
 (`!kernel y z.
     y IN group_carrier (free_abelian_group ({a | &0 <= a
       /\ a < list_length (kernel:((int#int)list#(int#int)list)list)}))
     ==> frag_dot (rows_map (MAP SND kernel) y) z =
         frag_dot y (column_transform (list_length kernel) (\a. SND
           (list_nth kernel a)) z)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN
  SPEC_TAC(`y:int frag`,`y:int frag`) THEN
  MATCH_MP_TAC FRAG_INDUCTION THEN
  REWRITE_TAC[rows_map; FRAG_EXTEND_0; FRAG_EXTEND_OF; FRAG_EXTEND_SUB;
    FRAG_DOT_CLAUSES; IN_ELIM_THM] THEN
  SIMP_TAC[] THEN X_GEN_TAC `a:int` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[LIST_NTH_MAP; LIST_LENGTH_MAP; COLUMN_TRANSFORM_COEFF;
    list_length; INT_POS] THEN
  MATCH_ACCEPT_TAC FRAG_DOT_SYM);;

(* the cochain whose value at an element g of the basis of degree n is
   the entry of a valid row r at the position of g: gamma_v(x) is
   r . pi_n x on C_n *)
let COCHAIN_ROW = prove
 (`!c b n r v.
     valid_effective (Eff c b) /\ valid_row r /\
     (!g. MEM g ((b:int->generator list) n)
          ==> v g = row_entry r (generator_position g (b n)))
     ==> !x. x IN group_carrier (FST (complex_of c) n)
             ==> cochain_frag v x =
                 frag_dot (row_frag r)
                   (frag_extend (\g. frag_of (generator_position g
                      (b n))) x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP
    EFFECTIVE_COMPLEX_GROUP th; FREE_ABELIAN_GROUP; IN_ELIM_THM]) THEN
  MATCH_MP_TAC FRAG_INDUCTION THEN
  REWRITE_TAC[COCHAIN_FRAG_CLAUSES; FRAG_EXTEND_0; FRAG_EXTEND_OF;
    FRAG_EXTEND_SUB; FRAG_DOT_CLAUSES; IN_SET_OF_LIST] THEN
  ASM_SIMP_TAC[ROW_ENTRY]);;

(* Theorem COHOMOLOGY_CLASS, the free case, step 5: gamma_v(x) = c . pi_n x
   = Theta(kappa(x))_j, for the row c of the fold over t j *)
let CLASS_COCHAIN = prove
 (`!c b n kernel t j v.
     valid_effective (Eff c b) /\ kernel = kernel_with_coordinates (MAP
       (\g. terms_row (combination_terms (differential c n g)) (b
       (n - &1)) (&0)) ((b:int->generator list) n)) /\
     &0 <= j /\ j < list_length (kernel:((int#int)list#(int#
       int)list)list) /\ rows_over ({a | &0 <= a
         /\ a < list_length kernel}) [t j] /\
     (!g. MEM g (b n)
          ==> v g = row_entry (list_fold_left (\acc (i:int,
                        x:int). let (z:(int#int)list),
                        (w:(int#int)list) = list_nth kernel i in
                        add_scaled_row acc x w) [] (t j))
                         (generator_position g (b n)))
     ==> !x. x IN group_carrier (FST (complex_of c) n)
             ==> (cochain_frag v x =
                  dest_frag (column_transform (list_length kernel) t
                    (column_transform (list_length kernel) (\a. SND
                      (list_nth kernel a)) (frag_extend (\g. frag_of
                      (generator_position g (b n))) x))) j)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (fun hk ->
  MP_TAC(ISPECL [`MAP (\g. terms_row (combination_terms (differential c
    n g)) (b (n - &1)) (&0)) ((b:int->generator list) n)`;
    `(kernel:((int#int)list#(int#int)list)list)`; `{j | &0 <= j
    /\ j < list_length ((b:int->generator list) n)}`;
    `list_length (kernel:((int#int)list#(int#int)list)list)`]
    KERNEL_WITH_COORDINATES) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[ALL_MAP; o_DEF; GSYM ALL_MEM] THEN
      X_GEN_TAC `g:generator` THEN DISCH_TAC THEN
      MP_TAC(SPECL [`c:chain_complex`; `b:int->generator list`; `n:int`;
        `g:generator`] DIFFERENTIAL_ROW) THEN
      ASM_SIMP_TAC[];
      ACCEPT_TAC hk;
      REWRITE_TAC[LIST_LENGTH_MAP];
      REFL_TAC];
    ALL_TAC]) STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(MP_TAC o el 1 o CONJUNCTS) THEN
  DISCH_THEN(ASSUME_TAC o REWRITE_RULE[rows_over; ALL_MAP; o_DEF]) THEN
  UNDISCH_TAC `rows_over ({a | &0 <= a /\ a < list_length (kernel:((int#
    int)list#(int#int)list)list)}) [t (j:int)]` THEN
  REWRITE_TAC[rows_over; ALL] THEN STRIP_TAC THEN
  (* the row of the fold *)
  MP_TAC(ISPECL [`(kernel:((int#int)list#(int#
    int)list)list)`; `(t:int->(int#int)list) j`; `[]:(int#int)list`]
    COCYCLE_FOLD) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[valid_row; MAP; STRICTLY_SORTED_BY_CLAUSES; ALL];
      FIRST_ASSUM(fun th -> MP_TAC th THEN MATCH_MP_TAC MONO_ALL THEN
        SIMP_TAC[] THEN NO_TAC);
      UNDISCH_TAC `ALL (\e. FST e IN {a | &0 <= a
        /\ a < list_length (kernel:((int#int)list#(int#int)list)list)})
        ((t:int->(int#int)list) j)` THEN
      MATCH_MP_TAC MONO_ALL THEN REWRITE_TAC[IN_ELIM_THM]];
    ALL_TAC] THEN
  ABBREV_TAC `ch = list_fold_left (\acc (i:int,x:int). let (z:(int#
    int)list),(w:(int#int)list) = list_nth (kernel:((int#int)list#(int#
      int)list)list) i in add_scaled_row acc x w) [] ((t:int->(int#
        int)list) j)` THEN
  REWRITE_TAC[row_frag; prove(`!x:int frag. frag_add frag_0 x = x`,
    CONV_TAC FRAG_MODULE)] THEN
  STRIP_TAC THEN
  (* gamma_v(x) = c . pi_n x *)
  MP_TAC(SPECL [`c:chain_complex`; `b:int->generator list`; `n:int`;
    `ch:(int#int)list`; `v:generator->int`] COCHAIN_ROW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  X_GEN_TAC `x:generator frag` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:generator frag`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  W(fun (_,w) -> MP_TAC(ISPECL [`(kernel:((int#int)list#(int#
    int)list)list)`; `row_frag ((t:int->(int#int)list) j)`;
    rand(lhand w)] ROWS_MAP_DOT)) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC ROW_FRAG_OVER THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[COLUMN_TRANSFORM_COEFF; list_length; INT_POS] THEN
  MATCH_ACCEPT_TAC FRAG_DOT_SYM);;

(* the boundaries are cycles, and if every cycle is a boundary, H_n is
   trivial *)
let CLASS_HOMOLOGY_TRIVIAL = prove
 (`!c n.
     valid_complex c
     ==> group_image (FST (complex_of c) (n + &1),
       FST (complex_of c) n) (SND (complex_of c) (n + &1)) SUBSET
       group_kernel (FST (complex_of c) n,
       FST (complex_of c) (n - &1)) (SND (complex_of c) n) /\
         (group_kernel (FST (complex_of c) n,
           FST (complex_of c) (n - &1)) (SND (complex_of c) n) SUBSET
           group_image (FST (complex_of c) (n + &1),
           FST (complex_of c) n) (SND (complex_of c) (n + &1))
          ==> trivial_group (complex_homology (complex_of c) n))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP GROUP_COMPLEX_COMPLEX_OF) THEN
  MP_TAC(ISPEC `complex_of c` PAIR_SURJECTIVE) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`C:int->(generator frag)group`;
    `d:int->generator frag->generator frag`] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[group_complex; complex_homology] THEN STRIP_TAC THEN
  ABBREV_TAC `Z = group_kernel ((C:int->(generator frag)group) n,
                                C (n - &1)) (d n)` THEN
  ABBREV_TAC `B = group_image ((C:int->(generator frag)group) (n + &1),
                               C n) (d (n + &1))` THEN
  SUBGOAL_THEN `(B:generator frag->bool) SUBSET Z` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["B"; "Z"] THEN
    REWRITE_TAC[group_image; group_kernel; SUBSET; FORALL_IN_IMAGE;
      IN_ELIM_THM] THEN
    X_GEN_TAC `y:generator frag` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`n + &1`; `y:generator frag`]) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `n + &1` o check (fun th ->
      can (find_term ((=) `group_homomorphism:(generator frag)group #
        (generator frag)group->(generator frag->generator frag)->bool`))
      (concl th))) THEN
    REWRITE_TAC[INT_ARITH `(n + &1) - &1 = n /\ (n + &1) - &2 = n - &1`]
    THEN ASM_SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(Z:generator frag->bool) subgroup_of
                  (C:int->(generator frag)group) n /\
                (B:generator frag->bool) subgroup_of C n`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["B"; "Z"] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBGROUP_GROUP_KERNEL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC SUBGROUP_GROUP_IMAGE THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `n + &1` o check (fun th ->
        can (find_term ((=) `group_homomorphism:(generator frag)group #
          (generator frag)group->(generator frag->generator
            frag)->bool`))
        (concl th))) THEN
      REWRITE_TAC[INT_ARITH `(n + &1) - &1 = n`]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(B:generator frag->bool) normal_subgroup_of
                subgroup_generated ((C:int->(generator frag)group) n) Z`
  ASSUME_TAC THENL
   [W(fun (_,w) -> MP_TAC(ISPECL [rand w; lhand w]
      ABELIAN_GROUP_NORMAL_SUBGROUP)) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC ABELIAN_SUBGROUP_GENERATED THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC SUBGROUP_OF_SUBGROUP_GENERATED THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[TRIVIAL_QUOTIENT_GROUP_EQ;
    CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  ASM SET_TAC[]);;

(* the match on a combination takes its terms *)
let MATCH_COMBINATION_TERMS = prove
 (`!x (f:(int#generator)list->A).
     (match x with Cmbn m terms -> f terms) = f (combination_terms x)`,
  GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `x:combination` (cases "combination")) THEN
  REWRITE_TAC[combination_terms] THEN GEN_TAC THEN
  CONV_TAC(ONCE_DEPTH_CONV MATCH_CONV) THEN
  REWRITE_TAC[injectivity "combination"] THEN
  CONV_TAC(TOP_DEPTH_CONV UNWIND_CONV) THEN REWRITE_TAC[]);;

(* the Smith homology group is Ab 0 [] only when H_n is trivial *)
let EQUAL_ZERO_GROUP_TRIVIAL = prove
 (`!e n.
     valid_effective e /\
     equal_abelian_group (smith_homology_group e n) (Ab (&0) [])
     ==> trivial_group
           (complex_homology (complex_of (effective_complex e)) n)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  DISCH_THEN(MP_TAC o SPEC `n:int` o
    MATCH_MP TERZO_COMPLEX_HOMOLOGY) THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  UNDISCH_TAC `equal_abelian_group (smith_homology_group e n)
    (Ab (&0) [])` THEN
  SPEC_TAC(`smith_homology_group e n`,`a:abelian_group`) THEN
  MATCH_MP_TAC abelian_group_INDUCT THEN
  MAP_EVERY X_GEN_TAC [`r:int`; `ts:int list`] THEN
  REWRITE_TAC[equal_abelian_group] THEN
  CONV_TAC(ONCE_DEPTH_CONV MATCH_CONV) THEN
  REWRITE_TAC[injectivity "abelian_group"] THEN
  CONV_TAC(TOP_DEPTH_CONV UNWIND_CONV) THEN
  STRUCT_CASES_TAC(ISPEC `ts:int list` list_CASES) THEN
  REWRITE_TAC[COMPARE_LIST; INT_ARITH `~(&1:int = &0)`] THEN
  DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN(SUBST1_TAC o SYM o
    MATCH_MP ISOMORPHIC_GROUP_TRIVIALITY) THEN
  REWRITE_TAC[group_of; TRIVIAL_PRODUCT_GROUP; IN_ELIM_THM; LENGTH;
    NUM_OF_INT_OF_NUM; ADD_CLAUSES; LT]);;

(* dot products with vectors that are congruent modulo m are congruent
   modulo m *)
let FRAG_DOT_CONGRUENT = prove
 (`!m x r s.
     (!i. (dest_frag r i == dest_frag s i) (mod m))
     ==> (frag_dot x r == frag_dot x s) (mod m)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`\x. (frag_dot x r == frag_dot x s) (mod m)`; `(:int)`]
    FRAG_INDUCTION) THEN
  REWRITE_TAC[SUBSET_UNIV; IN_UNIV; FRAG_DOT_CLAUSES] THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [INTEGER_TAC; ALL_TAC] THEN
  REPEAT GEN_TAC THEN INTEGER_TAC);;

(* the matrix of d_(n+1) has as many columns as the basis of degree n *)
let DIFFERENTIAL_MATRIX_NEXT = prove
 (`!c b n.
     differential_matrix (Eff c b) (n + &1) =
     Mtrx (list_length ((b:int->generator list) n))
       (matrix_rows (differential_matrix (Eff c b) (n + &1)))`,
  REWRITE_TAC[differential_matrix; LET_DEF; LET_END_DEF; basis;
    matrix_rows; INT_ARITH `(n + &1) - &1 = n`]);;

(* Theorem COHOMOLOGY_CLASS, steps 1 to 3 with pi_n: the column
   transformation Theta of the exact diagonalization of the matrix of
   d_(n+1) is an automorphism of F_P, its pivots have their columns in P,
   nonzero entries and pairwise different columns, and a chain x of C_n
   is a boundary exactly when Theta(pi_n x) is in D *)
let DIAGONALIZED_BOUNDARIES = prove
 (`!c b n.
     valid_effective (Eff c b)
     ==> group_isomorphism
           (free_abelian_group {j | &0 <= j /\ j < list_length (b n)},
            free_abelian_group {j | &0 <= j /\ j < list_length (b n)})
           (column_transform (list_length ((b:int->generator list) n))
              (SND (diagonalize_with_columns (&0)
                      (differential_matrix (Eff c b) (n + &1))))) /\
         ALL (\(j,a). j IN {j | &0 <= j /\ j < list_length (b n)} /\
                      ~(a = &0))
           (FST (diagonalize_with_columns (&0)
                   (differential_matrix (Eff c b) (n + &1)))) /\
         PAIRWISE (\x y. ~(FST x = FST y))
           (FST (diagonalize_with_columns (&0)
                   (differential_matrix (Eff c b) (n + &1)))) /\
         (!x. x IN group_carrier (FST (complex_of c) n)
              ==> (x IN group_image (FST (complex_of c) (n + &1),
                                     FST (complex_of c) n)
                          (SND (complex_of c) (n + &1)) <=>
                   column_transform (list_length (b n))
                     (SND (diagonalize_with_columns (&0)
                             (differential_matrix (Eff c b) (n + &1))))
                     (frag_extend (\g. frag_of (generator_position g
                                                  (b n))) x) IN
                   row_space (MAP (\(j:int,a:int). [j,a])
                     (FST (diagonalize_with_columns (&0)
                             (differential_matrix (Eff c b)
                                (n + &1)))))))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`c:chain_complex`; `b:int->generator list`; `n + &1`]
    DIFFERENTIAL_MATRIX) THEN
  ASM_REWRITE_TAC[INT_ARITH `(n + &1) - &1 = n`] THEN
  SUBST1_TAC(SPECL [`c:chain_complex`; `b:int->generator list`; `n:int`]
    DIFFERENTIAL_MATRIX_NEXT) THEN
  ABBREV_TAC `rows = matrix_rows (differential_matrix (Eff c b)
    (n + &1))` THEN
  ABBREV_TAC `k = list_length ((b:int->generator list) n)` THEN
  ABBREV_TAC `P = {j:int | &0 <= j /\ j < k}` THEN
  ABBREV_TAC `pi = frag_extend (\g. frag_of (generator_position g
    ((b:int->generator list) n)))` THEN
  REWRITE_TAC[matrix_rows] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rsp")) THEN
  SUBGOAL_THEN `&0 <= k` ASSUME_TAC THENL
   [EXPAND_TAC "k" THEN REWRITE_TAC[list_length; INT_POS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:int`; `rows:((int#int)list)list`;
    `FST (diagonalize_with_columns (&0) (Mtrx k rows))`;
    `SND (diagonalize_with_columns (&0) (Mtrx k rows))`; `P:int->bool`]
    DIAGONALIZE_WITH_COLUMNS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (s,t) -> LABEL_TAC s t)
    (zip ["d1"; "d2"; "d3"; "d4"; "d5"] (CONJUNCTS th))) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `Theta = column_transform k
    (SND (diagonalize_with_columns (&0) (Mtrx k rows)))` THEN
  X_GEN_TAC `x:generator frag` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_image (FST (complex_of c) (n + &1),FST (complex_of c) n)
      (SND (complex_of c) (n + &1)) SUBSET
    group_carrier (FST (complex_of c) n)`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`c:chain_complex`; `n:int`]
      CLASS_HOMOLOGY_TRIVIAL) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[valid_effective]; ALL_TAC] THEN
    REWRITE_TAC[group_kernel] THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`c:chain_complex`; `b:int->generator list`; `n:int`]
    CLASS_POSITIONS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[GROUP_ISOMORPHISM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
    (LABEL_TAC "pim") (LABEL_TAC "piinj"))) THEN
  USE_THEN "d2" (MP_TAC o GEN_REWRITE_RULE I [GROUP_ISOMORPHISM]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
    (LABEL_TAC "thm") (LABEL_TAC "thinj"))) THEN
  USE_THEN "d5" (SUBST1_TAC o SYM) THEN
  USE_THEN "rsp" (fun th -> REWRITE_TAC[th]) THEN
  EQ_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:int frag` (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `bb:generator frag` STRIP_ASSUME_TAC))) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    lhs(concl th) = `w:int frag`)) THEN
  SUBGOAL_THEN `bb:generator frag = x`
    (fun th -> SUBST1_TAC(SYM th) THEN FIRST_ASSUM ACCEPT_TAC) THEN
  SUBGOAL_THEN `bb IN group_carrier (FST (complex_of c) n)`
    ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  USE_THEN "piinj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "thinj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "pim" (fun th -> REWRITE_TAC[GSYM th]) THEN
  CONJ_TAC THEN MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]);;

(* Theorem COHOMOLOGY_CLASS, the torsion case: for a pivot (j, a) of the
   exact diagonalization of the matrix of d_(n+1) with |a| = m >= 2, the
   cochain v of the column j of the diagonalization modulo m is a
   cocycle modulo m that is 1 on a cycle z with m z a boundary *)
let TORSION_CLASS = prove
 (`!c b n m j a v.
     valid_effective (Eff c b) /\ &2 <= m /\
     MEM (j,a) (FST (diagonalize_with_columns (&0)
                       (differential_matrix (Eff c b) (n + &1)))) /\
     abs a = m /\
     (!g. MEM g ((b:int->generator list) n)
          ==> v g =
              row_entry (SND (diagonalize_with_columns m
                               (differential_matrix (Eff c b) (n + &1)))
                           j)
                (generator_position g (b n)))
     ==> cocycle_modulo c m n v /\ unit_class c m n v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:chain_complex`; `b:int->generator list`; `n:int`]
    DIAGONALIZED_BOUNDARIES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "iso") (CONJUNCTS_THEN2
    (LABEL_TAC "piv") (CONJUNCTS_THEN2 (LABEL_TAC "pw")
    (LABEL_TAC "back")))) THEN
  MP_TAC(SPECL [`c:chain_complex`; `b:int->generator list`; `n + &1`]
    DIFFERENTIAL_MATRIX) THEN
  ASM_REWRITE_TAC[INT_ARITH `(n + &1) - &1 = n`] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(SPECL [`c:chain_complex`; `b:int->generator list`; `n:int`]
    DIFFERENTIAL_MATRIX_NEXT) THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[matrix_rows]) THEN
  ABBREV_TAC `rows = matrix_rows (differential_matrix (Eff c b)
    (n + &1))` THEN
  ABBREV_TAC `k = list_length ((b:int->generator list) n)` THEN
  ABBREV_TAC `pivots = FST (diagonalize_with_columns (&0)
    (Mtrx k rows))` THEN
  ABBREV_TAC `t0 = SND (diagonalize_with_columns (&0)
    (Mtrx k rows))` THEN
  ABBREV_TAC `tm = SND (diagonalize_with_columns m (Mtrx k rows))` THEN
  SUBGOAL_THEN `&0 <= k /\ &0 <= m` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "k" THEN REWRITE_TAC[list_length; INT_POS] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= j /\ j < k` STRIP_ASSUME_TAC THENL
   [USE_THEN "piv" (MP_TAC o REWRITE_RULE[GSYM ALL_MEM;
      FORALL_PAIR_THM]) THEN
    CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
    DISCH_THEN(MP_TAC o SPECL [`j:int`; `a:int`]) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:int`; `rows:((int#int)list)list`; `m:int`;
    `{j:int | &0 <= j /\ j < k}`] DIAGONALIZE_WITH_COLUMNS_MODULO) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
    (MP_TAC o SPEC `j:int`) (LABEL_TAC "cong"))) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; rows_over; ALL] THEN STRIP_TAC THEN
  (* m divides the coefficient at j of every element of D *)
  SUBGOAL_THEN
   `!y. y IN row_space (MAP (\(j:int,a:int). [j,a]) pivots)
        ==> (dest_frag y j == &0) (mod m)`
  (LABEL_TAC "col") THENL
   [MATCH_MP_TAC PIVOT_ROWS_COLUMN THEN X_GEN_TAC `a':int` THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`pivots:(int#int)list`; `(j:int,a':int)`;
      `(j:int,a:int)`] PAIRWISE_DISTINCT_FST) THEN
    ASM_REWRITE_TAC[PAIR_EQ] THEN DISCH_THEN SUBST1_TAC THEN
    EXPAND_TAC "m" THEN REWRITE_TAC[INT_DIVIDES_LABS] THEN
    INTEGER_TAC;
    ALL_TAC] THEN
  (* gamma_v(x) = Theta(pi_n x)_j modulo m *)
  SUBGOAL_THEN
   `!x. x IN group_carrier (FST (complex_of c) n)
        ==> (cochain_frag v x ==
             dest_frag (column_transform k t0 (frag_extend (\g. frag_of
               (generator_position g (b n))) x)) j) (mod m)`
  (LABEL_TAC "coch") THENL
   [MP_TAC(SPECL [`c:chain_complex`; `b:int->generator list`; `n:int`;
      `(tm:int->(int#int)list) j`; `v:generator->int`] COCHAIN_ROW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    X_GEN_TAC `x:generator frag` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:generator frag`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[COLUMN_TRANSFORM_COEFF] THEN
    REWRITE_TAC[ISPECL [`row_frag ((tm:int->(int#int)list) j)`;
      `frag_extend (\g. frag_of (generator_position g
        ((b:int->generator list) n))) x`] FRAG_DOT_SYM] THEN
    MATCH_MP_TAC FRAG_DOT_CONGRUENT THEN
    USE_THEN "cong" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  (* the boundaries are cycles, and the cycles are chains *)
  SUBGOAL_THEN
   `(!x. x IN group_kernel (FST (complex_of c) n,
     FST (complex_of c) (n - &1)) (SND (complex_of c) n)
     ==> x IN group_carrier (FST (complex_of c) n)) /\
    (!x. x IN group_image (FST (complex_of c) (n + &1),
      FST (complex_of c) n) (SND (complex_of c) (n + &1))
      ==> x IN group_kernel (FST (complex_of c) n,
      FST (complex_of c) (n - &1)) (SND (complex_of c) n))`
  (CONJUNCTS_THEN2 (LABEL_TAC "zc") (LABEL_TAC "bz")) THENL
   [MP_TAC(SPECL [`c:chain_complex`; `n:int`]
      CLASS_HOMOLOGY_TRIVIAL) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[valid_effective]; ALL_TAC] THEN
    REWRITE_TAC[group_kernel] THEN SET_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [(* (b) *)
    REWRITE_TAC[cocycle_modulo] THEN X_GEN_TAC `g:generator` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `chain_of (differential c (n + &1) g) IN group_image
      (FST (complex_of c) (n + &1),
      FST (complex_of c) n) (SND (complex_of c) (n + &1))`
    ASSUME_TAC THENL
     [REWRITE_TAC[group_image; IN_IMAGE] THEN
      EXISTS_TAC `frag_of (g:generator)` THEN
      FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP EFFECTIVE_COMPLEX_GROUP
        th]) THEN
      REWRITE_TAC[SND_COMPLEX_OF; FRAG_EXTEND_OF;
        FRAG_OF_IN_FREE_ABELIAN_GROUP; IN_SET_OF_LIST] THEN
      MP_TAC(ASSUME `complex_member c (n + &1) g`) THEN
      MP_TAC(ASSUME `valid_effective (Eff c b)`) THEN
      REWRITE_TAC[valid_effective] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `chain_of (differential c (n + &1) g) IN
      group_carrier (FST (complex_of c) n)` ASSUME_TAC THENL
     [USE_THEN "zc" MATCH_MP_TAC THEN USE_THEN "bz" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC(INTEGER_RULE `!y. (x == y) (mod m) /\ (y == &0) (mod m)
      ==> (x == &0) (mod m)`) THEN
    EXISTS_TAC `dest_frag (column_transform k t0 (frag_extend (\g.
      frag_of (generator_position g ((b:int->generator list) n)))
      (chain_of (differential c (n + &1) g)))) j` THEN
    CONJ_TAC THENL
     [USE_THEN "coch" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "col" MATCH_MP_TAC THEN
    USE_THEN "back" (MP_TAC o SPEC `chain_of (differential c (n + &1)
      g)`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[]];
    (* (c) *)
    REWRITE_TAC[unit_class] THEN
    SUBGOAL_THEN
     `?y. y IN group_carrier (free_abelian_group {j | &0 <= j /\ j < k})
          /\ column_transform k t0 y = frag_of j`
    STRIP_ASSUME_TAC THENL
     [USE_THEN "iso" (MP_TAC o CONJUNCT1 o CONJUNCT2 o
        GEN_REWRITE_RULE I [GROUP_ISOMORPHISM]) THEN
      REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
      DISCH_THEN(MP_TAC o SPEC `frag_of (j:int)`) THEN
      ASM_REWRITE_TAC[FRAG_OF_IN_FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPECL [`c:chain_complex`; `b:int->generator list`; `n:int`]
      CLASS_POSITIONS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [GROUP_ISOMORPHISM] o CONJUNCT1) THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `y:int frag`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:generator frag`
      (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
    (* m z is a boundary *)
    SUBGOAL_THEN `frag_cmul m z IN group_image (FST (complex_of c)
      (n + &1),FST (complex_of c) n) (SND (complex_of c) (n + &1))`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
        `frag_cmul m z IN group_carrier (FST (complex_of c) n)`
      ASSUME_TAC THENL
       [UNDISCH_TAC `z IN group_carrier (FST (complex_of c) n)` THEN
        FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP
          EFFECTIVE_COMPLEX_GROUP th]) THEN
        REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN
        MESON_TAC[FRAG_SUPPORT_CMUL; SUBSET_TRANS];
        ALL_TAC] THEN
      USE_THEN "back" (fun th -> ASM_SIMP_TAC[th]) THEN
      ASM_SIMP_TAC[FRAG_EXTEND_CMUL; COLUMN_TRANSFORM_LINEAR] THEN
      SUBGOAL_THEN `row_frag [j,a] IN row_space (MAP (\(j:int,a:int).
        [j,a]) pivots)` MP_TAC THENL
       [MATCH_MP_TAC(el 3 (CONJUNCTS (SPEC_ALL ROW_SPACE_GROUP))) THEN
        REWRITE_TAC[MEM_MAP; EXISTS_PAIR_THM] THEN
        CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
        MAP_EVERY EXISTS_TAC [`j:int`; `a:int`] THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[row_frag] THEN
      FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o MATCH_MP (INT_ARITH
        `abs a = m ==> a = m \/ a = --m`)) THEN
      DISCH_TAC THENL
       [SUBGOAL_THEN `frag_cmul m (frag_of (j:int)) =
          frag_add (frag_cmul m (frag_of j)) frag_0` SUBST1_TAC THENL
         [CONV_TAC FRAG_MODULE; ASM_REWRITE_TAC[]];
        SUBGOAL_THEN `frag_cmul m (frag_of (j:int)) =
          frag_neg (frag_add (frag_cmul (--m) (frag_of j)) frag_0)`
        SUBST1_TAC THENL
         [CONV_TAC FRAG_MODULE; ASM_SIMP_TAC[ROW_SPACE_GROUP]]];
      ALL_TAC] THEN
    EXISTS_TAC `z:generator frag` THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [(* z is a cycle: m d z = d (m z) = 0 *)
      REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP EFFECTIVE_COMPLEX_GROUP
        th; FREE_ABELIAN_GROUP]) THEN
      SUBGOAL_THEN `frag_cmul m (SND (complex_of c) n z) = frag_0`
      MP_TAC THENL
       [USE_THEN "bz" (MP_TAC o
          SPEC `frag_cmul m z:generator frag`) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        REWRITE_TAC[group_kernel; IN_ELIM_THM;
          SND_COMPLEX_OF_GENERATOR] THEN
        FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP
          EFFECTIVE_COMPLEX_GROUP th; FREE_ABELIAN_GROUP]) THEN
        SIMP_TAC[];
        REWRITE_TAC[FRAG_EQ; FUN_EQ_THM; DEST_FRAG_CMUL; DEST_FRAG_0;
          INT_ENTIRE] THEN
        ASM_SIMP_TAC[INT_ARITH `&2 <= m ==> ~(m = &0)`]];
      MATCH_MP_TAC(INTEGER_RULE `!y. (x == y) (mod m) /\ y = &1
        ==> (x == &1) (mod m)`) THEN
      EXISTS_TAC `dest_frag (column_transform k t0 (frag_extend (\g.
        frag_of (generator_position g ((b:int->generator list) n))) z))
        j` THEN
      CONJ_TAC THENL
       [USE_THEN "coch" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[DEST_FRAG_OF]]]]);;

(* Theorem COHOMOLOGY_CLASS (d): if all pivots of the exact
   diagonalization of the matrix of d_(n+1) are 1 or -1, H_n is torsion
   free *)
let PIVOTS_TORSION_FREE = prove
 (`!c b n.
     valid_effective (Eff c b) /\
     ALL (\(j:int,a:int). a = &1 \/ a = -- &1)
       (FST (diagonalize_with_columns (&0)
               (differential_matrix (Eff c b) (n + &1))))
     ==> !r x.
           ~(r = &0) /\
           x IN group_kernel (FST (complex_of c) n,
                              FST (complex_of c) (n - &1))
                  (SND (complex_of c) n) /\
           frag_cmul r x IN
           group_image (FST (complex_of c) (n + &1),
                        FST (complex_of c) n)
             (SND (complex_of c) (n + &1))
           ==> x IN
               group_image (FST (complex_of c) (n + &1),
                            FST (complex_of c) n)
                 (SND (complex_of c) (n + &1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:chain_complex`; `b:int->generator list`; `n:int`]
    DIAGONALIZED_BOUNDARIES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "back" o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
  MP_TAC(ISPEC `FST (diagonalize_with_columns (&0)
    (differential_matrix (Eff c b) (n + &1)))` PIVOT_ROWS_UNIT) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(LABEL_TAC "unit")] THEN
  MAP_EVERY X_GEN_TAC [`r:int`; `x:generator frag`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `x IN group_carrier (FST (complex_of c) n) /\
    frag_cmul r x IN group_carrier (FST (complex_of c) n)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `x IN group_kernel (FST (complex_of c) n,
      FST (complex_of c) (n - &1)) (SND (complex_of c) n)` THEN
    REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP
      EFFECTIVE_COMPLEX_GROUP th]) THEN
    REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN
    MESON_TAC[FRAG_SUPPORT_CMUL; SUBSET_TRANS];
    ALL_TAC] THEN
  USE_THEN "back" (MP_TAC o SPEC `x:generator frag`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "back" (MP_TAC o SPEC `frag_cmul r x:generator frag`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "unit" (fun th -> REWRITE_TAC[th]) THEN
  SIMP_TAC[FRAG_EXTEND_CMUL; COLUMN_TRANSFORM_LINEAR; list_length;
    INT_POS] THEN
  REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN
  MATCH_MP_TAC(SET_RULE
   `s = t ==> s SUBSET (J:int->bool) ==> t SUBSET J`) THEN
  REWRITE_TAC[frag_support; DEST_FRAG_CMUL; INT_ENTIRE] THEN
  ASM_REWRITE_TAC[]);;

(* Theorem COHOMOLOGY_CLASS, the free case: if H_n is torsion free and
   not trivial, the cochain v of free_cocycle is a cocycle that is 1 on
   a cycle; the kernel with coordinates, the boundaries in them, and the
   diagonalization (steps 1 to 5 of the proof) *)
let FREE_CLASS = prove
 (`!c b n v.
     valid_effective (Eff c b) /\
     ~trivial_group (complex_homology (complex_of c) n) /\
     (!r x.
        ~(r = &0) /\
        x IN group_kernel (FST (complex_of c) n,
                           FST (complex_of c) (n - &1))
               (SND (complex_of c) n) /\
        frag_cmul r x IN
        group_image (FST (complex_of c) (n + &1),FST (complex_of c) n)
          (SND (complex_of c) (n + &1))
        ==> x IN
            group_image
              (FST (complex_of c) (n + &1),FST (complex_of c) n)
              (SND (complex_of c) (n + &1))) /\
     (!g. MEM g ((b:int->generator list) n)
          ==> v g =
              row_entry (free_cocycle (Eff c b) n
                           (matrix_rows (differential_matrix (Eff c b)
                              (n + &1))))
                (generator_position g (b n)))
     ==> cocycle_modulo c (&0) n v /\ unit_class c (&0) n v`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "tf") MP_TAC))) THEN
  REWRITE_TAC[free_cocycle; differential_matrix; effective_complex;
    basis; INT_ARITH `(n + &1) - &1 = n`] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV MATCH_CONV) THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[MATCH_COMBINATION_TERMS; matrix_rows; MAP_o; o_DEF] THEN
  REWRITE_TAC[GSYM MAP_o; o_DEF] THEN
  ABBREV_TAC `kernel = kernel_with_coordinates (MAP (\g. terms_row
    (combination_terms (differential c n g)) (b (n - &1)) (&0))
    ((b:int->generator list) n))` THEN
  ABBREV_TAC (mk_eq(`brows:((int#int)list)list`,
    rhs(concl(TOP_DEPTH_CONV let_CONV `MAP (\g.
      list_filter_map (\(i:int,
      (z:(int#int)list,w:(int#int)list)). let x = dot_product w
      (terms_row (combination_terms (differential c (n + &1) g))
      ((b:int->generator list) n) (&0)) in if x = &0 then NONE else SOME
      (i,x)) (list_mapi (\i z. (i,
      z)) (kernel:((int#int)list#(int#int)list)list))) (b
      (n + &1))`)))) THEN
  W(fun (_,w) -> let d = find_term (fun t -> is_comb t &&
      try rator(rator t) = `diagonalize_with_columns`
      with _ -> false) w in
    MP_TAC(ISPEC d PAIR_SURJECTIVE)) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`pivots:(int#int)list`; `t:int->(int#
    int)list`] THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN REWRITE_TAC[th]) THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  DISCH_THEN(LABEL_TAC "vdef") THEN
  SUBGOAL_THEN `valid_complex c /\
                (!k. strictly_increasing ((b:int->generator list) k))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME `valid_effective (Eff c b)`) THEN
    SIMP_TAC[valid_effective];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= list_length (kernel:((int#int)list#(int#
    int)list)list)` ASSUME_TAC THENL
   [REWRITE_TAC[list_length; INT_POS]; ALL_TAC] THEN
  (* steps 1 and 2 *)
  MP_TAC(SPECL [`c:chain_complex`; `b:int->generator list`; `n:int`;
    `(kernel:((int#int)list#(int#int)list)list)`] CLASS_KERNEL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
    (LABEL_TAC "kinj") (LABEL_TAC "ksurj"))) THEN
  MP_TAC(CONV_RULE(TOP_DEPTH_CONV let_CONV) (SPECL [`c:chain_complex`;
    `b:int->generator list`; `n:int`; `(kernel:((int#int)list#(int#
      int)list)list)`] CLASS_BOUNDARIES)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "rsp"))) THEN
  (* step 3 *)
  MP_TAC(ISPECL [`list_length (kernel:((int#int)list#(int#
    int)list)list)`; `brows:((int#int)list)list`;
    `pivots:(int#int)list`; `t:int->(int#
      int)list`; `{a | &0 <= a /\ a < list_length (kernel:((int#
        int)list#(int#int)list)list)}`]
    DIAGONALIZE_WITH_COLUMNS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (s,t) -> LABEL_TAC s t)
    (zip ["d1"; "d2"; "d3"; "d4"; "d5"] (CONJUNCTS th))) THEN
  SUBGOAL_THEN
   `(!x. x IN group_kernel (FST (complex_of c) n,
     FST (complex_of c) (n - &1)) (SND (complex_of c) n)
     ==> x IN group_carrier (FST (complex_of c) n)) /\
    (!x. x IN group_image (FST (complex_of c) (n + &1),
      FST (complex_of c) n) (SND (complex_of c) (n + &1))
      ==> x IN group_kernel (FST (complex_of c) n,
      FST (complex_of c) (n - &1)) (SND (complex_of c) n))`
  (CONJUNCTS_THEN2 (LABEL_TAC "zc") (LABEL_TAC "bz")) THENL
   [MP_TAC(SPECL [`c:chain_complex`;
     `n:int`] CLASS_HOMOLOGY_TRIVIAL) THEN
    ASM_REWRITE_TAC[group_kernel] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!r z. z IN group_kernel (FST (complex_of c) n,
    FST (complex_of c) (n - &1)) (SND (complex_of c) n)
    ==> frag_cmul r z IN group_kernel (FST (complex_of c) n,
    FST (complex_of c) (n - &1)) (SND (complex_of c) n)`
  (LABEL_TAC "zcmul") THENL
   [FIRST_ASSUM(fun th -> REWRITE_TAC[group_kernel; IN_ELIM_THM;
      MATCH_MP EFFECTIVE_COMPLEX_GROUP th; FREE_ABELIAN_GROUP;
      SND_COMPLEX_OF; FRAG_EXTEND_CMUL]) THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
     [MATCH_MP_TAC SUBSET_TRANS THEN
      EXISTS_TAC `frag_support (z:generator frag)` THEN
      ASM_REWRITE_TAC[FRAG_SUPPORT_CMUL];
      CONV_TAC FRAG_MODULE];
    ALL_TAC] THEN
  (* a cycle z with Theta(kappa(z)) in D is a boundary (as in (c)) *)
  SUBGOAL_THEN
   `!z. z IN group_kernel (FST (complex_of c) n,
     FST (complex_of c) (n - &1)) (SND (complex_of c) n) /\
        column_transform (list_length (kernel:((int#int)list#(int#
          int)list)list)) t (column_transform (list_length kernel) (\a.
            SND (list_nth kernel a)) (frag_extend (\g. frag_of
            (generator_position g ((b:int->generator list) n))) z)) IN
        row_space (MAP (\(j:int,a:int). [j,a]) (pivots:(int#int)list))
        ==> z IN group_image (FST (complex_of c) (n + &1),
          FST (complex_of c) n) (SND (complex_of c) (n + &1))`
  (LABEL_TAC "back") THENL
   [X_GEN_TAC `z:generator frag` THEN
    USE_THEN "d5" (fun th -> REWRITE_TAC[GSYM th]) THEN
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `w:int frag`
      (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `bb:generator frag`
      STRIP_ASSUME_TAC)))) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      lhs(concl th) = `w:int frag`)) THEN
    SUBGOAL_THEN `column_transform (list_length (kernel:((int#int)list#
      (int#
        int)list)list)) (\a. SND (list_nth kernel a)) (frag_extend (\g.
          frag_of (generator_position g ((b:int->generator
          list) n))) bb) =
                  column_transform (list_length kernel) (\a. SND
                    (list_nth kernel a)) (frag_extend (\g. frag_of
                    (generator_position g (b n))) z)` ASSUME_TAC THENL
     [USE_THEN "d2" (MP_TAC o CONJUNCT2 o CONJUNCT2 o
        GEN_REWRITE_RULE I [GROUP_ISOMORPHISM]) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[COLUMN_TRANSFORM_LINEAR];
      ALL_TAC] THEN
    SUBGOAL_THEN `bb:generator frag = z`
      (fun th -> SUBST1_TAC(SYM th) THEN FIRST_ASSUM ACCEPT_TAC) THEN
    USE_THEN "kinj" MATCH_MP_TAC THEN
    USE_THEN "bz" (fun th -> ASM_SIMP_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN `ALL (\(j:int,a:int). a = &1 \/ a = -- &1) pivots`
  (LABEL_TAC "units") THENL
   [REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
    CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
    MAP_EVERY X_GEN_TAC [`j0:int`; `a:int`] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(&0 <= j0 /\ j0 < list_length (kernel:((int#int)list#
      (int#int)list)list)) /\ ~(a = &0)` STRIP_ASSUME_TAC THENL
     [USE_THEN "d3" (MP_TAC o REWRITE_RULE[GSYM ALL_MEM]) THEN
      DISCH_THEN(MP_TAC o SPEC `(j0,a):int#int`) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    (* the cycle z with Theta(kappa(z)) = e_j0 *)
    SUBGOAL_THEN
     `?y. y IN group_carrier (free_abelian_group ({a | &0 <= a
       /\ a < list_length (kernel:((int#int)list#(int#int)list)list)}))
       /\ column_transform (list_length kernel) t y = frag_of j0`
    STRIP_ASSUME_TAC THENL
     [USE_THEN "d2" (MP_TAC o CONJUNCT1 o CONJUNCT2 o
        GEN_REWRITE_RULE I [GROUP_ISOMORPHISM]) THEN
      REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
      DISCH_THEN(MP_TAC o SPEC `frag_of (j0:int)`) THEN
      ASM_REWRITE_TAC[FRAG_OF_IN_FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(fun th -> USE_THEN "ksurj" (fun k ->
      MP_TAC(MATCH_MP k th))) THEN
    DISCH_THEN(X_CHOOSE_THEN `z:generator frag` STRIP_ASSUME_TAC) THEN
    (* a z is a boundary, so z is one *)
    SUBGOAL_THEN `frag_cmul a z IN group_image (FST (complex_of c)
      (n + &1),FST (complex_of c) n) (SND (complex_of c) (n + &1))`
    ASSUME_TAC THENL
     [USE_THEN "back" MATCH_MP_TAC THEN
      USE_THEN "zcmul" (fun th -> ASM_SIMP_TAC[th]) THEN
      REWRITE_TAC[FRAG_EXTEND_CMUL] THEN
      ASM_SIMP_TAC[COLUMN_TRANSFORM_LINEAR] THEN
      SUBGOAL_THEN `row_frag [j0,a] IN row_space (MAP (\(j:int,
        a:int). [j,a]) (pivots:(int#int)list))` MP_TAC THENL
       [MATCH_MP_TAC(el 3 (CONJUNCTS (SPEC_ALL ROW_SPACE_GROUP))) THEN
        REWRITE_TAC[MEM_MAP; EXISTS_PAIR_THM] THEN
        CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN ASM_MESON_TAC[];
        REWRITE_TAC[row_frag] THEN
        MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
        CONV_TAC FRAG_MODULE];
      ALL_TAC] THEN
    SUBGOAL_THEN `z IN group_image (FST (complex_of c)
      (n + &1),FST (complex_of c) n) (SND (complex_of c) (n + &1))`
    ASSUME_TAC THENL
     [USE_THEN "tf" MATCH_MP_TAC THEN EXISTS_TAC `a:int` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    (* so e_j0 is in D, and a divides 1 *)
    SUBGOAL_THEN `frag_of (j0:int) IN row_space (MAP (\(j:int,
        a:int). [j,a]) (pivots:(int#int)list))` MP_TAC THENL
     [USE_THEN "d5" (fun th -> REWRITE_TAC[GSYM th]) THEN
      UNDISCH_THEN `column_transform (list_length
        (kernel:((int#int)list#
        (int#int)list)list)) t y = frag_of j0` (SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `z:generator frag` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPECL [`pivots:(int#int)list`; `j0:int`; `a:int`]
      PIVOT_ROWS_COLUMN) THEN
    ANTS_TAC THENL
     [X_GEN_TAC `a':int` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`pivots:(int#int)list`; `(j0,a):int#int`;
        `(j0,a'):int#int`] PAIRWISE_DISTINCT_FST) THEN
      ASM_REWRITE_TAC[PAIR_EQ] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      CONV_TAC INTEGER_RULE;
      DISCH_THEN(fun th -> DISCH_THEN(MP_TAC o MATCH_MP th))] THEN
    REWRITE_TAC[DEST_FRAG_OF] THEN
    REWRITE_TAC[INTEGER_RULE `(&1 == &0) (mod a) <=> a divides &1`] THEN
    DISCH_THEN(MP_TAC o MATCH_MP INT_DIVIDES_LE) THEN
    UNDISCH_TAC `~(a:int = &0)` THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`list_length (kernel:((int#int)list#(int#
    int)list)list)`; `pivots:(int#int)list`] CLASS_FREE_CHOICE) THEN
  ASM_REWRITE_TAC[] THEN
  DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `jj:int`
    (X_CHOOSE_THEN `rest:int list` ASSUME_TAC)) (ISPEC
    `FILTER (\j. ~list_mem_assoc j (pivots:(int#int)list))
      (list_init (list_length (kernel:((int#int)list#(int#
      int)list)list)) (\j:int. j))` list_CASES) THEN
  ASM_REWRITE_TAC[NOT_CONS_NIL; injectivity "list"] THENL
   [(* every column is a pivot column: H_n would be trivial *)
    DISCH_TAC THEN MATCH_MP_TAC(TAUT `F ==> p`) THEN
    UNDISCH_TAC `~trivial_group (complex_homology (complex_of
      c) n)` THEN
    REWRITE_TAC[] THEN
    MP_TAC(SPECL [`c:chain_complex`;
      `n:int`] CLASS_HOMOLOGY_TRIVIAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
    REWRITE_TAC[SUBSET] THEN X_GEN_TAC `z:generator frag` THEN
      DISCH_TAC THEN
    USE_THEN "back" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "d2" (MP_TAC o MATCH_MP
      GROUP_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
    ASM_SIMP_TAC[COLUMN_TRANSFORM_LINEAR];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`jj:int`; `rest:int list`]) THEN
  REWRITE_TAC[] THEN
  REMOVE_THEN "vdef" (LABEL_TAC "vdef" o
    CONV_RULE(ONCE_DEPTH_CONV MATCH_CONV) o REWRITE_RULE[ASSUME
    `FILTER (\j. ~list_mem_assoc j (pivots:(int#int)list))
      (list_init (list_length (kernel:((int#int)list#(int#
      int)list)list)) (\j:int. j)) = CONS jj rest`]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "k1")) THEN
  (* step 5 *)
  MP_TAC(SPECL [`c:chain_complex`; `b:int->generator list`; `n:int`;
    `(kernel:((int#int)list#(int#int)list)list)`; `t:int->(int#
      int)list`; `jj:int`; `v:generator->int`]
    CLASS_COCHAIN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    USE_THEN "d1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM];
    DISCH_THEN(LABEL_TAC "coch")] THEN
  REWRITE_TAC[INTEGER_RULE `(x == y) (mod &0) <=> x = y`] THEN
  CONJ_TAC THENL
   [(* (b) *)
    REWRITE_TAC[cocycle_modulo; INTEGER_RULE
      `(x == y) (mod &0) <=> x = y`] THEN
    X_GEN_TAC `g:generator` THEN DISCH_TAC THEN
    SUBGOAL_THEN `chain_of (differential c (n + &1) g) IN group_image
      (FST (complex_of c) (n + &1),
      FST (complex_of c) n) (SND (complex_of c) (n + &1))`
    ASSUME_TAC THENL
     [REWRITE_TAC[group_image; IN_IMAGE] THEN
      EXISTS_TAC `frag_of (g:generator)` THEN
      FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP EFFECTIVE_COMPLEX_GROUP
        th]) THEN
      REWRITE_TAC[SND_COMPLEX_OF; FRAG_EXTEND_OF;
        FRAG_OF_IN_FREE_ABELIAN_GROUP; IN_SET_OF_LIST] THEN
      MP_TAC(ASSUME `complex_member c (n + &1) g`) THEN
      MP_TAC(ASSUME `valid_effective (Eff c b)`) THEN
      REWRITE_TAC[valid_effective] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `chain_of (differential c (n + &1) g) IN
      group_carrier (FST (complex_of c) n)` ASSUME_TAC THENL
     [USE_THEN "zc" MATCH_MP_TAC THEN
      USE_THEN "bz" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "coch" (fun th -> ASM_SIMP_TAC[th]) THEN
    USE_THEN "k1" MATCH_MP_TAC THEN
    USE_THEN "d5" (fun th -> REWRITE_TAC[GSYM th]) THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `chain_of (differential c (n + &1) g)` THEN
    ASM_REWRITE_TAC[];
    (* (c) *)
    REWRITE_TAC[unit_class; INTEGER_RULE
      `(x == y) (mod &0) <=> x = y`] THEN
    SUBGOAL_THEN
     `?y. y IN group_carrier (free_abelian_group ({a | &0 <= a
       /\ a < list_length (kernel:((int#int)list#(int#int)list)list)}))
       /\
          column_transform (list_length kernel) t y = frag_of jj`
    STRIP_ASSUME_TAC THENL
     [USE_THEN "d2" (MP_TAC o CONJUNCT1 o CONJUNCT2 o
        GEN_REWRITE_RULE I [GROUP_ISOMORPHISM]) THEN
      REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
      DISCH_THEN(MP_TAC o SPEC `frag_of (jj:int)`) THEN
      ASM_REWRITE_TAC[FRAG_OF_IN_FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(fun th -> USE_THEN "ksurj" (fun k ->
      MP_TAC(MATCH_MP k th))) THEN
    DISCH_THEN(X_CHOOSE_THEN `z:generator frag` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `z:generator frag` THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN `z IN group_carrier (FST (complex_of c) n)`
      ASSUME_TAC THENL
       [USE_THEN "zc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      USE_THEN "coch" (fun th -> ASM_SIMP_TAC[th]) THEN
      REWRITE_TAC[DEST_FRAG_OF];
      USE_THEN "back" MATCH_MP_TAC THEN
      USE_THEN "zcmul" (fun th -> ASM_SIMP_TAC[th]) THEN
      REWRITE_TAC[FRAG_EXTEND_CMUL] THEN
      ASM_SIMP_TAC[COLUMN_TRANSFORM_LINEAR] THEN
      REWRITE_TAC[FRAG_MODULE `frag_cmul (&0) (x:int frag) = frag_0`;
        ROW_SPACE_GROUP]]]);;

(* the invariant factors of a list of 1s: none *)
let INVARIANT_FACTORS_UNITS = prove
 (`!l. ALL (\d. d = &1) l ==> invariant_factors l = []`,
  REWRITE_TAC[invariant_factors] THEN
  SUBGOAL_THEN `!l ts. ALL (\d. d = &1) l /\ ts = []
    ==> list_fold_left (\ts d. insert_invariant_factor d ts) ts l = []`
    (fun th -> MESON_TAC[th]) THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL; list_fold_left] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[insert_invariant_factor] THEN INT_ARITH_TAC);;

(* Theorem COHOMOLOGY_CLASS, the free case: if all pivots of the
   diagonalization of the matrix of d_(n+1) are 1 or -1, the test of
   cohomology_class is the rank of the Smith homology group, which has
   no torsion, so H_n is trivial when the test is 0 *)
let CLASS_RANK_TEST = prove
 (`!c b n md.
     valid_effective (Eff c b) /\ &0 <= md /\
     ALL (\(j:int,a:int). a = &1 \/ a = -- &1)
       (FST (diagonalize_with_columns md
               (differential_matrix (Eff c b) (n + &1)))) /\
     list_length ((b:int->generator list) n) -
     matrix_rank (differential_matrix (Eff c b) n) -
     list_length (FST (diagonalize_with_columns md
                         (differential_matrix (Eff c b) (n + &1)))) =
     &0
     ==> trivial_group (complex_homology (complex_of c) n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Eff c b`; `n:int`] EQUAL_ZERO_GROUP_TRIVIAL) THEN
  ASM_REWRITE_TAC[effective_complex] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(SPECL [`c:chain_complex`; `b:int->generator list`; `n + &1`]
    DIFFERENTIAL_MATRIX) THEN
  ASM_REWRITE_TAC[INT_ARITH `(n + &1) - &1 = n`] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(SPECL [`list_length ((b:int->generator list) n)`;
    `matrix_rows (differential_matrix (Eff c b) (n + &1))`; `md:int`]
    DIAGONAL_ENTRIES_PIVOTS) THEN
  ASM_REWRITE_TAC[list_length; INT_POS; GSYM
    (SPECL [`c:chain_complex`; `b:int->generator list`; `n:int`]
      (REWRITE_RULE[list_length] DIFFERENTIAL_MATRIX_NEXT))] THEN
  DISCH_TAC THEN
  REWRITE_TAC[smith_homology_group; LET_DEF; LET_END_DEF; basis] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[list_length]) THEN
  ASM_REWRITE_TAC[list_length; LENGTH_MAP] THEN
  SUBGOAL_THEN `invariant_factors (MAP (\(j:int,a:int). absolute_int a)
    (FST (diagonalize_with_columns md
      (differential_matrix (Eff c b) (n + &1))))) = []`
  SUBST1_TAC THENL
   [MATCH_MP_TAC INVARIANT_FACTORS_UNITS THEN
    UNDISCH_TAC `ALL (\(j:int,a:int). a = &1 \/ a = -- &1)
       (FST (diagonalize_with_columns md
               (differential_matrix (Eff c b) (n + &1))))` THEN
    REWRITE_TAC[ALL_MAP; GSYM ALL_MEM; FORALL_PAIR_THM; o_DEF] THEN
    CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
    REWRITE_TAC[absolute_int; negate_int] THEN
    MESON_TAC[INT_ARITH `~(&1:int < &0) /\ -- &1:int < &0 /\
      --(-- &1):int = &1`];
    REWRITE_TAC[equal_abelian_group] THEN
    CONV_TAC(ONCE_DEPTH_CONV MATCH_CONV) THEN
    REWRITE_TAC[compare_list_def]]);;

(* Theorem COHOMOLOGY_CLASS: the cochain of cohomology_class takes at an
   element g of the basis of degree n the entry of the cocycle at the
   position of g *)
let CLASS_COCHAIN_VALUES = prove
 (`!c b n r m0 m c' q v.
     strictly_increasing ((b:int->generator list) n) /\
     ((m0:int),Coch c n (\g. match basis_position (b n) g with
                         SOME i -> row_entry r i
                       | NONE -> &0)) = (m,Coch c' q v)
     ==> m = m0 /\ c' = c /\ q = n /\
         !g. MEM g (b n)
             ==> v g = row_entry r (generator_position g (b n))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[PAIR_EQ; injectivity "cochain"] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    rhs(concl th) = `v:generator->int`)) THEN
  X_GEN_TAC `g:generator` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`(b:int->generator list) n`; `g:generator`]
    GENERATOR_POSITION_MEM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`(b:int->generator list) n`; `g:generator`]
    BASIS_POSITION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `generator_position g
    ((b:int->generator list) n)`) THEN
  ASM_REWRITE_TAC[list_nth] THEN DISCH_THEN SUBST1_TAC THEN
  CONV_TAC(ONCE_DEPTH_CONV MATCH_CONV) THEN
  REWRITE_TAC[injectivity "option"; distinctness "option"] THEN
  CONV_TAC(TOP_DEPTH_CONV UNWIND_CONV));;

(* the cohomology class of a valid effective complex with H_n not
   trivial: an order m that is 0 or at least 2, a cocycle modulo m that
   is 1 on a cycle z with m z a boundary, and H_n torsion free when
   m = 0; the direct summand of the OCaml comment follows from these
   (Remark "The direct summand"), and that it has the smallest order
   among the pivots is not stated (nothing uses it) *)
let COHOMOLOGY_CLASS = prove
 (`!e n m c q v.
     valid_effective e /\
     ~trivial_group
        (complex_homology (complex_of (effective_complex e)) n) /\
     cohomology_class e n = m,Coch c q v
     ==> c = effective_complex e /\ q = n /\ (m = &0 \/ &2 <= m) /\
         cocycle_modulo (effective_complex e) m n v /\
         unit_class (effective_complex e) m n v /\
         (m = &0
          ==> !r x.
                ~(r = &0) /\
                x IN group_kernel
                       (FST (complex_of (effective_complex e)) n,
                        FST (complex_of (effective_complex e)) (n - &1))
                       (SND (complex_of (effective_complex e)) n) /\
                frag_cmul r x IN
                group_image
                  (FST (complex_of (effective_complex e)) (n + &1),
                   FST (complex_of (effective_complex e)) n)
                  (SND (complex_of (effective_complex e)) (n + &1))
                ==> x IN
                    group_image
                      (FST (complex_of (effective_complex e)) (n + &1),
                       FST (complex_of (effective_complex e)) n)
                      (SND (complex_of (effective_complex e))
                        (n + &1)))`,
  MATCH_MP_TAC effective_chain_complex_INDUCT THEN
  MAP_EVERY X_GEN_TAC [`c:chain_complex`; `b:int->generator list`;
    `n:int`; `m:int`; `c':chain_complex`; `q:int`;
      `v:generator->int`] THEN
  REWRITE_TAC[effective_complex] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    MP_TAC)) THEN
  REWRITE_TAC[cohomology_class; effective_complex; basis] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ABBREV_TAC `dm = differential_matrix (Eff c b) (n + &1)` THEN
  MP_TAC(ISPEC `dm:matrix` (cases "matrix")) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`cols:int`; `brows:((int#int)list)list`] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th] THEN
    CONV_TAC(ONCE_DEPTH_CONV (MATCH_ON_CONSTRUCTOR_CONV
      [`Mtrx`])) THEN
    REWRITE_TAC[SYM th] THEN ASSUME_TAC(SYM th)) THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  SUBGOAL_THEN `cols = list_length ((b:int->generator list) n) /\
    matrix_rows dm = brows` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `Mtrx cols brows = dm` THEN EXPAND_TAC "dm" THEN
    ONCE_REWRITE_TAC[DIFFERENTIAL_MATRIX_NEXT] THEN
    REWRITE_TAC[injectivity "matrix"; matrix_rows] THEN SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    lhs(concl th) = `cols:int`)) THEN
  MP_TAC(SPECL [`c:chain_complex`; `b:int->generator list`;
    `n + &1`] DIFFERENTIAL_MATRIX) THEN
  ASM_REWRITE_TAC[INT_ARITH `(n + &1) - &1 = n`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "brsp")) THEN
  SUBGOAL_THEN `&0 <= list_length ((b:int->generator list) n)`
  ASSUME_TAC THENL [REWRITE_TAC[list_length; INT_POS]; ALL_TAC] THEN
  MP_TAC(ISPEC `diagonalize_with_columns (&0) dm` PAIR_SURJECTIVE) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`pivots:(int#int)list`; `t0:int->(int#
    int)list`] THEN
  DISCH_THEN(ASSUME_TAC o SYM) THEN
  MP_TAC(ISPECL [`list_length ((b:int->generator list) n)`;
    `brows:((int#int)list)list`; `pivots:(int#int)list`;
    `t0:int->(int#int)list`;
    `{j | &0 <= j /\ j < list_length ((b:int->generator list) n)}`]
    DIAGONALIZE_WITH_COLUMNS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (s,t) -> LABEL_TAC s t)
    (zip ["d1"; "d2"; "d3"; "d4"; "d5"] (CONJUNCTS th))) THEN
  SUBGOAL_THEN `!md. &0 <= md
    ==> FST (diagonalize_with_columns md dm) = pivots`
  (LABEL_TAC "fst") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`list_length ((b:int->generator list) n)`;
      `brows:((int#int)list)list`; `md:int`;
      `{j | &0 <= j /\ j < list_length ((b:int->generator list) n)}`]
      DIAGONALIZE_WITH_COLUMNS_MODULO) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
    UNDISCH_TAC `pivots,t0 = diagonalize_with_columns (&0) dm` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `diagonalize_with_columns (&1) dm` PAIR_SURJECTIVE) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`pv1:(int#int)list`; `t1:int->(int#
    int)list`] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th] THEN
    USE_THEN "fst" (MP_TAC o SPEC `&1:int`) THEN
    REWRITE_TAC[th; INT_POS] THEN DISCH_THEN SUBST1_TAC) THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `h:int#int`
    (X_CHOOSE_THEN `rest:(int#int)list` ASSUME_TAC)) (ISPEC
    `list_stable_sort (\(j1:int,a:int) (j2:int,b:int). compare_int a b)
       (list_filter_map (\(j:int,a:int).
          if absolute_int a > &1 then SOME (j,absolute_int a) else NONE)
          (pivots:(int#int)list))` list_CASES) THEN
  ASM_REWRITE_TAC[NOT_CONS_NIL] THENL
   [(* the free case *)
    CONV_TAC(ONCE_DEPTH_CONV (MATCH_ON_CONSTRUCTOR_CONV
      [`[]:(int#int)list`;
       `CONS:int#int->(int#int)list->(int#int)list`])) THEN
    SUBGOAL_THEN `strictly_increasing ((b:int->generator list) n) /\
      valid_complex c` STRIP_ASSUME_TAC THENL
     [MP_TAC(ASSUME `valid_effective (Eff c b)`) THEN
      SIMP_TAC[valid_effective];
      ALL_TAC] THEN
    SUBGOAL_THEN `ALL (\(j:int,a:int). a = &1 \/ a = -- &1) pivots`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CLASS_UNITS THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "d3" (MP_TAC o REWRITE_RULE[GSYM ALL_MEM]) THEN
      REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
      CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN MESON_TAC[];
      ALL_TAC] THEN
    COND_CASES_TAC THENL
       [MP_TAC(SPECL [`c:chain_complex`; `b:int->generator list`;
          `n:int`; `&1:int`] CLASS_RANK_TEST) THEN
        USE_THEN "fst" (fun th -> ASM_SIMP_TAC[th; INT_POS]);
        ALL_TAC] THEN
      CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
      DISCH_THEN(MP_TAC o MATCH_MP CLASS_COCHAIN_VALUES o
        CONJ (ASSUME
          `strictly_increasing ((b:int->generator list) n)`)) THEN
      DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL [`c:chain_complex`; `b:int->generator list`; `n:int`]
        PIVOTS_TORSION_FREE) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        USE_THEN "fst" (fun th -> ASM_SIMP_TAC[th; INT_LE_REFL]);
        DISCH_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC FREE_CLASS THEN
      EXISTS_TAC `b:int->generator list` THEN
      ASM_REWRITE_TAC[];
    (* the torsion case *)
    MP_TAC(ISPEC `h:int#int` PAIR_SURJECTIVE) THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`jj:int`; `mm:int`] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    CONV_TAC(ONCE_DEPTH_CONV (MATCH_ON_CONSTRUCTOR_CONV
      [`[]:(int#int)list`;
       `CONS:int#int->(int#int)list->(int#int)list`])) THEN
    REWRITE_TAC[MESON[] `?j m (rest':(int#int)list). (j = (jj:int) /\
      m = (mm:int)) /\ rest' = rest`] THEN
    MP_TAC(ISPEC `diagonalize_with_columns mm dm` PAIR_SURJECTIVE) THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`pvm:(int#int)list`; `tm:int->(int#
      int)list`] THEN
    DISCH_THEN(fun th -> ASSUME_TAC th THEN REWRITE_TAC[th]) THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    SUBGOAL_THEN `strictly_increasing ((b:int->generator list) n)`
    ASSUME_TAC THENL
     [MP_TAC(ASSUME `valid_effective (Eff c b)`) THEN
      SIMP_TAC[valid_effective];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP CLASS_COCHAIN_VALUES o
      CONJ (ASSUME
        `strictly_increasing ((b:int->generator list) n)`)) THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP CLASS_TORSION_CHOICE o
      check (fun th ->
      try rator(rand(concl th)) = `CONS (jj:int,mm:int)`
      with Failure _ -> false)) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `a:int` STRIP_ASSUME_TAC)) THEN
    ASM_SIMP_TAC[INT_ARITH `&2 <= m ==> ~(m = &0)`] THEN
    MATCH_MP_TAC TORSION_CLASS THEN
    MAP_EVERY EXISTS_TAC
      [`b:int->generator list`; `jj:int`; `a:int`] THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "fst" (fun th -> ASM_SIMP_TAC[th; INT_LE_REFL])]);;
