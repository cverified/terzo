(* ========================================================================= *)
(* Rows, row spaces and the diagonalization (blueprint: Definition "Sparse  *)
(* rows", Lemmas "Row operations", "What the algorithm uses", "Reindexing", *)
(* Theorem "diagonal_entries").                                              *)
(* ========================================================================= *)

needs "proof/complexes.ml";;

type_invention_error := true;;
prioritize_int ();;

(* a valid sparse row: columns strictly increasing, entries nonzero *)
let valid_row = new_definition
  `valid_row (r:(int#int)list) <=>
     strictly_sorted_by compare_int (MAP FST r) /\ ALL (\e. ~(SND e = &0)) r`;;

(* the vector of a sparse row, in the free abelian group on the columns *)
let row_frag = new_recursive_definition list_RECURSION
  `(row_frag [] = frag_0) /\
   (row_frag (CONS e r) =
      frag_add (frag_cmul (SND e) (frag_of (FST e:int))) (row_frag r))`;;

(* the row space of a list of rows *)
let row_space = new_definition
  `row_space rows =
     group_carrier (subgroup_generated (free_abelian_group (:int))
                      {row_frag r | MEM r rows})`;;

(* valid rows with all their columns in J *)
let rows_over = new_definition
  `rows_over J rows <=>
     ALL (\r. valid_row r /\ ALL (\e. FST e IN J) r) rows`;;

(* the rows of a matrix *)
let matrix_rows = new_recursive_definition matrix_RECURSION
  `matrix_rows (Mtrx c rows) = rows`;;

(* Z/d1 x ... x Z/dk *)
let cyclic_product = new_definition
  `cyclic_product ds =
     product_group {i | i < LENGTH ds}
       (\i. integer_mod_group (num_of_int (EL i ds)))`;;

(* Z^k *)
let free_power = new_definition
  `free_power k = free_abelian_group {i:num | i < k}`;;

(* ========================================================================= *)
(* Proofs of lemmas of proof/smith.ml, proof/invariant.ml and               *)
(* proof/smith_homology.ml, each after the helper lemmas it needs.           *)
(* ========================================================================= *)

(* a list is strictly sorted when its tail is and its head comes before
   the head of its tail *)
let STRICTLY_SORTED_CONS_HD = prove
 (`!(cmp:A->A->int) x l.
     strictly_sorted_by cmp (CONS x l) <=>
     strictly_sorted_by cmp l /\ (~(l = []) ==> cmp x (HD l) < &0)`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[strictly_sorted_by; LENGTH; NOT_CONS_NIL; HD] THENL
   [ARITH_TAC; ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `SUC i`) THEN
      REWRITE_TAC[ADD1; ARITH_RULE `(i + 1) + 1 = (i + 1) + 1`] THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[GSYM ADD1; EL; TL] THEN
      REWRITE_TAC[ADD1; ARITH_RULE `(i + 1) + 1 = SUC(i + 1)`; EL; TL];
      FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN
      REWRITE_TAC[EL; HD; ARITH_RULE `0 + 1 = 1`; ONE; TL] THEN
      ARITH_TAC];
    STRIP_TAC THEN INDUCT_TAC THENL
     [REWRITE_TAC[ARITH_RULE `0 + 1 = SUC 0`; EL; HD; TL] THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[ARITH_RULE `SUC i + 1 = SUC(i + 1)`; EL; TL] THEN
      DISCH_TAC THEN FIRST_X_ASSUM(MATCH_MP_TAC o
        REWRITE_RULE[LENGTH]) THEN ASM_ARITH_TAC]]);;

(* compare_int is negative exactly when its first argument is smaller *)
let COMPARE_INT_LT = prove
 (`!x y. compare_int x y < &0 <=> x < y`,
  REWRITE_TAC[compare_int; int_compare] THEN REPEAT GEN_TAC THEN
  REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC);;

(* a row whose columns are all after k and that is sorted *)
let VALID_ROW_ALL_AFTER = prove
 (`!t k. valid_row t /\ (~(t = []) ==> k < FST (HD t))
         ==> ALL (\e. k < FST e) t`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL; NOT_CONS_NIL; HD] THEN
  REWRITE_TAC[valid_row; MAP; ALL; STRICTLY_SORTED_CONS_HD] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[valid_row] THEN
  DISCH_TAC THEN
  UNDISCH_TAC `~(MAP FST (t:(int#int)list) = []) ==>
               compare_int (FST (h:int#int)) (HD (MAP FST t)) < &0` THEN
  ASM_REWRITE_TAC[MAP_EQ_NIL; COMPARE_INT_LT] THEN
  SUBGOAL_THEN `HD (MAP FST t) = FST (HD (t:(int#int)list))`
    SUBST1_TAC THENL
   [UNDISCH_TAC `~(t:(int#int)list = [])` THEN
    STRUCT_CASES_TAC(ISPEC `t:(int#int)list` list_CASES) THEN
    REWRITE_TAC[MAP; HD];
    ASM_ARITH_TAC]);;

(* a valid row with a first entry (k,a) *)
let VALID_ROW_CONS = prove
 (`!k a t. valid_row (CONS (k,a) t) <=>
           ~(a = &0) /\ valid_row t /\ ALL (\e. k < FST e) t`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[valid_row; MAP; ALL; STRICTLY_SORTED_CONS_HD] THEN
  REWRITE_TAC[MAP_EQ_NIL; COMPARE_INT_LT] THEN
  EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [MATCH_MP_TAC VALID_ROW_ALL_AFTER THEN
     ASM_REWRITE_TAC[valid_row] THEN
    DISCH_TAC THEN
    UNDISCH_TAC `~(t:(int#int)list = []) ==> k < HD (MAP FST t)` THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~(t:(int#int)list = [])` THEN
    STRUCT_CASES_TAC(ISPEC `t:(int#int)list` list_CASES) THEN
    REWRITE_TAC[MAP; HD];
    UNDISCH_TAC `ALL (\e. k < FST e) (t:(int#int)list)` THEN
    STRUCT_CASES_TAC(ISPEC `t:(int#int)list` list_CASES) THEN
    REWRITE_TAC[MAP; HD; ALL; NOT_CONS_NIL] THEN MESON_TAC[]]);;

(* the coefficient of the vector of a row at a column it does not have *)
let ROW_FRAG_OUTSIDE = prove
 (`!r j. ALL (\e. ~(FST e = j)) r ==> dest_frag (row_frag r) j = &0`,
  LIST_INDUCT_TAC THEN
  ASM_SIMP_TAC[ALL; row_frag; FRAG_OF_NONZERO; DEST_FRAG_ADD;
    DEST_FRAG_CMUL;
    DEST_FRAG_OF; DEST_FRAG_0] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

(* a bound on the columns of a row can be lowered *)
let ALL_AFTER_TRANS = prove
 (`!k k' r. k' <= k /\ ALL (\e:int#int. k < FST e) r
            ==> ALL (\e. k' < FST e) r`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM ALL_MEM] THEN
  MESON_TAC[INT_LET_TRANS]);;

(* add_scaled_row with the bound on the columns that the induction
   needs: all columns of the result are after k if those of the
   arguments are *)
let ADD_SCALED_ROW_BOUND = prove
 (`!a c b. valid_row a /\ valid_row b
           ==> valid_row (add_scaled_row a c b) /\
               row_frag (add_scaled_row a c b) =
               frag_add (row_frag a) (frag_cmul c (row_frag b)) /\
               !k. ALL (\e. k < FST e) a /\ ALL (\e. k < FST e) b
                   ==> ALL (\e. k < FST e) (add_scaled_row a c b)`,
  let FRAG_ARITH_TAC =
    REWRITE_TAC[FRAG_EQ; FUN_EQ_THM; DEST_FRAG_ADD; DEST_FRAG_CMUL;
      DEST_FRAG_OF; DEST_FRAG_0] THEN
    GEN_TAC THEN REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC in
  let LEAF_TAC =
    FIRST_ASSUM ACCEPT_TAC ORELSE ASM_ARITH_TAC ORELSE
    (MATCH_MP_TAC ALL_AFTER_TRANS THEN
     FIRST_ASSUM(fun th -> EXISTS_TAC(lhand(snd(dest_abs(
       rand(rator(concl th)))))) THEN
       CONJ_TAC THENL [ASM_ARITH_TAC; ACCEPT_TAC th])) in
  let BOUND_TAC =
    TRY(GEN_TAC THEN STRIP_TAC) THEN REPEAT CONJ_TAC THEN
    (LEAF_TAC ORELSE
     (FIRST_ASSUM(fun th ->
        let v,_ = dest_forall(concl th) in
        if name_of v = "k" then MATCH_MP_TAC th else failwith "") THEN
      REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN LEAF_TAC)) in
  LIST_INDUCT_TAC THEN X_GEN_TAC `c:int` THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[add_scaled_row; row_frag; ALL] THEN
  TRY(CONV_TAC FRAG_MODULE THEN NO_TAC) THEN
  TRY(SIMP_TAC[] THEN CONV_TAC FRAG_MODULE THEN NO_TAC) THENL
   [MP_TAC(ISPEC `h:int#int` PAIR_SURJECTIVE) THEN
    DISCH_THEN(X_CHOOSE_THEN `j:int` (X_CHOOSE_THEN `y:int`
      SUBST_ALL_TAC)) THEN
    REWRITE_TAC[add_scaled_row; LET_DEF; LET_END_DEF; multiply_int;
      VALID_ROW_CONS; row_frag; ALL] THEN
    STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_REWRITE_TAC[ALL] THEN STRIP_TAC THEN
    COND_CASES_TAC THEN
      ASM_REWRITE_TAC[VALID_ROW_CONS; row_frag; ALL] THEN
    REPEAT CONJ_TAC THEN TRY FRAG_ARITH_TAC THEN
    BOUND_TAC;
    MP_TAC(ISPEC `h:int#int` PAIR_SURJECTIVE) THEN
    DISCH_THEN(X_CHOOSE_THEN `i:int` (X_CHOOSE_THEN `x:int`
      SUBST_ALL_TAC)) THEN
    MP_TAC(ISPEC `h':int#int` PAIR_SURJECTIVE) THEN
    DISCH_THEN(X_CHOOSE_THEN `j:int` (X_CHOOSE_THEN `y:int`
      SUBST_ALL_TAC)) THEN
    REWRITE_TAC[add_scaled_row; LET_DEF; LET_END_DEF; multiply_int;
      add_int; VALID_ROW_CONS; row_frag; ALL] THEN
    STRIP_TAC THEN
    ASM_CASES_TAC `i:int < j` THEN ASM_REWRITE_TAC[] THENL
     [FIRST_X_ASSUM(MP_TAC o SPECL [`c:int`; `CONS (j:int,y:int) t'`] o
        check (is_forall o concl)) THEN
      ASM_REWRITE_TAC[VALID_ROW_CONS; row_frag; ALL] THEN STRIP_TAC THEN
      RULE_ASSUM_TAC(REWRITE_RULE[ALL]) THEN
      ASM_REWRITE_TAC[VALID_ROW_CONS; row_frag; ALL] THEN
      REPEAT CONJ_TAC THEN TRY FRAG_ARITH_TAC THEN
      BOUND_TAC;
      ALL_TAC] THEN
    ASM_CASES_TAC `i:int > j` THEN ASM_REWRITE_TAC[] THENL
     [FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
      ASM_REWRITE_TAC[VALID_ROW_CONS; row_frag; ALL] THEN STRIP_TAC THEN
      RULE_ASSUM_TAC(REWRITE_RULE[ALL]) THEN
      COND_CASES_TAC THEN
        ASM_REWRITE_TAC[VALID_ROW_CONS; row_frag; ALL] THEN
      REPEAT CONJ_TAC THEN TRY FRAG_ARITH_TAC THEN
      BOUND_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `i:int = j` SUBST_ALL_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`c:int`; `t':(int#int)list`] o
      check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    COND_CASES_TAC THEN
      ASM_REWRITE_TAC[VALID_ROW_CONS; row_frag; ALL] THEN
    REPEAT CONJ_TAC THEN TRY FRAG_ARITH_TAC THEN
    BOUND_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Lemma "Row operations".                                                   *)
(* ------------------------------------------------------------------------- *)

let ADD_SCALED_ROW = prove
 (`!a c b. valid_row a /\ valid_row b
           ==> valid_row (add_scaled_row a c b) /\
               row_frag (add_scaled_row a c b) =
               frag_add (row_frag a) (frag_cmul c (row_frag b))`,
  SIMP_TAC[ADD_SCALED_ROW_BOUND]);;

let ROW_ENTRY = prove
 (`!r j. valid_row r ==> row_entry r j = dest_frag (row_frag r) j`,
  LIST_INDUCT_TAC THEN
    REWRITE_TAC[row_entry; row_frag; DEST_FRAG_0] THEN
  X_GEN_TAC `j:int` THEN
  SUBST1_TAC(ISPEC `h:int#int` (GSYM PAIR)) THEN
  REWRITE_TAC[VALID_ROW_CONS; row_entry; row_frag; DEST_FRAG_ADD;
    DEST_FRAG_CMUL; DEST_FRAG_OF] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `dest_frag (row_frag t) j = &0` SUBST1_TAC THENL
     [MATCH_MP_TAC ROW_FRAG_OUTSIDE; INT_ARITH_TAC];
    COND_CASES_TAC THENL
     [SUBGOAL_THEN `dest_frag (row_frag t) j = &0` SUBST1_TAC THENL
       [MATCH_MP_TAC ROW_FRAG_OUTSIDE; INT_ARITH_TAC];
      INT_ARITH_TAC]] THEN
  UNDISCH_TAC `ALL (\e:int#int. FST (h:int#int) < FST e) t` THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] ALL_IMP) THEN
  REWRITE_TAC[] THEN ASM_ARITH_TAC);;

(* absolute_int is the absolute value *)
let ABSOLUTE_INT_ABS = prove
 (`!a. absolute_int a = abs a`,
  REWRITE_TAC[absolute_int; negate_int] THEN INT_ARITH_TAC);;

(* the fold over one row in smallest_entry_loop, for any step function
   that keeps the candidate of least absolute value *)
let SMALLEST_FOLD = prove
 (`!(step:(int#int#int#int#int)option->int#int->
          (int#int#int#int#int)option) len p.
     (!j a. step NONE (j,a) = SOME (abs a,len,p,j,a)) /\
     (!b j a. step (SOME b) (j,a) = SOME (abs a,len,p,j,a) /\
              abs a <= FST b \/
              step (SOME b) (j,a) = SOME b /\ FST b <= abs a)
     ==> !row best.
           (list_fold_left step best row = NONE <=> best = NONE
             /\ row = []) /\
           (!v l q j a.
              list_fold_left step best row = SOME (v,l,q,j,a)
              ==> (best = SOME (v,l,q,j,a) \/
                   q = p /\ MEM (j,a) row /\ v = abs a) /\
                  (!b. best = SOME b ==> v <= FST b) /\
                  (!k c. MEM (k,c) row ==> v <= abs c))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[list_fold_left; MEM] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_eq o concl)) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[option_INJ]) THEN
    ASM_REWRITE_TAC[INT_LE_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPEC `h:int#int` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `j0:int` (X_CHOOSE_THEN `a0:int`
    SUBST_ALL_TAC)) THEN
  X_GEN_TAC `best:(int#int#int#int#int)option` THEN
  REWRITE_TAC[list_fold_left; NOT_CONS_NIL; MEM; PAIR_EQ] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
    `(step:(int#int#int#int#int)option->int#int->
            (int#int#int#int#int)option) best (j0,a0)`) THEN
  MP_TAC(ISPEC `best:(int#int#int#int#int)option` (cases "option")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC
    (X_CHOOSE_THEN `b:int#int#int#int#int` SUBST1_TAC)) THENL
   [ASM_REWRITE_TAC[option_INJ; option_DISTINCT] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`v:int`; `l:int`; `q:int`; `j:int`;
      `a:int`]) THEN
    ASM_REWRITE_TAC[option_INJ; PAIR_EQ; FORALL_UNWIND_THM1] THEN
    MESON_TAC[INT_LE_REFL];
    FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC o SPECL
      [`b:int#int#int#int#int`; `j0:int`; `a0:int`]) THEN
    ASM_REWRITE_TAC[option_INJ; option_DISTINCT] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`v:int`; `l:int`; `q:int`; `j:int`;
      `a:int`]) THEN
    ASM_REWRITE_TAC[option_INJ; PAIR_EQ; FORALL_UNWIND_THM1] THEN
    ASM_MESON_TAC[INT_LE_TRANS; INT_LE_REFL]]);;

(* smallest_entry_loop finds an entry of least absolute value among the
   candidate it is given and the entries of the rows *)
let SMALLEST_LOOP = prove
 (`!rows best p.
     (smallest_entry_loop best p rows = NONE <=>
      best = NONE /\ ALL (\r. r = []) rows) /\
     (!v l q j a.
        smallest_entry_loop best p rows = SOME (v,l,q,j,a)
        ==> (best = SOME (v,l,q,j,a) \/
             ?i. i < LENGTH rows /\ q = p + &i /\ MEM (j,
               a) (EL i rows) /\
                 v = abs a) /\
            (!b. best = SOME b ==> v <= FST b) /\
            (!r k c. MEM r rows /\ MEM (k,c) r ==> v <= abs c))`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[smallest_entry_loop; ALL; MEM] THEN
     REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `best = SOME (b:int#int#int#int#int)` THEN
    ASM_REWRITE_TAC[option_INJ] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[INT_LE_REFL];
    ALL_TAC] THEN
  REWRITE_TAC[smallest_entry_loop; LET_DEF; LET_END_DEF] THEN
  CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
  W(fun (_,w) ->
    let t = find_term (fun t ->
      try fst(dest_const(fst(strip_comb t))) = "list_fold_left"
      with Failure _ -> false) w in
    let f = hd(snd(strip_comb t)) in
    ABBREV_TAC (mk_eq(mk_var("stp",type_of f),f))) THEN
  MP_TAC(ISPECL [`stp:(int#int#int#int#int)option->int#int->
                    (int#int#int#int#int)option`;
                 `list_length (h:(int#int)list)`; `p:int`]
    SMALLEST_FOLD) THEN
  ANTS_TAC THENL
   [EXPAND_TAC "stp" THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
    CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
    REWRITE_TAC[ABSOLUTE_INT_ABS] THEN REPEAT GEN_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o SPECL [`h:(int#int)list`;
    `best:(int#int#int#int#int)option`]) THEN
  FIRST_X_ASSUM(fun th -> if is_eq(concl th) && is_abs(lhs(concl th))
                          then ALL_TAC else failwith "") THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o SPECL
    [`list_fold_left stp (best:(int#int#int#int#int)option)
       (h:(int#int)list)`; `p + &1`]) THEN
  ASM_REWRITE_TAC[ALL; MEM] THEN CONJ_TAC THENL
   [CONV_TAC TAUT; ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`v:int`; `l:int`; `q:int`; `j:int`;
    `a:int`]) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(best:(int#int#int#int#int)option = NONE /\
                  h:(int#int)list = [])
                ==> ?v' l' q' j' a'. list_fold_left stp best h =
                                     SOME (v',l',q',j',a')`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM EXISTS_PAIR_THM] THEN DISCH_TAC THEN
    MP_TAC(ISPEC `list_fold_left stp (best:(int#int#int#int#int)option)
      (h:(int#int)list)` (cases "option")) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 DISJ_CASES_TAC STRIP_ASSUME_TAC) THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`v:int`; `l:int`; `q:int`; `j:int`;
      `a:int`] o check (fun th -> is_forall(concl th) &&
        name_of(fst(dest_forall(concl th))) = "v")) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
     [ASM_MESON_TAC[];
      CONJ_TAC THENL
       [DISJ2_TAC THEN EXISTS_TAC `0` THEN
        ASM_REWRITE_TAC[EL; HD; LENGTH; LT_0; INT_ADD_RID];
        ASM_MESON_TAC[]]];
    FIRST_X_ASSUM(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
    REPEAT CONJ_TAC THENL
     [DISJ2_TAC THEN EXISTS_TAC `SUC i` THEN
      ASM_REWRITE_TAC[EL; TL; LENGTH; LT_SUC; GSYM INT_OF_NUM_SUC] THEN
      INT_ARITH_TAC;
      X_GEN_TAC `b:int#int#int#int#int` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
      ASM_REWRITE_TAC[option_DISTINCT] THEN STRIP_TAC THEN
      ASM_MESON_TAC[INT_LE_TRANS; FST];
      REPEAT GEN_TAC THEN STRIP_TAC THENL
        [ALL_TAC; ASM_MESON_TAC[]] THEN
      UNDISCH_TAC `r:(int#int)list = h` THEN
        DISCH_THEN SUBST_ALL_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[DE_MORGAN_THM] THEN DISJ2_TAC THEN
        DISCH_THEN SUBST_ALL_TAC THEN ASM_MESON_TAC[MEM];
        STRIP_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`v':int`; `l':int`;
        `q':int`; `j':int`;
        `a':int`] o check (fun th -> is_forall(concl th) &&
          name_of(fst(dest_forall(concl th))) = "v")) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      ASM_MESON_TAC[INT_LE_TRANS; FST]]]);;

let SMALLEST_ENTRY = prove
 (`!rows. ALL valid_row rows
          ==> (smallest_entry rows = NONE <=> ALL (\r. r = []) rows) /\
              !v len p j a.
                smallest_entry rows = SOME (v,len,p,j,a)
                ==> &0 <= p /\ p < list_length rows /\
                    MEM (j,a) (list_nth rows p) /\ v = abs a /\
                    ~(a = &0) /\
                    !r k b. MEM r rows /\ MEM (k,b) r
                      ==> abs a <= abs b`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`rows:((int#int)list)list`;
    `NONE:(int#int#int#int#int)option`; `&0:int`] SMALLEST_LOOP) THEN
  REWRITE_TAC[smallest_entry; option_DISTINCT; INT_ADD_LID] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o C MATCH_MP th)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC)
    ASSUME_TAC) THEN
  ASM_REWRITE_TAC[INT_POS; list_length; INT_OF_NUM_LT; list_nth;
    NUM_OF_INT_OF_NUM] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `ALL valid_row rows` THEN
    REWRITE_TAC[GSYM ALL_MEM; valid_row] THEN
    DISCH_THEN(MP_TAC o SPEC `EL i (rows:((int#int)list)list)`) THEN
    ASM_SIMP_TAC[MEM_EL; GSYM ALL_MEM] THEN
    DISCH_THEN(MP_TAC o SPEC `(j:int,a:int)` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[];
    ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Lemma "What the algorithm uses".                                          *)
(* ------------------------------------------------------------------------- *)

(* (a) row operations keep the row space *)
let ROW_SPACE_EQ = prove
 (`!rows rows'.
     (!r. MEM r rows' ==> row_frag r IN row_space rows) /\
     (!r. MEM r rows ==> row_frag r IN row_space rows')
     ==> row_space rows = row_space rows'`,
  REWRITE_TAC[row_space] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THEN
  MATCH_MP_TAC SUBGROUP_GENERATED_MINIMAL THEN
  REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED; SUBSET; FORALL_IN_GSPEC] THEN
  ASM_REWRITE_TAC[]);;

(* the vector of a row with columns in J is in the free group on J *)
let ROW_FRAG_OVER = prove
 (`!J r. ALL (\e. FST e IN J) r
         ==> row_frag r IN group_carrier (free_abelian_group J)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[row_frag; ALL; FREE_ABELIAN_GROUP; IN_ELIM_THM;
    FRAG_SUPPORT_0; EMPTY_SUBSET] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN
  MP_TAC(ISPECL [`frag_cmul (SND (h:int#int)) (frag_of (FST h))`;
    `row_frag t`] FRAG_SUPPORT_ADD) THEN
  MP_TAC(ISPECL [`SND (h:int#int)`; `frag_of (FST (h:int#int))`]
    FRAG_SUPPORT_CMUL) THEN
  REWRITE_TAC[FRAG_SUPPORT_OF] THEN ASM SET_TAC[]);;

(* the row space of rows over J is the subgroup of the free group on J
   generated by their vectors *)
let ROW_SPACE_OVER = prove
 (`!J rows.
     rows_over J rows
     ==> row_space rows =
         group_carrier (subgroup_generated (free_abelian_group J)
                          {row_frag r | MEM r rows}) /\
         row_space rows subgroup_of free_abelian_group J /\
         row_space rows normal_subgroup_of free_abelian_group J`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rows_over; GSYM ALL_MEM] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `!h. h subgroup_of free_abelian_group (J:int->bool) <=>
                    h subgroup_of free_abelian_group (:int) /\
                    h SUBSET group_carrier (free_abelian_group J)`
  ASSUME_TAC THENL
   [REWRITE_TAC[subgroup_of; FREE_ABELIAN_GROUP; SUBSET; IN_ELIM_THM;
      IN_UNIV] THEN MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `S = {row_frag r | MEM r rows}` THEN
  SUBGOAL_THEN `S SUBSET group_carrier (free_abelian_group
    (J:int->bool))`
  ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC ROW_FRAG_OVER THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) /\ (q ==> r) ==> p /\ q /\ r`) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[row_space] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN
    CONJ_TAC THEN MATCH_MP_TAC SUBGROUP_GENERATED_MINIMAL THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[SUBGROUP_GENERATED_SUBSET_CARRIER_SUBSET];
      FIRST_X_ASSUM(MP_TAC o SPEC `group_carrier (subgroup_generated
        (free_abelian_group (J:int->bool)) S)`) THEN
      REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED] THEN MESON_TAC[];
      MATCH_MP_TAC SUBGROUP_GENERATED_SUBSET_CARRIER_SUBSET THEN
      REWRITE_TAC[FREE_ABELIAN_GROUP; SUBSET; IN_ELIM_THM; IN_UNIV];
      ASM_REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED] THEN
      MATCH_MP_TAC SUBGROUP_GENERATED_MINIMAL THEN
        ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `group_carrier (free_abelian_group
        (J:int->bool))`)
      THEN REWRITE_TAC[CARRIER_SUBGROUP_OF; SUBSET_REFL]];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED];
    SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP;
      ABELIAN_FREE_ABELIAN_GROUP]]);;

(* the row space of rows over J lies in the free group on J *)
let ROW_SPACE_SUBSET = prove
 (`!J rows. rows_over J rows
            ==> row_space rows SUBSET
                group_carrier (free_abelian_group J)`,
  MESON_TAC[ROW_SPACE_OVER; SUBGROUP_OF_IMP_SUBSET]);;

(* an isomorphism G -> H carries a normal subgroup n of G to IMAGE f n:
   the quotients and the subgroups are isomorphic *)
let ISOMORPHISM_QUOTIENT_IMAGE = prove
 (`!G H (f:A->B) n.
     group_isomorphism (G,H) f /\ n normal_subgroup_of G
     ==> quotient_group G n isomorphic_group
         quotient_group H (IMAGE f n) /\
         subgroup_generated G n isomorphic_group
         subgroup_generated H (IMAGE f n)`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC FIRST_GROUP_ISOMORPHISM_THEOREM_GEN_ALT THEN
    EXISTS_TAC `f:A->B` THEN
    ASM_SIMP_TAC[GROUP_ISOMORPHISM_IMP_EPIMORPHISM] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP
      GROUP_ISOMORPHISM_IMP_MONOMORPHISM) THEN
    REWRITE_TAC[GROUP_MONOMORPHISM_ALT; group_kernel; SUBSET;
      IN_ELIM_THM]
    THEN STRIP_TAC THEN X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    SUBGOAL_THEN `x:A = group_id G` SUBST1_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_MESON_TAC[normal_subgroup_of; subgroup_of];
    MATCH_MP_TAC GROUP_ISOMORPHISM_IMP_ISOMORPHIC THEN
    EXISTS_TAC `f:A->B` THEN
    MATCH_MP_TAC GROUP_ISOMORPHISM_BETWEEN_SUBGROUPS THEN
    ASM_MESON_TAC[NORMAL_SUBGROUP_IMP_SUBGROUP;
      SUBGROUP_OF_IMP_SUBSET]]);;

(* adding the j-th coordinate times v (with v free of j) is an
   automorphism of the free abelian group on J (a column operation) *)
let COLUMN_MAP_ISOMORPHISM = prove
 (`!J (j:int) v.
     j IN J /\ v IN group_carrier (free_abelian_group J) /\
     dest_frag v j = &0
     ==> group_isomorphism (free_abelian_group J,free_abelian_group J)
           (\x. frag_add x (frag_cmul (dest_frag x j) v))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[group_isomorphism] THEN
  EXISTS_TAC `\x:int frag. frag_add x (frag_cmul (--(dest_frag x
    j)) v)` THEN
  RULE_ASSUM_TAC(REWRITE_RULE[FREE_ABELIAN_GROUP; IN_ELIM_THM]) THEN
  REWRITE_TAC[group_isomorphisms; group_homomorphism;
    FREE_ABELIAN_GROUP]
  THEN ONCE_REWRITE_TAC[SUBSET] THEN
  REWRITE_TAC[FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  SUBGOAL_THEN `!x c. frag_support x SUBSET (J:int->bool)
                      ==> frag_support (frag_add x (frag_cmul c
                        v)) SUBSET J`
  (fun th -> SIMP_TAC[th]) THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`x:int frag`; `frag_cmul c (v:int frag)`]
      FRAG_SUPPORT_ADD) THEN
    MP_TAC(ISPECL [`c:int`; `v:int frag`] FRAG_SUPPORT_CMUL) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[FRAG_EQ; FUN_EQ_THM; DEST_FRAG_ADD; DEST_FRAG_CMUL;
    DEST_FRAG_0; DEST_FRAG_NEG] THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN CONV_TAC INT_RING);;

(* (b) a column operation x |-> x + x_j v, with v_j = 0 *)
let COLUMN_OPERATION = prove
 (`!J rows rows' j v.
     FINITE J /\ j IN J /\ v IN group_carrier (free_abelian_group J) /\
     dest_frag v j = &0 /\ rows_over J rows /\ rows_over J rows' /\
     LENGTH rows' = LENGTH rows /\
     (!i. i < LENGTH rows
          ==> row_frag (EL i rows') =
              frag_add (row_frag (EL i rows))
                (frag_cmul (dest_frag (row_frag (EL i rows)) j) v))
     ==> quotient_group (free_abelian_group J) (row_space rows)
         isomorphic_group
         quotient_group (free_abelian_group J) (row_space rows') /\
         subgroup_generated (free_abelian_group J) (row_space rows)
         isomorphic_group
         subgroup_generated (free_abelian_group J) (row_space rows')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `sigma = \(x:int frag). frag_add x
    (frag_cmul (dest_frag x j) v)` THEN
  SUBGOAL_THEN `group_isomorphism (free_abelian_group J,
    free_abelian_group J) (sigma:int frag->int frag)` ASSUME_TAC THENL
   [EXPAND_TAC "sigma" THEN MATCH_MP_TAC COLUMN_MAP_ISOMORPHISM THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (sigma:int frag->int frag) (row_space rows) =
                row_space rows'` (SUBST1_TAC o SYM) THENL
   [MP_TAC(ISPECL [`J:int->bool`; `rows:((int#int)list)list`]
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
      EXPAND_TAC "sigma" THEN ASM_MESON_TAC[]];
    MATCH_MP_TAC ISOMORPHISM_QUOTIENT_IMAGE THEN
      ASM_MESON_TAC[ROW_SPACE_OVER]]);;

(* the free abelian group on J is Z times the free abelian group on
   J minus j, by the j-th coordinate and the rest *)
let FREE_SPLIT_ISOMORPHISM = prove
 (`!J (j:int).
     j IN J
     ==> group_isomorphism
           (free_abelian_group J,
            prod_group integer_group (free_abelian_group (J DELETE j)))
           (\x. dest_frag x j,
                frag_sub x (frag_cmul (dest_frag x j) (frag_of j)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[group_isomorphism] THEN
  EXISTS_TAC `\(n,y). frag_add (frag_cmul n (frag_of (j:int))) y` THEN
  REWRITE_TAC[group_isomorphisms; group_homomorphism;
    FREE_ABELIAN_GROUP;
    PROD_GROUP; INTEGER_GROUP] THEN
  ONCE_REWRITE_TAC[SUBSET] THEN
  REWRITE_TAC[FORALL_IN_IMAGE; IN_ELIM_THM; FORALL_PAIR_THM; IN_CROSS;
    IN_UNIV; PAIR_EQ; frag_support; SUBSET; IN_ELIM_THM; IN_DELETE;
    FRAG_EQ; FUN_EQ_THM; DEST_FRAG_ADD; DEST_FRAG_SUB; DEST_FRAG_CMUL;
    DEST_FRAG_OF; DEST_FRAG_0; DEST_FRAG_NEG] THEN
  REPEAT STRIP_TAC THEN REPEAT(POP_ASSUM MP_TAC) THEN
  REPEAT COND_CASES_TAC THEN
  ASM_REWRITE_TAC[INT_MUL_RZERO; INT_MUL_RID; INT_SUB_RZERO;
    INT_SUB_REFL;
    INT_ADD_LID; INT_ADD_RID; INT_MUL_LZERO] THEN
  TRY INT_ARITH_TAC THEN
  MESON_TAC[INT_ADD_RID; INT_ADD_LID; INT_SUB_RZERO; INT_MUL_RZERO]);;

(* for a nonzero a, the multiples of a form a normal subgroup of Z,
   with quotient Z/|a|, and isomorphic to Z *)
let INTEGER_MULTIPLES_GROUPS = prove
 (`!a. ~(a = &0)
       ==> {x:int | a divides x} normal_subgroup_of integer_group /\
           quotient_group integer_group {x:int | a divides x}
           isomorphic_group integer_mod_group (num_of_int (abs a)) /\
           subgroup_generated integer_group {x:int | a divides x}
           isomorphic_group integer_group`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `{x:int | a divides x} subgroup_of integer_group`
  ASSUME_TAC THENL
   [REWRITE_TAC[subgroup_of; INTEGER_GROUP; SUBSET_UNIV;
     IN_ELIM_THM] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP;
    ABELIAN_INTEGER_GROUP] THEN
  ABBREV_TAC `n = num_of_int (abs a)` THEN
  SUBGOAL_THEN `&n:int = abs a /\ 0 < n` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN
    SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS; GSYM INT_OF_NUM_LT] THEN
    ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`integer_group`; `integer_mod_group n`;
      `\x:int. x rem &n`] FIRST_GROUP_ISOMORPHISM_THEOREM) THEN
    MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p ==> q) ==> r`) THEN
    CONJ_TAC THENL
     [REWRITE_TAC[group_homomorphism; INTEGER_GROUP; INTEGER_MOD_GROUP;
        SUBSET; FORALL_IN_IMAGE; INTEGER_MOD_GROUP_1R; INT_NEG_REM;
        INT_ADD_REM; INT_REM_ZERO];
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN BINOP_TAC THENL
     [AP_TERM_TAC THEN
      REWRITE_TAC[group_kernel; INTEGER_GROUP;
        INTEGER_MOD_GROUP; IN_UNIV;
        INT_REM_EQ_0; EXTENSION; IN_ELIM_THM] THEN
      ASM_REWRITE_TAC[INT_DIVIDES_LABS];
      SUBGOAL_THEN `group_image (integer_group,integer_mod_group n)
                      (\x:int. x rem &n) =
                    group_carrier (integer_mod_group n)`
      SUBST1_TAC THENL
       [REWRITE_TAC[group_image; GROUP_CARRIER_INTEGER_MOD_GROUP;
          INTEGER_GROUP];
        REWRITE_TAC[SUBGROUP_GENERATED_GROUP_CARRIER]]];
    ONCE_REWRITE_TAC[ISOMORPHIC_GROUP_SYM] THEN
    REWRITE_TAC[isomorphic_group] THEN EXISTS_TAC `\x:int. a * x` THEN
    REWRITE_TAC[GROUP_ISOMORPHISM_ALT] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
      CONJUNCT2 SUBGROUP_GENERATED; INTEGER_GROUP] THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV; IN_ELIM_THM; SUBSET;
      FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[INT_EQ_MUL_LCANCEL; int_divides] THEN
    ASM_REWRITE_TAC[INT_ENTIRE; INT_ADD_LDISTRIB] THEN MESON_TAC[]]);;

(* a row space is a subgroup of the free group on the integers, closed
   under the operations, and it has the vectors of its rows *)
let ROW_SPACE_CLOSURE = prove
 (`!rows x y n.
     row_space rows subgroup_of free_abelian_group (:int) /\
     (!r. MEM r rows ==> row_frag r IN row_space rows) /\
     (x IN row_space rows /\ y IN row_space rows
      ==> frag_add x y IN row_space rows /\
          frag_sub x y IN row_space rows /\
          frag_cmul n x IN row_space rows)`,
  REPEAT GEN_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ q /\ (p ==> r) ==> p /\ q /\ r`) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[row_space; SUBGROUP_SUBGROUP_GENERATED];
    REPEAT STRIP_TAC THEN REWRITE_TAC[row_space] THEN
    MATCH_MP_TAC SUBGROUP_GENERATED_INC THEN
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; FREE_ABELIAN_GROUP;
      IN_ELIM_THM;
      SUBSET_UNIV] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[];
    REPEAT STRIP_TAC THENL
     [MP_TAC(ISPECL [`free_abelian_group (:int)`; `row_space rows`;
        `x:int frag`; `y:int frag`] IN_SUBGROUP_MUL);
      MP_TAC(ISPECL [`free_abelian_group (:int)`; `row_space rows`;
        `x:int frag`; `y:int frag`] IN_SUBGROUP_DIV);
      MP_TAC(ISPECL [`free_abelian_group (:int)`; `row_space rows`;
        `x:int frag`; `n:int`] IN_SUBGROUP_ZPOW)] THEN
    ASM_REWRITE_TAC[FREE_ABELIAN_GROUP; FREE_ABELIAN_GROUP_ZPOW;
      group_div] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    CONV_TAC FRAG_MODULE]);;

(* the splitting of FREE_SPLIT_ISOMORPHISM maps the row space of a
   pivot row [(j,a)] and rows free of j to aZ times their row space *)
let PIVOT_ROW_SPACE_IMAGE = prove
 (`!J j a rows.
     j IN J /\ ~(a = &0) /\ rows_over (J DELETE j) rows
     ==> IMAGE (\x. dest_frag x j,
                    frag_sub x (frag_cmul (dest_frag x j) (frag_of j)))
           (row_space (CONS [(j,a)] rows)) =
         {x:int | a divides x} CROSS row_space rows`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `rows_over J (CONS [(j,a)] rows)` ASSUME_TAC THENL
   [REWRITE_TAC[rows_over; ALL] THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[valid_row; MAP; strictly_sorted_by;
       LENGTH; ALL] THEN
      ARITH_TAC;
      RULE_ASSUM_TAC(REWRITE_RULE[rows_over]) THEN
      MATCH_MP_TAC ALL_IMP THEN FIRST_ASSUM(fun th ->
        EXISTS_TAC(rand(rator(concl th))) THEN REWRITE_TAC[th]) THEN
      SIMP_TAC[GSYM ALL_MEM; IN_DELETE]];
    ALL_TAC] THEN
  ABBREV_TAC `phi = \x:int frag. dest_frag x j,
                    frag_sub x (frag_cmul (dest_frag x j)
                      (frag_of j))` THEN
  SUBGOAL_THEN `group_homomorphism (free_abelian_group J,
     prod_group integer_group (free_abelian_group (J DELETE j)))
     (phi:int frag->int#int frag)` ASSUME_TAC THENL
   [EXPAND_TAC "phi" THEN
     MATCH_MP_TAC GROUP_ISOMORPHISM_IMP_HOMOMORPHISM
    THEN ASM_SIMP_TAC[FREE_SPLIT_ISOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`J DELETE (j:int)`; `rows:((int#int)list)list`]
    ROW_SPACE_OVER) THEN
  MP_TAC(ISPEC `a:int` INTEGER_MULTIPLES_GROUPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN `!r. MEM r rows ==> dest_frag (row_frag r) j = &0`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC ROW_FRAG_OUTSIDE THEN
    UNDISCH_TAC `rows_over (J DELETE j) rows` THEN
    REWRITE_TAC[rows_over; GSYM ALL_MEM; IN_DELETE] THEN
      ASM_MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`J:int->bool`; `CONS [j,a] rows:((int#int)list)list`]
      ROW_SPACE_OVER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    W(MP_TAC o PART_MATCH (rand o rand)
      (ISPECL [`free_abelian_group (J:int->bool)`;
        `prod_group integer_group (free_abelian_group (J DELETE
          (j:int)))`]
        SUBGROUP_GENERATED_BY_HOMOMORPHIC_IMAGE) o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
       REPEAT STRIP_TAC THEN
      MATCH_MP_TAC ROW_FRAG_OVER THEN
      UNDISCH_TAC `rows_over J (CONS [j,a] rows)` THEN
      REWRITE_TAC[rows_over; GSYM ALL_MEM] THEN ASM_MESON_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC SUBGROUP_GENERATED_MINIMAL THEN
    ASM_SIMP_TAC[CROSS_SUBGROUP_OF_PROD_GROUP;
      NORMAL_SUBGROUP_IMP_SUBGROUP] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_IN_GSPEC; MEM] THEN
    EXPAND_TAC "phi" THEN REWRITE_TAC[IN_CROSS; IN_ELIM_THM] THEN
    X_GEN_TAC `r:(int#int)list` THEN STRIP_TAC THENL
     [ASM_REWRITE_TAC[row_frag; DEST_FRAG_ADD; DEST_FRAG_CMUL;
       DEST_FRAG_OF;
        DEST_FRAG_0; INT_MUL_RID; INT_ADD_RID;
        INTEGER_RULE `!a:int. a divides a`] THEN
      SUBGOAL_THEN `frag_sub (frag_add (frag_cmul a (frag_of (j:int)))
        frag_0) (frag_cmul a (frag_of j)) = frag_0` SUBST1_TAC THENL
       [CONV_TAC FRAG_MODULE; ALL_TAC] THEN
      MP_TAC(ISPECL [`free_abelian_group (J DELETE (j:int))`;
        `row_space rows`] IN_SUBGROUP_ID) THEN
      ASM_REWRITE_TAC[FREE_ABELIAN_GROUP];
      ASM_SIMP_TAC[INTEGER_RULE `!a:int. a divides &0`;
        ROW_SPACE_CLOSURE] THEN
      SUBGOAL_THEN `frag_sub (row_frag r) (frag_cmul (&0) (frag_of j)) =
                    row_frag r` SUBST1_TAC THENL
       [CONV_TAC FRAG_MODULE; ASM_SIMP_TAC[ROW_SPACE_CLOSURE]]];
    REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM;
      IN_IMAGE; int_divides] THEN
    MAP_EVERY X_GEN_TAC [`x:int`; `y:int frag`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `k:int` SUBST1_TAC)
      ASSUME_TAC) THEN
    EXISTS_TAC `frag_add (frag_cmul k (row_frag [j,a])) y` THEN
    SUBGOAL_THEN `dest_frag (y:int frag) j = &0` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`J DELETE (j:int)`; `rows:((int#int)list)list`]
        ROW_SPACE_SUBSET) THEN
      ASM_REWRITE_TAC[SUBSET; FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `y:int frag`) THEN
      ASM_REWRITE_TAC[frag_support; SUBSET; IN_ELIM_THM; IN_DELETE] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [EXPAND_TAC "phi" THEN
      ASM_REWRITE_TAC[PAIR_EQ; row_frag; DEST_FRAG_ADD; DEST_FRAG_CMUL;
        DEST_FRAG_OF; DEST_FRAG_0] THEN
      CONJ_TAC THENL [INT_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[FRAG_EQ; FUN_EQ_THM; DEST_FRAG_ADD; DEST_FRAG_SUB;
        DEST_FRAG_CMUL; DEST_FRAG_OF; DEST_FRAG_0] THEN
      GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      INT_ARITH_TAC;
      SUBGOAL_THEN `(y:int frag) IN row_space (CONS [j,a] rows)`
      MP_TAC THENL [ALL_TAC; MESON_TAC[ROW_SPACE_CLOSURE; MEM]] THEN
      UNDISCH_TAC `(y:int frag) IN row_space rows` THEN
      SPEC_TAC(`y:int frag`,`y:int frag`) THEN
        REWRITE_TAC[GSYM SUBSET] THEN
      REWRITE_TAC[row_space] THEN
        MATCH_MP_TAC SUBGROUP_GENERATED_MONO THEN
      REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; MEM; IN_ELIM_THM] THEN
      MESON_TAC[]]]);;

(* (c) a finished pivot *)
let FINISHED_PIVOT = prove
 (`!J rows j a.
     FINITE J /\ j IN J /\ ~(a = &0) /\ rows_over (J DELETE j) rows
     ==> quotient_group (free_abelian_group J)
           (row_space (CONS [(j,a)] rows))
         isomorphic_group
         prod_group (integer_mod_group (num_of_int (abs a)))
           (quotient_group (free_abelian_group (J DELETE j))
              (row_space rows)) /\
         subgroup_generated (free_abelian_group J)
           (row_space (CONS [(j,a)] rows))
         isomorphic_group
         prod_group integer_group
           (subgroup_generated (free_abelian_group (J DELETE j))
              (row_space rows))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `rows_over J (CONS [(j,a)] rows)` ASSUME_TAC THENL
   [REWRITE_TAC[rows_over; ALL] THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[valid_row; MAP; strictly_sorted_by;
       LENGTH; ALL] THEN
      ARITH_TAC;
      RULE_ASSUM_TAC(REWRITE_RULE[rows_over]) THEN
      MATCH_MP_TAC ALL_IMP THEN FIRST_ASSUM(fun th ->
        EXISTS_TAC(rand(rator(concl th))) THEN REWRITE_TAC[th]) THEN
      SIMP_TAC[GSYM ALL_MEM; IN_DELETE]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`J:int->bool`; `j:int`] FREE_SPLIT_ISOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`J:int->bool`; `CONS [j,a] rows:((int#int)list)list`]
    ROW_SPACE_OVER) THEN
  MP_TAC(ISPECL [`J DELETE (j:int)`; `rows:((int#int)list)list`]
    ROW_SPACE_OVER) THEN
  MP_TAC(ISPEC `a:int` INTEGER_MULTIPLES_GROUPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2) THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`free_abelian_group (J:int->bool)`;
    `prod_group integer_group (free_abelian_group (J DELETE (j:int)))`;
    `\x. dest_frag x (j:int),frag_sub x (frag_cmul (dest_frag x j)
      (frag_of j))`;
    `row_space (CONS [j,a] rows)`] ISOMORPHISM_QUOTIENT_IMAGE) THEN
  MP_TAC(ISPECL [`J:int->bool`; `j:int`; `a:int`;
    `rows:((int#int)list)list`] PIVOT_ROW_SPACE_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
      ISOMORPHIC_GROUP_TRANS)) THEN
    TRANS_TAC ISOMORPHIC_GROUP_TRANS `prod_group (quotient_group
      integer_group {x:int | a divides x})
      (quotient_group (free_abelian_group (J DELETE j))
        (row_space rows))` THEN
    ASM_SIMP_TAC[ISOMORPHIC_QUOTIENT_PROD_GROUP] THEN
    MATCH_MP_TAC ISOMORPHIC_GROUP_PROD_GROUPS THEN
    ASM_REWRITE_TAC[ISOMORPHIC_GROUP_REFL];
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
      ISOMORPHIC_GROUP_TRANS)) THEN
    W(MP_TAC o PART_MATCH (rand o rand) PROD_GROUP_SUBGROUP_GENERATED o
      lhand o snd) THEN
    ASM_SIMP_TAC[NORMAL_SUBGROUP_IMP_SUBGROUP] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC ISOMORPHIC_GROUP_PROD_GROUPS THEN
    ASM_REWRITE_TAC[ISOMORPHIC_GROUP_REFL]]);;

(* the product of groups is associative up to isomorphism *)
let PROD_GROUP_ASSOC_ISOMORPHIC = prove
 (`!(A:A group) (B:B group) (C:C group).
     prod_group (prod_group A B) C isomorphic_group
     prod_group A (prod_group B C)`,
  REPEAT GEN_TAC THEN
    REWRITE_TAC[isomorphic_group; group_isomorphism] THEN
  MAP_EVERY EXISTS_TAC [`\((x:A,y:B),z:C). x,(y,z)`;
                        `\(x:A,(y:B,z:C)). (x,y),z`] THEN
  REWRITE_TAC[group_isomorphisms; group_homomorphism;
    PROD_GROUP; SUBSET;
    FORALL_IN_IMAGE; FORALL_PAIR_THM; IN_CROSS] THEN
  SIMP_TAC[]);;

(* (d) no rows *)
let NO_ROWS = prove
 (`!J:int->bool.
     FINITE J
     ==> quotient_group (free_abelian_group J) (row_space [])
         isomorphic_group free_power (CARD J) /\
         trivial_group (subgroup_generated (free_abelian_group J)
                          (row_space []))`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `row_space [] = {group_id (free_abelian_group
    (J:int->bool))}`
  SUBST1_TAC THENL
   [REWRITE_TAC[row_space; MEM] THEN
    MP_TAC(ISPEC `free_abelian_group (:int)`
      TRIVIAL_GROUP_SUBGROUP_GENERATED_EMPTY) THEN
    REWRITE_TAC[trivial_group; CONJUNCT2 SUBGROUP_GENERATED;
      FREE_ABELIAN_GROUP] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN REPEAT AP_TERM_TAC THEN
    SET_TAC[];
    ALL_TAC] THEN
  SIMP_TAC[TRIVIAL_GROUP_SUBGROUP_GENERATED_TRIVIAL; SUBSET_REFL] THEN
  TRANS_TAC ISOMORPHIC_GROUP_TRANS `free_abelian_group
    (J:int->bool)` THEN
  REWRITE_TAC[QUOTIENT_GROUP_TRIVIAL; free_power;
    ISOMORPHIC_FREE_ABELIAN_GROUPS] THEN
  ASM_SIMP_TAC[CARD_EQ_CARD; FINITE_NUMSEG_LT; CARD_NUMSEG_LT]);;

(* ------------------------------------------------------------------------- *)
(* Lemma "Reindexing".                                                       *)
(* ------------------------------------------------------------------------- *)

let PRODUCT_GROUP_REINDEX = prove
 (`!k l (G:K->A group) (p:L->K).
     BIJ p l k ==> product_group k G isomorphic_group product_group
       l (G o p)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?q. (!x. x IN k ==> (q:K->L) x IN l /\ p (q x) = x) /\
                    (!y. y IN l ==> p y IN k /\ q (p y) = y)`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[BIJ; INJ; SURJ]) THEN
    FIRST_ASSUM(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM;
      SKOLEM_THM] o
      CONJUNCT2 o CONJUNCT2) THEN
    MATCH_MP_TAC MONO_EXISTS THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC ISOMORPHIC_PRODUCT_GROUP_BIJECTIONS THEN
  MAP_EVERY EXISTS_TAC [`q:K->L`; `p:L->K`] THEN
  ASM_SIMP_TAC[o_THM; ISOMORPHIC_GROUP_REFL]);;

(* the product over k depends only on the factors indexed by k *)
let PRODUCT_GROUP_CONG = prove
 (`!k (G:K->A group) H.
     (!i. i IN k ==> G i = H i)
     ==> product_group k G isomorphic_group product_group k H`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ISOMORPHIC_GROUP_PRODUCT_GROUP THEN
  ASM_SIMP_TAC[ISOMORPHIC_GROUP_REFL]);;

(* Z/d1 x ... x Z/dk splits off its first factor (by reindexing along
   SUC) *)
let CYCLIC_PRODUCT_CONS = prove
 (`!d ds. cyclic_product (CONS d ds) isomorphic_group
          prod_group (integer_mod_group (num_of_int d))
            (cyclic_product ds)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cyclic_product; LENGTH] THEN
  SUBGOAL_THEN `{i:num | i < SUC (LENGTH (ds:int list))} =
                0 INSERT IMAGE SUC {i | i < LENGTH ds}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INSERT; IN_IMAGE; IN_ELIM_THM] THEN
    INDUCT_TAC THEN REWRITE_TAC[NOT_SUC; SUC_INJ; LT_0; LT_SUC] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ISOMORPHIC_PRODUCT_GROUP_INSERT o
    lhand o snd) THEN
  REWRITE_TAC[IN_IMAGE; NOT_SUC] THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP
    (REWRITE_RULE[IMP_CONJ] ISOMORPHIC_GROUP_TRANS)) THEN
  REWRITE_TAC[EL; HD] THEN
    MATCH_MP_TAC ISOMORPHIC_GROUP_PROD_GROUPS THEN
  REWRITE_TAC[ISOMORPHIC_GROUP_REFL] THEN
  TRANS_TAC ISOMORPHIC_GROUP_TRANS
    `product_group {i | i < LENGTH (ds:int list)}
       ((\i. integer_mod_group (num_of_int (EL i (CONS d
         ds)))) o SUC)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PRODUCT_GROUP_REINDEX THEN
    REWRITE_TAC[BIJ; INJ; SURJ; IN_IMAGE; SUC_INJ] THEN MESON_TAC[];
    MATCH_MP_TAC PRODUCT_GROUP_CONG THEN REWRITE_TAC[o_THM; EL; TL]]);;

(* the first two factors of a threefold product can be exchanged *)
let PROD_GROUP_EXCHANGE = prove
 (`!(A:A group) (B:B group) (C:C group).
     prod_group A (prod_group B C) isomorphic_group
     prod_group B (prod_group A C)`,
  REPEAT GEN_TAC THEN
  TRANS_TAC ISOMORPHIC_GROUP_TRANS `prod_group (prod_group (A:A group)
    (B:B group)) (C:C group)`
  THEN CONJ_TAC THENL
   [ONCE_REWRITE_TAC[ISOMORPHIC_GROUP_SYM] THEN
    REWRITE_TAC[PROD_GROUP_ASSOC_ISOMORPHIC];
    ALL_TAC] THEN
  TRANS_TAC ISOMORPHIC_GROUP_TRANS `prod_group (prod_group (B:B group)
    (A:A group)) (C:C group)`
  THEN REWRITE_TAC[PROD_GROUP_ASSOC_ISOMORPHIC] THEN
  MATCH_MP_TAC ISOMORPHIC_GROUP_PROD_GROUPS THEN
  REWRITE_TAC[ISOMORPHIC_GROUP_REFL] THEN
  ONCE_REWRITE_TAC[ISOMORPHIC_GROUP_PROD_GROUP_SWAP_LEFT] THEN
  REWRITE_TAC[ISOMORPHIC_GROUP_REFL]);;

(* a factor in the middle of Z/d1 x ... x Z/dk can be moved to the front *)
let CYCLIC_PRODUCT_MOVE = prove
 (`!u d w. cyclic_product (APPEND u (CONS d w)) isomorphic_group
           prod_group (integer_mod_group (num_of_int d))
             (cyclic_product (APPEND u w))`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[APPEND; CYCLIC_PRODUCT_CONS] THEN
  REPEAT GEN_TAC THEN
  TRANS_TAC ISOMORPHIC_GROUP_TRANS
    `prod_group (integer_mod_group (num_of_int h))
       (prod_group (integer_mod_group (num_of_int d))
          (cyclic_product (APPEND t w)))` THEN
  CONJ_TAC THENL
   [TRANS_TAC ISOMORPHIC_GROUP_TRANS
      `prod_group (integer_mod_group (num_of_int h))
         (cyclic_product (APPEND t (CONS d w)))` THEN
    ASM_SIMP_TAC[CYCLIC_PRODUCT_CONS; ISOMORPHIC_GROUP_PROD_GROUPS;
      ISOMORPHIC_GROUP_REFL];
    ALL_TAC] THEN
  TRANS_TAC ISOMORPHIC_GROUP_TRANS
    `prod_group (integer_mod_group (num_of_int d))
       (prod_group (integer_mod_group (num_of_int h))
          (cyclic_product (APPEND t w)))` THEN
  REWRITE_TAC[PROD_GROUP_EXCHANGE] THEN
  MATCH_MP_TAC ISOMORPHIC_GROUP_PROD_GROUPS THEN
  REWRITE_TAC[ISOMORPHIC_GROUP_REFL] THEN
  ONCE_REWRITE_TAC[ISOMORPHIC_GROUP_SYM] THEN
  REWRITE_TAC[CYCLIC_PRODUCT_CONS]);;

(* a permutation of the empty list is empty *)
let LIST_PERMUTATION_NIL = prove
 (`!es:A list. list_permutation [] es ==> es = []`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[list_permutation; NOT_CONS_NIL] THEN
  DISCH_THEN(MP_TAC o SPEC `h:A`) THEN
  REWRITE_TAC[FILTER; LENGTH] THEN ARITH_TAC);;

(* a permutation of CONS d t is t with d inserted somewhere *)
let LIST_PERMUTATION_CONS_SPLIT = prove
 (`!d t es:A list.
     list_permutation (CONS d t) es
     ==> ?u w. es = APPEND u (CONS d w)
       /\ list_permutation t (APPEND u w)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `MEM (d:A) es` MP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC
     `d:A` o REWRITE_RULE[list_permutation]) THEN
    REWRITE_TAC[FILTER; LENGTH] THEN
    SPEC_TAC(`es:A list`,`es:A list`) THEN
    LIST_INDUCT_TAC THEN REWRITE_TAC[FILTER; LENGTH; MEM] THEN
    REWRITE_TAC[NOT_SUC] THEN COND_CASES_TAC THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[MEM_APPEND_DECOMPOSE] THEN
  MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
    MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `w:A list` THEN DISCH_THEN SUBST_ALL_TAC THEN
  REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[list_permutation]) THEN
  REWRITE_TAC[list_permutation; FILTER_APPEND; LENGTH_APPEND;
    FILTER] THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `x:A` THEN
  COND_CASES_TAC THEN REWRITE_TAC[LENGTH; LENGTH_APPEND] THEN
    ARITH_TAC);;

let CYCLIC_PRODUCT_PERMUTATION = prove
 (`!ds es. list_permutation ds es
           ==> cyclic_product ds isomorphic_group cyclic_product es`,
  LIST_INDUCT_TAC THEN REPEAT STRIP_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o MATCH_MP LIST_PERMUTATION_NIL) THEN
    REWRITE_TAC[ISOMORPHIC_GROUP_REFL];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `u:int list` (X_CHOOSE_THEN `w:int list`
    STRIP_ASSUME_TAC) o MATCH_MP LIST_PERMUTATION_CONS_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN
  TRANS_TAC ISOMORPHIC_GROUP_TRANS
    `prod_group (integer_mod_group (num_of_int h))
       (cyclic_product (APPEND u w))` THEN
  CONJ_TAC THENL
   [TRANS_TAC ISOMORPHIC_GROUP_TRANS
      `prod_group (integer_mod_group (num_of_int h))
        (cyclic_product t)` THEN
    ASM_SIMP_TAC[CYCLIC_PRODUCT_CONS; ISOMORPHIC_GROUP_PROD_GROUPS;
      ISOMORPHIC_GROUP_REFL];
    ONCE_REWRITE_TAC[ISOMORPHIC_GROUP_SYM] THEN
    REWRITE_TAC[CYCLIC_PRODUCT_MOVE]]);;

let CYCLIC_PRODUCT_APPEND = prove
 (`!ds es. cyclic_product (APPEND ds es) isomorphic_group
           prod_group (cyclic_product ds) (cyclic_product es)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cyclic_product; LENGTH_APPEND] THEN
  SUBGOAL_THEN
   `{i:num | i < LENGTH (ds:int list) + LENGTH (es:int list)} =
    {i | i < LENGTH ds} UNION IMAGE (\i. LENGTH ds + i) {i |
      i < LENGTH es}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNION; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN EQ_TAC THENL
     [DISCH_TAC THEN ASM_CASES_TAC `i < LENGTH (ds:int list)` THEN
      ASM_REWRITE_TAC[] THEN EXISTS_TAC `i - LENGTH (ds:int list)` THEN
      ASM_ARITH_TAC;
      STRIP_TAC THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand)
    ISOMORPHIC_PRODUCT_GROUP_DISJOINT_UNION o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; IN_IMAGE; IN_ELIM_THM;
      NOT_IN_EMPTY] THEN ARITH_TAC;
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ] ISOMORPHIC_GROUP_TRANS))] THEN
  MATCH_MP_TAC ISOMORPHIC_GROUP_PROD_GROUPS THEN CONJ_TAC THENL
   [MATCH_MP_TAC PRODUCT_GROUP_CONG THEN
     SIMP_TAC[IN_ELIM_THM; EL_APPEND];
    ALL_TAC] THEN
  TRANS_TAC ISOMORPHIC_GROUP_TRANS
    `product_group {i | i < LENGTH (es:int list)}
       ((\i. integer_mod_group (num_of_int (EL i (APPEND ds es)))) o
        (\i. LENGTH (ds:int list) + i))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PRODUCT_GROUP_REINDEX THEN
    REWRITE_TAC[BIJ; INJ; SURJ; IN_IMAGE; EQ_ADD_LCANCEL] THEN
      MESON_TAC[];
    MATCH_MP_TAC PRODUCT_GROUP_CONG THEN
    REWRITE_TAC[o_THM; EL_APPEND; ARITH_RULE `~(a + i < a:num)`;
      ADD_SUB2]]);;

let FREE_POWER_PRODUCT = prove
 (`!k. free_power k isomorphic_group
       product_group {i | i < k} (\i. integer_group)`,
  GEN_TAC THEN REWRITE_TAC[free_power] THEN
  ONCE_REWRITE_TAC[ISOMORPHIC_GROUP_SYM] THEN
  SIMP_TAC[GSYM SUM_GROUP_EQ_PRODUCT_GROUP; FINITE_NUMSEG_LT] THEN
  REWRITE_TAC[ISOMORPHIC_SUM_INTEGER_GROUP]);;

let FREE_POWER_ADD = prove
 (`!a b. free_power (a + b) isomorphic_group
         prod_group (free_power a) (free_power b)`,
  REPEAT GEN_TAC THEN
  TRANS_TAC ISOMORPHIC_GROUP_TRANS
    `product_group {i | i < a + b} (\i:num. integer_group)` THEN
  REWRITE_TAC[FREE_POWER_PRODUCT] THEN
  SUBGOAL_THEN
   `{i:num | i < a + b} = {i | i < a} UNION IMAGE (\i. a + i)
     {i | i < b}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNION; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN EQ_TAC THENL
     [DISCH_TAC THEN ASM_CASES_TAC `i < a:num` THEN
      ASM_REWRITE_TAC[] THEN EXISTS_TAC `i - a:num` THEN ASM_ARITH_TAC;
      STRIP_TAC THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand)
    ISOMORPHIC_PRODUCT_GROUP_DISJOINT_UNION o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; IN_IMAGE; IN_ELIM_THM;
      NOT_IN_EMPTY] THEN ARITH_TAC;
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ] ISOMORPHIC_GROUP_TRANS))] THEN
  MATCH_MP_TAC ISOMORPHIC_GROUP_PROD_GROUPS THEN
  ONCE_REWRITE_TAC[ISOMORPHIC_GROUP_SYM] THEN
  REWRITE_TAC[FREE_POWER_PRODUCT] THEN
  TRANS_TAC ISOMORPHIC_GROUP_TRANS
    `product_group {i | i < b} ((\i:num. integer_group) o (\i.
      a + i))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[o_DEF; FREE_POWER_PRODUCT];
    ONCE_REWRITE_TAC[ISOMORPHIC_GROUP_SYM] THEN
    MATCH_MP_TAC PRODUCT_GROUP_REINDEX THEN
    REWRITE_TAC[BIJ; INJ; SURJ; IN_IMAGE; EQ_ADD_LCANCEL] THEN
      MESON_TAC[]]);;

(* the empty product of cyclic groups is trivial *)
let CYCLIC_PRODUCT_NIL = prove
 (`trivial_group (cyclic_product [])`,
  REWRITE_TAC[cyclic_product; TRIVIAL_PRODUCT_GROUP; LENGTH;
    IN_ELIM_THM;
    LT]);;

(* the product of one cyclic group Z/d is Z/d *)
let CYCLIC_PRODUCT_SING = prove
 (`!d. cyclic_product [d] isomorphic_group
       integer_mod_group (num_of_int d)`,
  GEN_TAC THEN REWRITE_TAC[cyclic_product; LENGTH] THEN
  SUBGOAL_THEN `{i:num | i < SUC 0} = {0}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\i. integer_mod_group (num_of_int (EL i [d:int]))`;
    `0`] ISOMORPHIC_PRODUCT_GROUP_SING) THEN
  REWRITE_TAC[EL; HD]);;

(* Z^0 is trivial *)
let FREE_POWER_ZERO = prove
 (`trivial_group (free_power 0)`,
  REWRITE_TAC[free_power; LT; EMPTY_GSPEC; trivial_group;
    FREE_ABELIAN_GROUP] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING; SUBSET_EMPTY;
    FRAG_SUPPORT_EQ_EMPTY]);;

(* Z^1 is Z *)
let FREE_POWER_ONE = prove
 (`free_power 1 isomorphic_group integer_group`,
  REWRITE_TAC[free_power] THEN
  SUBGOAL_THEN `{i:num | i < 1} = {0}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN ARITH_TAC;
    ONCE_REWRITE_TAC[ISOMORPHIC_GROUP_SYM] THEN
    REWRITE_TAC[ISOMORPHIC_GROUP_INTEGER_FREE_ABELIAN_GROUP_SING]]);;

(* dropping the empty rows keeps the rows over J and the row space *)
let ROWS_FILTER_NONEMPTY = prove
 (`!J rows.
     rows_over J rows
     ==> rows_over J (FILTER (\r:(int#int)list. ~(r = [])) rows) /\
         row_space (FILTER (\r:(int#int)list. ~(r = [])) rows) =
         row_space rows`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rows_over; ALL_FILTER] THEN
  DISCH_TAC THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[GSYM ALL_MEM]) THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC ROW_SPACE_EQ THEN
  SIMP_TAC[ROW_SPACE_CLOSURE; MEM_FILTER] THEN
  X_GEN_TAC `r:(int#int)list` THEN
  ASM_CASES_TAC `r:(int#int)list = []` THEN
  ASM_SIMP_TAC[ROW_SPACE_CLOSURE; MEM_FILTER] THEN DISCH_TAC THEN
  REWRITE_TAC[row_frag] THEN
  MP_TAC(ISPECL [`free_abelian_group (:int)`;
    `row_space (FILTER (\r:(int#int)list. ~(r = [])) rows)`]
    IN_SUBGROUP_ID) THEN
  REWRITE_TAC[ROW_SPACE_CLOSURE; FREE_ABELIAN_GROUP]);;

(* the entry of a valid row in the column of one of its entries *)
let ROW_ENTRY_MEM_EQ = prove
 (`!r k b. valid_row r /\ MEM (k,b) r ==> row_entry r k = b`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MEM] THEN
  SUBST1_TAC(ISPEC `h:int#int` (GSYM PAIR)) THEN
  REWRITE_TAC[VALID_ROW_CONS; row_entry; PAIR_EQ] THEN
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `k = FST (h:int#int) /\ b = SND h` THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FST (h:int#int) < k` ASSUME_TAC THENL
   [UNDISCH_TAC `ALL (\e:int#int. FST (h:int#int) < FST e) t` THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN
    DISCH_THEN(MP_TAC o SPEC `(k:int,b:int)`) THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[INT_ARITH `a < k ==> ~(a = k) /\ ~(a > k)`]]);;

(* a nonzero entry of a valid row occurs in it *)
let ROW_ENTRY_MEM = prove
 (`!r j. valid_row r /\ ~(row_entry r j = &0)
         ==> MEM (j,row_entry r j) r`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[row_entry; MEM] THEN
  SUBST1_TAC(ISPEC `h:int#int` (GSYM PAIR)) THEN
  REWRITE_TAC[VALID_ROW_CONS; row_entry; PAIR_EQ] THEN
  REPEAT GEN_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[]);;

(* rows over J whose entries in column j are all zero are rows over
   J minus j *)
let ROWS_OVER_DELETE = prove
 (`!J rows j.
     rows_over J rows /\ ALL (\r. row_entry r j = &0) rows
     ==> rows_over (J DELETE j) rows`,
  SUBGOAL_THEN `!r k b. valid_row r /\ MEM (k,b) r ==> ~(b = &0)`
  ASSUME_TAC THENL
   [REWRITE_TAC[valid_row; GSYM ALL_MEM] THEN MESON_TAC[SND];
    ALL_TAC] THEN
  REWRITE_TAC[rows_over; GSYM ALL_MEM; IN_DELETE; FORALL_PAIR_THM] THEN
  ASM_MESON_TAC[ROW_ENTRY_MEM_EQ]);;

(* filtering out an index before the current one keeps the list *)
let LIST_FILTERI_PAST = prove
 (`!(t:A list) k p.
     p < k ==> list_filteri_from k (\q r. ~(q = p)) t = t`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[list_filteri_from] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(k:int = p) /\ p < k + &1` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ASM_SIMP_TAC[]]);;

(* filtering out the index k + n removes exactly the element EL n *)
let LIST_FILTERI_DROP = prove
 (`!(rows:A list) k n.
     n < LENGTH rows
     ==> LENGTH (list_filteri_from k (\q r. ~(q = k + &n)) rows) + 1 =
         LENGTH rows /\
         (!r. MEM r (list_filteri_from k (\q r. ~(q = k + &n)) rows)
              ==> MEM r rows) /\
         (!r. MEM r rows
              ==> r = EL n rows \/
                  MEM r (list_filteri_from k (\q r.
                    ~(q = k + &n)) rows))`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; CONJUNCT1 LT] THEN
  GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[list_filteri_from; EL; HD; TL; LT_0; MEM;
    INT_ADD_RID] THENL
   [SIMP_TAC[LIST_FILTERI_PAST; INT_ARITH `k:int < k + &1`] THEN
    MESON_TAC[ADD1];
    ALL_TAC] THEN
  REWRITE_TAC[LT_SUC] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(k:int = k + &(SUC n)) /\
                k + &(SUC n) = (k + &1) + &n` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[LENGTH; MEM] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`k + &1:int`; `n:num`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ADD_CLAUSES] THEN ASM_MESON_TAC[]);;

(* a valid row whose vector lies over J has all its columns in J *)
let ROW_COLUMNS_SUPPORT = prove
 (`!J r. valid_row r /\ frag_support (row_frag r) SUBSET J
         ==> ALL (\e. FST e IN J) r`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`k:int`; `c:int`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
  REWRITE_TAC[frag_support; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[GSYM ROW_ENTRY] THEN
  MP_TAC(SPECL [`r:(int#int)list`; `k:int`;
    `c:int`] ROW_ENTRY_MEM_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  UNDISCH_TAC `valid_row r` THEN
    REWRITE_TAC[valid_row; GSYM ALL_MEM] THEN
  DISCH_THEN(MP_TAC o SPEC `(k:int,c:int)` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[]);;

(* a row space is closed under sums, differences and multiples *)
let ROW_SPACE_OPS = prove
 (`!rows x y n.
     (x IN row_space rows /\ y IN row_space rows
      ==> frag_add x y IN row_space rows /\
          frag_sub x y IN row_space rows) /\
     (x IN row_space rows ==> frag_cmul n x IN row_space rows)`,
  MESON_TAC[ROW_SPACE_CLOSURE]);;

(* the elimination step of diagonal_reduce: the pivot row and the
   reduced other rows have the same row space, the pivot is a
   smallest entry, and the entries left in its column are smaller *)
let ELIMINATION_STEP = prove
 (`!J rows v len p j a pivot_row others'.
     rows_over J rows /\
     smallest_entry rows = SOME (v,len,p,j,a) /\
     pivot_row = list_nth rows p /\
     others' =
       MAP (\r. let b = row_entry r j in
                if b = &0 then r
                else add_scaled_row r (negate_int (quotient_int b a))
                       pivot_row)
           (list_filteri (\q r. ~(q = p)) rows)
     ==> rows_over J (CONS pivot_row others') /\
         row_space (CONS pivot_row others') = row_space rows /\
         LENGTH others' + 1 = LENGTH rows /\
         MEM (j,a) pivot_row /\ ~(a = &0) /\ j IN J /\ v = abs a /\
         (!r k b. MEM r rows /\ MEM (k,b) r ==> abs a <= abs b) /\
         (!r. MEM r others' ==> abs (row_entry r j) < abs a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!r. MEM r rows ==> valid_row r
    /\ ALL (\e. FST e IN J) r`
  ASSUME_TAC THENL
   [UNDISCH_TAC `rows_over J rows` THEN
    REWRITE_TAC[rows_over; GSYM ALL_MEM] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC `rows:((int#int)list)list` SMALLEST_ENTRY) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[ALL_MEM]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`v:int`; `len:int`; `p:int`; `j:int`;
    `a:int`] o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `n:num` SUBST_ALL_TAC o
    REWRITE_RULE[GSYM INT_OF_NUM_EXISTS] o
    check (fun th -> concl th = `&0 <= p`)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[list_length; list_nth; INT_OF_NUM_LT;
    NUM_OF_INT_OF_NUM]) THEN
  MP_TAC(ISPECL [`rows:((int#int)list)list`; `&0:int`; `n:num`]
    LIST_FILTERI_DROP) THEN
  ASM_REWRITE_TAC[INT_ADD_LID; GSYM list_filteri] THEN
  ABBREV_TAC `rest = list_filteri (\q r:(int#int)list.
    ~(q = &n)) rows` THEN
  STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)) &&
    mem (name_of(lhs(concl th))) ["pivot_row"; "others'"; "v"]))) THEN
  REWRITE_TAC[list_nth; NUM_OF_INT_OF_NUM] THEN
  ABBREV_TAC `pivot_row = EL n (rows:((int#int)list)list)` THEN
  SUBGOAL_THEN `MEM (pivot_row:(int#int)list) rows` ASSUME_TAC THENL
   [EXPAND_TAC "pivot_row" THEN ASM_MESON_TAC[MEM_EL]; ALL_TAC] THEN
  SUBGOAL_THEN `valid_row pivot_row /\ ALL (\e. FST e IN J) pivot_row`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `row_entry pivot_row j = a` ASSUME_TAC THENL
   [ASM_MESON_TAC[ROW_ENTRY_MEM_EQ]; ALL_TAC] THEN
  ABBREV_TAC `elim = \r. let b = row_entry r j in
                if b = &0 then r
                else add_scaled_row r (negate_int (quotient_int b a))
                       pivot_row` THEN
  SUBGOAL_THEN
   `!r. MEM r rows
        ==> valid_row (elim r) /\ ALL (\e. FST e IN J) (elim r) /\
            (?c. row_frag (elim r) =
                 frag_add (row_frag r) (frag_cmul c (row_frag
                   pivot_row))) /\
            abs (row_entry (elim r) j) < abs a`
  ASSUME_TAC THENL
   [X_GEN_TAC `r:(int#int)list` THEN DISCH_TAC THEN
    SUBGOAL_THEN `valid_row r /\ ALL (\e. FST e IN J) r`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    EXPAND_TAC "elim" THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
     [CONJ_TAC THENL
       [EXISTS_TAC `&0:int` THEN CONV_TAC FRAG_MODULE;
        ASM_REWRITE_TAC[INT_ABS_NUM; GSYM INT_ABS_NZ]];
      ALL_TAC] THEN
    MP_TAC(SPECL [`r:(int#int)list`;
      `negate_int (quotient_int (row_entry r j) a)`;
      `pivot_row:(int#int)list`] ADD_SCALED_ROW) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC ROW_COLUMNS_SUPPORT THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL [`J:int->bool`; `r:(int#int)list`]
        ROW_FRAG_OVER) THEN
      MP_TAC(SPECL [`J:int->bool`; `pivot_row:(int#int)list`]
        ROW_FRAG_OVER) THEN
      ASM_REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN
      MP_TAC(ISPECL [`row_frag r`; `frag_cmul
        (negate_int (quotient_int (row_entry r j) a))
        (row_frag pivot_row)`] FRAG_SUPPORT_ADD) THEN
      MP_TAC(ISPECL [`negate_int (quotient_int (row_entry r j) a)`;
        `row_frag pivot_row`] FRAG_SUPPORT_CMUL) THEN
      SET_TAC[];
      MESON_TAC[];
      MP_TAC(SPECL [`add_scaled_row r
          (negate_int (quotient_int (row_entry r j) a)) pivot_row`;
        `j:int`] ROW_ENTRY) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[DEST_FRAG_ADD; DEST_FRAG_CMUL; GSYM ROW_ENTRY] THEN
      MP_TAC(SPECL [`row_entry r j`;
        `a:int`] QUOTIENT_REMAINDER_INT) THEN
      ASM_REWRITE_TAC[negate_int] THEN
      SPEC_TAC(`remainder_int (row_entry r j) a`,`rr:int`) THEN
      SPEC_TAC(`quotient_int (row_entry r j) a`,`qq:int`) THEN
      SPEC_TAC(`row_entry r j`,`bb:int`) THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[LENGTH_MAP; MEM_MAP] THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[rows_over; ALL] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ALL_MAP; o_DEF] THEN ONCE_REWRITE_TAC[GSYM ALL_MEM] THEN
    X_GEN_TAC `r:(int#int)list` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `r:(int#int)list` o check (fun th ->
      is_forall(concl th) && can (find_term (fun t ->
        t = `elim:(int#int)list->(int#int)list`)) (concl th))) THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC ROW_SPACE_EQ THEN REWRITE_TAC[MEM; MEM_MAP] THEN
    CONJ_TAC THEN X_GEN_TAC `r:(int#int)list` THENL
     [DISCH_TAC THEN
      SUBGOAL_THEN `r:(int#int)list = pivot_row \/ MEM r rest`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[];
        ASM_SIMP_TAC[ROW_SPACE_OPS; ROW_SPACE_CLOSURE; MEM];
        ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `r:(int#int)list` o check (fun th ->
        is_forall(concl th) && can (find_term (fun t ->
          t = `elim:(int#int)list->(int#int)list`)) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `c:int` (fun th ->
        SUBGOAL_THEN `row_frag r = frag_sub (row_frag (elim r))
                        (frag_cmul c (row_frag pivot_row))` SUBST1_TAC
        THENL [REWRITE_TAC[th] THEN CONV_TAC FRAG_MODULE; ALL_TAC]) o
        CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
      SUBGOAL_THEN `MEM (elim (r:(int#int)list):(int#int)list)
                      (CONS pivot_row (MAP elim rest))` ASSUME_TAC THENL
       [REWRITE_TAC[MEM; MEM_MAP] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[ROW_SPACE_OPS; ROW_SPACE_CLOSURE; MEM];
      DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC
        (X_CHOOSE_THEN `x:(int#int)list` STRIP_ASSUME_TAC)) THEN
      ASM_SIMP_TAC[ROW_SPACE_OPS; ROW_SPACE_CLOSURE] THEN
      SUBGOAL_THEN `MEM (x:(int#int)list) rows` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:(int#int)list` o check (fun th ->
        is_forall(concl th) && can (find_term (fun t ->
          t = `elim:(int#int)list->(int#int)list`)) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[ROW_SPACE_OPS; ROW_SPACE_CLOSURE]];
    ASM_MESON_TAC[ALL_MEM; FST];
    ASM_MESON_TAC[]]);;

(* the elements of a filter-map are the SOME values of the elements
   (as MEM_LIST_FILTER_MAP of proof/complexes.ml, which the session pB
   does not have) *)
let LIST_FILTER_MAP_MEM = prove
 (`!(f:A->B option) l y.
     MEM y (list_filter_map f l) <=> ?x. MEM x l /\ f x = SOME y`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
    REWRITE_TAC[list_filter_map; MEM] THEN
  GEN_TAC THEN
  MP_TAC(ISPEC `(f:A->B option) h` (cases "option")) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[option_DISTINCT; option_INJ] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN ASM_REWRITE_TAC[MEM] THEN
  ASM_MESON_TAC[option_DISTINCT; option_INJ]);;

(* a filter-map of a valid row that keeps the columns and gives nonzero
   entries is a valid row *)
let ROW_FILTER_MAP_VALID = prove
 (`!f P. valid_row P /\
         (!x e. MEM x P /\ f x = SOME e
                ==> FST e = FST x /\ ~(SND e = &0))
         ==> valid_row (list_filter_map
           (f:int#int->(int#int)option) P)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
    REWRITE_TAC[list_filter_map; MEM] THEN
  MP_TAC(ISPEC `h:int#int` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `k:int` (X_CHOOSE_THEN `c:int`
    SUBST1_TAC)) THEN
  REWRITE_TAC[VALID_ROW_CONS] THEN STRIP_TAC THEN
  SUBGOAL_THEN `valid_row (list_filter_map f (t:(int#int)list))`
  ASSUME_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `(f:int#int->(int#int)option) (k,
    c)` (cases "option")) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `a:int#int` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `k':int` (X_CHOOSE_THEN `c':int`
    SUBST_ALL_TAC)) THEN
  REWRITE_TAC[VALID_ROW_CONS] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`(k:int,c:int)`; `(k':int,c':int)`] o
    check (is_forall o concl)) THEN
  REWRITE_TAC[FST; SND] THEN ANTS_TAC THENL
    [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `ALL (\e:int#int. k < FST e) t` THEN
  REWRITE_TAC[GSYM ALL_MEM; LIST_FILTER_MAP_MEM] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`e:int#int`; `x:int#int`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x:int#int`; `e:int#int`]) THEN
  ASM_SIMP_TAC[]);;

(* the reduced pivot row is the pivot row plus a times a vector that is
   zero in column j and lives on the columns of the pivot row *)
let REDUCED_ROW_FRAG = prove
 (`!J j a P.
     ~(a = &0)
     ==> row_frag
           (list_filter_map
              (\(k,c). if k = j then SOME (k,c)
                       else let r = remainder_int c a in
                            if r = &0 then NONE else SOME (k,r)) P) =
         frag_add (row_frag P)
           (frag_cmul a (row_frag
              (MAP (\(k,c). k, if k = j then &0
                               else --(quotient_int c a)) P))) /\
         dest_frag (row_frag
           (MAP (\(k,c). k, if k = j then &0
                            else --(quotient_int c a)) P)) j = &0 /\
         (ALL (\e. FST e IN J) P
          ==> ALL (\e. FST e IN J)
                (MAP (\(k,c). k, if k = j then &0
                                 else --(quotient_int c a)) P))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN SPEC_TAC(`P:(int#int)list`,
    `P:(int#int)list`) THEN
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[list_filter_map; MAP; row_frag; ALL; DEST_FRAG_0] THEN
  POP_ASSUM STRIP_ASSUME_TAC THEN
  MP_TAC(ISPEC `h:int#int` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `k:int` (X_CHOOSE_THEN `c:int`
    SUBST1_TAC)) THEN
  CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF; FST; SND] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF]) THEN
  MP_TAC(SPECL [`c:int`; `a:int`] QUOTIENT_REMAINDER_INT) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`remainder_int c a`,`rr:int`) THEN
  SPEC_TAC(`quotient_int c a`,`qq:int`) THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  ASM_CASES_TAC `k:int = j` THEN ASM_REWRITE_TAC[] THEN
  TRY(ASM_CASES_TAC `rr:int = &0`) THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  REWRITE_TAC[row_frag; FST; SND] THEN
  REPEAT CONJ_TAC THEN
  TRY(STRIP_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
    can (find_term (fun t -> t = `row_frag`)) (concl th)))) THEN
  REWRITE_TAC[FRAG_EQ; FUN_EQ_THM; DEST_FRAG_ADD; DEST_FRAG_CMUL;
    DEST_FRAG_OF; DEST_FRAG_0] THEN
  REPEAT DISCH_TAC THEN TRY GEN_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT(POP_ASSUM MP_TAC) THEN INT_ARITH_TAC);;

(* reducing the pivot row modulo its pivot (the others being zero in
   the pivot column) keeps the rows over J, makes its other entries
   smaller than the pivot, and gives isomorphic quotient and subgroup *)
let REDUCED_ROW_STEP = prove
 (`!J pivot_row others' j a reduced_row.
     FINITE J /\ rows_over J (CONS pivot_row others') /\
     MEM (j,a) pivot_row /\
     ~EX (\r. ~(row_entry r j = &0)) others' /\
     reduced_row =
       list_filter_map
         (\(k,c). if k = j then SOME (k,c)
                  else let r = remainder_int c a in
                       if r = &0 then NONE else SOME (k,r))
         pivot_row
     ==> rows_over J (CONS reduced_row others') /\
         MEM (j,a) reduced_row /\
         (!k c. MEM (k,c) reduced_row /\ ~(k = j) ==> abs c < abs a) /\
         quotient_group (free_abelian_group J)
           (row_space (CONS pivot_row others'))
         isomorphic_group
         quotient_group (free_abelian_group J)
           (row_space (CONS reduced_row others')) /\
         subgroup_generated (free_abelian_group J)
           (row_space (CONS pivot_row others'))
         isomorphic_group
         subgroup_generated (free_abelian_group J)
           (row_space (CONS reduced_row others'))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[rows_over; ALL] o
    check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
      "rows_over" with Failure _ -> false)) THEN
  SUBGOAL_THEN `~(a = &0) /\ (j:int) IN J` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `valid_row pivot_row` THEN
    UNDISCH_TAC `ALL (\e. FST e IN J) (pivot_row:(int#int)list)` THEN
    REWRITE_TAC[valid_row; GSYM ALL_MEM] THEN
    DISCH_THEN(MP_TAC o SPEC `(j:int,a:int)`) THEN
    DISCH_THEN(fun th -> DISCH_THEN(MP_TAC o SPEC `(j:int,a:int)` o
      CONJUNCT2) THEN MP_TAC th) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e:int#int. MEM e reduced_row
        ==> ?k c. MEM (k,c) (pivot_row:(int#int)list) /\ FST e = k /\
                  (k = j /\ SND e = c \/
                   ~(k = j) /\ SND e = remainder_int c a /\
                   ~(SND e = &0))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th -> if is_eq(concl th) && is_var(lhs(concl th))
      then SUBST1_TAC th else failwith "") THEN
    REWRITE_TAC[LIST_FILTER_MAP_MEM; FORALL_PAIR_THM;
      EXISTS_PAIR_THM] THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`k':int`; `c':int`; `k:int`; `c:int`] THEN
    CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
    COND_CASES_TAC THEN TRY COND_CASES_TAC THEN
    REWRITE_TAC[option_INJ; option_DISTINCT; PAIR_EQ] THEN
    STRIP_TAC THEN MAP_EVERY EXISTS_TAC [`k:int`; `c:int`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `valid_row reduced_row` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if is_eq(concl th) && is_var(lhs(concl th))
      then SUBST1_TAC th else failwith "") THEN
    MATCH_MP_TAC ROW_FILTER_MAP_VALID THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`k:int`; `c:int`; `k':int`; `c':int`] THEN
    CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
    COND_CASES_TAC THEN TRY COND_CASES_TAC THEN
    REWRITE_TAC[option_INJ; option_DISTINCT; PAIR_EQ] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `valid_row pivot_row` THEN
    REWRITE_TAC[valid_row; GSYM ALL_MEM] THEN
    DISCH_THEN(MP_TAC o SPEC `(k:int,c:int)` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `MEM (j:int,a:int) reduced_row` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if is_eq(concl th) && is_var(lhs(concl th))
      then SUBST1_TAC th else failwith "") THEN
    REWRITE_TAC[LIST_FILTER_MAP_MEM] THEN
      EXISTS_TAC `(j:int,a:int)` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ALL (\e. FST e IN J) (reduced_row:(int#int)list)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `e:int#int` THEN
    DISCH_THEN(fun th -> FIRST_ASSUM(MP_TAC o C MATCH_MP th o
      check (is_forall o concl))) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ALL (\e. FST e IN J) (pivot_row:(int#int)list)` THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN
    DISCH_THEN(MP_TAC o SPEC `(k:int,c:int)`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[rows_over; ALL] THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`k:int`; `c:int`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(k:int,c:int)` o
      check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[FST; SND] THEN
    DISCH_THEN(X_CHOOSE_THEN `k0:int` (X_CHOOSE_THEN `c0:int`
      STRIP_ASSUME_TAC)) THEN
    MP_TAC(SPECL [`c0:int`; `a:int`] QUOTIENT_REMAINDER_INT) THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> if is_eq(concl th) && is_var(lhs(concl th))
    then REWRITE_TAC[GSYM th] else failwith "") THEN
  MP_TAC(SPECL [`J:int->bool`; `j:int`; `a:int`;
    `pivot_row:(int#int)list`] REDUCED_ROW_FRAG) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th -> if is_eq(concl th) && is_var(lhs(concl th))
    then REWRITE_TAC[GSYM th] else failwith "") THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_eq(concl th) &&
    is_var(lhs(concl th)))) THEN
  ABBREV_TAC `v = row_frag (MAP (\(k,c). k, if k = j then &0
                                   else --(quotient_int c a))
                                     pivot_row)` THEN
  STRIP_TAC THEN
  ABBREV_TAC `sigma = \x:int frag. frag_add x (frag_cmul
    (dest_frag x j) v)`
  THEN
  SUBGOAL_THEN `group_isomorphism (free_abelian_group J,
    free_abelian_group J)
                  (sigma:int frag->int frag)` ASSUME_TAC THENL
   [EXPAND_TAC "sigma" THEN MATCH_MP_TAC COLUMN_MAP_ISOMORPHISM THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "v" THEN
      MATCH_MP_TAC ROW_FRAG_OVER THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `rows_over J (CONS reduced_row others')` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[rows_over; ALL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`J:int->bool`;
    `CONS (reduced_row:(int#int)list) others'`]
    ROW_SPACE_OVER) THEN
  MP_TAC(ISPECL [`J:int->bool`;
    `CONS (pivot_row:(int#int)list) others'`]
    ROW_SPACE_OVER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`free_abelian_group (J:int->bool)`;
    `free_abelian_group (J:int->bool)`; `sigma:int frag->int frag`;
    `row_space (CONS (pivot_row:(int#int)list) others')`]
      ISOMORPHISM_QUOTIENT_IMAGE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (sigma:int frag->int frag)
                  (row_space (CONS (pivot_row:(int#int)list) others')) =
                row_space (CONS (reduced_row:(int#int)list) others')`
  (fun th -> REWRITE_TAC[th]) THEN
  SUBGOAL_THEN
   `sigma (row_frag pivot_row) = row_frag reduced_row /\
    !r. MEM r others' ==> sigma (row_frag r) = row_frag r`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "sigma" THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[GSYM ROW_ENTRY] THEN
      MP_TAC(SPECL [`pivot_row:(int#int)list`; `j:int`; `a:int`]
        ROW_ENTRY_MEM_EQ) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
      X_GEN_TAC `r:(int#int)list` THEN DISCH_TAC THEN
      SUBGOAL_THEN `valid_row r
        /\ row_entry r j = &0` STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC `~EX (\r. ~(row_entry r j = &0)) others'` THEN
        UNDISCH_TAC
         `ALL (\r. valid_row r /\ ALL (\e. FST e IN J) r) others'` THEN
        REWRITE_TAC[NOT_EX; GSYM ALL_MEM] THEN ASM_MESON_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[GSYM ROW_ENTRY] THEN CONV_TAC FRAG_MODULE];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> if is_eq(concl th) &&
      lhs(concl th) = `row_space (CONS
        (reduced_row:(int#int)list) others')`
    then SUBST1_TAC th else failwith "") THEN
  FIRST_X_ASSUM(fun th -> if is_eq(concl th) &&
      lhs(concl th) = `row_space (CONS
        (pivot_row:(int#int)list) others')`
    then SUBST1_TAC th else failwith "") THEN
  MP_TAC(ISPECL [`free_abelian_group (J:int->bool)`;
    `free_abelian_group (J:int->bool)`; `sigma:int frag->int frag`;
    `{row_frag r | MEM r (CONS (pivot_row:(int#int)list) others')}`]
    SUBGROUP_GENERATED_BY_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_ISOMORPHISM_IMP_HOMOMORPHISM] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC ROW_FRAG_OVER THEN
    UNDISCH_TAC `rows_over J (CONS pivot_row others')` THEN
    REWRITE_TAC[rows_over; GSYM ALL_MEM] THEN ASM_MESON_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM; MEM] THEN
  ASM_MESON_TAC[]);;

(* a valid row with an entry in column j and of length other than 1 has
   an entry in another column *)
let VALID_ROW_OTHER_ENTRY = prove
 (`!r j a. valid_row r /\ MEM (j,a) r /\ ~(LENGTH r = 1)
           ==> ?k c. MEM (k,c) r /\ ~(k = j)`,
  GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `r:(int#int)list` list_CASES) THEN
  REWRITE_TAC[MEM] THEN
  STRUCT_CASES_TAC(ISPEC `t:(int#int)list` list_CASES) THEN
  REWRITE_TAC[LENGTH; ONE] THEN
  SUBST1_TAC(ISPEC `h:int#int` (GSYM PAIR)) THEN
  SUBST1_TAC(ISPEC `h':int#int` (GSYM PAIR)) THEN
  REWRITE_TAC[VALID_ROW_CONS; ALL; MEM] THEN REPEAT STRIP_TAC THEN
  (ASM_CASES_TAC `FST (h:int#int) = j` THENL
   [MAP_EVERY EXISTS_TAC [`FST (h':int#int)`; `SND (h':int#int)`] THEN
    REWRITE_TAC[PAIR] THEN ASM_ARITH_TAC;
    MAP_EVERY EXISTS_TAC [`FST (h:int#int)`; `SND (h:int#int)`] THEN
    ASM_REWRITE_TAC[PAIR]]));;

(* filtering does not make a list longer *)
let FILTER_LENGTH_LE = prove
 (`!P l:A list. LENGTH (FILTER P l) <= LENGTH l`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
    REWRITE_TAC[FILTER; LENGTH; LE_REFL] THEN
  COND_CASES_TAC THEN REWRITE_TAC[LENGTH] THEN ASM_ARITH_TAC);;

(* the entries of a list of rows are bounded, or there are none *)
let ROWS_ENTRY_BOUND = prove
 (`!rows:((int#int)list)list. ?m.
     ALL (\r. r = []) rows \/
     ?r k b. MEM r rows /\ MEM (k,b) r /\ abs b <= &m`,
  GEN_TAC THEN ASM_CASES_TAC `ALL (\r:(int#int)list. r = []) rows` THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[GSYM ALL_MEM]) THEN
  REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:(int#int)list` MP_TAC) THEN
  STRUCT_CASES_TAC(ISPEC `r:(int#int)list` list_CASES) THEN
  REWRITE_TAC[NOT_CONS_NIL] THEN DISCH_TAC THEN
  EXISTS_TAC `num_of_int (abs (SND (h:int#int)))` THEN
  MAP_EVERY EXISTS_TAC [`CONS (h:int#int) t`; `FST (h:int#int)`;
    `SND (h:int#int)`] THEN
  ASM_SIMP_TAC[MEM; INT_ABS_POS; INT_OF_NUM_OF_INT; INT_LE_REFL]);;

(* an absolute value below a number m is at most m - 1 *)
let ABS_LT_NUM_PRED = prove
 (`!x:int m. abs x < &m ==> m - 1 < m /\ abs x <= &(m - 1)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `1 <= m` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN
    MP_TAC(ISPEC `x:int` INT_ABS_POS) THEN ASM_ARITH_TAC;
    ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ASM_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Theorem "diagonal_entries".                                               *)
(* ------------------------------------------------------------------------- *)

(* the induction, for diagonal_reduce with any accumulator *)
let DIAGONAL_REDUCE = prove
 (`!rows (acc:int list) J.
     FINITE J /\ rows_over J rows
     ==> ?new. diagonal_reduce rows acc = APPEND new acc /\
               ALL (\d. &1 <= d) new /\ LENGTH new <= CARD J /\
               quotient_group (free_abelian_group J) (row_space rows)
               isomorphic_group
               prod_group (cyclic_product new)
                 (free_power (CARD J - LENGTH new)) /\
               subgroup_generated (free_abelian_group J)
                 (row_space rows)
               isomorphic_group free_power (LENGTH new)`,
  SUBGOAL_THEN `!n m rows (acc:int list) J.
     FINITE J /\ rows_over J rows /\
     LENGTH (FILTER (\r:(int#int)list. ~(r = [])) rows) <= n /\
     (ALL (\r. r = []) rows \/
      ?r k b. MEM r rows /\ MEM (k,b) r /\ abs b <= &m)
     ==> ?new. diagonal_reduce rows acc = APPEND new acc /\
               ALL (\d. &1 <= d) new /\ LENGTH new <= CARD J /\
               quotient_group (free_abelian_group J) (row_space rows)
               isomorphic_group
               prod_group (cyclic_product new)
                 (free_power (CARD J - LENGTH new)) /\
               subgroup_generated (free_abelian_group J)
                 (row_space rows)
               isomorphic_group free_power (LENGTH new)`
  ASSUME_TAC THENL
   [ALL_TAC;
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`LENGTH (FILTER (\r:(int#int)list. ~(r = [])) rows)`] THEN
    ASM_REWRITE_TAC[LE_REFL; ROWS_ENTRY_BOUND]] THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  ONCE_REWRITE_TAC[diagonal_reduce] THEN LET_TAC THEN
  MP_TAC(ISPECL [`J:int->bool`; `rows:((int#int)list)list`]
    ROWS_FILTER_NONEMPTY) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
  SUBGOAL_THEN `!r:(int#int)list. MEM r rows' <=> MEM r rows
    /\ ~(r = [])`
  ASSUME_TAC THENL
   [EXPAND_TAC "rows'" THEN REWRITE_TAC[MEM_FILTER] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH (rows':((int#int)list)list) <= n`
    ASSUME_TAC THENL
   [ASM_MESON_TAC[FILTER_LENGTH_LE; LE_TRANS]; ALL_TAC] THEN
  MP_TAC(ISPEC `rows':((int#int)list)list` SMALLEST_ENTRY) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `rows_over J (rows':((int#int)list)list)` THEN
    REWRITE_TAC[rows_over; GSYM ALL_MEM] THEN MESON_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)] THEN
  ASM_CASES_TAC `smallest_entry (rows':((int#int)list)list) =
    NONE` THENL
   [ASM_REWRITE_TAC[] THEN EXISTS_TAC `[]:int list` THEN
    SUBGOAL_THEN `rows':((int#int)list)list = []` SUBST1_TAC THENL
     [SUBGOAL_THEN `ALL (\r:(int#int)list. r = []) rows'` MP_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC `!r:(int#int)list. MEM r rows' <=> MEM r rows /\
        ~(r = [])` THEN
      STRUCT_CASES_TAC(ISPEC `rows':((int#int)list)list`
        list_CASES) THEN
      REWRITE_TAC[ALL; MEM] THEN MESON_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[APPEND; ALL; LENGTH; LE_0; SUB_0] THEN
    MP_TAC(ISPEC `J:int->bool` NO_ROWS) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
        ISOMORPHIC_GROUP_TRANS)) THEN
      MATCH_MP_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2
        ISOMORPHIC_PROD_TRIVIAL_GROUP))) THEN
      REWRITE_TAC[CYCLIC_PRODUCT_NIL];
      MATCH_MP_TAC ISOMORPHIC_TRIVIAL_GROUPS THEN
      ASM_REWRITE_TAC[FREE_POWER_ZERO]];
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
     [REWRITE_TAC[GSYM ALL_MEM] THEN DISCH_TAC THEN
      UNDISCH_TAC `~(smallest_entry (rows':((int#int)list)list) = NONE)`
      THEN ASM_REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[];
      STRIP_TAC THEN
      SUBGOAL_THEN `MEM (r:(int#int)list) rows'` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[MEM]; ALL_TAC] THEN
      ASM_MESON_TAC[INT_LE_TRANS]];
    ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH (FILTER (\r:(int#int)list. ~(r = []))
                  (CONS pivot_row others')) <= n` ASSUME_TAC THENL
   [MATCH_MP_TAC LE_TRANS THEN
    EXISTS_TAC `LENGTH (CONS (pivot_row:(int#int)list) others')` THEN
    REWRITE_TAC[FILTER_LENGTH_LE; LENGTH] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  COND_CASES_TAC THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `r0:(int#int)list` STRIP_ASSUME_TAC o
      REWRITE_RULE[GSYM EX_MEM]) THEN
    SUBGOAL_THEN `valid_row r0` ASSUME_TAC THENL
     [UNDISCH_TAC `rows_over J (CONS pivot_row others')` THEN
      REWRITE_TAC[rows_over; GSYM ALL_MEM; MEM] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`row_entry r0 j`; `m:num`] ABS_LT_NUM_PRED) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[INT_LTE_TRANS]; STRIP_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `m - 1`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`CONS (pivot_row:(int#int)list) others'`;
      `acc:int list`; `J:int->bool`]) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [DISJ2_TAC THEN MAP_EVERY EXISTS_TAC
       [`r0:(int#int)list`; `j:int`; `row_entry r0 j`] THEN
      ASM_SIMP_TAC[MEM; ROW_ENTRY_MEM];
      MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  LET_TAC THEN
  MP_TAC(ISPECL [`J:int->bool`; `pivot_row:(int#int)list`;
    `others':((int#int)list)list`; `j:int`; `a:int`;
    `reduced_row:(int#int)list`] REDUCED_ROW_STEP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  REWRITE_TAC[GSYM(ASSUME `row_space (CONS pivot_row others') =
                           row_space rows'`)] THEN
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
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`m':num`; `others':((int#int)list)list`;
      `CONS (absolute_int a) acc`; `J DELETE (j:int)`]) THEN
    ASM_REWRITE_TAC[FINITE_DELETE; FILTER_LENGTH_LE] THEN
    DISCH_THEN(X_CHOOSE_THEN `new':int list` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `APPEND new' [absolute_int a]` THEN
    SUBGOAL_THEN `absolute_int a = abs a` SUBST_ALL_TAC THENL
     [REWRITE_TAC[absolute_int; negate_int] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `CARD (J DELETE (j:int)) + 1 = CARD J` ASSUME_TAC THENL
     [ASM_SIMP_TAC[CARD_DELETE] THEN
      SUBGOAL_THEN `~(CARD (J:int->bool) = 0)` MP_TAC THENL
       [ASM_SIMP_TAC[CARD_EQ_0] THEN ASM SET_TAC[]; ARITH_TAC];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[GSYM APPEND_ASSOC; APPEND; ALL_APPEND; ALL;
      LENGTH_APPEND; LENGTH; ARITH_RULE `SUC 0 = 1`] THEN
    REWRITE_TAC[GSYM(ASSUME `row_space (CONS pivot_row others') =
                             row_space rows'`)] THEN
    REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `~(a = &0)` THEN INT_ARITH_TAC;
      UNDISCH_TAC `LENGTH (new':int list) <= CARD (J DELETE
        (j:int))` THEN
      UNDISCH_TAC `CARD (J DELETE (j:int)) + 1 = CARD J` THEN ARITH_TAC;
      SUBGOAL_THEN `CARD (J:int->bool) - (LENGTH (new':int list) + 1) =
                    CARD (J DELETE j) - LENGTH new'` SUBST1_TAC THENL
       [UNDISCH_TAC `CARD (J DELETE (j:int)) + 1 = CARD J` THEN
         ARITH_TAC;
        ALL_TAC] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
        ISOMORPHIC_GROUP_TRANS) o check (fun th ->
        free_in `pivot_row:(int#int)list` (concl th) &&
        can (find_term ((=) `quotient_group:(int frag)group->
          (int frag->bool)->(int frag->bool)group`)) (concl th))) THEN
      MP_TAC(ISPECL [`J:int->bool`; `others':((int#int)list)list`;
        `j:int`; `a:int`] FINISHED_PIVOT) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
        ISOMORPHIC_GROUP_TRANS) o CONJUNCT1) THEN
      TRANS_TAC ISOMORPHIC_GROUP_TRANS
       `prod_group (integer_mod_group (num_of_int (abs a)))
          (prod_group (cyclic_product new')
             (free_power (CARD (J DELETE (j:int)) - LENGTH new')))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC ISOMORPHIC_GROUP_PROD_GROUPS THEN
        ASM_REWRITE_TAC[ISOMORPHIC_GROUP_REFL];
        ALL_TAC] THEN
      TRANS_TAC ISOMORPHIC_GROUP_TRANS
       `prod_group (prod_group (integer_mod_group (num_of_int (abs a)))
                      (cyclic_product new'))
          (free_power (CARD (J DELETE (j:int)) - LENGTH new'))` THEN
      CONJ_TAC THENL
       [ONCE_REWRITE_TAC[ISOMORPHIC_GROUP_SYM] THEN
        REWRITE_TAC[PROD_GROUP_ASSOC_ISOMORPHIC];
        ALL_TAC] THEN
      MATCH_MP_TAC ISOMORPHIC_GROUP_PROD_GROUPS THEN
      REWRITE_TAC[ISOMORPHIC_GROUP_REFL] THEN
      TRANS_TAC ISOMORPHIC_GROUP_TRANS
       `prod_group (cyclic_product new') (cyclic_product [abs a])` THEN
      CONJ_TAC THENL
       [ONCE_REWRITE_TAC[ISOMORPHIC_GROUP_PROD_GROUP_SWAP_LEFT] THEN
        MATCH_MP_TAC ISOMORPHIC_GROUP_PROD_GROUPS THEN
        REWRITE_TAC[ISOMORPHIC_GROUP_REFL] THEN
        ONCE_REWRITE_TAC[ISOMORPHIC_GROUP_SYM] THEN
        REWRITE_TAC[CYCLIC_PRODUCT_SING];
        ONCE_REWRITE_TAC[ISOMORPHIC_GROUP_SYM] THEN
        REWRITE_TAC[CYCLIC_PRODUCT_APPEND]];
      FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
        ISOMORPHIC_GROUP_TRANS) o check (fun th ->
        free_in `pivot_row:(int#int)list` (concl th) &&
        can (find_term ((=) `subgroup_generated:(int frag)group->
          (int frag->bool)->(int frag)group`)) (concl th))) THEN
      MP_TAC(ISPECL [`J:int->bool`; `others':((int#int)list)list`;
        `j:int`; `a:int`] FINISHED_PIVOT) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
        ISOMORPHIC_GROUP_TRANS) o CONJUNCT2) THEN
      TRANS_TAC ISOMORPHIC_GROUP_TRANS
       `prod_group integer_group (free_power (LENGTH (new':int
         list)))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC ISOMORPHIC_GROUP_PROD_GROUPS THEN
        ASM_REWRITE_TAC[ISOMORPHIC_GROUP_REFL];
        ALL_TAC] THEN
      ONCE_REWRITE_TAC[ISOMORPHIC_GROUP_SYM] THEN
      TRANS_TAC ISOMORPHIC_GROUP_TRANS
       `prod_group (free_power (LENGTH (new':int list)))
         (free_power 1)` THEN
      REWRITE_TAC[FREE_POWER_ADD] THEN
      ONCE_REWRITE_TAC[ISOMORPHIC_GROUP_PROD_GROUP_SWAP_LEFT] THEN
      MATCH_MP_TAC ISOMORPHIC_GROUP_PROD_GROUPS THEN
      REWRITE_TAC[ISOMORPHIC_GROUP_REFL; FREE_POWER_ONE]];
    MP_TAC(ISPECL [`reduced_row:(int#int)list`; `j:int`; `a:int`]
      VALID_ROW_OTHER_ENTRY) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `rows_over J (CONS reduced_row others')` THEN
      SIMP_TAC[rows_over; ALL];
      STRIP_TAC] THEN
    MP_TAC(ISPECL [`c:int`; `m:num`] ABS_LT_NUM_PRED) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[INT_LTE_TRANS]; STRIP_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `m - 1`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`CONS
      (reduced_row:(int#int)list) others'`;
      `acc:int list`; `J:int->bool`]) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC LE_TRANS THEN
        EXISTS_TAC `LENGTH (CONS (reduced_row:(int#int)list)
          others')` THEN
        REWRITE_TAC[FILTER_LENGTH_LE; LENGTH] THEN ASM_ARITH_TAC;
        DISJ2_TAC THEN MAP_EVERY EXISTS_TAC
         [`reduced_row:(int#int)list`; `k:int`; `c:int`] THEN
        ASM_REWRITE_TAC[MEM]];
      MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[GSYM(ASSUME `row_space (CONS pivot_row others') =
                               row_space rows'`)] THEN
      CONJ_TAC THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
        ISOMORPHIC_GROUP_TRANS) o check (fun th ->
        free_in `pivot_row:(int#int)list` (concl th) &&
        free_in `reduced_row:(int#int)list` (concl th))) THEN
      ASM_REWRITE_TAC[]]]);;

(* a list is a permutation of its reverse, and a property holds for all
   elements of the reverse iff it holds for all elements of the list *)
let LIST_PERMUTATION_REVERSE = prove
 (`!l:A list. list_permutation (REVERSE l) l /\
              !P. ALL P (REVERSE l) <=> ALL P l`,
  REWRITE_TAC[list_permutation] THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[REVERSE; ALL; FILTER; FILTER_APPEND; LENGTH_APPEND;
    ALL_APPEND] THEN
  CONJ_TAC THENL
   [GEN_TAC THEN COND_CASES_TAC THEN
     ASM_REWRITE_TAC[LENGTH] THEN ARITH_TAC;
    MESON_TAC[]]);;

let DIAGONAL_ENTRIES = prove
 (`!J c rows.
     FINITE J /\ rows_over J rows
     ==> ALL (\d. &1 <= d) (diagonal_entries (Mtrx c rows)) /\
         LENGTH (diagonal_entries (Mtrx c rows)) <= CARD J /\
         quotient_group (free_abelian_group J) (row_space rows)
         isomorphic_group
         prod_group (cyclic_product (diagonal_entries (Mtrx c rows)))
           (free_power (CARD J - LENGTH (diagonal_entries (Mtrx c
             rows)))) /\
         subgroup_generated (free_abelian_group J) (row_space rows)
         isomorphic_group
         free_power (LENGTH (diagonal_entries (Mtrx c rows)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`rows:((int#int)list)list`; `[]:int list`;
    `J:int->bool`] DIAGONAL_REDUCE) THEN
  ASM_REWRITE_TAC[diagonal_entries; APPEND_NIL] THEN
  DISCH_THEN(X_CHOOSE_THEN `new:int list` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[LENGTH_REVERSE; LIST_PERMUTATION_REVERSE] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
    ISOMORPHIC_GROUP_TRANS) o check (fun th ->
      can (find_term (fun t -> t = `cyclic_product new`))
        (concl th))) THEN
  MATCH_MP_TAC ISOMORPHIC_GROUP_PROD_GROUPS THEN
  REWRITE_TAC[ISOMORPHIC_GROUP_REFL] THEN
  MATCH_MP_TAC CYCLIC_PRODUCT_PERMUTATION THEN
  ONCE_REWRITE_TAC[list_permutation] THEN
  REWRITE_TAC[REWRITE_RULE[list_permutation]
    LIST_PERMUTATION_REVERSE]);;
