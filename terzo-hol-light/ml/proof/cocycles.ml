(* ========================================================================= *)
(* Cocycles are simplices (blueprint, section "M9", subsections "Cochains  *)
(* on a simplex" and "Cocycles are simplices"): the simplex Psi^n_d(c) of   *)
(* K(Z/m, n) of a cochain c on Delta^d, which for a cocycle is compatible   *)
(* with the faces, the degeneracies, the group law and the universal        *)
(* twisting.                                                                 *)
(* ========================================================================= *)

needs "proof/eilenberg_maclane_spaces.ml";;
needs "port/whitehead.ml";;

(* ------------------------------------------------------------------------- *)
(* Definition "Faces and cochains of Delta^d".                               *)
(* ------------------------------------------------------------------------- *)

(* V is a face of Delta^d of dimension q >= 0: a strictly increasing
   list of q + 1 integers in [0, d] *)
let face_vertices = new_definition
  `face_vertices q d (V:int list) <=>
     &0 <= q /\ list_length V = q + &1 /\
     ALL (\v. &0 <= v /\ v <= d) V /\ PAIRWISE (<) V`;;

(* c == c' on Delta^d (in degree n): c V == c' V (mod m) on the faces V
   of dimension n *)
let cochain_congruent = new_definition
  `cochain_congruent m n d (c:int list->int) c' <=>
     !V. face_vertices n d V ==> (c V == c' V) (mod m)`;;

(* c is an n-cocycle modulo m on Delta^d: the alternating sum of c over
   the faces V without the element at position i vanishes modulo m, for
   the faces V of dimension n + 1 *)
let simplex_cocycle = new_definition
  `simplex_cocycle m n d (c:int list->int) <=>
     !V. face_vertices (n + &1) d V
         ==> (isum {i | &0 <= i /\ i <= n + &1}
                (\i. sign_power i * c (list_filteri (\k v. ~(k = i)) V))
              == &0) (mod m)`;;

(* delta_i^* c: V -> c (V^(+i)), with the values v >= i raised by one *)
let face_pull = new_definition
  `face_pull i (c:int list->int) V =
     c (MAP (\v. if v >= i then v + &1 else v) V)`;;

(* sigma_j^* c: 0 on the lists that contain j and j + 1, and
   V -> c (V^(-j)) on the others, with the values v > j lowered by one *)
let degeneracy_pull = new_definition
  `degeneracy_pull j (c:int list->int) V =
     if MEM j V /\ MEM (j + &1) V then &0
     else c (MAP (\v. if v > j then v - &1 else v) V)`;;

(* ========================================================================= *)
(* Proofs of the lemmas of proof/cocycles.ml, each after the helper         *)
(* lemmas it needs.                                                          *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Lemma "Pull-backs".                                                       *)
(* ------------------------------------------------------------------------- *)

(* a face of Delta^d is a face of Delta^d' for every d' >= d *)
let FACE_VERTICES_MONO = prove
 (`!q d d' V. face_vertices q d V /\ d <= d' ==> face_vertices q d' V`,
  REWRITE_TAC[face_vertices; GSYM ALL_MEM] THEN
  MESON_TAC[INT_LE_TRANS]);;

(* adds to the assumptions the instances of the implications among them
   (such as !x. MEM x V ==> P x) at the assumptions they match *)
let MEM_INSTANCES_TAC (asl,w as g) =
  let ths = map snd asl in
  let news = flat (map (fun th -> mapfilter (fun m ->
    MATCH_MP th m) ths)
                     ths) in
  MAP_EVERY ASSUME_TAC news g;;

(* a map that is strictly increasing on a face and takes its values to
   [0, d'] takes it to a face of Delta^d' of the same dimension *)
let FACE_VERTICES_MAP = prove
 (`!q d d' f V.
     face_vertices q d V /\
     (!v. MEM v V ==> &0 <= f v /\ f v <= d') /\
     (!u v. MEM u V /\ MEM v V /\ u < v ==> f u < f v)
     ==> face_vertices q d' (MAP f V)`,
  REWRITE_TAC[face_vertices; list_length; LENGTH_MAP; ALL_MAP;
    PAIRWISE_MAP] THEN
  REWRITE_TAC[GSYM ALL_MEM; o_THM] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC PAIRWISE_IMPLIES THEN
  EXISTS_TAC `(<):int->int->bool` THEN ASM_SIMP_TAC[]);;

(* V^(+i) of a face V of Delta^(d-1) is a face of Delta^d *)
let FACE_VERTICES_FACE_PULL = prove
 (`!q d i V.
     face_vertices q (d - &1) V
     ==> face_vertices q d (MAP (\v. if v >= i then v + &1 else v) V)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FACE_VERTICES_MAP THEN
  EXISTS_TAC `d - &1` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[face_vertices;
    GSYM ALL_MEM] o check (fun th -> is_comb (concl th) &&
    fst(strip_comb(concl th)) = `face_vertices`)) THEN
  CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    MEM_INSTANCES_TAC THEN
  REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC);;

(* V^(-j) of a face V of Delta^(d+1) that does not contain both j and
   j + 1 is a face of Delta^d *)
let FACE_VERTICES_DEGENERACY_PULL = prove
 (`!q d j V.
     face_vertices q (d + &1) V /\ &0 <= j /\ j <= d /\
     ~(MEM j V /\ MEM (j + &1) V)
     ==> face_vertices q d (MAP (\v. if v > j then v - &1 else v) V)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FACE_VERTICES_MAP THEN
  EXISTS_TAC `d + &1` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[face_vertices;
    GSYM ALL_MEM] o check (fun th -> is_comb (concl th) &&
    fst(strip_comb(concl th)) = `face_vertices`)) THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MEM_INSTANCES_TAC THEN COND_CASES_TAC THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`u:int`; `v:int`] THEN STRIP_TAC THEN
  MEM_INSTANCES_TAC THEN ASM_CASES_TAC `u:int = j /\ v = j + &1` THENL
   [ASM_MESON_TAC[]; REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC]);;

(* removing the element at a position commutes with MAP *)
let LIST_FILTERI_FROM_MAP = prove
 (`!l (f:A->B) k i.
     list_filteri_from k (\j v. ~(j = i)) (MAP f l) =
     MAP f (list_filteri_from k (\j v. ~(j = i)) l)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[MAP; list_filteri_from] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[MAP]);;

(* the elements of list_filteri_from are elements of the list *)
let MEM_LIST_FILTERI_FROM = prove
 (`!l k (p:int->A->bool) x.
     MEM x (list_filteri_from k p l) ==> MEM x l`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[list_filteri_from; MEM] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[MEM] THEN
  ASM_MESON_TAC[]);;

(* list_filteri_from of a concatenation *)
let LIST_FILTERI_FROM_APPEND = prove
 (`!l m k (p:int->A->bool).
     list_filteri_from k p (APPEND l m) =
     APPEND (list_filteri_from k p l)
       (list_filteri_from (k + list_length l) p m)`,
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[APPEND; list_filteri_from; LIST_LENGTH_CONS] THEN
  REWRITE_TAC[list_length; LENGTH; INT_ADD_RID] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[INT_ARITH `(k + &1) + x = k + x + &1`] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[APPEND]);;

(* removing a position at or beyond the end keeps the list *)
let LIST_FILTERI_FROM_BEYOND = prove
 (`!l k i.
     k + list_length l <= i
     ==> list_filteri_from k (\j v. ~(j = i)) (l:A list) = l`,
  LIST_INDUCT_TAC THEN
    REWRITE_TAC[list_filteri_from; LIST_LENGTH_CONS] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(k:int = i) /\ (k + &1) + list_length (t:A list) <= i`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `t:A list` LIST_LENGTH_POS) THEN ASM_ARITH_TAC;
    ASM_SIMP_TAC[]]);;

(* a strictly increasing list that contains j and j + 1 has them next
   to each other *)
let PAIRWISE_CONSECUTIVE_SPLIT = prove
 (`!V j.
     PAIRWISE (<) V /\ MEM j V /\ MEM (j + &1) V
     ==> ?A B. V = APPEND A (CONS j (CONS (j + &1) B))`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MEM; PAIRWISE; GSYM ALL_MEM] THEN
  X_GEN_TAC `j:int` THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  ASM_CASES_TAC `h:int = j` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN `MEM (j + &1) (t:int list)` MP_TAC THENL
     [ASM_MESON_TAC[INT_ARITH `~(j + &1 = j)`]; ALL_TAC] THEN
    DISJ_CASES_THEN MP_TAC (ISPEC `t:int list` list_CASES) THENL
     [DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[MEM]; ALL_TAC] THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`h':int`; `t':int list`] THEN
    DISCH_THEN SUBST_ALL_TAC THEN REWRITE_TAC[MEM] THEN STRIP_TAC THENL
     [MAP_EVERY EXISTS_TAC [`[]:int list`; `t':int list`] THEN
      ASM_REWRITE_TAC[APPEND];
      UNDISCH_TAC `PAIRWISE (<) (CONS (h':int) t')` THEN
      REWRITE_TAC[PAIRWISE; GSYM ALL_MEM] THEN
      DISCH_THEN(MP_TAC o SPEC `j + &1` o CONJUNCT1) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `h':int`) THEN
      ASM_REWRITE_TAC[MEM] THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `MEM j (t:int list) /\ MEM (j + &1) t` MP_TAC THENL
   [ASM_MESON_TAC[INT_ARITH `~(j + &1 < j)`]; ALL_TAC] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `j:int` o check (fun th ->
    is_exists(rand(snd(dest_forall(concl th)))))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `A:int list` (X_CHOOSE_THEN `B:int list`
    SUBST1_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`CONS (h:int) A`; `B:int list`] THEN
  REWRITE_TAC[APPEND]);;

(* a finite sum with two terms that cancel and zeros elsewhere *)
let ISUM_TWO_TERMS = prove
 (`!s f p.
     FINITE s /\ p IN s /\ (p + &1) IN s /\
     (!x. x IN s /\ ~(x = p) /\ ~(x = p + &1) ==> f x = &0) /\
     f p + f (p + &1) = &0
     ==> isum s (f:int->int) = &0`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `s = p INSERT (p + &1) INSERT (s DIFF {p, p + &1})`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INSERT; IN_DIFF; NOT_IN_EMPTY] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  SIMP_TAC[ISUM_CLAUSES; FINITE_INSERT; FINITE_DIFF;
    ASSUME `FINITE (s:int->bool)`] THEN
  REWRITE_TAC[IN_INSERT; IN_DIFF; NOT_IN_EMPTY;
    INT_ARITH `~(p = p + &1)`] THEN
  SUBGOAL_THEN `isum (s DIFF {p, p + &1}) (f:int->int) = &0`
  SUBST1_TAC THENL
   [REWRITE_TAC[isum; GSYM NEUTRAL_INT_ADD] THEN
    MATCH_MP_TAC(MATCH_MP ITERATE_EQ_NEUTRAL MONOIDAL_INT_ADD) THEN
    REWRITE_TAC[NEUTRAL_INT_ADD; IN_DIFF; IN_INSERT; NOT_IN_EMPTY] THEN
    ASM_MESON_TAC[];
    ASM_ARITH_TAC]);;

(* (a) cocycles restrict and pull back to cocycles *)
let PULLBACK_COCYCLES = prove
 (`!m n d c.
     &0 <= m /\ &0 <= n /\ simplex_cocycle m n d c
     ==> simplex_cocycle m n (d - &1) c /\
         (!i. &1 <= d /\ &0 <= i /\ i <= d
              ==> simplex_cocycle m n (d - &1) (face_pull i c)) /\
         (!j. &0 <= j /\ j <= d
              ==> simplex_cocycle m n (d + &1) (degeneracy_pull j c))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [(* the restriction *)
    UNDISCH_TAC `simplex_cocycle m n d c` THEN
    REWRITE_TAC[simplex_cocycle] THEN
    MESON_TAC[FACE_VERTICES_MONO; INT_ARITH `d - &1 <= d`];
    (* delta_i^* c *)
    X_GEN_TAC `i:int` THEN STRIP_TAC THEN
    UNDISCH_TAC `simplex_cocycle m n d c` THEN
    REWRITE_TAC[simplex_cocycle; face_pull] THEN
    DISCH_TAC THEN X_GEN_TAC `V:int list` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
      `MAP (\v. if v >= i then v + &1 else v) V`) THEN
    ASM_SIMP_TAC[FACE_VERTICES_FACE_PULL; list_filteri;
      LIST_FILTERI_FROM_MAP];
    ALL_TAC] THEN
  (* sigma_j^* c *)
  X_GEN_TAC `j:int` THEN STRIP_TAC THEN
  UNDISCH_TAC `simplex_cocycle m n d c` THEN
  REWRITE_TAC[simplex_cocycle] THEN
  DISCH_TAC THEN X_GEN_TAC `V:int list` THEN DISCH_TAC THEN
  ASM_CASES_TAC `MEM j V /\ MEM (j + &1) V` THENL
   [ALL_TAC;
    (* V^(-j) is a face of Delta^d, and so are its faces *)
    FIRST_X_ASSUM(MP_TAC o SPEC
      `MAP (\v. if v > j then v - &1 else v) V`) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC FACE_VERTICES_DEGENERACY_PULL THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC(MESON[]
      `(x:int) = y ==> (x == &0) (mod m) ==> (y == &0) (mod m)`) THEN
    REWRITE_TAC[isum] THEN
    MATCH_MP_TAC(MATCH_MP ITERATE_EQ MONOIDAL_INT_ADD) THEN
    X_GEN_TAC `k:int` THEN DISCH_TAC THEN
    REWRITE_TAC[degeneracy_pull; list_filteri;
      LIST_FILTERI_FROM_MAP] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    ASM_MESON_TAC[MEM_LIST_FILTERI_FROM]] THEN
  (* V = A @ [j; j + 1] @ B: the terms at the positions |A| and |A| + 1
     cancel, and the others vanish *)
  SUBGOAL_THEN `?A B. V = APPEND A (CONS j (CONS (j + &1) B))`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC PAIRWISE_CONSECUTIVE_SPLIT THEN
    ASM_MESON_TAC[face_vertices];
    ALL_TAC] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  UNDISCH_TAC `face_vertices (n + &1) (d + &1)
                 (APPEND A (CONS j (CONS (j + &1) B)))` THEN
  REWRITE_TAC[face_vertices] THEN STRIP_TAC THEN
  UNDISCH_TAC `PAIRWISE (<) (APPEND A (CONS j (CONS (j + &1) B)))` THEN
  REWRITE_TAC[PAIRWISE_APPEND; PAIRWISE; ALL; MEM; GSYM ALL_MEM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `!x. MEM x A ==> x < j` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= list_length (A:int list) /\
                list_length A + &1 <= n + &1`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `list_length (APPEND A (CONS j (CONS (j + &1) B))) =
                 (n + &1) + &1` THEN
    REWRITE_TAC[list_length; LENGTH_APPEND; LENGTH;
      GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_SUC] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(INTEGER_RULE `x = &0 ==> (x == &0) (mod m)`) THEN
  MATCH_MP_TAC ISUM_TWO_TERMS THEN
  EXISTS_TAC `list_length (A:int list)` THEN
  REWRITE_TAC[FINITE_INT_SEG; IN_ELIM_THM] THEN
  REWRITE_TAC[list_filteri; LIST_FILTERI_FROM_APPEND; INT_ADD_LID] THEN
  REWRITE_TAC[list_filteri_from] THEN
  ASM_SIMP_TAC[LIST_FILTERI_FROM_BEYOND; INT_ADD_LID; INT_LE_REFL;
    INT_ARITH `!a:int. a <= a + &1`;
    INT_ARITH `~((a:int) + &1 = a)`; LIST_FILTERI_PAST;
    INT_ARITH `(a:int) < (a + &1) + &1 /\ a + &1 < (a + &1) + &1`] THEN
  REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;
    ASM_ARITH_TAC;
    (* the other positions: j and j + 1 stay *)
    X_GEN_TAC `k:int` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[degeneracy_pull; MEM_APPEND; MEM;
      INT_ARITH `~((a:int) = k) ==> ~(k = a)`] THEN
    ASM_SIMP_TAC[INT_ARITH `~((k:int) = a + &1) ==> ~(a + &1 = k)`;
      INT_ARITH `~((k:int) = a) ==> ~(a = k)`; MEM_APPEND; MEM] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  (* the two terms: (A @ [j + 1] @ B)^(-j) = (A @ [j] @ B)^(-j) *)
  REWRITE_TAC[degeneracy_pull; MEM_APPEND; MEM] THEN
  SUBGOAL_THEN
   `~(MEM j A \/ j = j + &1 \/ MEM j (B:int list)) /\
    ~(MEM (j + &1) A \/ j + &1 = j \/ MEM (j + &1) (B:int list))`
  (fun th -> REWRITE_TAC[th]) THENL
   [REPEAT STRIP_TAC THEN MEM_INSTANCES_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[MAP_APPEND; MAP; INT_LT_REFL; INT_GT;
    INT_ARITH `(j:int) < j + &1 /\ (j + &1) - &1 = j`] THEN
  ASM_SIMP_TAC[SIGN_POWER_SUC] THEN INT_ARITH_TAC);;

(* (b) congruent cochains restrict and pull back to congruent cochains *)
let PULLBACK_CONGRUENT = prove
 (`!m n d c c'.
     &0 <= m /\ &0 <= n /\ cochain_congruent m n d c c'
     ==> cochain_congruent m n (d - &1) c c' /\
         (!i. &1 <= d /\ &0 <= i /\ i <= d
              ==> cochain_congruent m n (d - &1) (face_pull i c)
                    (face_pull i c')) /\
         (!j. &0 <= j /\ j <= d
              ==> cochain_congruent m n (d + &1) (degeneracy_pull j c)
                    (degeneracy_pull j c'))`,
  REWRITE_TAC[cochain_congruent; face_pull; degeneracy_pull] THEN
  REPEAT STRIP_TAC THENL
   [ASM_MESON_TAC[FACE_VERTICES_MONO; INT_ARITH `d - &1 <= d`];
    ASM_MESON_TAC[FACE_VERTICES_FACE_PULL];
    COND_CASES_TAC THEN REWRITE_TAC[INTEGER_RULE `(x:int == x) (mod m)`]
    THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC FACE_VERTICES_DEGENERACY_PULL THEN
      ASM_REWRITE_TAC[]]);;

(* (c) delta_d^* c = c on the faces of Delta^(d-1), and sigma_d^* c = c
   on the faces of Delta^d *)
let PULLBACK_TOP = prove
 (`!c d q V.
     (face_vertices q (d - &1) V ==> face_pull d c V = c V) /\
     (face_vertices q d V ==> degeneracy_pull d c V = c V)`,
  REWRITE_TAC[face_vertices; face_pull; degeneracy_pull;
    GSYM ALL_MEM] THEN
  REPEAT STRIP_TAC THENL
   [AP_TERM_TAC THEN GEN_REWRITE_TAC RAND_CONV [GSYM MAP_ID] THEN
    MATCH_MP_TAC MAP_EQ THEN REWRITE_TAC[GSYM ALL_MEM; I_THM] THEN
    REPEAT STRIP_TAC THEN MEM_INSTANCES_TAC THEN COND_CASES_TAC THEN
    ASM_ARITH_TAC;
    COND_CASES_TAC THENL
     [POP_ASSUM STRIP_ASSUME_TAC THEN MEM_INSTANCES_TAC THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    AP_TERM_TAC THEN GEN_REWRITE_TAC RAND_CONV [GSYM MAP_ID] THEN
    MATCH_MP_TAC MAP_EQ THEN REWRITE_TAC[GSYM ALL_MEM; I_THM] THEN
    REPEAT STRIP_TAC THEN MEM_INSTANCES_TAC THEN COND_CASES_TAC THEN
    ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Lemma "The head cochain".                                                 *)
(* ------------------------------------------------------------------------- *)

(* the elements of a nonempty strictly increasing list are at most its
   last element *)
let PAIRWISE_LT_LAST = prove
 (`!s x. PAIRWISE (<) s /\ MEM x s ==> x <= LAST s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(s:int list = [])` ASSUME_TAC THENL
   [ASM_MESON_TAC[MEM]; ALL_TAC] THEN
  UNDISCH_TAC `MEM (x:int) s` THEN
    UNDISCH_TAC `PAIRWISE (<) (s:int list)`
  THEN FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
    [GSYM(MATCH_MP APPEND_BUTLAST_LAST th)] THEN
    GEN_REWRITE_TAC (RAND_CONV o LAND_CONV o RAND_CONV)
    [GSYM(MATCH_MP APPEND_BUTLAST_LAST th)]) THEN
  REWRITE_TAC[PAIRWISE_APPEND; MEM_APPEND; MEM] THEN
  MESON_TAC[INT_LT_IMP_LE; INT_LE_REFL]);;

(* a face s with all its elements below v, followed by v <= d, is a
   face of one dimension more *)
let FACE_VERTICES_SNOC = prove
 (`!q d s v.
     face_vertices q d s /\ (!x. MEM x s ==> x < v) /\ v <= d
     ==> face_vertices (q + &1) d (APPEND s [v])`,
  REWRITE_TAC[face_vertices; PAIRWISE_APPEND; ALL_APPEND; ALL;
    PAIRWISE; MEM; list_length; LENGTH_APPEND; LENGTH] THEN
  REWRITE_TAC[GSYM ALL_MEM; GSYM INT_OF_NUM_ADD;
    GSYM INT_OF_NUM_SUC] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN TRY ASM_ARITH_TAC THEN
  (* 0 <= v: the face is not empty *)
  DISJ_CASES_THEN MP_TAC (ISPEC `s:int list` list_CASES) THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LENGTH]) THEN ASM_ARITH_TAC;
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `h:int` o check
      (is_forall o concl)) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `h:int` o check
      (is_forall o concl)) THEN
    ASM_REWRITE_TAC[MEM] THEN INT_ARITH_TAC]);;

(* list_filteri_from leaves a sublist: it keeps PAIRWISE *)
let PAIRWISE_LIST_FILTERI_FROM = prove
 (`!l k (p:int->A->bool) R.
     PAIRWISE R l ==> PAIRWISE R (list_filteri_from k p l)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[list_filteri_from; PAIRWISE] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[PAIRWISE; GSYM ALL_MEM] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM ALL_MEM]) THEN
  ASM_MESON_TAC[MEM_LIST_FILTERI_FROM]);;

(* removing a position of the list removes one element *)
let LIST_LENGTH_FILTERI_FROM = prove
 (`!l k i.
     k <= i /\ i < k + list_length l
     ==> list_length (list_filteri_from k (\j v. ~(j = i)) (l:A list)) =
         list_length l - &1`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[list_filteri_from; LIST_LENGTH_CONS] THENL
   [REWRITE_TAC[list_length; LENGTH] THEN INT_ARITH_TAC; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `k:int = i` THEN
  ASM_REWRITE_TAC[] THENL
   [ASM_SIMP_TAC[LIST_FILTERI_PAST; INT_ARITH `i < i + &1`] THEN
    INT_ARITH_TAC;
    ASM_REWRITE_TAC[LIST_LENGTH_CONS] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`k + &1`; `i:int`]) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; INT_ARITH_TAC]]);;

(* the faces of a face V of dimension q + 1 are faces of dimension q *)
let FACE_VERTICES_FACE = prove
 (`!q d V i.
     &0 <= q /\ face_vertices (q + &1) d V /\ &0 <= i /\ i <= q + &1
     ==> face_vertices q d (list_filteri (\k v. ~(k = i)) V)`,
  REWRITE_TAC[face_vertices; list_filteri; GSYM ALL_MEM] THEN
  REPEAT STRIP_TAC THENL
   [ASM_ARITH_TAC;
    ASM_SIMP_TAC[LIST_LENGTH_FILTERI_FROM; INT_ADD_LID;
      INT_ARITH `i <= q + &1 ==> i < (q + &1) + &1`] THEN
    INT_ARITH_TAC;
    ASM_MESON_TAC[MEM_LIST_FILTERI_FROM];
    ASM_MESON_TAC[MEM_LIST_FILTERI_FROM];
    ASM_SIMP_TAC[PAIRWISE_LIST_FILTERI_FROM]]);;

(* a finite sum of terms congruent to differences *)
let ISUM_SUB_CONG = prove
 (`!m f a b s.
     FINITE s /\ (!x. x IN s ==> (f x == a x - b x) (mod m))
     ==> (isum s (f:A->int) == isum s a - isum s b) (mod m)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[ISUM_CLAUSES; IN_INSERT; NOT_IN_EMPTY] THEN
  CONJ_TAC THENL [INTEGER_TAC; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(f (x:A) == a x - b x) (mod m) /\
                (isum s f == isum s a - isum s b) (mod m)` MP_TAC THENL
   [ASM_MESON_TAC[]; INTEGER_TAC]);;

(* a sum over [0, n + 1] is the sum over [0, n] and the last term *)
let ISUM_INT_SEG_TOP = prove
 (`!f n. &0 <= n + &1
         ==> isum {i | &0 <= i /\ i <= n + &1} f =
             isum {i | &0 <= i /\ i <= n} f + f (n + &1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `{i | &0 <= i /\ i <= n + &1} =
                (n + &1) INSERT {i | &0 <= i
                  /\ i <= n}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INSERT; IN_ELIM_THM] THEN ASM_ARITH_TAC;
    SIMP_TAC[ISUM_CLAUSES; FINITE_INT_SEG; IN_ELIM_THM] THEN
    REWRITE_TAC[INT_ARITH `~(n + &1 <= n)`] THEN
    MATCH_ACCEPT_TAC INT_ADD_SYM]);;

(* the cocycle condition for a face V @ [x] of dimension n + 1, without
   its last term: the faces V_i @ [x] give (-1)^n c(V) *)
let SNOC_COCYCLE_SUM = prove
 (`!m n d c V x.
     &0 <= n /\ simplex_cocycle m n d c /\
     face_vertices (n + &1) d (APPEND V [x])
     ==> (isum {i | &0 <= i /\ i <= n}
            (\i. sign_power i *
                 c (APPEND (list_filteri (\k v. ~(k = i)) V) [x])) ==
          sign_power n * c V) (mod m)`,
  REWRITE_TAC[simplex_cocycle] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `APPEND V [x:int]`) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `list_length (V:int list) = n + &1` ASSUME_TAC THENL
   [UNDISCH_TAC `face_vertices (n + &1) d (APPEND V [x])` THEN
    REWRITE_TAC[face_vertices; list_length; LENGTH_APPEND; LENGTH;
      GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_SUC] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[ISUM_INT_SEG_TOP; INT_ARITH `&0 <= n ==> &0 <= n + &1`]
  THEN
  REWRITE_TAC[list_filteri; LIST_FILTERI_FROM_APPEND; list_filteri_from;
    INT_ADD_LID] THEN
  ASM_SIMP_TAC[LIST_FILTERI_FROM_BEYOND; INT_ADD_LID; INT_LE_REFL;
    APPEND_NIL; SIGN_POWER_SUC] THEN
  MATCH_MP_TAC(INTEGER_RULE
   `s = s' ==> (s + --a * b == &0) (mod m)
     ==> (s' == a * b) (mod m)`) THEN
  REWRITE_TAC[isum] THEN
  MATCH_MP_TAC(MATCH_MP ITERATE_EQ MONOIDAL_INT_ADD) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[INT_ARITH `i <= n ==> ~(n + &1 = i)`]);;

(* Lemma "The head cochain"(a), the value: d - 1 is in s exactly when
   s @ [d - 1] is not strictly increasing *)
let HEAD_COCYCLE_FORMULA = prove
 (`!m q d c s.
     &0 <= m /\ face_vertices q (d - &1) s
     ==> (head_cocycle m d c s ==
          c (APPEND s [d]) -
          (if PAIRWISE (<) (APPEND s [d - &1])
           then c (APPEND s [d - &1]) else &0)) (mod m)`,
  REWRITE_TAC[face_vertices; GSYM ALL_MEM] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[head_cocycle; LET_DEF; LET_END_DEF] THEN
  ASM_REWRITE_TAC[PAIRWISE_APPEND; PAIRWISE; ALL; MEM] THEN
  COND_CASES_TAC THENL
   [SUBGOAL_THEN `~(!x y. MEM x s /\ y = d - &1 ==> x < y)`
      (fun th -> REWRITE_TAC[th]) THENL
     [ASM_MESON_TAC[INT_LT_REFL]; INTEGER_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x y. MEM x s /\ y = d - &1 ==> x < y`
    (fun th -> REWRITE_TAC[th]) THENL
   [REPEAT STRIP_TAC THEN MEM_INSTANCES_TAC THEN
    ASM_MESON_TAC[INT_LT_LE];
    ALL_TAC] THEN
  REWRITE_TAC[subtract_int; add_int; negate_int] THEN
  MP_TAC(SPECL [`m:int`; `c (APPEND s [d]) + --c (APPEND s [d - &1])`]
    REDUCE_MODULO_CONG) THEN
  ASM_REWRITE_TAC[] THEN INTEGER_TAC);;

(* the last element of a nonempty list is an element *)
let LAST_MEM_NONEMPTY = prove
 (`!l:A list. ~(l = []) ==> MEM (LAST l) l`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[NOT_CONS_NIL; LAST; MEM] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[]);;

(* for a face s of Delta^(d-1) of dimension n - 1 >= 0, s @ [d] is a
   face of Delta^d of dimension n, and so is s @ [d - 1] when it is
   strictly increasing, which it is when s does not end with d - 1 *)
let HEAD_SNOC_FACES = prove
 (`!n d s.
     &1 <= n /\ face_vertices (n - &1) (d - &1) s
     ==> face_vertices n d (APPEND s [d]) /\
         (PAIRWISE (<) (APPEND s [d - &1])
          ==> face_vertices n d (APPEND s [d - &1])) /\
         (~(LAST s = d - &1) ==> PAIRWISE (<) (APPEND s [d - &1]))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`n - &1`; `d:int`;
    `s:int list`] FACE_VERTICES_SNOC) THEN
  REWRITE_TAC[INT_SUB_ADD] THEN DISCH_TAC THEN
  SUBGOAL_THEN `face_vertices (n - &1) d s` ASSUME_TAC THENL
   [ASM_MESON_TAC[FACE_VERTICES_MONO; INT_ARITH `d - &1 <= d`];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[face_vertices;
    GSYM ALL_MEM] o check (fun th -> concl th =
      `face_vertices (n - &1) (d - &1) s`)) THEN
  REPEAT CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[INT_LE_REFL] THEN
    REPEAT STRIP_TAC THEN MEM_INSTANCES_TAC THEN ASM_ARITH_TAC;
    REWRITE_TAC[PAIRWISE_APPEND; MEM] THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[INT_ARITH
      `d - &1 <= d`];
    DISCH_TAC THEN
    ASM_REWRITE_TAC[PAIRWISE_APPEND; PAIRWISE; ALL; MEM] THEN
    SUBGOAL_THEN `~(s:int list = [])` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      RULE_ASSUM_TAC(REWRITE_RULE[list_length; LENGTH]) THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPEC `s:int list` LAST_MEM_NONEMPTY) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN MEM_INSTANCES_TAC THEN
    MP_TAC(SPECL [`s:int list`; `x:int`] PAIRWISE_LT_LAST) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

(* (a) the value of h_d c on a face s of Delta^(d-1) of dimension n - 1
   is c (s @ [d]) - c~(s @ [d - 1]) modulo m, with c~ W = c W for a
   strictly increasing W and 0 otherwise; so h_d is additive and keeps
   congruence *)
let HEAD_COCYCLE_VALUE = prove
 (`!m n d c c'.
     &0 <= m /\ &2 <= n /\ &1 <= d
     ==> (!s. face_vertices (n - &1) (d - &1) s
              ==> face_vertices n d (APPEND s [d]) /\
                  (~(LAST s = d - &1)
                   ==> face_vertices n d (APPEND s [d - &1])) /\
                  (head_cocycle m d c s ==
                   c (APPEND s [d]) -
                   (if PAIRWISE (<) (APPEND s [d - &1])
                    then c (APPEND s [d - &1]) else &0)) (mod m)) /\
         cochain_congruent m (n - &1) (d - &1)
           (head_cocycle m d (\V. c V + c' V))
           (\s. head_cocycle m d c s + head_cocycle m d c' s) /\
         (cochain_congruent m n d c c'
          ==> cochain_congruent m (n - &1) (d - &1) (head_cocycle m d c)
                (head_cocycle m d c'))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[cochain_congruent] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `s:int list` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`n:int`; `d:int`; `s:int list`] HEAD_SNOC_FACES) THEN
    ASM_SIMP_TAC[INT_ARITH `&2 <= n ==> &1 <= n`] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC HEAD_COCYCLE_FORMULA THEN
    ASM_MESON_TAC[];
    X_GEN_TAC `s:int list` THEN DISCH_TAC THEN
    MAP_EVERY (fun t -> MP_TAC(SPECL [`m:int`; `n - &1`; `d:int`; t;
                                      `s:int list`]
                                        HEAD_COCYCLE_FORMULA))
      [`c:int list->int`; `c':int list->int`;
       `\V:int list. c V + c' V`] THEN
    ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN INTEGER_TAC;
    DISCH_TAC THEN X_GEN_TAC `s:int list` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`n:int`; `d:int`; `s:int list`] HEAD_SNOC_FACES) THEN
    ASM_SIMP_TAC[INT_ARITH `&2 <= n ==> &1 <= n`] THEN STRIP_TAC THEN
    MAP_EVERY (fun t -> MP_TAC(SPECL [`m:int`; `n - &1`; `d:int`; t;
                                      `s:int list`]
                                        HEAD_COCYCLE_FORMULA))
      [`c:int list->int`; `c':int list->int`] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `((c:int list->int) (APPEND s [d:int]) ==
                   c' (APPEND s [d])) (mod m)`
    MP_TAC THENL [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THENL
     [SUBGOAL_THEN
       `((c:int list->int) (APPEND s [d - &1]) ==
         c' (APPEND s [d - &1])) (mod m)`
      MP_TAC THENL [FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
        INTEGER_TAC];
      INTEGER_TAC]]);;

(* (b) h_d of an n-cocycle on Delta^d is an (n-1)-cocycle on
   Delta^(d-1) *)
let HEAD_COCYCLE_COCYCLE = prove
 (`!m n d c.
     &0 <= m /\ &2 <= n /\ &1 <= d /\ simplex_cocycle m n d c
     ==> simplex_cocycle m (n - &1) (d - &1) (head_cocycle m d c)`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC I [simplex_cocycle] THEN REWRITE_TAC[INT_SUB_ADD] THEN
  X_GEN_TAC `U:int list` THEN DISCH_TAC THEN
  SUBGOAL_THEN `face_vertices ((n - &1) + &1) (d - &1) U`
    ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INT_SUB_ADD]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[face_vertices;
    GSYM ALL_MEM] o check (fun th -> concl th =
      `face_vertices n (d - &1) U`)) THEN
  (* the terms *)
  MP_TAC(ISPECL
   [`m:int`;
    `\i. sign_power i *
         head_cocycle m d c (list_filteri (\k v. ~(k = i))
           (U:int list))`;
    `\i. sign_power i * c (APPEND (list_filteri (\k v. ~(k = i)) (U:int
      list)) [d])`;
    `\i. sign_power i *
         (if PAIRWISE (<) (APPEND (list_filteri (\k v. ~(k = i))
           (U:int list))
                             [d - &1])
          then c (APPEND (list_filteri (\k v. ~(k = i)) (U:int
            list)) [d - &1])
          else &0)`;
    `{i:int | &0 <= i /\ i <= n}`] ISUM_SUB_CONG) THEN
  REWRITE_TAC[FINITE_INT_SEG; IN_ELIM_THM] THEN ANTS_TAC THENL
   [X_GEN_TAC `i:int` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`m:int`; `n - &1`; `d:int`; `c:int list->int`;
      `list_filteri (\k v. ~(k = i)) (U:int list)`]
      HEAD_COCYCLE_FORMULA) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FACE_VERTICES_FACE THEN
      ASM_REWRITE_TAC[INT_SUB_ADD] THEN ASM_ARITH_TAC;
      INTEGER_TAC];
    ALL_TAC] THEN
  (* the first sum *)
  MP_TAC(SPECL [`m:int`; `n:int`; `d:int`; `c:int list->int`;
    `U:int list`; `d:int`] SNOC_COCYCLE_SUM) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[INT_ARITH `&2 <= n ==> &0 <= n`] THEN
    MATCH_MP_TAC FACE_VERTICES_SNOC THEN
    ASM_SIMP_TAC[INT_LE_REFL; FACE_VERTICES_MONO;
      INT_ARITH `d - &1 <= d`] THEN
    CONJ_TAC THENL
     [ASM_MESON_TAC[FACE_VERTICES_MONO; INT_ARITH `d - &1 <= d`];
      REPEAT STRIP_TAC THEN MEM_INSTANCES_TAC THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  (* the second sum *)
  SUBGOAL_THEN `~(U:int list = [])` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[list_length; LENGTH]) THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(INTEGER_RULE
   `(b == x) (mod m)
    ==> (a == x) (mod m) ==> (s == a - b) (mod m)
      ==> (s == &0) (mod m)`)
  THEN
  ASM_CASES_TAC `LAST U = d - &1` THENL
   [ALL_TAC;
    (* U does not end with d - 1: the condition for U @ [d - 1] *)
    SUBGOAL_THEN `!x. MEM x U ==> x < d - &1` ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPEC `U:int list` LAST_MEM_NONEMPTY) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN MEM_INSTANCES_TAC THEN
      MP_TAC(SPECL [`U:int list`; `x:int`] PAIRWISE_LT_LAST) THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPECL [`m:int`; `n:int`; `d:int`; `c:int list->int`;
      `U:int list`; `d - &1`] SNOC_COCYCLE_SUM) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[INT_ARITH `&2 <= n ==> &0 <= n`] THEN
      MATCH_MP_TAC FACE_VERTICES_SNOC THEN
      ASM_SIMP_TAC[INT_ARITH `d - &1 <= d`] THEN
      ASM_MESON_TAC[FACE_VERTICES_MONO; INT_ARITH `d - &1 <= d`];
      ALL_TAC] THEN
    MATCH_MP_TAC(MESON[]
     `(s:int) = s' ==> (s == x) (mod m) ==> (s' == x) (mod m)`) THEN
    REWRITE_TAC[isum] THEN
    MATCH_MP_TAC(MATCH_MP ITERATE_EQ MONOIDAL_INT_ADD) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[PAIRWISE_APPEND; PAIRWISE; ALL; MEM] THEN
    ASM_SIMP_TAC[PAIRWISE_LIST_FILTERI_FROM; list_filteri] THEN
    ASM_MESON_TAC[MEM_LIST_FILTERI_FROM]] THEN
  (* U = W @ [d - 1]: only the last term remains *)
  MATCH_MP_TAC(INTEGER_RULE `(b:int) = x ==> (b == x) (mod m)`) THEN
  MP_TAC(ISPEC `U:int list` APPEND_BUTLAST_LAST) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `W = BUTLAST (U:int list)` THEN DISCH_TAC THEN
  SUBGOAL_THEN `list_length (W:int list) = n` ASSUME_TAC THENL
   [UNDISCH_TAC `list_length (U:int list) = n + &1` THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o
      RAND_CONV) [GSYM th]) THEN
    REWRITE_TAC[list_length; LENGTH_APPEND; LENGTH;
      GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_SUC] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\i. sign_power i *
         (if PAIRWISE (<) (APPEND (list_filteri (\k v. ~(k = i))
           (U:int list))
                             [d - &1])
          then c (APPEND (list_filteri (\k v. ~(k = i)) (U:int
            list)) [d - &1])
          else &0)`; `n - &1`] ISUM_INT_SEG_TOP) THEN
  REWRITE_TAC[INT_SUB_ADD] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `isum {i | &0 <= i /\ i <= n - &1}
      (\i. sign_power i *
           (if PAIRWISE (<) (APPEND (list_filteri (\k v. ~(k = i))
             (U:int list))
                               [d - &1])
            then c (APPEND (list_filteri (\k v. ~(k = i)) (U:int
              list)) [d - &1])
            else &0)) = &0`
  SUBST1_TAC THENL
   [REWRITE_TAC[isum; GSYM NEUTRAL_INT_ADD] THEN
    MATCH_MP_TAC(MATCH_MP ITERATE_EQ_NEUTRAL MONOIDAL_INT_ADD) THEN
    REWRITE_TAC[NEUTRAL_INT_ADD; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      rand(concl th) = `U:int list`)) THEN
    REWRITE_TAC[list_filteri; LIST_FILTERI_FROM_APPEND; INT_ADD_LID;
      list_filteri_from] THEN
    ASM_SIMP_TAC[INT_ARITH `i <= n - &1 ==> ~(n = i)`] THEN
    REWRITE_TAC[PAIRWISE_APPEND; MEM_APPEND; MEM] THEN
    COND_CASES_TAC THEN REWRITE_TAC[INT_MUL_RZERO] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`d - &1`; `d - &1`] o CONJUNCT2 o
      CONJUNCT2) THEN
    REWRITE_TAC[INT_LT_REFL];
    ALL_TAC] THEN
  REWRITE_TAC[INT_ADD_LID] THEN
  FIRST_ASSUM((fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o
    ONCE_DEPTH_CONV) [SYM th]) o check (fun th ->
      rand(concl th) = `U:int list`)) THEN
  REWRITE_TAC[list_filteri; LIST_FILTERI_FROM_APPEND; INT_ADD_LID;
    list_filteri_from] THEN
  ASM_SIMP_TAC[LIST_FILTERI_FROM_BEYOND; INT_ADD_LID; INT_LE_REFL;
    APPEND_NIL] THEN
  ASM_REWRITE_TAC[]);;

(* V -> V^(+i) is strictly increasing, so it keeps and reflects the
   strictly increasing lists *)
let PAIRWISE_FACE_PULL = prove
 (`!i L. PAIRWISE (<) (MAP (\v. if v >= i then v + &1 else v) L) <=>
         PAIRWISE (<) L`,
  REPEAT GEN_TAC THEN REWRITE_TAC[PAIRWISE_MAP] THEN EQ_TAC THEN
  DISCH_TAC THEN MATCH_MP_TAC PAIRWISE_IMPLIES THENL
   [EXISTS_TAC `\x y. (if x >= i then x + &1 else x) <
                      (if y >= i then y + &1 else y)`;
    EXISTS_TAC `(<):int->int->bool`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN
  REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC);;

(* Lemma "The head cochain"(c): (s @ [d - 1])^(+i) = s^(+i) @ [d] and
   (s @ [d - 2])^(+i) = s^(+i) @ [d - 1] *)
let HEAD_COCYCLE_FACE_PULL = prove
 (`!m n d c i.
     &0 <= m /\ &2 <= n /\ &2 <= d /\ &0 <= i /\ i <= d - &2
     ==> cochain_congruent m (n - &1) (d - &2)
           (head_cocycle m (d - &1) (face_pull i c))
           (face_pull i (head_cocycle m d c))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cochain_congruent] THEN
  X_GEN_TAC `s:int list` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`m:int`; `n - &1`; `d - &1`; `face_pull i c`;
    `s:int list`] HEAD_COCYCLE_FORMULA) THEN
  MP_TAC(SPECL [`m:int`; `n - &1`; `d:int`; `c:int list->int`;
    `MAP (\v. if v >= i then v + &1 else v) s`]
      HEAD_COCYCLE_FORMULA) THEN
  MP_TAC(SPECL [`n - &1`; `d - &1`; `i:int`; `s:int list`]
    FACE_VERTICES_FACE_PULL) THEN
  ASM_REWRITE_TAC[INT_ARITH `(d - &1) - &1 = d - &2`] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[face_pull; MAP_APPEND; MAP] THEN
  ASM_SIMP_TAC[INT_ARITH `i <= d - &2 ==> d - &1 >= i /\ d - &2 >= i`;
    INT_ARITH `(d - &1) + &1 = d /\ (d - &2) + &1 = d - &1`] THEN
  SUBGOAL_THEN
   `APPEND (MAP (\v. if v >= i then v + &1 else v) s) [d - &1] =
    MAP (\v. if v >= i then v + &1 else v) (APPEND s [d - &2])`
  SUBST1_TAC THENL
   [REWRITE_TAC[MAP_APPEND; MAP] THEN
    ASM_SIMP_TAC[INT_ARITH `i <= d - &2 ==> d - &2 >= i`;
      INT_ARITH `(d - &2) + &1 = d - &1`];
    REWRITE_TAC[PAIRWISE_FACE_PULL]] THEN
  COND_CASES_TAC THEN INTEGER_TAC);;

(* Lemma "The head cochain"(d): the values of s are at most d - 2, so
   delta_(d-1) changes only the d - 1 of s @ [d - 1] into d *)
let HEAD_COCYCLE_LAST_FACE_PULL = prove
 (`!m n d c.
     &0 <= m /\ &2 <= n /\ &2 <= d
     ==> cochain_congruent m (n - &1) (d - &2)
           (head_cocycle m (d - &1) (face_pull (d - &1) c))
           (\s. head_cocycle m (d - &1) c s +
                face_pull (d - &1) (head_cocycle m d c) s)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cochain_congruent] THEN
  X_GEN_TAC `s:int list` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`m:int`; `n - &1`; `d - &1`; `face_pull (d - &1) c`;
    `s:int list`] HEAD_COCYCLE_FORMULA) THEN
  MP_TAC(SPECL [`m:int`; `n - &1`; `d - &1`; `c:int list->int`;
    `s:int list`] HEAD_COCYCLE_FORMULA) THEN
  MP_TAC(SPECL [`m:int`; `n - &1`; `d:int`; `c:int list->int`;
    `s:int list`] HEAD_COCYCLE_FORMULA) THEN
  MP_TAC(SPECL [`head_cocycle m d c`; `d - &1`; `n - &1`; `s:int list`]
    PULLBACK_TOP) THEN
  ASM_REWRITE_TAC[INT_ARITH `(d - &1) - &1 = d - &2`] THEN
  SUBGOAL_THEN `face_vertices (n - &1) (d - &1) s` (fun th ->
    REWRITE_TAC[th]) THENL
   [ASM_MESON_TAC[FACE_VERTICES_MONO; INT_ARITH `d - &2 <= d - &1`];
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[face_vertices;
    GSYM ALL_MEM] o check (fun th -> is_comb (concl th) &&
    fst(strip_comb(concl th)) = `face_vertices`)) THEN
  SUBGOAL_THEN `PAIRWISE (<) (APPEND s [d - &1])` (fun th ->
    REWRITE_TAC[th]) THENL
   [ASM_REWRITE_TAC[PAIRWISE_APPEND; PAIRWISE; ALL; MEM] THEN
    REPEAT STRIP_TAC THEN MEM_INSTANCES_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[face_pull] THEN
  SUBGOAL_THEN
   `MAP (\v. if v >= d - &1 then v + &1 else v) (APPEND s [d - &1]) =
    APPEND s [d] /\
    MAP (\v. if v >= d - &1 then v + &1 else v) (APPEND s [d - &2]) =
    APPEND s [d - &2]`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[MAP_APPEND; MAP; INT_ARITH `d - &1 >= d - &1`;
      INT_ARITH `~(d - &2 >= d - &1)`; INT_SUB_ADD] THEN
    MATCH_MP_TAC(MESON[] `(x:int list) = s
      ==> APPEND x l = APPEND s l /\
                                 APPEND x l' = APPEND s l'`) THEN
    MATCH_MP_TAC MAP_EQ_DEGEN THEN REWRITE_TAC[GSYM ALL_MEM] THEN
    REPEAT STRIP_TAC THEN MEM_INSTANCES_TAC THEN COND_CASES_TAC THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  COND_CASES_TAC THEN INTEGER_TAC);;

(* s @ [v] is strictly increasing when s is and its elements are below
   v *)
let PAIRWISE_SNOC_LT = prove
 (`!s v. PAIRWISE (<) (APPEND s [v]) <=>
         PAIRWISE (<) s /\ ALL (\x. x < v) s`,
  REWRITE_TAC[PAIRWISE_APPEND; PAIRWISE; ALL; MEM; GSYM ALL_MEM] THEN
  MESON_TAC[]);;

(* for a face s of Delta^d that does not contain both j and j + 1
   (j <= d - 1): sigma_j^* c is not 0 on s @ [d], a face of Delta^d,
   exactly when s^(-j) does not end with d - 1 *)
let HEAD_DEGENERACY_CONDITION = prove
 (`!q d j s.
     face_vertices q d s /\ &0 <= j /\ j <= d - &1 /\
     ~(MEM j s /\ MEM (j + &1) s)
     ==> (PAIRWISE (<) (APPEND s [d]) /\
          ~(MEM j (APPEND s [d]) /\ MEM (j + &1) (APPEND s [d])) <=>
          PAIRWISE (<)
            (APPEND (MAP (\v. if v > j then v - &1 else v) s)
              [d - &1]))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`q:int`; `d - &1`; `j:int`; `s:int list`]
    FACE_VERTICES_DEGENERACY_PULL) THEN
  ASM_REWRITE_TAC[INT_SUB_ADD] THEN
  REWRITE_TAC[face_vertices] THEN STRIP_TAC THEN
  UNDISCH_TAC `face_vertices q d s` THEN
  REWRITE_TAC[face_vertices; GSYM ALL_MEM] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[PAIRWISE_SNOC_LT; ALL_MAP; MEM_APPEND; MEM;
    INT_ARITH `j <= d - &1 ==> ~(j = d)`] THEN
  REWRITE_TAC[GSYM ALL_MEM; o_THM] THEN EQ_TAC THENL
   [STRIP_TAC THEN X_GEN_TAC `x:int` THEN DISCH_TAC THEN
    MEM_INSTANCES_TAC THEN COND_CASES_TAC THEN
      TRY INT_ASM_ARITH_TAC THEN
    ASM_CASES_TAC `x:int = d - &1` THENL
      [ALL_TAC; INT_ASM_ARITH_TAC] THEN
    SUBGOAL_THEN `x:int = j` SUBST_ALL_TAC THENL
     [INT_ASM_ARITH_TAC; ALL_TAC] THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_neg o concl))) THEN
    ASM_REWRITE_TAC[] THEN INT_ASM_ARITH_TAC;
    DISCH_TAC THEN CONJ_TAC THENL
     [X_GEN_TAC `x:int` THEN DISCH_TAC THEN MEM_INSTANCES_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        try is_cond(lhand(concl th)) with Failure _ -> false)) THEN
      COND_CASES_TAC THEN INT_ASM_ARITH_TAC;
      ASM_SIMP_TAC[INT_ARITH `j <= d - &1 ==> ~(j = d)`] THEN
      STRIP_TAC THENL
       [ASM_MESON_TAC[];
        FIRST_X_ASSUM(MP_TAC o SPEC `j:int`) THEN
        ASM_REWRITE_TAC[INT_GT; INT_LT_REFL] THEN
          INT_ASM_ARITH_TAC]]]);;

(* Lemma "The head cochain"(e), j <= d - 1: if s contains j and j + 1,
   both sides are 0; otherwise (s @ [d + 1])^(-j) = s^(-j) @ [d] and
   (s @ [d])^(-j) = s^(-j) @ [d - 1], with HEAD_DEGENERACY_CONDITION for
   the second terms *)
let HEAD_COCYCLE_DEGENERACY_PULL = prove
 (`!m n d c j.
     &0 <= m /\ &2 <= n /\ &1 <= d /\ &0 <= j /\ j <= d - &1
     ==> cochain_congruent m (n - &1) d
           (head_cocycle m (d + &1) (degeneracy_pull j c))
           (degeneracy_pull j (head_cocycle m d c))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cochain_congruent] THEN
  X_GEN_TAC `s:int list` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`m:int`; `n - &1`; `d + &1`; `degeneracy_pull j c`;
    `s:int list`] HEAD_COCYCLE_FORMULA) THEN
  ASM_REWRITE_TAC[INT_ARITH `(d + &1) - &1 = d`] THEN
  ASM_CASES_TAC `MEM j s /\ MEM (j + &1) (s:int list)` THENL
   [ASM_REWRITE_TAC[degeneracy_pull; MEM_APPEND; COND_ID] THEN
    INTEGER_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `degeneracy_pull j (head_cocycle m d c) s =
    head_cocycle m d c (MAP (\v. if v > j then v - &1 else v) s)`
  SUBST1_TAC THENL [ASM_REWRITE_TAC[degeneracy_pull]; ALL_TAC] THEN
  MP_TAC(SPECL [`m:int`; `n - &1`; `d:int`; `c:int list->int`;
    `MAP (\v. if v > j then v - &1 else v) s`]
      HEAD_COCYCLE_FORMULA) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
     MATCH_MP_TAC FACE_VERTICES_DEGENERACY_PULL THEN
    ASM_REWRITE_TAC[INT_SUB_ADD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `degeneracy_pull j c (APPEND s [d + &1]) =
    c (APPEND (MAP (\v. if v > j then v - &1 else v) s) [d])`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[degeneracy_pull; MEM_APPEND; MEM;
     MAP_APPEND; MAP] THEN
    ASM_SIMP_TAC[INT_ARITH `j <= d - &1 ==> ~(j = d + &1) /\
      ~(j + &1 = d + &1) /\ d + &1 > j`; INT_ARITH `(d + &1) - &1 = d`];
    ALL_TAC] THEN
  REWRITE_TAC[degeneracy_pull] THEN
  SUBGOAL_THEN
   `MAP (\v. if v > j then v - &1 else v) (APPEND s [d]) =
    APPEND (MAP (\v. if v > j then v - &1 else v) s) [d - &1]`
  SUBST1_TAC THENL
   [REWRITE_TAC[MAP_APPEND; MAP] THEN
    ASM_SIMP_TAC[INT_ARITH `j <= d - &1 ==> d > j`];
    ALL_TAC] THEN
  MP_TAC(SPECL [`n - &1`; `d:int`; `j:int`; `s:int list`]
    HEAD_DEGENERACY_CONDITION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_CASES_TAC `PAIRWISE (<) (APPEND s [d:int])` THEN
  ASM_CASES_TAC `MEM j (APPEND s [d:int])
    /\ MEM (j + &1) (APPEND s [d])`
  THEN ASM_REWRITE_TAC[] THEN INTEGER_TAC);;

(* Lemma "The head cochain"(e), j = d: if s ends with d, both terms of
   h_(d+1)(sigma_d^* c)(s) are 0; if not, they are both c (s @ [d]) *)
let HEAD_COCYCLE_TOP_DEGENERACY_PULL = prove
 (`!m n d c.
     &0 <= m /\ &2 <= n /\ &1 <= d
     ==> cochain_congruent m (n - &1) d
           (head_cocycle m (d + &1) (degeneracy_pull d c)) (\s. &0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cochain_congruent] THEN
  X_GEN_TAC `s:int list` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`m:int`; `n - &1`; `d + &1`; `degeneracy_pull d c`;
    `s:int list`] HEAD_COCYCLE_FORMULA) THEN
  ASM_REWRITE_TAC[INT_ARITH `(d + &1) - &1 = d`] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[face_vertices;
    GSYM ALL_MEM] o check (fun th -> is_comb (concl th) &&
    fst(strip_comb(concl th)) = `face_vertices`)) THEN
  REWRITE_TAC[degeneracy_pull; MEM_APPEND; MEM; PAIRWISE_SNOC_LT] THEN
  ASM_REWRITE_TAC[GSYM ALL_MEM; INT_ARITH `~(d + &1 = d)`] THEN
  ASM_CASES_TAC `MEM (d:int) s` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `~(!x. MEM x s ==> x < (d:int))` (fun th ->
      REWRITE_TAC[th]) THENL
     [ASM_MESON_TAC[INT_LT_REFL]; INTEGER_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. MEM x s ==> x < (d:int)` (fun th ->
    REWRITE_TAC[th]) THENL
   [REPEAT STRIP_TAC THEN MEM_INSTANCES_TAC THEN
    ASM_MESON_TAC[INT_LT_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `~MEM (d + &1) (s:int list)` (fun th ->
    REWRITE_TAC[th]) THENL
   [DISCH_TAC THEN MEM_INSTANCES_TAC THEN
     INT_ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `MAP (\v. if v > d then v - &1 else v) s = s`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MAP_EQ_DEGEN THEN REWRITE_TAC[GSYM ALL_MEM] THEN
    REPEAT STRIP_TAC THEN MEM_INSTANCES_TAC THEN COND_CASES_TAC THEN
    INT_ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[MAP_APPEND; MAP; INT_GT; INT_LT_REFL;
    INT_ARITH `d < d + &1 /\ (d + &1) - &1 = d`] THEN
  INTEGER_TAC);;

(* (c) to (e): h_d and the pull-backs, for every cochain *)
let HEAD_COCYCLE_PULLBACKS = prove
 (`!m n d c.
     &0 <= m /\ &2 <= n /\ &1 <= d
     ==> (!i. &2 <= d /\ &0 <= i /\ i <= d - &2
              ==> cochain_congruent m (n - &1) (d - &2)
                    (head_cocycle m (d - &1) (face_pull i c))
                    (face_pull i (head_cocycle m d c))) /\
         (&2 <= d
          ==> cochain_congruent m (n - &1) (d - &2)
                (head_cocycle m (d - &1) (face_pull (d - &1) c))
                (\s. head_cocycle m (d - &1) c s +
                     face_pull (d - &1) (head_cocycle m d c) s)) /\
         (!j. &0 <= j /\ j <= d - &1
              ==> cochain_congruent m (n - &1) d
                    (head_cocycle m (d + &1) (degeneracy_pull j c))
                    (degeneracy_pull j (head_cocycle m d c))) /\
         cochain_congruent m (n - &1) d
           (head_cocycle m (d + &1) (degeneracy_pull d c)) (\s. &0)`,
  SIMP_TAC[HEAD_COCYCLE_FACE_PULL; HEAD_COCYCLE_LAST_FACE_PULL;
    HEAD_COCYCLE_DEGENERACY_PULL; HEAD_COCYCLE_TOP_DEGENERACY_PULL]);;

(* ------------------------------------------------------------------------- *)
(* Definition "The tower of groups, and Psi".                                *)
(* ------------------------------------------------------------------------- *)

(* the simplicial groups Gamma_i of K(Z/m, i): the nerve for i = 1, and
   the classifying group of Gamma_(i-1) above (by recursion on i; the
   values for i < 1 are not used) *)
let cyclic_tower = measured_definition ["cyclic_tower"]
  `MEASURE (\(m:int,i:int). num_of_int i)`
  `?cyclic_tower.
   !m i. cyclic_tower m i =
     if i <= &1 then abelian_group_of (nerve_group m)
     else abelian_group_of
            (classifying_group (Sab (cyclic_tower m (i - &1))))`;;

(* Psi^n_d(c), the d-simplex of K(Z/m, n) of the cochain c on Delta^d:
   cocycle_simplex for d >= n, and the degenerate base point below *)
let cocycle_element = new_definition
  `cocycle_element grp m n d (c:int list->int) =
     if n <= d then cocycle_simplex grp m n d c
     else simplicial_unit (cyclic_tower m n) d`;;

(* ------------------------------------------------------------------------- *)
(* Lemma "The tower".                                                        *)
(* ------------------------------------------------------------------------- *)

(* an abelian simplicial group is Sab of its simplicial group *)
let SAB_ABELIAN_GROUP_OF = prove
 (`!ag. Sab (abelian_group_of ag) = ag`,
  MATCH_MP_TAC abelian_simplicial_group_INDUCT THEN
  REWRITE_TAC[abelian_group_of]);;

(* the first group of the tower, and the recursion above it *)
let CYCLIC_TOWER_ONE = prove
 (`!m. cyclic_tower m (&1) = abelian_group_of (nerve_group m)`,
  GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [cyclic_tower] THEN
  REWRITE_TAC[INT_LE_REFL]);;

let CYCLIC_TOWER_STEP = prove
 (`!m i. &1 <= i
         ==> cyclic_tower m (i + &1) =
             abelian_group_of (classifying_group (Sab
               (cyclic_tower m i)))`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC LAND_CONV [cyclic_tower] THEN
  ASM_SIMP_TAC[INT_ARITH `&1 <= i ==> ~(i + &1 <= &1)`;
    INT_ARITH `(i + &1) - &1 = i`]);;

(* (a) the groups of the tower are valid and abelian, and their
   simplicial sets are reduced; the first is the nerve, with the base
   point Nerve [], and the next ones are classifying sets, with the
   base point Gbar [] *)
let CYCLIC_TOWER = prove
 (`!m. &0 <= m
       ==> (!i. &1 <= i
                ==> valid_abelian_simplicial_group (Sab
                  (cyclic_tower m i))
                    /\
                    reduced_simplicial_set
                      (group_simplicial_set (cyclic_tower m i))) /\
           Sab (cyclic_tower m (&1)) = nerve_group m /\
           base_point (group_simplicial_set (cyclic_tower m (&1))) =
           Nerve [] /\
           (!i. &1 <= i
                ==> Sab (cyclic_tower m (i + &1)) =
                    classifying_group (Sab (cyclic_tower m i)) /\
                    group_simplicial_set (cyclic_tower m (i + &1)) =
                    classifying_simplicial_set (cyclic_tower m i) /\
                    base_point
                      (group_simplicial_set (cyclic_tower m (i + &1))) =
                    Gbar [])`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!i. &1 <= i
        ==> valid_abelian_simplicial_group (Sab (cyclic_tower m i)) /\
            reduced_simplicial_set
              (group_simplicial_set (cyclic_tower m i))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `!k. valid_abelian_simplicial_group
            (Sab (cyclic_tower m (&k + &1))) /\
          reduced_simplicial_set
            (group_simplicial_set (cyclic_tower m (&k + &1)))`
    ASSUME_TAC THENL
     [INDUCT_TAC THENL
       [REWRITE_TAC[INT_ADD_LID; CYCLIC_TOWER_ONE; SAB_ABELIAN_GROUP_OF]
        THEN ASM_SIMP_TAC[VALID_NERVE_GROUP];
        ALL_TAC] THEN
      ASM_SIMP_TAC[GSYM INT_OF_NUM_SUC; CYCLIC_TOWER_STEP;
        INT_ARITH `&1 <= &k + &1`; SAB_ABELIAN_GROUP_OF] THEN
      FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
      MP_TAC(SPEC `cyclic_tower m (&k + &1)`
        VALID_CLASSIFYING_GROUP) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
      MP_TAC(SPEC `cyclic_tower m (&k + &1)` VALID_CLASSIFYING_SET) THEN
      ANTS_TAC THENL
       [ASM_MESON_TAC[valid_abelian_simplicial_group]; SIMP_TAC[]];
      X_GEN_TAC `i:int` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `num_of_int (i - &1)`) THEN
      ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_ARITH `&1 <= i
        ==> &0 <= i - &1`;
        INT_SUB_ADD]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  REWRITE_TAC[CYCLIC_TOWER_ONE; SAB_ABELIAN_GROUP_OF] THEN
    CONJ_TAC THENL
   [REWRITE_TAC[NERVE_GROUP_PARTS; abelian_group_of;
      group_simplicial_set; base_point];
    ALL_TAC] THEN
  X_GEN_TAC `i:int` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[CYCLIC_TOWER_STEP; SAB_ABELIAN_GROUP_OF] THEN
  MP_TAC(SPEC `cyclic_tower m i` VALID_CLASSIFYING_GROUP) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
  MP_TAC(SPEC `cyclic_tower m i` CLASSIFYING_SET_SMST) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[base_point]);;

(* (b) the elements of eilenberg_maclane_tower are the groups of the
   tower with spaces of their simplicial sets *)
let EILENBERG_MACLANE_TOWER_CYCLIC = prove
 (`!m N i.
     &0 <= m /\ &1 <= N /\ &1 <= i /\ i <= N
     ==> FST (list_nth (eilenberg_maclane_tower m N) (i - &1)) =
         Sab (cyclic_tower m i) /\
         is_space (SND (list_nth (eilenberg_maclane_tower m
           N) (i - &1)))
         /\
         space_simplicial_set
           (SND (list_nth (eilenberg_maclane_tower m N) (i - &1))) =
         group_simplicial_set (cyclic_tower m i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`m:int`; `N:int`] VALID_EILENBERG_MACLANE_TOWER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rec")))) THEN
  MP_TAC(SPEC `m:int` CYCLIC_TOWER) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!k. &k + &1 <= N
        ==> FST (list_nth (eilenberg_maclane_tower m N) (&k)) =
            Sab (cyclic_tower m (&k + &1))`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[INT_ADD_LID] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN DISCH_TAC THEN
    REMOVE_THEN "rec" (MP_TAC o SPEC `&k + &1`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[INT_ARITH `(&k + &1) - &1 = &k`] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[INT_ARITH `&1 <= &k + &1`];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `num_of_int (i - &1)`) THEN
  ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_ARITH `&1 <= i ==> &0 <= i - &1`;
    INT_SUB_ADD] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `MEM (list_nth (eilenberg_maclane_tower m N) (i - &1))
        (eilenberg_maclane_tower m N)`
  MP_TAC THENL
   [MATCH_MP_TAC LIST_NTH_MEM THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[GSYM ALL_MEM] o check (fun th ->
    try fst(dest_const(fst(strip_comb(concl th)))) = "ALL"
    with Failure _ -> false)) THEN
  UNDISCH_TAC `FST (list_nth (eilenberg_maclane_tower m N) (i - &1)) =
               Sab (cyclic_tower m i)` THEN
  SPEC_TAC(`list_nth (eilenberg_maclane_tower m N) (i - &1)`,
           `p:abelian_simplicial_group#space`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`ag:abelian_simplicial_group`; `s:space`] THEN
  REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN(fun th -> DISCH_THEN(MP_TAC o MATCH_MP th)) THEN
  CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN
  REWRITE_TAC[injectivity "abelian_simplicial_group"] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* the product of the classifying group is that of the lists element by
   element, and its unit is the degenerate base point of W *)
let CLASSIFYING_PRODUCT_LISTS = prove
 (`!g n a b.
     simplicial_product (abelian_group_of (classifying_group (Sab g))) n
       a b =
     normalize_gbar g
       (list_mapi (\k (x,y). simplicial_product g (n - &1 - k) x y)
          (ZIP (gbar_list g n a) (gbar_list g n b))) /\
     simplicial_unit (abelian_group_of (classifying_group (Sab g))) n =
     degenerate_base_point (classifying_simplicial_set g) n`,
  REWRITE_TAC[classifying_group; simplicial_group] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[abelian_group_of; simplicial_product; simplicial_unit]);;

(* (c) in the classifying group, the product of two cones is the cone
   of the products, and the cone of two units is a unit *)
let CLASSIFYING_PRODUCT_CONE = prove
 (`!g q a a' b b'.
     valid_abelian_simplicial_group (Sab g) /\ &0 <= q /\
     abstract_member (group_simplicial_set g) q a /\
     abstract_member (group_simplicial_set g) q a' /\
     abstract_member (classifying_simplicial_set g) q b /\
     abstract_member (classifying_simplicial_set g) q b'
     ==> simplicial_product
           (abelian_group_of (classifying_group (Sab g))) (q + &1)
           (gbar_cone g q a b) (gbar_cone g q a' b') =
         gbar_cone g q (simplicial_product g q a a')
           (simplicial_product
              (abelian_group_of (classifying_group (Sab g))) q b b') /\
         gbar_cone g q (simplicial_unit g q)
           (simplicial_unit
              (abelian_group_of (classifying_group (Sab g))) q) =
         simplicial_unit
           (abelian_group_of (classifying_group (Sab g))) (q + &1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `valid_simplicial_group g` ASSUME_TAC THENL
   [ASM_MESON_TAC[valid_abelian_simplicial_group]; ALL_TAC] THEN
  MP_TAC(SPEC `g:simplicial_group` VALID_CLASSIFYING_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CLASSIFYING_MEMBERS) THEN
  CONJ_TAC THENL
   [ALL_TAC;
    (* the unit *)
    MP_TAC(SPECL [`g:simplicial_group`; `q:int`;
      `simplicial_unit g q`;
      `simplicial_unit (abelian_group_of (classifying_group
        (Sab g))) q`]
      GBAR_CONE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[SIMPLICIAL_UNIT_MEMBER] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
      MATCH_MP_TAC SIMPLICIAL_UNIT_MEMBER THEN
      ASM_MESON_TAC[valid_abelian_simplicial_group;
        SAB_ABELIAN_GROUP_OF];
      ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(SPECL [`abelian_group_of (classifying_group (Sab
      g))`; `q:int`]
      SIMPLICIAL_UNIT_FACE_DEGENERATE) THEN
    ANTS_TAC THENL
     [ASM_MESON_TAC[valid_abelian_simplicial_group;
       SAB_ABELIAN_GROUP_OF];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `q:int` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[INT_LE_REFL]] THEN
  (* the product *)
  SUBGOAL_THEN
   `!a b. abstract_member (group_simplicial_set g) q a /\
          abstract_member (classifying_simplicial_set g) q b
          ==> gbar_list g (q + &1) (gbar_cone g q a b) =
              CONS a (gbar_list g q b) /\
              gbar_lists g q (gbar_list g q b)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[gbar_cone] THEN MATCH_MP_TAC GBAR_LIST_NORMALIZE THEN
    ASM_SIMP_TAC[GBAR_LISTS_CONS; INT_ARITH `(q + &1) - &1 = q`;
      INT_ARITH `&0 <= q ==> &1 <= q + &1`];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CLASSIFYING_PRODUCT_LISTS] THEN
  REWRITE_TAC[GBAR_PRODUCT_CONS; INT_ARITH `(q + &1) - &1 = q`] THEN
  REWRITE_TAC[gbar_cone] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC GBAR_LIST_NORMALIZE THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GBAR_PRODUCT_LISTS) THEN
  ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Lemma "The recursion of Psi".                                             *)
(* ------------------------------------------------------------------------- *)

(* Lemma "The recursion of Psi"(b), with the list l_c in L_d: for
   d >= 1 the first case of cocycle_simplex, and for d = 0 the unit
   nerve_simplex [] *)
let COCYCLE_ELEMENT_NERVE_LIST = prove
 (`!grp m d c.
     &0 <= m /\ &0 <= d
     ==> cocycle_element grp m (&1) d c =
         nerve_simplex (list_init d (\j. reduce_modulo m (c
           [j; j + &1])))
         /\
         cyclic_lists m d
           (list_init d (\j. reduce_modulo m (c [j; j + &1])))`,
  REPEAT STRIP_TAC THENL
   [REWRITE_TAC[cocycle_element] THEN COND_CASES_TAC THENL
     [ONCE_REWRITE_TAC[cocycle_simplex] THEN
      ASM_REWRITE_TAC[INT_LT_REFL; GSYM INT_NOT_LE; INT_LE_REFL];
      SUBGOAL_THEN `d = &0` SUBST1_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[SIMPLICIAL_UNIT_ABSM; LIST_INIT_ZERO;
        CYCLIC_TOWER_ONE;
        NERVE_GROUP_PARTS; abelian_group_of; group_simplicial_set;
        base_point; nerve_simplex; list_mapi; list_mapi_from;
        list_filter_map; FILTER; REVERSE] THEN
      CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[REVERSE]];
    ASM_SIMP_TAC[cyclic_lists; LIST_LENGTH_LIST_INIT; GSYM ALL_MEM;
      MEM_LIST_INIT_ANY] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[REDUCE_MODULO_PROPERTIES]]);;

(* the list of one element *)
let LIST_INIT_ONE = prove
 (`!f:int->A. list_init (&1) f = [f (&0)]`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`&0`; `f:int->A`] LIST_INIT_CONS) THEN
  REWRITE_TAC[INT_LE_REFL; INT_ADD_LID; LIST_INIT_ZERO]);;

(* congruent integers have the same reduction modulo m *)
let REDUCE_MODULO_CONGRUENT = prove
 (`!m a b. &0 <= m /\ (a == b) (mod m)
           ==> reduce_modulo m a = reduce_modulo m b`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `m:int = &0` THENL
   [UNDISCH_TAC `(a == b) (mod m)` THEN
    ASM_REWRITE_TAC[reduce_modulo] THEN INTEGER_TAC;
    ASM_SIMP_TAC[REDUCE_MODULO_REM; INT_REM_EQ;
      INT_ARITH `&0 <= m /\ ~(m = &0) ==> &0 < m`]]);;

(* the vertices [0; ...; m - 1] increase *)
let PAIRWISE_LIST_INIT_ID = prove
 (`!m. PAIRWISE (<) (list_init m (\k. k))`,
  GEN_TAC THEN ASM_CASES_TAC `&0 <= m` THENL
   [ALL_TAC;
    ASM_SIMP_TAC[list_init; PAIRWISE; INT_ARITH
      `~(&0 <= m) ==> m < &0`]] THEN
  POP_ASSUM MP_TAC THEN SPEC_TAC(`m:int`,`m:int`) THEN
  REWRITE_TAC[GSYM INT_FORALL_POS] THEN INDUCT_TAC THEN
  REWRITE_TAC[LIST_INIT_ZERO; PAIRWISE; GSYM INT_OF_NUM_SUC] THEN
  ASM_SIMP_TAC[LIST_INIT_SNOC; INT_POS; PAIRWISE_SNOC_LT; GSYM ALL_MEM;
    MEM_LIST_INIT_ID]);;

(* the head cochain of c on Delta^n at [0; ...; n - 1], which ends with
   n - 1, is c [0; ...; n] modulo m (Lemma "The head cochain"(a)) *)
let HEAD_COCYCLE_DIAGONAL = prove
 (`!m n c.
     &0 <= m /\ &2 <= n
     ==> reduce_modulo m (head_cocycle m n c (list_init n (\i. i))) =
         reduce_modulo m (c (list_init (n + &1) (\i. i)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REDUCE_MODULO_CONGRUENT THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`m:int`; `n:int`; `n:int`; `c:int list->int`;
    `c:int list->int`] HEAD_COCYCLE_VALUE) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `list_init n (\i. i)` o CONJUNCT1) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[face_vertices; LIST_LENGTH_LIST_INIT; GSYM ALL_MEM;
      MEM_LIST_INIT_ID; PAIRWISE_LIST_INIT_ID;
      INT_ARITH `&2 <= n ==> &0 <= n /\ &0 <= n - &1`] THEN
    CONJ_TAC THENL [INT_ARITH_TAC; ALL_TAC] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN
  ASM_SIMP_TAC[GSYM LIST_INIT_SNOC; INT_ARITH `&2 <= n ==> &0 <= n`;
    PAIRWISE_SNOC_LT; GSYM ALL_MEM; MEM_LIST_INIT_ID] THEN
  COND_CASES_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o CONJUNCT2) THEN
    DISCH_THEN(MP_TAC o SPEC `n - &1`) THEN ASM_ARITH_TAC;
    INTEGER_TAC]);;

(* the diagonal case of Lemma "The recursion of Psi": Psi^(n-1)_(n-1) of
   h_n c is the unit if v = 0, and the fundamental simplex otherwise
   (for n = 2 nerve_simplex [v], for n > 2 the second case of
   cocycle_simplex) *)
let COCYCLE_ELEMENT_DIAGONAL = prove
 (`!grp m n c.
     &0 <= m /\ &2 <= n
     ==> cocycle_element grp m (n - &1) (n - &1) (head_cocycle m n c) =
         (if reduce_modulo m (c (list_init (n + &1) (\i. i))) = &0
          then simplicial_unit (cyclic_tower m (n - &1)) (n - &1)
          else Absm (Dgop [])
                 (fundamental_simplex (n - &1)
                    (reduce_modulo m (c (list_init (n + &1)
                      (\i. i))))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`m:int`; `n:int`; `c:int list->int`]
    HEAD_COCYCLE_DIAGONAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `v = reduce_modulo m (c (list_init (n + &1) (\i. i)))` THEN
  ASM_CASES_TAC `n = &2` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    REWRITE_TAC[INT_ARITH `&2 - &1 = &1`] THEN
    ASM_SIMP_TAC[COCYCLE_ELEMENT_NERVE_LIST; INT_POS] THEN
    REWRITE_TAC[LIST_INIT_ONE; INT_ADD_LID; GSYM LIST_INIT_ONE_ID] THEN
    UNDISCH_TAC
     `reduce_modulo m (head_cocycle m (&2) c (list_init (&2) (\i. i))) =
      v` THEN
    REWRITE_TAC[INT_ARITH `&1 + &1 = &2`] THEN
      DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SIMPLICIAL_UNIT_ABSM; CYCLIC_TOWER_ONE;
      NERVE_GROUP_PARTS; abelian_group_of; group_simplicial_set;
      base_point; nerve_simplex; list_mapi; list_mapi_from;
      list_filter_map; FILTER; REVERSE; LIST_INIT_ONE] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    ONCE_REWRITE_TAC[fundamental_simplex] THEN
    REWRITE_TAC[INT_LE_REFL] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[REVERSE; APPEND; FILTER] THEN
    REWRITE_TAC[INT_ARITH `&1 - &1 - &0 = &0`];
    ALL_TAC] THEN
  ASM_SIMP_TAC[cocycle_element; INT_LE_REFL] THEN
  ONCE_REWRITE_TAC[cocycle_simplex] THEN
  ASM_SIMP_TAC[INT_LT_REFL; INT_ARITH `&2 <= n /\ ~(n = &2)
    ==> ~(n - &1 < &1) /\ ~(n - &1 = &1)`; INT_SUB_ADD] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ASM_REWRITE_TAC[SIMPLICIAL_UNIT_ABSM] THEN
  MP_TAC(SPEC `m:int` CYCLIC_TOWER) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `n - &2` o last o CONJUNCTS) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[INT_ARITH `n - &2 + &1 = n - &1`] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]));;

(* the unit of the classifying group is an abstract member of W *)
let CLASSIFYING_UNIT_MEMBER = prove
 (`!g q. valid_abelian_simplicial_group (Sab g) /\ &0 <= q
         ==> abstract_member (classifying_simplicial_set g) q
               (simplicial_unit
                  (abelian_group_of (classifying_group (Sab g))) q)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `g:simplicial_group` VALID_CLASSIFYING_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC SIMPLICIAL_UNIT_MEMBER THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[valid_abelian_simplicial_group; SAB_ABELIAN_GROUP_OF]);;

(* Lemma "The recursion of Psi"(c), for n >= 2 and d >= 1, from (a) for
   n - 1: the last case of cocycle_simplex for d > n; for d = n the
   unit (e_(n-1); e_(n-1)) = e_n if v = 0 and the non-degenerate cone
   (phi; e_(n-1)) = fundamental_simplex n v otherwise; for d < n units *)
let COCYCLE_ELEMENT_CONE_STEP = prove
 (`!grp m n d c.
     &0 <= m /\ &2 <= n /\
     (!i. &1 <= i /\ i < n ==> grp i = cyclic_tower m i) /\ &1 <= d /\
     (!d c. &0 <= d
            ==> abstract_member
                  (group_simplicial_set (cyclic_tower m (n - &1))) d
                  (cocycle_element grp m (n - &1) d c))
     ==> cocycle_element grp m n d c =
         gbar_cone (cyclic_tower m (n - &1)) (d - &1)
           (cocycle_element grp m (n - &1) (d - &1)
             (head_cocycle m d c))
           (cocycle_element grp m n (d - &1) c)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `m:int` CYCLIC_TOWER) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n - &1`) THEN
  REWRITE_TAC[INT_SUB_ADD] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`m:int`; `n - &1`] CYCLIC_TOWER_STEP) THEN
  REWRITE_TAC[INT_SUB_ADD] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN
   `valid_abelian_simplicial_group (Sab (cyclic_tower m (n - &1))) /\
    valid_abelian_simplicial_group (Sab (cyclic_tower m n))`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[INT_ARITH `&2 <= n ==> &1 <= n - &1 /\ &1 <= n`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `valid_simplicial_group (cyclic_tower m (n - &1)) /\
    valid_simplicial_group (cyclic_tower m n)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[valid_abelian_simplicial_group]; ALL_TAC] THEN
  ASM_CASES_TAC `n:int < d` THENL
   [(* d > n: the last case of cocycle_simplex *)
    ASM_SIMP_TAC[cocycle_element; INT_LT_IMP_LE;
      INT_ARITH `n < d ==> n - &1 <= d - &1 /\ n <= d - &1`] THEN
    GEN_REWRITE_TAC LAND_CONV [cocycle_simplex] THEN
    ASM_SIMP_TAC[INT_ARITH `&2 <= n /\ n < d
      ==> ~(n < &1 \/ d < n) /\ ~(n = d)`;
      INT_ARITH `&2 <= n ==> ~(n = &1)`] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    ASM_SIMP_TAC[INT_ARITH `&2 <= n ==> &1 <= n - &1 /\ n - &1 < n`;
      gbar_cone];
    ALL_TAC] THEN
  ASM_CASES_TAC `d:int = n` THENL
   [ALL_TAC;
    (* d < n: units *)
    ASM_SIMP_TAC[cocycle_element; INT_ARITH
      `~(n < d) /\ ~(d = n) ==> ~(n <= d) /\ ~(n - &1 <= d - &1) /\
                                ~(n <= d - &1)`] THEN
    MP_TAC(SPECL [`cyclic_tower m (n - &1)`; `d - &1`;
      `simplicial_unit (cyclic_tower m (n - &1)) (d - &1)`;
      `simplicial_unit (cyclic_tower m (n - &1)) (d - &1)`;
      `simplicial_unit (cyclic_tower m n) (d - &1)`;
      `simplicial_unit (cyclic_tower m n) (d - &1)`]
      CLASSIFYING_PRODUCT_CONE) THEN
    ASM_REWRITE_TAC[INT_SUB_ADD] THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[SIMPLICIAL_UNIT_MEMBER;
        INT_ARITH `&1 <= d ==> &0 <= d - &1`] THEN
      ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[CLASSIFYING_UNIT_MEMBER; INT_ARITH `&1 <= d
        ==> &0 <= d - &1`];
      SIMP_TAC[]]] THEN
  (* d = n *)
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  ASM_SIMP_TAC[COCYCLE_ELEMENT_DIAGONAL] THEN
  ASM_REWRITE_TAC[cocycle_element; INT_LE_REFL;
    INT_ARITH `~(n <= n - &1)`] THEN
  ONCE_REWRITE_TAC[cocycle_simplex] THEN
  ASM_SIMP_TAC[INT_LT_REFL; INT_ARITH `&2 <= n
    ==> ~(n < &1) /\ ~(n = &1)`] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ABBREV_TAC `v = reduce_modulo m (c (list_init (n + &1) (\i. i)))` THEN
  ASM_CASES_TAC `v = &0` THEN ASM_REWRITE_TAC[] THENL
   [(* v = 0: (e_(n-1); e_(n-1)) = e_n *)
    MP_TAC(SPECL [`cyclic_tower m (n - &1)`; `n - &1`;
      `simplicial_unit (cyclic_tower m (n - &1)) (n - &1)`;
      `simplicial_unit (cyclic_tower m (n - &1)) (n - &1)`;
      `simplicial_unit (cyclic_tower m n) (n - &1)`;
      `simplicial_unit (cyclic_tower m n) (n - &1)`]
      CLASSIFYING_PRODUCT_CONE) THEN
    ASM_REWRITE_TAC[INT_SUB_ADD] THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[SIMPLICIAL_UNIT_MEMBER;
        INT_ARITH `&2 <= n ==> &0 <= n - &1`] THEN
      ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[CLASSIFYING_UNIT_MEMBER; INT_ARITH `&2 <= n
        ==> &0 <= n - &1`];
      ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    REWRITE_TAC[SIMPLICIAL_UNIT_ABSM] THEN
    UNDISCH_TAC `cyclic_tower m n =
      abelian_group_of (classifying_group (Sab (cyclic_tower m
        (n - &1))))`
    THEN DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* v <> 0: the cone (phi; e_(n-1)) is not degenerate *)
  UNDISCH_TAC `cyclic_tower m n =
    abelian_group_of (classifying_group (Sab (cyclic_tower m
      (n - &1))))`
  THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  MP_TAC(SPECL [`cyclic_tower m (n - &1)`; `n - &1`;
    `Absm (Dgop []) (fundamental_simplex (n - &1) v)`;
    `simplicial_unit (cyclic_tower m n) (n - &1)`] GBAR_CONE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[INT_ARITH `&2 <= n ==> &0 <= n - &1`] THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPECL [`n - &1`; `head_cocycle m
       n c`]) THEN
      ASM_SIMP_TAC[COCYCLE_ELEMENT_DIAGONAL;
        INT_ARITH `&2 <= n ==> &0 <= n - &1`];
      FIRST_ASSUM((fun th -> REWRITE_TAC[SYM th]) o check (fun th ->
        rand(concl th) =
        `classifying_simplicial_set (cyclic_tower m (n - &1))`)) THEN
      ASM_SIMP_TAC[SIMPLICIAL_UNIT_MEMBER;
        INT_ARITH `&2 <= n ==> &0 <= n - &1`]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[SIMPLICIAL_UNIT_ABSM; injectivity "abstract_simplex";
      injectivity "degeneracy"; absm_degeneracy; degeneracy_indices;
      MEM] THEN
    DISCH_THEN(MP_TAC o AP_TERM `list_length:int list->int` o CONJUNCT1)
    THEN
    ASM_SIMP_TAC[LIST_LENGTH_LIST_INIT;
      INT_ARITH `&2 <= n ==> &0 <= n - &1`] THEN
    REWRITE_TAC[list_length; LENGTH] THEN ASM_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  (* fundamental_simplex n v = Gbar (phi :: [e_(n-2); ...; e_0]) *)
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [fundamental_simplex] THEN
  ASM_SIMP_TAC[INT_ARITH `&2 <= n ==> ~(n <= &1)`] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[injectivity "abstract_simplex"; injectivity "simplex";
    CONS_11] THEN
  SUBGOAL_THEN
   `simplicial_unit (cyclic_tower m n) (n - &1) =
    degenerate_base_point
      (classifying_simplicial_set (cyclic_tower m (n - &1))) (n - &1)`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[SIMPLICIAL_UNIT_ABSM; degenerate_base_point] THEN
    MP_TAC(SPEC `cyclic_tower m (n - &1)` CLASSIFYING_SET_SMST) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[base_point];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GBAR_LIST_BASE_POINT; INT_ARITH
    `&2 <= n ==> &0 <= n - &1`] THEN
  MATCH_MP_TAC LIST_INIT_EQ THEN X_GEN_TAC `k:int` THEN STRIP_TAC THEN
  REWRITE_TAC[SIMPLICIAL_UNIT_ABSM] THEN
  REWRITE_TAC[INT_ARITH `n - &1 - &1 - k = n - &2 - k`;
    injectivity "abstract_simplex"] THEN
  ASM_CASES_TAC `n = &2` THEN ASM_REWRITE_TAC[] THENL
   [REWRITE_TAC[INT_ARITH `&2 - &1 = &1`; CYCLIC_TOWER_ONE;
      NERVE_GROUP_PARTS; abelian_group_of; group_simplicial_set;
      base_point] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[base_point];
    MP_TAC(SPEC `m:int` CYCLIC_TOWER) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `n - &2` o last o CONJUNCTS) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[INT_ARITH `n - &2 + &1 = n - &1`] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th])]);;

(* Psi^n_d(c) is an abstract member of K^n; Psi^1 is the simplex of the
   nerve of the values on the edges [j; j + 1]; for n >= 2 it is the
   unit in dimension 0 and the cone of Psi^(n-1)_(d-1)(h_d c) and
   Psi^n_(d-1)(c) above; and cocycle_head is the first of these two *)
let COCYCLE_ELEMENT_RECURSION = prove
 (`!grp m n d c.
     &0 <= m /\ &1 <= n /\
     (!i. &1 <= i /\ i < n ==> grp i = cyclic_tower m i) /\ &0 <= d
     ==> abstract_member (group_simplicial_set (cyclic_tower m n)) d
           (cocycle_element grp m n d c) /\
         cocycle_element grp m (&1) d c =
         nerve_simplex (list_init d (\j. reduce_modulo m (c
           [j; j + &1])))
         /\
         (&2 <= n
          ==> cocycle_element grp m n (&0) c =
              simplicial_unit (cyclic_tower m n) (&0) /\
              (&1 <= d
               ==> cocycle_element grp m n d c =
                   gbar_cone (cyclic_tower m (n - &1)) (d - &1)
                     (cocycle_element grp m (n - &1) (d - &1)
                        (head_cocycle m d c))
                     (cocycle_element grp m n (d - &1) c))) /\
         (&2 <= n /\ n <= d
          ==> cocycle_head grp m n d c =
              cocycle_element grp m (n - &1) (d - &1)
                (head_cocycle m d c))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `m:int` CYCLIC_TOWER) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  (* (a), by induction on n = k + 1 and then on d *)
  SUBGOAL_THEN
   `!k gr. (!i. &1 <= i /\ i < &k + &1 ==> gr i = cyclic_tower m i)
           ==> !e. &0 <= e
                   ==> !b. abstract_member
                             (group_simplicial_set
                                (cyclic_tower m (&k + &1))) e
                             (cocycle_element gr m (&k + &1) e b)`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN X_GEN_TAC `gr:int->simplicial_group` THEN
    DISCH_TAC THENL
     [(* n = 1: Lemma "Lists of the nerve"(a) *)
      X_GEN_TAC `e:int` THEN DISCH_TAC THEN X_GEN_TAC `b:int list->int`
      THEN REWRITE_TAC[INT_ADD_LID; CYCLIC_TOWER_ONE] THEN
      MP_TAC(SPECL [`gr:int->simplicial_group`; `m:int`; `e:int`;
        `b:int list->int`] COCYCLE_ELEMENT_NERVE_LIST) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[NERVE_LISTS_SIMPLICES];
      ALL_TAC] THEN
    (* n = k + 2: the cones are members, by induction on d *)
    FIRST_X_ASSUM(MP_TAC o SPEC `gr:int->simplicial_group`) THEN
    ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN ASM_ARITH_TAC;
      DISCH_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM INT_OF_NUM_SUC]) THEN
    REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN
    FIRST_ASSUM(MP_TAC o SPEC `&k + &1` o check (fun th ->
      try fst(dest_var(fst(dest_forall(concl th)))) = "i" &&
          can (find_term ((=) `Gbar []`)) (concl th)
      with Failure _ -> false)) THEN
    REWRITE_TAC[INT_ARITH `&1 <= &k + &1`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `valid_simplicial_group (cyclic_tower m (&k + &1))`
    ASSUME_TAC THENL
     [ASM_MESON_TAC[valid_abelian_simplicial_group;
        INT_ARITH `&1 <= &k + &1`];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM INT_FORALL_POS] THEN
    MATCH_MP_TAC num_INDUCTION THEN CONJ_TAC THENL
     [GEN_TAC THEN
      REWRITE_TAC[cocycle_element;
        INT_ARITH `~((&k + &1) + &1 <= &0)`] THEN
      ASM_REWRITE_TAC[] THEN
      SIMP_TAC[CYCLIC_TOWER_STEP; INT_ARITH `&1 <= &k + &1`] THEN
      MATCH_MP_TAC CLASSIFYING_UNIT_MEMBER THEN
      ASM_MESON_TAC[INT_LE_REFL; INT_ARITH `&1 <= &k + &1`];
      ALL_TAC] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      X_GEN_TAC `b:int list->int` THEN
    MP_TAC(SPECL [`gr:int->simplicial_group`; `m:int`; `(&k + &1) + &1`;
      `&(SUC j)`; `b:int list->int`] COCYCLE_ELEMENT_CONE_STEP) THEN
    REWRITE_TAC[GSYM INT_OF_NUM_SUC;
      INT_ARITH `((&k + &1) + &1) - &1 = &k + &1`;
      INT_ARITH `(&j + &1) - &1 = &j`] THEN
    ASM_REWRITE_TAC[INT_ARITH `&2 <= (&k + &1) + &1`;
      INT_ARITH `&1 <= &j + &1`] THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(SPECL [`cyclic_tower m (&k + &1)`; `&j`;
      `cocycle_element gr m (&k + &1) (&j) (head_cocycle m
        (&j + &1) b)`;
      `cocycle_element gr m ((&k + &1) + &1) (&j) b`] GBAR_CONE) THEN
    ASM_SIMP_TAC[INT_POS] THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[SYM th]) o check (fun th ->
      lhand(concl th) = `group_simplicial_set (cyclic_tower m
        ((&k + &1) + &1))`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n gr d c.
      &1 <= n /\ (!i. &1 <= i /\ i < n ==> gr i = cyclic_tower m i) /\
      &0 <= d
      ==> abstract_member (group_simplicial_set (cyclic_tower m n)) d
            (cocycle_element gr m n d c)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`num_of_int (n' - &1)`;
      `gr:int->simplicial_group`]) THEN
    ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_SUB_ADD;
      INT_ARITH `&1 <= n ==> &0 <= n - &1`];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[COCYCLE_ELEMENT_NERVE_LIST];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [(* (c) *)
    DISCH_TAC THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[cocycle_element] THEN
      ASM_SIMP_TAC[INT_ARITH `&2 <= n ==> ~(n <= &0)`];
      DISCH_TAC THEN MATCH_MP_TAC COCYCLE_ELEMENT_CONE_STEP THEN
      ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_ARITH_TAC];
    ALL_TAC] THEN
  (* (d) *)
  STRIP_TAC THEN REWRITE_TAC[cocycle_head] THEN
  COND_CASES_TAC THENL
   [FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
    ASM_SIMP_TAC[COCYCLE_ELEMENT_DIAGONAL] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    ASM_SIMP_TAC[INT_ARITH `&2 <= n ==> &1 <= n - &1 /\ n - &1 < n`];
    ASM_SIMP_TAC[cocycle_element; INT_ARITH
      `n <= d /\ ~(n = d) ==> n - &1 <= d - &1`]]);;

(* ------------------------------------------------------------------------- *)
(* Theorem COCYCLE_ELEMENT.                                                  *)
(* ------------------------------------------------------------------------- *)

(* the helpers of Theorem COCYCLE_ELEMENT: one for n = 1 and one for each
   part of the step n - 1 -> n (n >= 2), each by induction on d *)

(* the cocycle condition on the triangle [i - 1; i; i + 1] of Delta^d,
   for a 1-cocycle *)
let SIMPLEX_COCYCLE_TRIANGLE = prove
 (`!m d c i.
     simplex_cocycle m (&1) d c /\ &1 <= i /\ i + &1 <= d
     ==> (c [i; i + &1] - c [i - &1; i + &1] + c [i - &1; i] == &0)
         (mod m)`,
  REWRITE_TAC[simplex_cocycle] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `[i - &1; i; i + &1]`) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[face_vertices; list_length; LENGTH; ALL; PAIRWISE] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `{k | &0 <= k /\ k <= &1 + &1} = {&0, &1, &1 + &1}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  SIMP_TAC[ISUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
    NOT_IN_EMPTY] THEN
  REWRITE_TAC[list_filteri; list_filteri_from] THEN
  CONV_TAC INT_REDUCE_CONV THEN
  SUBGOAL_THEN `sign_power (&2) = &1` SUBST1_TAC THENL
   [MP_TAC(SPEC `&1` SIGN_POWER_SUC) THEN
    REWRITE_TAC[SIGN_POWER_VALUES] THEN CONV_TAC INT_REDUCE_CONV THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SIGN_POWER_VALUES] THEN
  MATCH_MP_TAC(INTEGER_RULE
   `x = y ==> (x == &0) (mod m) ==> (y == &0) (mod m)`) THEN
  INT_ARITH_TAC);;

(* Theorem COCYCLE_ELEMENT, the case n = 1, with the lists l_c of
   Lemma "The recursion of Psi"(b): (a) to (d) *)
let COCYCLE_ELEMENT_NERVE = prove
 (`!grp m d c c'.
     &0 <= m /\ &0 <= d
     ==> (cochain_congruent m (&1) d c c'
          ==> cocycle_element grp m (&1) d c =
              cocycle_element grp m (&1) d c') /\
         cocycle_element grp m (&1) d (\V. c V + c' V) =
         simplicial_product (cyclic_tower m (&1)) d
           (cocycle_element grp m (&1) d c)
           (cocycle_element grp m (&1) d c') /\
         cocycle_element grp m (&1) d (\V. &0) =
         simplicial_unit (cyclic_tower m (&1)) d /\
         (!j. &0 <= j /\ j <= d
              ==> degenerate_once j (cocycle_element grp m (&1) d c) =
                  cocycle_element grp m (&1) (d + &1)
                    (degeneracy_pull j c)) /\
         (simplex_cocycle m (&1) d c /\ &1 <= d
          ==> !i. &0 <= i /\ i <= d
                  ==> abstract_face
                        (group_simplicial_set (cyclic_tower m (&1))) i d
                        (cocycle_element grp m (&1) d c) =
                      cocycle_element grp m (&1) (d - &1)
                        (face_pull i c))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (* Psi^1 is nerve_simplex of the list l_c in L_d *)
  SUBGOAL_THEN
   `!e (b:int list->int).
      &0 <= e
      ==> cocycle_element grp m (&1) e b =
          nerve_simplex
            (list_init e (\j. reduce_modulo m (b [j; j + &1]))) /\
          cyclic_lists m e
            (list_init e (\j. reduce_modulo m (b [j; j + &1])))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[COCYCLE_ELEMENT_NERVE_LIST];
    ALL_TAC] THEN
  MP_TAC(SPEC `m:int` CYCLIC_TOWER) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(SPEC `m:int` NERVE_LISTS_SIMPLICES) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `valid_simplicial_group (cyclic_tower m (&1))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[valid_abelian_simplicial_group; INT_LE_REFL];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [(* (a) the lists are equal *)
    DISCH_TAC THEN ASM_SIMP_TAC[] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC LIST_INIT_EQ THEN X_GEN_TAC `j:int` THEN STRIP_TAC THEN
    BETA_TAC THEN
    MATCH_MP_TAC REDUCE_MODULO_CONGRUENT THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `cochain_congruent m (&1) d c c'` THEN
    REWRITE_TAC[cochain_congruent] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[face_vertices; list_length; LENGTH; ALL; PAIRWISE] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;
    (* (b) the product of nerve simplices, and l_(c+c') = l_c + l_c' *)
    ASM_SIMP_TAC[] THEN
    REWRITE_TAC[CYCLIC_TOWER_ONE; NERVE_GROUP_PARTS; abelian_group_of;
      simplicial_product] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (find_term ((=) `nerve_list`)) (concl th) &&
      not (can (find_term ((=) `nerve_simplex`)) (lhand(snd(strip_forall
        (concl th))))))) THEN
    DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN AP_TERM_TAC THEN
    REWRITE_TAC[LIST_EQ_INT] THEN
    ASM_SIMP_TAC[CYCLIC_SUM_LENGTH; LIST_LENGTH_LIST_INIT] THEN
    X_GEN_TAC `p:int` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[CYCLIC_SUM_NTH; LIST_LENGTH_LIST_INIT;
      LIST_NTH_LIST_INIT; REDUCE_MODULO_PROPERTIES];
    (* the unit: l_0 is the list of zeros, the list of the unit *)
    ASM_SIMP_TAC[REDUCE_MODULO_PROPERTIES] THEN
    TRANS_TAC EQ_TRANS
     `nerve_simplex
        (nerve_list d (simplicial_unit (cyclic_tower m (&1)) d))` THEN
    CONJ_TAC THENL
     [AP_TERM_TAC THEN
      REWRITE_TAC[SIMPLICIAL_UNIT_ABSM; GSYM degenerate_base_point] THEN
      ASM_SIMP_TAC[NERVE_LIST_BASE_POINT];
      MP_TAC(MATCH_MP NERVE_LISTS_SIMPLICES (ASSUME `&0 <= m`)) THEN
      DISCH_THEN(MP_TAC o SPECL [`d:int`;
        `simplicial_unit (cyclic_tower m (&1)) d`] o CONJUNCT2) THEN
      REWRITE_TAC[GSYM CYCLIC_TOWER_ONE] THEN
      ASM_SIMP_TAC[SIMPLICIAL_UNIT_MEMBER]];
    (* (c) S_j l_c = l_(sigma_j^* c) *)
    X_GEN_TAC `j:int` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[INT_ARITH `&0 <= d ==> &0 <= d + &1`] THEN
    MP_TAC(SPECL [`m:int`; `d:int`;
      `list_init d (\j. reduce_modulo m (c [j; j + &1]))`]
      NERVE_LISTS_DEGENERACIES) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM(MP (SPEC `j:int`
      (CONJUNCT1 th)) (CONJ (ASSUME `&0 <= j`) (ASSUME
        `j <= d`)))]) THEN
    AP_TERM_TAC THEN REWRITE_TAC[LIST_EQ_INT] THEN
    MP_TAC(SPECL [`list_init d (\j. reduce_modulo m (c [j; j + &1]))`;
      `j:int`] NERVE_DEGENERACY_EL) THEN
    ASM_SIMP_TAC[LIST_LENGTH_LIST_INIT;
      INT_ARITH `&0 <= d ==> &0 <= d + &1`] THEN
    STRIP_TAC THEN X_GEN_TAC `p:int` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[INT_ARITH `p < d + &1 ==> p <= d`; LIST_NTH_LIST_INIT;
      INT_ARITH `&0 <= d ==> &0 <= d + &1`] THEN
    REWRITE_TAC[degeneracy_pull; MEM; MAP] THEN
    ASM_CASES_TAC `p:int < j` THEN ASM_REWRITE_TAC[] THENL
     [SUBGOAL_THEN `p < d /\ ~(j + &1 = p) /\ ~(j + &1 = p + &1) /\
                    ~(p > j) /\ ~(p + &1 > j)` STRIP_ASSUME_TAC THENL
       [ASM_ARITH_TAC; ASM_SIMP_TAC[LIST_NTH_LIST_INIT]];
      ALL_TAC] THEN
    ASM_CASES_TAC `p:int = j` THEN ASM_REWRITE_TAC[] THENL
     [ASM_SIMP_TAC[REDUCE_MODULO_PROPERTIES]; ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= p - &1 /\ p - &1 < d /\ ~(j = p) /\
                  ~(j = p + &1) /\ p > j /\ p + &1 > j` STRIP_ASSUME_TAC
    THENL [ASM_ARITH_TAC; ASM_SIMP_TAC[LIST_NTH_LIST_INIT]] THEN
    REWRITE_TAC[INT_ARITH `p - &1 + &1 = p /\ (p + &1) - &1 = p`];
    (* (d) D_i l_c = l_(delta_i^* c), with the cocycle condition *)
    STRIP_TAC THEN X_GEN_TAC `i:int` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[INT_ARITH `&1 <= d ==> &0 <= d - &1`] THEN
    MP_TAC(SPEC `m:int` VALID_NERVE_GROUP) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN
    DISCH_THEN(MP_TAC o SPECL [`d:int`;
      `list_init d (\j. reduce_modulo m (c [j; j + &1]))`;
        `i:int`]) THEN
    ASM_SIMP_TAC[GSYM CYCLIC_TOWER_ONE] THEN DISCH_THEN SUBST1_TAC THEN
    AP_TERM_TAC THEN REWRITE_TAC[LIST_EQ_INT] THEN
    MP_TAC(SPECL [`m:int`; `i:int`; `d:int`;
      `list_init d (\j. reduce_modulo m (c [j; j + &1]))`]
      NERVE_FACE_EL) THEN
    ASM_SIMP_TAC[LIST_LENGTH_LIST_INIT; INT_ARITH `&1 <= d ==> &0 <= d`;
      INT_ARITH `&1 <= d ==> &0 <= d - &1`] THEN
    STRIP_TAC THEN X_GEN_TAC `p:int` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[LIST_NTH_LIST_INIT] THEN
    REWRITE_TAC[face_pull; MAP] THEN
    ASM_CASES_TAC `p < i - &1` THEN ASM_REWRITE_TAC[] THENL
     [SUBGOAL_THEN `p < d /\ ~(p >= i) /\ ~(p + &1 >= i)`
      STRIP_ASSUME_TAC THENL
       [ASM_ARITH_TAC; ASM_SIMP_TAC[LIST_NTH_LIST_INIT]];
      ALL_TAC] THEN
    ASM_CASES_TAC `p = i - &1` THEN ASM_REWRITE_TAC[] THENL
     [UNDISCH_TAC `p = i - &1` THEN
      DISCH_THEN(SUBST_ALL_TAC o MATCH_MP
        (INT_ARITH `p = i - &1 ==> i = p + &1`)) THEN
      REWRITE_TAC[INT_ARITH `(p + &1) - &1 = p`] THEN
      SUBGOAL_THEN `p < d /\ p + &1 < d /\ &0 <= p + &1 /\
                    ~(p >= p + &1) /\ p + &1 >= p + &1`
      STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[LIST_NTH_LIST_INIT] THEN
      ASM_SIMP_TAC[REDUCE_MODULO_PROPERTIES] THEN
      MATCH_MP_TAC REDUCE_MODULO_CONGRUENT THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL [`m:int`; `d:int`; `c:int list->int`; `p + &1`]
        SIMPLEX_COCYCLE_TRIANGLE) THEN
      ASM_REWRITE_TAC[INT_ARITH `(p + &1) - &1 = p`] THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      INTEGER_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= p + &1 /\ p + &1 < d /\ p >= i /\ p + &1 >= i`
    STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ASM_SIMP_TAC[LIST_NTH_LIST_INIT]]]);;

(* the facts of Lemmas "The tower" and "The recursion of Psi" that the
   step n - 1 -> n (n >= 2) of Theorem COCYCLE_ELEMENT uses: the groups
   are valid, K^n is the reduced classifying set of Gamma_(n-1), the
   simplices Psi are abstract members, and Psi^n_d is a unit for d = 0
   and a cone for d >= 1 *)
let COCYCLE_ELEMENT_STEP_FACTS = prove
 (`!grp m n.
     &0 <= m /\ &2 <= n /\
     (!i. &1 <= i /\ i < n ==> grp i = cyclic_tower m i)
     ==> valid_abelian_simplicial_group (Sab (cyclic_tower m (n - &1)))
       /\
         valid_simplicial_group (cyclic_tower m (n - &1)) /\
         valid_simplicial_group (cyclic_tower m n) /\
         group_simplicial_set (cyclic_tower m n) =
         classifying_simplicial_set (cyclic_tower m (n - &1)) /\
         valid_simplicial_set
           (classifying_simplicial_set (cyclic_tower m (n - &1))) /\
         reduced_simplicial_set
           (classifying_simplicial_set (cyclic_tower m (n - &1))) /\
         (!d c. &0 <= d
                ==> abstract_member
                      (group_simplicial_set (cyclic_tower m (n - &1))) d
                      (cocycle_element grp m (n - &1) d c)) /\
         (!d c. &0 <= d
                ==> abstract_member
                      (classifying_simplicial_set
                         (cyclic_tower m (n - &1))) d
                      (cocycle_element grp m n d c)) /\
         (!c. cocycle_element grp m n (&0) c =
              simplicial_unit (cyclic_tower m n) (&0)) /\
         (!d c. &1 <= d
                ==> cocycle_element grp m n d c =
                    gbar_cone (cyclic_tower m (n - &1)) (d - &1)
                      (cocycle_element grp m (n - &1) (d - &1)
                         (head_cocycle m d c))
                      (cocycle_element grp m n (d - &1) c))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `m:int` CYCLIC_TOWER) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n - &1`) THEN
    REWRITE_TAC[INT_SUB_ADD] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN
   `valid_abelian_simplicial_group (Sab (cyclic_tower m (n - &1))) /\
    valid_abelian_simplicial_group (Sab (cyclic_tower m n)) /\
    reduced_simplicial_set (group_simplicial_set (cyclic_tower m n))`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[INT_ARITH `&2 <= n ==> &1 <= n - &1 /\ &1 <= n`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `valid_simplicial_group (cyclic_tower m (n - &1)) /\
    valid_simplicial_group (cyclic_tower m n)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[valid_abelian_simplicial_group]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n' d c. &1 <= n' /\ n' <= n /\ &0 <= d
             ==> abstract_member
                   (group_simplicial_set (cyclic_tower m n')) d
                   (cocycle_element grp m n' d c)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`grp:int->simplicial_group`; `m:int`; `n':int`;
      `d:int`; `c:int list->int`] COCYCLE_ELEMENT_RECURSION) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`grp:int->simplicial_group`; `m:int`; `n:int`]
    COCYCLE_ELEMENT_RECURSION) THEN
  ASM_SIMP_TAC[INT_ARITH `&2 <= n ==> &1 <= n`] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM((fun th -> REWRITE_TAC[SYM th]) o check (fun th ->
    lhand(concl th) = `group_simplicial_set (cyclic_tower m n)`)) THEN
  ASM_SIMP_TAC[VALID_SIMPLICIAL_GROUP_LAWS; INT_LE_REFL;
    INT_ARITH `&2 <= n ==> &1 <= n - &1 /\ n - &1 <= n`] THEN
  ASM_MESON_TAC[INT_LE_REFL; INT_ARITH `&1 <= d ==> &0 <= d`]);;

(* Theorem COCYCLE_ELEMENT(e): tau^u (a; b) = a, with Lemma "The
   recursion of Psi"(c) *)
let COCYCLE_ELEMENT_TWIST = prove
 (`!grp m n d c.
     &0 <= m /\ &2 <= n /\
     (!i. &1 <= i /\ i < n ==> grp i = cyclic_tower m i) /\ &1 <= d
     ==> twist (universal_twisting (cyclic_tower m (n - &1))
                  (group_simplicial_set (cyclic_tower m n))) d
           (cocycle_element grp m n d c) =
         cocycle_element grp m (n - &1) (d - &1) (head_cocycle m d c)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`grp:int->simplicial_group`; `m:int`; `n:int`]
    COCYCLE_ELEMENT_STEP_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(SPECL [`cyclic_tower m (n - &1)`; `d - &1`;
    `cocycle_element grp m (n - &1) (d - &1) (head_cocycle m d c)`;
    `cocycle_element grp m n (d - &1) c`] GBAR_CONE) THEN
  ASM_SIMP_TAC[INT_ARITH `&1 <= d ==> &0 <= d - &1`; INT_SUB_ADD]);;

(* Theorem COCYCLE_ELEMENT(a) for n >= 2, from (a) for n - 1: by
   induction on d *)
let COCYCLE_ELEMENT_STEP_CONGRUENT = prove
 (`!grp m n.
     &0 <= m /\ &2 <= n /\
     (!i. &1 <= i /\ i < n ==> grp i = cyclic_tower m i) /\
     (!d c c'. &0 <= d /\ cochain_congruent m (n - &1) d c c'
               ==> cocycle_element grp m (n - &1) d c =
                   cocycle_element grp m (n - &1) d c')
     ==> !d c c'. &0 <= d /\ cochain_congruent m n d c c'
                  ==> cocycle_element grp m n d c =
                      cocycle_element grp m n d c'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`grp:int->simplicial_group`; `m:int`; `n:int`]
    COCYCLE_ELEMENT_STEP_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  REWRITE_TAC[GSYM INT_FORALL_POS] THEN
  MATCH_MP_TAC num_INDUCTION THEN CONJ_TAC THENL
   [(* d = 0: units *)
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN
  ASM_SIMP_TAC[INT_ARITH `&1 <= &k + &1`] THEN
  REWRITE_TAC[INT_ARITH `(&k + &1) - &1 = &k`] THEN
  MATCH_MP_TAC(MESON[]
   `a = a' /\ b = b' ==> gbar_cone g q a b = gbar_cone g q a' b'`) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM INT_OF_NUM_SUC]) THEN
  CONJ_TAC THENL
   [(* h_d c == h_d c' on Delta^(d-1) *)
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      can (find_term ((=) `n - &1`)) (concl th) &&
      can (find_term ((=) `cochain_congruent`)) (concl th))) THEN
    REWRITE_TAC[INT_POS] THEN
    MP_TAC(SPECL [`m:int`; `n:int`; `&k + &1`; `c:int list->int`;
      `c':int list->int`] HEAD_COCYCLE_VALUE) THEN
    ASM_REWRITE_TAC[INT_ARITH `&1 <= &k + &1`;
      INT_ARITH `(&k + &1) - &1 = &k`] THEN
    MESON_TAC[];
    (* c == c' on Delta^(d-1) *)
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MP_TAC(SPECL [`m:int`; `n:int`; `&k + &1`; `c:int list->int`;
      `c':int list->int`] PULLBACK_CONGRUENT) THEN
    ASM_REWRITE_TAC[INT_ARITH `(&k + &1) - &1 = &k`] THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[]]]);;

(* Theorem COCYCLE_ELEMENT(b) for n >= 2, from (a) for n - 1 and n and
   (b) for n - 1: by induction on d; Psi^n_d(0) is its own square *)
let COCYCLE_ELEMENT_STEP_PRODUCT = prove
 (`!grp m n.
     &0 <= m /\ &2 <= n /\
     (!i. &1 <= i /\ i < n ==> grp i = cyclic_tower m i) /\
     (!d c c'. &0 <= d /\ cochain_congruent m (n - &1) d c c'
               ==> cocycle_element grp m (n - &1) d c =
                   cocycle_element grp m (n - &1) d c') /\
     (!d c c'. &0 <= d /\ cochain_congruent m n d c c'
               ==> cocycle_element grp m n d c =
                   cocycle_element grp m n d c') /\
     (!d c c'. &0 <= d
               ==> cocycle_element grp m (n - &1) d (\V. c V + c' V) =
                   simplicial_product (cyclic_tower m (n - &1)) d
                     (cocycle_element grp m (n - &1) d c)
                     (cocycle_element grp m (n - &1) d c'))
     ==> !d c c'. &0 <= d
                  ==> cocycle_element grp m n d (\V. c V + c' V) =
                      simplicial_product (cyclic_tower m n) d
                        (cocycle_element grp m n d c)
                        (cocycle_element grp m n d c') /\
                      cocycle_element grp m n d (\V. &0) =
                      simplicial_unit (cyclic_tower m n) d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`grp:int->simplicial_group`; `m:int`; `n:int`]
    COCYCLE_ELEMENT_STEP_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* the product, by induction on d *)
  SUBGOAL_THEN
   `!k c c'. cocycle_element grp m n (&k) (\V. c V + c' V) =
             simplicial_product (cyclic_tower m n) (&k)
               (cocycle_element grp m n (&k) c)
               (cocycle_element grp m n (&k) c')`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [(* d = 0: e_0 * e_0 = e_0 *)
      ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL [`cyclic_tower m n`; `&0`;
        `simplicial_unit (cyclic_tower m n) (&0)`]
        SIMPLICIAL_GROUP_UNIT_INVERSE) THEN
      ASM_SIMP_TAC[SIMPLICIAL_UNIT_MEMBER; INT_LE_REFL];
      ALL_TAC] THEN
    REPEAT GEN_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN
    ASM_SIMP_TAC[INT_ARITH `&1 <= &k + &1`] THEN
    REWRITE_TAC[INT_ARITH `(&k + &1) - &1 = &k`] THEN
    (* the product of two cones is the cone of the products *)
    MP_TAC(SPECL [`cyclic_tower m (n - &1)`; `&k`;
      `cocycle_element grp m (n - &1) (&k) (head_cocycle m
        (&k + &1) c)`;
      `cocycle_element grp m (n - &1) (&k)
         (head_cocycle m (&k + &1) c')`;
      `cocycle_element grp m n (&k) c`;
      `cocycle_element grp m n (&k) c'`] CLASSIFYING_PRODUCT_CONE) THEN
    ASM_SIMP_TAC[INT_POS] THEN
    MP_TAC(SPECL [`m:int`; `n - &1`] CYCLIC_TOWER_STEP) THEN
    ASM_SIMP_TAC[INT_SUB_ADD; INT_ARITH `&2 <= n ==> &1 <= n - &1`] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[SYM th]) THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    MATCH_MP_TAC(MESON[]
     `a = a' /\ b = b' ==> gbar_cone g q a b = gbar_cone g q
       a' b'`) THEN
    ASM_REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS
     `cocycle_element grp m (n - &1) (&k)
        (\s. head_cocycle m (&k + &1) c s +
             head_cocycle m (&k + &1) c' s)` THEN
    CONJ_TAC THENL
     [(* h_d (c + c') == h_d c + h_d c', and (a) for n - 1 *)
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        can (find_term ((=) `n - &1`)) (concl th) &&
        can (find_term ((=) `cochain_congruent`)) (concl th))) THEN
      REWRITE_TAC[INT_POS] THEN
      MP_TAC(SPECL [`m:int`; `n:int`; `&k + &1`; `c:int list->int`;
        `c':int list->int`] HEAD_COCYCLE_VALUE) THEN
      ASM_REWRITE_TAC[INT_ARITH `&1 <= &k + &1`;
        INT_ARITH `(&k + &1) - &1 = &k`] THEN
      MESON_TAC[];
      ASM_SIMP_TAC[INT_POS] THEN REWRITE_TAC[ETA_AX]];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` SUBST1_TAC o
    REWRITE_RULE[GSYM INT_OF_NUM_EXISTS]) THEN
  ASM_REWRITE_TAC[] THEN
  (* Psi^n_d(0) is its own square, so it is the unit *)
  MP_TAC(SPECL [`cyclic_tower m n`; `&k`;
    `cocycle_element grp m n (&k) (\V. &0)`]
    SIMPLICIAL_GROUP_UNIT_INVERSE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[INT_POS]; ALL_TAC] THEN
  DISCH_THEN(MATCH_MP_TAC o last o CONJUNCTS) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`k:num`; `\V:int list. &0`;
    `\V:int list. &0`]) THEN
  REWRITE_TAC[INT_ADD_LID; ETA_AX] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC);;

(* Theorem COCYCLE_ELEMENT(c) for n >= 2, from (a) for n - 1 and n,
   Psi^(n-1)(0) = e and (c) for n - 1: by induction on d *)
let COCYCLE_ELEMENT_STEP_DEGENERACY = prove
 (`!grp m n.
     &0 <= m /\ &2 <= n /\
     (!i. &1 <= i /\ i < n ==> grp i = cyclic_tower m i) /\
     (!d c c'. &0 <= d /\ cochain_congruent m (n - &1) d c c'
               ==> cocycle_element grp m (n - &1) d c =
                   cocycle_element grp m (n - &1) d c') /\
     (!d c c'. &0 <= d /\ cochain_congruent m n d c c'
               ==> cocycle_element grp m n d c =
                   cocycle_element grp m n d c') /\
     (!d. &0 <= d
          ==> cocycle_element grp m (n - &1) d (\V. &0) =
              simplicial_unit (cyclic_tower m (n - &1)) d) /\
     (!d c j. &0 <= d /\ &0 <= j /\ j <= d
              ==> degenerate_once j
                    (cocycle_element grp m (n - &1) d c) =
                  cocycle_element grp m (n - &1) (d + &1)
                    (degeneracy_pull j c))
     ==> !d c j. &0 <= d /\ &0 <= j /\ j <= d
                 ==> degenerate_once j (cocycle_element grp m n d c) =
                     cocycle_element grp m n (d + &1)
                       (degeneracy_pull j c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`grp:int->simplicial_group`; `m:int`; `n:int`]
    COCYCLE_ELEMENT_STEP_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!k c j. &0 <= j /\ j <= &k
            ==> degenerate_once j (cocycle_element grp m n (&k) c) =
                cocycle_element grp m n (&k + &1) (degeneracy_pull j c)`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [(* d = 0: s_0 e_0 = e_1 = Psi^n_1, because 1 < n *)
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `j = &0` SUBST_ALL_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      ASM_REWRITE_TAC[INT_ADD_LID] THEN
      REWRITE_TAC[cocycle_element] THEN
      ASM_SIMP_TAC[INT_ARITH `&2 <= n ==> ~(n <= &1)`] THEN
      MP_TAC(SPECL [`cyclic_tower m n`; `&0`;
        `simplicial_unit (cyclic_tower m n) (&0)`; `&0`]
        DEGENERATE_ONCE_UNIT) THEN
      ASM_SIMP_TAC[SIMPLICIAL_UNIT_MEMBER; INT_LE_REFL; INT_ADD_LID];
      ALL_TAC] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM INT_OF_NUM_SUC]) THEN
    REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN
    (* Psi^n_(d+1)(sigma_j^* c) is a cone *)
    SUBGOAL_THEN
     `cocycle_element grp m n ((&k + &1) + &1) (degeneracy_pull j c) =
      gbar_cone (cyclic_tower m (n - &1)) (&k + &1)
        (cocycle_element grp m (n - &1) (&k + &1)
           (head_cocycle m ((&k + &1) + &1) (degeneracy_pull j c)))
        (cocycle_element grp m n (&k + &1) (degeneracy_pull j c))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[INT_ARITH `&1 <= (&k + &1) + &1`;
        INT_ARITH `((&k + &1) + &1) - &1 = &k + &1`];
      ALL_TAC] THEN
    MP_TAC(SPECL [`m:int`; `n:int`; `&k + &1`; `c:int list->int`]
      HEAD_COCYCLE_PULLBACKS) THEN
    ASM_REWRITE_TAC[INT_ARITH `&1 <= &k + &1`;
      INT_ARITH `(&k + &1) - &1 = &k`] THEN
    STRIP_TAC THEN
    ASM_CASES_TAC `j = &k + &1` THENL
     [(* j = d: (e_d; Psi^n_d(c)) = s_d Psi^n_d(c) *)
      FIRST_X_ASSUM SUBST_ALL_TAC THEN
      SUBGOAL_THEN
       `cocycle_element grp m (n - &1) (&k + &1)
          (head_cocycle m ((&k + &1) + &1)
             (degeneracy_pull (&k + &1) c)) =
        simplicial_unit (cyclic_tower m (n - &1)) (&k + &1)`
      SUBST1_TAC THENL
       [TRANS_TAC EQ_TRANS
         `cocycle_element grp m (n - &1) (&k + &1) (\s. &0)` THEN
        CONJ_TAC THENL
         [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
            can (find_term ((=) `n - &1`)) (concl th) &&
            can (find_term ((=) `cochain_congruent`)) (concl th))) THEN
          ASM_REWRITE_TAC[INT_ARITH `&0 <= &k + &1`];
          ASM_SIMP_TAC[INT_ARITH `&0 <= &k + &1`]];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `cocycle_element grp m n (&k + &1) (degeneracy_pull
         (&k + &1) c) =
        cocycle_element grp m n (&k + &1) c`
      SUBST1_TAC THENL
       [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
          not (can (find_term ((=) `n - &1`)) (concl th)) &&
          can (find_term ((=) `cochain_congruent`)) (concl th))) THEN
        REWRITE_TAC[INT_ARITH `&0 <= &k + &1`; cochain_congruent] THEN
        X_GEN_TAC `V:int list` THEN DISCH_TAC THEN
        MP_TAC(SPECL [`c:int list->int`; `&k + &1`; `n:int`;
          `V:int list`] PULLBACK_TOP) THEN
        ASM_SIMP_TAC[INTEGER_RULE `!a m:int. (a == a) (mod m)`];
        ALL_TAC] THEN
      MP_TAC(SPECL [`cyclic_tower m (n - &1)`; `&k + &1`;
        `simplicial_unit (cyclic_tower m (n - &1)) (&k + &1)`;
        `cocycle_element grp m n (&k + &1) c`] GBAR_CONE) THEN
      ASM_SIMP_TAC[SIMPLICIAL_UNIT_MEMBER; INT_ARITH `&0 <= &k + &1`];
      ALL_TAC] THEN
    (* j <= d - 1: s_j (a; b) = (s_j a; s_j b) *)
    SUBGOAL_THEN
     `cocycle_element grp m n (&k + &1) c =
      gbar_cone (cyclic_tower m (n - &1)) (&k)
        (cocycle_element grp m (n - &1) (&k)
           (head_cocycle m (&k + &1) c))
        (cocycle_element grp m n (&k) c)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[INT_ARITH `&1 <= &k + &1`;
        INT_ARITH `(&k + &1) - &1 = &k`];
      ALL_TAC] THEN
    MP_TAC(SPECL [`cyclic_tower m (n - &1)`; `&k`;
      `cocycle_element grp m (n - &1) (&k) (head_cocycle m
        (&k + &1) c)`;
      `cocycle_element grp m n (&k) c`] GBAR_CONE) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[INT_POS]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `j:int` o el 6 o CONJUNCTS) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC(MESON[]
     `a = a' /\ b = b' ==> gbar_cone g q a b = gbar_cone g q
       a' b'`) THEN
    CONJ_TAC THENL
     [(* s_j a = Psi^(n-1)(sigma_j^* h_d c) = Psi^(n-1)(h_(d+1)
         sigma_j^* c) *)
      TRANS_TAC EQ_TRANS
       `cocycle_element grp m (n - &1) (&k + &1)
          (degeneracy_pull j (head_cocycle m (&k + &1) c))` THEN
      CONJ_TAC THENL
       [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
          let t = concl th in
          can (find_term ((=) `degenerate_once`)) t &&
          can (find_term ((=) `n - &1`)) t && is_forall t)) THEN
        ASM_REWRITE_TAC[INT_POS] THEN ASM_ARITH_TAC;
        CONV_TAC SYM_CONV THEN
        FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
          can (find_term ((=) `n - &1`)) (concl th) &&
          can (find_term ((=) `cochain_congruent`)) (concl th))) THEN
        REWRITE_TAC[INT_ARITH `&0 <= &k + &1`] THEN
        FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
          let t = concl th in
          is_forall t &&
          can (find_term ((=) `degeneracy_pull`)) t &&
          can (find_term ((=) `cochain_congruent`)) t &&
          not (can (find_term ((=) `cocycle_element`)) t))) THEN
        ASM_ARITH_TAC];
      (* s_j b, the induction hypothesis *)
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `&0 <= d` THEN REWRITE_TAC[GSYM INT_OF_NUM_EXISTS] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` SUBST_ALL_TAC) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* Theorem COCYCLE_ELEMENT(d) for n >= 2, from (a) for n - 1 and n, (b)
   for n - 1, (d) for n - 1 and (e): by induction on d *)
let COCYCLE_ELEMENT_STEP_FACE = prove
 (`!grp m n.
     &0 <= m /\ &2 <= n /\
     (!i. &1 <= i /\ i < n ==> grp i = cyclic_tower m i) /\
     (!d c c'. &0 <= d /\ cochain_congruent m (n - &1) d c c'
               ==> cocycle_element grp m (n - &1) d c =
                   cocycle_element grp m (n - &1) d c') /\
     (!d c c'. &0 <= d /\ cochain_congruent m n d c c'
               ==> cocycle_element grp m n d c =
                   cocycle_element grp m n d c') /\
     (!d c c'. &0 <= d
               ==> cocycle_element grp m (n - &1) d (\V. c V + c' V) =
                   simplicial_product (cyclic_tower m (n - &1)) d
                     (cocycle_element grp m (n - &1) d c)
                     (cocycle_element grp m (n - &1) d c')) /\
     (!d c. simplex_cocycle m (n - &1) d c /\ &1 <= d
            ==> !i. &0 <= i /\ i <= d
                    ==> abstract_face
                          (group_simplicial_set
                             (cyclic_tower m (n - &1))) i d
                          (cocycle_element grp m (n - &1) d c) =
                        cocycle_element grp m (n - &1) (d - &1)
                          (face_pull i c))
     ==> !d c. simplex_cocycle m n d c /\ &1 <= d
               ==> !i. &0 <= i /\ i <= d
                       ==> abstract_face
                             (group_simplicial_set
                               (cyclic_tower m n)) i d
                             (cocycle_element grp m n d c) =
                           cocycle_element grp m n (d - &1)
                             (face_pull i c)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> match CONJUNCTS th with
    [h1; h2; h3; h4; h5; h6; h7] ->
      MAP_EVERY ASSUME_TAC [h1; h2; h3] THEN LABEL_TAC "an1" h4 THEN
      LABEL_TAC "an" h5 THEN LABEL_TAC "pr1" h6 THEN LABEL_TAC "fn1" h7
  | _ -> failwith "COCYCLE_ELEMENT_STEP_FACE") THEN
  MP_TAC(SPECL [`grp:int->simplicial_group`; `m:int`; `n:int`]
    COCYCLE_ELEMENT_STEP_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  (* i = d: d_d (a; b) = b, and delta_d^* c = c on Delta^(d-1) *)
  SUBGOAL_THEN
   `!d c. &1 <= d
          ==> abstract_face
                (classifying_simplicial_set (cyclic_tower m
                  (n - &1))) d d
                (cocycle_element grp m n d c) =
              cocycle_element grp m n (d - &1) (face_pull d c)`
  (LABEL_TAC "top") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `cocycle_element grp m n d c =
      gbar_cone (cyclic_tower m (n - &1)) (d - &1)
        (cocycle_element grp m (n - &1) (d - &1) (head_cocycle m d c))
        (cocycle_element grp m n (d - &1) c)`
    SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(SPECL [`cyclic_tower m (n - &1)`; `d - &1`;
      `cocycle_element grp m (n - &1) (d - &1) (head_cocycle m d c)`;
      `cocycle_element grp m n (d - &1) c`] GBAR_CONE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[INT_ARITH `&1 <= d ==> &0 <= d - &1`]; ALL_TAC] THEN
    REWRITE_TAC[INT_SUB_ADD] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN
    USE_THEN "an" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[INT_ARITH `&1 <= d ==> &0 <= d - &1`;
      cochain_congruent]
    THEN X_GEN_TAC `V:int list` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`c:int list->int`; `d:int`; `n:int`; `V:int list`]
      PULLBACK_TOP) THEN
    ASM_SIMP_TAC[INTEGER_RULE `!a m:int. (a == a) (mod m)`];
    ALL_TAC] THEN
  (* the faces, by induction on d = k + 1 *)
  SUBGOAL_THEN
   `!k c i. simplex_cocycle m n (&k + &1) c /\ &0 <= i /\ i <= &k + &1
            ==> abstract_face
                  (classifying_simplicial_set (cyclic_tower m
                    (n - &1))) i
                  (&k + &1) (cocycle_element grp m n (&k + &1) c) =
                cocycle_element grp m n (&k) (face_pull i c)`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_CASES_TAC `i = &0 + &1` THENL
       [FIRST_X_ASSUM SUBST_ALL_TAC THEN
        USE_THEN "top" (fun th -> REWRITE_TAC[MATCH_MP th
          (INT_ARITH `&1 <= &0 + &1`)]) THEN
        REWRITE_TAC[INT_ARITH `(&0 + &1) - &1 = &0`];
        ALL_TAC] THEN
      (* d = 1, i = 0: K^n is reduced, so both are the base point *)
      SUBGOAL_THEN
       `!a b. abstract_member
                (classifying_simplicial_set (cyclic_tower m (n - &1)))
                (&0) a /\
              abstract_member
                (classifying_simplicial_set (cyclic_tower m (n - &1)))
                (&0) b
              ==> a = b`
      MATCH_MP_TAC THENL
       [MP_TAC(SPEC `classifying_simplicial_set (cyclic_tower
         m (n - &1))`
          REDUCED_SIMPLICIAL_SET) THEN
        ASM_REWRITE_TAC[] THEN MESON_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[INT_LE_REFL] THEN
      MP_TAC(SPECL [`classifying_simplicial_set (cyclic_tower m
        (n - &1))`;
        `&0 + &1`; `cocycle_element grp m n (&0 + &1) c`; `i:int`]
        ABSTRACT_FACE_MEMBER) THEN
      REWRITE_TAC[INT_ARITH `(&0 + &1) - &1 = &0`] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[INT_ARITH `&0 <= &0 + &1 /\ &1 <= &0 + &1`];
      ALL_TAC] THEN
    POP_ASSUM(LABEL_TAC "ih") THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM INT_OF_NUM_SUC]) THEN
    REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN
    ASM_CASES_TAC `i = (&k + &1) + &1` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      USE_THEN "top" (fun th -> REWRITE_TAC[MATCH_MP th
        (INT_ARITH `&1 <= (&k + &1) + &1`)]) THEN
      REWRITE_TAC[INT_ARITH `((&k + &1) + &1) - &1 = &k + &1`];
      ALL_TAC] THEN
    (* d >= 2 and i <= d - 1: the two cones *)
    SUBGOAL_THEN
     `cocycle_element grp m n ((&k + &1) + &1) c =
      gbar_cone (cyclic_tower m (n - &1)) (&k + &1)
        (cocycle_element grp m (n - &1) (&k + &1)
           (head_cocycle m ((&k + &1) + &1) c))
        (cocycle_element grp m n (&k + &1) c) /\
      cocycle_element grp m n (&k + &1) (face_pull i c) =
      gbar_cone (cyclic_tower m (n - &1)) (&k)
        (cocycle_element grp m (n - &1) (&k)
           (head_cocycle m (&k + &1) (face_pull i c)))
        (cocycle_element grp m n (&k) (face_pull i c))`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [ASM_SIMP_TAC[INT_ARITH `&1 <= (&k + &1) + &1 /\ &1 <= &k + &1`;
        INT_ARITH `((&k + &1) + &1) - &1 = &k + &1`;
        INT_ARITH `(&k + &1) - &1 = &k`];
      ALL_TAC] THEN
    (* h_d c and c are cocycles on Delta^(d-1) *)
    MP_TAC(SPECL [`m:int`; `n:int`; `(&k + &1) + &1`; `c:int list->int`]
      HEAD_COCYCLE_COCYCLE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[INT_ARITH `&1 <= (&k + &1) + &1`]; ALL_TAC] THEN
    REWRITE_TAC[INT_ARITH `((&k + &1) + &1) - &1 = &k + &1`] THEN
    DISCH_TAC THEN
    MP_TAC(SPECL [`m:int`; `n:int`; `(&k + &1) + &1`; `c:int list->int`]
      PULLBACK_COCYCLES) THEN
    ASM_REWRITE_TAC[INT_ARITH `((&k + &1) + &1) - &1 = &k + &1`] THEN
    ANTS_TAC THENL
      [ASM_ARITH_TAC; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
    MP_TAC(SPECL [`m:int`; `n:int`; `(&k + &1) + &1`; `c:int list->int`]
      HEAD_COCYCLE_PULLBACKS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[INT_ARITH `&1 <= (&k + &1) + &1`]; ALL_TAC] THEN
    REWRITE_TAC[INT_ARITH `&2 <= (&k + &1) + &1`;
      INT_ARITH `((&k + &1) + &1) - &1 = &k + &1`;
      INT_ARITH `((&k + &1) + &1) - &2 = &k`] THEN
    DISCH_THEN(fun th -> LABEL_TAC "hc" (CONJUNCT1 th) THEN
      LABEL_TAC "hd" (CONJUNCT1 (CONJUNCT2 th))) THEN
    MP_TAC(SPECL [`cyclic_tower m (n - &1)`; `&k + &1`;
      `cocycle_element grp m (n - &1) (&k + &1)
         (head_cocycle m ((&k + &1) + &1) c)`;
      `cocycle_element grp m n (&k + &1) c`] GBAR_CONE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[INT_ARITH `&0 <= &k + &1`]; ALL_TAC] THEN
    REWRITE_TAC[INT_ARITH `(&k + &1) - &1 = &k`] THEN
    DISCH_THEN(fun th -> let ths = CONJUNCTS th in
      LABEL_TAC "fc" (el 3 ths) THEN LABEL_TAC "fl" (el 4 ths)) THEN
    ASM_CASES_TAC `i = &k + &1` THENL
     [(* i = d - 1: d_(d-1) (a; b) = (tau b * d_(d-1) a; d_(d-1) b) *)
      FIRST_X_ASSUM SUBST_ALL_TAC THEN
      USE_THEN "fl" (fun th -> REWRITE_TAC[MATCH_MP th
        (INT_ARITH `&1 <= &k + &1`)]) THEN
      MATCH_MP_TAC(MESON[]
       `a = a' /\ b = b' ==> gbar_cone g q a b = gbar_cone g q a' b'`)
      THEN CONJ_TAC THENL
       [ALL_TAC;
        USE_THEN "ih" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        INT_ARITH_TAC] THEN
      MP_TAC(SPECL [`grp:int->simplicial_group`; `m:int`; `n:int`;
        `&k + &1`; `c:int list->int`] COCYCLE_ELEMENT_TWIST) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[INT_ARITH `&1 <= &k + &1`]; ALL_TAC] THEN
      ASM_REWRITE_TAC[INT_ARITH `(&k + &1) - &1 = &k`] THEN
      DISCH_THEN SUBST1_TAC THEN
      USE_THEN "fn1" (MP_TAC o SPECL [`&k + &1`;
        `head_cocycle m ((&k + &1) + &1) c`]) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[INT_ARITH `&1 <= &k + &1`]; ALL_TAC] THEN
      REWRITE_TAC[INT_ARITH `(&k + &1) - &1 = &k`] THEN
      DISCH_THEN(MP_TAC o SPEC `&k + &1`) THEN
      ANTS_TAC THENL [INT_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
      TRANS_TAC EQ_TRANS
       `cocycle_element grp m (n - &1) (&k)
          (\s. head_cocycle m (&k + &1) c s +
               face_pull (&k + &1)
                 (head_cocycle m ((&k + &1) + &1) c) s)` THEN
      CONJ_TAC THENL
       [USE_THEN "pr1" (fun th -> REWRITE_TAC[GSYM(MATCH_MP th
          (SPEC `k:num` INT_POS))]);
        CONV_TAC SYM_CONV THEN USE_THEN "an1" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[INT_POS] THEN REMOVE_THEN "hd" ACCEPT_TAC];
      ALL_TAC] THEN
    (* i <= d - 2: d_i (a; b) = (d_i a; d_i b) *)
    USE_THEN "fc" (MP_TAC o SPEC `i:int`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC(MESON[]
     `a = a' /\ b = b' ==> gbar_cone g q a b = gbar_cone g q a' b'`)
    THEN CONJ_TAC THENL
     [ALL_TAC;
      USE_THEN "ih" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_ARITH_TAC] THEN
    USE_THEN "fn1" (MP_TAC o SPECL [`&k + &1`;
      `head_cocycle m ((&k + &1) + &1) c`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[INT_ARITH `&1 <= &k + &1`]; ALL_TAC] THEN
    REWRITE_TAC[INT_ARITH `(&k + &1) - &1 = &k`] THEN
    DISCH_THEN(MP_TAC o SPEC `i:int`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    CONV_TAC SYM_CONV THEN USE_THEN "an1" MATCH_MP_TAC THEN
    REWRITE_TAC[INT_POS] THEN USE_THEN "hc" MATCH_MP_TAC THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?k. d = &k + &1` (X_CHOOSE_THEN `k:num` SUBST_ALL_TAC)
  THENL
   [EXISTS_TAC `num_of_int (d - &1)` THEN
    ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_ARITH `&1 <= d
      ==> &0 <= d - &1`]
    THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[INT_ARITH `(&k + &1) - &1 = &k`] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* Psi^n_d depends only on the class of the cochain, is additive, is
   compatible with the degeneracies, for a cocycle with the faces, and
   the universal twisting of Gamma_(n-1) takes it to Psi^(n-1)_(d-1) of
   the head cochain *)
let COCYCLE_ELEMENT = prove
 (`!grp m n d c c'.
     &0 <= m /\ &1 <= n /\
     (!i. &1 <= i /\ i < n ==> grp i = cyclic_tower m i) /\ &0 <= d
     ==> (cochain_congruent m n d c c'
          ==> cocycle_element grp m n d c = cocycle_element
            grp m n d c')
         /\
         cocycle_element grp m n d (\V. c V + c' V) =
         simplicial_product (cyclic_tower m n) d
           (cocycle_element grp m n d c) (cocycle_element grp m n d c')
         /\
         cocycle_element grp m n d (\V. &0) =
         simplicial_unit (cyclic_tower m n) d /\
         (!j. &0 <= j /\ j <= d
              ==> degenerate_once j (cocycle_element grp m n d c) =
                  cocycle_element grp m n (d + &1)
                    (degeneracy_pull j c))
         /\
         (simplex_cocycle m n d c /\ &1 <= d
          ==> !i. &0 <= i /\ i <= d
                  ==> abstract_face
                        (group_simplicial_set (cyclic_tower m n)) i d
                        (cocycle_element grp m n d c) =
                      cocycle_element grp m n (d - &1) (face_pull i c))
         /\
         (&2 <= n /\ &1 <= d
          ==> twist (universal_twisting (cyclic_tower m (n - &1))
                       (group_simplicial_set (cyclic_tower m n))) d
                (cocycle_element grp m n d c) =
              cocycle_element grp m (n - &1) (d - &1)
                (head_cocycle m d c))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (* the induction on n = k + 1, for every function agreeing below n *)
  SUBGOAL_THEN
   `!k grp.
      (!i. &1 <= i /\ i < &k + &1 ==> grp i = cyclic_tower m i)
      ==> (!d c c'. &0 <= d /\ cochain_congruent m (&k + &1) d c c'
                    ==> cocycle_element grp m (&k + &1) d c =
                        cocycle_element grp m (&k + &1) d c') /\
          (!d c c'. &0 <= d
                    ==> cocycle_element grp m (&k + &1) d
                          (\V. c V + c' V) =
                        simplicial_product (cyclic_tower m (&k + &1)) d
                          (cocycle_element grp m (&k + &1) d c)
                          (cocycle_element grp m (&k + &1) d c')) /\
          (!d. &0 <= d
               ==> cocycle_element grp m (&k + &1) d (\V. &0) =
                   simplicial_unit (cyclic_tower m (&k + &1)) d) /\
          (!d c j. &0 <= d /\ &0 <= j /\ j <= d
                   ==> degenerate_once j
                         (cocycle_element grp m (&k + &1) d c) =
                       cocycle_element grp m (&k + &1) (d + &1)
                         (degeneracy_pull j c)) /\
          (!d c. simplex_cocycle m (&k + &1) d c /\ &1 <= d
                 ==> !i. &0 <= i /\ i <= d
                         ==> abstract_face
                               (group_simplicial_set
                                  (cyclic_tower m (&k + &1))) i d
                               (cocycle_element grp m (&k + &1) d c) =
                             cocycle_element grp m (&k + &1) (d - &1)
                               (face_pull i c))`
  MP_TAC THENL
   [ALL_TAC;
    DISCH_THEN(MP_TAC o SPECL [`num_of_int (n - &1)`;
      `grp:int->simplicial_group`]) THEN
    ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_ARITH `&1 <= n
      ==> &0 <= n - &1`;
      INT_SUB_ADD] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[COCYCLE_ELEMENT_TWIST] THEN
    ASM_MESON_TAC[]] THEN
  INDUCT_TAC THEN X_GEN_TAC `gr:int->simplicial_group` THEN
  DISCH_TAC THENL
   [(* n = 1 *)
    REWRITE_TAC[INT_ADD_LID] THEN REPEAT STRIP_TAC THEN
    ASM_MESON_TAC[COCYCLE_ELEMENT_NERVE;
      INT_ARITH `&1 <= d ==> &0 <= d`];
    ALL_TAC] THEN
  (* n = k + 2: the induction hypothesis for n - 1 = k + 1, and the four
     steps in order *)
  FIRST_X_ASSUM(MP_TAC o SPEC `gr:int->simplicial_group`) THEN
  ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM INT_OF_NUM_SUC]) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN
  ABBREV_TAC `n' = (&k + &1) + &1` THEN
  SUBGOAL_THEN `&k + &1 = n' - &1 /\ &2 <= n'` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "n'" THEN INT_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`gr:int->simplicial_group`; `m:int`; `n':int`]
    COCYCLE_ELEMENT_STEP_CONGRUENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`gr:int->simplicial_group`; `m:int`; `n':int`]
    COCYCLE_ELEMENT_STEP_PRODUCT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    ASSUME_TAC(MESON[th]
     `!d. &0 <= d
          ==> cocycle_element gr m n' d (\V. &0) =
              simplicial_unit (cyclic_tower m n') d`)) THEN
  MP_TAC(SPECL [`gr:int->simplicial_group`; `m:int`; `n':int`]
    COCYCLE_ELEMENT_STEP_DEGENERACY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`gr:int->simplicial_group`; `m:int`; `n':int`]
    COCYCLE_ELEMENT_STEP_FACE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
