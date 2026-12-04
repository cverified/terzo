(* ========================================================================= *)
(* Monotone maps as lists, their action on the abstract simplices of a      *)
(* valid simplicial set, and the product of two simplicial sets (blueprint, *)
(* section "M5", subsections "Monotone maps as lists" to "The product of    *)
(* two simplicial sets").                                                    *)
(* ========================================================================= *)

needs "proof/finite.ml";;
needs "port/cartesian_products.ml";;

(* ------------------------------------------------------------------------- *)
(* Definition "Monotone maps".                                               *)
(* ------------------------------------------------------------------------- *)

(* mu is a monotone map [|mu| - 1] -> [n]: a nonempty list of integers in
   [0, n] that never decreases *)
let monotone_list = new_definition
  `monotone_list n (mu:int list) <=>
     ~(mu = []) /\ ALL (\v. &0 <= v /\ v <= n) mu /\
     (!i. SUC i < LENGTH mu ==> EL i mu <= EL (SUC i) mu)`;;

(* the face map delta_i : [n - 1] -> [n], which misses i *)
let face_monotone = new_definition
  `face_monotone n i = list_init n (\k. if k < i then k else k + &1)`;;

(* mu repeats at the position t: mu t = mu (t + 1) *)
let repeats_at = new_definition
  `repeats_at (mu:int list) t <=>
     SUC t < LENGTH mu /\ EL t mu = EL (SUC t) mu`;;

(* every element of [0, n] is a value of mu *)
let surjective_onto = new_definition
  `surjective_onto n (mu:int list) <=>
     !v. &0 <= v /\ v <= n ==> MEM v mu`;;

(* the values of mu above v lowered by one *)
let lower_monotone = new_definition
  `lower_monotone v (mu:int list) =
     MAP (\x. if x > v then x - &1 else x) mu`;;

(* the surjection pi_K : [n] -> [n - |K|] of a degeneracy operator, with
   pi_K t = t - #{j in K | j < t} *)
let degeneracy_surjection =
  new_recursive_definition degeneracy_RECURSION
  `degeneracy_surjection n (Dgop k) =
     list_init (n + &1) (\t. t - list_length (FILTER (\j. j < t) k))`;;

(* the largest value in [0, n] that mu misses *)
let largest_missed = new_definition
  `largest_missed n (mu:int list) =
     @v. &0 <= v /\ v <= n /\ ~MEM v mu /\
         !w. v < w /\ w <= n ==> MEM w mu`;;

(* the degeneracy and the non-degenerate part of an abstract simplex *)
let absm_degeneracy = new_recursive_definition simplex_RECURSION
  `absm_degeneracy (Absm d x) = d`;;

let absm_simplex = new_recursive_definition simplex_RECURSION
  `absm_simplex (Absm d x) = x`;;

(* ------------------------------------------------------------------------- *)
(* Lemma "Monotone lists".                                                   *)
(* ------------------------------------------------------------------------- *)

(* list_init with a numeral length is list_init_num *)
let LIST_INIT_OF_NUM = prove
 (`!N (f:int->A). list_init (&N) f = list_init_num N f`,
  REWRITE_TAC[list_init; INT_ARITH `~(&N:int < &0)`;
    NUM_OF_INT_OF_NUM]);;

(* list_nth at a numeral is EL *)
let LIST_NTH_OF_NUM = prove
 (`!(l:A list) k. list_nth l (&k) = EL k l`,
  REWRITE_TAC[list_nth; NUM_OF_INT_OF_NUM]);;

(* the length and the elements of list_init, with numeral positions *)
let LIST_INIT_EL = prove
 (`!m (f:int->A).
     &0 <= m
     ==> LENGTH (list_init m f) = num_of_int m /\
         !k. k < num_of_int m ==> EL k (list_init m f) = f (&k)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_EXISTS] THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[LIST_INIT_OF_NUM; NUM_OF_INT_OF_NUM;
    LENGTH_LIST_INIT_NUM; EL_LIST_INIT_NUM]);;

(* two lists are equal when they have the same length and the same
   elements, with the positions in :int *)
let LIST_EQ_INT = prove
 (`!l1 l2:A list.
     l1 = l2 <=>
     list_length l1 = list_length l2 /\
     !i. &0 <= i /\ i < list_length l1
       ==> list_nth l1 i = list_nth l2 i`,
  REPEAT GEN_TAC THEN EQ_TAC THEN SIMP_TAC[] THEN
  REWRITE_TAC[list_length; INT_OF_NUM_EQ] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[LIST_EQ] THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `&k:int`) THEN
  ASM_REWRITE_TAC[LIST_NTH_OF_NUM; INT_POS; INT_OF_NUM_LT]);;

(* list_init depends only on the values of f on [0, m - 1] *)
let LIST_INIT_EQ = prove
 (`!m (f:int->A) g.
     (!k. &0 <= k /\ k < m ==> f k = g k)
     ==> list_init m f = list_init m g`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `m:int < &0` THENL
   [ASM_REWRITE_TAC[list_init]; ALL_TAC] THEN
  REWRITE_TAC[LIST_EQ_INT] THEN
  FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE[INT_NOT_LT]) THEN
  ASM_SIMP_TAC[LIST_INIT_PROPERTIES]);;

(* the length and the elements of a composite, with the positions in
   :int *)
let COMPOSE_MONOTONE_INT = prove
 (`!mu nu.
     list_length (compose_monotone mu nu) = list_length nu /\
     !i. &0 <= i /\ i < list_length nu
         ==> list_nth (compose_monotone mu nu) i =
             list_nth mu (list_nth nu i)`,
  REWRITE_TAC[compose_monotone; list_length; LENGTH_MAP] THEN
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP INT_OF_NUM_OF_INT) THEN
  DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_OF_NUM_LT]) THEN
  ASM_SIMP_TAC[LIST_NTH_OF_NUM; EL_MAP]);;

(* the length and the elements of a composite *)
let COMPOSE_MONOTONE_EL = prove
 (`!mu nu.
     LENGTH (compose_monotone mu nu) = LENGTH nu /\
     !i. i < LENGTH nu
         ==> EL i (compose_monotone mu nu) = list_nth mu (EL i nu)`,
  SIMP_TAC[compose_monotone; LENGTH_MAP; EL_MAP]);;

(* a composite of two list_init *)
let COMPOSE_LIST_INIT = prove
 (`!n m f g.
     &0 <= m /\ (!k. &0 <= k /\ k < m ==> &0 <= g k /\ g k < n)
     ==> compose_monotone (list_init n f) (list_init m g) =
         list_init m (\k. f (g k))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LIST_EQ_INT] THEN
  ASM_SIMP_TAC[COMPOSE_MONOTONE_INT; LIST_INIT_PROPERTIES]);;

(* list_init by its first element *)
let LIST_INIT_CONS = prove
 (`!m (f:int->A).
     &0 <= m
     ==> list_init (m + &1) f = CONS (f (&0)) (list_init m (\k. f
       (k + &1)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_EXISTS] THEN
  STRIP_TAC THEN
  ASM_REWRITE_TAC[INT_OF_NUM_ADD; LIST_INIT_OF_NUM; GSYM ADD1;
    LIST_INIT_NUM_CONS]);;

(* MAP on list_init *)
let MAP_LIST_INIT = prove
 (`!m (f:int->A) (g:A->B). MAP g (list_init m f) = list_init m
   (\k. g (f k))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[list_init] THEN COND_CASES_TAC THEN
  REWRITE_TAC[MAP] THEN SPEC_TAC(`num_of_int m`,`k:num`) THEN
  INDUCT_TAC THEN ASM_REWRITE_TAC[list_init_num; MAP; MAP_APPEND]);;

(* a list is the list_init of its elements *)
let LIST_INIT_LIST_NTH = prove
 (`!l:A list. list_init (list_length l) (\k. list_nth l k) = l`,
  GEN_TAC THEN REWRITE_TAC[LIST_EQ_INT] THEN
  SIMP_TAC[LIST_INIT_PROPERTIES; list_length; INT_POS]);;

(* list_nth on MAP *)
let LIST_NTH_MAP = prove
 (`!(f:A->B) l i.
     &0 <= i /\ i < list_length l
     ==> list_nth (MAP f l) i = f (list_nth l i)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_EXISTS] THEN
  REWRITE_TAC[IMP_CONJ; LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
  SIMP_TAC[LIST_NTH_OF_NUM; list_length; INT_OF_NUM_LT; EL_MAP]);;

(* list_nth on CONS *)
let LIST_NTH_CONS = prove
 (`!(h:A) t i.
     list_nth (CONS h t) (&0) = h /\
     (&0 <= i ==> list_nth (CONS h t) (i + &1) = list_nth t i)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LIST_NTH_OF_NUM; EL; HD] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_EXISTS] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[INT_OF_NUM_SUC; LIST_NTH_OF_NUM; EL; TL]);;

(* the length of MAP *)
let LIST_LENGTH_MAP = prove
 (`!(f:A->B) l. list_length (MAP f l) = list_length l`,
  REWRITE_TAC[list_length; LENGTH_MAP]);;

(* monotone_list with the positions in :num *)
let MONOTONE_LIST_EL = prove
 (`!n mu. monotone_list n mu <=>
          ~(mu = []) /\
          (!i. i < LENGTH mu ==> &0 <= EL i mu /\ EL i mu <= n) /\
          (!i j. i <= j /\ j < LENGTH mu ==> EL i mu <= EL j mu)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[monotone_list; GSYM ALL_EL] THEN
  EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [ALL_TAC;
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_ARITH_TAC] THEN
  SUBGOAL_THEN `!d i. i + d < LENGTH (mu:int list)
                      ==> EL i mu <= EL (i + d) mu` ASSUME_TAC THENL
   [INDUCT_TAC THEN REWRITE_TAC[ADD_CLAUSES; INT_LE_REFL] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC INT_LE_TRANS THEN
    EXISTS_TAC `EL (i + d) (mu:int list)` THEN
    CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`j - i:num`; `i:num`]) THEN
    ASM_SIMP_TAC[ARITH_RULE `(i:num) <= j ==> i + j - i = j`] THEN
    ASM_ARITH_TAC]);;

(* (a) composites of monotone lists are monotone *)
let MONOTONE_LIST_COMPOSE = prove
 (`!n mu nu. monotone_list n mu /\
             monotone_list (list_length mu - &1) nu
             ==> monotone_list n (compose_monotone mu nu)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[MONOTONE_LIST_EL; COMPOSE_MONOTONE_EL; list_length;
    GSYM LENGTH_EQ_NIL] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!i. i < LENGTH (nu:int list)
        ==> &(num_of_int (EL i nu)) = EL i nu /\
            num_of_int (EL i nu) < LENGTH (mu:int list)`
    ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MP_TAC(ASSUME `!i. i < LENGTH (nu:int list)
                       ==> &0 <= EL i nu /\
                           EL i nu <= &(LENGTH (mu:int
                             list)) - &1`) THEN
    DISCH_THEN(MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_SIMP_TAC[INT_OF_NUM_OF_INT] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN
    ASM_SIMP_TAC[INT_OF_NUM_OF_INT] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
     ASM_SIMP_TAC[COMPOSE_MONOTONE_EL; list_nth] THEN
    MP_TAC(ASSUME `!i. i < LENGTH (mu:int list)
                       ==> &0 <= EL i mu /\ EL i mu <= n`) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `i < LENGTH (nu:int list)` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ASM_SIMP_TAC[COMPOSE_MONOTONE_EL; list_nth]] THEN
  MP_TAC(ASSUME `!i j. i <= j /\ j < LENGTH (mu:int list)
                       ==> EL i mu <= EL j mu`) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN ASM_SIMP_TAC[]);;

(* (a) composition is associative where the values of rho fit *)
let COMPOSE_MONOTONE_ASSOC = prove
 (`!mu nu rho.
     ALL (\i. &0 <= i /\ i < list_length nu) rho
     ==> compose_monotone (compose_monotone mu nu) rho =
         compose_monotone mu (compose_monotone nu rho)`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [compose_monotone] THEN
  REWRITE_TAC[compose_monotone; GSYM MAP_o; o_DEF] THEN
  MATCH_MP_TAC MAP_EQ THEN POP_ASSUM MP_TAC THEN
  MATCH_MP_TAC MONO_ALL THEN SIMP_TAC[LIST_NTH_MAP]);;

(* (a) the identities *)
let COMPOSE_MONOTONE_IDENTITY = prove
 (`!n mu. monotone_list n mu
          ==> compose_monotone mu
                (identity_monotone (list_length mu - &1)) =
              mu /\
              compose_monotone (identity_monotone n) mu = mu`,
  REPEAT GEN_TAC THEN REWRITE_TAC[monotone_list] THEN STRIP_TAC THEN
  REWRITE_TAC[identity_monotone; INT_SUB_ADD] THEN CONJ_TAC THENL
   [REWRITE_TAC[LIST_EQ_INT] THEN
    SIMP_TAC[COMPOSE_MONOTONE_INT; LIST_INIT_PROPERTIES; list_length;
      INT_POS];
    GEN_REWRITE_TAC RAND_CONV [GSYM MAP_ID] THEN
    REWRITE_TAC[compose_monotone] THEN MATCH_MP_TAC MAP_EQ THEN
    UNDISCH_TAC `ALL (\v. &0 <= v /\ v <= n) (mu:int list)` THEN
    MATCH_MP_TAC MONO_ALL THEN REPEAT STRIP_TAC THEN
    RULE_ASSUM_TAC BETA_RULE THEN BETA_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) (CONJUNCT1(CONJUNCT2
      (SPEC_ALL LIST_INIT_PROPERTIES))) o lhand o snd) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[]]]);;

(* (b) the derivative of a composite *)
let DERIVATIVE_MONOTONE_COMPOSE = prove
 (`!mu nu. ALL (\i. &0 <= i /\ i < list_length mu) nu
           ==> derivative_monotone (compose_monotone mu nu) =
               compose_monotone (derivative_monotone mu)
                 (derivative_monotone nu)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[derivative_monotone; compose_monotone; MAP; CONS_11;
    LIST_NTH_CONS; GSYM MAP_o; o_DEF] THEN
  MATCH_MP_TAC MAP_EQ THEN POP_ASSUM MP_TAC THEN
  MATCH_MP_TAC MONO_ALL THEN SIMP_TAC[LIST_NTH_CONS; LIST_NTH_MAP]);;

(* (b) the derivatives of the identity, the faces and the degeneracies *)
let DERIVATIVE_ELEMENTARY_MONOTONE = prove
 (`(!n. &0 <= n
        ==> derivative_monotone (identity_monotone n) =
            identity_monotone (n + &1)) /\
   (!n i. &0 <= n /\ &0 <= i /\ i <= n
          ==> derivative_monotone (face_monotone n i) =
              face_monotone (n + &1) (i + &1)) /\
   (!n j. &0 <= n /\ &0 <= j /\ j <= n
          ==> derivative_monotone (degeneracy_monotone n j) =
              degeneracy_monotone (n + &1) (j + &1))`,
  REWRITE_TAC[derivative_monotone; identity_monotone; face_monotone;
    degeneracy_monotone; MAP_LIST_INIT] THEN
  REWRITE_TAC[INT_ARITH `(n + &1) + &2 = (n + &2) + &1`] THEN
  REPEAT STRIP_TAC THEN
  W(fun (_,w) -> MP_TAC(PART_MATCH (lhand o rand) LIST_INIT_CONS
    (rand w))) THEN
  (ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC]) THEN
  REWRITE_TAC[CONS_11] THEN
  (CONJ_TAC THENL [ASM_ARITH_TAC; MATCH_MP_TAC LIST_INIT_EQ]) THEN
  REPEAT STRIP_TAC THEN REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC);;

(* (b) delta_0 o mu = mu' o delta_0: both raise every value by one *)
let FACE_ZERO_COMPOSE = prove
 (`!n mu. monotone_list n mu
          ==> compose_monotone (face_monotone (n + &1) (&0)) mu =
              MAP (\v. v + &1) mu /\
              compose_monotone (derivative_monotone mu)
                (face_monotone (list_length mu) (&0)) =
              MAP (\v. v + &1) mu`,
  REPEAT GEN_TAC THEN REWRITE_TAC[monotone_list] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [REWRITE_TAC[compose_monotone; face_monotone] THEN
    MATCH_MP_TAC MAP_EQ THEN
    UNDISCH_TAC `ALL (\v. &0 <= v /\ v <= n) (mu:int list)` THEN
    MATCH_MP_TAC MONO_ALL THEN REPEAT STRIP_TAC THEN
    RULE_ASSUM_TAC BETA_RULE THEN BETA_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) (CONJUNCT1(CONJUNCT2
      (SPEC_ALL LIST_INIT_PROPERTIES))) o lhand o snd) THEN
    (ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC]) THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[LIST_EQ_INT; COMPOSE_MONOTONE_INT; face_monotone;
    LIST_LENGTH_MAP] THEN
  SIMP_TAC[LIST_INIT_PROPERTIES; list_length; INT_POS] THEN
  REWRITE_TAC[GSYM list_length] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= list_length (mu:int list)` ASSUME_TAC THENL
   [REWRITE_TAC[list_length; INT_POS]; ALL_TAC] THEN
  ASM_SIMP_TAC[COMPOSE_MONOTONE_INT; LIST_INIT_PROPERTIES] THEN
  ASM_SIMP_TAC[LIST_NTH_MAP; INT_ARITH `&0 <= i ==> ~(i < &0)`;
    derivative_monotone; LIST_NTH_CONS]);;

(* (c) the cosimplicial identities that the proofs use *)
let COSIMPLICIAL_IDENTITIES = prove
 (`(!n v w. &1 <= n /\ &0 <= v /\ v < w /\ w <= n
            ==> compose_monotone (face_monotone n w)
                  (face_monotone (n - &1) v) =
                compose_monotone (face_monotone n v)
                  (face_monotone (n - &1) (w - &1))) /\
   (!n. &0 <= n
        ==> compose_monotone (degeneracy_monotone n (&0))
              (face_monotone (n + &1) (&0)) = identity_monotone n /\
            compose_monotone (degeneracy_monotone n (&0))
              (face_monotone (n + &1) (&1)) = identity_monotone n) /\
   (!n i. &1 <= i /\ i <= n
          ==> compose_monotone (degeneracy_monotone n (&0))
                (face_monotone (n + &1) (i + &1)) =
              compose_monotone (face_monotone n i)
                (degeneracy_monotone (n - &1) (&0)))`,
  REWRITE_TAC[face_monotone; degeneracy_monotone;
    identity_monotone] THEN
  REPEAT STRIP_TAC THEN
  W(fun (_,w) -> let l,r = dest_eq w in
    let tac t = if is_comb t &&
                   fst(strip_comb t) = `compose_monotone:int list->int
                     list->int list`
                then MP_TAC(PART_MATCH (lhand o rand)
                  COMPOSE_LIST_INIT t)
                else ALL_TAC in
    tac l THEN tac r) THEN
  REPEAT(ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN REPEAT STRIP_TAC THEN
    REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC;
    DISCH_THEN SUBST1_TAC]) THEN
  REWRITE_TAC[INT_ARITH `n - &1 + &2 = n + &1`] THEN
  MATCH_MP_TAC LIST_INIT_EQ THEN REPEAT STRIP_TAC THEN
  REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC);;

(* repeats_at with the positions in :int *)
let REPEATS_AT_INT = prove
 (`!(l:int list) t.
     repeats_at l t <=>
     &t + &1 < list_length l /\ list_nth l (&t) = list_nth l (&t + &1)`,
  REWRITE_TAC[repeats_at; list_length; INT_OF_NUM_SUC; INT_OF_NUM_LT;
    LIST_NTH_OF_NUM]);;

(* (d) delta_n o sigma_(n-1) repeats at n - 1 *)
let SHIH_ERROR_REPEATS = prove
 (`!n. &1 <= n
       ==> repeats_at
             (compose_monotone (face_monotone n n)
                (degeneracy_monotone (n - &1) (n - &1)))
             (num_of_int n - 1)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REPEATS_AT_INT] THEN
  SUBGOAL_THEN `&(num_of_int n - 1):int = n - &1` SUBST1_TAC THENL
   [SUBGOAL_THEN `1 <= num_of_int n` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN
      ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_ARITH `&1 <= n ==> &0 <= n`];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB; INT_OF_NUM_OF_INT;
      INT_ARITH `&1 <= n ==> &0 <= n`];
    ALL_TAC] THEN
  REWRITE_TAC[face_monotone; degeneracy_monotone] THEN
  MP_TAC(SPECL [`n:int`; `n - &1 + &2`;
    `\k:int. if k < n then k else k + &1`;
    `\k:int. if k <= n - &1 then k else k - &1`] COMPOSE_LIST_INIT) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN REPEAT STRIP_TAC THEN
    REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `&0 <= n - &1 + &2 /\ &0 <= n - &1 /\
                n - &1 < n - &1 + &2 /\ &0 <= n - &1 + &1 /\
                n - &1 + &1 < n - &1 + &2` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ASM_SIMP_TAC[LIST_INIT_PROPERTIES]] THEN
  REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC);;

(* an element of a list is a member of it *)
let LIST_NTH_MEM = prove
 (`!(l:A list) i. &0 <= i /\ i < list_length l
   ==> MEM (list_nth l i) l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_EXISTS] THEN
  REWRITE_TAC[IMP_CONJ; LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
  SIMP_TAC[LIST_NTH_OF_NUM; list_length; INT_OF_NUM_LT; MEM_EL]);;

(* monotone_list with the positions in :int *)
let MONOTONE_LIST_INT = prove
 (`!n mu. monotone_list n mu <=>
          &1 <= list_length mu /\
          (!i. &0 <= i /\ i < list_length mu
               ==> &0 <= list_nth mu i /\ list_nth mu i <= n) /\
          (!i j. &0 <= i /\ i <= j /\ j < list_length mu
                 ==> list_nth mu i <= list_nth mu j)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[MONOTONE_LIST_EL; list_length; GSYM LENGTH_EQ_NIL;
    INT_OF_NUM_LE; ARITH_RULE `1 <= n <=> ~(n = 0)`] THEN
  AP_TERM_TAC THEN BINOP_TAC THENL
   [EQ_TAC THEN REPEAT STRIP_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `num_of_int i`) THEN
      ASM_SIMP_TAC[GSYM list_nth; GSYM INT_OF_NUM_LT;
        INT_OF_NUM_OF_INT];
      FIRST_X_ASSUM(MP_TAC o SPEC `num_of_int i`) THEN
      ASM_SIMP_TAC[GSYM list_nth; GSYM INT_OF_NUM_LT;
        INT_OF_NUM_OF_INT];
      FIRST_X_ASSUM(MP_TAC o SPEC `&i:int`) THEN
      ASM_REWRITE_TAC[INT_POS; INT_OF_NUM_LT; LIST_NTH_OF_NUM] THEN
      SIMP_TAC[];
      FIRST_X_ASSUM(MP_TAC o SPEC `&i:int`) THEN
      ASM_REWRITE_TAC[INT_POS; INT_OF_NUM_LT; LIST_NTH_OF_NUM] THEN
      SIMP_TAC[]];
    EQ_TAC THEN REPEAT STRIP_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPECL [`num_of_int i`;
       `num_of_int j`]) THEN
      SUBGOAL_THEN `&0 <= j` ASSUME_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[GSYM list_nth; GSYM INT_OF_NUM_LT;
        GSYM INT_OF_NUM_LE;
        INT_OF_NUM_OF_INT];
      FIRST_X_ASSUM(MP_TAC o SPECL [`&i:int`; `&j:int`]) THEN
      ASM_REWRITE_TAC[INT_POS; INT_OF_NUM_LT; INT_OF_NUM_LE;
        LIST_NTH_OF_NUM]]]);;

(* (e) repeats survive composition *)
let REPEATS_AT_COMPOSE = prove
 (`(!mu nu t. repeats_at nu t
              ==> repeats_at (compose_monotone mu nu) t) /\
   (!mu nu t. SUC t < LENGTH nu /\ &0 <= EL t nu /\
              EL (SUC t) nu = EL t nu + &1 /\
              repeats_at mu (num_of_int (EL t nu))
              ==> repeats_at (compose_monotone mu nu) t)`,
  REWRITE_TAC[repeats_at] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[COMPOSE_MONOTONE_EL; ARITH_RULE `SUC t < n
    ==> t < n`] THEN
  UNDISCH_TAC `EL (num_of_int (EL t nu)) mu =
               EL (SUC (num_of_int (EL t nu))) (mu:int list)` THEN
  MP_TAC(SPEC `EL t (nu:int list)` INT_OF_NUM_OF_INT) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`num_of_int (EL t (nu:int list))`,`x:num`) THEN GEN_TAC THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[INT_OF_NUM_SUC; LIST_NTH_OF_NUM]);;

(* (e) a list that repeats at t is a list after sigma_t *)
let REPEATS_AT_DEGENERACY = prove
 (`!n mu t. monotone_list n mu /\ repeats_at mu t
            ==> ?mu0. monotone_list n mu0 /\
                      LENGTH mu0 = LENGTH mu - 1 /\
                      mu = compose_monotone mu0
                             (degeneracy_monotone (list_length mu - &2)
                                (&t))`,
  REPEAT GEN_TAC THEN
    REWRITE_TAC[MONOTONE_LIST_INT; REPEATS_AT_INT] THEN
  STRIP_TAC THEN
  EXISTS_TAC `list_init (list_length (mu:int list) - &1)
                (\k. if k <= &t then list_nth mu k
                     else list_nth mu (k + &1))` THEN
  SUBGOAL_THEN `&0 <= list_length (mu:int list) - &1` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ASM_SIMP_TAC[LIST_INIT_PROPERTIES]] THEN
  REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;
    GEN_TAC THEN STRIP_TAC THEN COND_CASES_TAC THEN
    MATCH_MP_TAC(ASSUME `!i. &0 <= i /\ i < list_length (mu:int list)
                             ==> &0 <= list_nth mu i /\
                                 list_nth mu i <= n`) THEN
    ASM_ARITH_TAC;
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `&0 <= j /\ i < list_length (mu:int list) - &1`
      STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ASM_SIMP_TAC[LIST_INIT_PROPERTIES]] THEN
    REPEAT COND_CASES_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
    MP_TAC(ISPECL [`list_length (mu:int list) - &1`;
      `\k. if k <= &t then list_nth (mu:int list) k
           else list_nth mu (k + &1)`]
      LIST_INIT_PROPERTIES) THEN
    ASM_REWRITE_TAC[list_length] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[list_length]) THEN
    ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB; GSYM INT_OF_NUM_LE] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[degeneracy_monotone] THEN
  W(fun (_,w) -> MP_TAC(PART_MATCH (lhand o rand) COMPOSE_LIST_INIT
    (rand w))) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN REPEAT STRIP_TAC THEN
    BETA_TAC THEN COND_CASES_TAC THEN ASM_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM LIST_INIT_LIST_NTH] THEN
  REWRITE_TAC[INT_ARITH `l - &2 + &2 = l`] THEN
  MATCH_MP_TAC LIST_INIT_EQ THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
  REPEAT COND_CASES_TAC THEN
  FIRST [AP_TERM_TAC THEN ASM_ARITH_TAC;
         SUBGOAL_THEN `k = &t + &1` SUBST1_TAC THENL
          [ASM_ARITH_TAC;
           ASM_REWRITE_TAC[INT_ARITH `(x + &1) - &1 = x`]]]);;

(* (f) the largest missed value *)
let LARGEST_MISSED = prove
 (`!n mu. monotone_list n mu /\ ~surjective_onto n mu
          ==> &0 <= largest_missed n mu /\ largest_missed n mu <= n /\
              ~MEM (largest_missed n mu) mu /\
              !w. largest_missed n mu < w /\ w <= n ==> MEM w mu`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[surjective_onto; NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `v0:int` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  REWRITE_TAC[largest_missed] THEN CONV_TAC SELECT_CONV THEN
  MP_TAC(ISPEC `\d. ?v. &0 <= v /\ v <= n /\ ~MEM v (mu:int list) /\
                        n - v = &d` num_WOP) THEN
  DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [EXISTS_TAC `num_of_int (n - v0)` THEN EXISTS_TAC `v0:int` THEN
    ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_SUB_LE];
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `d:num` THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `v:int` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:int` THEN STRIP_TAC THEN
  ASM_CASES_TAC `MEM w (mu:int list)` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `num_of_int (n - w)`) THEN
  REWRITE_TAC[NOT_IMP; GSYM INT_OF_NUM_LT] THEN
  SUBGOAL_THEN `&(num_of_int (n - w)) = n - w` SUBST1_TAC THENL
   [MATCH_MP_TAC INT_OF_NUM_OF_INT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  EXISTS_TAC `w:int` THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

(* (f) a list that misses v is a list after delta_v *)
let LOWER_MONOTONE = prove
 (`!n mu v. monotone_list n mu /\ &0 <= v /\ v <= n /\ ~MEM v mu
            ==> &1 <= n /\
                monotone_list (n - &1) (lower_monotone v mu) /\
                LENGTH (lower_monotone v mu) = LENGTH mu /\
                mu = compose_monotone (face_monotone n v)
                       (lower_monotone v mu)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `monotone_list n (mu:int list)`) THEN
  REWRITE_TAC[MONOTONE_LIST_INT] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i. &0 <= i /\ i < list_length (mu:int list)
                    ==> ~(list_nth mu i = v)` ASSUME_TAC THENL
   [ASM_MESON_TAC[LIST_NTH_MEM]; ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= n` ASSUME_TAC THENL
   [MP_TAC(SPEC `&0:int` (ASSUME `!i. &0 <= i /\ i < list_length
      (mu:int list) ==> ~(list_nth mu i = v)`)) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
    MP_TAC(SPEC `&0:int` (ASSUME `!i. &0 <= i /\ i < list_length
      (mu:int list) ==> &0 <= list_nth mu i
        /\ list_nth mu i <= n`)) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ASM_ARITH_TAC];
    ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[lower_monotone; LENGTH_MAP; MONOTONE_LIST_INT;
    LIST_LENGTH_MAP] THEN
  ASM_SIMP_TAC[LIST_NTH_MAP] THEN REPEAT CONJ_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `i:int`)) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    COND_CASES_TAC THEN ASM_ARITH_TAC;
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 <= j /\ i < list_length (mu:int list)`
      STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ASM_SIMP_TAC[LIST_NTH_MAP]] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`i:int`; `j:int`]) THEN
    ASM_REWRITE_TAC[] THEN REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM MAP_ID] THEN
  REWRITE_TAC[compose_monotone; GSYM MAP_o; o_DEF; face_monotone] THEN
  MATCH_MP_TAC MAP_EQ THEN REWRITE_TAC[GSYM ALL_MEM] THEN
  X_GEN_TAC `x:int` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= x /\ x <= n /\ ~(x = v)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `monotone_list n mu` THEN
    REWRITE_TAC[monotone_list; GSYM ALL_MEM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) (CONJUNCT1(CONJUNCT2
    (SPEC_ALL LIST_INIT_PROPERTIES))) o rand o snd) THEN
  ANTS_TAC THENL [COND_CASES_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC);;

(* (f) lowering undoes delta_v, and the missed values of delta_v o rho *)
let LOWER_FACE_MONOTONE = prove
 (`(!n rho v. monotone_list (n - &1) rho /\ &0 <= v /\ v <= n
              ==> lower_monotone v
                    (compose_monotone (face_monotone n v) rho) = rho) /\
   (!n rho v w. monotone_list (n - &1) rho /\ &0 <= v /\ v < w /\
                w <= n /\
                ~MEM w (compose_monotone (face_monotone n v) rho)
                ==> ~MEM (w - &1) rho)`,
  REWRITE_TAC[monotone_list; GSYM ALL_MEM] THEN REPEAT STRIP_TAC THENL
   [GEN_REWRITE_TAC RAND_CONV [GSYM MAP_ID] THEN
    REWRITE_TAC[lower_monotone; compose_monotone; GSYM MAP_o; o_DEF;
      face_monotone] THEN
    MATCH_MP_TAC MAP_EQ THEN REWRITE_TAC[GSYM ALL_MEM] THEN
    X_GEN_TAC `x:int` THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 <= x /\ x <= n - &1` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) (CONJUNCT1(CONJUNCT2
      (SPEC_ALL LIST_INIT_PROPERTIES))) o rand o lhand o snd) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC;
    UNDISCH_TAC `~MEM w (compose_monotone (face_monotone n v) rho)` THEN
    REWRITE_TAC[compose_monotone; MEM_MAP] THEN
    EXISTS_TAC `w - &1` THEN ASM_REWRITE_TAC[face_monotone] THEN
    SUBGOAL_THEN `&0 <= w - &1
      /\ w - &1 <= n - &1` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) (CONJUNCT1(CONJUNCT2
      (SPEC_ALL LIST_INIT_PROPERTIES))) o rand o snd) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    BETA_TAC THEN COND_CASES_TAC THEN ASM_ARITH_TAC]);;

(* a list whose consecutive elements never decrease is monotone *)
let EL_MONOTONE_STEPS = prove
 (`!l:int list.
     (!i. SUC i < LENGTH l ==> EL i l <= EL (SUC i) l)
     ==> !i j. i <= j /\ j < LENGTH l ==> EL i l <= EL j l`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `!d i. i + d < LENGTH (l:int list)
                      ==> EL i l <= EL (i + d) l` ASSUME_TAC THENL
   [INDUCT_TAC THEN REWRITE_TAC[ADD_CLAUSES; INT_LE_REFL] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC INT_LE_TRANS THEN
    EXISTS_TAC `EL (i + d) (l:int list)` THEN
    CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`j - i:num`; `i:num`]) THEN
    ASM_SIMP_TAC[ARITH_RULE `(i:num) <= j ==> i + j - i = j`]]);;

(* a monotone surjection onto [k] starts at 0, ends at k and goes up by
   at most one at each step, and conversely *)
let MONOTONE_SURJECTION_STEPS = prove
 (`!k mu. monotone_list k mu /\ surjective_onto k mu <=>
          ~(mu = []) /\ EL 0 mu = &0 /\ EL (LENGTH mu - 1) mu = k /\
          (!i. SUC i < LENGTH mu
               ==> EL (SUC i) mu = EL i mu \/
                   EL (SUC i) mu = EL i mu + &1)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[MONOTONE_LIST_EL; surjective_onto; MEM_EXISTS_EL] THEN
  ASM_CASES_TAC `mu:int list = []` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `0 < LENGTH (mu:int list)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[LT_NZ; LENGTH_EQ_NIL]; ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH (mu:int list) - 1 < LENGTH mu` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  EQ_TAC THENL
   [STRIP_TAC THEN
    SUBGOAL_THEN `&0 <= k` ASSUME_TAC THENL
     [ASM_MESON_TAC[INT_LE_TRANS]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `&0:int`) THEN
      ASM_REWRITE_TAC[INT_LE_REFL] THEN STRIP_TAC THEN
      SUBGOAL_THEN `EL 0 mu <= EL i (mu:int list)` MP_TAC THENL
       [FIRST_X_ASSUM(MATCH_MP_TAC o check (is_forall o concl)) THEN
        ASM_ARITH_TAC;
        ALL_TAC] THEN
      MP_TAC(SPEC `0` (ASSUME `!i. i < LENGTH (mu:int list)
                               ==> &0 <= EL i mu /\ EL i mu <= k`)) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; ASM_ARITH_TAC];
      FIRST_X_ASSUM(MP_TAC o SPEC `k:int`) THEN
      ASM_REWRITE_TAC[INT_LE_REFL] THEN STRIP_TAC THEN
      SUBGOAL_THEN `EL i mu <= EL (LENGTH mu - 1) (mu:int list)` MP_TAC
      THENL
       [FIRST_X_ASSUM(MATCH_MP_TAC o check (is_forall o concl)) THEN
        ASM_ARITH_TAC;
        ALL_TAC] THEN
      MP_TAC(SPEC `LENGTH (mu:int list) - 1` (ASSUME `!i. i < LENGTH
        (mu:int list) ==> &0 <= EL i mu /\ EL i mu <= k`)) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; ASM_ARITH_TAC];
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC(INT_ARITH
       `a <= b /\ ~(a + &1 < b) ==> b = a \/ b = a + &1`) THEN
      CONJ_TAC THENL
       [FIRST_X_ASSUM(MATCH_MP_TAC o check (is_forall o concl)) THEN
        ASM_ARITH_TAC;
        DISCH_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `EL i (mu:int list) + &1`) THEN
      REWRITE_TAC[NOT_IMP; NOT_EXISTS_THM] THEN CONJ_TAC THENL
       [CONJ_TAC THENL
         [ASM_MESON_TAC[INT_ARITH `&0 <= a ==> &0 <= a + &1`;
            ARITH_RULE `SUC i < n ==> i < n`];
          MATCH_MP_TAC INT_LE_TRANS THEN
          EXISTS_TAC `EL (SUC i) (mu:int list)` THEN
          ASM_SIMP_TAC[INT_LT_IMP_LE]];
        X_GEN_TAC `j:num` THEN STRIP_TAC THEN
        DISJ_CASES_TAC(ARITH_RULE `j <= i \/ SUC i <= j`) THENL
         [SUBGOAL_THEN `EL j mu <= EL i (mu:int list)` MP_TAC THENL
           [FIRST_X_ASSUM(MATCH_MP_TAC o check (is_forall o concl)) THEN
            ASM_ARITH_TAC;
            ASM_ARITH_TAC];
          SUBGOAL_THEN `EL (SUC i) mu <= EL j (mu:int list)`
            MP_TAC THENL
           [FIRST_X_ASSUM(MATCH_MP_TAC o check (is_forall o concl)) THEN
            ASM_ARITH_TAC;
            ASM_ARITH_TAC]]]];
    ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `!i j. i <= j /\ j < LENGTH mu
                      ==> EL i mu <= EL j (mu:int list)`
                        ASSUME_TAC THENL
   [MATCH_MP_TAC EL_MONOTONE_STEPS THEN X_GEN_TAC `i:num` THEN
    DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ASM_REWRITE_TAC[]] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THENL
     [SUBGOAL_THEN `EL 0 mu <= EL i (mu:int list)` MP_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ASM_ARITH_TAC];
      SUBGOAL_THEN `EL i mu <= EL (LENGTH mu - 1) (mu:int list)` MP_TAC
      THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
             ASM_ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < LENGTH mu
        ==> !v. &0 <= v /\ v <= EL i mu
                ==> ?j. j < LENGTH mu /\ v = EL j (mu:int list)`
    MP_TAC THENL
   [INDUCT_TAC THENL
     [REPEAT STRIP_TAC THEN EXISTS_TAC `0` THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    REPEAT STRIP_TAC THEN ASM_CASES_TAC `v <= EL i (mu:int list)` THENL
     [FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; ASM_MESON_TAC[]];
      EXISTS_TAC `SUC i` THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(SPEC `i:num` (ASSUME `!i. SUC i < LENGTH (mu:int list)
        ==> EL (SUC i) mu = EL i mu
          \/ EL (SUC i) mu = EL i mu + &1`)) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; ASM_ARITH_TAC]];
    DISCH_THEN(MP_TAC o SPEC `LENGTH (mu:int list) - 1`) THEN
    ASM_REWRITE_TAC[]]);;

(* the principle of the blueprint: two monotone surjections with the
   same repeats are equal (both start at 0 and go up by one exactly where
   they do not repeat) *)
let MONOTONE_SURJECTION_EQ = prove
 (`!k1 k2 mu nu.
     monotone_list k1 mu /\ surjective_onto k1 mu /\
     monotone_list k2 nu /\ surjective_onto k2 nu /\
     LENGTH mu = LENGTH nu /\ (!t. repeats_at mu t <=> repeats_at nu t)
     ==> mu = nu`,
  REPEAT GEN_TAC THEN REWRITE_TAC[repeats_at] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k2:int`; `nu:int list`] MONOTONE_SURJECTION_STEPS) THEN
  MP_TAC(SPECL [`k1:int`; `mu:int list`] MONOTONE_SURJECTION_STEPS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[LIST_EQ] THEN INDUCT_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `n:num`)) THEN
  ASM_SIMP_TAC[ARITH_RULE `SUC n < l ==> n < l`] THEN ASM_ARITH_TAC);;

(* the tail of a decreasing nonnegative list is decreasing and
   nonnegative *)
let DECREASING_NONNEGATIVE_TAIL = prove
 (`!a l. decreasing_nonnegative (CONS a l)
   ==> decreasing_nonnegative l`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN SIMP_TAC[decreasing_nonnegative]);;

(* a decreasing nonnegative list is a strictly decreasing list of
   nonnegative integers *)
let DECREASING_NONNEGATIVE_PAIRWISE = prove
 (`!l. decreasing_nonnegative l <=>
       PAIRWISE (\a b. b < a) l /\ ALL (\x. &0 <= x) l`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[decreasing_nonnegative;
    PAIRWISE; ALL] THEN
  SUBGOAL_THEN `decreasing_nonnegative (CONS h t) <=>
                &0 <= h /\ ALL (\x. x < h) t
                  /\ decreasing_nonnegative t`
    SUBST1_TAC THENL
   [EQ_TAC THENL
     [DISCH_TAC THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
        DECREASING_NONNEGATIVE_CONS) THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [POP_ASSUM MP_TAC THEN MATCH_MP_TAC MONO_ALL THEN SIMP_TAC[];
        ASM_MESON_TAC[DECREASING_NONNEGATIVE_TAIL]];
      SIMP_TAC[DECREASING_NONNEGATIVE_INTRO]];
    ASM_REWRITE_TAC[] THEN CONV_TAC TAUT]);;

(* a valid degeneracy operator: a strictly decreasing list of indices in
   [0, n - 1] *)
let DEGENERACY_VALID_PAIRWISE = prove
 (`!n l. degeneracy_valid n (Dgop l) <=>
         PAIRWISE (\a b. b < a) l /\ ALL (\x. &0 <= x /\ x < n) l`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[degeneracy_valid; DECREASING_NONNEGATIVE_PAIRWISE;
    PAIRWISE; ALL; NOT_CONS_NIL; HD; GSYM ALL_MEM] THEN
  EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN ASM_MESON_TAC[INT_LT_TRANS]);;

(* FILTER P l is empty iff no element of l satisfies P *)
let FILTER_EQ_NIL_ALL = prove
 (`!(P:A->bool) l. FILTER P l = [] <=> ALL (\x. ~P x) l`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[FILTER; ALL] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[NOT_CONS_NIL]);;

(* FILTER P l is l when every element satisfies P *)
let FILTER_ALL_EQ = prove
 (`!(P:A->bool) l. ALL P l ==> FILTER P l = l`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN ASM_SIMP_TAC[FILTER; ALL]);;

(* in a list without repetitions, one more element is below x + 1 than
   below x iff x is in the list *)
let LENGTH_FILTER_LT_SUC = prove
 (`!l x. PAIRWISE (\a b. b < a) l
         ==> LENGTH (FILTER (\j. j < x + &1) l) =
             LENGTH (FILTER (\j. j < x) l) + (if MEM x l then
               1 else 0)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[FILTER; MEM; LENGTH; PAIRWISE] THENL
   [ARITH_TAC; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `x:int`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_CASES_TAC `h:int = x` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN `~MEM (x:int) t` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `ALL (\b. b < x) t` THEN
      REWRITE_TAC[GSYM ALL_MEM] THEN
        DISCH_THEN(MP_TAC o SPEC `x:int`) THEN
      ASM_REWRITE_TAC[INT_LT_REFL];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[INT_ARITH `x < x + &1 /\ ~(x < x)`; LENGTH] THEN
    ARITH_TAC;
    SUBGOAL_THEN `(h < x + &1 <=> h < x) /\ ~(x = h)` STRIP_ASSUME_TAC
    THENL [ASM_ARITH_TAC; ASM_REWRITE_TAC[]] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[LENGTH] THEN ARITH_TAC]);;

(* repeats_at on CONS *)
let REPEATS_AT_CONS = prove
 (`(!(a:int) l. repeats_at (CONS a l) 0 <=> ~(l = []) /\ a = HD l) /\
   (!(a:int) l t. repeats_at (CONS a l) (SUC t) <=> repeats_at l t)`,
  REWRITE_TAC[repeats_at; LENGTH; LT_SUC; EL; HD; TL; LT_NZ;
    LENGTH_EQ_NIL]);;

(* an existential over :num, split at 0 *)
let EXISTS_NUM_ZERO_SUC = prove
 (`!P. (?t. P t) <=> P 0 \/ ?t. P (SUC t)`,
  MESON_TAC[num_CASES]);;

(* the elements of monotone_repeats j l are the j + t with l repeating
   at t *)
let MEM_MONOTONE_REPEATS_FROM = prove
 (`!l j x. MEM x (monotone_repeats j l) <=>
           ?t. x = j + &t /\ repeats_at l t`,
  SUBGOAL_THEN
   `!l a j x. MEM x (monotone_repeats j (CONS a l)) <=>
              ?t. x = j + &t /\ repeats_at (CONS a l) t`
  ASSUME_TAC THENL
   [LIST_INDUCT_TAC THENL
     [REWRITE_TAC[monotone_repeats; MEM; repeats_at; LENGTH] THEN
       ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[monotone_repeats; MEM_APPEND] THEN
    REPEAT GEN_TAC THEN
    GEN_REWRITE_TAC (RAND_CONV o ONCE_DEPTH_CONV)
      [EXISTS_NUM_ZERO_SUC] THEN
    REWRITE_TAC[REPEATS_AT_CONS; NOT_CONS_NIL; HD] THEN
    COND_CASES_TAC THEN
    ASM_REWRITE_TAC[MEM; GSYM INT_OF_NUM_SUC; INT_ADD_RID] THEN
    REWRITE_TAC[INT_ARITH `j + &t + &1 = (j + &1) + &t`] THEN
    REWRITE_TAC[DISJ_ACI];
    ALL_TAC] THEN
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[monotone_repeats; MEM; repeats_at; LENGTH] THEN
    ARITH_TAC);;

(* monotone_repeats j l is strictly decreasing *)
let MONOTONE_REPEATS_PAIRWISE = prove
 (`!l j. PAIRWISE (\a b. b < a) (monotone_repeats j l)`,
  SUBGOAL_THEN `!l a j. PAIRWISE (\a b. b < a)
                          (monotone_repeats j (CONS a l))`
    ASSUME_TAC THENL
   [LIST_INDUCT_TAC THEN REWRITE_TAC[monotone_repeats; PAIRWISE] THEN
    ASM_REWRITE_TAC[PAIRWISE_APPEND] THEN REPEAT GEN_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[PAIRWISE; MEM; ALL] THEN
    REWRITE_TAC[MEM_MONOTONE_REPEATS_FROM] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[monotone_repeats; PAIRWISE]]);;

(* two strictly decreasing lists with the same elements are equal *)
let PAIRWISE_DECREASING_MEM_EQ = prove
 (`!l1 l2:int list.
     PAIRWISE (\a b. b < a) l1 /\ PAIRWISE (\a b. b < a) l2 /\
     (!x. MEM x l1 <=> MEM x l2)
     ==> l1 = l2`,
  LIST_INDUCT_TAC THEN GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `l2:int list` list_CASES) THEN
  REWRITE_TAC[MEM; NOT_CONS_NIL; CONS_11; PAIRWISE; GSYM ALL_MEM] THENL
   [MESON_TAC[]; MESON_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `h:int = h'` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[INT_LT_ANTISYM]; ASM_REWRITE_TAC[]] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[INT_LT_REFL]);;

(* the length and the elements of the surjection of a degeneracy *)
let DEGENERACY_SURJECTION_EL = prove
 (`!n k. &0 <= n
         ==> LENGTH (degeneracy_surjection n (Dgop k)) = SUC
           (num_of_int n) /\
             !t. t <= num_of_int n
                 ==> EL t (degeneracy_surjection n (Dgop k)) =
                     &t - &(LENGTH (FILTER (\j. j < &t) k))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_EXISTS] THEN
  STRIP_TAC THEN
  ASM_REWRITE_TAC[degeneracy_surjection; INT_OF_NUM_SUC;
    LIST_INIT_OF_NUM;
    NUM_OF_INT_OF_NUM; LENGTH_LIST_INIT_NUM] THEN
  SIMP_TAC[EL_LIST_INIT_NUM; LT_SUC_LE; list_length]);;

(* (g) the surjection of a valid degeneracy operator *)
let DEGENERACY_SURJECTION = prove
 (`!n k. &0 <= n /\ degeneracy_valid n (Dgop k)
         ==> monotone_list (n - list_length k)
               (degeneracy_surjection n (Dgop k)) /\
             surjective_onto (n - list_length k)
               (degeneracy_surjection n (Dgop k)) /\
             list_length (degeneracy_surjection n (Dgop k)) = n + &1 /\
             (!t. repeats_at (degeneracy_surjection n (Dgop k)) t <=>
                  MEM (&t) k) /\
             monotone_repeats (&0)
               (degeneracy_surjection n (Dgop k)) = k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ; GSYM INT_OF_NUM_EXISTS;
    LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `N:num` THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[DEGENERACY_VALID_PAIRWISE; GSYM ALL_MEM] THEN
    STRIP_TAC THEN
  MP_TAC(SPECL [`&N:int`; `k:int list`] DEGENERACY_SURJECTION_EL) THEN
  REWRITE_TAC[INT_POS; NUM_OF_INT_OF_NUM] THEN
  SPEC_TAC(`degeneracy_surjection (&N) (Dgop k)`,`p:int list`) THEN
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!t. t < N
        ==> EL (SUC t) p = EL t p + (if MEM (&t) k then &0 else &1)`
    ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[LT_IMP_LE; ARITH_RULE `t < N ==> SUC t <= N`] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN
    ASM_SIMP_TAC[LENGTH_FILTER_LT_SUC] THEN
    COND_CASES_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN
      INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `EL 0 p = &0 /\ EL N p = &N - list_length (k:int list)`
    STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[LE_0; LE_REFL; list_length] THEN
    SUBGOAL_THEN `FILTER (\j. j < &0) k = []
      /\ FILTER (\j. j < &N) k = k`
      (fun th -> REWRITE_TAC[th; LENGTH] THEN INT_ARITH_TAC) THEN
    REWRITE_TAC[FILTER_EQ_NIL_ALL] THEN CONJ_TAC THENL
     [ALL_TAC; MATCH_MP_TAC FILTER_ALL_EQ] THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[INT_NOT_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN `!t. repeats_at p t <=> MEM (&t) k` ASSUME_TAC THENL
   [GEN_TAC THEN ASM_REWRITE_TAC[repeats_at; LT_SUC] THEN
    ASM_CASES_TAC `t < N:num` THEN ASM_SIMP_TAC[] THENL
     [COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `&t:int`) THEN
      ASM_REWRITE_TAC[INT_OF_NUM_LT]];
    ALL_TAC] THEN
  SUBGOAL_THEN `monotone_list (&N - list_length (k:int list)) p /\
                surjective_onto (&N - list_length k) p`
    STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MONOTONE_SURJECTION_STEPS] THEN
    ASM_REWRITE_TAC[GSYM LENGTH_EQ_NIL; NOT_SUC; SUC_SUB1; LT_SUC] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN COND_CASES_TAC THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[list_length; INT_OF_NUM_SUC];
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC PAIRWISE_DECREASING_MEM_EQ THEN
    ASM_REWRITE_TAC[MONOTONE_REPEATS_PAIRWISE;
      MEM_MONOTONE_REPEATS_FROM;
      INT_ADD_LID] THEN
    ASM_MESON_TAC[INT_OF_NUM_EXISTS]]);;

(* (g) a monotone surjection is the surjection of its repeats *)
let SURJECTION_REPEATS = prove
 (`!k mu. monotone_list k mu /\ surjective_onto k mu
          ==> degeneracy_valid (list_length mu - &1)
                (Dgop (monotone_repeats (&0) mu)) /\
              list_length (monotone_repeats (&0) mu) =
              (list_length mu - &1) - k /\
              degeneracy_surjection (list_length mu - &1)
                (Dgop (monotone_repeats (&0) mu)) = mu`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `degeneracy_valid (list_length mu - &1)
                  (Dgop (monotone_repeats (&0) mu))` ASSUME_TAC THENL
   [REWRITE_TAC[DEGENERACY_VALID_PAIRWISE; MONOTONE_REPEATS_PAIRWISE;
      GSYM ALL_MEM; MEM_MONOTONE_REPEATS_FROM; repeats_at;
        list_length] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[INT_ADD_LID; INT_POS] THEN
    ASM_ARITH_TAC;
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `&0 <= list_length (mu:int list) - &1` ASSUME_TAC THENL
   [UNDISCH_TAC `monotone_list k mu` THEN
    REWRITE_TAC[monotone_list; list_length; GSYM LENGTH_EQ_NIL] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`list_length (mu:int list) - &1`;
    `monotone_repeats (&0) mu`] DEGENERACY_SURJECTION) THEN
  ASM_REWRITE_TAC[INT_SUB_ADD] THEN STRIP_TAC THEN
  SUBGOAL_THEN `degeneracy_surjection (list_length mu - &1)
                  (Dgop (monotone_repeats (&0) mu)) = mu`
    ASSUME_TAC THENL
   [MATCH_MP_TAC MONOTONE_SURJECTION_EQ THEN
    EXISTS_TAC `(list_length mu - &1) -
                list_length (monotone_repeats (&0) mu)` THEN
    EXISTS_TAC `k:int` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [UNDISCH_TAC `list_length (degeneracy_surjection
        (list_length mu - &1) (Dgop (monotone_repeats (&0) mu))) =
        list_length (mu:int list)` THEN
      REWRITE_TAC[list_length; INT_OF_NUM_EQ];
      REWRITE_TAC[MEM_MONOTONE_REPEATS_FROM; INT_ADD_LID;
        INT_OF_NUM_EQ] THEN
      MESON_TAC[]];
    ASM_REWRITE_TAC[]] THEN
  MP_TAC(SPECL [`k:int`; `mu:int list`] MONOTONE_SURJECTION_STEPS) THEN
  MP_TAC(SPECL [`(list_length mu - &1) -
                 list_length (monotone_repeats (&0) mu)`;
                `mu:int list`] MONOTONE_SURJECTION_STEPS) THEN
  UNDISCH_TAC `degeneracy_surjection (list_length mu - &1)
                 (Dgop (monotone_repeats (&0) mu)) = mu` THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2)) THEN
  INT_ARITH_TAC);;

(* (g) the elements of monotone_repeats are the repeats *)
let MEM_MONOTONE_REPEATS = prove
 (`!mu x. MEM x (monotone_repeats (&0) mu) <=>
          ?t. x = &t /\ repeats_at mu t`,
  REWRITE_TAC[MEM_MONOTONE_REPEATS_FROM; INT_ADD_LID]);;

(* the elements of insert_index j k, for k strictly decreasing: j, the
   elements of k below j, and the elements of k from j on raised by one *)
let MEM_INSERT_INDEX = prove
 (`!k j x. PAIRWISE (\a b. b < a) k
           ==> (MEM x (insert_index j k) <=>
                x = j \/ (MEM x k /\ x < j) \/ (j < x
                  /\ MEM (x - &1) k))`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[insert_index; MEM; PAIRWISE] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(MEM x t ==> x < h) /\ (MEM (x - &1) t ==> x - &1 < h)`
    MP_TAC THENL
   [UNDISCH_TAC `ALL (\b. b < h) t` THEN REWRITE_TAC[GSYM ALL_MEM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[MEM] THEN
  MAP_EVERY ASM_CASES_TAC [`MEM (x:int) t`; `MEM (x - &1) t`] THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

(* insert_index keeps a list strictly decreasing *)
let PAIRWISE_INSERT_INDEX = prove
 (`!k j. PAIRWISE (\a b. b < a) k
         ==> PAIRWISE (\a b. b < a) (insert_index j k)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[insert_index; PAIRWISE; ALL] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[PAIRWISE; ALL] THEN REWRITE_TAC[GSYM ALL_MEM] THEN
  ASM_SIMP_TAC[MEM_INSERT_INDEX] THEN
  UNDISCH_TAC `ALL (\b. b < h) t` THEN REWRITE_TAC[GSYM ALL_MEM] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN TRY ASM_ARITH_TAC THEN
  ASM_MESON_TAC[INT_ARITH `x < h /\ j > h ==> x < j`;
    INT_ARITH `x < h ==> x < h + &1`;
    INT_ARITH `x - &1 < h ==> x < h + &1`;
    INT_ARITH `~(j > h) ==> j < h + &1`]);;

(* insert_index of an index above all the others puts it in front *)
let INSERT_INDEX_HEAD = prove
 (`!k j. ALL (\x. x < j) k ==> insert_index j k = CONS j k`,
  LIST_INDUCT_TAC THEN SIMP_TAC[insert_index; ALL; INT_GT]);;

(* sigma_j : [n + 1] -> [n] is the surjection of the degeneracy s_j *)
let DEGENERACY_MONOTONE_SURJECTION = prove
 (`!n j. degeneracy_monotone n j = degeneracy_surjection (n + &1)
   (Dgop [j])`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[degeneracy_monotone; degeneracy_surjection;
    INT_ARITH `n + &2 = (n + &1) + &1`] THEN
  MATCH_MP_TAC LIST_INIT_EQ THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[FILTER] THEN REPEAT COND_CASES_TAC THEN
  REWRITE_TAC[list_length; LENGTH] THEN ASM_ARITH_TAC);;

(* a composite with a monotone surjection repeats where the surjection
   repeats, or where the surjection steps up onto a repeat *)
let REPEATS_AT_COMPOSE_SURJECTION = prove
 (`!mu nu t.
     monotone_list (list_length mu - &1) nu /\
     surjective_onto (list_length mu - &1) nu
     ==> (repeats_at (compose_monotone mu nu) t <=>
          repeats_at nu t \/
          SUC t < LENGTH nu /\ repeats_at mu (num_of_int (EL t nu)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[MONOTONE_SURJECTION_STEPS]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[MONOTONE_LIST_EL] o
    CONJUNCT1) THEN
  ASM_CASES_TAC `SUC t < LENGTH (nu:int list)` THENL
   [ALL_TAC; ASM_REWRITE_TAC[repeats_at; COMPOSE_MONOTONE_EL]] THEN
  MP_TAC(SPEC `SUC t` (ASSUME `!i. i < LENGTH (nu:int list)
    ==> &0 <= EL i nu /\ EL i nu <= list_length (mu:int
      list) - &1`)) THEN
  MP_TAC(SPEC `t:num` (ASSUME `!i. i < LENGTH (nu:int list)
    ==> &0 <= EL i nu /\ EL i nu <= list_length (mu:int
      list) - &1`)) THEN
  MP_TAC(SPEC `t:num` (ASSUME `!i. SUC i < LENGTH (nu:int list)
    ==> EL (SUC i) nu = EL i nu \/ EL (SUC i) nu = EL i nu + &1`)) THEN
  SIMP_TAC[ASSUME `SUC t < LENGTH (nu:int list)`;
    ARITH_RULE `SUC t < n ==> t < n`] THEN
  SUBGOAL_THEN `repeats_at (compose_monotone mu nu) t <=>
                list_nth mu (EL t nu) = list_nth mu (EL (SUC t) nu)`
    SUBST1_TAC THENL
   [ASM_SIMP_TAC[repeats_at; COMPOSE_MONOTONE_EL;
      ARITH_RULE `SUC t < n ==> t < n`];
    ALL_TAC] THEN
  SUBGOAL_THEN `repeats_at nu t <=> EL t nu = EL (SUC t) (nu:int list)`
    SUBST1_TAC THENL [ASM_REWRITE_TAC[repeats_at]; ALL_TAC] THEN
  REWRITE_TAC[REPEATS_AT_INT] THEN
  STRIP_TAC THEN STRIP_TAC THEN STRIP_TAC THEN
  (SUBGOAL_THEN `&(num_of_int (EL t nu)) = EL t (nu:int
    list)` SUBST1_TAC
   THENL [MATCH_MP_TAC INT_OF_NUM_OF_INT THEN ASM_REWRITE_TAC[];
          ALL_TAC]) THEN
  ASM_REWRITE_TAC[INT_ARITH `~(a = a + &1)`] THEN
  SUBGOAL_THEN `EL t nu + &1 < list_length (mu:int list)`
    (fun th -> REWRITE_TAC[th]) THEN
  ASM_ARITH_TAC);;

(* a composite of surjections is a surjection *)
let SURJECTIVE_ONTO_COMPOSE = prove
 (`!k mu nu. surjective_onto k mu /\
             surjective_onto (list_length mu - &1) nu
             ==> surjective_onto k (compose_monotone mu nu)`,
  REWRITE_TAC[surjective_onto; compose_monotone; MEM_MAP] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `MEM v (mu:int list)` MP_TAC THENL
   [MATCH_MP_TAC(ASSUME
      `!v. &0 <= v /\ v <= k ==> MEM v (mu:int list)`) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC o
      REWRITE_RULE[MEM_EXISTS_EL])] THEN
  EXISTS_TAC `&i:int` THEN ASM_REWRITE_TAC[LIST_NTH_OF_NUM] THEN
  MATCH_MP_TAC(ASSUME `!v. &0 <= v
    /\ v <= list_length (mu:int list) - &1
                           ==> MEM v (nu:int list)`) THEN
  REWRITE_TAC[list_length; INT_POS] THEN ASM_ARITH_TAC);;

(* the surjection of s_j s_L is pi_L o sigma_j, by the principle *)
let INSERT_DEGENERACY_SURJECTION = prove
 (`!m j l. &1 <= m /\ &0 <= j /\ j < m /\ degeneracy_valid (m - &1) l
           ==> degeneracy_valid m (insert_degeneracy j l) /\
               degeneracy_length (insert_degeneracy j l) =
               degeneracy_length l + &1 /\
               degeneracy_surjection m (insert_degeneracy j l) =
               compose_monotone (degeneracy_surjection (m - &1) l)
                 (degeneracy_monotone (m - &1) j)`,
  GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC degeneracy_INDUCT THEN
  X_GEN_TAC `k:int list` THEN
  REWRITE_TAC[insert_degeneracy; degeneracy_length; list_length;
    LENGTH_INSERT_INDEX; GSYM INT_OF_NUM_SUC] THEN
  REWRITE_TAC[GSYM list_length] THEN
  STRIP_TAC THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[DEGENERACY_VALID_PAIRWISE; GSYM ALL_MEM]
    (ASSUME `degeneracy_valid (m - &1) (Dgop k)`)) THEN
  SUBGOAL_THEN `degeneracy_valid m (Dgop (insert_index j k))`
    ASSUME_TAC THENL
   [REWRITE_TAC[DEGENERACY_VALID_PAIRWISE; GSYM ALL_MEM] THEN
    ASM_SIMP_TAC[PAIRWISE_INSERT_INDEX; MEM_INSERT_INDEX] THEN
    X_GEN_TAC `x:int` THEN
    MP_TAC(SPEC `x:int` (ASSUME `!x. MEM x k ==> &0 <= x
      /\ x < m - &1`)) THEN
    MP_TAC(SPEC `x - &1` (ASSUME `!x. MEM x k
      ==> &0 <= x /\ x < m - &1`)) THEN
    MAP_EVERY (fun tm -> ASM_CASES_TAC tm THEN
      POP_ASSUM(fun th -> REWRITE_TAC[th])) [`MEM (x:int) k`;
        `MEM (x - &1) k`] THEN
    ASM_ARITH_TAC;
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `degeneracy_monotone (m - &1) j =
                degeneracy_surjection m (Dgop [j])` SUBST1_TAC THENL
   [REWRITE_TAC[DEGENERACY_MONOTONE_SURJECTION; INT_SUB_ADD];
     ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= m - &1 /\ &0 <= m` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`m - &1`; `k:int list`] DEGENERACY_SURJECTION) THEN
  ASM_REWRITE_TAC[INT_SUB_ADD] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`m:int`; `[j:int]`] DEGENERACY_SURJECTION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[DEGENERACY_VALID_PAIRWISE; PAIRWISE; ALL];
    ALL_TAC] THEN
  REWRITE_TAC[list_length; LENGTH; GSYM ONE; MEM] THEN
  REWRITE_TAC[GSYM list_length] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`m:int`; `insert_index j k`] DEGENERACY_SURJECTION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC MONOTONE_SURJECTION_EQ THEN
  EXISTS_TAC `m - list_length (insert_index j k)` THEN
  EXISTS_TAC `(m - &1) - list_length (k:int list)` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MONOTONE_LIST_COMPOSE THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SURJECTIVE_ONTO_COMPOSE THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[COMPOSE_MONOTONE_EL] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_EQ; GSYM list_length] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `t:num` THEN
  MP_TAC(SPECL [`degeneracy_surjection (m - &1) (Dgop k)`;
    `degeneracy_surjection m (Dgop [j])`; `t:num`]
    REPEATS_AT_COMPOSE_SURJECTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[MEM_INSERT_INDEX] THEN
  MP_TAC(SPECL [`m:int`; `[j:int]`] DEGENERACY_SURJECTION_EL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[LT_SUC] THEN
  SUBGOAL_THEN `&t < m <=> t < num_of_int m` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN
     ASM_SIMP_TAC[INT_OF_NUM_OF_INT];
    ALL_TAC] THEN
  ASM_CASES_TAC `t < num_of_int m` THEN ASM_REWRITE_TAC[] THENL
   [ASM_SIMP_TAC[LT_IMP_LE] THEN REWRITE_TAC[FILTER] THEN
    COND_CASES_TAC THEN REWRITE_TAC[LENGTH; GSYM ONE; INT_SUB_RZERO;
      NUM_OF_INT_OF_NUM] THEN
    (SUBGOAL_THEN `&(num_of_int (&t - &1)) = &t - &1` SUBST1_TAC THENL
      [MATCH_MP_TAC INT_OF_NUM_OF_INT THEN
        ASM_ARITH_TAC; ALL_TAC] ORELSE
     ALL_TAC);
    ALL_TAC] THEN
  MP_TAC(SPEC `&t:int` (ASSUME `!x. MEM x k ==> &0 <= x
    /\ x < m - &1`)) THEN
  MP_TAC(SPEC `&t - &1` (ASSUME `!x. MEM x k
    ==> &0 <= x /\ x < m - &1`)) THEN
  MAP_EVERY (fun tm -> ASM_CASES_TAC tm THEN
    POP_ASSUM(fun th -> REWRITE_TAC[th]))
    [`MEM (&t:int) k`; `MEM (&t - &1) k`] THEN
  ASM_ARITH_TAC);;

(* the values of a monotone list into [n] are below n + 1, and n is
   nonnegative *)
let MONOTONE_LIST_RANGE = prove
 (`!n mu. monotone_list n mu
          ==> &0 <= n /\ ALL (\i. &0 <= i /\ i < n + &1) mu`,
  REPEAT GEN_TAC THEN REWRITE_TAC[monotone_list] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `ALL (\v. &0 <= v /\ v <= n) (mu:int list)` THEN
    UNDISCH_TAC `~(mu:int list = [])` THEN
    STRUCT_CASES_TAC(ISPEC `mu:int list` list_CASES) THEN
    REWRITE_TAC[ALL; NOT_CONS_NIL] THEN INT_ARITH_TAC;
    UNDISCH_TAC `ALL (\v. &0 <= v /\ v <= n) (mu:int list)` THEN
    MATCH_MP_TAC MONO_ALL THEN INT_ARITH_TAC]);;

(* the surjection of the identity degeneracy is the identity *)
let DEGENERACY_SURJECTION_IDENTITY = prove
 (`!m. degeneracy_surjection m (Dgop []) = identity_monotone m`,
  REWRITE_TAC[degeneracy_surjection; identity_monotone; FILTER;
    list_length; LENGTH; INT_SUB_RZERO]);;

(* (h) the surjection of a composite of degeneracies *)
let DEGENERACY_SURJECTION_COMPOSE = prove
 (`!m j k. &0 <= m /\ degeneracy_valid m j /\
           degeneracy_valid (m - degeneracy_length j) k
           ==> degeneracy_valid m (compose_degeneracies j k) /\
               degeneracy_length (compose_degeneracies j k) =
               degeneracy_length j + degeneracy_length k /\
               degeneracy_surjection m (compose_degeneracies j k) =
               compose_monotone
                 (degeneracy_surjection (m - degeneracy_length j) k)
                 (degeneracy_surjection m j)`,
  SUBGOAL_THEN
   `!l m k. &0 <= m /\ degeneracy_valid m (Dgop l) /\
            degeneracy_valid (m - list_length l) k
            ==> degeneracy_valid m (compose_degeneracies (Dgop l) k) /\
                degeneracy_length (compose_degeneracies (Dgop l) k) =
                list_length l + degeneracy_length k /\
                degeneracy_surjection m (compose_degeneracies
                  (Dgop l) k) =
                compose_monotone
                  (degeneracy_surjection (m - list_length l) k)
                  (degeneracy_surjection m (Dgop l))`
    ASSUME_TAC THENL
   [ALL_TAC;
    REPEAT GEN_TAC THEN
    STRUCT_CASES_TAC(SPEC `j:degeneracy` DGOP_CASES) THEN
    REWRITE_TAC[degeneracy_length] THEN
      FIRST_X_ASSUM MATCH_ACCEPT_TAC] THEN
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[COMPOSE_DEGENERACIES; list_length; LENGTH;
     INT_SUB_RZERO;
      INT_ADD_LID; DEGENERACY_SURJECTION_IDENTITY] THEN
    REPEAT GEN_TAC THEN
      STRUCT_CASES_TAC(SPEC `k:degeneracy` DGOP_CASES) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`m:int`; `l:int list`] DEGENERACY_SURJECTION) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP
      COMPOSE_MONOTONE_IDENTITY) THEN
    ASM_REWRITE_TAC[INT_ARITH `(m + &1) - &1 = m`; degeneracy_length;
      list_length; LENGTH; INT_ADD_LID] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[DEGENERACY_VALID_PAIRWISE; PAIRWISE; ALL] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `degeneracy_valid (m - &1) (Dgop t) /\ &0 <= m - &1 /\
                list_length (CONS (h:int) t) = list_length t + &1`
    STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[DEGENERACY_VALID_PAIRWISE; list_length; LENGTH;
      GSYM INT_OF_NUM_SUC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ALL_TAC; ASM_ARITH_TAC] THEN
    UNDISCH_TAC `ALL (\b. b < h) t` THEN
    UNDISCH_TAC `ALL (\x. &0 <= x /\ x < m) t` THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN
    REPEAT STRIP_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[IMP_CONJ]) THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `x:int`)) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`m - &1`; `k:degeneracy`]) THEN
  ASM_REWRITE_TAC[INT_ARITH `m - (t + &1) = (m - &1) - t`] THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `degeneracy_valid (m - list_length (CONS (h:int)
     t)) k` THEN
    ASM_REWRITE_TAC[INT_ARITH `m - (t + &1) = (m - &1) - t`];
    ALL_TAC] THEN
  REWRITE_TAC[compose_degeneracies; ITLIST] THEN
  REWRITE_TAC[GSYM compose_degeneracies] THEN
  SPEC_TAC(`compose_degeneracies (Dgop t) k`,`c:degeneracy`) THEN
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= m /\ &0 <= h /\ h < m` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`m:int`; `h:int`; `c:degeneracy`]
    INSERT_DEGENERACY_SURJECTION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`m:int`; `h:int`; `Dgop t`]
    INSERT_DEGENERACY_SURJECTION) THEN
  ASM_REWRITE_TAC[insert_degeneracy] THEN
  ASM_SIMP_TAC[INSERT_INDEX_HEAD] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [INT_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[INT_ARITH `m - (t + &1) = (m - &1) - t`] THEN
  MATCH_MP_TAC COMPOSE_MONOTONE_ASSOC THEN
  REWRITE_TAC[DEGENERACY_MONOTONE_SURJECTION; INT_SUB_ADD] THEN
  MP_TAC(SPECL [`m - &1`; `t:int list`] DEGENERACY_SURJECTION) THEN
  ASM_REWRITE_TAC[INT_SUB_ADD] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`m:int`; `[h:int]`] DEGENERACY_SURJECTION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[DEGENERACY_VALID_PAIRWISE; PAIRWISE; ALL] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[list_length; LENGTH; GSYM ONE] THEN
  DISCH_THEN(MP_TAC o MATCH_MP MONOTONE_LIST_RANGE o CONJUNCT1) THEN
  SIMP_TAC[INT_SUB_ADD]);;

(* a valid degeneracy operator is determined by its surjection: it is the
   list of the repeats of the surjection, by (g) *)
let DEGENERACY_SURJECTION_INJECTIVE = prove
 (`!m d e. &0 <= m /\ degeneracy_valid m d /\ degeneracy_valid m e /\
           degeneracy_surjection m d = degeneracy_surjection m e
           ==> d = e`,
  GEN_TAC THEN REPEAT(MATCH_MP_TAC degeneracy_INDUCT THEN GEN_TAC) THEN
  STRIP_TAC THEN REWRITE_TAC[injectivity "degeneracy"] THEN
  MP_TAC(SPECL [`m:int`; `a:int list`] DEGENERACY_SURJECTION) THEN
  MP_TAC(SPECL [`m:int`; `a':int list`] DEGENERACY_SURJECTION) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

(* (h) compose_degeneracies is associative on valid degeneracies *)
let COMPOSE_DEGENERACIES_ASSOC = prove
 (`!m j c r.
     &0 <= m /\ degeneracy_valid m j /\
     degeneracy_valid (m - degeneracy_length j) c /\
     degeneracy_valid (m - degeneracy_length j - degeneracy_length c) r
     ==> compose_degeneracies j (compose_degeneracies c r) =
         compose_degeneracies (compose_degeneracies j c) r`,
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(SPEC `j:degeneracy` DGOP_CASES) THEN
  STRUCT_CASES_TAC(SPEC `c:degeneracy` DGOP_CASES) THEN
  REWRITE_TAC[degeneracy_length] THEN
  STRIP_TAC THEN MATCH_MP_TAC DEGENERACY_SURJECTION_INJECTIVE THEN
  EXISTS_TAC `m:int` THEN
  MP_TAC(SPECL [`m:int`; `l:int list`] DEGENERACY_SURJECTION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MONOTONE_LIST_RANGE) THEN
  MP_TAC(SPECL [`m - list_length (l:int list)`; `l':int list`]
    DEGENERACY_SURJECTION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`m - list_length (l:int list)`; `Dgop l'`;
    `r:degeneracy`]
    DEGENERACY_SURJECTION_COMPOSE) THEN
  ASM_REWRITE_TAC[degeneracy_length] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`m:int`; `Dgop l`; `Dgop l'`]
    DEGENERACY_SURJECTION_COMPOSE) THEN
  ASM_REWRITE_TAC[degeneracy_length] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`m:int`; `Dgop l`; `compose_degeneracies (Dgop l') r`]
    DEGENERACY_SURJECTION_COMPOSE) THEN
  ASM_REWRITE_TAC[degeneracy_length] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`m:int`; `compose_degeneracies (Dgop l) (Dgop l')`;
    `r:degeneracy`] DEGENERACY_SURJECTION_COMPOSE) THEN
  ASM_REWRITE_TAC[INT_ARITH `m - (j + c) = (m - j) - c`] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC COMPOSE_MONOTONE_ASSOC THEN ASM_REWRITE_TAC[]);;

(* the values t - #{j in l | j < t} of the surjection of a degeneracy go up
   by one at t exactly when t is not in l *)
let COUNT_BELOW_STEP = prove
 (`!l x. PAIRWISE (\a b. b < a) l
         ==> (x + &1) - list_length (FILTER (\j. j < x + &1) l) =
             (x - list_length (FILTER (\j. j < x) l)) +
             (if MEM x l then &0 else &1)`,
  REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[list_length; LENGTH_FILTER_LT_SUC] THEN
  COND_CASES_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN
    INT_ARITH_TAC);;

(* so these values never decrease *)
let COUNT_BELOW_MONO = prove
 (`!l a b. PAIRWISE (\a b. b < a) l /\ a <= b
           ==> a - list_length (FILTER (\j. j < a) l) <=
               b - list_length (FILTER (\j. j < b) l)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!d. a - list_length (FILTER (\j. j < a) l) <=
                    (a + &d) - list_length (FILTER (\j. j < a + &d) l)`
    MP_TAC THENL
   [INDUCT_TAC THEN REWRITE_TAC[INT_ADD_RID; INT_LE_REFL] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_SUC; INT_ADD_ASSOC] THEN
    ASM_SIMP_TAC[COUNT_BELOW_STEP] THEN POP_ASSUM MP_TAC THEN
    COND_CASES_TAC THEN INT_ARITH_TAC;
    DISCH_THEN(MP_TAC o SPEC `num_of_int (b - a)`) THEN
    ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_SUB_LE] THEN
    REWRITE_TAC[INT_ARITH `a + b - a:int = b`]]);;

(* the face map delta_i : [n - 1] -> [n]: its length, its values, and the
   values it takes, all but i *)
let FACE_MONOTONE_PROPERTIES = prove
 (`!n i. &0 <= i /\ i <= n
         ==> list_length (face_monotone n i) = n /\
             (!t. &0 <= t /\ t < n
                  ==> list_nth (face_monotone n i) t =
                      if t < i then t else t + &1) /\
             (!s. MEM s (face_monotone n i) <=>
                  &0 <= s /\ s <= n /\ ~(s = i)) /\
             (&1 <= n ==> monotone_list n (face_monotone n i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= n` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[face_monotone; LIST_INIT_PROPERTIES] THEN CONJ_TAC THENL
   [GEN_TAC THEN EQ_TAC THEN STRIP_TAC THENL
     [ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_ARITH_TAC;
      EXISTS_TAC `if s < i then s else s - &1` THEN
      REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_TAC THEN REWRITE_TAC[MONOTONE_LIST_INT] THEN
  ASM_SIMP_TAC[LIST_INIT_PROPERTIES] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_ARITH_TAC;
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `&0 <= j /\ i' < n` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ASM_SIMP_TAC[LIST_INIT_PROPERTIES]] THEN
    REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC]);;

(* the elements of list_filter_map *)
let MEM_LIST_FILTER_MAP = prove
 (`!(f:A->B option) l y.
     MEM y (list_filter_map f l) <=> ?x. MEM x l /\ f x = SOME y`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
    REWRITE_TAC[list_filter_map; MEM] THEN
  GEN_TAC THEN MP_TAC(ISPEC `(f:A->B option) h` (cases "option")) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(ONCE_DEPTH_CONV MATCH_CONV) THEN
  ASM_REWRITE_TAC[MEM; option_DISTINCT; option_INJ] THEN
  ASM_MESON_TAC[option_DISTINCT; option_INJ]);;

(* the elements of a list with c removed and the elements above c lowered
   by one *)
let MEM_LOWER_ABOVE = prove
 (`!l c y.
     MEM y (list_filter_map (\x. if x = c then NONE
                                 else if x > c then SOME (x - &1)
                                 else SOME x) l) <=>
     MEM y l /\ y < c \/ c <= y /\ MEM (y + &1) l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MEM_LIST_FILTER_MAP] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `x:int` MP_TAC) THEN
    REPEAT COND_CASES_TAC THEN
    REWRITE_TAC[option_DISTINCT; option_INJ] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
    ASM_REWRITE_TAC[INT_SUB_ADD] THEN ASM_ARITH_TAC;
    STRIP_TAC THENL
     [EXISTS_TAC `y:int`; EXISTS_TAC `y + &1`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT COND_CASES_TAC THEN
    REWRITE_TAC[option_DISTINCT; option_INJ] THEN ASM_ARITH_TAC]);;

(* removing c from a strictly decreasing list and lowering the elements
   above c by one: the result is strictly decreasing, has one element less
   when c was in the list, and is a MAP when c was not *)
let LOWER_ABOVE_PROPERTIES = prove
 (`!l c.
     PAIRWISE (\a b. b < a) l
     ==> PAIRWISE (\a b. b < a)
           (list_filter_map (\x. if x = c then NONE
                                 else if x > c then SOME (x - &1)
                                 else SOME x) l) /\
         LENGTH (list_filter_map (\x. if x = c then NONE
                                      else if x > c then SOME (x - &1)
                                      else SOME x) l) +
         (if MEM c l then 1 else 0) = LENGTH l /\
         (~MEM c l
          ==> MAP (\x. if x > c then x - &1 else x) l =
              list_filter_map (\x. if x = c then NONE
                                   else if x > c then SOME (x - &1)
                                   else SOME x) l)`,
  GEN_TAC THEN GEN_TAC THEN SPEC_TAC(`l:int list`,`l:int list`) THEN
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[list_filter_map; PAIRWISE; MEM; LENGTH; MAP] THENL
   [ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!y. MEM y t ==> y < h` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ALL_MEM]; ALL_TAC] THEN
  ASM_CASES_TAC `h:int = c` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN `~MEM (c:int) t` ASSUME_TAC THENL
     [ASM_MESON_TAC[INT_LT_REFL]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC(ONCE_DEPTH_CONV MATCH_CONV) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `LENGTH (list_filter_map (\x. if x = c then NONE
                    else if x > c then SOME (x - &1) else SOME x) t) +
                 (if MEM c t then 1 else 0) = LENGTH t` THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(c:int = h)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(if h = c then NONE else if h > c then SOME (h - &1) else SOME h) =
    SOME (if h > c then h - &1 else h)`
    ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[LIST_FILTER_MAP_SOME] THEN
  ASM_REWRITE_TAC[PAIRWISE; LENGTH; CONS_11] THEN REPEAT CONJ_TAC THENL
   [ALL_TAC;
    UNDISCH_TAC `LENGTH (list_filter_map (\x. if x = c then NONE
                    else if x > c then SOME (x - &1) else SOME x) t) +
                 (if MEM c t then 1 else 0) = LENGTH t` THEN
    ARITH_TAC] THEN
  REWRITE_TAC[GSYM ALL_MEM; MEM_LOWER_ABOVE] THEN X_GEN_TAC `y:int` THEN
  MP_TAC(SPEC `y:int` (ASSUME `!y:int. MEM y t ==> y < h`)) THEN
  MP_TAC(SPEC `y + &1` (ASSUME `!y:int. MEM y t ==> y < h`)) THEN
  MAP_EVERY (fun tm -> ASM_CASES_TAC tm THEN
    POP_ASSUM(fun th -> REWRITE_TAC[th]))
    [`MEM (y:int) t`; `MEM (y + &1) t`] THEN
  COND_CASES_TAC THEN ASM_ARITH_TAC);;

(* lowering the values above a missed value keeps the repeats *)
let LOWER_MONOTONE_REPEATS = prove
 (`!v mu t. ~MEM v mu
            ==> (repeats_at (lower_monotone v mu) t
              <=> repeats_at mu t)`,
  REWRITE_TAC[repeats_at; lower_monotone; LENGTH_MAP] THEN
  REPEAT STRIP_TAC THEN
    ASM_CASES_TAC `SUC t < LENGTH (mu:int list)` THEN
  ASM_SIMP_TAC[EL_MAP; ARITH_RULE `SUC t < n ==> t < n`] THEN
  SUBGOAL_THEN `~(EL t mu = v)
    /\ ~(EL (SUC t) (mu:int list) = v)` MP_TAC
  THENL
   [ASM_MESON_TAC[MEM_EL; ARITH_RULE `SUC t < n
     ==> t < n`]; ALL_TAC] THEN
  REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC);;

(* lowering the values above v, of a list that takes every value of
   [0, k] but v, gives a surjection onto [k - 1] *)
let LOWER_MONOTONE_SURJECTIVE = prove
 (`!v k mu. &0 <= v /\ v <= k /\
            (!w. &0 <= w /\ w <= k /\ ~(w = v) ==> MEM w mu)
            ==> surjective_onto (k - &1) (lower_monotone v mu)`,
  REWRITE_TAC[surjective_onto; lower_monotone; MEM_MAP] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `w:int` THEN
    STRIP_TAC THEN
  ASM_CASES_TAC `w < v:int` THENL
   [EXISTS_TAC `w:int`; EXISTS_TAC `w + &1`] THEN
  (CONJ_TAC THENL
    [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
     COND_CASES_TAC THEN ASM_ARITH_TAC]));;

(* the repeats of pi_K o delta_i, for K = l strictly decreasing *)
let FACE_DEGENERACY_REPEATS = prove
 (`!n l i t.
     &1 <= n /\ &0 <= i /\ i <= n /\ PAIRWISE (\a b. b < a) l
     ==> (repeats_at (compose_monotone (degeneracy_surjection
       n (Dgop l))
                        (face_monotone n i)) t <=>
          &t + &1 < n /\
          (&t + &1 < i /\ MEM (&t) l \/
           &t + &1 = i /\ MEM (&t) l /\ MEM i l \/
           i <= &t /\ MEM (&t + &1) l))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:int`; `i:int`] FACE_MONOTONE_PROPERTIES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[REPEATS_AT_INT; COMPOSE_MONOTONE_INT] THEN
  ASM_CASES_TAC `&t + &1 < n` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 <= &t /\ &t < n
    /\ &0 <= &t + &1` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[INT_POS] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[COMPOSE_MONOTONE_INT] THEN
  REWRITE_TAC[degeneracy_surjection] THEN
  SUBGOAL_THEN `&0 <= n + &1` ASSUME_TAC THENL
    [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`n + &1`;
    `\t. t - list_length (FILTER (\j. j < t) l)`]
      LIST_INIT_PROPERTIES) THEN
  DISCH_THEN(fun th -> MP_TAC(CONJUNCT1(CONJUNCT2 th))) THEN
  DISCH_THEN(fun th ->
    W(fun (_,w) ->
      let ts = find_terms (fun t -> is_comb t && is_comb(rator t) &&
        fst(strip_comb t) = `list_nth:int list->int->int`) w in
      MAP_EVERY (fun t -> MP_TAC(PART_MATCH (lhand o rand) th
        t)) ts)) THEN
  REPEAT(ANTS_TAC THENL
   [REPEAT COND_CASES_TAC THEN
     ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC]) THEN
  MP_TAC(SPECL [`l:int list`; `&t:int`] COUNT_BELOW_STEP) THEN
  MP_TAC(SPECL [`l:int list`; `&t + &1`] COUNT_BELOW_STEP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  ASM_CASES_TAC `&t + &1 < i` THENL
   [ASM_SIMP_TAC[INT_ARITH `t + &1 < i ==> t < i`] THEN
    COND_CASES_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `&t + &1 = i` THENL
   [FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
    ASM_REWRITE_TAC[INT_ARITH `t < t + &1 /\ ~(t + &1 < t + &1)`] THEN
    REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[INT_ARITH `~(t + &1 < i) /\ ~(t + &1 = i)
    ==> ~(t < i) /\ i <= t`] THEN
  COND_CASES_TAC THEN ASM_ARITH_TAC);;

(* (i) the surjection of face_of_degeneracy *)
let DEGENERACY_SURJECTION_FACE = prove
 (`!n k i k' r.
     degeneracy_valid n k /\ &1 <= n /\ &0 <= i /\ i <= n /\
     face_of_degeneracy i k = (k',r)
     ==> degeneracy_valid (n - &1) k' /\
         (r = NONE
          ==> degeneracy_length k' = degeneracy_length k - &1 /\
              compose_monotone (degeneracy_surjection n k)
                (face_monotone n i) =
              degeneracy_surjection (n - &1) k') /\
         (!i'. r = SOME i'
               ==> degeneracy_length k' = degeneracy_length k /\
                   &0 <= i' /\ i' <= n - degeneracy_length k /\
                   &1 <= n - degeneracy_length k /\
                   compose_monotone (degeneracy_surjection n k)
                     (face_monotone n i) =
                   compose_monotone
                     (face_monotone (n - degeneracy_length k) i')
                     (degeneracy_surjection (n - &1) k'))`,
  GEN_TAC THEN MATCH_MP_TAC degeneracy_INDUCT THEN
    X_GEN_TAC `l:int list` THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[degeneracy_length] THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[DEGENERACY_VALID_PAIRWISE; GSYM ALL_MEM]
    (ASSUME `degeneracy_valid n (Dgop l)`)) THEN
  SUBGOAL_THEN `&0 <= n` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`n:int`; `l:int list`] DEGENERACY_SURJECTION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`n:int`; `i:int`] FACE_MONOTONE_PROPERTIES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `p = degeneracy_surjection n (Dgop l)` THEN
  ABBREV_TAC `q = compose_monotone p (face_monotone n i)` THEN
  (* the values of p *)
  SUBGOAL_THEN
   `!s. &0 <= s /\ s <= n
        ==> list_nth p s = s - list_length (FILTER (\j. j < s)
          (l:int list))`
    ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "p" THEN
    REWRITE_TAC[degeneracy_surjection] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) (CONJUNCT1(CONJUNCT2
      (SPEC_ALL LIST_INIT_PROPERTIES))) o lhand o snd) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!v. MEM v (p:int list) <=>
                    ?s. &0 <= s /\ s <= n /\ v = list_nth p s`
    ASSUME_TAC THENL
   [GEN_TAC THEN EQ_TAC THENL
     [REWRITE_TAC[MEM_EXISTS_EL] THEN STRIP_TAC THEN
      EXISTS_TAC `&i':int` THEN
      ASM_REWRITE_TAC[LIST_NTH_OF_NUM; INT_POS] THEN
      UNDISCH_TAC `i' < LENGTH (p:int list)` THEN
      UNDISCH_TAC `list_length (p:int list) = n + &1` THEN
      REWRITE_TAC[list_length; GSYM INT_OF_NUM_LT] THEN INT_ARITH_TAC;
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC LIST_NTH_MEM THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v. MEM v (q:int list) <=>
        ?s. &0 <= s /\ s <= n /\ ~(s = i)
          /\ v = list_nth (p:int list) s`
    ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN REWRITE_TAC[compose_monotone; MEM_MAP] THEN
    REWRITE_TAC[ASSUME `!s. MEM s (face_monotone n i) <=>
                            &0 <= s /\ s <= n /\ ~(s = i)`] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `monotone_list (n - list_length (l:int list)) q /\
                list_length q = n`
    STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN REWRITE_TAC[COMPOSE_MONOTONE_INT] THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    MATCH_MP_TAC MONOTONE_LIST_COMPOSE THEN
    ASM_REWRITE_TAC[INT_ARITH `(n + &1) - &1 = n`];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 - list_length (FILTER (\j. j < &0) (l:int list)) = &0
    /\
                n - list_length (FILTER (\j. j < n)
                  l) = n - list_length l`
    STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `FILTER (\j. j < &0) l = []
     /\ FILTER (\j. j < n) l = l`
      (fun th -> REWRITE_TAC[th; list_length; LENGTH] THEN
        INT_ARITH_TAC) THEN
    REWRITE_TAC[FILTER_EQ_NIL_ALL] THEN CONJ_TAC THENL
     [ALL_TAC; MATCH_MP_TAC FILTER_ALL_EQ] THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[INT_NOT_LT];
    ALL_TAC] THEN
  UNDISCH_TAC `face_of_degeneracy i (Dgop l) = (k',r)` THEN
  REWRITE_TAC[FACE_OF_DEGENERACY_ALT] THEN
  ASM_CASES_TAC `MEM (i:int) l` THEN ASM_REWRITE_TAC[] THENL
   [(* the face is absorbed by the index i *)
    REWRITE_TAC[PAIR_EQ] THEN
    DISCH_THEN(CONJUNCTS_THEN (SUBST_ALL_TAC o SYM)) THEN
    REWRITE_TAC[option_DISTINCT; degeneracy_length] THEN
    MP_TAC(SPECL [`l:int list`; `i:int`] LOWER_ABOVE_PROPERTIES) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `k1 = list_filter_map (\x. if x = i then NONE
                       else if x > i then SOME (x - &1) else
                         SOME x) l` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `!y. MEM y k1 <=> MEM y l /\ y < i \/ i <= y /\ MEM (y + &1) l`
      ASSUME_TAC THENL
     [EXPAND_TAC "k1" THEN REWRITE_TAC[MEM_LOWER_ABOVE]; ALL_TAC] THEN
    SUBGOAL_THEN `degeneracy_valid (n - &1) (Dgop k1)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[DEGENERACY_VALID_PAIRWISE; GSYM ALL_MEM] THEN
      X_GEN_TAC `y:int` THEN
      MP_TAC(SPEC `i:int` (ASSUME `!x. MEM x l ==> &0 <= x
        /\ x < n`)) THEN
      MP_TAC(SPEC `y:int` (ASSUME `!x. MEM x l ==> &0 <= x
        /\ x < n`)) THEN
      MP_TAC(SPEC `y + &1` (ASSUME `!x. MEM x l ==> &0 <= x
        /\ x < n`)) THEN
      MAP_EVERY (fun tm -> ASM_CASES_TAC tm THEN
        POP_ASSUM(fun th -> REWRITE_TAC[th]))
        [`MEM (y:int) l`; `MEM (y + &1) l`] THEN
      REWRITE_TAC[ASSUME `MEM (i:int) l`] THEN ASM_ARITH_TAC;
      ASM_REWRITE_TAC[]] THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `LENGTH (k1:int list) + 1 = LENGTH (l:int list)` THEN
      REWRITE_TAC[list_length; GSYM INT_OF_NUM_EQ;
        GSYM INT_OF_NUM_ADD] THEN
      INT_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPECL [`n - &1`; `k1:int list`] DEGENERACY_SURJECTION) THEN
    ASM_REWRITE_TAC[INT_SUB_ADD; INT_SUB_LE] THEN STRIP_TAC THEN
    MATCH_MP_TAC MONOTONE_SURJECTION_EQ THEN
    EXISTS_TAC `n - list_length (l:int list)` THEN
    EXISTS_TAC `(n - &1) - list_length (k1:int list)` THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[surjective_onto] THEN X_GEN_TAC `v:int` THEN
       STRIP_TAC THEN
      SUBGOAL_THEN `MEM v (p:int list)` MP_TAC THENL
       [UNDISCH_TAC `surjective_onto (n - list_length (l:int
         list)) p` THEN
        REWRITE_TAC[surjective_onto] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `s:int`
        STRIP_ASSUME_TAC) THEN
      ASM_CASES_TAC `s:int = i` THENL
       [EXISTS_TAC `i + &1` THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
        STRIP_ASSUME_TAC(MATCH_MP (ASSUME `!x. MEM x l
          ==> &0 <= x /\ x < n`)
          (ASSUME `MEM (i:int) l`)) THEN
        SUBGOAL_THEN `&0 <= i + &1 /\ i + &1 <= n /\ ~(i + &1 = i)`
          STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
        ASM_SIMP_TAC[COUNT_BELOW_STEP] THEN INT_ARITH_TAC;
        EXISTS_TAC `s:int` THEN ASM_REWRITE_TAC[]];
      REWRITE_TAC[GSYM INT_OF_NUM_EQ; GSYM list_length] THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    X_GEN_TAC `t:num` THEN
    MP_TAC(SPECL [`n:int`; `l:int list`; `i:int`; `t:num`]
      FACE_DEGENERACY_REPEATS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `i:int` (ASSUME `!x. MEM x l ==> &0 <= x
      /\ x < n`)) THEN
    MP_TAC(SPEC `&t:int` (ASSUME `!x. MEM x l ==> &0 <= x
      /\ x < n`)) THEN
    MP_TAC(SPEC `&t + &1` (ASSUME `!x. MEM x l ==> &0 <= x
      /\ x < n`)) THEN
    MAP_EVERY (fun tm -> ASM_CASES_TAC tm THEN
      POP_ASSUM(fun th -> REWRITE_TAC[th]))
      [`MEM (&t:int) l`; `MEM (&t + &1) l`] THEN
    REWRITE_TAC[ASSUME `MEM (i:int) l`] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `i > &0 /\ MEM (i - &1) l` THEN ASM_REWRITE_TAC[] THENL
   [(* the face is absorbed by the index i - 1 *)
    REWRITE_TAC[PAIR_EQ] THEN
    DISCH_THEN(CONJUNCTS_THEN (SUBST_ALL_TAC o SYM)) THEN
    REWRITE_TAC[option_DISTINCT; degeneracy_length] THEN
    STRIP_ASSUME_TAC(ASSUME `i > &0 /\ MEM (i - &1) l`) THEN
    MP_TAC(SPECL [`l:int list`; `i - &1`] LOWER_ABOVE_PROPERTIES) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `k1 = list_filter_map (\x. if x = i - &1 then NONE
                       else if x > i - &1 then SOME (x - &1) else
                         SOME x) l` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `!y. MEM y k1 <=>
          MEM y l /\ y < i - &1 \/ i - &1 <= y /\ MEM (y + &1) l`
      ASSUME_TAC THENL
     [EXPAND_TAC "k1" THEN REWRITE_TAC[MEM_LOWER_ABOVE]; ALL_TAC] THEN
    SUBGOAL_THEN `degeneracy_valid (n - &1) (Dgop k1)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[DEGENERACY_VALID_PAIRWISE; GSYM ALL_MEM] THEN
      X_GEN_TAC `y:int` THEN
      MP_TAC(SPEC `i - &1` (ASSUME `!x. MEM x l ==> &0 <= x
        /\ x < n`)) THEN
      MP_TAC(SPEC `y:int` (ASSUME `!x. MEM x l ==> &0 <= x
        /\ x < n`)) THEN
      MP_TAC(SPEC `y + &1` (ASSUME `!x. MEM x l ==> &0 <= x
        /\ x < n`)) THEN
      MAP_EVERY (fun tm -> ASM_CASES_TAC tm THEN
        POP_ASSUM(fun th -> REWRITE_TAC[th]))
        [`MEM (y:int) l`; `MEM (y + &1) l`] THEN
      REWRITE_TAC[ASSUME `MEM (i - &1) l`] THEN ASM_ARITH_TAC;
      ASM_REWRITE_TAC[]] THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `LENGTH (k1:int list) + 1 = LENGTH (l:int list)` THEN
      REWRITE_TAC[list_length; GSYM INT_OF_NUM_EQ;
        GSYM INT_OF_NUM_ADD] THEN
      INT_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPECL [`n - &1`; `k1:int list`] DEGENERACY_SURJECTION) THEN
    ASM_REWRITE_TAC[INT_SUB_ADD; INT_SUB_LE] THEN STRIP_TAC THEN
    MATCH_MP_TAC MONOTONE_SURJECTION_EQ THEN
    EXISTS_TAC `n - list_length (l:int list)` THEN
    EXISTS_TAC `(n - &1) - list_length (k1:int list)` THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[surjective_onto] THEN X_GEN_TAC `v:int` THEN
       STRIP_TAC THEN
      SUBGOAL_THEN `MEM v (p:int list)` MP_TAC THENL
       [UNDISCH_TAC `surjective_onto (n - list_length (l:int
         list)) p` THEN
        REWRITE_TAC[surjective_onto] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `s:int`
        STRIP_ASSUME_TAC) THEN
      ASM_CASES_TAC `s:int = i` THENL
       [EXISTS_TAC `i - &1` THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
        SUBGOAL_THEN `&0 <= i - &1 /\ i - &1 <= n /\ ~(i - &1 = i)`
          STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
        MP_TAC(SPECL [`l:int list`; `i - &1`] COUNT_BELOW_STEP) THEN
        ASM_SIMP_TAC[INT_SUB_ADD] THEN INT_ARITH_TAC;
        EXISTS_TAC `s:int` THEN ASM_REWRITE_TAC[]];
      REWRITE_TAC[GSYM INT_OF_NUM_EQ; GSYM list_length] THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    X_GEN_TAC `t:num` THEN
    MP_TAC(SPECL [`n:int`; `l:int list`; `i:int`; `t:num`]
      FACE_DEGENERACY_REPEATS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `&t:int` (ASSUME `!x. MEM x l ==> &0 <= x
      /\ x < n`)) THEN
    MP_TAC(SPEC `&t + &1` (ASSUME `!x. MEM x l ==> &0 <= x
      /\ x < n`)) THEN
    ASM_CASES_TAC `&t + &1 = i` THENL
     [FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
      REWRITE_TAC[ASSUME `~MEM (&t + &1) l`] THEN
      REWRITE_TAC[INT_ARITH `(t + &1) - &1 = t`] THEN
      ASM_CASES_TAC `MEM (&t:int) l` THEN
      POP_ASSUM(fun th -> REWRITE_TAC[th]) THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    MAP_EVERY (fun tm -> ASM_CASES_TAC tm THEN
      POP_ASSUM(fun th -> REWRITE_TAC[th]))
      [`MEM (&t:int) l`; `MEM (&t + &1) l`] THEN
    REWRITE_TAC[ASSUME `~MEM (i:int) l`] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  (* the face is not absorbed: q misses the value i' of p at i *)
  REWRITE_TAC[PAIR_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN (SUBST_ALL_TAC o SYM)) THEN
  REWRITE_TAC[option_DISTINCT; option_INJ; degeneracy_length] THEN
  MP_TAC(SPECL [`l:int list`; `i:int`] LOWER_ABOVE_PROPERTIES) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `k1 = list_filter_map (\x. if x = i then NONE
                     else if x > i then SOME (x - &1) else
                       SOME x) l` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!y. MEM y k1 <=> MEM y l /\ y < i \/ i <= y /\ MEM (y + &1) l`
    ASSUME_TAC THENL
   [UNDISCH_TAC `MAP (\x. if x > i then x - &1 else x) l = k1` THEN
    EXPAND_TAC "k1" THEN DISCH_TAC THEN REWRITE_TAC[MEM_LOWER_ABOVE];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y. MEM y l /\ y < i ==> y + &1 < i` ASSUME_TAC THENL
   [X_GEN_TAC `y:int` THEN STRIP_TAC THEN
    ASM_CASES_TAC `y + &1 = i` THENL [ALL_TAC; ASM_ARITH_TAC] THEN
    UNDISCH_TAC `~(i > &0 /\ MEM (i - &1) l)` THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[INT_ARITH `(y + &1) - &1 = y`] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(MATCH_MP (ASSUME `!x. MEM x l ==> &0 <= x /\ x < n`)
      (ASSUME `MEM (y:int) l`)) THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `degeneracy_valid (n - &1) (Dgop k1)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[DEGENERACY_VALID_PAIRWISE; GSYM ALL_MEM] THEN
    X_GEN_TAC `y:int` THEN
    MP_TAC(SPEC `y:int` (ASSUME `!y. MEM y l /\ y < i
      ==> y + &1 < i`)) THEN
    MP_TAC(SPEC `y:int` (ASSUME `!x. MEM x l ==> &0 <= x
      /\ x < n`)) THEN
    MP_TAC(SPEC `y + &1` (ASSUME `!x. MEM x l ==> &0 <= x
      /\ x < n`)) THEN
    MAP_EVERY (fun tm -> ASM_CASES_TAC tm THEN
      POP_ASSUM(fun th -> REWRITE_TAC[th]))
      [`MEM (y:int) l`; `MEM (y + &1) l`] THEN
    ASM_ARITH_TAC;
    ASM_REWRITE_TAC[]] THEN
  X_GEN_TAC `i':int` THEN DISCH_TAC THEN
  SUBGOAL_THEN `list_length (k1:int list) = list_length (l:int list)`
    ASSUME_TAC THENL
   [UNDISCH_TAC `LENGTH (k1:int list) + 0 = LENGTH (l:int list)` THEN
    REWRITE_TAC[list_length; ADD_CLAUSES] THEN SIMP_TAC[];
    ASM_REWRITE_TAC[]] THEN
  (* the values of p: monotone, and the steps at i - 1 and at i *)
  SUBGOAL_THEN `list_nth (p:int list) i = i'` ASSUME_TAC THENL
   [MP_TAC(SPEC `i:int` (ASSUME `!s. &0 <= s /\ s <= n
      ==> list_nth (p:int list) s = s - list_length (FILTER (\j.
        j < s) l)`)) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!a b. &0 <= a /\ a <= b /\ b <= n
                      ==> list_nth (p:int list) a <= list_nth
                        (p:int list) b`
    ASSUME_TAC THENL
   [UNDISCH_TAC `monotone_list (n - list_length (l:int list)) p` THEN
    REWRITE_TAC[MONOTONE_LIST_INT] THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= i' /\ i' <= n - list_length (l:int list)`
    STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `monotone_list (n - list_length (l:int list)) p` THEN
    REWRITE_TAC[MONOTONE_LIST_INT] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `i:int` o CONJUNCT1 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `i < n ==> list_nth (p:int list) (i + &1) = list_nth
    (p:int list) i + &1`
    ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(SPEC `i + &1` (ASSUME `!s. &0 <= s /\ s <= n
      ==> list_nth (p:int list) s = s - list_length (FILTER (\j.
        j < s) l)`)) THEN
    MP_TAC(SPEC `i:int` (ASSUME `!s. &0 <= s /\ s <= n
      ==> list_nth (p:int list) s = s - list_length (FILTER (\j.
        j < s) l)`)) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[COUNT_BELOW_STEP];
    ALL_TAC] THEN
  SUBGOAL_THEN `i > &0 ==> list_nth (p:int list) i = list_nth (p:int
    list) (i - &1) + &1`
    ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `~MEM (i - &1) l` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    MP_TAC(SPEC `i - &1` (ASSUME `!s. &0 <= s /\ s <= n
      ==> list_nth (p:int list) s = s - list_length (FILTER (\j.
        j < s) l)`)) THEN
    MP_TAC(SPEC `i:int` (ASSUME `!s. &0 <= s /\ s <= n
      ==> list_nth (p:int list) s = s - list_length (FILTER (\j.
        j < s) l)`)) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(SPECL [`l:int list`; `i - &1`] COUNT_BELOW_STEP) THEN
    ASM_REWRITE_TAC[INT_SUB_ADD];
    ALL_TAC] THEN
  SUBGOAL_THEN `~MEM (i':int) q` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq (concl th) &&
      rhs (concl th) = `list_nth (p:int list) s`)) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `list_nth (p:int list) i = i'`)) THEN
    ASM_CASES_TAC `s < i:int` THENL
     [MP_TAC(SPECL [`s:int`; `i - &1`] (ASSUME `!a b. &0 <= a
       /\ a <= b /\
        b <= n ==> list_nth (p:int list) a <= list_nth (p:int
          list) b`)) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      UNDISCH_TAC `i > &0 ==> list_nth (p:int list) i = list_nth (p:int
        list) (i - &1) + &1` THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
      INT_ARITH_TAC;
      MP_TAC(SPECL [`i + &1`; `s:int`] (ASSUME `!a b. &0 <= a
        /\ a <= b /\
        b <= n ==> list_nth (p:int list) a <= list_nth (p:int
          list) b`)) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      UNDISCH_TAC `i < n ==> list_nth (p:int list) (i + &1) = list_nth
        (p:int list) i + &1` THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
      INT_ARITH_TAC];
    ALL_TAC] THEN
  (* lowering q above i' gives the surjection of k1, by the principle *)
  MP_TAC(SPECL [`n - list_length (l:int list)`; `q:int list`; `i':int`]
    LOWER_MONOTONE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THEN
  AP_TERM_TAC THEN
  MP_TAC(SPECL [`n - &1`; `k1:int list`] DEGENERACY_SURJECTION) THEN
  ASM_REWRITE_TAC[INT_SUB_ADD; INT_SUB_LE] THEN STRIP_TAC THEN
  MATCH_MP_TAC MONOTONE_SURJECTION_EQ THEN
  EXISTS_TAC `n - list_length (l:int list) - &1` THEN
  EXISTS_TAC `(n - &1) - list_length (k1:int list)` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC LOWER_MONOTONE_SURJECTIVE THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `w:int` THEN STRIP_TAC THEN
    SUBGOAL_THEN `MEM w (p:int list)` MP_TAC THENL
     [UNDISCH_TAC `surjective_onto (n - list_length (l:int
       list)) p` THEN
      REWRITE_TAC[surjective_onto] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `s:int`
      STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `s:int` THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST_ALL_TAC THEN ASM_MESON_TAC[];
    REWRITE_TAC[GSYM INT_OF_NUM_EQ; GSYM list_length] THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `t:num` THEN ASM_SIMP_TAC[LOWER_MONOTONE_REPEATS] THEN
  EXPAND_TAC "q" THEN EXPAND_TAC "p" THEN
  MP_TAC(SPECL [`n:int`; `l:int list`; `i:int`; `t:num`]
    FACE_DEGENERACY_REPEATS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPEC `&t:int` (ASSUME `!y. MEM y l /\ y < i
    ==> y + &1 < i`)) THEN
  MP_TAC(SPEC `&t:int` (ASSUME `!x. MEM x l ==> &0 <= x /\ x < n`)) THEN
  MP_TAC(SPEC `&t + &1` (ASSUME `!x. MEM x l ==> &0 <= x
    /\ x < n`)) THEN
  MAP_EVERY (fun tm -> ASM_CASES_TAC tm THEN
    POP_ASSUM(fun th -> REWRITE_TAC[th]))
    [`MEM (&t:int) l`; `MEM (&t + &1) l`] THEN
  REWRITE_TAC[ASSUME `~MEM (i:int) l`] THEN ASM_ARITH_TAC);;

(* the count below x goes up by one from x to x + 1 when x is not in the
   list, so x - #{j in l : j < x} is strictly increasing outside l *)
let COUNT_BELOW_STRICT = prove
 (`!l x y. PAIRWISE (\a b. b < a) l /\ ~MEM x l /\ x < y
           ==> x - list_length (FILTER (\j. j < x) l) <
               y - list_length (FILTER (\j. j < y) l)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`l:int list`; `x:int`] COUNT_BELOW_STEP) THEN
  MP_TAC(SPECL [`l:int list`; `x + &1`; `y:int`] COUNT_BELOW_MONO) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
    [ASM_ARITH_TAC; INT_ARITH_TAC]);;

(* list_filter_map keeps a strictly decreasing list strictly decreasing
   when it maps larger elements to larger values *)
let PAIRWISE_LIST_FILTER_MAP = prove
 (`!(f:int->int option) l.
     (!x y a b. MEM x l /\ MEM y l /\ f x = SOME a /\ f y = SOME b /\
                y < x ==> b < a) /\
     PAIRWISE (\a b. b < a) l
     ==> PAIRWISE (\a b. b < a) (list_filter_map f l)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[list_filter_map; PAIRWISE; MEM] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ANTS_TAC THENL
   [ASM_MESON_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPEC `(f:int->int option) h` (cases "option")) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[PAIRWISE] THEN
  REWRITE_TAC[GSYM ALL_MEM; MEM_LIST_FILTER_MAP] THEN
  X_GEN_TAC `b:int` THEN
  DISCH_THEN(X_CHOOSE_THEN `y:int` STRIP_ASSUME_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM ALL_MEM]) THEN ASM_MESON_TAC[]);;

(* a degeneracy valid in a negative dimension is the identity *)
let DEGENERACY_VALID_NEGATIVE = prove
 (`!n l. degeneracy_valid n (Dgop l) /\ ~(&0 <= n) ==> l = []`,
  REPEAT GEN_TAC THEN REWRITE_TAC[DEGENERACY_VALID_PAIRWISE] THEN
  STRUCT_CASES_TAC(ISPEC `l:int list` list_CASES) THEN
  REWRITE_TAC[ALL; NOT_CONS_NIL] THEN INT_ARITH_TAC);;

(* (j) the repeats of pi_R o pi_C: the indices of compose_degeneracies
   C R are C and the t with pi_C(t) in R *)
let MEM_COMPOSE_DEGENERACIES = prove
 (`!n c r k.
     &0 <= n /\ degeneracy_valid n (Dgop c) /\
     degeneracy_valid (n - list_length c) (Dgop r) /\
     compose_degeneracies (Dgop c) (Dgop r) = Dgop k
     ==> !t. MEM (&t) k <=>
             MEM (&t) c \/
             &t < n /\ MEM (&t - list_length (FILTER (\j.
               j < &t) c)) r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `t:num` THEN
  MP_TAC(SPECL [`n:int`; `Dgop c`; `Dgop r`]
    DEGENERACY_SURJECTION_COMPOSE) THEN
  ASM_REWRITE_TAC[degeneracy_length] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`n:int`; `c:int list`] DEGENERACY_SURJECTION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MONOTONE_LIST_RANGE o
    check (fun th -> concl th = `monotone_list (n - list_length
      (c:int list))
                       (degeneracy_surjection n (Dgop c))`)) THEN
  MP_TAC(SPECL [`n - list_length (c:int list)`; `r:int list`]
    DEGENERACY_SURJECTION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`n:int`; `k:int list`] DEGENERACY_SURJECTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `t:num` o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o
    CONJUNCT2) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`degeneracy_surjection (n - list_length (c:int list))
                   (Dgop r)`;
    `degeneracy_surjection n (Dgop c)`; `t:num`]
    REPEATS_AT_COMPOSE_SURJECTION) THEN
  ASM_REWRITE_TAC[INT_ARITH `(x + &1) - &1 = x`] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`n:int`; `c:int list`] DEGENERACY_SURJECTION_EL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[LT_SUC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `m:num` SUBST_ALL_TAC o
    REWRITE_RULE[GSYM INT_OF_NUM_EXISTS] o
    check (fun th -> concl th = `&0 <= n`)) THEN
  REWRITE_TAC[NUM_OF_INT_OF_NUM; INT_OF_NUM_LT] THEN
  ASM_CASES_TAC `t < m:num` THEN ASM_REWRITE_TAC[] THEN
  AP_TERM_TAC THEN
  SUBGOAL_THEN `&0 <= EL t (degeneracy_surjection (&m) (Dgop c))`
    MP_TAC THENL
   [UNDISCH_TAC `ALL (\i. &0 <= i /\ i < (&m - list_length (c:int
     list)) + &1)
                   (degeneracy_surjection (&m) (Dgop c))` THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN DISCH_THEN(MP_TAC o SPEC
      `EL t (degeneracy_surjection (&m) (Dgop c))`) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    MATCH_MP_TAC MEM_EL THEN ASM_REWRITE_TAC[NUM_OF_INT_OF_NUM] THEN
    UNDISCH_TAC `t < m:num` THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[LT_IMP_LE; INT_OF_NUM_OF_INT; list_length;
    NUM_OF_INT_OF_NUM]);;

(* a surjection can be cancelled on the right of a composite *)
let COMPOSE_MONOTONE_CANCEL = prove
 (`!mu1 mu2 nu:int list.
     surjective_onto (list_length mu1 - &1) nu /\
     list_length mu1 = list_length mu2 /\
     compose_monotone mu1 nu = compose_monotone mu2 nu
     ==> mu1 = mu2`,
  REWRITE_TAC[surjective_onto; compose_monotone] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[LIST_EQ] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `list_length (mu1:int list) = list_length (mu2:int
     list)` THEN
    REWRITE_TAC[list_length; INT_OF_NUM_EQ];
    ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `&i:int` o check (is_forall o concl)) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `i < LENGTH (mu2:int list)` THEN
    UNDISCH_TAC `list_length (mu1:int list) = list_length (mu2:int
      list)` THEN
    REWRITE_TAC[list_length; GSYM INT_OF_NUM_LT] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[MEM_EXISTS_EL] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `EL j:int list->int`) THEN
  ASM_SIMP_TAC[EL_MAP] THEN
  REWRITE_TAC[GSYM(ASSUME `&i = EL j (nu:int list)`);
    LIST_NTH_OF_NUM]);;

(* (j) compose_degeneracies C can be cancelled on valid degeneracies,
   since pi_C is surjective *)
let COMPOSE_DEGENERACIES_CANCEL = prove
 (`!n c r1 r2.
     &0 <= n /\ degeneracy_valid n (Dgop c) /\
     degeneracy_valid (n - list_length c) r1 /\
     degeneracy_valid (n - list_length c) r2 /\
     compose_degeneracies (Dgop c) r1 = compose_degeneracies (Dgop c) r2
     ==> r1 = r2`,
  GEN_TAC THEN GEN_TAC THEN
  MATCH_MP_TAC degeneracy_INDUCT THEN X_GEN_TAC `a:int list` THEN
  MATCH_MP_TAC degeneracy_INDUCT THEN X_GEN_TAC `b:int list` THEN
  STRIP_TAC THEN MATCH_MP_TAC DEGENERACY_SURJECTION_INJECTIVE THEN
  EXISTS_TAC `n - list_length (c:int list)` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`n:int`; `c:int list`] DEGENERACY_SURJECTION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MONOTONE_LIST_RANGE o
    check (fun th -> concl th =
      `monotone_list (n - list_length (c:int list))
         (degeneracy_surjection n (Dgop c))`)) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`n - list_length (c:int list)`; `a:int list`]
    DEGENERACY_SURJECTION) THEN
  MP_TAC(SPECL [`n - list_length (c:int list)`; `b:int list`]
    DEGENERACY_SURJECTION) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC COMPOSE_MONOTONE_CANCEL THEN
  EXISTS_TAC `degeneracy_surjection n (Dgop c)` THEN
  ASM_REWRITE_TAC[INT_ARITH `(x + &1) - &1 = x`] THEN
  MP_TAC(SPECL [`n:int`; `Dgop c`; `Dgop a`]
    DEGENERACY_SURJECTION_COMPOSE) THEN
  MP_TAC(SPECL [`n:int`; `Dgop c`; `Dgop b`]
    DEGENERACY_SURJECTION_COMPOSE) THEN
  ASM_REWRITE_TAC[degeneracy_length] THEN MESON_TAC[]);;

(* (j) for C a strictly decreasing part of K, valid in dimension n, the
   rest R = {pi_C(t) : t in K \ C} (as extract_common_degeneracy computes
   it) is valid in dimension n - |C|, and K is compose_degeneracies C R,
   because pi_C is injective on the positions outside C *)
let EXTRACT_REST_COMPOSE = prove
 (`!n k cs.
     &0 <= n /\ degeneracy_valid n (Dgop k) /\
     PAIRWISE (\a b. b < a) cs /\ (!x. MEM x cs ==> MEM x k)
     ==> degeneracy_valid n (Dgop cs) /\
         degeneracy_valid (n - list_length cs)
           (Dgop (list_filter_map
             (\x. if MEM x cs then NONE
                  else SOME (x - list_length (FILTER (\j. j < x) cs)))
             k)) /\
         compose_degeneracies (Dgop cs)
           (Dgop (list_filter_map
             (\x. if MEM x cs then NONE
                  else SOME (x - list_length (FILTER (\j. j < x) cs)))
             k)) =
         Dgop k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[DEGENERACY_VALID_PAIRWISE; GSYM ALL_MEM]
    (ASSUME `degeneracy_valid n (Dgop k)`)) THEN
  ABBREV_TAC `r = list_filter_map
    (\x. if MEM x cs then NONE
         else SOME (x - list_length (FILTER (\j. j < x) cs))) k` THEN
  SUBGOAL_THEN
   `!y. MEM y r <=> ?x. MEM x k /\ ~MEM x cs /\
                        y = x - list_length (FILTER (\j. j < x) cs)`
    ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN REWRITE_TAC[MEM_LIST_FILTER_MAP] THEN
    GEN_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN
    COND_CASES_TAC THEN
      ASM_REWRITE_TAC[option_DISTINCT; option_INJ] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `degeneracy_valid n (Dgop cs)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[DEGENERACY_VALID_PAIRWISE; GSYM ALL_MEM] THEN
    ASM_MESON_TAC[];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `&0 - list_length (FILTER (\j. j < &0) cs) = &0 /\
    n - list_length (FILTER (\j. j < n) cs) = n - list_length cs`
    STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `FILTER (\j. j < &0) cs = []
     /\ FILTER (\j. j < n) cs = cs`
      (fun th -> REWRITE_TAC[th; list_length; LENGTH] THEN
        INT_ARITH_TAC) THEN
    REWRITE_TAC[FILTER_EQ_NIL_ALL] THEN CONJ_TAC THENL
     [ALL_TAC; MATCH_MP_TAC FILTER_ALL_EQ] THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[INT_NOT_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN `degeneracy_valid (n - list_length (cs:int
    list)) (Dgop r)`
    ASSUME_TAC THENL
   [REWRITE_TAC[DEGENERACY_VALID_PAIRWISE] THEN CONJ_TAC THENL
     [EXPAND_TAC "r" THEN MATCH_MP_TAC PAIRWISE_LIST_FILTER_MAP THEN
      ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN
      REPEAT COND_CASES_TAC THEN
      REWRITE_TAC[option_DISTINCT; option_INJ] THEN STRIP_TAC THEN
      MAP_EVERY EXPAND_TAC ["a"; "b"] THEN
      MATCH_MP_TAC COUNT_BELOW_STRICT THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y:int` THEN
    DISCH_THEN(X_CHOOSE_THEN `x:int` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`cs:int list`; `&0`; `x:int`] COUNT_BELOW_MONO) THEN
    MP_TAC(SPECL [`cs:int list`; `x:int`;
      `n:int`] COUNT_BELOW_STRICT) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(MATCH_MP (ASSUME `!x. MEM x k ==> &0 <= x /\ x < n`)
      (ASSUME `MEM (x:int) k`)) THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`n:int`; `Dgop cs`; `Dgop r`]
    DEGENERACY_SURJECTION_COMPOSE) THEN
  ASM_REWRITE_TAC[degeneracy_length] THEN
  X_CHOOSE_THEN `m:int list` (fun th -> REWRITE_TAC[th] THEN
    ASSUME_TAC th)
    (SPEC `compose_degeneracies (Dgop cs) (Dgop r)` DGOP_CASES) THEN
  STRIP_TAC THEN REWRITE_TAC[injectivity "degeneracy"] THEN
  MATCH_MP_TAC PAIRWISE_DECREASING_MEM_EQ THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[DEGENERACY_VALID_PAIRWISE; GSYM ALL_MEM]
    (ASSUME `degeneracy_valid n (Dgop m)`)) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`n:int`; `cs:int list`; `r:int list`; `m:int list`]
    MEM_COMPOSE_DEGENERACIES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN X_GEN_TAC `x:int` THEN
  ASM_CASES_TAC `&0 <= x` THENL [ALL_TAC; ASM_MESON_TAC[]] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `t:num` SUBST_ALL_TAC o
    REWRITE_RULE[GSYM INT_OF_NUM_EXISTS] o
    check (fun th -> concl th = `&0 <= x`)) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `MEM (&t:int) cs` THEN ASM_REWRITE_TAC[] THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `x:int` STRIP_ASSUME_TAC)) THEN
    REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC
      (SPECL [`&t:int`; `x:int`] INT_LT_TOTAL) THENL
     [ASM_REWRITE_TAC[];
      MP_TAC(SPECL [`cs:int list`; `&t:int`;
        `x:int`] COUNT_BELOW_STRICT);
      MP_TAC(SPECL [`cs:int list`; `x:int`;
        `&t:int`] COUNT_BELOW_STRICT)] THEN
    ASM_REWRITE_TAC[INT_LT_REFL];
    DISCH_TAC THEN CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `&t:int` THEN ASM_REWRITE_TAC[]]);;

(* a filter of a strictly decreasing list is strictly decreasing *)
let PAIRWISE_DECREASING_FILTER = prove
 (`!P l:int list. PAIRWISE (\a b. b < a) l
                  ==> PAIRWISE (\a b. b < a) (FILTER P l)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[FILTER; PAIRWISE] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[PAIRWISE] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM ALL_MEM]) THEN
  ASM_SIMP_TAC[GSYM ALL_MEM; MEM_FILTER]);;

(* (j) extract_common_degeneracy, and its uniqueness *)
let EXTRACT_COMMON_DEGENERACY = prove
 (`(!n k l c r1 r2.
      degeneracy_valid n k /\ degeneracy_valid n l /\
      extract_common_degeneracy k l = (c,r1,r2)
      ==> degeneracy_valid n c /\
          degeneracy_valid (n - degeneracy_length c) r1 /\
          degeneracy_valid (n - degeneracy_length c) r2 /\
          disjoint_degeneracies r1 r2 /\
          compose_degeneracies c r1 = k /\
          compose_degeneracies c r2 = l) /\
   (!n c r1 r2.
      degeneracy_valid n c /\
      degeneracy_valid (n - degeneracy_length c) r1 /\
      degeneracy_valid (n - degeneracy_length c) r2 /\
      disjoint_degeneracies r1 r2
      ==> extract_common_degeneracy (compose_degeneracies c r1)
            (compose_degeneracies c r2) = (c,r1,r2))`,
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [(* C, R1, R2 are valid, disjoint, and give K and L *)
    GEN_TAC THEN MATCH_MP_TAC degeneracy_INDUCT THEN
    X_GEN_TAC `k:int list` THEN MATCH_MP_TAC degeneracy_INDUCT THEN
    X_GEN_TAC `l:int list` THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[extract_common_degeneracy; degeneracy_indices; LET_DEF;
      LET_END_DEF; PAIR_EQ] THEN
    STRIP_TAC THEN
    REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check
      (is_eq o concl))) THEN
    ASM_CASES_TAC `&0 <= n` THENL
     [ALL_TAC;
      SUBGOAL_THEN `k:int list = [] /\ l:int list = []`
        (CONJUNCTS_THEN SUBST_ALL_TAC) THENL
       [ASM_MESON_TAC[DEGENERACY_VALID_NEGATIVE]; ALL_TAC] THEN
      ASM_REWRITE_TAC[FILTER; list_filter_map; compose_degeneracies;
        ITLIST; disjoint_degeneracies; degeneracy_indices; EX;
        DEGENERACY_VALID_PAIRWISE; PAIRWISE; ALL]] THEN
    ABBREV_TAC `cs = FILTER (\x:int. MEM x l) k` THEN
    SUBGOAL_THEN `!x:int. MEM x cs <=> MEM x k /\ MEM x l` ASSUME_TAC
    THENL
     [EXPAND_TAC "cs" THEN REWRITE_TAC[MEM_FILTER] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `PAIRWISE (\a b. b < a) (cs:int list)` ASSUME_TAC THENL
     [EXPAND_TAC "cs" THEN MATCH_MP_TAC PAIRWISE_DECREASING_FILTER THEN
      UNDISCH_TAC `degeneracy_valid n (Dgop k)` THEN
      SIMP_TAC[DEGENERACY_VALID_PAIRWISE];
      ALL_TAC] THEN
    MP_TAC(SPECL [`n:int`; `k:int list`; `cs:int list`]
      EXTRACT_REST_COMPOSE) THEN
    MP_TAC(SPECL [`n:int`; `l:int list`; `cs:int list`]
      EXTRACT_REST_COMPOSE) THEN
    ASM_SIMP_TAC[degeneracy_length] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[disjoint_degeneracies; degeneracy_indices; NOT_EX;
      GSYM ALL_MEM; MEM_LIST_FILTER_MAP] THEN
    X_GEN_TAC `y:int` THEN
    DISCH_THEN(X_CHOOSE_THEN `x1:int` MP_TAC) THEN COND_CASES_TAC THEN
    REWRITE_TAC[option_DISTINCT; option_INJ] THEN STRIP_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `x2:int` MP_TAC) THEN COND_CASES_TAC THEN
    REWRITE_TAC[option_DISTINCT; option_INJ] THEN STRIP_TAC THEN
    REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC
      (SPECL [`x1:int`; `x2:int`] INT_LT_TOTAL) THENL
     [ASM_MESON_TAC[];
      MP_TAC(SPECL [`cs:int list`; `x1:int`;
        `x2:int`] COUNT_BELOW_STRICT);
      MP_TAC(SPECL [`cs:int list`; `x2:int`;
        `x1:int`] COUNT_BELOW_STRICT)]
    THEN ASM_REWRITE_TAC[INT_LT_REFL];
    ALL_TAC] THEN
  (* uniqueness: C is the set of common repeats, then cancel C *)
  DISCH_TAC THEN GEN_TAC THEN
  MATCH_MP_TAC degeneracy_INDUCT THEN X_GEN_TAC `cl:int list` THEN
  MATCH_MP_TAC degeneracy_INDUCT THEN X_GEN_TAC `a:int list` THEN
  MATCH_MP_TAC degeneracy_INDUCT THEN X_GEN_TAC `b:int list` THEN
  REWRITE_TAC[degeneracy_length] THEN STRIP_TAC THEN
  ASM_CASES_TAC `&0 <= n` THENL
   [ALL_TAC;
    SUBGOAL_THEN `cl:int list = []` SUBST_ALL_TAC THENL
     [ASM_MESON_TAC[DEGENERACY_VALID_NEGATIVE]; ALL_TAC] THEN
    SUBGOAL_THEN `a:int list = [] /\ b:int list = []`
      (CONJUNCTS_THEN SUBST_ALL_TAC) THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[list_length; LENGTH;
       INT_SUB_RZERO]) THEN
      ASM_MESON_TAC[DEGENERACY_VALID_NEGATIVE];
      ALL_TAC] THEN
    REWRITE_TAC[extract_common_degeneracy; degeneracy_indices; LET_DEF;
      LET_END_DEF; FILTER; list_filter_map; compose_degeneracies;
      ITLIST]] THEN
  MP_TAC(SPECL [`n:int`; `Dgop cl`; `Dgop a`]
    DEGENERACY_SURJECTION_COMPOSE) THEN
  MP_TAC(SPECL [`n:int`; `Dgop cl`; `Dgop b`]
    DEGENERACY_SURJECTION_COMPOSE) THEN
  ASM_REWRITE_TAC[degeneracy_length] THEN
  X_CHOOSE_THEN `k:int list` ASSUME_TAC
    (SPEC `compose_degeneracies (Dgop cl) (Dgop a)` DGOP_CASES) THEN
  X_CHOOSE_THEN `l:int list` ASSUME_TAC
    (SPEC `compose_degeneracies (Dgop cl) (Dgop b)` DGOP_CASES) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:int`; `cl:int list`; `a:int list`; `k:int list`]
    MEM_COMPOSE_DEGENERACIES) THEN
  MP_TAC(SPECL [`n:int`; `cl:int list`; `b:int list`; `l:int list`]
    MEM_COMPOSE_DEGENERACIES) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `?c0 s1 s2. extract_common_degeneracy (Dgop k) (Dgop l) = (c0,s1,s2)`
    STRIP_ASSUME_TAC THENL [MESON_TAC[PAIR]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`n:int`; `Dgop k`; `Dgop l`;
    `c0:degeneracy`; `s1:degeneracy`; `s2:degeneracy`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `c0 = Dgop cl` SUBST_ALL_TAC THENL
   [UNDISCH_TAC `extract_common_degeneracy (Dgop k) (Dgop l) =
                 (c0,s1,s2)` THEN
    REWRITE_TAC[extract_common_degeneracy; degeneracy_indices; LET_DEF;
      LET_END_DEF; PAIR_EQ] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
    REWRITE_TAC[injectivity "degeneracy"] THEN
    MATCH_MP_TAC PAIRWISE_DECREASING_MEM_EQ THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[DEGENERACY_VALID_PAIRWISE;
      GSYM ALL_MEM]
      (ASSUME `degeneracy_valid n (Dgop k)`)) THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[DEGENERACY_VALID_PAIRWISE;
      GSYM ALL_MEM]
      (ASSUME `degeneracy_valid n (Dgop cl)`)) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC PAIRWISE_DECREASING_FILTER THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `x:int` THEN REWRITE_TAC[MEM_FILTER] THEN
    ASM_CASES_TAC `&0 <= x` THENL [ALL_TAC; ASM_MESON_TAC[]] THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `t:num` SUBST_ALL_TAC o
      REWRITE_RULE[GSYM INT_OF_NUM_EXISTS] o
      check (fun th -> concl th = `&0 <= x`)) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `disjoint_degeneracies (Dgop a) (Dgop b)` THEN
    REWRITE_TAC[disjoint_degeneracies; degeneracy_indices; NOT_EX;
      GSYM ALL_MEM] THEN
    DISCH_THEN(MP_TAC o SPEC
      `&t - list_length (FILTER (\j. j < &t) (cl:int list))`) THEN
    CONV_TAC TAUT;
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[degeneracy_length]) THEN
  ASM_REWRITE_TAC[PAIR_EQ] THEN CONJ_TAC THEN
  MATCH_MP_TAC COMPOSE_DEGENERACIES_CANCEL THEN
  MAP_EVERY EXISTS_TAC [`n:int`; `cl:int list`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Definition "The action".                                                  *)
(* ------------------------------------------------------------------------- *)

(* x . mu for a non-degenerate n-simplex x and mu into [n]: the degeneracy
   of the repeats of mu when mu is surjective, otherwise the face at the
   largest missed value v, acted on by the lowered mu; by recursion on n *)
let simplex_action = new_specification ["simplex_action"]
  (prove_general_recursive_function_exists
   `?simplex_action. !X n x mu. simplex_action X n x mu =
      if n <= &0 \/ surjective_onto n mu
      then Absm (Dgop (monotone_repeats (&0) mu)) x
      else simplex_action X
             ((n - &1) - degeneracy_length
                (absm_degeneracy (face X (largest_missed n mu) n x)))
             (absm_simplex (face X (largest_missed n mu) n x))
             (compose_monotone
                (degeneracy_surjection (n - &1)
                   (absm_degeneracy (face X (largest_missed n mu) n x)))
                (lower_monotone (largest_missed n mu) mu))`);;

(* a . mu for an abstract n-simplex a = s_L y: mu acts on y through
   pi_L *)
let abstract_action = new_definition
  `abstract_action X n a mu =
     simplex_action X (n - degeneracy_length (absm_degeneracy a))
       (absm_simplex a)
       (compose_monotone
          (degeneracy_surjection n (absm_degeneracy a)) mu)`;;

(* ------------------------------------------------------------------------- *)
(* Lemma "The action".                                                       *)
(* ------------------------------------------------------------------------- *)

(* the surjection of the identity degeneracy is the identity *)
let DEGENERACY_SURJECTION_EMPTY = prove
 (`!n. degeneracy_surjection n (Dgop []) = identity_monotone n`,
  REWRITE_TAC[degeneracy_surjection; identity_monotone; FILTER;
    list_length; LENGTH; INT_SUB_RZERO]);;

(* a monotone list is nonempty, into a nonempty [0, n] *)
let MONOTONE_LIST_NONEMPTY = prove
 (`!n mu. monotone_list n mu ==> &0 <= n /\ &1 <= list_length mu`,
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `mu:int list` list_CASES) THEN
  REWRITE_TAC[monotone_list; NOT_CONS_NIL; ALL; list_length; LENGTH;
    GSYM INT_OF_NUM_SUC] THEN
  INT_ARITH_TAC);;

(* the values of a monotone list into [0, m - 1] are in [0, m) *)
let MONOTONE_LIST_BELOW = prove
 (`!m rho. monotone_list (m - &1) rho
           ==> ALL (\i. &0 <= i /\ i < m) rho`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP MONOTONE_LIST_RANGE) THEN
  SIMP_TAC[INT_SUB_ADD]);;

(* a monotone list into [0, n] with n <= 0 is surjective *)
let MONOTONE_LIST_NONPOS_SURJECTIVE = prove
 (`!n mu. monotone_list n mu /\ n <= &0 ==> surjective_onto n mu`,
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `mu:int list` list_CASES) THEN
  REWRITE_TAC[monotone_list; NOT_CONS_NIL; ALL; surjective_onto;
    MEM] THEN
  REPEAT STRIP_TAC THEN DISJ1_TAC THEN ASM_ARITH_TAC);;

(* a composite has the length of the inner list *)
let LENGTH_COMPOSE_MONOTONE = prove
 (`!mu nu. list_length (compose_monotone mu nu) = list_length nu /\
           LENGTH (compose_monotone mu nu) = LENGTH nu`,
  REWRITE_TAC[compose_monotone; list_length; LENGTH_MAP]);;

(* the face map delta_i is a monotone list of length n with the values
   k (k < i) and k + 1 (k >= i), for n >= 1 *)
let FACE_MONOTONE_FACTS = prove
 (`!n i. &1 <= n /\ &0 <= i /\ i <= n
         ==> monotone_list n (face_monotone n i) /\
             list_length (face_monotone n i) = n /\
             !k. &0 <= k /\ k < n
                 ==> list_nth (face_monotone n i) k =
                     if k < i then k else k + &1`,
  MESON_TAC[FACE_MONOTONE_PROPERTIES]);;

(* num_of_int is strictly monotone on the nonnegative integers *)
let NUM_OF_INT_LT_INT = prove
 (`!a b. &0 <= a /\ a < b ==> num_of_int a < num_of_int b`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN
  SUBGOAL_THEN `&0 <= b` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ASM_SIMP_TAC[INT_OF_NUM_OF_INT]]);;

(* (g) of Lemma "Monotone lists" for any valid degeneracy d, which is the
   degeneracy of the repeats of its surjection *)
let DEGENERACY_SURJECTION_GENERAL = prove
 (`!n d. &0 <= n /\ degeneracy_valid n d
         ==> monotone_list (n - degeneracy_length d)
               (degeneracy_surjection n d) /\
             surjective_onto (n - degeneracy_length d)
               (degeneracy_surjection n d) /\
             list_length (degeneracy_surjection n d) = n + &1 /\
             Dgop (monotone_repeats (&0) (degeneracy_surjection n d)) =
             d`,
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(SPEC `d:degeneracy` DGOP_CASES) THEN
  SIMP_TAC[DEGENERACY_SURJECTION; degeneracy_length]);;

(* delta_v o rho misses v, so it is not surjective *)
let FACE_COMPOSE_MISSES = prove
 (`!n v rho. monotone_list (n - &1) rho /\ &0 <= v /\ v <= n
             ==> ~MEM v (compose_monotone (face_monotone n v) rho) /\
                 ~surjective_onto n
                    (compose_monotone (face_monotone n v) rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [ALL_TAC; ASM_MESON_TAC[surjective_onto]] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MONOTONE_LIST_NONEMPTY) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MONOTONE_LIST_BELOW) THEN
  REWRITE_TAC[GSYM ALL_MEM; compose_monotone; MEM_MAP] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `x:int`) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  UNDISCH_TAC `v = list_nth (face_monotone n v) x` THEN
  MP_TAC(SPECL [`n:int`; `v:int`] FACE_MONOTONE_FACTS) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `x:int` o CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  COND_CASES_TAC THEN ASM_ARITH_TAC);;

(* the first clause of the definition of simplex_action *)
let SIMPLEX_ACTION_SURJECTIVE = prove
 (`!X n x mu. surjective_onto n mu
              ==> simplex_action X n x mu =
                  Absm (Dgop (monotone_repeats (&0) mu)) x`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC LAND_CONV [simplex_action] THEN
  ASM_REWRITE_TAC[]);;

(* abstract_action on an Absm *)
let ABSTRACT_ACTION_ABSM = prove
 (`!X n l y mu. abstract_action X n (Absm l y) mu =
                simplex_action X (n - degeneracy_length l) y
                  (compose_monotone (degeneracy_surjection n l) mu)`,
  REWRITE_TAC[abstract_action; absm_degeneracy; absm_simplex]);;

(* the second clause of the definition of simplex_action: x . mu is the
   face of x at the largest missed value acted on by the lowered mu *)
let SIMPLEX_ACTION_STEP = prove
 (`!X n x mu.
     monotone_list n mu /\ ~surjective_onto n mu
     ==> simplex_action X n x mu =
         abstract_action X (n - &1) (face X (largest_missed n mu) n x)
           (lower_monotone (largest_missed n mu) mu)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(n <= &0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[MONOTONE_LIST_NONPOS_SURJECTIVE]; ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [simplex_action] THEN
  ASM_REWRITE_TAC[abstract_action]);;

(* the surjection pi_K acts on y as the degeneracy s_K *)
let SIMPLEX_ACTION_DEGENERACY = prove
 (`!X m k y. &0 <= m /\ degeneracy_valid m k
             ==> simplex_action X (m - degeneracy_length k) y
                   (degeneracy_surjection m k) = Absm k y`,
  SIMP_TAC[SIMPLEX_ACTION_SURJECTIVE; DEGENERACY_SURJECTION_GENERAL]);;

(* (a) of Lemma "The action" for a non-degenerate simplex, by recursion on
   the dimension *)
let SIMPLEX_ACTION_MEMBER = prove
 (`!X n x mu.
     valid_simplicial_set X /\ simplicial_member X n x /\
     monotone_list n mu
     ==> abstract_member X (list_length mu - &1)
           (simplex_action X n x mu)`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `valid_simplicial_set X
    ==> !N n x mu. num_of_int n = N /\ simplicial_member X n x /\
                   monotone_list n mu
                   ==> abstract_member X (list_length mu - &1)
                         (simplex_action X n x mu)`
    (fun th -> MESON_TAC[th]) THEN
  DISCH_TAC THEN MATCH_MP_TAC num_WF THEN X_GEN_TAC `N:num` THEN
  DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `surjective_onto n mu` THENL
   [MP_TAC(SPECL [`n:int`; `mu:int list`] SURJECTION_REPEATS) THEN
    ASM_SIMP_TAC[SIMPLEX_ACTION_SURJECTIVE; ABSTRACT_MEMBER_ABSM;
      degeneracy_length; INT_ARITH `a - (a - n) = n:int`];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SIMPLEX_ACTION_STEP] THEN
  ABBREV_TAC `v = largest_missed n mu` THEN
  MP_TAC(SPECL [`n:int`; `mu:int list`] LARGEST_MISSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`n:int`; `mu:int list`; `v:int`] LOWER_MONOTONE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `abstract_member X (n - &1) (face X v n x)` MP_TAC THENL
   [ASM_MESON_TAC[VALID_SIMPLICIAL_SET_ALT]; ALL_TAC] THEN
  MP_TAC(ISPEC `face X v n x` ABSM_CASES) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ABSTRACT_ACTION_ABSM; ABSTRACT_MEMBER_ABSM] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`n - &1`; `d:degeneracy`]
    DEGENERACY_SURJECTION_GENERAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  SUBGOAL_THEN `&0 <= (n - &1) - degeneracy_length d` ASSUME_TAC THENL
   [ASM_MESON_TAC[VALID_SIMPLICIAL_SET_ALT]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `num_of_int
    ((n - &1) - degeneracy_length d)`)
  THEN ANTS_TAC THENL
   [EXPAND_TAC "N" THEN MATCH_MP_TAC NUM_OF_INT_LT_INT
    THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `d:degeneracy` DEGENERACY_LENGTH_NONNEG) THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`(n - &1) - degeneracy_length d`;
    `y:simplex`;
    `compose_monotone (degeneracy_surjection (n - &1) d)
       (lower_monotone v mu)`]) THEN
  ASM_REWRITE_TAC[LENGTH_COMPOSE_MONOTONE] THEN
  ASM_REWRITE_TAC[list_length] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC MONOTONE_LIST_COMPOSE THEN
  ASM_REWRITE_TAC[INT_ARITH `((n - &1) + &1) - &1 = n - &1`]);;

(* (a) a . mu is an abstract member *)
let ACTION_MEMBER = prove
 (`!X n a mu.
     valid_simplicial_set X /\ abstract_member X n a
       /\ monotone_list n mu
     ==> abstract_member X (list_length mu - &1) (abstract_action
       X n a mu)`,
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(SPEC `a:abstract_simplex` ABSM_CASES) THEN
  REWRITE_TAC[ABSTRACT_MEMBER_ABSM; ABSTRACT_ACTION_ABSM] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`n:int`; `d:degeneracy`]
    DEGENERACY_SURJECTION_GENERAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `d:degeneracy` DEGENERACY_LENGTH_NONNEG) THEN
    SUBGOAL_THEN `&0 <= n - degeneracy_length d` MP_TAC THENL
     [ASM_MESON_TAC[VALID_SIMPLICIAL_SET_ALT]; INT_ARITH_TAC];
    DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th))] THEN
  SUBGOAL_THEN `list_length (mu:int list) =
                list_length (compose_monotone
                  (degeneracy_surjection n d) mu)` SUBST1_TAC THENL
   [REWRITE_TAC[LENGTH_COMPOSE_MONOTONE]; ALL_TAC] THEN
  MATCH_MP_TAC SIMPLEX_ACTION_MEMBER THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONOTONE_LIST_COMPOSE THEN
  ASM_REWRITE_TAC[INT_ARITH `(n + &1) - &1 = n`]);;

(* (b) of Lemma "The action" for an abstract simplex follows from (b) for
   its non-degenerate part: (s_L y) . mu = y . (pi_L o mu) *)
let ABSTRACT_ACTION_COMPOSE_REDUCE = prove
 (`!X n a mu nu.
     valid_simplicial_set X /\ abstract_member X n a /\
     monotone_list n mu /\ monotone_list (list_length mu - &1) nu /\
     (!m x mu nu.
        m <= n /\ simplicial_member X m x /\ monotone_list m mu /\
        monotone_list (list_length mu - &1) nu
        ==> abstract_action X (list_length mu - &1)
              (simplex_action X m x mu) nu =
            simplex_action X m x (compose_monotone mu nu))
     ==> abstract_action X (list_length mu - &1)
           (abstract_action X n a mu) nu =
         abstract_action X n a (compose_monotone mu nu)`,
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(SPEC `a:abstract_simplex` ABSM_CASES) THEN
  REWRITE_TAC[ABSTRACT_MEMBER_ABSM; ABSTRACT_ACTION_ABSM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= n - degeneracy_length d` ASSUME_TAC THENL
   [ASM_MESON_TAC[VALID_SIMPLICIAL_SET_ALT]; ALL_TAC] THEN
  MP_TAC(SPECL [`n:int`; `d:degeneracy`]
    DEGENERACY_SURJECTION_GENERAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `d:degeneracy` DEGENERACY_LENGTH_NONNEG) THEN
    ASM_ARITH_TAC;
    DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th))] THEN
  SUBGOAL_THEN
   `compose_monotone (degeneracy_surjection n d)
      (compose_monotone mu nu) =
    compose_monotone (compose_monotone (degeneracy_surjection n d) mu)
      nu` SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC COMPOSE_MONOTONE_ASSOC THEN
    ASM_SIMP_TAC[MONOTONE_LIST_BELOW];
    ALL_TAC] THEN
  SUBGOAL_THEN `list_length (mu:int list) =
                list_length (compose_monotone
                  (degeneracy_surjection n d) mu)` SUBST1_TAC THENL
   [REWRITE_TAC[LENGTH_COMPOSE_MONOTONE]; ALL_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[LENGTH_COMPOSE_MONOTONE] THEN
  CONJ_TAC THENL
   [MP_TAC(SPEC `d:degeneracy` DEGENERACY_LENGTH_NONNEG) THEN
    ARITH_TAC;
    MATCH_MP_TAC MONOTONE_LIST_COMPOSE THEN
    ASM_REWRITE_TAC[INT_ARITH `(n + &1) - &1 = n`]]);;

(* the step of the induction for (C): x . (delta_v o rho) = d_v x . rho
   in dimension n, from (B) below n and (F) in dimension n - 1 *)
let ACTION_FACE_STEP = prove
 (`!X n.
     valid_simplicial_set X /\
     (!m x mu nu.
        m <= n - &1 /\ simplicial_member X m x /\ monotone_list m mu /\
        monotone_list (list_length mu - &1) nu
        ==> abstract_action X (list_length mu - &1)
              (simplex_action X m x mu) nu =
            simplex_action X m x (compose_monotone mu nu)) /\
     (!a i. abstract_member X (n - &1) a /\ &1 <= n - &1 /\
            &0 <= i /\ i <= n - &1
            ==> abstract_action X (n - &1) a (face_monotone
              (n - &1) i) =
                abstract_face X i (n - &1) a)
     ==> !x v rho.
           simplicial_member X n x /\ &0 <= v /\ v <= n /\
           monotone_list (n - &1) rho
           ==> simplex_action X n x
                 (compose_monotone (face_monotone n v) rho) =
               abstract_action X (n - &1) (face X v n x) rho`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "B") (LABEL_TAC "F"))) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MONOTONE_LIST_NONEMPTY) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `!u. &0 <= u /\ u <= n
                    ==> abstract_member X (n - &1) (face X u n x)`
    (LABEL_TAC "M") THENL
   [REPEAT STRIP_TAC THEN FIRST_ASSUM(MATCH_MP_TAC o el 2 o CONJUNCTS o
      GEN_REWRITE_RULE I [VALID_SIMPLICIAL_SET_ALT]) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`n:int`; `v:int`] FACE_MONOTONE_FACTS) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  ABBREV_TAC `mu = compose_monotone (face_monotone n v) rho` THEN
  SUBGOAL_THEN `monotone_list n mu` ASSUME_TAC THENL
   [EXPAND_TAC "mu" THEN MATCH_MP_TAC MONOTONE_LIST_COMPOSE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`n:int`; `v:int`; `rho:int list`] FACE_COMPOSE_MISSES)
  THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SIMPLEX_ACTION_STEP] THEN
  ABBREV_TAC `w = largest_missed n mu` THEN
  MP_TAC(SPECL [`n:int`; `mu:int list`] LARGEST_MISSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `v <= w` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM INT_NOT_LT] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `w:int = v` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN EXPAND_TAC "mu" THEN
    AP_TERM_TAC THEN MATCH_MP_TAC(CONJUNCT1 LOWER_FACE_MONOTONE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `v < w` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~MEM (w - &1) rho` ASSUME_TAC THENL
   [MATCH_MP_TAC(CONJUNCT2 LOWER_FACE_MONOTONE) THEN
    MAP_EVERY EXISTS_TAC [`n:int`; `v:int`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`n - &1`; `rho:int list`; `w - &1`] LOWER_MONOTONE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `rho1 = lower_monotone (w - &1) rho` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`n - &1`; `v:int`] FACE_MONOTONE_FACTS) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`n - &1`; `w - &1`] FACE_MONOTONE_FACTS) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `ALL (\i. &0 <= i /\ i < n - &1) rho1` ASSUME_TAC THENL
   [MATCH_MP_TAC MONOTONE_LIST_BELOW THEN
     ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `mu = compose_monotone (face_monotone n w)
           (compose_monotone (face_monotone (n - &1) v) rho1)`
    ASSUME_TAC THENL
   [EXPAND_TAC "mu" THEN
    FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
      [th]) THEN
    ASM_SIMP_TAC[GSYM COMPOSE_MONOTONE_ASSOC] THEN AP_THM_TAC THEN
    AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC(CONJUNCT1 COSIMPLICIAL_IDENTITIES) THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `monotone_list (n - &1)
      (compose_monotone (face_monotone (n - &1) v) rho1)`
    ASSUME_TAC THENL
   [MATCH_MP_TAC MONOTONE_LIST_COMPOSE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `lower_monotone w mu =
                compose_monotone (face_monotone (n - &1) v) rho1`
    SUBST1_TAC THENL
   [FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
      [th]) THEN
    MATCH_MP_TAC(CONJUNCT1 LOWER_FACE_MONOTONE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* (B) below n for the faces d_w x and d_v x *)
  SUBGOAL_THEN
   `!u j. &0 <= u /\ u <= n /\ &0 <= j /\ j <= n - &1
          ==> abstract_action X (n - &1) (face X u n x)
                (compose_monotone (face_monotone (n - &1) j) rho1) =
              abstract_action X (n - &2)
                (abstract_action X (n - &1) (face X u n x)
                   (face_monotone (n - &1) j))
                rho1`
    ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`n - &1`; `j:int`] FACE_MONOTONE_FACTS) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
    MP_TAC(SPECL [`X:simplicial_set`; `n - &1`; `face X u n x`;
      `face_monotone (n - &1) j`; `rho1:int list`]
      ABSTRACT_ACTION_COMPOSE_REDUCE) THEN
    ASM_REWRITE_TAC[INT_ARITH `(n - &1) - &1 = n - &2`] THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN
      ASM_REWRITE_TAC[GSYM(INT_ARITH `(n - &1) - &1 = n - &2`)];
      DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `v <= n - &1 /\ &0 <= w - &1 /\ w - &1 <= n - &1`
    STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  FIRST_ASSUM(MATCH_MP_TAC o last o CONJUNCTS o
    GEN_REWRITE_RULE I [VALID_SIMPLICIAL_SET_ALT]) THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

(* the step of the induction for (B): (x . mu) . nu = x . (mu o nu) in
   dimension n, from (C) in dimension n and (B) below n *)
let ACTION_COMPOSE_STEP = prove
 (`!X n.
     valid_simplicial_set X /\
     (!m x mu nu.
        m <= n - &1 /\ simplicial_member X m x /\ monotone_list m mu /\
        monotone_list (list_length mu - &1) nu
        ==> abstract_action X (list_length mu - &1)
              (simplex_action X m x mu) nu =
            simplex_action X m x (compose_monotone mu nu)) /\
     (!x v rho.
        simplicial_member X n x /\ &0 <= v /\ v <= n /\
        monotone_list (n - &1) rho
        ==> simplex_action X n x
              (compose_monotone (face_monotone n v) rho) =
            abstract_action X (n - &1) (face X v n x) rho)
     ==> !x mu nu.
           simplicial_member X n x /\ monotone_list n mu /\
           monotone_list (list_length mu - &1) nu
           ==> abstract_action X (list_length mu - &1)
                 (simplex_action X n x mu) nu =
               simplex_action X n x (compose_monotone mu nu)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "B") (LABEL_TAC "C"))) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `surjective_onto n mu` THENL
   [MP_TAC(SPECL [`n:int`; `mu:int list`] SURJECTION_REPEATS) THEN
    ASM_SIMP_TAC[SIMPLEX_ACTION_SURJECTIVE; ABSTRACT_ACTION_ABSM;
      degeneracy_length; INT_ARITH `a - (a - n) = n:int`];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SIMPLEX_ACTION_STEP] THEN
  ABBREV_TAC `w = largest_missed n mu` THEN
  MP_TAC(SPECL [`n:int`; `mu:int list`] LARGEST_MISSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`n:int`; `mu:int list`; `w:int`] LOWER_MONOTONE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `mu1 = lower_monotone w mu` THEN STRIP_TAC THEN
  SUBGOAL_THEN `list_length (mu:int list) = list_length (mu1:int list)`
    (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th])
  THENL [ASM_REWRITE_TAC[list_length]; ALL_TAC] THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n - &1`; `face X w n x`;
    `mu1:int list`; `nu:int list`] ABSTRACT_ACTION_COMPOSE_REDUCE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MATCH_MP_TAC o el 2 o CONJUNCTS o
      GEN_REWRITE_RULE I [VALID_SIMPLICIAL_SET_ALT]) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `monotone_list (n - &1) (compose_monotone mu1 nu)`
    ASSUME_TAC THENL
   [MATCH_MP_TAC MONOTONE_LIST_COMPOSE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "C" (fun th -> ASM_SIMP_TAC[GSYM th]) THEN
  AP_TERM_TAC THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC COMPOSE_MONOTONE_ASSOC THEN
  MATCH_MP_TAC MONOTONE_LIST_BELOW THEN ASM_REWRITE_TAC[]);;

(* the step of the induction for (F): a . delta_i = d_i a in dimension
   n, from (C) in the dimensions up to n *)
let ACTION_ABSTRACT_FACE_STEP = prove
 (`!X n.
     valid_simplicial_set X /\
     (!m x v rho.
        m <= n /\ simplicial_member X m x /\ &0 <= v /\ v <= m /\
        monotone_list (m - &1) rho
        ==> simplex_action X m x
              (compose_monotone (face_monotone m v) rho) =
            abstract_action X (m - &1) (face X v m x) rho)
     ==> !a i. abstract_member X n a /\ &1 <= n /\ &0 <= i /\ i <= n
               ==> abstract_action X n a (face_monotone n i) =
                   abstract_face X i n a`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "C")) THEN
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(SPEC `a:abstract_simplex` ABSM_CASES) THEN
  REWRITE_TAC[ABSTRACT_MEMBER_ABSM; ABSTRACT_ACTION_ABSM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= n - degeneracy_length d` ASSUME_TAC THENL
   [ASM_MESON_TAC[VALID_SIMPLICIAL_SET_ALT]; ALL_TAC] THEN
  MP_TAC(SPEC `d:degeneracy` DEGENERACY_LENGTH_NONNEG) THEN
    STRIP_TAC THEN
  MP_TAC(ISPEC `face_of_degeneracy i d` PAIR_SURJECTIVE) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`d':degeneracy`; `r:int option`] THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`n:int`; `d:degeneracy`; `i:int`; `d':degeneracy`;
    `r:int option`] DEGENERACY_SURJECTION_FACE) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `r:int option` (cases "option")) THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  REWRITE_TAC[option_DISTINCT; option_INJ] THENL
   [STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[ABSTRACT_FACE_ABSORBED] THEN
    SUBGOAL_THEN `n - degeneracy_length d =
                  (n - &1) - degeneracy_length d'` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC SIMPLEX_ACTION_DEGENERACY THEN ASM_REWRITE_TAC[] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `a:int`)) THEN
  REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`n - &1`; `d':degeneracy`]
    DEGENERACY_SURJECTION_GENERAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  REMOVE_THEN "C" (fun th ->
    W(fun (_,w) -> MP_TAC(PART_MATCH (lhand o rand) th (lhand w)))) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `n - degeneracy_length d - &1 =
                  (n - &1) - degeneracy_length d'` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ASM_REWRITE_TAC[]] THEN
    ASM_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `abstract_member X (n - degeneracy_length d - &1)
      (face X a (n - degeneracy_length d) y)`
    MP_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o el 2 o CONJUNCTS o
      GEN_REWRITE_RULE I [VALID_SIMPLICIAL_SET_ALT]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `face X a (n - degeneracy_length d) y` ABSM_CASES) THEN
  STRIP_TAC THEN
  FIRST_ASSUM(fun th -> FIRST_ASSUM(fun th' ->
    REWRITE_TAC[MATCH_MP ABSTRACT_FACE_FACE (CONJ th th')])) THEN
  ASM_REWRITE_TAC[ABSTRACT_MEMBER_ABSM; ABSTRACT_ACTION_ABSM] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`n - &1`; `d':degeneracy`; `d'':degeneracy`]
    DEGENERACY_SURJECTION_COMPOSE) THEN
  SUBGOAL_THEN `n - degeneracy_length d - &1 =
                (n - &1) - degeneracy_length d'`
    (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th])
  THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; STRIP_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `(n - &1) - degeneracy_length
    d' - degeneracy_length d'' =
                (n - &1) - degeneracy_length
                             (compose_degeneracies d' d'')`
    SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC SIMPLEX_ACTION_DEGENERACY THEN ASM_REWRITE_TAC[] THEN
  ASM_ARITH_TAC);;

(* (C), (B) and (F) of the proof of Lemma "The action", for the
   simplices of dimension n, by induction on n *)
let ACTION_INDUCTION = prove
 (`!X n.
     valid_simplicial_set X /\ &0 <= n
     ==> (!x v rho.
            simplicial_member X n x /\ &0 <= v /\ v <= n /\
            monotone_list (n - &1) rho
            ==> simplex_action X n x
                  (compose_monotone (face_monotone n v) rho) =
                abstract_action X (n - &1) (face X v n x) rho) /\
         (!x mu nu.
            simplicial_member X n x /\ monotone_list n mu /\
            monotone_list (list_length mu - &1) nu
            ==> abstract_action X (list_length mu - &1)
                  (simplex_action X n x mu) nu =
                simplex_action X n x (compose_monotone mu nu)) /\
         (!a i.
            abstract_member X n a /\ &1 <= n /\ &0 <= i /\ i <= n
            ==> abstract_action X n a (face_monotone n i) =
                abstract_face X i n a)`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `!N n.
     valid_simplicial_set X /\ num_of_int n = N /\ &0 <= n
     ==> (!x v rho.
            simplicial_member X n x /\ &0 <= v /\ v <= n /\
            monotone_list (n - &1) rho
            ==> simplex_action X n x
                  (compose_monotone (face_monotone n v) rho) =
                abstract_action X (n - &1) (face X v n x) rho) /\
         (!x mu nu.
            simplicial_member X n x /\ monotone_list n mu /\
            monotone_list (list_length mu - &1) nu
            ==> abstract_action X (list_length mu - &1)
                  (simplex_action X n x mu) nu =
                simplex_action X n x (compose_monotone mu nu)) /\
         (!a i.
            abstract_member X n a /\ &1 <= n /\ &0 <= i /\ i <= n
            ==> abstract_action X n a (face_monotone n i) =
                abstract_face X i n a)`
    (fun th -> MESON_TAC[th]) THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `N:num` THEN
  DISCH_THEN(LABEL_TAC "IH") THEN X_GEN_TAC `n:int` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!m. &0 <= m /\ m < n
        ==> (!x v rho.
               simplicial_member X m x /\ &0 <= v /\ v <= m /\
               monotone_list (m - &1) rho
               ==> simplex_action X m x
                     (compose_monotone (face_monotone m v) rho) =
                   abstract_action X (m - &1) (face X v m x) rho) /\
            (!x mu nu.
               simplicial_member X m x /\ monotone_list m mu /\
               monotone_list (list_length mu - &1) nu
               ==> abstract_action X (list_length mu - &1)
                     (simplex_action X m x mu) nu =
                   simplex_action X m x (compose_monotone mu nu)) /\
            (!a i.
               abstract_member X m a /\ &1 <= m /\ &0 <= i /\ i <= m
               ==> abstract_action X m a (face_monotone m i) =
                   abstract_face X i m a)`
    (LABEL_TAC "LOW") THENL
   [GEN_TAC THEN STRIP_TAC THEN
    REMOVE_THEN "IH" (MP_TAC o SPEC `num_of_int m`) THEN ANTS_TAC THENL
     [EXPAND_TAC "N" THEN MATCH_MP_TAC NUM_OF_INT_LT_INT THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(MP_TAC o SPEC `m:int`) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m x mu nu.
      m <= n - &1 /\ simplicial_member X m x /\ monotone_list m mu /\
      monotone_list (list_length mu - &1) nu
      ==> abstract_action X (list_length mu - &1)
            (simplex_action X m x mu) nu =
          simplex_action X m x (compose_monotone mu nu)`
    ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `&0 <= m` ASSUME_TAC THENL
     [ASM_MESON_TAC[VALID_SIMPLICIAL_SET_ALT]; ALL_TAC] THEN
    USE_THEN "LOW" (MP_TAC o SPEC `m:int`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o el 1 o CONJUNCTS) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a i. abstract_member X (n - &1) a /\ &1 <= n - &1 /\
          &0 <= i /\ i <= n - &1
          ==> abstract_action X (n - &1) a (face_monotone (n - &1) i) =
              abstract_face X i (n - &1) a`
    ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "LOW" (MP_TAC o SPEC `n - &1`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o el 2 o CONJUNCTS) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n:int`] ACTION_FACE_STEP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n:int`] ACTION_COMPOSE_STEP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n:int`]
    ACTION_ABSTRACT_FACE_STEP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `m:int = n` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= m` ASSUME_TAC THENL
   [ASM_MESON_TAC[VALID_SIMPLICIAL_SET_ALT]; ALL_TAC] THEN
  USE_THEN "LOW" (MP_TAC o SPEC `m:int`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MATCH_MP_TAC o el 0 o CONJUNCTS) THEN ASM_REWRITE_TAC[]);;

(* (b) functoriality *)
let ACTION_COMPOSE = prove
 (`!X n a mu nu.
     valid_simplicial_set X /\ abstract_member X n a /\
     monotone_list n mu /\ monotone_list (list_length mu - &1) nu
     ==> abstract_action X (list_length mu - &1)
           (abstract_action X n a mu) nu =
         abstract_action X n a (compose_monotone mu nu)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ABSTRACT_ACTION_COMPOSE_REDUCE THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`X:simplicial_set`; `m:int`] ACTION_INDUCTION) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[VALID_SIMPLICIAL_SET_ALT];
    DISCH_THEN(MATCH_MP_TAC o el 1 o CONJUNCTS) THEN
      ASM_REWRITE_TAC[]]);;

(* (c) the identity, the faces, the degeneracies *)
let ACTION_ELEMENTARY = prove
 (`!X n a.
     valid_simplicial_set X /\ abstract_member X n a
     ==> abstract_action X n a (identity_monotone n) = a /\
         (!i. &1 <= n /\ &0 <= i /\ i <= n
              ==> abstract_action X n a (face_monotone n i) =
                  abstract_face X i n a) /\
         (!j. &0 <= j /\ j <= n
              ==> abstract_action X n a (degeneracy_monotone n j) =
                  degenerate_once j a) /\
         (!m l. degeneracy_valid m l /\ m - degeneracy_length l = n
                ==> abstract_action X n a (degeneracy_surjection m l) =
                    degenerate l a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= n` ASSUME_TAC THENL
   [UNDISCH_TAC `abstract_member X n a` THEN
    STRUCT_CASES_TAC(SPEC `a:abstract_simplex` ABSM_CASES) THEN
    REWRITE_TAC[ABSTRACT_MEMBER_ABSM] THEN STRIP_TAC THEN
    MP_TAC(SPEC `d:degeneracy` DEGENERACY_LENGTH_NONNEG) THEN
    SUBGOAL_THEN `&0 <= n - degeneracy_length d` MP_TAC THENL
     [ASM_MESON_TAC[VALID_SIMPLICIAL_SET_ALT]; INT_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(d ==> a /\ c) /\ b /\ d ==> a /\ b /\ c
    /\ d`) THEN
  REPEAT CONJ_TAC THENL
   [DISCH_TAC THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPECL [`n:int`; `Dgop []`]) THEN
      REWRITE_TAC[DEGENERACY_SURJECTION_EMPTY; degeneracy_valid;
        decreasing_nonnegative; degeneracy_length; list_length; LENGTH;
        INT_SUB_RZERO] THEN
      DISCH_THEN SUBST1_TAC THEN
      STRUCT_CASES_TAC(SPEC `a:abstract_simplex` ABSM_CASES) THEN
      REWRITE_TAC[degenerate; COMPOSE_DEGENERACIES];
      REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`n + &1`; `Dgop [j]`]) THEN
      REWRITE_TAC[GSYM DEGENERACY_MONOTONE_SURJECTION; degeneracy_valid;
        decreasing_nonnegative; degeneracy_length; list_length; LENGTH;
        NOT_CONS_NIL; HD; INT_ARITH `(n + &1) - &1 = n`] THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
      STRUCT_CASES_TAC(SPEC `a:abstract_simplex` ABSM_CASES) THEN
      REWRITE_TAC[degenerate; degenerate_once; compose_degeneracies;
        ITLIST]];
    MP_TAC(SPECL [`X:simplicial_set`; `n:int`] ACTION_INDUCTION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o el 2 o CONJUNCTS) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC `abstract_member X n a` THEN
  STRUCT_CASES_TAC(SPEC `a:abstract_simplex` ABSM_CASES) THEN
  REWRITE_TAC[ABSTRACT_MEMBER_ABSM; ABSTRACT_ACTION_ABSM;
    degenerate] THEN
  STRIP_TAC THEN
  MP_TAC(SPEC `l:degeneracy` DEGENERACY_LENGTH_NONNEG) THEN
    STRIP_TAC THEN
  MP_TAC(SPECL [`m:int`; `l:degeneracy`; `d:degeneracy`]
    DEGENERACY_SURJECTION_COMPOSE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `n - degeneracy_length d =
                m - degeneracy_length (compose_degeneracies l d)`
    SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC SIMPLEX_ACTION_DEGENERACY THEN ASM_REWRITE_TAC[] THEN
  ASM_ARITH_TAC);;

(* (d) a surjection on a non-degenerate simplex *)
let ACTION_SURJECTION = prove
 (`!X n x mu.
     valid_simplicial_set X /\ simplicial_member X n x /\
     monotone_list n mu /\ surjective_onto n mu
     ==> abstract_action X n (abstract_simplex x) mu =
         Absm (Dgop (monotone_repeats (&0) mu)) x`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[abstract_simplex; ABSTRACT_ACTION_ABSM;
    degeneracy_length;
    list_length; LENGTH; INT_SUB_RZERO; DEGENERACY_SURJECTION_EMPTY;
    COMPOSE_MONOTONE_IDENTITY; SIMPLEX_ACTION_SURJECTIVE]);;

(* the degeneracy map sigma_j : [n + 1] -> [n] is a monotone list *)
let DEGENERACY_MONOTONE_LIST = prove
 (`!n j. &0 <= j /\ j <= n
         ==> monotone_list n (degeneracy_monotone n j) /\
             list_length (degeneracy_monotone n j) = n + &2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`n + &1`;
    `Dgop [j]`] DEGENERACY_SURJECTION_GENERAL) THEN
  REWRITE_TAC[GSYM DEGENERACY_MONOTONE_SURJECTION; degeneracy_valid;
    decreasing_nonnegative; degeneracy_length; list_length; LENGTH;
    NOT_CONS_NIL; HD; GSYM ONE; INT_ARITH `(n + &1) - &1 = n`;
    INT_ARITH `(n + &1) + &1 = n + &2`] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[]]);;

(* (e) a repeat makes the result degenerate *)
let ACTION_REPEATS = prove
 (`!X n a mu t.
     valid_simplicial_set X /\ abstract_member X n a /\
     monotone_list n mu /\ repeats_at mu t
     ==> ?b. abstract_member X (list_length mu - &2) b /\
             abstract_action X n a mu = degenerate_once (&t) b`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:int`; `mu:int list`; `t:num`] REPEATS_AT_DEGENERACY)
  THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `mu0:int list` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `SUC t < LENGTH (mu:int list)` ASSUME_TAC THENL
   [ASM_MESON_TAC[repeats_at]; ALL_TAC] THEN
  SUBGOAL_THEN `list_length (mu0:int list) - &1 =
                list_length (mu:int list) - &2 /\
                &0 <= &t /\ &t <= list_length mu - &2`
    STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[list_length] THEN
    UNDISCH_TAC `SUC t < LENGTH (mu:int list)` THEN
    REWRITE_TAC[GSYM INT_OF_NUM_LT; GSYM INT_OF_NUM_SUC] THEN
    DISCH_TAC THEN SUBGOAL_THEN `1 <= LENGTH (mu:int list)` ASSUME_TAC
    THENL [REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN ASM_ARITH_TAC;
           ASM_SIMP_TAC[INT_OF_NUM_SUB] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  EXISTS_TAC `abstract_action X n a mu0` THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN MATCH_MP_TAC ACTION_MEMBER THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  MP_TAC(SPECL [`list_length (mu:int list) - &2`; `&t:int`]
    DEGENERACY_MONOTONE_LIST) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
    [th]) THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `a:abstract_simplex`;
    `mu0:int list`; `degeneracy_monotone (list_length (mu:int
      list) - &2)
      (&t)`] ACTION_COMPOSE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(SPECL [`X:simplicial_set`; `list_length (mu:int list) - &2`;
    `abstract_action X n a mu0`] ACTION_ELEMENTARY) THEN
  ASM_SIMP_TAC[]);;

(* a face of an abstract member is the action of the face map, and an
   abstract member *)
let ABSTRACT_FACE_AS_ACTION = prove
 (`!X n a i.
     valid_simplicial_set X /\ abstract_member X n a /\
     &1 <= n /\ &0 <= i /\ i <= n
     ==> abstract_face X i n a = abstract_action X n a
       (face_monotone n i)
         /\ abstract_member X (n - &1) (abstract_face X i n a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`n:int`; `i:int`] FACE_MONOTONE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `a:abstract_simplex`]
    ACTION_ELEMENTARY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `i:int` o el 1 o
    CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `n - &1 = list_length (face_monotone n i) - &1`
    SUBST1_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC ACTION_MEMBER THEN ASM_REWRITE_TAC[]);;

(* Corollary "Simplicial identities" *)
let ABSTRACT_FACE_FACE_IDENTITY = prove
 (`!X n a i j.
     valid_simplicial_set X /\ abstract_member X n a /\ &2 <= n /\
     &0 <= i /\ i < j /\ j <= n
     ==> abstract_face X i (n - &1) (abstract_face X j n a) =
         abstract_face X (j - &1) (n - &1) (abstract_face X i n a)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!p q. &0 <= p /\ p <= n /\ &0 <= q /\ q <= n - &1
          ==> abstract_face X q (n - &1) (abstract_face X p n a) =
              abstract_action X n a
                (compose_monotone (face_monotone n p)
                   (face_monotone (n - &1) q))`
    (fun th -> SUBGOAL_THEN `i <= n /\ i <= n - &1 /\ &0 <= j /\
                             &0 <= j - &1 /\ j - &1 <= n - &1`
                 STRIP_ASSUME_TAC THENL
                  [ASM_ARITH_TAC; ASM_SIMP_TAC[th]]) THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `a:abstract_simplex`;
      `p:int`] ABSTRACT_FACE_AS_ACTION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN
      ASM_ARITH_TAC; STRIP_TAC] THEN
    MP_TAC(SPECL [`X:simplicial_set`; `n - &1`;
      `abstract_face X p n a`; `q:int`] ABSTRACT_FACE_AS_ACTION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN
      ASM_ARITH_TAC; STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`n:int`; `p:int`] FACE_MONOTONE_FACTS) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
    MP_TAC(SPECL [`n - &1`; `q:int`] FACE_MONOTONE_FACTS) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
    MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `a:abstract_simplex`;
      `face_monotone n p`; `face_monotone (n - &1) q`]
        ACTION_COMPOSE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC;
    AP_TERM_TAC THEN
      MATCH_MP_TAC(CONJUNCT1 COSIMPLICIAL_IDENTITIES) THEN
    ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Lemma "Product simplices".                                                *)
(* ------------------------------------------------------------------------- *)

(* list_filter_map with SOME is the identity *)
let LIST_FILTER_MAP_SOME_ID = prove
 (`!l:A list. list_filter_map (\x. SOME x) l = l`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[list_filter_map] THEN
  CONV_TAC(ONCE_DEPTH_CONV MATCH_CONV) THEN ASM_REWRITE_TAC[]);;

(* without common indices, extract_common_degeneracy extracts nothing *)
let EXTRACT_COMMON_DISJOINT = prove
 (`!k1 k2. ~EX (\x. MEM x k2) k1
           ==> extract_common_degeneracy (Dgop k1) (Dgop k2) =
               (Dgop [],Dgop k1,Dgop k2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FILTER (\x. MEM x k2) k1 = []:int list` ASSUME_TAC THENL
   [POP_ASSUM MP_TAC THEN SPEC_TAC(`k1:int list`,`k1:int list`) THEN
    LIST_INDUCT_TAC THEN ASM_SIMP_TAC[FILTER; EX; DE_MORGAN_THM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[extract_common_degeneracy; degeneracy_indices;
    LET_DEF; LET_END_DEF; MEM; FILTER; list_length; LENGTH;
    INT_SUB_RZERO; LIST_FILTER_MAP_SOME_ID]);;

(* product_simplex on two Absm, given extract_common_degeneracy *)
let PRODUCT_SIMPLEX_EXTRACT = prove
 (`!d1 d2 x y c r1 r2.
     extract_common_degeneracy d1 d2 = (c,r1,r2)
     ==> product_simplex (Absm d1 x) (Absm d2 y) =
         Absm c (Crpr (Absm r1 x) (Absm r2 y))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[product_simplex] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN REFL_TAC);;

(* (a) a pair without common degeneracies *)
let PRODUCT_SIMPLEX_DISJOINT = prove
 (`!u v. disjoint_degeneracies (absm_degeneracy u) (absm_degeneracy v)
         ==> product_simplex u v = Absm (Dgop []) (Crpr u v)`,
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(SPEC `u:abstract_simplex` ABSM_CASES) THEN
  STRUCT_CASES_TAC(SPEC `v:abstract_simplex` ABSM_CASES) THEN
  STRUCT_CASES_TAC(SPEC `d:degeneracy` DGOP_CASES) THEN
  STRUCT_CASES_TAC(SPEC `d':degeneracy` DGOP_CASES) THEN
  REWRITE_TAC[disjoint_degeneracies; absm_degeneracy;
    degeneracy_indices] THEN
  DISCH_TAC THEN MATCH_MP_TAC PRODUCT_SIMPLEX_EXTRACT THEN
  ASM_SIMP_TAC[EXTRACT_COMMON_DISJOINT]);;

(* (b) the common degeneracy and the rest *)
let PRODUCT_SIMPLEX_PARTS = prove
 (`!X Y n u v.
     valid_simplicial_set X /\ valid_simplicial_set Y /\
     abstract_member X n u /\ abstract_member Y n v
     ==> ?c u' v'.
           product_simplex u v = Absm c (Crpr u' v') /\
           u = degenerate c u' /\ v = degenerate c v' /\
           degeneracy_valid n c /\
           abstract_member X (n - degeneracy_length c) u' /\
           abstract_member Y (n - degeneracy_length c) v' /\
           disjoint_degeneracies (absm_degeneracy u')
             (absm_degeneracy v')`,
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(SPEC `u:abstract_simplex` ABSM_CASES) THEN
  STRUCT_CASES_TAC(SPEC `v:abstract_simplex` ABSM_CASES) THEN
  REWRITE_TAC[ABSTRACT_MEMBER_ABSM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?c r1 r2. extract_common_degeneracy d d' = (c,r1,r2)`
    STRIP_ASSUME_TAC THENL [MESON_TAC[PAIR_SURJECTIVE]; ALL_TAC] THEN
  MP_TAC(SPECL [`n:int`; `d:degeneracy`; `d':degeneracy`;
    `c:degeneracy`;
    `r1:degeneracy`; `r2:degeneracy`]
    (CONJUNCT1 EXTRACT_COMMON_DEGENERACY)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`c:degeneracy`; `Absm r1 y`; `Absm r2 y'`] THEN
  ASM_SIMP_TAC[PRODUCT_SIMPLEX_EXTRACT; degenerate; absm_degeneracy;
    ABSTRACT_MEMBER_ABSM] THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check
    (fun th -> is_var(rand(concl th))))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[COMPOSE_DEGENERACIES;
    INT_ARITH `n - (c + r) = (n - c) - r:int`]) THEN
  ASM_REWRITE_TAC[]);;

(* (c) a common degeneracy comes out *)
let PRODUCT_SIMPLEX_DEGENERATE = prove
 (`!X Y m j u v.
     valid_simplicial_set X /\ valid_simplicial_set Y /\
     degeneracy_valid m j /\
     abstract_member X (m - degeneracy_length j) u /\
     abstract_member Y (m - degeneracy_length j) v
     ==> product_simplex (degenerate j u) (degenerate j v) =
         degenerate j (product_simplex u v)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`X:simplicial_set`; `Y:simplicial_set`;
    `m - degeneracy_length j`; `u:abstract_simplex`;
      `v:abstract_simplex`]
    PRODUCT_SIMPLEX_PARTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:degeneracy` (X_CHOOSE_THEN
    `u':abstract_simplex`
    (X_CHOOSE_THEN `v':abstract_simplex` STRIP_ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `u':abstract_simplex` ABSM_CASES) THEN
  DISCH_THEN(X_CHOOSE_THEN `r1:degeneracy` (X_CHOOSE_THEN `x:simplex`
    SUBST_ALL_TAC)) THEN
  MP_TAC(SPEC `v':abstract_simplex` ABSM_CASES) THEN
  DISCH_THEN(X_CHOOSE_THEN `r2:degeneracy` (X_CHOOSE_THEN `y:simplex`
    SUBST_ALL_TAC)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ABSTRACT_MEMBER_ABSM;
    absm_degeneracy]) THEN
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC o
    check (is_conj o concl))) THEN
  REWRITE_TAC[degenerate] THEN
  SUBGOAL_THEN `&0 <= m - degeneracy_length j - degeneracy_length c -
                     degeneracy_length r1` ASSUME_TAC THENL
   [ASM_MESON_TAC[VALID_SIMPLICIAL_SET_ALT]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= m` ASSUME_TAC THENL
   [MP_TAC(SPEC `j:degeneracy` DEGENERACY_LENGTH_NONNEG) THEN
    MP_TAC(SPEC `c:degeneracy` DEGENERACY_LENGTH_NONNEG) THEN
    MP_TAC(SPEC `r1:degeneracy` DEGENERACY_LENGTH_NONNEG) THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`m:int`; `j:degeneracy`; `c:degeneracy`;
    `r1:degeneracy`]
    COMPOSE_DEGENERACIES_ASSOC) THEN
  MP_TAC(SPECL [`m:int`; `j:degeneracy`; `c:degeneracy`;
    `r2:degeneracy`]
    COMPOSE_DEGENERACIES_ASSOC) THEN
  ASM_SIMP_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  MP_TAC(SPECL [`m:int`; `j:degeneracy`; `c:degeneracy`]
    DEGENERACY_SURJECTION_COMPOSE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC PRODUCT_SIMPLEX_EXTRACT THEN
  MATCH_MP_TAC(CONJUNCT2 EXTRACT_COMMON_DEGENERACY) THEN
  EXISTS_TAC `m:int` THEN
  ASM_REWRITE_TAC[INT_ARITH `m - (j + c) = (m - j) - c:int`]);;

(* (d) a common degeneracy s_t gives the zero chain *)
let PRODUCT_SIMPLEX_COMMON_REPEAT = prove
 (`!X Y n t u v.
     valid_simplicial_set X /\ valid_simplicial_set Y /\
     &0 <= t /\ t < n /\
     abstract_member X (n - &1) u /\ abstract_member Y (n - &1) v
     ==> abstract_is_degenerate
           (product_simplex (degenerate_once t u) (degenerate_once t v))
             /\
         abstract_frag
           (product_simplex (degenerate_once t u)
             (degenerate_once t v)) =
         frag_0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN
  REWRITE_TAC[ABSTRACT_FRAG_DEGENERATE] THEN
  SUBGOAL_THEN `!w. degenerate_once t w = degenerate (Dgop [t]) w`
    (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN STRUCT_CASES_TAC(SPEC `w:abstract_simplex` ABSM_CASES)
    THEN REWRITE_TAC[degenerate; degenerate_once; compose_degeneracies;
      ITLIST];
    ALL_TAC] THEN
  MP_TAC(SPECL [`X:simplicial_set`; `Y:simplicial_set`; `n:int`;
    `Dgop [t]`; `u:abstract_simplex`; `v:abstract_simplex`]
    PRODUCT_SIMPLEX_DEGENERATE) THEN
  ASM_REWRITE_TAC[degeneracy_valid; decreasing_nonnegative;
    NOT_CONS_NIL;
    HD; degeneracy_length; list_length; LENGTH; GSYM ONE] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  STRUCT_CASES_TAC(SPEC `product_simplex u v` ABSM_CASES) THEN
  STRUCT_CASES_TAC(SPEC `d:degeneracy` DGOP_CASES) THEN
  REWRITE_TAC[degenerate; compose_degeneracies; ITLIST;
    insert_degeneracy; abstract_is_degenerate; degeneracy_is_identity;
    GSYM LENGTH_EQ_NIL; LENGTH_INSERT_INDEX; NOT_SUC]);;

(* d o [] = d for a valid degeneracy d: both are the degeneracy of the
   repeats of the same surjection *)
let COMPOSE_DEGENERACIES_RIGHT_IDENTITY = prove
 (`!m d. &0 <= m /\ degeneracy_valid m d
         ==> compose_degeneracies d (Dgop []) = d`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`m:int`; `d:degeneracy`; `Dgop []`]
    DEGENERACY_SURJECTION_COMPOSE) THEN
  ASM_REWRITE_TAC[degeneracy_valid; decreasing_nonnegative;
    DEGENERACY_SURJECTION_EMPTY] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`m:int`; `d:degeneracy`]
    DEGENERACY_SURJECTION_GENERAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  MP_TAC(SPECL [`m:int`; `compose_degeneracies d (Dgop [])`]
    DEGENERACY_SURJECTION_GENERAL) THEN
  ASM_SIMP_TAC[COMPOSE_MONOTONE_IDENTITY] THEN
  DISCH_THEN(SUBST1_TAC o SYM o last o CONJUNCTS) THEN
  ASM_REWRITE_TAC[]);;

(* the face d_i of s_c w through the action: w . (pi_c o delta_i) *)
let ABSTRACT_FACE_DEGENERATE_ACTION = prove
 (`!X n c w i.
     valid_simplicial_set X /\ degeneracy_valid n c /\
     abstract_member X (n - degeneracy_length c) w /\
     &1 <= n /\ &0 <= i /\ i <= n
     ==> abstract_face X i n (degenerate c w) =
         abstract_action X (n - degeneracy_length c) w
           (compose_monotone (degeneracy_surjection n c)
              (face_monotone n i))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:int`; `c:degeneracy`] DEGENERACY_SURJECTION_GENERAL)
  THEN ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN
    ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n - degeneracy_length c`;
    `w:abstract_simplex`] ACTION_ELEMENTARY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`n:int`; `c:degeneracy`] o last o
    CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n - degeneracy_length c`;
    `w:abstract_simplex`; `degeneracy_surjection n c`]
    ACTION_MEMBER) THEN
  ASM_REWRITE_TAC[INT_ARITH `(n + &1) - &1 = n`] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`n:int`; `i:int`] FACE_MONOTONE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ABSTRACT_FACE_AS_ACTION] THEN
  MP_TAC(SPECL [`X:simplicial_set`; `n - degeneracy_length c`;
    `w:abstract_simplex`; `degeneracy_surjection n c`;
    `face_monotone n i`] ACTION_COMPOSE) THEN
  ASM_REWRITE_TAC[INT_ARITH `(n + &1) - &1 = n`]);;

(* the parts of the product of two simplicial sets *)
let PRODUCT_SET_PARTS = prove
 (`(!X Y n s.
      simplicial_member (product_set X Y) n s <=>
      ?u v. s = Crpr u v /\
            disjoint_degeneracies (absm_degeneracy u)
              (absm_degeneracy v) /\
            abstract_member X n u /\ abstract_member Y n v) /\
   (!X Y. base_point (product_set X Y) =
          Crpr (abstract_simplex (base_point X))
            (abstract_simplex (base_point Y))) /\
   (!X Y i n u v.
      face (product_set X Y) i n (Crpr u v) =
      product_simplex (abstract_face X i n u) (abstract_face Y i n v))`,
  REWRITE_TAC[product_set; simplicial_set; LET_DEF; LET_END_DEF;
    simplicial_member; base_point; face] THEN
  REPEAT GEN_TAC THEN
  MP_TAC(SPEC `s:simplex` (CONJUNCT1 (cases "simplex"))) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  TRY(STRUCT_CASES_TAC(SPEC `a0:abstract_simplex` ABSM_CASES) THEN
      STRUCT_CASES_TAC(SPEC `a1:abstract_simplex` ABSM_CASES)) THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  REWRITE_TAC[distinctness "simplex"; injectivity "simplex"] THEN
  REWRITE_TAC[GSYM CONJ_ASSOC; RIGHT_EXISTS_AND_THM; UNWIND_THM1;
    absm_degeneracy]);;

(* (e) membership and faces in the product *)
let PRODUCT_SIMPLEX_FACE = prove
 (`!X Y n u v.
     valid_simplicial_set X /\ valid_simplicial_set Y /\
     abstract_member X n u /\ abstract_member Y n v
     ==> abstract_member (product_set X Y) n (product_simplex u v) /\
         (!i. &1 <= n /\ &0 <= i /\ i <= n
              ==> abstract_face (product_set X Y) i n
                    (product_simplex u v) =
                  product_simplex (abstract_face X i n u)
                    (abstract_face Y i n v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`X:simplicial_set`; `Y:simplicial_set`; `n:int`;
    `u:abstract_simplex`; `v:abstract_simplex`]
      PRODUCT_SIMPLEX_PARTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:degeneracy` (X_CHOOSE_THEN
    `u':abstract_simplex`
    (X_CHOOSE_THEN `v':abstract_simplex` STRIP_ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[ABSTRACT_MEMBER_ABSM; PRODUCT_SET_PARTS] THEN
  CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [`u':abstract_simplex`; `v':abstract_simplex`]
    THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= n - degeneracy_length c` ASSUME_TAC THENL
   [UNDISCH_TAC `abstract_member X (n - degeneracy_length c) u'` THEN
    STRUCT_CASES_TAC(SPEC `u':abstract_simplex` ABSM_CASES) THEN
    REWRITE_TAC[ABSTRACT_MEMBER_ABSM] THEN STRIP_TAC THEN
    MP_TAC(SPEC `d:degeneracy` DEGENERACY_LENGTH_NONNEG) THEN
    SUBGOAL_THEN `&0 <= n - degeneracy_length c - degeneracy_length d`
      MP_TAC THENL
     [ASM_MESON_TAC[VALID_SIMPLICIAL_SET_ALT]; INT_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPEC `face_of_degeneracy i c` PAIR_SURJECTIVE) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`c':degeneracy`; `r:int option`] THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`n:int`; `c:degeneracy`; `i:int`; `c':degeneracy`;
    `r:int option`] DEGENERACY_SURJECTION_FACE) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `r:int option` (cases "option")) THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  REWRITE_TAC[option_DISTINCT; option_INJ] THENL
   [STRIP_TAC THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP
      ABSTRACT_FACE_ABSORBED th])
    THEN SUBGOAL_THEN
     `!Z w. valid_simplicial_set Z /\
            abstract_member Z (n - degeneracy_length c) w
            ==> abstract_face Z i n (degenerate c w) = degenerate c' w`
      ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
       ASM_SIMP_TAC[ABSTRACT_FACE_DEGENERATE_ACTION]
      THEN
      MP_TAC(SPECL [`Z:simplicial_set`; `n - degeneracy_length c`;
        `w:abstract_simplex`] ACTION_ELEMENTARY) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL [`n - &1`; `c':degeneracy`] o last o
        CONJUNCTS) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(SPECL [`X:simplicial_set`; `Y:simplicial_set`; `n - &1`;
      `c':degeneracy`; `u':abstract_simplex`; `v':abstract_simplex`]
      PRODUCT_SIMPLEX_DEGENERATE) THEN
    SUBGOAL_THEN `(n - &1) - degeneracy_length c' =
                  n - degeneracy_length c` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[PRODUCT_SIMPLEX_DISJOINT; degenerate] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC COMPOSE_DEGENERACIES_RIGHT_IDENTITY THEN
    EXISTS_TAC `n - &1` THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `a:int`)) THEN
  REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!Z w. valid_simplicial_set Z /\
          abstract_member Z (n - degeneracy_length c) w
          ==> abstract_member Z (n - degeneracy_length c - &1)
                (abstract_face Z a (n - degeneracy_length c) w) /\
              abstract_face Z i n (degenerate c w) =
              degenerate c' (abstract_face Z a
                (n - degeneracy_length c) w)`
    ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(n - &1) - degeneracy_length c' =
                  n - degeneracy_length c - &1` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`Z:simplicial_set`; `n - degeneracy_length c`;
      `w:abstract_simplex`; `a:int`] ABSTRACT_FACE_AS_ACTION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th] THEN
      ASSUME_TAC(REWRITE_RULE[CONJUNCT1 th] (CONJUNCT2 th))) THEN
    MP_TAC(SPECL [`Z:simplicial_set`; `n:int`; `c:degeneracy`;
      `w:abstract_simplex`;
        `i:int`] ABSTRACT_FACE_DEGENERATE_ACTION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    UNDISCH_TAC `compose_monotone (degeneracy_surjection n c)
                   (face_monotone n i) =
                 compose_monotone (face_monotone
                   (n - degeneracy_length c) a)
                   (degeneracy_surjection (n - &1) c')` THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(SPECL [`n - degeneracy_length c`; `a:int`]
      FACE_MONOTONE_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`n - &1`; `c':degeneracy`]
      DEGENERACY_SURJECTION_GENERAL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`Z:simplicial_set`; `n - degeneracy_length c`;
      `w:abstract_simplex`; `face_monotone (n - degeneracy_length c) a`;
      `degeneracy_surjection (n - &1) c'`] ACTION_COMPOSE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(SPECL [`Z:simplicial_set`; `n - degeneracy_length c - &1`;
      `abstract_action Z (n - degeneracy_length c) w
         (face_monotone (n - degeneracy_length c) a)`]
      ACTION_ELEMENTARY) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`n - &1`; `c':degeneracy`] o last o
      CONJUNCTS) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(SPECL [`X:simplicial_set`; `Y:simplicial_set`; `n - &1`;
    `c':degeneracy`;
    `abstract_face X a (n - degeneracy_length c) u'`;
    `abstract_face Y a (n - degeneracy_length c) v'`]
    PRODUCT_SIMPLEX_DEGENERATE) THEN
  SUBGOAL_THEN `(n - &1) - degeneracy_length c' =
                n - degeneracy_length c - &1` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  UNDISCH_TAC `abstract_member X (n - degeneracy_length c) u'` THEN
  UNDISCH_TAC `abstract_member Y (n - degeneracy_length c) v'` THEN
  MAP_EVERY (fun t -> STRUCT_CASES_TAC(SPEC t ABSM_CASES))
    [`u':abstract_simplex`; `v':abstract_simplex`] THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(ISPEC `product_simplex
    (abstract_face X a (n - degeneracy_length c) (Absm d y))
    (abstract_face Y a (n - degeneracy_length c) (Absm d' y'))`
    ABSM_CASES) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[degenerate] THEN
  MATCH_MP_TAC ABSTRACT_FACE_FACE THEN EXISTS_TAC `a:int` THEN
  ASM_REWRITE_TAC[PRODUCT_SET_PARTS]);;

(* ------------------------------------------------------------------------- *)
(* Theorem "VALID_PRODUCT_SET".                                              *)
(* ------------------------------------------------------------------------- *)

let VALID_PRODUCT_SET = prove
 (`!X Y. valid_simplicial_set X /\ valid_simplicial_set Y
         ==> valid_simplicial_set (product_set X Y)`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC I [VALID_SIMPLICIAL_SET_ALT] THEN
  REWRITE_TAC[PRODUCT_SET_PARTS] THEN REPEAT CONJ_TAC THENL
   [REPEAT GEN_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `u:abstract_simplex` MP_TAC) THEN
    STRUCT_CASES_TAC(SPEC `u:abstract_simplex` ABSM_CASES) THEN
    REWRITE_TAC[ABSTRACT_MEMBER_ABSM] THEN STRIP_TAC THEN
    MP_TAC(SPEC `d:degeneracy` DEGENERACY_LENGTH_NONNEG) THEN
    SUBGOAL_THEN `&0 <= n - degeneracy_length d` MP_TAC THENL
     [ASM_MESON_TAC[VALID_SIMPLICIAL_SET_ALT]; INT_ARITH_TAC];
    MAP_EVERY EXISTS_TAC [`abstract_simplex (base_point X)`;
      `abstract_simplex (base_point Y)`] THEN
    REWRITE_TAC[abstract_simplex; absm_degeneracy;
      disjoint_degeneracies;
      degeneracy_indices; EX; ABSTRACT_MEMBER_ABSM; degeneracy_valid;
      decreasing_nonnegative; degeneracy_length; list_length; LENGTH;
      INT_SUB_RZERO] THEN
    ASM_MESON_TAC[VALID_SIMPLICIAL_SET_ALT];
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `u:abstract_simplex`
      (X_CHOOSE_THEN `v:abstract_simplex` STRIP_ASSUME_TAC))
      STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[PRODUCT_SET_PARTS] THEN
    MP_TAC(SPECL [`X:simplicial_set`; `Y:simplicial_set`; `n - &1`;
      `abstract_face X i n u`; `abstract_face Y i n v`]
      PRODUCT_SIMPLEX_FACE) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `u:abstract_simplex`;
        `i:int`] ABSTRACT_FACE_AS_ACTION);
      MP_TAC(SPECL [`Y:simplicial_set`; `n:int`; `v:abstract_simplex`;
        `i:int`] ABSTRACT_FACE_AS_ACTION)] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `u:abstract_simplex`
    (X_CHOOSE_THEN `v:abstract_simplex` STRIP_ASSUME_TAC))
    STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[PRODUCT_SET_PARTS] THEN
  SUBGOAL_THEN
   `!p q. &0 <= p /\ p <= n /\ &0 <= q /\ q <= n - &1
          ==> abstract_face (product_set X Y) q (n - &1)
                (product_simplex (abstract_face X p n u)
                   (abstract_face Y p n v)) =
              product_simplex
                (abstract_face X q (n - &1) (abstract_face X p n u))
                (abstract_face Y q (n - &1) (abstract_face Y p n v))`
    (fun th -> SUBGOAL_THEN `i <= n /\ i <= n - &1 /\ &0 <= j /\
                             &0 <= j - &1 /\ j - &1 <= n - &1`
                 STRIP_ASSUME_TAC THENL
                  [ASM_ARITH_TAC; ASM_SIMP_TAC[th]]) THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`X:simplicial_set`; `Y:simplicial_set`; `n - &1`;
      `abstract_face X p n u`; `abstract_face Y p n v`]
      PRODUCT_SIMPLEX_FACE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MP_TAC(SPECL [`X:simplicial_set`; `n:int`; `u:abstract_simplex`;
          `p:int`] ABSTRACT_FACE_AS_ACTION);
        MP_TAC(SPECL [`Y:simplicial_set`; `n:int`; `v:abstract_simplex`;
          `p:int`] ABSTRACT_FACE_AS_ACTION)] THEN
      (ANTS_TAC THENL
        [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; SIMP_TAC[]]);
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_ARITH_TAC];
    BINOP_TAC THEN MATCH_MP_TAC ABSTRACT_FACE_FACE_IDENTITY THEN
    ASM_REWRITE_TAC[]]);;
