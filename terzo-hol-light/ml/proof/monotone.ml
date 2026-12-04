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
let degeneracy_surjection = new_recursive_definition degeneracy_RECURSION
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

(* (a) composites of monotone lists are monotone *)
let MONOTONE_LIST_COMPOSE = prove
 (`!n mu nu. monotone_list n mu /\ monotone_list (list_length mu - &1) nu
             ==> monotone_list n (compose_monotone mu nu)`,
  HOLE_TAC);;

(* (a) composition is associative where the values of rho fit *)
let COMPOSE_MONOTONE_ASSOC = prove
 (`!mu nu rho.
     ALL (\i. &0 <= i /\ i < list_length nu) rho
     ==> compose_monotone (compose_monotone mu nu) rho =
         compose_monotone mu (compose_monotone nu rho)`,
  HOLE_TAC);;

(* (a) the identities *)
let COMPOSE_MONOTONE_IDENTITY = prove
 (`!n mu. monotone_list n mu
          ==> compose_monotone mu (identity_monotone (list_length mu - &1)) =
              mu /\
              compose_monotone (identity_monotone n) mu = mu`,
  HOLE_TAC);;

(* (b) the derivative of a composite *)
let DERIVATIVE_MONOTONE_COMPOSE = prove
 (`!mu nu. ALL (\i. &0 <= i /\ i < list_length mu) nu
           ==> derivative_monotone (compose_monotone mu nu) =
               compose_monotone (derivative_monotone mu)
                 (derivative_monotone nu)`,
  HOLE_TAC);;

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
  HOLE_TAC);;

(* (b) delta_0 o mu = mu' o delta_0: both raise every value by one *)
let FACE_ZERO_COMPOSE = prove
 (`!n mu. monotone_list n mu
          ==> compose_monotone (face_monotone (n + &1) (&0)) mu =
              MAP (\v. v + &1) mu /\
              compose_monotone (derivative_monotone mu)
                (face_monotone (list_length mu) (&0)) =
              MAP (\v. v + &1) mu`,
  HOLE_TAC);;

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
  HOLE_TAC);;

(* (d) delta_n o sigma_(n-1) repeats at n - 1 *)
let SHIH_ERROR_REPEATS = prove
 (`!n. &1 <= n
       ==> repeats_at
             (compose_monotone (face_monotone n n)
                (degeneracy_monotone (n - &1) (n - &1)))
             (num_of_int n - 1)`,
  HOLE_TAC);;

(* (e) repeats survive composition *)
let REPEATS_AT_COMPOSE = prove
 (`(!mu nu t. repeats_at nu t ==> repeats_at (compose_monotone mu nu) t) /\
   (!mu nu t. SUC t < LENGTH nu /\ &0 <= EL t nu /\
              EL (SUC t) nu = EL t nu + &1 /\
              repeats_at mu (num_of_int (EL t nu))
              ==> repeats_at (compose_monotone mu nu) t)`,
  HOLE_TAC);;

(* (e) a list that repeats at t is a list after sigma_t *)
let REPEATS_AT_DEGENERACY = prove
 (`!n mu t. monotone_list n mu /\ repeats_at mu t
            ==> ?mu0. monotone_list n mu0 /\
                      LENGTH mu0 = LENGTH mu - 1 /\
                      mu = compose_monotone mu0
                             (degeneracy_monotone (list_length mu - &2)
                                (&t))`,
  HOLE_TAC);;

(* (f) the largest missed value *)
let LARGEST_MISSED = prove
 (`!n mu. monotone_list n mu /\ ~surjective_onto n mu
          ==> &0 <= largest_missed n mu /\ largest_missed n mu <= n /\
              ~MEM (largest_missed n mu) mu /\
              !w. largest_missed n mu < w /\ w <= n ==> MEM w mu`,
  HOLE_TAC);;

(* (f) a list that misses v is a list after delta_v *)
let LOWER_MONOTONE = prove
 (`!n mu v. monotone_list n mu /\ &0 <= v /\ v <= n /\ ~MEM v mu
            ==> &1 <= n /\ monotone_list (n - &1) (lower_monotone v mu) /\
                LENGTH (lower_monotone v mu) = LENGTH mu /\
                mu = compose_monotone (face_monotone n v)
                       (lower_monotone v mu)`,
  HOLE_TAC);;

(* (f) lowering undoes delta_v, and the missed values of delta_v o rho *)
let LOWER_FACE_MONOTONE = prove
 (`(!n rho v. monotone_list (n - &1) rho /\ &0 <= v /\ v <= n
              ==> lower_monotone v
                    (compose_monotone (face_monotone n v) rho) = rho) /\
   (!n rho v w. monotone_list (n - &1) rho /\ &0 <= v /\ v < w /\
                w <= n /\
                ~MEM w (compose_monotone (face_monotone n v) rho)
                ==> ~MEM (w - &1) rho)`,
  HOLE_TAC);;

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
             monotone_repeats (&0) (degeneracy_surjection n (Dgop k)) = k`,
  HOLE_TAC);;

(* (g) a monotone surjection is the surjection of its repeats *)
let SURJECTION_REPEATS = prove
 (`!k mu. monotone_list k mu /\ surjective_onto k mu
          ==> degeneracy_valid (list_length mu - &1)
                (Dgop (monotone_repeats (&0) mu)) /\
              list_length (monotone_repeats (&0) mu) =
              (list_length mu - &1) - k /\
              degeneracy_surjection (list_length mu - &1)
                (Dgop (monotone_repeats (&0) mu)) = mu`,
  HOLE_TAC);;

(* (g) the elements of monotone_repeats are the repeats *)
let MEM_MONOTONE_REPEATS = prove
 (`!mu x. MEM x (monotone_repeats (&0) mu) <=>
          ?t. x = &t /\ repeats_at mu t`,
  HOLE_TAC);;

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
  HOLE_TAC);;

(* (h) compose_degeneracies is associative on valid degeneracies *)
let COMPOSE_DEGENERACIES_ASSOC = prove
 (`!m j c r.
     &0 <= m /\ degeneracy_valid m j /\
     degeneracy_valid (m - degeneracy_length j) c /\
     degeneracy_valid (m - degeneracy_length j - degeneracy_length c) r
     ==> compose_degeneracies j (compose_degeneracies c r) =
         compose_degeneracies (compose_degeneracies j c) r`,
  HOLE_TAC);;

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
  HOLE_TAC);;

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
  HOLE_TAC);;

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
       (compose_monotone (degeneracy_surjection n (absm_degeneracy a)) mu)`;;

(* ------------------------------------------------------------------------- *)
(* Lemma "The action".                                                       *)
(* ------------------------------------------------------------------------- *)

(* list_init depends only on the values of the function on [0, m) *)
let LIST_INIT_CONG = prove
 (`!m (f:int->A) g. (!i. &0 <= i /\ i < m ==> f i = g i)
                    ==> list_init m f = list_init m g`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[list_init] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM(ASSUME_TAC o MATCH_MP INT_OF_NUM_OF_INT o
    REWRITE_RULE[INT_NOT_LT]) THEN
  REWRITE_TAC[LIST_EQ; LENGTH_LIST_INIT_NUM] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[EL_LIST_INIT_NUM] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[INT_POS] THEN
  UNDISCH_TAC `n < num_of_int m` THEN
  REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN ASM_REWRITE_TAC[]);;

(* the surjection of the identity degeneracy is the identity *)
let DEGENERACY_SURJECTION_EMPTY = prove
 (`!n. degeneracy_surjection n (Dgop []) = identity_monotone n`,
  REWRITE_TAC[degeneracy_surjection; identity_monotone; FILTER;
    list_length; LENGTH; INT_SUB_RZERO]);;

(* the degeneracy map sigma_j is the surjection of s_j *)
let DEGENERACY_MONOTONE_SURJECTION = prove
 (`!n j. degeneracy_monotone n j =
         degeneracy_surjection (n + &1) (Dgop [j])`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[degeneracy_monotone; degeneracy_surjection;
    INT_ARITH `(n + &1) + &1 = n + &2`] THEN
  MATCH_MP_TAC LIST_INIT_CONG THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[FILTER] THEN REPEAT COND_CASES_TAC THEN
  REWRITE_TAC[list_length; LENGTH] THEN ASM_ARITH_TAC);;

(* a monotone list is nonempty, into a nonempty [0, n] *)
let MONOTONE_LIST_NONEMPTY = prove
 (`!n mu. monotone_list n mu ==> &0 <= n /\ &1 <= list_length mu`,
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `mu:int list` list_CASES) THEN
  REWRITE_TAC[monotone_list; NOT_CONS_NIL; ALL; list_length; LENGTH;
    GSYM INT_OF_NUM_SUC] THEN
  INT_ARITH_TAC);;

(* the values of a monotone list into [0, m - 1] are in [0, m) *)
let MONOTONE_LIST_RANGE = prove
 (`!m rho. monotone_list (m - &1) rho
           ==> ALL (\i. &0 <= i /\ i < m) rho`,
  REWRITE_TAC[monotone_list] THEN REPEAT STRIP_TAC THEN
  UNDISCH_TAC `ALL (\v. &0 <= v /\ v <= m - &1) rho` THEN
  MATCH_MP_TAC MONO_ALL THEN SIMP_TAC[] THEN INT_ARITH_TAC);;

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
   k (k < i) and k + 1 (k >= i) *)
let FACE_MONOTONE_PROPERTIES = prove
 (`!n i. &1 <= n /\ &0 <= i /\ i <= n
         ==> monotone_list n (face_monotone n i) /\
             list_length (face_monotone n i) = n /\
             !k. &0 <= k /\ k < n
                 ==> list_nth (face_monotone n i) k =
                     if k < i then k else k + &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[face_monotone; LIST_INIT_PROPERTIES;
    INT_ARITH `&1 <= n ==> &0 <= n`] THEN
  REWRITE_TAC[monotone_list; GSYM ALL_MEM; LIST_INIT_PROPERTIES] THEN
  REPEAT CONJ_TAC THENL
   [ONCE_REWRITE_TAC[GSYM LENGTH_EQ_NIL] THEN
    MP_TAC(ISPECL [`n:int`; `\k. if k < i then k else k + &1`]
      LIST_INIT_PROPERTIES) THEN
    ASM_SIMP_TAC[INT_ARITH `&1 <= n ==> &0 <= n`; list_length] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM INT_OF_NUM_EQ; th]) THEN
    ASM_ARITH_TAC;
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `j:num` THEN
  MP_TAC(ISPECL [`n:int`; `\k. if k < i then k else k + &1`]
    LIST_INIT_PROPERTIES) THEN
  ASM_SIMP_TAC[INT_ARITH `&1 <= n ==> &0 <= n`; list_length;
    list_nth] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(fun th -> MP_TAC(SPEC `&(SUC j):int` th) THEN
    MP_TAC(SPEC `&j:int` th)) THEN
  REWRITE_TAC[NUM_OF_INT_OF_NUM; INT_POS] THEN
  UNDISCH_TAC `SUC j < LENGTH (list_init n
    (\k. if k < i then k else k + &1))` THEN
  ASM_REWRITE_TAC[GSYM INT_OF_NUM_LT; GSYM INT_OF_NUM_SUC] THEN
  DISCH_TAC THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  ASM_ARITH_TAC);;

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
  FIRST_ASSUM(MP_TAC o MATCH_MP MONOTONE_LIST_RANGE) THEN
  REWRITE_TAC[GSYM ALL_MEM; compose_monotone; MEM_MAP] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `x:int`) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  UNDISCH_TAC `v = list_nth (face_monotone n v) x` THEN
  MP_TAC(SPECL [`n:int`; `v:int`] FACE_MONOTONE_PROPERTIES) THEN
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
    ASM_SIMP_TAC[MONOTONE_LIST_RANGE];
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
  MP_TAC(SPECL [`n:int`; `v:int`] FACE_MONOTONE_PROPERTIES) THEN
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
  MP_TAC(SPECL [`n - &1`; `v:int`] FACE_MONOTONE_PROPERTIES) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`n - &1`; `w - &1`] FACE_MONOTONE_PROPERTIES) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `ALL (\i. &0 <= i /\ i < n - &1) rho1` ASSUME_TAC THENL
   [MATCH_MP_TAC MONOTONE_LIST_RANGE THEN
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
    MP_TAC(SPECL [`n - &1`; `j:int`] FACE_MONOTONE_PROPERTIES) THEN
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
  MATCH_MP_TAC MONOTONE_LIST_RANGE THEN ASM_REWRITE_TAC[]);;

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
  MP_TAC(SPECL [`n:int`; `i:int`] FACE_MONOTONE_PROPERTIES) THEN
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
    MP_TAC(SPECL [`n:int`; `p:int`] FACE_MONOTONE_PROPERTIES) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
    MP_TAC(SPECL [`n - &1`; `q:int`] FACE_MONOTONE_PROPERTIES) THEN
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
  MP_TAC(SPECL [`n:int`; `i:int`] FACE_MONOTONE_PROPERTIES) THEN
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
      FACE_MONOTONE_PROPERTIES) THEN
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
