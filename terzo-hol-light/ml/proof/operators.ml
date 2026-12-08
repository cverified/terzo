(* ========================================================================= *)
(* Bivariate operators, the operators of the Eilenberg-Zilber reduction and  *)
(* their identities (blueprint, section "Cartesian products and the          *)
(* Eilenberg-Zilber reduction", subsections "Bivariate operators" to "The    *)
(* shapes of the terms").                                                    *)
(* ========================================================================= *)

needs "proof/monotone.ml";;
needs "proof/tensor_products.ml";;

(* ------------------------------------------------------------------------- *)
(* Definition "Operators".                                                   *)
(* ------------------------------------------------------------------------- *)

(* the operator of a list of terms of Terzo: the sum of the
   c frag_of (alpha, beta) *)
let operator_frag = new_recursive_definition list_RECURSION
  `operator_frag [] = frag_0 /\
   operator_frag (CONS (h:int#(int list#int list)) t) =
     frag_add (frag_cmul (FST h) (frag_of (SND h))) (operator_frag t)`;;

(* theta . Phi, "theta, then Phi": every term (alpha, beta) of theta is
   followed by the terms (phi1, phi2) of Phi (|alpha| - 1) (|beta| - 1),
   giving (alpha o phi1, beta o phi2) *)
let operator_then = new_definition
  `operator_then (theta:(int list#int list)frag)
     (phi:int->int->(int list#int list)frag) =
     frag_extend (\(alpha,beta).
         frag_extend (\(phi1,phi2).
             frag_of (compose_monotone alpha phi1,
                      compose_monotone beta phi2))
           (phi (list_length alpha - &1) (list_length beta - &1)))
       theta`;;

(* the derivative theta' of an operator *)
let operator_derivative = new_definition
  `operator_derivative (theta:(int list#int list)frag) =
     frag_extend (\(alpha,beta).
         frag_of (derivative_monotone alpha,derivative_monotone beta))
       theta`;;

(* the derivative of a family: Phi' p q = (Phi (p - 1) (q - 1))' *)
let family_derivative = new_definition
  `family_derivative (phi:int->int->(int list#int list)frag) =
     \p q. operator_derivative (phi (p - &1) (q - &1))`;;

(* the k-th derivatives of an operator and of a family *)
let iterated_operator_derivative = new_recursive_definition
  num_RECURSION
  `iterated_operator_derivative 0 theta = theta /\
   iterated_operator_derivative (SUC k) theta =
     operator_derivative (iterated_operator_derivative k theta)`;;

let iterated_family_derivative = new_recursive_definition num_RECURSION
  `iterated_family_derivative 0 phi = phi /\
   iterated_family_derivative (SUC k) phi =
     family_derivative (iterated_family_derivative k phi)`;;

(* Delta_0 theta: every value raised by one *)
let operator_shift = new_definition
  `operator_shift (theta:(int list#int list)frag) =
     frag_extend (\(alpha,beta).
         frag_of (MAP (\v. v + &1) alpha,MAP (\v. v + &1) beta))
       theta`;;

(* theta has type (m1, m2) -> (n1, n2) *)
let operator_type = new_definition
  `operator_type m1 m2 n1 n2 (theta:(int list#int list)frag) <=>
     !alpha beta. (alpha,beta) IN frag_support theta
                  ==> monotone_list n1 alpha /\
                      list_length alpha = m1 + &1 /\
                      monotone_list n2 beta /\
                      list_length beta = m2 + &1`;;

(* Phi fits theta: the terms of Phi that follow a term (alpha, beta) of
   theta are pairs of monotone lists into the sources of alpha and
   beta *)
let operator_fits = new_definition
  `operator_fits (theta:(int list#int list)frag) phi <=>
     !alpha beta phi1 phi2.
       (alpha,beta) IN frag_support theta /\
       (phi1,phi2) IN
         frag_support (phi (list_length alpha - &1)
                           (list_length beta - &1))
       ==> monotone_list (list_length alpha - &1) phi1 /\
           monotone_list (list_length beta - &1) phi2`;;

(* operator_then with plain lambdas *)
let OPERATOR_THEN_ALT = prove
 (`!theta phi.
     operator_then theta phi =
     frag_extend (\x. frag_extend
         (\y. frag_of (compose_monotone (FST x) (FST y),
                       compose_monotone (SND x) (SND y)))
         (phi (list_length (FST x) - &1) (list_length (SND x) - &1)))
       theta`,
  REPEAT GEN_TAC THEN REWRITE_TAC[operator_then] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[]);;

let OPERATOR_DERIVATIVE_ALT = prove
 (`!theta. operator_derivative theta =
           frag_extend (\x. frag_of (derivative_monotone (FST x),
                                     derivative_monotone (SND
                                       x))) theta`,
  GEN_TAC THEN REWRITE_TAC[operator_derivative] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[]);;

let OPERATOR_SHIFT_ALT = prove
 (`!theta. operator_shift theta =
           frag_extend (\x. frag_of (MAP (\v. v + &1) (FST x),
                                     MAP (\v. v + &1) (SND x))) theta`,
  GEN_TAC THEN REWRITE_TAC[operator_shift] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[]);;

let OPERATOR_THEN_OF = prove
 (`!a b phi.
     operator_then (frag_of (a,b)) phi =
     frag_extend (\y. frag_of (compose_monotone a (FST y),
                               compose_monotone b (SND y)))
       (phi (list_length a - &1) (list_length b - &1))`,
  REWRITE_TAC[OPERATOR_THEN_ALT; FRAG_EXTEND_OF]);;

(* ------------------------------------------------------------------------- *)
(* Lemma "The calculus of operators".                                        *)
(* ------------------------------------------------------------------------- *)

(* (a) linearity *)
let OPERATOR_CALCULUS_LINEAR = prove
 (`(!theta theta' phi.
      operator_then (frag_add theta theta') phi =
      frag_add (operator_then theta phi) (operator_then theta' phi)) /\
   (!theta phi. operator_then (frag_neg theta) phi =
                frag_neg (operator_then theta phi)) /\
   (!c theta phi. operator_then (frag_cmul c theta) phi =
                  frag_cmul c (operator_then theta phi)) /\
   (!phi. operator_then frag_0 phi = frag_0) /\
   (!theta phi psi.
      operator_then theta (\p q. frag_add (phi p q) (psi p q)) =
      frag_add (operator_then theta phi) (operator_then theta psi)) /\
   (!theta phi. operator_then theta (\p q. frag_neg (phi p q)) =
                frag_neg (operator_then theta phi)) /\
   (!theta c phi. operator_then theta (\p q. frag_cmul c (phi p q)) =
                  frag_cmul c (operator_then theta phi)) /\
   (!theta. operator_then theta (\p q. frag_0) = frag_0) /\
   (!theta theta'. operator_derivative (frag_add theta theta') =
                   frag_add (operator_derivative theta)
                     (operator_derivative theta')) /\
   (!theta. operator_derivative (frag_neg theta) =
            frag_neg (operator_derivative theta)) /\
   (!c theta. operator_derivative (frag_cmul c theta) =
              frag_cmul c (operator_derivative theta)) /\
   operator_derivative frag_0 = frag_0 /\
   (!theta theta'. operator_shift (frag_add theta theta') =
                   frag_add (operator_shift theta)
                     (operator_shift theta')) /\
   (!theta. operator_shift (frag_neg theta) =
            frag_neg (operator_shift theta)) /\
   operator_shift frag_0 = frag_0`,
  REWRITE_TAC[OPERATOR_THEN_ALT; OPERATOR_DERIVATIVE_ALT;
    OPERATOR_SHIFT_ALT; FRAG_EXTEND_ADD; FRAG_EXTEND_NEG;
    FRAG_EXTEND_CMUL; FRAG_EXTEND_0; FRAG_EXTEND_POINTWISE] THEN
  GEN_TAC THEN MATCH_MP_TAC FRAG_EXTEND_EQ_0 THEN REWRITE_TAC[]);;

(* operator_frag of an appended list *)
let OPERATOR_FRAG_APPEND = prove
 (`!l l'. operator_frag (APPEND l l') =
          frag_add (operator_frag l) (operator_frag l')`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[APPEND; operator_frag] THEN
  CONV_TAC FRAG_MODULE);;

(* operator_frag of the terms that follow one term (c, (alpha, beta)) *)
let OPERATOR_FRAG_FOLLOW = prove
 (`!c alpha beta l.
     operator_frag
       (MAP (\(d,(phi1,phi2)).
               (multiply_int c d,
                (compose_monotone alpha phi1,
                 compose_monotone beta phi2))) l) =
     frag_cmul c
       (frag_extend (\y. frag_of (compose_monotone alpha (FST y),
                                  compose_monotone beta (SND y)))
          (operator_frag l))`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[MAP; operator_frag; FRAG_EXTEND_0; FRAG_EXTEND_ADD;
    FRAG_EXTEND_CMUL; FRAG_EXTEND_OF] THEN
  TRY(CONV_TAC FRAG_MODULE) THEN
  SPEC_TAC(`h:int#(int list#int list)`,`h:int#(int list#int list)`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  REWRITE_TAC[multiply_int] THEN CONV_TAC FRAG_MODULE);;

(* (b) the lists of Terzo *)
let OPERATOR_FRAG_LISTS = prove
 (`(!l l'. operator_frag (compose_operators l l') =
           operator_then (operator_frag l) (\p q. operator_frag l')) /\
   (!l. operator_frag (derivative_operator l) =
        operator_derivative (operator_frag l)) /\
   (!k l. operator_frag (iterated_derivative (&k) l) =
          iterated_operator_derivative k (operator_frag l)) /\
   (!l l'. operator_frag (APPEND l l') =
           frag_add (operator_frag l) (operator_frag l')) /\
   (!d l. operator_frag (MAP (\(c,t). (d * c,t)) l) =
          frag_cmul d (operator_frag l)) /\
   (!l x. x IN frag_support (operator_frag l) ==> ?c. MEM (c,x) l)`,
  SUBGOAL_THEN `!l. operator_frag (derivative_operator l) =
                    operator_derivative (operator_frag l)`
    ASSUME_TAC THENL
   [REWRITE_TAC[derivative_operator; OPERATOR_DERIVATIVE_ALT] THEN
    LIST_INDUCT_TAC THEN
    ASM_REWRITE_TAC[MAP; operator_frag; FRAG_EXTEND_0; FRAG_EXTEND_ADD;
      FRAG_EXTEND_CMUL; FRAG_EXTEND_OF] THEN
    SPEC_TAC(`h:int#(int list#int list)`,
             `h:int#(int list#int list)`) THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN
    CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[OPERATOR_FRAG_APPEND] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[compose_operators] THEN LIST_INDUCT_TAC THEN
    ASM_REWRITE_TAC[list_concat_map; operator_frag;
      OPERATOR_CALCULUS_LINEAR; OPERATOR_FRAG_APPEND] THEN
    GEN_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    SPEC_TAC(`h:int#(int list#int list)`,
             `h:int#(int list#int list)`) THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN
    CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
    REWRITE_TAC[OPERATOR_FRAG_FOLLOW; OPERATOR_THEN_OF];
    INDUCT_TAC THEN GEN_TAC THEN
    ONCE_REWRITE_TAC[iterated_derivative] THEN
    REWRITE_TAC[iterated_operator_derivative; INT_LE_REFL] THEN
    ASM_REWRITE_TAC[INT_ARITH `~(&(SUC k) <= &0)`; GSYM INT_OF_NUM_SUC;
      INT_ARITH `(x + &1) - &1 = x`];
    GEN_TAC THEN LIST_INDUCT_TAC THEN
    ASM_REWRITE_TAC[MAP; operator_frag] THENL
     [CONV_TAC FRAG_MODULE; ALL_TAC] THEN
    SPEC_TAC(`h:int#(int list#int list)`,
             `h:int#(int list#int list)`) THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN
    CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
    REWRITE_TAC[] THEN CONV_TAC FRAG_MODULE;
    LIST_INDUCT_TAC THEN
    REWRITE_TAC[operator_frag; FRAG_SUPPORT_0; NOT_IN_EMPTY; MEM] THEN
    GEN_TAC THEN
    DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[SUBSET]
      FRAG_SUPPORT_ADD)) THEN
    REWRITE_TAC[IN_UNION] THEN STRIP_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP (REWRITE_RULE[SUBSET]
        FRAG_SUPPORT_CMUL)) THEN
      REWRITE_TAC[FRAG_SUPPORT_OF; IN_SING] THEN
      DISCH_THEN SUBST1_TAC THEN
        EXISTS_TAC `FST(h:int#(int list#int list))`
      THEN REWRITE_TAC[];
      ASM_MESON_TAC[]]]);;

(* the length of a composite is the length of the second list *)
let LIST_LENGTH_COMPOSE_MONOTONE = prove
 (`!mu nu. list_length (compose_monotone mu nu) = list_length nu`,
  REWRITE_TAC[list_length; compose_monotone; LENGTH_MAP]);;

(* (c) associativity *)
let OPERATOR_THEN_ASSOC = prove
 (`!theta phi psi.
     (!alpha beta. (alpha,beta) IN frag_support theta
                   ==> operator_fits
                         (phi (list_length alpha - &1)
                              (list_length beta - &1)) psi)
     ==> operator_then (operator_then theta phi) psi =
         operator_then theta (\p q. operator_then (phi p q) psi)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[OPERATOR_THEN_ALT] THEN
  REWRITE_TAC[FRAG_EXTEND_FRAG_EXTEND] THEN
  MATCH_MP_TAC FRAG_EXTEND_EQ THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`alpha:int list`; `beta:int list`] THEN
  DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPECL
    [`alpha:int list`; `beta:int list`]) THEN
  ASM_REWRITE_TAC[operator_fits] THEN DISCH_TAC THEN
  REWRITE_TAC[FRAG_EXTEND_FRAG_EXTEND; FRAG_EXTEND_OF] THEN
  MATCH_MP_TAC FRAG_EXTEND_EQ THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`phi1:int list`; `phi2:int list`] THEN
  DISCH_TAC THEN
  REWRITE_TAC[FRAG_EXTEND_FRAG_EXTEND; FRAG_EXTEND_OF;
    LIST_LENGTH_COMPOSE_MONOTONE] THEN
  MATCH_MP_TAC FRAG_EXTEND_EQ THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`psi1:int list`; `psi2:int list`] THEN
  DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPECL
    [`phi1:int list`; `phi2:int list`; `psi1:int list`;
     `psi2:int list`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN (ASSUME_TAC o MATCH_MP MONOTONE_LIST_BELOW))
  THEN ASM_SIMP_TAC[COMPOSE_MONOTONE_ASSOC]);;

(* the length of a derivative *)
let LIST_LENGTH_DERIVATIVE_MONOTONE = prove
 (`!mu. list_length (derivative_monotone mu) = list_length mu + &1`,
  REWRITE_TAC[list_length; derivative_monotone; LENGTH; LENGTH_MAP;
    GSYM INT_OF_NUM_SUC]);;

(* (d) the derivative of theta . Phi *)
let OPERATOR_DERIVATIVE_THEN = prove
 (`!theta phi.
     operator_fits theta phi
     ==> operator_derivative (operator_then theta phi) =
         operator_then (operator_derivative theta)
           (family_derivative phi)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[operator_fits] THEN DISCH_TAC THEN
  REWRITE_TAC[OPERATOR_THEN_ALT; OPERATOR_DERIVATIVE_ALT] THEN
  REWRITE_TAC[FRAG_EXTEND_FRAG_EXTEND; FRAG_EXTEND_OF] THEN
  MATCH_MP_TAC FRAG_EXTEND_EQ THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`alpha:int list`; `beta:int list`] THEN
  DISCH_TAC THEN
  REWRITE_TAC[family_derivative; LIST_LENGTH_DERIVATIVE_MONOTONE;
    INT_ARITH `((x + &1) - &1) - &1 = x - &1`;
    OPERATOR_DERIVATIVE_ALT; FRAG_EXTEND_FRAG_EXTEND;
      FRAG_EXTEND_OF] THEN
  MATCH_MP_TAC FRAG_EXTEND_EQ THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`phi1:int list`; `phi2:int list`] THEN
  DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPECL
    [`alpha:int list`; `beta:int list`; `phi1:int list`;
     `phi2:int list`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN (ASSUME_TAC o MATCH_MP MONOTONE_LIST_BELOW))
  THEN ASM_SIMP_TAC[DERIVATIVE_MONOTONE_COMPOSE]);;

(* (e) Delta_0 as a composition *)
let OPERATOR_SHIFT_THEN = prove
 (`!m1 m2 n1 n2 theta.
     operator_type m1 m2 n1 n2 theta
     ==> operator_shift theta =
         operator_then
           (frag_of (face_monotone (n1 + &1) (&0),
                     face_monotone (n2 + &1) (&0)))
           (\p q. theta)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[operator_type] THEN DISCH_TAC THEN
  REWRITE_TAC[OPERATOR_THEN_OF; OPERATOR_SHIFT_ALT] THEN
  MATCH_MP_TAC FRAG_EXTEND_EQ THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  ASM_MESON_TAC[FACE_ZERO_COMPOSE]);;

(* ------------------------------------------------------------------------- *)
(* Definition "The operators".                                               *)
(* ------------------------------------------------------------------------- *)

(* P_n, the differential of C(X x Y) *)
let product_boundary_operator = new_definition
  `product_boundary_operator n =
     if n < &1 then frag_0
     else ITLIST (\i c. frag_add
                          (frag_cmul (sign_power i)
                             (frag_of (face_monotone n i,
                                       face_monotone n i))) c)
                 (list_init (n + &1) (\i. i)) frag_0`;;

(* T_(p,q), the differential of C(X) (x) C(Y) *)
let tensor_boundary_operator = new_definition
  `tensor_boundary_operator p q =
     frag_add
       (if p < &1 then frag_0
        else ITLIST (\i c. frag_add
                             (frag_cmul (sign_power i)
                                (frag_of (face_monotone p i,
                                          identity_monotone q))) c)
                    (list_init (p + &1) (\i. i)) frag_0)
       (if q < &1 then frag_0
        else frag_cmul (sign_power p)
               (ITLIST (\j c. frag_add
                                (frag_cmul (sign_power j)
                                   (frag_of (identity_monotone p,
                                             face_monotone q j))) c)
                       (list_init (q + &1) (\j. j)) frag_0))`;;

(* AW_n: the front r-faces and the back (n - r)-faces *)
let aw_operator = new_definition
  `aw_operator n =
     ITLIST (\r c. frag_add
                     (frag_of (identity_monotone r,
                               list_init ((n - r) + &1) (\k. r + k))) c)
            (list_init (n + &1) (\r. r)) frag_0`;;

(* E_(p,q), the shuffle map, as a family *)
let shuffle_family = new_definition
  `shuffle_family = \p q. operator_frag (shuffle_operator p q)`;;

(* G_n = AW_n . E, the operator of g f *)
let gf_operator = new_definition
  `gf_operator n = operator_then (aw_operator n) shuffle_family`;;

(* h_n, the Shih homotopy by the recursion of Eilenberg and MacLane:
   h_0 = 0 and h_n = -(h_(n-1)' + S_n . G_n') *)
let shih_recursion = measured_definition ["shih_recursion"]
  `MEASURE (\n:int. num_of_int n)`
  `?shih_recursion. !n. shih_recursion n =
     if n <= &0 then frag_0
     else frag_neg
            (frag_add (operator_derivative (shih_recursion (n - &1)))
               (operator_then
                  (frag_of (degeneracy_monotone n (&0),
                            degeneracy_monotone n (&0)))
                  (\p q. operator_derivative (gf_operator n))))`;;

(* e_n, the degenerate term of the homotopy identity *)
let shih_error = new_definition
  `shih_error n =
     if n < &1 then frag_0
     else frag_of (compose_monotone (face_monotone n n)
                     (degeneracy_monotone (n - &1) (n - &1)),
                   compose_monotone (face_monotone n n)
                     (degeneracy_monotone (n - &1) (n - &1)))`;;

(* ------------------------------------------------------------------------- *)
(* Lemma "Shuffles".                                                         *)
(* ------------------------------------------------------------------------- *)

(* a shuffle pair: two monotone surjections from [p + q] onto [p] and
   [q], one of which repeats at each position *)
let shuffle_pair = new_definition
  `shuffle_pair p q mu nu <=>
     monotone_list p mu /\ surjective_onto p mu /\
     monotone_list q nu /\ surjective_onto q nu /\
     list_length mu = (p + q) + &1 /\ list_length nu = (p + q) + &1 /\
     !t. &t < p + q ==> (repeats_at mu t <=> ~repeats_at nu t)`;;

(* the last element of a map *)
let LAST_MAP_NONEMPTY = prove
 (`!(f:A->B) l. ~(l = []) ==> LAST (MAP f l) = f (LAST l)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[MAP; LAST; NOT_CONS_NIL]
  THEN ASM_CASES_TAC `t:A list = []` THEN
  ASM_REWRITE_TAC[MAP; MAP_EQ_NIL] THEN ASM_MESON_TAC[]);;

(* the first element of a monotone list is in [0, n] *)
let MONOTONE_LIST_HEAD = prove
 (`!n mu. monotone_list n mu ==> &0 <= EL 0 mu /\ EL 0 mu <= n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[monotone_list; GSYM ALL_EL] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (MP_TAC o SPEC `0` o CONJUNCT1)) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_MESON_TAC[LENGTH_EQ_NIL; ARITH_RULE `0 < n <=> ~(n = 0)`]);;

(* the derivative of a monotone list is monotone *)
let MONOTONE_LIST_DERIVATIVE = prove
 (`!n mu. monotone_list n mu
          ==> monotone_list (n + &1) (derivative_monotone mu)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MONOTONE_LIST_HEAD) THEN
  POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
  REWRITE_TAC[monotone_list; derivative_monotone; NOT_CONS_NIL; ALL;
    ALL_MAP; o_DEF] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `ALL (\v. &0 <= v /\ v <= n) mu` THEN
    MATCH_MP_TAC MONO_ALL THEN REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  INDUCT_TAC THEN REWRITE_TAC[EL; HD; TL; LENGTH; LENGTH_MAP; LT_SUC]
  THEN DISCH_TAC THENL
   [ASM_SIMP_TAC[EL_MAP; ARITH_RULE `0 < SUC n`; GSYM EL] THEN
    ASM_SIMP_TAC[EL_MAP; LENGTH_EQ_NIL; ARITH_RULE `0 < n <=> ~(n = 0)`]
    THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM EL] THEN
  ASM_SIMP_TAC[EL_MAP; ARITH_RULE `SUC n < m ==> n < m`] THEN
  ASM_SIMP_TAC[INT_LE_RADD]);;

(* sigma_0 after a derivative puts a 0 in front *)
let DEGENERACY_ZERO_DERIVATIVE = prove
 (`!q nu. monotone_list q nu
          ==> compose_monotone (degeneracy_monotone q (&0))
                (derivative_monotone nu) = CONS (&0) nu`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MONOTONE_LIST_HEAD) THEN
  REWRITE_TAC[compose_monotone; derivative_monotone; MAP; GSYM MAP_o;
    o_DEF; CONS_11; degeneracy_monotone] THEN
  CONJ_TAC THENL
   [W(fun (_,w) -> SUBGOAL_THEN `&0 <= &0 /\ &0 < q + &2` MP_TAC) THENL
     [ASM_ARITH_TAC; SIMP_TAC[LIST_INIT_PROPERTIES]] THEN
    REWRITE_TAC[INT_LE_REFL];
    ALL_TAC] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM MAP_ID] THEN MATCH_MP_TAC MAP_EQ THEN
  UNDISCH_TAC `monotone_list q nu` THEN REWRITE_TAC[monotone_list] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
  MATCH_MP_TAC MONO_ALL THEN X_GEN_TAC `x:int` THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= x + &1 /\ x + &1 < q + &2` MP_TAC THENL
   [ASM_ARITH_TAC; SIMP_TAC[LIST_INIT_PROPERTIES]] THEN
  DISCH_TAC THEN COND_CASES_TAC THEN ASM_ARITH_TAC);;

(* the identity before a monotone list *)
let IDENTITY_COMPOSE_MONOTONE = prove
 (`!n mu. monotone_list n mu
          ==> compose_monotone (identity_monotone n) mu = mu`,
  MESON_TAC[COMPOSE_MONOTONE_IDENTITY]);;

(* the facts that the recursion of shuffle_operator keeps, for a term
   (mu, nu) after (1, sigma_0) and the derivative: mu' and 0 :: nu *)
let SHUFFLE_STEP_FIRST = prove
 (`!a b n mu nu.
     monotone_list a mu /\ surjective_onto a mu /\
     monotone_list b nu /\ surjective_onto b nu /\
     LENGTH mu = n + 1 /\ LENGTH nu = n + 1 /\
     EL 0 mu = &0 /\ EL 0 nu = &0 /\ LAST mu = a /\ LAST nu = b /\
     (!t. t < n
          ==> (EL (SUC t) mu = EL t mu + &1
            /\ EL (SUC t) nu = EL t nu) \/
              (EL (SUC t) mu = EL t mu /\ EL (SUC t) nu = EL t nu + &1))
     ==> monotone_list (a + &1) (derivative_monotone mu) /\
         surjective_onto (a + &1) (derivative_monotone mu) /\
         monotone_list b (CONS (&0) nu)
           /\ surjective_onto b (CONS (&0) nu) /\
         LENGTH (derivative_monotone mu) = SUC n + 1 /\
         LENGTH (CONS (&0) nu) = SUC n + 1 /\
         EL 0 (derivative_monotone mu) = &0
           /\ EL 0 (CONS (&0) nu) = &0 /\
         LAST (derivative_monotone mu) = a + &1 /\
         LAST (CONS (&0) nu) = b /\
         (!t. t < SUC n
              ==> (EL (SUC t) (derivative_monotone mu) =
                   EL t (derivative_monotone mu) + &1 /\
                   EL (SUC t) (CONS (&0) nu) = EL t (CONS (&0) nu)) \/
                  (EL (SUC t) (derivative_monotone mu) =
                   EL t (derivative_monotone mu) /\
                   EL (SUC t) (CONS (&0) nu) =
                   EL t (CONS (&0) nu) + &1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(mu:int list = []) /\ ~(nu:int list = [])`
    STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[LENGTH; NOT_SUC; ADD1]; ALL_TAC] THEN
  ASM_SIMP_TAC[MONOTONE_LIST_DERIVATIVE] THEN
  REWRITE_TAC[derivative_monotone; LENGTH; LENGTH_MAP; EL; HD; TL;
    LAST; NOT_CONS_NIL; MAP_EQ_NIL] THEN
  ASM_SIMP_TAC[LAST_MAP_NONEMPTY] THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `surjective_onto a mu` THEN
    REWRITE_TAC[surjective_onto; MEM; MEM_MAP] THEN
    DISCH_TAC THEN X_GEN_TAC `v:int` THEN STRIP_TAC THEN
    ASM_CASES_TAC `v = &0` THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `v - &1` THEN
    CONJ_TAC THEN TRY INT_ARITH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    MP_TAC(SPECL [`b:int`; `nu:int list`] MONOTONE_LIST_HEAD) THEN
    UNDISCH_TAC `monotone_list b nu` THEN
    REWRITE_TAC[monotone_list; NOT_CONS_NIL; ALL] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[INT_LE_REFL] THEN STRIP_TAC THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    INDUCT_TAC THEN REWRITE_TAC[EL; HD; TL; LENGTH] THEN
    REWRITE_TAC[GSYM EL; LT_SUC] THEN ASM_MESON_TAC[INT_LE_REFL];
    UNDISCH_TAC `surjective_onto b nu` THEN
    REWRITE_TAC[surjective_onto; MEM] THEN MESON_TAC[];
    ASM_REWRITE_TAC[ADD1];
    ASM_REWRITE_TAC[ADD1];
    ALL_TAC] THEN
  INDUCT_TAC THEN REWRITE_TAC[EL; HD; TL; LT_SUC] THENL
   [DISCH_TAC THEN DISJ1_TAC THEN
    ASM_SIMP_TAC[EL_MAP; GSYM EL; ARITH_RULE `0 < n + 1`] THEN
    INT_ARITH_TAC;
    DISCH_TAC THEN REWRITE_TAC[GSYM EL] THEN
    ASM_SIMP_TAC[EL_MAP; ARITH_RULE `t < n ==> SUC t < n + 1`;
      ARITH_RULE `t < n ==> t < n + 1`] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `t:num`) THEN ASM_REWRITE_TAC[] THEN
    INT_ARITH_TAC]);;

(* shuffle_operator is empty at negative indices *)
let SHUFFLE_OPERATOR_NEGATIVE = prove
 (`!p q. p < &0 \/ q < &0 ==> shuffle_operator p q = []`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[shuffle_operator] THEN
  SIMP_TAC[]);;

(* the terms of one term followed by the derivative of a list *)
let MEM_COMPOSE_DERIVATIVE = prove
 (`!c0 a b l c mu nu.
     MEM (c,(mu,nu)) (compose_operators [(c0,(a,b))]
                        (derivative_operator l)) <=>
     ?d mu0 nu0. MEM (d,(mu0,nu0)) l /\ c = c0 * d /\
                 mu = compose_monotone a (derivative_monotone mu0) /\
                 nu = compose_monotone b (derivative_monotone nu0)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[compose_operators; derivative_operator; list_concat_map;
    APPEND_NIL; GSYM MAP_o; MEM_MAP; EXISTS_PAIR_THM; o_DEF] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  REWRITE_TAC[PAIR_EQ; multiply_int] THEN MESON_TAC[]);;

(* the shape of the terms of shuffle_operator: a staircase of unit steps
   from (0, 0) to (p, q), each step in one of the two lists *)
let SHUFFLE_OPERATOR_STAIRCASE = prove
 (`!p q c mu nu.
     &0 <= p /\ &0 <= q /\ MEM (c,(mu,nu)) (shuffle_operator p q)
     ==> (c = &1 \/ c = -- &1) /\
         monotone_list p mu /\ surjective_onto p mu /\
         monotone_list q nu /\ surjective_onto q nu /\
         LENGTH mu = num_of_int (p + q) + 1 /\
         LENGTH nu = num_of_int (p + q) + 1 /\
         EL 0 mu = &0 /\ EL 0 nu = &0 /\ LAST mu = p /\ LAST nu = q /\
         (!t. t < num_of_int (p + q)
              ==> (EL (SUC t) mu = EL t mu + &1 /\
                   EL (SUC t) nu = EL t nu) \/
                  (EL (SUC t) mu = EL t mu /\
                   EL (SUC t) nu = EL t nu + &1))`,
  SUBGOAL_THEN
   `!n p q c mu nu.
     p + q = &n /\ &0 <= p /\ &0 <= q /\
     MEM (c,(mu,nu)) (shuffle_operator p q)
     ==> (c = &1 \/ c = -- &1) /\
         monotone_list p mu /\ surjective_onto p mu /\
         monotone_list q nu /\ surjective_onto q nu /\
         LENGTH mu = n + 1 /\ LENGTH nu = n + 1 /\
         EL 0 mu = &0 /\ EL 0 nu = &0 /\ LAST mu = p /\ LAST nu = q /\
         (!t. t < n
              ==> (EL (SUC t) mu = EL t mu + &1 /\
                   EL (SUC t) nu = EL t nu) \/
                  (EL (SUC t) mu = EL t mu /\
                   EL (SUC t) nu = EL t nu + &1))`
  ASSUME_TAC THENL
   [ALL_TAC;
    REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_LE_ADD]] THEN
  INDUCT_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [SUBGOAL_THEN `p = &0 /\ q = &0` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `MEM (c,mu,nu) (shuffle_operator p q)` THEN
    ONCE_REWRITE_TAC[shuffle_operator] THEN
    ASM_REWRITE_TAC[INT_LT_REFL; MEM; PAIR_EQ] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[monotone_list; surjective_onto; ALL; NOT_CONS_NIL;
      LENGTH; EL; HD; LAST; MEM; LT] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[NOT_SUC; INT_LE_REFL] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC `MEM (c,mu,nu) (shuffle_operator p q)` THEN
  ONCE_REWRITE_TAC[shuffle_operator] THEN
  SUBGOAL_THEN `~(p < &0) /\ ~(q < &0) /\ ~(p = &0 /\ q = &0)`
    (fun th -> REWRITE_TAC[th]) THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[MEM_APPEND; MEM_COMPOSE_DERIVATIVE] THEN
  STRIP_TAC THENL
   [ASM_CASES_TAC `p = &0` THENL
     [UNDISCH_TAC `MEM (d,mu0,nu0) (shuffle_operator (p - &1) q)` THEN
      SUBGOAL_THEN `shuffle_operator (p - &1) q = []`
        (fun th -> REWRITE_TAC[th; MEM]) THEN
      MATCH_MP_TAC SHUFFLE_OPERATOR_NEGATIVE THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`p - &1`; `q:int`; `d:int`;
      `mu0:int list`; `nu0:int list`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `p + q = &(SUC n)` THEN
      REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th) THEN
      MP_TAC(MATCH_MP SHUFFLE_STEP_FIRST
        (REWRITE_RULE[GSYM CONJ_ASSOC] (CONJUNCT2 th)))) THEN
    REWRITE_TAC[INT_ARITH `p - &1 + &1 = p`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[IDENTITY_COMPOSE_MONOTONE;
      DEGENERACY_ZERO_DERIVATIVE] THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `q = &0` THENL
   [UNDISCH_TAC `MEM (d,mu0,nu0) (shuffle_operator p (q - &1))` THEN
    SUBGOAL_THEN `shuffle_operator p (q - &1) = []`
      (fun th -> REWRITE_TAC[th; MEM]) THEN
    MATCH_MP_TAC SHUFFLE_OPERATOR_NEGATIVE THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`p:int`; `q - &1`; `d:int`;
    `mu0:int list`; `nu0:int list`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `p + q = &(SUC n)` THEN
    REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th) THEN
    MP_TAC(SPECL [`q - &1`; `p:int`; `n:num`; `nu0:int list`;
      `mu0:int list`] SHUFFLE_STEP_FIRST)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[INT_ARITH `q - &1 + &1 = q`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[IDENTITY_COMPOSE_MONOTONE;
    DEGENERACY_ZERO_DERIVATIVE] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[sign_power] THEN COND_CASES_TAC THEN ASM_ARITH_TAC;
    ASM_MESON_TAC[]]);;

let SHUFFLE_OPERATOR_TERMS = prove
 (`!p q c mu nu.
     &0 <= p /\ &0 <= q /\ MEM (c,(mu,nu)) (shuffle_operator p q)
     ==> (c = &1 \/ c = -- &1) /\ shuffle_pair p q mu nu`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN MAP_EVERY ASSUME_TAC
    (CONJUNCTS(MATCH_MP SHUFFLE_OPERATOR_STAIRCASE th))) THEN
  ASM_REWRITE_TAC[shuffle_pair; list_length; GSYM INT_OF_NUM_ADD] THEN
  ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_LE_ADD] THEN
  X_GEN_TAC `t:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `t < num_of_int (p + q)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN
    ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_LE_ADD];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[repeats_at; ARITH_RULE `SUC t < n + 1 <=> t < n`] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:num`) THEN ASM_REWRITE_TAC[] THEN
  INT_ARITH_TAC);;

(* the monotone lists given by list_init *)
let MONOTONE_LIST_INIT = prove
 (`!n m f.
     &0 <= m
     ==> (monotone_list n (list_init (m + &1) f) <=>
          (!i. &0 <= i /\ i <= m ==> &0 <= f i /\ f i <= n) /\
          (!i. &0 <= i /\ i < m ==> f i <= f (i + &1)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP INT_OF_NUM_OF_INT) THEN
  SPEC_TAC(`num_of_int m`,`k:num`) THEN GEN_TAC THEN
  REWRITE_TAC[list_init; INT_OF_NUM_ADD; INT_ARITH `~(&n:int < &0)`;
    NUM_OF_INT_OF_NUM; monotone_list; GSYM ALL_EL;
    LENGTH_LIST_INIT_NUM; GSYM LENGTH_EQ_NIL] THEN
  SIMP_TAC[EL_LIST_INIT_NUM; ARITH_RULE `SUC i < k + 1 ==> i < k + 1`;
    ARITH_RULE `SUC i < k + 1 ==> SUC i < k + 1`] THEN
  REWRITE_TAC[ARITH_RULE `~(k + 1 = 0)`; GSYM INT_OF_NUM_SUC;
    GSYM INT_FORALL_POS; INT_OF_NUM_LE; INT_OF_NUM_LT;
      INT_OF_NUM_ADD] THEN
  REWRITE_TAC[ARITH_RULE `i < k + 1 <=> i <= k`;
    ARITH_RULE `SUC i < k + 1 <=> i < k`; ADD1] THEN
  REWRITE_TAC[IMP_CONJ; GSYM INT_FORALL_POS; INT_OF_NUM_LE;
    INT_OF_NUM_LT; INT_OF_NUM_ADD]);;

(* the lengths of list_init *)
let LIST_LENGTH_LIST_INIT = prove
 (`!m (f:int->A). &0 <= m ==> list_length (list_init m f) = m`,
  SIMP_TAC[LIST_INIT_PROPERTIES]);;

(* the identity, the faces and the degeneracies are monotone lists, and
   their lengths *)
let ELEMENTARY_MONOTONE_LISTS = prove
 (`(!n. &0 <= n
        ==> monotone_list n (identity_monotone n) /\
            list_length (identity_monotone n) = n + &1) /\
   (!n i. &1 <= n /\ &0 <= i /\ i <= n
          ==> monotone_list n (face_monotone n i) /\
              list_length (face_monotone n i) = n) /\
   (!n j. &0 <= n /\ &0 <= j /\ j <= n
          ==> monotone_list n (degeneracy_monotone n j) /\
              list_length (degeneracy_monotone n j) = n + &2)`,
  REWRITE_TAC[identity_monotone; face_monotone;
    degeneracy_monotone] THEN
  REPEAT STRIP_TAC THEN
  TRY(MATCH_MP_TAC LIST_LENGTH_LIST_INIT THEN ASM_ARITH_TAC) THENL
   [ASM_SIMP_TAC[MONOTONE_LIST_INIT] THEN INT_ARITH_TAC;
    SUBGOAL_THEN `n = (n - &1) + &1` SUBST1_TAC THENL
     [INT_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[MONOTONE_LIST_INIT; INT_ARITH `&1 <= n
      ==> &0 <= n - &1`]
    THEN REPEAT STRIP_TAC THEN
    REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC;
    SUBGOAL_THEN `n + &2 = (n + &1) + &1` SUBST1_TAC THENL
     [INT_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[MONOTONE_LIST_INIT; INT_ARITH `&0 <= n
      ==> &0 <= n + &1`]
    THEN REPEAT STRIP_TAC THEN
    REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC]);;

(* list_init (n + 1) f by its first element *)
let LIST_INIT_HEAD = prove
 (`!n (f:int->A). &0 <= n
                  ==> list_init (n + &1) f =
                      CONS (f (&0)) (list_init n (\i. f (i + &1)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP INT_OF_NUM_OF_INT) THEN
  REWRITE_TAC[list_init; INT_OF_NUM_ADD; INT_ARITH `~(&n:int < &0)`;
              NUM_OF_INT_OF_NUM; GSYM ADD1; LIST_INIT_NUM_CONS]);;

(* operator_frag of a single term *)
let OPERATOR_FRAG_SINGLE = prove
 (`!c x. operator_frag [(c,x)] = frag_cmul c (frag_of x)`,
  REWRITE_TAC[operator_frag] THEN CONV_TAC FRAG_MODULE);;

(* the list shuffle_operator 0 q: the single term (0_q, 1_q) *)
let SHUFFLE_OPERATOR_ZERO_LIST = prove
 (`!q. &0 <= q
       ==> shuffle_operator (&0) q =
           [(&1,(list_init (q + &1) (\k. &0),identity_monotone q))]`,
  REWRITE_TAC[GSYM INT_FORALL_POS] THEN INDUCT_TAC THEN
  ONCE_REWRITE_TAC[shuffle_operator] THEN
  REWRITE_TAC[INT_LT_REFL; INT_OF_NUM_LT; LT_NZ] THENL
   [REWRITE_TAC[identity_monotone; list_init] THEN
    CONV_TAC INT_REDUCE_CONV THEN
    REWRITE_TAC[NUM_OF_INT_OF_NUM; ONE; list_init_num; APPEND];
    ALL_TAC] THEN
  REWRITE_TAC[INT_OF_NUM_EQ; NOT_SUC; ARITH_RULE `~(n < 0)`] THEN
  ASM_SIMP_TAC[SHUFFLE_OPERATOR_NEGATIVE; INT_ARITH `&0 - &1 < &0`] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_SUC; INT_ARITH `(x + &1) - &1 = x`] THEN
  ASM_REWRITE_TAC[compose_operators; derivative_operator;
    list_concat_map; MAP; APPEND] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  REWRITE_TAC[multiply_int; SIGN_POWER_VALUES; INT_MUL_LID; CONS_11;
    PAIR_EQ] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `monotone_list (&0) (list_init (&n + &1) (\k:int. &0))`
      ASSUME_TAC THENL
     [SIMP_TAC[MONOTONE_LIST_INIT; INT_POS] THEN INT_ARITH_TAC;
      ASM_SIMP_TAC[DEGENERACY_ZERO_DERIVATIVE]] THEN
    SIMP_TAC[LIST_INIT_HEAD; INT_POS; INT_ARITH `&0 <= &n + &1`];
    SIMP_TAC[DERIVATIVE_ELEMENTARY_MONOTONE; INT_POS] THEN
    MATCH_MP_TAC IDENTITY_COMPOSE_MONOTONE THEN
    SIMP_TAC[ELEMENTARY_MONOTONE_LISTS; INT_ARITH `&0 <= &k + &1`]]);;

let SHUFFLE_OPERATOR_ZERO = prove
 (`!q. &0 <= q
       ==> operator_frag (shuffle_operator (&0) q) =
           frag_of (list_init (q + &1) (\k. &0),identity_monotone q)`,
  SIMP_TAC[SHUFFLE_OPERATOR_ZERO_LIST; OPERATOR_FRAG_SINGLE] THEN
  CONV_TAC FRAG_MODULE);;

(* the recursion of shuffle_operator on operators *)
let SHUFFLE_FAMILY_RECURSION = prove
 (`!p q. &0 <= p /\ &0 <= q /\ ~(p = &0 /\ q = &0)
         ==> shuffle_family p q =
             frag_add
               (operator_then
                  (frag_of (identity_monotone p,
                            degeneracy_monotone q (&0)))
                  (\a b. operator_derivative
                           (shuffle_family (p - &1) q)))
               (frag_cmul (sign_power p)
                  (operator_then
                     (frag_of (degeneracy_monotone p (&0),
                               identity_monotone q))
                     (\a b. operator_derivative
                              (shuffle_family p (q - &1)))))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[shuffle_family] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [shuffle_operator] THEN
  ASM_REWRITE_TAC[GSYM INT_NOT_LE] THEN
  REWRITE_TAC[OPERATOR_FRAG_LISTS; OPERATOR_FRAG_SINGLE;
    OPERATOR_CALCULUS_LINEAR] THEN
  CONV_TAC FRAG_MODULE);;

(* ------------------------------------------------------------------------- *)
(* Helpers: sums of operators over intervals of integers.                    *)
(* ------------------------------------------------------------------------- *)

(* a sum over an empty interval *)
let FRAG_SUM_EMPTY = prove
 (`!a b (f:int->A frag).
     b < a ==> iterate frag_add {i | a <= i /\ i <= b} f = frag_0`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `{i:int | a <= i /\ i <= b} = {}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
     ASM_ARITH_TAC;
    REWRITE_TAC[MATCH_MP ITERATE_CLAUSES MONOIDAL_FRAG_ADD;
      NEUTRAL_FRAG_ADD]]);;

(* the first term of a sum *)
let FRAG_SUM_FIRST = prove
 (`!a b (f:int->A frag).
     a <= b
     ==> iterate frag_add {i | a <= i /\ i <= b} f =
         frag_add (f a) (iterate frag_add {i | a + &1 <= i
           /\ i <= b} f)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `{i:int | a <= i /\ i <= b} =
                a INSERT {i | a + &1 <= i /\ i <= b}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT] THEN ASM_ARITH_TAC;
    SIMP_TAC[MATCH_MP ITERATE_CLAUSES MONOIDAL_FRAG_ADD; FINITE_INT_SEG]
    THEN REWRITE_TAC[IN_ELIM_THM] THEN
    REWRITE_TAC[INT_ARITH `~(a + &1 <= a)`]]);;

(* the last term of a sum *)
let FRAG_SUM_LAST = prove
 (`!a b (f:int->A frag).
     a <= b
     ==> iterate frag_add {i | a <= i /\ i <= b} f =
         frag_add (iterate frag_add {i | a <= i
           /\ i <= b - &1} f) (f b)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `{i:int | a <= i /\ i <= b} =
                b INSERT {i | a <= i /\ i <= b - &1}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT] THEN ASM_ARITH_TAC;
    SIMP_TAC[MATCH_MP ITERATE_CLAUSES MONOIDAL_FRAG_ADD; FINITE_INT_SEG]
    THEN REWRITE_TAC[IN_ELIM_THM; INT_ARITH `~(b <= b - &1)`] THEN
    CONV_TAC FRAG_MODULE]);;

(* shifting the index of a sum *)
let FRAG_SUM_SHIFT = prove
 (`!a b d (f:int->A frag).
     iterate frag_add {i | a <= i /\ i <= b} f =
     iterate frag_add {i | a - d <= i /\ i <= b - d} (\i. f (i + d))`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `{i:int | a <= i /\ i <= b} =
                IMAGE (\i. i + d) {i | a - d <= i /\ i <= b - d}`
    SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN GEN_TAC THEN
    EQ_TAC THENL
     [DISCH_TAC THEN EXISTS_TAC `x - d:int` THEN ASM_ARITH_TAC;
      STRIP_TAC THEN ASM_ARITH_TAC];
    W(fun (_,w) -> MP_TAC(PART_MATCH (lhand o rand)
      (MATCH_MP ITERATE_IMAGE MONOIDAL_FRAG_ADD) (lhand w))) THEN
    REWRITE_TAC[INT_EQ_ADD_RCANCEL; o_DEF] THEN MESON_TAC[]]);;

(* sums of sums, of opposites, of multiples, and equal sums *)
let FRAG_SUM_LINEAR = prove
 (`(!s (f:B->A frag) g.
      FINITE s
      ==> iterate frag_add s (\i. frag_add (f i) (g i)) =
          frag_add (iterate frag_add s f) (iterate frag_add s g)) /\
   (!s (f:B->A frag) g.
      FINITE s
      ==> iterate frag_add s (\i. frag_sub (f i) (g i)) =
          frag_sub (iterate frag_add s f) (iterate frag_add s g)) /\
   (!s (f:B->A frag).
      iterate frag_add s (\i. frag_neg (f i)) =
      frag_neg (iterate frag_add s f)) /\
   (!s (f:B->A frag) c.
      iterate frag_add s (\i. frag_cmul c (f i)) =
      frag_cmul c (iterate frag_add s f))`,
  SIMP_TAC[MATCH_MP ITERATE_OP MONOIDAL_FRAG_ADD; FRAG_CMUL_SUM] THEN
  REWRITE_TAC[FRAG_MODULE `frag_neg (x:A frag) = frag_cmul (-- &1) x`;
    FRAG_CMUL_SUM] THEN
  REWRITE_TAC[FRAG_MODULE `frag_sub (x:A frag) y =
                           frag_add x (frag_cmul (-- &1) y)`] THEN
  SIMP_TAC[MATCH_MP ITERATE_OP MONOIDAL_FRAG_ADD; FRAG_CMUL_SUM]);;

(* sums equal term by term *)
let FRAG_SUM_EQ = prove
 (`!s (f:B->A frag) g.
     (!i. i IN s ==> f i = g i)
     ==> iterate frag_add s f = iterate frag_add s g`,
  REWRITE_TAC[MATCH_MP ITERATE_EQ MONOIDAL_FRAG_ADD]);;

(* a linear extension of a pointwise sum *)
let FRAG_EXTEND_ITERATE_POINTWISE = prove
 (`!s (h:B->C->A frag) c.
     FINITE s
     ==> frag_extend (\x. iterate frag_add s (\i. h i x)) c =
         iterate frag_add s (\i. frag_extend (h i) c)`,
  GEN_TAC THEN REPEAT GEN_TAC THEN
  SPEC_TAC(`s:B->bool`,`s:B->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[MATCH_MP ITERATE_CLAUSES MONOIDAL_FRAG_ADD; NEUTRAL_FRAG_ADD]
  THEN CONJ_TAC THENL
   [MATCH_MP_TAC FRAG_EXTEND_EQ_0 THEN REWRITE_TAC[];
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[FRAG_EXTEND_POINTWISE] THEN
    REWRITE_TAC[ETA_AX]]);;

(* a sum by ITLIST over list_init (n + 1) is a sum over [0, n] *)
let ITLIST_FRAG_INTERVAL = prove
 (`!(f:int->A frag) n.
     ITLIST (\i c. frag_add (f i) c) (list_init (n + &1) (\i.
       i)) frag_0 =
     iterate frag_add {i | &0 <= i /\ i <= n} f`,
  REWRITE_TAC[ITLIST_LIST_INIT; INT_ARITH `i < n + &1 <=> i <= n`]);;

(* operators of sums *)
let OPERATOR_SUM = prove
 (`(!s (f:B->(int list#int list)frag) phi.
      FINITE s
      ==> operator_then (iterate frag_add s f) phi =
          iterate frag_add s (\i. operator_then (f i) phi)) /\
   (!s theta (f:B->int->int->(int list#int list)frag).
      FINITE s
      ==> operator_then theta (\p q. iterate frag_add s (\i. f i p q)) =
          iterate frag_add s (\i. operator_then theta (\p q. f
            i p q))) /\
   (!s (f:B->(int list#int list)frag).
      FINITE s
      ==> operator_derivative (iterate frag_add s f) =
          iterate frag_add s (\i. operator_derivative (f i))) /\
   (!s (f:B->(int list#int list)frag).
      FINITE s
      ==> operator_shift (iterate frag_add s f) =
          iterate frag_add s (\i. operator_shift (f i)))`,
  SIMP_TAC[OPERATOR_THEN_ALT; OPERATOR_DERIVATIVE_ALT;
    OPERATOR_SHIFT_ALT;
    FRAG_EXTEND_SUM; o_DEF] THEN
  SIMP_TAC[FRAG_EXTEND_ITERATE_POINTWISE; FRAG_EXTEND_SUM; o_DEF]);;

(* ------------------------------------------------------------------------- *)
(* Helpers: supports, types and fitting families.                            *)
(* ------------------------------------------------------------------------- *)

(* the pairs in the support of theta . Phi *)
let SUPPORT_OPERATOR_THEN = prove
 (`!theta phi x y.
     (x,y) IN frag_support (operator_then theta phi)
     ==> ?alpha beta phi1 phi2.
           (alpha,beta) IN frag_support theta /\
           (phi1,phi2) IN frag_support
                            (phi (list_length alpha - &1)
                                 (list_length beta - &1)) /\
           x = compose_monotone alpha phi1 /\
           y = compose_monotone beta phi2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[OPERATOR_THEN_ALT] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[SUBSET]
    FRAG_SUPPORT_FRAG_EXTEND)) THEN
  REWRITE_TAC[IN_UNIONS; IN_ELIM_THM; EXISTS_PAIR_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:(int list#int list)->bool`
    (CONJUNCTS_THEN2 MP_TAC MP_TAC)) THEN DISCH_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `alpha:int list` (X_CHOOSE_THEN
    `beta:int list` (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))) THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP (REWRITE_RULE[SUBSET]
    FRAG_SUPPORT_FRAG_EXTEND)) THEN
  REWRITE_TAC[IN_UNIONS; IN_ELIM_THM; EXISTS_PAIR_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:(int list#int list)->bool`
    (CONJUNCTS_THEN2 MP_TAC MP_TAC)) THEN DISCH_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `phi1:int list` (X_CHOOSE_THEN
    `phi2:int list` (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[FRAG_SUPPORT_OF; IN_SING; PAIR_EQ]) THEN
  MAP_EVERY EXISTS_TAC [`alpha:int list`; `beta:int list`;
    `phi1:int list`; `phi2:int list`] THEN
  ASM_REWRITE_TAC[]);;

(* the pairs in the support of a derivative *)
let SUPPORT_OPERATOR_DERIVATIVE = prove
 (`!theta x y.
     (x,y) IN frag_support (operator_derivative theta)
     ==> ?alpha beta. (alpha,beta) IN frag_support theta /\
                      x = derivative_monotone alpha /\
                      y = derivative_monotone beta`,
  REPEAT GEN_TAC THEN REWRITE_TAC[OPERATOR_DERIVATIVE_ALT] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[SUBSET]
    FRAG_SUPPORT_FRAG_EXTEND)) THEN
  REWRITE_TAC[IN_UNIONS; IN_ELIM_THM; EXISTS_PAIR_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:(int list#int list)->bool`
    (CONJUNCTS_THEN2 MP_TAC MP_TAC)) THEN DISCH_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `alpha:int list` (X_CHOOSE_THEN
    `beta:int list` (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[FRAG_SUPPORT_OF; IN_SING; PAIR_EQ]) THEN
  MAP_EVERY EXISTS_TAC [`alpha:int list`; `beta:int list`] THEN
  ASM_REWRITE_TAC[]);;

(* the support of a sum *)
let SUPPORT_FRAG_SUM = prove
 (`!s (f:B->A frag) x.
     x IN frag_support (iterate frag_add s f)
     ==> ?i. i IN s /\ x IN frag_support (f i)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[SUBSET] FRAG_SUPPORT_SUM))
  THEN REWRITE_TAC[IN_UNIONS; IN_ELIM_THM] THEN MESON_TAC[]);;

(* the types of 0, sums, differences, opposites, multiples, pairs,
   sums over a set, derivatives and composites *)
let OPERATOR_TYPE_0 = prove
 (`!k1 k2 m1 m2. operator_type k1 k2 m1 m2 frag_0`,
  REWRITE_TAC[operator_type; FRAG_SUPPORT_0; NOT_IN_EMPTY]);;

let OPERATOR_TYPE_ADD = prove
 (`!k1 k2 m1 m2 theta theta'.
     operator_type k1 k2 m1 m2 theta /\ operator_type k1 k2 m1 m2 theta'
     ==> operator_type k1 k2 m1 m2 (frag_add theta theta')`,
  REWRITE_TAC[operator_type] THEN
  MESON_TAC[REWRITE_RULE[SUBSET; IN_UNION] FRAG_SUPPORT_ADD]);;

let OPERATOR_TYPE_SUB = prove
 (`!k1 k2 m1 m2 theta theta'.
     operator_type k1 k2 m1 m2 theta /\ operator_type k1 k2 m1 m2 theta'
     ==> operator_type k1 k2 m1 m2 (frag_sub theta theta')`,
  REWRITE_TAC[operator_type] THEN
  MESON_TAC[REWRITE_RULE[SUBSET; IN_UNION] FRAG_SUPPORT_SUB]);;

let OPERATOR_TYPE_NEG = prove
 (`!k1 k2 m1 m2 theta.
     operator_type k1 k2 m1 m2 theta
     ==> operator_type k1 k2 m1 m2 (frag_neg theta)`,
  REWRITE_TAC[operator_type; FRAG_SUPPORT_NEG]);;

let OPERATOR_TYPE_CMUL = prove
 (`!k1 k2 m1 m2 theta c.
     operator_type k1 k2 m1 m2 theta
     ==> operator_type k1 k2 m1 m2 (frag_cmul c theta)`,
  REWRITE_TAC[operator_type] THEN
  MESON_TAC[REWRITE_RULE[SUBSET] FRAG_SUPPORT_CMUL]);;

let OPERATOR_TYPE_PAIR = prove
 (`!k1 k2 m1 m2 x y.
     monotone_list m1 x /\ list_length x = k1 + &1 /\
     monotone_list m2 y /\ list_length y = k2 + &1
     ==> operator_type k1 k2 m1 m2 (frag_of (x,y))`,
  REWRITE_TAC[operator_type; FRAG_SUPPORT_OF; IN_SING; PAIR_EQ] THEN
  MESON_TAC[]);;

let OPERATOR_TYPE_SUM = prove
 (`!k1 k2 m1 m2 s (f:B->(int list#int list)frag).
     (!i. i IN s ==> operator_type k1 k2 m1 m2 (f i))
     ==> operator_type k1 k2 m1 m2 (iterate frag_add s f)`,
  REWRITE_TAC[operator_type] THEN MESON_TAC[SUPPORT_FRAG_SUM]);;

let OPERATOR_TYPE_DERIVATIVE = prove
 (`!k1 k2 m1 m2 theta.
     operator_type k1 k2 m1 m2 theta
     ==> operator_type (k1 + &1) (k2 + &1) (m1 + &1) (m2 + &1)
           (operator_derivative theta)`,
  REWRITE_TAC[operator_type] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP SUPPORT_OPERATOR_DERIVATIVE) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[LIST_LENGTH_DERIVATIVE_MONOTONE] THEN
  ASM_MESON_TAC[MONOTONE_LIST_DERIVATIVE; INT_EQ_ADD_RCANCEL]);;

let OPERATOR_TYPE_THEN = prove
 (`!j1 j2 k1 k2 m1 m2 theta phi.
     operator_type k1 k2 m1 m2 theta /\
     operator_type j1 j2 k1 k2 (phi k1 k2)
     ==> operator_type j1 j2 m1 m2 (operator_then theta phi)`,
  REWRITE_TAC[operator_type] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "t") (LABEL_TAC "p")) THEN
  MAP_EVERY X_GEN_TAC [`x:int list`; `y:int list`] THEN
  DISCH_THEN(MP_TAC o MATCH_MP SUPPORT_OPERATOR_THEN) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int list`; `b:int list`; `u:int list`;
    `v:int list`] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[LIST_LENGTH_COMPOSE_MONOTONE] THEN
  REMOVE_THEN "t" (MP_TAC o SPECL [`a:int list`; `b:int list`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `(u:int list,v:int list) IN
    frag_support (phi (list_length (a:int list) - &1)
                      (list_length (b:int list) - &1))` THEN
  ASM_REWRITE_TAC[INT_ARITH `(k + &1) - &1 = k`] THEN DISCH_TAC THEN
  REMOVE_THEN "p" (MP_TAC o SPECL [`u:int list`; `v:int list`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN MATCH_MP_TAC MONOTONE_LIST_COMPOSE THEN
  ASM_REWRITE_TAC[INT_ARITH `(k + &1) - &1 = k`]);;

(* a family fits every operator when each member Phi a b has its terms
   monotone into [a] and [b] *)
let OPERATOR_FITS_ALL = prove
 (`!theta phi.
     (!a b u v. (u,v) IN frag_support (phi a b)
                ==> monotone_list a u /\ monotone_list b v)
     ==> operator_fits theta phi`,
  REWRITE_TAC[operator_fits] THEN MESON_TAC[]);;

(* a family of members Phi a that fits the operators whose pairs have
   equal lengths *)
let OPERATOR_FITS_DIAGONAL = prove
 (`!theta phi.
     (!a u v. (u,v) IN frag_support (phi a)
              ==> monotone_list a u /\ monotone_list a v) /\
     (!alpha beta. (alpha,beta) IN frag_support theta
                   ==> list_length alpha = list_length beta)
     ==> operator_fits theta (\p q. phi p)`,
  REWRITE_TAC[operator_fits] THEN MESON_TAC[]);;

(* a constant operator fits a pair whose sources are its targets *)
let OPERATOR_FITS_PAIR = prove
 (`!x y k1 k2 g.
     operator_type k1 k2 (list_length x - &1) (list_length y - &1) g
     ==> operator_fits (frag_of (x,y)) (\p q. g)`,
  REWRITE_TAC[operator_fits; operator_type; FRAG_SUPPORT_OF; IN_SING;
    PAIR_EQ] THEN MESON_TAC[]);;

(* shuffle_family vanishes at negative indices *)
let SHUFFLE_FAMILY_NEGATIVE = prove
 (`!p q. p < &0 \/ q < &0 ==> shuffle_family p q = frag_0`,
  SIMP_TAC[shuffle_family; SHUFFLE_OPERATOR_NEGATIVE; operator_frag]);;

(* the type of E_(p,q) *)
let SHUFFLE_FAMILY_TYPE = prove
 (`!p q. &0 <= p /\ &0 <= q
         ==> operator_type (p + q) (p + q) p q (shuffle_family p q)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[operator_type; shuffle_family] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP (CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2(
    CONJUNCT2 OPERATOR_FRAG_LISTS)))))) THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`p:int`; `q:int`; `c:int`; `alpha:int list`;
    `beta:int list`] SHUFFLE_OPERATOR_TERMS) THEN
  ASM_REWRITE_TAC[shuffle_pair] THEN MESON_TAC[]);;

(* the members of the iterated derivatives of shuffle_family have their
   terms monotone into [a] and [b] *)
let SHUFFLE_DERIVATIVE_TERMS = prove
 (`!k a b u v.
     (u,v) IN frag_support (iterated_family_derivative k
       shuffle_family a b)
     ==> monotone_list a u /\ monotone_list b v`,
  INDUCT_TAC THEN REWRITE_TAC[iterated_family_derivative] THENL
   [REPEAT GEN_TAC THEN
    ASM_CASES_TAC `a < &0 \/ b < &0` THENL
     [ASM_SIMP_TAC[SHUFFLE_FAMILY_NEGATIVE; FRAG_SUPPORT_0;
       NOT_IN_EMPTY];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[DE_MORGAN_THM; INT_NOT_LT]) THEN
    DISCH_THEN(MP_TAC o MATCH_MP SHUFFLE_FAMILY_TYPE) THEN
    REWRITE_TAC[operator_type] THEN MESON_TAC[];
    REWRITE_TAC[family_derivative] THEN REPEAT GEN_TAC THEN
    DISCH_THEN(MP_TAC o MATCH_MP SUPPORT_OPERATOR_DERIVATIVE) THEN
    STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPECL [`a - &1`; `b - &1`;
      `alpha:int list`; `beta:int list`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN (MP_TAC o MATCH_MP
      MONOTONE_LIST_DERIVATIVE))
    THEN REWRITE_TAC[INT_SUB_ADD] THEN SIMP_TAC[]]);;

(* the iterated derivatives of shuffle_family fit every operator *)
let SHUFFLE_FAMILY_FITS = prove
 (`!k theta. operator_fits theta (iterated_family_derivative k
                                    shuffle_family)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC OPERATOR_FITS_ALL THEN
  REWRITE_TAC[SHUFFLE_DERIVATIVE_TERMS]);;

(* ------------------------------------------------------------------------- *)
(* Helpers: the operators as sums, their types, and composing pairs.         *)
(* ------------------------------------------------------------------------- *)

(* P_n as a sum *)
let PRODUCT_BOUNDARY_SUM = prove
 (`!n. &1 <= n
       ==> product_boundary_operator n =
           iterate frag_add {i | &0 <= i /\ i <= n}
             (\i. frag_cmul (sign_power i)
                    (frag_of (face_monotone n i,face_monotone n i)))`,
  SIMP_TAC[product_boundary_operator; GSYM INT_NOT_LE;
    ITLIST_FRAG_INTERVAL]);;

(* AW_n as a sum *)
let AW_OPERATOR_SUM = prove
 (`!n. aw_operator n =
       iterate frag_add {r | &0 <= r /\ r <= n}
         (\r. frag_of (identity_monotone r,
                       list_init ((n - r) + &1) (\k. r + k)))`,
  REWRITE_TAC[aw_operator; ITLIST_FRAG_INTERVAL]);;

(* the type of P_n *)
let PRODUCT_BOUNDARY_TYPE = prove
 (`!n. operator_type (n - &1) (n - &1) n n
   (product_boundary_operator n)`,
  GEN_TAC THEN ASM_CASES_TAC `&1 <= n` THENL
   [ASM_SIMP_TAC[PRODUCT_BOUNDARY_SUM] THEN
    MATCH_MP_TAC OPERATOR_TYPE_SUM THEN
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC OPERATOR_TYPE_CMUL THEN
    MATCH_MP_TAC OPERATOR_TYPE_PAIR THEN
    ASM_SIMP_TAC[ELEMENTARY_MONOTONE_LISTS] THEN INT_ARITH_TAC;
    ASM_REWRITE_TAC[product_boundary_operator; GSYM INT_NOT_LE;
      OPERATOR_TYPE_0]]);;

(* the families P, G, h and AW fit the operators whose pairs have equal
   lengths; here for any family of members of type (k, k) -> (a, a) *)
let FAMILY_FITS_DIAGONAL = prove
 (`!theta phi f.
     (!a. operator_type (f a) (f a) a a (phi a)) /\
     (!alpha beta. (alpha,beta) IN frag_support theta
                   ==> list_length alpha = list_length beta)
     ==> operator_fits theta (\p q. phi p)`,
  REWRITE_TAC[operator_type] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC OPERATOR_FITS_DIAGONAL THEN ASM_MESON_TAC[]);;

(* a pair followed by a pair *)
let OPERATOR_THEN_PAIR_PAIR = prove
 (`!a b x y.
     operator_then (frag_of (a,b)) (\p q. frag_of (x,y)) =
     frag_of (compose_monotone a x,compose_monotone b y)`,
  REWRITE_TAC[OPERATOR_THEN_OF; FRAG_EXTEND_OF]);;

(* the member of a family that follows a pair *)
let OPERATOR_THEN_PAIR_MEMBER = prove
 (`!x y phi.
     operator_then (frag_of (x,y)) phi =
     operator_then (frag_of (x,y))
       (\p q. phi (list_length x - &1) (list_length y - &1))`,
  REWRITE_TAC[OPERATOR_THEN_OF]);;

(* a pair, then a pair followed by g, is the composite pair followed by
   g *)
let OPERATOR_THEN_PAIR_ASSOC = prove
 (`!a b x y k1 k2 g.
     operator_type k1 k2 (list_length x - &1) (list_length y - &1) g
     ==> operator_then (frag_of (a,b))
           (\p q. operator_then (frag_of (x,y)) (\p q. g)) =
         operator_then (frag_of (compose_monotone a x,
                                 compose_monotone b y)) (\p q. g)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM OPERATOR_THEN_PAIR_PAIR] THEN
  CONV_TAC SYM_CONV THEN
  W(fun (_,w) -> MP_TAC(ISPECL [`frag_of (a:int list,b:int list)`;
    `\p:int q:int. frag_of (x:int list,y:int list)`;
    `\p:int q:int. g:(int list#int list)frag`]
      OPERATOR_THEN_ASSOC)) THEN
  REWRITE_TAC[FRAG_SUPPORT_OF; IN_SING; PAIR_EQ] THEN
  ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC OPERATOR_FITS_PAIR THEN
    ASM_MESON_TAC[];
    REWRITE_TAC[]]);;

(* the identity pair followed by g *)
let OPERATOR_THEN_IDENTITY = prove
 (`!k1 k2 n1 n2 g.
     operator_type k1 k2 n1 n2 g
     ==> operator_then (frag_of (identity_monotone n1,
       identity_monotone n2))
           (\p q. g) = g`,
  REPEAT GEN_TAC THEN REWRITE_TAC[operator_type] THEN DISCH_TAC THEN
  REWRITE_TAC[OPERATOR_THEN_OF] THEN
  GEN_REWRITE_TAC RAND_CONV [FRAG_EXPANSION] THEN
  MATCH_MP_TAC FRAG_EXTEND_EQ THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  ASM_MESON_TAC[IDENTITY_COMPOSE_MONOTONE]);;

(* the derivative of a pair followed by g *)
let OPERATOR_DERIVATIVE_PAIR = prove
 (`!x y k1 k2 g.
     operator_type k1 k2 (list_length x - &1) (list_length y - &1) g
     ==> operator_derivative (operator_then (frag_of (x,y)) (\p q. g)) =
         operator_then (frag_of (derivative_monotone x,
                                 derivative_monotone y))
           (\p q. operator_derivative g)`,
  REPEAT STRIP_TAC THEN
  W(fun (_,w) -> MP_TAC(ISPECL [`frag_of (x:int list,y:int list)`;
    `\p:int q:int. g:(int list#int list)frag`]
      OPERATOR_DERIVATIVE_THEN))
  THEN ANTS_TAC THENL
   [MATCH_MP_TAC OPERATOR_FITS_PAIR THEN ASM_MESON_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[OPERATOR_DERIVATIVE_ALT; FRAG_EXTEND_OF;
    family_derivative]);;

(* list_init n f is the map of f over the indices *)
let LIST_INIT_AS_MAP = prove
 (`!n (f:int->A). list_init n f = MAP f (list_init n (\i. i))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[list_init] THEN COND_CASES_TAC THEN
  REWRITE_TAC[MAP] THEN SPEC_TAC(`num_of_int n`,`k:num`) THEN
  INDUCT_TAC THEN ASM_REWRITE_TAC[list_init_num; MAP; MAP_APPEND]);;

(* composites of lists given by list_init *)
let LIST_INIT_COMPOSE = prove
 (`!m k f g.
     (!t. &0 <= t /\ t < k ==> &0 <= g t /\ g t < m)
     ==> compose_monotone (list_init m f) (list_init k g) =
         list_init k (\t. f (g t))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[compose_monotone] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [LIST_INIT_AS_MAP] THEN
  GEN_REWRITE_TAC RAND_CONV [LIST_INIT_AS_MAP] THEN
  REWRITE_TAC[GSYM MAP_o] THEN MATCH_MP_TAC MAP_EQ THEN
  REWRITE_TAC[GSYM ALL_MEM; o_DEF; MEM_LIST_INIT_ID] THEN
  ASM_SIMP_TAC[LIST_INIT_PROPERTIES]);;

(* the first term of a sum, and the rest shifted down by one *)
let FRAG_SUM_FIRST_SHIFT = prove
 (`!a b (f:int->A frag).
     a <= b
     ==> iterate frag_add {i | a <= i /\ i <= b} f =
         frag_add (f a)
           (iterate frag_add {i | a <= i
             /\ i <= b - &1} (\i. f (i + &1)))`,
  SIMP_TAC[FRAG_SUM_FIRST] THEN REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[SPECL [`a + &1`; `b:int`; `&1`] FRAG_SUM_SHIFT] THEN
  REWRITE_TAC[INT_ARITH `(a + &1) - &1 = a`]);;

(* operators of differences *)
let OPERATOR_SUB = prove
 (`(!theta theta' phi.
      operator_then (frag_sub theta theta') phi =
      frag_sub (operator_then theta phi) (operator_then theta' phi)) /\
   (!theta phi psi.
      operator_then theta (\p q. frag_sub (phi p q) (psi p q)) =
      frag_sub (operator_then theta phi) (operator_then theta psi)) /\
   (!theta theta'. operator_derivative (frag_sub theta theta') =
                   frag_sub (operator_derivative theta)
                     (operator_derivative theta')) /\
   (!theta theta'. operator_shift (frag_sub theta theta') =
                   frag_sub (operator_shift theta)
                     (operator_shift theta'))`,
  REWRITE_TAC[OPERATOR_THEN_ALT; OPERATOR_DERIVATIVE_ALT;
    OPERATOR_SHIFT_ALT; FRAG_EXTEND_SUB; FRAG_EXTEND_POINTWISE]);;

(* the derivative and the shift of a pair *)
let OPERATOR_DERIVATIVE_OF = prove
 (`!x y. operator_derivative (frag_of (x,y)) =
         frag_of (derivative_monotone x,derivative_monotone y) /\
         operator_shift (frag_of (x,y)) =
         frag_of (MAP (\v. v + &1) x,MAP (\v. v + &1) y)`,
  REWRITE_TAC[OPERATOR_DERIVATIVE_ALT; OPERATOR_SHIFT_ALT;
    FRAG_EXTEND_OF]);;

(* induction over the operators whose pairs satisfy Q *)
let OPERATOR_INDUCT = prove
 (`!P Q. P frag_0 /\
         (!alpha beta. Q alpha beta
                       ==> P (frag_of (alpha:int list,
                         beta:int list))) /\
         (!x y. P x /\ P y ==> P (frag_sub x y))
         ==> !theta. (!alpha beta. (alpha,beta) IN frag_support theta
                                   ==> Q alpha beta)
                     ==> P theta`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`P:(int list#int list)frag->bool`;
    `{x:int list#int list | Q (FST x) (SND x)}`] FRAG_INDUCTION) THEN
  ASM_REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_THM; SUBSET] THEN
  ASM_MESON_TAC[]);;

(* the first identity on one pair *)
let DERIVATIVE_BOUNDARY_PAIR = prove
 (`!m n1 n2 alpha beta.
     &1 <= m /\ monotone_list n1 alpha /\ monotone_list n2 beta /\
     list_length alpha = m + &1 /\ list_length beta = m + &1
     ==> operator_then
           (frag_of (derivative_monotone alpha,
             derivative_monotone beta))
           (\p q. product_boundary_operator p) =
         frag_sub (frag_of (MAP (\v. v + &1) alpha,
           MAP (\v. v + &1) beta))
           (operator_derivative
              (operator_then (frag_of (alpha,beta))
                 (\p q. product_boundary_operator p)))`,
  REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[OPERATOR_THEN_PAIR_MEMBER] THEN
  ASM_REWRITE_TAC[LIST_LENGTH_DERIVATIVE_MONOTONE;
    INT_ARITH `((m + &1) + &1) - &1 = m + &1 /\ (m + &1) - &1 = m`] THEN
  ASM_SIMP_TAC[PRODUCT_BOUNDARY_SUM; INT_ARITH `&1 <= m
    ==> &1 <= m + &1`;
    OPERATOR_SUM; FINITE_INT_SEG; OPERATOR_CALCULUS_LINEAR;
    OPERATOR_THEN_PAIR_PAIR; OPERATOR_DERIVATIVE_OF] THEN
  ASM_SIMP_TAC[FRAG_SUM_FIRST_SHIFT; INT_ARITH `&1 <= m
    ==> &0 <= m + &1`;
    INT_ARITH `(m + &1) - &1 = m`] THEN
  SUBGOAL_THEN
   `!mu. monotone_list n1 mu \/ monotone_list n2 mu
         ==> list_length mu = m + &1
             ==> compose_monotone (derivative_monotone mu)
                   (face_monotone (m + &1) (&0)) = MAP (\v. v + &1) mu`
  (fun th -> ASM_SIMP_TAC[th; SIGN_POWER_VALUES]) THENL
   [MESON_TAC[FACE_ZERO_COMPOSE]; ALL_TAC] THEN
  REWRITE_TAC[FRAG_MODULE `frag_add (frag_cmul (&1) x) y = frag_sub x z
    <=>
                           y = frag_neg (z:(int list#int
                             list)frag)`] THEN
  REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2(CONJUNCT2
    FRAG_SUM_LINEAR)))] THEN
  MATCH_MP_TAC FRAG_SUM_EQ THEN X_GEN_TAC `i:int` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SIGN_POWER_SUC] THEN
  SUBGOAL_THEN `ALL (\k. &0 <= k /\ k < list_length (alpha:int list))
                  (face_monotone m i) /\
                ALL (\k. &0 <= k /\ k < list_length (beta:int list))
                  (face_monotone m i)`
    STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONOTONE_LIST_BELOW THEN
    ASM_SIMP_TAC[ELEMENTARY_MONOTONE_LISTS;
      INT_ARITH `(m + &1) - &1 = m`];
    ALL_TAC] THEN
  ASM_SIMP_TAC[DERIVATIVE_MONOTONE_COMPOSE] THEN
  ASM_SIMP_TAC[DERIVATIVE_ELEMENTARY_MONOTONE;
    INT_ARITH `&1 <= m ==> &0 <= m`] THEN
  CONV_TAC FRAG_MODULE);;

(* the second identity on one pair *)
let DERIVATIVE_BOUNDARY_PAIR2 = prove
 (`!m alpha beta.
     &1 <= m /\ monotone_list (m - &1) alpha
       /\ monotone_list (m - &1) beta
     ==> operator_then (product_boundary_operator (m + &1))
           (\p q. frag_of (derivative_monotone alpha,
                           derivative_monotone beta)) =
         frag_sub
           (frag_of (compose_monotone (face_monotone (m + &1) (&0))
                       (derivative_monotone alpha),
                     compose_monotone (face_monotone (m + &1) (&0))
                       (derivative_monotone beta)))
           (operator_derivative
              (operator_then (product_boundary_operator m)
                 (\p q. frag_of (alpha,beta))))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[PRODUCT_BOUNDARY_SUM; INT_ARITH `&1 <= m
    ==> &1 <= m + &1`;
    OPERATOR_SUM; FINITE_INT_SEG; OPERATOR_CALCULUS_LINEAR;
    OPERATOR_THEN_PAIR_PAIR; OPERATOR_DERIVATIVE_OF] THEN
  ASM_SIMP_TAC[FRAG_SUM_FIRST_SHIFT; INT_ARITH `&1 <= m
    ==> &0 <= m + &1`;
    INT_ARITH `(m + &1) - &1 = m`; SIGN_POWER_VALUES] THEN
  REWRITE_TAC[FRAG_MODULE `frag_add (frag_cmul (&1) x) y = frag_sub x z
    <=>
                           y = frag_neg (z:(int list#int
                             list)frag)`] THEN
  REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2(CONJUNCT2
    FRAG_SUM_LINEAR)))] THEN
  MATCH_MP_TAC FRAG_SUM_EQ THEN X_GEN_TAC `i:int` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SIGN_POWER_SUC] THEN
  SUBGOAL_THEN `ALL (\k. &0 <= k /\ k < list_length (face_monotone m i))
                  alpha /\
                ALL (\k. &0 <= k /\ k < list_length (face_monotone m i))
                  beta`
    STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ELEMENTARY_MONOTONE_LISTS] THEN CONJ_TAC THEN
    MATCH_MP_TAC MONOTONE_LIST_BELOW THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[DERIVATIVE_MONOTONE_COMPOSE] THEN
  ASM_SIMP_TAC[DERIVATIVE_ELEMENTARY_MONOTONE;
    INT_ARITH `&1 <= m ==> &0 <= m`] THEN
  CONV_TAC FRAG_MODULE);;

(* ------------------------------------------------------------------------- *)
(* Lemma "Derivatives and boundaries".                                       *)
(* ------------------------------------------------------------------------- *)

let DERIVATIVE_BOUNDARY = prove
 (`(!m n1 n2 theta.
      operator_type m m n1 n2 theta /\ &1 <= m
      ==> operator_then (operator_derivative theta)
            (\p q. product_boundary_operator p) =
          frag_sub (operator_shift theta)
            (operator_derivative
               (operator_then theta (\p q.
                 product_boundary_operator p)))) /\
   (!m theta.
      &1 <= m /\
      (!alpha beta. (alpha,beta) IN frag_support theta
                    ==> monotone_list (m - &1) alpha /\
                        monotone_list (m - &1) beta)
      ==> operator_then (product_boundary_operator (m + &1))
            (\p q. operator_derivative theta) =
          frag_sub
            (operator_then
               (frag_of (face_monotone (m + &1) (&0),
                         face_monotone (m + &1) (&0)))
               (\p q. operator_derivative theta))
            (operator_derivative
               (operator_then (product_boundary_operator m)
                  (\p q. theta))))`,
  CONJ_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[operator_type] THEN
  DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o check (is_forall o concl)) THEN
  SPEC_TAC(`theta:(int list#int list)frag`,
           `theta:(int list#int list)frag`) THEN
  MATCH_MP_TAC OPERATOR_INDUCT THEN
  REWRITE_TAC[OPERATOR_CALCULUS_LINEAR; OPERATOR_SUB] THEN
  REWRITE_TAC[FRAG_MODULE `frag_sub frag_0 frag_0 = frag_0:A frag`] THEN
  (CONJ_TAC THENL
    [ALL_TAC;
     REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC FRAG_MODULE])
  THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[OPERATOR_DERIVATIVE_OF] THENL
   [MATCH_MP_TAC DERIVATIVE_BOUNDARY_PAIR THEN ASM_MESON_TAC[];
    ASM_SIMP_TAC[DERIVATIVE_BOUNDARY_PAIR2; OPERATOR_THEN_PAIR_PAIR]]);;

(* a sum over [a, b] split at c *)
let FRAG_SUM_SPLIT = prove
 (`!a b c (f:int->A frag).
     a <= c + &1 /\ c <= b
     ==> iterate frag_add {i | a <= i /\ i <= b} f =
         frag_add (iterate frag_add {i | a <= i /\ i <= c} f)
                  (iterate frag_add {i | c + &1 <= i /\ i <= b} f)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `{i:int | a <= i /\ i <= b} =
                {i | a <= i /\ i <= c} UNION {i | c + &1 <= i
                  /\ i <= b}`
    SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_UNION] THEN ASM_ARITH_TAC;
    MATCH_MP_TAC(MATCH_MP ITERATE_UNION MONOIDAL_FRAG_ADD) THEN
    REWRITE_TAC[FINITE_INT_SEG; DISJOINT; EXTENSION; IN_INTER;
      IN_ELIM_THM; NOT_IN_EMPTY] THEN INT_ARITH_TAC]);;

(* the order of a double sum *)
let FRAG_SUM_SWAP = prove
 (`!s t (f:B->C->A frag).
     FINITE s /\ FINITE t
     ==> iterate frag_add s (\i. iterate frag_add t (\j. f i j)) =
         iterate frag_add t (\j. iterate frag_add s (\i. f i j))`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  ASM_CASES_TAC `FINITE (t:C->bool)` THEN ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`s:B->bool`,`s:B->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[MATCH_MP ITERATE_CLAUSES MONOIDAL_FRAG_ADD; NEUTRAL_FRAG_ADD]
  THEN CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN REWRITE_TAC[GSYM NEUTRAL_FRAG_ADD] THEN
    MATCH_MP_TAC(MATCH_MP ITERATE_EQ_NEUTRAL MONOIDAL_FRAG_ADD) THEN
    REWRITE_TAC[];
    ASM_SIMP_TAC[FRAG_SUM_LINEAR]]);;

(* the composite of two lists given by list_init, as a list_init: one
   such composite in the goal is rewritten, the side condition proved by
   arithmetic *)
let LIST_INIT_COMPOSE_TAC =
  let pat = `compose_monotone (list_init (m:int) (f:int->int))
               (list_init (k:int) (g:int->int))` in
  W(fun (asl,w) ->
    let tm = find_term (fun t -> can (term_match [] pat) t) w in
    MP_TAC(PART_MATCH (lhand o rand) LIST_INIT_COMPOSE tm)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN REPEAT COND_CASES_TAC THEN
    ASM_ARITH_TAC;
    DISCH_THEN SUBST1_TAC];;

(* lists given by list_init of equal lengths that agree *)
let LIST_INIT_EQ_GEN = prove
 (`!m m' (f:int->A) g.
     m = m' /\ (!t. &0 <= t /\ t < m ==> f t = g t)
     ==> list_init m f = list_init m' g`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC LIST_INIT_EQ THEN ASM_REWRITE_TAC[]);;

(* the identities of lists that Chain maps (a) uses: phi_(n,r) is
   identity_monotone r and psi_(n,r) the list [r, ..., n] *)
let AW_LIST_IDENTITIES = prove
 (`(!n r i. &0 <= i /\ i < r /\ r <= n
            ==> compose_monotone (face_monotone n i)
                  (identity_monotone (r - &1)) = face_monotone r i /\
                compose_monotone (face_monotone n i)
                  (list_init (((n - &1) - (r - &1)) + &1)
                     (\k. (r - &1) + k)) =
                list_init ((n - r) + &1) (\k. r + k)) /\
   (!n r j. &0 <= r /\ &1 <= j /\ j <= n - r
            ==> compose_monotone (face_monotone n (j + r))
                  (identity_monotone r) = identity_monotone r /\
                compose_monotone (list_init ((n - r) + &1) (\k. r + k))
                  (face_monotone (n - r) j) =
                compose_monotone (face_monotone n (j + r))
                  (list_init (((n - &1) - r) + &1) (\k. r + k))) /\
   (!n r. &1 <= r /\ r <= n
          ==> face_monotone r r = identity_monotone (r - &1) /\
              compose_monotone
                (list_init ((n - (r - &1)) + &1) (\k. (r - &1) + k))
                (face_monotone (n - (r - &1)) (&0)) =
              list_init ((n - r) + &1) (\k. r + k))`,
  REWRITE_TAC[face_monotone; identity_monotone] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THEN REPEAT LIST_INIT_COMPOSE_TAC THEN
  MATCH_MP_TAC LIST_INIT_EQ_GEN THEN REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN TRY INT_ARITH_TAC THEN
  REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC);;

(* the identity before or after a list given by list_init *)
let IDENTITY_COMPOSE_LIST_INIT = prove
 (`(!r i. compose_monotone (identity_monotone r) (face_monotone r i) =
          face_monotone r i) /\
   (!k f. compose_monotone (list_init (k + &1) f)
     (identity_monotone k) =
          list_init (k + &1) f) /\
   (!r. compose_monotone (identity_monotone r) (identity_monotone r) =
        identity_monotone r)`,
  REWRITE_TAC[face_monotone; identity_monotone] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN LIST_INIT_COMPOSE_TAC THEN
  REWRITE_TAC[ETA_AX]);;

(* AW_n, then T: the term (phi_(n,r), psi_(n,r)) of AW_n followed by
   T_(r,n-r) *)
let AW_PAIR_THEN_TENSOR = prove
 (`!n r.
     &0 <= r /\ r <= n
     ==> operator_then
           (frag_of (identity_monotone r,
                     list_init ((n - r) + &1) (\k. r + k)))
           tensor_boundary_operator =
         frag_add
           (if r < &1 then frag_0
            else iterate frag_add {i | &0 <= i /\ i <= r}
                   (\i. frag_cmul (sign_power i)
                          (frag_of (face_monotone r i,
                                    list_init ((n - r) + &1)
                                      (\k. r + k)))))
           (if n - r < &1 then frag_0
            else frag_cmul (sign_power r)
                   (iterate frag_add {j | &0 <= j /\ j <= n - r}
                      (\j. frag_cmul (sign_power j)
                             (frag_of (identity_monotone r,
                                       compose_monotone
                                         (list_init ((n - r) + &1)
                                            (\k. r + k))
                                         (face_monotone
                                           (n - r) j))))))`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[OPERATOR_THEN_PAIR_MEMBER] THEN
  ASM_SIMP_TAC[ELEMENTARY_MONOTONE_LISTS; LIST_LENGTH_LIST_INIT;
    INT_ARITH `r <= n ==> &0 <= (n - r) + &1`] THEN
  REWRITE_TAC[INT_ARITH `(x + &1) - &1 = x`] THEN
  REWRITE_TAC[tensor_boundary_operator; ITLIST_FRAG_INTERVAL;
    OPERATOR_CALCULUS_LINEAR] THEN
  BINOP_TAC THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[OPERATOR_CALCULUS_LINEAR] THEN
  SIMP_TAC[OPERATOR_SUM; FINITE_INT_SEG; OPERATOR_CALCULUS_LINEAR;
    OPERATOR_THEN_PAIR_PAIR; IDENTITY_COMPOSE_LIST_INIT]);;

(* shifting the index of a sum up by one *)
let FRAG_SUM_SHIFT_UP = prove
 (`!a b (f:int->A frag).
     iterate frag_add {i | a <= i /\ i <= b} f =
     iterate frag_add {i | a + &1 <= i
       /\ i <= b + &1} (\i. f (i - &1))`,
  REPEAT GEN_TAC THEN
  ONCE_REWRITE_TAC[SPECL [`a + &1`; `b + &1`; `&1`] FRAG_SUM_SHIFT] THEN
  REWRITE_TAC[INT_ADD_SUB; INT_ARITH `(i + &1) - &1 = i`; ETA_AX]);;

(* P_n, then AW: the double sum *)
let PRODUCT_BOUNDARY_THEN_AW = prove
 (`!n. &1 <= n
       ==> operator_then (product_boundary_operator n)
             (\p q. aw_operator p) =
           iterate frag_add {i | &0 <= i /\ i <= n}
             (\i. frag_cmul (sign_power i)
                    (iterate frag_add {r | &0 <= r /\ r <= n - &1}
                       (\r. frag_of
                              (compose_monotone (face_monotone n i)
                                 (identity_monotone r),
                               compose_monotone (face_monotone n i)
                                 (list_init (((n - &1) - r) + &1)
                                    (\k. r + k))))))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[PRODUCT_BOUNDARY_SUM; OPERATOR_SUM; FINITE_INT_SEG;
    OPERATOR_CALCULUS_LINEAR] THEN
  MATCH_MP_TAC FRAG_SUM_EQ THEN X_GEN_TAC `i:int` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN AP_TERM_TAC THEN
  ONCE_REWRITE_TAC[OPERATOR_THEN_PAIR_MEMBER] THEN
  ASM_SIMP_TAC[ELEMENTARY_MONOTONE_LISTS; AW_OPERATOR_SUM; OPERATOR_SUM;
    FINITE_INT_SEG; OPERATOR_THEN_PAIR_PAIR]);;

(* equations of chains between sums and operators that are equal up to
   the names of bound variables (the sets {i | ...} of separately parsed
   terms have different internal variables): those terms are made
   identical, then FRAG_MODULE *)
let FRAG_SUM_MODULE_TAC =
  let is_sum t =
    try let h,args = strip_comb t in
        let c = fst(dest_const h) in
        c = "iterate" && length args = 3 ||
        c = "operator_then" && length args = 2
    with Failure _ -> false in
  W(fun (_,w) ->
    let ts = find_terms is_sum w in
    let reps = itlist (fun t acc -> if exists (aconv t) acc then acc
                                    else t::acc) ts [] in
    CONV_TAC(ONCE_DEPTH_CONV (fun t ->
      if not (is_sum t) then failwith "FRAG_SUM_MODULE_TAC" else
      let r = find (aconv t) reps in
      if r = t then failwith "FRAG_SUM_MODULE_TAC" else ALPHA
        t r))) THEN
  CONV_TAC FRAG_MODULE;;

(* Theorem "Chain maps" (a) *)
let CHAIN_MAP_AW = prove
 (`!n. &0 <= n
       ==> operator_then (aw_operator n) tensor_boundary_operator =
           operator_then (product_boundary_operator n)
             (\p q. aw_operator p)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `n = &0` THENL
   [ASM_REWRITE_TAC[AW_OPERATOR_SUM; product_boundary_operator] THEN
    CONV_TAC INT_REDUCE_CONV THEN
    SIMP_TAC[FRAG_SUM_FIRST; INT_LE_REFL; FRAG_SUM_EMPTY;
      INT_ARITH `&0 < &0 + &1`] THEN
    REWRITE_TAC[OPERATOR_CALCULUS_LINEAR] THEN
    ONCE_REWRITE_TAC[OPERATOR_THEN_PAIR_MEMBER] THEN
    SIMP_TAC[ELEMENTARY_MONOTONE_LISTS; LIST_LENGTH_LIST_INIT;
      INT_LE_REFL;
      INT_ARITH `&0 <= (&0 - &0) + &1`] THEN
    CONV_TAC INT_REDUCE_CONV THEN
    REWRITE_TAC[tensor_boundary_operator] THEN
      CONV_TAC INT_REDUCE_CONV THEN
    REWRITE_TAC[FRAG_MODULE `frag_add frag_0 frag_0 = frag_0:A frag`;
      OPERATOR_CALCULUS_LINEAR] THEN
    CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= n` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[PRODUCT_BOUNDARY_THEN_AW] THEN
  REWRITE_TAC[AW_OPERATOR_SUM] THEN
  SIMP_TAC[OPERATOR_SUM; FINITE_INT_SEG] THEN
  (* the left side, term by term *)
  SUBGOAL_THEN
   `iterate frag_add {r | &0 <= r /\ r <= n}
      (\r. operator_then
             (frag_of (identity_monotone r,
                       list_init ((n - r) + &1) (\k. r + k)))
             tensor_boundary_operator) =
    frag_add
      (iterate frag_add {r | &1 <= r /\ r <= n}
         (\r. iterate frag_add {i | &0 <= i /\ i <= r}
                (\i. frag_cmul (sign_power i)
                       (frag_of (face_monotone r i,
                                 list_init ((n - r) + &1) (\k.
                                   r + k))))))
      (iterate frag_add {r | &0 <= r /\ r <= n - &1}
         (\r. frag_cmul (sign_power r)
                (iterate frag_add {j | &0 <= j /\ j <= n - r}
                   (\j. frag_cmul (sign_power j)
                          (frag_of (identity_monotone r,
                                    compose_monotone
                                      (list_init ((n - r) + &1)
                                         (\k. r + k))
                                      (face_monotone (n - r) j)))))))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC
     `iterate frag_add {r | &0 <= r /\ r <= n}
        (\r. frag_add
               (if r < &1 then frag_0
                else iterate frag_add {i | &0 <= i /\ i <= r}
                       (\i. frag_cmul (sign_power i)
                              (frag_of (face_monotone r i,
                                        list_init ((n - r) + &1)
                                          (\k. r + k)))))
               (if n - r < &1 then frag_0
                else frag_cmul (sign_power r)
                       (iterate frag_add {j | &0 <= j /\ j <= n - r}
                          (\j. frag_cmul (sign_power j)
                                 (frag_of (identity_monotone r,
                                           compose_monotone
                                             (list_init ((n - r) + &1)
                                                (\k. r + k))
                                             (face_monotone
                                               (n - r) j)))))))`
    THEN CONJ_TAC THENL
     [MATCH_MP_TAC FRAG_SUM_EQ THEN
       SIMP_TAC[IN_ELIM_THM; AW_PAIR_THEN_TENSOR];
      ALL_TAC] THEN
    SIMP_TAC[FRAG_SUM_LINEAR; FINITE_INT_SEG] THEN BINOP_TAC THENL
     [SUBGOAL_THEN `&0 <= n` (fun th -> GEN_REWRITE_TAC LAND_CONV
        [MATCH_MP (SPECL [`&0`; `n:int`] FRAG_SUM_FIRST) th]) THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[INT_ARITH `&0 < &1`; INT_ARITH `&0 + &1 = &1`] THEN
      REWRITE_TAC[FRAG_MODULE `frag_add frag_0 x = x:A frag`] THEN
      MATCH_MP_TAC FRAG_SUM_EQ THEN
        SIMP_TAC[IN_ELIM_THM; GSYM INT_NOT_LE];
      SUBGOAL_THEN `&0 <= n` (fun th -> GEN_REWRITE_TAC LAND_CONV
        [MATCH_MP (SPECL [`&0`; `n:int`] FRAG_SUM_LAST) th]) THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[INT_SUB_REFL; INT_ARITH `&0 < &1`] THEN
      REWRITE_TAC[FRAG_MODULE `frag_add x frag_0 = x:A frag`] THEN
      MATCH_MP_TAC FRAG_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      SIMP_TAC[INT_ARITH `r <= n - &1 ==> ~(n - r < &1)`]];
    ALL_TAC] THEN
  ABBREV_TAC
   `w = \i r. frag_of (compose_monotone (face_monotone n i)
                        (identity_monotone r),
                      compose_monotone (face_monotone n i)
                        (list_init (((n - &1) - r) + &1) (\k.
                          r + k)))` THEN
  SUBGOAL_THEN
   `!i r. frag_of (compose_monotone (face_monotone n i)
                     (identity_monotone r),
                   compose_monotone (face_monotone n i)
                     (list_init (((n - &1) - r) + &1) (\k. r + k))) =
          (w:int->int->(int list#int list)frag) i r`
  (fun th -> REWRITE_TAC[th]) THENL
   [EXPAND_TAC "w" THEN REWRITE_TAC[]; ALL_TAC] THEN
  (* the terms i < r of the first sum, and the terms i = r *)
  SUBGOAL_THEN
   `iterate frag_add {r | &1 <= r /\ r <= n}
      (\r. iterate frag_add {i | &0 <= i /\ i <= r}
             (\i. frag_cmul (sign_power i)
                    (frag_of (face_monotone r i,
                              list_init ((n - r) + &1) (\k. r + k))))) =
    frag_add
      (iterate frag_add {r | &0 <= r /\ r <= n - &1}
         (\r. iterate frag_add {i | &0 <= i /\ i <= r}
                (\i. frag_cmul (sign_power i) ((w:int->int->(int
                  list#int list)frag) i r))))
      (iterate frag_add {r | &1 <= r /\ r <= n}
         (\r. frag_cmul (sign_power r)
                (frag_of (identity_monotone (r - &1),
                          list_init ((n - r) + &1) (\k. r + k)))))`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [FRAG_SUM_SHIFT_UP] THEN
    REWRITE_TAC[INT_ARITH `&0 + &1 = &1`; INT_SUB_ADD] THEN
    SIMP_TAC[GSYM(CONJUNCT1 FRAG_SUM_LINEAR); FINITE_INT_SEG] THEN
    MATCH_MP_TAC FRAG_SUM_EQ THEN X_GEN_TAC `r:int` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 <= r` (fun th -> GEN_REWRITE_TAC LAND_CONV
      [MATCH_MP (SPECL [`&0`; `r:int`] FRAG_SUM_LAST) th]) THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    BINOP_TAC THENL
     [MATCH_MP_TAC FRAG_SUM_EQ THEN X_GEN_TAC `i:int` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN AP_TERM_TAC THEN
      EXPAND_TAC "w" THEN REWRITE_TAC[] THEN
      MP_TAC(SPECL [`n:int`; `r:int`; `i:int`]
        (CONJUNCT1 AW_LIST_IDENTITIES)) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[]];
      MP_TAC(SPECL [`n:int`; `r:int`]
        (CONJUNCT2(CONJUNCT2 AW_LIST_IDENTITIES))) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[]]];
    ALL_TAC] THEN
  (* the terms j = 0 of the second sum, and the terms j >= 1 *)
  SUBGOAL_THEN
   `iterate frag_add {r | &0 <= r /\ r <= n - &1}
      (\r. frag_cmul (sign_power r)
             (iterate frag_add {j | &0 <= j /\ j <= n - r}
                (\j. frag_cmul (sign_power j)
                       (frag_of (identity_monotone r,
                                 compose_monotone
                                   (list_init ((n - r) + &1)
                                     (\k. r + k))
                                   (face_monotone (n - r) j)))))) =
    frag_add
      (iterate frag_add {r | &0 <= r /\ r <= n - &1}
         (\r. frag_cmul (sign_power r)
                (frag_of (identity_monotone r,
                          list_init ((n - (r + &1)) + &1)
                            (\k. (r + &1) + k)))))
      (iterate frag_add {r | &0 <= r /\ r <= n - &1}
         (\r. iterate frag_add {i | r + &1 <= i /\ i <= n}
                (\i. frag_cmul (sign_power i) ((w:int->int->(int
                  list#int list)frag) i r))))`
  SUBST1_TAC THENL
   [SIMP_TAC[GSYM(CONJUNCT1 FRAG_SUM_LINEAR); FINITE_INT_SEG] THEN
    MATCH_MP_TAC FRAG_SUM_EQ THEN X_GEN_TAC `r:int` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 <= n - r` (fun th -> GEN_REWRITE_TAC
      (LAND_CONV o RAND_CONV)
      [MATCH_MP (SPECL [`&0`; `n - r:int`] FRAG_SUM_FIRST) th]) THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[FRAG_MODULE `frag_cmul c (frag_add x y) =
      frag_add (frag_cmul c x) (frag_cmul c (y:A frag))`] THEN
    BINOP_TAC THENL
     [MP_TAC(SPECL [`n:int`; `r + &1`]
        (CONJUNCT2(CONJUNCT2 AW_LIST_IDENTITIES))) THEN
      REWRITE_TAC[INT_ARITH `(r + &1) - &1 = r`] THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[]] THEN
      REWRITE_TAC[SIGN_POWER_VALUES] THEN CONV_TAC FRAG_MODULE;
      ALL_TAC] THEN
    GEN_REWRITE_TAC RAND_CONV
      [SPECL [`r + &1`; `n:int`; `r:int`] FRAG_SUM_SHIFT] THEN
    REWRITE_TAC[INT_ARITH `(r + &1) - r = &1`; INT_ARITH `&0 + &1 = &1`;
      GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 FRAG_SUM_LINEAR)))] THEN
    MATCH_MP_TAC FRAG_SUM_EQ THEN X_GEN_TAC `j:int` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    EXPAND_TAC "w" THEN REWRITE_TAC[] THEN
    MP_TAC(SPECL [`n:int`; `r:int`; `j:int`]
      (CONJUNCT1(CONJUNCT2 AW_LIST_IDENTITIES))) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[]] THEN
    DISCH_THEN(K ALL_TAC) THEN REWRITE_TAC[SIGN_POWER_ADD] THEN
    CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  (* the terms i = r and j = 0 cancel *)
  SUBGOAL_THEN
   `iterate frag_add {r | &1 <= r /\ r <= n}
      (\r. frag_cmul (sign_power r)
             (frag_of (identity_monotone (r - &1),
                       list_init ((n - r) + &1) (\k. r + k)))) =
    frag_neg
      (iterate frag_add {r | &0 <= r /\ r <= n - &1}
         (\r. frag_cmul (sign_power r)
                (frag_of (identity_monotone r,
                          list_init ((n - (r + &1)) + &1)
                            (\k. (r + &1) + k)))))`
  SUBST1_TAC THENL
   [ONCE_REWRITE_TAC[SPECL [`&1`; `n:int`; `&1`] FRAG_SUM_SHIFT] THEN
    REWRITE_TAC[INT_SUB_REFL; INT_ARITH `(r + &1) - &1 = r`;
      SIGN_POWER_ADD;
      SIGN_POWER_VALUES;
      GSYM(CONJUNCT1(CONJUNCT2(CONJUNCT2 FRAG_SUM_LINEAR)))] THEN
    MATCH_MP_TAC FRAG_SUM_EQ THEN REPEAT STRIP_TAC THEN
    CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  (* the right side split at i = r *)
  SUBGOAL_THEN
   `iterate frag_add {i | &0 <= i /\ i <= n}
      (\i. frag_cmul (sign_power i)
             (iterate frag_add {r | &0 <= r
               /\ r <= n - &1} (\r. (w:int->int->(int list#int
               list)frag) i r))) =
    frag_add
      (iterate frag_add {r | &0 <= r /\ r <= n - &1}
         (\r. iterate frag_add {i | &0 <= i /\ i <= r}
                (\i. frag_cmul (sign_power i) ((w:int->int->(int
                  list#int list)frag) i r))))
      (iterate frag_add {r | &0 <= r /\ r <= n - &1}
         (\r. iterate frag_add {i | r + &1 <= i /\ i <= n}
                (\i. frag_cmul (sign_power i) ((w:int->int->(int
                  list#int list)frag) i r))))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2
     FRAG_SUM_LINEAR)))] THEN
    W(fun (_,w) -> MP_TAC(PART_MATCH (lhand o rand) FRAG_SUM_SWAP
      (lhand w))) THEN
    REWRITE_TAC[FINITE_INT_SEG] THEN DISCH_THEN SUBST1_TAC THEN
    SIMP_TAC[GSYM(CONJUNCT1 FRAG_SUM_LINEAR); FINITE_INT_SEG] THEN
    MATCH_MP_TAC FRAG_SUM_EQ THEN X_GEN_TAC `r:int` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    MATCH_MP_TAC FRAG_SUM_SPLIT THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
FRAG_SUM_MODULE_TAC);;

(* more lists composed with the identity *)
let IDENTITY_COMPOSE_ELEMENTARY = prove
 (`(!n i. compose_monotone (face_monotone n i) (identity_monotone
   (n - &1)) =
          face_monotone n i) /\
   (!n j. &0 <= j /\ j <= n
          ==> compose_monotone (identity_monotone n)
                (degeneracy_monotone n j) = degeneracy_monotone n j) /\
   (!n j. compose_monotone (degeneracy_monotone n j)
            (identity_monotone (n + &1)) = degeneracy_monotone n j)`,
  REWRITE_TAC[face_monotone; identity_monotone;
    degeneracy_monotone] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN TRY STRIP_TAC THEN
  LIST_INIT_COMPOSE_TAC THEN MATCH_MP_TAC LIST_INIT_EQ_GEN THEN
  REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN TRY INT_ARITH_TAC THEN
  REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC);;

(* E_(a,b) has type (a + b, a + b) -> (a, b), also at negative indices,
   where it is 0 *)
let SHUFFLE_FAMILY_ANY_TYPE = prove
 (`!a b. operator_type (a + b) (a + b) a b (shuffle_family a b)`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `a < &0 \/ b < &0` THENL
   [ASM_SIMP_TAC[SHUFFLE_FAMILY_NEGATIVE; OPERATOR_TYPE_0];
    MATCH_MP_TAC SHUFFLE_FAMILY_TYPE THEN ASM_ARITH_TAC]);;

(* T_(p,q), then E, for all p, q >= 0: the parts with E at a negative
   index are 0 *)
let TENSOR_THEN_SHUFFLE = prove
 (`!p q.
     &0 <= p /\ &0 <= q
     ==> operator_then (tensor_boundary_operator p q) shuffle_family =
         frag_add
           (iterate frag_add {i | &0 <= i /\ i <= p}
              (\i. frag_cmul (sign_power i)
                     (operator_then
                        (frag_of (face_monotone p i,
                          identity_monotone q))
                        (\a b. shuffle_family (p - &1) q))))
           (frag_cmul (sign_power p)
              (iterate frag_add {j | &0 <= j /\ j <= q}
                 (\j. frag_cmul (sign_power j)
                        (operator_then
                           (frag_of (identity_monotone p,
                             face_monotone q j))
                           (\a b. shuffle_family p (q - &1))))))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tensor_boundary_operator; ITLIST_FRAG_INTERVAL;
    OPERATOR_CALCULUS_LINEAR] THEN
  BINOP_TAC THENL
   [ASM_CASES_TAC `p < &1` THEN
    ASM_REWRITE_TAC[OPERATOR_CALCULUS_LINEAR] THENL
     [SUBGOAL_THEN `p = &0` SUBST1_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      SIMP_TAC[FRAG_SUM_FIRST; INT_LE_REFL; FRAG_SUM_EMPTY;
        INT_ARITH `&0 < &0 + &1`; SHUFFLE_FAMILY_NEGATIVE;
        INT_ARITH `&0 - &1 < &0`; OPERATOR_CALCULUS_LINEAR] THEN
      CONV_TAC FRAG_MODULE;
      ALL_TAC] THEN
    SIMP_TAC[OPERATOR_SUM; FINITE_INT_SEG;
      OPERATOR_CALCULUS_LINEAR] THEN
    MATCH_MP_TAC FRAG_SUM_EQ THEN X_GEN_TAC `i:int` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN AP_TERM_TAC THEN
    ONCE_REWRITE_TAC[OPERATOR_THEN_PAIR_MEMBER] THEN
    ASM_SIMP_TAC[ELEMENTARY_MONOTONE_LISTS; INT_ARITH `~(p < &1)
      ==> &1 <= p`]
    THEN REWRITE_TAC[INT_ARITH `(x + &1) - &1 = x`];
    ALL_TAC] THEN
  ASM_CASES_TAC `q < &1` THEN
  ASM_REWRITE_TAC[OPERATOR_CALCULUS_LINEAR] THENL
   [SUBGOAL_THEN `q = &0` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    SIMP_TAC[FRAG_SUM_FIRST; INT_LE_REFL; FRAG_SUM_EMPTY;
      INT_ARITH `&0 < &0 + &1`; SHUFFLE_FAMILY_NEGATIVE;
      INT_ARITH `&0 - &1 < &0`; OPERATOR_CALCULUS_LINEAR] THEN
    CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  SIMP_TAC[OPERATOR_SUM; FINITE_INT_SEG; OPERATOR_CALCULUS_LINEAR] THEN
  AP_TERM_TAC THEN
  MATCH_MP_TAC FRAG_SUM_EQ THEN X_GEN_TAC `j:int` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN AP_TERM_TAC THEN
  ONCE_REWRITE_TAC[OPERATOR_THEN_PAIR_MEMBER] THEN
  ASM_SIMP_TAC[ELEMENTARY_MONOTONE_LISTS; INT_ARITH `~(q < &1)
    ==> &1 <= q`]
  THEN REWRITE_TAC[INT_ARITH `(x + &1) - &1 = x`]);;

(* the lengths of the elementary lists *)
let LIST_LENGTH_ELEMENTARY = prove
 (`(!n. &0 <= n + &1 ==> list_length (identity_monotone n) = n + &1) /\
   (!n i. &0 <= n ==> list_length (face_monotone n i) = n) /\
   (!n j. &0 <= n + &2
          ==> list_length (degeneracy_monotone n j) = n + &2)`,
  SIMP_TAC[identity_monotone; face_monotone; degeneracy_monotone;
    LIST_LENGTH_LIST_INIT]);;

(* a pair, then the derivative of a pair followed by E_(c,d) *)
let SHUFFLE_TERM_DERIVATIVE = prove
 (`!a b x y c d.
     list_length x = c + &1 /\ list_length y = d + &1
     ==> operator_then (frag_of (a,b))
           (\u v. operator_derivative
                    (operator_then (frag_of (x,y))
                       (\u v. shuffle_family c d))) =
         operator_then
           (frag_of (compose_monotone a (derivative_monotone x),
                     compose_monotone b (derivative_monotone y)))
           (\u v. operator_derivative (shuffle_family c d))`,
  REPEAT STRIP_TAC THEN
  W(fun (_,w) -> MP_TAC(ISPECL [`x:int list`; `y:int list`; `c + d:int`;
    `c + d:int`; `shuffle_family c d`] OPERATOR_DERIVATIVE_PAIR)) THEN
  ASM_REWRITE_TAC[INT_ARITH `(x + &1) - &1 = x`;
    SHUFFLE_FAMILY_ANY_TYPE] THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC OPERATOR_THEN_PAIR_ASSOC THEN
  MAP_EVERY EXISTS_TAC [`(c + d) + &1`; `(c + d) + &1`] THEN
  ASM_REWRITE_TAC[LIST_LENGTH_DERIVATIVE_MONOTONE;
    INT_ARITH `(x + &1) - &1 = x`] THEN
  MATCH_MP_TAC OPERATOR_TYPE_DERIVATIVE THEN
  REWRITE_TAC[SHUFFLE_FAMILY_ANY_TYPE]);;

(* a pair, then Delta_0 E_(c,d) *)
let SHUFFLE_TERM_SHIFT = prove
 (`!a b c d.
     &0 <= c + &1 /\ &0 <= d + &1
     ==> operator_then (frag_of (a,b))
           (\u v. operator_shift (shuffle_family c d)) =
         operator_then
           (frag_of (compose_monotone a (face_monotone (c + &1) (&0)),
                     compose_monotone b (face_monotone (d + &1) (&0))))
           (\u v. shuffle_family c d)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`c + d:int`; `c + d:int`; `c:int`; `d:int`;
    `shuffle_family c d`] OPERATOR_SHIFT_THEN) THEN
  REWRITE_TAC[SHUFFLE_FAMILY_ANY_TYPE] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC OPERATOR_THEN_PAIR_ASSOC THEN
  MAP_EVERY EXISTS_TAC [`c + d:int`; `c + d:int`] THEN
  ASM_SIMP_TAC[LIST_LENGTH_ELEMENTARY; INT_ARITH `(x + &1) - &1 = x`;
    SHUFFLE_FAMILY_ANY_TYPE]);;

(* P fits the derivative of E_(c,d) *)
let PRODUCT_BOUNDARY_FITS_SHUFFLE = prove
 (`!c d. operator_fits (operator_derivative (shuffle_family c d))
           (\a b. product_boundary_operator a)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC FAMILY_FITS_DIAGONAL THEN
  EXISTS_TAC `\a:int. a - &1` THEN
  REWRITE_TAC[PRODUCT_BOUNDARY_TYPE] THEN
  MP_TAC(MATCH_MP OPERATOR_TYPE_DERIVATIVE
    (SPECL [`c:int`; `d:int`] SHUFFLE_FAMILY_ANY_TYPE)) THEN
  REWRITE_TAC[operator_type] THEN MESON_TAC[]);;

(* a sum of zeros *)
let FRAG_SUM_ZERO = prove
 (`!s. iterate frag_add s (\i:A. frag_0:B frag) = frag_0`,
  GEN_TAC THEN REWRITE_TAC[GSYM NEUTRAL_FRAG_ADD] THEN
  MATCH_MP_TAC(MATCH_MP ITERATE_EQ_NEUTRAL MONOIDAL_FRAG_ADD) THEN
  REWRITE_TAC[]);;

(* the part (1, sigma_0) . E'_(p-1,q) of E_(p,q), then P *)
let SHUFFLE_FIRST_PART = prove
 (`!p q.
     &0 <= p /\ &0 <= q /\ &2 <= p + q /\
     (&1 <= p
      ==> operator_then (shuffle_family (p - &1) q)
            (\a b. product_boundary_operator a) =
          operator_then (tensor_boundary_operator (p - &1) q)
            shuffle_family)
     ==> operator_then
           (operator_then
              (frag_of (identity_monotone p,degeneracy_monotone q (&0)))
              (\a b. operator_derivative (shuffle_family (p - &1) q)))
           (\a b. product_boundary_operator a) =
         frag_sub
           (operator_then
              (frag_of (face_monotone p (&0),identity_monotone q))
              (\a b. shuffle_family (p - &1) q))
           (frag_add
              (iterate frag_add {i | &0 <= i /\ i <= p - &1}
                 (\i. frag_cmul (sign_power i)
                        (operator_then
                           (frag_of (face_monotone p (i + &1),
                                     degeneracy_monotone q (&0)))
                           (\a b. operator_derivative
                                    (shuffle_family (p - &2) q)))))
              (frag_cmul (sign_power (p - &1))
                 (frag_sub
                    (operator_then
                       (frag_of (identity_monotone p,
                         identity_monotone q))
                       (\a b. operator_derivative
                                (shuffle_family (p - &1) (q - &1))))
                    (iterate frag_add {j | &0 <= j /\ j <= q - &1}
                       (\j. frag_cmul (sign_power j)
                              (operator_then
                                 (frag_of (identity_monotone p,
                                           compose_monotone
                                             (face_monotone q (j + &1))
                                             (degeneracy_monotone
                                               (q - &1)
                                                (&0))))
                                 (\a b. operator_derivative
                                          (shuffle_family (p - &1)
                                             (q - &1)))))))))`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `p = &0` THENL
   [ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SIMP_TAC[SHUFFLE_FAMILY_NEGATIVE; INT_ARITH `&0 - &1 < &0`;
      INT_ARITH `&0 - &2 < &0`; OPERATOR_CALCULUS_LINEAR;
      FRAG_SUM_EMPTY; INT_ARITH `&0 - &1 < &0`] THEN
    REWRITE_TAC[FRAG_MODULE `frag_cmul c (frag_0:A frag) = frag_0`;
      FRAG_SUM_ZERO] THEN
    CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  W(fun (_,w) -> MP_TAC(PART_MATCH (lhand o rand) OPERATOR_THEN_ASSOC
    (lhand w))) THEN
  REWRITE_TAC[PRODUCT_BOUNDARY_FITS_SHUFFLE] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`(p - &1) + q`; `p - &1`; `q:int`;
    `shuffle_family (p - &1) q`] (CONJUNCT1 DERIVATIVE_BOUNDARY)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[SHUFFLE_FAMILY_ANY_TYPE] THEN ASM_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[OPERATOR_SUB] THEN
  ASM_SIMP_TAC[TENSOR_THEN_SHUFFLE; INT_ARITH `~(p = &0) /\ &0 <= p
    ==> &0 <= p - &1`] THEN
  BINOP_TAC THENL
   [ASM_SIMP_TAC[SHUFFLE_TERM_SHIFT; INT_ARITH `&0 <= p
       ==> &0 <= (p - &1) + &1`; INT_ARITH `&0 <= q ==> &0 <= q + &1`]
    THEN REWRITE_TAC[INT_SUB_ADD] THEN
    ASM_SIMP_TAC[IDENTITY_COMPOSE_LIST_INIT; COSIMPLICIAL_IDENTITIES];
    ALL_TAC] THEN
  SIMP_TAC[OPERATOR_CALCULUS_LINEAR; OPERATOR_SUM; FINITE_INT_SEG] THEN
  BINOP_TAC THENL
   [MATCH_MP_TAC FRAG_SUM_EQ THEN X_GEN_TAC `i:int` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN AP_TERM_TAC THEN
    W(fun (_,w) -> MP_TAC(PART_MATCH (lhand o rand)
      SHUFFLE_TERM_DERIVATIVE
      (lhand w))) THEN
    ASM_SIMP_TAC[LIST_LENGTH_ELEMENTARY; INT_ARITH `~(p = &0) /\ &0 <= p
      ==> &0 <= p - &1`; INT_ARITH `&0 <= q ==> &0 <= q + &1`;
      INT_ARITH `(p - &1) - &1 = p - &2`; INT_ARITH `(q - &1) + &1 = q`;
      INT_ARITH `(p - &2) + &1 = p - &1`] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(SPECL [`p - &1`; `i:int`]
      (CONJUNCT1(CONJUNCT2 DERIVATIVE_ELEMENTARY_MONOTONE))) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[INT_SUB_ADD] THEN
    MP_TAC(SPEC `q:int` (CONJUNCT1 DERIVATIVE_ELEMENTARY_MONOTONE)) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[IDENTITY_COMPOSE_LIST_INIT] THEN
    ASM_SIMP_TAC[IDENTITY_COMPOSE_ELEMENTARY; INT_ARITH `&0 <= q
      ==> &0 <= q + &1`; INT_LE_REFL] THEN
    REWRITE_TAC[degeneracy_monotone; identity_monotone;
      INT_ARITH `(q + &1) + &1 = q + &2`] THEN
    REWRITE_TAC[GSYM identity_monotone; GSYM degeneracy_monotone] THEN
    ASM_SIMP_TAC[IDENTITY_COMPOSE_ELEMENTARY; INT_ARITH `&0 <= q
      ==> &0 <= q + &1`];
    ALL_TAC] THEN
  AP_TERM_TAC THEN
  SUBGOAL_THEN `&0 <= q` (fun th -> GEN_REWRITE_TAC LAND_CONV
    [MATCH_MP (SPECL [`&0`; `q:int`] FRAG_SUM_FIRST_SHIFT) th]) THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  BETA_TAC THEN
  SUBGOAL_THEN
   `!i. &0 <= i /\ i <= q
        ==> operator_then
              (frag_of (identity_monotone p,degeneracy_monotone q (&0)))
              (\p' q'. operator_derivative
                        (operator_then
                           (frag_of (identity_monotone (p - &1),
                                     face_monotone q i))
                           (\a b. shuffle_family (p - &1) (q - &1)))) =
            operator_then
              (frag_of (identity_monotone p,
                        compose_monotone (degeneracy_monotone q (&0))
                          (face_monotone (q + &1) (i + &1))))
              (\a b. operator_derivative
                       (shuffle_family (p - &1) (q - &1)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    W(fun (_,w) -> MP_TAC(PART_MATCH (lhand o rand)
      SHUFFLE_TERM_DERIVATIVE (lhand w))) THEN
    ASM_SIMP_TAC[LIST_LENGTH_ELEMENTARY; INT_SUB_ADD;
      INT_ARITH `&0 <= p ==> &0 <= (p - &1) + &1`] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(SPECL [`q:int`; `i:int`]
      (CONJUNCT1(CONJUNCT2 DERIVATIVE_ELEMENTARY_MONOTONE))) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(SPEC `p - &1` (CONJUNCT1
      DERIVATIVE_ELEMENTARY_MONOTONE)) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[INT_SUB_ADD; IDENTITY_COMPOSE_LIST_INIT];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= &0 /\ &0 <= q` MP_TAC THENL
   [ASM_ARITH_TAC; ASM_SIMP_TAC[]] THEN DISCH_THEN(K ALL_TAC) THEN
  ASM_SIMP_TAC[INT_ARITH `&0 + &1 = &1`; COSIMPLICIAL_IDENTITIES;
    SIGN_POWER_VALUES] THEN
  MATCH_MP_TAC(FRAG_MODULE
   `y = frag_neg (z:(int list#int list)frag)
    ==> frag_add (frag_cmul (&1) x) y = frag_sub x z`) THEN
  REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2(CONJUNCT2
    FRAG_SUM_LINEAR)))] THEN
  MATCH_MP_TAC FRAG_SUM_EQ THEN X_GEN_TAC `j:int` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN BETA_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j + &1`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPECL [`q:int`; `j + &1`]
    (CONJUNCT2(CONJUNCT2 COSIMPLICIAL_IDENTITIES))) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[SIGN_POWER_ADD; SIGN_POWER_VALUES] THEN
  CONV_TAC FRAG_MODULE);;

(* the part (sigma_0, 1) . E'_(p,q-1) of E_(p,q), then P *)
let SHUFFLE_SECOND_PART = prove
 (`!p q.
     &0 <= p /\ &0 <= q /\ &2 <= p + q /\
     (&1 <= q
      ==> operator_then (shuffle_family p (q - &1))
            (\a b. product_boundary_operator a) =
          operator_then (tensor_boundary_operator p (q - &1))
            shuffle_family)
     ==> operator_then
           (operator_then
              (frag_of (degeneracy_monotone p (&0),identity_monotone q))
              (\a b. operator_derivative (shuffle_family p (q - &1))))
           (\a b. product_boundary_operator a) =
         frag_sub
           (operator_then
              (frag_of (identity_monotone p,face_monotone q (&0)))
              (\a b. shuffle_family p (q - &1)))
           (frag_add
              (frag_sub
                 (operator_then
                    (frag_of (identity_monotone p,identity_monotone q))
                    (\a b. operator_derivative
                             (shuffle_family (p - &1) (q - &1))))
                 (iterate frag_add {i | &0 <= i /\ i <= p - &1}
                    (\i. frag_cmul (sign_power i)
                           (operator_then
                              (frag_of (compose_monotone
                                          (face_monotone p (i + &1))
                                          (degeneracy_monotone (p - &1)
                                             (&0)),
                                        identity_monotone q))
                              (\a b. operator_derivative
                                       (shuffle_family (p - &1)
                                          (q - &1)))))))
              (frag_cmul (sign_power p)
                 (iterate frag_add {j | &0 <= j /\ j <= q - &1}
                    (\j. frag_cmul (sign_power j)
                           (operator_then
                              (frag_of (degeneracy_monotone p (&0),
                                        face_monotone q (j + &1)))
                              (\a b. operator_derivative
                                       (shuffle_family p
                                         (q - &2))))))))`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `q = &0` THENL
   [ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SIMP_TAC[SHUFFLE_FAMILY_NEGATIVE; INT_ARITH `&0 - &1 < &0`;
      INT_ARITH `&0 - &2 < &0`; OPERATOR_CALCULUS_LINEAR;
      FRAG_SUM_EMPTY] THEN
    REWRITE_TAC[FRAG_MODULE `frag_cmul c (frag_0:A frag) = frag_0`;
      FRAG_SUM_ZERO] THEN
    CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  W(fun (_,w) -> MP_TAC(PART_MATCH (lhand o rand) OPERATOR_THEN_ASSOC
    (lhand w))) THEN
  REWRITE_TAC[PRODUCT_BOUNDARY_FITS_SHUFFLE] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`p + (q - &1)`; `p:int`; `q - &1`;
    `shuffle_family p (q - &1)`] (CONJUNCT1 DERIVATIVE_BOUNDARY)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[SHUFFLE_FAMILY_ANY_TYPE] THEN ASM_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[OPERATOR_SUB] THEN
  ASM_SIMP_TAC[TENSOR_THEN_SHUFFLE; INT_ARITH `~(q = &0) /\ &0 <= q
    ==> &0 <= q - &1`] THEN
  BINOP_TAC THENL
   [ASM_SIMP_TAC[SHUFFLE_TERM_SHIFT; INT_ARITH `&0 <= q
       ==> &0 <= (q - &1) + &1`; INT_ARITH `&0 <= p ==> &0 <= p + &1`]
    THEN REWRITE_TAC[INT_SUB_ADD] THEN
    ASM_SIMP_TAC[IDENTITY_COMPOSE_LIST_INIT; COSIMPLICIAL_IDENTITIES];
    ALL_TAC] THEN
  SIMP_TAC[OPERATOR_CALCULUS_LINEAR; OPERATOR_SUM; FINITE_INT_SEG] THEN
  REWRITE_TAC[INT_ARITH `(q - &1) - &1 = q - &2`] THEN
  BINOP_TAC THENL
   [ALL_TAC;
    AP_TERM_TAC THEN
    MATCH_MP_TAC FRAG_SUM_EQ THEN X_GEN_TAC `j:int` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN AP_TERM_TAC THEN
    W(fun (_,w) -> MP_TAC(PART_MATCH (lhand o rand)
      SHUFFLE_TERM_DERIVATIVE (lhand w))) THEN
    ASM_SIMP_TAC[LIST_LENGTH_ELEMENTARY; INT_ARITH `~(q = &0) /\ &0 <= q
      ==> &0 <= q - &1`; INT_ARITH `&0 <= p ==> &0 <= p + &1`;
      INT_ARITH `(q - &1) = (q - &2) + &1`] THEN
    REWRITE_TAC[INT_ARITH `(q - &2) + &1 = q - &1`] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(SPECL [`q - &1`; `j:int`]
      (CONJUNCT1(CONJUNCT2 DERIVATIVE_ELEMENTARY_MONOTONE))) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(SPEC `p:int` (CONJUNCT1 DERIVATIVE_ELEMENTARY_MONOTONE)) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[INT_SUB_ADD; IDENTITY_COMPOSE_LIST_INIT;
      IDENTITY_COMPOSE_ELEMENTARY]] THEN
  SUBGOAL_THEN
   `!i. &0 <= i /\ i <= p
        ==> operator_then
              (frag_of (degeneracy_monotone p (&0),identity_monotone q))
              (\p' q'. operator_derivative
                        (operator_then
                           (frag_of (face_monotone p i,
                                     identity_monotone (q - &1)))
                           (\a b. shuffle_family (p - &1) (q - &1)))) =
            operator_then
              (frag_of (compose_monotone (degeneracy_monotone p (&0))
                          (face_monotone (p + &1) (i + &1)),
                        identity_monotone q))
              (\a b. operator_derivative
                       (shuffle_family (p - &1) (q - &1)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    W(fun (_,w) -> MP_TAC(PART_MATCH (lhand o rand)
      SHUFFLE_TERM_DERIVATIVE (lhand w))) THEN
    ASM_SIMP_TAC[LIST_LENGTH_ELEMENTARY; INT_SUB_ADD;
      INT_ARITH `&0 <= q ==> &0 <= (q - &1) + &1`] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(SPECL [`p:int`; `i:int`]
      (CONJUNCT1(CONJUNCT2 DERIVATIVE_ELEMENTARY_MONOTONE))) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(SPEC `q - &1` (CONJUNCT1
      DERIVATIVE_ELEMENTARY_MONOTONE)) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[INT_SUB_ADD; IDENTITY_COMPOSE_LIST_INIT];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= p` (fun th -> GEN_REWRITE_TAC LAND_CONV
    [MATCH_MP (SPECL [`&0`; `p:int`] FRAG_SUM_FIRST_SHIFT) th]) THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  BETA_TAC THEN
  SUBGOAL_THEN `&0 <= &0 /\ &0 <= p` MP_TAC THENL
   [ASM_ARITH_TAC; ASM_SIMP_TAC[]] THEN DISCH_THEN(K ALL_TAC) THEN
  ASM_SIMP_TAC[INT_ARITH `&0 + &1 = &1`; COSIMPLICIAL_IDENTITIES;
    SIGN_POWER_VALUES] THEN
  MATCH_MP_TAC(FRAG_MODULE
   `y = frag_neg (z:(int list#int list)frag)
    ==> frag_add (frag_cmul (&1) x) y = frag_sub x z`) THEN
  REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2(CONJUNCT2
    FRAG_SUM_LINEAR)))] THEN
  MATCH_MP_TAC FRAG_SUM_EQ THEN X_GEN_TAC `i:int` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN BETA_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i + &1`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPECL [`p:int`; `i + &1`]
    (CONJUNCT2(CONJUNCT2 COSIMPLICIAL_IDENTITIES))) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[SIGN_POWER_ADD; SIGN_POWER_VALUES] THEN
  CONV_TAC FRAG_MODULE);;

(* a pair followed by E_(p,q), by the recursion of E *)
let SHUFFLE_PAIR_RECURSION = prove
 (`!a b p q.
     &0 <= p /\ &0 <= q /\ ~(p = &0 /\ q = &0)
     ==> operator_then (frag_of (a,b)) (\u v. shuffle_family p q) =
         frag_add
           (operator_then
              (frag_of (compose_monotone a (identity_monotone p),
                        compose_monotone b
                          (degeneracy_monotone q (&0))))
              (\u v. operator_derivative (shuffle_family (p - &1) q)))
           (frag_cmul (sign_power p)
              (operator_then
                 (frag_of (compose_monotone a
                   (degeneracy_monotone p (&0)),
                           compose_monotone b (identity_monotone q)))
                 (\u v. operator_derivative
                          (shuffle_family p (q - &1)))))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[SHUFFLE_FAMILY_RECURSION] THEN
  REWRITE_TAC[OPERATOR_CALCULUS_LINEAR] THEN BINOP_TAC THENL
   [ALL_TAC; AP_TERM_TAC] THEN
  MATCH_MP_TAC OPERATOR_THEN_PAIR_ASSOC THEN
  REWRITE_TAC[LEFT_EXISTS_AND_THM] THEN
  ASM_SIMP_TAC[LIST_LENGTH_ELEMENTARY; INT_ARITH `&0 <= p
    ==> &0 <= p + &1`;
    INT_ARITH `&0 <= p ==> &0 <= p + &2`;
    INT_ARITH `(p + &1) - &1 = p`;
      INT_ARITH `(p + &2) - &1 = p + &1`] THEN
  MATCH_MP_TAC(MESON[] `(?k:int. P k k) ==> ?k1 k2. P k1 k2`) THEN
  EXISTS_TAC `p + q:int` THEN
  W(fun (_,w) -> MP_TAC(MATCH_MP OPERATOR_TYPE_DERIVATIVE
    (ISPECL [rand(rator(rand(rand w))); rand(rand(rand w))]
      SHUFFLE_FAMILY_ANY_TYPE))) THEN
  REWRITE_TAC[INT_SUB_ADD; INT_ARITH `(p - &1 + q) + &1 = p + q`;
    INT_ARITH `(p + q - &1) + &1 = p + q`]);;

(* E_(0,0), E_(1,0) and E_(0,1) *)
let SHUFFLE_FAMILY_LOW = prove
 (`shuffle_family (&0) (&0) =
   frag_of (identity_monotone (&0),identity_monotone (&0)) /\
   shuffle_family (&1) (&0) =
   frag_of (identity_monotone (&1),degeneracy_monotone (&0) (&0)) /\
   shuffle_family (&0) (&1) =
   frag_of (degeneracy_monotone (&0) (&0),identity_monotone (&1))`,
  SUBGOAL_THEN `shuffle_family (&0) (&0) =
    frag_of (identity_monotone (&0),identity_monotone (&0))` ASSUME_TAC
  THENL
   [REWRITE_TAC[shuffle_family] THEN
    SIMP_TAC[SHUFFLE_OPERATOR_ZERO; INT_LE_REFL] THEN
    AP_TERM_TAC THEN REWRITE_TAC[PAIR_EQ; identity_monotone] THEN
    MATCH_MP_TAC LIST_INIT_EQ_GEN THEN REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`&1`; `&0`] SHUFFLE_FAMILY_RECURSION) THEN
    CONV_TAC INT_REDUCE_CONV THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[SHUFFLE_FAMILY_NEGATIVE; INT_ARITH `-- &1 < &0`;
      OPERATOR_CALCULUS_LINEAR; OPERATOR_DERIVATIVE_OF] THEN
    SIMP_TAC[DERIVATIVE_ELEMENTARY_MONOTONE; INT_LE_REFL] THEN
    REWRITE_TAC[OPERATOR_THEN_PAIR_PAIR; INT_ADD_LID;
      IDENTITY_COMPOSE_LIST_INIT] THEN
    MP_TAC(SPECL [`&0`; `&0`]
      (CONJUNCT2(CONJUNCT2 IDENTITY_COMPOSE_ELEMENTARY))) THEN
    REWRITE_TAC[INT_ADD_LID] THEN DISCH_THEN SUBST1_TAC THEN
    CONV_TAC FRAG_MODULE;
    REWRITE_TAC[shuffle_family] THEN
    SIMP_TAC[SHUFFLE_OPERATOR_ZERO; INT_POS] THEN
    AP_TERM_TAC THEN REWRITE_TAC[PAIR_EQ; degeneracy_monotone] THEN
    MATCH_MP_TAC LIST_INIT_EQ_GEN THEN CONV_TAC INT_REDUCE_CONV THEN
    REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_ARITH_TAC]);;

(* Theorem "Chain maps" (b) for p + q <= 1 *)
let SHUFFLE_CHAIN_MAP_LOW = prove
 (`!p q. (p = &0 /\ q = &0) \/ (p = &1 /\ q = &0) \/ (p = &0 /\ q = &1)
         ==> operator_then (shuffle_family p q)
               (\a b. product_boundary_operator a) =
             operator_then (tensor_boundary_operator p q)
               shuffle_family`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `product_boundary_operator (&0) = frag_0`
    ASSUME_TAC THENL
   [REWRITE_TAC[product_boundary_operator] THEN
     CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN
    (CONJUNCTS_THEN SUBST1_TAC)) THEN
  SIMP_TAC[TENSOR_THEN_SHUFFLE; INT_LE_REFL; INT_POS] THEN
  REWRITE_TAC[SHUFFLE_FAMILY_LOW] THEN
  ONCE_REWRITE_TAC[OPERATOR_THEN_PAIR_MEMBER] THEN
  SIMP_TAC[LIST_LENGTH_ELEMENTARY; INT_POS; INT_LE_REFL;
    INT_ARITH `&0 <= &0 + &1 /\ &0 <= &1 + &1 /\ &0 <= &0 + &2`] THEN
  CONV_TAC INT_REDUCE_CONV THEN
  REWRITE_TAC[SHUFFLE_FAMILY_LOW] THEN
  ASM_REWRITE_TAC[] THEN
  SIMP_TAC[SHUFFLE_FAMILY_NEGATIVE; INT_ARITH `-- &1 < &0`;
    OPERATOR_CALCULUS_LINEAR; FRAG_SUM_ZERO;
    FRAG_MODULE `frag_cmul c (frag_0:A frag) = frag_0`] THEN
  SIMP_TAC[PRODUCT_BOUNDARY_SUM; INT_LE_REFL] THEN
  SIMP_TAC[OPERATOR_SUM; FINITE_INT_SEG; OPERATOR_CALCULUS_LINEAR;
    OPERATOR_THEN_PAIR_PAIR; SIGN_POWER_VALUES] THEN
  REWRITE_TAC[FRAG_MODULE `frag_add (frag_0:A frag) x = x`;
    FRAG_MODULE `frag_add x (frag_0:A frag) = x`;
    FRAG_MODULE `frag_cmul (&1) (x:A frag) = x`] THEN
  MATCH_MP_TAC FRAG_SUM_EQ THEN X_GEN_TAC `i:int` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN AP_TERM_TAC THEN
  AP_TERM_TAC THEN
  REWRITE_TAC[IDENTITY_COMPOSE_LIST_INIT; PAIR_EQ;
    REWRITE_RULE[INT_SUB_REFL]
      (SPEC `&1` (CONJUNCT1 IDENTITY_COMPOSE_ELEMENTARY))] THEN
  (SUBGOAL_THEN `i = &0 \/ i = &1` MP_TAC THENL
    [ASM_ARITH_TAC; STRIP_TAC]) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `&0` (CONJUNCT1(CONJUNCT2 COSIMPLICIAL_IDENTITIES))) THEN
  REWRITE_TAC[INT_LE_REFL; INT_ADD_LID] THEN SIMP_TAC[]);;

(* Theorem "Chain maps" (b) *)
let SHUFFLE_CHAIN_MAP = prove
 (`!p q. &0 <= p /\ &0 <= q
         ==> operator_then (shuffle_family p q)
               (\a b. product_boundary_operator a) =
             operator_then (tensor_boundary_operator p q)
               shuffle_family`,
  SUBGOAL_THEN
   `!N p q. &0 <= p /\ &0 <= q /\ p + q = &N
            ==> operator_then (shuffle_family p q)
                  (\a b. product_boundary_operator a) =
                operator_then (tensor_boundary_operator p q)
                  shuffle_family`
   (fun th -> REPEAT STRIP_TAC THEN MATCH_MP_TAC th THEN
              EXISTS_TAC `num_of_int (p + q)` THEN
              ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_LE_ADD]) THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `N:num` THEN DISCH_TAC THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!p' q'. &0 <= p' /\ &0 <= q' /\ p' + q' < p + q
            ==> operator_then (shuffle_family p' q')
                  (\a b. product_boundary_operator a) =
                operator_then (tensor_boundary_operator p' q')
                  shuffle_family`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `num_of_int (p' + q')`) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN
      ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_LE_ADD] THEN
      UNDISCH_TAC `p + q = &N` THEN
      UNDISCH_TAC `p' + q' < p + q` THEN INT_ARITH_TAC;
      DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_LE_ADD]];
    ALL_TAC] THEN
  ASM_CASES_TAC `p + q < &2` THENL
   [MATCH_MP_TAC SHUFFLE_CHAIN_MAP_LOW THEN ASM_ARITH_TAC; ALL_TAC] THEN
  (* the left side, by the recursion and the two parts *)
  MP_TAC(SPECL [`p:int`; `q:int`] SHUFFLE_FAMILY_RECURSION) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[OPERATOR_CALCULUS_LINEAR] THEN
  MP_TAC(SPECL [`p:int`; `q:int`] SHUFFLE_FIRST_PART) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY ASM_ARITH_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPECL [`p:int`; `q:int`] SHUFFLE_SECOND_PART) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY ASM_ARITH_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  (* the right side: the terms i = 0 and j = 0, and the rest by the
     recursion of E *)
  ASM_SIMP_TAC[TENSOR_THEN_SHUFFLE] THEN
  SUBGOAL_THEN `&0 <= p` (fun th -> GEN_REWRITE_TAC
    (RAND_CONV o LAND_CONV)
    [MATCH_MP (SPECL [`&0`; `p:int`] FRAG_SUM_FIRST_SHIFT) th]) THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= q` (fun th -> GEN_REWRITE_TAC
    (RAND_CONV o RAND_CONV o RAND_CONV)
    [MATCH_MP (SPECL [`&0`; `q:int`] FRAG_SUM_FIRST_SHIFT) th]) THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  BETA_TAC THEN REWRITE_TAC[INT_ADD_LID] THEN
  SUBGOAL_THEN
   `iterate frag_add {i | &0 <= i /\ i <= p - &1}
      (\i. frag_cmul (sign_power (i + &1))
             (operator_then
                (frag_of (face_monotone p (i + &1),identity_monotone q))
                (\a b. shuffle_family (p - &1) q))) =
    frag_neg
      (frag_add
         (iterate frag_add {i | &0 <= i /\ i <= p - &1}
            (\i. frag_cmul (sign_power i)
                   (operator_then
                      (frag_of (face_monotone p (i + &1),
                                degeneracy_monotone q (&0)))
                      (\a b. operator_derivative
                               (shuffle_family (p - &2) q)))))
         (frag_cmul (sign_power (p - &1))
            (iterate frag_add {i | &0 <= i /\ i <= p - &1}
               (\i. frag_cmul (sign_power i)
                      (operator_then
                         (frag_of (compose_monotone
                                     (face_monotone p (i + &1))
                                     (degeneracy_monotone
                                       (p - &1) (&0)),
                                   identity_monotone q))
                         (\a b. operator_derivative
                                  (shuffle_family (p - &1)
                                     (q - &1))))))))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 FRAG_SUM_LINEAR)))]
    THEN SIMP_TAC[GSYM(CONJUNCT1 FRAG_SUM_LINEAR); FINITE_INT_SEG] THEN
    REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2(CONJUNCT2 FRAG_SUM_LINEAR)))]
    THEN
    MATCH_MP_TAC FRAG_SUM_EQ THEN X_GEN_TAC `i:int` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN BETA_TAC THEN
    MP_TAC(SPECL [`face_monotone p (i + &1)`; `identity_monotone q`;
      `p - &1`; `q:int`] SHUFFLE_PAIR_RECURSION) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[IDENTITY_COMPOSE_ELEMENTARY;
      IDENTITY_COMPOSE_LIST_INIT;
      INT_LE_REFL; INT_ARITH `(p - &1) - &1 = p - &2`] THEN
    REWRITE_TAC[SIGN_POWER_ADD; SIGN_POWER_VALUES] THEN
    CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `iterate frag_add {j | &0 <= j /\ j <= q - &1}
      (\j. frag_cmul (sign_power (j + &1))
             (operator_then
                (frag_of (identity_monotone p,face_monotone q (j + &1)))
                (\a b. shuffle_family p (q - &1)))) =
    frag_neg
      (frag_add
         (iterate frag_add {j | &0 <= j /\ j <= q - &1}
            (\j. frag_cmul (sign_power j)
                   (operator_then
                      (frag_of (identity_monotone p,
                                compose_monotone (face_monotone
                                  q (j + &1))
                                  (degeneracy_monotone (q - &1) (&0))))
                      (\a b. operator_derivative
                               (shuffle_family (p - &1) (q - &1))))))
         (frag_cmul (sign_power p)
            (iterate frag_add {j | &0 <= j /\ j <= q - &1}
               (\j. frag_cmul (sign_power j)
                      (operator_then
                         (frag_of (degeneracy_monotone p (&0),
                                   face_monotone q (j + &1)))
                         (\a b. operator_derivative
                                  (shuffle_family p (q - &2))))))))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 FRAG_SUM_LINEAR)))]
    THEN SIMP_TAC[GSYM(CONJUNCT1 FRAG_SUM_LINEAR); FINITE_INT_SEG] THEN
    REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2(CONJUNCT2 FRAG_SUM_LINEAR)))]
    THEN
    MATCH_MP_TAC FRAG_SUM_EQ THEN X_GEN_TAC `j:int` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN BETA_TAC THEN
    MP_TAC(SPECL [`identity_monotone p`; `face_monotone q (j + &1)`;
      `p:int`; `q - &1`] SHUFFLE_PAIR_RECURSION) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[IDENTITY_COMPOSE_ELEMENTARY;
      IDENTITY_COMPOSE_LIST_INIT;
      INT_LE_REFL; INT_ARITH `(q - &1) - &1 = q - &2`] THEN
    REWRITE_TAC[SIGN_POWER_ADD; SIGN_POWER_VALUES] THEN
    CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  REWRITE_TAC[CONJUNCT2 SIGN_POWER_ADD; SIGN_POWER_VALUES] THEN
  FRAG_SUM_MODULE_TAC);;

(* P fits E_(a,b) *)
let SHUFFLE_FITS_PRODUCT_BOUNDARY = prove
 (`!a b. operator_fits (shuffle_family a b)
           (\p q. product_boundary_operator p)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC FAMILY_FITS_DIAGONAL THEN
  EXISTS_TAC `\a:int. a - &1` THEN
  REWRITE_TAC[PRODUCT_BOUNDARY_TYPE] THEN
  MP_TAC(SPECL [`a:int`; `b:int`] SHUFFLE_FAMILY_ANY_TYPE) THEN
  REWRITE_TAC[operator_type] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Theorem "Chain maps".                                                     *)
(* ------------------------------------------------------------------------- *)

let CHAIN_MAP_OPERATORS = prove
 (`(!n. &0 <= n
        ==> operator_then (aw_operator n) tensor_boundary_operator =
            operator_then (product_boundary_operator n)
              (\p q. aw_operator p)) /\
   (!p q. &0 <= p /\ &0 <= q
          ==> operator_then (shuffle_family p q)
                (\a b. product_boundary_operator a) =
              operator_then (tensor_boundary_operator p q)
                shuffle_family) /\
   (!n. &0 <= n
        ==> operator_then (gf_operator n)
              (\p q. product_boundary_operator p) =
            operator_then (product_boundary_operator n)
              (\p q. gf_operator p))`,
  REWRITE_TAC[CHAIN_MAP_AW; SHUFFLE_CHAIN_MAP] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[gf_operator] THEN
  (* (c) G_n . P = AW_n . (E . P) = AW_n . (T . E) *)
  MP_TAC(ISPECL [`aw_operator n`; `shuffle_family`;
    `\p q:int. product_boundary_operator p`] OPERATOR_THEN_ASSOC) THEN
  REWRITE_TAC[SHUFFLE_FITS_PRODUCT_BOUNDARY] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `operator_then (aw_operator n)
                (\p q. operator_then (tensor_boundary_operator p q)
                         shuffle_family)` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[AW_OPERATOR_SUM; OPERATOR_SUM; FINITE_INT_SEG] THEN
    MATCH_MP_TAC FRAG_SUM_EQ THEN X_GEN_TAC `r:int` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    ONCE_REWRITE_TAC[OPERATOR_THEN_PAIR_MEMBER] THEN BETA_TAC THEN
    AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN REPEAT GEN_TAC THEN
    MATCH_MP_TAC SHUFFLE_CHAIN_MAP THEN
    ASM_SIMP_TAC[LIST_LENGTH_ELEMENTARY; LIST_LENGTH_LIST_INIT;
      INT_ARITH `&0 <= r ==> &0 <= r + &1`;
      INT_ARITH `r <= n ==> &0 <= (n - r) + &1`] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  (* = (AW_n . T) . E = (P_n . AW) . E = P_n . G *)
  MP_TAC(ISPECL [`aw_operator n`; `tensor_boundary_operator`;
    `shuffle_family`] OPERATOR_THEN_ASSOC) THEN
  REWRITE_TAC[REWRITE_RULE[iterated_family_derivative]
    (SPEC `0` SHUFFLE_FAMILY_FITS)] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[CHAIN_MAP_AW] THEN
  MATCH_MP_TAC OPERATOR_THEN_ASSOC THEN
  REWRITE_TAC[REWRITE_RULE[iterated_family_derivative]
    (SPEC `0` SHUFFLE_FAMILY_FITS)]);;

(* P_n followed by a family: the member at (n - 1, n - 1) *)
let PRODUCT_BOUNDARY_THEN_MEMBER = prove
 (`!n phi. operator_then (product_boundary_operator n) phi =
           operator_then (product_boundary_operator n)
             (\p q. phi (n - &1) (n - &1))`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `&1 <= n` THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[product_boundary_operator; GSYM INT_NOT_LE;
      OPERATOR_CALCULUS_LINEAR]] THEN
  ASM_SIMP_TAC[PRODUCT_BOUNDARY_SUM; OPERATOR_SUM; FINITE_INT_SEG] THEN
  MATCH_MP_TAC FRAG_SUM_EQ THEN X_GEN_TAC `i:int` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  REWRITE_TAC[OPERATOR_CALCULUS_LINEAR] THEN AP_TERM_TAC THEN
  ONCE_REWRITE_TAC[OPERATOR_THEN_PAIR_MEMBER] THEN
  ASM_SIMP_TAC[LIST_LENGTH_ELEMENTARY; INT_ARITH `&1 <= n
    ==> &0 <= n`]);;

(* the type of G_n *)
let GF_OPERATOR_TYPE = prove
 (`!n. &0 <= n ==> operator_type n n n n (gf_operator n)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[gf_operator; AW_OPERATOR_SUM; OPERATOR_SUM;
    FINITE_INT_SEG]
  THEN MATCH_MP_TAC OPERATOR_TYPE_SUM THEN X_GEN_TAC `r:int` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  MATCH_MP_TAC OPERATOR_TYPE_THEN THEN
  MAP_EVERY EXISTS_TAC [`r:int`; `n - r:int`] THEN CONJ_TAC THENL
   [MATCH_MP_TAC OPERATOR_TYPE_PAIR THEN
    ASM_SIMP_TAC[identity_monotone; MONOTONE_LIST_INIT;
      LIST_LENGTH_LIST_INIT; INT_ARITH `&0 <= r ==> &0 <= r + &1`;
      INT_ARITH `r <= n ==> &0 <= (n - r) + &1`;
      INT_ARITH `r <= n ==> &0 <= n - r:int`] THEN
    REPEAT STRIP_TAC THEN ASM_ARITH_TAC;
    MP_TAC(SPECL [`r:int`; `n - r:int`] SHUFFLE_FAMILY_ANY_TYPE) THEN
    REWRITE_TAC[INT_ARITH `r + n - r:int = n`]]);;

(* the type of h_n *)
let SHIH_RECURSION_TYPE = prove
 (`!n. operator_type (n + &1) (n + &1) n n (shih_recursion n)`,
  SUBGOAL_THEN
   `!N n. n < &N
          ==> operator_type (n + &1) (n + &1) n n (shih_recursion n)`
   (fun th -> GEN_TAC THEN MATCH_MP_TAC th THEN
              EXISTS_TAC `num_of_int (abs n + &1)` THEN
              SIMP_TAC[INT_OF_NUM_OF_INT;
                INT_ARITH `&0 <= abs n + &1`] THEN INT_ARITH_TAC) THEN
  INDUCT_TAC THENL
   [REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[shih_recursion] THEN
    ASM_SIMP_TAC[INT_ARITH `n < &0 ==> n <= &0`; OPERATOR_TYPE_0];
    ALL_TAC] THEN
  X_GEN_TAC `n:int` THEN REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN
  DISCH_TAC THEN ONCE_REWRITE_TAC[shih_recursion] THEN
  COND_CASES_TAC THEN REWRITE_TAC[OPERATOR_TYPE_0] THEN
  MATCH_MP_TAC OPERATOR_TYPE_NEG THEN
    MATCH_MP_TAC OPERATOR_TYPE_ADD THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `n - &1`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP OPERATOR_TYPE_DERIVATIVE) THEN
    REWRITE_TAC[INT_SUB_ADD];
    ALL_TAC] THEN
  MATCH_MP_TAC OPERATOR_TYPE_THEN THEN
  MAP_EVERY EXISTS_TAC [`n + &1`; `n + &1`] THEN CONJ_TAC THENL
   [MATCH_MP_TAC OPERATOR_TYPE_PAIR THEN
    MP_TAC(SPECL [`n:int`; `&0`]
      (CONJUNCT2(CONJUNCT2 ELEMENTARY_MONOTONE_LISTS))) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[]] THEN
    DISCH_THEN(K ALL_TAC) THEN INT_ARITH_TAC;
    REWRITE_TAC[] THEN MATCH_MP_TAC OPERATOR_TYPE_DERIVATIVE THEN
    MATCH_MP_TAC GF_OPERATOR_TYPE THEN ASM_ARITH_TAC]);;

(* G_0 is the identity pair *)
let GF_OPERATOR_ZERO = prove
 (`gf_operator (&0) =
   frag_of (identity_monotone (&0),identity_monotone (&0))`,
  SIMP_TAC[gf_operator; AW_OPERATOR_SUM; INT_LE_REFL; FRAG_SUM_FIRST]
  THEN SIMP_TAC[FRAG_SUM_EMPTY; INT_ARITH `&0 < &0 + &1`] THEN
  REWRITE_TAC[INT_SUB_REFL; INT_ADD_LID] THEN
  SUBGOAL_THEN `list_init (&1) (\k:int. k) = identity_monotone (&0)`
  SUBST1_TAC THENL
   [REWRITE_TAC[identity_monotone; INT_ADD_LID]; ALL_TAC] THEN
  REWRITE_TAC[
    FRAG_MODULE `frag_add x (frag_0:A frag) = x`] THEN
  ONCE_REWRITE_TAC[OPERATOR_THEN_PAIR_MEMBER] THEN
  SIMP_TAC[LIST_LENGTH_ELEMENTARY; INT_ARITH `&0 <= &0 + &1`] THEN
  REWRITE_TAC[INT_ARITH `(x + &1) - &1 = x`;
    CONJUNCT1 SHUFFLE_FAMILY_LOW;
    OPERATOR_THEN_PAIR_PAIR; IDENTITY_COMPOSE_LIST_INIT]);;

(* the type of G'_n *)
let GF_DERIVATIVE_TYPE = prove
 (`!n. &1 <= n
       ==> operator_type n n n n (operator_derivative (gf_operator
         (n - &1)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `n - &1` GF_OPERATOR_TYPE) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP OPERATOR_TYPE_DERIVATIVE) THEN
  REWRITE_TAC[INT_SUB_ADD]);;

(* P_n followed by a constant family: the term i = 0 and the rest *)
let PRODUCT_BOUNDARY_PEEL = prove
 (`!n x. &1 <= n
         ==> operator_then (product_boundary_operator n) (\p q. x) =
             frag_add
               (operator_then
                  (frag_of (face_monotone n (&0),face_monotone n (&0)))
                  (\p q. x))
               (iterate frag_add {i | &0 <= i /\ i <= n - &1}
                  (\i. frag_cmul (sign_power (i + &1))
                         (operator_then
                            (frag_of (face_monotone n (i + &1),
                                      face_monotone n (i + &1)))
                            (\p q. x))))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[PRODUCT_BOUNDARY_SUM; OPERATOR_SUM; FINITE_INT_SEG] THEN
  SUBGOAL_THEN `&0 <= n` (fun th -> GEN_REWRITE_TAC LAND_CONV
    [MATCH_MP (SPECL [`&0`; `n:int`] FRAG_SUM_FIRST_SHIFT) th]) THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[OPERATOR_CALCULUS_LINEAR; SIGN_POWER_VALUES] THEN
  REWRITE_TAC[FRAG_MODULE `frag_cmul (&1) (x:A frag) = x`]);;

(* S_n . (G_n . P)' = G'_(n-1) + (P_n - (delta^0, delta^0)) . S_(n-1)
   . G'_(n-1) *)
let SHIH_SG_STEP = prove
 (`!n. &1 <= n
       ==> operator_then
             (frag_of (degeneracy_monotone n (&0),
                       degeneracy_monotone n (&0)))
             (\p q. operator_derivative
                      (operator_then (gf_operator n)
                         (\p q. product_boundary_operator p))) =
           frag_add (operator_derivative (gf_operator (n - &1)))
             (frag_sub
                (operator_then (product_boundary_operator n)
                   (\p q. operator_then
                            (frag_of (degeneracy_monotone (n - &1) (&0),
                                      degeneracy_monotone
                                        (n - &1) (&0)))
                            (\p q. operator_derivative
                                     (gf_operator (n - &1)))))
                (operator_then
                   (frag_of (face_monotone n (&0),face_monotone n (&0)))
                   (\p q. operator_then
                            (frag_of (degeneracy_monotone (n - &1) (&0),
                                      degeneracy_monotone
                                        (n - &1) (&0)))
                            (\p q. operator_derivative
                                     (gf_operator (n - &1))))))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[CHAIN_MAP_OPERATORS; INT_ARITH `&1 <= n
    ==> &0 <= n`] THEN
  ONCE_REWRITE_TAC[PRODUCT_BOUNDARY_THEN_MEMBER] THEN
  ASM_SIMP_TAC[PRODUCT_BOUNDARY_PEEL] THEN
  SIMP_TAC[OPERATOR_SUM; FINITE_INT_SEG; OPERATOR_CALCULUS_LINEAR] THEN
  SUBGOAL_THEN
   `!i. &0 <= i /\ i <= n
        ==> operator_then
              (frag_of (degeneracy_monotone n (&0),
                        degeneracy_monotone n (&0)))
              (\p q. operator_derivative
                       (operator_then
                          (frag_of (face_monotone n i,
                            face_monotone n i))
                          (\p q. gf_operator (n - &1)))) =
            operator_then
              (frag_of (compose_monotone (degeneracy_monotone n (&0))
                          (face_monotone (n + &1) (i + &1)),
                        compose_monotone (degeneracy_monotone n (&0))
                          (face_monotone (n + &1) (i + &1))))
              (\p q. operator_derivative (gf_operator (n - &1)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`face_monotone n i`; `face_monotone n i`;
      `n - &1`; `n - &1`; `gf_operator (n - &1)`]
      OPERATOR_DERIVATIVE_PAIR) THEN
    ASM_SIMP_TAC[LIST_LENGTH_ELEMENTARY; INT_ARITH `&1 <= n
      ==> &0 <= n`;
      GF_OPERATOR_TYPE; INT_ARITH `&1 <= n ==> &0 <= n - &1`] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(SPECL [`n:int`; `i:int`]
      (CONJUNCT1(CONJUNCT2 DERIVATIVE_ELEMENTARY_MONOTONE))) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC OPERATOR_THEN_PAIR_ASSOC THEN
    MAP_EVERY EXISTS_TAC [`n:int`; `n:int`] THEN
    ASM_SIMP_TAC[GF_DERIVATIVE_TYPE;
      LIST_LENGTH_ELEMENTARY; INT_ARITH `&1 <= n ==> &0 <= n + &1`;
      INT_ARITH `(n + &1) - &1 = n`];
    ALL_TAC] THEN
  ASM_SIMP_TAC[INT_LE_REFL; INT_ARITH `&1 <= n ==> &0 <= n`;
    INT_ARITH `&0 + &1 = &1`; COSIMPLICIAL_IDENTITIES;
    SIGN_POWER_VALUES] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GF_DERIVATIVE_TYPE) THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP OPERATOR_THEN_IDENTITY th]) THEN
  MATCH_MP_TAC(FRAG_MODULE
   `y = z ==> frag_add x y =
              frag_add x (frag_sub (frag_add w (z:(int list#int
                list)frag))
                                   w)`) THEN
  MATCH_MP_TAC FRAG_SUM_EQ THEN X_GEN_TAC `i:int` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN BETA_TAC THEN
  AP_TERM_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i + &1`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPECL [`n:int`; `i + &1`]
    (CONJUNCT2(CONJUNCT2 COSIMPLICIAL_IDENTITIES))) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC OPERATOR_THEN_PAIR_ASSOC THEN
  MAP_EVERY EXISTS_TAC [`n:int`; `n:int`] THEN
  ASM_SIMP_TAC[LIST_LENGTH_ELEMENTARY; GF_DERIVATIVE_TYPE;
    INT_ARITH `&1 <= n ==> &0 <= n - &1`;
    INT_ARITH `&1 <= n ==> &0 <= (n - &1) + &2`;
    INT_ARITH `((n - &1) + &2) - &1 = n`]);;

(* P fits G'_n *)
let GF_DERIVATIVE_FITS = prove
 (`!n. &0 <= n
       ==> operator_fits (operator_derivative (gf_operator n))
             (\p q. product_boundary_operator p)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_FITS_DIAGONAL THEN
  EXISTS_TAC `\a:int. a - &1` THEN
  REWRITE_TAC[PRODUCT_BOUNDARY_TYPE] THEN
  MP_TAC(SPEC `n + &1` GF_DERIVATIVE_TYPE) THEN
  ASM_SIMP_TAC[INT_ARITH `&0 <= n ==> &1 <= n + &1`;
    INT_ARITH `(n + &1) - &1 = n`] THEN
  REWRITE_TAC[operator_type] THEN MESON_TAC[]);;

(* S_n . Delta_0 G_n = G_n *)
let SHIH_SHIFT_CANCEL = prove
 (`!n. &0 <= n
       ==> operator_then
             (frag_of (degeneracy_monotone n (&0),
                       degeneracy_monotone n (&0)))
             (\p q. operator_shift (gf_operator n)) =
           gf_operator n`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GF_OPERATOR_TYPE) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP
    OPERATOR_SHIFT_THEN th]) THEN
  MP_TAC(ISPECL [`degeneracy_monotone n (&0)`;
    `degeneracy_monotone n (&0)`;
    `face_monotone (n + &1) (&0)`; `face_monotone (n + &1) (&0)`;
    `n:int`; `n:int`; `gf_operator n`] OPERATOR_THEN_PAIR_ASSOC) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[LIST_LENGTH_ELEMENTARY; INT_ARITH `&0 <= n
     ==> &0 <= n + &1`;
      INT_ARITH `(n + &1) - &1 = n`];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[COSIMPLICIAL_IDENTITIES] THEN
  MATCH_MP_TAC OPERATOR_THEN_IDENTITY THEN
  MAP_EVERY EXISTS_TAC [`n:int`; `n:int`] THEN ASM_REWRITE_TAC[]);;

(* the step of Theorem "The homotopy", with r_(n-1) *)
let SHIH_HOMOTOPY_STEP = prove
 (`!n. &1 <= n
       ==> frag_add
             (operator_then (shih_recursion n)
                (\p q. product_boundary_operator p))
             (operator_then (product_boundary_operator n)
                (\p q. shih_recursion p)) =
           frag_add
             (frag_add
                (frag_sub
                   (operator_derivative
                      (frag_add
                         (operator_then (shih_recursion (n - &1))
                            (\p q. product_boundary_operator p))
                         (operator_then
                           (product_boundary_operator (n - &1))
                            (\p q. shih_recursion p))))
                   (gf_operator n))
                (operator_derivative (gf_operator (n - &1))))
             (operator_then
                (frag_sub (product_boundary_operator n)
                   (frag_of (face_monotone n (&0),
                     face_monotone n (&0))))
                (\p q. frag_add
                         (frag_add (shih_recursion (n - &1))
                            (operator_derivative (shih_recursion
                              (n - &2))))
                         (operator_then
                            (frag_of (degeneracy_monotone (n - &1) (&0),
                                      degeneracy_monotone
                                        (n - &1) (&0)))
                            (\p q. operator_derivative
                                     (gf_operator (n - &1))))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(n <= &0) /\ &0 <= n /\ &0 <= n - &1` STRIP_ASSUME_TAC
  THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  (* h_n . P, by the recursion and Lemma "Derivatives and boundaries" *)
  SUBGOAL_THEN
   `operator_then (shih_recursion n) (\p q.
     product_boundary_operator p) =
    frag_neg
      (frag_add
         (frag_sub
            (operator_then
               (frag_of (face_monotone n (&0),face_monotone n (&0)))
               (\p q. shih_recursion (n - &1)))
            (operator_derivative
               (operator_then (shih_recursion (n - &1))
                  (\p q. product_boundary_operator p))))
         (frag_sub (gf_operator n)
            (frag_add (operator_derivative (gf_operator (n - &1)))
               (frag_sub
                  (operator_then (product_boundary_operator n)
                     (\p q. operator_then
                              (frag_of (degeneracy_monotone
                                (n - &1) (&0),
                                        degeneracy_monotone
                                          (n - &1) (&0)))
                              (\p q. operator_derivative
                                       (gf_operator (n - &1)))))
                  (operator_then
                     (frag_of (face_monotone n (&0),
                       face_monotone n (&0)))
                     (\p q. operator_then
                              (frag_of (degeneracy_monotone
                                (n - &1) (&0),
                                        degeneracy_monotone
                                          (n - &1) (&0)))
                              (\p q. operator_derivative
                                       (gf_operator (n - &1)))))))))`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [shih_recursion] THEN
    ASM_REWRITE_TAC[OPERATOR_CALCULUS_LINEAR] THEN
    AP_TERM_TAC THEN BINOP_TAC THENL
     [MP_TAC(SPECL [`n:int`; `n - &1`; `n - &1`;
        `shih_recursion (n - &1)`] (CONJUNCT1 DERIVATIVE_BOUNDARY)) THEN
      MP_TAC(SPEC `n - &1` SHIH_RECURSION_TYPE) THEN
      REWRITE_TAC[INT_SUB_ADD] THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP
        OPERATOR_SHIFT_THEN th])
      THEN REWRITE_TAC[INT_SUB_ADD];
      ALL_TAC] THEN
    W(fun (_,w) -> MP_TAC(PART_MATCH (lhand o rand) OPERATOR_THEN_ASSOC
      (lhand w))) THEN
    ASM_SIMP_TAC[GF_DERIVATIVE_FITS] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(SPECL [`n:int`; `n:int`; `n:int`; `gf_operator n`]
      (CONJUNCT1 DERIVATIVE_BOUNDARY)) THEN
    ASM_SIMP_TAC[GF_OPERATOR_TYPE] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[OPERATOR_SUB; SHIH_SHIFT_CANCEL; SHIH_SG_STEP];
    ALL_TAC] THEN
  (* P_n . h'_(n-2) by Lemma "Derivatives and boundaries" *)
  SUBGOAL_THEN
   `operator_then (product_boundary_operator n)
      (\p q. operator_derivative (shih_recursion (n - &2))) =
    frag_sub
      (operator_then (frag_of (face_monotone n (&0),
        face_monotone n (&0)))
         (\p q. operator_derivative (shih_recursion (n - &2))))
      (operator_derivative
         (operator_then (product_boundary_operator (n - &1))
            (\p q. shih_recursion (n - &2))))`
  ASSUME_TAC THENL
   [ASM_CASES_TAC `n = &1` THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV THEN
      ONCE_REWRITE_TAC[shih_recursion] THEN
        CONV_TAC INT_REDUCE_CONV THEN
      REWRITE_TAC[OPERATOR_CALCULUS_LINEAR] THEN CONV_TAC FRAG_MODULE;
      ALL_TAC] THEN
    MP_TAC(SPECL [`n - &1`; `shih_recursion (n - &2)`]
      (CONJUNCT2 DERIVATIVE_BOUNDARY)) THEN
    REWRITE_TAC[INT_SUB_ADD] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPEC `n - &2` SHIH_RECURSION_TYPE) THEN
    REWRITE_TAC[operator_type; INT_ARITH `(n - &1) - &1 = n - &2`] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[BETA_RULE(SPECL [`n:int`; `\p q:int. shih_recursion p`]
    PRODUCT_BOUNDARY_THEN_MEMBER)] THEN
  REWRITE_TAC[BETA_RULE(SPECL [`n - &1`; `\p q:int. shih_recursion p`]
    PRODUCT_BOUNDARY_THEN_MEMBER)] THEN
  REWRITE_TAC[INT_ARITH `(n - &1) - &1 = n - &2`] THEN
  REWRITE_TAC[OPERATOR_SUB; OPERATOR_CALCULUS_LINEAR] THEN
  ASM_REWRITE_TAC[] THEN FRAG_SUM_MODULE_TAC);;

(* e'_(n-1) = e_n *)
let SHIH_ERROR_DERIVATIVE = prove
 (`!n. &2 <= n ==> operator_derivative (shih_error
   (n - &1)) = shih_error n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[shih_error] THEN
  ASM_SIMP_TAC[INT_ARITH `&2 <= n ==> ~(n - &1 < &1) /\ ~(n < &1)`] THEN
  REWRITE_TAC[OPERATOR_DERIVATIVE_OF;
    INT_ARITH `(n - &1) - &1 = n - &2`]
  THEN AP_TERM_TAC THEN REWRITE_TAC[PAIR_EQ] THEN
  W(fun (_,w) -> MP_TAC(PART_MATCH (lhand o rand)
    DERIVATIVE_MONOTONE_COMPOSE (lhand w))) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC MONOTONE_LIST_BELOW THEN
    ASM_SIMP_TAC[LIST_LENGTH_ELEMENTARY;
      INT_ARITH `&2 <= n ==> &0 <= n - &1`;
      INT_ARITH `(n - &1) - &1 = n - &2`] THEN
    MP_TAC(SPECL [`n - &2`; `n - &2`]
      (CONJUNCT2(CONJUNCT2 ELEMENTARY_MONOTONE_LISTS))) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPECL [`n - &1`; `n - &1`]
    (CONJUNCT1(CONJUNCT2 DERIVATIVE_ELEMENTARY_MONOTONE))) THEN
  MP_TAC(SPECL [`n - &2`; `n - &2`]
    (CONJUNCT2(CONJUNCT2 DERIVATIVE_ELEMENTARY_MONOTONE))) THEN
  ASM_SIMP_TAC[INT_ARITH `&2 <= n ==> &0 <= n - &2 /\ &0 <= n - &1`;
    INT_LE_REFL; INT_SUB_ADD; INT_ARITH `(n - &2) + &1 = n - &1`]);;

(* ------------------------------------------------------------------------- *)
(* Theorem "The homotopy".                                                   *)
(* ------------------------------------------------------------------------- *)

let SHIH_HOMOTOPY_OPERATOR = prove
 (`!n. &0 <= n
       ==> frag_add
             (operator_then (shih_recursion n)
                (\p q. product_boundary_operator p))
             (operator_then (product_boundary_operator n)
                (\p q. shih_recursion p)) =
           frag_sub
             (frag_sub
                (frag_of (identity_monotone n,identity_monotone n))
                (gf_operator n))
             (shih_error n)`,
  SUBGOAL_THEN
   `!N n. &0 <= n /\ n < &N
          ==> frag_add
                (operator_then (shih_recursion n)
                   (\p q. product_boundary_operator p))
                (operator_then (product_boundary_operator n)
                   (\p q. shih_recursion p)) =
              frag_sub
                (frag_sub (frag_of (identity_monotone n,
                  identity_monotone n))
                   (gf_operator n))
                (shih_error n)`
   (fun th -> REPEAT STRIP_TAC THEN MATCH_MP_TAC th THEN
              EXISTS_TAC `num_of_int (n + &1)` THEN
              ASM_SIMP_TAC[INT_OF_NUM_OF_INT;
                INT_ARITH `&0 <= n ==> &0 <= n + &1`] THEN
              INT_ARITH_TAC) THEN
  INDUCT_TAC THENL [INT_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `n:int` THEN REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN STRIP_TAC
  THEN ASM_CASES_TAC `n = &0` THENL
   [ASM_REWRITE_TAC[GF_OPERATOR_ZERO; shih_error] THEN
    ONCE_REWRITE_TAC[shih_recursion] THEN
    REWRITE_TAC[product_boundary_operator] THEN
    CONV_TAC INT_REDUCE_CONV THEN
    REWRITE_TAC[OPERATOR_CALCULUS_LINEAR] THEN CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  MP_TAC(SPEC `n:int` SHIH_HOMOTOPY_STEP) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  ASM_CASES_TAC `n = &1` THENL
   [(* n = 1 *)
    ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV THEN
    SUBGOAL_THEN `shih_recursion (&0) = frag_0 /\
                  shih_recursion (-- &1) = frag_0 /\
                  product_boundary_operator (&0) = frag_0`
      (fun th -> REWRITE_TAC[th]) THENL
     [ONCE_REWRITE_TAC[shih_recursion] THEN
      REWRITE_TAC[product_boundary_operator] THEN
      CONV_TAC INT_REDUCE_CONV;
      ALL_TAC] THEN
    REWRITE_TAC[OPERATOR_CALCULUS_LINEAR; GF_OPERATOR_ZERO;
      OPERATOR_DERIVATIVE_OF] THEN
    SIMP_TAC[DERIVATIVE_ELEMENTARY_MONOTONE; INT_LE_REFL] THEN
    REWRITE_TAC[INT_ADD_LID; OPERATOR_THEN_PAIR_PAIR] THEN
    MP_TAC(SPECL [`&0`; `&0`]
      (CONJUNCT2(CONJUNCT2 IDENTITY_COMPOSE_ELEMENTARY))) THEN
    REWRITE_TAC[INT_ADD_LID] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[FRAG_MODULE `frag_add (frag_add (frag_0:A frag)
      frag_0) x =
                             x`; OPERATOR_SUB] THEN
    SIMP_TAC[PRODUCT_BOUNDARY_PEEL; INT_LE_REFL] THEN
    CONV_TAC INT_REDUCE_CONV THEN
    SIMP_TAC[FRAG_SUM_FIRST; INT_LE_REFL; FRAG_SUM_EMPTY;
      INT_ARITH `&0 < &0 + &1`; OPERATOR_THEN_PAIR_PAIR] THEN
    REWRITE_TAC[shih_error] THEN CONV_TAC INT_REDUCE_CONV THEN
    REWRITE_TAC[SIGN_POWER_VALUES] THEN CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  (* n >= 2: r_(n-1) = 0 and the induction hypothesis *)
  SUBGOAL_THEN
   `frag_add
      (frag_add (shih_recursion (n - &1))
         (operator_derivative (shih_recursion (n - &2))))
      (operator_then
         (frag_of (degeneracy_monotone (n - &1) (&0),
                   degeneracy_monotone (n - &1) (&0)))
         (\p q. operator_derivative (gf_operator (n - &1)))) =
    frag_0`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o LAND_CONV) [shih_recursion]
    THEN ASM_SIMP_TAC[INT_ARITH `~(n = &0) /\ ~(n = &1) /\ &0 <= n
      ==> ~(n - &1 <= &0)`; INT_ARITH `(n - &1) - &1 = n - &2`] THEN
    CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n - &1`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[OPERATOR_SUB; OPERATOR_DERIVATIVE_OF;
    SHIH_ERROR_DERIVATIVE; INT_ARITH `~(n = &0) /\ ~(n = &1) /\ &0 <= n
      ==> &2 <= n`] THEN
  MP_TAC(SPEC `n - &1` (CONJUNCT1 DERIVATIVE_ELEMENTARY_MONOTONE)) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[INT_SUB_ADD]] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[OPERATOR_CALCULUS_LINEAR] THEN CONV_TAC FRAG_MODULE);;

(* ------------------------------------------------------------------------- *)
(* Lemma "The unrolled homotopy".                                            *)
(* ------------------------------------------------------------------------- *)

(* rho_(k,p): 0, ..., k - 1, k + p - 1, ..., n *)
let shih_right = new_definition
  `shih_right n k p =
     list_init ((n + &2) - p) (\t. if t < k then t else (t + p) - &1)`;;

(* a sum by ITLIST over the list 1, ..., n is a sum over [1, n] *)
let ITLIST_FRAG_SHIFTED = prove
 (`!f:int->A frag n.
     ITLIST (\k c. frag_add (f k) c) (list_init n (\i. i + &1))
           frag_0 =
         iterate frag_add {k | &1 <= k /\ k <= n} f`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[LIST_INIT_AS_MAP] THEN
  SUBGOAL_THEN
   `!l. ITLIST (\k c. frag_add (f k) c) (MAP (\i. i + &1) l) frag_0 =
        ITLIST (\i c. frag_add ((\i. f (i + &1)) i) c) l
          (frag_0:A frag)`
  (fun th -> REWRITE_TAC[th]) THENL
   [LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[MAP; ITLIST]; ALL_TAC] THEN
  SUBST1_TAC(INT_ARITH `n = (n - &1) + &1`) THEN
  REWRITE_TAC[ITLIST_FRAG_INTERVAL] THEN
  GEN_REWRITE_TAC RAND_CONV [SPECL [`&1`; `(n - &1) + &1`; `&1`]
    FRAG_SUM_SHIFT] THEN
  REWRITE_TAC[INT_SUB_REFL;
    INT_ARITH `((n - &1) + &1) - &1 = n - &1`]);;

(* the k-th derivative of an operator of a type *)
let ITERATED_DERIVATIVE_TYPE = prove
 (`!k m1 m2 n1 n2 theta.
     operator_type m1 m2 n1 n2 theta
     ==> operator_type (m1 + &k) (m2 + &k) (n1 + &k) (n2 + &k)
           (iterated_operator_derivative k theta)`,
  INDUCT_TAC THEN
  REWRITE_TAC[iterated_operator_derivative; INT_ADD_RID] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_SUC; INT_ADD_ASSOC]
  THEN MATCH_MP_TAC OPERATOR_TYPE_DERIVATIVE THEN ASM_SIMP_TAC[]);;

(* G_m^(k) = AW_m^(k) . E^(k) is the k-th derivative of G_m *)
let ITERATED_GF_OPERATOR = prove
 (`!k m. operator_then (iterated_operator_derivative k (aw_operator m))
           (iterated_family_derivative k shuffle_family) =
         iterated_operator_derivative k (gf_operator m)`,
  INDUCT_TAC THEN
  ASM_REWRITE_TAC[iterated_operator_derivative;
    iterated_family_derivative;
    gf_operator] THEN
  REPEAT GEN_TAC THEN CONV_TAC SYM_CONV THEN
  FIRST_X_ASSUM(fun th -> REWRITE_TAC[GSYM th; GSYM gf_operator]) THEN
  MATCH_MP_TAC OPERATOR_DERIVATIVE_THEN THEN
  REWRITE_TAC[SHUFFLE_FAMILY_FITS]);;

(* the type of the k-th derivative of G_m *)
let ITERATED_GF_TYPE = prove
 (`!k m. &0 <= k /\ &0 <= m
         ==> operator_type (m + k) (m + k) (m + k) (m + k)
               (iterated_operator_derivative (num_of_int k)
                  (gf_operator m))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `m:int` GF_OPERATOR_TYPE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `num_of_int k` o
    MATCH_MP ITERATED_DERIVATIVE_TYPE) THEN
  ASM_SIMP_TAC[INT_OF_NUM_OF_INT]);;

let SHIH_UNROLLED = prove
 (`!n. &0 <= n
       ==> shih_recursion n =
           ITLIST (\k c. frag_add
                           (frag_cmul (sign_power k)
                              (operator_then
                                 (frag_of (degeneracy_monotone
                                   n (k - &1),
                                           degeneracy_monotone
                                             n (k - &1)))
                                 (\p q. operator_then
                                          (iterated_operator_derivative
                                             (num_of_int k)
                                             (aw_operator
                                               ((n + &1) - k)))
                                          (iterated_family_derivative
                                             (num_of_int k)
                                             shuffle_family)))) c)
                  (list_init n (\i. i + &1)) frag_0`,
  REWRITE_TAC[ITLIST_FRAG_SHIFTED; ITERATED_GF_OPERATOR] THEN
  SUBGOAL_THEN
   `!N n. &0 <= n /\ n < &N
          ==> shih_recursion n =
              iterate frag_add {k | &1 <= k /\ k <= n}
                (\k. frag_cmul (sign_power k)
                       (operator_then
                          (frag_of (degeneracy_monotone n (k - &1),
                                    degeneracy_monotone n (k - &1)))
                          (\p q. iterated_operator_derivative
                                   (num_of_int k)
                                   (gf_operator ((n + &1) - k)))))`
   (fun th -> REPEAT STRIP_TAC THEN MATCH_MP_TAC th THEN
              EXISTS_TAC `num_of_int (n + &1)` THEN
              ASM_SIMP_TAC[INT_OF_NUM_OF_INT;
                INT_ARITH `&0 <= n ==> &0 <= n + &1`] THEN
              INT_ARITH_TAC) THEN
  INDUCT_TAC THENL [INT_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `n:int` THEN REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN STRIP_TAC
  THEN ONCE_REWRITE_TAC[shih_recursion] THEN
  COND_CASES_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC FRAG_SUM_EMPTY THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n - &1`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[INT_SUB_ADD] THEN
  SUBGOAL_THEN `&1 <= n` (fun th -> GEN_REWRITE_TAC RAND_CONV
    [MATCH_MP (SPECL [`&1`; `n:int`] FRAG_SUM_FIRST_SHIFT) th]) THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  BETA_TAC THEN
  REWRITE_TAC[INT_SUB_REFL; INT_ARITH `(n + &1) - &1 = n`;
    SIGN_POWER_VALUES; NUM_OF_INT_OF_NUM;
    REWRITE_RULE[GSYM ONE; CONJUNCT1 iterated_operator_derivative]
      (INST [`0`,`k:num`] (CONJUNCT2 iterated_operator_derivative))]
  THEN
  SIMP_TAC[OPERATOR_SUM; FINITE_INT_SEG; OPERATOR_CALCULUS_LINEAR] THEN
  MATCH_MP_TAC(FRAG_MODULE
   `x = frag_neg (y:(int list#int list)frag)
    ==> frag_neg (frag_add x z) =
        frag_add (frag_cmul (-- &1) z) y`) THEN
  REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2(CONJUNCT2
    FRAG_SUM_LINEAR)))] THEN
  MATCH_MP_TAC FRAG_SUM_EQ THEN X_GEN_TAC `k:int` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN BETA_TAC THEN
  MP_TAC(ISPECL [`degeneracy_monotone (n - &1) (k - &1)`;
    `degeneracy_monotone (n - &1) (k - &1)`; `n:int`; `n:int`;
    `iterated_operator_derivative (num_of_int k)
       (gf_operator (n - k))`] OPERATOR_DERIVATIVE_PAIR) THEN
  ANTS_TAC THENL
   [SUBGOAL_THEN `&0 <= (n - &1) + &2` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[LIST_LENGTH_ELEMENTARY;
      INT_ARITH `((n - &1) + &2) - &1 = n`] THEN
    MP_TAC(SPECL [`k:int`; `n - k:int`] ITERATED_GF_TYPE) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[INT_ARITH `n - k + k:int = n`];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPECL [`n - &1`; `k - &1`]
    (CONJUNCT2(CONJUNCT2 DERIVATIVE_ELEMENTARY_MONOTONE))) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[INT_SUB_ADD; INT_ARITH `(k + &1) - &1 = k`;
    INT_ARITH `(n + &1) - (k + &1) = n - k`] THEN
  SUBGOAL_THEN `num_of_int (k + &1) = SUC (num_of_int k)`
    SUBST1_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_SUC] THEN
    ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_ARITH `&1 <= k ==> &0 <= k`;
      INT_ARITH `&1 <= k ==> &0 <= k + &1`];
    ALL_TAC] THEN
  REWRITE_TAC[iterated_operator_derivative; SIGN_POWER_ADD;
    SIGN_POWER_VALUES] THEN
  CONV_TAC FRAG_MODULE);;

(* the derivative of a list given by list_init *)
let DERIVATIVE_LIST_INIT = prove
 (`!m f. &0 <= m
         ==> derivative_monotone (list_init m f) =
             list_init (m + &1)
               (\t. if t = &0 then &0 else f (t - &1) + &1)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[LIST_INIT_HEAD] THEN
  REWRITE_TAC[derivative_monotone; MAP_LIST_INIT; CONS_11] THEN
  MATCH_MP_TAC LIST_INIT_EQ THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[INT_ARITH `&0 <= t ==> ~(t + &1 = &0)`;
    INT_ARITH `(t + &1) - &1 = t`]);;

(* the k-th derivative of a pair of lists given by list_init *)
let ITERATED_DERIVATIVE_LIST_INIT = prove
 (`!k m1 m2 f g.
     &0 <= m1 /\ &0 <= m2
     ==> iterated_operator_derivative k
           (frag_of (list_init m1 f,list_init m2 g)) =
         frag_of
           (list_init (m1 + &k)
              (\t. if t < &k then t else f (t - &k) + &k),
            list_init (m2 + &k)
              (\t. if t < &k then t else g (t - &k) + &k))`,
  INDUCT_TAC THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[iterated_operator_derivative] THENL
   [REWRITE_TAC[INT_ADD_RID; INT_SUB_RZERO] THEN AP_TERM_TAC THEN
    REWRITE_TAC[PAIR_EQ] THEN CONJ_TAC THEN
      MATCH_MP_TAC LIST_INIT_EQ THEN
    SIMP_TAC[INT_ARITH `&0 <= t ==> ~(t < &0)`];
    ALL_TAC] THEN
  ASM_SIMP_TAC[OPERATOR_DERIVATIVE_OF; DERIVATIVE_LIST_INIT; INT_POS;
    INT_LE_ADD] THEN
  AP_TERM_TAC THEN REWRITE_TAC[PAIR_EQ; GSYM INT_OF_NUM_SUC] THEN
  CONJ_TAC THEN MATCH_MP_TAC LIST_INIT_EQ_GEN THEN
  REWRITE_TAC[INT_ADD_ASSOC] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[INT_ARITH `(t - &1) - &k = t - (&k + &1)`] THEN
  REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC);;

(* the k-th derivative of a sum *)
let ITERATED_DERIVATIVE_SUM = prove
 (`!k s (f:A->(int list#int list)frag). FINITE s
           ==> iterated_operator_derivative k (iterate frag_add s f) =
               iterate frag_add s
                 (\i. iterated_operator_derivative k (f i))`,
  INDUCT_TAC THEN
  ASM_SIMP_TAC[iterated_operator_derivative; ETA_AX; OPERATOR_SUM]);;

let SHIH_BLOCKS_OPERATOR = prove
 (`!n k. &1 <= k /\ k <= n
         ==> operator_then
               (frag_of (degeneracy_monotone n (k - &1),
                         degeneracy_monotone n (k - &1)))
               (\p q. iterated_operator_derivative (num_of_int k)
                        (aw_operator ((n + &1) - k))) =
             ITLIST (\p c. frag_add
                             (frag_of (degeneracy_monotone
                               ((k + p) - &1)
                                         (k - &1),
                                       shih_right n k p)) c)
                    (list_init ((n + &2) - k) (\p. p)) frag_0`,
  REPEAT STRIP_TAC THEN
  SUBST1_TAC(INT_ARITH `(n + &2) - k = ((n + &1) - k) + &1`) THEN
  REWRITE_TAC[ITLIST_FRAG_INTERVAL; AW_OPERATOR_SUM] THEN
  SIMP_TAC[ITERATED_DERIVATIVE_SUM; OPERATOR_SUM; FINITE_INT_SEG] THEN
  MATCH_MP_TAC FRAG_SUM_EQ THEN X_GEN_TAC `r:int` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN BETA_TAC THEN
  REWRITE_TAC[identity_monotone] THEN
  ASM_SIMP_TAC[ITERATED_DERIVATIVE_LIST_INIT;
    INT_ARITH `&0 <= r ==> &0 <= r + &1`;
    INT_ARITH `r <= (n + &1) - k
      ==> &0 <= ((n + &1) - k - r) + &1`] THEN
  ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_ARITH `&1 <= k ==> &0 <= k`] THEN
  REWRITE_TAC[OPERATOR_THEN_PAIR_PAIR; degeneracy_monotone; shih_right]
  THEN AP_TERM_TAC THEN REWRITE_TAC[PAIR_EQ] THEN CONJ_TAC THEN
  LIST_INIT_COMPOSE_TAC THEN MATCH_MP_TAC LIST_INIT_EQ_GEN THEN
  REWRITE_TAC[] THEN
  (CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC]) THEN
  REPEAT STRIP_TAC THEN REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Definition "Shih terms" and Lemma "Shapes".                               *)
(* ------------------------------------------------------------------------- *)

(* (alpha, beta) is a Shih term of h_n with parameters k and p: monotone
   lists [n + 1] -> [n], the identity below k, alpha (k) = k - 1,
   beta (k) = k - 1 + p, alpha ending at k - 1 + p, and a staircase
   from k on *)
let shih_term = new_definition
  `shih_term n k p (alpha:int list) (beta:int list) <=>
     &1 <= k /\ k <= n /\ &0 <= p /\ p <= (n + &1) - k /\
     monotone_list n alpha /\ monotone_list n beta /\
     LENGTH alpha = num_of_int n + 2
       /\ LENGTH beta = num_of_int n + 2 /\
     LAST alpha = (k - &1) + p /\
     (!t. t < num_of_int k ==> EL t alpha = &t /\ EL t beta = &t) /\
     EL (num_of_int k) alpha = k - &1 /\
     EL (num_of_int k) beta = (k - &1) + p /\
     (!t. num_of_int k <= t /\ t <= num_of_int n
          ==> (EL (SUC t) alpha = EL t alpha + &1 /\
               EL (SUC t) beta = EL t beta) \/
              (EL (SUC t) alpha = EL t alpha /\
               EL (SUC t) beta = EL t beta + &1))`;;

(* the k-th derivative of a list: 0, ..., k - 1, then the list raised
   by k *)
let ITERATED_DERIVATIVE_FORM = prove
 (`!k mu. derivative_monotone
            (APPEND (list_init (&k) (\t. t)) (MAP (\x. x + &k) mu)) =
          APPEND (list_init (&(SUC k)) (\t. t))
            (MAP (\x. x + &(SUC k)) mu)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN
  SIMP_TAC[LIST_INIT_HEAD; INT_POS] THEN
  REWRITE_TAC[derivative_monotone; MAP_APPEND; APPEND; CONS_11;
    MAP_LIST_INIT; GSYM MAP_o; o_DEF] THEN
  REWRITE_TAC[INT_ARITH `(x + k) + &1 = x + k + &1`]);;

(* the pairs of the k-th derivative of E: shuffle pairs, derived k
   times *)
let ITERATED_FAMILY_SUPPORT = prove
 (`!k a b u v.
     (u,v) IN frag_support (iterated_family_derivative k
       shuffle_family a b)
     ==> ?c mu nu.
           MEM (c,(mu,nu)) (shuffle_operator (a - &k) (b - &k)) /\
           u = APPEND (list_init (&k) (\t. t)) (MAP (\x. x + &k) mu) /\
           v = APPEND (list_init (&k) (\t. t)) (MAP (\x. x + &k) nu)`,
  INDUCT_TAC THEN REWRITE_TAC[iterated_family_derivative] THENL
   [REWRITE_TAC[shuffle_family; INT_SUB_RZERO; INT_ADD_RID; ETA_AX] THEN
    CONV_TAC(ONCE_DEPTH_CONV(REWR_CONV list_init)) THEN
    REWRITE_TAC[INT_LT_REFL; NUM_OF_INT_OF_NUM; list_init_num; APPEND;
      MAP_ID] THEN
    REPEAT GEN_TAC THEN
    DISCH_THEN(MP_TAC o MATCH_MP
      (CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2(
      CONJUNCT2 OPERATOR_FRAG_LISTS)))))) THEN
    MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[family_derivative] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP SUPPORT_OPERATOR_DERIVATIVE) THEN
  STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPECL [`a - &1`; `b - &1`;
    `alpha:int list`; `beta:int list`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`c:int`; `mu:int list`; `nu:int list`] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_SUC;
    INT_ARITH `a - (k + &1) = (a - &1) - k`] THEN
  ASM_REWRITE_TAC[ITERATED_DERIVATIVE_FORM; GSYM INT_OF_NUM_SUC]);;

(* the elements of 0, ..., K - 1 followed by a list raised by K *)
let EL_DERIVED_LIST = prove
 (`!K mu t.
     LENGTH (APPEND (list_init (&K) (\t. t)) (MAP (\x. x + &K) mu)) =
     K + LENGTH mu /\
     (t < K + LENGTH mu
      ==> EL t (APPEND (list_init (&K) (\t. t)) (MAP (\x. x + &K) mu)) =
          if t < K then &t else EL (t - K) mu + &K)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[list_init; INT_ARITH `~(&K < &0)`; NUM_OF_INT_OF_NUM;
    LENGTH_APPEND; LENGTH_MAP; LENGTH_LIST_INIT_NUM; EL_APPEND] THEN
  DISCH_TAC THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[EL_LIST_INIT_NUM] THEN
  MATCH_MP_TAC EL_MAP THEN ASM_ARITH_TAC);;

(* the pairs of a Shih block (lambda_(k,p), rho_(k,p)) followed by a
   shuffle pair derived k times are Shih terms *)
let SHIH_BLOCK_SHAPE = prove
 (`!n k p c mu nu.
     &1 <= k /\ k <= n /\ &0 <= p /\ p <= (n + &1) - k /\
     MEM (c,(mu,nu)) (shuffle_operator p (((n + &1) - k) - p)) /\
     monotone_list (k + p)
       (APPEND (list_init k (\t. t)) (MAP (\x. x + k) mu)) /\
     monotone_list ((n + &1) - p)
       (APPEND (list_init k (\t. t)) (MAP (\x. x + k) nu))
     ==> shih_term n k p
           (compose_monotone (degeneracy_monotone
             ((k + p) - &1) (k - &1))
              (APPEND (list_init k (\t. t)) (MAP (\x. x + k) mu)))
           (compose_monotone (shih_right n k p)
              (APPEND (list_init k (\t. t)) (MAP (\x. x + k) nu)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?K N P. k = &K /\ n = &N /\ p = &P`
   (REPEAT_TCL CHOOSE_THEN (REPEAT_TCL CONJUNCTS_THEN SUBST_ALL_TAC))
  THENL
   [MAP_EVERY EXISTS_TAC [`num_of_int k`; `num_of_int n`;
     `num_of_int p`]
    THEN REPEAT CONJ_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC INT_OF_NUM_OF_INT THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_OF_NUM_LE]) THEN
  MP_TAC(SPECL [`&P`; `((&N + &1) - &K) - &P`; `c:int`; `mu:int list`;
    `nu:int list`] SHUFFLE_OPERATOR_STAIRCASE) THEN
  ASM_REWRITE_TAC[INT_POS] THEN ANTS_TAC THENL
    [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `num_of_int (&P + ((&N + &1) - &K) - &P) = (N + 1) - K`
  SUBST1_TAC THENL
   [REWRITE_TAC[INT_ARITH `p + (x - p):int = x`] THEN
    SUBGOAL_THEN `K <= N + 1` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[INT_OF_NUM_ADD; INT_OF_NUM_SUB; NUM_OF_INT_OF_NUM];
    ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2) THEN
  (* the elements of mu and nu *)
  SUBGOAL_THEN
   `!i. i < (N + 1) - K + 1
        ==> &0 <= EL i mu /\ EL i mu <= &P /\
            &0 <= EL i nu /\ EL i nu <= ((&N + &1) - &K) - &P`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    UNDISCH_TAC `monotone_list (&P) mu` THEN
    UNDISCH_TAC `monotone_list ((&N + &1) - &K - &P) nu` THEN
    REWRITE_TAC[monotone_list; GSYM ALL_MEM] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM(fun th ->
      MP_TAC(SPEC `EL i (mu:int list)` th) THEN
      MP_TAC(SPEC `EL i (nu:int list)` th)) THEN
    FIRST_X_ASSUM(fun th ->
      MP_TAC(SPEC `EL i (mu:int list)` th) THEN
      MP_TAC(SPEC `EL i (nu:int list)` th)) THEN
    ASM_SIMP_TAC[MEM_EL] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  (* the elements of the two composites *)
  SUBGOAL_THEN
   `!t. t < N + 2
        ==> EL t (compose_monotone
                    (degeneracy_monotone ((&K + &P) - &1) (&K - &1))
                    (APPEND (list_init (&K) (\t. t))
                       (MAP (\x. x + &K) mu))) =
            (if t < K then &t else EL (t - K) mu + &K - &1) /\
            EL t (compose_monotone (shih_right (&N) (&K) (&P))
                    (APPEND (list_init (&K) (\t. t))
                       (MAP (\x. x + &K) nu))) =
            (if t < K then &t else EL (t - K) nu + &K + &P - &1)`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `t < K + LENGTH (mu:int list) /\
                  t < K + LENGTH (nu:int list)` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    SIMP_TAC[compose_monotone; EL_MAP; EL_DERIVED_LIST;
      ASSUME `t < K + LENGTH (mu:int list)`;
      ASSUME `t < K + LENGTH (nu:int list)`] THEN
    REWRITE_TAC[degeneracy_monotone; shih_right] THEN
    COND_CASES_TAC THENL
     [ALL_TAC;
      FIRST_X_ASSUM(MP_TAC o SPEC `t - K:num`) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC]] THEN
    W(fun (_,w) -> MP_TAC(PART_MATCH (lhand o rand)
      (CONJUNCT1(CONJUNCT2(SPEC_ALL LIST_INIT_PROPERTIES)))
      (lhand(lhand w))) THEN
    MP_TAC(PART_MATCH (lhand o rand)
      (CONJUNCT1(CONJUNCT2(SPEC_ALL LIST_INIT_PROPERTIES)))
      (lhand(rand w)))) THEN
    REPEAT(ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC]) THEN
    REWRITE_TAC[] THEN CONJ_TAC THEN COND_CASES_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `LENGTH (compose_monotone
              (degeneracy_monotone ((&K + &P) - &1) (&K - &1))
              (APPEND (list_init (&K) (\t. t)) (MAP (\x. x + &K) mu))) =
    N + 2 /\
    LENGTH (compose_monotone (shih_right (&N) (&K) (&P))
              (APPEND (list_init (&K) (\t. t)) (MAP (\x. x + &K) nu))) =
    N + 2`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[compose_monotone; LENGTH_MAP; EL_DERIVED_LIST] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY ABBREV_TAC
   [`alpha = compose_monotone
               (degeneracy_monotone ((&K + &P) - &1) (&K - &1))
               (APPEND (list_init (&K) (\t. t)) (MAP (\x. x + &K) mu))`;
    `beta = compose_monotone (shih_right (&N) (&K) (&P))
              (APPEND (list_init (&K) (\t. t)) (MAP (\x. x + &K) nu))`]
  THEN
  REWRITE_TAC[shih_term; NUM_OF_INT_OF_NUM] THEN
  ASM_REWRITE_TAC[INT_OF_NUM_LE] THEN
  REPEAT CONJ_TAC THENL
   [(* monotone alpha *)
    EXPAND_TAC "alpha" THEN MATCH_MP_TAC MONOTONE_LIST_COMPOSE THEN
    REWRITE_TAC[degeneracy_monotone] THEN
    REWRITE_TAC[INT_ARITH `((k + p) - &1) + &2 = (k + p) + &1`] THEN
    ASM_SIMP_TAC[LIST_LENGTH_LIST_INIT; MONOTONE_LIST_INIT; INT_POS;
      INT_LE_ADD; INT_ARITH `&0 <= x ==> &0 <= x + &1`;
      INT_ARITH `(x + &1) - &1 = x`] THEN
    CONJ_TAC THEN REPEAT STRIP_TAC THEN
    REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC;
    (* monotone beta *)
    EXPAND_TAC "beta" THEN MATCH_MP_TAC MONOTONE_LIST_COMPOSE THEN
    REWRITE_TAC[shih_right] THEN
    REWRITE_TAC[INT_ARITH `(n + &2) - p = ((n + &1) - p) + &1`] THEN
    SUBGOAL_THEN `&0 <= (&N + &1) - &P` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[LIST_LENGTH_LIST_INIT; MONOTONE_LIST_INIT;
      INT_ARITH `&0 <= x ==> &0 <= x + &1`;
      INT_ARITH `(x + &1) - &1 = x`] THEN
    CONJ_TAC THEN REPEAT STRIP_TAC THEN
    REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC;
    (* the end point *)
    SUBGOAL_THEN `~(alpha:int list = [])` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `LENGTH (alpha:int list) = N + 2` THEN
      ASM_REWRITE_TAC[LENGTH] THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `~(mu:int list = [])` ASSUME_TAC THENL
     [DISCH_TAC THEN
       UNDISCH_TAC `LENGTH (mu:int list) = (N + 1) - K + 1`
      THEN ASM_REWRITE_TAC[LENGTH] THEN ARITH_TAC;
      ALL_TAC] THEN
    UNDISCH_TAC `LAST (mu:int list) = &P` THEN
    ASM_SIMP_TAC[LAST_EL; ARITH_RULE `(N + 2) - 1 = N + 1`;
      ARITH_RULE `((N + 1) - K + 1) - 1 = (N + 1) - K`;
      ARITH_RULE `N + 1 < N + 2`] THEN
    ASM_SIMP_TAC[ARITH_RULE `1 <= K /\ K <= N ==> ~(N + 1 < K)`] THEN
    INT_ARITH_TAC;
    (* below k *)
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `t < N + 2` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ASM_SIMP_TAC[]];
    (* alpha (k) *)
    ASM_SIMP_TAC[ARITH_RULE `K <= N ==> K < N + 2`; LT_REFL;
      SUB_REFL] THEN
    INT_ARITH_TAC;
    ASM_SIMP_TAC[ARITH_RULE `K <= N ==> K < N + 2`; LT_REFL;
      SUB_REFL] THEN
    INT_ARITH_TAC;
    (* the staircase *)
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[ARITH_RULE `t <= N ==> SUC t < N + 2 /\ t < N + 2`;
      ARITH_RULE `K <= t ==> ~(SUC t < K) /\ ~(t < K)`;
      ARITH_RULE `K <= t ==> SUC t - K = SUC (t - K)`] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `t - K:num` o
      check (can (find_term ((=) `SUC`)) o concl)) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; INT_ARITH_TAC]]);;

let SHIH_SHAPES = prove
 (`!n alpha beta.
     &1 <= n /\ (alpha,beta) IN frag_support (shih_recursion n)
     ==> ?k p. shih_term n k p alpha beta`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `&1 <= n` THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[SHIH_UNROLLED; INT_ARITH `&1 <= n ==> &0 <= n`] THEN
  REWRITE_TAC[ITLIST_FRAG_SHIFTED] THEN
  DISCH_THEN(MP_TAC o MATCH_MP SUPPORT_FRAG_SUM) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:int` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP (REWRITE_RULE[SUBSET]
    FRAG_SUPPORT_CMUL)) THEN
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
  MAP_EVERY EXISTS_TAC [`k:int`; `p:int`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SHIH_BLOCK_SHAPE THEN
  EXISTS_TAC `c:int` THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_OF_NUM_OF_INT]) THEN
  ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Lemma "Terms that vanish".                                                *)
(* ------------------------------------------------------------------------- *)

(* the two lists repeat at a common position *)
let common_repeat = new_definition
  `common_repeat (alpha:int list) (beta:int list) <=>
     ?t. repeats_at alpha t /\ repeats_at beta t`;;

(* one of the two lists is not injective *)
let tensor_degenerate = new_definition
  `tensor_degenerate (alpha:int list) (beta:int list) <=>
     (?t. repeats_at alpha t) \/ (?t. repeats_at beta t)`;;

(* a function with steps 0 or 1 on [a, b] takes every step between its
   values *)
let STEP_THROUGH_VALUE = prove
 (`!f a b j.
     a <= b /\ f a <= j /\ j < f b /\
     (!t. a <= t /\ t < b ==> f (SUC t) = f t \/ f (SUC t) = f t + &1)
     ==> ?t. a <= t /\ t < b /\ f t = j /\ f (SUC t) = j + &1`,
  GEN_TAC THEN GEN_TAC THEN
  SUBGOAL_THEN
   `!d j. f a <= j /\ j < f (a + d) /\
          (!t. a <= t /\ t < a + d ==> f (SUC t) = f t
            \/ f (SUC t) = f t + &1)
          ==> ?t. a <= t /\ t < a + d /\ f t = j /\ f (SUC t) = j + &1`
   (fun th -> REPEAT STRIP_TAC THEN
              MP_TAC(SPECL [`b - a:num`; `j:int`] th) THEN
              ASM_SIMP_TAC[ARITH_RULE `a <= b
                ==> a + b - a = b:num`]) THEN
  INDUCT_TAC THEN REWRITE_TAC[ADD_CLAUSES] THENL
    [INT_ARITH_TAC; ALL_TAC]
  THEN REPEAT STRIP_TAC THEN
    ASM_CASES_TAC `j < (f:num->int) (a + d)` THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `j:int`) THEN
    ASM_SIMP_TAC[ARITH_RULE `t < a + d ==> t < SUC(a + d)`] THEN
    MESON_TAC[ARITH_RULE `t < a + d ==> t < SUC(a + d)`];
    ALL_TAC] THEN
  EXISTS_TAC `a + d:num` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `a + d:num`) THEN
  REWRITE_TAC[LE_ADD; LT] THEN ASM_ARITH_TAC);;

(* a function that stays on [a, b] has the same values at a and b *)
let CONSTANT_THROUGH = prove
 (`!f a b. a <= b /\ (!t. a <= t /\ t < b ==> f (SUC t) = f t)
           ==> f a = (f:num->int) b`,
  GEN_TAC THEN GEN_TAC THEN
  SUBGOAL_THEN `!d. (!t. a <= t /\ t < a + d ==> f (SUC t) = f t)
                    ==> f a = (f:num->int) (a + d)`
   (fun th -> REPEAT STRIP_TAC THEN
              MP_TAC(SPEC `b - a:num` th) THEN
              ASM_SIMP_TAC[ARITH_RULE `a <= b
                ==> a + b - a = b:num`]) THEN
  INDUCT_TAC THEN REWRITE_TAC[ADD_CLAUSES] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[ARITH_RULE `t < a + d ==> t < SUC(a + d)`];
    DISCH_THEN SUBST1_TAC] THEN
  CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC);;

(* the parameters of a Shih term are natural numbers *)
let SHIH_TERM_NUM = prove
 (`!n k p alpha beta.
     shih_term n k p alpha beta ==> ?K N. k = &K /\ n = &N`,
  REWRITE_TAC[shih_term] THEN REPEAT STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`num_of_int k`; `num_of_int n`] THEN
  CONJ_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC INT_OF_NUM_OF_INT
  THEN ASM_ARITH_TAC);;

(* the facts about a Shih term that Lemma "Terms that vanish" uses:
   its repeats, its alpha-steps (where beta stays) and its beta-steps
   (where alpha stays) *)
let SHIH_TERM_STEPS = prove
 (`!N K p alpha beta.
     shih_term (&N) (&K) p alpha beta
     ==> 1 <= K /\ K <= N /\ &0 <= p /\ p <= (&N + &1) - &K /\
         LENGTH alpha = N + 2 /\ LENGTH beta = N + 2 /\
         (!t. t < K ==> EL t alpha = &t /\ EL t beta = &t) /\
         EL K alpha = &K - &1 /\ EL K beta = (&K - &1) + p /\
         (!t. t < N + 2 ==> &0 <= EL t alpha /\ &0 <= EL t beta) /\
         repeats_at alpha (K - 1) /\
         (p = &0 ==> repeats_at beta (K - 1)) /\
         (!v. &K - &1 <= v /\ v < (&K - &1) + p
              ==> ?t. K <= t /\ t <= N /\ EL t alpha = v /\
                      EL (SUC t) alpha = v + &1 /\ repeats_at beta t) /\
         (!v. (&K - &1) + p <= v /\ v < &N
              ==> ?t. K <= t /\ t <= N /\ EL t beta = v /\
                      EL (SUC t) beta = v + &1 /\ repeats_at alpha t)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[shih_term; NUM_OF_INT_OF_NUM; INT_OF_NUM_LE] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  (* the values *)
  SUBGOAL_THEN `!t. t < N + 2 ==> &0 <= EL t alpha /\ &0 <= EL t beta`
  ASSUME_TAC THENL
   [UNDISCH_TAC `monotone_list (&N) alpha` THEN
    UNDISCH_TAC `monotone_list (&N) beta` THEN
    REWRITE_TAC[monotone_list; GSYM ALL_MEM] THEN REPEAT STRIP_TAC THEN
    ASM_MESON_TAC[MEM_EL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  (* the end points *)
  SUBGOAL_THEN `EL (N + 1) alpha = (&K - &1) + p` ASSUME_TAC THENL
   [UNDISCH_TAC `LAST alpha = (&K - &1) + p` THEN
    SUBGOAL_THEN `~(alpha:int list = [])` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `LENGTH (alpha:int list) = N + 2` THEN
      ASM_REWRITE_TAC[LENGTH] THEN ARITH_TAC;
      ASM_SIMP_TAC[LAST_EL; ARITH_RULE `(N + 2) - 1 = N + 1`]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d. K + d <= N + 1
        ==> EL (K + d) alpha + EL (K + d) beta =
            (&K - &1) + ((&K - &1) + p) + &d`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[ADD_CLAUSES; INT_ADD_RID] THEN
    DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `K + d:num` o check (fun th ->
      can (find_term ((=) `SUC`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `EL (N + 1) beta = &N` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `(N + 1) - K`) THEN
    ASM_SIMP_TAC[ARITH_RULE `K <= N ==> K + (N + 1) - K = N + 1`;
      LE_REFL; GSYM INT_OF_NUM_SUB; ARITH_RULE `K <= N ==> K <= N + 1`]
    THEN REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [(* alpha repeats at k - 1 *)
    ASM_SIMP_TAC[repeats_at; ARITH_RULE `1 <= K ==> SUC(K - 1) = K`;
      ARITH_RULE `1 <= K /\ K <= N ==> K < N + 2`;
      ARITH_RULE `1 <= K ==> K - 1 < K`] THEN
    ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB] THEN INT_ARITH_TAC;
    DISCH_TAC THEN
    ASM_SIMP_TAC[repeats_at; ARITH_RULE `1 <= K ==> SUC(K - 1) = K`;
      ARITH_RULE `1 <= K /\ K <= N ==> K < N + 2`;
      ARITH_RULE `1 <= K ==> K - 1 < K`] THEN
    ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB] THEN INT_ARITH_TAC;
    (* the alpha-steps *)
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`\t. EL t (alpha:int list)`; `K:num`; `N + 1`;
      `v:int`] STEP_THROUGH_VALUE) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `t:num` o check (fun th ->
        can (find_term ((=) `SUC`)) (concl th))) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN MESON_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:num` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[repeats_at] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `t:num` o check (fun th ->
      can (find_term ((=) `SUC`)) (concl th) &&
      is_forall (concl th))) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    (* the beta-steps *)
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`\t. EL t (beta:int list)`; `K:num`; `N + 1`;
      `v:int`] STEP_THROUGH_VALUE) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `t:num` o check (fun th ->
        can (find_term ((=) `SUC`)) (concl th))) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN MESON_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:num` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[repeats_at] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `t:num` o check (fun th ->
      can (find_term ((=) `SUC`)) (concl th) &&
      is_forall (concl th))) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC]);;

(* the facts about a pair of E_(p,q) that Lemma "Terms that vanish"
   uses: the staircase, and the steps of each list, where the other
   repeats *)
let SHUFFLE_PAIR_STEPS = prove
 (`!P Q mu nu.
     (mu,nu) IN frag_support (shuffle_family (&P) (&Q))
     ==> LENGTH mu = (P + Q) + 1 /\ LENGTH nu = (P + Q) + 1 /\
         EL 0 mu = &0 /\ EL 0 nu = &0 /\
         (!t. t <= P + Q ==> &0 <= EL t mu /\ &0 <= EL t nu) /\
         (!t. t < P + Q
              ==> (EL (SUC t) mu = EL t mu + &1 /\
                   EL (SUC t) nu = EL t nu) \/
                  (EL (SUC t) mu = EL t mu /\
                   EL (SUC t) nu = EL t nu + &1)) /\
         (!j. &0 <= j /\ j < &P
              ==> ?t. t < P + Q /\ EL t mu = j
                /\ EL (SUC t) mu = j + &1 /\
                      repeats_at nu t) /\
         (!j. &0 <= j /\ j < &Q
              ==> ?t. t < P + Q /\ EL t nu = j
                /\ EL (SUC t) nu = j + &1 /\
                      repeats_at mu t)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[shuffle_family] THEN
  DISCH_THEN(X_CHOOSE_TAC `c:int` o MATCH_MP (CONJUNCT2(CONJUNCT2(
    CONJUNCT2(CONJUNCT2(CONJUNCT2 OPERATOR_FRAG_LISTS)))))) THEN
  MP_TAC(SPECL [`&P`; `&Q`; `c:int`; `mu:int list`; `nu:int list`]
    SHUFFLE_OPERATOR_STAIRCASE) THEN
  ASM_REWRITE_TAC[INT_POS; INT_OF_NUM_ADD; NUM_OF_INT_OF_NUM] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(mu:int list = []) /\ ~(nu:int list = [])`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_TAC THEN
    UNDISCH_TAC `LENGTH (mu:int list) = (P + Q) + 1` THEN
    UNDISCH_TAC `LENGTH (nu:int list) = (P + Q) + 1` THEN
    ASM_REWRITE_TAC[LENGTH] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `EL (P + Q) mu = &P /\ EL (P + Q) nu = &Q`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `LAST (mu:int list) = &P` THEN
    UNDISCH_TAC `LAST (nu:int list) = &Q` THEN
    ASM_SIMP_TAC[LAST_EL; ARITH_RULE `((P + Q) + 1) - 1 = P + Q`];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `monotone_list (&P) mu` THEN
    UNDISCH_TAC `monotone_list (&Q) nu` THEN
    REWRITE_TAC[monotone_list; GSYM ALL_MEM] THEN REPEAT STRIP_TAC THEN
    ASM_MESON_TAC[MEM_EL; ARITH_RULE `t <= P + Q ==> t < (P + Q) + 1`];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`\t. EL t (mu:int list)`; `0:num`;
      `P + Q:num`; `j:int`]
      STEP_THROUGH_VALUE) THEN
    ASM_REWRITE_TAC[LE_0] THEN ANTS_TAC THENL
     [ASM_MESON_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:num` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[repeats_at] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `t:num` o check (fun th ->
      can (find_term ((=) `SUC`)) (concl th) &&
      is_forall (concl th))) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`\t. EL t (nu:int list)`; `0:num`;
      `P + Q:num`; `j:int`]
      STEP_THROUGH_VALUE) THEN
    ASM_REWRITE_TAC[LE_0] THEN ANTS_TAC THENL
     [ASM_MESON_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:num` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[repeats_at] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `t:num` o check (fun th ->
      can (find_term ((=) `SUC`)) (concl th) &&
      is_forall (concl th))) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC]);;

(* the lengths and the elements of the identity, of sigma_j, of the
   back faces of AW and of a derivative, with numeral positions *)
let EL_ELEMENTARY_LISTS = prove
 (`(!R. LENGTH (identity_monotone (&R)) = R + 1) /\
   (!R t. t <= R ==> EL t (identity_monotone (&R)) = &t) /\
   (!M J. LENGTH (degeneracy_monotone (&M) (&J)) = M + 2) /\
   (!M J t. t < M + 2
            ==> EL t (degeneracy_monotone (&M) (&J)) =
                if t <= J then &t else &t - &1) /\
   (!L r. LENGTH (list_init (&L) (\k. r + k)) = L) /\
   (!L r t. t < L ==> EL t (list_init (&L) (\k. r + k)) = r + &t) /\
   (!mu. LENGTH (derivative_monotone mu) = SUC (LENGTH mu)) /\
   (!mu. EL 0 (derivative_monotone mu) = &0) /\
   (!mu t. t < LENGTH mu
           ==> EL (SUC t) (derivative_monotone mu) = EL t mu + &1)`,
  REWRITE_TAC[identity_monotone; degeneracy_monotone;
    derivative_monotone;
    INT_OF_NUM_ADD; list_init; INT_ARITH `~(&n:int < &0)`;
    NUM_OF_INT_OF_NUM; LENGTH_LIST_INIT_NUM; LENGTH;
    LENGTH_MAP; EL; HD; TL] THEN
  SIMP_TAC[EL_LIST_INIT_NUM; EL_MAP; ARITH_RULE `t <= R ==> t < R + 1`;
    INT_OF_NUM_LE]);;

(* a composite repeats at t when the second list steps from s to s + 1
   at t and the first repeats at s *)
let REPEATS_AT_STEP = prove
 (`!mu nu t s.
     SUC t < LENGTH nu /\ EL t nu = &s /\ EL (SUC t) nu = &s + &1 /\
     repeats_at mu s
     ==> repeats_at (compose_monotone mu nu) t`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(CONJUNCT2 REPEATS_AT_COMPOSE) THEN
  ASM_REWRITE_TAC[NUM_OF_INT_OF_NUM; INT_POS]);;

(* sigma_j repeats at j *)
let DEGENERACY_REPEATS_AT = prove
 (`!M J. J <= M ==> repeats_at (degeneracy_monotone (&M) (&J)) J`,
  REPEAT STRIP_TAC THEN
    REWRITE_TAC[repeats_at; EL_ELEMENTARY_LISTS] THEN
  ASM_SIMP_TAC[EL_ELEMENTARY_LISTS; ARITH_RULE `J <= M ==> J < M + 2`;
    ARITH_RULE `J <= M ==> SUC J < M + 2`; LE_REFL;
    ARITH_RULE `~(SUC J <= J)`; GSYM INT_OF_NUM_SUC] THEN
  INT_ARITH_TAC);;

(* the pairs of AW_n *)
let AW_SUPPORT_EL = prove
 (`!N x y.
     (x,y) IN frag_support (aw_operator (&N))
     ==> ?R. R <= N /\
             LENGTH x = R + 1 /\ (!t. t <= R ==> EL t x = &t) /\
             LENGTH y = (N - R) + 1 /\
             (!t. t <= N - R ==> EL t y = &(R + t))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[AW_OPERATOR_SUM] THEN
  DISCH_THEN(MP_TAC o MATCH_MP SUPPORT_FRAG_SUM) THEN
  REWRITE_TAC[IN_ELIM_THM; FRAG_SUPPORT_OF; IN_SING; PAIR_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:int` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP INT_OF_NUM_OF_INT) THEN
  ABBREV_TAC `R = num_of_int r` THEN
    DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  EXISTS_TAC `R:num` THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_OF_NUM_LE]) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[INT_OF_NUM_SUB; INT_OF_NUM_ADD; EL_ELEMENTARY_LISTS;
    ARITH_RULE `t <= N - R ==> t < N - R + 1`; INT_OF_NUM_ADD]);;

(* the pairs of h_n are Shih terms *)
let SHIH_RECURSION_SUPPORT = prove
 (`!n alpha beta.
     (alpha,beta) IN frag_support (shih_recursion n)
     ==> ?N K p. n = &N /\ shih_term (&N) (&K) p alpha beta`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `&1 <= n` THENL
   [DISCH_THEN(MP_TAC o MATCH_MP SHIH_SHAPES o CONJ (ASSUME `&1 <= n`))
    THEN DISCH_THEN(X_CHOOSE_THEN `k:int` (X_CHOOSE_TAC `p:int`)) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP SHIH_TERM_NUM) THEN
    DISCH_THEN(X_CHOOSE_THEN `K:num` (X_CHOOSE_THEN `N:num`
      STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`N:num`; `K:num`; `p:int`] THEN
    ASM_MESON_TAC[];
    ONCE_REWRITE_TAC[shih_recursion] THEN
    ASM_SIMP_TAC[INT_ARITH `~(&1 <= n) ==> n <= &0`; FRAG_SUPPORT_0;
      NOT_IN_EMPTY]]);;

(* (g) the pair of e_n is D-degenerate *)
let SHIH_ERROR_COMMON_REPEAT = prove
 (`!n alpha beta.
     (alpha,beta) IN frag_support (shih_error n)
     ==> common_repeat alpha beta`,
  REPEAT GEN_TAC THEN REWRITE_TAC[shih_error] THEN
  COND_CASES_TAC THEN REWRITE_TAC[FRAG_SUPPORT_0; NOT_IN_EMPTY] THEN
  REWRITE_TAC[FRAG_SUPPORT_OF; IN_SING; PAIR_EQ] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[common_repeat] THEN
  EXISTS_TAC `num_of_int n - 1` THEN
    MATCH_MP_TAC SHIH_ERROR_REPEATS THEN
  ASM_ARITH_TAC);;

(* (f) the pairs of (sigma_j, 1) . E_(p,q) are D-degenerate *)
let DEGENERACY_SHUFFLE_COMMON_REPEAT = prove
 (`(!p q j alpha beta.
      &0 <= q /\ &0 <= j /\ j < p /\
      (alpha,beta) IN
        frag_support (operator_then
                        (frag_of (degeneracy_monotone (p - &1) j,
                                  identity_monotone q))
                        (\a b. shuffle_family p q))
      ==> common_repeat alpha beta) /\
   (!p q j alpha beta.
      &0 <= p /\ &0 <= j /\ j < q /\
      (alpha,beta) IN
        frag_support (operator_then
                        (frag_of (identity_monotone p,
                                  degeneracy_monotone (q - &1) j))
                        (\a b. shuffle_family p q))
      ==> common_repeat alpha beta)`,
  CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP SUPPORT_OPERATOR_THEN) THEN
  REWRITE_TAC[FRAG_SUPPORT_OF; IN_SING; PAIR_EQ] THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN STRIP_ASSUME_TAC) THEN
  (SUBGOAL_THEN `?P Q J. p = &P /\ q = &Q /\ j = &J`
   (REPEAT_TCL CHOOSE_THEN (REPEAT_TCL CONJUNCTS_THEN SUBST_ALL_TAC))
   THENL
    [MAP_EVERY EXISTS_TAC [`num_of_int p`; `num_of_int q`;
       `num_of_int j`] THEN
     REPEAT CONJ_TAC THEN CONV_TAC SYM_CONV THEN
     MATCH_MP_TAC INT_OF_NUM_OF_INT THEN ASM_ARITH_TAC;
     ALL_TAC]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_OF_NUM_LT]) THENL
   [SUBGOAL_THEN `&P - &1 = &(P - 1)` SUBST_ALL_TAC;
    SUBGOAL_THEN `&Q - &1 = &(Q - 1)` SUBST_ALL_TAC] THEN
  TRY(MATCH_MP_TAC INT_OF_NUM_SUB THEN ASM_ARITH_TAC) THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (can (find_term ((=)
    `shuffle_family`)) o concl))) THEN
  REWRITE_TAC[list_length; EL_ELEMENTARY_LISTS; INT_OF_NUM_ADD;
    INT_OF_NUM_SUB; ARITH_RULE `(n + 2) - 1 = n + 1 /\ (n + 1) - 1 = n`]
  THEN ASM_SIMP_TAC[ARITH_RULE `J < P ==> (P - 1) + 1 = P`;
    ARITH_RULE `(n + 2) - 1 = n + 1 /\ (n + 1) - 1 = n`;
    INT_OF_NUM_SUB; ARITH_RULE `1 <= n + 1 /\ 1 <= n + 2`] THEN
  DISCH_THEN(MP_TAC o MATCH_MP SHUFFLE_PAIR_STEPS) THEN STRIP_TAC THEN
  REWRITE_TAC[common_repeat] THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `&J:int` o check (fun th ->
      can (find_term ((=) `&P:int`)) (concl th) &&
      is_forall (concl th)));
    FIRST_X_ASSUM(MP_TAC o SPEC `&J:int` o check (fun th ->
      can (find_term ((=) `&Q:int`)) (concl th) &&
      is_forall (concl th)))] THEN
  ASM_REWRITE_TAC[INT_POS; INT_OF_NUM_LT] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[CONJUNCT1 REPEATS_AT_COMPOSE] THEN
  MATCH_MP_TAC REPEATS_AT_STEP THEN EXISTS_TAC `J:num` THEN
  ASM_SIMP_TAC[DEGENERACY_REPEATS_AT; ARITH_RULE `J < P ==> J <= P - 1`;
    EL_ELEMENTARY_LISTS] THEN
  ASM_ARITH_TAC);;

(* a pair of AW_n after a pair (a, b): a o phi_r repeats where a does
   below r, and b o psi_r repeats where b does from r on, shifted by
   r *)
let AW_PAIR_REPEATS = prove
 (`!N R phi psi a b S.
     R <= N /\
     LENGTH phi = R + 1 /\ (!t. t <= R ==> EL t phi = &t) /\
     LENGTH psi = (N - R) + 1 /\
     (!t. t <= N - R ==> EL t psi = &(R + t))
     ==> (S < R /\ repeats_at a S
          ==> repeats_at (compose_monotone a phi) S) /\
         (R <= S /\ S < N /\ repeats_at b S
          ==> repeats_at (compose_monotone b psi) (S - R))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC REPEATS_AT_STEP THEN EXISTS_TAC `S:num` THEN
  ASM_SIMP_TAC[ARITH_RULE `S < R ==> S <= R /\ SUC S <= R`;
    ARITH_RULE `R <= S /\ S < N ==> S - R <= N - R
      /\ SUC (S - R) <= N - R`]
  THEN REWRITE_TAC[INT_OF_NUM_ADD; INT_OF_NUM_EQ;
    GSYM INT_OF_NUM_SUC] THEN
  ASM_ARITH_TAC);;

(* (e) the pairs of (sigma_j, sigma_j) . AW_n are (x)-degenerate *)
let DEGENERACY_AW_TENSOR_DEGENERATE = prove
 (`!n j alpha beta.
      &0 <= j /\ j < n /\
      (alpha,beta) IN
        frag_support (operator_then
                        (frag_of (degeneracy_monotone (n - &1) j,
                                  degeneracy_monotone (n - &1) j))
                        (\p q. aw_operator p))
      ==> tensor_degenerate alpha beta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?M J. n = &M /\ j = &J`
  (REPEAT_TCL CHOOSE_THEN (CONJUNCTS_THEN SUBST_ALL_TAC)) THENL
   [MAP_EVERY EXISTS_TAC [`num_of_int n`; `num_of_int j`] THEN
    CONJ_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC INT_OF_NUM_OF_INT THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_OF_NUM_LT]) THEN
  SUBGOAL_THEN `&M - &1 = &(M - 1)` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC INT_OF_NUM_SUB THEN ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP SUPPORT_OPERATOR_THEN) THEN
  REWRITE_TAC[FRAG_SUPPORT_OF; IN_SING; PAIR_EQ] THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN STRIP_ASSUME_TAC) THEN
  REPEAT(FIRST_X_ASSUM SUBST_ALL_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o check (can (find_term ((=) `aw_operator`)) o
    concl)) THEN
  SUBGOAL_THEN `(M - 1) + 2 = M + 1` (fun th ->
    REWRITE_TAC[list_length; EL_ELEMENTARY_LISTS; th]) THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_ADD; INT_ARITH `(&n + &1) - &1:int = &n`]
  THEN
  DISCH_THEN(X_CHOOSE_THEN `R:num` STRIP_ASSUME_TAC o
    MATCH_MP AW_SUPPORT_EL) THEN
  MP_TAC(SPECL [`M:num`; `R:num`; `phi1:int list`; `phi2:int list`;
    `degeneracy_monotone (&(M - 1)) (&J)`;
    `degeneracy_monotone (&(M - 1)) (&J)`;
      `J:num`] AW_PAIR_REPEATS) THEN
  SUBGOAL_THEN `J <= M - 1` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[DEGENERACY_REPEATS_AT] THEN STRIP_TAC THEN
    REWRITE_TAC[tensor_degenerate] THEN
  ASM_CASES_TAC `(J:num) < R` THENL
   [DISJ1_TAC THEN EXISTS_TAC `J:num` THEN ASM_SIMP_TAC[];
    DISJ2_TAC THEN EXISTS_TAC `J - R:num` THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_ARITH_TAC]);;

(* the beta of a Shih term repeats somewhere in [k - 1, n] *)
let SHIH_TERM_BETA_REPEATS = prove
 (`!N K p alpha beta.
     shih_term (&N) (&K) p alpha beta
     ==> ?U. K - 1 <= U /\ U <= N /\ repeats_at beta U`,
  REPEAT GEN_TAC THEN DISCH_THEN(STRIP_ASSUME_TAC o
    MATCH_MP SHIH_TERM_STEPS) THEN
  ASM_CASES_TAC `p = &0` THENL
   [EXISTS_TAC `K - 1` THEN ASM_SIMP_TAC[] THEN ASM_ARITH_TAC;
    FIRST_X_ASSUM(MP_TAC o SPEC `&K - &1:int` o check (fun th ->
      can (find_term ((=) `repeats_at beta`)) (concl th) &&
      is_forall (concl th))) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

(* (b) the pairs of h_n . AW are (x)-degenerate *)
let SHIH_AW_TENSOR_DEGENERATE = prove
 (`!n alpha beta.
      &0 <= n /\
      (alpha,beta) IN
        frag_support (operator_then (shih_recursion n)
                        (\p q. aw_operator p))
      ==> tensor_degenerate alpha beta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP SUPPORT_OPERATOR_THEN) THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN STRIP_ASSUME_TAC) THEN
  REPEAT(FIRST_X_ASSUM SUBST_ALL_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP SHIH_RECURSION_SUPPORT) THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` (X_CHOOSE_THEN `K:num`
    (X_CHOOSE_THEN `p:int` STRIP_ASSUME_TAC))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SHIH_TERM_STEPS) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `U:num` STRIP_ASSUME_TAC o
    MATCH_MP SHIH_TERM_BETA_REPEATS) THEN
  FIRST_X_ASSUM(MP_TAC o check (can (find_term ((=) `aw_operator`)) o
    concl)) THEN
  SUBGOAL_THEN `&(N + 2) - &1:int = &(N + 1)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN INT_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[list_length] THEN
    DISCH_THEN(X_CHOOSE_THEN `R:num` STRIP_ASSUME_TAC o
    MATCH_MP AW_SUPPORT_EL) THEN
  MP_TAC(SPECL [`N + 1`; `R:num`; `phi1:int list`; `phi2:int list`;
    `alpha':int list`; `beta':int list`] AW_PAIR_REPEATS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REWRITE_TAC[tensor_degenerate] THEN
  ASM_CASES_TAC `(K:num) <= R` THENL
   [DISJ1_TAC THEN EXISTS_TAC `K - 1` THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o CONJUNCT1 o SPEC `K - 1`) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    DISJ2_TAC THEN EXISTS_TAC `U - R:num` THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o CONJUNCT2 o SPEC `U:num`) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

(* (e) the pairs of (sigma_j, sigma_j) . h_n are D-degenerate *)
let DEGENERACY_SHIH_COMMON_REPEAT = prove
 (`!n j alpha beta.
      &0 <= j /\ j < n /\
      (alpha,beta) IN
        frag_support (operator_then
                        (frag_of (degeneracy_monotone (n - &1) j,
                                  degeneracy_monotone (n - &1) j))
                        (\p q. shih_recursion p))
      ==> common_repeat alpha beta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?M J. n = &M /\ j = &J`
  (REPEAT_TCL CHOOSE_THEN (CONJUNCTS_THEN SUBST_ALL_TAC)) THENL
   [MAP_EVERY EXISTS_TAC [`num_of_int n`; `num_of_int j`] THEN
    CONJ_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC INT_OF_NUM_OF_INT THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_OF_NUM_LT]) THEN
  SUBGOAL_THEN `&M - &1 = &(M - 1)` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC INT_OF_NUM_SUB THEN ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP SUPPORT_OPERATOR_THEN) THEN
  REWRITE_TAC[FRAG_SUPPORT_OF; IN_SING; PAIR_EQ] THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN STRIP_ASSUME_TAC) THEN
  REPEAT(FIRST_X_ASSUM SUBST_ALL_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o check (can (find_term ((=) `shih_recursion`)) o
    concl)) THEN
  SUBGOAL_THEN `(M - 1) + 2 = M + 1` (fun th ->
    REWRITE_TAC[list_length; EL_ELEMENTARY_LISTS; th]) THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_ADD; INT_ARITH `(&n + &1) - &1:int = &n`]
  THEN DISCH_THEN(MP_TAC o MATCH_MP SHIH_RECURSION_SUPPORT) THEN
  REWRITE_TAC[INT_OF_NUM_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` (X_CHOOSE_THEN `K:num`
    (X_CHOOSE_THEN `p:int` (CONJUNCTS_THEN2 SUBST_ALL_TAC
      ASSUME_TAC)))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SHIH_TERM_STEPS) THEN
  SUBGOAL_THEN `J <= N - 1` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`N - 1`; `J:num`] DEGENERACY_REPEATS_AT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN REWRITE_TAC[common_repeat] THEN
  ASM_CASES_TAC `J + 2 <= K` THENL
   [EXISTS_TAC `J:num` THEN CONJ_TAC THEN
    MATCH_MP_TAC REPEATS_AT_STEP THEN EXISTS_TAC `J:num` THEN
    ASM_SIMP_TAC[ARITH_RULE `J + 2 <= K ==> J < K /\ SUC J < K`;
      GSYM INT_OF_NUM_SUC] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `&J < &K - &1 + p` THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `&J:int` o check (fun th ->
      can (find_term ((=) `repeats_at phi2`)) (concl th) &&
      is_forall (concl th)));
    FIRST_X_ASSUM(MP_TAC o SPEC `&J:int` o check (fun th ->
      can (find_term ((=) `repeats_at phi1`)) (concl th) &&
      is_forall (concl th)))] THEN
  (ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC]) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[CONJUNCT1 REPEATS_AT_COMPOSE] THEN
  MATCH_MP_TAC REPEATS_AT_STEP THEN EXISTS_TAC `J:num` THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

(* a composite repeats at t when the second list takes the values s
   and s' at t and t + 1 and the first has the same value at s and
   s' *)
let REPEATS_AT_EQUAL_VALUES = prove
 (`!mu nu t s s'.
     SUC t < LENGTH nu /\ EL t nu = &s /\ EL (SUC t) nu = &s' /\
     EL s mu = EL s' mu
     ==> repeats_at (compose_monotone mu nu) t`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[repeats_at; compose_monotone; LENGTH_MAP; EL_MAP;
    list_nth; NUM_OF_INT_OF_NUM; ARITH_RULE `SUC t < n ==> t < n`]);;

(* (c) the pairs of E_(p,q) . h are D-degenerate *)
let SHUFFLE_SHIH_COMMON_REPEAT = prove
 (`!p q alpha beta.
      &0 <= p /\ &0 <= q /\
      (alpha,beta) IN
        frag_support (operator_then (shuffle_family p q)
                        (\a b. shih_recursion a))
      ==> common_repeat alpha beta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?P Q. p = &P /\ q = &Q`
  (REPEAT_TCL CHOOSE_THEN (CONJUNCTS_THEN SUBST_ALL_TAC)) THENL
   [MAP_EVERY EXISTS_TAC [`num_of_int p`; `num_of_int q`] THEN
    CONJ_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC INT_OF_NUM_OF_INT THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP SUPPORT_OPERATOR_THEN) THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN STRIP_ASSUME_TAC) THEN
  REPEAT(FIRST_X_ASSUM SUBST_ALL_TAC) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SHUFFLE_PAIR_STEPS) THEN
  FIRST_X_ASSUM(MP_TAC o check (can (find_term ((=) `shih_recursion`)) o
    concl)) THEN
  ASM_REWRITE_TAC[list_length; GSYM INT_OF_NUM_ADD;
    INT_ARITH `(x + &1) - &1:int = x`] THEN
  REWRITE_TAC[INT_OF_NUM_ADD] THEN
  DISCH_THEN(MP_TAC o MATCH_MP SHIH_RECURSION_SUPPORT) THEN
  REWRITE_TAC[INT_OF_NUM_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` (X_CHOOSE_THEN `K:num`
    (X_CHOOSE_THEN `r:int` (CONJUNCTS_THEN2 (ASSUME_TAC o SYM)
      ASSUME_TAC)))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SHIH_TERM_STEPS) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP INT_OF_NUM_OF_INT o check (fun th ->
    concl th = `&0 <= r`)) THEN
  ABBREV_TAC `R = num_of_int r` THEN
    DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  REWRITE_TAC[common_repeat] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP INT_OF_NUM_SUB o check (fun th ->
    concl th = `1 <= K`)) THEN
  ASM_CASES_TAC `R = 0` THENL
   [EXISTS_TAC `K - 1` THEN
    ASM_SIMP_TAC[CONJUNCT1 REPEATS_AT_COMPOSE];
    ALL_TAC] THEN
  ASM_CASES_TAC `?v. K - 1 <= v /\ v < (K - 1) + R
    /\ repeats_at alpha' v`
  THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `v:num` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `&v:int` o check (fun th ->
      can (find_term ((=) `repeats_at phi2`)) (concl th) &&
      is_forall (concl th))) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `K - 1 <= v` THEN UNDISCH_TAC `v < (K - 1) + R` THEN
      REWRITE_TAC[GSYM INT_OF_NUM_LE; GSYM INT_OF_NUM_LT;
        GSYM INT_OF_NUM_ADD] THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:num` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[CONJUNCT1 REPEATS_AT_COMPOSE] THEN
    MATCH_MP_TAC REPEATS_AT_STEP THEN EXISTS_TAC `v:num` THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `K - 1` THEN
  ASM_SIMP_TAC[CONJUNCT1 REPEATS_AT_COMPOSE] THEN
  MATCH_MP_TAC REPEATS_AT_EQUAL_VALUES THEN
  MAP_EVERY EXISTS_TAC [`K - 1`; `(K - 1) + R`] THEN
  ASM_SIMP_TAC[ARITH_RULE `1 <= K ==> SUC (K - 1) = K`;
    ARITH_RULE `1 <= K ==> K - 1 < K`; ARITH_RULE `K - 1 <= K - 1`] THEN
  REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;
    ASM_REWRITE_TAC[GSYM INT_OF_NUM_ADD];
    MP_TAC(ISPECL [`\t. EL t (beta':int list)`; `K - 1`; `K - 1 + R`]
      CONSTANT_THROUGH) THEN
    REWRITE_TAC[LE_ADD] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `v:num` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
    REWRITE_TAC[NOT_EXISTS_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `v:num`) THEN
      ASM_REWRITE_TAC[repeats_at] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `v:num` o check (fun th ->
      can (find_term ((=) `SUC`)) (concl th) &&
      is_forall (concl th) &&
      not (can (find_term ((=) `repeats_at`)) (concl th)))) THEN
    SUBGOAL_THEN `(v:num) < P + Q` (fun th -> REWRITE_TAC[th]) THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th ->
        can (term_match [] `&R <= x:int`) (concl th))) THEN
      UNDISCH_TAC `v < K - 1 + R` THEN
      REWRITE_TAC[GSYM INT_OF_NUM_LT; GSYM INT_OF_NUM_ADD] THEN
      FIRST_ASSUM((fun th -> REWRITE_TAC[GSYM th]) o check (fun th ->
        concl th = `&K - &1:int = &(K - 1)`)) THEN
      UNDISCH_TAC `(N:num) = P + Q` THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `SUC v < (P + Q) + 1` (fun th ->
      REWRITE_TAC[th]) THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    INT_ARITH_TAC]);;

(* LIST_FREE_ARITH_TAC with only the assumptions that do not mention lists,
   for goals among many assumptions about lists *)
let LIST_FREE_ARITH_TAC : tactic =
  fun (asl,w as g) ->
    let small (_,th) =
      not (is_forall (concl th)) &&
      not (can (find_term (fun t -> type_of t = `:int list`))
        (concl th)) in
    (MAP_EVERY (fun (_,th) -> MP_TAC th) (filter small asl) THEN
     ARITH_TAC) g;;

(* (d) the pairs of h_n . h are D-degenerate *)
let SHIH_SHIH_COMMON_REPEAT = prove
 (`!n alpha beta.
      &0 <= n /\
      (alpha,beta) IN
        frag_support (operator_then (shih_recursion n)
                        (\p q. shih_recursion p))
      ==> common_repeat alpha beta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP SUPPORT_OPERATOR_THEN) THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN STRIP_ASSUME_TAC) THEN
  REPEAT(FIRST_X_ASSUM SUBST_ALL_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP
    SHIH_RECURSION_SUPPORT o check (fun th ->
    can (find_term ((=) `shih_recursion n`)) (concl th))) THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` (X_CHOOSE_THEN `K1:num`
    (X_CHOOSE_THEN `r1:int` (CONJUNCTS_THEN2 SUBST_ALL_TAC
      ASSUME_TAC)))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SHIH_TERM_STEPS) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `U:num` STRIP_ASSUME_TAC o
    MATCH_MP SHIH_TERM_BETA_REPEATS) THEN
  FIRST_X_ASSUM(MP_TAC o check (can (find_term ((=) `shih_recursion`)) o
    concl)) THEN
  SUBGOAL_THEN `&(N + 2) - &1:int = &(N + 1)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN INT_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[list_length] THEN
  DISCH_THEN(MP_TAC o MATCH_MP SHIH_RECURSION_SUPPORT) THEN
  REWRITE_TAC[INT_OF_NUM_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `N2:num` (X_CHOOSE_THEN `K2:num`
    (X_CHOOSE_THEN `r2:int` (CONJUNCTS_THEN2 (ASSUME_TAC o SYM)
      MP_TAC)))) THEN
  FIRST_X_ASSUM SUBST1_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SHIH_TERM_STEPS) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP INT_OF_NUM_OF_INT o check (fun th ->
    concl th = `&0 <= r2`)) THEN
  ABBREV_TAC `R2 = num_of_int r2` THEN
    DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP INT_OF_NUM_SUB o check (fun th ->
    concl th = `1 <= K2`)) THEN
  REWRITE_TAC[common_repeat] THEN
  ASM_CASES_TAC `R2 = 0` THENL
   [EXISTS_TAC `K2 - 1` THEN
    ASM_SIMP_TAC[CONJUNCT1 REPEATS_AT_COMPOSE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(K2 - 1) + R2 <= N + 1:num` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (term_match [] `&R2 <= x:int`) (concl th))) THEN
    REWRITE_TAC[GSYM INT_OF_NUM_LE; GSYM INT_OF_NUM_ADD] THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[GSYM th]) o check (fun th ->
      concl th = `&K2 - &1:int = &(K2 - 1)`)) THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC
   `?v. K2 - 1 <= v /\ v < (K2 - 1) + R2 /\ repeats_at alpha' v`
  THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `v:num` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `&v:int` o check (fun th ->
      can (find_term ((=) `repeats_at phi2`)) (concl th) &&
      is_forall (concl th))) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `K2 - 1 <= (v:num)` THEN
       UNDISCH_TAC `(v:num) < (K2 - 1) + R2` THEN
      REWRITE_TAC[GSYM INT_OF_NUM_LE; GSYM INT_OF_NUM_LT;
        GSYM INT_OF_NUM_ADD] THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:num` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[CONJUNCT1 REPEATS_AT_COMPOSE] THEN
    MATCH_MP_TAC REPEATS_AT_STEP THEN EXISTS_TAC `v:num` THEN
    ASM_REWRITE_TAC[] THEN LIST_FREE_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `K1 <= K2 - 1:num` THENL
   [(* the values of the alpha_2-steps are alpha_1-steps *)
    EXISTS_TAC `K2 - 1` THEN
    ASM_SIMP_TAC[CONJUNCT1 REPEATS_AT_COMPOSE] THEN
    MATCH_MP_TAC REPEATS_AT_EQUAL_VALUES THEN
    MAP_EVERY EXISTS_TAC [`K2 - 1`; `(K2 - 1) + R2`] THEN
    ASM_SIMP_TAC[ARITH_RULE `1 <= K ==> SUC (K - 1) = K`;
      ARITH_RULE `1 <= K ==> K - 1 < K`] THEN
    REPEAT CONJ_TAC THENL
     [LIST_FREE_ARITH_TAC;
      ASM_REWRITE_TAC[GSYM INT_OF_NUM_ADD];
      MP_TAC(ISPECL [`\t. EL t (beta':int list)`; `K2 - 1`;
        `K2 - 1 + R2`] CONSTANT_THROUGH) THEN
      REWRITE_TAC[LE_ADD] THEN DISCH_THEN MATCH_MP_TAC THEN
      X_GEN_TAC `v:num` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
      REWRITE_TAC[NOT_EXISTS_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `v:num`) THEN
      ASM_REWRITE_TAC[repeats_at] THEN
      SUBGOAL_THEN `SUC v < N + 2` (fun th -> REWRITE_TAC[th]) THENL
       [LIST_FREE_ARITH_TAC; ALL_TAC] THEN
      FIRST_ASSUM(MP_TAC o SPEC `v:num` o last o CONJUNCTS o
        REWRITE_RULE[shih_term; NUM_OF_INT_OF_NUM] o check (fun th ->
        concl th = `shih_term (&N) (&K1) r1 alpha' beta'`)) THEN
      ANTS_TAC THENL [LIST_FREE_ARITH_TAC; ALL_TAC] THEN
      INT_ARITH_TAC];
    ALL_TAC] THEN
  (* the values of the alpha_2-steps are below k_1 - 1 *)
  SUBGOAL_THEN `(K2 - 1) + R2 <= U:num` ASSUME_TAC THENL
   [ASM_CASES_TAC `(K2 - 1) + R2 <= K1 - 1:num` THENL
     [LIST_FREE_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl) o check (fun th ->
      can (find_term ((=) `repeats_at`)) (concl th))) THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
    EXISTS_TAC `K1 - 1` THEN ASM_REWRITE_TAC[] THEN
    LIST_FREE_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `&U:int` o check (fun th ->
    can (find_term ((=) `repeats_at phi1`)) (concl th) &&
    is_forall (concl th))) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `(K2 - 1) + R2 <= (U:num)` THEN
     UNDISCH_TAC `(U:num) <= N` THEN
    REWRITE_TAC[GSYM INT_OF_NUM_LE; GSYM INT_OF_NUM_ADD] THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[CONJUNCT1 REPEATS_AT_COMPOSE] THEN
  MATCH_MP_TAC REPEATS_AT_STEP THEN EXISTS_TAC `U:num` THEN
  ASM_REWRITE_TAC[] THEN LIST_FREE_ARITH_TAC);;

(* the relation "X - Y has only members with the property P" is
   transitive, and kept by sums, multiples, linear extensions and the
   maps of pairs that keep P *)
let SUPPORT_SUB_RULES = prove
 (`(!P X Y Z:A frag.
      (!x. x IN frag_support (frag_sub X Y) ==> P x) /\
      (!x. x IN frag_support (frag_sub Y Z) ==> P x)
      ==> (!x. x IN frag_support (frag_sub X Z) ==> P x)) /\
   (!P X1 Y1 X2 Y2:A frag.
      (!x. x IN frag_support (frag_sub X1 Y1) ==> P x) /\
      (!x. x IN frag_support (frag_sub X2 Y2) ==> P x)
      ==> (!x. x IN frag_support (frag_sub (frag_add X1 X2)
                                     (frag_add Y1 Y2)) ==> P x)) /\
   (!P c X Y:A frag.
      (!x. x IN frag_support (frag_sub X Y) ==> P x)
      ==> (!x. x IN frag_support (frag_sub (frag_cmul c X)
                                     (frag_cmul c Y)) ==> P x)) /\
   (!P (g:B->A frag) h c.
      (!a. a IN frag_support c
           ==> !x. x IN frag_support (frag_sub (g a) (h a)) ==> P x)
      ==> (!x. x IN frag_support (frag_sub (frag_extend g c)
                                     (frag_extend h c)) ==> P x)) /\
   (!P (f:A->A) X Y.
      (!x. P x ==> P (f x)) /\
      (!x. x IN frag_support (frag_sub X Y) ==> P x)
      ==> (!x. x IN frag_support
                    (frag_sub (frag_extend (\y. frag_of (f y)) X)
                              (frag_extend (\y. frag_of (f y)) Y))
               ==> P x)) /\
   (!P X Y Z c.
      (!x:A. x IN frag_support (frag_sub X Y) ==> P x) /\
      (!x. x IN frag_support Z ==> P x)
      ==> (!x. x IN frag_support (frag_sub (frag_add X
        (frag_cmul c Z)) Y)
               ==> P x))`,
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [ONCE_REWRITE_TAC[FRAG_MODULE `frag_sub (X:A frag) Z =
      frag_add (frag_sub X Y) (frag_sub Y Z)`] THEN
    REWRITE_TAC[REWRITE_RULE[SUBSET; IN_UNION] FRAG_SUPPORT_ADD] THEN
    ASM_MESON_TAC[REWRITE_RULE[SUBSET; IN_UNION] FRAG_SUPPORT_ADD];
    ONCE_REWRITE_TAC[FRAG_MODULE `frag_sub (frag_add X1 X2)
      (frag_add Y1 Y2):A frag =
      frag_add (frag_sub X1 Y1) (frag_sub X2 Y2)`] THEN
    ASM_MESON_TAC[REWRITE_RULE[SUBSET; IN_UNION] FRAG_SUPPORT_ADD];
    ONCE_REWRITE_TAC[FRAG_MODULE `frag_sub (frag_cmul c X)
      (frag_cmul c Y):A frag = frag_cmul c (frag_sub X Y)`] THEN
    ASM_MESON_TAC[REWRITE_RULE[SUBSET] FRAG_SUPPORT_CMUL];
    REWRITE_TAC[GSYM FRAG_EXTEND_POINTWISE] THEN X_GEN_TAC `x:A` THEN
    DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[SUBSET]
      FRAG_SUPPORT_FRAG_EXTEND)) THEN
    REWRITE_TAC[IN_UNIONS; IN_ELIM_THM] THEN
    ASM_MESON_TAC[];
    REWRITE_TAC[GSYM FRAG_EXTEND_SUB] THEN X_GEN_TAC `x:A` THEN
    DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[SUBSET]
      FRAG_SUPPORT_FRAG_EXTEND)) THEN
    REWRITE_TAC[IN_UNIONS; IN_ELIM_THM; FRAG_SUPPORT_OF] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:A->bool` (CONJUNCTS_THEN2
      (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) MP_TAC)) THEN
    ASM_REWRITE_TAC[IN_SING] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_MESON_TAC[];
    ONCE_REWRITE_TAC[FRAG_MODULE `frag_sub (frag_add X
      (frag_cmul c Z)) Y
      :A frag = frag_add (frag_sub X Y) (frag_cmul c Z)`] THEN
    ASM_MESON_TAC[REWRITE_RULE[SUBSET; IN_UNION] FRAG_SUPPORT_ADD;
      REWRITE_RULE[SUBSET] FRAG_SUPPORT_CMUL]]);;

(* a linear extension, then Phi *)
let OPERATOR_THEN_FRAG_EXTEND = prove
 (`!g (c:A frag) phi.
     operator_then (frag_extend g c) phi =
     frag_extend (\x. operator_then (g x) phi) c`,
  REWRITE_TAC[OPERATOR_THEN_ALT; FRAG_EXTEND_FRAG_EXTEND]);;

(* a pair followed by AW, as a sum over r *)
let PAIR_THEN_AW = prove
 (`!x y m.
     list_length x - &1 = m
     ==> operator_then (frag_of (x,y)) (\a b. aw_operator a) =
         iterate frag_add {r | &0 <= r /\ r <= m}
           (\r. frag_of (compose_monotone x (identity_monotone r),
                         compose_monotone y
                           (list_init ((m - r) + &1) (\k. r + k))))`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[OPERATOR_THEN_PAIR_MEMBER] THEN
  ASM_REWRITE_TAC[AW_OPERATOR_SUM] THEN
  SIMP_TAC[OPERATOR_SUM; FINITE_INT_SEG; OPERATOR_THEN_PAIR_PAIR]);;

(* the derivative of a list that repeats at t repeats at t + 1 *)
let DERIVATIVE_REPEATS_AT = prove
 (`!mu t. repeats_at mu t ==> repeats_at (derivative_monotone
   mu) (SUC t)`,
  REWRITE_TAC[repeats_at; EL_ELEMENTARY_LISTS; LT_SUC] THEN
  SIMP_TAC[EL_ELEMENTARY_LISTS; ARITH_RULE `SUC t < n ==> t < n`]);;

(* the length of a composite, its element at a position where the
   second list has a numeral value, and its element at any position *)
let EL_COMPOSE_NUM = prove
 (`(!mu nu. LENGTH (compose_monotone mu nu) = LENGTH nu) /\
   (!mu nu t s. t < LENGTH nu /\ EL t nu = &s
                ==> EL t (compose_monotone mu nu) = EL s mu) /\
   (!mu nu t. t < LENGTH nu
              ==> EL t (compose_monotone mu nu) =
                  EL (num_of_int (EL t nu)) mu)`,
  SIMP_TAC[compose_monotone; LENGTH_MAP; EL_MAP; list_nth;
    NUM_OF_INT_OF_NUM]);;

(* (a) the r-th front list of AW_n after alpha' is the derivative of
   the (r-1)-th front list of AW_(n-1) after alpha: phi_(n,r) =
   phi_(n-1,r-1)' *)
let SHUFFLE_AW_FRONT = prove
 (`!N R alpha.
     R + 1 <= N /\ LENGTH alpha = N
     ==> compose_monotone (derivative_monotone alpha)
           (identity_monotone (&R + &1)) =
         derivative_monotone
           (compose_monotone alpha (identity_monotone (&R)))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[INT_OF_NUM_ADD; LIST_EQ; EL_COMPOSE_NUM;
    EL_ELEMENTARY_LISTS] THEN
  CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `t:num` THEN DISCH_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD1]) THEN
  ASM_SIMP_TAC[EL_COMPOSE_NUM; EL_ELEMENTARY_LISTS; NUM_OF_INT_OF_NUM;
    ARITH_RULE `t < (R + 1) + 1 ==> t <= R + 1`] THEN
  MP_TAC(SPEC `t:num` num_CASES) THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  REWRITE_TAC[EL_ELEMENTARY_LISTS] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM ADD1; LT_SUC]) THEN
  SUBGOAL_THEN `(n:num) < N /\ n < R + 1
    /\ n <= R` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[EL_ELEMENTARY_LISTS; EL_COMPOSE_NUM;
    NUM_OF_INT_OF_NUM]);;

(* (a) the back list of AW_n after sigma_0 o beta', at r + 1, is the
   back list of AW_(n-1) after beta at r: psi_(n,r+1) =
   delta_0 o psi_(n-1,r) and sigma_0 o delta_0 = 1 *)
let SHUFFLE_AW_BACK = prove
 (`!N R Q beta.
     R < N /\ LENGTH beta = N /\
     (!t. t < N ==> &0 <= EL t beta /\ EL t beta <= &Q)
     ==> compose_monotone
           (compose_monotone (degeneracy_monotone (&Q) (&0))
              (derivative_monotone beta))
           (list_init ((&N - (&R + &1)) + &1) (\k. (&R + &1) + k)) =
         compose_monotone beta
           (list_init (((&N - &1) - &R) + &1) (\k. &R + k))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(&N - (&R + &1)) + &1 = &(N - R) /\
                ((&N - &1) - &R) + &1 = &(N - R)`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB; LT_IMP_LE] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[LIST_EQ; EL_COMPOSE_NUM; EL_ELEMENTARY_LISTS] THEN
  X_GEN_TAC `t:num` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `R + t:num`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o MATCH_MP INT_OF_NUM_OF_INT)
    ASSUME_TAC) THEN
  ABBREV_TAC `b = num_of_int (EL (R + t) beta)` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(b:num) <= Q` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN
     ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[EL_COMPOSE_NUM; EL_ELEMENTARY_LISTS; INT_OF_NUM_ADD;
    NUM_OF_INT_OF_NUM; ARITH_RULE `t < N - R ==> R + t < N`;
    ARITH_RULE `t < N - R ==> (R + 1) + t < SUC N`] THEN
  REWRITE_TAC[ARITH_RULE `(R + 1) + t = SUC (R + t)`] THEN
  SUBGOAL_THEN `(R:num) + t < N` ASSUME_TAC THENL
    [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[EL_ELEMENTARY_LISTS] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    concl th = `&b = EL (R + t) beta`)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_OF_NUM_LE]) THEN
  ASM_SIMP_TAC[INT_OF_NUM_ADD; NUM_OF_INT_OF_NUM; EL_ELEMENTARY_LISTS;
    ARITH_RULE `b <= Q ==> b + 1 < Q + 2`; ARITH_RULE `~(b + 1 <= 0)`]
  THEN REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN INT_ARITH_TAC);;

(* (a) the term r = 0 of the A-part: sigma_0 o beta' o psi_(n,0) repeats
   at 0, as beta (0) = 0 *)
let SHUFFLE_AW_FIRST_REPEATS = prove
 (`!N Q beta.
     1 <= N /\ LENGTH beta = N /\ EL 0 beta = &0
     ==> repeats_at
           (compose_monotone
              (compose_monotone (degeneracy_monotone (&Q) (&0))
                 (derivative_monotone beta))
              (list_init ((&N - &0) + &1) (\k. &0 + k))) 0`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REPEATS_AT_EQUAL_VALUES THEN
  MAP_EVERY EXISTS_TAC [`0`; `1`] THEN
  REWRITE_TAC[INT_SUB_RZERO; INT_OF_NUM_ADD; EL_ELEMENTARY_LISTS] THEN
  ASM_SIMP_TAC[EL_ELEMENTARY_LISTS; ARITH_RULE `1 <= N ==> 1 < N + 1`;
    ARITH_RULE `1 <= N ==> 0 < N + 1`; ARITH_RULE `1 <= N ==> 0 < N`;
    ARITH_RULE `SUC 0 = 1`; INT_ADD_LID; EL_COMPOSE_NUM;
    ARITH_RULE `0 < SUC N`; ARITH_RULE `1 <= N ==> 1 < SUC N`] THEN
  REWRITE_TAC[ONE; EL_ELEMENTARY_LISTS] THEN
  ASM_SIMP_TAC[EL_ELEMENTARY_LISTS; ARITH_RULE `1 <= N ==> 0 < N`;
    INT_ADD_LID; GSYM ONE; NUM_OF_INT_OF_NUM] THEN
  SIMP_TAC[EL_ELEMENTARY_LISTS; ARITH_RULE `0 < Q + 2
    /\ 1 < Q + 2`] THEN
  CONV_TAC NUM_REDUCE_CONV THEN INT_ARITH_TAC);;

(* (a) the terms of the B-part: (sigma_0 o alpha') o phi_r repeats at 0
   when r >= 1, and (1 o beta') o psi_0 repeats where beta does, which
   it does since p >= 1 *)
let SHUFFLE_AW_SECOND_DEGENERATE = prove
 (`!P Q R alpha beta phi psi.
     1 <= P /\ (alpha,beta) IN frag_support (shuffle_family (&P) (&Q))
       /\
     R <= (P + Q) + 1 /\
     LENGTH phi = R + 1 /\ (!t. t <= R ==> EL t phi = &t) /\
     LENGTH psi = (((P + Q) + 1) - R) + 1 /\
     (!t. t <= ((P + Q) + 1) - R ==> EL t psi = &(R + t))
     ==> tensor_degenerate
           (compose_monotone
              (compose_monotone (degeneracy_monotone (&P) (&0))
                 (derivative_monotone alpha)) phi)
           (compose_monotone
              (compose_monotone (identity_monotone (&Q + &1))
                 (derivative_monotone beta)) psi)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SHUFFLE_PAIR_STEPS) THEN
  REWRITE_TAC[tensor_degenerate] THEN ASM_CASES_TAC `(R:num) = 0` THENL
   [DISJ2_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `&0:int` o check (fun th ->
      can (find_term ((=) `repeats_at beta`)) (concl th) &&
      is_forall (concl th))) THEN
    ASM_REWRITE_TAC[INT_LE_REFL; INT_OF_NUM_LT; ARITH_RULE `0 < P
      <=> 1 <= P`]
    THEN DISCH_THEN(X_CHOOSE_THEN `t:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `SUC t` THEN MATCH_MP_TAC REPEATS_AT_STEP THEN
    EXISTS_TAC `SUC t` THEN
    UNDISCH_TAC `(R:num) = 0` THEN DISCH_THEN SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES; SUB_0]) THEN
    ASM_SIMP_TAC[CONJUNCT1 REPEATS_AT_COMPOSE; DERIVATIVE_REPEATS_AT;
      ARITH_RULE `t < P + Q ==> SUC t <= (P + Q) + 1 /\
                                SUC (SUC t) <= (P + Q) + 1`] THEN
    REWRITE_TAC[ADD_CLAUSES; GSYM INT_OF_NUM_SUC] THEN ASM_ARITH_TAC;
    DISJ1_TAC THEN EXISTS_TAC `0` THEN
    MATCH_MP_TAC REPEATS_AT_EQUAL_VALUES THEN
    MAP_EVERY EXISTS_TAC [`0`; `1`] THEN
    SUBGOAL_THEN `0 < LENGTH (alpha:int list) /\
                  1 < (R:num) + 1 /\ 1 <= R /\ 0 <= R`
    STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `0 < LENGTH (derivative_monotone alpha) /\
                  1 < LENGTH (derivative_monotone alpha)`
    (fun th -> SIMP_TAC[th; CONJUNCT2(CONJUNCT2 EL_COMPOSE_NUM)]) THENL
     [REWRITE_TAC[EL_ELEMENTARY_LISTS] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`alpha:int list`; `0`]
      (el 8 (CONJUNCTS EL_ELEMENTARY_LISTS))) THEN
    ASM_REWRITE_TAC[GSYM ONE; INT_ADD_LID] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[ARITH_RULE `SUC 0 = 1`;
      CONJUNCT2(CONJUNCT2 EL_COMPOSE_NUM);
      EL_ELEMENTARY_LISTS; NUM_OF_INT_OF_NUM;
      ARITH_RULE `0 < P + 2 /\ 1 < P + 2`] THEN
    CONV_TAC NUM_REDUCE_CONV THEN INT_ARITH_TAC]);;

(* theta . Phi as a linear extension over the terms of theta *)
let OPERATOR_THEN_AS_EXTEND = prove
 (`!theta phi.
     operator_then theta phi =
     frag_extend (\x. operator_then (frag_of x) phi) theta`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [FRAG_EXPANSION] THEN
  REWRITE_TAC[OPERATOR_THEN_FRAG_EXTEND]);;

(* a pair, then theta', then Phi, as a linear extension over the terms
   of theta *)
let PAIR_THEN_DERIVATIVE_THEN = prove
 (`!a b theta phi.
     operator_then
       (operator_then (frag_of (a,b))
          (\u v. operator_derivative theta)) phi =
     frag_extend
       (\x. operator_then
              (frag_of (compose_monotone a
                (derivative_monotone (FST x)),
                        compose_monotone b
                          (derivative_monotone (SND x))))
              phi) theta`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [OPERATOR_THEN_OF] THEN
  REWRITE_TAC[OPERATOR_DERIVATIVE_ALT; FRAG_EXTEND_FRAG_EXTEND;
    FRAG_EXTEND_OF; OPERATOR_THEN_FRAG_EXTEND]);;

(* (a) for p = 0: E_(0,q) . AW = 1 + terms whose first list repeats *)
let SHUFFLE_AW_ZERO = prove
 (`!Q x.
     x IN frag_support
            (frag_sub
               (operator_then (shuffle_family (&0) (&Q))
                  (\a b. aw_operator a))
               (frag_of (identity_monotone (&0),
                 identity_monotone (&Q))))
     ==> tensor_degenerate (FST x) (SND x)`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[shuffle_family; SHUFFLE_OPERATOR_ZERO; INT_POS] THEN
  SUBGOAL_THEN
   `list_length (list_init (&Q + &1) (\k:int. &0)) - &1 = &Q`
  (fun th -> REWRITE_TAC[MATCH_MP PAIR_THEN_AW th]) THENL
   [SIMP_TAC[LIST_LENGTH_LIST_INIT; INT_ARITH `&0 <= &Q + &1`] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  SIMP_TAC[FRAG_SUM_FIRST; INT_POS] THEN
  SUBGOAL_THEN
   `compose_monotone (list_init (&Q + &1) (\k. &0))
      (identity_monotone (&0)) = identity_monotone (&0) /\
    compose_monotone (identity_monotone (&Q))
      (list_init ((&Q - &0) + &1) (\k.
        &0 + k)) = identity_monotone (&Q)`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[identity_monotone; INT_SUB_RZERO; INT_ADD_LID] THEN
    CONJ_TAC THEN LIST_INIT_COMPOSE_TAC THEN
    MATCH_MP_TAC LIST_INIT_EQ THEN REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[FRAG_MODULE `frag_sub (frag_add (x:A frag) y) x = y`] THEN
  DISCH_THEN(MP_TAC o MATCH_MP SUPPORT_FRAG_SUM) THEN
  REWRITE_TAC[IN_ELIM_THM; FRAG_SUPPORT_OF; IN_SING] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:int` (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    SUBST1_TAC)) THEN
  REWRITE_TAC[tensor_degenerate] THEN DISJ1_TAC THEN EXISTS_TAC `0` THEN
  MATCH_MP_TAC REPEATS_AT_EQUAL_VALUES THEN
  MAP_EVERY EXISTS_TAC [`0`; `1`] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP INT_OF_NUM_OF_INT o MATCH_MP
    (INT_ARITH `&0 + &1 <= r ==> &0 <= r`)) THEN
  ABBREV_TAC `R = num_of_int r` THEN
    DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_ADD_LID; INT_OF_NUM_LE]) THEN
  ASM_SIMP_TAC[EL_ELEMENTARY_LISTS; ARITH_RULE `1 <= R
    ==> SUC 0 < R + 1`;
    ARITH_RULE `0 <= R /\ SUC 0 = 1`; ARITH_RULE `1 <= R
      ==> 1 <= R`] THEN
  REWRITE_TAC[identity_monotone; INT_OF_NUM_ADD; list_init;
    INT_ARITH `~(&n:int < &0)`; NUM_OF_INT_OF_NUM] THEN
  SUBGOAL_THEN `0 < (Q:num) + 1 /\ 1 < Q + 1 /\ 1 < (R:num) + 1`
  STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[EL_LIST_INIT_NUM]);;

(* (a) the A-part, pair by pair: (1, sigma_0) . (alpha, beta)' . AW_n is
   the term r = 0, which repeats, plus the terms
   ((alpha o phi_(r-1))', beta o psi_(r-1)) of (alpha, beta) . AW_(n-1)
   with the first list derived *)
let SHUFFLE_AW_FIRST_PART = prove
 (`!P Q alpha beta.
     (alpha,beta) IN frag_support (shuffle_family (&P) (&Q))
     ==> !x. x IN frag_support
                 (frag_sub
                   (operator_then
                     (frag_of (compose_monotone
                       (identity_monotone (&P + &1))
                                 (derivative_monotone alpha),
                               compose_monotone
                                 (degeneracy_monotone (&Q) (&0))
                                 (derivative_monotone beta)))
                     (\a b. aw_operator a))
                   (frag_extend
                     (\y. frag_of (derivative_monotone (FST y),SND y))
                     (operator_then (frag_of (alpha,beta))
                        (\a b. aw_operator a))))
             ==> tensor_degenerate (FST x) (SND x)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`0`; `&P:int`; `&Q:int`; `alpha:int list`;
    `beta:int list`] SHUFFLE_DERIVATIVE_TERMS) THEN
  ASM_REWRITE_TAC[iterated_family_derivative] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SHUFFLE_PAIR_STEPS) THEN
  ABBREV_TAC `N1 = (P + Q) + 1` THEN
  ASM_SIMP_TAC[IDENTITY_COMPOSE_MONOTONE; MONOTONE_LIST_DERIVATIVE] THEN
  SUBGOAL_THEN `list_length (derivative_monotone alpha) - &1 = &N1 /\
                list_length (alpha:int list) - &1 = &N1 - &1`
  (CONJUNCTS_THEN (fun th -> REWRITE_TAC[MATCH_MP PAIR_THEN_AW
    th])) THENL
   [ASM_REWRITE_TAC[list_length; EL_ELEMENTARY_LISTS;
     GSYM INT_OF_NUM_SUC]
    THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SIMP_TAC[FRAG_EXTEND_SUM; FINITE_INT_SEG; o_DEF; FRAG_EXTEND_OF] THEN
  SIMP_TAC[FRAG_SUM_FIRST; INT_POS] THEN
  W(fun (_,w) ->
    let t = find_term (can (term_match []
      `iterate frag_add {i:int | &0 + &1 <= i /\ i <= b}
         (f:int->(int list#int list)frag)`)) w in
    SUBST1_TAC(PART_MATCH lhs (SPECL [`a:int`; `b:int`; `&1:int`]
      FRAG_SUM_SHIFT) t)) THEN
  REWRITE_TAC[INT_ARITH `(&0 + &1) - &1:int = &0`] THEN
  MATCH_MP_TAC(MESON[]
   `(y:A frag) = z /\
    (!x. x IN frag_support (frag_sub (frag_add a z) z) ==> P x)
    ==> (!x. x IN frag_support (frag_sub (frag_add a y) z)
      ==> P x)`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FRAG_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `i:int` THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP INT_OF_NUM_OF_INT) THEN
    ABBREV_TAC `R = num_of_int i` THEN
      DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
    AP_TERM_TAC THEN REWRITE_TAC[PAIR_EQ] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SHUFFLE_AW_FRONT THEN EXISTS_TAC `N1:num` THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `&R <= &N1 - &1` THEN
      REWRITE_TAC[INT_ARITH `x <= y - &1 <=> x + &1 <= y`;
        INT_OF_NUM_ADD; INT_OF_NUM_LE];
      MATCH_MP_TAC SHUFFLE_AW_BACK THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [UNDISCH_TAC `&R <= &N1 - &1` THEN
        REWRITE_TAC[INT_ARITH `x <= y - &1 <=> x < y`; INT_OF_NUM_LT];
        X_GEN_TAC `t:num` THEN DISCH_TAC THEN
        UNDISCH_TAC `monotone_list (&Q) beta` THEN
        REWRITE_TAC[monotone_list; GSYM ALL_MEM] THEN STRIP_TAC THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC MEM_EL THEN
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  REWRITE_TAC[FRAG_MODULE `frag_sub (frag_add (x:A frag) y) y = x`] THEN
  REWRITE_TAC[FRAG_SUPPORT_OF; IN_SING] THEN GEN_TAC THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[tensor_degenerate] THEN
  DISJ2_TAC THEN EXISTS_TAC `0` THEN
    MATCH_MP_TAC SHUFFLE_AW_FIRST_REPEATS
  THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "N1" THEN ARITH_TAC);;

(* (a) E_(p,q) . AW is 1_(p,q) plus (x)-degenerate terms, by induction
   on p: the A-part is the derivative of E_(p-1,q) . AW up to a
   degenerate term, the B-part is degenerate *)
let SHUFFLE_AW_IDENTITY = prove
 (`!P Q x.
     x IN frag_support
            (frag_sub
               (operator_then (shuffle_family (&P) (&Q))
                  (\a b. aw_operator a))
               (frag_of (identity_monotone (&P),
                 identity_monotone (&Q))))
     ==> tensor_degenerate (FST x) (SND x)`,
  INDUCT_TAC THENL [REWRITE_TAC[SHUFFLE_AW_ZERO]; ALL_TAC] THEN
  X_GEN_TAC `Q:num` THEN
  MP_TAC(SPECL [`&(SUC P)`; `&Q`] SHUFFLE_FAMILY_RECURSION) THEN
  REWRITE_TAC[INT_POS; INT_OF_NUM_EQ; NOT_SUC] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[OPERATOR_CALCULUS_LINEAR] THEN
  MATCH_MP_TAC(last(CONJUNCTS SUPPORT_SUB_RULES)) THEN CONJ_TAC THENL
   [(* the A-part *)
    REWRITE_TAC[GSYM INT_OF_NUM_SUC;
      INT_ARITH `(x + &1) - &1:int = x`] THEN
    MATCH_MP_TAC(CONJUNCT1 SUPPORT_SUB_RULES) THEN
    EXISTS_TAC `frag_extend
      (\y. frag_of (derivative_monotone (FST y),SND y))
      (operator_then (shuffle_family (&P) (&Q)) (\a b. aw_operator a))`
    THEN CONJ_TAC THENL
     [REWRITE_TAC[PAIR_THEN_DERIVATIVE_THEN] THEN
      GEN_REWRITE_TAC (BINDER_CONV o LAND_CONV o RAND_CONV o RAND_CONV o
        RAND_CONV o RAND_CONV) [OPERATOR_THEN_AS_EXTEND] THEN
      REWRITE_TAC[FRAG_EXTEND_FRAG_EXTEND] THEN
      MATCH_MP_TAC(el 3 (CONJUNCTS SUPPORT_SUB_RULES)) THEN
      REWRITE_TAC[FORALL_PAIR_THM] THEN
      MAP_EVERY X_GEN_TAC [`u:int list`; `v:int list`] THEN
      DISCH_THEN(MP_TAC o MATCH_MP SHUFFLE_AW_FIRST_PART) THEN
      REWRITE_TAC[FORALL_PAIR_THM];
      SUBGOAL_THEN
       `frag_of (identity_monotone (&P + &1),identity_monotone (&Q)) =
        frag_extend (\y. frag_of (derivative_monotone (FST y),SND y))
          (frag_of (identity_monotone (&P),identity_monotone (&Q)))`
      SUBST1_TAC THENL
       [SIMP_TAC[FRAG_EXTEND_OF;
         DERIVATIVE_ELEMENTARY_MONOTONE; INT_POS];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`\x:int list#int list.
                       tensor_degenerate (FST x) (SND x)`;
        `\y:int list#int list. (derivative_monotone (FST y),SND y)`]
        (el 4 (CONJUNCTS SUPPORT_SUB_RULES))) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[FORALL_PAIR_THM; tensor_degenerate] THEN
      MESON_TAC[DERIVATIVE_REPEATS_AT]];
    (* the B-part *)
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:int list`; `v:int list`] THEN
  DISCH_THEN(MP_TAC o MATCH_MP SUPPORT_OPERATOR_THEN) THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP
    SUPPORT_OPERATOR_THEN o check (fun th ->
    can (find_term ((=) `operator_derivative`)) (concl th))) THEN
  REWRITE_TAC[FRAG_SUPPORT_OF; IN_SING; PAIR_EQ] THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP SUPPORT_OPERATOR_DERIVATIVE) THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN STRIP_ASSUME_TAC) THEN
  REPEAT(FIRST_X_ASSUM SUBST_ALL_TAC) THEN
  ASM_CASES_TAC `Q = 0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (can (find_term ((=)
      `shuffle_family`)) o
      concl)) THEN
    SIMP_TAC[SHUFFLE_FAMILY_NEGATIVE; INT_ARITH `&0 - &1 < &0:int`;
      FRAG_SUPPORT_0; NOT_IN_EMPTY];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `Q0:num` SUBST_ALL_TAC o
    REWRITE_RULE[GSYM LT_NZ; LT_EXISTS; ADD_CLAUSES]) THEN
  SUBGOAL_THEN `&(SUC Q0) - &1:int = &Q0 /\
                identity_monotone (&(SUC Q0)) = identity_monotone
                  (&Q0 + &1)`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN
    REWRITE_TAC[th]) THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN INT_ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SHUFFLE_PAIR_STEPS o check
    (fun th -> can (find_term ((=) `shuffle_family`)) (concl th))) THEN
  FIRST_X_ASSUM(MP_TAC o check (can (find_term ((=) `aw_operator`)) o
    concl)) THEN
  ASM_REWRITE_TAC[list_length; EL_COMPOSE_NUM; EL_ELEMENTARY_LISTS] THEN
  REWRITE_TAC[REWRITE_RULE[INT_OF_NUM_SUC]
    (INT_ARITH `!n. (&n + &1) - &1:int = &n`)] THEN
  DISCH_THEN(X_CHOOSE_THEN `R:num` STRIP_ASSUME_TAC o
    MATCH_MP AW_SUPPORT_EL) THEN
  MATCH_MP_TAC SHUFFLE_AW_SECOND_DEGENERATE THEN
  MAP_EVERY EXISTS_TAC [`R:num`] THEN
  ASM_REWRITE_TAC[ARITH_RULE `1 <= SUC P`]);;

let TERMS_THAT_VANISH = prove
 (`(!p q. &0 <= p /\ &0 <= q
          ==> ?r. operator_then (shuffle_family p q)
                    (\a b. aw_operator a) =
                  frag_add (frag_of (identity_monotone p,
                                     identity_monotone q)) r /\
                  !alpha beta. (alpha,beta) IN frag_support r
                               ==> tensor_degenerate alpha beta) /\
   (!n alpha beta.
      &0 <= n /\
      (alpha,beta) IN
        frag_support (operator_then (shih_recursion n)
                        (\p q. aw_operator p))
      ==> tensor_degenerate alpha beta) /\
   (!p q alpha beta.
      &0 <= p /\ &0 <= q /\
      (alpha,beta) IN
        frag_support (operator_then (shuffle_family p q)
                        (\a b. shih_recursion a))
      ==> common_repeat alpha beta) /\
   (!n alpha beta.
      &0 <= n /\
      (alpha,beta) IN
        frag_support (operator_then (shih_recursion n)
                        (\p q. shih_recursion p))
      ==> common_repeat alpha beta) /\
   (!n j alpha beta.
      &0 <= j /\ j < n /\
      (alpha,beta) IN
        frag_support (operator_then
                        (frag_of (degeneracy_monotone (n - &1) j,
                                  degeneracy_monotone (n - &1) j))
                        (\p q. shih_recursion p))
      ==> common_repeat alpha beta) /\
   (!n j alpha beta.
      &0 <= j /\ j < n /\
      (alpha,beta) IN
        frag_support (operator_then
                        (frag_of (degeneracy_monotone (n - &1) j,
                                  degeneracy_monotone (n - &1) j))
                        (\p q. aw_operator p))
      ==> tensor_degenerate alpha beta) /\
   (!p q j alpha beta.
      &0 <= q /\ &0 <= j /\ j < p /\
      (alpha,beta) IN
        frag_support (operator_then
                        (frag_of (degeneracy_monotone (p - &1) j,
                                  identity_monotone q))
                        (\a b. shuffle_family p q))
      ==> common_repeat alpha beta) /\
   (!p q j alpha beta.
      &0 <= p /\ &0 <= j /\ j < q /\
      (alpha,beta) IN
        frag_support (operator_then
                        (frag_of (identity_monotone p,
                                  degeneracy_monotone (q - &1) j))
                        (\a b. shuffle_family p q))
      ==> common_repeat alpha beta) /\
   (!n alpha beta.
      (alpha,beta) IN frag_support (shih_error n)
      ==> common_repeat alpha beta)`,
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    EXISTS_TAC `frag_sub (operator_then (shuffle_family p q)
                            (\a b. aw_operator a))
                  (frag_of (identity_monotone p,
                    identity_monotone q))` THEN
    CONJ_TAC THENL [CONV_TAC FRAG_MODULE; ALL_TAC] THEN
    MAP_EVERY (fun v -> FIRST_ASSUM(MP_TAC o MATCH_MP
      INT_OF_NUM_OF_INT o
      check (fun th -> concl th = mk_comb(`(<=) (&0:int)`, v))) THEN
      DISCH_THEN(SUBST1_TAC o SYM)) [`p:int`; `q:int`] THEN
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP SHUFFLE_AW_IDENTITY) THEN
    REWRITE_TAC[];
    ACCEPT_TAC SHIH_AW_TENSOR_DEGENERATE;
    ACCEPT_TAC SHUFFLE_SHIH_COMMON_REPEAT;
    ACCEPT_TAC SHIH_SHIH_COMMON_REPEAT;
    ACCEPT_TAC DEGENERACY_SHIH_COMMON_REPEAT;
    ACCEPT_TAC DEGENERACY_AW_TENSOR_DEGENERATE;
    ACCEPT_TAC(CONJUNCT1 DEGENERACY_SHUFFLE_COMMON_REPEAT);
    ACCEPT_TAC(CONJUNCT2 DEGENERACY_SHUFFLE_COMMON_REPEAT);
    ACCEPT_TAC SHIH_ERROR_COMMON_REPEAT]);;
