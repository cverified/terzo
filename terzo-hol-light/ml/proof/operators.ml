(* ========================================================================= *)
(* Bivariate operators, the operators of the Eilenberg-Zilber reduction and *)
(* their identities (blueprint, section "M5", subsections "Bivariate        *)
(* operators" to "The shapes of the terms").                                 *)
(* ========================================================================= *)

needs "proof/monotone.ml";;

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
let iterated_operator_derivative = new_recursive_definition num_RECURSION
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
  HOLE_TAC);;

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
  HOLE_TAC);;

(* (c) associativity *)
let OPERATOR_THEN_ASSOC = prove
 (`!theta phi psi.
     (!alpha beta. (alpha,beta) IN frag_support theta
                   ==> operator_fits
                         (phi (list_length alpha - &1)
                              (list_length beta - &1)) psi)
     ==> operator_then (operator_then theta phi) psi =
         operator_then theta (\p q. operator_then (phi p q) psi)`,
  HOLE_TAC);;

(* (d) the derivative of theta . Phi *)
let OPERATOR_DERIVATIVE_THEN = prove
 (`!theta phi.
     operator_fits theta phi
     ==> operator_derivative (operator_then theta phi) =
         operator_then (operator_derivative theta) (family_derivative phi)`,
  HOLE_TAC);;

(* (e) Delta_0 as a composition *)
let OPERATOR_SHIFT_THEN = prove
 (`!m1 m2 n1 n2 theta.
     operator_type m1 m2 n1 n2 theta
     ==> operator_shift theta =
         operator_then
           (frag_of (face_monotone (n1 + &1) (&0),
                     face_monotone (n2 + &1) (&0)))
           (\p q. theta)`,
  HOLE_TAC);;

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

let SHUFFLE_OPERATOR_TERMS = prove
 (`!p q c mu nu.
     &0 <= p /\ &0 <= q /\ MEM (c,(mu,nu)) (shuffle_operator p q)
     ==> (c = &1 \/ c = -- &1) /\ shuffle_pair p q mu nu`,
  HOLE_TAC);;

let SHUFFLE_OPERATOR_ZERO = prove
 (`!q. &0 <= q
       ==> operator_frag (shuffle_operator (&0) q) =
           frag_of (list_init (q + &1) (\k. &0),identity_monotone q)`,
  HOLE_TAC);;

(* the recursion of shuffle_operator on operators *)
let SHUFFLE_FAMILY_RECURSION = prove
 (`!p q. &0 <= p /\ &0 <= q /\ ~(p = &0 /\ q = &0)
         ==> shuffle_family p q =
             frag_add
               (operator_then
                  (frag_of (identity_monotone p,degeneracy_monotone q (&0)))
                  (\a b. operator_derivative (shuffle_family (p - &1) q)))
               (frag_cmul (sign_power p)
                  (operator_then
                     (frag_of (degeneracy_monotone p (&0),
                               identity_monotone q))
                     (\a b. operator_derivative
                              (shuffle_family p (q - &1)))))`,
  HOLE_TAC);;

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
               (operator_then theta (\p q. product_boundary_operator p)))) /\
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
  HOLE_TAC);;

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
  HOLE_TAC);;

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
             (frag_sub (frag_of (identity_monotone n,identity_monotone n))
                (gf_operator n))
             (shih_error n)`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Lemma "The unrolled homotopy".                                            *)
(* ------------------------------------------------------------------------- *)

(* rho_(k,p): 0, ..., k - 1, k + p - 1, ..., n *)
let shih_right = new_definition
  `shih_right n k p =
     list_init ((n + &2) - p) (\t. if t < k then t else (t + p) - &1)`;;

let SHIH_UNROLLED = prove
 (`!n. &0 <= n
       ==> shih_recursion n =
           ITLIST (\k c. frag_add
                           (frag_cmul (sign_power k)
                              (operator_then
                                 (frag_of (degeneracy_monotone n (k - &1),
                                           degeneracy_monotone n (k - &1)))
                                 (\p q. operator_then
                                          (iterated_operator_derivative
                                             (num_of_int k)
                                             (aw_operator ((n + &1) - k)))
                                          (iterated_family_derivative
                                             (num_of_int k)
                                             shuffle_family)))) c)
                  (list_init n (\i. i + &1)) frag_0`,
  HOLE_TAC);;

let SHIH_BLOCKS_OPERATOR = prove
 (`!n k. &1 <= k /\ k <= n
         ==> operator_then
               (frag_of (degeneracy_monotone n (k - &1),
                         degeneracy_monotone n (k - &1)))
               (\p q. iterated_operator_derivative (num_of_int k)
                        (aw_operator ((n + &1) - k))) =
             ITLIST (\p c. frag_add
                             (frag_of (degeneracy_monotone ((k + p) - &1)
                                         (k - &1),
                                       shih_right n k p)) c)
                    (list_init ((n + &2) - k) (\p. p)) frag_0`,
  HOLE_TAC);;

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
     LENGTH alpha = num_of_int n + 2 /\ LENGTH beta = num_of_int n + 2 /\
     LAST alpha = (k - &1) + p /\
     (!t. t < num_of_int k ==> EL t alpha = &t /\ EL t beta = &t) /\
     EL (num_of_int k) alpha = k - &1 /\
     EL (num_of_int k) beta = (k - &1) + p /\
     (!t. num_of_int k <= t /\ t <= num_of_int n
          ==> (EL (SUC t) alpha = EL t alpha + &1 /\
               EL (SUC t) beta = EL t beta) \/
              (EL (SUC t) alpha = EL t alpha /\
               EL (SUC t) beta = EL t beta + &1))`;;

let SHIH_SHAPES = prove
 (`!n alpha beta.
     &1 <= n /\ (alpha,beta) IN frag_support (shih_recursion n)
     ==> ?k p. shih_term n k p alpha beta`,
  HOLE_TAC);;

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
  HOLE_TAC);;
