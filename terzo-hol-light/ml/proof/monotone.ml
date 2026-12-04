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

(* (a) a . mu is an abstract member *)
let ACTION_MEMBER = prove
 (`!X n a mu.
     valid_simplicial_set X /\ abstract_member X n a /\ monotone_list n mu
     ==> abstract_member X (list_length mu - &1) (abstract_action X n a mu)`,
  HOLE_TAC);;

(* (b) functoriality *)
let ACTION_COMPOSE = prove
 (`!X n a mu nu.
     valid_simplicial_set X /\ abstract_member X n a /\
     monotone_list n mu /\ monotone_list (list_length mu - &1) nu
     ==> abstract_action X (list_length mu - &1)
           (abstract_action X n a mu) nu =
         abstract_action X n a (compose_monotone mu nu)`,
  HOLE_TAC);;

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
  HOLE_TAC);;

(* (d) a surjection on a non-degenerate simplex *)
let ACTION_SURJECTION = prove
 (`!X n x mu.
     valid_simplicial_set X /\ simplicial_member X n x /\
     monotone_list n mu /\ surjective_onto n mu
     ==> abstract_action X n (abstract_simplex x) mu =
         Absm (Dgop (monotone_repeats (&0) mu)) x`,
  HOLE_TAC);;

(* (e) a repeat makes the result degenerate *)
let ACTION_REPEATS = prove
 (`!X n a mu t.
     valid_simplicial_set X /\ abstract_member X n a /\
     monotone_list n mu /\ repeats_at mu t
     ==> ?b. abstract_member X (list_length mu - &2) b /\
             abstract_action X n a mu = degenerate_once (&t) b`,
  HOLE_TAC);;

(* Corollary "Simplicial identities" *)
let ABSTRACT_FACE_FACE_IDENTITY = prove
 (`!X n a i j.
     valid_simplicial_set X /\ abstract_member X n a /\ &2 <= n /\
     &0 <= i /\ i < j /\ j <= n
     ==> abstract_face X i (n - &1) (abstract_face X j n a) =
         abstract_face X (j - &1) (n - &1) (abstract_face X i n a)`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Lemma "Product simplices".                                                *)
(* ------------------------------------------------------------------------- *)

(* (a) a pair without common degeneracies *)
let PRODUCT_SIMPLEX_DISJOINT = prove
 (`!u v. disjoint_degeneracies (absm_degeneracy u) (absm_degeneracy v)
         ==> product_simplex u v = Absm (Dgop []) (Crpr u v)`,
  HOLE_TAC);;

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
           disjoint_degeneracies (absm_degeneracy u') (absm_degeneracy v')`,
  HOLE_TAC);;

(* (c) a common degeneracy comes out *)
let PRODUCT_SIMPLEX_DEGENERATE = prove
 (`!X Y m j u v.
     valid_simplicial_set X /\ valid_simplicial_set Y /\
     degeneracy_valid m j /\
     abstract_member X (m - degeneracy_length j) u /\
     abstract_member Y (m - degeneracy_length j) v
     ==> product_simplex (degenerate j u) (degenerate j v) =
         degenerate j (product_simplex u v)`,
  HOLE_TAC);;

(* (d) a common degeneracy s_t gives the zero chain *)
let PRODUCT_SIMPLEX_COMMON_REPEAT = prove
 (`!X Y n t u v.
     valid_simplicial_set X /\ valid_simplicial_set Y /\
     &0 <= t /\ t < n /\
     abstract_member X (n - &1) u /\ abstract_member Y (n - &1) v
     ==> abstract_is_degenerate
           (product_simplex (degenerate_once t u) (degenerate_once t v)) /\
         abstract_frag
           (product_simplex (degenerate_once t u) (degenerate_once t v)) =
         frag_0`,
  HOLE_TAC);;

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
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Theorem "VALID_PRODUCT_SET".                                              *)
(* ------------------------------------------------------------------------- *)

let VALID_PRODUCT_SET = prove
 (`!X Y. valid_simplicial_set X /\ valid_simplicial_set Y
         ==> valid_simplicial_set (product_set X Y)`,
  HOLE_TAC);;
