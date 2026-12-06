(* ========================================================================= *)
(* Simplicial groups and twisting operators (blueprint, section "M6",       *)
(* subsections "Simplicial groups" and "Twisting operators").                *)
(* ========================================================================= *)

needs "proof/monotone.ml";;
needs "port/simplicial_groups.ml";;

(* ------------------------------------------------------------------------- *)
(* Definition "Valid simplicial groups".                                     *)
(* ------------------------------------------------------------------------- *)

(* the comment of simplicial_group, made precise: the abstract simplices
   of each dimension are closed under the product and the inverse; the
   product is associative, with the degenerate base point as a left unit
   and iv as a left inverse; and the faces and the degeneracies are
   homomorphisms *)
let valid_simplicial_group = new_recursive_definition
  simplicial_group_RECURSION
  `valid_simplicial_group (Smgr X pr iv) <=>
     valid_simplicial_set X /\
     (!n a b. abstract_member X n a /\ abstract_member X n b
              ==> abstract_member X n (pr n a b)) /\
     (!n a. abstract_member X n a ==> abstract_member X n (iv n a)) /\
     (!n a b c. abstract_member X n a /\ abstract_member X n b /\
                abstract_member X n c
                ==> pr n (pr n a b) c = pr n a (pr n b c)) /\
     (!n a. abstract_member X n a
            ==> pr n (degenerate_base_point X n) a = a /\
                pr n (iv n a) a = degenerate_base_point X n) /\
     (!n a b i. abstract_member X n a /\ abstract_member X n b /\
                &1 <= n /\ &0 <= i /\ i <= n
                ==> abstract_face X i n (pr n a b) =
                    pr (n - &1) (abstract_face X i n a)
                      (abstract_face X i n b)) /\
     (!n a b j. abstract_member X n a /\ abstract_member X n b /\
                &0 <= j /\ j <= n
                ==> degenerate_once j (pr n a b) =
                    pr (n + &1) (degenerate_once j a)
                      (degenerate_once j b))`;;

(* the comment of abelian_simplicial_group: a valid simplicial group
   whose product is commutative *)
let valid_abelian_simplicial_group = new_recursive_definition
  abelian_simplicial_group_RECURSION
  `valid_abelian_simplicial_group (Sab G) <=>
     valid_simplicial_group G /\
     (!n a b. abstract_member (group_simplicial_set G) n a /\
              abstract_member (group_simplicial_set G) n b
              ==> simplicial_product G n a b =
                  simplicial_product G n b a)`;;

(* ------------------------------------------------------------------------- *)
(* Lemma "The action on a simplicial group".                                 *)
(* ------------------------------------------------------------------------- *)

(* (a) the unit is a member, it is also a right unit, iv is also a right
   inverse, left inverses are unique, and an idempotent is the unit *)
let SIMPLICIAL_GROUP_UNIT_INVERSE = prove
 (`!G n a.
     valid_simplicial_group G /\
     abstract_member (group_simplicial_set G) n a
     ==> abstract_member (group_simplicial_set G) n (simplicial_unit G n) /\
         simplicial_product G n (simplicial_unit G n) a = a /\
         simplicial_product G n (simplicial_inverse G n a) a =
         simplicial_unit G n /\
         simplicial_product G n a (simplicial_unit G n) = a /\
         simplicial_product G n a (simplicial_inverse G n a) =
         simplicial_unit G n /\
         (!b. abstract_member (group_simplicial_set G) n b /\
              simplicial_product G n b a = simplicial_unit G n
              ==> b = simplicial_inverse G n a) /\
         (simplicial_product G n a a = a ==> a = simplicial_unit G n)`,
  HOLE_TAC);;

(* (b) monotone lists act by homomorphisms *)
let SIMPLICIAL_GROUP_ACTION = prove
 (`!G n a b mu.
     valid_simplicial_group G /\
     abstract_member (group_simplicial_set G) n a /\
     abstract_member (group_simplicial_set G) n b /\
     monotone_list n mu
     ==> abstract_action (group_simplicial_set G) n
           (simplicial_product G n a b) mu =
         simplicial_product G (list_length mu - &1)
           (abstract_action (group_simplicial_set G) n a mu)
           (abstract_action (group_simplicial_set G) n b mu) /\
         abstract_action (group_simplicial_set G) n
           (simplicial_unit G n) mu =
         simplicial_unit G (list_length mu - &1) /\
         abstract_action (group_simplicial_set G) n
           (simplicial_inverse G n a) mu =
         simplicial_inverse G (list_length mu - &1)
           (abstract_action (group_simplicial_set G) n a mu)`,
  HOLE_TAC);;

(* (c) the faces and the degeneracies preserve products, units and
   inverses *)
let SIMPLICIAL_GROUP_FACES_DEGENERACIES = prove
 (`!G n a b.
     valid_simplicial_group G /\
     abstract_member (group_simplicial_set G) n a /\
     abstract_member (group_simplicial_set G) n b
     ==> (!i. &1 <= n /\ &0 <= i /\ i <= n
              ==> abstract_face (group_simplicial_set G) i n
                    (simplicial_product G n a b) =
                  simplicial_product G (n - &1)
                    (abstract_face (group_simplicial_set G) i n a)
                    (abstract_face (group_simplicial_set G) i n b) /\
                  abstract_face (group_simplicial_set G) i n
                    (simplicial_unit G n) =
                  simplicial_unit G (n - &1) /\
                  abstract_face (group_simplicial_set G) i n
                    (simplicial_inverse G n a) =
                  simplicial_inverse G (n - &1)
                    (abstract_face (group_simplicial_set G) i n a)) /\
         (!m j. degeneracy_valid m j /\ m - degeneracy_length j = n
                ==> degenerate j (simplicial_product G n a b) =
                    simplicial_product G m (degenerate j a)
                      (degenerate j b) /\
                    degenerate j (simplicial_unit G n) =
                    simplicial_unit G m /\
                    degenerate j (simplicial_inverse G n a) =
                    simplicial_inverse G m (degenerate j a))`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Definition "Valid twisting operators".                                    *)
(* ------------------------------------------------------------------------- *)

(* the comment of twisting_operator, made precise: tau of a
   non-degenerate n-simplex of B (n >= 1) is an abstract (n-1)-simplex
   of the group, d_i tau x = tau d_i x for i <= n - 2, and
   d_(n-1) tau x = (tau d_n x)^-1 . tau d_(n-1) x.  (That tau of the
   degenerate base point is the unit holds by the definition of twist) *)
let valid_twisting_operator = new_recursive_definition
  twisting_operator_RECURSION
  `valid_twisting_operator (Twist B G tau) <=>
     valid_simplicial_set B /\ valid_simplicial_group G /\
     (!n x. simplicial_member B n x /\ &1 <= n
            ==> abstract_member (group_simplicial_set G) (n - &1)
                  (tau n x)) /\
     (!n x i. simplicial_member B n x /\ &2 <= n /\
              &0 <= i /\ i <= n - &2
              ==> abstract_face (group_simplicial_set G) i (n - &1)
                    (tau n x) =
                  twist (Twist B G tau) (n - &1) (face B i n x)) /\
     (!n x. simplicial_member B n x /\ &2 <= n
            ==> abstract_face (group_simplicial_set G) (n - &1) (n - &1)
                  (tau n x) =
                simplicial_product G (n - &2)
                  (simplicial_inverse G (n - &2)
                     (twist (Twist B G tau) (n - &1) (face B n n x)))
                  (twist (Twist B G tau) (n - &1)
                     (face B (n - &1) n x)))`;;

(* ------------------------------------------------------------------------- *)
(* Definition "Lists that end with a step".                                  *)
(* ------------------------------------------------------------------------- *)

(* rho : [n] -> [m] (n >= 1) ends with a step: rho(n) = m and
   rho(n - 1) = m - 1; its front is BUTLAST rho *)
let ends_with_step = new_definition
  `ends_with_step m (rho:int list) <=>
     2 <= LENGTH rho /\ LAST rho = m /\ EL (LENGTH rho - 2) rho = m - &1`;;

(* ------------------------------------------------------------------------- *)
(* Lemma "Lists that end with a step".                                       *)
(* ------------------------------------------------------------------------- *)

(* (a) the front of a list that ends with a step *)
let ENDS_WITH_STEP_FRONT = prove
 (`!m rho.
     monotone_list m rho /\ ends_with_step m rho
     ==> &1 <= m /\ monotone_list (m - &1) (BUTLAST rho) /\
         LENGTH (BUTLAST rho) = LENGTH rho - 1 /\
         LAST (BUTLAST rho) = m - &1`,
  HOLE_TAC);;

(* (b) composites of lists that end with a step, and of one that ends
   with a step after one that repeats at m - 1 *)
let ENDS_WITH_STEP_COMPOSE = prove
 (`(!k m mu rho.
      monotone_list m rho /\ ends_with_step m rho /\
      monotone_list k mu /\ list_length mu = m + &1 /\
      ends_with_step k mu
      ==> ends_with_step k (compose_monotone mu rho) /\
          BUTLAST (compose_monotone mu rho) =
          compose_monotone (BUTLAST mu) (BUTLAST rho)) /\
   (!k m mu rho.
      monotone_list m rho /\ ends_with_step m rho /\
      monotone_list k mu /\ list_length mu = m + &1 /\
      repeats_at mu (num_of_int (m - &1))
      ==> repeats_at (compose_monotone mu rho) (LENGTH rho - 2))`,
  HOLE_TAC);;

(* (c) pi_K repeats at n - 1 when n - 1 is in K, and otherwise ends with
   a step, with front pi_K in dimension n - 1 *)
let DEGENERACY_SURJECTION_STEP = prove
 (`!n k.
     &1 <= n /\ degeneracy_valid n (Dgop k)
     ==> (MEM (n - &1) k
          ==> repeats_at (degeneracy_surjection n (Dgop k))
                (num_of_int (n - &1))) /\
         (~MEM (n - &1) k
          ==> degeneracy_valid (n - &1) (Dgop k) /\
              ends_with_step (n - list_length k)
                (degeneracy_surjection n (Dgop k)) /\
              BUTLAST (degeneracy_surjection n (Dgop k)) =
              degeneracy_surjection (n - &1) (Dgop k))`,
  HOLE_TAC);;

(* (d) the faces delta^i_n with i <= n - 2, and the last edge [m-1, m] *)
let ELEMENTARY_STEPS = prove
 (`(!n i. &2 <= n /\ &0 <= i /\ i <= n - &2
          ==> ends_with_step n (face_monotone n i) /\
              BUTLAST (face_monotone n i) = face_monotone (n - &1) i) /\
   (!m. &1 <= m
        ==> monotone_list m [m - &1; m] /\ ends_with_step m [m - &1; m] /\
            BUTLAST [m - &1; m] = [m - &1])`,
  HOLE_TAC);;

(* (e) a list that ends with a step and misses v *)
let ENDS_WITH_STEP_LOWER = prove
 (`!m rho v.
     monotone_list m rho /\ ends_with_step m rho /\
     &0 <= v /\ v <= m /\ ~MEM v rho
     ==> v <= m - &2 /\ ends_with_step (m - &1) (lower_monotone v rho) /\
         BUTLAST rho =
         compose_monotone (face_monotone (m - &1) v)
           (BUTLAST (lower_monotone v rho))`,
  HOLE_TAC);;

(* (f) the last two faces after a list that ends with a step *)
let ENDS_WITH_STEP_FACES = prove
 (`!m n rho.
     monotone_list m rho /\ ends_with_step m rho /\
     list_length rho = n + &1
     ==> compose_monotone rho (face_monotone n n) =
         compose_monotone (face_monotone m m) (BUTLAST rho) /\
         (&2 <= n /\ ends_with_step (m - &1) (BUTLAST rho)
          ==> compose_monotone rho (face_monotone n (n - &1)) =
              compose_monotone (face_monotone m (m - &1))
                (BUTLAST rho)) /\
         (&2 <= n /\ repeats_at (BUTLAST rho) (num_of_int (n - &2))
          ==> repeats_at (compose_monotone rho (face_monotone n n))
                (num_of_int (n - &2)) /\
              ends_with_step m
                (compose_monotone rho (face_monotone n (n - &1))) /\
              BUTLAST (compose_monotone rho (face_monotone n (n - &1))) =
              compose_monotone (BUTLAST rho)
                (face_monotone (n - &1) (n - &1)))`,
  HOLE_TAC);;

(* (g) a list that repeats at n - 1 has equal last two faces *)
let REPEATS_LAST_FACES = prove
 (`!m n rho.
     monotone_list m rho /\ list_length rho = n + &1 /\ &1 <= n /\
     repeats_at rho (num_of_int (n - &1))
     ==> compose_monotone rho (face_monotone n n) =
         compose_monotone rho (face_monotone n (n - &1))`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Lemma "The twisting of abstract simplices".                               *)
(* ------------------------------------------------------------------------- *)

(* (a) tau of an abstract member is an abstract member *)
let TWIST_MEMBER = prove
 (`!B G tau n a.
     valid_twisting_operator (Twist B G tau) /\ abstract_member B n a /\
     &1 <= n
     ==> abstract_member (group_simplicial_set G) (n - &1)
           (twist (Twist B G tau) n a)`,
  HOLE_TAC);;

(* (b) tau (a . rho) is the unit when rho repeats at n - 1 *)
let TWIST_REPEATS = prove
 (`!B G tau m a rho.
     valid_twisting_operator (Twist B G tau) /\ abstract_member B m a /\
     monotone_list m rho /\ 2 <= LENGTH rho /\
     repeats_at rho (LENGTH rho - 2)
     ==> twist (Twist B G tau) (list_length rho - &1)
           (abstract_action B m a rho) =
         simplicial_unit G (list_length rho - &2)`,
  HOLE_TAC);;

(* (c) tau commutes with the lists that end with a step *)
let TWIST_ACTION = prove
 (`!B G tau m a rho.
     valid_twisting_operator (Twist B G tau) /\ abstract_member B m a /\
     &1 <= m /\ monotone_list m rho /\ ends_with_step m rho
     ==> twist (Twist B G tau) (list_length rho - &1)
           (abstract_action B m a rho) =
         abstract_action (group_simplicial_set G) (m - &1)
           (twist (Twist B G tau) m a) (BUTLAST rho)`,
  HOLE_TAC);;

(* (d) the faces d_i with i <= n - 2, the degeneracies, and the last
   vertex of tau a *)
let TWIST_FACES_DEGENERACIES = prove
 (`!B G tau n a.
     valid_twisting_operator (Twist B G tau) /\ abstract_member B n a /\
     &1 <= n
     ==> (!i. &2 <= n /\ &0 <= i /\ i <= n - &2
              ==> abstract_face (group_simplicial_set G) i (n - &1)
                    (twist (Twist B G tau) n a) =
                  twist (Twist B G tau) (n - &1) (abstract_face B i n a)) /\
         (!m j. degeneracy_valid (m - &1) j /\
                m - degeneracy_length j = n
                ==> twist (Twist B G tau) m (degenerate j a) =
                    degenerate j (twist (Twist B G tau) n a)) /\
         abstract_action (group_simplicial_set G) (n - &1)
           (twist (Twist B G tau) n a) [n - &1] =
         twist (Twist B G tau) (&1)
           (abstract_action B n a [n - &1; n])`,
  HOLE_TAC);;

(* (e) the last twisting identity on abstract simplices:
   tau (d_n a) . d_(n-1) tau a = tau (d_(n-1) a) *)
let TWIST_LAST_FACES = prove
 (`!B G tau n a.
     valid_twisting_operator (Twist B G tau) /\ abstract_member B n a /\
     &2 <= n
     ==> simplicial_product G (n - &2)
           (twist (Twist B G tau) (n - &1) (abstract_face B n n a))
           (abstract_face (group_simplicial_set G) (n - &1) (n - &1)
              (twist (Twist B G tau) n a)) =
         twist (Twist B G tau) (n - &1) (abstract_face B (n - &1) n a)`,
  HOLE_TAC);;
