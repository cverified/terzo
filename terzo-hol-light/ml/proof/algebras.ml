(* ========================================================================= *)
(* The algebra of a simplicial group (blueprint, section "M7", subsection   *)
(* "The algebra of a simplicial group"): valid algebras, shuffle products,  *)
(* the product and the two actions, the linearity of the Alexander-Whitney  *)
(* map and of the Eilenberg-Zilber reduction, the algebra C(G), the         *)
(* naturality of the perturbation lemma and the linearity of the reduction  *)
(* of Brown.                                                                 *)
(* ========================================================================= *)

needs "proof/classifying_sets.ml";;

(* ------------------------------------------------------------------------- *)
(* Definition "Valid algebras".                                              *)
(* ------------------------------------------------------------------------- *)

(* the comment of algebra: the product is a chain map of degree 0 from
   a (x) a to a, and it is associative *)
let valid_algebra = new_recursive_definition algebra_RECURSION
  `valid_algebra (Algb a mu) <=>
     valid_complex a /\ valid_chain_map mu /\
     map_source mu = tensor_product a a /\ map_target mu = a /\
     (!p q r x y z.
        x IN group_carrier (FST (complex_of a) p) /\
        y IN group_carrier (FST (complex_of a) q) /\
        z IN group_carrier (FST (complex_of a) r)
        ==> map_frag mu ((p + q) + r)
              (tensor_frag (p + q) r
                 (map_frag mu (p + q) (tensor_frag p q x y)) z) =
            map_frag mu (p + (q + r))
              (tensor_frag p (q + r) x
                 (map_frag mu (q + r) (tensor_frag q r y z))))`;;

(* ------------------------------------------------------------------------- *)
(* Lemma "Shuffle products".                                                 *)
(* ------------------------------------------------------------------------- *)

(* kappa_m: the additive map from the chains of C(X x Y) of degree n to
   those of C(Z) that sends Gmsm (Crpr u v) to abstract_frag (m n u v) *)
let pair_map_frag = new_definition
  `pair_map_frag (m:int->abstract_simplex->abstract_simplex->
                    abstract_simplex) (n:int) =
     frag_extend (\t. match t with
                        Gmsm x ->
                          (match x with
                             Crpr u v -> abstract_frag (m n u v)
                           | _ -> frag_0)
                      | _ -> frag_0)`;;

(* psi_m = kappa_m o g, with g the shuffle map eilenberg_maclane of X
   and Y *)
let shuffle_map_frag = new_definition
  `shuffle_map_frag X Y m n c =
     pair_map_frag m n
       (map_frag (eilenberg_maclane (tensor_product (chains X) (chains Y))
                    (chains (product_set X Y))) n c)`;;

(* (a) kappa_m on pairs, and kappa_m is a chain map; (b) psi_m on
   tensors of abstract members, and the rule of Leibniz for psi_m *)
let SHUFFLE_PRODUCTS = prove
 (`!X Y Z m.
     valid_simplicial_set X /\ valid_simplicial_set Y /\
     valid_simplicial_set Z /\
     (!n u v. abstract_member X n u /\ abstract_member Y n v
              ==> abstract_member Z n (m n u v)) /\
     (!n u v i. abstract_member X n u /\ abstract_member Y n v /\
                &1 <= n /\ &0 <= i /\ i <= n
                ==> abstract_face Z i n (m n u v) =
                    m (n - &1) (abstract_face X i n u)
                      (abstract_face Y i n v)) /\
     (!n u v j. abstract_member X n u /\ abstract_member Y n v /\
                &0 <= j /\ j <= n
                ==> degenerate_once j (m n u v) =
                    m (n + &1) (degenerate_once j u) (degenerate_once j v))
     ==> (!n u v. abstract_member X n u /\ abstract_member Y n v
                  ==> pair_map_frag m n (pair_frag u v) =
                      abstract_frag (m n u v)) /\
         (!n c. c IN group_carrier
                       (FST (complex_of (chains (product_set X Y))) n)
                ==> pair_map_frag m n c IN
                    group_carrier (FST (complex_of (chains Z)) n) /\
                    SND (complex_of (chains Z)) n (pair_map_frag m n c) =
                    pair_map_frag m (n - &1)
                      (SND (complex_of (chains (product_set X Y))) n c)) /\
         (!p q u v.
            abstract_member X p u /\ abstract_member Y q v
            ==> shuffle_map_frag X Y m (p + q) (tensor_pair_frag p q u v) =
                frag_extend (\(alpha,beta).
                    abstract_frag (m (p + q) (abstract_action X p u alpha)
                                     (abstract_action Y q v beta)))
                  (shuffle_family p q)) /\
         (!p q x y.
            x IN group_carrier (FST (complex_of (chains X)) p) /\
            y IN group_carrier (FST (complex_of (chains Y)) q)
            ==> SND (complex_of (chains Z)) (p + q)
                  (shuffle_map_frag X Y m (p + q) (tensor_frag p q x y)) =
                frag_add
                  (shuffle_map_frag X Y m ((p + q) - &1)
                     (tensor_frag (p - &1) q
                        (SND (complex_of (chains X)) p x) y))
                  (frag_cmul (sign_power p)
                     (shuffle_map_frag X Y m ((p + q) - &1)
                        (tensor_frag p (q - &1) x
                           (SND (complex_of (chains Y)) q y)))))`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Definition "The product and the two actions".                             *)
(* ------------------------------------------------------------------------- *)

(* the components z_1, z_2 of an abstract simplex Absm C (Crpr u v):
   degenerate C u and degenerate C v *)
let product_first = new_definition
  `product_first z =
     match z with
       Absm c x -> (match x with Crpr u v -> degenerate c u | _ -> z)`;;

let product_second = new_definition
  `product_second z =
     match z with
       Absm c x -> (match x with Crpr u v -> degenerate c v | _ -> z)`;;

(* z <| y = product_simplex z_1 (z_2 * y): the group acts on the fibre
   from the right *)
let right_translate = new_definition
  `right_translate g n z y =
     product_simplex (product_first z)
       (simplicial_product g n (product_second z) y)`;;

(* rho: psi_m for X = P = product_set B F, Y = F, Z = P and m the right
   translation, from the chains of C(P) (x) A to those of C(P) *)
let product_action = new_definition
  `product_action g B n c =
     shuffle_map_frag (product_set B (group_simplicial_set g))
       (group_simplicial_set g) (right_translate g) n c`;;

(* R: the additive map from the chains of M (x) A to those of M with
   R ((w (x) x) (x) y) = w (x) (x . y) *)
let module_action = new_definition
  `module_action g =
     frag_extend (\t.
       match t with
         Tnpr (Deg k z) (Deg q y) ->
           (match z with
              Tnpr (Deg r w) (Deg s x) ->
                tensor_frag r (s + q) (frag_of w)
                  (map_frag (algebra_product
                               (simplicial_group_algebra g
                                  (chains (group_simplicial_set g))))
                     (s + q) (tensor_frag s q (frag_of x) (frag_of y)))
            | _ -> frag_0)
       | _ -> frag_0)`;;

(* ------------------------------------------------------------------------- *)
(* Lemma "The product and the actions".                                      *)
(* ------------------------------------------------------------------------- *)

(* (a) the product of C(G) is a valid chain map, given on abstract
   members by the shuffles, with the unit e of degree 0 *)
let GROUP_ALGEBRA_PRODUCT = prove
 (`!g. valid_simplicial_group g
       ==> valid_chain_map
             (algebra_product (simplicial_group_algebra g
                (chains (group_simplicial_set g)))) /\
           map_source
             (algebra_product (simplicial_group_algebra g
                (chains (group_simplicial_set g)))) =
           tensor_product (chains (group_simplicial_set g))
             (chains (group_simplicial_set g)) /\
           map_target
             (algebra_product (simplicial_group_algebra g
                (chains (group_simplicial_set g)))) =
           chains (group_simplicial_set g) /\
           (!p q u v.
              abstract_member (group_simplicial_set g) p u /\
              abstract_member (group_simplicial_set g) q v
              ==> map_frag (algebra_product (simplicial_group_algebra g
                             (chains (group_simplicial_set g))))
                    (p + q) (tensor_pair_frag p q u v) =
                  frag_extend (\(alpha,beta).
                      abstract_frag
                        (simplicial_product g (p + q)
                           (abstract_action (group_simplicial_set g) p u
                              alpha)
                           (abstract_action (group_simplicial_set g) q v
                              beta)))
                    (shuffle_family p q)) /\
           (!q x. x IN group_carrier
                         (FST (complex_of (chains (group_simplicial_set g)))
                            q)
                  ==> map_frag (algebra_product (simplicial_group_algebra g
                                 (chains (group_simplicial_set g))))
                        (&0 + q)
                        (tensor_frag (&0) q
                           (frag_of (Gmsm (base_point
                                             (group_simplicial_set g))))
                           x) = x)`,
  HOLE_TAC);;

(* (b) rho on a pair and an abstract member *)
let PRODUCT_ACTION_PAIRS = prove
 (`!g B p q u v y.
     valid_simplicial_group g /\ valid_simplicial_set B /\
     abstract_member B p u /\
     abstract_member (group_simplicial_set g) p v /\
     abstract_member (group_simplicial_set g) q y
     ==> product_action g B (p + q)
           (tensor_frag p q (pair_frag u v) (abstract_frag y)) =
         frag_extend (\(alpha,beta).
             pair_frag (abstract_action B p u alpha)
               (simplicial_product g (p + q)
                  (abstract_action (group_simplicial_set g) p v alpha)
                  (abstract_action (group_simplicial_set g) q y beta)))
           (shuffle_family p q)`,
  HOLE_TAC);;

(* (c) the rule of Leibniz for rho, for the differential of the chains
   of the product and for that of the twisted product; so rho commutes
   with the twisting perturbation *)
let PRODUCT_ACTION_DERIVATION = prove
 (`!B g tau k q z y.
     valid_twisting_operator (Twist B g tau) /\
     z IN group_carrier
            (FST (complex_of (chains (product_set B
                                        (group_simplicial_set g)))) k) /\
     y IN group_carrier (FST (complex_of (chains (group_simplicial_set g)))
                           q)
     ==> SND (complex_of (chains (product_set B (group_simplicial_set g))))
           (k + q) (product_action g B (k + q) (tensor_frag k q z y)) =
         frag_add
           (product_action g B ((k + q) - &1)
              (tensor_frag (k - &1) q
                 (SND (complex_of (chains (product_set B
                                             (group_simplicial_set g))))
                    k z) y))
           (frag_cmul (sign_power k)
              (product_action g B ((k + q) - &1)
                 (tensor_frag k (q - &1) z
                    (SND (complex_of (chains (group_simplicial_set g))) q
                       y)))) /\
         SND (complex_of (chains (twisted_product (Twist B g tau))))
           (k + q) (product_action g B (k + q) (tensor_frag k q z y)) =
         frag_add
           (product_action g B ((k + q) - &1)
              (tensor_frag (k - &1) q
                 (SND (complex_of (chains (twisted_product
                                             (Twist B g tau)))) k z) y))
           (frag_cmul (sign_power k)
              (product_action g B ((k + q) - &1)
                 (tensor_frag k (q - &1) z
                    (SND (complex_of (chains (group_simplicial_set g))) q
                       y)))) /\
         map_frag (twisting_perturbation (Twist B g tau)
                     (chains (product_set B (group_simplicial_set g))))
           (k + q) (product_action g B (k + q) (tensor_frag k q z y)) =
         product_action g B ((k + q) - &1)
           (tensor_frag (k - &1) q
              (map_frag (twisting_perturbation (Twist B g tau)
                           (chains (product_set B
                                      (group_simplicial_set g)))) k z) y)`,
  HOLE_TAC);;

(* (d) the rule of Leibniz for R *)
let MODULE_ACTION_DERIVATION = prove
 (`!g B k q z y.
     valid_simplicial_group g /\ valid_simplicial_set B /\
     z IN group_carrier
            (FST (complex_of (tensor_product (chains B)
                                (chains (group_simplicial_set g)))) k) /\
     y IN group_carrier (FST (complex_of (chains (group_simplicial_set g)))
                           q)
     ==> SND (complex_of (tensor_product (chains B)
                            (chains (group_simplicial_set g))))
           (k + q) (module_action g (tensor_frag k q z y)) =
         frag_add
           (module_action g
              (tensor_frag (k - &1) q
                 (SND (complex_of (tensor_product (chains B)
                                     (chains (group_simplicial_set g)))) k z)
                 y))
           (frag_cmul (sign_power k)
              (module_action g
                 (tensor_frag k (q - &1) z
                    (SND (complex_of (chains (group_simplicial_set g))) q
                       y))))`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Lemma "The Alexander-Whitney map is linear".                              *)
(* ------------------------------------------------------------------------- *)

(* f rho (z (x) y) = R (f z (x) y), with f the Alexander-Whitney map of B
   and F (the identity of operators of the blueprint is proved on the
   way) *)
let ALEXANDER_WHITNEY_LINEAR = prove
 (`!g B k q z y.
     valid_simplicial_group g /\ valid_simplicial_set B /\
     z IN group_carrier
            (FST (complex_of (chains (product_set B
                                        (group_simplicial_set g)))) k) /\
     y IN group_carrier (FST (complex_of (chains (group_simplicial_set g)))
                           q)
     ==> map_frag (alexander_whitney B (group_simplicial_set g)
                     (chains (product_set B (group_simplicial_set g)))
                     (tensor_product (chains B)
                        (chains (group_simplicial_set g))))
           (k + q) (product_action g B (k + q) (tensor_frag k q z y)) =
         module_action g
           (tensor_frag k q
              (map_frag (alexander_whitney B (group_simplicial_set g)
                           (chains (product_set B (group_simplicial_set g)))
                           (tensor_product (chains B)
                              (chains (group_simplicial_set g)))) k z)
              y)`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Lemma "The Eilenberg-Zilber reduction is linear" (with Lemma "Triples    *)
(* with a common repeat" on the way).                                        *)
(* ------------------------------------------------------------------------- *)

(* (a) h rho (g z' (x) y) = 0 and h rho (h z (x) y) = 0; (b) rho (g z'
   (x) y) = g R (z' (x) y); (c) h rho (z (x) y) = rho (h z (x) y), with
   the maps g and h of the Eilenberg-Zilber reduction of B and F *)
let EILENBERG_ZILBER_LINEAR = prove
 (`!g B k q z z' y.
     valid_simplicial_group g /\ valid_simplicial_set B /\
     z IN group_carrier
            (FST (complex_of (chains (product_set B
                                        (group_simplicial_set g)))) k) /\
     z' IN group_carrier
             (FST (complex_of (tensor_product (chains B)
                                 (chains (group_simplicial_set g)))) k) /\
     y IN group_carrier (FST (complex_of (chains (group_simplicial_set g)))
                           q)
     ==> map_frag (shih_homotopy B (group_simplicial_set g)
                     (chains (product_set B (group_simplicial_set g))))
           (k + q)
           (product_action g B (k + q)
              (tensor_frag k q
                 (map_frag (eilenberg_maclane
                              (tensor_product (chains B)
                                 (chains (group_simplicial_set g)))
                              (chains (product_set B
                                         (group_simplicial_set g)))) k z')
                 y)) = frag_0 /\
         map_frag (shih_homotopy B (group_simplicial_set g)
                     (chains (product_set B (group_simplicial_set g))))
           ((k + &1) + q)
           (product_action g B ((k + &1) + q)
              (tensor_frag (k + &1) q
                 (map_frag (shih_homotopy B (group_simplicial_set g)
                              (chains (product_set B
                                         (group_simplicial_set g)))) k z)
                 y)) = frag_0 /\
         product_action g B (k + q)
           (tensor_frag k q
              (map_frag (eilenberg_maclane
                           (tensor_product (chains B)
                              (chains (group_simplicial_set g)))
                           (chains (product_set B
                                      (group_simplicial_set g)))) k z')
              y) =
         map_frag (eilenberg_maclane
                     (tensor_product (chains B)
                        (chains (group_simplicial_set g)))
                     (chains (product_set B (group_simplicial_set g))))
           (k + q) (module_action g (tensor_frag k q z' y)) /\
         map_frag (shih_homotopy B (group_simplicial_set g)
                     (chains (product_set B (group_simplicial_set g))))
           (k + q) (product_action g B (k + q) (tensor_frag k q z y)) =
         product_action g B ((k + &1) + q)
           (tensor_frag (k + &1) q
              (map_frag (shih_homotopy B (group_simplicial_set g)
                           (chains (product_set B
                                      (group_simplicial_set g)))) k z)
              y)`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Theorem "The algebra of a simplicial group".                              *)
(* ------------------------------------------------------------------------- *)

(* C(G) with the product of simplicial_group_algebra is a valid algebra,
   and R (R (z' (x) y) (x) y') = R (z' (x) (y . y')) *)
let VALID_SIMPLICIAL_GROUP_ALGEBRA = prove
 (`!g. valid_simplicial_group g
       ==> valid_algebra (simplicial_group_algebra g
                            (chains (group_simplicial_set g))) /\
           (!B k q r z y y'.
              valid_simplicial_set B /\
              z IN group_carrier
                     (FST (complex_of (tensor_product (chains B)
                        (chains (group_simplicial_set g)))) k) /\
              y IN group_carrier
                     (FST (complex_of (chains (group_simplicial_set g))) q)
                /\
              y' IN group_carrier
                      (FST (complex_of (chains (group_simplicial_set g))) r)
              ==> module_action g
                    (tensor_frag (k + q) r
                       (module_action g (tensor_frag k q z y)) y') =
                  module_action g
                    (tensor_frag k (q + r) z
                       (map_frag (algebra_product
                                    (simplicial_group_algebra g
                                       (chains (group_simplicial_set g))))
                          (q + r) (tensor_frag q r y y'))))`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Lemma "The perturbation lemma is natural".                                *)
(* ------------------------------------------------------------------------- *)

(* additive maps rho of the chains of c and R of those of d, raising the
   degree by q, that commute with F, G, H and the perturbation commute
   with Phi and with the maps of the basic perturbation lemma (as
   VALID_BASIC_PERTURBATION_LEMMA_WITH_TOP gives them on the carriers) *)
let PERTURBATION_NATURAL = prove
 (`!c d f g h dl b rho R q.
     valid_reduction (Rdct c d f g h) /\
     valid_perturbation (Rdct c d f g h) (Pert dl b) /\
     (!n x. x IN group_carrier (FST (complex_of c) n)
            ==> rho n x IN group_carrier (FST (complex_of c) (n + q))) /\
     (!n x y. rho n (frag_sub x y) = frag_sub (rho n x) (rho n y)) /\
     (!n x. x IN group_carrier (FST (complex_of d) n)
            ==> R n x IN group_carrier (FST (complex_of d) (n + q))) /\
     (!n x y. R n (frag_sub x y) = frag_sub (R n x) (R n y)) /\
     (!n x. x IN group_carrier (FST (complex_of c) n)
            ==> map_frag f (n + q) (rho n x) = R n (map_frag f n x)) /\
     (!n x. x IN group_carrier (FST (complex_of d) n)
            ==> rho n (map_frag g n x) = map_frag g (n + q) (R n x)) /\
     (!n x. x IN group_carrier (FST (complex_of c) n)
            ==> map_frag h (n + q) (rho n x) =
                rho (n + &1) (map_frag h n x)) /\
     (!n x. x IN group_carrier (FST (complex_of c) n)
            ==> map_frag dl (n + q) (rho n x) =
                rho (n - &1) (map_frag dl n x))
     ==> (!n x. x IN group_carrier (FST (complex_of c) n)
                ==> map_frag (perturbation_sigma c h dl b) (n + q)
                      (rho n x) =
                    rho n (map_frag (perturbation_sigma c h dl b) n x)) /\
         (!n x. x IN group_carrier (FST (complex_of c) n)
                ==> frag_sub (map_frag f (n + q) (rho n x))
                      (map_frag f (n + q) (map_frag dl ((n + q) + &1)
                         (map_frag (perturbation_sigma c h dl b)
                            ((n + q) + &1)
                            (map_frag h (n + q) (rho n x))))) =
                    R n (frag_sub (map_frag f n x)
                           (map_frag f n (map_frag dl (n + &1)
                              (map_frag (perturbation_sigma c h dl b)
                                 (n + &1) (map_frag h n x)))))) /\
         (!n x. x IN group_carrier (FST (complex_of d) n)
                ==> rho n (frag_sub (map_frag g n x)
                             (map_frag h (n - &1) (map_frag dl n
                                (map_frag (perturbation_sigma c h dl b) n
                                   (map_frag g n x))))) =
                    frag_sub (map_frag g (n + q) (R n x))
                      (map_frag h ((n + q) - &1) (map_frag dl (n + q)
                         (map_frag (perturbation_sigma c h dl b) (n + q)
                            (map_frag g (n + q) (R n x)))))) /\
         (!n x. x IN group_carrier (FST (complex_of c) n)
                ==> frag_sub (map_frag h (n + q) (rho n x))
                      (map_frag h (n + q) (map_frag dl ((n + q) + &1)
                         (map_frag (perturbation_sigma c h dl b)
                            ((n + q) + &1)
                            (map_frag h (n + q) (rho n x))))) =
                    rho (n + &1)
                      (frag_sub (map_frag h n x)
                         (map_frag h n (map_frag dl (n + &1)
                            (map_frag (perturbation_sigma c h dl b)
                               (n + &1) (map_frag h n x)))))) /\
         (!n x. x IN group_carrier (FST (complex_of d) n)
                ==> map_frag f ((n + q) - &1) (map_frag dl (n + q)
                      (map_frag (perturbation_sigma c h dl b) (n + q)
                         (map_frag g (n + q) (R n x)))) =
                    R (n - &1)
                      (map_frag f (n - &1) (map_frag dl n
                         (map_frag (perturbation_sigma c h dl b) n
                            (map_frag g n x)))))`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Corollary "The reduction of Brown is linear".                             *)
(* ------------------------------------------------------------------------- *)

(* the maps of the reduction of Brown on the carriers are those of the
   basic perturbation lemma (the proof of VALID_TWISTED_EILENBERG_ZILBER)
   for the Eilenberg-Zilber reduction and the twisting perturbation *)
let TWISTED_EILENBERG_ZILBER_MAPS = prove
 (`!B g tau.
     valid_twisting_operator (Twist B g tau)
     ==> ?r dl.
           twisted_eilenberg_zilber (Twist B g tau)
             (tensor_product (chains B) (chains (group_simplicial_set g))) =
           (r,Pert dl left_degree_bound) /\
           (!n x.
              x IN group_carrier (FST (complex_of
                     (chains (product_set B (group_simplicial_set g)))) n)
              ==> map_frag (reduction_f r) n x =
                  frag_sub
                    (map_frag (alexander_whitney B (group_simplicial_set g)
                       (chains (product_set B (group_simplicial_set g)))
                       (tensor_product (chains B)
                          (chains (group_simplicial_set g)))) n x)
                    (map_frag (alexander_whitney B (group_simplicial_set g)
                       (chains (product_set B (group_simplicial_set g)))
                       (tensor_product (chains B)
                          (chains (group_simplicial_set g)))) n
                       (map_frag (twisting_perturbation (Twist B g tau)
                          (chains (product_set B (group_simplicial_set g))))
                          (n + &1)
                          (map_frag (perturbation_sigma
                             (chains (product_set B (group_simplicial_set g)))
                             (shih_homotopy B (group_simplicial_set g)
                                (chains (product_set B
                                   (group_simplicial_set g))))
                             (twisting_perturbation (Twist B g tau)
                                (chains (product_set B
                                   (group_simplicial_set g))))
                             base_dimension_bound) (n + &1)
                             (map_frag (shih_homotopy B
                                (group_simplicial_set g)
                                (chains (product_set B
                                   (group_simplicial_set g)))) n x))))) /\
           (!n x.
              x IN group_carrier (FST (complex_of
                     (tensor_product (chains B)
                        (chains (group_simplicial_set g)))) n)
              ==> map_frag (reduction_g r) n x =
                  frag_sub
                    (map_frag (eilenberg_maclane
                       (tensor_product (chains B)
                          (chains (group_simplicial_set g)))
                       (chains (product_set B (group_simplicial_set g)))) n
                       x)
                    (map_frag (shih_homotopy B (group_simplicial_set g)
                       (chains (product_set B (group_simplicial_set g))))
                       (n - &1)
                       (map_frag (twisting_perturbation (Twist B g tau)
                          (chains (product_set B (group_simplicial_set g))))
                          n
                          (map_frag (perturbation_sigma
                             (chains (product_set B (group_simplicial_set g)))
                             (shih_homotopy B (group_simplicial_set g)
                                (chains (product_set B
                                   (group_simplicial_set g))))
                             (twisting_perturbation (Twist B g tau)
                                (chains (product_set B
                                   (group_simplicial_set g))))
                             base_dimension_bound) n
                             (map_frag (eilenberg_maclane
                                (tensor_product (chains B)
                                   (chains (group_simplicial_set g)))
                                (chains (product_set B
                                   (group_simplicial_set g)))) n x))))) /\
           (!n x.
              x IN group_carrier (FST (complex_of
                     (chains (product_set B (group_simplicial_set g)))) n)
              ==> map_frag (reduction_h r) n x =
                  frag_sub
                    (map_frag (shih_homotopy B (group_simplicial_set g)
                       (chains (product_set B (group_simplicial_set g)))) n
                       x)
                    (map_frag (shih_homotopy B (group_simplicial_set g)
                       (chains (product_set B (group_simplicial_set g)))) n
                       (map_frag (twisting_perturbation (Twist B g tau)
                          (chains (product_set B (group_simplicial_set g))))
                          (n + &1)
                          (map_frag (perturbation_sigma
                             (chains (product_set B (group_simplicial_set g)))
                             (shih_homotopy B (group_simplicial_set g)
                                (chains (product_set B
                                   (group_simplicial_set g))))
                             (twisting_perturbation (Twist B g tau)
                                (chains (product_set B
                                   (group_simplicial_set g))))
                             base_dimension_bound) (n + &1)
                             (map_frag (shih_homotopy B
                                (group_simplicial_set g)
                                (chains (product_set B
                                   (group_simplicial_set g)))) n x))))) /\
           (!n x.
              x IN group_carrier (FST (complex_of
                     (tensor_product (chains B)
                        (chains (group_simplicial_set g)))) n)
              ==> map_frag dl n x =
                  map_frag (alexander_whitney B (group_simplicial_set g)
                    (chains (product_set B (group_simplicial_set g)))
                    (tensor_product (chains B)
                       (chains (group_simplicial_set g)))) (n - &1)
                    (map_frag (twisting_perturbation (Twist B g tau)
                       (chains (product_set B (group_simplicial_set g)))) n
                       (map_frag (perturbation_sigma
                          (chains (product_set B (group_simplicial_set g)))
                          (shih_homotopy B (group_simplicial_set g)
                             (chains (product_set B
                                (group_simplicial_set g))))
                          (twisting_perturbation (Twist B g tau)
                             (chains (product_set B
                                (group_simplicial_set g))))
                          base_dimension_bound) n
                          (map_frag (eilenberg_maclane
                             (tensor_product (chains B)
                                (chains (group_simplicial_set g)))
                             (chains (product_set B
                                (group_simplicial_set g)))) n x))))`,
  HOLE_TAC);;

(* f' rho (z (x) y) = R (f' z (x) y), rho (g' z' (x) y) = g' R (z' (x) y),
   h' rho (z (x) y) = rho (h' z (x) y) and dl R (z' (x) y) = R (dl z' (x)
   y), for the reduction (f', g', h') of Brown and its perturbation dl *)
let BROWN_LINEAR = prove
 (`!B g tau r dl k q z z' y.
     valid_twisting_operator (Twist B g tau) /\
     twisted_eilenberg_zilber (Twist B g tau)
       (tensor_product (chains B) (chains (group_simplicial_set g))) =
     (r,Pert dl left_degree_bound) /\
     z IN group_carrier
            (FST (complex_of (chains (product_set B
                                        (group_simplicial_set g)))) k) /\
     z' IN group_carrier
             (FST (complex_of (tensor_product (chains B)
                                 (chains (group_simplicial_set g)))) k) /\
     y IN group_carrier (FST (complex_of (chains (group_simplicial_set g)))
                           q)
     ==> map_frag (reduction_f r) (k + q)
           (product_action g B (k + q) (tensor_frag k q z y)) =
         module_action g (tensor_frag k q (map_frag (reduction_f r) k z) y)
         /\
         product_action g B (k + q)
           (tensor_frag k q (map_frag (reduction_g r) k z') y) =
         map_frag (reduction_g r) (k + q)
           (module_action g (tensor_frag k q z' y)) /\
         map_frag (reduction_h r) (k + q)
           (product_action g B (k + q) (tensor_frag k q z y)) =
         product_action g B ((k + &1) + q)
           (tensor_frag (k + &1) q (map_frag (reduction_h r) k z) y) /\
         map_frag dl (k + q) (module_action g (tensor_frag k q z' y)) =
         module_action g (tensor_frag (k - &1) q (map_frag dl k z') y)`,
  HOLE_TAC);;
