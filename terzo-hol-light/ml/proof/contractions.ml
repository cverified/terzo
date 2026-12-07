(* ========================================================================= *)
(* The contraction of the total space X x_tau G X (blueprint, section       *)
(* "M8", subsection "The contraction of the total space"): low degrees,     *)
(* the homotopy h_tilde of the decalage, the map h_hat of Kenzo, and the    *)
(* contraction chi of the chains of the twisted product and chi' of the     *)
(* twisted tensor product.                                                   *)
(*                                                                           *)
(* Notation of the statements: X is a valid simplicial set that is reduced  *)
(* and has no members of dimension 1 (the setting of the subsection), G is  *)
(* loop_group X with the simplicial set F = group_simplicial_set G, t is    *)
(* canonical_twisting X G, T = twisted_product t, C = chains X, A = chains  *)
(* F, M = tensor_product C A, and twisted_eilenberg_zilber t M =            *)
(* (r,Pert dl bb), so that reduction_bottom r is M_t and reduction_top r    *)
(* is chains T.  b_n is degenerate_base_point X n, and mu_i is the list     *)
(* 0, ..., i, n+1, ..., n+1 of length n + 2.                                *)
(* ========================================================================= *)

needs "proof/cobar.ml";;
needs "port/loop_spaces.ml";;

type_invention_error := true;;
prioritize_int ();;

(* ------------------------------------------------------------------------- *)
(* Lemma "Low degrees".                                                      *)
(* ------------------------------------------------------------------------- *)

(* Lemma looplow, bp-m8.tex: C has the one generator * in degree 0 and
   none in degree 1; A has the one generator e in degree 0 and no
   differential in degree 1; M and M_t have the one generator u_0 = * (x)
   e in degree 0, none in negative degrees, and no differential in degree
   1; dl ( * (x) x) = 0 for every chain x of A (of degree n); and chains T
   has the one generator (b_0, e_0) in degree 0, the generator of the
   chain pair_frag b_0 e_0 *)
let LOOP_LOW_DEGREES = prove
 (`!X r dl bb.
     valid_simplicial_set X /\ reduced_simplicial_set X /\
     (!x. ~simplicial_member X (&1) x) /\
     twisted_eilenberg_zilber (canonical_twisting X (loop_group X))
       (tensor_product (chains X)
          (chains (group_simplicial_set (loop_group X)))) =
     (r,Pert dl bb)
     ==> (!x. complex_member (chains X) (&0) x <=>
              x = Gmsm (base_point X)) /\
         (!x. ~complex_member (chains X) (&1) x) /\
         (!x. complex_member (chains (group_simplicial_set
           (loop_group X)))
                (&0) x <=>
              x = Gmsm (Loop [])) /\
         degree_one_cycles (chains (group_simplicial_set
           (loop_group X))) /\
         (!x. complex_member
                (tensor_product (chains X)
                   (chains (group_simplicial_set (loop_group
                     X)))) (&0) x
              <=> x = Tnpr (Deg (&0) (Gmsm (base_point X)))
                        (Deg (&0) (Gmsm (Loop [])))) /\
         (!n x. complex_member
                  (tensor_product (chains X)
                     (chains (group_simplicial_set (loop_group X)))) n x
                ==> &0 <= n) /\
         degree_one_cycles
           (tensor_product (chains X)
              (chains (group_simplicial_set (loop_group X)))) /\
         (!x. complex_member (reduction_bottom r) (&0) x
              <=> x = Tnpr (Deg (&0) (Gmsm (base_point X)))
                        (Deg (&0) (Gmsm (Loop [])))) /\
         (!n x. complex_member (reduction_bottom r) n x ==> &0 <= n) /\
         degree_one_cycles (reduction_bottom r) /\
         (!n z. z IN group_carrier
                       (FST (complex_of (chains (group_simplicial_set
                                                   (loop_group X)))) n)
                ==> map_frag dl n
                      (tensor_frag (&0) n (frag_of (Gmsm
                        (base_point X)))
                         z) = frag_0) /\
         (!x. complex_member
                (chains (twisted_product
                           (canonical_twisting X (loop_group
                             X)))) (&0) x
              <=> frag_of x =
                  pair_frag (degenerate_base_point X (&0))
                    (simplicial_unit (loop_group X) (&0)))`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Definition "The homotopy of the decalage".                                *)
(* ------------------------------------------------------------------------- *)

(* Definition tilde, bp-m8.tex: h_tilde (y, g) = sum_(i=0)^n (-1)^(i+1)
   (y . mu_i, s_i g) for abstract members y of X of dimension n + 1 and
   g of F of dimension n, a chain of degree n + 1 of chains T *)
let tilde_frag = new_definition
  `tilde_frag X n y g =
     ITLIST (\i c. frag_add
                     (frag_cmul (sign_power (i + &1))
                        (pair_frag
                           (abstract_action X (n + &1) y
                              (list_init (n + &2)
                                 (\k. if k <= i then k else n + &1)))
                           (degenerate_once i g)))
                     c)
            (list_init (n + &1) (\i. i)) frag_0`;;

(* Definition tilde, bp-m8.tex: the group generated by the tilde terms
   of dimension n + 1, the chains (y . mu_i, s_i g) for abstract members
   y of X of dimension n + 1 and g of F of dimension n and 0 <= i <= n:
   as the tilde terms are generators or 0, the chains whose support
   consists of tilde terms *)
let tilde_terms = new_definition
  `tilde_terms X n =
     {c:generator frag |
        !t. t IN frag_support c
            ==> ?y g i. abstract_member X (n + &1) y /\
                        abstract_member
                          (group_simplicial_set (loop_group X)) n g /\
                        &0 <= i /\ i <= n /\
                        frag_of t =
                        pair_frag
                          (abstract_action X (n + &1) y
                             (list_init (n + &2)
                                (\k. if k <= i then k else n + &1)))
                          (degenerate_once i g)}`;;

(* ------------------------------------------------------------------------- *)
(* Lemma "The homotopy h_tilde".                                             *)
(* ------------------------------------------------------------------------- *)

(* Lemma tilde (a), bp-m8.tex: contraction_tilde for y and g is a valid
   combination of chains T of degree n + 1 with the chain h_tilde (y,
   g) *)
let CONTRACTION_TILDE_FRAG = prove
 (`!X n y g.
     valid_simplicial_set X /\ reduced_simplicial_set X /\
     (!x. ~simplicial_member X (&1) x) /\
     abstract_member X (n + &1) y /\
     abstract_member (group_simplicial_set (loop_group X)) n g
     ==> combination_in
           (complex_member (chains (twisted_product
                                      (canonical_twisting X
                                         (loop_group X)))))
           (n + &1) (contraction_tilde X n y g) /\
         chain_of (contraction_tilde X n y g) = tilde_frag X n y g`,
  HOLE_TAC);;

(* Lemma tilde (b), bp-m8.tex: d h_tilde (y, g) + sum_m (-1)^m h_tilde
   (d_m y, d_m g) = (d_(n+1) y, tau_(n+1) (y) * g) - (b_n, g), the sum
   absent for n = 0 *)
let TILDE_FRAG_BOUNDARY = prove
 (`!X n y g.
     valid_simplicial_set X /\ reduced_simplicial_set X /\
     (!x. ~simplicial_member X (&1) x) /\
     abstract_member X (n + &1) y /\
     abstract_member (group_simplicial_set (loop_group X)) n g
     ==> frag_add
           (SND (complex_of (chains (twisted_product
                                       (canonical_twisting X
                                          (loop_group X)))))
              (n + &1) (tilde_frag X n y g))
           (if n = &0 then frag_0
            else ITLIST (\m c. frag_add
                                 (frag_cmul (sign_power m)
                                    (tilde_frag X (n - &1)
                                       (abstract_face X m (n + &1) y)
                                       (abstract_face
                                          (group_simplicial_set
                                             (loop_group X)) m n g)))
                                 c)
                        (list_init (n + &1) (\m. m)) frag_0) =
         frag_sub
           (pair_frag (abstract_face X (n + &1) (n + &1) y)
              (simplicial_product (loop_group X) n
                 (twist (canonical_twisting X (loop_group X))
                   (n + &1) y)
                 g))
           (pair_frag (degenerate_base_point X n) g)`,
  HOLE_TAC);;

(* Lemma tilde (c), bp-m8.tex: h_tilde (s_j y_0, s_j g_0) = 0 for
   abstract members y_0, g_0 of the dimensions n and n - 1 and 0 <= j <=
   n - 1; so h_tilde (s_n x, g) = 0 when the abstract members x and g of
   dimension n have a common degeneracy index *)
let TILDE_FRAG_DEGENERATE = prove
 (`!X n.
     valid_simplicial_set X /\ reduced_simplicial_set X /\
     (!x. ~simplicial_member X (&1) x)
     ==> (!y0 g0 j.
            abstract_member X n y0 /\
            abstract_member (group_simplicial_set (loop_group
              X)) (n - &1)
              g0 /\
            &0 <= j /\ j <= n - &1
            ==> tilde_frag X n (degenerate_once j y0)
                  (degenerate_once j g0) = frag_0) /\
         (!x g. abstract_member X n x /\
                abstract_member (group_simplicial_set
                  (loop_group X)) n g /\
                (?i. MEM i (degeneracy_indices (absm_degeneracy x)) /\
                     MEM i (degeneracy_indices (absm_degeneracy g)))
                ==> tilde_frag X n (degenerate_once n x) g = frag_0)`,
  HOLE_TAC);;

(* Lemma tilde (d), bp-m8.tex: for a tilde term (u, v) of dimension n + 1,
   u = y . mu_i and v = s_i g, h_tilde (s_(n+1) u, v) = 0 *)
let TILDE_FRAG_TILDE_TERM = prove
 (`!X n y g i.
     valid_simplicial_set X /\ reduced_simplicial_set X /\
     (!x. ~simplicial_member X (&1) x) /\
     abstract_member X (n + &1) y /\
     abstract_member (group_simplicial_set (loop_group X)) n g /\
     &0 <= i /\ i <= n
     ==> tilde_frag X (n + &1)
           (degenerate_once (n + &1)
              (abstract_action X (n + &1) y
                 (list_init (n + &2) (\k. if k <= i then k
                   else n + &1))))
           (degenerate_once i g) = frag_0`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* The map h_hat.                                                            *)
(* ------------------------------------------------------------------------- *)

(* running text before Lemma hat, bp-m8.tex: h_hat (g) for an abstract
   member g of F of dimension n: 0 when g is
   degenerate, and the chain of contraction_hat for the word l when g =
   Absm (Dgop []) (Loop l) *)
let hat_frag = new_definition
  `hat_frag X n g =
     if abstract_is_degenerate g then frag_0
     else chain_of (contraction_hat X n (loop_letters g))`;;

(* ------------------------------------------------------------------------- *)
(* Lemma "The map h_hat".                                                    *)
(* ------------------------------------------------------------------------- *)

(* Lemma hat (a), bp-m8.tex: h_hat (g) is the chain of a valid
   combination of chains T of degree n + 1 (the recursion of
   contraction_hat and contraction_pair ends by the definition), and it
   lies in the group of the tilde terms *)
let HAT_FRAG_TERMS = prove
 (`!X n g.
     valid_simplicial_set X /\ reduced_simplicial_set X /\
     (!x. ~simplicial_member X (&1) x) /\
     abstract_member (group_simplicial_set (loop_group X)) n g
     ==> (~abstract_is_degenerate g
          ==> combination_in
                (complex_member (chains (twisted_product
                                           (canonical_twisting X
                                              (loop_group X)))))
                (n + &1) (contraction_hat X n (loop_letters g))) /\
         hat_frag X n g IN tilde_terms X n`,
  HOLE_TAC);;

(* Lemma hat (a), bp-m8.tex: h_hat (e_n) = 0, for the dimensions n >= 0
   in which e_n is a member *)
let HAT_FRAG_UNIT = prove
 (`!X n.
     valid_simplicial_set X /\ reduced_simplicial_set X /\
     (!x. ~simplicial_member X (&1) x) /\ &0 <= n
     ==> hat_frag X n (simplicial_unit (loop_group X) n) = frag_0`,
  HOLE_TAC);;

(* Lemma hat (a), bp-m8.tex: for a non-degenerate g with a word that is
   not empty, with the first letter a to the power e and the rest g' as
   in LOOP_GROUP_GENERATED (Theorem canonical (b)), and a' = s_n d_(n+1)
   a: h_hat (g) = h_hat (g') + h_tilde (a, g') - h_tilde (a', g) if g =
   tau_(n+1) (a) * g' (e > 0), and h_hat (g) = h_hat (g') + h_tilde (a',
   g') - h_tilde (a, g) if g = tau_(n+1) (a)^-1 * g' (e < 0) *)
let HAT_FRAG_RECURSION = prove
 (`!X n g a e r.
     valid_simplicial_set X /\ reduced_simplicial_set X /\
     (!x. ~simplicial_member X (&1) x) /\
     abstract_member (group_simplicial_set (loop_group X)) n g /\
     ~abstract_is_degenerate g /\ loop_word g = CONS (a,e) r
     ==> (&0 < e
          ==> hat_frag X n g =
              frag_sub
                (frag_add
                   (hat_frag X n
                      (normalize_loop n
                         (if e = &1 then r else CONS (a,e - &1) r)))
                   (tilde_frag X n a
                      (normalize_loop n
                         (if e = &1 then r else CONS (a,e - &1) r))))
                (tilde_frag X n
                   (degenerate_once n
                      (abstract_face X (n + &1) (n + &1) a)) g)) /\
         (e < &0
          ==> hat_frag X n g =
              frag_sub
                (frag_add
                   (hat_frag X n
                      (normalize_loop n
                         (if e = -- &1 then r else CONS (a,e + &1) r)))
                   (tilde_frag X n
                      (degenerate_once n
                         (abstract_face X (n + &1) (n + &1) a))
                      (normalize_loop n
                         (if e = -- &1 then r else CONS (a,e + &1) r))))
                (tilde_frag X n a g))`,
  HOLE_TAC);;

(* Lemma hat (a), bp-m8.tex: contraction_pair, for abstract members x of
   X and g of F of dimension n, has the chain h_hat (g) + h_tilde (s_n x,
   g).  ISSUE: that contraction_pair is a valid combination of chains T
   of degree n + 1 is not in the statement of Lemma hat (a), only in its
   proof (its values are sums of values of contraction_tilde); the proof
   of Theorem loopcontraction (a) uses it ("the value of
   contraction_pair, a valid combination with the chain of Lemma
   hat(a)"), so it is added here as a conjunct *)
let CONTRACTION_PAIR_FRAG = prove
 (`!X n x g.
     valid_simplicial_set X /\ reduced_simplicial_set X /\
     (!x. ~simplicial_member X (&1) x) /\
     abstract_member X n x /\
     abstract_member (group_simplicial_set (loop_group X)) n g
     ==> combination_in
           (complex_member (chains (twisted_product
                                      (canonical_twisting X
                                         (loop_group X)))))
           (n + &1) (contraction_pair X n x g) /\
         chain_of (contraction_pair X n x g) =
         frag_add (hat_frag X n g)
           (tilde_frag X n (degenerate_once n x) g)`,
  HOLE_TAC);;

(* Lemma hat (b), bp-m8.tex: h_hat is a crossed homomorphism up to
   h_tilde: h_hat (tau_(n+1) (x) * g) = h_hat (g) + h_tilde (x, g) -
   h_tilde (x', tau_(n+1) (x) * g), with x' = s_n d_(n+1) x *)
let HAT_FRAG_CROSSED = prove
 (`!X n x g.
     valid_simplicial_set X /\ reduced_simplicial_set X /\
     (!x. ~simplicial_member X (&1) x) /\
     abstract_member X (n + &1) x /\
     abstract_member (group_simplicial_set (loop_group X)) n g
     ==> hat_frag X n
           (simplicial_product (loop_group X) n
              (twist (canonical_twisting X (loop_group X))
                (n + &1) x) g) =
         frag_sub (frag_add (hat_frag X n g) (tilde_frag X n x g))
           (tilde_frag X n
              (degenerate_once n (abstract_face X (n + &1) (n + &1) x))
              (simplicial_product (loop_group X) n
                 (twist (canonical_twisting X (loop_group X))
                   (n + &1) x)
                 g))`,
  HOLE_TAC);;

(* Lemma hat (c), bp-m8.tex: d h_hat (g) + sum_i (-1)^i h_hat (d_i g) =
   (b_n, g) for an abstract member g of F of dimension n >= 1 *)
let HAT_FRAG_BOUNDARY = prove
 (`!X n g.
     valid_simplicial_set X /\ reduced_simplicial_set X /\
     (!x. ~simplicial_member X (&1) x) /\ &1 <= n /\
     abstract_member (group_simplicial_set (loop_group X)) n g
     ==> frag_add
           (SND (complex_of (chains (twisted_product
                                       (canonical_twisting X
                                          (loop_group X)))))
              (n + &1) (hat_frag X n g))
           (ITLIST (\i c. frag_add
                            (frag_cmul (sign_power i)
                               (hat_frag X (n - &1)
                                  (abstract_face
                                     (group_simplicial_set
                                       (loop_group X))
                                     i n g)))
                            c)
                   (list_init (n + &1) (\i. i)) frag_0) =
         pair_frag (degenerate_base_point X n) g`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Theorem "The contraction".                                                *)
(* ------------------------------------------------------------------------- *)

(* Theorem loopcontraction (a)-(c), bp-m8.tex, with ct = chains T and
   chi = twisted_product_contraction X ct: (a) chi is a valid map of
   degree 1 on ct, with chi (x, g) = h_hat (g) + h_tilde (s_n x, g) for
   abstract members x of X and g of F of dimension n; (b) d chi + chi d
   is the identity in the degrees n >= 1, chi is 0 in degree 0, and chi
   chi = 0; (c) chi h = 0 for the Shih homotopy h of X and F (on chains
   P, which has the members of ct), and chi h' = 0 for the homotopy h'
   of r *)
let LOOP_CONTRACTION = prove
 (`!X r dl bb ct chi.
     valid_simplicial_set X /\ reduced_simplicial_set X /\
     (!x. ~simplicial_member X (&1) x) /\
     twisted_eilenberg_zilber (canonical_twisting X (loop_group X))
       (tensor_product (chains X)
          (chains (group_simplicial_set (loop_group X)))) =
     (r,Pert dl bb) /\
     ct = chains (twisted_product (canonical_twisting X (loop_group X)))
       /\
     chi = twisted_product_contraction X ct
     ==> (valid_map chi /\ map_source chi = ct /\ map_target chi = ct /\
          map_degree chi = &1 /\
          (!n x g.
             abstract_member X n x /\
             abstract_member (group_simplicial_set (loop_group X)) n g
             ==> map_frag chi n (pair_frag x g) =
                 frag_add (hat_frag X n g)
                   (tilde_frag X n (degenerate_once n x) g))) /\
         (!n x.
            x IN group_carrier (FST (complex_of ct) n)
            ==> (&1 <= n
                 ==> frag_add
                       (SND (complex_of ct) (n + &1) (map_frag chi n x))
                       (map_frag chi (n - &1) (SND (complex_of
                         ct) n x)) =
                     x) /\
                (n = &0 ==> map_frag chi n x = frag_0) /\
                map_frag chi (n + &1) (map_frag chi n x) = frag_0) /\
         (!n x.
            x IN group_carrier (FST (complex_of ct) n)
            ==> map_frag chi (n + &1)
                  (map_frag (shih_homotopy X
                               (group_simplicial_set (loop_group X))
                               (chains (product_set X
                                  (group_simplicial_set
                                    (loop_group X)))))
                     n x) = frag_0 /\
                map_frag chi (n + &1) (map_frag (reduction_h r) n x) =
                frag_0)`,
  HOLE_TAC);;

(* Theorem loopcontraction (d), bp-m8.tex: chi' = f' chi g', the map
   tensor_contraction of loop_space (written as there, with reduction_top
   r for chains T), is a valid map of degree 1 on M_t = reduction_bottom
   r; D chi' + chi' D is the identity in the degrees n >= 1, chi' is 0 in
   degree 0, and chi' chi' = 0 *)
let LOOP_TENSOR_CONTRACTION = prove
 (`!X r dl bb chi'.
     valid_simplicial_set X /\ reduced_simplicial_set X /\
     (!x. ~simplicial_member X (&1) x) /\
     twisted_eilenberg_zilber (canonical_twisting X (loop_group X))
       (tensor_product (chains X)
          (chains (group_simplicial_set (loop_group X)))) =
     (r,Pert dl bb) /\
     chi' = compose_maps_memoized (reduction_f r)
              (compose_maps
                 (twisted_product_contraction X (reduction_top r))
                 (reduction_g r))
     ==> valid_map chi' /\ map_source chi' = reduction_bottom r /\
         map_target chi' = reduction_bottom r /\ map_degree chi' = &1 /\
         (!n x.
            x IN group_carrier (FST (complex_of (reduction_bottom r)) n)
            ==> (&1 <= n
                 ==> frag_add
                       (SND (complex_of (reduction_bottom r)) (n + &1)
                          (map_frag chi' n x))
                       (map_frag chi' (n - &1)
                          (SND (complex_of (reduction_bottom r)) n x)) =
                     x) /\
                (n = &0 ==> map_frag chi' n x = frag_0) /\
                map_frag chi' (n + &1) (map_frag chi' n x) = frag_0)`,
  HOLE_TAC);;
