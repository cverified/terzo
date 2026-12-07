(* ========================================================================= *)
(* The comodule and the effective homology of the loop space (blueprint,    *)
(* section "M8", subsections "The comodule" and "The effective homology of  *)
(* the loop space"): the coaction of C(X) on C(X) (x) C(GX) and its         *)
(* components, the slants, the colinearity of the reduction of Brown, the   *)
(* twisting by the cobar construction, the two reductions of loop_space,    *)
(* IS_SPACE_LOOP_SPACE and IS_SPACE_ITERATED_LOOP_SPACE.                    *)
(*                                                                           *)
(* Notation of the statements, as in contractions.ml: X is a valid          *)
(* simplicial set that is reduced and has no members of dimension 1, gx is  *)
(* group_simplicial_set (loop_group X) (F of the blueprint), C = chains X,  *)
(* A = chains gx, M = tensor_product C A, twisted_eilenberg_zilber t M =    *)
(* (r,Pert dl bb) for t = canonical_twisting X (loop_group X), M_t is       *)
(* reduction_bottom r, clgb is simplicial_coalgebra X C and Delta its       *)
(* coproduct, and cob = cobar clgb (Omega of the blueprint).  * is the      *)
(* generator Gmsm (base_point X) of C and u_0 the generator * (x) Gmsm      *)
(* (Loop []) of M.  The objects are named by equations among the            *)
(* hypotheses.                                                               *)
(* ========================================================================= *)

needs "proof/contractions.ml";;

type_invention_error := true;;
prioritize_int ();;

(* ------------------------------------------------------------------------- *)
(* Definition "The coaction and its components".                             *)
(* ------------------------------------------------------------------------- *)

(* Definition slants, bp-m8.tex: c_a(u), the coefficient of the generator a
   in abstract_frag u: 1 when u is the non-degenerate simplex of a, and 0
   otherwise *)
let abstract_coefficient = new_definition
  `abstract_coefficient a u = dest_frag (abstract_frag u) a`;;

(* Definition slants, bp-m8.tex: the coaction nabla, the additive map from
   the chains of M to the chains of tensor_product C M that sends a
   generator x (x) y to tensor_assoc_frag of Delta x (x) y, for the
   coproduct Delta of the coalgebra clgb *)
let coaction_frag = new_definition
  `coaction_frag clgb =
     frag_extend (\t.
       match t with
         Tnpr (Deg r x) (Deg q y) ->
           tensor_assoc_frag
             (tensor_frag r q (map_frag (coproduct clgb) r (frag_of x))
                (frag_of y))
       | _ -> frag_0)`;;

(* Definition slants, bp-m8.tex: the component pi_a, the additive map from
   the chains of tensor_product C M to the chains of M that sends a
   generator a' (x) z to z when a' = a (of degree p), and to 0
   otherwise *)
let left_component = new_definition
  `left_component p a =
     frag_extend (\t.
       match t with
         Tnpr (Deg p' a') (Deg m z) ->
           if p' = p /\ a' = a then frag_of z else frag_0
       | _ -> frag_0)`;;

(* Definition slants, bp-m8.tex: the slant rho_a of a generator a of degree
   p, from the chains of degree n of chains T (with the members of X x Y)
   to those of degree n - p: on a generator (u,v) of dimension n it is
   (-1)^(pn) c_a(u . phi_(n,p)) (u . psi_(n,p), v . psi_(n,p)), read as 0
   when n < p.  The blueprint writes pair_slant p a n; the simplicial sets
   X and Y (X and F there) are arguments here *)
let pair_slant = new_definition
  `pair_slant X Y p a n =
     frag_extend (\t.
       match t with
         Gmsm s ->
           (match s with
              Crpr u v ->
                if n < p then frag_0
                else frag_cmul
                       (sign_power (p * n) *
                        abstract_coefficient a
                          (abstract_action X n u (identity_monotone p)))
                       (pair_frag
                          (abstract_action X n u
                             (list_init ((n - p) + &1) (\k. p + k)))
                          (abstract_action Y n v
                             (list_init ((n - p) + &1) (\k. p + k))))
            | _ -> frag_0)
       | _ -> frag_0)`;;

(* Definition slants, bp-m8.tex: the slant R_a of a generator a of degree
   p, from the chains of degree n of M to those of degree n - p: on a
   generator u (x) v with |u| = r, |v| = q and r + q = n it is (-1)^(pn)
   c_a(u . phi_(r,p)) tensor_pair_frag (r - p) q (u . psi_(r,p)) v, read
   as 0 when r < p; u and v are the abstract simplices Absm (Dgop []) of
   the generators.  The blueprint writes tensor_slant p a n; X is an
   argument here *)
let tensor_slant = new_definition
  `tensor_slant X p a n =
     frag_extend (\t.
       match t with
         Tnpr (Deg r u) (Deg q v) ->
           (match u with
              Gmsm x ->
                (match v with
                   Gmsm y ->
                     if r < p then frag_0
                     else frag_cmul
                            (sign_power (p * n) *
                             abstract_coefficient a
                               (abstract_action X r (Absm (Dgop []) x)
                                  (identity_monotone p)))
                            (tensor_pair_frag (r - p) q
                               (abstract_action X r (Absm (Dgop []) x)
                                  (list_init ((r - p) + &1)
                                    (\k. p + k)))
                               (Absm (Dgop []) y))
                 | _ -> frag_0)
            | _ -> frag_0)
       | _ -> frag_0)`;;

(* ------------------------------------------------------------------------- *)
(* Lemma "The coaction".                                                     *)
(* ------------------------------------------------------------------------- *)

(* Lemma coaction (a), bp-m8.tex: the two formulas of Definition slants
   hold for all abstract members: for u, v of dimension n and the chain
   pair_frag u v, and for u, v of dimensions r, q and the chain
   tensor_pair_frag r q u v *)
let SLANT_FORMULAS = prove
 (`!X p a.
     valid_simplicial_set X /\ reduced_simplicial_set X /\
     (!x. ~simplicial_member X (&1) x) /\
     complex_member (chains X) p a
     ==> (!n u v.
            abstract_member X n u /\
            abstract_member (group_simplicial_set (loop_group X)) n v
            ==> pair_slant X (group_simplicial_set (loop_group X)) p a n
                  (pair_frag u v) =
                (if n < p then frag_0
                 else frag_cmul
                        (sign_power (p * n) *
                         abstract_coefficient a
                           (abstract_action X n u
                             (identity_monotone p)))
                        (pair_frag
                           (abstract_action X n u
                              (list_init ((n - p) + &1) (\k. p + k)))
                           (abstract_action
                              (group_simplicial_set (loop_group X)) n v
                              (list_init ((n - p) + &1) (\k. p + k))))))
                                /\
         (!r q u v.
            abstract_member X r u /\
            abstract_member (group_simplicial_set (loop_group X)) q v
            ==> tensor_slant X p a (r + q) (tensor_pair_frag r q u v) =
                (if r < p then frag_0
                 else frag_cmul
                        (sign_power (p * (r + q)) *
                         abstract_coefficient a
                           (abstract_action X r u
                             (identity_monotone p)))
                        (tensor_pair_frag (r - p) q
                           (abstract_action X r u
                              (list_init ((r - p) + &1) (\k. p + k)))
                           v)))`,
  HOLE_TAC);;

(* Lemma coaction (b), bp-m8.tex: pi_a (nabla z) = (-1)^(pn) R_a z for a
   chain z of M of degree n and a generator a of C of degree p; and a
   chain y of tensor_product C M with pi_a y = 0 for all generators a of
   C is 0 *)
let COACTION_COMPONENTS = prove
 (`!X clgb.
     valid_simplicial_set X /\ reduced_simplicial_set X /\
     (!x. ~simplicial_member X (&1) x) /\
     clgb = simplicial_coalgebra X (chains X)
     ==> (!n p a z.
            complex_member (chains X) p a /\
            z IN group_carrier
                   (FST (complex_of (tensor_product (chains X)
                      (chains (group_simplicial_set
                        (loop_group X))))) n)
            ==> left_component p a (coaction_frag clgb z) =
                frag_cmul (sign_power (p * n)) (tensor_slant X
                  p a n z)) /\
         (!n y.
            y IN group_carrier
                   (FST (complex_of (tensor_product (chains X)
                      (tensor_product (chains X)
                         (chains (group_simplicial_set
                            (loop_group X)))))) n) /\
            (!p a. complex_member (chains X) p a
                   ==> left_component p a y = frag_0)
            ==> y = frag_0)`,
  HOLE_TAC);;

(* Lemma coaction (c), bp-m8.tex: nabla ( * (x) y) = * (x) ( * (x) y) for
   a chain y of A (of degree q); for a generator x (x) y of M with |x| >=
   1, the terms of nabla (x (x) y) whose first factor has a degree of at
   least 1 and whose second factor has left degree 0 are the one term x
   (x) ( * (x) y); and the first factors have a degree that is 0 or at
   least 2 *)
let COACTION_LOW_TERMS = prove
 (`!X clgb.
     valid_simplicial_set X /\ reduced_simplicial_set X /\
     (!x. ~simplicial_member X (&1) x) /\
     clgb = simplicial_coalgebra X (chains X)
     ==> (!q y.
            y IN group_carrier
                   (FST (complex_of
                      (chains (group_simplicial_set (loop_group X)))) q)
            ==> coaction_frag clgb
                  (tensor_frag (&0) q (frag_of (Gmsm
                    (base_point X))) y) =
                tensor_frag (&0) q (frag_of (Gmsm (base_point X)))
                  (tensor_frag (&0) q (frag_of (Gmsm (base_point X)))
                     y)) /\
         (!r q x y.
            &1 <= r /\ complex_member (chains X) r x /\
            complex_member (chains (group_simplicial_set
              (loop_group X)))
              q y
            ==> (!p a m b l c.
                   Tnpr (Deg p a) (Deg m (Tnpr (Deg (&0) b)
                     (Deg l c))) IN
                   frag_support
                     (coaction_frag clgb
                        (frag_of (Tnpr (Deg r x) (Deg q y)))) /\
                   &1 <= p
                   ==> p = r /\ a = x /\ m = q /\
                       b = Gmsm (base_point X) /\ l = q /\ c = y) /\
                dest_frag
                  (coaction_frag clgb
                     (frag_of (Tnpr (Deg r x) (Deg q y))))
                  (Tnpr (Deg r x)
                     (Deg q (Tnpr (Deg (&0) (Gmsm (base_point X)))
                               (Deg q y)))) = &1 /\
                (!p a m w.
                   Tnpr (Deg p a) (Deg m w) IN
                   frag_support
                     (coaction_frag clgb
                        (frag_of (Tnpr (Deg r x) (Deg q y))))
                   ==> p = &0 \/ &2 <= p))`,
  HOLE_TAC);;

(* Lemma coaction (d), bp-m8.tex: nabla is a chain map, nabla D z =
   D_(C (x) M) nabla z *)
let COACTION_CHAIN_MAP = prove
 (`!X clgb n z.
     valid_simplicial_set X /\ reduced_simplicial_set X /\
     (!x. ~simplicial_member X (&1) x) /\
     clgb = simplicial_coalgebra X (chains X) /\
     z IN group_carrier
            (FST (complex_of (tensor_product (chains X)
               (chains (group_simplicial_set (loop_group X))))) n)
     ==> coaction_frag clgb
           (SND (complex_of (tensor_product (chains X)
              (chains (group_simplicial_set (loop_group X))))) n z) =
         SND (complex_of (tensor_product (chains X)
                (tensor_product (chains X)
                   (chains (group_simplicial_set (loop_group X)))))) n
           (coaction_frag clgb z)`,
  HOLE_TAC);;

(* Lemma coaction (e), bp-m8.tex: nabla is coassociative,
   tensor_assoc_frag ((Delta (x) 1) nabla z) = (1 (x) nabla) nabla z, with
   the additive maps x' (x) z' |-> Delta x' (x) z' and x' (x) z' |-> x'
   (x) nabla z' on the chains of tensor_product C M *)
let COACTION_COASSOCIATIVE = prove
 (`!X clgb n z.
     valid_simplicial_set X /\ reduced_simplicial_set X /\
     (!x. ~simplicial_member X (&1) x) /\
     clgb = simplicial_coalgebra X (chains X) /\
     z IN group_carrier
            (FST (complex_of (tensor_product (chains X)
               (chains (group_simplicial_set (loop_group X))))) n)
     ==> tensor_assoc_frag
           (frag_extend (\t.
              match t with
                Tnpr (Deg p x') (Deg m z') ->
                  tensor_frag p m
                    (map_frag (coproduct clgb) p (frag_of x'))
                    (frag_of z')
              | _ -> frag_0)
            (coaction_frag clgb z)) =
         frag_extend (\t.
           match t with
             Tnpr (Deg p x') (Deg m z') ->
               tensor_frag p m (frag_of x')
                 (coaction_frag clgb (frag_of z'))
           | _ -> frag_0)
         (coaction_frag clgb z)`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Lemma "The slants commute with the Eilenberg-Zilber maps".                *)
(* ------------------------------------------------------------------------- *)

(* Lemma slants, bp-m8.tex: for the maps (f,g,h) of eilenberg_zilber X F
   (chains P) M and the twisting perturbation delta_tau of t, and every
   generator a of C of degree p, on the chains of every degree n: f rho_a
   = R_a f, rho_a g = g R_a, h rho_a = rho_a h and delta_tau rho_a =
   rho_a delta_tau *)
let SLANTS_EILENBERG_ZILBER = prove
 (`!X gx cp cm ez p a.
     valid_simplicial_set X /\ reduced_simplicial_set X /\
     (!x. ~simplicial_member X (&1) x) /\
     gx = group_simplicial_set (loop_group X) /\
     cp = chains (product_set X gx) /\
     cm = tensor_product (chains X) (chains gx) /\
     ez = eilenberg_zilber X gx cp cm /\
     complex_member (chains X) p a
     ==> (!n x.
            x IN group_carrier (FST (complex_of cp) n)
            ==> map_frag (reduction_f ez) (n - p)
                  (pair_slant X gx p a n x) =
                tensor_slant X p a n (map_frag (reduction_f ez) n x)) /\
         (!n y.
            y IN group_carrier (FST (complex_of cm) n)
            ==> pair_slant X gx p a n (map_frag (reduction_g ez) n y) =
                map_frag (reduction_g ez) (n - p)
                  (tensor_slant X p a n y)) /\
         (!n x.
            x IN group_carrier (FST (complex_of cp) n)
            ==> map_frag (reduction_h ez) (n - p)
                  (pair_slant X gx p a n x) =
                pair_slant X gx p a (n + &1)
                  (map_frag (reduction_h ez) n x)) /\
         (!n x.
            x IN group_carrier (FST (complex_of cp) n)
            ==> map_frag (twisting_perturbation
                            (canonical_twisting X (loop_group X)) cp)
                  (n - p) (pair_slant X gx p a n x) =
                pair_slant X gx p a (n - &1)
                  (map_frag (twisting_perturbation
                               (canonical_twisting X (loop_group X)) cp)
                     n x))`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Corollary "The reduction of Brown is colinear".                           *)
(* ------------------------------------------------------------------------- *)

(* Corollary browncolinear, bp-m8.tex: for every generator a of C, on the
   chains of every degree, f' rho_a = R_a f', rho_a g' = g' R_a, h' rho_a
   = rho_a h' and dl R_a = R_a dl; so nabla (dl z) = (1 (x) dl) nabla z
   for a chain z of M, where 1 (x) dl sends x' (x) z' to (-1)^|x'| x' (x)
   dl z'; and nabla is a chain map for the differential of M_t: nabla D_t
   z = D_(C (x) M_t) nabla z *)
let BROWN_COLINEAR = prove
 (`!X gx cm clgb r dl bb p a.
     valid_simplicial_set X /\ reduced_simplicial_set X /\
     (!x. ~simplicial_member X (&1) x) /\
     gx = group_simplicial_set (loop_group X) /\
     cm = tensor_product (chains X) (chains gx) /\
     twisted_eilenberg_zilber (canonical_twisting X (loop_group X)) cm =
     (r,Pert dl bb) /\
     clgb = simplicial_coalgebra X (chains X) /\
     complex_member (chains X) p a
     ==> (!n x.
            x IN group_carrier (FST (complex_of (reduction_top r)) n)
            ==> map_frag (reduction_f r) (n - p)
                  (pair_slant X gx p a n x) =
                tensor_slant X p a n (map_frag (reduction_f r) n x)) /\
         (!n y.
            y IN group_carrier (FST (complex_of (reduction_bottom r)) n)
            ==> pair_slant X gx p a n (map_frag (reduction_g r) n y) =
                map_frag (reduction_g r) (n - p)
                  (tensor_slant X p a n y)) /\
         (!n x.
            x IN group_carrier (FST (complex_of (reduction_top r)) n)
            ==> map_frag (reduction_h r) (n - p)
                  (pair_slant X gx p a n x) =
                pair_slant X gx p a (n + &1)
                  (map_frag (reduction_h r) n x)) /\
         (!n y.
            y IN group_carrier (FST (complex_of cm) n)
            ==> map_frag dl (n - p) (tensor_slant X p a n y) =
                tensor_slant X p a (n - &1) (map_frag dl n y)) /\
         (!n z.
            z IN group_carrier (FST (complex_of cm) n)
            ==> coaction_frag clgb (map_frag dl n z) =
                frag_extend (\t.
                  match t with
                    Tnpr (Deg p' x') (Deg m z') ->
                      frag_cmul (sign_power p')
                        (tensor_frag p' (m - &1) (frag_of x')
                           (map_frag dl m (frag_of z')))
                  | _ -> frag_0)
                (coaction_frag clgb z)) /\
         (!n z.
            z IN group_carrier (FST (complex_of cm) n)
            ==> coaction_frag clgb
                  (SND (complex_of (reduction_bottom r)) n z) =
                SND (complex_of (tensor_product (chains X)
                                   (reduction_bottom r))) n
                  (coaction_frag clgb z))`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* The cobar construction of C, and the maps and filtrations on the chains  *)
(* of Omega (x) N (running text of "The effective homology of the loop      *)
(* space").                                                                  *)
(* ------------------------------------------------------------------------- *)

(* running text, bp-m8.tex: w |> y, the bilinear map that sends a word w
   (of degree e) and a generator x' (x) z' of tensor_product C M to [w |
   x'] (x) z' when |x'| >= 1, and to 0 otherwise *)
let cobar_append_frag = new_definition
  `cobar_append_frag w y =
     frag_extend (\v.
       match v with
         Allp l ->
           frag_extend (\t.
             match t with
               Tnpr (Deg p x') (Deg m z') ->
                 if &1 <= p
                 then tensor_frag (cobar_word_degree l + (p - &1)) m
                        (cobar_suffix_frag p (frag_of x')
                           (frag_of (Allp l)))
                        (frag_of z')
                 else frag_0
             | _ -> frag_0) y
       | _ -> frag_0) w`;;

(* running text, bp-m8.tex: w |>_2 y, the bilinear map that sends a word
   w and a generator a (x) (b (x) z') of tensor_product C (tensor_product
   C M) to [w | a | b] (x) z' when |a| >= 1 and |b| >= 1, and to 0
   otherwise *)
let cobar_append2_frag = new_definition
  `cobar_append2_frag w y =
     frag_extend (\v.
       match v with
         Allp l ->
           frag_extend (\t.
             match t with
               Tnpr (Deg p a) (Deg k u) ->
                 (match u with
                    Tnpr (Deg q b) (Deg m z') ->
                      if &1 <= p /\ &1 <= q
                      then tensor_frag
                             ((cobar_word_degree l + (p - &1)) +
                              (q - &1)) m
                             (cobar_suffix_frag q (frag_of b)
                                (cobar_suffix_frag p (frag_of a)
                                   (frag_of (Allp l))))
                             (frag_of z')
                      else frag_0
                  | _ -> frag_0)
             | _ -> frag_0) y
       | _ -> frag_0) w`;;

(* running text, bp-m8.tex: the chains of Omega (x) N whose support
   consists of generators [c_1 | ... | c_j] (x) z with j <= k *)
let cobar_length_filtration = new_definition
  `cobar_length_filtration k =
     {c | !t. t IN frag_support c
              ==> ?e l m z. t = Tnpr (Deg e (Allp l)) (Deg m z) /\
                            &(LENGTH l) <= k}`;;

(* running text, bp-m8.tex: the chains of Omega (x) N whose support
   consists of generators w (x) z with |z| <= k (the members of N have a
   degree of at least 0, which is part of the condition here, so that a
   chain in the filtration with k < 0 is 0) *)
let right_degree_filtration = new_definition
  `right_degree_filtration k =
     {c | !t. t IN frag_support c
              ==> ?e w m z. t = Tnpr (Deg e w) (Deg m z) /\
                            &0 <= m /\ m <= k}`;;

(* running text, bp-m8.tex: cobar_length_filtration has the properties of
   Lemma filtration (a) (as LEFT_FILTRATION_CLOSED), and a chain in it
   with k < 0 is 0 *)
let COBAR_LENGTH_FILTRATION_CLOSED = prove
 (`(!k. frag_0 IN cobar_length_filtration k) /\
   (!k x y. x IN cobar_length_filtration k /\
            y IN cobar_length_filtration k
            ==> frag_add x y IN cobar_length_filtration k /\
                frag_sub x y IN cobar_length_filtration k) /\
   (!k c x. x IN cobar_length_filtration k
            ==> frag_cmul c x IN cobar_length_filtration k /\
                frag_neg x IN cobar_length_filtration k) /\
   (!k k' x. k <= k' /\ x IN cobar_length_filtration k
             ==> x IN cobar_length_filtration k') /\
   (!k (f:A->generator frag) c.
      (!g. g IN frag_support c ==> f g IN cobar_length_filtration k)
      ==> frag_extend f c IN cobar_length_filtration k) /\
   (!k x. k < &0 /\ x IN cobar_length_filtration k ==> x = frag_0)`,
  REWRITE_TAC[cobar_length_filtration; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[FRAG_SUPPORT_0; NOT_IN_EMPTY];
    MP_TAC(ISPEC `\t. ?e l m z. t = Tnpr (Deg e (Allp l)) (Deg m z) /\
                                &(LENGTH l) <= k`
      FRAG_SUPPORT_PREDICATE_CLOSED) THEN
    REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_ACCEPT_TAC o el 1 o CONJUNCTS);
    MP_TAC(ISPEC `\t. ?e l m z. t = Tnpr (Deg e (Allp l)) (Deg m z) /\
                                &(LENGTH l) <= k`
      FRAG_SUPPORT_PREDICATE_CLOSED) THEN
    REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_ACCEPT_TAC o el 2 o CONJUNCTS);
    MESON_TAC[INT_LE_TRANS];
    MP_TAC(ISPEC `\t. ?e l m z. t = Tnpr (Deg e (Allp l)) (Deg m z) /\
                                &(LENGTH l) <= k`
      FRAG_SUPPORT_PREDICATE_CLOSED) THEN
    REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_ACCEPT_TAC o el 3 o CONJUNCTS);
    STRIP_TAC THEN REWRITE_TAC[GSYM FRAG_SUPPORT_EQ_EMPTY] THEN
    REWRITE_TAC[EXTENSION; NOT_IN_EMPTY] THEN
      X_GEN_TAC `t:generator` THEN
    DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `t:generator`) THEN
    ASM_REWRITE_TAC[NOT_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`e:int`; `l:graded_generator list`; `m:int`;
                         `z:generator`] THEN
    MP_TAC(SPEC `LENGTH (l:graded_generator list)` INT_POS) THEN
    ASM_ARITH_TAC]);;

(* running text, bp-m8.tex: right_degree_filtration has the properties of
   Lemma filtration (a) (as LEFT_FILTRATION_CLOSED), and a chain in it
   with k < 0 is 0 *)
let RIGHT_DEGREE_FILTRATION_CLOSED = prove
 (`(!k. frag_0 IN right_degree_filtration k) /\
   (!k x y. x IN right_degree_filtration k /\
            y IN right_degree_filtration k
            ==> frag_add x y IN right_degree_filtration k /\
                frag_sub x y IN right_degree_filtration k) /\
   (!k c x. x IN right_degree_filtration k
            ==> frag_cmul c x IN right_degree_filtration k /\
                frag_neg x IN right_degree_filtration k) /\
   (!k k' x. k <= k' /\ x IN right_degree_filtration k
             ==> x IN right_degree_filtration k') /\
   (!k (f:A->generator frag) c.
      (!g. g IN frag_support c ==> f g IN right_degree_filtration k)
      ==> frag_extend f c IN right_degree_filtration k) /\
   (!k x. k < &0 /\ x IN right_degree_filtration k ==> x = frag_0)`,
  REWRITE_TAC[right_degree_filtration; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[FRAG_SUPPORT_0; NOT_IN_EMPTY];
    MP_TAC(ISPEC `\t. ?e w m z. t = Tnpr (Deg e w) (Deg m z) /\
                                &0 <= m /\ m <= k`
      FRAG_SUPPORT_PREDICATE_CLOSED) THEN
    REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_ACCEPT_TAC o el 1 o CONJUNCTS);
    MP_TAC(ISPEC `\t. ?e w m z. t = Tnpr (Deg e w) (Deg m z) /\
                                &0 <= m /\ m <= k`
      FRAG_SUPPORT_PREDICATE_CLOSED) THEN
    REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_ACCEPT_TAC o el 2 o CONJUNCTS);
    MESON_TAC[INT_LE_TRANS];
    MP_TAC(ISPEC `\t. ?e w m z. t = Tnpr (Deg e w) (Deg m z) /\
                                &0 <= m /\ m <= k`
      FRAG_SUPPORT_PREDICATE_CLOSED) THEN
    REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_ACCEPT_TAC o el 3 o CONJUNCTS);
    STRIP_TAC THEN REWRITE_TAC[GSYM FRAG_SUPPORT_EQ_EMPTY] THEN
    REWRITE_TAC[EXTENSION; NOT_IN_EMPTY] THEN
      X_GEN_TAC `t:generator` THEN
    DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `t:generator`) THEN
    ASM_REWRITE_TAC[NOT_EXISTS_THM] THEN ASM_ARITH_TAC]);;

(* running text, bp-m8.tex: clgb is a valid coalgebra and Omega a valid
   complex, with the differential d_v + d_h; its words have letters of a
   degree of at least 2, so [] is the only word of degree 0; and for a
   word w of degree e and a chain x of C of a degree d of at least 2,
   d_Omega [w | x] = - [d_Omega w | x] - (-1)^e [w | d x] - [w | Delta x]
   (equation dcobar) *)
let LOOP_COBAR_DIFFERENTIAL = prove
 (`!X clgb cob.
     valid_simplicial_set X /\ reduced_simplicial_set X /\
     (!x. ~simplicial_member X (&1) x) /\
     clgb = simplicial_coalgebra X (chains X) /\ cob = cobar clgb
     ==> valid_coalgebra clgb /\ valid_complex cob /\
         (!n x. x IN group_carrier (FST (complex_of cob) n)
                ==> SND (complex_of cob) n x =
                    frag_add
                      (SND (complex_of (vertical_cobar (chains X))) n x)
                      (map_frag (horizontal_cobar_differential
                                   (vertical_cobar (chains X)) clgb) n
                         x)) /\
         (!n l. complex_member cob n (Allp l)
                ==> ALL (\y. match y with Deg d u -> &2 <= d) l) /\
         (!w. complex_member cob (&0) w <=> w = Allp []) /\
         (!d e x l.
            &2 <= d /\ x IN group_carrier (FST (complex_of
              (chains X)) d) /\
            complex_member cob e (Allp l)
            ==> SND (complex_of cob) (e + (d - &1))
                  (cobar_suffix_frag d x (frag_of (Allp l))) =
                frag_sub
                  (frag_sub
                     (frag_neg (cobar_suffix_frag d x
                        (SND (complex_of cob) e (frag_of (Allp l)))))
                     (frag_cmul (sign_power e)
                        (cobar_suffix_frag (d - &1)
                           (SND (complex_of (chains X)) d x)
                           (frag_of (Allp l)))))
                  (cobar_suffix2_frag (map_frag (coproduct clgb) d x)
                     (frag_of (Allp l))))`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Lemma "The twisting by the cobar construction".                           *)
(* ------------------------------------------------------------------------- *)

(* Lemma cobarpert (a), (b), bp-m8.tex: for a valid complex N with the
   members of M, for whose differential the coaction is a chain map, c =
   tensor_product Omega N and dt = cobar_twisting_perturbation clgb c:
   (a) dt is a valid map of degree -1 on c, with dt (w (x) z) = w |>
   nabla z for chains w of words and z of M; it maps
   right_degree_filtration k into right_degree_filtration (k - 2), and
   dt (w (x) u_0) = 0; (b) perturbed_complex c dt is a valid complex *)
let COBAR_TWISTING_PERTURBATION = prove
 (`!X clgb cob N c dt.
     valid_simplicial_set X /\ reduced_simplicial_set X /\
     (!x. ~simplicial_member X (&1) x) /\
     clgb = simplicial_coalgebra X (chains X) /\ cob = cobar clgb /\
     valid_complex N /\
     complex_member N =
     complex_member (tensor_product (chains X)
                       (chains (group_simplicial_set (loop_group X))))
                         /\
     (!n z. z IN group_carrier
                   (FST (complex_of (tensor_product (chains X)
                      (chains (group_simplicial_set
                        (loop_group X))))) n)
            ==> coaction_frag clgb (SND (complex_of N) n z) =
                SND (complex_of (tensor_product (chains X) N)) n
                  (coaction_frag clgb z)) /\
     c = tensor_product cob N /\
     dt = cobar_twisting_perturbation clgb c
     ==> (valid_map dt /\ map_source dt = c /\ map_target dt = c /\
          map_degree dt = -- &1 /\
          (!e m w z.
             w IN group_carrier (FST (complex_of cob) e) /\
             z IN group_carrier (FST (complex_of N) m)
             ==> map_frag dt (e + m) (tensor_frag e m w z) =
                 cobar_append_frag w (coaction_frag clgb z)) /\
          (!n k x.
             x IN group_carrier (FST (complex_of c) n) /\
             x IN right_degree_filtration k
             ==> map_frag dt n x IN right_degree_filtration (k - &2)) /\
          (!e w.
             w IN group_carrier (FST (complex_of cob) e)
             ==> map_frag dt e
                   (tensor_frag e (&0) w
                      (frag_of (Tnpr (Deg (&0) (Gmsm (base_point X)))
                                  (Deg (&0) (Gmsm (Loop [])))))) =
                 frag_0)) /\
         valid_complex (perturbed_complex c dt)`,
  HOLE_TAC);;

(* Lemma cobarpert (c), bp-m8.tex: N = M and N = M_t are such complexes;
   so tu and hat of loop_space are valid complexes, with the same
   members, and the differential of hat is that of tu plus the map w (x)
   z |-> (-1)^e w (x) dl z (e the degree of w) *)
let COBAR_TWISTED_COMPLEXES = prove
 (`!X gx cm r dl bb clgb cob uu ut tu hat.
     valid_simplicial_set X /\ reduced_simplicial_set X /\
     (!x. ~simplicial_member X (&1) x) /\
     gx = group_simplicial_set (loop_group X) /\
     cm = tensor_product (chains X) (chains gx) /\
     twisted_eilenberg_zilber (canonical_twisting X (loop_group X)) cm =
     (r,Pert dl bb) /\
     clgb = simplicial_coalgebra X (chains X) /\ cob = cobar clgb /\
     uu = tensor_product cob cm /\
     ut = tensor_product cob (reduction_bottom r) /\
     tu = perturbed_complex uu (cobar_twisting_perturbation clgb uu) /\
     hat = perturbed_complex ut (cobar_twisting_perturbation clgb ut)
     ==> (valid_complex cm /\
          (!n z. z IN group_carrier (FST (complex_of cm) n)
                 ==> coaction_frag clgb (SND (complex_of cm) n z) =
                     SND (complex_of (tensor_product (chains X) cm)) n
                       (coaction_frag clgb z))) /\
         (valid_complex (reduction_bottom r) /\
          complex_member (reduction_bottom r) = complex_member cm /\
          (!n z. z IN group_carrier (FST (complex_of cm) n)
                 ==> coaction_frag clgb
                       (SND (complex_of (reduction_bottom r)) n z) =
                     SND (complex_of (tensor_product (chains X)
                                        (reduction_bottom r))) n
                       (coaction_frag clgb z))) /\
         valid_complex tu /\ valid_complex hat /\
         complex_member hat = complex_member tu /\
         (!n x.
            x IN group_carrier (FST (complex_of tu) n)
            ==> SND (complex_of hat) n x =
                frag_add (SND (complex_of tu) n x)
                  (frag_extend (\t.
                     match t with
                       Tnpr (Deg e w) (Deg m z) ->
                         frag_cmul (sign_power e)
                           (tensor_frag e (m - &1) (frag_of w)
                              (map_frag dl m (frag_of z)))
                     | _ -> frag_0) x))`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Lemma "The left reduction".                                               *)
(* ------------------------------------------------------------------------- *)

(* Lemma loopreda, bp-m8.tex: red_a of loop_space is a valid reduction
   from hat to A; fa, ga, ha and reda are written as in loop_space, with
   C for cx, bp and empty_word expanded *)
let LOOP_LEFT_REDUCTION = prove
 (`!X gx cg cm r dl bb clgb cob uu ut tu hat fa ga ha reda.
     valid_simplicial_set X /\ reduced_simplicial_set X /\
     (!x. ~simplicial_member X (&1) x) /\
     gx = group_simplicial_set (loop_group X) /\ cg = chains gx /\
     cm = tensor_product (chains X) cg /\
     twisted_eilenberg_zilber (canonical_twisting X (loop_group X)) cm =
     (r,Pert dl bb) /\
     clgb = simplicial_coalgebra X (chains X) /\ cob = cobar clgb /\
     uu = tensor_product cob cm /\
     ut = tensor_product cob (reduction_bottom r) /\
     tu = perturbed_complex uu (cobar_twisting_perturbation clgb uu) /\
     hat = perturbed_complex ut (cobar_twisting_perturbation clgb ut) /\
     fa = map_on_generators tu cg (&0) (\n t.
            match t with
              Tnpr (Deg d1 (Allp [])) (Deg d2 (Tnpr (Deg p y)
                (Deg q l)))
              -> if d1 = &0 /\ p = &0 then generator_combination n l
                 else zero_combination n
            | _ -> zero_combination n) /\
     ga = map_on_generators cg tu (&0) (\n l.
            generator_combination n
              (Tnpr (Deg (&0) (Allp []))
                 (Deg n (Tnpr (Deg (&0) (Gmsm (base_point X)))
                           (Deg n l))))) /\
     ha = map_on_generators tu tu (&1) (\n t.
            match t with
              Tnpr (Deg d1 (Allp (CONS a w0)))
                   (Deg d2 (Tnpr (Deg p y) (Deg d22 l))) ->
                if p = &0 then
                  let rw = REVERSE (CONS a w0) in
                  match HD rw with
                    Deg e c ->
                      generator_combination (n + &1)
                        (Tnpr (Deg (d1 - e + &1)
                                 (Allp (REVERSE (TL rw))))
                           (Deg (d2 + e)
                              (Tnpr (Deg e c) (Deg d22 l))))
                else zero_combination (n + &1)
            | _ -> zero_combination (n + &1)) /\
     reda = special_perturbation_lemma (Rdct tu cg fa ga ha)
              (Pert (tensor_maps tu tu (identity_map cob) dl)
                 cobar_length_bound)
              hat
     ==> valid_reduction reda /\ reduction_top reda = hat /\
         reduction_bottom reda = cg`,
  HOLE_TAC);;

(* the differentials of the group complex of a chain complex commute
   with integer multiples *)
let COMPLEX_DIFFERENTIAL_CMUL = prove
 (`!c n k x. SND (complex_of c) n (frag_cmul k x) =
             frag_cmul k (SND (complex_of c) n x)`,
  REWRITE_TAC[SND_COMPLEX_OF; FRAG_EXTEND_CMUL]);;

(* f_b of loop_space is 0 on a tensor whose right degree is not 0 *)
let LOOP_RIGHT_F_TENSOR = prove
 (`!s t n p k u v.
     ~(k = &0)
     ==> map_frag
           (map_on_generators s t (&0)
              (\n t.
                 match t with
                   Tnpr (Deg p w) (Deg q z) ->
                     if q = &0 then generator_combination n w
                     else zero_combination n
                 | _ -> zero_combination n))
           n (tensor_frag p k u v) = frag_0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[MAP_ON_GENERATORS_PARTS] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
    [CONJUNCT1 TENSOR_FRAG_GENERATORS] THEN
  REWRITE_TAC[FRAG_EXTEND_FRAG_EXTEND] THEN
  MATCH_MP_TAC FRAG_EXTEND_EQ_0 THEN X_GEN_TAC `a:generator` THEN
  DISCH_TAC THEN BETA_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
    [CONJUNCT2 TENSOR_FRAG_GENERATORS] THEN
  REWRITE_TAC[FRAG_EXTEND_FRAG_EXTEND; TENSOR_FRAG_CLAUSES;
    FRAG_EXTEND_OF] THEN
  MATCH_MP_TAC FRAG_EXTEND_EQ_0 THEN X_GEN_TAC `b:generator` THEN
  DISCH_TAC THEN BETA_TAC THEN CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  REWRITE_TAC[injectivity "generator";
    injectivity "graded_generator"] THEN
  CONV_TAC(TOP_DEPTH_CONV UNWIND_CONV) THEN
  ASM_REWRITE_TAC[EXISTS_UNIQUE_REFL; SELECT_REFL; COMBINATION_ZERO]);;

(* the first part of the proof of Lemma "The right reduction" (Lemma
   loopredb, bp-m8.tex): (f_b, g_b, h_b) is a valid reduction from
   ut = Omega (x) M_t to Omega (the objects ut, chi', f_b, g_b, h_b as
   loop_space defines them) *)
let LOOP_RIGHT_BASE = prove
 (`!X r dl bb clgb cob ut chi' fb gb hb.
     valid_simplicial_set X /\ reduced_simplicial_set X /\
     (!x. ~simplicial_member X (&1) x) /\
     twisted_eilenberg_zilber (canonical_twisting X (loop_group X))
       (tensor_product (chains X)
          (chains (group_simplicial_set (loop_group X)))) =
     (r,Pert dl bb) /\
     clgb = simplicial_coalgebra X (chains X) /\ cob = cobar clgb /\
     ut = tensor_product cob (reduction_bottom r) /\
     chi' = compose_maps_memoized (reduction_f r)
              (compose_maps
                 (twisted_product_contraction X (reduction_top r))
                 (reduction_g r)) /\
     fb = map_on_generators ut cob (&0) (\n t.
            match t with
              Tnpr (Deg p w) (Deg q z) ->
                if q = &0 then generator_combination n w
                else zero_combination n
            | _ -> zero_combination n) /\
     gb = map_on_generators cob ut (&0) (\n w.
            generator_combination n
              (Tnpr (Deg n w)
                 (Deg (&0) (Tnpr (Deg (&0) (Gmsm (base_point X)))
                              (Deg (&0) (Gmsm (Loop []))))))) /\
     hb = tensor_maps ut ut (identity_map cob) chi'
     ==> valid_reduction (Rdct ut cob fb gb hb)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun v -> FIRST_X_ASSUM(SUBST_ALL_TAC o check
    ((=) v o lhs o concl)))
   [`fb:linear_map`; `gb:linear_map`; `hb:linear_map`;
    `ut:chain_complex`] THEN
  (* Lemma "Low degrees" and Theorem "The contraction" (d) *)
  MP_TAC(SPECL [`X:simplicial_set`; `r:reduction`; `dl:linear_map`;
    `bb:int->generator->int`] LOOP_LOW_DEGREES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`X:simplicial_set`; `r:reduction`; `dl:linear_map`;
    `bb:int->generator->int`; `chi':linear_map`]
    LOOP_TENSOR_CONTRACTION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check ((=) `chi':linear_map` o lhs o
    concl)) THEN
  (* Theorem "Brown": r is a valid reduction *)
  SUBGOAL_THEN `valid_complex (reduction_bottom r)` ASSUME_TAC THENL
   [MP_TAC(SPEC `X:simplicial_set` VALID_LOOP_GROUP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(SPEC `X:simplicial_set` VALID_CANONICAL_TWISTING) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(SPEC `canonical_twisting X (loop_group X)`
      VALID_TWISTED_EILENBERG_ZILBER) THEN
    ASM_REWRITE_TAC[canonical_twisting; twisting_base;
      twisting_group] THEN
    REWRITE_TAC[GSYM canonical_twisting] THEN
    ASM_REWRITE_TAC[PAIR_EQ; injectivity "perturbation"] THEN
    MESON_TAC[VALID_REDUCTION_COMPLEXES];
    ALL_TAC] THEN
  ABBREV_TAC `N = reduction_bottom r` THEN
  (* Theorems simpcoalgebra and cobar *)
  MP_TAC(SPEC `X:simplicial_set` VALID_SIMPLICIAL_COALGEBRA) THEN
  REWRITE_TAC[ASSUME `valid_simplicial_set X`] THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o check
    ((=) `clgb:coalgebra` o lhs o concl)) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `coalgebra_complex clgb = chains X` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[simplicial_coalgebra; LET_DEF; LET_END_DEF;
      coalgebra_complex];
    ALL_TAC] THEN
  SUBGOAL_THEN `degree_one_cycles (chains X)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[degree_one_cycles]; ALL_TAC] THEN
  SUBGOAL_THEN
   `valid_complex cob /\ (!n x. complex_member cob n x ==> &0 <= n)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[ASSUME `cob = cobar clgb`] THEN
      MATCH_MP_TAC VALID_COBAR THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[ASSUME `cob = cobar clgb`; cobar; cobar_of_vertical;
      PERTURBED_COMPLEX_PARTS] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `chains X` COBAR_WORDS_MEMBERS) THEN
    ASM_SIMP_TAC[VALID_CHAINS] THEN MESON_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check ((=) `cob:chain_complex` o lhs o
    concl)) THEN
  ABBREV_TAC `u0 = Tnpr (Deg (&0) (Gmsm (base_point X)))
    (Deg (&0) (Gmsm (Loop [])))` THEN
  ABBREV_TAC `fm = map_on_generators (tensor_product cob N) cob (&0)
    (\n t. match t with
             Tnpr (Deg p w) (Deg q z) ->
               if q = &0 then generator_combination n w
               else zero_combination n
           | _ -> zero_combination n)` THEN
  ABBREV_TAC `gm = map_on_generators cob (tensor_product cob N) (&0)
    (\n w. generator_combination n (Tnpr (Deg n w) (Deg (&0) u0)))` THEN
  ABBREV_TAC `hm = tensor_maps (tensor_product cob N)
    (tensor_product cob N) (identity_map cob) chi'` THEN
  (* f_b, g_b and h_b on tensors *)
  SUBGOAL_THEN
   `!n p k u v. ~(k = &0)
                ==> map_frag fm n (tensor_frag p k u v) = frag_0`
  (LABEL_TAC "fz") THENL
   [EXPAND_TAC "fm" THEN REWRITE_TAC[LOOP_RIGHT_F_TENSOR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n p w. map_frag fm n (tensor_frag p (&0) w (frag_of u0)) = w`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN EXPAND_TAC "fm" THEN
    REWRITE_TAC[MAP_ON_GENERATORS_PARTS] THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
      [CONJUNCT1 TENSOR_FRAG_GENERATORS] THEN
    REWRITE_TAC[FRAG_EXTEND_FRAG_EXTEND; TENSOR_FRAG_CLAUSES;
      FRAG_EXTEND_OF] THEN
    CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
    REWRITE_TAC[injectivity "generator";
      injectivity "graded_generator"] THEN
    CONV_TAC(TOP_DEPTH_CONV UNWIND_CONV) THEN
    REWRITE_TAC[EXISTS_UNIQUE_REFL; SELECT_REFL;
      CHAIN_OF_GENERATOR_COMBINATION] THEN
    REWRITE_TAC[ETA_AX; GSYM FRAG_EXPANSION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n w. map_frag gm n w = tensor_frag n (&0) w (frag_of u0)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN EXPAND_TAC "gm" THEN
    REWRITE_TAC[MAP_ON_GENERATORS_PARTS;
      CHAIN_OF_GENERATOR_COMBINATION] THEN
    REWRITE_TAC[GSYM(CONJUNCT1 TENSOR_FRAG_CLAUSES)] THEN
    REWRITE_TAC[GSYM(CONJUNCT1 TENSOR_FRAG_GENERATORS)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n p q u v.
      u IN group_carrier (FST (complex_of cob) p) /\
      v IN group_carrier (FST (complex_of N) q)
      ==> map_frag hm n (tensor_frag p q u v) =
          frag_cmul (sign_power p)
            (tensor_frag p (q + &1) u (map_frag chi' q v))`
  (LABEL_TAC "hv") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN EXPAND_TAC "hm" THEN
    MP_TAC(ISPECL [`tensor_product cob N`; `tensor_product cob N`;
      `identity_map cob`; `chi':linear_map`; `n:int`; `p:int`; `q:int`;
      `u:generator frag`; `v:generator frag`] TENSOR_MAPS_FRAG) THEN
    ASM_REWRITE_TAC[VALID_IDENTITY_MAP; MAP_FRAG_IDENTITY_MAP] THEN
    REWRITE_TAC[INT_MUL_LID; INT_ADD_RID; identity_map;
      map_source; map_target; map_degree];
    ALL_TAC] THEN
  (* facts about M_t *)
  ASSUME_TAC FRAG_OF_CARRIER THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier (FST (complex_of N) (&0))
        ==> SND (complex_of N) (&0) x = frag_0`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CARRIER_NEGATIVE_DEGREE THEN
    EXISTS_TAC `N:chain_complex` THEN EXISTS_TAC `&0 - &1` THEN
    ASM_SIMP_TAC[DIFFERENTIAL_IN_CARRIER] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; INT_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. complex_member N (&1) g
        ==> SND (complex_of N) (&1) (frag_of g) = frag_0`
  ASSUME_TAC THENL
   [UNDISCH_TAC `degree_one_cycles N` THEN
    REWRITE_TAC[degree_one_cycles] THEN
    SIMP_TAC[SND_COMPLEX_OF_GENERATOR];
    ALL_TAC] THEN
  SUBGOAL_THEN `valid_complex (tensor_product cob N)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[VALID_TENSOR_PRODUCT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!p q a b. complex_member cob p a /\ complex_member N q b
              ==> SND (complex_of (tensor_product cob N)) (p + q)
                    (tensor_frag p q (frag_of a) (frag_of b)) =
                  frag_add
                    (tensor_frag (p - &1) q
                       (SND (complex_of cob) p (frag_of a))
                       (frag_of b))
                    (frag_cmul (sign_power p)
                       (tensor_frag p (q - &1) (frag_of a)
                          (SND (complex_of N) q (frag_of b))))`
  (LABEL_TAC "tdiff") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC TENSOR_DIFFERENTIAL_AT THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the maps, their sources, targets and degrees *)
  SUBGOAL_THEN
   `map_source fm = tensor_product cob N /\ map_target fm = cob /\
    map_degree fm = &0 /\
    map_source gm = cob /\ map_target gm = tensor_product cob N /\
    map_degree gm = &0`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["fm"; "gm"] THEN
    REWRITE_TAC[MAP_ON_GENERATORS_PARTS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `valid_map hm /\ map_source hm = tensor_product cob N /\
    map_target hm = tensor_product cob N /\ map_degree hm = &1`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "hm" THEN
    MP_TAC(ISPECL [`tensor_product cob N`; `tensor_product cob N`;
      `identity_map cob`; `chi':linear_map`] VALID_TENSOR_MAPS) THEN
    ASM_REWRITE_TAC[VALID_IDENTITY_MAP; MAP_FRAG_IDENTITY_MAP] THEN
    REWRITE_TAC[identity_map; map_source; map_target; map_degree] THEN
    SIMP_TAC[INT_ADD_LID];
    ALL_TAC] THEN
  (* f_b g_b = 1 is solved here *)
  REWRITE_TAC[valid_reduction] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!q x. x IN group_carrier (FST (complex_of N) q) /\ &1 <= q
          ==> frag_add (SND (complex_of N) (q + &1)
                          (map_frag chi' q x))
                (map_frag chi' (q - &1) (SND (complex_of N) q x)) = x`
  (LABEL_TAC "chi1") THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!p q a b. complex_member cob p a /\ complex_member N q b
              ==> frag_of a IN group_carrier (FST (complex_of cob) p) /\
                  frag_of b IN group_carrier (FST (complex_of N) q) /\
                  map_frag chi' q (frag_of b) IN
                  group_carrier (FST (complex_of N) (q + &1)) /\
                  SND (complex_of cob) p (frag_of a) IN
                  group_carrier (FST (complex_of cob) (p - &1)) /\
                  SND (complex_of N) q (frag_of b) IN
                  group_carrier (FST (complex_of N) (q - &1)) /\
                  &0 <= q`
  (LABEL_TAC "car") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`chi':linear_map`; `q:int`;
        `frag_of (b:generator)`] MAP_FRAG_IN_CARRIER) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC DIFFERENTIAL_IN_CARRIER THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC DIFFERENTIAL_IN_CARRIER THEN ASM_REWRITE_TAC[];
      ASM_MESON_TAC[]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [(* f_b is a chain map *)
    REWRITE_TAC[VALID_CHAIN_MAP_ALT] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [EXPAND_TAC "fm" THEN MATCH_MP_TAC VALID_MAP_ON_GENERATORS THEN
      MAP_EVERY X_GEN_TAC [`n:int`; `t:generator`] THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP (CONJUNCT1(CONJUNCT2
        TENSOR_PRODUCT_CLAUSES))) THEN
      REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`p:int`; `q:int`; `a:generator`;
        `b:generator`] THEN
      DISCH_THEN SUBST_ALL_TAC THEN
      RULE_ASSUM_TAC(REWRITE_RULE[TENSOR_PRODUCT_CLAUSES]) THEN
      CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
      REWRITE_TAC[injectivity "generator";
        injectivity "graded_generator"] THEN
      CONV_TAC(TOP_DEPTH_CONV UNWIND_CONV) THEN
      REWRITE_TAC[EXISTS_UNIQUE_REFL; SELECT_REFL; INT_ADD_RID] THEN
      COND_CASES_TAC THEN REWRITE_TAC[COMBINATION_ZERO] THEN
      MATCH_MP_TAC(MESON[COMBINATION_GENERATOR]
        `!m n g. m n g
                 ==> combination_in m n (generator_combination
                   n g)`) THEN
      ASM_MESON_TAC[INT_ADD_RID];
      ALL_TAC] THEN
    GEN_TAC THEN MATCH_MP_TAC TENSOR_GENERATOR_INDUCT THEN
    BETA_TAC THEN
    REWRITE_TAC[MAP_FRAG_ADDITIVE; COMPLEX_DIFFERENTIAL_ADDITIVE;
      CONJUNCT2 TENSOR_FRAG_CLAUSES] THEN
    REPEAT CONJ_TAC THEN
    TRY(REPEAT GEN_TAC THEN CONV_TAC FRAG_MODULE THEN NO_TAC) THEN
    MAP_EVERY X_GEN_TAC [`p:int`; `q:int`; `a:generator`;
      `b:generator`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) STRIP_ASSUME_TAC) THEN
    USE_THEN "car" (MP_TAC o SPECL [`p:int`; `q:int`; `a:generator`;
      `b:generator`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "tdiff" (MP_TAC o SPECL [`p:int`; `q:int`; `a:generator`;
      `b:generator`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[MAP_FRAG_ADDITIVE; MAP_FRAG_FRAG_EXTEND] THEN
    ASM_CASES_TAC `q = &0` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      SUBGOAL_THEN `b:generator = u0` SUBST_ALL_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[CONJUNCT2 TENSOR_FRAG_CLAUSES; MAP_FRAG_ADDITIVE;
        INT_ADD_RID] THEN
      CONV_TAC FRAG_MODULE;
      ALL_TAC] THEN
    USE_THEN "fz" (fun th -> ASM_SIMP_TAC[th]) THEN
    REWRITE_TAC[COMPLEX_DIFFERENTIAL_ADDITIVE] THEN
    ASM_CASES_TAC `q = &1` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      ASM_SIMP_TAC[CONJUNCT2 TENSOR_FRAG_CLAUSES;
        MAP_FRAG_ADDITIVE] THEN
      CONV_TAC FRAG_MODULE;
      ALL_TAC] THEN
    USE_THEN "fz" (fun th -> ASM_SIMP_TAC[th;
      INT_ARITH `~(q = &1) ==> ~(q - &1 = &0)`]) THEN
    CONV_TAC FRAG_MODULE;
    (* g_b is a chain map *)
    REWRITE_TAC[VALID_CHAIN_MAP_ALT] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [EXPAND_TAC "gm" THEN MATCH_MP_TAC VALID_MAP_ON_GENERATORS THEN
      REPEAT STRIP_TAC THEN REWRITE_TAC[INT_ADD_RID] THEN
      MATCH_MP_TAC(MESON[COMBINATION_GENERATOR]
        `!m n g. m n g
                 ==> combination_in m n (generator_combination
                   n g)`) THEN
      ASM_REWRITE_TAC[TENSOR_PRODUCT_CLAUSES; INT_ADD_RID];
      ALL_TAC] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`cob:chain_complex`; `N:chain_complex`; `n:int`;
      `n:int`; `&0`; `x:generator frag`; `frag_of (u0:generator)`]
      TENSOR_DIFFERENTIAL_AT) THEN
    ASM_REWRITE_TAC[INT_ADD_RID] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[CONJUNCT2 TENSOR_FRAG_CLAUSES] THEN
    CONV_TAC FRAG_MODULE;
    (* D h_b + h_b D = 1 - g_b f_b *)
    GEN_TAC THEN MATCH_MP_TAC TENSOR_GENERATOR_INDUCT THEN
    BETA_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[MAP_FRAG_ADDITIVE; COMPLEX_DIFFERENTIAL_ADDITIVE;
      CONJUNCT2 TENSOR_FRAG_CLAUSES] THEN
    REPEAT CONJ_TAC THEN
    TRY(REPEAT GEN_TAC THEN CONV_TAC FRAG_MODULE THEN NO_TAC) THEN
    MAP_EVERY X_GEN_TAC [`p:int`; `q:int`; `a:generator`;
      `b:generator`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) STRIP_ASSUME_TAC) THEN
    USE_THEN "car" (MP_TAC o SPECL [`p:int`; `q:int`; `a:generator`;
      `b:generator`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "tdiff" (MP_TAC o SPECL [`p:int`; `q:int`; `a:generator`;
      `b:generator`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "hv" (MP_TAC o SPECL [`p + q:int`; `p:int`; `q:int`;
      `frag_of (a:generator)`; `frag_of (b:generator)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[COMPLEX_DIFFERENTIAL_CMUL] THEN
    MP_TAC(ISPECL [`cob:chain_complex`; `N:chain_complex`;
      `(p + q) + &1`; `p:int`; `q + &1`; `frag_of (a:generator)`;
      `map_frag chi' q (frag_of b)`] TENSOR_DIFFERENTIAL_AT) THEN
    ASM_REWRITE_TAC[INT_ADD_ASSOC] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[MAP_FRAG_ADDITIVE; MAP_FRAG_FRAG_EXTEND; MAP_FRAG_CMUL;
      COMPLEX_DIFFERENTIAL_ADDITIVE] THEN
    USE_THEN "hv" (fun th -> ASM_SIMP_TAC[th;
      COMPLEX_DIFFERENTIAL_CMUL]) THEN
    REWRITE_TAC[INT_ARITH `(q + &1) - &1 = q /\ (q - &1) + &1 = q`;
      SIGN_POWER_ADD; SIGN_POWER_VALUES] THEN
    ASM_CASES_TAC `q = &0` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      SUBGOAL_THEN `b:generator = u0` SUBST_ALL_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[CONJUNCT2 TENSOR_FRAG_CLAUSES; MAP_FRAG_ADDITIVE;
        INT_ADD_RID; COMPLEX_DIFFERENTIAL_ADDITIVE;
        FRAG_MODULE `frag_cmul k (frag_0:generator frag) = frag_0`] THEN
      CONV_TAC FRAG_MODULE;
      ALL_TAC] THEN
    USE_THEN "fz" (fun th -> ASM_SIMP_TAC[th]) THEN
    USE_THEN "chi1" (MP_TAC o SPECL [`q:int`;
      `frag_of (b:generator)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o AP_TERM `tensor_frag (p:int) (q:int)
      (frag_of (a:generator))`) THEN
    REWRITE_TAC[CONJUNCT2 TENSOR_FRAG_CLAUSES] THEN
    DISJ_CASES_THEN SUBST1_TAC (SPEC `p:int` SIGN_POWER_CASES) THEN
    CONV_TAC FRAG_MODULE;
    (* f_b h_b = 0 *)
    GEN_TAC THEN MATCH_MP_TAC TENSOR_GENERATOR_INDUCT THEN
    BETA_TAC THEN
    REWRITE_TAC[MAP_FRAG_ADDITIVE] THEN
    REPEAT CONJ_TAC THEN
    TRY(REPEAT GEN_TAC THEN CONV_TAC FRAG_MODULE THEN NO_TAC) THEN
    MAP_EVERY X_GEN_TAC [`p:int`; `q:int`; `a:generator`;
      `b:generator`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) STRIP_ASSUME_TAC) THEN
    USE_THEN "car" (MP_TAC o SPECL [`p:int`; `q:int`; `a:generator`;
      `b:generator`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "hv" (fun th -> ASM_SIMP_TAC[th]) THEN
    REWRITE_TAC[MAP_FRAG_CMUL] THEN
    MATCH_MP_TAC(FRAG_MODULE
      `x = frag_0 ==> frag_cmul k x = (frag_0:generator frag)`) THEN
    USE_THEN "fz" MATCH_MP_TAC THEN ASM_ARITH_TAC;
    (* h_b g_b = 0 *)
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "hv" (fun th -> ASM_SIMP_TAC[th]) THEN
    ASM_SIMP_TAC[CONJUNCT2 TENSOR_FRAG_CLAUSES] THEN
    CONV_TAC FRAG_MODULE;
    (* h_b h_b = 0 *)
    GEN_TAC THEN MATCH_MP_TAC TENSOR_GENERATOR_INDUCT THEN
    BETA_TAC THEN
    REWRITE_TAC[MAP_FRAG_ADDITIVE] THEN
    REPEAT CONJ_TAC THEN
    TRY(REPEAT GEN_TAC THEN CONV_TAC FRAG_MODULE THEN NO_TAC) THEN
    MAP_EVERY X_GEN_TAC [`p:int`; `q:int`; `a:generator`;
      `b:generator`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) STRIP_ASSUME_TAC) THEN
    USE_THEN "car" (MP_TAC o SPECL [`p:int`; `q:int`; `a:generator`;
      `b:generator`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "hv" (fun th -> ASM_SIMP_TAC[th]) THEN
    REWRITE_TAC[MAP_FRAG_CMUL] THEN
    USE_THEN "hv" (fun th -> ASM_SIMP_TAC[th]) THEN
    ASM_SIMP_TAC[CONJUNCT2 TENSOR_FRAG_CLAUSES] THEN
    CONV_TAC FRAG_MODULE]);;

(* a map that lowers a filtration F by one on the chains of degree n of
   a complex, and is 0 on those in F (&0), is nilpotent on F (&m): its
   m + 1-st power is 0 there (for the bounds of Lemmas loopreda and
   loopredb) *)
let FILTRATION_ITER_NILPOTENT = prove
 (`!F U c n.
     (!k y. y IN group_carrier (FST (complex_of c) n) /\ y IN F k
            ==> U y IN group_carrier (FST (complex_of c) n) /\
                U y IN F (k - &1)) /\
     (!y. y IN group_carrier (FST (complex_of c) n) /\ y IN F (&0)
          ==> U y = frag_0)
     ==> !m y. y IN group_carrier (FST (complex_of c) n) /\
               y IN F (&m)
               ==> ITER (SUC m) U y = frag_0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[ITER_ALT] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[CONJUNCT2 ITER_ALT] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  SUBGOAL_THEN `&m:int = &(SUC m) - &1` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN INT_ARITH_TAC;
    ASM_MESON_TAC[]]);;

(* a tensor whose right factor has a degree m with 0 <= m <= k lies in
   right_degree_filtration k *)
let TENSOR_FRAG_RIGHT_DEGREE = prove
 (`!e m u v k. &0 <= m /\ m <= k
               ==> tensor_frag e m u v IN right_degree_filtration k`,
  REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[CONJUNCT1 TENSOR_FRAG_GENERATORS] THEN
  MATCH_MP_TAC(el 4 (CONJUNCTS RIGHT_DEGREE_FILTRATION_CLOSED)) THEN
  X_GEN_TAC `a:generator` THEN DISCH_TAC THEN BETA_TAC THEN
  ONCE_REWRITE_TAC[CONJUNCT2 TENSOR_FRAG_GENERATORS] THEN
  MATCH_MP_TAC(el 4 (CONJUNCTS RIGHT_DEGREE_FILTRATION_CLOSED)) THEN
  X_GEN_TAC `b:generator` THEN DISCH_TAC THEN BETA_TAC THEN
  REWRITE_TAC[TENSOR_FRAG_CLAUSES; right_degree_filtration; IN_ELIM_THM;
    FRAG_SUPPORT_OF; IN_SING] THEN
  ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Lemma "The right reduction".                                              *)
(* ------------------------------------------------------------------------- *)

(* Lemma loopredb, bp-m8.tex: red_b of loop_space is a valid reduction
   from hat to Omega; chi', fb, gb, hb and redb are written as in
   loop_space (chi' is tensor_contraction there), with bp and unit
   expanded *)
let LOOP_RIGHT_REDUCTION = prove
 (`!X gx cm r dl bb clgb cob ut hat chi' fb gb hb redb.
     valid_simplicial_set X /\ reduced_simplicial_set X /\
     (!x. ~simplicial_member X (&1) x) /\
     gx = group_simplicial_set (loop_group X) /\
     cm = tensor_product (chains X) (chains gx) /\
     twisted_eilenberg_zilber (canonical_twisting X (loop_group X)) cm =
     (r,Pert dl bb) /\
     clgb = simplicial_coalgebra X (chains X) /\ cob = cobar clgb /\
     ut = tensor_product cob (reduction_bottom r) /\
     hat = perturbed_complex ut (cobar_twisting_perturbation clgb ut) /\
     chi' = compose_maps_memoized (reduction_f r)
              (compose_maps
                 (twisted_product_contraction X (reduction_top r))
                 (reduction_g r)) /\
     fb = map_on_generators ut cob (&0) (\n t.
            match t with
              Tnpr (Deg p w) (Deg q z) ->
                if q = &0 then generator_combination n w
                else zero_combination n
            | _ -> zero_combination n) /\
     gb = map_on_generators cob ut (&0) (\n w.
            generator_combination n
              (Tnpr (Deg n w)
                 (Deg (&0) (Tnpr (Deg (&0) (Gmsm (base_point X)))
                              (Deg (&0) (Gmsm (Loop []))))))) /\
     hb = tensor_maps ut ut (identity_map cob) chi' /\
     redb = special_perturbation_lemma (Rdct ut cob fb gb hb)
              (Pert (cobar_twisting_perturbation clgb ut)
                 right_degree_bound)
              hat
     ==> valid_reduction redb /\ reduction_top redb = hat /\
         reduction_bottom redb = cob`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun v -> FIRST_X_ASSUM(SUBST_ALL_TAC o check
    ((=) v o lhs o concl)))
   [`redb:reduction`; `cm:chain_complex`; `gx:simplicial_set`] THEN
  (* the reduction (f_b, g_b, h_b) *)
  MP_TAC(SPECL [`X:simplicial_set`; `r:reduction`; `dl:linear_map`;
    `bb:int->generator->int`; `clgb:coalgebra`; `cob:chain_complex`;
    `ut:chain_complex`; `chi':linear_map`; `fb:linear_map`;
    `gb:linear_map`; `hb:linear_map`] LOOP_RIGHT_BASE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  (* Lemma "The twisting by the cobar construction" for N = M_t *)
  MP_TAC(SPECL [`X:simplicial_set`;
    `group_simplicial_set (loop_group X)`;
    `tensor_product (chains X)
       (chains (group_simplicial_set (loop_group X)))`;
    `r:reduction`; `dl:linear_map`; `bb:int->generator->int`;
    `clgb:coalgebra`; `cob:chain_complex`;
    `tensor_product cob (tensor_product (chains X)
       (chains (group_simplicial_set (loop_group X))))`;
    `ut:chain_complex`;
    `perturbed_complex (tensor_product cob (tensor_product (chains X)
       (chains (group_simplicial_set (loop_group X)))))
       (cobar_twisting_perturbation clgb (tensor_product cob
         (tensor_product (chains X)
           (chains (group_simplicial_set (loop_group X))))))`;
    `hat:chain_complex`] COBAR_TWISTED_COMPLEXES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`X:simplicial_set`; `clgb:coalgebra`;
    `cob:chain_complex`; `reduction_bottom r`; `ut:chain_complex`;
    `cobar_twisting_perturbation clgb ut`]
    COBAR_TWISTING_PERTURBATION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`X:simplicial_set`; `r:reduction`; `dl:linear_map`;
    `bb:int->generator->int`] LOOP_LOW_DEGREES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`X:simplicial_set`; `r:reduction`; `dl:linear_map`;
    `bb:int->generator->int`; `chi':linear_map`]
    LOOP_TENSOR_CONTRACTION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ABBREV_TAC `N = reduction_bottom r` THEN
  ABBREV_TAC `dt = cobar_twisting_perturbation clgb ut` THEN
  (* the equations of ut, hat, f_b, g_b and h_b, turned around *)
  MAP_EVERY (fun v -> FIRST_X_ASSUM(fun th ->
      if is_eq(concl th) && lhs(concl th) = v then ASSUME_TAC(SYM th)
      else failwith "")) [`ut:chain_complex`; `hat:chain_complex`;
    `fb:linear_map`; `gb:linear_map`; `hb:linear_map`;
    `chi':linear_map`; `cob:chain_complex`; `clgb:coalgebra`] THEN
  SUBGOAL_THEN
   `valid_map hb /\ map_source hb = ut /\ map_target hb = ut /\
    map_degree hb = &1 /\ valid_complex ut`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `valid_reduction (Rdct ut cob fb gb hb)` THEN
    REWRITE_TAC[valid_reduction] THEN SIMP_TAC[];
    ALL_TAC] THEN
  (* h_b on tensors *)
  SUBGOAL_THEN
   `!n p q u v.
      u IN group_carrier (FST (complex_of cob) p) /\
      v IN group_carrier (FST (complex_of N) q)
      ==> map_frag hb n (tensor_frag p q u v) =
          frag_cmul (sign_power p)
            (tensor_frag p (q + &1) u (map_frag chi' q v))`
  (LABEL_TAC "hv") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN EXPAND_TAC "hb" THEN
    SUBST1_TAC(SYM(ASSUME `tensor_product cob N = ut`)) THEN
    MP_TAC(ISPECL [`tensor_product cob N`; `tensor_product cob N`;
      `identity_map cob`; `chi':linear_map`; `n:int`; `p:int`; `q:int`;
      `u:generator frag`; `v:generator frag`] TENSOR_MAPS_FRAG) THEN
    ASM_REWRITE_TAC[VALID_IDENTITY_MAP; MAP_FRAG_IDENTITY_MAP] THEN
    REWRITE_TAC[INT_MUL_LID; INT_ADD_RID; identity_map;
      map_source; map_target; map_degree];
    ALL_TAC] THEN
  (* h_b raises the degree of the right factor by at most one *)
  SUBGOAL_THEN
   `!n j y. y IN group_carrier (FST (complex_of ut) n) /\
            y IN right_degree_filtration j
            ==> map_frag hb n y IN right_degree_filtration (j + &1)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[MAP_FRAG_ON_GENERATORS] THEN
    MATCH_MP_TAC(el 4 (CONJUNCTS RIGHT_DEGREE_FILTRATION_CLOSED)) THEN
    X_GEN_TAC `t:generator` THEN DISCH_TAC THEN BETA_TAC THEN
    SUBGOAL_THEN `complex_member ut n t` MP_TAC THENL
     [UNDISCH_TAC `y IN group_carrier (FST (complex_of ut) n)` THEN
      REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM; SUBSET] THEN
      ASM_MESON_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC `y IN right_degree_filtration j` THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
      [right_degree_filtration] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `t:generator`) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`p:int`; `w:generator`; `q:int`;
      `z:generator`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
    SUBST1_TAC(SYM(ASSUME `tensor_product cob N = ut`)) THEN
      REWRITE_TAC[TENSOR_PRODUCT_CLAUSES] THEN
    STRIP_TAC THEN
    REWRITE_TAC[GSYM(CONJUNCT1 TENSOR_FRAG_CLAUSES)] THEN
    USE_THEN "hv" (fun th -> ASM_SIMP_TAC[th; FRAG_OF_CARRIER]) THEN
    MATCH_MP_TAC(MESON[RIGHT_DEGREE_FILTRATION_CLOSED]
      `!k c x. x IN right_degree_filtration k
               ==> frag_cmul c x IN right_degree_filtration k`) THEN
    MATCH_MP_TAC TENSOR_FRAG_RIGHT_DEGREE THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ut:chain_complex`; `cob:chain_complex`;
    `fb:linear_map`; `gb:linear_map`; `hb:linear_map`; `dt:linear_map`;
    `right_degree_bound`; `hat:chain_complex`]
    VALID_SPECIAL_PERTURBATION_LEMMA) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[valid_perturbation; PERTURBED_COMPLEX_PARTS] THEN
    REPEAT CONJ_TAC THENL
     [(* the bound *)
      MAP_EVERY X_GEN_TAC [`n:int`; `t:generator`] THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o check (fun th -> concl th =
        `complex_member ut n t`)) THEN
      SUBST1_TAC(SYM(ASSUME `tensor_product cob N = ut`)) THEN
      DISCH_THEN(fun th -> MP_TAC th THEN MP_TAC(MATCH_MP
        (CONJUNCT1(CONJUNCT2 TENSOR_PRODUCT_CLAUSES)) th)) THEN
      REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`p:int`; `q:int`; `w:generator`;
        `z:generator`] THEN
      DISCH_THEN SUBST_ALL_TAC THEN
      REWRITE_TAC[TENSOR_PRODUCT_CLAUSES] THEN STRIP_TAC THEN
      SUBGOAL_THEN `&0 <= q` ASSUME_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[right_degree_bound] THEN
      CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
      REWRITE_TAC[injectivity "generator";
        injectivity "graded_generator"] THEN
      CONV_TAC(TOP_DEPTH_CONV UNWIND_CONV) THEN
      REWRITE_TAC[EXISTS_UNIQUE_REFL; SELECT_REFL] THEN
      CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      FIRST_X_ASSUM(X_CHOOSE_THEN `m:num` SUBST_ALL_TAC o
        GEN_REWRITE_RULE I [GSYM INT_OF_NUM_EXISTS] o check
        (fun th -> concl th = `&0 <= q`)) THEN
      REWRITE_TAC[INT_OF_NUM_ADD; NUM_OF_INT_OF_NUM; GSYM ADD1] THEN
      MP_TAC(ISPECL [`right_degree_filtration`;
        `\y. map_frag hb (n - &1) (map_frag dt n y)`;
        `ut:chain_complex`; `n:int`] FILTRATION_ITER_NILPOTENT) THEN
      ANTS_TAC THENL
       [BETA_TAC THEN
        SUBGOAL_THEN
         `!k y. y IN group_carrier (FST (complex_of ut) n) /\
                y IN right_degree_filtration k
                ==> map_frag dt n y IN
                    group_carrier (FST (complex_of ut) (n - &1)) /\
                    map_frag dt n y IN right_degree_filtration (k - &2)`
        ASSUME_TAC THENL
         [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
          MP_TAC(ISPECL [`dt:linear_map`; `n:int`; `y:generator frag`]
            MAP_FRAG_IN_CARRIER) THEN
          ASM_REWRITE_TAC[INT_ARITH `n + -- &1 = n - &1`];
          ALL_TAC] THEN
        CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
         [FIRST_X_ASSUM(MP_TAC o SPECL [`k:int`;
           `y:generator frag`]) THEN
          ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
           [MP_TAC(ISPECL [`hb:linear_map`; `n - &1`;
              `map_frag dt n y`] MAP_FRAG_IN_CARRIER) THEN
            ASM_REWRITE_TAC[INT_ARITH `n - &1 + &1 = n`];
            SUBST1_TAC(INT_ARITH `k - &1 = (k - &2) + &1`) THEN
            FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
          FIRST_X_ASSUM(MP_TAC o SPECL [`&0`; `y:generator frag`]) THEN
          ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
          SUBGOAL_THEN `map_frag dt n y = frag_0` SUBST1_TAC THENL
           [MATCH_MP_TAC(last(CONJUNCTS
              RIGHT_DEGREE_FILTRATION_CLOSED)) THEN
            EXISTS_TAC `&0 - &2` THEN ASM_REWRITE_TAC[] THEN
            INT_ARITH_TAC;
            REWRITE_TAC[MAP_FRAG_ADDITIVE]]];
        ALL_TAC] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[FRAG_OF_CARRIER] THEN
      REWRITE_TAC[right_degree_filtration; IN_ELIM_THM;
        FRAG_SUPPORT_OF; IN_SING] THEN
      MESON_TAC[INT_LE_REFL; INT_POS];
      (* the members of hat (that hat is valid is solved above) *)
      SUBST1_TAC(SYM(ASSUME `tensor_product cob N = ut`)) THEN
      MATCH_MP_TAC TENSOR_MEMBER_EXTENSIONAL THEN ASM_REWRITE_TAC[];
      (* the differential of hat is d + delta *)
      MP_TAC(CONJUNCT2(ISPECL [`ut:chain_complex`; `dt:linear_map`]
        PERTURBED_COMPLEX_PARTS)) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      (* delta g_b = 0 *)
      REPEAT STRIP_TAC THEN EXPAND_TAC "gb" THEN
      REWRITE_TAC[MAP_ON_GENERATORS_PARTS;
        CHAIN_OF_GENERATOR_COMBINATION] THEN
      REWRITE_TAC[GSYM(CONJUNCT1 TENSOR_FRAG_CLAUSES)] THEN
      REWRITE_TAC[GSYM(CONJUNCT1 TENSOR_FRAG_GENERATORS)] THEN
      REWRITE_TAC[CONJUNCT1 TENSOR_FRAG_CLAUSES] THEN
      ASM_SIMP_TAC[]];
    SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Theorem "IS_SPACE_LOOP_SPACE".                                            *)
(* ------------------------------------------------------------------------- *)

(* the hypotheses of loop_space, in the degrees 1 to m (bp-m8.tex, "The
   hypotheses"), with X for space_simplicial_set s: s is a space, X is
   reduced and has no members in the dimensions 1 to m, the differential
   of space_top s vanishes in the degrees 1 to m, and the effective
   complex has no generators in the degrees 1 to m *)
let reduced_space = new_definition
  `reduced_space m s <=>
     is_space s /\ reduced_simplicial_set (space_simplicial_set s) /\
     (!n x. &1 <= n /\ n <= m
            ==> ~simplicial_member (space_simplicial_set s) n x) /\
     (!n x. &1 <= n /\ n <= m /\ complex_member (space_top s) n x
            ==> chain_of (differential (space_top s) n x) = frag_0) /\
     (!n. &1 <= n /\ n <= m
          ==> basis (efhm_effective (space_efhm s)) n = [])`;;

(* Theorem loopspace, bp-m8.tex: loop_space takes an m-reduced space to
   an (m - 1)-reduced one, for m >= 1, with the simplicial set G X *)
let IS_SPACE_LOOP_SPACE = prove
 (`!m s. &1 <= m /\ reduced_space m s
         ==> reduced_space (m - &1) (loop_space s) /\
             space_simplicial_set (loop_space s) =
             group_simplicial_set (loop_group
               (space_simplicial_set s))`,
  HOLE_TAC);;

(* proof of Corollary iterated, bp-m8.tex, the start of the induction:
   the sphere S^n (n >= 1) is (n - 1)-reduced; its simplices are * and
   s_n, and its effective homology is the trivial equivalence of its
   chain complex (Lemma triv) *)
let SPHERE_REDUCED_SPACE = prove
 (`!n. &1 <= n ==> reduced_space (n - &1) (sphere n)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP IS_SPACE_SPHERE) THEN
  REWRITE_TAC[reduced_space] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th] THEN MP_TAC th) THEN
  REWRITE_TAC[sphere; finite_space; effective_space;
    space_simplicial_set; space_top; space_efhm;
    effective_homology_of_effective; efhm_equivalence; efhm_effective;
    trivial_equivalence; equivalence_top; trivial_reduction;
    reduction_top; effective_chains; effective_chain_complex;
    effective_complex; is_space; valid_efhm; valid_effective] THEN
  ABBREV_TAC `t = [(&0,"*",[]:abstract_simplex list);
                   (n,APPEND "s" (string_of_int n),
                    list_init (n + &1)
                      (\i. degenerate_vertex (n - &1) "*"))]` THEN
  SUBGOAL_THEN
   `!k x. simplicial_member (finite_simplicial_set t) k x
          ==> k = &0 /\ x = Cell "*" \/ k = n`
  ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN
    REWRITE_TAC[FINITE_SIMPLICIAL_SET_MEMBER; MEM; PAIR_EQ] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[reduced_simplicial_set] THEN
    MP_TAC(ISPEC `t:(int#string#abstract_simplex list)list`
      FINITE_SIMPLICIAL_SET_BASE) THEN
    ANTS_TAC THENL
     [EXPAND_TAC "t" THEN REWRITE_TAC[EX];
      ALL_TAC] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `MEM (&0,v,faces:abstract_simplex list)
        (t:(int#string#abstract_simplex list)list)` THEN
    EXPAND_TAC "t" THEN REWRITE_TAC[MEM; PAIR_EQ] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`&0`; `x:simplex`]) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[INT_ARITH `&1 <= n ==> ~(&0 = n)`];
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`n':int`; `x:simplex`]) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    REWRITE_TAC[CHAINS_MEMBER] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`n':int`; `x':simplex`]) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(MESON[list_CASES; MEM]
      `!l:generator list. (!x. ~MEM x l) ==> l = []`) THEN
    ASM_REWRITE_TAC[basis; CHAINS_MEMBER] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`n':int`; `x':simplex`]) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Corollary "IS_SPACE_ITERATED_LOOP_SPACE".                                 *)
(* ------------------------------------------------------------------------- *)

(* Corollary iterated, bp-m8.tex: for n >= 1 and 0 <= k < n, ITER k
   loop_space (sphere n) is (n - 1 - k)-reduced, and its simplicial set
   is G^k S^n, ITER k of loop_group (with group_simplicial_set) on that
   of the sphere *)
let ITERATED_LOOP_SPACE_REDUCED = prove
 (`!n k. &1 <= n /\ &k < n
         ==> reduced_space ((n - &1) - &k) (ITER k loop_space
           (sphere n)) /\
             space_simplicial_set (ITER k loop_space (sphere n)) =
             ITER k (\x. group_simplicial_set (loop_group x))
               (space_simplicial_set (sphere n))`,
  GEN_TAC THEN INDUCT_TAC THENL
   [SIMP_TAC[ITER; INT_SUB_RZERO; SPHERE_REDUCED_SPACE];
    ALL_TAC] THEN
  REWRITE_TAC[ITER; GSYM INT_OF_NUM_SUC] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`(n - &1) - &k`; `ITER k loop_space (sphere n)`]
    IS_SPACE_LOOP_SPACE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[INT_ARITH `(n - &1) - (k + &1) = (n - &1 - k) - &1`]
  THEN SIMP_TAC[]);;

(* Corollary iterated, bp-m8.tex: in particular ITER k loop_space (sphere
   n) is a space *)
let IS_SPACE_ITERATED_LOOP_SPACE = prove
 (`!n k. &1 <= n /\ &k < n
         ==> is_space (ITER k loop_space (sphere n))`,
  MESON_TAC[ITERATED_LOOP_SPACE_REDUCED; reduced_space]);;
