(* ========================================================================= *)
(* The effective homology of the classifying space (blueprint, section      *)
(* "M7", subsections "The contraction of the total space" and "The          *)
(* effective homology of the classifying space"): low degrees, the          *)
(* contraction of the total space, the twisting by the bar construction,    *)
(* the two reductions of classifying_space, and IS_SPACE_CLASSIFYING_SPACE. *)
(*                                                                           *)
(* Notation of the statements: g is a valid simplicial group whose          *)
(* simplicial set F is reduced, W is classifying_simplicial_set g, the      *)
(* universal twisting t = universal_twisting g W, M = tensor_product        *)
(* (chains W) (chains F), and twisted_eilenberg_zilber t M = (r,Pert dl     *)
(* bb), so that reduction_bottom r is M_t.                                   *)
(* ========================================================================= *)

needs "proof/bar.ml";;

(* ------------------------------------------------------------------------- *)
(* Lemma "Low degrees".                                                      *)
(* ------------------------------------------------------------------------- *)

(* A has one generator e in degree 0 and no differential in degree 1;
   C(W) has one generator in degree 0 and none in degree 1; M and M_t
   have one generator u_0 in degree 0, none in negative degrees, and no
   differential in degree 1; chains T has one generator in degree 0 *)
let LOW_DEGREES = prove
 (`!g r dl bb.
     valid_simplicial_group g /\
     reduced_simplicial_set (group_simplicial_set g) /\
     twisted_eilenberg_zilber
       (universal_twisting g (classifying_simplicial_set g))
       (tensor_product (chains (classifying_simplicial_set g))
          (chains (group_simplicial_set g))) =
     (r,Pert dl bb)
     ==> (!x. complex_member (chains (group_simplicial_set g)) (&0) x <=>
              x = Gmsm (base_point (group_simplicial_set g))) /\
         degree_one_cycles (chains (group_simplicial_set g)) /\
         (!x. complex_member (chains (classifying_simplicial_set g)) (&0) x
              <=> x = Gmsm (Gbar [])) /\
         (!x. ~complex_member (chains (classifying_simplicial_set g)) (&1)
                 x) /\
         (!x. complex_member
                (tensor_product (chains (classifying_simplicial_set g))
                   (chains (group_simplicial_set g))) (&0) x <=>
              x = Tnpr (Deg (&0) (Gmsm (Gbar [])))
                    (Deg (&0) (Gmsm (base_point (group_simplicial_set g)))))
         /\
         (!n x. complex_member
                  (tensor_product (chains (classifying_simplicial_set g))
                     (chains (group_simplicial_set g))) n x
                ==> &0 <= n) /\
         degree_one_cycles
           (tensor_product (chains (classifying_simplicial_set g))
              (chains (group_simplicial_set g))) /\
         complex_member (reduction_bottom r) =
         complex_member
           (tensor_product (chains (classifying_simplicial_set g))
              (chains (group_simplicial_set g))) /\
         degree_one_cycles (reduction_bottom r) /\
         (!x. complex_member
                (chains (twisted_product
                   (universal_twisting g (classifying_simplicial_set g))))
                (&0) x <=>
              x = Gmsm (base_point (twisted_product
                     (universal_twisting g (classifying_simplicial_set g)))))`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Theorem "The contraction".                                                *)
(* ------------------------------------------------------------------------- *)

(* (a) chi = universal_contraction is a valid map of degree 1 on chains
   T, with chi (pair_frag b a) = (-1)^(n+1) pair_frag (a; b) e_(n+1);
   (b) d chi + chi d is the identity in degrees n >= 1, chi is 0 in
   degree 0, and chi chi = 0; (c) h chi = 0 for the Shih homotopy and
   h' chi = 0 for the homotopy of r *)
let UNIVERSAL_CONTRACTION = prove
 (`!g r dl bb.
     valid_simplicial_group g /\
     reduced_simplicial_set (group_simplicial_set g) /\
     twisted_eilenberg_zilber
       (universal_twisting g (classifying_simplicial_set g))
       (tensor_product (chains (classifying_simplicial_set g))
          (chains (group_simplicial_set g))) =
     (r,Pert dl bb)
     ==> valid_map (universal_contraction g (reduction_top r)) /\
         map_source (universal_contraction g (reduction_top r)) =
         reduction_top r /\
         map_target (universal_contraction g (reduction_top r)) =
         reduction_top r /\
         map_degree (universal_contraction g (reduction_top r)) = &1 /\
         (!n b a.
            abstract_member (classifying_simplicial_set g) n b /\
            abstract_member (group_simplicial_set g) n a
            ==> map_frag (universal_contraction g (reduction_top r)) n
                  (pair_frag b a) =
                frag_cmul (sign_power (n + &1))
                  (pair_frag (gbar_cone g n a b)
                     (simplicial_unit g (n + &1)))) /\
         (!n x.
            x IN group_carrier (FST (complex_of (reduction_top r)) n)
            ==> (&1 <= n
                 ==> frag_add
                       (SND (complex_of (reduction_top r)) (n + &1)
                          (map_frag (universal_contraction g
                             (reduction_top r)) n x))
                       (map_frag (universal_contraction g
                          (reduction_top r)) (n - &1)
                          (SND (complex_of (reduction_top r)) n x)) = x) /\
                (n = &0
                 ==> map_frag (universal_contraction g (reduction_top r))
                       n x = frag_0) /\
                map_frag (universal_contraction g (reduction_top r))
                  (n + &1)
                  (map_frag (universal_contraction g (reduction_top r)) n
                     x) = frag_0 /\
                map_frag (shih_homotopy (classifying_simplicial_set g)
                            (group_simplicial_set g)
                            (chains (product_set
                               (classifying_simplicial_set g)
                               (group_simplicial_set g)))) (n + &1)
                  (map_frag (universal_contraction g (reduction_top r)) n
                     x) = frag_0 /\
                map_frag (reduction_h r) (n + &1)
                  (map_frag (universal_contraction g (reduction_top r)) n
                     x) = frag_0)`,
  HOLE_TAC);;

(* (d) chi' = f' chi g' (tensor_contraction of classifying_space) is a
   valid map of degree 1 on M_t, D chi' + chi' D is the identity in
   degrees n >= 1, chi' is 0 in degree 0, and chi' chi' = 0 *)
let TENSOR_CONTRACTION = prove
 (`!g r dl bb.
     valid_simplicial_group g /\
     reduced_simplicial_set (group_simplicial_set g) /\
     twisted_eilenberg_zilber
       (universal_twisting g (classifying_simplicial_set g))
       (tensor_product (chains (classifying_simplicial_set g))
          (chains (group_simplicial_set g))) =
     (r,Pert dl bb)
     ==> valid_map (compose_maps_memoized (reduction_f r)
                      (compose_maps (universal_contraction g
                         (reduction_top r)) (reduction_g r))) /\
         map_source (compose_maps_memoized (reduction_f r)
                       (compose_maps (universal_contraction g
                          (reduction_top r)) (reduction_g r))) =
         reduction_bottom r /\
         map_target (compose_maps_memoized (reduction_f r)
                       (compose_maps (universal_contraction g
                          (reduction_top r)) (reduction_g r))) =
         reduction_bottom r /\
         map_degree (compose_maps_memoized (reduction_f r)
                       (compose_maps (universal_contraction g
                          (reduction_top r)) (reduction_g r))) = &1 /\
         (!n x.
            x IN group_carrier (FST (complex_of (reduction_bottom r)) n)
            ==> (&1 <= n
                 ==> frag_add
                       (SND (complex_of (reduction_bottom r)) (n + &1)
                          (map_frag (compose_maps_memoized (reduction_f r)
                             (compose_maps (universal_contraction g
                                (reduction_top r)) (reduction_g r))) n x))
                       (map_frag (compose_maps_memoized (reduction_f r)
                          (compose_maps (universal_contraction g
                             (reduction_top r)) (reduction_g r))) (n - &1)
                          (SND (complex_of (reduction_bottom r)) n x)) =
                     x) /\
                (n = &0
                 ==> map_frag (compose_maps_memoized (reduction_f r)
                       (compose_maps (universal_contraction g
                          (reduction_top r)) (reduction_g r))) n x =
                     frag_0) /\
                map_frag (compose_maps_memoized (reduction_f r)
                  (compose_maps (universal_contraction g
                     (reduction_top r)) (reduction_g r))) (n + &1)
                  (map_frag (compose_maps_memoized (reduction_f r)
                     (compose_maps (universal_contraction g
                        (reduction_top r)) (reduction_g r))) n x) =
                frag_0)`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Lemma "The twisting by the bar construction".                             *)
(* ------------------------------------------------------------------------- *)

(* the chains of a tensor product (N (x) Bar) whose support consists of
   generators (b (x) x) (x) v with |b| <= k *)
let left_left_filtration = new_definition
  `left_left_filtration k =
     {c:generator frag |
        !t. t IN frag_support c
            ==> ?q p b y r v. t = Tnpr (Deg q (Tnpr (Deg p b) y)) (Deg r v)
                              /\ p <= k}`;;

(* the chains whose support consists of generators z (x) [a_1 | ... | a_j]
   with j <= k *)
let bar_length_filtration = new_definition
  `bar_length_filtration k =
     {c:generator frag |
        !t. t IN frag_support c
            ==> ?q z r l. t = Tnpr (Deg q z) (Deg r (Abar l)) /\
                          &(LENGTH l) <= k}`;;

(* (a) for a valid complex N with the members of M whose differential is
   a derivation for the action R, the twisting delta of tensor_product N
   Bar is a valid map of degree -1, with delta (z (x) []) = 0 and delta (z
   (x) [x | v]) = (-1)^k R (z (x) x) (x) v, lowering the bar length by
   one; (b) the perturbed complex is valid *)
let BAR_TWISTING_PERTURBATION = prove
 (`!g N.
     valid_simplicial_group g /\
     reduced_simplicial_set (group_simplicial_set g) /\
     valid_complex N /\
     complex_member N =
     complex_member (tensor_product (chains (classifying_simplicial_set g))
                       (chains (group_simplicial_set g))) /\
     (!k q z y.
        z IN group_carrier (FST (complex_of N) k) /\
        y IN group_carrier
               (FST (complex_of (chains (group_simplicial_set g))) q)
        ==> SND (complex_of N) (k + q)
              (module_action g (tensor_frag k q z y)) =
            frag_add
              (module_action g
                 (tensor_frag (k - &1) q (SND (complex_of N) k z) y))
              (frag_cmul (sign_power k)
                 (module_action g
                    (tensor_frag k (q - &1) z
                       (SND (complex_of (chains (group_simplicial_set g)))
                          q y)))))
     ==> valid_map (bar_twisting_perturbation
                      (simplicial_group_algebra g
                         (chains (group_simplicial_set g)))
                      (tensor_product N (bar (simplicial_group_algebra g
                         (chains (group_simplicial_set g)))))) /\
         map_degree (bar_twisting_perturbation
                       (simplicial_group_algebra g
                          (chains (group_simplicial_set g)))
                       (tensor_product N (bar (simplicial_group_algebra g
                          (chains (group_simplicial_set g)))))) = -- &1 /\
         map_source (bar_twisting_perturbation
                       (simplicial_group_algebra g
                          (chains (group_simplicial_set g)))
                       (tensor_product N (bar (simplicial_group_algebra g
                          (chains (group_simplicial_set g)))))) =
         tensor_product N (bar (simplicial_group_algebra g
                                  (chains (group_simplicial_set g)))) /\
         map_target (bar_twisting_perturbation
                       (simplicial_group_algebra g
                          (chains (group_simplicial_set g)))
                       (tensor_product N (bar (simplicial_group_algebra g
                          (chains (group_simplicial_set g)))))) =
         tensor_product N (bar (simplicial_group_algebra g
                                  (chains (group_simplicial_set g)))) /\
         (!k z.
            z IN group_carrier (FST (complex_of N) k)
            ==> map_frag (bar_twisting_perturbation
                            (simplicial_group_algebra g
                               (chains (group_simplicial_set g)))
                            (tensor_product N
                               (bar (simplicial_group_algebra g
                                  (chains (group_simplicial_set g))))))
                  (k + &0) (tensor_frag k (&0) z (frag_of (Abar []))) =
                frag_0) /\
         (!k d m z x v.
            &1 <= d /\
            z IN group_carrier (FST (complex_of N) k) /\
            x IN group_carrier
                   (FST (complex_of (chains (group_simplicial_set g))) d) /\
            v IN group_carrier
                   (FST (complex_of (bar (simplicial_group_algebra g
                      (chains (group_simplicial_set g))))) m)
            ==> map_frag (bar_twisting_perturbation
                            (simplicial_group_algebra g
                               (chains (group_simplicial_set g)))
                            (tensor_product N
                               (bar (simplicial_group_algebra g
                                  (chains (group_simplicial_set g))))))
                  (k + (d + &1 + m))
                  (tensor_frag k (d + &1 + m) z (bar_prefix_frag d x v)) =
                frag_cmul (sign_power k)
                  (tensor_frag (k + d) m
                     (module_action g (tensor_frag k d z x)) v)) /\
         (!n j x.
            x IN group_carrier
                   (FST (complex_of (tensor_product N
                      (bar (simplicial_group_algebra g
                         (chains (group_simplicial_set g)))))) n) /\
            x IN bar_length_filtration j
            ==> map_frag (bar_twisting_perturbation
                            (simplicial_group_algebra g
                               (chains (group_simplicial_set g)))
                            (tensor_product N
                               (bar (simplicial_group_algebra g
                                  (chains (group_simplicial_set g))))))
                  n x IN bar_length_filtration (j - &1)) /\
         valid_complex
           (perturbed_complex
              (tensor_product N (bar (simplicial_group_algebra g
                 (chains (group_simplicial_set g)))))
              (bar_twisting_perturbation
                 (simplicial_group_algebra g
                    (chains (group_simplicial_set g)))
                 (tensor_product N (bar (simplicial_group_algebra g
                    (chains (group_simplicial_set g)))))))`,
  HOLE_TAC);;

(* (c) M and M_t satisfy the hypotheses; so ut and hat of
   classifying_space are valid complexes with the same members *)
let BAR_TWISTED_COMPLEXES = prove
 (`!g r dl bb.
     valid_simplicial_group g /\
     reduced_simplicial_set (group_simplicial_set g) /\
     twisted_eilenberg_zilber
       (universal_twisting g (classifying_simplicial_set g))
       (tensor_product (chains (classifying_simplicial_set g))
          (chains (group_simplicial_set g))) =
     (r,Pert dl bb)
     ==> valid_complex
           (perturbed_complex
              (tensor_product
                 (tensor_product (chains (classifying_simplicial_set g))
                    (chains (group_simplicial_set g)))
                 (bar (simplicial_group_algebra g
                    (chains (group_simplicial_set g)))))
              (bar_twisting_perturbation
                 (simplicial_group_algebra g
                    (chains (group_simplicial_set g)))
                 (tensor_product
                    (tensor_product (chains (classifying_simplicial_set g))
                       (chains (group_simplicial_set g)))
                    (bar (simplicial_group_algebra g
                       (chains (group_simplicial_set g))))))) /\
         valid_complex
           (perturbed_complex
              (tensor_product (reduction_bottom r)
                 (bar (simplicial_group_algebra g
                    (chains (group_simplicial_set g)))))
              (bar_twisting_perturbation
                 (simplicial_group_algebra g
                    (chains (group_simplicial_set g)))
                 (tensor_product (reduction_bottom r)
                    (bar (simplicial_group_algebra g
                       (chains (group_simplicial_set g))))))) /\
         complex_member
           (perturbed_complex
              (tensor_product (reduction_bottom r)
                 (bar (simplicial_group_algebra g
                    (chains (group_simplicial_set g)))))
              (bar_twisting_perturbation
                 (simplicial_group_algebra g
                    (chains (group_simplicial_set g)))
                 (tensor_product (reduction_bottom r)
                    (bar (simplicial_group_algebra g
                       (chains (group_simplicial_set g))))))) =
         complex_member
           (perturbed_complex
              (tensor_product
                 (tensor_product (chains (classifying_simplicial_set g))
                    (chains (group_simplicial_set g)))
                 (bar (simplicial_group_algebra g
                    (chains (group_simplicial_set g)))))
              (bar_twisting_perturbation
                 (simplicial_group_algebra g
                    (chains (group_simplicial_set g)))
                 (tensor_product
                    (tensor_product (chains (classifying_simplicial_set g))
                       (chains (group_simplicial_set g)))
                    (bar (simplicial_group_algebra g
                       (chains (group_simplicial_set g)))))))`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Lemma "The left reduction".                                               *)
(* ------------------------------------------------------------------------- *)

(* red_a of classifying_space is a valid reduction from hat to chains W
   (the objects ut, hat, f_a, g_a, h_a as classifying_space defines
   them) *)
let CLASSIFYING_LEFT_REDUCTION = prove
 (`!g r dl bb ut hat fa ga ha.
     valid_simplicial_group g /\
     reduced_simplicial_set (group_simplicial_set g) /\
     twisted_eilenberg_zilber
       (universal_twisting g (classifying_simplicial_set g))
       (tensor_product (chains (classifying_simplicial_set g))
          (chains (group_simplicial_set g))) =
     (r,Pert dl bb) /\
     ut = perturbed_complex
            (tensor_product
               (tensor_product (chains (classifying_simplicial_set g))
                  (chains (group_simplicial_set g)))
               (bar (simplicial_group_algebra g
                  (chains (group_simplicial_set g)))))
            (bar_twisting_perturbation
               (simplicial_group_algebra g (chains (group_simplicial_set g)))
               (tensor_product
                  (tensor_product (chains (classifying_simplicial_set g))
                     (chains (group_simplicial_set g)))
                  (bar (simplicial_group_algebra g
                     (chains (group_simplicial_set g)))))) /\
     hat = perturbed_complex
             (tensor_product (reduction_bottom r)
                (bar (simplicial_group_algebra g
                   (chains (group_simplicial_set g)))))
             (bar_twisting_perturbation
                (simplicial_group_algebra g
                   (chains (group_simplicial_set g)))
                (tensor_product (reduction_bottom r)
                   (bar (simplicial_group_algebra g
                      (chains (group_simplicial_set g)))))) /\
     fa = map_on_generators ut (chains (classifying_simplicial_set g)) (&0)
            (\n t.
               match t with
                 Tnpr (Deg q (Tnpr (Deg p b) (Deg s y))) (Deg rr v) ->
                   if s = &0 /\ rr = &0 then generator_combination n b
                   else zero_combination n
               | _ -> zero_combination n) /\
     ga = map_on_generators (chains (classifying_simplicial_set g)) ut (&0)
            (\n b.
               generator_combination n
                 (Tnpr (Deg n (Tnpr (Deg n b)
                         (Deg (&0) (Gmsm (base_point
                            (group_simplicial_set g))))))
                    (Deg (&0) (Abar [])))) /\
     ha = map_on_generators ut ut (&1)
            (\n t.
               match t with
                 Tnpr (Deg q (Tnpr (Deg d11 b) (Deg d12 x)))
                      (Deg d2 (Abar l)) ->
                   if d12 > &0 then
                     combination_of_terms (n + &1)
                       [(sign_power d11,
                         Tnpr (Deg d11 (Tnpr (Deg d11 b)
                                 (Deg (&0) (Gmsm (base_point
                                    (group_simplicial_set g))))))
                           (Deg (&1 + d12 + d2)
                              (Abar (CONS (Deg d12 x) l))))]
                   else zero_combination (n + &1)
               | _ -> zero_combination (n + &1))
     ==> valid_reduction
           (special_perturbation_lemma_2
              (Rdct ut (chains (classifying_simplicial_set g)) fa ga ha)
              (Pert (tensor_maps ut ut dl
                       (identity_map (bar (simplicial_group_algebra g
                          (chains (group_simplicial_set g))))))
                 left_left_degree_bound)
              hat) /\
         reduction_top
           (special_perturbation_lemma_2
              (Rdct ut (chains (classifying_simplicial_set g)) fa ga ha)
              (Pert (tensor_maps ut ut dl
                       (identity_map (bar (simplicial_group_algebra g
                          (chains (group_simplicial_set g))))))
                 left_left_degree_bound)
              hat) = hat /\
         reduction_bottom
           (special_perturbation_lemma_2
              (Rdct ut (chains (classifying_simplicial_set g)) fa ga ha)
              (Pert (tensor_maps ut ut dl
                       (identity_map (bar (simplicial_group_algebra g
                          (chains (group_simplicial_set g))))))
                 left_left_degree_bound)
              hat) = chains (classifying_simplicial_set g)`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Lemma "The right reduction".                                              *)
(* ------------------------------------------------------------------------- *)

(* red_b of classifying_space is a valid reduction from hat to Bar, and
   the chain of its map f on a generator is that of f_b (the objects tu,
   hat, f_b, g_b, h_b as classifying_space defines them) *)
let CLASSIFYING_RIGHT_REDUCTION = prove
 (`!g r dl bb tu hat fb gb hb.
     valid_simplicial_group g /\
     reduced_simplicial_set (group_simplicial_set g) /\
     twisted_eilenberg_zilber
       (universal_twisting g (classifying_simplicial_set g))
       (tensor_product (chains (classifying_simplicial_set g))
          (chains (group_simplicial_set g))) =
     (r,Pert dl bb) /\
     tu = tensor_product (reduction_bottom r)
            (bar (simplicial_group_algebra g
               (chains (group_simplicial_set g)))) /\
     hat = perturbed_complex tu
             (bar_twisting_perturbation
                (simplicial_group_algebra g
                   (chains (group_simplicial_set g))) tu) /\
     fb = map_on_generators tu
            (bar (simplicial_group_algebra g
               (chains (group_simplicial_set g)))) (&0)
            (\n t.
               match t with
                 Tnpr (Deg p z) (Deg q v) ->
                   if p = &0 then generator_combination n v
                   else zero_combination n
               | _ -> zero_combination n) /\
     gb = map_on_generators
            (bar (simplicial_group_algebra g
               (chains (group_simplicial_set g)))) tu (&0)
            (\n v.
               generator_combination n
                 (Tnpr (Deg (&0) (Tnpr (Deg (&0) (Gmsm (Gbar [])))
                          (Deg (&0) (Gmsm (base_point
                             (group_simplicial_set g))))))
                    (Deg n v))) /\
     hb = tensor_maps tu tu
            (compose_maps_memoized (reduction_f r)
               (compose_maps (universal_contraction g (reduction_top r))
                  (reduction_g r)))
            (identity_map (bar (simplicial_group_algebra g
               (chains (group_simplicial_set g)))))
     ==> valid_reduction
           (special_perturbation_lemma_2
              (Rdct tu (bar (simplicial_group_algebra g
                          (chains (group_simplicial_set g)))) fb gb hb)
              (Pert (bar_twisting_perturbation
                       (simplicial_group_algebra g
                          (chains (group_simplicial_set g))) tu)
                 bar_length_bound)
              hat) /\
         reduction_top
           (special_perturbation_lemma_2
              (Rdct tu (bar (simplicial_group_algebra g
                          (chains (group_simplicial_set g)))) fb gb hb)
              (Pert (bar_twisting_perturbation
                       (simplicial_group_algebra g
                          (chains (group_simplicial_set g))) tu)
                 bar_length_bound)
              hat) = hat /\
         reduction_bottom
           (special_perturbation_lemma_2
              (Rdct tu (bar (simplicial_group_algebra g
                          (chains (group_simplicial_set g)))) fb gb hb)
              (Pert (bar_twisting_perturbation
                       (simplicial_group_algebra g
                          (chains (group_simplicial_set g))) tu)
                 bar_length_bound)
              hat) =
         bar (simplicial_group_algebra g (chains (group_simplicial_set g)))
         /\
         (!n x. complex_member hat n x
                ==> chain_of
                      (apply_map_generator
                         (reduction_f
                            (special_perturbation_lemma_2
                               (Rdct tu (bar (simplicial_group_algebra g
                                  (chains (group_simplicial_set g))))
                                  fb gb hb)
                               (Pert (bar_twisting_perturbation
                                        (simplicial_group_algebra g
                                           (chains (group_simplicial_set
                                              g))) tu)
                                  bar_length_bound)
                               hat)) n x) =
                    chain_of (apply_map_generator fb n x))`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Theorem "IS_SPACE_CLASSIFYING_SPACE".                                     *)
(* ------------------------------------------------------------------------- *)

(* the classifying space of a valid simplicial group with a reduced
   simplicial set F, from a space with the simplicial set F whose top
   complex has no differential in degree 1, is a space with the
   simplicial set W, which is reduced, and whose top complex has no
   differential in degree 1 *)
let IS_SPACE_CLASSIFYING_SPACE = prove
 (`!g sg.
     valid_simplicial_group g /\ is_space sg /\
     space_simplicial_set sg = group_simplicial_set g /\
     reduced_simplicial_set (group_simplicial_set g) /\
     degree_one_cycles (space_top sg)
     ==> is_space (classifying_space g sg) /\
         space_simplicial_set (classifying_space g sg) =
         classifying_simplicial_set g /\
         reduced_simplicial_set (classifying_simplicial_set g) /\
         degree_one_cycles (space_top (classifying_space g sg))`,
  HOLE_TAC);;
