(* ========================================================================= *)
(* The perturbation lemmas (blueprint, section "M4", subsection "The        *)
(* perturbation lemmas").  Throughout, a perturbation is called dl, not     *)
(* delta, which is the constant of the standard simplices.                  *)
(* ========================================================================= *)

needs "proof/reductions.ml";;

(* ITER, the iterates of a function; the library invents type variables,
   which the files of the port do not allow *)
type_invention_error := false;;
needs "Library/iter.ml";;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Definition "Valid perturbations".                                         *)
(* ------------------------------------------------------------------------- *)

(* the comment of perturbation, for the reduction it is used with: dl is a
   valid map of degree -1 on the generators of the top c, the perturbed
   complex is valid ((d + dl)^2 = 0), and for every generator x of C_n,
   bound n x >= 0 and (h dl)^(bound n x) x = 0 *)
let valid_perturbation = define
  `valid_perturbation (Rdct c d f g h) (Pert dl b) <=>
     valid_map dl /\ map_degree dl = -- &1 /\
     complex_member (map_source dl) = complex_member c /\
     complex_member (map_target dl) = complex_member c /\
     valid_complex (perturbed_complex c dl) /\
     !n x. complex_member c n x
           ==> &0 <= b n x /\
               ITER (num_of_int (b n x))
                 (\y. map_frag h (n - &1) (map_frag dl n y))
                 (frag_of x) = frag_0`;;

(* the map sigma = sum_i (-h dl)^i of the basic perturbation lemma, as
   basic_perturbation_lemma_with_top builds it from the top c, the
   homotopy h, the perturbation dl and its bound b *)
let perturbation_sigma = new_definition
  `perturbation_sigma c h dl b =
     map_on_generators c c (&0) (\n x.
       alternating_series (apply_map (compose_maps h dl)) (b n x)
         (generator_combination n x) (zero_combination n))`;;

(* the partial sum sum_(i<k) (-u)^i x of the series of the perturbation
   lemma *)
let perturbation_series = define
  `perturbation_series (u:generator frag->generator frag) 0 x = frag_0
    /\
   perturbation_series u (SUC k) x =
   frag_sub x (perturbation_series u k (u x))`;;

(* ------------------------------------------------------------------------- *)
(* Lemma "The series".                                                       *)
(* ------------------------------------------------------------------------- *)

(* alternating_series computes acc plus a partial sum of the series, when
   the k-th power of h dl kills its argument *)
let ALTERNATING_SERIES = prove
 (`!c d f g h dl b n t acc k.
     valid_reduction (Rdct c d f g h) /\
     valid_perturbation (Rdct c d f g h) (Pert dl b) /\
     combination_in (complex_member c) n t /\
     combination_in (complex_member c) n acc /\ &0 <= k /\
     ITER (num_of_int k) (\y. map_frag h (n - &1) (map_frag dl n y))
       (chain_of t) = frag_0
     ==> combination_in (complex_member c) n
           (alternating_series (apply_map (compose_maps h dl))
             k t acc) /\
         chain_of
           (alternating_series (apply_map (compose_maps h
             dl)) k t acc) =
         frag_add (chain_of acc)
           (perturbation_series
              (\y. map_frag h (n - &1) (map_frag dl n y))
              (num_of_int k) (chain_of t))`,
  HOLE_TAC);;

(* sigma is a valid map of degree 0 from c to c *)
let VALID_PERTURBATION_SIGMA = prove
 (`!c d f g h dl b.
     valid_reduction (Rdct c d f g h) /\
     valid_perturbation (Rdct c d f g h) (Pert dl b)
     ==> valid_map (perturbation_sigma c h dl b) /\
         map_source (perturbation_sigma c h dl b) = c /\
         map_target (perturbation_sigma c h dl b) = c /\
         map_degree (perturbation_sigma c h dl b) = &0`,
  HOLE_TAC);;

(* every chain is killed by a power of h dl, and from there on the
   partial sums are map_frag sigma: Phi x does not depend on k *)
let PERTURBATION_SERIES_SUM = prove
 (`!c d f g h dl b n x.
     valid_reduction (Rdct c d f g h) /\
     valid_perturbation (Rdct c d f g h) (Pert dl b) /\
     x IN group_carrier (FST (complex_of c) n)
     ==> ?k. !k'. k <= k'
                  ==> ITER k' (\y. map_frag h (n - &1)
                    (map_frag dl n y))
                        x = frag_0 /\
                      map_frag (perturbation_sigma c h dl b) n x =
                      perturbation_series
                        (\y. map_frag h (n - &1) (map_frag dl
                          n y)) k' x`,
  HOLE_TAC);;

(* Phi (1 + U) = 1 = (1 + U) Phi, with U = h dl *)
let PERTURBATION_SIGMA_INVERSE = prove
 (`!c d f g h dl b n x.
     valid_reduction (Rdct c d f g h) /\
     valid_perturbation (Rdct c d f g h) (Pert dl b) /\
     x IN group_carrier (FST (complex_of c) n)
     ==> map_frag (perturbation_sigma c h dl b) n
           (frag_add x (map_frag h (n - &1) (map_frag dl n x))) = x /\
         frag_add (map_frag (perturbation_sigma c h dl b) n x)
           (map_frag h (n - &1) (map_frag dl n
              (map_frag (perturbation_sigma c h dl b) n x))) = x`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Lemma "The key identity", with A = dl Phi.                                *)
(* ------------------------------------------------------------------------- *)

(* A = dl - dl h A = dl - A h dl, h Phi = h, and d A + A d + A g f A = 0 *)
let PERTURBATION_KEY_IDENTITY = prove
 (`!c d f g h dl b.
     valid_reduction (Rdct c d f g h) /\
     valid_perturbation (Rdct c d f g h) (Pert dl b)
     ==> (!n x.
            x IN group_carrier (FST (complex_of c) n)
            ==> map_frag dl n (map_frag (perturbation_sigma c h
              dl b) n x) =
                frag_sub (map_frag dl n x)
                  (map_frag dl n (map_frag h (n - &1)
                     (map_frag dl n
                        (map_frag (perturbation_sigma c h dl b)
                          n x))))) /\
         (!n x.
            x IN group_carrier (FST (complex_of c) n)
            ==> map_frag dl n (map_frag (perturbation_sigma c h
              dl b) n x) =
                frag_sub (map_frag dl n x)
                  (map_frag dl n
                     (map_frag (perturbation_sigma c h dl b) n
                        (map_frag h (n - &1) (map_frag dl n x))))) /\
         (!n x.
            x IN group_carrier (FST (complex_of c) n)
            ==> map_frag h n (map_frag (perturbation_sigma c h
              dl b) n x) =
                map_frag h n x) /\
         (!n x.
            x IN group_carrier (FST (complex_of c) n)
            ==> frag_add
                  (frag_add
                     (SND (complex_of c) (n - &1)
                        (map_frag dl n
                           (map_frag (perturbation_sigma c h
                             dl b) n x)))
                     (map_frag dl (n - &1)
                        (map_frag (perturbation_sigma c h dl b) (n - &1)
                           (SND (complex_of c) n x))))
                  (map_frag dl (n - &1)
                     (map_frag (perturbation_sigma c h dl b) (n - &1)
                        (map_frag g (n - &1) (map_frag f (n - &1)
                           (map_frag dl n
                              (map_frag (perturbation_sigma c h dl b) n
                                 x)))))) =
                frag_0)`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Theorem "The basic perturbation lemma".                                   *)
(* ------------------------------------------------------------------------- *)

(* the basic perturbation lemma with the perturbed top given: a valid
   reduction from new_c to the bottom perturbed by dl', with
   f' = f - f A h, g' = g - h A g, h' = h - h A h and dl' = f A g *)
let VALID_BASIC_PERTURBATION_LEMMA_WITH_TOP = prove
 (`!c d f g h dl b new_c bb.
     valid_reduction (Rdct c d f g h) /\
     valid_perturbation (Rdct c d f g h) (Pert dl b) /\
     valid_complex new_c /\ complex_member new_c = complex_member c /\
     (!n x. complex_member c n x
            ==> chain_of (differential new_c n x) =
                frag_add (chain_of (differential c n x))
                  (chain_of (apply_map_generator dl n x)))
     ==> ?f' g' h' dl'.
           basic_perturbation_lemma_with_top (Rdct c d f g h)
             (Pert dl b)
             new_c bb =
           (Rdct new_c (perturbed_complex d dl') f' g' h',
             Pert dl' bb) /\
           valid_reduction (Rdct new_c (perturbed_complex d dl')
             f' g' h') /\
           valid_map dl' /\ map_degree dl' = -- &1 /\
           complex_member (map_source dl') = complex_member d /\
           complex_member (map_target dl') = complex_member d /\
           (!n x.
              x IN group_carrier (FST (complex_of c) n)
              ==> map_frag f' n x =
                  frag_sub (map_frag f n x)
                    (map_frag f n (map_frag dl (n + &1)
                       (map_frag (perturbation_sigma c h dl b) (n + &1)
                          (map_frag h n x))))) /\
           (!n x.
              x IN group_carrier (FST (complex_of d) n)
              ==> map_frag g' n x =
                  frag_sub (map_frag g n x)
                    (map_frag h (n - &1) (map_frag dl n
                       (map_frag (perturbation_sigma c h dl b) n
                          (map_frag g n x))))) /\
           (!n x.
              x IN group_carrier (FST (complex_of c) n)
              ==> map_frag h' n x =
                  frag_sub (map_frag h n x)
                    (map_frag h n (map_frag dl (n + &1)
                       (map_frag (perturbation_sigma c h dl b) (n + &1)
                          (map_frag h n x))))) /\
           (!n x.
              x IN group_carrier (FST (complex_of d) n)
              ==> map_frag dl' n x =
                  map_frag f (n - &1) (map_frag dl n
                    (map_frag (perturbation_sigma c h dl b) n
                       (map_frag g n x))))`,
  HOLE_TAC);;

(* the basic perturbation lemma: a valid reduction from the top perturbed
   by dl to the bottom perturbed by dl', with the maps as above *)
let VALID_BASIC_PERTURBATION_LEMMA = prove
 (`!c d f g h dl b bb.
     valid_reduction (Rdct c d f g h) /\
     valid_perturbation (Rdct c d f g h) (Pert dl b)
     ==> ?f' g' h' dl'.
           basic_perturbation_lemma (Rdct c d f g h) (Pert dl b) bb =
           (Rdct (perturbed_complex c dl) (perturbed_complex d dl')
              f' g' h',Pert dl' bb) /\
           valid_reduction (Rdct (perturbed_complex c dl)
                              (perturbed_complex d dl') f' g' h') /\
           valid_map dl' /\ map_degree dl' = -- &1 /\
           complex_member (map_source dl') = complex_member d /\
           complex_member (map_target dl') = complex_member d /\
           (!n x.
              x IN group_carrier (FST (complex_of c) n)
              ==> map_frag f' n x =
                  frag_sub (map_frag f n x)
                    (map_frag f n (map_frag dl (n + &1)
                       (map_frag (perturbation_sigma c h dl b) (n + &1)
                          (map_frag h n x))))) /\
           (!n x.
              x IN group_carrier (FST (complex_of d) n)
              ==> map_frag g' n x =
                  frag_sub (map_frag g n x)
                    (map_frag h (n - &1) (map_frag dl n
                       (map_frag (perturbation_sigma c h dl b) n
                          (map_frag g n x))))) /\
           (!n x.
              x IN group_carrier (FST (complex_of c) n)
              ==> map_frag h' n x =
                  frag_sub (map_frag h n x)
                    (map_frag h n (map_frag dl (n + &1)
                       (map_frag (perturbation_sigma c h dl b) (n + &1)
                          (map_frag h n x))))) /\
           (!n x.
              x IN group_carrier (FST (complex_of d) n)
              ==> map_frag dl' n x =
                  map_frag f (n - &1) (map_frag dl n
                    (map_frag (perturbation_sigma c h dl b) n
                       (map_frag g n x))))`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Theorem "The other perturbation lemmas".                                  *)
(* ------------------------------------------------------------------------- *)

(* (a) the easy perturbation lemma with the perturbed bottom given: a
   valid reduction from the top perturbed by g dl f to new_d, with the
   same f, g, h; no bound is needed *)
let VALID_EASY_PERTURBATION_LEMMA_WITH_BOTTOM = prove
 (`!c d f g h dl b new_d tb.
     valid_reduction (Rdct c d f g h) /\
     valid_map dl /\ map_degree dl = -- &1 /\
     complex_member (map_source dl) = complex_member d /\
     complex_member (map_target dl) = complex_member d /\
     valid_complex new_d /\ complex_member new_d = complex_member d /\
     (!n x. complex_member d n x
            ==> chain_of (differential new_d n x) =
                frag_add (chain_of (differential d n x))
                  (chain_of (apply_map_generator dl n x)))
     ==> ?f' g' h' tdl.
           easy_perturbation_lemma_with_bottom (Rdct c d f g h)
             (Pert dl b)
             new_d tb =
           (Rdct (perturbed_complex c tdl) new_d f' g' h',
             Pert tdl tb) /\
           valid_reduction (Rdct (perturbed_complex c tdl) new_d
             f' g' h') /\
           valid_map tdl /\ map_degree tdl = -- &1 /\
           complex_member (map_source tdl) = complex_member c /\
           complex_member (map_target tdl) = complex_member c /\
           (!n x.
              x IN group_carrier (FST (complex_of c) n)
              ==> map_frag tdl n x =
                  map_frag g (n - &1) (map_frag dl n (map_frag
                    f n x))) /\
           (!n. map_frag f' n = map_frag f n) /\
           (!n. map_frag g' n = map_frag g n) /\
           (!n. map_frag h' n = map_frag h n)`,
  HOLE_TAC);;

(* (a) the easy perturbation lemma *)
let VALID_EASY_PERTURBATION_LEMMA = prove
 (`!c d f g h dl b tb.
     valid_reduction (Rdct c d f g h) /\
     valid_map dl /\ map_degree dl = -- &1 /\
     complex_member (map_source dl) = complex_member d /\
     complex_member (map_target dl) = complex_member d /\
     valid_complex (perturbed_complex d dl)
     ==> ?f' g' h' tdl.
           easy_perturbation_lemma (Rdct c d f g h) (Pert dl b) tb =
           (Rdct (perturbed_complex c tdl) (perturbed_complex d dl)
              f' g' h',Pert tdl tb) /\
           valid_reduction (Rdct (perturbed_complex c tdl)
                              (perturbed_complex d dl) f' g' h') /\
           valid_map tdl /\ map_degree tdl = -- &1 /\
           complex_member (map_source tdl) = complex_member c /\
           complex_member (map_target tdl) = complex_member c /\
           (!n x.
              x IN group_carrier (FST (complex_of c) n)
              ==> map_frag tdl n x =
                  map_frag g (n - &1) (map_frag dl n (map_frag
                    f n x))) /\
           (!n. map_frag f' n = map_frag f n) /\
           (!n. map_frag g' n = map_frag g n) /\
           (!n. map_frag h' n = map_frag h n)`,
  HOLE_TAC);;

(* (b) the special perturbation lemma: when dl g = 0, a valid reduction
   from new_c to the same bottom *)
let VALID_SPECIAL_PERTURBATION_LEMMA = prove
 (`!c d f g h dl b new_c.
     valid_reduction (Rdct c d f g h) /\
     valid_perturbation (Rdct c d f g h) (Pert dl b) /\
     valid_complex new_c /\ complex_member new_c = complex_member c /\
     (!n x. complex_member c n x
            ==> chain_of (differential new_c n x) =
                frag_add (chain_of (differential c n x))
                  (chain_of (apply_map_generator dl n x))) /\
     (!n x. x IN group_carrier (FST (complex_of d) n)
            ==> map_frag dl n (map_frag g n x) = frag_0)
     ==> valid_reduction
           (special_perturbation_lemma (Rdct c d f g h) (Pert dl
             b) new_c) /\
         reduction_top
           (special_perturbation_lemma (Rdct c d f g h) (Pert dl
             b) new_c) =
         new_c /\
         reduction_bottom
           (special_perturbation_lemma (Rdct c d f g h) (Pert dl
             b) new_c) =
         d`,
  HOLE_TAC);;

(* (c) the second special perturbation lemma: when f dl = 0, a valid
   reduction from new_c to the same bottom *)
let VALID_SPECIAL_PERTURBATION_LEMMA_2 = prove
 (`!c d f g h dl b new_c.
     valid_reduction (Rdct c d f g h) /\
     valid_perturbation (Rdct c d f g h) (Pert dl b) /\
     valid_complex new_c /\ complex_member new_c = complex_member c /\
     (!n x. complex_member c n x
            ==> chain_of (differential new_c n x) =
                frag_add (chain_of (differential c n x))
                  (chain_of (apply_map_generator dl n x))) /\
     (!n x. x IN group_carrier (FST (complex_of c) n)
            ==> map_frag f (n - &1) (map_frag dl n x) = frag_0)
     ==> valid_reduction
           (special_perturbation_lemma_2 (Rdct c d f g h) (Pert dl b)
              new_c) /\
         reduction_top
           (special_perturbation_lemma_2 (Rdct c d f g h) (Pert dl b)
              new_c) = new_c /\
         reduction_bottom
           (special_perturbation_lemma_2 (Rdct c d f g h) (Pert dl b)
              new_c) = d`,
  HOLE_TAC);;

(* (d) a perturbation of the left bottom of a valid equivalence, with the
   perturbed left complex given, gives a valid equivalence, when the
   perturbation g dl f of the top that the easy lemma makes is a valid
   perturbation for the right reduction *)
let VALID_PERTURB_EQUIVALENCE_WITH_LEFT = prove
 (`!e dl b new_left tb rb.
     valid_equivalence e /\
     valid_map dl /\ map_degree dl = -- &1 /\
     complex_member (map_source dl) =
     complex_member (equivalence_left e) /\
     complex_member (map_target dl) =
     complex_member (equivalence_left e) /\
     valid_complex new_left /\
     complex_member new_left = complex_member (equivalence_left e) /\
     (!n x. complex_member (equivalence_left e) n x
            ==> chain_of (differential new_left n x) =
                frag_add (chain_of (differential
                  (equivalence_left e) n x))
                  (chain_of (apply_map_generator dl n x))) /\
     valid_perturbation (right_reduction e)
       (SND (easy_perturbation_lemma_with_bottom (left_reduction e)
               (Pert dl b) new_left tb))
     ==> valid_equivalence
           (perturb_equivalence_with_left e (Pert dl b) new_left tb rb)
             /\
         equivalence_left
           (perturb_equivalence_with_left e (Pert dl b)
             new_left tb rb) =
         new_left`,
  HOLE_TAC);;

(* (d) a perturbation of the left bottom of a valid equivalence gives a
   valid equivalence *)
let VALID_PERTURB_EQUIVALENCE = prove
 (`!e dl b tb rb.
     valid_equivalence e /\
     valid_map dl /\ map_degree dl = -- &1 /\
     complex_member (map_source dl) =
     complex_member (equivalence_left e) /\
     complex_member (map_target dl) =
     complex_member (equivalence_left e) /\
     valid_complex (perturbed_complex (equivalence_left e) dl) /\
     valid_perturbation (right_reduction e)
       (SND (easy_perturbation_lemma_with_bottom (left_reduction e)
               (Pert dl b) (perturbed_complex (equivalence_left e) dl)
               tb))
     ==> valid_equivalence (perturb_equivalence e (Pert dl b) tb rb) /\
         equivalence_left (perturb_equivalence e (Pert dl b) tb rb) =
         perturbed_complex (equivalence_left e) dl`,
  HOLE_TAC);;
