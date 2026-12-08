(* ========================================================================= *)
(* Reductions, equivalences, effective homology and the perturbation lemmas *)
(* (terzo-ocaml/src/reductions.ml).  The names of the complexes are dropped *)
(* (rule 1).  Kenzo: effective-homology.lisp.                                *)
(* ========================================================================= *)

needs "port/homology.ml";;

(* Pert delta bound is a perturbation delta (of degree -1) of the
   differential d of a chain complex: (d + delta)^2 = 0.  The bound says
   that the series sum (-h delta)^i x of the perturbation lemma has at
   most bound n x nonzero terms on a generator x of degree n:
   (h delta)^(bound n x) x = 0, for the homotopy h of the reduction it
   is used with.  It comes from a filtration that delta lowers and that h
   preserves.  Kenzo has no bound, and iterates until zero. *)
let perturbation_INDUCT,perturbation_RECURSION = define_type
  "perturbation = Pert linear_map (int->generator->int)";;

(* Rdct top bottom f g h is a reduction from the chain complex top to
   bottom: f : top -> bottom and g : bottom -> top are chain maps of
   degree 0, h : top -> top is of degree 1, and (proof obligations)
   f g = id, d h + h d = id - g f, f h = 0, h g = 0, h h = 0.  Kenzo:
   reduction *)
let reduction_INDUCT,reduction_RECURSION = define_type
  "reduction = Rdct chain_complex chain_complex linear_map linear_map
                    linear_map";;

(* Hmeq left right is the equivalence C <<= D =>> E: left is a reduction
   from D to C, right a reduction from D to E, with the same top D.
   Kenzo: homotopy-equivalence *)
let equivalence_INDUCT,equivalence_RECURSION = define_type
  "equivalence = Hmeq reduction reduction";;

(* Efhm e b is the effective homology of the left bottom C of the
   equivalence e: b is the right bottom E of e with a basis *)
let effective_homology_INDUCT,effective_homology_RECURSION = define_type
  "effective_homology = Efhm equivalence effective_chain_complex";;

(* the reduction with the given data *)
let reduction = new_definition
  `reduction top bottom f g h = Rdct top bottom f g h`;;

(* the top of a reduction *)
let reduction_top = new_recursive_definition reduction_RECURSION
  `reduction_top (Rdct c d f g h) = c`;;

(* the bottom of a reduction *)
let reduction_bottom = new_recursive_definition reduction_RECURSION
  `reduction_bottom (Rdct c d f g h) = d`;;

(* the f of a reduction *)
let reduction_f = new_recursive_definition reduction_RECURSION
  `reduction_f (Rdct c d f g h) = f`;;

(* the g of a reduction *)
let reduction_g = new_recursive_definition reduction_RECURSION
  `reduction_g (Rdct c d f g h) = g`;;

(* the h of a reduction *)
let reduction_h = new_recursive_definition reduction_RECURSION
  `reduction_h (Rdct c d f g h) = h`;;

(* the trivial reduction of a chain complex to itself.  Kenzo:
   trivial-rdct *)
let trivial_reduction = new_definition
  `trivial_reduction c =
     Rdct c c (identity_map c) (identity_map c) (zero_map c c (&1))`;;

(* the composite of a reduction from C to D (top) and one from D to E
   (bottom): f = f2 f1, g = g1 g2, h = h1 + g1 h2 f1.  Kenzo: cmps of
   reductions *)
let compose_reductions = new_definition
  `compose_reductions bottom top =
     match top with
       Rdct c d1 f1 g1 h1 ->
         match bottom with
           Rdct d2 e f2 g2 h2 ->
             Rdct c e (compose_maps_memoized f2 f1)
               (compose_maps_memoized g1 g2)
               (memoize_map
                  (add_maps h1 (compose_maps g1 (compose_maps
                    h2 f1))))`;;

(* the perturbation map *)
let perturbation_map = new_recursive_definition perturbation_RECURSION
  `perturbation_map (Pert delta b) = delta`;;

(* the bound of a perturbation *)
let perturbation_bound = new_recursive_definition perturbation_RECURSION
  `perturbation_bound (Pert delta b) = b`;;

(* the bound for a perturbation that lowers a filtration that is
   nonnegative and at most the degree: n + 1 terms *)
let degree_bound = new_definition
  `degree_bound n (g:generator) = n + &1`;;

(* the chain complex c with the differential d + delta; the membership
   is that of c.  Kenzo: add of a chain complex and a morphism *)
let perturbed_complex = new_definition
  `perturbed_complex c delta =
     if map_is_zero delta then c
     else complex_with_differential c
            (\n g. add_combinations (differential c n g)
                     (apply_map_generator delta n g))`;;

(* the sum of the series sum_i (-1)^i t_i, t_0 = x, t_(i+1) = u t_i,
   with at most k nonzero terms: by recursion on k.  A nonzero term
   beyond the bound violates the precondition of the bound (OCaml raises
   Invalid_argument; here the sum so far is returned) *)
let alternating_series = tail_recursive_definition
  ["alternating_series"]
  `?alternating_series. !u k t acc.
     alternating_series u k t acc =
     if combination_is_zero t then acc
     else if k <= &0 then acc
     else alternating_series u (k - &1) (negate_combination (u t))
            (add_combinations acc t)`
  (REPEAT GEN_TAC THEN REPEAT COND_CASES_TAC THEN MESON_TAC[]);;

(* the same linear map with another source and target (complexes with
   the same generators and another differential) *)
let retarget_map = new_recursive_definition linear_map_RECURSION
  `retarget_map (Mrph s t k a) source target = Mrph source target k a`;;

(* the basic perturbation lemma, with the perturbed top complex
   (C, d + delta) given *)
let basic_perturbation_lemma_with_top = new_definition
  `basic_perturbation_lemma_with_top r p new_c bottom_bound =
     match r with
       Rdct c d f g h ->
         match p with
           Pert delta bound ->
             if map_is_zero delta then
               (Rdct new_c d (retarget_map f new_c d)
                  (retarget_map g d new_c) (retarget_map h new_c new_c),
                Pert (zero_map d d (-- &1)) bottom_bound)
             else
               let hdelta = compose_maps h delta in
               let sigma =
                 map_on_generators c c (&0) (\n x.
                   alternating_series (apply_map hdelta) (bound n x)
                     (generator_combination n x)
                       (zero_combination n)) in
               let delta_sigma_h = compose_maps delta (compose_maps
                 sigma h) in
               let new_g = compose_maps_memoized sigma g in
               let delta' = compose_maps_memoized f
                              (compose_maps delta new_g) in
               let new_d = perturbed_complex d delta' in
               let new_f =
                 map_on_generators new_c new_d (&0) (\n x.
                   let y = generator_combination n x in
                   apply_map f
                     (subtract_combinations y (apply_map
                       delta_sigma_h y))) in
               let new_h = compose_maps_memoized sigma h in
               (Rdct new_c new_d new_f (retarget_map new_g new_d new_c)
                  (retarget_map new_h new_c new_c),
                Pert (retarget_map delta' new_d new_d) bottom_bound)`;;

(* the basic perturbation lemma: a reduction from C to D and a
   perturbation delta of the differential of C give a reduction from
   (C, d + delta) to (D, d + delta'), with
     sigma = sum (-h delta)^i, f' = f (1 - delta sigma h),
     g' = sigma g, h' = sigma h, delta' = f delta sigma g.
   The bound of delta bounds the series; bottom_bound is the bound
   attached to the perturbation delta' of D.  Returns the new reduction
   and delta'.  Kenzo: basic-perturbation-lemma *)
let basic_perturbation_lemma = new_definition
  `basic_perturbation_lemma r p bottom_bound =
     let new_c = perturbed_complex (reduction_top r)
       (perturbation_map p) in
     basic_perturbation_lemma_with_top r p new_c bottom_bound`;;

(* the easy perturbation lemma: a reduction from C to D and a
   perturbation delta of the differential of the bottom D give a
   reduction from (C, d + g delta f) to (D, d + delta), with the same
   f, g, h.  top_bound is the bound attached to the perturbation
   g delta f of C.  Returns the new reduction and g delta f.  Kenzo:
   easy-perturbation-lemma *)
let easy_perturbation_lemma_with_bottom = new_definition
  `easy_perturbation_lemma_with_bottom r p new_d top_bound =
     match r with
       Rdct c d f g h ->
         match p with
           Pert delta bound ->
             if map_is_zero delta then
               (Rdct c new_d (retarget_map f c new_d)
                  (retarget_map g new_d c) h,
                Pert (zero_map c c (-- &1)) top_bound)
             else
               let top_delta = compose_maps_memoized g
                                 (compose_maps delta f) in
               let new_c = perturbed_complex c top_delta in
               (Rdct new_c new_d (retarget_map f new_c new_d)
                  (retarget_map g new_d new_c)
                  (retarget_map h new_c new_c),
                Pert (retarget_map top_delta new_c new_c) top_bound)`;;

(* the easy perturbation lemma, with the perturbed bottom built here *)
let easy_perturbation_lemma = new_definition
  `easy_perturbation_lemma r p top_bound =
     let new_d =
       perturbed_complex (reduction_bottom r) (perturbation_map p) in
     easy_perturbation_lemma_with_bottom r p new_d top_bound`;;

(* the special perturbation lemma: when the perturbation delta of the top
   satisfies delta g = 0, the basic perturbation lemma gives
   delta' = 0, g' = g, and so a reduction from the given complex
   (C, d + delta) to the same D, with f' = f (1 - delta sigma h) and
   h' = sigma h.  Kenzo: special-bpl *)
let special_perturbation_lemma = new_definition
  `special_perturbation_lemma r p new_c =
     match r with
       Rdct c d f g h ->
         match p with
           Pert delta bound ->
             if map_is_zero delta then
               Rdct new_c d (retarget_map f new_c d)
                 (retarget_map g d new_c) (retarget_map h new_c new_c)
             else
               let hdelta = compose_maps h delta in
               let sigma =
                 map_on_generators c c (&0) (\n x.
                   alternating_series (apply_map hdelta) (bound n x)
                     (generator_combination n x)
                       (zero_combination n)) in
               let delta_sigma_h = compose_maps delta (compose_maps
                 sigma h) in
               let new_f =
                 map_on_generators new_c d (&0) (\n x.
                   let y = generator_combination n x in
                   apply_map f
                     (subtract_combinations y (apply_map
                       delta_sigma_h y))) in
               let new_h = compose_maps_memoized sigma h in
               Rdct new_c d new_f (retarget_map g d new_c)
                 (retarget_map new_h new_c new_c)`;;

(* the second special perturbation lemma: when the perturbation delta of
   the top satisfies f delta = 0, the basic perturbation lemma gives
   delta' = 0 and f' = f, and so a reduction from the given complex
   (C, d + delta) to the same D, with g' = sigma g and h' = sigma h.
   Kenzo: special-bpl-2 *)
let special_perturbation_lemma_2 = new_definition
  `special_perturbation_lemma_2 r p new_c =
     match r with
       Rdct c d f g h ->
         match p with
           Pert delta bound ->
             if map_is_zero delta then
               Rdct new_c d (retarget_map f new_c d)
                 (retarget_map g d new_c) (retarget_map h new_c new_c)
             else
               let hdelta = compose_maps h delta in
               let sigma =
                 map_on_generators c c (&0) (\n x.
                   alternating_series (apply_map hdelta) (bound n x)
                     (generator_combination n x)
                       (zero_combination n)) in
               Rdct new_c d (retarget_map f new_c d)
                 (retarget_map (compose_maps_memoized sigma g) d new_c)
                 (retarget_map (compose_maps_memoized sigma h)
                    new_c new_c)`;;

(* the equivalence with the given reductions; they must have the same
   top *)
let equivalence = new_definition
  `equivalence left right = Hmeq left right`;;

(* the left reduction of an equivalence *)
let left_reduction = new_recursive_definition equivalence_RECURSION
  `left_reduction (Hmeq l r) = l`;;

(* the right reduction of an equivalence *)
let right_reduction = new_recursive_definition equivalence_RECURSION
  `right_reduction (Hmeq l r) = r`;;

(* the left bottom C of C <<= D =>> E *)
let equivalence_left = new_recursive_definition equivalence_RECURSION
  `equivalence_left (Hmeq l r) = reduction_bottom l`;;

(* the top D of C <<= D =>> E *)
let equivalence_top = new_recursive_definition equivalence_RECURSION
  `equivalence_top (Hmeq l r) = reduction_top l`;;

(* the right bottom E of C <<= D =>> E *)
let equivalence_right = new_recursive_definition equivalence_RECURSION
  `equivalence_right (Hmeq l r) = reduction_bottom r`;;

(* the trivial equivalence C <<= C =>> C.  Kenzo: trivial-hmeq *)
let trivial_equivalence = new_definition
  `trivial_equivalence c = Hmeq (trivial_reduction c)
    (trivial_reduction c)`;;

(* the equivalence C <<= C =>> E of a reduction from C to E *)
let equivalence_of_reduction = new_definition
  `equivalence_of_reduction r = Hmeq (trivial_reduction
    (reduction_top r)) r`;;

(* a perturbation delta of the left bottom C of C <<= D =>> E gives an
   equivalence (C, d + delta) <<= D' =>> E', by the easy perturbation
   lemma on the left reduction and the basic perturbation lemma on the
   right one.  top_bound is the bound for the perturbation of D (it is
   the one used in the series), right_bound the one attached to the
   perturbation of E.  Kenzo: add of an equivalence and a morphism *)
let perturb_equivalence_with_left = new_definition
  `perturb_equivalence_with_left e p new_left top_bound right_bound =
     match e with
       Hmeq l r ->
         let lp = easy_perturbation_lemma_with_bottom l p new_left
                    top_bound in
         let l' = FST lp and top_p = SND lp in
         let r' = FST (basic_perturbation_lemma_with_top r top_p
                         (reduction_top l') right_bound) in
         Hmeq l' r'`;;

(* the same, with the perturbed left complex built here *)
let perturb_equivalence = new_definition
  `perturb_equivalence e p top_bound right_bound =
     let new_left =
       perturbed_complex (equivalence_left e) (perturbation_map p) in
     perturb_equivalence_with_left e p new_left top_bound right_bound`;;

(* the effective homology of an effective chain complex: the trivial
   equivalence *)
let effective_homology_of_effective = new_definition
  `effective_homology_of_effective e =
     Efhm (trivial_equivalence (effective_complex e)) e`;;

(* the equivalence of an effective homology *)
let efhm_equivalence = new_recursive_definition
  effective_homology_RECURSION
  `efhm_equivalence (Efhm e b) = e`;;

(* the effective complex of an effective homology *)
let efhm_effective = new_recursive_definition
  effective_homology_RECURSION
  `efhm_effective (Efhm e b) = b`;;

(* the complex whose effective homology it is *)
let efhm_complex = new_recursive_definition effective_homology_RECURSION
  `efhm_complex (Efhm e b) = equivalence_left e`;;

(* the n-th homology group of a complex with effective homology *)
let efhm_homology = new_recursive_definition
  effective_homology_RECURSION
  `efhm_homology (Efhm e b) n = smith_homology_group b n`;;
