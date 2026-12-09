(* ========================================================================= *)
(* Chain complexes, effective chain complexes and linear maps               *)
(* (terzo-ocaml/src/chain_complexes.ml).  Names are dropped (rule 1) and    *)
(* the memoizers are the identity (rule 2).  Kenzo: chain-complexes.lisp.   *)
(* ========================================================================= *)

needs "port/combinations.ml";;

(* Chcm member d is a chain complex: member n g says whether g is a
   generator of C_n (the set C_n), and d n g is the differential of a
   generator g of C_n.  Invariants (proof obligations): d n g is a
   combination of degree n - 1 of generators of C_(n-1), and d o d = 0
   (valid_complex in proof/complexes.ml).  Kenzo: chain-complex. *)
let chain_complex_INDUCT,chain_complex_RECURSION = define_type
  "chain_complex = Chcm (int->generator->bool)
                        (int->generator->combination)";;

(* Eff c basis is an effective chain complex: basis n is the finite list
   of the generators of C_n, strictly increasing in the canonical order.
   Invariant: member n g iff g occurs in basis n. *)
let effective_chain_complex_INDUCT,effective_chain_complex_RECURSION =
  define_type
  "effective_chain_complex = Eff chain_complex (int->generator list)";;

(* how a linear map acts: Zero, the zero map, as a structural fact;
   On_generators f, f n g is the image of the generator g of C_n,
   extended linearly; On_combinations f, f is applied to combinations
   directly *)
let action_INDUCT,action_RECURSION = define_type
  "action = Zero
          | On_generators (int->generator->combination)
          | On_combinations (combination->combination)";;

(* Mrph source target k action is a linear map of degree k from source
   to target: it maps C_n to D_(n+k).  Kenzo: morphism. *)
let linear_map_INDUCT,linear_map_RECURSION = define_type
  "linear_map = Mrph chain_complex chain_complex int action";;

(* the chain complex with the given membership and differential (the
   memoization is the identity).  Kenzo: build-chcm *)
let chain_complex = new_definition
  `chain_complex member d = Chcm member d`;;

(* whether g is a generator of C_n *)
let complex_member = new_recursive_definition chain_complex_RECURSION
  `complex_member (Chcm member d) n g <=> member n g`;;

(* the differential of a generator of C_n *)
let differential = new_recursive_definition chain_complex_RECURSION
  `differential (Chcm member d) n g = d n g`;;

(* the differential of an element of C_n *)
let differential_combination = new_recursive_definition
  chain_complex_RECURSION
  `differential_combination (Chcm member d) x =
     linear_extension (-- &1) d x`;;

(* the effective chain complex with the given basis, which is sorted
   into the canonical order (without repetitions) *)
let effective_chain_complex = new_definition
  `effective_chain_complex c basis =
     Eff c (\n. list_sort_uniq compare_generator (basis n))`;;

(* the underlying chain complex of an effective one *)
let effective_complex = new_recursive_definition
  effective_chain_complex_RECURSION
  `effective_complex (Eff c b) = c`;;

(* the basis of C_n of an effective chain complex *)
let basis = new_recursive_definition effective_chain_complex_RECURSION
  `basis (Eff c b) n = b n`;;

(* the linear map of degree k given on generators.  Kenzo: build-mrph
   with :strt :gnrt *)
let map_on_generators = new_definition
  `map_on_generators source target k f =
     Mrph source target k (On_generators f)`;;

(* the linear map of degree k given on combinations.  Kenzo: build-mrph
   with :strt :cmbn *)
let map_on_combinations = new_definition
  `map_on_combinations source target k f =
     Mrph source target k (On_combinations f)`;;

(* the zero map of degree k.  Kenzo: zero-mrph *)
let zero_map = new_definition
  `zero_map source target k = Mrph source target k Zero`;;

(* the identity of a chain complex.  Kenzo: idnt-mrph *)
let identity_map = new_definition
  `identity_map c = Mrph c c (&0) (On_combinations (\x. x))`;;

(* the source of a linear map *)
let map_source = new_recursive_definition linear_map_RECURSION
  `map_source (Mrph s t k a) = s`;;

(* the target of a linear map *)
let map_target = new_recursive_definition linear_map_RECURSION
  `map_target (Mrph s t k a) = t`;;

(* the degree of a linear map *)
let map_degree = new_recursive_definition linear_map_RECURSION
  `map_degree (Mrph s t k a) = k`;;

(* whether a linear map is the zero map by construction *)
let map_is_zero = new_recursive_definition linear_map_RECURSION
  `map_is_zero (Mrph s t k a) <=> a = Zero`;;

(* the image of an element of C_n, in D_(n+k).  Kenzo: ? on a cmbn *)
let apply_map = new_recursive_definition linear_map_RECURSION
  `apply_map (Mrph s t k a) x =
     match a with
       Zero -> zero_combination (combination_degree x + k)
     | On_generators f -> linear_extension k f x
     | On_combinations f -> f x`;;

(* the image of a generator of C_n.  The degree of the image is not
   checked here (apply_map checks it, through linear_extension): this is
   evaluated for every generator, and the check made H_0..7(Omega^2 S^3)
   execute 0.01% more instructions.  Kenzo: ? on a degree and a gnrt *)
let apply_map_generator = new_recursive_definition linear_map_RECURSION
  `apply_map_generator (Mrph s t k a) n g =
     match a with
       Zero -> zero_combination (n + k)
     | On_generators f -> f n g
     | On_combinations f -> f (generator_combination n g)`;;

(* the differential of a chain complex as a linear map of degree -1 *)
let differential_map = new_recursive_definition chain_complex_RECURSION
  `differential_map (Chcm member d) =
     Mrph (Chcm member d) (Chcm member d) (-- &1) (On_generators d)`;;

(* f + g, for maps with the same source, target and degree (where the
   degrees differ, OCaml raises Invalid_argument, and here the sum is the
   same expression).  Kenzo: add *)
let add_maps = new_definition
  `add_maps f g =
     if map_is_zero f then g
     else if map_is_zero g then f
     else map_on_combinations (map_source f) (map_target f)
       (map_degree f)
            (\x. add_combinations (apply_map f x) (apply_map g x))`;;

(* c f *)
let scale_map = new_definition
  `scale_map c f =
     if c = &0 then zero_map (map_source f) (map_target f)
       (map_degree f)
     else if map_is_zero f \/ c = &1 then f
     else map_on_combinations (map_source f) (map_target f)
       (map_degree f)
            (\x. scale_combination c (apply_map f x))`;;

(* -f.  Kenzo: opps *)
let negate_map = new_definition
  `negate_map f = scale_map (-- &1) f`;;

(* f - g.  Kenzo: sbtr *)
let subtract_maps = new_definition
  `subtract_maps f g = add_maps f (negate_map g)`;;

(* g o f, applied to combinations; of degree the sum of the degrees.
   Kenzo: cmps with :cmbn *)
let compose_maps = new_definition
  `compose_maps g f =
     let k = map_degree f + map_degree g in
     if map_is_zero f \/ map_is_zero g
     then zero_map (map_source f) (map_target g) k
     else map_on_combinations (map_source f) (map_target g) k
            (\x. apply_map g (apply_map f x))`;;

(* g o f, given on generators.  Kenzo: cmps with :gnrt *)
let compose_maps_memoized = new_definition
  `compose_maps_memoized g f =
     let k = map_degree f + map_degree g in
     if map_is_zero f \/ map_is_zero g
     then zero_map (map_source f) (map_target g) k
     else map_on_generators (map_source f) (map_target g) k
            (\n x. apply_map g (apply_map_generator f n x))`;;

(* the same map, given on generators *)
let memoize_map = new_recursive_definition linear_map_RECURSION
  `memoize_map (Mrph s t k a) =
     match a with
       On_combinations h ->
         map_on_generators s t k
           (\n x. apply_map_generator (Mrph s t k a) n x)
     | _ -> Mrph s t k a`;;

(* the sum of a list of maps from source to target of degree k *)
let sum_maps = new_definition
  `sum_maps source target k l =
     list_fold_left add_maps (zero_map source target k) l`;;

(* the same complex with another differential (of a perturbation); the
   membership is kept *)
let complex_with_differential = new_definition
  `complex_with_differential c d = chain_complex (complex_member c) d`;;
