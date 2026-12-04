(* ========================================================================= *)
(* Degeneracy operators, abstract simplices, simplicial sets, simplicial    *)
(* maps and normalized chain complexes (terzo-ocaml/src/simplicial_sets.ml). *)
(* The names of the simplicial sets are dropped (rule 1), so there is no    *)
(* simplicial_set_name.  Kenzo: simplicial-sets.lisp, simplicial-mrphs.lisp. *)
(*                                                                           *)
(* A degeneracy operator Dgop [i1; ...; ik] (i1 > ... > ik) corresponds to  *)
(* the surjection s : [n] -> [n - k] with s j = s (j + 1) exactly for j in   *)
(* {i1, ..., ik}.                                                            *)
(* ========================================================================= *)

needs "port/chain_complexes.ml";;

(* the indices of a degeneracy operator *)
let degeneracy_indices = new_recursive_definition degeneracy_RECURSION
  `degeneracy_indices (Dgop l) = l`;;

(* the number of degeneracies *)
let degeneracy_length = new_recursive_definition degeneracy_RECURSION
  `degeneracy_length (Dgop l) = list_length l`;;

(* whether a degeneracy operator is the identity *)
let degeneracy_is_identity = new_recursive_definition
  degeneracy_RECURSION
  `degeneracy_is_identity (Dgop l) <=> l = []`;;

(* whether a list is strictly decreasing with a nonnegative last element;
   by recursion on the list *)
let decreasing_nonnegative = define
  `(decreasing_nonnegative (CONS a (CONS b l)) <=>
      a > b /\ decreasing_nonnegative (CONS b l)) /\
   (decreasing_nonnegative [a] <=> a >= &0) /\
   (decreasing_nonnegative [] <=> T)`;;

(* whether a decreasing index list is a degeneracy operator on simplices
   of dimension n: strictly decreasing, all indices in [0, n - 1] *)
let degeneracy_valid = new_recursive_definition degeneracy_RECURSION
  `degeneracy_valid n (Dgop l) <=>
     decreasing_nonnegative l /\ (l = [] \/ HD l < n)`;;

(* the index list of s_j o s_K: the indices of K that are >= j are
   raised by one, and j is added; by recursion on k *)
let insert_index = new_recursive_definition list_RECURSION
  `(insert_index j [] = [j]) /\
   (insert_index j (CONS i k) =
      if j > i then CONS j (CONS i k) else CONS (i + &1)
        (insert_index j k))`;;

(* the normal form of s_j o s_K.  Kenzo: 1dgop*dgop *)
let insert_degeneracy = new_recursive_definition degeneracy_RECURSION
  `insert_degeneracy j (Dgop k) = Dgop (insert_index j k)`;;

(* the normal form of s_J o s_K: the indices of J are applied from the
   last (innermost) to the first.  Kenzo: dgop*dgop *)
let compose_degeneracies = new_recursive_definition degeneracy_RECURSION
  `compose_degeneracies (Dgop j) d = ITLIST insert_degeneracy j d`;;

(* the face operator d_i applied to the degeneracy s_K, on a simplex of
   dimension n = m + |K|: d_i s_K = s_K' when d_i is absorbed (i or i - 1
   in K), and d_i s_K = s_K' d_i' otherwise.  The result is (K', NONE) or
   (K', SOME i').  Kenzo: 1dlop-dgop *)
let face_of_degeneracy = new_recursive_definition degeneracy_RECURSION
  `face_of_degeneracy i (Dgop k) =
     let lower_above = \c l.
       list_filter_map
         (\x. if x = c then NONE else if x > c then SOME (x - &1)
              else SOME x) l in
     if MEM i k then (Dgop (lower_above i k),NONE)
     else if i > &0 /\ MEM (i - &1) k
     then (Dgop (lower_above (i - &1) k),NONE)
     else
       let below = list_length (FILTER (\x. x < i) k) in
       (Dgop (MAP (\x. if x > i then x - &1 else x) k),
         SOME (i - below))`;;

(* the indices common to two degeneracies, and the rest of each, so that
   s_K1 x = s_C s_R1 x and s_K2 y = s_C s_R2 y: an index j of Ki outside C
   becomes j minus the number of indices of C below j.  Kenzo:
   extract-common-dgop *)
let extract_common_degeneracy = new_recursive_definition
  degeneracy_RECURSION
  `extract_common_degeneracy (Dgop k1) d2 =
     let k2 = degeneracy_indices d2 in
     let common = FILTER (\x. MEM x k2) k1 in
     let rest = \k.
       list_filter_map
         (\x. if MEM x common then NONE
              else SOME (x - list_length (FILTER (\c. c < x)
                common))) k in
     (Dgop common,Dgop (rest k1),Dgop (rest k2))`;;

(* the dimension of an abstract simplex whose non-degenerate part has
   dimension m *)
let abstract_dimension = new_recursive_definition simplex_RECURSION
  `abstract_dimension m (Absm d x) = m + degeneracy_length d`;;

(* the non-degenerate simplex as an abstract simplex *)
let abstract_simplex = new_definition
  `abstract_simplex x = Absm (Dgop []) x`;;

(* whether an abstract simplex is degenerate *)
let abstract_is_degenerate = new_recursive_definition simplex_RECURSION
  `abstract_is_degenerate (Absm d x) <=> ~degeneracy_is_identity d`;;

(* the degeneracy s_i of an abstract simplex.  Kenzo: 1dgnr *)
let degenerate_once = new_recursive_definition simplex_RECURSION
  `degenerate_once i (Absm d x) = Absm (insert_degeneracy i d) x`;;

(* the degeneracy operator d applied to an abstract simplex.  Kenzo:
   ndgnr *)
let degenerate = new_recursive_definition simplex_RECURSION
  `degenerate d (Absm e x) = Absm (compose_degeneracies d e) x`;;

(* Smst member base face is a simplicial set: member n x says whether x
   is a non-degenerate n-simplex, base is the base point (a
   non-degenerate 0-simplex), and face i n x is the i-th face
   (0 <= i <= n) of the non-degenerate n-simplex x, as an abstract
   (n-1)-simplex.  Invariants (proof obligations): the faces of members
   are members (in their non-degenerate parts), and the simplicial
   identities d_i d_j = d_(j-1) d_i for i < j hold, with the faces of
   degenerate simplices given by face_of_degeneracy (valid_simplicial_set
   in proof/simplicial.ml).  Kenzo: simplicial-set *)
let simplicial_set_INDUCT,simplicial_set_RECURSION = define_type
  "simplicial_set = Smst (int->simplex->bool) simplex
                         (int->int->simplex->abstract_simplex)";;

(* the simplicial set with the given data.  Kenzo: build-smst *)
let simplicial_set = new_definition
  `simplicial_set member base f = Smst member base f`;;

(* whether x is a non-degenerate n-simplex *)
let simplicial_member = new_recursive_definition
  simplicial_set_RECURSION
  `simplicial_member (Smst member base f) n x <=> member n x`;;

(* the base point *)
let base_point = new_recursive_definition simplicial_set_RECURSION
  `base_point (Smst member base f) = base`;;

(* the i-th face of a non-degenerate n-simplex *)
let face = new_recursive_definition simplicial_set_RECURSION
  `face (Smst member base f) i n x = f i n x`;;

(* the i-th face of an abstract n-simplex.  Kenzo: a-face4 *)
let abstract_face = new_definition
  `abstract_face s i n z =
     match z with
       Absm d x ->
         match face_of_degeneracy i d with
           (d',NONE) -> Absm d' x
         | (d',SOME i') ->
             match face s i' (n - degeneracy_length d) x with
               Absm e y -> Absm (compose_degeneracies d' e) y`;;

(* whether an abstract n-simplex is a simplex of the simplicial set *)
let abstract_member = new_definition
  `abstract_member s n z <=>
     match z with
       Absm d x ->
         degeneracy_valid n d /\
         simplicial_member s (n - degeneracy_length d) x`;;

(* Monotone maps.  A monotone map mu : [m] -> [n] is the list
   [mu 0; ...; mu m] of its values.  It acts on the abstract simplices
   of a simplicial set: an abstract n-simplex a gives the abstract
   m-simplex a . mu, with a . delta_i = d_i a, a . sigma_j = s_j a and
   (a . mu) . nu = a . (mu o nu), where delta_i : [n - 1] -> [n] is the
   face map, which misses i, and sigma_j : [n + 1] -> [n] the degeneracy
   map, which hits j twice.  For a surjection mu, a . mu is the
   degeneracy of the repeats of mu applied to a. *)

(* the composite mu o nu of monotone maps nu : [k] -> [m] and
   mu : [m] -> [n] *)
let compose_monotone = new_definition
  `compose_monotone (mu:int list) (nu:int list) =
     MAP (\i. list_nth mu i) nu`;;

(* the identity of [n] *)
let identity_monotone = new_definition
  `identity_monotone n = list_init (n + &1) (\k:int. k)`;;

(* the degeneracy map sigma_j : [n + 1] -> [n] *)
let degeneracy_monotone = new_definition
  `degeneracy_monotone n j =
     list_init (n + &2) (\k. if k <= j then k else k - &1)`;;

(* the positions k with mu k = mu (k + 1), as a decreasing list, for a
   list mu that starts at position j: the degeneracy operator of the
   surjective part of mu; by recursion on the list *)
let monotone_repeats = define
  `(monotone_repeats j (CONS (a:int) (CONS b rest)) =
      APPEND (monotone_repeats (j + &1) (CONS b rest))
        (if a = b then [j] else [])) /\
   (monotone_repeats j [a] = []) /\
   (monotone_repeats j [] = [])`;;

(* the abstract n-simplex s_(n-1) ... s_0 of the base point *)
let degenerate_base_point = new_definition
  `degenerate_base_point s n =
     Absm (Dgop (list_init n (\k. n - &1 - k))) (base_point s)`;;

(* the normalized chain complex of a simplicial set: its generators in
   degree n are the Gmsm x for the non-degenerate n-simplices x, and
   d x = sum (-1)^i d_i x over the non-degenerate faces.  The
   differential of a generator that is not a simplex is the zero
   combination (OCaml raises Invalid_argument).  Kenzo: face-bndr *)
let chains = new_definition
  `chains s =
     let member = \n g. match g with
                          Gmsm x -> simplicial_member s n x
                        | _ -> F in
     let d = \n g.
       match g with
         Gmsm x ->
           if n <= &0 then zero_combination (n - &1)
           else
             combination_of_terms (n - &1)
               (list_filter_map
                  (\i. match face s i n x with
                         Absm (Dgop []) y -> SOME (sign_power i,Gmsm y)
                       | Absm (Dgop (CONS j l)) y -> NONE)
                  (list_init (n + &1) (\i. i)))
       | _ -> zero_combination (n - &1) in
     chain_complex member d`;;

(* the normalized chain complex with a basis of non-degenerate simplices
   in each dimension *)
let effective_chains = new_definition
  `effective_chains s simplex_basis =
     effective_chain_complex (chains s)
       (\n. MAP (\x. Gmsm x) (simplex_basis n))`;;

(* the generator of an abstract n-simplex in the normalized chain
   complex: zero if it is degenerate *)
let abstract_chain = new_recursive_definition simplex_RECURSION
  `abstract_chain n (Absm d x) =
     if degeneracy_is_identity d then generator_combination n (Gmsm x)
     else zero_combination n`;;

(* Smmr source target f is a simplicial map: f n x is the image of the
   non-degenerate n-simplex x, an abstract n-simplex of target.
   Invariant: f commutes with the faces, and maps the base point to the
   base point.  Kenzo: simplicial-mrph *)
let simplicial_map_INDUCT,simplicial_map_RECURSION = define_type
  "simplicial_map = Smmr simplicial_set simplicial_set
                         (int->simplex->abstract_simplex)";;

(* the image of an abstract n-simplex under a simplicial map *)
let apply_simplicial_map = new_recursive_definition
  simplicial_map_RECURSION
  `apply_simplicial_map (Smmr s t f) n z =
     match z with
       Absm d x -> degenerate d (f (n - degeneracy_length d) x)`;;

(* the chain map of a simplicial map between the normalized chain
   complexes, with the given chain complexes of source and target (the
   image of a generator that is not a simplex is the zero combination;
   OCaml raises Invalid_argument) *)
let simplicial_chain_map = new_definition
  `simplicial_chain_map source target m =
     match m with
       Smmr s t f ->
         map_on_generators source target (&0)
           (\n g. match g with
                    Gmsm x -> abstract_chain n (f n x)
                  | _ -> zero_combination n)`;;

(* the shuffle sign of a set S of degeneracy indices against its
   complement T in [0, top]: (-1) to the number of pairs s in S, t in T
   with s > t.  Kenzo: shuffle-sign *)
let shuffle_sign = new_definition
  `shuffle_sign s t =
     sign_power
       (list_fold_left
          (\acc x. acc + list_length (FILTER (\y. y < x) t)) (&0) s)`;;

(* the subsets of [0, n - 1] with k elements, as decreasing lists; by
   recursion on n *)
let subsets_of_size = measured_definition ["subsets_of_size"]
  `MEASURE (\(n:int,k:int). num_of_int n)`
  `?subsets_of_size.
   !n k. subsets_of_size n k =
     if k = &0 then [[]]
     else if k < &0 \/ n < k then []
     else APPEND (MAP (\l. CONS (n - &1) l)
                      (subsets_of_size (n - &1) (k - &1)))
                 (subsets_of_size (n - &1) k)`;;

(* the complement of a subset (a decreasing list) of [0, n - 1], as a
   decreasing list *)
let complement_indices = new_definition
  `complement_indices n s =
     FILTER (\x. ~MEM x s) (list_init n (\k. n - &1 - k))`;;

(* the simplices sorted in the canonical order, without repetitions *)
let sort_simplices = new_definition
  `sort_simplices l = list_sort_uniq compare_simplex l`;;
