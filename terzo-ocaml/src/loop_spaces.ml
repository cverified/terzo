(* The effective homology of the loop space G X of a 1-reduced space X
   (Eilenberg-Moore, through the cobar construction), as in Kenzo:
   lp-space-efhm.lisp, and the contraction of the acyclic twisted
   product X x_tau G X of ls-twisted-products.lisp.

   With T = C X (x)_t C(G X) the twisted tensor product (acyclic) and
   Cobar = Cobar (C X), the equivalence
     C(G X) <<= (Cobar (x)_t C X) (x)_t C(G X) =>> Cobar
   is composed with the effective homology of Cobar. *)

open Integers
open Datatypes
open Order
open Combinations
open Chain_complexes
open Reductions
open Tensor_products
open Bicones
open Simplicial_sets
open Simplicial_groups
open Spaces
open Loop_groups
open Twisted_products
open Coalgebras
open Cobar

(* whether two degeneracies have no index in common *)
let disjoint_indices (Dgop l) (Dgop m) : bool =
  not (List.exists (fun x -> List.mem x m) l)

(* the first letter of a reduced word of dimension n popped: (0, None,
   rest) for the empty word, and otherwise (e, Some a, rest) with the
   letter a^e, e = +1 or -1, and the rest of the word as an abstract
   simplex (a letter a^k with |k| > 1 loses one factor a^(sign k)).
   Kenzo: pop-first-absm *)
let pop_first_letter (n : int) (l : (abstract_simplex * int) list)
  : int * abstract_simplex option * abstract_simplex =
  match l with
  | [] -> (0, None, normalize_loop n [])
  | (a, e) :: rest ->
    if e < -1 then (-1, Some a, Absm (Dgop [], Loop ((a, e + 1) :: rest)))
    else if e > 1 then (1, Some a, Absm (Dgop [], Loop ((a, e - 1) :: rest)))
    else (e, Some a, normalize_loop n rest)

(* the letters of a non-degenerate simplex of G X *)
let loop_letters (Absm (_, s)) : (abstract_simplex * int) list =
  match s with
  | Loop l -> l
  | Cell _ | Vertices _ | Nerve _ | Crpr _ | Gbar _ ->
    invalid_arg "loop_letters: not a loop"

(* the loop of contraction_tilde: for i = n, ..., 0, with del the face
   d_(i+1) ... d_n y of the abstract (n+1)-simplex y of X and dgop the
   list [n; ...; i+1], the term (-1)^(i+1) (s_n ... s_(i+1) del, s_i gn)
   of degree n1 = n + 1 is added to acc when the pair has no common
   degeneracy; by recursion on i *)
let rec contraction_tilde_loop (x : simplicial_set) (n1 : int)
    (gn : abstract_simplex) (i : int) (del : abstract_simplex)
    (dgop : int list) (acc : combination) : combination =
  if i < 0 then acc
  else
    let (Absm (d1, _) as a1) = degenerate (Dgop dgop) del in
    let (Absm (d2, _) as a2) = degenerate_once i gn in
    let acc' =
      if disjoint_indices d1 d2 then
        add_combinations acc
          (combination_of_terms n1
             [(sign_power (i + 1), Gmsm (Crpr (a1, a2)))])
      else acc in
    contraction_tilde_loop x n1 gn (i - 1) (abstract_face x i (i + 1) del)
      (dgop @ [i]) acc'

(* h_tilde y gn of the contraction, for an abstract (n+1)-simplex y of X
   and an abstract n-simplex gn of G X: the sum over i = n, ..., 0 of
   (-1)^(i+1) (s_n ... s_(i+1) d_(i+1) ... d_n y, s_i gn), the
   degenerate pairs omitted, and 0 when y is a degeneracy of the base
   point *)
let contraction_tilde (x : simplicial_set) (n : int) (y : abstract_simplex)
    (gn : abstract_simplex) : combination =
  let (Absm (d, s)) = y in
  if equal_simplex s (base_point x) && degeneracy_length d = n + 1 then
    zero_combination (n + 1)
  else contraction_tilde_loop x (n + 1) gn n y [] (zero_combination (n + 1))

(* the contraction on the generator (xn, gn) of dimension n (Kenzo's hh),
   and h_hat on the word l of a non-degenerate n-simplex of G X; by
   recursion on the size of the word, the sum over its letters a^e of
   |e| + 1, contraction_pair calling contraction_hat on the same word *)
let rec contraction_pair (x : simplicial_set) (n : int)
    (xn : abstract_simplex) (gn : abstract_simplex) : combination =
  let (Absm (d, s)) = xn in
  if equal_simplex s (base_point x) && degeneracy_length d = n then
    (if abstract_is_degenerate gn then zero_combination (n + 1)
     else contraction_hat x n (loop_letters gn))
  else if abstract_is_degenerate gn then
    contraction_tilde x n (degenerate_once n xn) gn
  else
    add_combinations (contraction_hat x n (loop_letters gn))
      (contraction_tilde x n (degenerate_once n xn) gn)

and contraction_hat (x : simplicial_set) (n : int)
    (l : (abstract_simplex * int) list) : combination =
  let n1 = n + 1 in
  match pop_first_letter n l with
  | (1, Some y, gp) ->
    let h_tildes =
      subtract_combinations (contraction_tilde x n y gp)
        (contraction_tilde x n
           (degenerate_once n (abstract_face x n1 n1 y))
           (Absm (Dgop [], Loop l))) in
    if abstract_is_degenerate gp then h_tildes
    else add_combinations (contraction_hat x n (loop_letters gp)) h_tildes
  | (-1, Some y, (Absm (dp, _) as gp)) ->
    let (Absm (dn, _) as next) = abstract_face x n1 n1 y in
    let ht = contraction_tilde x n y (Absm (Dgop [], Loop l)) in
    if disjoint_indices dn dp then
      subtract_combinations (contraction_pair x n next gp) ht
    else negate_combination ht
  | _ -> zero_combination n1

(* the contraction of the chains of the acyclic twisted product
   X x_tau G X (a homotopy of degree 1 between the identity and the
   projection on the base point in degree 0), on the given complex of
   chains of the twisted product.  Kenzo: crts-contraction *)
let twisted_product_contraction (x : simplicial_set)
    (ctotal : chain_complex) : linear_map =
  map_on_generators ctotal ctotal 1 (fun n g ->
      match g with
      | Gmsm (Crpr (xn, gn)) -> contraction_pair x n xn gn
      | _ -> invalid_arg "twisted_product_contraction: not a product simplex")

(* the twisting perturbation of Cobar (x) (C X (x) M), for any complex M
   of the given complex c of such tensors: [w] (x) (x (x) m) goes to the
   sum of [w | x'] (x) (x'' (x) m) over the terms x' (x) x'' of the
   coproduct of x with x' of positive degree.  Kenzo:
   ls-hat-left-perturbation *)
let cobar_twisting_perturbation (clgb : coalgebra) (c : chain_complex)
  : linear_map =
  let delta = coproduct clgb in
  map_on_generators c c (-1) (fun n g ->
      match g with
      | Tnpr (Deg (d1, Allp l), Deg (_, Tnpr (Deg (d21, x), Deg (d22, m)))) ->
        let (Cmbn (_, terms)) = apply_map_generator delta d21 x in
        combination_of_terms (n - 1)
          (List.filter_map (fun (a, t) ->
               match t with
               | Tnpr (Deg (p, x1), Deg (q, x2)) ->
                 if p >= 1 then
                   Some (a,
                         Tnpr (Deg (d1 + p - 1, Allp (l @ [Deg (p, x1)])),
                               Deg (q + d22,
                                    Tnpr (Deg (q, x2), Deg (d22, m)))))
                 else None
               | _ -> invalid_arg "cobar_twisting_perturbation: coproduct")
              terms)
      | _ -> invalid_arg "cobar_twisting_perturbation: not a generator")

(* the bound for a perturbation that only acts when it shortens the cobar
   word on the left (see loop_space): the length of the word plus one *)
let cobar_length_bound (_ : int) (g : generator) : int =
  match g with
  | Tnpr (Deg (_, Allp l), _) -> List.length l + 1
  | _ -> invalid_arg "cobar_length_bound: not a generator"

(* the bound for a perturbation that lowers the degree of the right
   factor by at least two while the homotopy raises it by one: that
   degree plus one *)
let right_degree_bound (_ : int) (g : generator) : int =
  match g with
  | Tnpr (_, Deg (q, _)) -> q + 1
  | _ -> invalid_arg "right_degree_bound: not a tensor"

(* the loop space G X of a 1-reduced space X with its effective
   homology.  Preconditions: X has one vertex and no non-degenerate
   1-simplex; the effective complex E of X has E_1 = 0; and the
   differential of the top complex of the equivalence
   of X vanishes in degree 1 (the vertical cobar complex of that top
   needs it).  The result satisfies them again when X has no
   non-degenerate 2-simplex either, E_2 = 0, and the differential of
   that top complex vanishes in degree 2 too: so G can be applied m
   times to a space that has all this in the degrees 1 to m, such as
   the sphere S^(m+1).  Checked: E_0 has one generator and E_1 = 0 (the
   first follows from the preconditions, since then H_0(X) = Z = E_0).
   Kenzo: loop-space, loop-space-efhm *)
let loop_space (sx : space) : space =
  let (Space (x, ex)) = sx in
  let e = efhm_effective ex in
  if List.length (basis e 0) <> 1
     || (match basis e 1 with [] -> false | _ :: _ -> true)
  then invalid_arg "loop_space: the space is not 1-reduced"
  else
    let cx = efhm_complex ex in
    let g = loop_group x in
    let gx = group_simplicial_set g in
    let name = simplicial_set_name gx in
    let cg = chains gx in
    let tau = canonical_twisting x g in
    let cxg = tensor_product (name ^ "-CX(x)CGX") cx cg in
    let (sz, Pert (sz_delta, _)) = twisted_eilenberg_zilber tau cxg in
    let cxtg = reduction_bottom sz in
    let clgb = simplicial_coalgebra x cx in
    let cob = cobar (name ^ "-cobar") clgb in
    let uu = tensor_product (name ^ "-uu") cob cxg in
    let ut = tensor_product (name ^ "-ut") cob cxtg in
    let tu = perturbed_complex (name ^ "-tu") uu
        (cobar_twisting_perturbation clgb uu) in
    let hat = perturbed_complex (name ^ "-hat") ut
        (cobar_twisting_perturbation clgb ut) in
    let base = Gmsm (base_point x) in
    let empty = Allp [] in
    (* the left reduction: (Cobar (x)_t C X) (x) C(G X) => C(G X), perturbed
       by the twisting of C X (x)_t C(G X); the perturbation only matters
       where the homotopy shortens the cobar word.  Kenzo:
       ls-left-hmeq-left-reduction *)
    let f_a =
      map_on_generators tu cg 0 (fun n t ->
          match t with
          | Tnpr (Deg (0, Allp []), Deg (_, Tnpr (Deg (0, _), Deg (_, l)))) ->
            generator_combination n l
          | _ -> zero_combination n) in
    let g_a =
      map_on_generators cg tu 0 (fun n l ->
          generator_combination n
            (Tnpr (Deg (0, empty), Deg (n, Tnpr (Deg (0, base), Deg (n, l))))))
    in
    let h_a =
      map_on_generators tu tu 1 (fun n t ->
          match t with
          | Tnpr (Deg (d1, Allp (_ :: _ as w)),
                  Deg (d2, Tnpr (Deg (0, _), Deg (d22, l)))) ->
            let rw = List.rev w in
            let (Deg (e, c)) = List.hd rw in
            generator_combination (n + 1)
              (Tnpr (Deg (d1 - e + 1, Allp (List.rev (List.tl rw))),
                     Deg (d2 + e, Tnpr (Deg (e, c), Deg (d22, l)))))
          | _ -> zero_combination (n + 1)) in
    let red_a =
      special_perturbation_lemma (Rdct (tu, cg, f_a, g_a, h_a))
        (Pert (tensor_maps tu tu (identity_map cob) sz_delta,
               cobar_length_bound))
        hat in
    (* the right reduction: Cobar (x) (C X (x)_t C(G X)) => Cobar, by the
       contraction of the twisted tensor product, perturbed by the twisting
       of Cobar (x)_t C X.  Kenzo: ls-left-hmeq-right-reduction *)
    let contraction =
      twisted_product_contraction x (reduction_top sz) in
    let tensor_contraction =
      compose_maps_memoized (reduction_f sz)
        (compose_maps contraction (reduction_g sz)) in
    let unit = Tnpr (Deg (0, base), Deg (0, Gmsm (Loop []))) in
    let f_b =
      map_on_generators ut cob 0 (fun n t ->
          match t with
          | Tnpr (Deg (_, w), Deg (0, _)) -> generator_combination n w
          | _ -> zero_combination n) in
    let g_b =
      map_on_generators cob ut 0 (fun n w ->
          generator_combination n (Tnpr (Deg (n, w), Deg (0, unit)))) in
    let h_b =
      tensor_maps ut ut (identity_map cob) tensor_contraction in
    let red_b =
      special_perturbation_lemma (Rdct (ut, cob, f_b, g_b, h_b))
        (Pert (cobar_twisting_perturbation clgb ut, right_degree_bound))
        hat in
    let (Efhm (ce, cb)) = cobar_efhm (name ^ "-cobar") clgb cob ex in
    Space (gx, Efhm (compose_equivalences name (Hmeq (red_a, red_b)) ce, cb))
