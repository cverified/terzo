(* Cartesian products of simplicial sets, the Eilenberg-Zilber reduction
   (Alexander-Whitney, Eilenberg-MacLane, Shih) and the effective
   homology of products.  Kenzo: cartesian-products.lisp,
   eilenberg-zilber.lisp. *)

open Integers
open Datatypes
open Combinations
open Chain_complexes
open Reductions
open Bicones
open Tensor_products
open Simplicial_sets
open Spaces

(* the simplex (a, b) of a product, for abstract n-simplices a and b of
   the factors: the common degeneracy is extracted, so that the result is
   s_C Crpr (a', b') with a' and b' without common degeneracies.  Kenzo:
   2absm-acrpr *)
let product_simplex (Absm (d1, x)) (Absm (d2, y)) : abstract_simplex =
  let (c, r1, r2) = extract_common_degeneracy d1 d2 in
  Absm (c, Crpr (Absm (r1, x), Absm (r2, y)))

(* whether two degeneracies have no index in common *)
let disjoint_degeneracies (Dgop l) (Dgop m) : bool =
  not (List.exists (fun x -> List.mem x m) l)

(* the Cartesian product X x Y: the non-degenerate n-simplices are the
   Crpr (a, b) with a, b abstract n-simplices of X and Y without common
   degeneracies; d_i (a, b) = (d_i a, d_i b).  Kenzo: crts-prdc *)
let cartesian_product (x : simplicial_set) (y : simplicial_set)
  : simplicial_set =
  let member n s =
    match s with
    | Crpr ((Absm (d1, _) as a), (Absm (d2, _) as b)) ->
      disjoint_degeneracies d1 d2 && abstract_member x n a
      && abstract_member y n b
    | Cell _ | Vertices _ | Nerve _ | Loop _ | Gbar _ -> false in
  let face i n s =
    match s with
    | Crpr (a, b) ->
      product_simplex (abstract_face x i n a) (abstract_face y i n b)
    | Cell _ | Vertices _ | Nerve _ | Loop _ | Gbar _ ->
      invalid_arg "cartesian_product: not a product simplex" in
  simplicial_set
    ("(" ^ simplicial_set_name x ^ " x " ^ simplicial_set_name y ^ ")")
    member
    (Crpr (abstract_simplex (base_point x), abstract_simplex (base_point y)))
    face

(* the front faces of an abstract n-simplex: the list of
   d_(k+1) ... d_n a for k = n, n - 1, ..., 0; by recursion on k *)
let front_faces (x : simplicial_set) (n : int) (a : abstract_simplex)
  : abstract_simplex list =
  let rec go k a =
    if k = 0 then [a] else a :: go (k - 1) (abstract_face x k k a) in
  go n a

(* the back faces of an abstract n-simplex: the list of d_0^(n-k) b for
   k = n, n - 1, ..., 0 *)
let back_faces (y : simplicial_set) (n : int) (b : abstract_simplex)
  : abstract_simplex list =
  let rec go k b =
    if k = 0 then [b] else b :: go (k - 1) (abstract_face y 0 k b) in
  go n b

(* the Alexander-Whitney map C(X x Y) -> C(X) (x) C(Y):
   (a, b) -> sum_p (front p-face of a) (x) (back (n-p)-face of b), the
   degenerate faces omitted.  Kenzo: aw *)
let alexander_whitney (x : simplicial_set) (y : simplicial_set)
    (cxy : chain_complex) (t : chain_complex) : linear_map =
  map_on_generators cxy t 0 (fun n g ->
      match g with
      | Gmsm (Crpr (a, b)) ->
        let fronts = front_faces x n a in
        let backs = List.rev (back_faces y n b) in
        (* fronts: dimensions n, ..., 0; backs: dimensions 0, ..., n *)
        combination_of_terms n
          (List.concat
             (List.mapi (fun k front ->
                  let p = n - k in
                  match front, List.nth backs (n - p) with
                  | Absm (Dgop [], u), Absm (Dgop [], v) ->
                    [(1, Tnpr (Deg (p, Gmsm u), Deg (n - p, Gmsm v)))]
                  | _ -> [])
                 fronts))
      | _ -> invalid_arg "alexander_whitney: not a product simplex")

(* the Eilenberg-MacLane (shuffle) map C(X) (x) C(Y) -> C(X x Y):
   x (x) y -> sum over the (p, q)-shuffles (T, S) of
   sign(S, T) (s_T x, s_S y).  Kenzo: eml *)
let eilenberg_maclane (t : chain_complex) (cxy : chain_complex)
  : linear_map =
  map_on_generators t cxy 0 (fun n g ->
      match g with
      | Tnpr (Deg (_, Gmsm u), Deg (q, Gmsm v)) ->
        combination_of_terms n
          (List.map (fun tt ->
               let s = complement_indices n tt in
               (shuffle_sign s tt,
                Gmsm (Crpr (Absm (Dgop tt, u), Absm (Dgop s, v)))))
              (subsets_of_size n q))
      | _ -> invalid_arg "eilenberg_maclane: not a tensor of simplices")

(* the largest index of a degeneracy, or -1 *)
let degeneracy_top (Dgop l) : int = match l with [] -> -1 | a :: _ -> a

(* the union of two disjoint degeneracies, the indices of the first all
   greater than those of the second *)
let stack_degeneracies (Dgop high) (Dgop low) : degeneracy = Dgop (high @ low)

(* the Shih homotopy C(X x Y) -> C(X x Y) of degree 1, by Rubio's
   formula as computed by Kenzo's intr-phi: for a product simplex (a, b)
   of dimension n, a sum over the front faces a' of a of dimension na,
   the faces b' = d_(i-1) ... of b, and the shuffles of the remaining
   degeneracies.  Kenzo: phi *)
let shih_homotopy (x : simplicial_set) (y : simplicial_set)
    (cxy : chain_complex) : linear_map =
  map_on_generators cxy cxy 1 (fun n g ->
      match g with
      | Gmsm (Crpr (a1, a2)) ->
        let fronts = front_faces x n a1 in
        (* fronts: dimensions n, ..., 0; the front face of dimension na
           is at position n - na *)
        let terms =
          List.concat_map (fun na ->
              let left = List.nth fronts (n - na) in
              (* by recursion on beta, with the face right of dimension
                 n - beta *)
              let rec inner beta right =
                if beta >= na then []
                else
                  let i = na - beta in
                  let (Absm (e1, u)) = degenerate_once (i - 1) left in
                  let (Absm (e2, v)) = right in
                  let here =
                    if degeneracy_top e1 >= i || degeneracy_top e2 >= i
                       || not (disjoint_degeneracies e1 e2) then []
                    else
                      List.map (fun d1 ->
                          let d2 = complement_indices (n - i + 1) d1 in
                          let sign =
                            sign_power (na + beta) * shuffle_sign d2 d1
                          in
                          let up l = Dgop (List.map (fun k -> k + i) l) in
                          (sign,
                           Gmsm (Crpr
                                   (Absm (stack_degeneracies (up d1) e1, u),
                                    Absm (stack_degeneracies (up d2) e2, v)))))
                        (subsets_of_size (n - i + 1) (n - na)) in
                  here
                  @ inner (beta + 1) (abstract_face y (i - 1) (n - beta) right)
              in
              inner 0 a2)
            (List.init n (fun k -> n - k)) in
        combination_of_terms (n + 1) terms
      | _ -> invalid_arg "shih_homotopy: not a product simplex")

(* the Eilenberg-Zilber reduction C(X x Y) => C(X) (x) C(Y), with the
   given complexes C(X x Y) and C(X) (x) C(Y).  Kenzo: ez *)
let eilenberg_zilber (x : simplicial_set) (y : simplicial_set)
    (cxy : chain_complex) (t : chain_complex) : reduction =
  reduction cxy t (alexander_whitney x y cxy t) (eilenberg_maclane t cxy)
    (shih_homotopy x y cxy)

(* the product of two spaces: the effective homology of X x Y is the
   Eilenberg-Zilber reduction composed (through a bicone) with the tensor
   product of the effective homologies.  Kenzo: search-efhm of
   crts-prdc *)
let product_space (sx : space) (sy : space) : space =
  let (Space (x, ex)) = sx and (Space (y, ey)) = sy in
  let p = cartesian_product x y in
  let cxy = chains p in
  let name = simplicial_set_name p in
  let t =
    tensor_product ("C" ^ simplicial_set_name x ^ " (x) C"
                    ^ simplicial_set_name y)
      (efhm_complex ex) (efhm_complex ey) in
  let ez = eilenberg_zilber x y cxy t in
  Space (p, reduction_then_efhm name ez (tensor_efhm name t ex ey))
