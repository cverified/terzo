(* Cartesian products of simplicial sets, the Eilenberg-Zilber reduction
   (Alexander-Whitney, Eilenberg-MacLane, Shih) and the effective
   homology of products.  Kenzo: cartesian-products.lisp,
   eilenberg-zilber.lisp. *)

open Integers
open Memo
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
let product_set (x : simplicial_set) (y : simplicial_set)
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
      invalid_arg "product_set: not a product simplex" in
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

(* Bivariate operators (the bivariate simplicial polynomials of Lamban,
   Martin-Mateos, Rubio and Ruiz-Reina).  A list of terms
   (c, (alpha, beta)) of an integer and two monotone maps is the
   operator that sends a pair (a, b) of abstract simplices of X and Y
   to the sum of the c (a . alpha, b . beta).  The maps of the
   Eilenberg-Zilber reduction are given by such operators, so that their
   identities are identities of monotone maps. *)

(* the operator "theta, then phi": the terms
   (c d, (alpha o phi1, beta o phi2)) *)
let compose_operators (theta : (int * (int list * int list)) list)
    (phi : (int * (int list * int list)) list)
  : (int * (int list * int list)) list =
  List.concat_map (fun (c, (alpha, beta)) ->
      List.map (fun (d, (phi1, phi2)) ->
          (multiply_int c d,
           (compose_monotone alpha phi1, compose_monotone beta phi2)))
        phi)
    theta

(* the derivative mu' : [m + 1] -> [n + 1] of a monotone map
   mu : [m] -> [n]: 0, mu 0 + 1, ..., mu m + 1 *)
let derivative_monotone (mu : int list) : int list =
  0 :: List.map (fun v -> v + 1) mu

(* the derivative of an operator: the same operator on the simplices of
   the decalage, which leaves the vertex 0 alone *)
let derivative_operator (theta : (int * (int list * int list)) list)
  : (int * (int list * int list)) list =
  List.map (fun (c, (alpha, beta)) ->
      (c, (derivative_monotone alpha, derivative_monotone beta)))
    theta

(* the k-th derivative of an operator; by recursion on k *)
let rec iterated_derivative (k : int)
    (theta : (int * (int list * int list)) list)
  : (int * (int list * int list)) list =
  if k <= 0 then theta
  else derivative_operator (iterated_derivative (k - 1) theta)

(* the operator of the shuffle map on the tensors of a p-simplex and a
   q-simplex, by recursion on p + q: the shuffles that start with a step
   of the first factor are ((id, s_0) then EML_(p-1,q)'), those that
   start with a step of the second are (-1)^p ((s_0, id) then
   EML_(p,q-1)'), and EML_(0,0) = (id, id).  The maps of each term are
   surjections, whose repeats are complementary.  Kenzo: intr-eml *)
let rec shuffle_operator (p : int) (q : int)
  : (int * (int list * int list)) list =
  if p <= 0 && q <= 0 then [(1, ([0], [0]))]
  else
    (if p > 0 then
       compose_operators
         [(1, (identity_monotone p, degeneracy_monotone q 0))]
         (derivative_operator (shuffle_operator (p - 1) q))
     else [])
    @ (if q > 0 then
         compose_operators
           [(sign_power p, (degeneracy_monotone p 0, identity_monotone q))]
           (derivative_operator (shuffle_operator p (q - 1)))
       else [])

(* the Eilenberg-MacLane (shuffle) map C(X) (x) C(Y) -> C(X x Y):
   u (x) v -> sum over the terms (c, (mu, nu)) of the shuffle operator
   of c (u . mu, v . nu), where u . mu is the degeneracy of the repeats
   of mu applied to u.  Kenzo: eml *)
let eilenberg_maclane (t : chain_complex) (cxy : chain_complex)
  : linear_map =
  let shuffles = memo_int_int shuffle_operator in
  map_on_generators t cxy 0 (fun n g ->
      match g with
      | Tnpr (Deg (p, Gmsm u), Deg (q, Gmsm v)) ->
        combination_of_terms n
          (List.map (fun (c, (mu, nu)) ->
               (c, Gmsm (Crpr (Absm (Dgop (monotone_repeats 0 mu), u),
                               Absm (Dgop (monotone_repeats 0 nu), v)))))
              (shuffles p q))
      | _ -> invalid_arg "eilenberg_maclane: not a tensor of simplices")

(* the largest index of a degeneracy, or -1 *)
let degeneracy_top (Dgop l) : int = match l with [] -> -1 | a :: _ -> a

(* The Shih homotopy is the operator of Eilenberg and MacLane's
   recursion h_0 = 0, h_n = -(h_(n-1)' + (s_0 then (g f)_n')), which
   unrolls to the sum over k = 1, ..., n and p = 0, ..., n + 1 - k of
   (-1)^k ((phi, psi) then EML_(p,n+1-k-p)^(k)), where (a . phi, b . psi)
   = (s_(k-1) of the front (k+p-1)-face of a, d_k^(p-1) b); the terms
   with p = 0 are degenerate.  This is Rubio's formula, which Kenzo
   computes; it is evaluated here by blocks (k, p), as Kenzo does. *)

(* the terms of the block (k, p) of the Shih homotopy, for
   left = a . phi and right = b . psi and the k-th derivative of the
   shuffle operator: none when left and right have a common degeneracy
   or one of index at least k, which makes every term degenerate *)
let shih_block_terms (k : int) (left : abstract_simplex)
    (right : abstract_simplex)
    (shuffles : (int * (int list * int list)) list)
  : (int * generator) list =
  let (Absm (d1, _)) = left and (Absm (d2, _)) = right in
  if degeneracy_top d1 >= k || degeneracy_top d2 >= k
     || not (disjoint_degeneracies d1 d2) then []
  else
    List.map (fun (c, (mu, nu)) ->
        (multiply_int (sign_power k) c,
         Gmsm (Crpr (degenerate (Dgop (monotone_repeats 0 mu)) left,
                     degenerate (Dgop (monotone_repeats 0 nu)) right))))
      shuffles

(* the blocks (k, p), (k, p + 1), ..., (k, n + 1 - k) of the Shih
   homotopy on (a, b), where right = d_k^(p-1) b and fronts are the front
   faces of a; by recursion on n + 1 - k - p *)
let rec shih_blocks (y : simplicial_set) (n : int) (k : int)
    (fronts : abstract_simplex list)
    (shuffles : int -> int -> int -> (int * (int list * int list)) list)
    (p : int) (right : abstract_simplex) : (int * generator) list =
  if p > n + 1 - k then []
  else
    shih_block_terms k
      (degenerate_once (k - 1) (List.nth fronts (n - (k + p - 1))))
      right (shuffles k p (n + 1 - k - p))
    @ (if p < n + 1 - k then
         shih_blocks y n k fronts shuffles (p + 1)
           (abstract_face y k (n + 1 - p) right)
       else [])

(* the Shih homotopy C(X x Y) -> C(X x Y) of degree 1.  Kenzo: phi *)
let shih_homotopy (x : simplicial_set) (y : simplicial_set)
    (cxy : chain_complex) : linear_map =
  let shuffles = memo_int (fun k ->
      memo_int_int (fun p q -> iterated_derivative k (shuffle_operator p q)))
  in
  map_on_generators cxy cxy 1 (fun n g ->
      match g with
      | Gmsm (Crpr (a, b)) ->
        let fronts = front_faces x n a in
        combination_of_terms (n + 1)
          (List.concat_map (fun k -> shih_blocks y n k fronts shuffles 1 b)
             (List.init n (fun i -> i + 1)))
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
  let p = product_set x y in
  let cxy = chains p in
  let name = simplicial_set_name p in
  let t =
    tensor_product ("C" ^ simplicial_set_name x ^ " (x) C"
                    ^ simplicial_set_name y)
      (efhm_complex ex) (efhm_complex ey) in
  let ez = eilenberg_zilber x y cxy t in
  Space (p, reduction_then_efhm name ez (tensor_efhm name t ex ey))
