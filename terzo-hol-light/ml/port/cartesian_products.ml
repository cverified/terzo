(* ========================================================================= *)
(* Cartesian products of simplicial sets, the Eilenberg-Zilber reduction    *)
(* (Alexander-Whitney, Eilenberg-MacLane, Shih) and the effective homology  *)
(* of products (terzo-ocaml/src/cartesian_products.ml).  Kenzo:              *)
(* cartesian-products.lisp, eilenberg-zilber.lisp.                           *)
(* ========================================================================= *)

needs "port/spaces.ml";;
needs "port/bicones.ml";;
needs "port/tensor_products.ml";;

(* the simplex (a, b) of a product, for abstract n-simplices a and b of
   the factors: the common degeneracy is extracted, so that the result is
   s_C Crpr (a', b') with a' and b' without common degeneracies.  Kenzo:
   2absm-acrpr *)
let product_simplex = new_definition
  `product_simplex u v =
     match u with
       Absm d1 x ->
         match v with
           Absm d2 y ->
             let (c,r1,r2) = extract_common_degeneracy d1 d2 in
             Absm c (Crpr (Absm r1 x) (Absm r2 y))`;;

(* whether two degeneracies have no index in common *)
let disjoint_degeneracies = new_definition
  `disjoint_degeneracies d1 d2 <=>
     ~EX (\x. MEM x (degeneracy_indices d2)) (degeneracy_indices d1)`;;

(* the Cartesian product X x Y: the non-degenerate n-simplices are the
   Crpr (a, b) with a, b abstract n-simplices of X and Y without common
   degeneracies; d_i (a, b) = (d_i a, d_i b).  The face of a simplex that
   is not a product (OCaml raises Invalid_argument) is the simplex itself,
   as an abstract simplex.  Kenzo: crts-prdc *)
let product_set = new_definition
  `product_set x y =
     let member = \n s.
       match s with
         Crpr (Absm d1 z1) (Absm d2 z2) ->
           disjoint_degeneracies d1 d2 /\
           abstract_member x n (Absm d1 z1) /\
           abstract_member y n (Absm d2 z2)
       | _ -> F in
     let f = \i n s.
       match s with
         Crpr a b ->
           product_simplex (abstract_face x i n a)
             (abstract_face y i n b)
       | _ -> Absm (Dgop []) s in
     simplicial_set member
       (Crpr (abstract_simplex (base_point x))
          (abstract_simplex (base_point y)))
       f`;;

(* the front faces of an abstract n-simplex: the list of
   d_(k+1) ... d_n a for k = n, n - 1, ..., 0; by recursion on n *)
let front_faces = measured_definition ["front_faces"]
  `MEASURE (\(x:simplicial_set,n:int,a:abstract_simplex).
              num_of_int n)`
  `?front_faces.
   !x n a. front_faces x n a =
     if n <= &0 then [a]
     else CONS a (front_faces x (n - &1) (abstract_face x n n a))`;;

(* the back faces of an abstract n-simplex: the list of d_0^(n-k) b for
   k = n, n - 1, ..., 0; by recursion on n *)
let back_faces = measured_definition ["back_faces"]
  `MEASURE (\(y:simplicial_set,n:int,b:abstract_simplex).
              num_of_int n)`
  `?back_faces.
   !y n b. back_faces y n b =
     if n <= &0 then [b]
     else CONS b (back_faces y (n - &1) (abstract_face y (&0) n b))`;;

(* the faces b, d_i b, d_i d_i b, ..., d_i^m b of an abstract n-simplex
   b; by recursion on m *)
let iterated_faces = measured_definition ["iterated_faces"]
  `MEASURE (\(y:simplicial_set,i:int,n:int,m:int,b:abstract_simplex).
              num_of_int m)`
  `?iterated_faces.
   !y i n m b. iterated_faces y i n m b =
     if m <= &0 then [b]
     else CONS b (iterated_faces y i (n - &1) (m - &1)
                    (abstract_face y i n b))`;;

(* the Alexander-Whitney map C(X x Y) -> C(X) (x) C(Y):
   (a, b) -> sum_p (front p-face of a) (x) (back (n-p)-face of b), the
   degenerate faces omitted.  On a generator that is not a product
   simplex (OCaml raises Invalid_argument) it is the zero combination.
   Kenzo: aw *)
let alexander_whitney = new_definition
  `alexander_whitney x y cxy t =
     map_on_generators cxy t (&0) (\n g.
       match g with
         Gmsm (Crpr a b) ->
           let fronts = front_faces x n a in
           let backs = back_faces y n b in
           combination_of_terms n
             (list_concat_map (\p.
                 match (list_nth fronts (n - p),list_nth backs p) with
                   (Absm (Dgop []) u,Absm (Dgop []) v) ->
                     [(&1,Tnpr (Deg p (Gmsm u)) (Deg (n - p) (Gmsm v)))]
                 | _ -> [])
                (list_init (n + &1) (\p. p)))
       | _ -> zero_combination n)`;;

(* Bivariate operators (the bivariate simplicial polynomials of Lamban,
   Martin-Mateos, Rubio and Ruiz-Reina).  A list of terms
   (c, (alpha, beta)) of an integer and two monotone maps is the
   operator that sends a pair (a, b) of abstract simplices of X and Y
   to the sum of the c (a . alpha, b . beta).  The maps of the
   Eilenberg-Zilber reduction are given by such operators, so that their
   identities are identities of monotone maps. *)

(* the operator "theta, then phi": the terms
   (c d, (alpha o phi1, beta o phi2)) *)
let compose_operators = new_definition
  `compose_operators (theta:(int#(int list#int list))list)
     (phi:(int#(int list#int list))list) =
     list_concat_map (\(c,(alpha,beta)).
         MAP (\(d,(phi1,phi2)).
                (multiply_int c d,
                 (compose_monotone alpha phi1,
                  compose_monotone beta phi2)))
           phi)
       theta`;;

(* the derivative mu' : [m + 1] -> [n + 1] of a monotone map
   mu : [m] -> [n]: 0, mu 0 + 1, ..., mu m + 1 *)
let derivative_monotone = new_definition
  `derivative_monotone mu = CONS (&0) (MAP (\v. v + &1) mu)`;;

(* the derivative of an operator: the same operator on the simplices of
   the decalage, which leaves the vertex 0 alone *)
let derivative_operator = new_definition
  `derivative_operator (theta:(int#(int list#int list))list) =
     MAP (\(c,(alpha,beta)).
            (c,(derivative_monotone alpha,derivative_monotone beta)))
       theta`;;

(* the k-th derivative of an operator; by recursion on k *)
let iterated_derivative = measured_definition ["iterated_derivative"]
  `MEASURE (\(k:int,theta:(int#(int list#int list))list).
              num_of_int k)`
  `?iterated_derivative.
   !k theta. iterated_derivative k theta =
     if k <= &0 then theta
     else derivative_operator (iterated_derivative (k - &1) theta)`;;

(* the operator of the shuffle map on the tensors of a p-simplex and a
   q-simplex, by recursion on p + q: the shuffles that start with a step
   of the first factor are ((id, s_0) then EML_(p-1,q)'), those that
   start with a step of the second are (-1)^p ((s_0, id) then
   EML_(p,q-1)'), EML_(0,0) = (id, id), and EML_(p,q) = 0 when p or q is
   negative.  The maps of each term are surjections, whose repeats are
   complementary.  Kenzo: intr-eml *)
let shuffle_operator = measured_definition ["shuffle_operator"]
  `MEASURE (\(p:int,q:int). num_of_int (p + q))`
  `?shuffle_operator.
   !p q. shuffle_operator p q =
     if p < &0 \/ q < &0 then []
     else if p = &0 /\ q = &0 then [(&1,([&0],[&0]))]
     else
       APPEND
         (compose_operators
            [(&1,(identity_monotone p,degeneracy_monotone q (&0)))]
            (derivative_operator (shuffle_operator (p - &1) q)))
         (compose_operators
            [(sign_power p,(degeneracy_monotone p (&0),
              identity_monotone q))]
            (derivative_operator (shuffle_operator p (q - &1))))`;;

(* the terms of an operator of surjections with their degeneracies: a
   surjection mu acts on a simplex as the degeneracy of its repeats *)
let operator_degeneracies = new_definition
  `operator_degeneracies (theta:(int#(int list#int list))list) =
     MAP (\(c,(mu,nu)).
            (c,(Dgop (monotone_repeats (&0) mu),
                Dgop (monotone_repeats (&0) nu))))
       theta`;;

(* the Eilenberg-MacLane (shuffle) map C(X) (x) C(Y) -> C(X x Y):
   u (x) v -> sum over the terms (c, (mu, nu)) of the shuffle operator
   of c (u . mu, v . nu), where u . mu is the degeneracy of the repeats
   of mu applied to u.  On a generator that is not a tensor of simplices
   (OCaml raises Invalid_argument) it is the zero combination.  Kenzo:
   eml *)
let eilenberg_maclane = new_definition
  `eilenberg_maclane t cxy =
     let shuffles = \p q. operator_degeneracies
       (shuffle_operator p q) in
     map_on_generators t cxy (&0) (\n g.
       match g with
         Tnpr (Deg p (Gmsm u)) (Deg q (Gmsm v)) ->
           combination_of_terms n
             (MAP (\(c,(d1,d2)).
                     (c,Gmsm (Crpr (Absm d1 u) (Absm d2 v))))
                (shuffles p q))
       | _ -> zero_combination n)`;;

(* the largest index of a degeneracy, or -1 *)
let degeneracy_top = new_recursive_definition degeneracy_RECURSION
  `degeneracy_top (Dgop l) =
     match l with
       [] -> -- &1
     | CONS a t -> a`;;

(* The Shih homotopy is the operator of Eilenberg and MacLane's
   recursion h_0 = 0, h_n = -(h_(n-1)' + (s_0 then (g f)_n')), which
   unrolls to the sum over k = 1, ..., n and p = 0, ..., n + 1 - k of
   (-1)^k ((phi, psi) then EML_(p,n+1-k-p)^(k)), where (a . phi, b . psi)
   = (s_(k-1) of the front (k+p-1)-face of a, d_k^(p-1) b); the terms
   with p = 0 are degenerate.  This is Rubio's formula, which Kenzo
   computes; it is evaluated here by blocks (k, p), as Kenzo does. *)

(* whether the block (k, p) of the Shih homotopy vanishes, for
   left = a . phi and right = b . psi: when left and right have a common
   degeneracy or one of index at least k, which makes every term
   degenerate *)
let shih_block_vanishes = new_definition
  `shih_block_vanishes k left right <=>
     match left with
       Absm d1 x1 ->
         match right with
           Absm d2 x2 ->
             degeneracy_top d1 >= k \/ degeneracy_top d2 >= k \/
             ~disjoint_degeneracies d1 d2`;;

(* the terms of a block (k, p) of the Shih homotopy that does not
   vanish, for left = a . phi and right = b . psi and the degeneracies of
   the k-th derivative of the shuffle operator *)
let shih_block_terms = new_definition
  `shih_block_terms k left right
     (shuffles:(int#(degeneracy#degeneracy))list) =
     MAP (\(c,(e1,e2)).
            (multiply_int (sign_power k) c,
             Gmsm (Crpr (degenerate e1 left) (degenerate e2 right))))
       shuffles`;;

(* the Shih homotopy C(X x Y) -> C(X x Y) of degree 1: the blocks (k, p)
   for 1 <= k <= n and 1 <= p <= n + 1 - k, with the front faces of a
   and the faces d_k^(p-1) b.  The table of the shuffles is only
   consulted for the blocks that do not vanish.  On a generator that is
   not a product simplex (OCaml raises Invalid_argument) it is the zero
   combination.  Kenzo: phi *)
let shih_homotopy = new_definition
  `shih_homotopy x y cxy =
     let shuffles = \k p q. operator_degeneracies
       (iterated_derivative k (shuffle_operator p q)) in
     map_on_generators cxy cxy (&1) (\n g.
       match g with
         Gmsm (Crpr a b) ->
           let fronts = front_faces x n a in
           combination_of_terms (n + &1)
             (list_concat_map (\k.
                 let rights = iterated_faces y k n (n - k) b in
                 list_concat_map (\p.
                     let left =
                       degenerate_once (k - &1)
                         (list_nth fronts (n - ((k + p) - &1)))
                     and right = list_nth rights (p - &1) in
                     if shih_block_vanishes k left right then []
                     else
                       shih_block_terms k left right
                         (shuffles k p ((n + &1) - k - p)))
                   (list_init ((n + &1) - k) (\i. i + &1)))
                (list_init n (\i. i + &1)))
       | _ -> zero_combination (n + &1))`;;

(* the Eilenberg-Zilber reduction C(X x Y) => C(X) (x) C(Y), with the
   given complexes C(X x Y) and C(X) (x) C(Y).  Kenzo: ez *)
let eilenberg_zilber = new_definition
  `eilenberg_zilber x y cxy t =
     reduction cxy t (alexander_whitney x y cxy t)
       (eilenberg_maclane t cxy) (shih_homotopy x y cxy)`;;

(* the product of two spaces: the effective homology of X x Y is the
   Eilenberg-Zilber reduction composed (through a bicone) with the tensor
   product of the effective homologies.  Kenzo: search-efhm of
   crts-prdc *)
let product_space = new_definition
  `product_space sx sy =
     match sx with
       Space x ex ->
         match sy with
           Space y ey ->
             let p = product_set x y in
             let cxy = chains p in
             let t = tensor_product (efhm_complex ex)
               (efhm_complex ey) in
             let ez = eilenberg_zilber x y cxy t in
             Space p (reduction_then_efhm ez (tensor_efhm t ex ey))`;;
