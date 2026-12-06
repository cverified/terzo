(* ========================================================================= *)
(* The essential dimension of an abstract simplex and two filtrations of    *)
(* chains (blueprint, section "M6", subsection "Two filtrations").          *)
(* ========================================================================= *)

needs "proof/cartesian_products.ml";;
needs "port/twisted_products.ml";;

(* ------------------------------------------------------------------------- *)
(* Definition "The essential dimension and the filtrations".                *)
(* ------------------------------------------------------------------------- *)

(* the dimension of the non-degenerate part of an abstract n-simplex *)
let essential_dimension = new_recursive_definition simplex_RECURSION
  `essential_dimension n (Absm d x) = n - degeneracy_length d`;;

(* the chains of degree n whose support consists of product simplices
   whose base component has essential dimension at most k *)
let base_filtration = new_definition
  `base_filtration k n =
     {c:generator frag |
        !g. g IN frag_support c
            ==> ?u v. g = Gmsm (Crpr u v) /\ essential_dimension n u <= k}`;;

(* the chains whose support consists of tensors of left degree at most
   k *)
let left_filtration = new_definition
  `left_filtration k =
     {c:generator frag |
        !g. g IN frag_support c
            ==> ?p a q b. g = Tnpr (Deg p a) (Deg q b) /\ p <= k}`;;

(* the essential dimension of an abstract member lies in [0, n], and it
   is n exactly when the simplex is non-degenerate *)
let ESSENTIAL_DIMENSION_RANGE = prove
 (`!X n a.
     valid_simplicial_set X /\ abstract_member X n a
     ==> &0 <= essential_dimension n a /\ essential_dimension n a <= n /\
         (essential_dimension n a = n <=> ~abstract_is_degenerate a)`,
  HOLE_TAC);;

(* the two bounds of twisted_products.ml in terms of the filtrations *)
let BOUNDS_AS_FILTRATIONS = prove
 (`(!n u v. base_dimension_bound n (Gmsm (Crpr u v)) =
            essential_dimension n u + &1) /\
   (!n p a b. left_degree_bound n (Tnpr (Deg p a) b) = max (&0) p + &1)`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Lemma "The essential dimension does not grow".                            *)
(* ------------------------------------------------------------------------- *)

(* the essential dimension of a . mu is at most that of a; so if a . mu
   is non-degenerate, its dimension is at most that of a *)
let ESSENTIAL_DIMENSION_ACTION = prove
 (`!X n a mu.
     valid_simplicial_set X /\ abstract_member X n a /\ monotone_list n mu
     ==> essential_dimension (list_length mu - &1)
           (abstract_action X n a mu) <= essential_dimension n a /\
         (~abstract_is_degenerate (abstract_action X n a mu)
          ==> list_length mu - &1 <= essential_dimension n a)`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Lemma "The filtrations".                                                  *)
(* ------------------------------------------------------------------------- *)

(* (a) base_filtration k n is closed under the operations of chains,
   grows with k, and an extension that maps the support into it maps the
   chain into it *)
let BASE_FILTRATION_CLOSED = prove
 (`(!k n. frag_0 IN base_filtration k n) /\
   (!k n x y. x IN base_filtration k n /\ y IN base_filtration k n
              ==> frag_add x y IN base_filtration k n /\
                  frag_sub x y IN base_filtration k n) /\
   (!k n c x. x IN base_filtration k n
              ==> frag_cmul c x IN base_filtration k n /\
                  frag_neg x IN base_filtration k n) /\
   (!k k' n x. k <= k' /\ x IN base_filtration k n
               ==> x IN base_filtration k' n) /\
   (!k n (f:A->generator frag) c.
      (!g. g IN frag_support c ==> f g IN base_filtration k n)
              ==> frag_extend f c IN base_filtration k n)`,
  HOLE_TAC);;

(* (a) the same for left_filtration k *)
let LEFT_FILTRATION_CLOSED = prove
 (`(!k. frag_0 IN left_filtration k) /\
   (!k x y. x IN left_filtration k /\ y IN left_filtration k
            ==> frag_add x y IN left_filtration k /\
                frag_sub x y IN left_filtration k) /\
   (!k c x. x IN left_filtration k
            ==> frag_cmul c x IN left_filtration k /\
                frag_neg x IN left_filtration k) /\
   (!k k' x. k <= k' /\ x IN left_filtration k
             ==> x IN left_filtration k') /\
   (!k (f:A->generator frag) c.
      (!g. g IN frag_support c ==> f g IN left_filtration k)
            ==> frag_extend f c IN left_filtration k)`,
  HOLE_TAC);;

(* (b) the chains of pairs of simplices and of tensors of simplices *)
let PAIR_FRAG_FILTRATION = prove
 (`(!X Y n u v k.
      valid_simplicial_set X /\ valid_simplicial_set Y /\
      abstract_member X n u /\ abstract_member Y n v /\
      essential_dimension n u <= k
      ==> pair_frag u v IN base_filtration k n) /\
   (!p q u v. tensor_pair_frag p q u v IN left_filtration p) /\
   (!p q u v. abstract_is_degenerate u
              ==> tensor_pair_frag p q u v = frag_0)`,
  HOLE_TAC);;

(* (c) a chain in a negative filtration is 0: of the chains of a
   product, and of a tensor product whose left factor has no generators
   in negative degrees *)
let FILTRATION_NEGATIVE = prove
 (`(!X Y n k x.
      valid_simplicial_set X /\ valid_simplicial_set Y /\
      x IN group_carrier (FST (complex_of (chains (product_set X Y))) n) /\
      x IN base_filtration k n /\ k < &0
      ==> x = frag_0) /\
   (!c d n k x.
      (!m g. complex_member c m g ==> &0 <= m) /\
      x IN group_carrier (FST (complex_of (tensor_product c d)) n) /\
      x IN left_filtration k /\ k < &0
      ==> x = frag_0)`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Lemma "The Eilenberg-Zilber maps and the filtrations".                    *)
(* ------------------------------------------------------------------------- *)

(* (a) and (b): the Shih homotopy keeps the base filtration, and
   Alexander-Whitney maps it into the left filtration; (c)
   Eilenberg-MacLane maps the left filtration into the base filtration *)
let EILENBERG_ZILBER_FILTRATIONS = prove
 (`!X Y t k n x.
     valid_simplicial_set X /\ valid_simplicial_set Y /\
     t = tensor_product (chains X) (chains Y)
     ==> (x IN group_carrier
                 (FST (complex_of (chains (product_set X Y))) n) /\
          x IN base_filtration k n
          ==> map_frag (shih_homotopy X Y (chains (product_set X Y))) n x
                IN base_filtration k (n + &1) /\
              map_frag (alexander_whitney X Y
                          (chains (product_set X Y)) t) n x
                IN left_filtration k) /\
         (x IN group_carrier (FST (complex_of t) n) /\
          x IN left_filtration k
          ==> map_frag (eilenberg_maclane t (chains (product_set X Y))) n x
                IN base_filtration k n)`,
  HOLE_TAC);;
