(* ========================================================================= *)
(* Cocycles are simplices (blueprint, section "M9", subsections "Cochains  *)
(* on a simplex" and "Cocycles are simplices"): the simplex Psi^n_d(c) of   *)
(* K(Z/m, n) of a cochain c on Delta^d, which for a cocycle is compatible   *)
(* with the faces, the degeneracies, the group law and the universal        *)
(* twisting.                                                                 *)
(* ========================================================================= *)

needs "proof/eilenberg_maclane_spaces.ml";;
needs "port/whitehead.ml";;

(* ------------------------------------------------------------------------- *)
(* Definition "Faces and cochains of Delta^d".                               *)
(* ------------------------------------------------------------------------- *)

(* V is a face of Delta^d of dimension q >= 0: a strictly increasing
   list of q + 1 integers in [0, d] *)
let face_vertices = new_definition
  `face_vertices q d (V:int list) <=>
     &0 <= q /\ list_length V = q + &1 /\
     ALL (\v. &0 <= v /\ v <= d) V /\ PAIRWISE (<) V`;;

(* c == c' on Delta^d (in degree n): c V == c' V (mod m) on the faces V
   of dimension n *)
let cochain_congruent = new_definition
  `cochain_congruent m n d (c:int list->int) c' <=>
     !V. face_vertices n d V ==> (c V == c' V) (mod m)`;;

(* c is an n-cocycle modulo m on Delta^d: the alternating sum of c over
   the faces V without the element at position i vanishes modulo m, for
   the faces V of dimension n + 1 *)
let simplex_cocycle = new_definition
  `simplex_cocycle m n d (c:int list->int) <=>
     !V. face_vertices (n + &1) d V
         ==> (isum {i | &0 <= i /\ i <= n + &1}
                (\i. sign_power i * c (list_filteri (\k v. ~(k = i)) V))
              == &0) (mod m)`;;

(* delta_i^* c: V -> c (V^(+i)), with the values v >= i raised by one *)
let face_pull = new_definition
  `face_pull i (c:int list->int) V =
     c (MAP (\v. if v >= i then v + &1 else v) V)`;;

(* sigma_j^* c: 0 on the lists that contain j and j + 1, and
   V -> c (V^(-j)) on the others, with the values v > j lowered by one *)
let degeneracy_pull = new_definition
  `degeneracy_pull j (c:int list->int) V =
     if MEM j V /\ MEM (j + &1) V then &0
     else c (MAP (\v. if v > j then v - &1 else v) V)`;;

(* ------------------------------------------------------------------------- *)
(* Lemma "Pull-backs".                                                       *)
(* ------------------------------------------------------------------------- *)

(* (a) cocycles restrict and pull back to cocycles *)
let PULLBACK_COCYCLES = prove
 (`!m n d c.
     &0 <= m /\ &0 <= n /\ simplex_cocycle m n d c
     ==> simplex_cocycle m n (d - &1) c /\
         (!i. &1 <= d /\ &0 <= i /\ i <= d
              ==> simplex_cocycle m n (d - &1) (face_pull i c)) /\
         (!j. &0 <= j /\ j <= d
              ==> simplex_cocycle m n (d + &1) (degeneracy_pull j c))`,
  HOLE_TAC);;

(* (b) congruent cochains restrict and pull back to congruent cochains *)
let PULLBACK_CONGRUENT = prove
 (`!m n d c c'.
     &0 <= m /\ &0 <= n /\ cochain_congruent m n d c c'
     ==> cochain_congruent m n (d - &1) c c' /\
         (!i. &1 <= d /\ &0 <= i /\ i <= d
              ==> cochain_congruent m n (d - &1) (face_pull i c)
                    (face_pull i c')) /\
         (!j. &0 <= j /\ j <= d
              ==> cochain_congruent m n (d + &1) (degeneracy_pull j c)
                    (degeneracy_pull j c'))`,
  HOLE_TAC);;

(* (c) delta_d^* c = c on the faces of Delta^(d-1), and sigma_d^* c = c
   on the faces of Delta^d *)
let PULLBACK_TOP = prove
 (`!c d q V.
     (face_vertices q (d - &1) V ==> face_pull d c V = c V) /\
     (face_vertices q d V ==> degeneracy_pull d c V = c V)`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Lemma "The head cochain".                                                 *)
(* ------------------------------------------------------------------------- *)

(* (a) the value of h_d c on a face s of Delta^(d-1) of dimension n - 1
   is c (s @ [d]) - c~(s @ [d - 1]) modulo m, with c~ W = c W for a
   strictly increasing W and 0 otherwise; so h_d is additive and keeps
   congruence *)
let HEAD_COCYCLE_VALUE = prove
 (`!m n d c c'.
     &0 <= m /\ &2 <= n /\ &1 <= d
     ==> (!s. face_vertices (n - &1) (d - &1) s
              ==> face_vertices n d (APPEND s [d]) /\
                  (~(LAST s = d - &1)
                   ==> face_vertices n d (APPEND s [d - &1])) /\
                  (head_cocycle m d c s ==
                   c (APPEND s [d]) -
                   (if PAIRWISE (<) (APPEND s [d - &1])
                    then c (APPEND s [d - &1]) else &0)) (mod m)) /\
         cochain_congruent m (n - &1) (d - &1)
           (head_cocycle m d (\V. c V + c' V))
           (\s. head_cocycle m d c s + head_cocycle m d c' s) /\
         (cochain_congruent m n d c c'
          ==> cochain_congruent m (n - &1) (d - &1) (head_cocycle m d c)
                (head_cocycle m d c'))`,
  HOLE_TAC);;

(* (b) h_d of an n-cocycle on Delta^d is an (n-1)-cocycle on
   Delta^(d-1) *)
let HEAD_COCYCLE_COCYCLE = prove
 (`!m n d c.
     &0 <= m /\ &2 <= n /\ &1 <= d /\ simplex_cocycle m n d c
     ==> simplex_cocycle m (n - &1) (d - &1) (head_cocycle m d c)`,
  HOLE_TAC);;

(* (c) to (e): h_d and the pull-backs, for every cochain *)
let HEAD_COCYCLE_PULLBACKS = prove
 (`!m n d c.
     &0 <= m /\ &2 <= n /\ &1 <= d
     ==> (!i. &2 <= d /\ &0 <= i /\ i <= d - &2
              ==> cochain_congruent m (n - &1) (d - &2)
                    (head_cocycle m (d - &1) (face_pull i c))
                    (face_pull i (head_cocycle m d c))) /\
         (&2 <= d
          ==> cochain_congruent m (n - &1) (d - &2)
                (head_cocycle m (d - &1) (face_pull (d - &1) c))
                (\s. head_cocycle m (d - &1) c s +
                     face_pull (d - &1) (head_cocycle m d c) s)) /\
         (!j. &0 <= j /\ j <= d - &1
              ==> cochain_congruent m (n - &1) d
                    (head_cocycle m (d + &1) (degeneracy_pull j c))
                    (degeneracy_pull j (head_cocycle m d c))) /\
         cochain_congruent m (n - &1) d
           (head_cocycle m (d + &1) (degeneracy_pull d c)) (\s. &0)`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Definition "The tower of groups, and Psi".                                *)
(* ------------------------------------------------------------------------- *)

(* the simplicial groups Gamma_i of K(Z/m, i): the nerve for i = 1, and
   the classifying group of Gamma_(i-1) above (by recursion on i; the
   values for i < 1 are not used) *)
let cyclic_tower = measured_definition ["cyclic_tower"]
  `MEASURE (\(m:int,i:int). num_of_int i)`
  `?cyclic_tower.
   !m i. cyclic_tower m i =
     if i <= &1 then abelian_group_of (nerve_group m)
     else abelian_group_of
            (classifying_group (Sab (cyclic_tower m (i - &1))))`;;

(* Psi^n_d(c), the d-simplex of K(Z/m, n) of the cochain c on Delta^d:
   cocycle_simplex for d >= n, and the degenerate base point below *)
let cocycle_element = new_definition
  `cocycle_element grp m n d (c:int list->int) =
     if n <= d then cocycle_simplex grp m n d c
     else simplicial_unit (cyclic_tower m n) d`;;

(* ------------------------------------------------------------------------- *)
(* Lemma "The tower".                                                        *)
(* ------------------------------------------------------------------------- *)

(* (a) the groups of the tower are valid and abelian, and their
   simplicial sets are reduced; the first is the nerve, with the base
   point Nerve [], and the next ones are classifying sets, with the
   base point Gbar [] *)
let CYCLIC_TOWER = prove
 (`!m. &0 <= m
       ==> (!i. &1 <= i
                ==> valid_abelian_simplicial_group (Sab (cyclic_tower m i))
                    /\
                    reduced_simplicial_set
                      (group_simplicial_set (cyclic_tower m i))) /\
           Sab (cyclic_tower m (&1)) = nerve_group m /\
           base_point (group_simplicial_set (cyclic_tower m (&1))) =
           Nerve [] /\
           (!i. &1 <= i
                ==> Sab (cyclic_tower m (i + &1)) =
                    classifying_group (Sab (cyclic_tower m i)) /\
                    group_simplicial_set (cyclic_tower m (i + &1)) =
                    classifying_simplicial_set (cyclic_tower m i) /\
                    base_point
                      (group_simplicial_set (cyclic_tower m (i + &1))) =
                    Gbar [])`,
  HOLE_TAC);;

(* (b) the elements of eilenberg_maclane_tower are the groups of the
   tower with spaces of their simplicial sets *)
let EILENBERG_MACLANE_TOWER_CYCLIC = prove
 (`!m N i.
     &0 <= m /\ &1 <= N /\ &1 <= i /\ i <= N
     ==> FST (list_nth (eilenberg_maclane_tower m N) (i - &1)) =
         Sab (cyclic_tower m i) /\
         is_space (SND (list_nth (eilenberg_maclane_tower m N) (i - &1)))
         /\
         space_simplicial_set
           (SND (list_nth (eilenberg_maclane_tower m N) (i - &1))) =
         group_simplicial_set (cyclic_tower m i)`,
  HOLE_TAC);;

(* (c) in the classifying group, the product of two cones is the cone
   of the products, and the cone of two units is a unit *)
let CLASSIFYING_PRODUCT_CONE = prove
 (`!g q a a' b b'.
     valid_abelian_simplicial_group (Sab g) /\ &0 <= q /\
     abstract_member (group_simplicial_set g) q a /\
     abstract_member (group_simplicial_set g) q a' /\
     abstract_member (classifying_simplicial_set g) q b /\
     abstract_member (classifying_simplicial_set g) q b'
     ==> simplicial_product
           (abelian_group_of (classifying_group (Sab g))) (q + &1)
           (gbar_cone g q a b) (gbar_cone g q a' b') =
         gbar_cone g q (simplicial_product g q a a')
           (simplicial_product
              (abelian_group_of (classifying_group (Sab g))) q b b') /\
         gbar_cone g q (simplicial_unit g q)
           (simplicial_unit
              (abelian_group_of (classifying_group (Sab g))) q) =
         simplicial_unit
           (abelian_group_of (classifying_group (Sab g))) (q + &1)`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Lemma "The recursion of Psi".                                             *)
(* ------------------------------------------------------------------------- *)

(* Psi^n_d(c) is an abstract member of K^n; Psi^1 is the simplex of the
   nerve of the values on the edges [j; j + 1]; for n >= 2 it is the
   unit in dimension 0 and the cone of Psi^(n-1)_(d-1)(h_d c) and
   Psi^n_(d-1)(c) above; and cocycle_head is the first of these two *)
let COCYCLE_ELEMENT_RECURSION = prove
 (`!grp m n d c.
     &0 <= m /\ &1 <= n /\
     (!i. &1 <= i /\ i < n ==> grp i = cyclic_tower m i) /\ &0 <= d
     ==> abstract_member (group_simplicial_set (cyclic_tower m n)) d
           (cocycle_element grp m n d c) /\
         cocycle_element grp m (&1) d c =
         nerve_simplex (list_init d (\j. reduce_modulo m (c [j; j + &1])))
         /\
         (&2 <= n
          ==> cocycle_element grp m n (&0) c =
              simplicial_unit (cyclic_tower m n) (&0) /\
              (&1 <= d
               ==> cocycle_element grp m n d c =
                   gbar_cone (cyclic_tower m (n - &1)) (d - &1)
                     (cocycle_element grp m (n - &1) (d - &1)
                        (head_cocycle m d c))
                     (cocycle_element grp m n (d - &1) c))) /\
         (&2 <= n /\ n <= d
          ==> cocycle_head grp m n d c =
              cocycle_element grp m (n - &1) (d - &1)
                (head_cocycle m d c))`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Theorem COCYCLE_ELEMENT.                                                  *)
(* ------------------------------------------------------------------------- *)

(* Psi^n_d depends only on the class of the cochain, is additive, is
   compatible with the degeneracies, for a cocycle with the faces, and
   the universal twisting of Gamma_(n-1) takes it to Psi^(n-1)_(d-1) of
   the head cochain *)
let COCYCLE_ELEMENT = prove
 (`!grp m n d c c'.
     &0 <= m /\ &1 <= n /\
     (!i. &1 <= i /\ i < n ==> grp i = cyclic_tower m i) /\ &0 <= d
     ==> (cochain_congruent m n d c c'
          ==> cocycle_element grp m n d c = cocycle_element grp m n d c')
         /\
         cocycle_element grp m n d (\V. c V + c' V) =
         simplicial_product (cyclic_tower m n) d
           (cocycle_element grp m n d c) (cocycle_element grp m n d c')
         /\
         cocycle_element grp m n d (\V. &0) =
         simplicial_unit (cyclic_tower m n) d /\
         (!j. &0 <= j /\ j <= d
              ==> degenerate_once j (cocycle_element grp m n d c) =
                  cocycle_element grp m n (d + &1) (degeneracy_pull j c))
         /\
         (simplex_cocycle m n d c /\ &1 <= d
          ==> !i. &0 <= i /\ i <= d
                  ==> abstract_face
                        (group_simplicial_set (cyclic_tower m n)) i d
                        (cocycle_element grp m n d c) =
                      cocycle_element grp m n (d - &1) (face_pull i c))
         /\
         (&2 <= n /\ &1 <= d
          ==> twist (universal_twisting (cyclic_tower m (n - &1))
                       (group_simplicial_set (cyclic_tower m n))) d
                (cocycle_element grp m n d c) =
              cocycle_element grp m (n - &1) (d - &1)
                (head_cocycle m d c))`,
  HOLE_TAC);;
