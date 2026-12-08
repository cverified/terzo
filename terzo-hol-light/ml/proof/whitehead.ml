(* ========================================================================= *)
(* The Whitehead tower (blueprint, section "M9", subsections "The cochain  *)
(* of a simplicial set on a simplex" to "The homotopy group"): the          *)
(* Whitehead twisting is a valid twisting operator, the stages are spaces,  *)
(* and homotopy_group returns the homology of a stage of the tower.        *)
(* ========================================================================= *)

needs "proof/cohomology.ml";;
needs "proof/cocycles.ml";;

(* ------------------------------------------------------------------------- *)
(* Definition "Cochains of a simplicial set".                                *)
(* ------------------------------------------------------------------------- *)

(* c-bar: c y on Absm (Dgop []) y, and 0 on a degenerate simplex *)
let abstract_cochain = new_recursive_definition simplex_RECURSION
  `abstract_cochain (c:simplex->int) (Absm l y) =
     if l = Dgop [] then c y else &0`;;

(* the function on generators with the value c y on Gmsm y, and 0 on
   the other generators *)
let gmsm_cochain = new_definition
  `gmsm_cochain (c:simplex->int) g =
     match g with
       Gmsm y -> c y
     | h -> &0`;;

(* c is an n-cocycle of X modulo m: the alternating sum of c-bar over
   the faces of a member of dimension n + 1 vanishes modulo m *)
let simplicial_cocycle = new_definition
  `simplicial_cocycle X m n (c:simplex->int) <=>
     !x. simplicial_member X (n + &1) x
         ==> (isum {i | &0 <= i /\ i <= n + &1}
                (\i. sign_power i *
                     abstract_cochain c (face X i (n + &1) x))
              == &0) (mod m)`;;

(* c_a, the cochain on Delta^d induced by c on the abstract d-simplex a:
   V -> c-bar of the face of a with the vertices V; the function that
   whitehead_twisting passes to cocycle_head *)
let induced_cochain = new_definition
  `induced_cochain X (c:simplex->int) d a V =
     abstract_cochain c (simplex_face X d a V)`;;

(* Phi_d(a) = Psi^n_d(c_a) *)
let characteristic_map = new_definition
  `characteristic_map X grp m n (c:simplex->int) d a =
     cocycle_element grp m n d (induced_cochain X c d a)`;;

(* ------------------------------------------------------------------------- *)
(* Lemma "The face with given vertices".                                     *)
(* ------------------------------------------------------------------------- *)

(* simplex_face X d a V is the action a . V *)
let SIMPLEX_FACE_ACTION = prove
 (`!X d a q V.
     valid_simplicial_set X /\ abstract_member X d a /\
     face_vertices q d V
     ==> simplex_face X d a V = abstract_action X d a V`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Lemma "The induced cochain".                                              *)
(* ------------------------------------------------------------------------- *)

(* (a) gamma_c of the differential of a member is the alternating sum of
   c-bar over its faces; so simplicial_cocycle is cocycle_modulo for the
   chains of X *)
let INDUCED_COCHAIN_DIFFERENTIAL = prove
 (`!X m n c.
     valid_simplicial_set X /\ &0 <= m /\ &0 <= n
     ==> (!q x.
            &1 <= q /\ simplicial_member X q x
            ==> cochain_frag (gmsm_cochain c)
                  (chain_of (differential (chains X) q (Gmsm x))) =
                isum {i | &0 <= i /\ i <= q}
                  (\i. sign_power i * abstract_cochain c (face X i q x)))
         /\
         (simplicial_cocycle X m n c <=>
          cocycle_modulo (chains X) m n (gmsm_cochain c))`,
  HOLE_TAC);;

(* (b) to (d): c_a V = c-bar (a . V), c_a and the faces and degeneracies
   of a, and c_a is a cocycle when c is *)
let INDUCED_COCHAIN = prove
 (`!X m n c d a.
     valid_simplicial_set X /\ &0 <= m /\ &0 <= n /\
     abstract_member X d a
     ==> (!q V. face_vertices q d V
                ==> induced_cochain X c d a V =
                    abstract_cochain c (abstract_action X d a V)) /\
         (!i q V. &1 <= d /\ &0 <= i /\ i <= d /\
                  face_vertices q (d - &1) V
                  ==> induced_cochain X c (d - &1) (abstract_face X i d a)
                        V =
                      face_pull i (induced_cochain X c d a) V) /\
         (!j q V. &0 <= j /\ j <= d /\ face_vertices q (d + &1) V
                  ==> induced_cochain X c (d + &1) (degenerate_once j a)
                        V =
                      degeneracy_pull j (induced_cochain X c d a) V) /\
         (simplicial_cocycle X m n c
          ==> simplex_cocycle m n d (induced_cochain X c d a))`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Theorem VALID_WHITEHEAD_TWISTING.                                         *)
(* ------------------------------------------------------------------------- *)

(* (a) Phi is a simplicial map from X to K^n: the membership and the
   degeneracies for every cochain, the faces for a cocycle *)
let CHARACTERISTIC_MAP = prove
 (`!X grp m n c.
     valid_simplicial_set X /\ &0 <= m /\ &2 <= n /\
     (!i. &1 <= i /\ i < n ==> grp i = cyclic_tower m i)
     ==> (!d a. abstract_member X d a
                ==> abstract_member
                      (group_simplicial_set (cyclic_tower m n)) d
                      (characteristic_map X grp m n c d a)) /\
         (!d a j. abstract_member X d a /\ &0 <= j /\ j <= d
                  ==> degenerate_once j
                        (characteristic_map X grp m n c d a) =
                      characteristic_map X grp m n c (d + &1)
                        (degenerate_once j a)) /\
         (!e J d a. abstract_member X d a /\ degeneracy_valid e J /\
                    e - degeneracy_length J = d
                    ==> characteristic_map X grp m n c e
                          (degenerate J a) =
                        degenerate J
                          (characteristic_map X grp m n c d a)) /\
         (simplicial_cocycle X m n c
          ==> !d a i. abstract_member X d a /\ &1 <= d /\
                      &0 <= i /\ i <= d
                      ==> abstract_face
                            (group_simplicial_set (cyclic_tower m n)) i d
                            (characteristic_map X grp m n c d a) =
                          characteristic_map X grp m n c (d - &1)
                            (abstract_face X i d a))`,
  HOLE_TAC);;

(* (b) the Whitehead twisting is the universal twisting of
   Gamma_(n-1) after Phi, for every cochain *)
let WHITEHEAD_TWIST_UNIVERSAL = prove
 (`!X grp m n c d a.
     valid_simplicial_set X /\ &0 <= m /\ &2 <= n /\
     (!i. &1 <= i /\ i < n ==> grp i = cyclic_tower m i) /\
     abstract_member X d a /\ &1 <= d
     ==> twist (whitehead_twisting X grp m n c) d a =
         twist (universal_twisting (cyclic_tower m (n - &1))
                  (group_simplicial_set (cyclic_tower m n))) d
           (characteristic_map X grp m n c d a)`,
  HOLE_TAC);;

(* (c) and (d): the Whitehead twisting of a cocycle is a valid twisting
   operator, trivial on 1-simplices *)
let VALID_WHITEHEAD_TWISTING = prove
 (`!X grp m n c.
     valid_simplicial_set X /\ &0 <= m /\ &2 <= n /\
     (!i. &1 <= i /\ i < n ==> grp i = cyclic_tower m i) /\
     simplicial_cocycle X m n c
     ==> valid_twisting_operator (whitehead_twisting X grp m n c) /\
         (!a. abstract_member X (&1) a
              ==> twist (whitehead_twisting X grp m n c) (&1) a =
                  simplicial_unit (grp (n - &1)) (&0))`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Lemma "Zero groups".                                                      *)
(* ------------------------------------------------------------------------- *)

(* is_zero_group of the Smith homology group says that H_n is trivial *)
let IS_ZERO_GROUP_TRIVIAL = prove
 (`!e n. valid_effective e
         ==> (is_zero_group (smith_homology_group e n) <=>
              trivial_group
                (complex_homology (complex_of (effective_complex e)) n))`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Theorem WHITEHEAD_COCYCLE.                                                *)
(* ------------------------------------------------------------------------- *)

(* (a) gamma_c is gamma_v after the maps L_n of g of l and R_n of f of r,
   on C_n(X) *)
let WHITEHEAD_COCYCLE_MAPS = prove
 (`!X l r b n E v c.
     is_space (Space X (Efhm (Hmeq l r) b)) /\
     E = effective_complex b /\
     c = (\y. evaluate_cochain (Coch E n v)
                (apply_map (reduction_f r)
                   (apply_map_generator (reduction_g l) n (Gmsm y))))
     ==> !x. x IN group_carrier (FST (complex_of (chains X)) n)
             ==> cochain_frag (gmsm_cochain c) x =
                 cochain_frag v
                   (map_frag (reduction_f r) n
                      (map_frag (reduction_g l) n x))`,
  HOLE_TAC);;

(* (b) and (c): the cocycle of the fibration is an n-cocycle of X modulo
   m that takes the value 1 on a cycle whose class has an order that
   divides m *)
let WHITEHEAD_COCYCLE = prove
 (`!X l r b n m v c.
     is_space (Space X (Efhm (Hmeq l r) b)) /\ &0 <= n /\
     ~trivial_group
        (complex_homology (complex_of (effective_complex b)) n) /\
     cohomology_class b n = m,Coch (effective_complex b) n v /\
     c = (\y. evaluate_cochain (Coch (effective_complex b) n v)
                (apply_map (reduction_f r)
                   (apply_map_generator (reduction_g l) n (Gmsm y))))
     ==> simplicial_cocycle X m n c /\
         unit_class (chains X) m n (gmsm_cochain c)`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Theorem IS_SPACE_WHITEHEAD_STAGE.                                         *)
(* ------------------------------------------------------------------------- *)

(* the fibration of a space in a degree n >= 2 with H_n not zero is a
   valid twisting operator from X to Gamma_(n-1), trivial on 1-simplices,
   with a space of K^(n-1); and the stage is a space with the twisted
   product as its simplicial set *)
let IS_SPACE_WHITEHEAD_STAGE = prove
 (`!s n.
     is_space s /\ &2 <= n /\ ~is_zero_group (space_homology s n)
     ==> valid_twisting_operator (FST (whitehead_fibration s n)) /\
         twisting_base (FST (whitehead_fibration s n)) =
         space_simplicial_set s /\
         (?m. &0 <= m /\
              twisting_group (FST (whitehead_fibration s n)) =
              cyclic_tower m (n - &1) /\
              is_space (SND (whitehead_fibration s n)) /\
              space_simplicial_set (SND (whitehead_fibration s n)) =
              group_simplicial_set (cyclic_tower m (n - &1))) /\
         (!a. abstract_member (space_simplicial_set s) (&1) a
              ==> twist (FST (whitehead_fibration s n)) (&1) a =
                  simplicial_unit
                    (twisting_group (FST (whitehead_fibration s n)))
                    (&0)) /\
         is_space (whitehead_stage s n) /\
         space_simplicial_set (whitehead_stage s n) =
         twisted_product (FST (whitehead_fibration s n))`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Definition "The climb and the tower".                                     *)
(* ------------------------------------------------------------------------- *)

(* whitehead_climbs k s j r: the climb of whitehead_climb from the stage
   s in the degree j ends with the stage r (the graph of the
   recursion) *)
let whitehead_climbs_RULES,whitehead_climbs_INDUCT,
    whitehead_climbs_CASES = new_inductive_definition
  `(!k s j. k <= j ==> whitehead_climbs k s j s) /\
   (!k s j r. j < k /\ is_zero_group (space_homology s j) /\
              whitehead_climbs k s (j + &1) r
              ==> whitehead_climbs k s j r) /\
   (!k s j r. j < k /\ ~is_zero_group (space_homology s j) /\
              whitehead_climbs k (whitehead_stage s j) j r
              ==> whitehead_climbs k s j r)`;;

(* whitehead_tower s r: r is s or is made from it by stages in degrees
   at least 2 in which the homology is not zero *)
let whitehead_tower_RULES,whitehead_tower_INDUCT,
    whitehead_tower_CASES = new_inductive_definition
  `(!s. whitehead_tower s s) /\
   (!s q j. whitehead_tower s q /\ &2 <= j /\
            ~is_zero_group (space_homology q j)
            ==> whitehead_tower s (whitehead_stage q j))`;;

(* ------------------------------------------------------------------------- *)
(* Theorem TERZO_HOMOTOPY_GROUP.                                             *)
(* ------------------------------------------------------------------------- *)

(* (a) the predicate is the graph of whitehead_climb *)
let WHITEHEAD_CLIMBS_CLIMB = prove
 (`!k s j r. whitehead_climbs k s j r ==> whitehead_climb k s j = r`,
  HOLE_TAC);;

(* (b) the spaces of the tower of a space are spaces *)
let WHITEHEAD_TOWER_SPACE = prove
 (`!s r. is_space s /\ whitehead_tower s r ==> is_space r`,
  HOLE_TAC);;

(* the tower is transitive *)
let WHITEHEAD_TOWER_TRANS = prove
 (`!s q r. whitehead_tower s q /\ whitehead_tower q r
           ==> whitehead_tower s r`,
  HOLE_TAC);;

(* (c) a climb from degree at least 2 stays in the tower *)
let WHITEHEAD_CLIMBS_TOWER = prove
 (`!k s j r. &2 <= j /\ whitehead_climbs k s j r
             ==> whitehead_tower s r`,
  HOLE_TAC);;

(* (d) if the climb from degree 2 ends, homotopy_group is the homology
   of the stage reached, a space of the tower, and so the simplicial
   homology of its simplicial set *)
let TERZO_HOMOTOPY_GROUP = prove
 (`!s k r.
     is_space s /\ &2 <= k /\ is_zero_group (space_homology s (&1)) /\
     whitehead_climbs k s (&2) r
     ==> homotopy_group s k = space_homology r k /\
         is_space r /\ whitehead_tower s r /\
         group_of (homotopy_group s k) isomorphic_group
         simplicial_homology (space_simplicial_set r) k`,
  HOLE_TAC);;
