(* ========================================================================= *)
(* The classifying space W-bar G of a simplicial group (blueprint, section  *)
(* "M7", subsection "The classifying space"): the lists of W-bar G, the     *)
(* normalization, W-bar G as a valid simplicial set and, for an abelian G,  *)
(* as a valid abelian simplicial group, the universal twisting and the      *)
(* cone (a; b).                                                              *)
(* ========================================================================= *)

needs "proof/nerves.ml";;

(* ------------------------------------------------------------------------- *)
(* Definition "Lists of W-bar G".                                            *)
(* ------------------------------------------------------------------------- *)

(* the set L_n: the lists [g_(n-1); ...; g_0] of n abstract simplices
   where g_i, the element at position i, is an abstract member of the
   simplicial set of G of dimension i *)
let gbar_lists = new_definition
  `gbar_lists g n l <=>
     list_length l = n /\
     ALL (\(i,a). abstract_member (group_simplicial_set g) i a)
       (list_mapi (\k a. (n - &1 - k,a)) l)`;;

(* D_i l for l in L_n: the tail for i = n, and gbar_face_list otherwise *)
let gbar_face = new_definition
  `gbar_face g i n l =
     if i = n then TL l else gbar_face_list g i (n - &1) l`;;

(* S_j l for l in L_n: e_n :: l for j = n, and s_j a :: S_j l' for
   l = a :: l' and j < n *)
let gbar_degeneracy = new_recursive_definition list_RECURSION
  `(gbar_degeneracy g j n [] =
      if j = n then [simplicial_unit g n] else []) /\
   (gbar_degeneracy g j n (CONS a l) =
      if j = n then CONS (simplicial_unit g n) (CONS a l)
      else CONS (degenerate_once j a) (gbar_degeneracy g j (n - &1) l))`;;

(* K(l): the decreasing list of the degenerate positions of l in L_n, the
   i with g_i = e_i and i in the degeneracy of g_k for every k > i *)
let gbar_positions = new_definition
  `gbar_positions g n l =
     FILTER (\i. list_nth l (n - &1 - i) = simplicial_unit g i /\
                 (!k. i < k /\ k < n
                      ==> MEM i (degeneracy_indices
                                   (absm_degeneracy
                                      (list_nth l (n - &1 - k))))))
       (list_init n (\k. n - &1 - k))`;;

(* the equations (eq:gbarface), (eq:gbardeg) and (eq:gbarpos): for an
   abstract member a of dimension n and l in L_n *)
let GBAR_LIST_CLAUSES = prove
 (`!g n a l.
     valid_simplicial_group g /\ &0 <= n /\
     abstract_member (group_simplicial_set g) n a /\ gbar_lists g n l
     ==> gbar_face g (n + &1) (n + &1) (CONS a l) = l /\
         (!i. &0 <= i /\ i < n
              ==> gbar_face g i (n + &1) (CONS a l) =
                  CONS (abstract_face (group_simplicial_set g) i n a)
                    (gbar_face g i n l)) /\
         (!b l'. l = CONS b l'
                 ==> gbar_face g n (n + &1) (CONS a l) =
                     CONS (simplicial_product g (n - &1) b
                             (abstract_face (group_simplicial_set g) n n a))
                       l') /\
         (n = &0 ==> gbar_face g (&0) (&1) [a] = []) /\
         gbar_degeneracy g (n + &1) (n + &1) (CONS a l) =
         CONS (simplicial_unit g (n + &1)) (CONS a l) /\
         (!j. &0 <= j /\ j <= n
              ==> gbar_degeneracy g j (n + &1) (CONS a l) =
                  CONS (degenerate_once j a) (gbar_degeneracy g j n l)) /\
         gbar_positions g (n + &1) (CONS a l) =
         APPEND (if a = simplicial_unit g n then [n] else [])
           (FILTER (\i. MEM i (degeneracy_indices (absm_degeneracy a)))
              (gbar_positions g n l))`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Lemma "Lists of W-bar G".                                                 *)
(* ------------------------------------------------------------------------- *)

(* (a) D_i l is in L_(n-1) and S_j l in L_(n+1) *)
let GBAR_LISTS_CLOSED = prove
 (`!g n l.
     valid_simplicial_group g /\ gbar_lists g n l
     ==> (!i. &1 <= n /\ &0 <= i /\ i <= n
              ==> gbar_lists g (n - &1) (gbar_face g i n l)) /\
         (!j. &0 <= j /\ j <= n
              ==> gbar_lists g (n + &1) (gbar_degeneracy g j n l))`,
  HOLE_TAC);;

(* (b) the identities (7) and (8) of PRESENTATION, and
   S_i S_j l = S_(j+1) S_i l for 0 <= i <= j <= n *)
let GBAR_LISTS_IDENTITIES = prove
 (`!g n l.
     valid_simplicial_group g /\ gbar_lists g n l
     ==> (!i j. &2 <= n /\ &0 <= i /\ i < j /\ j <= n
                ==> gbar_face g i (n - &1) (gbar_face g j n l) =
                    gbar_face g (j - &1) (n - &1) (gbar_face g i n l)) /\
         (!i j. &0 <= j /\ j <= n /\ &0 <= i /\ i <= n + &1
                ==> gbar_face g i (n + &1) (gbar_degeneracy g j n l) =
                    (if i < j
                     then gbar_degeneracy g (j - &1) (n - &1)
                            (gbar_face g i n l)
                     else if i = j \/ i = j + &1 then l
                     else gbar_degeneracy g j (n - &1)
                            (gbar_face g (i - &1) n l))) /\
         (!i j. &0 <= i /\ i <= j /\ j <= n
                ==> gbar_degeneracy g i (n + &1)
                      (gbar_degeneracy g j n l) =
                    gbar_degeneracy g (j + &1) (n + &1)
                      (gbar_degeneracy g i n l))`,
  HOLE_TAC);;

(* (c) K(l) is valid in dimension n, and K(S_j l) is insert_index j of
   K(l) *)
let GBAR_POSITIONS_DEGENERACY = prove
 (`!g n l.
     valid_simplicial_group g /\ gbar_lists g n l
     ==> degeneracy_valid n (Dgop (gbar_positions g n l)) /\
         (!j. &0 <= j /\ j <= n
              ==> gbar_positions g (n + &1) (gbar_degeneracy g j n l) =
                  insert_index j (gbar_positions g n l))`,
  HOLE_TAC);;

(* (d) a degenerate position k gives l = S_k D_k l *)
let GBAR_POSITIONS_SPLIT = prove
 (`!g n l k.
     valid_simplicial_group g /\ gbar_lists g n l /\
     MEM k (gbar_positions g n l)
     ==> l = gbar_degeneracy g k (n - &1) (gbar_face g k n l)`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Lemma "Normalization".                                                    *)
(* ------------------------------------------------------------------------- *)

(* (a) normalize_gbar l is Absm (Dgop K) (Gbar l0), K = K(l), where l0
   lists the g_j with j not in K, in the order of l, each without the
   indices of K below j (the largest removed first); l0 is in
   L_(n - |K|) *)
let NORMALIZE_GBAR = prove
 (`!g n l.
     valid_simplicial_group g /\ gbar_lists g n l
     ==> normalize_gbar g l =
         Absm (Dgop (gbar_positions g n l))
           (Gbar (MAP (\j. ITLIST remove_degeneracy_index
                             (REVERSE (FILTER (\k. k < j)
                                         (gbar_positions g n l)))
                             (list_nth l (n - &1 - j)))
                    (FILTER (\j. ~MEM j (gbar_positions g n l))
                       (list_init n (\k. n - &1 - k))))) /\
         gbar_lists g (n - list_length (gbar_positions g n l))
           (MAP (\j. ITLIST remove_degeneracy_index
                       (REVERSE (FILTER (\k. k < j)
                                   (gbar_positions g n l)))
                       (list_nth l (n - &1 - j)))
              (FILTER (\j. ~MEM j (gbar_positions g n l))
                 (list_init n (\k. n - &1 - k)))) /\
         (gbar_positions g n l = []
          ==> normalize_gbar g l = Absm (Dgop []) (Gbar l))`,
  HOLE_TAC);;

(* (b) the list of Absm (Dgop J) (Gbar l): at position p the unit e_p if
   p is in J, and otherwise the element of l at position p minus the
   number of the indices of J below p, degenerated by those indices; it
   is in L_n, the list of s_j a is S_j of the list of a, and the list of
   Absm (Dgop []) (Gbar l) is l *)
let GBAR_LIST_ABSM = prove
 (`!g n J l.
     valid_simplicial_group g /\ degeneracy_valid n (Dgop J) /\
     gbar_lists g (n - list_length J) l
     ==> (!p. &0 <= p /\ p < n
              ==> list_nth (gbar_list g n (Absm (Dgop J) (Gbar l)))
                    (n - &1 - p) =
                  (if MEM p J then simplicial_unit g p
                   else degenerate (Dgop (FILTER (\i. i < p) J))
                          (list_nth l
                             ((n - list_length J) - &1 -
                              (p - list_length (FILTER (\i. i < p) J)))))) /\
         gbar_lists g n (gbar_list g n (Absm (Dgop J) (Gbar l))) /\
         (!j. &0 <= j /\ j <= n
              ==> gbar_list g (n + &1)
                    (degenerate_once j (Absm (Dgop J) (Gbar l))) =
                  gbar_degeneracy g j n
                    (gbar_list g n (Absm (Dgop J) (Gbar l)))) /\
         (J = [] ==> gbar_list g n (Absm (Dgop J) (Gbar l)) = l)`,
  HOLE_TAC);;

(* (c) the list of normalize_gbar l is l *)
let GBAR_LIST_NORMALIZE = prove
 (`!g n l.
     valid_simplicial_group g /\ gbar_lists g n l
     ==> gbar_list g n (normalize_gbar g l) = l`,
  HOLE_TAC);;

(* (d) the members of W-bar G are the Gbar l with l in L_n without
   degenerate positions; normalize_gbar l is an abstract member; and an
   abstract member a has its list in L_n, with K of it the degeneracy of
   a, and is normalize_gbar of its list *)
let CLASSIFYING_MEMBERS = prove
 (`!g. valid_simplicial_group g
       ==> (!n l. simplicial_member (classifying_simplicial_set g) n
                    (Gbar l) <=>
                  gbar_lists g n l /\ gbar_positions g n l = []) /\
           (!n l. gbar_lists g n l
                  ==> abstract_member (classifying_simplicial_set g) n
                        (normalize_gbar g l)) /\
           (!n a. abstract_member (classifying_simplicial_set g) n a
                  ==> gbar_lists g n (gbar_list g n a) /\
                      gbar_positions g n (gbar_list g n a) =
                      degeneracy_indices (absm_degeneracy a) /\
                      normalize_gbar g (gbar_list g n a) = a)`,
  HOLE_TAC);;

(* (e) normalize_gbar (S_j l) = s_j (normalize_gbar l) *)
let NORMALIZE_GBAR_DEGENERACY = prove
 (`!g n l j.
     valid_simplicial_group g /\ gbar_lists g n l /\ &0 <= j /\ j <= n
     ==> normalize_gbar g (gbar_degeneracy g j n l) =
         degenerate_once j (normalize_gbar g l)`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Theorem "VALID_CLASSIFYING_SET".                                          *)
(* ------------------------------------------------------------------------- *)

(* W-bar G is a valid simplicial set, it is reduced, its faces are those
   of the lists, and it has no members of dimension 1 if G is reduced *)
let VALID_CLASSIFYING_SET = prove
 (`!g. valid_simplicial_group g
       ==> valid_simplicial_set (classifying_simplicial_set g) /\
           reduced_simplicial_set (classifying_simplicial_set g) /\
           (!n l i. gbar_lists g n l /\ &1 <= n /\ &0 <= i /\ i <= n
                    ==> abstract_face (classifying_simplicial_set g) i n
                          (normalize_gbar g l) =
                        normalize_gbar g (gbar_face g i n l)) /\
           (reduced_simplicial_set (group_simplicial_set g)
            ==> !x. ~simplicial_member (classifying_simplicial_set g)
                       (&1) x)`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Theorem "VALID_CLASSIFYING_GROUP".                                        *)
(* ------------------------------------------------------------------------- *)

(* for an abelian G, W-bar G is a valid abelian simplicial group *)
let VALID_CLASSIFYING_GROUP = prove
 (`!g. valid_abelian_simplicial_group (Sab g)
       ==> valid_abelian_simplicial_group (classifying_group (Sab g)) /\
           group_simplicial_set
             (abelian_group_of (classifying_group (Sab g))) =
           classifying_simplicial_set g`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Theorem "The universal twisting".                                         *)
(* ------------------------------------------------------------------------- *)

(* the universal twisting is valid, the twisting of an abstract simplex
   is the head of its list, and it is trivial on 1-simplices if G is
   reduced *)
let UNIVERSAL_TWISTING = prove
 (`!g. valid_simplicial_group g
       ==> valid_twisting_operator
             (universal_twisting g (classifying_simplicial_set g)) /\
           (!n l. gbar_lists g n l /\ &1 <= n
                  ==> twist (universal_twisting g
                               (classifying_simplicial_set g)) n
                        (normalize_gbar g l) = HD l) /\
           (reduced_simplicial_set (group_simplicial_set g)
            ==> !a. abstract_member (classifying_simplicial_set g) (&1) a
                    ==> twist (universal_twisting g
                                 (classifying_simplicial_set g)) (&1) a =
                        simplicial_unit g (&0))`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Lemma "The cone".                                                         *)
(* ------------------------------------------------------------------------- *)

(* (a; b): the cone on the abstract simplex b of W-bar G with the new
   element a, normalize_gbar of a :: (the list of b) *)
let gbar_cone = new_definition
  `gbar_cone g n a b = normalize_gbar g (CONS a (gbar_list g n b))`;;

(* the cone is an abstract member of dimension n + 1, and (a) its faces
   and twisting, (b) its degeneracies and the cone with the unit, (c) it
   is non-degenerate when a is not the unit and a and b have no
   degeneracy index in common *)
let GBAR_CONE = prove
 (`!g n a b.
     valid_simplicial_group g /\ &0 <= n /\
     abstract_member (group_simplicial_set g) n a /\
     abstract_member (classifying_simplicial_set g) n b
     ==> abstract_member (classifying_simplicial_set g) (n + &1)
           (gbar_cone g n a b) /\
         abstract_face (classifying_simplicial_set g) (n + &1) (n + &1)
           (gbar_cone g n a b) = b /\
         twist (universal_twisting g (classifying_simplicial_set g))
           (n + &1) (gbar_cone g n a b) = a /\
         (!i. &0 <= i /\ i < n
              ==> abstract_face (classifying_simplicial_set g) i (n + &1)
                    (gbar_cone g n a b) =
                  gbar_cone g (n - &1)
                    (abstract_face (group_simplicial_set g) i n a)
                    (abstract_face (classifying_simplicial_set g) i n b)) /\
         (&1 <= n
          ==> abstract_face (classifying_simplicial_set g) n (n + &1)
                (gbar_cone g n a b) =
              gbar_cone g (n - &1)
                (simplicial_product g (n - &1)
                   (twist (universal_twisting g
                             (classifying_simplicial_set g)) n b)
                   (abstract_face (group_simplicial_set g) n n a))
                (abstract_face (classifying_simplicial_set g) n n b)) /\
         gbar_cone g n (simplicial_unit g n) b = degenerate_once n b /\
         (!j. &0 <= j /\ j <= n
              ==> degenerate_once j (gbar_cone g n a b) =
                  gbar_cone g (n + &1) (degenerate_once j a)
                    (degenerate_once j b)) /\
         (~(a = simplicial_unit g n) /\
          (!i. ~(MEM i (degeneracy_indices (absm_degeneracy a)) /\
                 MEM i (degeneracy_indices (absm_degeneracy b))))
          ==> gbar_cone g n a b =
              Absm (Dgop []) (Gbar (CONS a (gbar_list g n b))))`,
  HOLE_TAC);;
