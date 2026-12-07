(* ========================================================================= *)
(* Simplicial sets presented by lists (blueprint, section "M7", subsection  *)
(* "Simplicial sets presented by lists"): the faces of a degeneracy, more   *)
(* simplicial identities, and the lemmas that a simplicial set or group     *)
(* that is presented by lists with the classical faces and degeneracies is  *)
(* valid.                                                                    *)
(* ========================================================================= *)

needs "port/eilenberg_maclane_spaces.ml";;
needs "proof/twisted_products.ml";;

(* ------------------------------------------------------------------------- *)
(* Lemma "Faces of a degeneracy".                                            *)
(* ------------------------------------------------------------------------- *)

(* in a simplicial set in which every face of a member is an abstract
   member, d_i s_j a is s_(j-1) d_i a for i < j, a for i = j and
   i = j + 1, and s_j d_(i-1) a for i > j + 1 *)
let FACES_OF_DEGENERACY = prove
 (`!X n a i j.
     (!n x i. simplicial_member X n x /\ &1 <= n /\ &0 <= i /\ i <= n
              ==> abstract_member X (n - &1) (face X i n x)) /\
     abstract_member X n a /\ &0 <= j /\ j <= n /\
     &0 <= i /\ i <= n + &1
     ==> abstract_face X i (n + &1) (degenerate_once j a) =
         (if i < j then degenerate_once (j - &1) (abstract_face X i n a)
          else if i = j \/ i = j + &1 then a
          else degenerate_once j (abstract_face X (i - &1) n a))`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Lemma "More simplicial identities".                                       *)
(* ------------------------------------------------------------------------- *)

(* (a) s_i s_j a = s_(j+1) s_i a for 0 <= i <= j <= n *)
let DEGENERACIES_COMMUTE = prove
 (`!X n a i j.
     valid_simplicial_set X /\ abstract_member X n a /\
     &0 <= i /\ i <= j /\ j <= n
     ==> degenerate_once i (degenerate_once j a) =
         degenerate_once (j + &1) (degenerate_once i a)`,
  HOLE_TAC);;

(* (b) if j is an index of the degeneracy of a, then a = s_j d_j a, and
   d_j a is a without the index j *)
let FACE_OF_DEGENERACY_INDEX = prove
 (`!X n a j.
     valid_simplicial_set X /\ abstract_member X n a /\
     MEM j (degeneracy_indices (absm_degeneracy a))
     ==> a = degenerate_once j (abstract_face X j n a) /\
         abstract_face X j n a = remove_degeneracy_index j a`,
  HOLE_TAC);;

(* (c) s_j is injective on the abstract members of dimension n *)
let DEGENERATE_ONCE_INJECTIVE = prove
 (`!X n a b j.
     valid_simplicial_set X /\ abstract_member X n a /\
     abstract_member X n b /\ &0 <= j /\ j <= n /\
     degenerate_once j a = degenerate_once j b
     ==> a = b`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Lemma "Presentations".                                                    *)
(* ------------------------------------------------------------------------- *)

(* a simplicial set Smst mem base fc whose members have dimension at
   least 0 and whose base point is a vertex, presented by sets L n of
   lists with faces D i n, degeneracies S j n and the abstract simplex
   N l of a list, with the conditions (1) to (8) of the blueprint, is
   valid, and its abstract faces are those of the lists *)
let PRESENTATION = prove
 (`!mem base fc (L:int->A->bool) D S N.
     (!n x. mem n x ==> &0 <= n) /\ mem (&0) base /\
     (!n l. L n l ==> abstract_member (Smst mem base fc) n (N l)) /\
     (!n l i. L n l /\ &1 <= n /\ &0 <= i /\ i <= n
              ==> L (n - &1) (D i n l)) /\
     (!n x. mem n x ==> ?l. L n l /\ N l = Absm (Dgop []) x) /\
     (!n l x i. L n l /\ N l = Absm (Dgop []) x /\
                &1 <= n /\ &0 <= i /\ i <= n
                ==> fc i n x = N (D i n l)) /\
     (!n l k. L n l /\ MEM k (degeneracy_indices (absm_degeneracy (N l)))
              ==> l = S k (n - &1) (D k n l)) /\
     (!n l j. L n l /\ &0 <= j /\ j <= n
              ==> N (S j n l) = degenerate_once j (N l)) /\
     (!n l i j. L n l /\ &2 <= n /\ &0 <= i /\ i < j /\ j <= n
                ==> D i (n - &1) (D j n l) =
                    D (j - &1) (n - &1) (D i n l)) /\
     (!n l i j. L n l /\ &0 <= j /\ j <= n /\ &0 <= i /\ i <= n + &1
                ==> D i (n + &1) (S j n l) =
                    (if i < j then S (j - &1) (n - &1) (D i n l)
                     else if i = j \/ i = j + &1 then l
                     else S j (n - &1) (D (i - &1) n l)))
     ==> valid_simplicial_set (Smst mem base fc) /\
         (!n l i. L n l /\ &1 <= n /\ &0 <= i /\ i <= n
                  ==> abstract_face (Smst mem base fc) i n (N l) =
                      N (D i n l))`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Lemma "Groups presented by lists".                                        *)
(* ------------------------------------------------------------------------- *)

(* in the situation of PRESENTATION, with S j n l in L (n + 1), a map U
   n inverse to N, and groups L n (product prod n, inverse inv n, unit U
   n of the degenerate base point) of which the faces and degeneracies
   are homomorphisms, the simplicial group with the products and
   inverses of the lists is valid, and abelian if the products are
   commutative *)
let PRESENTATION_GROUP = prove
 (`!mem base fc (L:int->A->bool) D S N U prod inv.
     (!n x. mem n x ==> &0 <= n) /\ mem (&0) base /\
     (!n l. L n l ==> abstract_member (Smst mem base fc) n (N l)) /\
     (!n l i. L n l /\ &1 <= n /\ &0 <= i /\ i <= n
              ==> L (n - &1) (D i n l)) /\
     (!n x. mem n x ==> ?l. L n l /\ N l = Absm (Dgop []) x) /\
     (!n l x i. L n l /\ N l = Absm (Dgop []) x /\
                &1 <= n /\ &0 <= i /\ i <= n
                ==> fc i n x = N (D i n l)) /\
     (!n l k. L n l /\ MEM k (degeneracy_indices (absm_degeneracy (N l)))
              ==> l = S k (n - &1) (D k n l)) /\
     (!n l j. L n l /\ &0 <= j /\ j <= n
              ==> N (S j n l) = degenerate_once j (N l)) /\
     (!n l i j. L n l /\ &2 <= n /\ &0 <= i /\ i < j /\ j <= n
                ==> D i (n - &1) (D j n l) =
                    D (j - &1) (n - &1) (D i n l)) /\
     (!n l i j. L n l /\ &0 <= j /\ j <= n /\ &0 <= i /\ i <= n + &1
                ==> D i (n + &1) (S j n l) =
                    (if i < j then S (j - &1) (n - &1) (D i n l)
                     else if i = j \/ i = j + &1 then l
                     else S j (n - &1) (D (i - &1) n l))) /\
     (!n l j. L n l /\ &0 <= j /\ j <= n ==> L (n + &1) (S j n l)) /\
     (!n l. L n l ==> U n (N l) = l) /\
     (!n a. abstract_member (Smst mem base fc) n a
            ==> L n (U n a) /\ N (U n a) = a) /\
     (!n l l'. L n l /\ L n l' ==> L n (prod n l l')) /\
     (!n l. L n l ==> L n (inv n l)) /\
     (!n l l' l''. L n l /\ L n l' /\ L n l''
                   ==> prod n (prod n l l') l'' =
                       prod n l (prod n l' l'')) /\
     (!n l. L n l
            ==> prod n (U n (degenerate_base_point (Smst mem base fc) n))
                  l = l /\
                prod n (inv n l) l =
                U n (degenerate_base_point (Smst mem base fc) n)) /\
     (!n l l' i. L n l /\ L n l' /\ &1 <= n /\ &0 <= i /\ i <= n
                 ==> D i n (prod n l l') =
                     prod (n - &1) (D i n l) (D i n l')) /\
     (!n l l' j. L n l /\ L n l' /\ &0 <= j /\ j <= n
                 ==> S j n (prod n l l') =
                     prod (n + &1) (S j n l) (S j n l'))
     ==> valid_simplicial_group
           (Smgr (Smst mem base fc) (\n a b. N (prod n (U n a) (U n b)))
              (\n a. N (inv n (U n a)))) /\
         ((!n l l'. L n l /\ L n l' ==> prod n l l' = prod n l' l)
          ==> valid_abelian_simplicial_group
                (Sab (Smgr (Smst mem base fc)
                        (\n a b. N (prod n (U n a) (U n b)))
                        (\n a. N (inv n (U n a))))))`,
  HOLE_TAC);;
