(* ========================================================================= *)
(* The nerve of a cyclic group (blueprint, section "M7", subsection "The    *)
(* nerve of a cyclic group"): the lists of the nerve, the nerve as a valid  *)
(* abelian simplicial group, reduced simplicial sets, the reduction of      *)
(* C(K(Z, 1)) to the chains of the circle, and the space of the nerve.      *)
(* ========================================================================= *)

needs "proof/presentations.ml";;

(* ------------------------------------------------------------------------- *)
(* Definition "Lists of the nerve".                                          *)
(* ------------------------------------------------------------------------- *)

(* the set L_n of the nerve of the cyclic group Z/m (Z for m = 0): the
   lists of n elements of the group, the integers of [0, m) for m > 0 *)
let cyclic_lists = new_definition
  `cyclic_lists m n l <=>
     list_length l = n /\
     ALL (\a. m = &0 \/ (&0 <= a /\ a < m)) l`;;

(* S_j l: the list l with a 0 inserted at position j *)
let nerve_degeneracy = new_recursive_definition list_RECURSION
  `(nerve_degeneracy j [] = [&0]) /\
   (nerve_degeneracy j (CONS a l) =
      if j = &0 then CONS (&0) (CONS a l)
      else CONS a (nerve_degeneracy (j - &1) l))`;;

(* D_i l for l in L_n: the tail for i = 0, l without its last element
   for i = n, and otherwise the elements at the positions i - 1 and i
   replaced by their sum in the group *)
let nerve_face = new_definition
  `nerve_face m i n l =
     if i = &0 then TL l
     else if i = n then list_filteri (\j y. j < n - &1) l
     else nerve_merge m i (&0) l`;;

(* ------------------------------------------------------------------------- *)
(* Lemma "Lists of the nerve".                                               *)
(* ------------------------------------------------------------------------- *)

(* (a) nerve_simplex (whose degeneracy lists the positions of the zeros,
   decreasing, and whose simplex lists the other elements) and
   nerve_list are inverse bijections between L_n and the abstract members
   of dimension n *)
let NERVE_LISTS_SIMPLICES = prove
 (`!m. &0 <= m
       ==> (!n l. cyclic_lists m n l
                  ==> abstract_member
                        (group_simplicial_set
                           (abelian_group_of (nerve_group m))) n
                        (nerve_simplex l) /\
                      nerve_list n (nerve_simplex l) = l) /\
           (!n a. abstract_member
                    (group_simplicial_set
                       (abelian_group_of (nerve_group m))) n a
                  ==> cyclic_lists m n (nerve_list n a) /\
                      nerve_simplex (nerve_list n a) = a)`,
  HOLE_TAC);;

(* (b) nerve_simplex (S_j l) = s_j (nerve_simplex l), and a zero at
   position k gives l = S_k D_k l *)
let NERVE_LISTS_DEGENERACIES = prove
 (`!m n l.
     &0 <= m /\ cyclic_lists m n l
     ==> (!j. &0 <= j /\ j <= n
              ==> nerve_simplex (nerve_degeneracy j l) =
                  degenerate_once j (nerve_simplex l)) /\
         (!k. &0 <= k /\ k < n /\ list_nth l k = &0
              ==> l = nerve_degeneracy k (nerve_face m k n l))`,
  HOLE_TAC);;

(* (c) D_i l is in L_(n-1), S_j l in L_(n+1), and the identities (7)
   and (8) of PRESENTATION hold *)
let NERVE_LISTS_FACES = prove
 (`!m n l.
     &0 <= m /\ cyclic_lists m n l
     ==> (!i. &1 <= n /\ &0 <= i /\ i <= n
              ==> cyclic_lists m (n - &1) (nerve_face m i n l)) /\
         (!j. &0 <= j /\ j <= n
              ==> cyclic_lists m (n + &1) (nerve_degeneracy j l)) /\
         (!i j. &2 <= n /\ &0 <= i /\ i < j /\ j <= n
                ==> nerve_face m i (n - &1) (nerve_face m j n l) =
                    nerve_face m (j - &1) (n - &1) (nerve_face m i n l))
         /\
         (!i j. &0 <= j /\ j <= n /\ &0 <= i /\ i <= n + &1
                ==> nerve_face m i (n + &1) (nerve_degeneracy j l) =
                    (if i < j
                     then nerve_degeneracy (j - &1) (nerve_face m i n l)
                     else if i = j \/ i = j + &1 then l
                     else nerve_degeneracy j
                            (nerve_face m (i - &1) n l)))`,
  HOLE_TAC);;

(* (d) with the sum and the inverse element by element, L_n is an
   abelian group whose unit is the list of n zeros, and D_i and S_j are
   homomorphisms *)
let NERVE_LISTS_GROUPS = prove
 (`!m n l l' l''.
     &0 <= m /\ cyclic_lists m n l /\ cyclic_lists m n l' /\
     cyclic_lists m n l''
     ==> cyclic_lists m n
           (MAP2 (\u v. reduce_modulo m (add_int u v)) l l') /\
         cyclic_lists m n (MAP (\u. reduce_modulo m (negate_int u)) l) /\
         MAP2 (\u v. reduce_modulo m (add_int u v))
           (MAP2 (\u v. reduce_modulo m (add_int u v)) l l') l'' =
         MAP2 (\u v. reduce_modulo m (add_int u v)) l
           (MAP2 (\u v. reduce_modulo m (add_int u v)) l' l'') /\
         MAP2 (\u v. reduce_modulo m (add_int u v))
           (list_init n (\k. &0)) l = l /\
         MAP2 (\u v. reduce_modulo m (add_int u v))
           (MAP (\u. reduce_modulo m (negate_int u)) l) l =
         list_init n (\k. &0) /\
         MAP2 (\u v. reduce_modulo m (add_int u v)) l l' =
         MAP2 (\u v. reduce_modulo m (add_int u v)) l' l /\
         (!i. &1 <= n /\ &0 <= i /\ i <= n
              ==> nerve_face m i n
                    (MAP2 (\u v. reduce_modulo m (add_int u v)) l l') =
                  MAP2 (\u v. reduce_modulo m (add_int u v))
                    (nerve_face m i n l) (nerve_face m i n l')) /\
         (!j. &0 <= j /\ j <= n
              ==> nerve_degeneracy j
                    (MAP2 (\u v. reduce_modulo m (add_int u v)) l l') =
                  MAP2 (\u v. reduce_modulo m (add_int u v))
                    (nerve_degeneracy j l) (nerve_degeneracy j l'))`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Theorem "VALID_NERVE_GROUP".                                              *)
(* ------------------------------------------------------------------------- *)

(* the simplicial sets with one vertex, the base point *)
let reduced_simplicial_set = new_definition
  `reduced_simplicial_set X <=>
     !x. simplicial_member X (&0) x ==> x = base_point X`;;

(* the nerve of Z/m (Z for m = 0) is a valid abelian simplicial group,
   its simplicial set is reduced, and the faces of nerve_simplex l are
   those of the lists *)
let VALID_NERVE_GROUP = prove
 (`!m. &0 <= m
       ==> valid_abelian_simplicial_group (nerve_group m) /\
           reduced_simplicial_set
             (group_simplicial_set (abelian_group_of (nerve_group m))) /\
           (!n l i. cyclic_lists m n l /\ &1 <= n /\ &0 <= i /\ i <= n
                    ==> abstract_face
                          (group_simplicial_set
                             (abelian_group_of (nerve_group m))) i n
                          (nerve_simplex l) =
                        nerve_simplex (nerve_face m i n l))`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Lemma "Reduced simplicial sets".                                          *)
(* ------------------------------------------------------------------------- *)

(* the complexes whose differential vanishes in degree 1 *)
let degree_one_cycles = new_definition
  `degree_one_cycles c <=>
     !x. complex_member c (&1) x
         ==> chain_of (differential c (&1) x) = frag_0`;;

(* in a valid reduced simplicial set the only abstract member of
   dimension 0 is the base point, the only generator of degree 0 of the
   chains is the base point, and the differential of the chains vanishes
   in degree 1 *)
let REDUCED_SIMPLICIAL_SET = prove
 (`!X. valid_simplicial_set X /\ reduced_simplicial_set X
       ==> (!a. abstract_member X (&0) a <=>
                a = Absm (Dgop []) (base_point X)) /\
           (!x. complex_member (chains X) (&0) x <=>
                x = Gmsm (base_point X)) /\
           degree_one_cycles (chains X)`,
  HOLE_TAC);;

(* (eq:nerved) for m = 0 and every list l of length n >= 1, also one with
   zeros, d [l] = sum_i (-1)^i [D_i l] in the chains of K(Z, 1) *)
let NERVE_DIFFERENTIAL = prove
 (`!n l.
     &1 <= n /\ list_length l = n
     ==> SND (complex_of
               (chains (group_simplicial_set
                  (abelian_group_of (nerve_group (&0)))))) n
           (abstract_frag (nerve_simplex l)) =
         ITLIST (\i c. frag_add
                         (frag_cmul (sign_power i)
                            (abstract_frag
                               (nerve_simplex (nerve_face (&0) i n l))))
                         c)
           (list_init (n + &1) (\i. i)) frag_0`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Theorem "The circle".                                                     *)
(* ------------------------------------------------------------------------- *)

(* the reduction of C(K(Z, 1)) to the chains of the circle is valid *)
let VALID_CIRCLE_REDUCTION = prove
 (`valid_reduction
     (circle_reduction
        (chains (group_simplicial_set (abelian_group_of (nerve_group (&0)))))
        (space_chains (sphere (&1))))`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Theorem "The space of the nerve".                                         *)
(* ------------------------------------------------------------------------- *)

(* the top complex of the equivalence of a space *)
let space_top = new_definition
  `space_top s = equivalence_top (efhm_equivalence (space_efhm s))`;;

(* nerve_space m is the nerve with a space s whose simplicial set is the
   nerve, which is reduced, and whose top complex has no differential in
   degree 1 *)
let NERVE_SPACE = prove
 (`!m. &0 <= m
       ==> FST (nerve_space m) = nerve_group m /\
           is_space (SND (nerve_space m)) /\
           space_simplicial_set (SND (nerve_space m)) =
           group_simplicial_set (abelian_group_of (nerve_group m)) /\
           reduced_simplicial_set
             (group_simplicial_set (abelian_group_of (nerve_group m))) /\
           degree_one_cycles (space_top (SND (nerve_space m)))`,
  HOLE_TAC);;
