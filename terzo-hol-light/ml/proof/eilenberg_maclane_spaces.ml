(* ========================================================================= *)
(* Eilenberg-MacLane spaces (blueprint, section "M7", subsection            *)
(* "Eilenberg-MacLane spaces"): the tower of the K(pi, n) consists of       *)
(* spaces, and so K(Z, n) and K(Z/m, n) are spaces.                          *)
(* ========================================================================= *)

needs "proof/classifying_spaces.ml";;

(* the tower of eilenberg_maclane_tower m n is a list of n pairs (ag, s)
   of a valid abelian simplicial group Sab g and a space s with its
   simplicial set F, which is reduced, and whose top complex has no
   differential in degree 1 *)
let VALID_EILENBERG_MACLANE_TOWER = prove
 (`!m n.
     &0 <= m /\ &1 <= n
     ==> list_length (eilenberg_maclane_tower m n) = n /\
         ALL (\(ag,s). ?g. ag = Sab g /\
                           valid_abelian_simplicial_group ag /\
                           is_space s /\
                           space_simplicial_set s = group_simplicial_set g /\
                           reduced_simplicial_set (group_simplicial_set g) /\
                           degree_one_cycles (space_top s))
           (eilenberg_maclane_tower m n)`,
  HOLE_TAC);;

(* K(Z, n) (m = 0) and K(Z/m, n) are spaces *)
let IS_SPACE_EILENBERG_MACLANE_SPACE = prove
 (`!m n. &0 <= m /\ &1 <= n ==> is_space (eilenberg_maclane_space m n)`,
  HOLE_TAC);;
