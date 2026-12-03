(* ========================================================================= *)
(* Bicones and the composition of equivalences (blueprint, section "M4",    *)
(* subsections "Cones" (Lemma "Cone combinations", for bicones) and         *)
(* "Bicones and the composition of equivalences").                           *)
(* ========================================================================= *)

needs "proof/reductions.ml";;
needs "port/bicones.ml";;

(* ------------------------------------------------------------------------- *)
(* Lemma "Cone combinations", for bicones.                                   *)
(* ------------------------------------------------------------------------- *)

(* the membership of the generators of the bicone of B, C and D *)
let bicone_member = new_definition
  `bicone_member mb mc md n g =
     match g with
       Bcnb x -> mb n x
     | Bcnc x -> mc (n + &1) x
     | Bcnd x -> md n x
     | _ -> F`;;

(* the membership of the bicone of two reductions *)
let BICONE_MEMBER = prove
 (`!b c d f1 g1 h1 c' f2 g2 h2.
     complex_member (bicone (Rdct b c f1 g1 h1) (Rdct d c' f2 g2 h2)) =
     bicone_member (complex_member b) (complex_member c)
       (complex_member d)`,
  HOLE_TAC);;

(* bicone_combination of valid combinations is valid, with chain the sum
   of the images of the three chains *)
let BICONE_COMBINATION = prove
 (`!mb mc md n b c d.
     combination_in mb n b /\ combination_in mc (n + &1) c /\
     combination_in md n d
     ==> combination_in (bicone_member mb mc md) n
           (bicone_combination b c d) /\
         chain_of (bicone_combination b c d) =
         frag_add (frag_extend (\x. frag_of (Bcnb x)) (chain_of b))
           (frag_add (frag_extend (\x. frag_of (Bcnc x)) (chain_of c))
                     (frag_extend (\x. frag_of (Bcnd x))
                       (chain_of d)))`,
  HOLE_TAC);;

(* split_bicone_combination is the inverse of bicone_combination on
   combinations of bicone generators *)
let SPLIT_BICONE_COMBINATION = prove
 (`(!mb mc md n x.
      combination_in (bicone_member mb mc md) n x
      ==> ?b c d. split_bicone_combination x = (b,c,d) /\
                  combination_in mb n b
                    /\ combination_in mc (n + &1) c /\
                  combination_in md n d /\
                  bicone_combination b c d = x) /\
   (!mb mc md n b c d.
      combination_in mb n b /\ combination_in mc (n + &1) c /\
      combination_in md n d
      ==> split_bicone_combination (bicone_combination b c
        d) = (b,c,d))`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Theorem "Bicones".                                                        *)
(* ------------------------------------------------------------------------- *)

(* the bicone of valid reductions from B to C and from D to C is a valid
   complex *)
let VALID_BICONE = prove
 (`!r1 r2. valid_reduction r1 /\ valid_reduction r2 /\
           reduction_bottom r1 = reduction_bottom r2
           ==> valid_complex (bicone r1 r2)`,
  HOLE_TAC);;

(* the composite of valid equivalences A <<= B =>> C and C <<= D =>> E is
   a valid equivalence from A to E *)
let VALID_COMPOSE_EQUIVALENCES = prove
 (`!e1 e2. valid_equivalence e1 /\ valid_equivalence e2 /\
           equivalence_right e1 = equivalence_left e2
           ==> valid_equivalence (compose_equivalences e1 e2) /\
               equivalence_left (compose_equivalences e1 e2) =
               equivalence_left e1 /\
               equivalence_right (compose_equivalences e1 e2) =
               equivalence_right e2`,
  HOLE_TAC);;

(* a valid reduction followed by a valid effective homology of its bottom
   is a valid effective homology of its top *)
let VALID_REDUCTION_THEN_EFHM = prove
 (`!r q. valid_reduction r /\ valid_efhm q /\
         reduction_bottom r = efhm_complex q
         ==> valid_efhm (reduction_then_efhm r q) /\
             efhm_complex (reduction_then_efhm r q) = reduction_top r`,
  HOLE_TAC);;
