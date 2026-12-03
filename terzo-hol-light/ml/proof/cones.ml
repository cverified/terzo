(* ========================================================================= *)
(* Cones (blueprint, section "M4", subsection "Cones").                     *)
(* ========================================================================= *)

needs "proof/reductions.ml";;
needs "port/cones.ml";;

(* ------------------------------------------------------------------------- *)
(* Lemma "Cone combinations".                                                *)
(* ------------------------------------------------------------------------- *)

(* the membership of the generators of the cone of a map from m1 to m0 *)
let cone_member = new_definition
  `cone_member m0 m1 n g =
     match g with
       Con0 x -> m0 n x
     | Con1 x -> m1 (n - &1) x
     | _ -> F`;;

(* the membership of the cone of phi *)
let CONE_MEMBER = prove
 (`!phi. complex_member (cone phi) =
         cone_member (complex_member (map_target phi))
           (complex_member (map_source phi))`,
  HOLE_TAC);;

(* cone_combination of valid combinations is valid, with chain
   iota_0 (chain_of b) + iota_1 (chain_of a) *)
let CONE_COMBINATION = prove
 (`!m0 m1 n b a.
     combination_in m0 n b /\ combination_in m1 (n - &1) a
     ==> combination_in (cone_member m0 m1) n (cone_combination b a) /\
         chain_of (cone_combination b a) =
         frag_add (frag_extend (\x. frag_of (Con0 x)) (chain_of b))
                  (frag_extend (\x. frag_of (Con1 x)) (chain_of a))`,
  HOLE_TAC);;

(* split_cone_combination is the inverse of cone_combination on
   combinations of cone generators *)
let SPLIT_CONE_COMBINATION = prove
 (`(!m0 m1 n x.
      combination_in (cone_member m0 m1) n x
      ==> combination_in m0 n (FST (split_cone_combination x)) /\
          combination_in m1 (n - &1) (SND (split_cone_combination x)) /\
          cone_combination (FST (split_cone_combination x))
            (SND (split_cone_combination x)) = x) /\
   (!m0 m1 n b a.
      combination_in m0 n b /\ combination_in m1 (n - &1) a
      ==> split_cone_combination (cone_combination b a) = (b,a))`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Theorem "Cones".                                                          *)
(* ------------------------------------------------------------------------- *)

(* the cone of a valid chain map between valid complexes is valid *)
let VALID_CONE = prove
 (`!phi. valid_chain_map phi /\ valid_complex (map_source phi) /\
         valid_complex (map_target phi)
         ==> valid_complex (cone phi)`,
  HOLE_TAC);;

(* the effective cone of a valid chain map between valid effective
   complexes is valid *)
let VALID_EFFECTIVE_CONE = prove
 (`!phi ea eb.
     valid_chain_map phi /\ valid_effective ea /\ valid_effective eb /\
     effective_complex ea = map_source phi /\
     effective_complex eb = map_target phi
     ==> valid_effective (effective_cone phi ea eb) /\
         effective_complex (effective_cone phi ea eb) = cone phi`,
  HOLE_TAC);;

(* the effective homology of the cone of a valid chain map, from valid
   effective homologies of its source and target, is valid *)
let VALID_CONE_EFHM = prove
 (`!phi efhm_a efhm_b.
     valid_chain_map phi /\ valid_complex (map_source phi) /\
     valid_complex (map_target phi) /\
     valid_efhm efhm_a /\ valid_efhm efhm_b /\
     efhm_complex efhm_a = map_source phi /\
     efhm_complex efhm_b = map_target phi
     ==> valid_efhm (cone_efhm (cone phi) phi efhm_a efhm_b) /\
         efhm_complex (cone_efhm (cone phi) phi efhm_a
           efhm_b) = cone phi`,
  HOLE_TAC);;
