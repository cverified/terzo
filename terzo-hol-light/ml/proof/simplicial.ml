(* ========================================================================= *)
(* Simplicial sets and their normalized chains (blueprint: Lemma "Faces of  *)
(* degeneracies", Definition "Valid simplicial sets", Theorems "The          *)
(* normalized chain complex" and TERZO_EFFECTIVE_SPACE_HOMOLOGY).            *)
(* ========================================================================= *)

needs "proof/smith_homology.ml";;

type_invention_error := true;;
prioritize_int ();;

(* the simplicial homology of a simplicial set: the homology of its
   normalized chain complex *)
let simplicial_homology = new_definition
  `simplicial_homology X n = complex_homology (complex_of (chains X)) n`;;

(* the comment of simplicial_set, made precise: no simplices in negative
   dimension, the base point is a vertex, faces of simplices are
   simplices, and the simplicial identities d_i d_j = d_(j-1) d_i
   (i < j) *)
let valid_simplicial_set = new_recursive_definition
  simplicial_set_RECURSION
  `valid_simplicial_set (Smst m base face) <=>
     (!n x. m n x ==> &0 <= n) /\ m (&0) base /\
     (!n x i. m n x /\ &1 <= n /\ &0 <= i /\ i <= n
              ==> abstract_member (Smst m base face) (n - &1)
                    (face i n x)) /\
     (!n x i j. m n x /\ &2 <= n /\ &0 <= i /\ i < j /\ j <= n
                ==> abstract_face (Smst m base face) i (n - &1)
                      (face j n x) =
                    abstract_face (Smst m base face) (j - &1) (n - &1)
                      (face i n x))`;;

(* ------------------------------------------------------------------------- *)
(* Lemma "Faces of degeneracies".                                            *)
(* ------------------------------------------------------------------------- *)

(* (a) *)
let COMPOSE_DEGENERACIES = prove
 (`(!j k. degeneracy_length (compose_degeneracies j k) =
          degeneracy_length j + degeneracy_length k) /\
   (!k. compose_degeneracies (Dgop []) k = k)`,
  HOLE_TAC);;

(* (b) *)
let ABSTRACT_FACE_NONDEGENERATE = prove
 (`!X i n x. abstract_face X i n (Absm (Dgop []) x) = face X i n x`,
  HOLE_TAC);;

(* (c) the faces of a degenerate simplex *)
let ABSTRACT_FACE_DEGENERATE = prove
 (`!X n k y i.
     ~(k = []) /\ degeneracy_valid n (Dgop k) /\ &0 <= i /\ i <= n
     ==> abstract_face X (HD k) n (Absm (Dgop k) y) =
         Absm (Dgop (TL k)) y /\
         abstract_face X (HD k + &1) n (Absm (Dgop k) y) =
         Absm (Dgop (TL k)) y /\
         (~(i = HD k) /\ ~(i = HD k + &1)
          ==> abstract_is_degenerate (abstract_face X i n (Absm (Dgop k) y)))`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Theorem "The normalized chain complex".                                   *)
(* ------------------------------------------------------------------------- *)

(* the chain of an abstract simplex: its generator, or 0 if it is
   degenerate *)
let abstract_frag = new_recursive_definition simplex_RECURSION
  `abstract_frag (Absm d y) =
     if degeneracy_is_identity d then frag_of (Gmsm y) else frag_0`;;

(* D_n(a) = sum (-1)^i (d_i a), for n >= 1, and 0 otherwise *)
let face_sum = new_definition
  `face_sum X n a =
     if n < &1 then frag_0
     else ITLIST (\i c. frag_add
                          (frag_cmul (sign_power i)
                             (abstract_frag (abstract_face X i n a))) c)
                 (list_init (n + &1) (\i. i)) frag_0`;;

(* the differential of a generator is D_n of its simplex *)
let CHAINS_DIFFERENTIAL = prove
 (`!X n x. valid_simplicial_set X /\ simplicial_member X n x
           ==> combination_in (complex_member (chains X)) (n - &1)
                 (differential (chains X) n (Gmsm x)) /\
               chain_of (differential (chains X) n (Gmsm x)) =
               face_sum X n (Absm (Dgop []) x)`,
  HOLE_TAC);;

(* D_n vanishes on degenerate simplices *)
let FACE_SUM_DEGENERATE = prove
 (`!X n a. valid_simplicial_set X /\ &1 <= n /\ abstract_member X n a /\
           abstract_is_degenerate a
           ==> face_sum X n a = frag_0`,
  HOLE_TAC);;

let VALID_CHAINS = prove
 (`!X. valid_simplicial_set X ==> valid_complex (chains X)`,
  HOLE_TAC);;

let VALID_EFFECTIVE_CHAINS = prove
 (`!X b. valid_simplicial_set X /\
         (!k x. MEM x (b k) <=> simplicial_member X k x)
         ==> valid_effective (effective_chains X b)`,
  HOLE_TAC);;

(* Theorem TERZO_EFFECTIVE_SPACE_HOMOLOGY *)
let TERZO_EFFECTIVE_SPACE_HOMOLOGY = prove
 (`!X b n. valid_simplicial_set X /\
           (!k x. MEM x (b k) <=> simplicial_member X k x)
           ==> group_of (space_homology (effective_space X b) n)
               isomorphic_group simplicial_homology X n`,
  HOLE_TAC);;
