(* ========================================================================= *)
(* The homology of an effective complex (blueprint: Definition "The group   *)
(* of an abelian_group", Lemmas "Positions in a basis", "The matrix of a    *)
(* differential", Theorem TERZO_COMPLEX_HOMOLOGY).                           *)
(* ========================================================================= *)

needs "proof/invariant.ml";;

type_invention_error := true;;
prioritize_int ();;

(* the group Z^r + Z/t1 + ... + Z/tk of Ab r [t1; ...; tk] *)
let group_of = new_recursive_definition abelian_group_RECURSION
  `group_of (Ab r ts) =
     product_group {i | i < num_of_int r + LENGTH ts}
       (\i. integer_mod_group
              (if i < num_of_int r then (0:num)
               else num_of_int (EL (i - num_of_int r) ts)))`;;

(* a value in normal form: r >= 0 and 1 < t1 | t2 | ... *)
let normal_abelian_group = new_recursive_definition
  abelian_group_RECURSION
  `normal_abelian_group (Ab r ts) <=> &0 <= r /\ divisor_chain ts`;;

(* the position of a generator in a list (the length if it does not
   occur) *)
let generator_position = new_recursive_definition list_RECURSION
  `(generator_position (g:generator) [] = &0) /\
   (generator_position g (CONS h bs) =
      if h = g then &0 else generator_position g bs + &1)`;;

(* the group of a normal value: Z^r times the cyclic factors *)
let GROUP_OF_PROD = prove
 (`!r ts. &0 <= r
          ==> group_of (Ab r ts) isomorphic_group
              prod_group (free_power (num_of_int r)) (cyclic_product ts)`,
  HOLE_TAC);;

(* Lemma "Positions in a basis" *)
let GENERATOR_POSITIONS = prove
 (`!bs. strictly_increasing bs
        ==> group_isomorphism
              (free_abelian_group (set_of_list bs),
               free_abelian_group {j | &0 <= j /\ j < list_length bs})
              (frag_extend (\g. frag_of (generator_position g bs)))`,
  HOLE_TAC);;

let TERMS_ROW = prove
 (`!bs l. strictly_increasing bs /\ valid_terms l /\
          ALL (\t. MEM (SND t) bs) l
          ==> valid_row (terms_row l bs (&0)) /\
              row_frag (terms_row l bs (&0)) =
              frag_extend (\g. frag_of (generator_position g bs))
                (terms_chain l)`,
  HOLE_TAC);;

(* Lemma "The matrix of a differential" *)
let DIFFERENTIAL_MATRIX = prove
 (`!c b n.
     valid_effective (Eff c b)
     ==> rows_over {j | &0 <= j /\ j < list_length (b (n - &1))}
           (matrix_rows (differential_matrix (Eff c b) n)) /\
         row_space (matrix_rows (differential_matrix (Eff c b) n)) =
         IMAGE (frag_extend (\g. frag_of (generator_position g
                                            (b (n - &1)))))
           (group_image (FST (complex_of c) n,FST (complex_of c) (n - &1))
              (SND (complex_of c) n))`,
  HOLE_TAC);;

(* Theorem TERZO_COMPLEX_HOMOLOGY: the group computed by the Smith normal
   form is the homology of the complex *)
let TERZO_COMPLEX_HOMOLOGY = prove
 (`!e n. valid_effective e
         ==> normal_abelian_group (smith_homology_group e n) /\
             group_of (smith_homology_group e n) isomorphic_group
             complex_homology (complex_of (effective_complex e)) n`,
  HOLE_TAC);;
