(* ========================================================================= *)
(* Cohomology classes (blueprint, section "M9", subsections "Cochains and   *)
(* dot products" to "The cohomology class"): the kernel of an integer      *)
(* matrix with dual coordinates, the diagonalization that keeps its column  *)
(* operations, and the cocycle of a cyclic direct summand of H_n.           *)
(* ========================================================================= *)

needs "proof/smith_homology.ml";;
needs "port/cohomology.ml";;

(* ------------------------------------------------------------------------- *)
(* Definition "Cochains".                                                    *)
(* ------------------------------------------------------------------------- *)

(* gamma_v, the linear extension of v : A -> int to chains, read off as the
   coefficient of the one generator of the free abelian group on :1 *)
let cochain_frag = new_definition
  `cochain_frag (v:A->int) x =
     dest_frag (frag_extend (\g. frag_cmul (v g) (frag_of one)) x) one`;;

(* the dot product x . y = sum_j x_j y_j of two vectors: gamma of x for
   the function j -> y_j *)
let frag_dot = new_definition
  `frag_dot (x:int frag) (y:int frag) = cochain_frag (\j. dest_frag y j) x`;;

(* the homomorphism e_i -> the vector of the row i of rows *)
let rows_map = new_definition
  `rows_map rows = frag_extend (\i. row_frag (list_nth rows i))`;;

(* the map x -> sum_(0 <= j < k) (x . t j) e_j of the columns t j *)
let column_transform = new_definition
  `column_transform k t x =
     group_sum (free_abelian_group (:int)) {j | &0 <= j /\ j < k}
       (\j. frag_cmul (frag_dot x (row_frag (t j))) (frag_of j))`;;

(* v is a cocycle with coefficients in Z/m: gamma_v d = 0 modulo m on
   the generators of C_(n+1) *)
let cocycle_modulo = new_definition
  `cocycle_modulo c m n v <=>
     !g. complex_member c (n + &1) g
         ==> (cochain_frag v (chain_of (differential c (n + &1) g)) == &0)
             (mod m)`;;

(* v takes the value 1 modulo m on a cycle z with m z a boundary *)
let unit_class = new_definition
  `unit_class c m n v <=>
     ?z. z IN group_kernel (FST (complex_of c) n,
                            FST (complex_of c) (n - &1))
                (SND (complex_of c) n) /\
         (cochain_frag v z == &1) (mod m) /\
         frag_cmul m z IN group_image (FST (complex_of c) (n + &1),
                                       FST (complex_of c) n)
                            (SND (complex_of c) (n + &1))`;;

(* ------------------------------------------------------------------------- *)
(* Lemma "Evaluation".                                                       *)
(* ------------------------------------------------------------------------- *)

(* (a) evaluate_cochain is gamma_v of the chain *)
let EVALUATE_COCHAIN = prove
 (`!c n v l.
     evaluate_cochain (Coch c n v) (Cmbn n l) =
     cochain_frag v (chain_of (Cmbn n l))`,
  HOLE_TAC);;

(* (b) dot_product is the dot product of the vectors; unit_vector i is
   e_i *)
let DOT_PRODUCT = prove
 (`(!a b. valid_row a /\ valid_row b
          ==> dot_product a b = frag_dot (row_frag a) (row_frag b)) /\
   (!i. valid_row (unit_vector i) /\
        row_frag (unit_vector i) = frag_of i)`,
  HOLE_TAC);;

(* (c) basis_position finds the position of an element of a strictly
   increasing list *)
let BASIS_POSITION = prove
 (`!bs g. strictly_increasing bs
          ==> (!i. &0 <= i /\ i < list_length bs /\ list_nth bs i = g
                   ==> basis_position bs g = SOME i) /\
              (~MEM g bs ==> basis_position bs g = NONE)`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Lemma "kernel_with_coordinates".                                          *)
(* ------------------------------------------------------------------------- *)

(* the z of the kernel with coordinates are a basis of the kernel of
   x -> x A, and the w give the coordinates with respect to it *)
let KERNEL_WITH_COORDINATES = prove
 (`!rows kernel P k.
     ALL valid_row rows /\
     kernel = kernel_with_coordinates rows /\
     P = {i | &0 <= i /\ i < list_length rows} /\
     k = list_length kernel
     ==> rows_over P (MAP FST kernel) /\
         rows_over P (MAP SND kernel) /\
         (!a. &0 <= a /\ a < k
              ==> rows_map rows (row_frag (FST (list_nth kernel a))) =
                  frag_0) /\
         (!a b. &0 <= a /\ a < k /\ &0 <= b /\ b < k
                ==> frag_dot (row_frag (SND (list_nth kernel a)))
                      (row_frag (FST (list_nth kernel b))) =
                    if a = b then &1 else &0) /\
         (!x. x IN group_carrier (free_abelian_group P) /\
              rows_map rows x = frag_0
              ==> x = rows_map (MAP FST kernel)
                        (column_transform k
                           (\a. SND (list_nth kernel a)) x))`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Lemma "diagonalize_with_columns".                                         *)
(* ------------------------------------------------------------------------- *)

(* the column transformation is an automorphism that maps the row space
   onto the subgroup generated by the a e_j of the pivots (j, a) *)
let DIAGONALIZE_WITH_COLUMNS = prove
 (`!k rows pivots t Q.
     &0 <= k /\ Q = {j | &0 <= j /\ j < k} /\ rows_over Q rows /\
     diagonalize_with_columns (Mtrx k rows) = pivots,t
     ==> (!j. j IN Q ==> rows_over Q [t j]) /\
         group_isomorphism (free_abelian_group Q,free_abelian_group Q)
           (column_transform k t) /\
         ALL (\(j,a). j IN Q /\ ~(a = &0)) pivots /\
         PAIRWISE (\x y. ~(FST x = FST y)) pivots /\
         IMAGE (column_transform k t) (row_space rows) =
         row_space (MAP (\(j,a). [j,a]) pivots)`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Theorem COHOMOLOGY_CLASS.                                                 *)
(* ------------------------------------------------------------------------- *)

(* the cohomology class of a valid effective complex with H_n not
   trivial: an order m that is 0 or at least 2, a cocycle modulo m that
   is 1 on a cycle z with m z a boundary, and H_n torsion free when
   m = 0 *)
let COHOMOLOGY_CLASS = prove
 (`!e n m c q v.
     valid_effective e /\
     ~trivial_group
        (complex_homology (complex_of (effective_complex e)) n) /\
     cohomology_class e n = m,Coch c q v
     ==> c = effective_complex e /\ q = n /\ (m = &0 \/ &2 <= m) /\
         cocycle_modulo (effective_complex e) m n v /\
         unit_class (effective_complex e) m n v /\
         (m = &0
          ==> !r x.
                ~(r = &0) /\
                x IN group_kernel
                       (FST (complex_of (effective_complex e)) n,
                        FST (complex_of (effective_complex e)) (n - &1))
                       (SND (complex_of (effective_complex e)) n) /\
                frag_cmul r x IN
                group_image
                  (FST (complex_of (effective_complex e)) (n + &1),
                   FST (complex_of (effective_complex e)) n)
                  (SND (complex_of (effective_complex e)) (n + &1))
                ==> x IN
                    group_image
                      (FST (complex_of (effective_complex e)) (n + &1),
                       FST (complex_of (effective_complex e)) n)
                      (SND (complex_of (effective_complex e)) (n + &1)))`,
  HOLE_TAC);;
