(* ========================================================================= *)
(* Rows, row spaces and the diagonalization (blueprint: Definition "Sparse  *)
(* rows", Lemmas "Row operations", "What the algorithm uses", "Reindexing", *)
(* Theorem "diagonal_entries").                                              *)
(* ========================================================================= *)

needs "proof/complexes.ml";;

type_invention_error := true;;
prioritize_int ();;

(* a valid sparse row: columns strictly increasing, entries nonzero *)
let valid_row = new_definition
  `valid_row (r:(int#int)list) <=>
     strictly_sorted_by compare_int (MAP FST r) /\ ALL (\e. ~(SND e = &0)) r`;;

(* the vector of a sparse row, in the free abelian group on the columns *)
let row_frag = new_recursive_definition list_RECURSION
  `(row_frag [] = frag_0) /\
   (row_frag (CONS e r) =
      frag_add (frag_cmul (SND e) (frag_of (FST e:int))) (row_frag r))`;;

(* the row space of a list of rows *)
let row_space = new_definition
  `row_space rows =
     group_carrier (subgroup_generated (free_abelian_group (:int))
                      {row_frag r | MEM r rows})`;;

(* valid rows with all their columns in J *)
let rows_over = new_definition
  `rows_over J rows <=>
     ALL (\r. valid_row r /\ ALL (\e. FST e IN J) r) rows`;;

(* the rows of a matrix *)
let matrix_rows = new_recursive_definition matrix_RECURSION
  `matrix_rows (Mtrx c rows) = rows`;;

(* Z/d1 x ... x Z/dk *)
let cyclic_product = new_definition
  `cyclic_product ds =
     product_group {i | i < LENGTH ds}
       (\i. integer_mod_group (num_of_int (EL i ds)))`;;

(* Z^k *)
let free_power = new_definition
  `free_power k = free_abelian_group {i:num | i < k}`;;

(* ------------------------------------------------------------------------- *)
(* Lemma "Row operations".                                                   *)
(* ------------------------------------------------------------------------- *)

let ADD_SCALED_ROW = prove
 (`!a c b. valid_row a /\ valid_row b
           ==> valid_row (add_scaled_row a c b) /\
               row_frag (add_scaled_row a c b) =
               frag_add (row_frag a) (frag_cmul c (row_frag b))`,
  HOLE_TAC);;

let ROW_ENTRY = prove
 (`!r j. valid_row r ==> row_entry r j = dest_frag (row_frag r) j`,
  HOLE_TAC);;

let SMALLEST_ENTRY = prove
 (`!rows. ALL valid_row rows
          ==> (smallest_entry rows = NONE <=> ALL (\r. r = []) rows) /\
              !v len p j a.
                smallest_entry rows = SOME (v,len,p,j,a)
                ==> &0 <= p /\ p < list_length rows /\
                    MEM (j,a) (list_nth rows p) /\ v = abs a /\
                    ~(a = &0) /\
                    !r k b. MEM r rows /\ MEM (k,b) r ==> abs a <= abs b`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Lemma "What the algorithm uses".                                          *)
(* ------------------------------------------------------------------------- *)

(* (a) row operations keep the row space *)
let ROW_SPACE_EQ = prove
 (`!rows rows'.
     (!r. MEM r rows' ==> row_frag r IN row_space rows) /\
     (!r. MEM r rows ==> row_frag r IN row_space rows')
     ==> row_space rows = row_space rows'`,
  HOLE_TAC);;

(* the row space of rows over J lies in the free group on J *)
let ROW_SPACE_SUBSET = prove
 (`!J rows. rows_over J rows
            ==> row_space rows SUBSET
                group_carrier (free_abelian_group J)`,
  HOLE_TAC);;

(* (b) a column operation x |-> x + x_j v, with v_j = 0 *)
let COLUMN_OPERATION = prove
 (`!J rows rows' j v.
     FINITE J /\ j IN J /\ v IN group_carrier (free_abelian_group J) /\
     dest_frag v j = &0 /\ rows_over J rows /\ rows_over J rows' /\
     LENGTH rows' = LENGTH rows /\
     (!i. i < LENGTH rows
          ==> row_frag (EL i rows') =
              frag_add (row_frag (EL i rows))
                (frag_cmul (dest_frag (row_frag (EL i rows)) j) v))
     ==> quotient_group (free_abelian_group J) (row_space rows)
         isomorphic_group
         quotient_group (free_abelian_group J) (row_space rows') /\
         subgroup_generated (free_abelian_group J) (row_space rows)
         isomorphic_group
         subgroup_generated (free_abelian_group J) (row_space rows')`,
  HOLE_TAC);;

(* (c) a finished pivot *)
let FINISHED_PIVOT = prove
 (`!J rows j a.
     FINITE J /\ j IN J /\ ~(a = &0) /\ rows_over (J DELETE j) rows
     ==> quotient_group (free_abelian_group J)
           (row_space (CONS [(j,a)] rows))
         isomorphic_group
         prod_group (integer_mod_group (num_of_int (abs a)))
           (quotient_group (free_abelian_group (J DELETE j))
              (row_space rows)) /\
         subgroup_generated (free_abelian_group J)
           (row_space (CONS [(j,a)] rows))
         isomorphic_group
         prod_group integer_group
           (subgroup_generated (free_abelian_group (J DELETE j))
              (row_space rows))`,
  HOLE_TAC);;

(* (d) no rows *)
let NO_ROWS = prove
 (`!J:int->bool.
     FINITE J
     ==> quotient_group (free_abelian_group J) (row_space [])
         isomorphic_group free_power (CARD J) /\
         trivial_group (subgroup_generated (free_abelian_group J)
                          (row_space []))`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Lemma "Reindexing".                                                       *)
(* ------------------------------------------------------------------------- *)

let PRODUCT_GROUP_REINDEX = prove
 (`!k l (G:K->A group) (p:L->K).
     BIJ p l k ==> product_group k G isomorphic_group product_group l (G o p)`,
  HOLE_TAC);;

let CYCLIC_PRODUCT_PERMUTATION = prove
 (`!ds es. list_permutation ds es
           ==> cyclic_product ds isomorphic_group cyclic_product es`,
  HOLE_TAC);;

let CYCLIC_PRODUCT_APPEND = prove
 (`!ds es. cyclic_product (APPEND ds es) isomorphic_group
           prod_group (cyclic_product ds) (cyclic_product es)`,
  HOLE_TAC);;

let FREE_POWER_PRODUCT = prove
 (`!k. free_power k isomorphic_group
       product_group {i | i < k} (\i. integer_group)`,
  HOLE_TAC);;

let FREE_POWER_ADD = prove
 (`!a b. free_power (a + b) isomorphic_group
         prod_group (free_power a) (free_power b)`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Theorem "diagonal_entries".                                               *)
(* ------------------------------------------------------------------------- *)

(* the induction, for diagonal_reduce with any accumulator *)
let DIAGONAL_REDUCE = prove
 (`!rows (acc:int list) J.
     FINITE J /\ rows_over J rows
     ==> ?new. diagonal_reduce rows acc = APPEND new acc /\
               ALL (\d. &1 <= d) new /\ LENGTH new <= CARD J /\
               quotient_group (free_abelian_group J) (row_space rows)
               isomorphic_group
               prod_group (cyclic_product new)
                 (free_power (CARD J - LENGTH new)) /\
               subgroup_generated (free_abelian_group J) (row_space rows)
               isomorphic_group free_power (LENGTH new)`,
  HOLE_TAC);;

let DIAGONAL_ENTRIES = prove
 (`!J c rows.
     FINITE J /\ rows_over J rows
     ==> ALL (\d. &1 <= d) (diagonal_entries (Mtrx c rows)) /\
         LENGTH (diagonal_entries (Mtrx c rows)) <= CARD J /\
         quotient_group (free_abelian_group J) (row_space rows)
         isomorphic_group
         prod_group (cyclic_product (diagonal_entries (Mtrx c rows)))
           (free_power (CARD J - LENGTH (diagonal_entries (Mtrx c rows)))) /\
         subgroup_generated (free_abelian_group J) (row_space rows)
         isomorphic_group
         free_power (LENGTH (diagonal_entries (Mtrx c rows)))`,
  HOLE_TAC);;
