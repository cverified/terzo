(* ========================================================================= *)
(* Cochains, and cohomology classes of effective chain complexes from a     *)
(* diagonalization of the differentials with the change of basis kept       *)
(* (terzo-ocaml/src/cohomology.ml).  Kenzo: smith.lisp (chml-clss).          *)
(*                                                                           *)
(* Vectors are sparse rows (index, value), strictly increasing in the       *)
(* index, as in Matrices.                                                    *)
(* ========================================================================= *)

needs "port/homology.ml";;
needs "port/eilenberg_maclane_spaces.ml";;

(* Coch c n v is an integer-valued function v on the generators of C_n,
   extended linearly: the cochain sum a_i g_i -> sum a_i v(g_i).  Kenzo:
   a morphism to the unit complex (z-chcm) of degree -n *)
let cochain_INDUCT,cochain_RECURSION = define_type
  "cochain = Coch chain_complex int (generator->int)";;

(* the value of a cochain on a combination of degree n *)
let evaluate_cochain = define
  `evaluate_cochain (Coch c n v) (Cmbn m terms) =
     if ~(m = n) then &0
     else
       list_fold_left (\acc (a,g). add_int acc (multiply_int a (v g)))
         (&0) terms`;;

(* the dot product of two sparse vectors; by recursion on their
   lengths *)
let dot_product = measured_definition ["dot_product"]
  `MEASURE (\(a:(int#int)list,b:(int#int)list). LENGTH a + LENGTH b)`
  `?dot_product.
   (!b. dot_product [] b = &0) /\
   (!e a. dot_product (CONS e a) [] = &0) /\
   (!i x a j y b.
      dot_product (CONS (i,x) a) (CONS (j,y) b) =
      if i < j then dot_product a (CONS (j,y) b)
      else if i > j then dot_product (CONS (i,x) a) b
      else add_int (multiply_int x y) (dot_product a b))`;;

(* the unit vector e_i *)
let unit_vector = new_definition
  `unit_vector (i:int) = [i,&1]`;;

(* the recursion of kernel_with_coordinates: items are the triples
   (u, w, u A) still to be treated, kernel the pairs (u, w) found with a
   zero row.  A row operation u_b += c u_a changes the coordinate w_a
   into w_a - c w_b.  Termination: by lexicographic induction on (the
   number of items with a nonzero row, the smallest absolute value of an
   entry in the column treated); the recursion is a tail call, so the
   function exists without that proof, which is part of
   KERNEL_WITH_COORDINATES in proof/cohomology.ml *)
let kernel_reduce = tail_recursive_definition ["kernel_reduce"]
  `?kernel_reduce.
   !items (kernel:((int#int)list#(int#int)list)list).
     kernel_reduce items kernel =
     let (zero,nonzero) =
       list_partition
         (\(u:(int#int)list,w:(int#int)list,r:(int#int)list). r = [])
         items in
     let kernel = APPEND (MAP (\(u,w,r). (u,w)) zero) kernel in
     match nonzero with
       [] -> kernel
     | CONS (u0,w0,first) rest ->
         let j =
           list_fold_left
             (\j (u,w,r). match r with
                            CONS (k,a) r' -> int_min j k
                          | [] -> j)
             (match first with
                CONS (k,a) r' -> k
              | [] -> &0) nonzero in
         let best =
           list_fold_left
             (\best (q,(u,w,r)).
                let x = absolute_int (row_entry r j) in
                if x = &0 then best
                else
                  match best with
                    SOME (p,y) -> if y <= x then best else SOME (q,x)
                  | NONE -> SOME (q,x))
             NONE (list_mapi (\q item. (q,item)) nonzero) in
         match best with
           NONE -> kernel
         | SOME (p,x0) ->
             let (ua,wa,ra) = list_nth nonzero p in
             let a = row_entry ra j in
             let others = list_filteri (\q item. ~(q = p)) nonzero in
             let (others',wa') =
               ITLIST
                 (\(ub,wb,rb) (acc,wa).
                    let b = row_entry rb j in
                    if b = &0 then (CONS (ub,wb,rb) acc,wa)
                    else
                      let c = negate_int (quotient_int b a) in
                      (CONS (add_scaled_row ub c ua,wb,
                             add_scaled_row rb c ra) acc,
                       add_scaled_row wa (negate_int c) wb))
                 others ([],wa) in
             if EX (\(u,w,r). ~(row_entry r j = &0)) others'
             then kernel_reduce (CONS (ua,wa',ra) others') kernel
             else kernel_reduce others' kernel`
  TAIL_CASES_TAC;;

(* a basis of the kernel of the linear map x -> x A from Z^p to Z^q, for
   A given by its p sparse rows, with dual coordinates: a list of pairs
   (z, w) with z A = 0, the z part of a basis (u_1, ..., u_p) of Z^p,
   and w the coordinate along z with respect to that basis (so
   w . z = 1, w . z' = 0 for the other z', and w . u = 0 for the other
   u).  By integer row reduction, keeping the inverse of the change of
   basis (kernel_reduce), from the items (e_i, e_i, A_i). *)
let kernel_with_coordinates = new_definition
  `kernel_with_coordinates rows =
     kernel_reduce
       (list_mapi (\i r. (unit_vector i,unit_vector i,r)) rows) []`;;

(* the product a b modulo m (m > 0, a and b in [0, m)), in [0, m); by
   recursion on b, which is halved, so that no intermediate value
   exceeds 2 m (no overflow for m <= max_int / 2) *)
let multiply_modulo = prove_general_recursive_function_exists
  `?multiply_modulo.
   !m a b.
     multiply_modulo m a b =
     if b <= &0 then &0
     else
       let h = multiply_modulo m a (quotient_int b (&2)) in
       let d = remainder_int (add_int h h) m in
       if remainder_int b (&2) = &0 then d
       else remainder_int (add_int d a) m`;;
let multiply_modulo = new_specification ["multiply_modulo"]
  (PROVE_HYP (prove(hd(hyp multiply_modulo),
    EXISTS_TAC `MEASURE (\(m:int,a:int,b:int). num_of_int b)` THEN
    REWRITE_TAC[WF_MEASURE; MEASURE; FORALL_PAIR_THM] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC NUM_OF_INT_LT THEN
    REWRITE_TAC[quotient_int] THEN
    ASM_SIMP_TAC[INT_ARITH `~(b <= &0) ==> ~(b < &0)`;
      INT_ARITH `~(&2 < &0) /\ ~(&2:int = &0)`] THEN
    ASM_SIMP_TAC[INT_ABS_NUM; INT_ARITH `~(b <= &0) ==> abs b = b`] THEN
    MP_TAC(SPECL [`b:int`; `&2:int`] INT_DIVISION) THEN
    ASM_ARITH_TAC)) multiply_modulo);;

(* the entry x + c y modulo m (m > 0, x, c and y in [0, m)), in
   [0, m), or exactly for m = 0 *)
let add_scaled_modulo = new_definition
  `add_scaled_modulo m x c y =
     if m = &0 then add_int x (multiply_int c y)
     else remainder_int (add_int x (multiply_modulo m c y)) m`;;

(* the row a + c b of two sparse rows modulo m (m > 0, the entries and c
   in [0, m)), with entries in [0, m), or exactly for m = 0 (then it is
   add_scaled_row); by recursion on the total length *)
let add_scaled_row_modulo = measured_definition
  ["add_scaled_row_modulo"]
  `MEASURE (\(m:int,a:(int#int)list,c:int,b:(int#int)list).
              LENGTH a + LENGTH b)`
  `?add_scaled_row_modulo.
   (!m a c. add_scaled_row_modulo m a (c:int) [] = a) /\
   (!m c j y b. add_scaled_row_modulo m [] c (CONS (j,y) b) =
      let v = add_scaled_modulo m (&0) c y in
      if v = &0 then add_scaled_row_modulo m [] c b
      else CONS (j,v) (add_scaled_row_modulo m [] c b)) /\
   (!m i x a c j y b.
      add_scaled_row_modulo m (CONS (i,x) a) c (CONS (j,y) b) =
      if i < j
      then CONS (i,x) (add_scaled_row_modulo m a c (CONS (j,y) b))
      else if i > j then
        let v = add_scaled_modulo m (&0) c y in
        if v = &0 then add_scaled_row_modulo m (CONS (i,x) a) c b
        else CONS (j,v) (add_scaled_row_modulo m (CONS (i,x) a) c b)
      else
        let v = add_scaled_modulo m x c y in
        if v = &0 then add_scaled_row_modulo m a c b
        else CONS (i,v) (add_scaled_row_modulo m a c b))`;;

(* the column j of a column transformation given as an association list
   of the columns: the empty row when j has none *)
let transform_column = new_definition
  `transform_column (t:(int#(int#int)list)list) (j:int) =
     match list_assoc_opt j t with
       SOME v -> v
     | NONE -> []`;;

(* the recursion of diagonalize_with_columns: the rows still to be
   treated, the pivots (column, value) found so far in reverse order,
   and the columns t of the transformation, modulo m.  As
   diagonal_reduce in matrices.ml, whose termination argument applies
   (the rows do not depend on t); the column operations
   col_k -= (c div a) col_j only change the pivot row, and T
   accordingly; modulo m the factor is taken in [0, m).  The recursion
   is a tail call, so the function exists without that proof, which is
   part of DIAGONALIZE_WITH_COLUMNS in proof/cohomology.ml *)
let column_reduce = tail_recursive_definition ["column_reduce"]
  `?column_reduce.
   !m rows (pivots:(int#int)list) (t:(int#(int#int)list)list).
     column_reduce m rows pivots t =
     let rows = FILTER (\r:(int#int)list. ~(r = [])) rows in
     match smallest_entry rows with
       NONE -> (REVERSE pivots,t)
     | SOME (v,len,p,j,a) ->
         let pivot_row = list_nth rows p in
         let others = list_filteri (\q r. ~(q = p)) rows in
         let others' =
           MAP (\r. let b = row_entry r j in
                    if b = &0 then r
                    else add_scaled_row r (negate_int
                      (quotient_int b a))
                           pivot_row)
               others in
         if EX (\r. ~(row_entry r j = &0)) others'
         then column_reduce m (CONS pivot_row others') pivots t
         else
           let t' =
             list_fold_left
               (\t (k,c).
                  if k = j then t
                  else
                    let q = reduce_modulo m (negate_int
                      (quotient_int c a)) in
                    if q = &0 then t
                    else
                      CONS (k,add_scaled_row_modulo m
                                (transform_column t k) q
                                (transform_column t j))
                        (list_remove_assoc k t))
               t pivot_row in
           let reduced_row =
             list_filter_map
               (\(k,c). if k = j then SOME (k,c)
                        else let r = remainder_int c a in
                             if r = &0 then NONE else SOME (k,r))
               pivot_row in
           if LENGTH reduced_row = 1
           then column_reduce m others' (CONS (j,a) pivots) t'
           else column_reduce m (CONS reduced_row others') pivots t'`
  (REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
   SPEC_TAC(`smallest_entry (FILTER (\r:(int#int)list.
     ~(r = [])) rows)`,
            `s:(int#int#int#int#int)option`) THEN
   MATCH_MP_TAC option_INDUCT THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
   REWRITE_TAC[] THEN REPEAT GEN_TAC THEN REPEAT COND_CASES_TAC THEN
   MESON_TAC[]);;

(* a diagonalization of a matrix given by its rows, by row operations and
   column operations, with the column operations kept modulo m: the
   pivots (column, value) and the columns of the column transformation T
   modulo m (the column j of T as a sparse vector), such that R M T is
   zero except for the pivots, for some invertible R and some T that is
   congruent to the one returned modulo m (column_reduce, from the
   identity transformation).  For m = 0 the transformation is exact,
   and for m > 1 its entries are in [0, m); for m = 1 no column
   operation is done, so only the pivots are computed.  The pivots do
   not depend on m *)
let diagonalize_with_columns = new_recursive_definition matrix_RECURSION
  `diagonalize_with_columns m (Mtrx columns rows) =
     let (pivots,t) =
       column_reduce m rows [] (list_init columns (\j. (j,
         unit_vector j))) in
     (pivots,transform_column t)`;;

(* the position of a generator in the list l, counted from k, if it is
   there; by recursion on l *)
let basis_position_loop = new_recursive_definition list_RECURSION
  `(basis_position_loop (g:generator) [] (k:int) = NONE) /\
   (basis_position_loop g (CONS h l') k =
      if equal_generator g h then SOME k
      else basis_position_loop g l' (k + &1))`;;

(* the position of a generator in a sorted basis, if it is there (the
   basis is called gens here: basis is a constant) *)
let basis_position = new_definition
  `basis_position gens (g:generator) = basis_position_loop g
    gens (&0)`;;

(* an integer cocycle on E_n (as a sparse vector over the basis of E_n)
   that vanishes on the boundaries and is onto Z on the cycles, when
   H_n(E) is free and not zero; the boundaries are the rows of the
   matrix of d_(n+1).  The kernel Z_n of d_n is computed with
   coordinates, the boundaries are written in them, and a column of the
   diagonalization of that matrix that is not a pivot column gives the
   cocycle (sum_i T[i][j] w_i).  When H_n(E) is free, all pivots are
   units, so that column exists exactly when H_n(E) is not zero (OCaml
   raises Invalid_argument otherwise; here the cocycle is then the empty
   row) *)
let free_cocycle = new_definition
  `free_cocycle e n (boundaries:((int#int)list)list) =
     match differential_matrix e n with
       Mtrx cols dn_rows ->
         let kernel = kernel_with_coordinates dn_rows in
         let k = list_length kernel in
         let boundary_rows =
           MAP (\v.
                  list_filter_map
                    (\(i,(z,w)).
                       let x = dot_product w v in
                       if x = &0 then NONE else SOME (i,x))
                    (list_mapi (\i z. (i,z)) kernel))
               boundaries in
         let (pivots,t) =
           diagonalize_with_columns (&0) (Mtrx k boundary_rows) in
         match FILTER (\j. ~list_mem_assoc j pivots)
                 (list_init k (\j. j)) with
           [] -> []
         | CONS j rest ->
             list_fold_left
               (\acc (i,x). let (z,w) = list_nth kernel i in
                            add_scaled_row acc x w)
               [] (t j)`;;

(* a cohomology class of an effective complex E in degree n with
   coefficients in a cyclic group Z/m (m = 0 for Z), given by an integer
   cocycle c on E_n with c d = 0 modulo m that induces an isomorphism
   from a cyclic direct summand of H_n(E) onto Z/m (and is zero on a
   complement).  The summand is a torsion one if there is torsion, of
   the smallest order among the pivots of the diagonalization of d_(n+1)
   (as Kenzo, which takes the first diagonal entry different from 1),
   and a free one otherwise (free_cocycle).  The torsion of H_n(E) is
   that of E_n / B_n, since E_n / Z_n is free (Z_n is a direct summand
   of E_n): so a diagonalization of the matrix of d_(n+1) alone gives
   torsion summands Z/m, the element e_j T^(-1) for the pivot m in
   column j is a cycle that generates one of them, and the column j of
   the column transformation T is the cocycle, which is only needed
   modulo m.  The pivots are found first (column_reduce does not need
   the transformation for them, and finds the pivots of
   diagonal_entries), and then the transformation is computed modulo m,
   with entries in [0, m): so a torsion class overflows only where
   smith_homology_group does (or for m > max_int / 2).  Without torsion,
   that H_n(E) is not zero is checked first, by its rank (as in
   smith_homology_group: without torsion the pivots of d_(n+1) are its
   diagonal entries); a free class is computed exactly, and can
   overflow on matrices with large entries.  Returns (m, c), with the
   values of c in [0, m) for m > 0.  When H_n(E) = 0 (OCaml raises
   Invalid_argument) the order is 0 and the cocycle the empty row, and
   on a generator that is not in the basis (also Invalid_argument) the
   cocycle is 0.  Kenzo: chml-clss *)
let cohomology_class = new_definition
  `cohomology_class e n =
     let c = effective_complex e in
     let bn = basis e n in
     let boundaries = differential_matrix e (n + &1) in
     match boundaries with
       Mtrx cols boundary_rows ->
         let (pivots,t1) = diagonalize_with_columns (&1) boundaries in
         let torsion =
           list_stable_sort (\(j1:int,a) (j2:int,b). compare_int a b)
             (list_filter_map
                (\(j,a). let a = absolute_int a in
                         if a > &1 then SOME (j,a) else NONE)
                pivots) in
         let (m,cocycle) =
           match torsion with
             CONS (j,m) rest ->
               let (pv,t) = diagonalize_with_columns m boundaries in
               (m,t j)
           | [] ->
               if list_length bn - matrix_rank (differential_matrix e n)
                  - list_length pivots = &0
               then (&0,[])
               else (&0,free_cocycle e n boundary_rows) in
         (m,Coch c n (\g.
                        match basis_position bn g with
                          SOME i -> row_entry cocycle i
                        | NONE -> &0))`;;
