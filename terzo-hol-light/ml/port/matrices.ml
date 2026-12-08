(* ========================================================================= *)
(* Integer matrices and their Smith normal form                             *)
(* (terzo-ocaml/src/matrices.ml).  A matrix is a list of sparse rows; a row  *)
(* is the list of its nonzero entries (column, value), strictly increasing   *)
(* in the column.  Kenzo: smith.lisp.                                        *)
(* ========================================================================= *)

needs "port/integers.ml";;

(* Mtrx columns rows is the matrix with the given number of columns and
   the given sparse rows; every column index is between 0 and
   columns - 1 *)
let matrix_INDUCT,matrix_RECURSION = define_type
  "matrix = Mtrx int (((int#int)list)list)";;

(* the entry of a sparse row in column j *)
let row_entry = define
  `(row_entry [] (j:int) = &0) /\
   (row_entry (CONS (k,a) row) j =
      if k = j then a else if k > j then &0 else row_entry row j)`;;

(* the row a + c b of two sparse rows; by recursion on the total
   length *)
let add_scaled_row = measured_definition ["add_scaled_row"]
  `MEASURE (\(a:(int#int)list,c:int,b:(int#int)list).
              LENGTH a + LENGTH b)`
  `?add_scaled_row.
   (!a c. add_scaled_row a (c:int) [] = a) /\
   (!c j y b. add_scaled_row [] c (CONS (j,y) b) =
      let v = multiply_int c y in
      if v = &0 then add_scaled_row [] c b
      else CONS (j,v) (add_scaled_row [] c b)) /\
   (!i x a c j y b.
      add_scaled_row (CONS (i,x) a) c (CONS (j,y) b) =
      if i < j then CONS (i,x) (add_scaled_row a c (CONS (j,y) b))
      else if i > j then
        let v = multiply_int c y in
        if v = &0 then add_scaled_row (CONS (i,x) a) c b
        else CONS (j,v) (add_scaled_row (CONS (i,x) a) c b)
      else
        let v = add_int x (multiply_int c y) in
        if v = &0 then add_scaled_row a c b
        else CONS (i,v) (add_scaled_row a c b))`;;

(* the entry of smallest absolute value of the rows, as (absolute value,
   row length, row position, column, value), ties broken by the shortest
   row, given the best candidate in the rows before and the position p
   of the first row; by recursion on the rows *)
let smallest_entry_loop = new_recursive_definition list_RECURSION
  `(smallest_entry_loop best (p:int) [] = best) /\
   (smallest_entry_loop best p (CONS row rows) =
      let better = \(v:int,len:int,p1:int,j1:int,a1:int)
                    (w:int,len':int,p2:int,j2:int,a2:int).
                    v < w \/ (v = w /\ len < len') in
      let len = list_length row in
      let best' =
        list_fold_left
          (\best (j,a).
             let cand = (absolute_int a,len,p,j,a) in
             match best with
               NONE -> SOME cand
             | SOME b -> if better cand b then SOME cand else best)
          best row in
      smallest_entry_loop best' (p + &1) rows)`;;

(* the entry of smallest absolute value of a list of sparse rows;
   NONE for the zero matrix *)
let smallest_entry = new_definition
  `smallest_entry rows = smallest_entry_loop NONE (&0) rows`;;

(* the absolute values of the diagonal of a Smith-like diagonalization
   of a matrix given by its rows (those still to be treated, with the
   entries found so far in reverse order in acc): by row operations and
   column operations the matrix is brought to a form with one nonzero
   entry per row and column, and these entries (in absolute value) are
   returned.  Their number is the rank, and the abelian group
   Z^columns / (row space) has torsion Z/d for the d > 1 among them.
   Termination, by lexicographic induction on (number of nonzero rows,
   smallest absolute value of an entry): every step either removes a
   row, or keeps the rows and leaves a nonzero entry smaller than the
   pivot, which was the smallest.  The recursion is a tail call, so the
   function exists without that proof, which is part of DIAGONAL_REDUCE
   in proof/smith.ml *)
let diagonal_reduce = tail_recursive_definition ["diagonal_reduce"]
  `?diagonal_reduce. !rows (acc:int list).
     diagonal_reduce rows acc =
     let rows = FILTER (\r:(int#int)list. ~(r = [])) rows in
     match smallest_entry rows with
       NONE -> acc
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
         then diagonal_reduce (CONS pivot_row others') acc
         else
           let reduced_row =
             list_filter_map
               (\(k,c). if k = j then SOME (k,c)
                        else let r = remainder_int c a in
                             if r = &0 then NONE else SOME (k,r))
               pivot_row in
           if LENGTH reduced_row = 1
           then diagonal_reduce others' (CONS (absolute_int a) acc)
           else diagonal_reduce (CONS reduced_row others') acc`
  (REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
   SPEC_TAC(`smallest_entry (FILTER (\r:(int#int)list.
     ~(r = [])) rows)`,
            `s:(int#int#int#int#int)option`) THEN
   MATCH_MP_TAC option_INDUCT THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
   REWRITE_TAC[] THEN REPEAT GEN_TAC THEN REPEAT COND_CASES_TAC THEN
   MESON_TAC[]);;

(* the diagonal entries of a matrix: diagonal_reduce on its rows *)
let diagonal_entries = new_recursive_definition matrix_RECURSION
  `diagonal_entries (Mtrx c rows) = REVERSE (diagonal_reduce rows [])`;;

(* the least common multiple of two positive integers *)
let lcm_int = new_definition
  `lcm_int a b = multiply_int (quotient_int a (gcd_int a b)) b`;;

(* insert d into a chain t1 | t2 | ... (increasing), replacing a pair
   (t, d) by (gcd, lcm); by recursion on the chain *)
let insert_invariant_factor = new_recursive_definition list_RECURSION
  `(insert_invariant_factor d [] = if d > &1 then [d] else []) /\
   (insert_invariant_factor d (CONS t ts) =
      let g = gcd_int d t and m = lcm_int d t in
      if g > &1 then CONS g (insert_invariant_factor m ts)
      else insert_invariant_factor m ts)`;;

(* the invariant factors of the group Z/d1 + ... + Z/dk (all di >= 1):
   the list 1 < t1 | ... | tm with the same direct sum; each di is
   inserted into the chain *)
let invariant_factors = new_definition
  `invariant_factors l =
     list_fold_left (\ts d. insert_invariant_factor d ts) [] l`;;

(* the rank of a matrix *)
let matrix_rank = new_definition
  `matrix_rank m = list_length (diagonal_entries m)`;;
