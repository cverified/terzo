(* Integer matrices and their Smith normal form.  Kenzo: smith.lisp.

   A matrix is a list of sparse rows; a row is the list of its nonzero
   entries (column, value), strictly increasing in the column. *)

open Integers

(* Mtrx (columns, rows) is the matrix with the given number of columns
   and the given sparse rows; every column index is between 0 and
   columns - 1 *)
type matrix = Mtrx of int * (int * int) list list

(* the entry of a sparse row in column j *)
let rec row_entry (row : (int * int) list) (j : int) : int =
  match row with
  | [] -> 0
  | (k, a) :: row' ->
    if k = j then a else if k > j then 0 else row_entry row' j

(* the row a + c b of two sparse rows; by recursion on the total
   length *)
let rec add_scaled_row (a : (int * int) list) (c : int) (b : (int * int) list)
  : (int * int) list =
  match a, b with
  | _, [] -> a
  | [], (j, y) :: b' ->
    let v = multiply_int c y in
    if v = 0 then add_scaled_row [] c b' else (j, v) :: add_scaled_row [] c b'
  | (i, x) :: a', (j, y) :: b' ->
    if i < j then (i, x) :: add_scaled_row a' c b
    else if i > j then
      let v = multiply_int c y in
      if v = 0 then add_scaled_row a c b' else (j, v) :: add_scaled_row a c b'
    else
      let v = add_int x (multiply_int c y) in
      if v = 0 then add_scaled_row a' c b'
      else (i, v) :: add_scaled_row a' c b'

(* the entry of smallest absolute value of a list of sparse rows, as
   (absolute value, row length, row position, column, value), ties
   broken by the shortest row; None for the zero matrix *)
let rec smallest_entry_loop (best : (int * int * int * int * int) option)
    (p : int) (rows : (int * int) list list)
  : (int * int * int * int * int) option =
  (* best: the best candidate in the rows before; p: the position of the
     first row of rows; by recursion on rows *)
  let better (v, len, _, _, _) (w, len', _, _, _) =
    v < w || (v = w && len < len') in
  match rows with
  | [] -> best
  | row :: rows' ->
    let len = List.length row in
    let best' =
      List.fold_left
        (fun best (j, a) ->
          let cand = (absolute_int a, len, p, j, a) in
          match best with
          | None -> Some cand
          | Some b -> if better cand b then Some cand else best)
        best row in
    smallest_entry_loop best' (p + 1) rows'

(* the entry of smallest absolute value: smallest_entry_loop from the
   first row *)
let smallest_entry (rows : (int * int) list list)
  : (int * int * int * int * int) option =
  smallest_entry_loop None 0 rows

(* the absolute values of the diagonal of a Smith-like diagonalization
   of a matrix given by its rows: by row operations and column operations
   the matrix is brought to a form with one nonzero entry per row and
   column, and these entries (in absolute value) are returned.  Their
   number is the rank, and the abelian group Z^columns / (row space) has
   torsion Z/d for the d > 1 among them.  Termination, by lexicographic
   induction on (number of nonzero rows, smallest absolute value of an
   entry): every step either removes a row, or keeps the rows and leaves
   a nonzero entry smaller than the pivot, which was the smallest. *)
let rec diagonal_reduce (rows : (int * int) list list) (acc : int list)
  : int list =
  (* rows: the rows still to be treated; acc: the entries found, in
     reverse order *)
  let rows =
    List.filter (fun r -> match r with [] -> false | _ :: _ -> true) rows in
  match smallest_entry rows with
  | None -> acc
  | Some (_, _, p, j, a) ->
    let pivot_row = List.nth rows p in
    let others = List.filteri (fun q _ -> q <> p) rows in
    (* clear column j in the other rows by row operations *)
    let others' =
      List.map
        (fun r ->
          let b = row_entry r j in
          if b = 0 then r
          else add_scaled_row r (negate_int (quotient_int b a)) pivot_row)
        others in
    if List.exists (fun r -> row_entry r j <> 0) others' then
      (* a remainder smaller than |a| was left: start again *)
      diagonal_reduce (pivot_row :: others') acc
    else
      (* column j is zero outside the pivot row, so column operations
         with column j only change the pivot row *)
      let reduced_row =
        List.filter_map
          (fun (k, c) ->
            if k = j then Some (k, c)
            else
              let r = remainder_int c a in
              if r = 0 then None else Some (k, r))
          pivot_row in
      match reduced_row with
      | [_] -> diagonal_reduce others' (absolute_int a :: acc)
      | _ -> diagonal_reduce (reduced_row :: others') acc

(* the diagonal entries of a matrix: diagonal_reduce on its rows *)
let diagonal_entries (Mtrx (_, rows) : matrix) : int list =
  List.rev (diagonal_reduce rows [])

(* the least common multiple of two positive integers *)
let lcm_int (a : int) (b : int) : int =
  multiply_int (quotient_int a (gcd_int a b)) b

(* the invariant factors of the group Z/d1 + ... + Z/dk (all di >= 1):
   the list 1 < t1 | ... | tm with the same direct sum.  Each di is
   inserted into the sorted chain, replacing a pair (t, d) by
   (gcd, lcm); by recursion on the list. *)
let rec insert_invariant_factor (d : int) (chain : int list) : int list =
  (* insert d into a chain t1 | t2 | ... (increasing); by recursion on
     the chain *)
  match chain with
  | [] -> if d > 1 then [d] else []
  | t :: chain' ->
    let g = gcd_int d t and m = lcm_int d t in
    (* Z/d + Z/t = Z/g + Z/m, and g divides everything after t in
       the chain only if we continue with m *)
    if g > 1 then g :: insert_invariant_factor m chain'
    else insert_invariant_factor m chain'

(* the invariant factors: each entry inserted into the chain *)
let invariant_factors (l : int list) : int list =
  List.fold_left (fun chain d -> insert_invariant_factor d chain) [] l

(* the rank of a matrix *)
let matrix_rank (m : matrix) : int = List.length (diagonal_entries m)
