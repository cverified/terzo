(* Cochains, and cohomology classes of effective chain complexes from a
   diagonalization of the differentials with the change of basis kept.
   Kenzo: smith.lisp (chml-clss).

   Vectors are sparse rows (index, value), strictly increasing in the
   index, as in Matrices. *)

open Integers
open Datatypes
open Order
open Chain_complexes
open Matrices
open Homology
open Eilenberg_maclane_spaces

(* Coch (c, n, v) is an integer-valued function v on the generators of
   C_n, extended linearly: the cochain sum a_i g_i -> sum a_i v(g_i).
   Kenzo: a morphism to the unit complex (z-chcm) of degree -n *)
type cochain = Coch of chain_complex * int * (generator -> int)

(* the value of a cochain on a combination of degree n *)
let evaluate_cochain (Coch (_, n, v)) (x : combination) : int =
  let (Cmbn (m, terms)) = x in
  if m <> n then 0
  else
    List.fold_left (fun acc (a, g) -> add_int acc (multiply_int a (v g)))
      0 terms

(* the dot product of two sparse vectors; by recursion on their
   lengths *)
let rec dot_product (a : (int * int) list) (b : (int * int) list) : int =
  match a, b with
  | [], _ | _, [] -> 0
  | (i, x) :: a', (j, y) :: b' ->
    if i < j then dot_product a' b
    else if i > j then dot_product a b'
    else add_int (multiply_int x y) (dot_product a' b')

(* the unit vector e_i *)
let unit_vector (i : int) : (int * int) list = [(i, 1)]

(* the recursion of kernel_with_coordinates: items are the triples
   (u, w, u A) still to be treated, kernel the pairs (u, w) found with a
   zero row.  A row operation u_b += c u_a changes the coordinate w_a
   into w_a - c w_b.  Termination: by lexicographic induction on (the
   number of items with a nonzero row, the smallest absolute value of an
   entry in the column treated); the recursion is a tail call *)
let rec kernel_reduce
    (items : ((int * int) list * (int * int) list * (int * int) list) list)
    (kernel : ((int * int) list * (int * int) list) list)
  : ((int * int) list * (int * int) list) list =
  let (zero, nonzero) =
    List.partition (fun (_, _, r) ->
        match r with [] -> true | _ :: _ -> false) items in
  let kernel = List.map (fun (u, w, _) -> (u, w)) zero @ kernel in
  match nonzero with
  | [] -> kernel
  | (_, _, first) :: _ ->
    (* the smallest column with a nonzero entry (the rows are not
       empty), and in it the entry of smallest absolute value *)
    let j =
      List.fold_left (fun j (_, _, r) ->
          match r with (k, _) :: _ -> min j k | [] -> j)
        (match first with (k, _) :: _ -> k | [] -> 0) nonzero in
    (* the position of the item with the entry of smallest absolute
       value in column j *)
    let best =
      List.fold_left (fun best (q, (_, _, r)) ->
          let x = absolute_int (row_entry r j) in
          if x = 0 then best
          else
            match best with
            | Some (_, y) when y <= x -> best
            | _ -> Some (q, x))
        None (List.mapi (fun q item -> (q, item)) nonzero) in
    (match best with
     | None -> kernel
     | Some (p, _) ->
       let (ua, wa, ra) = List.nth nonzero p in
       let a = row_entry ra j in
       let others = List.filteri (fun q _ -> q <> p) nonzero in
       (* u_b += c u_a with c = - (b_j div a) for the other items; the
          coordinate w_a accumulates - c w_b *)
       let (others', wa') =
         List.fold_right (fun (ub, wb, rb) (acc, wa) ->
             let b = row_entry rb j in
             if b = 0 then ((ub, wb, rb) :: acc, wa)
             else
               let c = negate_int (quotient_int b a) in
               ((add_scaled_row ub c ua, wb, add_scaled_row rb c ra) :: acc,
                add_scaled_row wa (negate_int c) wb))
           others ([], wa) in
       if List.exists (fun (_, _, r) -> row_entry r j <> 0) others' then
         kernel_reduce ((ua, wa', ra) :: others') kernel
       else
         (* the item a is a pivot for column j: it is not in the
            kernel, and is set aside *)
         kernel_reduce others' kernel)

(* a basis of the kernel of the linear map x -> x A from Z^p to Z^q, for
   A given by its p sparse rows, with dual coordinates: a list of pairs
   (z, w) with z A = 0, the z part of a basis (u_1, ..., u_p) of Z^p,
   and w the coordinate along z with respect to that basis (so
   w . z = 1, w . z' = 0 for the other z', and w . u = 0 for the other
   u).  By integer row reduction, keeping the inverse of the change of
   basis (kernel_reduce), from the items (e_i, e_i, A_i). *)
let kernel_with_coordinates (rows : (int * int) list list)
  : ((int * int) list * (int * int) list) list =
  kernel_reduce
    (List.mapi (fun i r -> (unit_vector i, unit_vector i, r)) rows) []

(* the sparse vector v modulo m: its entries reduced to [0, m) and the
   zero entries left out (m > 0), or v itself (m = 0) *)
let reduce_vector_modulo (m : int) (v : (int * int) list)
  : (int * int) list =
  if m = 0 then v
  else
    List.filter_map (fun (i, x) ->
        let r = reduce_modulo m x in if r = 0 then None else Some (i, r))
      v

(* the product a b modulo m (m > 0, a and b in [0, m)), in [0, m); by
   recursion on b, which is halved, so that no intermediate value
   exceeds 2 m (no overflow for m <= max_int / 2) *)
let rec multiply_modulo (m : int) (a : int) (b : int) : int =
  if b <= 0 then 0
  else
    let h = multiply_modulo m a (quotient_int b 2) in
    let d = remainder_int (add_int h h) m in
    if remainder_int b 2 = 0 then d else remainder_int (add_int d a) m

(* the entry x + c y modulo m (m > 0, x, c and y in [0, m)), in
   [0, m), or exactly for m = 0 *)
let add_scaled_modulo (m : int) (x : int) (c : int) (y : int) : int =
  if m = 0 then add_int x (multiply_int c y)
  else remainder_int (add_int x (multiply_modulo m c y)) m

(* the row a + c b of two sparse rows modulo m (m > 0, the entries and c
   in [0, m)), with entries in [0, m), or exactly for m = 0 (then it is
   add_scaled_row); by recursion on the total length *)
let rec add_scaled_row_modulo (m : int) (a : (int * int) list) (c : int)
    (b : (int * int) list) : (int * int) list =
  match a, b with
  | _, [] -> a
  | [], (j, y) :: b' ->
    let v = add_scaled_modulo m 0 c y in
    if v = 0 then add_scaled_row_modulo m [] c b'
    else (j, v) :: add_scaled_row_modulo m [] c b'
  | (i, x) :: a', (j, y) :: b' ->
    if i < j then (i, x) :: add_scaled_row_modulo m a' c b
    else if i > j then
      let v = add_scaled_modulo m 0 c y in
      if v = 0 then add_scaled_row_modulo m a c b'
      else (j, v) :: add_scaled_row_modulo m a c b'
    else
      let v = add_scaled_modulo m x c y in
      if v = 0 then add_scaled_row_modulo m a' c b'
      else (i, v) :: add_scaled_row_modulo m a' c b'

(* the column j of a column transformation given as an association list
   of the columns: the empty row when j has none *)
let transform_column (t : (int * (int * int) list) list) (j : int)
  : (int * int) list =
  match List.assoc_opt j t with Some v -> v | None -> []

(* the recursion of diagonalize_with_columns: the rows still to be
   treated, the pivots (column, value) found so far in reverse order,
   and the columns t of the transformation, modulo m.  As diagonal_reduce
   in matrices.ml, whose termination argument applies (the rows do not
   depend on t); the recursion is a tail call *)
let rec column_reduce (m : int) (rows : (int * int) list list)
    (pivots : (int * int) list) (t : (int * (int * int) list) list)
  : (int * int) list * (int * (int * int) list) list =
  let rows =
    List.filter (fun r -> match r with [] -> false | _ :: _ -> true) rows in
  match smallest_entry rows with
  | None -> (List.rev pivots, t)
  | Some (_, _, p, j, a) ->
    let pivot_row = List.nth rows p in
    let others = List.filteri (fun q _ -> q <> p) rows in
    let others' =
      List.map (fun r ->
          let b = row_entry r j in
          if b = 0 then r
          else add_scaled_row r (negate_int (quotient_int b a)) pivot_row)
        others in
    if List.exists (fun r -> row_entry r j <> 0) others' then
      column_reduce m (pivot_row :: others') pivots t
    else
      (* the column operations col_k -= (c div a) col_j only change the
         pivot row, and T accordingly; modulo m the factor is taken in
         [0, m) *)
      let t' =
        List.fold_left (fun t (k, c) ->
            if k = j then t
            else
              let q = reduce_modulo m (negate_int (quotient_int c a)) in
              if q = 0 then t
              else
                (k, add_scaled_row_modulo m (transform_column t k) q
                      (transform_column t j))
                :: List.remove_assoc k t)
          t pivot_row in
      let reduced_row =
        List.filter_map (fun (k, c) ->
            if k = j then Some (k, c)
            else
              let r = remainder_int c a in
              if r = 0 then None else Some (k, r))
          pivot_row in
      match reduced_row with
      | [_] -> column_reduce m others' ((j, a) :: pivots) t'
      | _ -> column_reduce m (reduced_row :: others') pivots t'

(* a diagonalization of a matrix given by its rows, by row operations and
   column operations, with the column operations kept modulo m: the
   pivots (column, value) and the columns of the column transformation T
   modulo m (the column j of T as a sparse vector), such that R M T is
   zero except for the pivots, for some invertible R and some T that is
   congruent to the one returned modulo m (column_reduce, from the
   identity transformation).  For m = 0 the transformation is exact; for
   m = 1 only the pivots are computed.  The pivots do not depend on m *)
let diagonalize_with_columns (m : int) (Mtrx (columns, rows) : matrix)
  : (int * int) list * (int -> (int * int) list) =
  let (pivots, t) =
    column_reduce m rows []
      (List.init columns (fun j ->
           (j, reduce_vector_modulo m (unit_vector j)))) in
  (pivots, transform_column t)

(* the position of a generator in the list l, counted from k, if it is
   there; by recursion on l *)
let rec basis_position_loop (g : generator) (l : generator list) (k : int)
  : int option =
  match l with
  | [] -> None
  | h :: l' ->
    if equal_generator g h then Some k else basis_position_loop g l' (k + 1)

(* the position of a generator in a sorted basis, if it is there *)
let basis_position (basis : generator list) (g : generator) : int option =
  basis_position_loop g basis 0

(* an integer cocycle on E_n (as a sparse vector over the basis of E_n)
   that vanishes on the boundaries and is onto Z on the cycles, when
   H_n(E) is free and not zero; the boundaries are the rows of the
   matrix of d_(n+1).  The kernel Z_n of d_n is computed with
   coordinates, the boundaries are written in them, and a column of the
   diagonalization of that matrix that is not a pivot column gives the
   cocycle.  When H_n(E) is free, all pivots are units, so that column
   exists exactly when H_n(E) is not zero (Invalid_argument otherwise) *)
let free_cocycle (e : effective_chain_complex) (n : int)
    (boundaries : (int * int) list list) : (int * int) list =
  let (Mtrx (_, dn_rows)) = differential_matrix e n in
  let kernel = kernel_with_coordinates dn_rows in
  let k = List.length kernel in
  let boundary_rows =
    List.map (fun v ->
        List.filter_map (fun (i, (_, w)) ->
            let x = dot_product w v in if x = 0 then None else Some (i, x))
          (List.mapi (fun i z -> (i, z)) kernel))
      boundaries in
  let (pivots, t) = diagonalize_with_columns 0 (Mtrx (k, boundary_rows)) in
  match
    List.filter (fun j -> not (List.mem_assoc j pivots))
      (List.init k (fun j -> j))
  with
  | [] -> invalid_arg "cohomology_class: the homology is zero"
  | j :: _ ->
    (* the cocycle sum_i T[i][j] w_i *)
    List.fold_left (fun acc (i, x) ->
        let (_, w) = List.nth kernel i in add_scaled_row acc x w)
      [] (t j)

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
   smith_homology_group does (or for m > max_int / 2).  A free class
   is computed exactly, and can overflow on matrices with large
   entries.  Returns (m, c), with the values of c in [0, m) for m > 0;
   raises Invalid_argument when H_n(E) = 0.  Kenzo: chml-clss *)
let cohomology_class (e : effective_chain_complex) (n : int)
  : int * cochain =
  let c = effective_complex e in
  let bn = basis e n in
  let boundaries = differential_matrix e (n + 1) in
  let (Mtrx (_, boundary_rows)) = boundaries in
  let (pivots, _) = diagonalize_with_columns 1 boundaries in
  let torsion =
    List.sort (fun (_, a) (_, b) -> compare_int a b)
      (List.filter_map (fun (j, a) ->
           let a = absolute_int a in if a > 1 then Some (j, a) else None)
          pivots) in
  let (m, cocycle) =
    match torsion with
    | (j, m) :: _ ->
      let (_, t) = diagonalize_with_columns m boundaries in (m, t j)
    | [] ->
      (* the rank of H_n(E), as in smith_homology_group *)
      if List.length bn - matrix_rank (differential_matrix e n)
         - List.length pivots = 0
      then invalid_arg "cohomology_class: the homology is zero"
      else (0, free_cocycle e n boundary_rows) in
  (m, Coch (c, n, fun g ->
       match basis_position bn g with
       | Some i -> row_entry cocycle i
       | None -> invalid_arg "cohomology_class: not a generator"))
