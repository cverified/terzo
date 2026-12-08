# Open questions

Only questions that are not yet settled are kept here; decisions are in
`CLAUDE.md`, and questions to be settled by measuring are listed under
"Experiments" there.

## Overflow in the cohomology class (Claude, 2026-12-08)

Left open by Freek on 2026-12-08: to be decided later.

Found by a referee of the blueprint of the Whitehead tower
(`doc/bp-whitehead.tex`, Remark "Overflow").  `cohomology_class` can
raise `Overflow` where `smith_homology_group` does not:
`diagonalize_with_columns` keeps the columns of the column
transformation, and `kernel_with_coordinates` the dual coordinates, and
neither is ever reduced, while the entries of the rows are.  On a matrix
of 7 rows and 7 columns with entries of absolute value at most 30,
`diagonal_entries` gives 1, 1, 1, 1, 1, 6, 102379704 and
`diagonalize_with_columns` raises `Overflow`; of 4000 random matrices
with up to 9 rows and columns of that kind, 28 and 16 overflowed.  It
has not happened on the complexes of the tests and the benchmarks.  An
overflow is a failed computation, not a wrong result, so nothing is
wrong; the question is whether to do something:

- leave it (the default: the matrices of the tower are sparse with
  small entries);
- reduce the kept vectors (the columns of `T` modulo the pivots that
  are found, the coordinates modulo the kernel), which changes the
  cocycle that is returned to another one of the same class, and has
  to be measured against the benchmarks (the rule that the
  formalization never makes Terzo slower does not apply, since this
  is not for the formalization, but the blueprint and the HOL Light
  proofs follow the present recursions).

## Termination of `homotopy_group` (Claude, 2026-12-08)

Left open by Freek on 2026-12-08: to be decided later.

Also from the blueprint of the Whitehead tower.  `homotopy_group sx k`
checks that `H_1 = 0`, but not that `X` is connected, and its comment
asks for a simply connected space.  For a space that is not connected
the climb need not end: for the boundary of a tetrahedron with a fifth,
isolated vertex (`complex_space [[0;1;2];[0;1;3];[0;2;3];[1;2;3];[4]]`,
homology `Z^2`, 0, `Z`, 0) the stage in degree 2 has `H_1 = Z`, and
further stages in degree 3 leave `H_3 = Z` and make `H_2` grow.  The
theorem of the port (`TERZO_HOMOTOPY_GROUP`) has the hypothesis that the
climb reaches a stage, so it is not affected.  The question: should
`homotopy_group` also raise `Invalid_argument` when `H_0` is not `Z`?
It is one more homology group in degree 0 for each call.
