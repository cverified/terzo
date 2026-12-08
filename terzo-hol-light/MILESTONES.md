# Finished milestones

One line per milestone: when, what, and how long its text takes to load
with `hol-check` (in a clone of the kept session with the libraries).
The four were done together, from 2026-12-03 17:50 to 22:35, by Claude
(Opus 5.5) with up to three subagents, from the blueprint.

- **M0** (2026-12-03 22:35): the OCaml changes (names, negative
  dimensions, `simplicial_complexes.ml`, lifted local recursions), the
  definitions of the port (`ml/port/`, 14 files, 2,170 lines),
  `tools/parallel.py` and the tests by evaluation (`tests/run.ml`, all
  pass, 4 minutes).
- **M1** (2026-12-03 22:35): `TERZO_COMPLEX_HOMOLOGY`; `proof/basics.ml`
  to `proof/smith_homology.ml`, 7,160 lines; loads in 44 s.
- **M2** (2026-12-03 22:35): `TERZO_EFFECTIVE_SPACE_HOMOLOGY` and
  `TERZO_FINITE_SPACE_HOMOLOGY` (spheres, Moore spaces, `delta`,
  `complex_space`); `proof/simplicial.ml` and `proof/finite.ml`, 1,970
  lines; M1 and M2 together load in 48 s.
- **M3** (2026-12-03 22:35): `SIMPLICIAL_EQ_SINGULAR` and
  `TERZO_SINGULAR_HOMOLOGY`; `proof/vertex_complexes.ml` to
  `proof/singular.ml`, 5,810 lines; `ml/terzo.ml` (everything) loads in
  68 s.  Examples in `tests/examples.ml` (H_0, H_1, H_2 of the boundary
  of the tetrahedron, H_1 of the projective plane is Z/2; 2 minutes).
- **M4** (2026-12-04 00:25, from 2026-12-03 22:36): `TERZO_SPACE_HOMOLOGY`
  and `IS_SPACE_*`, the validity of reductions, equivalences, the
  basic, easy and special perturbation lemmas, cones, bicones and
  tensor products; `port/cones.ml`, `port/bicones.ml` and
  `port/tensor_products.ml` (370 lines, with evaluation tests),
  `proof/reductions.ml` to `proof/tensor_products.ml`, 6,880 lines;
  `ml/terzo.ml` (everything) loads in 92 s.
- **M5** (2026-12-04 12:05, from 2026-12-04 00:30):
  `VALID_PRODUCT_SET`, `VALID_EILENBERG_ZILBER` and
  `IS_SPACE_PRODUCT_SPACE`, by monotone maps acting on simplices and
  bivariate operators (`doc/bp-m5.tex`; Terzo changed by rule 8, timings
  unchanged); `port/cartesian_products.ml` (280 lines, with evaluation
  tests; `tests/run.ml`, 43 tests, all pass, 4 minutes),
  `proof/monotone.ml` to `proof/cartesian_products.ml`, 12,370 lines;
  `ml/terzo.ml` (everything) loads in 130 s.
- **M6** (2026-12-07 00:10, from 2026-12-06 23:05):
  `VALID_TWISTED_PRODUCT`, `VALID_TWISTING_PERTURBATION`,
  `VALID_TWISTED_EILENBERG_ZILBER` and `IS_SPACE_FIBRATION_TOTAL_SPACE`
  (for a twisting that is trivial on 1-simplices), by the lists that end
  with a step and two filtrations (`doc/bp-m6.tex`, refereed);
  `port/simplicial_groups.ml` and `port/twisted_products.ml` (230 lines,
  with evaluation tests; `tests/run.ml`, 49 tests, all pass, 5 minutes),
  `proof/simplicial_groups.ml` to `proof/twisted_products.ml`, 5,440
  lines; `ml/terzo.ml` (everything) loads in 153 s.
- **M7** (2026-12-07 13:45, from 10:57): `VALID_NERVE_GROUP`,
  `VALID_CLASSIFYING_SET`, `VALID_CLASSIFYING_GROUP`,
  `IS_SPACE_CLASSIFYING_SPACE` and `IS_SPACE_EILENBERG_MACLANE_SPACE`
  (for a reduced group whose space has `degree_one_cycles` on its top,
  which the nerves have and the classifying space gives back), by
  presentations with the classical faces and degeneracies, the
  linearity of the Eilenberg-Zilber maps over `C(G)` and two special
  perturbation lemmas (`doc/bp-m7.tex`, refereed);
  `port/algebras.ml` to `port/eilenberg_maclane_spaces.ml` (880
  lines, with evaluation tests; `tests/run.ml`, 69 tests, all pass, 5
  minutes), `proof/presentations.ml` to
  `proof/eilenberg_maclane_spaces.ml`, 21,900 lines; `ml/terzo.ml`
  (everything) loads in 240 s.
- **M8** (2026-12-08 00:06, from 2026-12-07 16:03): `VALID_LOOP_GROUP`,
  `VALID_CANONICAL_TWISTING`, `VALID_SIMPLICIAL_COALGEBRA`,
  `VALID_COBAR`, `VALID_COBAR_EFHM`, `IS_SPACE_LOOP_SPACE` and
  `IS_SPACE_ITERATED_LOOP_SPACE` (for `m`-reduced spaces, which the
  loop space takes to `(m - 1)`-reduced ones:
  `REDUCED_SPACE_ITERATED_LOOP_SPACE`), by the group of reduced words,
  the presentations of M7, the contraction of `X x_tau G X` by the
  crossed homomorphism `h_hat` and the slants of the coaction
  (`doc/bp-m8.tex`, refereed); a bug of Terzo repaired (the test of
  the contraction for the base point); `port/loop_groups.ml` to
  `port/loop_spaces.ml` (1,110 lines, with evaluation tests;
  `tests/run.ml`, 99 tests, all pass), `proof/free_groups.ml` to
  `proof/loop_spaces.ml`, 25,600 lines; `ml/terzo.ml` (everything)
  loads in 316 s.
- **M9** (2026-12-08 17:00, from 10:40): `COHOMOLOGY_CLASS`,
  `COCYCLE_ELEMENT`, `VALID_WHITEHEAD_TWISTING`, `WHITEHEAD_COCYCLE`,
  `IS_SPACE_WHITEHEAD_STAGE` and `TERZO_HOMOTOPY_GROUP` (partial
  correctness: if the climb reaches a stage, it is a space and the
  group is its `H_k`), by the invariants of the row and column
  reductions, the head cochain and the recursion of `cocycle_simplex`
  through the cone of M7, and the universal twisting (`doc/bp-m9.tex`,
  refereed); `port/cohomology.ml` and `port/whitehead.ml` (450 lines,
  with evaluation tests; `tests/run.ml`, 123 tests, all pass),
  `proof/cohomology.ml` to `proof/whitehead.ml`, 10,500 lines;
  `ml/terzo.ml` (everything) loads in 366 s.
