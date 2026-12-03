# Open questions

Only questions that are not yet settled are kept here; decisions are in
`CLAUDE.md`, and questions to be settled by measuring are listed under
"Experiments" there.

## The HOL Light port (Claude, 2026-12-03)

The goals are decided and in `CLAUDE.md`; the outline of the work is
`terzo-hol-light/PLAN.md`.  Three choices in it are Claude's and wait
for a yes or a no; the work can start without them, since each has a
default.

- **The new names** for the four functions whose names HOL Light has
  already: `smith_homology_group`, `delta` (and `delta_set`),
  `product_set`, `simplicial_product` (with `simplicial_inverse` and
  `simplicial_unit`).  They change the OCaml text.
- **The order**: the bridge to singular homology (M3) comes before the
  perturbation lemmas (M4), because it needs only the linear algebra
  and gives the first complete theorem; your message had it after "Terzo
  computes simplicial homology".
- **How far the first goal goes now.**  The plan has it for all of
  Terzo, up to the Whitehead tower (M4 to M9), with a decision of yours
  before each of M6 to M9, which have no machine checked precedent.  If
  "finite complexes are enough for now" was meant for the first goal
  too, the work stops after M3.
