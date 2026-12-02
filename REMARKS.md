# Open questions

Only questions that are not yet settled are kept here; decisions are in
`CLAUDE.md`, and questions to be settled by measuring are listed under
"Experiments" there.

1. **The exact datatypes.**  The split into `simplex`, `abstract_simplex`
   and `generator` (and their constructors) is a sketch.  To be settled:
   whether simplicial-set generators and chain-complex generators really
   are best as separate types (the cone and tensor constructions only
   exist on the chain level, products and loops on the simplicial level),
   how Kenzo's special representations (`K(Z, 1)` as lists of integers,
   the circle, `Delta` as bitmasks) map onto constructors, and whether the
   coefficients of combinations stay native integers when `Z/2`
   coefficients are anticipated.  This is the decision with the most
   long-term impact (the ports depend on it), so it deserves a separate
   design pass that goes through the generator representations of every
   Kenzo construction in stages 1 to 6 before the code is written.
