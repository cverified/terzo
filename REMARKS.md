# Open questions

Only questions that are not yet settled are kept here; decisions are in
`CLAUDE.md`.  All of these are technical, to be found out while
implementing.

1. **Lists or arrays, and performance compared with Kenzo.**  The data is
   lists (combinations, matrices as lists of rows).  Arrays used without
   mutation might be faster for the Smith normal form, but HOL Light has
   no arrays (Rocq has primitive persistent arrays).  How a pure sparse
   Smith normal form performs on the effective complexes of stage 6
   (hundreds to thousands of generators per degree), compared with
   Kenzo's mutable `new-smith.lisp`, and how the whole system compares
   with Lisp Kenzo in running time, are interesting in themselves and
   decide whether arrays are needed.

Experiment.  Lists are more ocamlly, but arrays might be more efficient.

2. **Nilpotency bounds for perturbations.**  The design requires each
   perturbation to carry a bound on the number of nonzero terms of the
   series `sum (-h delta)^i`.  For the twisted Eilenberg-Zilber theorem the
   filtration by the base degree gives it, and for bar and cobar the length
   of the words; whether every use in stages 4 to 6 has such a simple
   bound still has to be checked against the Kenzo code
   (`effective-homology.lisp`, `fibrations.lisp`, `lp-space-efhm.lisp`,
   `cl-space-efhm.lisp`).

Yes, follow the Kenzo code.  Maybe put the bound in the datatype?

3. **Memory without cache eviction.**  Lazy memo tries never forget, while
   Kenzo discards cheap results when there are more than `10^5`.  Whether
   scoping caches to one computation is enough for the larger
   computations of stage 6 (`pi_6(S^3)`) will only become clear then.

Maybe instead of the default ocaml memoization, make a memoization
with eviction layer, that is plug compatible?  But first see how
far you get without.

4. **Are the classical formulas fast enough?**  Kenzo 1.1.9 switched to
   discrete vector field reductions for Eilenberg-Zilber and `K(pi, n)`
   because they are much faster.  If stage 6 is impractical with the
   classical Eilenberg-Zilber and bar constructions, the vector field
   reductions have to move into the basic scope.

Again: experiment.

5. **The exact datatypes.**  The split into `simplex`, `abstract_simplex`
   and `generator` (and their constructors) is a sketch.  To be settled:
   whether simplicial-set generators and chain-complex generators really
   are best as separate types (the cone and tensor constructions only
   exist on the chain level, products and loops on the simplicial level),
   how Kenzo's special representations (`K(Z, 1)` as lists of integers,
   the circle, `Delta` as bitmasks) map onto constructors, and whether the
   coefficients of combinations stay native integers when `Z/2`
   coefficients are anticipated.

Would it help to briefly switch you to fable/xhigh for some
thinking, and then back to opus/high for the implmentation?

6. **Membership predicates.**  Kenzo has no test "is this a generator of
   this complex in this degree"; the design adds one, because it is the
   set `C_n` that the proofs talk about.  It is easy for the basic
   constructions, but for loop spaces (reduced words) and twisted products
   it needs care, and it must stay cheap enough to use in tests.

I guess so.

7. **Integer overflow.**  Kenzo uses `fixnum` coefficients and in practice
   that suffices.  Where overflow checks are needed beyond the Smith normal
   form (for instance in long perturbation series) is to be seen.

So how to detect this?
