# Open questions

Only questions that are not yet settled are kept here; decisions are in
`CLAUDE.md`.

## For the user

1. **Which ecosystem should the Rocq version fit?**  "Mathlib's
   ecosystem" is Lean's.  Is the intention that the Rocq version follows
   Mathlib's conventions (so that a Lean port, or a comparison with
   Mathlib's `HomologicalComplex` and `SSet`, stays easy), or was the
   Rocq library Mathematical Components meant?  This affects the
   conventions to anticipate: MathComp works with `eqType`/`finType`,
   boolean reflection, and Hierarchy Builder structures; Mathlib with type
   classes, `ComplexShape` and functorial simplicial sets.

## Technical, to be found out while implementing

2. **Degree indexing in the dependently typed version.**  With
   `C : Z -> Type`, a map of degree `k` is a family
   `C n -> Free (D (n + k))`, and `D (n + k)` and `D m` with `m = n + k`
   are not convertible.  The alternatives are dependent casts, or maps
   between all pairs of degrees `i j` that may only be nonzero when a
   relation holds (Mathlib's `ComplexShape`).  Depends on question 1;
   to be decided when the port starts.  The OCaml code (explicit `int`
   degrees) should not prevent either.

3. **Nilpotency bounds for perturbations.**  The design requires each
   perturbation to carry a bound on the number of nonzero terms of the
   series `sum (-h delta)^i`.  For the twisted Eilenberg-Zilber theorem the
   filtration by the base degree gives it, and for bar and cobar the length
   of the words; whether every use in stages 4 to 6 has such a simple
   bound still has to be checked against the Kenzo code
   (`effective-homology.lisp`, `fibrations.lisp`, `lp-space-efhm.lisp`,
   `cl-space-efhm.lisp`).

4. **Memory without cache eviction.**  Lazy memo tries never forget, while
   Kenzo discards cheap results when there are more than `10^5`.  Whether
   scoping caches to one computation is enough for the larger
   computations of stage 6 (`pi_6(S^3)`) will only become clear then.

5. **Are the classical formulas fast enough?**  Kenzo 1.1.9 switched to
   discrete vector field reductions for Eilenberg-Zilber and `K(pi, n)`
   because they are much faster.  If stage 6 is impractical with the
   classical Eilenberg-Zilber and bar constructions, the vector field
   reductions have to move into the basic scope.

6. **Performance of a pure sparse Smith normal form** on the effective
   complexes of stage 6 (hundreds to thousands of generators per degree),
   compared with Kenzo's mutable `new-smith.lisp`.
