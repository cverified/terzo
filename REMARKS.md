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

Mathlib always sounds very top heavy to me, I'm a bit
surprised it's that popular.  I would like things to be _simple,_
_clean,_ well, "lean", with the data just being the data, lists
of lists of ints (not bignum ints, just the 31 bit variant),
or maybe arrays of arrays or something like that, if it's more
efficient.  But I'd like the data to print in a readable way,
like the real Kenzo actually, even without a #install_printer.

Also, on second thought I might want it to be portable to
HOL Light/Candle too, so it should fit with that library well
too.

So conversions to/from the Mathlib abstractions is fine,
but clarity and simplicity is more important.

## Technical, to be found out while implementing

2. **Degree indexing in the dependently typed version.**  With
   `C : Z -> Type`, a map of degree `k` is a family
   `C n -> Free (D (n + k))`, and `D (n + k)` and `D m` with `m = n + k`
   are not convertible.  The alternatives are dependent casts, or maps
   between all pairs of degrees `i j` that may only be nonzero when a
   relation holds (Mathlib's `ComplexShape`).  Depends on question 1;
   to be decided when the port starts.  The OCaml code (explicit `int`
   degrees) should not prevent either.

So in HOL Light there are no dependent types, so it should
not depend on that, but having a chain complex be a map of
something like forall n : Z, C n, yes, that makes sense.
(Or maybe I'm confusing levels here.  But something like
that.)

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

Yes, performance comparisons like this will be very interesting.
