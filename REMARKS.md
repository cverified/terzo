# Open questions

Only questions that are not yet settled are kept here; decisions are in
`CLAUDE.md`, and questions to be settled by measuring are listed under
"Experiments" there.

1. **Private types for data with an invariant?**  OCaml does not
   distinguish a type abbreviation from the type it abbreviates, so
   `degeneracy`, `abstract_simplex` and the pairs in the design are not
   protected by the type checker (see "Constructors are checked,
   abbreviations are not" in `CLAUDE.md`).  There are two ways to get the
   distinction, both tried in the toplevel:

   - A single constructor: `type degeneracy = Degeneracy of int list`.
     Distinguished, no run-time cost with `[@@unboxed]`, but the
     constructor is there when writing and when printing:
     `Degeneracy [2; 0]`.
   - A private type in a module signature:
     `type degeneracy = private int list`, or
     `type combination = private { degree : int; terms : ... }`.
     Distinguished, and it prints exactly like the plain data, without a
     constructor.  Values can be read and (for records and variants)
     pattern matched, but only the module's own functions can create
     them, so those functions can guarantee the invariant.  A private
     abbreviation needs a coercion `(d :> int list)` to be used as a list.
     In the proof assistants this corresponds to a subset type: a type
     defined by a predicate in HOL Light, a record with a proof or a
     `sig` type in Rocq.

   The price of a private type is that the data can no longer be written
   as a literal: `{degree = 1; terms = [...]}` becomes a function call
   that sorts and merges the terms, and all code that builds such values
   efficiently has to live in that one module (a small kernel, like `thm`
   in HOL Light, except that everybody can look inside).

   Proposal: make `combination` private, because its invariant (sorted,
   merged, no zero coefficients) does not depend on the complex, a function
   can always establish it, and an unsorted combination is a bug that
   gives wrong sums without any error.  Leave `degeneracy`,
   `abstract_simplex` and the pairs as plain abbreviations, and `simplex`
   and `generator` as ordinary variants, so that simplices and generators
   can still be typed in as data.  The alternative is to keep everything
   as it is now (nothing private).
