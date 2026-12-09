# Terzo, and its formalization in HOL Light

Terzo is a reimplementation, in purely functional OCaml, of the basic
functionality of Kenzo, the Common Lisp system for constructive algebraic
topology (effective homology) by Francis Sergeraert and his collaborators.
Next to it is a HOL Light text with the same definitions, and proofs that
these compute homology: for every space that Terzo builds, the group that
it returns is isomorphic to the homology of the normalized chain complex
of its simplicial set, and for finite simplicial complexes that is the
singular homology of the polyhedron.

## Contents

- `terzo-ocaml/`: Terzo, a dune project (`README.md` there says how to
  build, test and use it).
- `terzo-hol-light/`: the HOL Light text and the proofs (`README.md`
  there has the theorems, the rules of the two texts, and how to check
  them).
- `doc/`: the documents, built with `pdflatex`:
  - `tutorial.tex`: a short introduction to Terzo through examples;
  - `manual.tex`: the user's manual of Terzo;
  - `paper.tex`: a paper about the formalization;
  - `blueprint.tex` with `bp-*.tex`: every definition and statement of
    the formalization, with the proofs that the formal proofs follow;
  - `design.tex`: the design of Terzo.
- `CLAUDE.md` and `terzo-hol-light/CLAUDE.md`: the instructions with
  which Terzo and its formalization were made (by Claude, through Claude
  Code), and the record of the design decisions and the measurements;
  the documents above cite them.
- `Makefile`: `make pdf` builds the documents, `make dist` the two
  distributions (Terzo alone, and everything).

## Checking

    cd terzo-ocaml && dune build && dune test
    terzo-hol-light/tools/check.sh tests

The second command needs HOL Light (its `hol.sh`, or the command in the
variable `HOL`) and takes about 20 minutes.

## License

BSD 2-clause, see `LICENSE`.
