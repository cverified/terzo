# Terzo, and its formalization in HOL Light

Terzo is a reimplementation, in purely functional OCaml, of the basic
functionality of Kenzo, the Common Lisp system for constructive algebraic
topology (effective homology) by Francis Sergeraert and his collaborators.
Next to it is a HOL Light text with the same definitions, and proofs that
these compute homology: for every space that Terzo builds, the group that
it returns is isomorphic to the homology of the normalized chain complex
of its simplicial set, and for finite simplicial complexes that is the
singular homology of the polyhedron.

Not proved is that the simplicial sets for loop spaces and classifying
spaces model the topological spaces of those names, and that the groups
returned by `homotopy_group` are homotopy groups.  For the latter the
theorem is that the result, if the computation ends, is a homology group
of a stage of the Whitehead tower; that this is the homotopy group is
classical mathematics (the exact sequence of a fibration and the theorem
of Hurewicz) that is not formalized here.

## Contents

- `terzo-ocaml/`: Terzo, a dune project (`README.md` there says how to
  build, test and use it).
- `terzo-hol-light/`: the HOL Light text and the proofs (`README.md`
  there has the theorems, the rules of the two texts, and how to check
  them).
- `doc/`: the documents, built with `pdflatex` (the links are to the
  PDFs of the latest [release][releases]):
  - [`tutorial.tex`][tutorial]: a short introduction to Terzo through
    examples;
  - [`manual.tex`][manual]: the user's manual of Terzo;
  - [`paper.tex`][paper]: a paper about the formalization;
  - [`blueprint.tex`][blueprint] with `bp-*.tex`: every definition and
    statement of the formalization, with the proofs that the formal
    proofs follow;
  - [`design.tex`][design]: the design of Terzo.
- `Makefile`: `make pdf` builds the documents, `make examples` runs
  the examples of the manual and the tutorial again, and `make check`
  runs all the checks.

## Checking

    cd terzo-ocaml && dune build && dune test
    terzo-hol-light/tools/check.sh tests

The second command needs HOL Light (its `hol.sh`, or the command in the
variable `HOL`) and takes about 20 minutes.

## License

BSD 2-clause, see `LICENSE`.

[releases]: https://github.com/cverified/terzo/releases
[tutorial]: https://github.com/cverified/terzo/releases/latest/download/tutorial.pdf
[manual]: https://github.com/cverified/terzo/releases/latest/download/manual.pdf
[paper]: https://github.com/cverified/terzo/releases/latest/download/paper.pdf
[blueprint]: https://github.com/cverified/terzo/releases/latest/download/blueprint.pdf
[design]: https://github.com/cverified/terzo/releases/latest/download/design.pdf
