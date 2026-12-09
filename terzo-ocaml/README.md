# Terzo 1.0

Terzo is a reimplementation, in purely functional OCaml, of the basic
functionality of Kenzo, the Common Lisp system for constructive algebraic
topology (effective homology) by Francis Sergeraert and his collaborators.
It computes the homology of spheres, Moore spaces, finite simplicial sets
and complexes, Cartesian products, loop spaces, classifying spaces and
Eilenberg-MacLane spaces, and homotopy groups of simply connected spaces
through the Whitehead tower.  The name is Italian for "third": after EAT
and Kenzo, this is the third system of the family.

## Documentation

In the directory `doc` next to this one (built with `pdflatex`):

- `tutorial.pdf`: a short introduction through examples;
  `tutorial.ml` has all its input, to be run in the toplevel.
- `manual.pdf`: the user's manual, with a reference of all
  functions.

## Requirements

OCaml 4.14 or later and dune 3.0 or later.  Terzo uses only the
standard library.

## Building and testing

    dune build
    dune test

## The toplevel

From this directory,

    ocaml -short-paths -init top.ml

loads Terzo and opens all its files.  For example:

    # space_homology (loop_space (sphere 3)) 4;;
    - : abelian_group = Ab (1, [])

## Benchmarks

    dune build --profile release
    ./_build/default/bench/bench.exe omega2-s3 0 8
    ./_build/default/bench/bench.exe pi s3 6

compute `H_0` to `H_8` of the double loop space of `S^3`, and
`pi_6(S^3)`, with CPU times.

## Using Terzo in a program

`dune install` installs the library `terzo`; a dune project then uses
it with `(libraries terzo)`.

## License

BSD 2-clause, see `LICENSE`.
