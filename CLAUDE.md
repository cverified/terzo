# Kenzo in pure OCaml

## The project

This is a clean reimplementation of the basic functionality of Kenzo, the
Common Lisp system for constructive algebraic topology (effective homology)
by Francis Sergeraert and collaborators.  The goals, in order of importance:

1. **Purely functional OCaml.**  The code will later be ported to Rocq
   and/or Lean, so it must be written in the common subset of the three
   languages (see "Purity rules" below).
2. **Meaningful types.**  Every type should denote a mathematical object
   (a chain complex, a simplicial set, a reduction, an abelian group, ...),
   and should be chosen so that once dependent types are available it can
   be embellished in a meaningful way: generators indexed by degree,
   invariants such as `d o d = 0` added as proof fields, preconditions such
   as "1-reduced" added as hypotheses.  Lisp Kenzo's types (`gnrt = any`,
   `intr-mrph = function`, keyword tags such as `:locally-effective`) are
   _not_ the model.
3. **Meaningful functions.**  Every function should be a mathematical
   construction or a step in a proof (the perturbation lemmas, the
   Eilenberg-Zilber reduction, the twisted product, ...), with a name that
   says so.  No functions that exist only for Lisp-specific bookkeeping.
4. **Caching as a separate concern.**  Kenzo relies on caching the values
   of morphisms on generators.  Here caching has to be done without mutable
   state, and must be extensionally invisible: removing it should never
   change a result, only the running time.
5. **Kenzo's results.**  The same homology and homotopy groups as Lisp
   Kenzo, in reasonable time.

`REMARKS.md` holds the design reflections: the analysis of Kenzo, the
choices made, and the open questions.  Read it before designing anything,
and update it when a design decision is made or revised.

## Reference material

- The current Lisp Kenzo is the repackaged version by Gerd Heber, cloned in
  `/usr/local/git/kenzo` (ASDF system `kenzo`, version 1.1.9, package
  `cat-9`).  The sources in `src/kenzo-9` are the reference; they include
  the discrete vector field code (`chain-complexes-dvf.lisp`,
  `fibrations-dvf.lisp`, `classifying-spaces-dvf.lisp`, `new-smith.lisp`).
  `src/kenzo-7` is the classic 1.1.7 code, which is easier to read.
- The Kenzo handbook is `/usr/local/git/kenzo/doc/Kenzo-Doc.pdf`; the
  Jupyter notebooks in `/usr/local/git/kenzo/examples` contain worked
  examples with outputs, one per handbook chapter.
- An old copy of Kenzo 1.1.7 is in `/usr/local/xb27/old/src/Kenzo-1`.
- Never copy Lisp Kenzo or other tools into this repository, and never
  install software: the user installs things globally themselves (sources
  in `/usr/local/src`, git clones in `/usr/local/git`, packages with apt).
  Give the user the commands instead.

## Lisp Kenzo as a test oracle

SBCL is installed (`/bin/sbcl`).  In the 1.1.9 code some type declarations
are wrong (for instance `G-CS-ISOF` and `EZ-ISOF` return plain functions
where `MORPHISM` is declared), which makes the discrete vector field code
fail under SBCL's default safety; compile with `(safety 0)` to avoid this.
Put the compiled files in the scratchpad, not in `~/.cache` and certainly
not in `/usr/local/git/kenzo` (which is read-only for Claude anyway):

```lisp
(require :asdf)
(proclaim '(optimize (safety 0)))
(asdf:initialize-output-translations
 '(:output-translations
   (t ("/path/to/scratchpad/fasl/" :implementation :**/ :*.*.*))
   :ignore-inherited-configuration))
(push #p"/usr/local/git/kenzo/" asdf:*central-registry*)
(asdf:load-system :kenzo)
(in-package :cat-9)
(setf *results-verbose* nil)
(homology (loop-space (sphere 3)) 0 5)
```

Run it with `sbcl --non-interactive --no-userinit --load file.lisp`, and
filter the output on `Homology in dimension` and `Component`.  Example
values that were checked this way: H\_n(Omega S^3) = Z for even n and 0
for odd n, and pi\_4(S^3) = Z/2 (via `chml-clss`, `z-whitehead`,
`fibration-total` and `homology`).  When a result of this implementation is
tested against Kenzo, record the Kenzo value in the test, with a comment
saying it came from Lisp Kenzo.

## Toolchain

- OCaml 4.14.0 with dune 3.20 (the active opam switch is `rocq.9.0.0`;
  the `4.14.0` switch has the same compiler).  Build with `dune build`,
  test with `dune test`.
- Only the standard library, plus Zarith for integer coefficients (see
  `REMARKS.md`).  No ppx, no other packages, unless the user agrees.
- For the later ports: Rocq 9.0.0 (`rocq`, in the opam switch) and
  Lean 4 (through `elan`, `~/.elan/bin/lean`).

## Purity rules

The code must be translatable to Rocq and Lean without restructuring.

- No `ref`, no `mutable` record fields, no `Array`/`Bytes`/`Hashtbl`
  mutation, no `Random`, no global state, no I/O outside the executables
  and tests.
- `Lazy.t` is allowed, but only behind the memoization interface (one
  module), because it is semantically pure and corresponds to Lean's
  `Thunk`.
- No objects, no polymorphic variants, no labelled or optional arguments in
  the core library, no `Obj`, no polymorphic comparison (`compare`, `=`,
  `<`, `Hashtbl.hash`) on values whose type is a type variable: orders and
  equalities are passed explicitly, as Kenzo's `cmpr` is.
- Prefer records of functions to functors and first-class modules (records
  map directly to Rocq records and Lean structures).  GADTs and existential
  types are allowed where a dependent type is the real meaning; comment on
  what the dependent version would be.
- Exceptions only for violated preconditions (which become hypotheses in
  the dependently typed version), never for control flow.  Partial
  functions say so in their comment.
- Recursion should terminate for a reason that can be stated: say in a
  comment what decreases (degree, filtration, length of a list).  For
  "iterate until zero" loops such as the perturbation series, make the
  bound explicit (see `REMARKS.md`).

## Coding conventions

- Lines as close to 79 characters as possible without going over, 2-space
  indentation, no tabs, no trailing spaces.
- No compiler warnings and no errors: keep dune's default (dev profile)
  warning settings, which turn warnings into errors.
- Use full, mathematical names (`differential`, `face`, `degeneracy`,
  `reduction`, `homotopy_equivalence`, `loop_space`, `twisted_product`)
  rather than Kenzo's four-letter abbreviations (`dffr`, `dgop`, `rdct`,
  `hmeq`, ...).  When a function corresponds to a Kenzo function, mention
  the Kenzo name and file in its comment, so the two can be compared.
- Every `.ml` file has an `.mli` file; the `.mli` comments state the
  mathematical meaning and the invariants (the future proof obligations).
- Tests check the invariants on samples (`d o d = 0`, `f g = id`,
  `f h = 0`, `h g = 0`, `h h = 0`, `d h + h d = id - g f`, face and
  degeneracy identities) as well as final results (homology groups).

## Git

- Commit every time you interact with the user, both before and after the
  work, with a meaningful message.
- After a commit, `git status` should report a clean working tree; build
  products are kept out by `.gitignore`.
