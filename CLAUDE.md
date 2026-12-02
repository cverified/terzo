# Kenzo in pure OCaml

## The project

This is a clean reimplementation of the basic functionality of Kenzo, the
Common Lisp system for constructive algebraic topology (effective homology)
by Francis Sergeraert and collaborators.  The goals, in order of importance:

1. **Purely functional OCaml.**  The code will later be ported to Rocq
   and to HOL Light (and so Candle), so it must be written in the common
   subset of OCaml, Rocq and HOL Light (see "Purity rules" below).  The
   Rocq version should be mostly self-contained (little use of libraries
   beyond the standard library).  Conversions to and from the abstractions
   of the large libraries (Mathlib's `HomologicalComplex`, `SSet`, ...) are
   welcome, but clarity and simplicity come first.
2. **Simple, clean data.**  The data is just the data: records, variants,
   lists and native integers, which print readably in the OCaml toplevel
   without `#install_printer`, the way Kenzo prints its objects.
3. **Meaningful types.**  Every type denotes a kind of mathematical object
   (a simplex, a degeneracy operator, a chain, a chain complex, a
   simplicial set, a reduction, an abelian group, ...).  No untyped
   representations (no s-expressions, no `any`), and the types are chosen
   so that they can be embellished in a meaningful way once proofs are
   added: invariants such as `d o d = 0` as proof fields, preconditions
   such as "1-reduced" as hypotheses, the generators of a complex in
   degree `n` as a set (HOL Light) or subtype (Rocq).
4. **Meaningful functions.**  Every function is a mathematical
   construction or a step in a proof (the perturbation lemmas, the
   Eilenberg-Zilber reduction, the twisted product, ...), with a name that
   says so.  No functions that exist only for bookkeeping.
5. **Caching as a separate concern.**  Caching is done without mutable
   state, and is extensionally invisible: removing it never changes a
   result, only the running time.
6. **Kenzo's results.**  The same homology and homotopy groups as Lisp
   Kenzo, in reasonable time.  The Rocq and HOL Light versions do not need
   to be efficient.

`REMARKS.md` contains only the open questions.  Decisions belong in this
file: when an open question is settled, move the outcome here and remove
the question from `REMARKS.md`.

## Scope

"Basic functionality" is the following, in this order, each stage usable
and tested on its own:

1. **Linear algebra.**  Combinations (free abelian groups in a given
   degree), linear maps of a degree, chain complexes, effective chain
   complexes, Smith normal form, homology groups of effective complexes.
2. **Effective homology.**  Reductions, equivalences, composition of
   reductions, trivial reductions, the basic and easy perturbation lemmas,
   cones, tensor products (with their effective homology), composition of
   equivalences (in Kenzo through bicones).
3. **Simplicial sets.**  Degeneracy operators and abstract simplices,
   simplicial sets and morphisms, the normalized chain complex, finite
   simplicial sets, `Delta`, spheres, Moore spaces, Cartesian products, the
   Eilenberg-Zilber reduction (Alexander-Whitney, Eilenberg-MacLane, Shih)
   and the effective homology of products.
4. **Fibrations and loop spaces.**  Simplicial groups, twisting operators,
   twisted Cartesian products, the twisted Eilenberg-Zilber theorem via the
   basic perturbation lemma, effective homology of total spaces (Serre),
   Kan's loop group `G`, coalgebras and the cobar construction, effective
   homology of loop spaces (Eilenberg-Moore).
5. **Classifying spaces.**  `W-bar`, algebras and the bar construction,
   effective homology of classifying spaces, `K(Z, 1)`, `K(Z/2, 1)`,
   `K(Z, n)`, `K(Z/2, n)`.
6. **Homotopy groups.**  Cohomology classes from the Smith normal form, the
   fibrations of the Whitehead tower, and so `pi_n` of simply connected
   simplicial sets with effective homology.

Not part of the basic functionality, but the design must anticipate them,
so that they can be added later without restructuring: the reductions
obtained from discrete vector fields (Kenzo 1.1.9's faster
Eilenberg-Zilber and `K(pi, n)`; they are reductions of the same types as
the classical ones), disk pasting, suspensions, Kan fillers beyond what
simplicial groups need, other coefficient rings, and Kenzo's later
modules (spectral sequences, Postnikov towers, ...).  The classical
formulas are implemented first.

## Kenzo's architecture, and what not to copy

Kenzo is about 20,000 lines of Lisp.  Its central notion is the _object
with effective homology_ (Rubio-Sergeraert): a _locally effective_ chain
complex `C` (generators can be compared and the differential computed, but
a basis in a given degree may be infinite or unknown) connected by an
_equivalence_ `C <<= D =>> E`, a pair of _reductions_ (`f`, `g`, `h` with
`f g = id`, `d h + h d = id - g f`, `f h = 0`, `h g = 0`, `h h = 0`), to an
_effective_ complex `E` (finite basis in each degree), whose homology is
computed by Smith normal form.  The theorems of algebraic topology become
algorithms that produce new objects with effective homology from old ones,
with the basic perturbation lemma as the main tool.

Things in Lisp Kenzo that are _not_ to be copied:

- Generators of type `any`, with a comparison function `cmpr` attached to
  each chain complex.
- The CLOS hierarchy (a simplicial set _is_ a coalgebra _is_ a chain
  complex; a simplicial group _is_ a Kan simplicial set _and_ a Hopf
  algebra).
- Morphism "strategies" `:gnrt` and `:cmbn` as a keyword.
- Global uniqueness of objects by their origin (`orgn`): `build-chcm`
  returns an existing object with the same origin, so that caches are
  shared.  Symbolic tests on origins (the perturbation lemma checks
  whether an origin is `zero-mrph`).
- The effective homology in a mutable slot `efhm`, computed on first access
  by `search-efhm` dispatching on the origin, with the discrete vector field
  files redefining these methods depending on load order.
- Global mutable state (`*idnm-counter*`, object lists, result caches and
  their statistics, `cat-init`), and `+maximal-dimension+` (15).
- Bitmask encodings of degeneracy operators and simplices of `Delta`
  (unreadable when printed).

## Design

### Types of the data

There are no dependent types in HOL Light, and also no existential types,
GADTs or polymorphic record fields.  So the generators cannot have a
different type for every construction: iterated constructions
(`Omega^n X`, `K(Z, n) = W-bar^(n-1) K(Z, 1)`, the stages of the
Whitehead tower) would get a type depending on a runtime `n`.  Instead
there is a small number of mutually recursive datatypes, one for each
_kind_ of data, whose constructors say which construction a value comes
from.  A sketch (the exact constructors are settled stage by stage, and
extensions add constructors):

```ocaml
type degeneracy = int list
  (* s_i1 ... s_ik with i1 > ... > ik; [] is the identity *)

type simplex =                      (* non-degenerate simplex *)
  | Vertices of int list            (* simplex of Delta *)
  | Cell of string                  (* named simplex of a finite set *)
  | Product of abstract_simplex * abstract_simplex
  | Loop of (abstract_simplex * int) list   (* word in Kan's G *)
  | Wbar of abstract_simplex list
  | ...
and abstract_simplex = { degeneracy : degeneracy; simplex : simplex }

type generator =                    (* generator of a chain complex *)
  | Simplex of simplex
  | Tensor of int * generator * int * generator
  | Bar of (int * generator) list
  | Cobar of (int * generator) list
  | ...

type combination = { degree : int; terms : (int * generator) list }
  (* sorted by the canonical order, coefficients nonzero *)
```

- **Concrete types.**  Data types are not abstract, so that the toplevel
  prints them readably (`{degree = 2; terms = [(1, Simplex (Vertices
  [0; 1; 2]))]}`).  Invariants (sortedness, nonzero coefficients,
  decreasing degeneracy indices) are stated in comments and maintained by
  the functions that build the values.
- **Degrees** are explicit `int` arguments, always first: a chain complex
  is a family over `n : Z`.  Every function on generators takes the
  degree, even when the generator happens to determine it.
- **The generators of a complex** in degree `n` are given by a membership
  predicate `int -> generator -> bool` (the set `C_n`; in HOL Light a
  set, in Rocq a subtype if wanted).  Kenzo has no such test; it is added
  because `C_n` is what the proofs talk about.  It must be cheap enough to
  use in tests; for loop spaces (reduced words) and twisted products it
  needs care.  Effective complexes also have a finite basis per degree,
  `int -> generator list`.
- **One canonical total order** per datatype, defined by structural
  recursion; combinations are sorted by it.  No per-complex comparison
  functions, no polymorphic comparison.
- **Structures** are records of data and functions, with a `name` field
  first for printing (the toplevel shows `<fun>` for the functions):
  - `chain_complex`: name, membership, differential
    (`int -> generator -> combination`);
  - `effective_chain_complex`: a chain complex plus a basis;
  - `linear_map`: source, target, degree, function on generators;
  - `reduction`: `top`, `bottom`, `f`, `g`, `h`;
  - `equivalence` `C <<= D =>> E`: `left` and `right` reductions;
  - `effective_homology`: an equivalence and an effective complex;
  - `simplicial_set`: name, membership for non-degenerate simplices,
    `face : int -> int -> simplex -> abstract_simplex` (index, dimension,
    simplex);
  - `simplicial_group`: a simplicial set with multiplication and inverse;
  - `space`: a simplicial set paired with its effective homology.
- **The `.mli` comments** state the invariants that become proof fields:
  `d o d = 0`, `d f = f d`, the reduction identities, that the
  differential maps generators of `C_n` to combinations of `C_(n-1)`,
  that `basis n` enumerates `C_n`, the simplicial identities.
- **No inheritance**: explicit functions such as `chains` (the normalized
  chain complex of a simplicial set) and the coalgebra structure
  (Alexander-Whitney).  An abelian simplicial group is a separate record
  type wrapping a simplicial group, so that functions needing
  commutativity can ask for it.
- **Objects with effective homology**: constructions take and return
  `space`s (`loop_space : space -> space`), the constructive reading of
  "if `X` has effective homology, so does `Omega X`".
- **Preconditions** ("1-reduced", "simply connected") are runtime checks
  raising `Invalid_argument` in OCaml, and hypotheses in Rocq and HOL
  Light.
- **Homology groups**: `{ rank : int; torsion : int list }` with
  `1 < t1 | t2 | ... | tk` (invariant factors).
- **Matrices** (for the Smith normal form) are lists of rows of ints,
  sparse where that matters.
- Facts such as "this map is zero" are represented structurally (a
  variant), never by inspecting names.

### Caching

Kenzo's caching is essential, not an optional speed-up: the perturbation
series and nested reductions evaluate the same morphisms on the same
generators over and over, and without caching computations such as
`pi_5(S^3)` blow up exponentially.

- Memoization uses **lazy memo tries** (Hinze, "Memo functions,
  polytypically!"): an infinite lazy structure following the datatype (a
  lazy binary tree for integers, one branch per constructor, nested tries
  for tuples, recursive tries for lists).  Since there are only a few
  datatypes, there are only a few memoizers (`memo_int`,
  `memo_generator`, ...).
- The interface is specified as the identity (`memo f = f`,
  extensionally).  `Lazy.t` occurs **only** in the module implementing the
  tries: no lazy annotations anywhere else.  The rest of the code calls
  the constructors of linear maps, which memoize.
- In Rocq and HOL Light, `memo` is the identity, so proofs ignore it.
- **Build once, share by name.**  A cache lives as long as the closure
  holding it.  All objects and morphisms are built at construction time
  and passed around; functions that evaluate (on generators or
  combinations) never build morphisms.
- Linear maps defined on generators (differentials of constructed
  complexes, the `f`, `g`, `h` of reductions, perturbation series) are
  memoized; linear maps defined on combinations (sums, zero, identity,
  cheap compositions) are not.  These are two different constructors, not
  a strategy keyword.
- Caches are never evicted; to free memory, construct the objects inside
  the function doing a large computation.  If memory turns out to be a
  problem anyway (Kenzo discards cheap results when it has more than
  `10^5`), write a second implementation of the same memoization
  interface that evicts.  It needs internal mutable state, which is then
  allowed in that one module only, because the interface is still
  extensionally the identity.  First see how far the pure version gets.

### Termination

Every recursion terminates for a reason stated in a comment (degree,
filtration, size of a list or matrix).  The perturbation series
`sum (-h delta)^i` is not iterated "until zero" as in Kenzo.  Instead the
bound is part of the datatype: a perturbation is a record of the linear
map and a bound function `int -> generator -> int` (per generator, a bound
on the number of nonzero terms, coming from the filtration that the
perturbation lowers: the base degree for twisted products, the word length
for bar and cobar).  The series is computed by structural recursion on
that bound, and the OCaml code asserts that the next term is zero.  For
each use of the perturbation lemmas, follow the Kenzo code to find the
filtration that gives the bound.

### Integers

Coefficients are native OCaml `int`s, not bignums (in Rocq and HOL Light
they become the unbounded integers of the logic).  OCaml integer
arithmetic wraps around silently, so _all_ coefficient arithmetic goes
through one small module of checked operations, which raise `Overflow` on
overflow:

- addition: `s = a + b` overflowed iff `a` and `b` have the same sign
  and `s` has the other sign;
- negation: overflows only for `min_int`;
- multiplication: `p = a * b` overflowed iff `a <> 0` and
  (`p / a <> b`, or `a = -1` and `b = min_int`);
- division and remainder (Smith normal form, gcd): overflow only for
  `min_int / -1`.

These checks are cheap compared with the list and closure work around
them, so they are used everywhere, not only in the Smith normal form.  An
`Overflow` in the logic corresponds to a failed computation.  The same
module is the place where other coefficient rings (`Z/2`) can later be
plugged in.

## Experiments

Some questions are settled by measuring.  Record the results here (what
was measured, on which computation, the timings), and compare with Lisp
Kenzo on the same computations.

- **Lists or arrays.**  Lists are the default (more idiomatic OCaml, and
  HOL Light has no arrays).  Arrays used without mutation may be faster,
  in particular for the Smith normal form on the effective complexes of
  stage 6 (hundreds to thousands of generators per degree); try them
  there and compare with Kenzo's mutable `new-smith.lisp`.
- **Classical formulas or discrete vector fields.**  Kenzo 1.1.9 switched
  to discrete vector field reductions for Eilenberg-Zilber and `K(pi, n)`
  because they are much faster.  Implement the classical ones first; if
  stage 6 is impractical with them, the vector field reductions move into
  the basic scope.
- **Memory.**  How far the pure lazy memo tries get on stage 6 (for
  instance `pi_6(S^3)`) before an evicting memoizer is needed.
- **Overall running time** compared with Lisp Kenzo.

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
Under SBCL 2.5 the regression suite has 13 failing checks out of 4219 with
either setting (different ones); the core computations are fine.  When this
implementation disagrees with Kenzo, check the literature and the 1.1.7
code before assuming the new code is wrong.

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
`fibration-total` and `homology`).

## Testing

- Invariant tests on samples: `d o d = 0`, `f g = id`, `f h = 0`,
  `h g = 0`, `h h = 0`, `d h + h d = id - g f`, the simplicial identities,
  linearity, and that `basis` enumerates exactly the generators of the
  right degree.
- Result tests with known values, each recorded with its source (Lisp
  Kenzo or the literature): `H_*(S^n)`, `H_*` of Moore spaces,
  `H_*(Omega S^3)`, `H_*(Omega^2 S^3)`, `H_*(K(Z, 2))`, `H_*(K(Z/2, 2))`,
  `pi_3(S^2) = Z`, `pi_4(S^3) = Z/2`, `pi_5(S^3) = Z/2`,
  `pi_6(S^3) = Z/12`, `pi_5(M(Z/2, 4)) = Z/2` (Kenzo notebook 21).
- Lisp Kenzo is the oracle for anything not in the literature, including
  intermediate results; matching Kenzo's generator orders where reasonable
  makes such comparisons possible.
- Compare running times with Lisp Kenzo, both to catch caching mistakes (a
  missed cache shows up as an exponential slowdown, not as a wrong answer)
  and because the comparison is interesting in itself.  A test that counts
  evaluations on a small example guards against losing sharing.

## Toolchain

- OCaml 4.14.0 with dune 3.20 (the active opam switch is `rocq.9.0.0`;
  the `4.14.0` switch has the same compiler).  Build with `dune build`,
  test with `dune test`.
- Only the standard library.  No ppx, no other packages, unless the user
  agrees.
- For the ports: Rocq 9.0.0 (`rocq`, in the opam switch `rocq.9.0.0`),
  HOL Light (opam switch `hol-light`, `~/.opam/hol-light/bin/hol.sh`), and
  Candle (sources in `/usr/local/git/candle`).  Lean 4 is also installed
  (through `elan`).

## Purity rules

The code must be translatable to Rocq and HOL Light without restructuring.

- No `ref`, no `mutable` record fields, no `Array`/`Bytes`/`Hashtbl`
  mutation, no `Random`, no global state, no I/O outside the executables
  and tests.
- `Lazy.t` only in the memoization module, and mutable state only in an
  evicting variant of that module, if one is ever needed (see
  "Caching").
- No GADTs, no existential types, no polymorphic record fields, no
  higher-rank polymorphism, no functors or first-class modules, no
  objects, no polymorphic variants, no labelled or optional arguments, no
  `Obj`.  Ordinary (rank-1) polymorphism is fine.
- No polymorphic comparison or hashing (`compare`, `=`, `<`,
  `Hashtbl.hash`) on the datatypes: use the canonical orders and the
  equalities derived from them.
- Exceptions only for violated preconditions and integer overflow, never
  for control flow.  Partial functions say so in their comment.
- Recursion terminates for a stated reason (see "Termination").

## Coding conventions

- Lines as close to 79 characters as possible without going over, 2-space
  indentation, no tabs, no trailing spaces.
- No compiler warnings and no errors: keep dune's default (dev profile)
  warning settings, which turn warnings into errors.
- Use full, mathematical names (`differential`, `face`, `degeneracy`,
  `reduction`, `equivalence`, `loop_space`, `twisted_product`) rather than
  Kenzo's four-letter abbreviations (`dffr`, `dgop`, `rdct`, `hmeq`, ...).
  When a function corresponds to a Kenzo function, mention the Kenzo name
  and file in its comment, so the two can be compared.
- Every `.ml` file has an `.mli` file (with the data types concrete); the
  `.mli` comments state the mathematical meaning and the invariants (the
  future proof obligations).

## Git

- Commit every time you interact with the user, both before and after the
  work, with a meaningful message.
- After a commit, `git status` should report a clean working tree; build
  products are kept out by `.gitignore`.
