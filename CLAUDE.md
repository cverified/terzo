# Kenzo in pure OCaml

## The project

This is a clean reimplementation of the basic functionality of Kenzo, the
Common Lisp system for constructive algebraic topology (effective homology)
by Francis Sergeraert and collaborators.  The goals, in order of importance:

1. **Purely functional OCaml.**  The code will later be ported to Rocq,
   so it must be written in the common subset of OCaml and Rocq (see
   "Purity rules" below).  The Rocq version should be mostly
   self-contained (not much use of libraries beyond the standard library),
   but should fit reasonably well in the ecosystem of the large libraries.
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
   says so.  No functions that exist only for bookkeeping.
4. **Caching as a separate concern.**  Caching is done without mutable
   state, and is extensionally invisible: removing it never changes a
   result, only the running time.
5. **Kenzo's results.**  The same homology and homotopy groups as Lisp
   Kenzo, in reasonable time.  The Rocq version does not need to be
   efficient.

`REMARKS.md` contains only the open questions.  Decisions belong in this
file: when an open question is settled, move the outcome here and remove
the question from `REMARKS.md`.

## Scope

"Basic functionality" is the following, in this order, each stage usable
and tested on its own:

1. **Linear algebra.**  Integers, combinations (free abelian groups in a
   given degree), graded generator sets, linear maps of a degree, chain
   complexes, effective chain complexes, Smith normal form, homology groups
   of effective complexes.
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
  each chain complex; combinations with `fixnum` coefficients.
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

## Design

### Types

- The type of the generators follows the construction, so that the type of
  a construction says what it is:

  ```ocaml
  val cartesian_product :
    'a simplicial_set -> 'b simplicial_set ->
    ('a, 'b) product simplicial_set
  val eilenberg_zilber :
    'a simplicial_set -> 'b simplicial_set ->
    (('a, 'b) product, ('a, 'b) tensor) reduction
  ```

- **Degrees** are explicit `int` arguments, always first, standing for the
  future type index (generators are `C : Z -> Type` in the dependently
  typed version).  Every function on generators takes the degree, even when
  the generator happens to determine it:

  ```ocaml
  type 'g combination   (* abstract: degree + sorted nonzero terms *)
  type ('a, 'b) linear_map = {
    degree : int;
    apply : int -> 'a -> 'b combination;
  }
  ```

- **Generators are first-order data** (integers, lists, tuples, variants;
  never closures), and each generator type comes with an explicit
  dictionary, built compositionally along with the construction: a total
  order per degree (combinations are sorted lists, as in Kenzo, which
  gives a normal form), the memoizer (see "Caching"), and a printer.  In
  Rocq this is a record or a class instance; in OCaml it is passed
  explicitly.  No polymorphic comparison.
- **Chain complexes**: a record of the generator dictionary and the
  differential.  An **effective chain complex** adds a finite basis per
  degree (`int -> 'g list`); "locally effective" versus "effective" is a
  difference in type, not a runtime tag.  A **reduction** is a record
  `top`, `bottom`, `f`, `g`, `h`; an **equivalence** `C <<= D =>> E` is a
  pair of reductions.  The **effective homology** of `'c` packs an
  equivalence with an effective complex, with the intermediate complexes
  existentially quantified (a GADT; a Sigma type or record with type
  fields in Rocq).  The `.mli` states the invariants that become proof
  fields: `d o d = 0`, `d f = f d`, the reduction identities, and that
  `basis n` enumerates the generators of degree `n`.
- **Simplicial sets** are given as in Kenzo by the Eilenberg-Zilber normal
  form: non-degenerate simplices with a dictionary, and
  `face : int -> int -> 'g -> 'g abstract_simplex` (index, dimension,
  simplex), where an abstract simplex is a degeneracy operator applied to a
  non-degenerate simplex.  `degeneracy` is an abstract type whose
  specification is mathematical (a strictly decreasing list of indices, or
  a surjection in `Delta`); the OCaml implementation may use Kenzo's
  bitmasks, the Rocq version uses the specification.  Products carry the
  invariant that the two degeneracies have no common index.
- **No inheritance**: explicit functions such as `chains` (the normalized
  chain complex of a simplicial set) and the coalgebra structure
  (Alexander-Whitney).  A simplicial group is a record containing a
  simplicial set and multiplication and inverse as simplicial maps; an
  abelian simplicial group is a separate type wrapping it, so that
  functions needing commutativity can ask for it.
- **Objects with effective homology** are records pairing the object with
  its effective homology, and constructions are functions on those
  records (`loop_space : 'a space -> 'a loop space`): the constructive
  reading of "if `X` has effective homology, so does `Omega X`".  Building
  these records only builds closures, so they are not lazy.
- **Preconditions** ("1-reduced", "simply connected") are runtime checks
  raising `Invalid_argument` in OCaml and hypotheses in Rocq.
- **Iterated constructions** (`Omega^n X`, `K(Z, n)`, the stages of the
  Whitehead tower) have a generator type depending on `n`; the user-level
  functions return an existential package
  (`type some_space = Space : 'g space -> some_space`), with a comment that
  the dependent version is a type defined by recursion on `n`.
- **Homology groups**: `{ rank : int; torsion : Z.t list }` with
  `1 < t1 | t2 | ... | tk` (invariant factors).
- **Descriptions**: records may carry a description for printing only;
  no function inspects descriptions.  Facts such as "this map is zero" are
  represented structurally (a variant), not by names.

### Caching

Kenzo's caching is essential, not an optional speed-up: the perturbation
series and nested reductions evaluate the same morphisms on the same
generators over and over, and without caching computations such as
`pi_5(S^3)` blow up exponentially.

- Memoization uses **lazy memo tries** (Hinze, "Memo functions,
  polytypically!"): an infinite lazy structure indexed by the structure of
  the argument (a lazy binary tree for integers, nested tries for pairs, a
  recursive trie for lists).  The memoizer of a generator type is part of
  its dictionary.
- The interface is specified as the identity (`memo f = f`,
  extensionally).  `Lazy.t` occurs **only** in the module implementing the
  tries: no lazy annotations anywhere else.  The rest of the code just
  calls the constructors of linear maps, which memoize.
- In Rocq, `memo` is defined as the identity, so proofs ignore it;
  extraction may map it to the OCaml implementation.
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
  the function doing a large computation.

### Termination

Every recursion terminates for a reason stated in a comment (degree,
filtration, size of a list or matrix).  The perturbation series
`sum (-h delta)^i` is not iterated "until zero" as in Kenzo: a
perturbation carries a bound function (per generator, a bound on the
number of nonzero terms, coming from the filtration that the perturbation
lowers), the series is computed by structural recursion on that bound, and
the OCaml code asserts that the next term is zero.

### Integers

Coefficients are Zarith integers (`Z.t`), accessed through one module.
This matches Rocq: its integers are the binary `Z` of the standard
library, and the standard extraction `ExtrOcamlZBigInt` maps `Z` to
Zarith.  Smith normal form uses pure sparse matrices (sorted association
lists or `Map`), not Kenzo's mutable linked cells.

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
- Compare running times with Lisp Kenzo: a missed cache shows up as an
  exponential slowdown, not as a wrong answer.  A test that counts
  evaluations on a small example guards against losing sharing.

## Toolchain

- OCaml 4.14.0 with dune 3.20 (the active opam switch is `rocq.9.0.0`;
  the `4.14.0` switch has the same compiler).  Build with `dune build`,
  test with `dune test`.
- Only the standard library and Zarith.  No ppx, no other packages, unless
  the user agrees.
- For the port: Rocq 9.0.0 (`rocq`, in the opam switch).  Lean 4 is also
  installed (through `elan`).

## Purity rules

The code must be translatable to Rocq without restructuring.

- No `ref`, no `mutable` record fields, no `Array`/`Bytes`/`Hashtbl`
  mutation, no `Random`, no global state, no I/O outside the executables
  and tests.
- `Lazy.t` only in the memoization module (see "Caching").
- No objects, no polymorphic variants, no labelled or optional arguments in
  the core library, no `Obj`, no polymorphic comparison (`compare`, `=`,
  `<`, `Hashtbl.hash`) on values whose type is a type variable: orders and
  equalities are passed explicitly.
- Prefer records of functions to functors and first-class modules.  GADTs
  and existential types are allowed where a dependent type is the real
  meaning; comment on what the dependent version would be.
- Exceptions only for violated preconditions, never for control flow.
  Partial functions say so in their comment.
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
- Every `.ml` file has an `.mli` file; the `.mli` comments state the
  mathematical meaning and the invariants (the future proof obligations).

## Git

- Commit every time you interact with the user, both before and after the
  work, with a meaningful message.
- After a commit, `git status` should report a clean working tree; build
  products are kept out by `.gitignore`.
