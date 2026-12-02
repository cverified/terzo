# Kenzo in pure OCaml

## The project

This is a clean reimplementation of the basic functionality of Kenzo, the
Common Lisp system for constructive algebraic topology (effective homology)
by Francis Sergeraert and collaborators.  The goals, in order of importance:

1. **Purely functional OCaml.**  No mutable state (see "Purity rules"
   below).  The code will later be ported to Rocq and to HOL Light (and so
   Candle), but OCaml comes first: something that works well in OCaml and
   less well in the proof assistants is not a deal breaker, because
   fitting the more mathematical type systems comes later.  The Rocq
   version should be mostly self-contained (little use of libraries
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
   effective homology of classifying spaces, `K(Z, 1)` and `K(Z/2, 1)` (as
   nerves of cyclic groups), `K(Z, n)`, `K(Z/2, n)`.
6. **Homotopy groups.**  Cohomology classes from the Smith normal form, the
   fibrations of the Whitehead tower, and so `pi_n` of simply connected
   simplicial sets with effective homology.  As in Kenzo, the tower can be
   continued past a homotopy group that is `Z` or `Z/2`.

Not part of the basic functionality, but the design must anticipate them,
so that they can be added later without restructuring: the reductions
obtained from discrete vector fields (Kenzo 1.1.9's faster
Eilenberg-Zilber and `K(pi, n)`; they are reductions of the same types as
the classical ones), disk pasting, suspensions, Kan fillers beyond what
simplicial groups need, homology with other coefficients, `K(Z/m, n)`
and Whitehead towers through other groups than `Z` and `Z/2`, and Kenzo's
later modules (spectral sequences, Postnikov towers, ...).  The classical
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

The generators cannot have a different type for every construction.
Iterated constructions (`Omega^n X`, `K(Z, n) = W-bar^(n-1) K(Z, 1)`, the
stages of the Whitehead tower) would need a type depending on a runtime
`n`, and the effective homology of `Omega^2 X` has generators that are
cobar words of cobar words.  So the data lives in a few closed, recursive
variant types, one for each _kind_ of mathematical object, whose
constructors say which construction a value comes from:

```ocaml
type degeneracy = int list
  (* [i1; ...; ik] with i1 > ... > ik >= 0 is the degeneracy operator
     s_i1 ... s_ik; [] is the identity *)

type simplex =                    (* a non-degenerate simplex *)
  | Cell of string
  | Vertices of int list
  | Nerve of int list
  | Pair of abstract_simplex * abstract_simplex
  | Loop of (abstract_simplex * int) list
  | Wbar of abstract_simplex list

and abstract_simplex = degeneracy * simplex
  (* (d, x) is the degeneracy d applied to the non-degenerate simplex x;
     every simplex of a simplicial set is uniquely of this form *)

type generator =                  (* a generator of a chain complex *)
  | Symbol of string
  | Simplex of simplex
  | Tensor of (int * generator) * (int * generator)
  | Cone_target of generator
  | Cone_source of generator
  | Bicone_left of generator
  | Bicone_middle of generator
  | Bicone_right of generator
  | Bar of (int * generator) list
  | Cobar of (int * generator) list

type combination = { degree : int; terms : (int * generator) list }
  (* an element of C_degree: coefficient-generator pairs, sorted by the
     canonical order of the generators, coefficients nonzero *)
```

These definitions were tried in the toplevel; values print like this:

```ocaml
Simplex (Pair (([4; 2], Cell "s3"), ([3; 1; 0], Cell "s2")))
Simplex (Loop [(([3; 1], Cell "s3"), 1); (([2; 0], Cell "s3"), -1)])
Simplex (Wbar [([], Nerve [3; 2]); ([], Nerve [5]); ([], Nerve [])])
{degree = 5;
 terms = [(1, Tensor ((3, Simplex (Cell "s3")), (2, Simplex (Cell "s2"))))]}
```

**The simplices.**  A value of type `simplex` is a _non-degenerate_
simplex (Kenzo's "geometric simplex", `gmsm`); an `abstract_simplex` is
any simplex (Kenzo's `absm`).  In dimension `n`:

- `Cell name`: a named simplex of a finite simplicial set that is given
  by a table of its simplices and their faces: spheres (`Cell "*"`,
  `Cell "s3"`), Moore spaces, user-defined sets.  Kenzo: symbols.
- `Vertices [v0; ...; vn]` with `0 <= v0 < ... < vn`: a simplex of
  `Delta` or of a subcomplex of it.  Kenzo: a bit mask.
- `Nerve [a1; ...; an]`: a simplex of the nerve of a cyclic group, in bar
  notation `[a1 | ... | an]`, with all `ai` nonzero: `ai <> 0` for `Z`,
  which gives `K(Z, 1)`, and `0 < ai < m` for `Z/m`, which gives
  `K(Z/m, 1)`.  Kenzo: the same list for `K(Z, 1)`; for `K(Z/2, 1)` just
  the integer `n`, which here is `Nerve [1; ...; 1]`, so that one
  construction (with the modulus as argument) gives both.
- `Pair (x, y)`: a simplex of a Cartesian product `X x Y` or of a twisted
  product (the total space of a fibration, base first): `x` and `y` are
  abstract `n`-simplices of the factors whose degeneracies have no index
  in common.  Kenzo: `crpr`.
- `Loop [(x1, e1); ...; (xk, ek)]`: a simplex of Kan's loop group `G X`,
  a reduced word `x1^e1 ... xk^ek`: the letters `xi` are abstract
  `(n+1)`-simplices of `X` that are not last degeneracies (`n` does not
  occur in their degeneracy), the exponents are nonzero, consecutive
  letters are different, and no index occurs in the degeneracies of all
  letters.  `Loop []` is the base point.  Kenzo: `loop`, `apowr`.
- `Wbar [g(n-1); ...; g0]`: a simplex of the classifying space `W-bar G`:
  `gi` is an abstract `i`-simplex of the simplicial group `G`, and the
  whole is non-degenerate (the condition of Kenzo's `normalize-gbar`).
  `Wbar []` is the base point.  Kenzo: `gbar`.

**The generators.**  In degree `n`:

- `Symbol name`: a named generator of a chain complex that is given
  directly, by its basis and differential.
- `Simplex x`: the non-degenerate `n`-simplex `x` as a generator of the
  normalized chain complex of its simplicial set.
- `Tensor ((p, a), (q, b))`: the tensor `a (x) b` of `a` in `C_p` and `b`
  in `D_q`, with `p + q = n`.  Kenzo: `tnpr`.
- `Cone_target b` and `Cone_source a`: the cone of `f : A -> B` is
  `B_n + A_(n-1)`, so `b` is in `B_n` and `a` in `A_(n-1)`.  Kenzo:
  `cone` with index 0 and 1.
- `Bicone_left b`, `Bicone_middle c`, `Bicone_right d`: the bicone of
  `B -> C <- D`, used to compose equivalences, is
  `B_n + C_(n+1) + D_n`.  Kenzo: `bcnb`, `bcnc`, `bcnd`.
- `Bar [(d1, a1); ...; (dk, ak)]`: the bar word `[a1 | ... | ak]` with
  `ai` in `A_di`, `di >= 1` and `n = (d1 + 1) + ... + (dk + 1)`.  Kenzo:
  `abar`, which stores `di + 1`.
- `Cobar [(d1, c1); ...; (dk, ck)]`: the cobar word with `ci` in `C_di`,
  `di >= 2` and `n = (d1 - 1) + ... + (dk - 1)`.  Kenzo: `allp`, which
  stores `di - 1`.

These constructors are enough for stages 1 to 6: every construction
there was checked against the Kenzo sources.  For example the effective
homology of a loop space `G X` goes through the complex
`Cobar (C X) (x) (C X (x) C (G X))`, whose generators look like this, and
composing equivalences nests the `Bicone` constructors:

```ocaml
Tensor ((3, Cobar [(2, Simplex (Cell "s2")); (3, Simplex (Cell "s3"))]),
        (4, Tensor ((2, Simplex (Cell "s2")),
                    (2, Simplex (Loop [(([], Cell "s3"), 1)])))))
```

Kenzo's circle (an algebra with generators `*` and `s1`, the effective
homology of `K(Z, 1)`) is the chain complex of the simplicial circle, with
generators `Simplex (Cell "*")` and `Simplex (Cell "s1")`.

**Conventions.**

- **Two types, not one.**  Simplices and generators are different kinds of
  objects: faces, degeneracies, twisting operators and group laws only
  make sense for simplices, and tensors, cones and bar words only for
  chains.  `Simplex` is the passage from a simplicial set to its chain
  complex, made explicit.
- **Graded pairs.**  A pair `(d, g) : int * generator` inside a generator
  always means "the generator `g` of degree `d` of its own complex" (the
  dependent pair of `d` and an element of `C_d`).  This is why `Bar` and
  `Cobar` store the degree in the algebra or coalgebra, not the shifted
  degree as Kenzo does; remember the shift when comparing with Kenzo's
  output.  Degrees are only stored where the total degree does not
  determine them.
- **Constructors are checked, abbreviations are not.**  OCaml treats
  `type foo = bar` as two names for one type.  So the type checker tells
  the constructors of `simplex` and `generator` apart, and it tells
  records apart, but not the abbreviations: a `degeneracy` is accepted
  wherever an `int list` is (the vertex list of `Vertices`, the entries of
  `Nerve`), an `abstract_simplex` is just a pair, and a term
  `(coefficient, generator)` of a combination has the same type as a
  graded pair `(degree, generator)`.  The abbreviations are kept because
  they let the data be written and read as plain lists and pairs; they
  give meaningful names in signatures, and the membership predicates and
  the tests have to catch what the type checker does not.
- **Degrees are explicit.**  Every function on generators or simplices
  takes the degree or dimension as an `int`, always first: a chain complex
  is a family over `n : Z`.  The degree is given even when the value
  happens to determine it.
- **Concrete types.**  The data types are not abstract, so that the
  toplevel prints them.  The invariants listed above are established by
  the functions that build the values (pairing two abstract simplices
  extracts their common degeneracy, multiplying loops reduces the word,
  building a combination sorts and merges its terms), and checked by the
  membership predicates.
- **Membership.**  The generators of a complex in degree `n` are given by
  a predicate `int -> generator -> bool` (the set `C_n`; in HOL Light a
  set, in Rocq a subtype if wanted), and the non-degenerate simplices of a
  simplicial set by `int -> simplex -> bool`.  Kenzo has no such test; it
  is added because `C_n` is what the proofs talk about.  It must be cheap
  enough to use in tests; for loop spaces and twisted products it needs
  care.  Effective complexes also have a finite basis per degree,
  `int -> generator list`.
- **Partial functions.**  The functions of a construction only accept
  the constructors of that construction (the differential of a tensor
  product only accepts `Tensor`), and raise `Invalid_argument` on anything
  else.  The membership predicates describe the domains; in the proof
  assistants they become hypotheses.
- **One canonical order** per datatype, defined by structural recursion:
  constructors in the order of the type definition, then the arguments
  lexicographically, with integers by value, strings as by
  `String.compare`, and lists lexicographically with a proper prefix
  first.  Combinations are sorted by it.  There are no per-complex
  comparison functions.  Code may use what follows from the definition
  (the terms of a combination of tensors are sorted by left degree first;
  `Cone_target` terms come before `Cone_source` terms), but should say so.
  On decreasing lists this order is the numeric order of Kenzo's bit
  masks.
- **Integral chains.**  Coefficients are integers.  Homology with other
  coefficients is anticipated at the end, in the linear algebra (the
  matrices of an effective complex taken modulo `m`), not by changing the
  type of combinations.
- **Extensions add constructors** (a suspension, a general direct sum).
  The order and the memoizers must then be extended; write them so that
  a forgotten constructor is a compiler warning or a loud failure, not a
  silent default case.

**Structures** are records of data and functions, with a `name` field
first for printing (the toplevel shows `<fun>` for the functions):

- `chain_complex`: name, membership, differential
  (`int -> generator -> combination`);
- `effective_chain_complex`: a chain complex plus a basis;
- `linear_map`: source, target, degree, and how it acts: as zero, by a
  function on generators (memoized), or by a function on combinations.
  This is a variant, so that "this map is zero" is a structural fact and
  never found by inspecting names;
- `reduction`: `top`, `bottom`, `f`, `g`, `h`;
- `equivalence` `C <<= D =>> E`: `left` and `right` reductions;
- `effective_homology`: an equivalence and an effective complex;
- `cochain`: a chain complex, a degree, and an integer-valued function on
  the generators of that degree (the cohomology classes of the Whitehead
  tower; Kenzo uses morphisms to a unit complex for these);
- `simplicial_set`: name, membership for non-degenerate simplices, base
  point, `face : int -> int -> simplex -> abstract_simplex` (index,
  dimension, simplex);
- `simplicial_map`: `int -> simplex -> abstract_simplex`, with source
  and target;
- `simplicial_group`: a simplicial set with multiplication and inverse;
- `space`: a simplicial set paired with its effective homology.

Further points:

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

### Caching

Kenzo's caching is essential, not an optional speed-up: the perturbation
series and nested reductions evaluate the same morphisms on the same
generators over and over, and without caching computations such as
`pi_5(S^3)` blow up exponentially.

- Memoization uses **lazy memo tries** (Hinze, "Memo functions,
  polytypically!"): an infinite lazy structure following the datatype (a
  lazy binary tree for integers, one branch per constructor, nested tries
  for tuples, recursive tries for lists).  Since there are only a few
  datatypes, there are only a few memoizers (`memo_int`, `memo_simplex`,
  `memo_generator`, ...), each of type `(key -> 'v) -> key -> 'v`.  They
  are written as combinators, with the trie hidden in closures and lazy
  values; this needs polymorphic recursion (`'v.` annotations) and, for
  lists, a record with a polymorphic field.  A prototype of exactly this
  over the datatypes above works (see "Experiments").
- A linear map on generators is memoized per degree: by `memo_int` on the
  degree, then `memo_generator` on the generator.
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
`Overflow` in the logic corresponds to a failed computation.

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
  instance `pi_6(S^3)`) before an evicting memoizer is needed.  A first
  measurement, from a prototype of the memo combinators made during the
  design of the datatypes (2026-12-02; random generators of nesting depth
  3, 28,504 distinct keys, 200,000 lookups): every key was evaluated
  exactly once, a lookup took about 3 microseconds, but the trie held
  about 960 words per distinct key, where the keys themselves averaged 26
  words.  Real keys share more prefixes than random ones, but this says
  that the trie needs care (compact nodes, degeneracies looked up as one
  bit mask, no branches for redundant degrees), and that the evicting
  implementation may be needed early: Kenzo keeps up to `10^5` results.
- **The canonical order.**  The order written by structural recursion is
  the definition.  On these datatypes it agrees with OCaml's built-in
  `compare` (checked on 200,000 random pairs in the same prototype; all
  constructors have arguments, which is what makes the two agree).  So
  `compare` at the types `simplex` and `generator` is a drop-in
  implementation; measure whether it is faster.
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
  intermediate results (the image of a generator under a map).  Compare
  combinations as sets of terms: the canonical order is not Kenzo's order,
  and `Bar` and `Cobar` store unshifted degrees.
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

Purity is a hard requirement.  Portability to Rocq and HOL Light is a
preference: OCaml comes first.

- No `ref`, no `mutable` record fields, no `Array`/`Bytes`/`Hashtbl`
  mutation, no `Random`, no global state, no I/O outside the executables
  and tests.
- `Lazy.t` only in the memoization module, and mutable state only in an
  evicting variant of that module, if one is ever needed (see
  "Caching").
- Write in the plain core of the language: records, variants, tuples,
  lists, functions and ordinary (rank-1) polymorphism.  This is what the
  proof assistants have too.  Other features (polymorphic recursion,
  polymorphic record fields, functors such as `Map.Make`, GADTs) are
  allowed where they make the OCaml code clearly simpler, as in the
  memoization module; say so in a comment.  No objects, no polymorphic
  variants, no labelled or optional arguments, no `Obj`.
- Compare and test equality of data with the canonical orders, not with
  the polymorphic `compare`, `=`, `<` or `Hashtbl.hash`.  The one
  exception is using `compare` at a fixed datatype as the implementation
  of its canonical order, if the experiment shows that to be worthwhile.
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
