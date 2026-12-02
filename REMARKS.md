# Remarks on a pure, typed reimplementation of Kenzo

These are reflections made before writing any code.  They are based on
reading the Lisp sources of Kenzo 1.1.9 (`/usr/local/git/kenzo/src`), the
Kenzo handbook, and running Lisp Kenzo under SBCL.  Section 10 lists the
decisions taken as defaults and the questions that are still open.


## 1. What Kenzo is

Kenzo is about 20,000 lines of Common Lisp (`src/kenzo-9`).  Its central
idea is the _object with effective homology_ (Rubio-Sergeraert):

- A _locally effective_ chain complex is one whose generators in each
  degree can be compared and whose differential can be computed on any
  generator, but whose basis in a given degree may be infinite or simply
  unknown.  The chain complex of the loop space of a sphere is like that.
- An _effective_ chain complex also has a finite basis in each degree, so
  its homology can be computed by linear algebra (Smith normal form).
- An object _has effective homology_ when its locally effective complex `C`
  is connected to an effective complex `E` by an _equivalence_
  `C <<= D =>> E`, a pair of _reductions_ (strong deformation retractions
  `f, g, h` with `f g = id`, `d h + h d = id - g f`, `f h = 0`, `h g = 0`,
  `h h = 0`).
- The theorems of algebraic topology (Eilenberg-Zilber, Serre and
  Eilenberg-Moore spectral sequences, bar and cobar constructions) become
  _constructive_: algorithms that take objects with effective homology and
  produce a new object with effective homology.  The basic perturbation
  lemma (BPL) is the main tool to transport reductions along perturbations
  of the differential.
- Iterating these gives the homology of loop spaces (Kan's `G`), of
  classifying spaces (`W-bar`), of Eilenberg-MacLane spaces `K(pi, n)`, of
  total spaces of fibrations, and through the Whitehead tower the homotopy
  groups of simply connected simplicial sets.

The architecture in Lisp:

- `classes.lisp`: CLOS classes `chain-complex`, `morphism`, `reduction`,
  `equivalence`, `coalgebra`, `algebra`, `simplicial-set`, `kan`,
  `simplicial-group`, `ab-simplicial-group`.  The hierarchy says that a
  simplicial set _is_ a coalgebra _is_ a chain complex, and a simplicial
  group _is_ a Kan simplicial set _and_ a Hopf algebra.
- Generators have Lisp type `any` (`gnrt`); every chain complex carries a
  comparison function `cmpr` so that combinations (`cmbn`: a degree and a
  sorted list of coefficient/generator pairs, with `fixnum` coefficients)
  can be kept normalized.
- Morphisms are closures with a _strategy_ `:gnrt` (defined on generators
  and extended linearly, results cached) or `:cmbn` (defined on
  combinations, not cached).
- Simplicial sets are given by their _non-degenerate_ simplices and a face
  function returning an _abstract simplex_ (`absm`: a degeneracy operator,
  encoded as a bitmask `dgop`, applied to a non-degenerate simplex).
- Every object has an _origin_ (`orgn`), a list like
  `(loop-space <K12>)`.  `build-chcm` and `build-mrph` first search a global
  list for an object with the same origin and return it if found, so that
  an object built twice is the same object and shares its cache.
- The effective homology of an object is stored in the slot `efhm`.  It is
  computed on first access (a `slot-unbound` method) by the generic function
  `search-efhm`, which dispatches on the first symbol of the origin.  The
  discrete vector field files (`*-dvf.lisp`) _redefine_ some of these
  methods when loaded after the classic ones; which algorithm is used
  depends on the load order.
- There is a lot of global mutable state: `*idnm-counter*`, the lists of all
  objects, the result caches with their statistics, `*results-max*`, and
  `cat-init` to reset everything.

The 1.1.9 code has bitrotted somewhat: under SBCL 2.5 with default safety
13 of 4219 regression checks fail on wrong type declarations, and under
`(safety 0)` a different (partly overlapping) set of 13 fails.  The core
computations are fine.


## 2. What "basic functionality" should mean

Kenzo's raison d'etre is computing homology of iterated loop spaces and
homotopy groups.  A reimplementation that stops before that would miss the
point, so "basic" should include the Whitehead tower, but exclude the more
specialized modules.  Proposed order, each stage usable and tested on its
own:

1. **Linear algebra.**  Integers, combinations (free abelian groups in a
   given degree), graded generator sets, linear maps of a degree, chain
   complexes, effective chain complexes, Smith normal form, homology groups
   of effective complexes.
2. **Effective homology.**  Reductions, equivalences, composition of
   reductions, trivial reductions, the basic and easy perturbation lemmas,
   cones, tensor products (with their effective homology), and composition
   of equivalences (in Kenzo this goes through bicones).
3. **Simplicial sets.**  Degeneracy operators and abstract simplices,
   simplicial sets and morphisms, normalized chain complex, finite
   simplicial sets, `Delta`, spheres, Moore spaces, Cartesian products, and
   the Eilenberg-Zilber reduction (Alexander-Whitney, Eilenberg-MacLane,
   Shih), giving the effective homology of products.
4. **Fibrations and loop spaces.**  Simplicial groups, twisting operators,
   twisted Cartesian products, the twisted Eilenberg-Zilber theorem via the
   BPL, effective homology of total spaces (Serre), Kan's loop group `G`,
   coalgebras and the cobar construction, effective homology of loop spaces
   (Eilenberg-Moore).
5. **Classifying spaces.**  `W-bar`, algebras and the bar construction,
   effective homology of classifying spaces, `K(Z, 1)`, `K(Z/2, 1)`,
   `K(Z, n)`, `K(Z/2, n)`.
6. **Homotopy groups.**  Cohomology classes from the Smith normal form,
   the fibrations `K(pi, n-1) -> X_{n+1} -> X_n` of the Whitehead tower,
   and so `pi_n` of simply connected simplicial sets with effective
   homology.

Left out unless asked for: disk pasting, suspensions, Kan fillers beyond
what simplicial groups need, profiling, the `search-efhm` machinery as such,
and the discrete vector field reductions (see section 9; they are an
optimization of stages 3 to 5 with the same types).


## 3. Types

### 3.1 The guiding principle

In Lisp everything is a closure over `any`.  Here, the type of an object
should be the type of its mathematical meaning, and the type of the
generators should reflect the construction: the generators of `X x Y` are
pairs of abstract simplices of `X` and `Y`, the generators of `Omega X` are
words in the simplices of `X`, the generators of `C (x) D` are pairs of
generators.  So a construction is a polymorphic function, and its type says
what it does:

```ocaml
val cartesian_product :
  'a simplicial_set -> 'b simplicial_set -> ('a, 'b) product simplicial_set
val loop_space : 'a simplicial_set -> 'a loop simplicial_group
val tensor_product :
  'a chain_complex -> 'b chain_complex -> ('a, 'b) tensor chain_complex
val eilenberg_zilber :
  'a simplicial_set -> 'b simplicial_set ->
  (('a, 'b) product, ('a, 'b) tensor) reduction
```

The last line _is_ the Eilenberg-Zilber theorem (in its effective form).

### 3.2 Degrees: the shadow of a dependent type

Mathematically a graded set of generators is a family `C : Z -> Type`, and
a linear map of degree `k` is a family `C n -> Free (D (n + k))`.  OCaml
cannot index `'g` by the degree, so as in Kenzo the degree is passed as an
explicit `int` next to the generator, always as the first argument:

```ocaml
type 'g combination        (* abstract: degree + sorted nonzero terms *)
type ('a, 'b) linear_map = {
  degree : int;
  apply : int -> 'a -> 'b combination;  (* degree of the argument first *)
}
```

In the dependently typed version `'g` becomes `Z -> Type` and the `int`
argument becomes the index.  A well-known difficulty there is that
`D (n + k)` and `D m` with `m = n + k` are not definitionally equal; the
standard remedy (used by Mathlib's `HomologicalComplex` with its
`ComplexShape`) is to have maps between all pairs of degrees `i j` with a
relation saying when they may be nonzero.  This should be decided when the
port starts; the OCaml design should not prevent either option.  The rule
for the OCaml code is therefore: _every function on generators takes the
degree_, even when the generator happens to determine it, because the
dependent version will need it.

### 3.3 Orders, keys and generator dictionaries

Kenzo keeps combinations sorted with `cmpr`.  This is essential, both for
efficiency and to have a normal form (decidable equality of chains).
Polymorphic comparison is not allowed (it does not exist in Rocq or Lean
and it would compare closures), so each generator type comes with a
dictionary, built compositionally along with the construction:

```ocaml
type 'g generators = {
  compare : int -> 'g -> 'g -> comparison;   (* total order per degree *)
  memo : 'v. ('g -> 'v) -> ('g -> 'v);       (* see section 4 *)
  print : int -> 'g -> string;
}
val pair_generators : 'a generators -> 'b generators -> ('a * 'b) generators
```

The `memo` field needs a polymorphic record field (OCaml has these; in
Lean it is a field with a universally quantified type, in Rocq a record
over `forall V, ...`).  In Lean this dictionary is exactly a type class
instance (`LinearOrder`, `Repr`, and a memoization class), and the explicit
records of the OCaml code turn into instance arguments.  Generators must
stay first-order data (integers, lists, tuples, variants), never closures,
so that they have decidable equality, an order, and a trie (section 4).

### 3.4 Chain complexes, effective complexes, reductions

```ocaml
type 'g chain_complex = {
  generators : 'g generators;
  differential : ('g, 'g) linear_map;          (* degree -1 *)
}
type 'g effective_chain_complex = {
  complex : 'g chain_complex;
  basis : int -> 'g list;                      (* finite basis per degree *)
}
type ('c, 'd) reduction = {
  top : 'c chain_complex;  bottom : 'd chain_complex;
  f : ('c, 'd) linear_map;  g : ('d, 'c) linear_map;
  h : ('c, 'c) linear_map;
}
type ('c, 'd, 'e) equivalence = {             (* C <<= D =>> E *)
  left : ('d, 'c) reduction;  right : ('d, 'e) reduction;
}
type 'c effective_homology =
  | Effective_homology :
      ('c, 'd, 'e) equivalence * 'e effective_chain_complex ->
      'c effective_homology
```

Points to note:

- "Locally effective" versus "effective" is a difference in _type_, not a
  runtime tag (`:locally-effective` in Kenzo).  `homology` only accepts an
  `effective_chain_complex` or something with `effective_homology`.
- The intermediate complexes `D` and `E` of an object with effective
  homology are not part of its type (they are implementation choices), so
  they are existentially quantified.  This is the one essential use of a
  GADT.  In Lean it is a structure with type fields (`D E : Z -> Type`) or a
  Sigma type.
- The fields of these records are exactly the data; the dependently typed
  version adds proof fields: `d o d = 0`, `d f = f d`, `f g = id`,
  `d h + h d = id - g f`, `f h = 0`, `h g = 0`, `h h = 0`, and for
  effective complexes that `basis n` enumerates the generators of degree
  `n` (a `Fintype`/`Fin k` equivalence).  The `.mli` comments state these
  as invariants now, and the tests check them on samples.
- Coefficients: see section 6.

### 3.5 Simplicial sets

Kenzo represents a simplicial set by its non-degenerate simplices and faces
into abstract simplices, that is, by the Eilenberg-Zilber normal form
`X_n = sum over surjections [n] -> [m] of NX_m`.  That is a good, meaningful
representation and should be kept:

```ocaml
type degeneracy        (* abstract: a surjection [n] -> [m] in Delta *)
type 'g abstract_simplex = { degeneracy : degeneracy; simplex : 'g }
type 'g simplicial_set = {
  simplices : 'g generators;                 (* non-degenerate ones *)
  face : int -> int -> 'g -> 'g abstract_simplex;
    (* face i n x = d_i x for x non-degenerate of dimension n *)
}
val chains : 'g simplicial_set -> 'g chain_complex   (* normalized *)
```

Kenzo encodes degeneracy operators and simplices of `Delta` as bitmasks.
Inside an abstract type that encoding can stay (it is efficient); the
specification should be the mathematical one (a strictly decreasing list
of indices, or a surjection in `Delta`), so that a Rocq or Lean version can
first use the specification and later prove the bitmask implementation
correct.

The dependently typed embellishment: `NX : N -> Type`, faces
`forall n (i : Fin (n + 2)), NX (n + 1) -> AbstractSimplex NX n`, the
simplicial identities as proof fields, and a theorem that this determines a
simplicial set in the usual sense (a functor `Delta^op -> Type`, as in
Mathlib's `SSet`).  Products need the invariant that the two degeneracies
have no common index (otherwise the pair is degenerate); that is a subtype.

### 3.6 No inheritance: explicit forgetful maps

Kenzo's "a simplicial set is a coalgebra is a chain complex" becomes
explicit functions: `chains` (the normalized chain functor), and
`coalgebra_of`, whose coproduct is Alexander-Whitney.  A simplicial group
is a record containing a simplicial set plus multiplication and inverse as
simplicial maps; an abelian simplicial group adds nothing to the data but a
commutativity invariant, which in OCaml is just a different type
(`'g abelian_simplicial_group`, a record wrapping the group), so that
functions that need commutativity (`W-bar` iterated, `K(pi, n)`) can ask for
it.  These records map one to one to Lean `structure ... extends ...`.

### 3.7 Objects with effective homology

In Kenzo the effective homology hangs in a mutable slot and is found by
dispatching on the origin.  In a typed setting the natural thing is to make
the theorem the function: the constructions take and return objects
_paired with_ their effective homology:

```ocaml
type 'g space = {
  simplicial_set : 'g simplicial_set;
  effective_homology : 'g effective_homology;
}
val loop_space : 'a space -> 'a loop space   (* X 1-reduced *)
val total_space : ('b, 'f) fibration -> ('b, 'f) twisted space
```

This is precisely the constructive reading of "if `X` has effective
homology then so does `Omega X`".  Building the effective homology record
is cheap (it only builds closures; the work happens when they are
evaluated), so no laziness is needed for this.  If it turns out some
construction has an expensive set-up, the field can become a `Lazy.t`.
Preconditions ("1-reduced", "simply connected") are runtime checks raising
`Invalid_argument` in OCaml and hypotheses in Rocq or Lean.

### 3.8 Iterated constructions

`loop_space x n` and `k_z n` in Kenzo iterate a construction a runtime
number of times.  The generator type then depends on `n`
(`'a loop loop loop`), which OCaml cannot express as a function of an
`int`.  Three options:

1. An existential package: `type some_space = Space : 'g space ->
   some_space`, returned by the iterating function.  Simple, and enough to
   compute homology, since the result only needs the dictionary, not the
   type.
2. A GADT of naturals indexing the type (`(_, _) iterate`), which in Lean
   becomes a type-level function defined by recursion on `n`
   (`LoopGen^[n] X`), the honest dependent version.
3. Only provide the single-step construction and let the user write the
   composition.

The default is 1 for the user-level functions, with a comment pointing to
2 as the dependent version.  The Whitehead tower (stage 6) is the same
situation: `X_{n+1}` is a twisted product over `X_n`, so its type grows at
every step.

### 3.9 Homology groups

```ocaml
type abelian_group = { rank : int; torsion : Z.t list }
  (* Z^rank + Z/t1 + ... + Z/tk, 1 < t1 | t2 | ... | tk *)
```

Kenzo prints "Component Z/2Z"; the invariant-factor form above is the
canonical one and is what tests compare.


## 4. Caching without state

### 4.1 Why caching is essential

Kenzo's caching is not an optional speed-up.  The perturbation series
`sum (-h delta)^i` and the nested reductions of loop spaces and Whitehead
towers evaluate the same morphism on the same generator over and over;
without caching, computations of `pi_5(S^3)` or `H_n(Omega^2 S^3)` blow up
exponentially.  In Kenzo every `:gnrt` morphism has, per degree, a vector
of results sorted by generator, searched by bisection, with a policy based
on running time and a periodic cleanup when there are more than `10^5`
results.  Together with the global uniqueness of objects by origin, this
means that a morphism is computed at most once per generator in the whole
session.

### 4.2 Options

- **State passing** (a cache threaded through all computations, or a state
  monad).  This is the textbook pure answer, but it pollutes every type
  (every morphism returns a new cache), and the cache is heterogeneous: it
  contains tables for morphisms on all kinds of generator types, which in a
  typed language requires either dynamic typing or a cache type that mirrors
  the whole construction.  The functions would no longer be the
  mathematical functions.  Rejected.
- **Eager tabulation.**  For _effective_ complexes the bases are finite, so
  the differential can be tabulated per degree.  This is the right thing
  for the small end of each reduction (and the Smith normal form needs the
  matrices anyway), but it does not apply to locally effective complexes,
  whose generators cannot be enumerated.
- **Lazy memo tries** (Hinze, "Memo functions, polytypically!"; Elliott's
  MemoTrie).  A memoized function is represented by an infinite lazy data
  structure indexed by the structure of the argument: a lazy binary tree for
  integers, nested tries for pairs, a recursive trie for lists.  Building
  the trie costs nothing; looking up a generator forces the path to it and
  the value at the end, which is then shared by every later lookup.  It is
  purely functional (laziness is semantically invisible), needs no global
  state, and is typed.

### 4.3 The proposed approach

Use lazy memo tries, behind a single interface whose _specification is the
identity_:

```ocaml
val memo_int : (int -> 'v) -> (int -> 'v)
val memo_pair :
  (('a -> 'v) -> ('a -> 'v)) -> (('b -> 'v) -> ('b -> 'v)) ->
  ('a * 'b -> 'v) -> ('a * 'b -> 'v)
val memo_list : ...
(* specification: memo f = f, extensionally *)
```

The memoizer of a generator type is part of its dictionary (section 3.3),
built along with the construction, just like the order.  The constructor of
a linear map defined on generators memoizes it (per degree: a memoized
function of the degree returning a memoized function of the generator).
`Lazy.t` occurs only in the module that implements the tries.

Consequences and rules:

- **Build once, share by name.**  A cache lives as long as the closure that
  holds it.  Constructing `loop_space x` twice gives two caches; Kenzo's
  origin table prevented that automatically.  Here it is a programming
  discipline: all objects and morphisms are built at construction time and
  passed around; functions that _evaluate_ (on generators or combinations)
  never build morphisms.  This is also the mathematically natural split
  between constructing a reduction and applying it.
- **What to memoize.**  As in Kenzo, morphisms defined on generators
  (differentials of constructed complexes, the `f`, `g`, `h` of reductions,
  the perturbation series) are memoized; morphisms defined on combinations
  (sums, zero, identity, composition when it is cheap) are not.  Kenzo's
  two strategies thus become two constructors with different meanings
  (linear extension of a function on generators, versus a function on
  chains asserted to be linear), not a keyword.
- **No eviction.**  Lazy tries only grow; Kenzo's `clean-results` has no
  pure counterpart.  If memory becomes a problem, the remedy is to scope
  caches: construct the objects inside the function that does one big
  computation, so that everything is garbage collected afterwards.  This
  is a known risk for the largest computations (section 9).
- **Porting.**  In Lean, `Thunk` is a memoized lazy value, so the tries
  translate directly; alternatively `memo` is defined as the identity and
  given a fast implementation with `@[implemented_by]` (using an unsafe
  cache), which is the standard Lean idiom and keeps proofs about `memo`
  trivial.  In Rocq, `memo` is defined as the identity (so all reasoning
  ignores it) and extraction maps it to the OCaml trie implementation with
  `Extract Constant`.  In both cases the theorem `memo f = f` is all the
  proofs ever need.

### 4.4 Object identity and printing

Kenzo uses its origins for three things: sharing caches (handled above),
printing (`[K12 Chain-Complex]`, and `orgn` as a description), and cheap
symbolic tests (the BPL checks whether the perturbation's origin is
`zero-mrph` to skip work).  The second can be a plain description string
(or a small syntax tree) in the records, for printing only; the third
should become a structural fact (a variant `Zero | Linear of ...` for
linear maps), so that no function looks at names.


## 5. Termination and partiality

Rocq and Lean require total functions, so the OCaml code should already
make clear why each recursion terminates.

- **Perturbation series.**  Kenzo computes `sum_i (-h delta)^i x` by
  iterating until the term is zero.  This terminates because `h delta` is
  locally nilpotent, in all of Kenzo's uses because the perturbation lowers
  a filtration degree (the degree in the base of a twisted product, the
  bar/cobar length) that `h` does not raise.  The total version must carry
  that reason: a perturbation comes with a bound function (an `int` per
  generator bounding the number of nonzero terms), the series is computed
  by structural recursion on the bound, and the OCaml code checks that the
  next term is indeed zero (an assertion, a proof obligation later).  This
  makes the nilpotency hypothesis of the BPL explicit in the types, which
  is mathematically honest.
- **Smith normal form and normalization of combinations** recurse on the
  size of matrices and lists.
- **Faces and degeneracies** recurse on dimensions.
- **Iterated constructions** recurse on `n`.
- Partial functions (precondition violations) raise `Invalid_argument` and
  say so in the `.mli`; they become functions with proof arguments.
- Kenzo's `+maximal-dimension+` (15) is an artifact of its cache arrays and
  disappears.


## 6. Integers and Smith normal form

- Kenzo uses `fixnum` coefficients and has no protection against
  overflow, apart from Lisp's safety checks.  Smith normal form
  computations can produce large intermediate entries.  The default is to
  use Zarith (`Z.t`), which is installed in the opam switch, is exact, and
  corresponds to `Z`/`Int` in Rocq and Lean (Rocq's extraction even maps
  `Z` to Zarith).  It is accessed through one module so that it could be
  replaced by checked native integers if Zarith turns out to be too slow
  for coefficients that are almost always tiny.
- Kenzo's `new-smith.lisp` (1467 lines) uses mutable sparse matrices with
  linked cells.  The pure version should use sparse matrices as sorted
  association lists (or `Map`), with a straightforward elimination.  The
  effective complexes Kenzo produces for `pi_6(S^3)` have bases of some
  hundreds or thousands of generators per degree, so sparsity matters but
  mutability does not.
- `chml-clss` (cohomology classes needed for the Whitehead tower) is
  computed from the Smith normal form and should be specified as such: a
  cocycle representing a generator of `H^n = Hom(H_n, Z)` (Hurewicz:
  `H_{n-1} = 0`).


## 7. Rocq versus Lean

The design above aims to be neutral, but some notes:

- Lean has type classes that match the generator dictionaries directly,
  `Thunk` for memoization, `@[implemented_by]` for efficient
  implementations of pure specifications, and Mathlib has
  `HomologicalComplex`, `SSet` and Smith-normal-form-like results to relate
  to.  Its computational story (compiled code) makes it possible to run
  the computations in Lean itself.
- Rocq has better extraction to OCaml, which fits a workflow where the
  OCaml code is replaced by extracted verified code module by module.
  Laziness is not available in the logic, so memoization is extraction
  only.  There is prior work: Kenzo-related formalizations in Coq/SSReflect
  (Heras, Dénès, Mörtberg, Poza, Siles, among others, around 2010-2013),
  including verified Smith normal form and effective homology of bicomplexes.
  It is worth looking at those before the port.
- For both, records of functions, explicit dictionaries, sorted lists with
  invariants, and structural recursion on explicit bounds are the safe
  subset.  Functors, first-class modules, polymorphic variants, objects
  and mutable state are not.


## 8. Testing

- Invariant tests on samples: `d o d = 0`, the reduction identities, the
  simplicial identities for faces (and degeneracies), linearity, that
  `basis` enumerates exactly the generators of the right degree.
- Result tests with known values, recorded with their source (Lisp Kenzo
  or the literature): `H_*(S^n)`, `H_*` of Moore spaces,
  `H_*(Omega S^3)` (Z in even degrees), `H_*(Omega^2 S^3)`,
  `H_*(K(Z, 2))` (Z in even degrees), `H_*(K(Z/2, 2))`,
  `pi_3(S^2) = Z`, `pi_4(S^3) = Z/2`, `pi_5(S^3) = Z/2`,
  `pi_6(S^3) = Z/12`, and `pi_5` of the Moore space `M(Z/2, 4)` (`Z/2`, as
  in the Kenzo notebook 21).
- Lisp Kenzo runs (with `(safety 0)`, see `CLAUDE.md`) and is the oracle
  for anything not in the literature, including intermediate results
  (the image of a particular generator under a particular reduction), as
  long as generators are enumerated in the same order.  Matching Kenzo's
  generator orders where reasonable makes such comparisons possible.
- Timing: compare the running time of the same computations with Lisp
  Kenzo, to catch caching mistakes (a missed cache shows up as an
  exponential slowdown, not as a wrong answer).


## 9. Risks and things to watch

- **Memory without cache eviction**, for the largest computations (section
  4.3).
- **Losing sharing by accident**: building a morphism inside a function that
  is called per generator silently loses its cache.  Worth a test that
  counts evaluations on a small example (in the test suite, not the
  library, since counting needs state; a test can count by constructing
  the morphism around a function that returns its call trace).
- **Discrete vector fields**: Kenzo 1.1.9 replaced the classical
  Eilenberg-Zilber and `K(pi, n)` reductions by ones obtained from discrete
  vector fields (Romero-Sergeraert), which are much faster.  These are
  reductions of the same type, so they fit the design; the plan is to
  implement the classical formulas first (simpler, well documented, easier
  to verify) and the vector field versions afterwards, testing them
  against each other.  If the classical versions turn out to be too slow
  for stage 6 at all, the vector field versions move forward.
- **Type complexity**: the generator types of Whitehead tower stages are
  large nested types.  With existential packaging (section 3.8) this stays
  manageable, but error messages will be long.
- **The 1.1.9 oracle itself** has a few failing regression tests; when this
  implementation disagrees with Kenzo, check the literature and the 1.1.7
  code before assuming the new code is wrong.


## 10. Decisions taken as defaults, and open questions

Defaults (each can be changed cheaply now, less cheaply later):

1. `Lazy.t` is allowed, but only inside the memoization module, which is
   specified as the identity.  This is the core of the caching approach.
2. Coefficients are Zarith integers, behind one module.
3. Generators are first-order data with explicit dictionaries (order,
   memoizer, printer); no polymorphic comparison.
4. Degrees are explicit `int` arguments everywhere, standing for the future
   type index.
5. Objects with effective homology are records pairing the object with
   its effective homology; constructions are functions on those records.
6. Scope: stages 1 to 6 of section 2, classical formulas before discrete
   vector fields.
7. Records of functions rather than functors; GADTs only for the
   existential packaging of effective homology and iterated constructions.
8. Perturbations carry explicit nilpotency bounds.

Open questions for the user:

1. Is `Lazy.t` acceptable as "pure" for this project?  (The alternative,
   explicit state passing, would make all types much less meaningful.)

Yes, I think so.  The Rocq version doesn't need to be
efficient.  But wrapping things in such a way that there
are no lazy annotations all over the place would be good.

2. Is Zarith acceptable as a dependency, or should the code use only the
   standard library (native integers with overflow checks)?

Zarith is the standard way to do bignums in Rocq?

3. Is the target of the port Rocq, Lean, or both?  It does not change the
   OCaml design much, but it affects which conventions to anticipate (for
   instance degree indexing in the style of Mathlib's `ComplexShape`).

Rocq, but without further much library (so it should be
mostly self contained) and it should fit reasonably well
in Mathlib's ecosystem.

4. Is stage 6 (homotopy groups via the Whitehead tower) the intended end
   point of "basic functionality", and should the discrete vector field
   reductions be part of it?

Basic is basic, but it would be good if extending it would be
anticipated.
