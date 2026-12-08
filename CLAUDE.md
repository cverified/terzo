# Terzo: Kenzo in pure OCaml

## The project

This is a clean reimplementation of the basic functionality of Kenzo, the
Common Lisp system for constructive algebraic topology (effective homology)
by Francis Sergeraert and collaborators.  Its working name is **Terzo**
(Italian for "third"): the -zo of Kenzo (健三) is the 三 of "third son",
and after EAT and Kenzo this is the third system of the family.  The
goals, in order of importance:

1. **Purely functional OCaml.**  No mutable state (see "Purity rules"
   below).  The code will later be ported to Rocq and to HOL Light (and so
   Candle), but OCaml comes first: something that works well in OCaml and
   less well in the proof assistants is not a deal breaker, because
   fitting the more mathematical type systems comes later.  The Rocq
   version should be mostly self-contained (little use of libraries
   beyond the standard library).  Conversions to and from the abstractions
   of the large libraries (Mathlib's `HomologicalComplex`, `SSet`, ...) are
   welcome, but clarity and simplicity come first.
2. **Simple, clean data.**  The data is just the data: variants, pairs,
   lists and native integers, which print readably in the OCaml toplevel
   without `#install_printer`, the way Kenzo prints its objects.
3. **Meaningful types.**  Every type denotes a kind of mathematical object
   (a simplex, a degeneracy operator, a chain, a chain complex, a
   simplicial set, a reduction, an abelian group, ...).  No untyped
   representations (no s-expressions, no `any`), and the types are chosen
   so that they can be embellished in a meaningful way once proofs are
   added: invariants such as `d o d = 0` as proofs that the structures
   carry, preconditions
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

**Layout.**  The project directory is `~/claude/kenzo`; the ports are in
directories with the name Terzo:

- `terzo-ocaml/`: the OCaml port, a dune project (`dune-project`, `src`,
  `test`, `bench`, `top.ml`) with the library `terzo`.  Run `dune` and
  the toplevel from that directory.
- `terzo-hol-light/`: the HOL Light port (see "The HOL Light port"
  below): `PLAN.md` is the outline of the work and `CLAUDE.md` says how
  to work there.
- `doc/`: the design document (`design.tex`), and `CLAUDE.md` and
  `REMARKS.md` in the root.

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
type degeneracy = Dgop of int list
  (* Dgop [i1; ...; ik] with i1 > ... > ik >= 0 is the degeneracy operator
     s_i1 ... s_ik; Dgop [] is the identity *)

type simplex =                    (* a non-degenerate simplex *)
  | Cell of string
  | Vertices of int list
  | Nerve of int list
  | Crpr of abstract_simplex * abstract_simplex
  | Loop of (abstract_simplex * int) list
  | Gbar of abstract_simplex list

and abstract_simplex = Absm of degeneracy * simplex
  (* Absm (d, x) is the degeneracy d applied to the non-degenerate simplex
     x; every simplex of a simplicial set is uniquely of this form *)

type generator =                  (* a generator of a chain complex *)
  | Symbol of string
  | Gmsm of simplex
  | Tnpr of graded_generator * graded_generator
  | Con0 of generator
  | Con1 of generator
  | Bcnb of generator
  | Bcnc of generator
  | Bcnd of generator
  | Abar of graded_generator list
  | Allp of graded_generator list

and graded_generator = Deg of int * generator
  (* Deg (d, g) is the generator g of degree d of its own complex *)

type combination = Cmbn of int * (int * generator) list
  (* Cmbn (n, terms) is an element of C_n: the terms are pairs of a
     coefficient and a generator, sorted by the canonical order of the
     generators, with nonzero coefficients *)
```

A constructor has Kenzo's four-letter name wherever Kenzo has a name for
that kind of object (the list is under "Coding conventions").  These
definitions were tried in the toplevel; values print like this:

```ocaml
Absm (Dgop [3; 1], Cell "s3")
Gmsm (Crpr (Absm (Dgop [4; 2], Cell "s3"), Absm (Dgop [3; 1; 0], Cell "s2")))
Gmsm
 (Loop
   [(Absm (Dgop [3; 1], Cell "s3"), 1); (Absm (Dgop [2; 0], Cell "s3"), -1)])
Gmsm (Gbar [Absm (Dgop [], Nerve [3; 2]); Absm (Dgop [], Nerve [5])])
Cmbn (5, [(1, Tnpr (Deg (3, Gmsm (Cell "s3")), Deg (2, Gmsm (Cell "s2"))))])
```

**The simplices.**  A value of type `simplex` is a _non-degenerate_
simplex (Kenzo's "geometric simplex", `gmsm`); an `abstract_simplex`
`Absm (d, x)` is any simplex (Kenzo's `absm`), with `d` a degeneracy
operator (Kenzo's `dgop`).  In dimension `n`:

- `Cell name`: a named simplex of a finite simplicial set that is given
  by a table of its simplices and their faces: spheres (`Cell "*"`,
  `Cell "s3"`), Moore spaces, user-defined sets.  Kenzo: a symbol.
- `Vertices [v0; ...; vn]` with `0 <= v0 < ... < vn`: a simplex of
  `Delta` or of a subcomplex of it.  Kenzo: a bit mask.
- `Nerve [a1; ...; an]`: a simplex of the nerve of a cyclic group, in bar
  notation `[a1 | ... | an]`, with all `ai` nonzero: `ai <> 0` for `Z`,
  which gives `K(Z, 1)`, and `0 < ai < m` for `Z/m`, which gives
  `K(Z/m, 1)`.  Kenzo: the same list for `K(Z, 1)`; for `K(Z/2, 1)` just
  the integer `n`, which here is `Nerve [1; ...; 1]`, so that one
  construction (with the modulus as argument) gives both.
- `Crpr (x, y)` (Cartesian product): a simplex of a Cartesian product
  `X x Y` or of a twisted product (the total space of a fibration, base
  first): `x` and `y` are abstract `n`-simplices of the factors whose
  degeneracies have no index in common.
- `Loop [(x1, e1); ...; (xk, ek)]`: a simplex of Kan's loop group `G X`,
  a reduced word `x1^e1 ... xk^ek`: the letters `xi` are abstract
  `(n+1)`-simplices of `X` that are not last degeneracies (`n` does not
  occur in their degeneracy), the exponents are nonzero, consecutive
  letters are different, and no index occurs in the degeneracies of all
  letters.  `Loop []` is the base point.  Kenzo: a `loop` of `apowr`s.
- `Gbar [g(n-1); ...; g0]` (bar of a group): a simplex of the
  classifying space `W-bar G`: `gi` is an abstract `i`-simplex of the
  simplicial group `G`, and the whole is non-degenerate (the condition of
  Kenzo's `normalize-gbar`).  `Gbar []` is the base point.

**The generators.**  In degree `n`:

- `Symbol name`: a named generator of a chain complex that is given
  directly, by its basis and differential.  Kenzo: a symbol.
- `Gmsm x` (geometric simplex): the non-degenerate `n`-simplex `x` as a
  generator of the normalized chain complex of its simplicial set.  Kenzo
  has no such constructor: there a simplex is a generator.
- `Tnpr (Deg (p, a), Deg (q, b))` (tensor product): the tensor `a (x) b`
  of `a` in `C_p` and `b` in `D_q`, with `p + q = n`.
- `Con0 b` and `Con1 a`: the cone of `f : A -> B` is `B_n + A_(n-1)`, so
  `b` is in `B_n` (the target, index 0) and `a` in `A_(n-1)` (the source,
  index 1).
- `Bcnb b`, `Bcnc c`, `Bcnd d`: the bicone of `B -> C <- D`, used to
  compose equivalences, is `B_n + C_(n+1) + D_n`.
- `Abar [Deg (d1, a1); ...; Deg (dk, ak)]` (bar of an algebra): the bar
  word `[a1 | ... | ak]` with `ai` in `A_di`, `di >= 1` and
  `n = (d1 + 1) + ... + (dk + 1)`.  Kenzo's `abar` stores `di + 1`.
- `Allp [Deg (d1, c1); ...; Deg (dk, ck)]` (algebraic loop): the cobar
  word with `ci` in `C_di`, `di >= 1` (`di >= 2` for the chains of a
  simplicial set without 1-simplices; a letter of degree 1 occurs in the
  top complex of an equivalence) and `n = (d1 - 1) + ... + (dk - 1)`.
  Kenzo's `allp` stores `di - 1`.

These constructors are enough for stages 1 to 6: every construction
there was checked against the Kenzo sources.  For example the effective
homology of a loop space `G X` goes through the complex
`Cobar (C X) (x) (C X (x) C (G X))`, whose generators look like this, and
composing equivalences nests the bicone constructors:

```ocaml
Tnpr (Deg (3, Allp [Deg (2, Gmsm (Cell "s2")); Deg (3, Gmsm (Cell "s3"))]),
 Deg (4,
  Tnpr (Deg (2, Gmsm (Cell "s2")),
   Deg (2, Gmsm (Loop [(Absm (Dgop [], Cell "s3"), 1)])))))
```

Kenzo's circle (an algebra with generators `*` and `s1`, the effective
homology of `K(Z, 1)`) is the chain complex of the simplicial circle, with
generators `Gmsm (Cell "*")` and `Gmsm (Cell "s1")`.

**Conventions.**

- **Two types, not one.**  Simplices and generators are different kinds of
  objects: faces, degeneracies, twisting operators and group laws only
  make sense for simplices, and tensors, cones and bar words only for
  chains.  `Gmsm` is the passage from a simplicial set to its chain
  complex, made explicit.
- **No records and no type abbreviations.**  OCaml treats `type foo = bar`
  as two names for one type, so an abbreviation is not checked.  Every
  type with a name is therefore a variant type.  Where another language
  would use a record or an abbreviation, the type has one constructor,
  with a short name (`Dgop`, `Absm`, `Deg`, `Cmbn`), because it is written
  in every pattern and printed with every value.  So a degeneracy is not
  accepted where the vertex list of a `Vertices` is expected, and a graded
  generator `Deg (d, g)` is not a term `(c, g)` of a combination.  The
  components are taken by pattern matching.  Such a type costs nothing at
  run time: a constructor with several arguments is stored like a tuple,
  and one with a single argument can be marked `[@@unboxed]`.  A pair or
  a list has no name of its own where it has only one meaning: a term
  `(coefficient, generator)` of a combination, a letter with its exponent
  in a `Loop`.
- **Graded generators.**  `Deg (d, g)` always means "the generator `g` of
  degree `d` of its own complex" (the dependent pair of `d` and an
  element of `C_d`).  This is why `Abar` and `Allp` store the degree in
  the algebra or coalgebra, not the shifted degree as Kenzo does;
  remember the shift when comparing with Kenzo's output.  Degrees are
  only stored where the total degree does not determine them.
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
  product only accepts `Tnpr`), and raise `Invalid_argument` on anything
  else.  The membership predicates describe the domains; in the proof
  assistants they become hypotheses.
- **One canonical order** per datatype, defined by structural recursion:
  constructors in the order of the type definition, then the arguments
  lexicographically, with integers by value, strings as by
  `String.compare`, and lists lexicographically with a proper prefix
  first.  Combinations are sorted by it.  There are no per-complex
  comparison functions.  Code may use what follows from the definition
  (the terms of a combination of tensors are sorted by left degree first;
  `Con0` terms come before `Con1` terms), but should say so.  On
  decreasing lists this order is the numeric order of Kenzo's bit masks.
- **Integral chains.**  Coefficients are integers.  Homology with other
  coefficients is anticipated at the end, in the linear algebra (the
  matrices of an effective complex taken modulo `m`), not by changing the
  type of combinations.
- **Extensions add constructors** (a suspension, a general direct sum).
  The order and the memoizers must then be extended; write them so that
  a forgotten constructor is a compiler warning or a loud failure, not a
  silent default case.

**Structures** are one-constructor types too, with data and functions as
arguments, and with the name first where there is one, for printing (the
toplevel shows `<fun>` for the functions):

```ocaml
type chain_complex =
  Chcm of string * (int -> generator -> bool)
          * (int -> generator -> combination)
  (* name, membership in C_n, differential of a generator of C_n *)

type effective_chain_complex = Eff of chain_complex * (int -> generator list)
  (* a chain complex and a basis of each C_n *)

type linear_map = Mrph of chain_complex * chain_complex * int * action
  (* source, target, degree, and how the map acts *)

and action =
  | Zero
  | On_generators of (int -> generator -> combination)    (* memoized *)
  | On_combinations of (combination -> combination)

type perturbation = Pert of linear_map * (int -> generator -> int)
  (* a perturbation of a differential with its bound, see "Termination" *)

type reduction =
  Rdct of chain_complex * chain_complex * linear_map * linear_map * linear_map
  (* top, bottom, f : top -> bottom, g : bottom -> top, h : top -> top *)

type equivalence = Hmeq of reduction * reduction
  (* C <<= D =>> E: the left and the right reduction, with the same top *)

type effective_homology = Efhm of equivalence * effective_chain_complex
  (* an equivalence, and its right bottom complex with a basis *)

type cochain = Coch of chain_complex * int * (generator -> int)
  (* an integer-valued function on the generators of one degree *)

type simplicial_set =
  Smst of string * (int -> simplex -> bool) * simplex
          * (int -> int -> simplex -> abstract_simplex)
  (* name, membership of the non-degenerate n-simplices, base point, and
     the face with a given index of a non-degenerate n-simplex *)

type simplicial_map =
  Smmr of simplicial_set * simplicial_set
          * (int -> simplex -> abstract_simplex)
  (* source, target, image of a non-degenerate n-simplex *)

type simplicial_group =
  Smgr of simplicial_set
          * (int -> abstract_simplex -> abstract_simplex -> abstract_simplex)
          * (int -> abstract_simplex -> abstract_simplex)
  (* the product and the inverse in the group of all n-simplices *)

type abelian_simplicial_group = Sab of simplicial_group

type twisting_operator =
  Twist of simplicial_set * simplicial_group
          * (int -> simplex -> abstract_simplex)
  (* base B, group G, and tau of a non-degenerate n-simplex of B, an
     abstract (n-1)-simplex of G (the twisting identities) *)

type coalgebra = Clgb of chain_complex * linear_map
  (* a chain complex with its coproduct C -> C (x) C *)

type algebra = Algb of chain_complex * linear_map
  (* a chain complex with its product A (x) A -> A *)

type space = Space of simplicial_set * effective_homology
  (* a simplicial set with the effective homology of its chain complex *)

type abelian_group = Ab of int * int list
  (* Ab (r, [t1; ...; tk]) is Z^r + Z/t1 + ... + Z/tk, with
     1 < t1 | t2 | ... | tk (the invariant factors) *)
```

A chain complex prints as `Chcm ("point", <fun>, <fun>)`, and a function
takes a structure apart in its head:
`let top (Rdct (c, _, _, _, _)) = c`.

Further points:

- **The comments** at these definitions state the invariants that become
  proof obligations: `d o d = 0`, `d f = f d`, the reduction identities,
  that the differential maps generators of `C_n` to combinations of
  `C_(n-1)`, that the basis enumerates `C_n`, the simplicial identities.
- **A linear map** is zero, or given on generators, or given on
  combinations: that a map is zero is a structural fact, never found by
  inspecting names.  A cochain is the cohomology class of the Whitehead
  tower (Kenzo uses morphisms to a unit complex for these).
- **Cohomology classes** (stage 6, `cohomology.ml`): Kenzo's `chml-clss`
  takes the first diagonal entry of the Smith normal form of `d_(n+1)`
  that is not 1, which gives a cocycle that kills a summand of `H_n`
  only when `E_(n-1)` does not interfere.  Here the class is computed
  properly: a basis of the cycles `Z_n` with dual coordinates (row
  reduction of `d_n` keeping the inverse change of basis), the
  boundaries written in those coordinates, and a diagonalization of that
  matrix keeping the column operations.  The summand killed is the
  torsion one of smallest order if there is torsion, and a free one
  otherwise.  The simplices of `K(Z/m, n)` given by cocycles and the
  Whitehead twisting are written for every `m` (Kenzo has separate `Z`
  and `Z/2` versions), so the tower already goes through any cyclic
  group.
- **No inheritance**: explicit functions such as `chains` (the normalized
  chain complex of a simplicial set) and the coalgebra structure
  (Alexander-Whitney).  An abelian simplicial group is a separate type
  wrapping a simplicial group, so that functions needing commutativity
  can ask for it.
- **More structures** are added in the same way when a stage needs them
  (an algebra or a coalgebra is a chain complex with a product or a
  coproduct, a twisting operator goes from a simplicial set to a
  simplicial group): a one-constructor type, with a comment that states
  its invariants.
- **Objects with effective homology**: constructions take and return
  `space`s (`loop_space : space -> space`), the constructive reading of
  "if `X` has effective homology, so does `Omega X`".
- **Preconditions** ("1-reduced", "simply connected") are runtime checks
  raising `Invalid_argument` in OCaml, and hypotheses in Rocq and HOL
  Light.
- **Homology groups** are values of `abelian_group`: `Ab (1, [2; 12])` is
  `Z + Z/2 + Z/12`.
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
  values.  This needs polymorphic recursion (`'v.` annotations) but no
  records: there is one memoizer for each type of list in the data (lists
  of integers, of abstract simplices, of loop letters, of graded
  generators), because one memoizer for all lists, with the memoizer of
  the elements as its argument, would need a record with a polymorphic
  field.  A prototype of exactly this over the datatypes above works (see
  "Experiments").
- A linear map on generators is memoized per degree: by `memo_int` on the
  degree, then `memo_generator` on the generator.
- The interface is specified as the identity (`memo f = f`,
  extensionally).  `Lazy.t` occurs **only** in the file implementing the
  tries: no lazy annotations anywhere else.  The rest of the code builds
  chain complexes and linear maps with functions that memoize, and never
  applies `Chcm` or `On_generators` to a function that is not memoized.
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
- **Two implementations** of the memoization interface, settled by
  measuring (see "Experiments"): the pure lazy memo tries
  (`src/memo_tries/memo.ml`) and hash tables with eviction
  (`src/memo_tables/memo.ml`), both in `terzo-ocaml`.  The lazy tries
  need far too much memory for stage 6, so the hash tables are the ones
  used; `src/dune` chooses between the two (`copy_files#`), and both
  pass the tests.  The hash
  table version keeps its tables in the closures returned by the
  memoizers, hashes keys by structural recursion and compares them with
  the canonical equality, and clears a table when it reaches `10^6`
  entries (Kenzo discards cheap results when it has more than `10^5`).
  Its internal mutable state is allowed in that one file only, because
  the interface is still extensionally the identity.  To free memory,
  construct the objects inside the function doing a large computation.

### Termination

Every recursion terminates for a reason stated in a comment (degree,
filtration, size of a list or matrix).  The perturbation series
`sum (-h delta)^i` is not iterated "until zero" as in Kenzo.  Instead the
bound is part of the datatype: a `perturbation` is a linear map together
with a bound function `int -> generator -> int` (per generator, a bound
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
through a few checked operations in one small file, which raise `Overflow`
on overflow:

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
  there and compare with Kenzo's mutable `new-smith.lisp`.  Outcome
  (2026-12-02): with the classical formulas the effective complexes are
  small.  For `H_8(Omega^2 S^3)` the bases in degrees 7, 8, 9 have 13,
  21 and 34 generators, and for `H_6` of the stage of the Whitehead tower
  of `S^3` that gives `pi_6` 5, 10 and 19.  The diagonalizations take no
  measurable time; all the time (19.3 s and 0.62 s) goes into the
  matrices, that is, into the differentials of the effective complexes
  through the perturbation series.  So arrays are not needed.
- **Classical formulas or discrete vector fields.**  Kenzo 1.1.9 switched
  to discrete vector field reductions for Eilenberg-Zilber and `K(pi, n)`
  because they are much faster.  Implement the classical ones first; if
  stage 6 is impractical with them, the vector field reductions move into
  the basic scope.  Outcome: stage 6 is practical with the classical formulas
  (`pi_6(S^3)` in 0.56 s, see "Overall running time"), so the vector
  field reductions stay outside the basic scope.
- **Memory.**  How far the pure lazy memo tries get on stage 6 (for
  instance `pi_6(S^3)`) before an evicting memoizer is needed.  Measured
  with a prototype of the memo combinators over the datatypes above
  (2026-12-02; 200,000 random generators of nesting depth 3, of which
  about 106,000 distinct, 27 words per key): every distinct key was
  evaluated exactly once, and looking up a key again took about 1.5
  microseconds, but the trie held about 1,370 words per distinct key,
  where a hash table holds the key and 4 words.  The reason: a trie has a
  node for every decision on the way to a key, and a node keeps a
  suspension of about 6 words (a lazy value and its closure) for every
  road not taken.  A fresh node is 81 words for a generator (ten
  constructors), 48 for a simplex, 18 for a list and 24 for one bit of an
  integer, and a key had on average 2.3 generator nodes, 1.8 simplex
  nodes, 12 list nodes and 35 integer nodes of its own.  The integer
  nodes are 60% of the words: every integer, and every character of a
  name, is spelled out bit by bit.  Tuning helps, but not enough: with
  the names as small integers it was 960 words per key, with degeneracies
  and vertex lists as bit masks as well 850, and with one integer trie
  instead of two (one for each sign) 820.  Without mutation the place for
  a result has to exist before its key is seen, so the cost is per
  decision and not per key, and real keys are not shorter than these.
  So the evicting implementation, a hash table behind the same interface,
  will probably be needed early: Kenzo keeps up to `10^5` results.
  Outcome on the real computations (2026-12-02, native code): with the
  tries, `H_8(Omega^2 S^3)` grew past 4.9 GB resident in 10 minutes
  and the machine began to swap, and the stage 6 test suite reached 4.7
  GB; with the hash tables `H_8(Omega^2 S^3)` takes 18 s and 0.9 GB,
  and `pi_6(S^3)` 0.55 s and 36 MB, against 2.6 s with the tries.  The
  hash tables are now the implementation used.
- **The canonical order.**  The order written by structural recursion is
  the definition.  On these datatypes it agrees with OCaml's built-in
  `compare` (checked on 200,000 random pairs of generators and 200,000 of
  simplices in the same prototype; all constructors have arguments, which
  is what makes the two agree).  So
  `compare` at the types `simplex` and `generator` is a drop-in
  implementation.  It is not faster (2026-12-02, release builds, with
  `compare` for the orders and equalities of simplices, abstract
  simplices, generators and graded generators): `H_8(Omega^2 S^3)` took
  22.5 s against 18.4 s, and `pi_6(S^3)` 0.65 s against 0.56 s.  So the
  orders written by structural recursion stay.
- **Overall running time** compared with Lisp Kenzo (2026-12-02, this
  machine: 4 ARM cores, 8 GB; OCaml native code with the hash table
  memoization; Kenzo under SBCL 2.5 with `(safety 0)`, both the classic
  code in package `cat-7` (1.1.7) and the current code in package `cat-9`
  (1.1.9, with the discrete vector fields); CPU times, each computation
  in a fresh process or after `cat-init`):

  | computation             | OCaml  | Kenzo 1.1.7 | Kenzo 1.1.9       |
  |-------------------------|--------|-------------|-------------------|
  | `H_0..6(Omega^2 S^3)`   | 0.16 s | 0.22 s      | 0.13 s            |
  | `H_0..8(Omega^2 S^3)`   | 15.3 s | 66 s        | 249 s             |
  | `H_0..9(K(Z/2, 3))`     | 0.16 s | 0.29 s      | 0.013 s           |
  | `H_0..10(K(Z, 3))`      | 0.05 s | 0.07 s      | 0.0013 s          |
  | `pi_5(S^3)`             | 0.01 s | 0.02 s      | > 50 min          |
  | `pi_6(S^3)`             | 0.56 s | 1.3 s       | > 50 min          |
  | `pi_6(S^2)`             | 2.2 s  | 9.1 s       |                   |

  The results agree (`H_8(Omega^2 S^3) = Z/2 + Z/30`, which Kenzo
  prints as `Z/6 + Z/5 + Z/2` or `Z/2 + Z/3 + Z/5 + Z/2`).  With the
  classical formulas this implementation is 1.4 to 4 times faster than
  Kenzo 1.1.7.  Kenzo 1.1.9 is 10 to 40 times faster on `K(pi, n)`,
  where it uses the discrete vector field reductions, and slower on the
  rest; on the Whitehead tower of `S^3` it did not finish computing
  `H_5` of the second stage within the 50 minute limit, where 1.1.7
  takes 0.01 s (the cause was not investigated).  So the vector field
  reductions are an option for `K(pi, n)`, but stage 6 is practical
  without them.  `pi_7(S^3)` needs more than 3 GB here: it was stopped
  by a memory limit of 3 GB after 44 s.  Kenzo cannot compute it by the
  tower at all: `H_6` of the stage that gives `pi_6(S^3)` is `Z/12`,
  and Kenzo's tower only goes through `Z` and `Z/2`.

  Peak resident memory on the same computations (Kenzo 1.1.7 with
  SBCL, of which 118 MB is SBCL with Kenzo loaded; OCaml with the
  table limit `10^6`):

  | computation             | OCaml  | Kenzo 1.1.7 (minus 118 MB) |
  |-------------------------|--------|----------------------------|
  | `pi_6(S^3)`             | 33 MB  | 258 MB (140 MB)            |
  | `pi_6(S^2)`             | 101 MB | 294 MB (176 MB)            |
  | `H_0..8(Omega^2 S^3)`   | 860 MB | 444 MB (326 MB)            |

  On `Omega^2 S^3` this implementation uses about 2.6 times the memory of
  Kenzo.  The table limit is not the reason: with limits `10^5` and
  `10^4` the peak was 760 MB (15.5 s) and 810 MB (17.2 s).

- **HOL Light feasibility** (2026-12-03, for the proposal in
  `REMARKS.md`; HOL Light of the opam switch `hol-light`).
  `define_type` accepts the datatypes of Terzo as they are, in less
  than a second: `simplex` with `abstract_simplex` (mutual, nested
  through `(abstract_simplex#int)list` and `(abstract_simplex)list`),
  `generator` with `graded_generator`, `combination`, and structures
  with functions as components (`Chcm`, `Mrph` with `action`).
  Recursive functions: `new_recursive_definition` defines mutually
  recursive functions over `generator` directly, but fails
  (`term_pmatch`) over `simplex`, which nests through two list types;
  there the recursion theorem has to be instantiated by hand, or by a
  small rule of our own.  General recursion needs its termination
  proof: `define` did not find one for the merge of two sorted lists
  (`add_terms`), which took `prove_general_recursive_function_exists`
  and three lines with a `MEASURE`.  Evaluating that merge on lists of
  three and four terms by rewriting took 0.14 s.  Loading: the core
  54 s, with `Library/grouptheory.ml` 165 s; `Multivariate/homology.ml`
  with `metric.ml` and `grouptheory.ml` (63,000 lines together) 6
  minutes from nothing, and the process is then 970 MB.  In the library:
  `grouptheory.ml` has free abelian groups, sums and products,
  `integer_mod_group`, quotients, exact sequences, `FIVE_LEMMA` and the
  structure of finitely generated abelian groups, but no matrices or
  Smith normal form; `homology.ml` has singular homology only (its
  `simplicial_chain` is about affine singular simplices), and
  `polytope.ml` defines `simplicial_complex` and `triangulation`
  without homology.  Of the 325 names of Terzo, four are constants of
  files that the port loads (`homology_group`, `standard_simplex`,
  `cartesian_product`, `group_product`); `basis`, `matrix`, `cone` and
  `sphere` are constants of `Multivariate` files that it does not load.

## The HOL Light port

Decided on 2026-12-03 (the discussion is `REMARKS.md` at commit 485e5be).
The outline of the work is `terzo-hol-light/PLAN.md`.

- **The first goal: Terzo computes simplicial homology.**  The functions
  of Terzo are defined in HOL Light, and the group that `space_homology`
  returns is proved isomorphic to the homology of the normalized chain
  complex of the simplicial set, for every space that Terzo builds.
  This is algebra and combinatorics on top of `Library/grouptheory.ml`.
- **The second goal: simplicial homology is singular homology, for
  finite simplicial complexes.**  For a subcomplex of a simplex, given
  by its facets, that homology is proved isomorphic to the singular
  homology (`Multivariate/homology.ml`) of its polyhedron.  Finite
  complexes are enough for now (Freek); the realization of arbitrary
  simplicial sets is not planned.
- **Not planned**: that the realizations of loop spaces, classifying
  spaces and the stages of the Whitehead tower are the spaces of those
  names (Kan, Milnor, Hurewicz), so the theorem about the tower is about
  `H_n` of a stage, not about `pi_n`; large computations inside the
  logic; the memoization.
- **Two parallel texts, made by hand.**  A HOL Light file for each OCaml
  file, with the same names and the same equations.  The names of the
  objects and the memoization are left out, `invalid_arg` is a fixed
  value, and the integers are those of HOL; the full list of what may
  differ is section 2 of the plan.  Where a definition is awkward to
  verify, the OCaml text changes too, so that the texts stay parallel.
  There is no translator: the correspondence is checked by reading the
  pairs of definitions, and by evaluating small cases in the logic and
  comparing them with OCaml.
- **The formalization never makes Terzo slower** (Freek, 2026-12-07).
  A change of the OCaml text for the sake of the proofs (rule 8 of the
  plan) is made only when the benchmarks, run against the code before
  the change (a `git worktree` of the old commit, both executables one
  after the other, three times), show that nothing is slower; a
  difference of a few hundredths of a second on a small computation is
  not noise until a longer run of the same computation says so.
  Otherwise the definition stays and is proved as it is.
- **Names are unique against HOL Light too**, which has one name space
  of constants.  Four names of Terzo are constants of the files that the
  port loads, and get new names as the first step of the port:
  `homology_group` becomes `smith_homology_group`, `standard_simplex`
  becomes `delta` (Kenzo's name), `cartesian_product` becomes
  `product_set`, and `group_product` becomes `simplicial_product`.
  The new HOL Light names avoid `chain` (`Library/wo.ml`),
  `polyhedron` and `simplicial_complex` (`Multivariate/polytope.ml`)
  and `barycentre`: the chain of a combination is `chain_of`, and the
  polyhedron of a complex is `realization`.
- **Finite simplicial complexes** are added to Terzo for the second
  goal: `complex_set facets`, a subcomplex of `Delta` with `Vertices`
  simplices, and `complex_space facets`, its space.
- **The blueprint** for milestones M0 to M9 is `doc/blueprint.pdf`
  (from `doc/blueprint.tex` and `doc/bp-*.tex`): the definitions,
  statements and proofs that the port formalizes.  It found that
  `standard_simplex_set` accepts `Vertices []` in dimension -1 (a bug
  of Terzo, fixed in M0).  The chapter for M6 (2026-12-06) found that
  `fibration_total_space` needs the twisting to be trivial on
  1-simplices: otherwise the perturbation of the tensor product lowers
  the left degree by one only (the referee saw this in examples), and
  the proof that `left_degree_bound` is a bound fails, although no
  example is known where the bound itself fails.  The hypothesis holds
  for a group with one vertex, for a base without non-degenerate
  1-simplices, and for `whitehead_twisting`.  The chapter for M7
  (2026-12-07) found that `classifying_space g sg` is a space under
  two hypotheses that its comment only hints at: the group is reduced
  (one vertex), and the differential of the top complex of the
  equivalence of `sg` vanishes in degree 1 (otherwise the vertical
  bar complex of that top, whose words have letters of degree at
  least 1, is not a complex).  The spaces of `nerve_space` satisfy
  both, and `classifying_space` gives both back, so the tower of the
  `K(pi, n)` is covered.  The proofs of that chapter: `W-bar G` and
  the nerve are valid because they are presented by lists with the
  classical faces and degeneracies (one lemma for both); the
  twisted differential is a derivation for the action of `C(G)`
  because the three Eilenberg-Zilber maps and the twisting
  perturbation are linear over `C(G)` and the perturbation lemma is
  natural; the associativity of the algebra `C(G)` is a corollary.
  No function of Terzo was changed for it.  A referee (an agent with
  the chapter, the earlier chapters and the sources, and its own
  computations) found no false statement, and eight flaws in proofs
  and citations, which are repaired.  The chapter for M8 (2026-12-07)
  found a bug of Terzo: the membership of `vertical_cobar` asked for
  letters of degree at least 2, but the top complex of the effective
  homology of a loop space has generators of degree 1 that are
  differentials of generators of degree 2 (for `G S^3`:
  `d (Bcnb ([s3] (x) unit)) = Bcnc [s3]`), so the vertical cobar
  complex of that top, which the second loop space builds, was not
  closed under its differential.  The letters now have degree at least
  1 (membership is not used in the computations:
  `H_0..8(Omega^2 S^3)` 14.0 s before and after, three runs each).
  It also found the hypotheses of `loop_space sx`, of which its
  comment had only the first two: `X` has one vertex and no
  non-degenerate 1-simplices, the differential of the top complex of
  the equivalence of `sx` vanishes in degree 1, and the effective
  complex has no generators of degree 1.  For the result to satisfy
  them again, `sx` must have all this in degree 2 as well: this is
  `reduced_space m s` (the four conditions in the degrees 1 to `m`),
  and `loop_space` takes an `m`-reduced space to an `(m - 1)`-reduced
  one, so that `G` can be applied `n - 1` times to `S^n`.  The proofs
  of that chapter: the reduced words are a group because pushing a
  letter on a reduced stack is associative (`push_letter`); Kan's
  loop group is valid, for every valid `X`, because it is presented
  by lists (the lemma of M7), the faces being homomorphisms of words
  that are checked on the letters; the cobar construction mirrors the
  bar construction; the contraction of `X x_tau G X` is a contraction
  because `h_hat` is a crossed homomorphism for `h_tilde`, the
  homotopy of the decalage (unlike in M7 the Shih homotopy does not
  vanish on the image of the contraction, `h chi <> 0`; what holds is
  `chi h = 0`); and the twisted complexes are complexes because the
  maps of the Eilenberg-Zilber reduction and the twisting
  perturbation commute with the components of the coaction of `C(X)`
  (with the sign `(-1)^(pn)` in the components, so that the
  naturality lemma of M7 applies as it is).  No function of Terzo
  was changed for it, apart from that membership.  Two referees (one
  for each half of the chapter, with programs of their own) found two
  false statements, both in ranges that are not used: that `G X` is
  reduced was stated also for `m = 0` (`G S^1` has the vertices
  `s1^e`), and the decomposition of the shuffle operator by its first
  `p` steps also for `p` beyond the left degree; and about fifteen
  gaps in proofs and citations.  All are repaired.  They also found
  that the sign of the components of the coaction is only tested
  where `X` has simplices of odd dimension with a non-degenerate back
  face (on `Delta^2` and `Delta^3` the identities hold with the sign
  and fail without it; on `S^2`, `S^3` and `M(Z/2, 2)` both pass).
  The chapter for M9 (2026-12-08) found no wrong result of Terzo.
  Three definitions were changed for the port (rule 8), because their
  recursions, read in HOL Light, did not end outside their domain or
  used `max_int`: `fundamental_simplex` (first case `n <= 1`),
  `cocycle_simplex` (`Invalid_argument` for `n < 1` or `d < n`) and
  the smallest column in `kernel_with_coordinates` (`pi_6(S^3)` 0.51,
  0.50 and 0.51 s before and 0.50, 0.51 and 0.51 s after; `pi_6(S^2)`
  2.14, 2.13 and 2.16 s before and 2.13, 2.15 and 2.16 s after).  The
  hypotheses of `whitehead_stage sx n`: `sx` is a space, `n >= 2` and
  `H_n` is not zero; no connectivity is needed for the stage to be a
  space, and the twisting is trivial on 1-simplices because
  `K(pi, n - 1)` has one vertex.  The proofs: the cohomology class by
  the invariants of the two recursions (dual bases and an echelon form
  for `kernel_with_coordinates`; the invariant of `diagonal_entries`
  with the automorphism of the column operations for
  `diagonalize_with_columns`); `cocycle_simplex` takes the
  `n`-cocycles on `Delta^d` to `d`-simplices of `K(pi, n)` (that it
  is a bijection is not needed and not proved), depends only on the
  class modulo `m`, is additive and compatible with the degeneracies
  for every cochain and with the faces for cocycles (the cocycle
  condition is used in one place, on the triangles `[i-1, i, i+1]` in
  the nerve), by induction on `n` and `d` with the cone of M7; the twisting of
  `whitehead_twisting` is the universal twisting after the simplicial
  map `X -> K(pi, n)` of the cocycle, so it is valid; and the cochain
  of the effective complex, carried to `X` along the reductions, is a
  cocycle of `X`.  The theorem about `homotopy_group sx k` is partial
  correctness: if the climb reaches a stage (`whitehead_climbs`, the
  graph of the recursion), that stage is a space and the group
  returned is its `H_k`.  That the climb ends (the exact sequence of
  Serre in low degrees) and that the group is `pi_k` are not proved.
  Two referees (one for each half, with programs of their own) found
  two false statements, neither in a theorem: the remark on the
  termination needs `X` connected (for the boundary of a tetrahedron
  with an isolated fifth vertex, which has `H_1 = 0`, the stage in
  degree 2 has `H_1 = Z` and the climb does not seem to end;
  `homotopy_group` does not check connectedness), and `define` does
  not accept the lifted `kernel_reduce` and `column_reduce`, which
  need `tail_recursive_definition`; and about twenty smaller points
  (gaps in proofs, citations, definitions).  All are repaired.  One
  of them found that `cohomology_class` can raise `Overflow` where
  `smith_homology_group` does not (the kept columns and coordinates
  are never reduced); this and the missing check of connectedness are
  questions in `REMARKS.md`.
- **The setup** is the kit in `~/claude/hol-light/kit` (the `hol`
  commands; `kit/LAYER.md` is the text for the agent), with the sessions
  running in `terzo-hol-light/ml`.
- **M0 to M3 are done** (2026-12-03, `terzo-hol-light/MILESTONES.md`):
  the goals `TERZO_COMPLEX_HOMOLOGY`, `TERZO_EFFECTIVE_SPACE_HOMOLOGY`,
  `SIMPLICIAL_EQ_SINGULAR` and `TERZO_SINGULAR_HOMOLOGY` are proved,
  with 3 axioms, in 15,000 lines of HOL Light (2,200 of definitions);
  `ml/terzo.ml` loads in 68 s from a session with the libraries.  What
  was learned:
  - `is_space` moved from M2 to M4: without equivalences M2 proves the
    homology of the finite spaces directly
    (`TERZO_FINITE_SPACE_HOMOLOGY`).
  - Bound variables must avoid the constants of HOL Light too: `face`
    (`Multivariate/polytope.ml`) as a bound variable broke
    `valid_simplicial_set`, and `T`, `F`, `delta`, `chain` and `basis`
    are constants as well.
  - The excision of a maximal simplex needs no pasting lemma: the
    radial projection from the barycentre, written with the smallest
    coordinate on the simplex, is already the identity on the rest of
    the complex.  The blueprint follows the formal proof.
  - Evaluation in the logic (`Compute.CBV_CONV`): `smith_homology_group`
    of the boundary of the tetrahedron takes seconds, `H_1` of the
    projective plane with 6 vertices 36 s, `H_1` of the torus with 7
    vertices more than a minute.  So the examples are the first two.
  - `hol-check` takes the libraries from its kept session only when
    the checked file itself `needs` them, so `terzo.ml` and the test
    files name the libraries first.
- **M4 is done** (2026-12-04): reductions, equivalences, the
  perturbation lemmas, cones, bicones and tensor products are valid,
  and `TERZO_SPACE_HOMOLOGY` holds for every space (`is_space`), in
  6,900 more lines of proof; `ml/terzo.ml` now loads in 92 s.  What was
  learned:
  - `Library/iter.ml` (`ITER`, used for the bound of a perturbation)
    fails to load under `type_invention_error := true`, so the port
    loads it with the flag off.
  - `valid_reduction` states the sources and targets of `f`, `g`, `h`
    as equalities of complexes, which holds literally for everything
    Terzo builds; where a construction changes a complex only up to
    membership, `VALID_REDUCTION_EXTENSIONAL` replaces it.
  - The perturbation lemmas are proved once for abstract families of
    additive maps on carriers, and then instantiated with `map_frag`.
  - The review of the statements found four things that later
    milestones would have run into, all repaired: `is_space` also
    says that the effective complex has no generators in negative
    degrees (the effective tensor product needs it);
    `left_degree_bound` (`twisted_products.ml`) is `max 0 p + 1`, not
    `p + 1`, because the top of `fibration_total_space` has bicone
    generators in negative left degree; `VALID_PERTURB_EQUIVALENCE`
    asks only for the bound, and says that the right complex is a
    perturbed complex; `VALID_TENSOR_MAPS` asks only for the
    membership of the tensor complexes.
  - Agents working in parallel prove the same helpers under different
    names; merge them when landing.

- **The Eilenberg-Zilber maps by operators** (2026-12-04, for M5, by
  rule 8 of the plan).  A monotone map `[m] -> [n]` is the list of its
  values, and a _bivariate operator_ is a list of terms
  `(c, (alpha, beta))` (the bivariate simplicial polynomials of the
  ACL2 proof of Lamban, Martin-Mateos, Rubio and Ruiz-Reina).  The
  shuffle map is now given by the recursion
  `EML_(p,q) = (id, s_0) EML_(p-1,q)' + (-1)^p (s_0, id) EML_(p,q-1)'`
  (`shuffle_operator`, 0 for negative arguments), and the Shih homotopy
  by blocks `(k, p)` that apply the `k`-th derivative of a shuffle
  operator to `(s_(k-1)` of a front face of `a`, `d_k^(p-1) b)` (the
  faces from `iterated_faces`), which is the unrolled recursion
  `h_n = -(h_(n-1)' + s_0 (EML AW)_n')` of Eilenberg and MacLane;
  Alexander-Whitney is unchanged.  The recursions have the shapes that
  HOL Light's termination prover handles quickly: conditions at the top
  of the right-hand side, not inside the arguments of `APPEND`, and few
  arguments (with seven, proving that the recursion exists took 12 s).
  Applying the
  recursive operator directly to every generator was measured and
  rejected: with the faces shared between terms, `pi_6(S^3)` took
  0.82 s and `H_0..6(Omega^2 S^3)` 1.68 s (against 0.49 s and
  0.16 s), and without sharing `H_0..8(Omega^2 S^3)` 347 s.  The block
  evaluation was recorded as keeping the old times, but it did not: on
  `K(pi, n)` it was 10 to 15% slower than the code before it (found on
  2026-12-07 by building the old commits: `H_0..12(K(Z, 3))` 1.14 s
  against 1.01 s, `H_0..11(K(Z/2, 4))` 8.85 s against 7.95 s), because
  the table of the shuffles was consulted, and the degeneracies of its
  terms computed again, for every block, also for the blocks that
  vanish.  Repaired the same day: the test is a function of its own
  (`shih_block_vanishes`) that is asked before the table, and the
  tables hold the degeneracies of the terms (`operator_degeneracies`),
  for the shuffle map and the product of `simplicial_group_algebra`
  too (so `shuffle_sign` and `complement_indices` are gone).  Now,
  against the code from before the operators: `H_0..12(K(Z, 3))`
  0.97 s (1.01 s), `H_0..11(K(Z, 4))` 1.06 s (1.08 s),
  `H_0..10(K(Z/2, 3))` 1.09 s (1.13 s), `H_0..11(K(Z/2, 4))` 7.8 s
  (7.95 s), `pi_6(S^3)` 0.51 s (0.51 s), `pi_6(S^2)` 2.15 s (2.17 s),
  `H_0..7(Omega^2 S^3)` 0.21 s (0.22 s), `H_0..8(Omega^2 S^3)` 14.1 s
  and 765 MB (15.4 s and 880 MB).
  The operator identity behind the homotopy is exact:
  `h_n d + d h_(n-1) = 1 - (EML AW)_n - (s_(n-1) d_n, s_(n-1) d_n)` for
  `n >= 1`, whose last term is degenerate (checked for `n <= 7`).

- **M5 is done** (2026-12-04): `VALID_PRODUCT_SET`,
  `VALID_EILENBERG_ZILBER` and `IS_SPACE_PRODUCT_SPACE`, by monotone
  maps (as lists) acting on simplices and bivariate operators, in 12,400
  lines of proof; `ml/terzo.ml` now loads in 130 s.  What was learned:
  - Refereeing the blueprint before the formalization paid: the referee
    found a definition that was too weak (the Shih terms had no end
    point) and the hypotheses that HOL needs where `EL` is taken beyond
    the end of a list, which the formal statements then had from the
    start.
  - With three agents on the three files (two on halves of one file),
    the proofs took one to one and a half hours each.
  - `hol-land` stops on the `needs` lines of a copy (`-f` lands the
    rest) and puts helpers before the section headers; when a copy
    differs from the original only in the agent's part, take the copy.
  - Merging duplicate helpers: check that the statements agree with
    `aconv`, and load from scratch afterwards, since a proof may use the
    name of a bound variable that `REPEAT STRIP_TAC` takes from the
    lemma (`LIST_INIT_EQ` binds `k` where the replaced helper bound
    `i`).
  - `hol-lib` builds a library session with a fixed silence limit of
    60 s, and two `hol-check` runs that need different libraries kill
    each other's library sessions: run them one at a time, and run
    `tests/run.ml` in a clone of the kept `grouptheory` session.
  - Terms in `SUBGOAL_THEN` and `UNDISCH_TAC` are parsed with the
    integer priority without types from the goal: `num` variables need
    annotations there.
- **M6 is done** (2026-12-07): `VALID_TWISTED_PRODUCT`,
  `VALID_TWISTING_PERTURBATION`, `VALID_TWISTED_EILENBERG_ZILBER` and
  `IS_SPACE_FIBRATION_TOTAL_SPACE` (with the hypothesis that the
  twisting is trivial on 1-simplices), in 5,440 lines of proof;
  `ml/terzo.ml` now loads in 153 s.  What was learned:
  - The referee of the blueprint found no false statement, but a
    citation of the special form of a theorem where the general form
    was used (Theorem otherpl(d) is now stated for
    `perturb_equivalence_with_left`), and an agent found an inference
    that does not hold (a complex perturbed by a valid map need not be
    valid; in Theorem fibration the validity comes from the
    equivalence).  Both are repaired in the blueprint.
  - Six agents (three at a time) took 6 to 30 minutes for each group
    of lemmas once the statements and the skeleton were fixed; the whole
    milestone took about an hour after the statements.
  - `fibration_total_space` cannot be evaluated in the logic: its
    homology took more than 5 minutes even in degree 0, and the basis
    of its effective complex more than 2 (evaluation builds the whole
    construction, without memoization).  `tests/run.ml` stops at the
    twisted product, the twisting perturbation and the bounds.
  - Duplicate helpers are found by comparing the conclusions of all
    theorems with `aconv` in a session with `terzo.ml` loaded (a short
    script); a helper that an earlier file has is taken from there,
    even if that means a further `needs` (`simplicial_groups.ml` needs
    `cartesian_products.ml` for `ABSTRACT_MEMBER_DIMENSION`).
  - With the group laws among the assumptions, `ASM_SIMP_TAC` loops
    (the uniqueness of inverses rewrites everything); use the instances
    that are needed.  `MATCH_CONV` leaves a `match` on a pair with a
    constructor partly unreduced; `UNWIND_CONV`, `EXISTS_UNIQUE_REFL`
    and `SELECT_REFL` finish it.
- **M7 is done** (2026-12-07): `VALID_NERVE_GROUP`,
  `VALID_CLASSIFYING_SET`, `VALID_CLASSIFYING_GROUP`,
  `IS_SPACE_CLASSIFYING_SPACE` and `IS_SPACE_EILENBERG_MACLANE_SPACE`,
  in 21,900 lines of proof; `ml/terzo.ml` now loads in 240 s.  The
  only change of the OCaml text was that `nerve_lists` ends for
  `n <= 0` instead of only for `n = 0` (rule 8): `H_0..11(K(Z/2, 4))`
  took 7.87, 7.68 and 7.68 s before and 7.81, 7.76 and 7.72 s after,
  and `H_0..10(K(Z/2, 3))` 1.27, 1.08 and 1.07 s before and 1.11,
  1.09 and 1.09 s after.  What was learned:
  - A formal statement written for the skeleton can be weaker than
    the blueprint: `BAR_TWISTED_COMPLEXES` lacked part (c) of Lemma
    barpert, which the right reduction needs; found when that proof
    was planned, and repaired to the blueprint before the agents used
    it.
  - Load each file in a fresh clone after `hol-land`: a helper that
    an agent put after its first use (`MAP_FRAG_GENERATOR`) loaded in
    the sessions that had it already, but not from scratch.
  - An induction principle among the assumptions (conclusion `P x`
    with `P` a variable) makes `ASM_SIMP_TAC` loop, because `P x`
    matches every term: state it as a theorem
    (`TENSOR_GENERATOR_INDUCT`) and use it with `MATCH_MP_TAC`.
  - `ASM_REWRITE_TAC` after `MP_TAC` of an instance of an assumption
    rewrites the instance to `T`: discharge its hypotheses with
    `ANTS_TAC`.  The defining equations of abbreviations are best
    turned around (`expression = v`), so that `ASM_REWRITE_TAC` does
    not expand them; `EXPAND_TAC "v"` takes any assumption `t = v`
    (also `map_target h = v`).
  - In HOL Light `p + &1 - &1` is `p + (&1 - &1)` and `d + &1 + m` is
    `d + (&1 + m)`; and `MATCH_CONV` under a lambda (`ALL` of a
    `match`) mangles the term, so for words `VERTICAL_BAR_CONS` is
    used instead.
  - Agents (three at a time) proved groups of lemmas once the
    statements and the skeleton were fixed, 20 to 60 minutes each;
    the milestone took about three hours from the statements.
  - The review of the statements (section 6 of the plan) found that
    `VALID_EILENBERG_MACLANE_TOWER` did not say which groups the tower
    holds, which M9 needs for `whitehead_twisting` and the blueprint's
    remark after the theorem claimed: it now says that the group of
    element 0 is `nerve_group m` and that of element `i` the
    `classifying_group` of element `i - 1`.
- **M8 is done** (2026-12-07): `VALID_LOOP_GROUP`,
  `VALID_CANONICAL_TWISTING`, `VALID_SIMPLICIAL_COALGEBRA`,
  `VALID_COBAR`, `VALID_COBAR_EFHM`, `IS_SPACE_LOOP_SPACE`,
  `REDUCED_SPACE_ITERATED_LOOP_SPACE` and
  `IS_SPACE_ITERATED_LOOP_SPACE`, in 25,600 lines of proof (the
  contraction of `X x_tau G X` alone 6,300); `ml/terzo.ml` now loads
  in 316 s.  The formalization found a bug of Terzo:
  `contraction_tilde` and `contraction_pair` took every simplex with
  the name of the base point for a degeneracy of the base point, so
  the contraction was wrong for a simplicial set in which a simplex of
  positive dimension has that name (`S^3` with its 3-simplex named
  `"*"`: `dh + hd = id` fails, now a test).  The blueprint says "a
  degeneracy of the base point", as the proofs need; the test now
  also compares the length of the degeneracy, in OCaml and in the
  port (`DEGENERATE_BASE_POINT_TEST`): `H_0..8(Omega^2 S^3)` 14.29,
  13.97 and 13.91 s before and 14.01, 13.92 and 13.99 s after.  What
  was learned:
  - `hol-check` stops a load that prints nothing for 10 s, and a
    `needs` prints only for phrases of 5 s or more, so one silent
    phrase of more than 10 s fails the check.  It was
    `prove_general_recursive_function_exists` on `contraction_pair`
    with `contraction_hat` (one function on a sum type, 24 s); the
    recursion by `WF_REC` on the measure of the termination, with the
    congruence proved by cases on the sum and on the result of
    `pop_first_letter`, takes 0.5 s.  A proof of `define` or of that
    function that takes more than a few seconds is worth replacing.
  - Among 30 to 50 assumptions, `INT_ASM_ARITH_TAC`
    (`classifying_sets.ml`), which keeps only the arithmetic ones, is
    much faster than `ASM_ARITH_TAC` (`IS_SPACE_LOOP_SPACE` was 6.1
    s); where it is not enough, `INT_ASM_ARITH_TAC ORELSE
    ASM_ARITH_TAC`.  A goal that is a tautology up to the symmetry of
    an equation goes by `TAUT` after `MP_TAC` of the instance of
    `EQ_SYM_EQ`, where `MESON` took 3.6 s.
  - `I` and `o` are constants of HOL Light (`o` is the infix
    composition), so they cannot be bound variables; and
    `string_of_int` is a definition of the port, so the scripts use
    `Stdlib.string_of_int`.
  - `term_match` does not match a pattern `P t` with `P` a variable
    and `t` not a bound variable: an assumption of that shape is
    picked by its structure (`dest_forall`, the antecedent).
  - The kit cuts its output after about 80 lines; a goal is seen whole
    by a tactic that writes `string_of_term w` to a file, and
    `probe_slow := 1.0;;` at the top of a file names every phrase of
    a second or more.
  - `hol-land` puts the helpers of a part before the first lemma of
    the file that follows them in the part: a statement of the
    skeleton that comes before the helpers its proof needs is moved
    down first.
  - The proofs of the contraction needed what the blueprint passes
    over: the case `n - p = 0` of the Shih terms, a pigeonhole on
    monotone lists (`MONOTONE_LONG_REPEATS`), and an induction on the
    size of the word; the formal statements follow the blueprint.
- **M9 is done** (2026-12-08): `COHOMOLOGY_CLASS`,
  `KERNEL_WITH_COORDINATES`, `DIAGONALIZE_WITH_COLUMNS`,
  `COCYCLE_ELEMENT`, `VALID_WHITEHEAD_TWISTING`, `WHITEHEAD_COCYCLE`,
  `IS_SPACE_WHITEHEAD_STAGE` and `TERZO_HOMOTOPY_GROUP` (partial
  correctness), in 10,500 lines of proof; `ml/terzo.ml` now loads in
  366 s.  No function of Terzo was changed.  What was learned:
  - The formalization found a wrong step in the blueprint: in the
    proof of Lemma kernel_with_coordinates (c), the entry of the sum
    in the column `j_1` of the latest pivot is not `c_1` times that of
    `r_(s_1)`, because the older rows can have entries there (`A_0 =
    [(0,1); (1,1)]`, `A_1 = [(1,1)]`).  The statement holds: the
    induction adds the latest row to `y`, which keeps `y` without
    entries in the older pivot columns, and takes its coefficient from
    its pivot column afterwards (`ECHELON_INDEPENDENT`).  The blueprint
    is not changed yet (it awaits Freek's decision).
  - The review of the statements found two conclusions weaker than
    the blueprint, both repaired: `VALID_WHITEHEAD_TWISTING` now says
    that the base is `X` and the group `Gamma_(n-1)` (part (c)), and
    `IS_SPACE_WHITEHEAD_STAGE` that `m` is the order of the cohomology
    class.  What the OCaml comments of `cohomology_class` and
    `kernel_with_coordinates` say beyond the blueprint (the summand of
    smallest order, the extension to a basis of `Z^p`) is not stated,
    and the comments of the theorems say so.
  - Proofs were tested in forks of a kept session with the skeletons
    loaded (`m9base`), on a small frozen prefix of the helpers they
    need: a part then loads in seconds, where a whole file with its
    helpers took a minute.  A prefix that an agent is still changing
    is copied first.
  - `ASM_REWRITE_TAC` rewrites the instance of a lemma that `MP_TAC`
    puts in the goal with the labelled assumptions too, so that a
    statement can come out changed (a nested `IMAGE`);
    `DISCH_THEN(ASSUME_TAC o REWRITE_RULE[...])` keeps the goal as it
    is.  Unfolding a definition with `let`s and then `let_CONV` also
    removes the inner `let`s, so lemmas about the parts are stated, or
    passed through `CONV_RULE(TOP_DEPTH_CONV let_CONV)`, in that form;
    `find_term` names the components of a paired `let`.
  - `INTEGER_TAC` does not prove `--a divides a`; `int_divides` with a
    witness does.  `ASM_MESON_TAC` among 30 assumptions took 5.9 s
    where three explicit steps take no time.
  - `hol-land` again put helpers before the section headers of the
    blueprint; a script moved each header in front of the helpers of
    its section, and a check that the files differ from the landed
    ones only in comments and white space showed that nothing else
    moved.
  - Two agents (the matrix lemmas, and the cocycles) and the main
    thread (the Whitehead tower and `COHOMOLOGY_CLASS`) took about
    four and a half hours from the skeleton; the three files load in
    16, 8 and 5 s.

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

Loading the system defines three packages: `cat-7` (the classic 1.1.7
code, `src/kenzo-7`), `cat-8` and `cat-9` (1.1.9).  For the Whitehead
tower use `cat-7`: in `cat-9` the tower of `S^3` does not get past `H_5`
of the second stage in 50 minutes, while `cat-7` gives `pi_6(S^3)` in
1.3 s (see "Overall running time").  SBCL locks the package
`common-lisp`, so helper macros in a script need names that are not in
it (`step` is).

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
  and `Abar` and `Allp` store unshifted degrees.
- Compare running times with Lisp Kenzo, both to catch caching mistakes (a
  missed cache shows up as an exponential slowdown, not as a wrong answer)
  and because the comparison is interesting in itself.  A test that counts
  evaluations on a small example guards against losing sharing.

## Toolchain

- OCaml 4.14.0 with dune 3.20 (the active opam switch is `rocq.9.0.0`;
  the `4.14.0` switch has the same compiler).  In `terzo-ocaml`, build
  with `dune build` and test with `dune test`.
- Only the standard library.  No ppx, no other packages, unless the user
  agrees.
- Timings: the executable `bench` (`dune build`, then
  `./_build/default/bench/bench.exe omega2-s3 0 8` for homology in a
  range of degrees, or `./_build/default/bench/bench.exe pi s3 6` for a
  homotopy group) prints results with CPU times.
- For interactive use there is a file `top.ml` in `terzo-ocaml`, which loads
  the library into the toplevel (`#use_output "dune ocaml top";;`) and
  opens all its files.  Started with `ocaml -short-paths -init top.ml`,
  the toplevel then prints values and types without the names of the
  files (tried on a small example).
- HOL Light from a script (the shell has the switch `rocq.9.0.0`
  active, and `opam exec` leaves `OCAMLTOP_INCLUDE_PATH` pointing to it,
  so that `topfind` does not find `camlp5`): run

      OCAMLTOP_INCLUDE_PATH=$HOME/.opam/hol-light/lib/toplevel \
      LINE_EDITOR=env opam exec --switch=hol-light -- \
      ~/.opam/hol-light/bin/hol.sh < script.ml > script.out 2>&1

  `~/claude/hol-light/kit/bin/hol.sh` sets this environment itself, and
  the sessions of the kit are started with it.

- For the ports: Rocq 9.0.0 (`rocq`, in the opam switch `rocq.9.0.0`),
  HOL Light (opam switch `hol-light`, `~/.opam/hol-light/bin/hol.sh`), and
  Candle (sources in `/usr/local/git/candle`).  Lean 4 is also installed
  (through `elan`).

## Purity rules

Purity is a hard requirement.  Portability to Rocq and HOL Light is a
preference: OCaml comes first.

- No `ref`, no mutable fields, no `Array`/`Bytes`/`Hashtbl` mutation, no
  `Random`, no global state, no I/O outside the executables and tests.
- `Lazy.t` only in the trie implementation of the memoization, and
  mutable state only in the hash table implementation (see "Caching").
- Write in the plain core of the language: variant types, tuples, lists,
  functions and ordinary (rank-1) polymorphism.  This is what the proof
  assistants have too.  No records and no type abbreviations (see "Types
  of the data"), no objects, no polymorphic variants, no labelled or
  optional arguments, no GADTs, no `Obj`.  The memoization file needs
  polymorphic recursion; anything else outside the plain core needs a
  comment that says why it makes the OCaml code clearly simpler.
- The source files are the only modules: no nested modules, no functors,
  no first-class modules, no private or abstract types, and no `.mli`
  files, so nothing is hidden and no type is defined twice.  The names of
  types, constructors and functions are unique in the whole project.  So
  no name is ever qualified with the name of its file (a file opens the
  files before it), and the files can be read, and loaded into the
  toplevel, as one flat sequence of definitions, the way HOL Light is.
  The modules of the standard library (`List`, `String`) are used as
  they are.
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
- Types and functions have full, mathematical names (`differential`,
  `face`, `degeneracy`, `reduction`, `equivalence`, `loop_space`,
  `twisted_product`), not Kenzo's four-letter abbreviations (`dffr`,
  `dgop`, `rdct`, `hmeq`, ...).  When a function corresponds to a Kenzo
  function, mention the Kenzo name and file in its comment, so the two can
  be compared.
- Constructors are short, because they are written in every pattern and
  printed with every value, and here Kenzo's names are used: where Kenzo
  has a four-letter name for the kind of object, the constructor is that
  name.  These are `Dgop` (degeneracy operator), `Absm` (abstract
  simplex), `Gmsm` (geometric simplex), `Crpr` (Cartesian product), `Loop`,
  `Gbar` (bar of a group), `Cmbn` (combination), `Tnpr` (tensor product),
  `Con0` and `Con1` (cone), `Bcnb`, `Bcnc` and `Bcnd` (bicone), `Abar` (bar
  of an algebra), `Allp` (algebraic loop: a cobar word), `Chcm` (chain
  complex), `Mrph` (morphism), `Rdct` (reduction), `Hmeq` (homotopy
  equivalence), `Efhm` (effective homology), `Smst` (simplicial set),
  `Smmr` (simplicial morphism) and `Smgr` (simplicial group).  Where Kenzo
  has no such name, the constructor is a short word or abbreviation of our
  own: `Cell`, `Vertices`, `Nerve`, `Symbol`, `Deg`, `Eff`, `Pert`, `Coch`,
  `Sab`, `Twist`, `Space`, `Ab`, `Zero`, `On_generators`,
  `On_combinations`.  A type that is added later follows the same rule
  (`Algb` and `Clgb` for algebras and coalgebras).
- Every type and every function has a comment at its definition that
  states its mathematical meaning and its invariants (the future proof
  obligations).

## Git

- Commit every time you interact with the user, both before and after the
  work, with a meaningful message.
- After a commit, `git status` should report a clean working tree; build
  products are kept out by `.gitignore`.
