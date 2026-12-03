# The HOL Light port of Terzo: outline of the work

Written 2026-12-03 by Claude (Fable), for the session that does the work.
The goals are Freek's.  The route is a proposal: improve on it where the
work shows a better one, and then change this file in the same commit, so
that it always says what is being done.  `CLAUDE.md` in this directory
says how to work, and `../CLAUDE.md` has the design of Terzo.

A milestone that is done gets a line in `MILESTONES.md` (date and time,
what, how long the whole text takes to load) and its section here shrinks
to that.

## 1. The goals

1. **Terzo computes simplicial homology.**  The functions of Terzo are
   defined in HOL Light, and for every space `sx` that Terzo builds, the
   group that `space_homology sx n` returns is proved isomorphic to the
   `n`-th homology group of the normalized chain complex of the
   simplicial set of `sx`.
2. **Simplicial homology is singular homology, for finite simplicial
   complexes.**  For a finite simplicial complex that group is proved
   isomorphic to the singular homology group of its polyhedron, the
   `homology_group` of `Multivariate/homology.ml`.

The theorems that carry this, with the names they get (the HOL Light
names of the constants are explained below):

    TERZO_COMPLEX_HOMOLOGY                                         (M1)
      |- !e n. valid_effective e
               ==> group_of (smith_homology_group e n) isomorphic_group
                   complex_homology (complex_of (effective_complex e)) n

    TERZO_SPACE_HOMOLOGY               (M2: effective spaces; M4: all)
      |- !sx n. is_space sx
                ==> group_of (space_homology sx n) isomorphic_group
                    simplicial_homology (space_simplicial_set sx) n

    IS_SPACE_SPHERE, IS_SPACE_PRODUCT_SPACE, ...             (M2, M5-M9)
      one for every construction: its result is a space when its
      arguments are

    SIMPLICIAL_EQ_SINGULAR                                         (M3)
      |- !fs n. facets fs
                ==> simplicial_homology (complex_set fs) n
                    isomorphic_group homology_group (n,polyhedron fs)

    TERZO_SINGULAR_HOMOLOGY                    (M3, from the ones above)
      |- !fs n. facets fs
                ==> group_of (space_homology (simplicial_complex fs) n)
                    isomorphic_group homology_group (n,polyhedron fs)

Not goals (see `../CLAUDE.md`): the realization of simplicial sets that
are not complexes; that the realizations of `loop_space`,
`classifying_space` and the Whitehead tower are the spaces of those
names, so the theorem about `homotopy_group sx k` is that it is `H_k` of
the stage that Terzo builds, not that it is `pi_k`; running large
computations inside the logic; the memoization.

The order below is M1, M2, M3 and then M4 to M9: the bridge to singular
homology (M3) needs only M1 and M2, and with them it is the first
theorem of the kind that was asked for, on the smallest case.  M4 to M9
are the rest of goal 1, each usable on its own.

## 2. The two texts

The OCaml text stays the definition of Terzo, and the HOL Light text is
made by hand next to it: no translator.

- `ml/port/NAME.ml` has the definitions of `terzo-ocaml/src/NAME.ml`, in
  the same order, with the same names and the same equations, and
  nothing else (a termination proof where a definition needs one).
- `ml/proof/NAME.ml` has the theorems about them; the files in
  `ml/proof/` without a counterpart are the mathematics that Terzo does
  not have (groups, abstract complexes, exact sequences, polyhedra).
- `ml/terzo.ml` loads everything and prints the number of axioms.

What differs between the texts, and nothing else may:

1. **Names of objects are dropped.**  `Chcm (name, member, d)` is
   `Chcm member d`, `Smst` loses its name, and the functions that only
   pass a name on lose that argument.  The strings in `Cell` and
   `Symbol` are data and stay.
2. **No memoization.**  `memo_*` is the identity: `chain_complex`,
   `effective_chain_complex`, `map_on_generators`,
   `compose_maps_memoized`, `memoize_map` (in `chain_complexes.ml`) and
   the two uses in `whitehead.ml` apply the constructor to the plain
   function.  `memo.ml` is not ported.
3. **Integers are those of HOL** (`:int`), also where HOL's lists count
   in `:num`.  `add_int` and the like keep their names, with the obvious
   definitions; `quotient_int` and `remainder_int` are defined to
   truncate towards zero as OCaml does (HOL's `div` and `rem` are
   Euclidean: the remainder is never negative).  `Overflow` does not
   exist: a theorem is about the run that did not overflow.
4. **`invalid_arg` is a fixed value** (the zero combination, the empty
   list, the argument itself: whatever keeps the definition simple; say
   which in a comment).  The theorems have the membership predicates as
   hypotheses and never say anything about that value.
5. **Constructors are curried** (`Absm d x`, `Cmbn n terms`), as
   `define_type` makes them.
6. **OCaml's library** (`List.filteri`, `List.init`, `List.nth`,
   `List.fold_left`, `string_of_int`, ...) is `ml/port/prelude.ml`, with
   the OCaml names and meanings, indices in `:int`.
7. **Local functions are top-level functions.**  HOL Light has no local
   recursive functions, so a local `let rec` is lifted, with what it
   uses of its surroundings as arguments.  Lift it in the OCaml text
   too, with the same name, so that the texts stay parallel (and run
   `dune test`).
8. **Where a definition is awkward to verify, change Terzo**, not only
   the port: a simpler recursion, a formula in a form that the proof
   wants.  The OCaml tests and the timings in `../CLAUDE.md` say whether
   the change is acceptable.  Record it there.

Guards of the correspondence, both part of M0:

- `tools/parallel.py` pairs every OCaml definition with the HOL Light
  definition of the same name and reports the names that only one text
  has, and the port files whose order differs.  The pairs are what a
  reader checks.
- Tests by evaluation: a test executable of `terzo-ocaml` prints small
  results as HOL Light terms (`ml/tests/expected.ml`: a differential, a
  face, the Smith normal form and the homology groups of small
  complexes), and `ml/tests/run.ml` evaluates the same expressions in
  the logic (`compute.ml` of the distribution, or rewriting with the
  definitions) and compares.

## 3. What is there already

Measured on 2026-12-03 (`../CLAUDE.md`, "HOL Light feasibility"):

- `define_type` takes the datatypes of Terzo as they are.
  `new_recursive_definition` works for `generator`, and fails for
  `simplex` (which nests through two list types): see M0.
- General recursion needs its termination proof written out.
- Core HOL Light loads in 54 s, and `Library/grouptheory.ml` in 110 s
  more.  `Multivariate/homology.ml` with all it needs (`metric.ml`,
  `grouptheory.ml`) loads in 6 minutes from nothing, and the process is
  then 970 MB.

The libraries have (checked by name, `hol-find` shows the statements):

- `Library/frag.ml`: the type `:A frag` of the elements of the free
  abelian group on `:A`, with `frag_of`, `frag_cmul`, `frag_add`,
  `frag_extend`.  Harrison's singular chains are of this type.
- `Library/grouptheory.ml`: `free_abelian_group`,
  `FREE_ABELIAN_GROUP_UNIVERSAL`, `ISOMORPHIC_FREE_ABELIAN_GROUPS` (the
  rank), `quotient_group`, `FIRST_GROUP_ISOMORPHISM_THEOREM`,
  `product_group`, `integer_mod_group` (with `integer_mod_group 0 =
  integer_group`), `group_exactness`, `short_exact_sequence`,
  `SHORT_EXACT_SEQUENCE_QUOTIENT`, `SPLITTING_LEMMA_FREE_ABELIAN_GROUP`,
  `FIVE_LEMMA`, the torsion lemmas around `ISOMORPHIC_GROUP_TORSION`,
  and `FINITELY_GENERATED_ABELIAN_GROUP_AS_PRODUCT_OF_INTEGER_MOD_GROUPS`.
  No matrices, no Smith normal form, no chain complexes.
- `Multivariate/homology.ml`: singular homology with the
  Eilenberg-Steenrod axioms as theorems (`HOMOLOGY_EXACTNESS_AXIOM_1` to
  `_3`, `HOMOLOGY_EXCISION_AXIOM`, `HOMOLOGY_HOMOTOPY_AXIOM`,
  `NATURALITY_HOM_INDUCED`, `HOM_INDUCED_CHAIN_MAP`), deformation
  retracts (`DEFORMATION_RETRACT_RELATIVE_HOMOLOGY_GROUP_ISOMORPHISM`),
  contractible spaces (`TRIVIAL_HOMOLOGY_GROUP_CONTRACTIBLE_SPACE`),
  `GROUP_ISOMORPHISM_INTEGER_ZEROTH_HOMOLOGY_GROUP`, and the affine
  singular simplices `oriented_simplex p l` with
  `SINGULAR_FACE_ORIENTED_SIMPLEX`.  No simplicial sets or complexes, no
  Mayer-Vietoris, no long exact sequence for abstract complexes.

Names of Terzo that HOL Light has too (found by comparing all 325 names
with the names bound in the distribution): `homology_group` and
`standard_simplex` (`Multivariate/homology.ml`), `cartesian_product`
(`sets.ml`), `group_product` (`Library/grouptheory.ml`).  HOL Light has
one name space of constants, so these are renamed in Terzo (M0).  The
types `simplex` and `abelian_group` are fine: constants with those names
exist, but types are a name space of their own.  `basis`, `matrix`,
`cone` and `sphere` are constants of `Multivariate/vectors.ml`,
`topology.ml` and `flyspeck.ml`, which this work does not load; if that
changes, rename them as well.

## 4. Vocabulary of the proofs

These are the constants of `ml/proof/` that the statements use.  The
names are chosen not to collide with Terzo's or the library's.

    group_complex (C:int->A group,d:int->A->A) <=>
      (!n. abelian_group (C n)) /\
      (!n. group_homomorphism (C n,C (n - &1)) (d n)) /\
      (!n x. x IN group_carrier (C n)
             ==> d (n - &1) (d n x) = group_id (C (n - &2)))

    complex_homology (C,d) n =
      quotient_group
        (subgroup_generated (C n) (group_kernel (C n,C (n - &1)) (d n)))
        (group_image (C (n + &1),C n) (d (n + &1)))

Maps of complexes, homotopies between them, the map induced on homology,
a pair of a complex and a subcomplex with its relative homology and its
long exact sequence are defined in the same style (M1 and M3).

    terms_chain [] = frag_0 /\
    terms_chain (CONS (a,g) l) =
      frag_add (frag_cmul a (frag_of g)) (terms_chain l)
    chain (Cmbn n l) = terms_chain l

    complex_of (Chcm member d) =
      (\n. free_abelian_group {g | member n g}),
      (\n. frag_extend (\g. chain (d n g)))

    group_of (Ab r ts) =
      product_group {i | i < r + LENGTH ts}
        (\i. integer_mod_group
               (if i < r then 0 else num_of_int (EL (i - r) ts)))

    simplicial_homology x n = complex_homology (complex_of (chains x)) n

`valid_combination`, `valid_complex`, `valid_effective`, `valid_map`,
`valid_reduction`, `valid_simplicial_set`, ... are the invariants that
the comments of the OCaml text state, one predicate for each structure,
with the same wording in its comment.  They talk about the meaning (the
`chain` of a combination), and about the representation only where a
later function needs it (the terms are sorted and have no zero
coefficient).  `is_space (Space x e)` says that `x` is a valid
simplicial set, that `e` is valid effective homology, and that the left
complex of its equivalence is `chains x`.

## 5. The milestones

### M0. Preparation

In OCaml (each with `dune test`, and the names in `../CLAUDE.md`):

1. Rename `homology_group` and `homology_groups` to
   `smith_homology_group` and `smith_homology_groups`;
   `standard_simplex_set` and `standard_simplex` to `delta_set` and
   `delta` (Kenzo's name); `cartesian_product` to `product_set`;
   `group_product`, `group_inverse` and `group_unit` to
   `simplicial_product`, `simplicial_inverse` and `simplicial_unit`.
2. Add finite simplicial complexes (a file `simplicial_complexes.ml`
   after `finite_simplicial_sets.ml`): `complex_set fs`, the simplicial
   set whose non-degenerate `n`-simplices are the `Vertices l` with `l`
   an increasing list of `n + 1` vertices that is a sublist of one of
   the facets `fs`, and `simplicial_complex fs`, the space
   (`effective_space`, with the simplices listed and sorted).  Tests
   with known values: the boundary of the tetrahedron (`Z`, 0, `Z`),
   the torus with 7 vertices, facets `{i, i+1, i+3}` and `{i, i+2, i+3}`
   modulo 7 (`Z`, `Z^2`, `Z`), and the projective plane with 6
   vertices, facets 124 126 134 135 156 235 236 245 346 456 (`Z`,
   `Z/2`, 0).  The two triangulations were checked numerically (Betti
   numbers over `Q`, `F_2` and `F_3`).
3. Lift the local recursive functions of the files of M1 and M2 (rule 7
   of section 2); those of later files with their milestone.

In HOL Light:

4. `ml/port/prelude.ml`, and `ml/port/datatypes.ml` with `define_type`.
5. A rule for recursive definitions over `simplex` with
   `abstract_simplex`: instantiate `simplex_RECURSION` (it has one
   function for each of the five types involved: the two types, the
   lists of abstract simplices, the lists of letters, and the letters)
   and derive the clauses as they are written.  Write it once, as a
   function that takes the clauses, because `order.ml`,
   `simplicial_sets.ml` and every later file about simplices needs it.
   Likewise check `define` on a function with a measure over
   `generator`.
6. `tools/parallel.py` and the tests by evaluation (section 2).

### M1. Linear algebra: the homology of an effective complex

Needs only `Library/grouptheory.ml`.

Port: `integers`, `order`, `combinations`, `chain_complexes`, `matrices`,
`homology`, `elementary_complexes`.

Proofs, in this order:

1. **The orders** (`proof/order.ml`).  `compare_generator g h = &0 <=>
   g = h`, antisymmetry and transitivity; the same for simplices and the
   other orders.  By the induction theorems of `define_type`.  After
   this the proofs use `=`.
2. **Combinations** (`proof/combinations.ml`).  Each function returns a
   valid combination when its arguments are valid, and means what its
   comment says: `chain (add_combinations c d) = frag_add (chain c)
   (chain d)`, and so on for `scale`, `negate`, `subtract`,
   `combination_of_terms` (which sorts and merges), `sum_combinations`
   and `linear_extension` (which is `frag_extend`).  Also: two valid
   combinations with the same chain are equal.
3. **Abstract complexes** (`proof/complexes.ml`).  `group_complex`,
   `complex_homology`, maps and what they induce on homology;
   `valid_complex c ==> group_complex (complex_of c)`; linear maps of
   Terzo (`Mrph`, with `Zero`, `On_generators`, `On_combinations`) mean
   homomorphisms between the groups of `complex_of`, and `add_maps`,
   `compose_maps`, ... mean sum and composition.
4. **Matrices** (`proof/matrices.ml`).  A sparse row over a finite set
   `J` of columns is an element of `free_abelian_group J`; the rows of
   a matrix generate its row space.  Two facts are all that the
   algorithm uses: a row operation leaves the row space as it is, and
   adding a multiple of column `j` to column `k` is an automorphism of
   `free_abelian_group J` that takes the old row space to the new one.
   The theorem about `diagonal_entries`, by the induction of its own
   recursion: for rows over `J`,

       quotient_group (free_abelian_group J) (row space)
       isomorphic_group
       the product of the Z/d for d in diagonal_entries and of
       CARD J - LENGTH (diagonal_entries ...) copies of Z

   The step that finishes a pivot: when column `j` is zero outside the
   pivot row `[(j,a)]`, the quotient is `Z/a` times the quotient for the
   other rows over `J DELETE j`.  So the statement is by induction for
   all `J`, and no bookkeeping of the finished rows is needed.  The
   termination proof of `reduce` is the lexicographic measure in its
   comment (number of nonzero rows, smallest absolute value).
5. **Invariant factors.**  `Z/d + Z/t` is `Z/gcd + Z/lcm`: the matrix
   with rows `(d,0)` and `(0,t)` is taken to the one with rows `(g,0)`
   and `(0,d t/g)` by row operations and a column automorphism, with
   the Bezout coefficients; so it follows from the two facts of step
   4.  Then `invariant_factors l` gives the same product of cyclic
   groups as `l`, and its result is a chain `1 < t1 | t2 | ...`.
6. **Cancellation** (`proof/groups.ml`).  For a finitely generated
   abelian group `A`, a finite abelian group `T` and finite sets `s`,
   `t`: if `prod_group A (free_abelian_group s)` is isomorphic to
   `prod_group T (free_abelian_group t)`, then `A` is isomorphic to
   `prod_group T (free_abelian_group u)` with `CARD u + CARD s = CARD
   t`.  Route: the torsion elements of the two products correspond, so
   the torsion subgroup of `A` is isomorphic to `T`; modulo torsion,
   `A` is finitely generated and torsion free, so free, of the rank
   that `ISOMORPHIC_FREE_ABELIAN_GROUPS` gives; and `A` is its torsion
   subgroup times that quotient by `SPLITTING_LEMMA_FREE_ABELIAN_GROUP`.
7. **`TERZO_COMPLEX_HOMOLOGY`** (`proof/homology.ml`).  With `Z_n` the
   cycles and `B_n` the boundaries of `C_n`: `differential_matrix e (n +
   1)` has row space `B_n` (through the bijection between positions and
   the basis), so step 4 gives `C_n / B_n`; the same for `d_n` gives
   that `C_n / Z_n`, which is the image of `d_n`, is free of rank
   `matrix_rank (differential_matrix e n)`; the sequence `0 -> Z_n/B_n
   -> C_n/B_n -> C_n/Z_n -> 0` splits; step 6 cancels the free part.

If step 6 turns out to cost more than changing Terzo, the alternative
is to compute `H_n` as `cohomology.ml` computes its classes (a basis of
the cycles, the boundaries in its coordinates), which gives `Z_n / B_n`
without cancelling; but the formula of `smith_homology_group` is
Kenzo's and the standard one, so try step 6 first.

### M2. Simplicial sets and their chains

Port: `simplicial_sets`, `spaces`, `finite_simplicial_sets`,
`simplicial_complexes`, and from `reductions` what `spaces` needs (the
structures, `trivial_reduction`, `effective_homology_of_effective`).

Proofs:

1. Degeneracy operators: `compose_degeneracies`, `face_of_degeneracy`
   and `extract_common_degeneracy` satisfy the simplicial identities
   between faces and degeneracies, and keep `degeneracy_valid`.
2. `valid_simplicial_set`: the face of a member is an abstract simplex
   of the set, one dimension lower, and `d_i d_j = d_(j-1) d_i` for `i <
   j` on abstract faces.  Then `valid_complex (chains x)`.  The proof of
   `d d = 0` in the normalized complex: define on abstract simplices
   `D a` as the alternating sum of `abstract_chain` of the faces; show
   `D a = 0` for degenerate `a` (the faces `d_k s_k` and `d_(k+1) s_k`
   cancel, the others are degenerate), and `D D = 0` from the
   identities.
3. `is_space`, and `TERZO_SPACE_HOMOLOGY` for effective spaces (the
   equivalence is trivial, so this is M1).
4. `IS_SPACE_SPHERE`, `IS_SPACE_MOORE`, `IS_SPACE_DELTA`,
   `IS_SPACE_SIMPLICIAL_COMPLEX`, and for tables in general: a table
   whose faces satisfy the identities gives a space.

### M3. Simplicial and singular homology of a finite simplicial complex

Needs `Multivariate/homology.ml` (see `CLAUDE.md` for its session).  Write
the proof on paper first (`doc/bridge.tex`, in the manner of
`doc/design.tex`): every definition and statement with a proof detailed
enough to formalize from, and have a subagent that did not write it
referee it.  The route:

Definitions.  For facets `fs` (a finite list of nonempty increasing
lists of vertices), the simplices are the nonempty sublists.  The
vertex `v` is the point `\i. if i = v then &1 else &0` of `:num->real`;
the closed simplex of `l` is the set of points with nonnegative
coordinates, zero outside `l`, and sum 1; `polyhedron fs` is the union
of the closed simplices, as a subspace of `product_topology (:num) (\i.
euclideanreal)` (it lies in `standard_simplex k` for `k` the largest
vertex).  The singular simplex of `Vertices l` is `oriented_simplex n
(\j. vertex (EL j l))`.

1. **The comparison map.**  `Gmsm (Vertices l)` goes to that singular
   simplex; by `SINGULAR_FACE_ORIENTED_SIMPLEX` this commutes with the
   differentials (in a simplicial complex no face is degenerate), so it
   is a map of complexes `phi` from `complex_of (chains (complex_set
   fs))` to the singular chains of the polyhedron, natural for
   subcomplexes.
2. **Algebra** (`proof/exact.ml`, no topology).  For a complex and a
   subcomplex: relative cycles and boundaries as in `homology.ml`
   (`singular_relcycle`), the three exactness statements of the long
   exact sequence, in the form of `HOMOLOGY_EXACTNESS_AXIOM_1` to `_3`,
   and that a map of pairs commutes with the connecting map.  Harrison's
   proofs of the axioms are this algebra for singular chains and can be
   followed.  Algebraic excision: if the generators of `C` are those of
   `C'` and `D` together, and those of `D'` the common ones, then `(C',
   D') -> (C, D)` is an isomorphism on relative homology.
3. **Singular chains as an instance.**  `chain_group` with
   `chain_boundary` is a `group_complex` (degrees in `:num` there,
   `:int` here), and its `complex_homology` and relative homology are
   Harrison's groups; so his theorems can be used for the instance.
4. **The full simplex.**  For the complex of all faces of one simplex,
   `phi` is an isomorphism on homology: on the simplicial side the cone
   with the smallest vertex is a contraction, on the singular side the
   closed simplex is convex, so contractible; in degree 0 both groups
   are `Z`, generated by a vertex.
5. **Geometry.**  For a facet `s` of a complex `K` that is not all of
   `K`, with `L` the complex without `s`, the inclusion of the pair
   (closed simplex of `s`, its boundary) in (`|K|`, `|L|`) is an
   isomorphism on relative singular homology.  With `b` the barycentre
   of `s`: the boundary is a deformation retract of the closed simplex
   without `b`, and `|L|` of `|K|` without `b` (the radial projection
   from `b`, the identity on `|L|`); and `HOMOLOGY_EXCISION_AXIOM`
   removes `|K|` minus the closed simplex from the pair (`|K|`, `|K|`
   without `b`).  This is the only place with real topology: the
   formula of the projection in barycentric coordinates and its
   continuity.
6. **Induction on the number of simplices**, for all complexes at once
   (the empty one included): `phi` is an isomorphism on homology in
   every degree.  A full simplex is step 4.  Otherwise take a facet `s`
   and `L` as in step 5.  `phi` is an isomorphism for the boundary of
   `s` (induction) and for the full simplex of `s`, so by `FIVE_LEMMA`
   on the sequences of that pair for its relative groups; by step 5
   and algebraic excision then for the pair (`K`, `L`); and with the
   induction hypothesis for `L` and `FIVE_LEMMA` again, for `K`.  This
   needs no Mayer-Vietoris sequence, and it never has to name a
   generator of `H_m` of a simplex modulo its boundary.

Then `SIMPLICIAL_EQ_SINGULAR` and `TERZO_SINGULAR_HOMOLOGY`.  As
examples, evaluate `smith_homology_group` in the logic for the boundary
of the tetrahedron, and for the torus and the projective plane of M0 if
the evaluation is fast enough: theorems such as

    |- homology_group (&1,polyhedron projective_plane_facets)
       isomorphic_group integer_mod_group 2

### M4. Reductions, equivalences and the perturbation lemmas

Needs only `Library/grouptheory.ml`, as do M5 to M9.

Port: the rest of `reductions`, then `cones`, `bicones`,
`tensor_products`.

1. `valid_reduction`: the two complexes, `f` and `g` maps of complexes,
   `h` of degree 1, and the five identities.  A valid reduction gives an
   isomorphism on homology (`f` and `g` are inverse there, by the
   homotopy).  The same for an equivalence, and so
   `TERZO_SPACE_HOMOLOGY` for every space.
2. `trivial_reduction`, `compose_reductions`: valid.
3. The perturbation lemmas.  `valid_perturbation`: `delta` has degree
   -1, `d + delta` is a differential, and the bound holds (the
   composite of `h` and `delta` applied `bound n g` times to `g` is
   zero).  `alternating_series` then is the sum of the series, by the
   recursion on the bound.  `basic_perturbation_lemma`,
   `easy_perturbation_lemma`, the two special ones and
   `perturb_equivalence`: valid.  The proof of the basic lemma is in
   every text on the subject, and was machine checked in Isabelle/HOL by
   Aransay, Ballarin and Rubio ("A mechanized proof of the Basic
   Perturbation Lemma", J. Automated Reasoning, 2008; cited from
   memory, as are the other references of this file).
4. `cone`, with its effective homology; `bicone` and
   `compose_equivalences`; `tensor_product`, `tensor_reductions` and
   `tensor_equivalences`: valid, with the signs of the Koszul rule.
   Cones and bicomplexes were done in Coq by Dominguez and Rubio.

### M5. Cartesian products: the Eilenberg-Zilber reduction

Port: `cartesian_products`.  `product_set x y` is a valid simplicial set;
`alexander_whitney`, `eilenberg_maclane` and `shih_homotopy` form a
valid reduction from the chains of the product to the tensor product of
the chains; `IS_SPACE_PRODUCT_SPACE`.  This is the first milestone whose
proof is long combinatorics (shuffles, and the homotopy).  The theorem
was verified in ACL2 by Lamban, Martin-Mateos, Rubio and Ruiz-Reina
(the normalization theorem, and "Verifying the bridge between
simplicial topology and algebra: the Eilenberg-Zilber algorithm", Logic
J. IGPL, 2014).  Read how they treated the homotopy before starting: if
the recursive definition of Eilenberg and MacLane is easier to verify
than the closed formula of `shih_homotopy`, change Terzo to it (rule 8),
after measuring what it costs.  From here on every milestone starts
with its proof on paper, as M3 does.

### M6. Fibrations

Port: `simplicial_groups`, `twisted_products`.  A valid simplicial
group; a valid twisting operator (the identities of `tau`);
`twisted_product` is a valid simplicial set; `twisting_perturbation`
with `base_dimension_bound` is a valid perturbation of the
Eilenberg-Zilber reduction, and the perturbation it induces on the
tensor product one of the tensor product of the equivalences (the
filtration by the degree of the base); `IS_SPACE_FIBRATION_TOTAL_SPACE`.
The mathematics: Brown, Shih, and Rubio and Sergeraert, "Constructive
algebraic topology" (2002).

### M7. Classifying spaces and Eilenberg-MacLane spaces

Port: `algebras`, `bar`, `classifying_spaces`,
`eilenberg_maclane_spaces`.  The nerve of `Z` and of `Z/m` is a valid
abelian simplicial group, with `circle_reduction`; `W-bar G` is one
when `G` is abelian; `universal_contraction` is a contraction of the
total space; the bar construction with `bar_bound`;
`IS_SPACE_CLASSIFYING_SPACE`, `IS_SPACE_EILENBERG_MACLANE_SPACE`.

### M8. Loop spaces

Port: `loop_groups`, `coalgebras`, `cobar`, `loop_spaces`.  Kan's loop
group of a 1-reduced simplicial set is a valid simplicial group (the
reduced words: `normalize_loop`), `canonical_twisting` a valid twisting
operator, `twisted_product_contraction` a contraction; the cobar
construction with `cobar_bound`; `IS_SPACE_LOOP_SPACE`.

### M9. The Whitehead tower

Port: `cohomology`, `whitehead`.  `cohomology_class` returns a cocycle
of the effective complex whose order is as stated; `cocycle_simplex`
turns a cocycle into simplices of `K(Z/m, n)`, and `whitehead_twisting`
is a valid twisting operator because the cochain is a cocycle;
`IS_SPACE_WHITEHEAD_STAGE`; `homotopy_group sx k` is the homology in
degree `k` of the stage it has built.

M6 to M9 have no machine checked precedent that Claude knows of, and the
published proofs are sketches (the Kenzo documentation, the notes of
Rubio and Sergeraert), so there the proof on paper is real work, and
each of them is a decision of its own for Freek once M5 is done.

## 6. When is a milestone done

- `hol-check ml/terzo.ml` (or the file of the milestone): it loads in a
  fresh HOL Light and there are 3 axioms.  No `CHEAT_TAC`, `HOLE_TAC`,
  `new_axiom` or `mk_thm`.
- `tools/parallel.py` reports no name that only one text has, among the
  files ported so far, and the tests by evaluation pass.
- `dune build` and `dune test` in `terzo-ocaml` pass, without warnings.
- A subagent that did not write them has compared the statements of the
  milestone's theorems with section 1 and with the comments of the
  OCaml text (does `valid_...` say what the comment says, is a
  hypothesis too strong or a conclusion too weak), and what it found is
  repaired.
- The line in `MILESTONES.md`, what was learned in `../CLAUDE.md`, a
  commit.

## 7. Size (an estimate, 2026-12-03)

Asked for by Freek; to be compared with the lines of `MILESTONES.md`.
The basis is thin: the lines of OCaml of each milestone, and one project
of the same kind (`~/claude/hol-light/horned`: 10,900 lines of HOL
Light, of which Opus wrote the last 7,700 in six and a half hours from a
blueprint).  For comparison: `Multivariate/homology.ml` is 11,400 lines
and `Library/grouptheory.ml` 16,400.

| milestone | OCaml | HOL Light (thousands of lines) | hours of agent |
|---|---|---|---|
| M0 preparation | | 1 | 5-10 |
| M1 linear algebra | 840 | 6-9 | 10-20 |
| M2 simplicial sets | 460 | 3-4 | 5-10 |
| M3 singular homology | | 7-9, and a proof on paper | 15-25 |
| M4 perturbation lemmas | 660 | 9-12 | 15-30 |
| M5 Eilenberg-Zilber | 180 | 10-15, and a proof on paper | 30-50 |
| M6 fibrations | 200 | 6-10, and a proof on paper | 15-30 |
| M7 classifying spaces | 700 | 8-12, and a proof on paper | 20-40 |
| M8 loop spaces | 670 | 10-15, and a proof on paper | 25-50 |
| M9 Whitehead tower | 370 | 6-9, and a proof on paper | 15-30 |

Together 65 to 95 thousand lines and 150 to 300 hours.  M0 to M3 are a
quarter of it.  The numbers for M5 to M9 can be wrong by a factor of
two: the proofs there are long combinatorics, and for M6 to M9 they have
to be worked out on paper from sketches first.
