# The HOL Light port of Terzo: outline of the work

Written 2026-12-03 by Claude (Fable), for the session that does the work.
The goals are Freek's.  The route is a proposal: improve on it where the
work shows a better one, and then change this file in the same commit, so
that it always says what is being done.  `CLAUDE.md` in this directory
says how to work, and `../CLAUDE.md` has the design of Terzo.

For M0 to M9 there is a blueprint, `../doc/blueprint.pdf` (built from
`../doc/blueprint.tex` and `../doc/bp-*.tex` with `pdflatex`): every
definition and statement, with proofs detailed enough to formalize
from, and the HOL Light names.  Follow it, and correct it in the same
commit where the work shows it to be wrong.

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
               ==> normal_abelian_group (smith_homology_group e n) /\
                   group_of (smith_homology_group e n) isomorphic_group
                   complex_homology (complex_of (effective_complex e)) n

    TERZO_SPACE_HOMOLOGY       (M4; for effective spaces already in M2,
                                as TERZO_EFFECTIVE_SPACE_HOMOLOGY)
      |- !sx n. is_space sx
                ==> group_of (space_homology sx n) isomorphic_group
                    simplicial_homology (space_simplicial_set sx) n

    IS_SPACE_SPHERE, IS_SPACE_PRODUCT_SPACE, ...                (M4-M9)
      one for every construction: its result is a space when its
      arguments are (M2 proves the homology of the spheres, Moore
      spaces, Delta and complex_space directly, by
      TERZO_FINITE_SPACE_HOMOLOGY; is_space comes with the
      equivalences in M4)

    SIMPLICIAL_EQ_SINGULAR                                         (M3)
      |- !fs n. valid_facets fs
                ==> simplicial_homology (complex_set fs) n
                    isomorphic_group
                    homology_group
                      (n,realization_topology (facet_simplices fs))

    TERZO_SINGULAR_HOMOLOGY                    (M3, from the ones above)
      |- !fs n. valid_facets fs
                ==> group_of (space_homology (complex_space fs) n)
                    isomorphic_group
                    homology_group
                      (n,realization_topology (facet_simplices fs))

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
   wants.  But never at the cost of speed: the change is made only when
   the OCaml tests pass and the benchmarks, run against the code before
   the change, show that nothing is slower (`../CLAUDE.md`, "The
   formalization never makes Terzo slower"); otherwise the definition
   stays and is proved as it is.  Record the change there.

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
    chain_of (Cmbn n l) = terms_chain l

    complex_of (Chcm member d) =
      (\n. free_abelian_group {g | member n g}),
      (\n. frag_extend (\g. chain_of (d n g)))

    group_of (Ab r ts) =
      product_group {i | i < r + LENGTH ts}
        (\i. integer_mod_group
               (if i < r then 0 else num_of_int (EL (i - r) ts)))

    simplicial_homology x n = complex_homology (complex_of (chains x)) n

`valid_combination`, `valid_complex`, `valid_effective`, `valid_map`,
`valid_reduction`, `valid_simplicial_set`, ... are the invariants that
the comments of the OCaml text state, one predicate for each structure,
with the same wording in its comment.  They talk about the meaning (the
`chain_of` of a combination), and about the representation only where a
later function needs it (the terms are sorted and have no zero
coefficient).  `is_space (Space x e)` says that `x` is a valid
simplicial set, that `e` is valid effective homology, that the left
complex of its equivalence is `chains x`, and that its effective complex
has no generators in negative degrees.

## 5. The milestones

### M0 to M3

Done: see `MILESTONES.md`, and the blueprint for what was proved.  The
theorems are in `ml/proof/`: M1 in `basics.ml`, `combinations.ml`,
`complexes.ml`, `smith.ml`, `invariant.ml` and `smith_homology.ml`; M2
in `simplicial.ml` and `finite.ml`; M3 in `vertex_complexes.ml`,
`relative.ml`, `polyhedra.ml` and `singular.ml` (the last two need
`Multivariate/homology.ml`, nothing else does).  The examples of M3 are
`ml/tests/examples.ml`.  For M4 and later: abstract complexes are pairs
`(groups, differentials)` over `:int` with `group_complex` and
`complex_homology` (`complexes.ml`), with chain maps and what they
induce; the chains of a simplicial set are `complex_of (chains x)`, and
`CHAINS_DIFFERENTIAL` gives their differential as a sum of faces
(`simplicial.ml`).  `is_space` and the `IS_SPACE_*` theorems of the
spheres, Moore spaces, `delta` and `complex_space` were moved to M4,
where the equivalences are; M2 proves their homology directly
(`TERZO_FINITE_SPACE_HOMOLOGY`).

### M4. Reductions, equivalences and the perturbation lemmas

Done: see `MILESTONES.md`.  The theorems are in `ml/proof/`:
`reductions.ml` (`valid_reduction`, `valid_equivalence`, `valid_efhm`,
`is_space`, `TERZO_SPACE_HOMOLOGY`, `IS_SPACE_*`), `perturbation.ml`
(`valid_perturbation` with the bound by `ITER`, the basic, easy and
special lemmas, `VALID_PERTURB_EQUIVALENCE`), `cones.ml`, `bicones.ml`
(`VALID_COMPOSE_EQUIVALENCES`, `VALID_REDUCTION_THEN_EFHM`) and
`tensor_products.ml` (the Koszul rule, `VALID_TENSOR_EFHM`).  For M5
and later: a construction that uses a perturbation lemma proves the
bound condition of `valid_perturbation` from its filtration;
`VALID_REDUCTION_EXTENSIONAL` and `VALID_RETARGET_MAP` move reductions
and maps to complexes with the same membership.

### M5. Cartesian products: the Eilenberg-Zilber reduction

Done: see `MILESTONES.md`.  The blueprint is `doc/bp-m5.tex`; Terzo was
changed by rule 8 (the shuffle map by a recursion on operators, the
Shih homotopy by blocks of the unrolled recursion of Eilenberg and
MacLane; see `../CLAUDE.md`).  The theorems are in `ml/proof/`:
`monotone.ml` (monotone maps as lists, their action on the abstract
simplices of a valid simplicial set: `abstract_action`, `ACTION_*`;
product simplices, `VALID_PRODUCT_SET`), `operators.ml` (bivariate
operators, `operator_then`; the operators of the differentials, of
Alexander-Whitney, of the shuffle map and of the Shih homotopy
`shih_recursion`; `CHAIN_MAP_OPERATORS`, `SHIH_HOMOTOPY_OPERATOR`,
`SHIH_SHAPES`, `TERMS_THAT_VANISH`) and `cartesian_products.ml` (the
evaluation of operators on pairs of simplices, `EVAL_MAP_THEN`, Terzo's
maps as operators `*_EVAL`, `VALID_EILENBERG_ZILBER`,
`IS_SPACE_PRODUCT_SPACE`).  For M6 and later: a map on the chains of a
product is proved by its operator; `FRONT_FACES_ACTION`,
`BACK_FACES_ACTION` and `ITERATED_FACES_ACTION` give the faces of any
valid simplicial set as actions (the coalgebra of M8 uses them).

### M6. Fibrations

Done: see `MILESTONES.md`.  The blueprint is `doc/bp-m6.tex`.  The
theorems are in `ml/proof/`: `simplicial_groups.ml`
(`valid_simplicial_group`, `VALID_SIMPLICIAL_GROUP_LAWS`, the action on
a group `SIMPLICIAL_GROUP_ACTION`; `valid_twisting_operator`; the lists
that end with a step, `ends_with_step`; the twisting of abstract
simplices `TWIST_*`), `filtrations.ml` (`essential_dimension`,
`base_filtration`, `left_filtration`, `ESSENTIAL_DIMENSION_ACTION`,
`EILENBERG_ZILBER_FILTRATIONS`) and `twisted_products.ml`
(`VALID_TWISTED_PRODUCT`, `VALID_TWISTING_PERTURBATION`,
`VALID_TWISTED_EILENBERG_ZILBER`, `TENSOR_LEFT_DEGREE_BOUND`,
`IS_SPACE_FIBRATION_TOTAL_SPACE`).  For M7 and later: a series is
bounded by a filtration that its map lowers (`LEFT_FILTRATION_ITER`,
and the induction in `VALID_TWISTING_PERTURBATION`);
`fibration_total_space` needs a twisting that is trivial on
1-simplices, which `whitehead_twisting` (M9) is.

### M7. Classifying spaces and Eilenberg-MacLane spaces

Done: see `MILESTONES.md`.  The blueprint is `doc/bp-m7.tex`.  The
theorems are in `ml/proof/`: `presentations.ml` (a simplicial set or
group presented by lists with the classical faces and degeneracies is
valid: `PRESENTATION`, `PRESENTATION_GROUP`), `nerves.ml`
(`VALID_NERVE_GROUP`, `degree_one_cycles`, `reduced_simplicial_set`,
the circle reduction, `NERVE_SPACE`), `classifying_sets.ml`
(`VALID_CLASSIFYING_SET`, `VALID_CLASSIFYING_GROUP`,
`UNIVERSAL_TWISTING`, the cone `gbar_cone`), `algebras.ml`
(`valid_algebra`, `VALID_SIMPLICIAL_GROUP_ALGEBRA`, the linearity of
the Eilenberg-Zilber maps and of Brown's maps over `C(G)`), `bar.ml`
(`VALID_BAR`, `BAR_REDUCTION`, `VALID_BAR_EFHM`),
`classifying_spaces.ml` (`LOW_DEGREES`, the contraction, the twisting
by the bar construction, `CLASSIFYING_LEFT_REDUCTION`,
`CLASSIFYING_RIGHT_REDUCTION`, `IS_SPACE_CLASSIFYING_SPACE`) and
`eilenberg_maclane_spaces.ml` (`VALID_EILENBERG_MACLANE_TOWER`,
`IS_SPACE_EILENBERG_MACLANE_SPACE`).  For M8 and later: the
hypotheses `reduced_simplicial_set` and `degree_one_cycles (space_top
sg)` of `IS_SPACE_CLASSIFYING_SPACE` come back in its conclusion; a
series is bounded by a filtration of the words
(`BAR_LENGTH_FILTRATION_ITER`, `left_left_filtration`), and an
identity on the carrier of a tensor product is proved on the tensors
of two generators (`TENSOR_GENERATOR_INDUCT`); `classifying_space` is
not evaluated in the logic, the tests stop at its parts.

### M8. Loop spaces

Done: see `MILESTONES.md`.  The blueprint is `doc/bp-m8.tex`.  The
theorems are in `ml/proof/`: `free_groups.ml` (the reduced words form
a group: `push_letter` is associative), `loop_groups.ml`
(`VALID_LOOP_GROUP`, `VALID_CANONICAL_TWISTING`, by the presentations
of M7), `coalgebras.ml` (`VALID_SIMPLICIAL_COALGEBRA`), `cobar.ml`
(`VALID_COBAR`, `VALID_COBAR_EFHM`), `contractions.ml` (the
contraction of `X x_tau G X`, `LOOP_CONTRACTION`, by the crossed
homomorphism `h_hat` for `h_tilde`) and `loop_spaces.ml` (the slants,
the twisted complexes, `IS_SPACE_LOOP_SPACE`,
`REDUCED_SPACE_ITERATED_LOOP_SPACE` and
`IS_SPACE_ITERATED_LOOP_SPACE`).  For M9 and later: the hypothesis of
`IS_SPACE_LOOP_SPACE` is `reduced_space m s` with `&1 <= m`, and its
conclusion `reduced_space (m - &1) (loop_space s)`, so `ITER k
loop_space (sphere n)` is a space for `k < n`; the local recursive
functions of the four files are top-level functions (rule 7); the
contraction tests for the base point with the length of the
degeneracy as well (a bug of Terzo, see `../CLAUDE.md`), and
otherwise no function was changed for the proofs; `loop_space` is not
evaluated in the logic, the tests stop at its parts.

### M9. The Whitehead tower

Port: `cohomology`, `whitehead`.  The blueprint is `doc/bp-m9.tex`.
The goals, in the files `ml/proof/cohomology.ml`, `cocycles.ml` and
`whitehead.ml`:

- `COHOMOLOGY_CLASS`: for a valid effective complex with `H_n` not
  trivial, `cohomology_class e n` is `(m, Coch E n v)` with `m = 0` or
  `m >= 2`, `v` a cocycle modulo `m`, a cycle on which it is 1 and
  whose multiple by `m` is a boundary, and `H_n` torsion free when
  `m = 0`.  By the invariants of the two recursions
  (`kernel_with_coordinates`: dual bases, and the rows set aside in
  echelon form; `diagonalize_with_columns`: the invariant of
  `diagonal_entries` with the automorphism of the column operations).
- `COCYCLE_ELEMENT`: `cocycle_simplex` (extended by the degenerate
  base point below the dimension `n`) is additive and commutes with the
  degeneracies for every cochain, and with the faces for cocycles; by
  induction on `n` and `d` with the cone of M7 (`gbar_cone`).
- `VALID_WHITEHEAD_TWISTING`: for a cocycle of `X` modulo `m` and the
  groups `cyclic_tower m i` below `n`, the operator is the universal
  twisting after a simplicial map `X -> K(Z/m, n)`, so it is valid,
  with the base `X` and the group `cyclic_tower m (n - 1)`, and
  trivial on 1-simplices.
- `WHITEHEAD_COCYCLE` and `IS_SPACE_WHITEHEAD_STAGE`: the cochain of
  the effective complex, carried to `X` along the reductions, is a
  cocycle of `X`; the stage is a space for every space, `n >= 2` and
  `H_n` not zero (no hypothesis of connectivity).
- `TERZO_HOMOTOPY_GROUP`: if the climb reaches a stage `r`
  (`whitehead_climbs`, the graph of the recursion), then `r` is a space
  and `homotopy_group s k` is `space_homology r k`.  Not proved, and
  not planned: that the climb ends (the exact sequence of Serre in low
  degrees), and that the group is `pi_k`.

For the port: `fundamental_simplex`, `cocycle_simplex` and
`kernel_with_coordinates` were changed in the OCaml text so that their
recursions end on all arguments and no `max_int` is used (measured, see
`../CLAUDE.md`); the local functions to lift are `kernel_reduce`,
`transform_column`, `column_reduce`, `basis_position_loop` and
`whitehead_climb`; `kernel_reduce`, `column_reduce` and
`whitehead_climb` are defined with `tail_recursive_definition`, as
`diagonal_reduce` is (`define` fails on the first two, and the third
has no termination proof), the first with a generic tactic for the side
goal (`TAIL_CASES_TAC` in the prelude); the prelude needs
`List.partition`, `List.assoc_opt`, `List.remove_assoc` and
`List.mem_assoc`.  The two matrix lemmas are
`KERNEL_WITH_COORDINATES` and `DIAGONALIZE_WITH_COLUMNS`, stated with
`rows_map` and `column_transform` (type-checked).  Three facts that
the proofs of M1 have inside them become lemmas of their own: that a
column operation maps a row space onto the row space of the images
(inside `COLUMN_OPERATION`), that row `i` of `differential_matrix` is
the differential of the `i`-th generator (inside
`DIFFERENTIAL_MATRIX`), and the minimality of the fold `best` of
`kernel_reduce`.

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
