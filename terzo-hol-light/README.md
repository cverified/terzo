# Terzo in HOL Light

The functions of Terzo are defined in HOL Light (`ml/port/`), and the
theorems in `ml/proof/` prove that they compute homology.  The
mathematics, with every definition and statement and the proofs that the
formal proofs follow, is the blueprint `../doc/blueprint.pdf` (built from
`../doc/blueprint.tex` and `../doc/bp-*.tex` with `pdflatex`).
`CLAUDE.md` in this directory says how to work here, and `../CLAUDE.md`
has the design of Terzo and the decisions about this port.

## 1. The theorems

1. **Terzo computes simplicial homology.**  For every space `sx` that
   Terzo builds, the group that `space_homology sx n` returns is
   isomorphic to the `n`-th homology group of the normalized chain
   complex of the simplicial set of `sx`.
2. **Simplicial homology is singular homology, for finite simplicial
   complexes.**  For a finite simplicial complex that group is
   isomorphic to the singular homology group of its polyhedron, the
   `homology_group` of `Multivariate/homology.ml`.

The theorems that carry this:

    TERZO_COMPLEX_HOMOLOGY
      |- !e n. valid_effective e
               ==> normal_abelian_group (smith_homology_group e n) /\
                   group_of (smith_homology_group e n) isomorphic_group
                   complex_homology (complex_of (effective_complex e)) n

    TERZO_SPACE_HOMOLOGY
      |- !X n. is_space X
               ==> group_of (space_homology X n) isomorphic_group
                   simplicial_homology (space_simplicial_set X) n

    SIMPLICIAL_EQ_SINGULAR
      |- !fs n. valid_facets fs
                ==> simplicial_homology (complex_set fs) n
                    isomorphic_group
                    homology_group
                      (n,realization_topology (facet_simplices fs))

    TERZO_SINGULAR_HOMOLOGY
      |- !fs n. valid_facets fs
                ==> group_of (space_homology (complex_space fs) n)
                    isomorphic_group
                    homology_group
                      (n,realization_topology (facet_simplices fs))

and one theorem for every construction of Terzo, which says that its
result is a space (`is_space`) when its arguments are, under the
hypotheses that the construction needs: `IS_SPACE_FINITE_SPACE` (for
the tables that pass `valid_table`, the test that `finite_space`
makes), `IS_SPACE_SPHERE`, `IS_SPACE_MOORE`, `IS_SPACE_DELTA`,
`IS_SPACE_COMPLEX_SPACE`, `IS_SPACE_PRODUCT_SPACE`,
`IS_SPACE_FIBRATION_TOTAL_SPACE` (the twisting is trivial on
1-simplices), `IS_SPACE_CLASSIFYING_SPACE` (the
group is reduced, and the differential of the top complex vanishes in
degree 1), `IS_SPACE_EILENBERG_MACLANE_SPACE`, `IS_SPACE_LOOP_SPACE`
(for `m`-reduced spaces, `m >= 1`, which it takes to `(m - 1)`-reduced
ones) with `IS_SPACE_ITERATED_LOOP_SPACE` (`Omega^k S^n` for `k < n`),
and `IS_SPACE_WHITEHEAD_STAGE`.  For the homotopy groups:

    TERZO_HOMOTOPY_GROUP
      |- !s k r. is_space s /\ &2 <= k /\
                 equal_abelian_group (space_homology s (&0))
                   (Ab (&1) []) /\
                 is_zero_group (space_homology s (&1)) /\
                 whitehead_climbs k s (&2) r
                 ==> homotopy_group s k = space_homology r k /\
                     is_space r /\ whitehead_tower s r /\
                     group_of (homotopy_group s k) isomorphic_group
                     simplicial_homology (space_simplicial_set r) k

This is partial correctness: if the climb through the Whitehead tower
reaches a stage `r`, then `r` is a space and the group returned is its
`H_k`.  Not proved, and not planned (see `../CLAUDE.md`): that the climb
ends (the exact sequence of Serre in low degrees); that the
realizations of `loop_space`, `classifying_space` and the stages of the
Whitehead tower are the spaces of those names, and so that the group is
`pi_k`; the realization of simplicial sets that are not complexes;
large computations inside the logic; the memoization.

## 2. The two texts

The OCaml text is the definition of Terzo, and the HOL Light text is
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
   list, the argument itself: whatever keeps the definition simple; the
   comment says which).  The theorems have the membership predicates as
   hypotheses and never say anything about that value.  So a check of
   the arguments that raises `Invalid_argument` is left out, with a
   comment, and the function is the same expression without it; where
   the test is a function of its own (`valid_table`,
   `valid_symbolic_tables`), it is ported too, and theorems connect it
   with the hypotheses (`IS_SPACE_FINITE_SPACE`,
   `VALID_SYMBOLIC_TABLES`).
5. **Constructors are curried** (`Absm d x`, `Cmbn n terms`), as
   `define_type` makes them.
6. **OCaml's library** (`List.filteri`, `List.init`, `List.nth`,
   `List.fold_left`, `string_of_int`, ...) is `ml/port/prelude.ml`, with
   the OCaml names and meanings, indices in `:int`.
7. **Local functions are top-level functions.**  HOL Light has no local
   recursive functions, so a local `let rec` is lifted, with what it
   uses of its surroundings as arguments, in the OCaml text too, with
   the same name, so that the texts stay parallel.
8. **Where a definition is awkward to verify, Terzo is changed**, not
   only the port: a simpler recursion, a formula in a form that the
   proof wants.  But never at the cost of speed: the change is made only
   when the OCaml tests pass and the benchmarks, run against the code
   before the change, show that nothing is slower (`../CLAUDE.md`, "The
   formalization never makes Terzo slower"); otherwise the definition
   stays and is proved as it is.  The changes are recorded there.

The guards of the correspondence:

- `tools/parallel.py` pairs every OCaml definition with the HOL Light
  definition of the same name and reports the names that only one text
  has, and the port files whose order differs.  The pairs are what a
  reader checks.
- Tests by evaluation: a test executable of `terzo-ocaml`
  (`test/hol_expected.ml`) prints small results as HOL Light terms
  (`ml/tests/expected.ml`), and `ml/tests/run.ml` evaluates the same
  expressions in the logic (`compute.ml` of the distribution with the
  definitions, `ml/tests/eval.ml`; `tools/definitions.py` lists the
  definitions) and compares.  `ml/tests/examples.ml` proves the
  singular homology of two small complexes by evaluation.

## 3. The parts

One part for each section of the blueprint, in the order in which
`ml/terzo.ml` loads them, with the port files whose functions the part
proves about (the port files are loaded by the proof files that need
them; `prelude` and `datatypes` come first, and the first file of the
proofs loads the port files up to `simplicial_complexes`).

- **linear algebra** (`bp-complexes.tex`, `bp-smith.tex`; 7.2 thousand lines of
  proof): port `integers`, `order`, `combinations`, `chain_complexes`,
  `elementary_complexes`, `matrices`, `homology`; proofs `basics`,
  `combinations`, `complexes`, `smith`, `invariant`, `smith_homology`.
- **simplicial sets** (`bp-simplicial.tex`; 2.0 thousand lines of proof): port
  `simplicial_sets`, `spaces`, `finite_simplicial_sets`,
  `simplicial_complexes`; proofs `simplicial`, `finite`.
- **singular homology** (`bp-singular.tex`; 5.8 thousand lines of proof): no
  port files; proofs `vertex_complexes`, `relative`, `polyhedra`, `singular`.
- **reductions and perturbation** (`bp-reductions.tex`; 6.9 thousand lines of
  proof): port `reductions`, `cones`, `bicones`, `tensor_products`; proofs
  `reductions`, `perturbation`, `cones`, `bicones`, `tensor_products`.
- **Eilenberg-Zilber** (`bp-products.tex`; 12.4 thousand lines of proof): port
  `cartesian_products`; proofs `monotone`, `operators`, `cartesian_products`.
- **fibrations** (`bp-fibrations.tex`; 5.4 thousand lines of proof): port
  `simplicial_groups`, `twisted_products`; proofs `simplicial_groups`,
  `filtrations`, `twisted_products`.
- **classifying spaces** (`bp-classifying.tex`; 22.0 thousand lines of proof):
  port `algebras`, `bar`, `classifying_spaces`, `eilenberg_maclane_spaces`;
  proofs `presentations`, `nerves`, `classifying_sets`, `algebras`, `bar`,
  `classifying_spaces`, `eilenberg_maclane_spaces`.
- **loop spaces** (`bp-loops.tex`; 25.6 thousand lines of proof): port
  `loop_groups`, `coalgebras`, `cobar`, `loop_spaces`; proofs `free_groups`,
  `loop_groups`, `coalgebras`, `cobar`, `contractions`, `loop_spaces`.
- **Whitehead tower** (`bp-whitehead.tex`; 11.9 thousand lines of proof): port
  `cohomology`, `whitehead`; proofs `cohomology`, `cocycles`, `whitehead`.

The port is 5,800 lines, the proofs 99,000.  The chapter
`bp-texts.tex` of the blueprint describes the changes that the port made
to the OCaml text, the datatypes and the prelude; `bp-data.tex` the
representation; `bp-library.tex` what is used from the libraries.

What a further proof can build on:

- Abstract complexes are pairs `(groups, differentials)` over `:int`
  with `group_complex` and `complex_homology` (`complexes.ml`), with
  chain maps and what they induce; the chains of a simplicial set are
  `complex_of (chains x)`, and `CHAINS_DIFFERENTIAL` gives their
  differential as a sum of faces (`simplicial.ml`).
- A construction that uses a perturbation lemma proves the bound
  condition of `valid_perturbation` (the bound by `ITER`) from a
  filtration that its map lowers: the base degree (`LEFT_FILTRATION_ITER`
  and the induction in `VALID_TWISTING_PERTURBATION`), the length of the
  words (`BAR_LENGTH_FILTRATION_ITER`, `left_left_filtration`).
  `VALID_REDUCTION_EXTENSIONAL` and `VALID_RETARGET_MAP` move reductions
  and maps to complexes with the same membership.
- A map on the chains of a product is proved by its bivariate operator
  (`operators.ml`, `*_EVAL` in `cartesian_products.ml`);
  `FRONT_FACES_ACTION`, `BACK_FACES_ACTION` and `ITERATED_FACES_ACTION`
  give the faces of any valid simplicial set as actions of monotone maps.
- A simplicial set or group presented by lists with the classical faces
  and degeneracies is valid (`PRESENTATION`, `PRESENTATION_GROUP`);
  the nerves, `W-bar` and Kan's loop group are proved valid this way.
- An identity on the carrier of a tensor product is proved on the
  tensors of two generators (`TENSOR_GENERATOR_INDUCT`).
- `fibration_total_space`, `classifying_space` and `loop_space` are not
  evaluated in the logic (too slow without memoization); the tests stop
  at their parts.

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
long exact sequence are defined in the same style.

    terms_chain [] = frag_0 /\
    terms_chain (CONS (a,g) l) =
      frag_add (frag_cmul a (frag_of g)) (terms_chain l)
    chain_of (Cmbn n l) = terms_chain l

    complex_of (Chcm member d) =
      (\n. free_abelian_group {g | member n g}),
      (\n. frag_extend (\g. chain_of (d n g)))

    group_of (Ab r ts) =
      product_group {i | i < num_of_int r + LENGTH ts}
        (\i. integer_mod_group
               (if i < num_of_int r then 0
                else num_of_int (EL (i - num_of_int r) ts)))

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

## 5. The libraries

`Library/grouptheory.ml` (with `Library/frag.ml`) is the basis of
everything; `Multivariate/homology.ml` is needed only by
`proof/polyhedra.ml` and `proof/singular.ml` (and `tests/examples.ml`),
and `Library/iter.ml` for the bounds of the perturbations (it loads only
with `type_invention_error` off).  Core HOL Light loads in 54 s,
`Library/grouptheory.ml` in 110 s more, and `Multivariate/homology.ml`
with all it needs in 6 minutes from nothing (the process is then
970 MB).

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
  retracts, contractible spaces
  (`TRIVIAL_HOMOLOGY_GROUP_CONTRACTIBLE_SPACE`),
  `GROUP_ISOMORPHISM_INTEGER_ZEROTH_HOMOLOGY_GROUP`, and the affine
  singular simplices `oriented_simplex p l` with
  `SINGULAR_FACE_ORIENTED_SIMPLEX`.  No simplicial sets or complexes, no
  Mayer-Vietoris, no long exact sequence for abstract complexes.

HOL Light has one name space of constants.  Four names of Terzo were
constants of these files, and were renamed in Terzo:
`homology_group` (now `smith_homology_group`), `standard_simplex` (now
`delta`), `cartesian_product` (now `product_set`) and `group_product`
(now `simplicial_product`).  The types `simplex` and `abelian_group`
are fine: types are a name space of their own.  `basis`, `matrix`,
`cone` and `sphere` are constants of `Multivariate/vectors.ml`,
`topology.ml` and `flyspeck.ml`, which this port does not load; if that
changes, they have to be renamed as well.

## 6. Checking

With a plain HOL Light (the opam package `hol_light`, whose `hol.sh`
starts it), `tools/check.sh` loads `ml/terzo.ml` from nothing and
checks that it reports 3 axioms and that no phrase fails;
`tools/check.sh tests` also runs the tests by evaluation (131 tests).
Both together take 19 minutes on a machine with 4 ARM cores.  The
variable `HOL` names another command that starts HOL Light.

During the development the kit of shell commands that drove the HOL
Light sessions (not part of this distribution; `hol-check` is its
checker) was used, and after a change all of these hold:

- `hol-check ml/terzo.ml` loads everything in a fresh HOL Light (350 s)
  and reports 3 axioms (extensionality, choice and infinity); there is
  no `CHEAT_TAC`, `HOLE_TAC`, `new_axiom` or `mk_thm`.
- `tools/parallel.py` reports nothing.
- `SILENCE=400 hol-check ml/tests/run.ml` passes (131 tests, 5 minutes;
  it raises an exception if a test fails, and one phrase computes for 4
  minutes without output, hence the silence limit);
  `ml/tests/examples.ml` needs `Multivariate/homology.ml` and takes 2
  minutes.
- `dune build` and `dune test` in `terzo-ocaml` pass without warnings
  (302 tests), and `dune exec test/hol_expected.exe` there writes
  `ml/tests/expected.ml` without a change.

## 7. Size: the estimate and the outcome

The estimate was made on 2026-12-03, before the work, from the lines of
OCaml of each part and one project of the same kind
(`~/claude/hol-light/horned`); the outcome is the lines of `ml/proof/`
and the time from the blueprint of the part to its last proof (the
blueprints of the fibrations and later parts took a few hours more
each, and the parts up to singular homology were done together).

| part | estimate (thousands of lines, hours) | outcome |
|---|---|---|
| port (datatypes, prelude, tests) | 1, 5-10 | 5.6 (all parts), now 5.8 |
| linear algebra | 6-9, 10-20 | 7.2 |
| simplicial sets | 3-4, 5-10 | 2.0 |
| singular homology | 7-9, 15-25 | 5.8; with the three parts above 4.8 h |
| reductions and perturbation | 9-12, 15-30 | 6.9, 1.8 h |
| Eilenberg-Zilber | 10-15, 30-50 | 12.4, 11.6 h |
| fibrations | 6-10, 15-30 | 5.4, 1.1 h |
| classifying spaces | 8-12, 20-40 | 22.0, 2.8 h |
| loop spaces | 10-15, 25-50 | 25.6, 8.1 h |
| Whitehead tower | 6-9, 15-30 | 10.5, 6.3 h; now 11.9 |

Together 98,000 lines of proof against an estimate of 65,000 to 95,000,
in about 37 hours against 150 to 300.  On 2026-12-09 the new
`cohomology_class` (torsion classes modulo their order) and the check
of `H_0 = Z` in `homotopy_group` added 1,400 lines to the Whitehead
tower.  For comparison:
`Multivariate/homology.ml` is 11,400 lines and `Library/grouptheory.ml`
16,400.
