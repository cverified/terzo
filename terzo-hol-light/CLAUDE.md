# Terzo in HOL Light

The HOL Light port of Terzo, with the proofs that it computes homology.
`README.md` describes it: the theorems, the rules of the two texts, the
parts and how to check them; read it first.  The design of Terzo and all
decisions are in `../CLAUDE.md`, which holds here too, with the additions
below.

## The setup

HOL Light is driven with the kit in `~/claude/hol-light/kit`.  Its
instructions are the next line (read that file if Claude Code did not
load it with this one):

@~/claude/hol-light/kit/LAYER.md

- The commands are in `~/claude/hol-light/kit/bin`; call them by their
  full path when that directory is not on the `PATH`.
- The sessions run in `ml/` (start `hol-root root` there), so the paths
  in `needs` are relative to `ml/`: `needs "port/order.ml";;`.
- Two library sessions: `hol-lib Library/grouptheory.ml` for everything
  except singular homology, and `hol-lib Multivariate/homology.ml` for
  that (`proof/polyhedra.ml`, `proof/singular.ml` and
  `tests/examples.ml`).  The second takes 6 minutes to make and is 970
  MB, so every clone of it counts for about a gigabyte: make it only for
  singular homology, and kill it and its clones when the work goes back
  to the algebra.  `hol-slots` says how many sessions fit.  The machine
  has 8 GB for everything, and it has thrashed before.
- When no tmux server is running, the first `hol-root` starts one.  The
  server with a memory limit is Freek's to start (see
  `~/claude/hol-light/kit/README.md`).

## The rules of the HOL Light text

- Section 2 of `README.md`: what may differ from the OCaml text, and
  nothing else.  A definition in `ml/port/` is changed only together
  with its OCaml counterpart, and a change of the OCaml text is made
  only when it is measured not to be slower (`../CLAUDE.md`).
- No name is used twice, not in the two texts together and not against
  the constants of the HOL Light files that are loaded: ask `hol-find -n
  '^NAME$'` before choosing one.
- Every definition and theorem has a comment that says what it means, as
  in the OCaml text; a ported definition has the comment of the OCaml
  definition, with what section 2 of `README.md` allows added to it.
- Theorems are named in capitals after what they say
  (`CHAIN_ADD_COMBINATIONS`), not numbered.
- Lines of `.ml` files are at most 72 characters outside comments, as in
  HOL Light's own files (`hol-fmt` finds them); everything else at most
  79.
- No proof step that takes more than a few seconds without a comment
  that says how long and why.  A file should load in a time that makes
  `hol-check` usable: split it before it takes minutes.
- `HOLE_TAC` and `CHEAT_TAC` are for work in progress.  A commit may
  have them, with their number in the commit message, but the text
  described as proved in `README.md` has none (`hol-check ml/terzo.ml`
  counts the axioms).
- The blueprint (`../doc/blueprint.tex` and `../doc/bp-*.tex`) follows
  the formal proofs: where a proof turns out different from the
  blueprint, or a statement stronger or weaker, the blueprint is changed
  with it.

## Layout

- `README.md` -- what is proved, the rules of the two texts, the parts.
- `ml/port/` -- the definitions of Terzo, a file for each file of
  `../terzo-ocaml/src`, and `prelude.ml`.
- `ml/proof/` -- the theorems.
- `ml/tests/` -- the tests by evaluation (`run.ml`, which evaluates the
  terms that `../terzo-ocaml/test/hol_expected.ml` writes to
  `expected.ml`, with `eval.ml` and `definitions.ml`) and the examples
  of singular homology (`examples.ml`).
- `ml/terzo.ml` -- loads everything and prints the number of axioms.
- `tools/` -- `parallel.py` (the definitions that are in one text only)
  and `definitions.py` (writes `ml/tests/definitions.ml`).
- The proofs on paper are in `../doc`.

## What was learned about HOL Light

### The kit

- `hol-check` stops a load that prints nothing for 10 s, and a `needs`
  prints only for phrases of 5 s or more, so one silent phrase of more
  than 10 s fails the check (`SILENCE=60` before the command raises the
  limit).  `probe_slow := 1.0;;` at the top of a file names every phrase
  of a second or more.
- `hol-check` takes the libraries from its kept session only when the
  checked file itself `needs` them, so `terzo.ml` and the test files
  name the libraries first.
- `hol-lib` builds a library session with a fixed silence limit of
  60 s, and two `hol-check` runs that need different libraries kill each
  other's library sessions: run them one at a time, and run
  `tests/run.ml` in a clone of the kept `grouptheory` session.
- The kit cuts its output after about 80 lines; a goal is seen whole by
  a tactic that writes `string_of_term w` to a file.
- `hol-land` stops on the `needs` lines of a copy (`-f` lands the rest),
  and puts the helpers of a part before the first lemma of the file that
  follows them in the part, also before section headers: move a
  statement that comes before the helpers its proof needs down first,
  and check afterwards that the landed file differs from the copy only
  in the places expected.  When a copy differs from the original only in
  the agent's part, take the copy.
- Load each file in a fresh clone after landing: a helper put after its
  first use (`MAP_FRAG_GENERATOR`) loads in a session that has it
  already, but not from scratch.
- Proofs are tested fastest in forks of a kept session with the
  statements and a frozen prefix of the helpers loaded: a part then
  loads in seconds, where a whole file with its helpers takes a minute.
  A prefix that an agent is still changing is copied first.

### Names

- Bound variables must avoid the constants of HOL Light: `face`
  (`Multivariate/polytope.ml`) as a bound variable broke
  `valid_simplicial_set`; `T`, `F`, `I`, `o` (the infix composition),
  `delta`, `chain`, `basis`, `group` and `product` are constants too
  (the port writes `grp`, `gens`, `pr`, `iv`).
- `string_of_int` is a definition of the port, so scripts use
  `Stdlib.string_of_int`.

### Definitions

- A term quotation cannot hold an OCaml comment (`(* ... *)` gives
  "term after binary operator expected"; the comments of HOL Light terms
  are `//` to the end of the line): what the OCaml text says in comments
  inside a definition goes into the comment before the HOL definition.
- `hol-fmt` breaks long lines mechanically, in the middle of a tactic or
  a term: break them by hand instead.
- The recursions that HOL Light's termination prover handles quickly
  have conditions at the top of the right-hand side, not inside the
  arguments of `APPEND`, and few arguments (with seven, proving that the
  recursion exists took 12 s).  `define` needs a termination proof; a
  tail recursion is defined with `tail_recursive_definition` without one
  (`diagonal_reduce`, `kernel_reduce`, `column_reduce`,
  `whitehead_climb`; `gcd_int` directly by
  `prove_general_recursive_function_exists`), and a recursion with an
  explicit measure with `measured_definition` (both in `prelude.ml`).
- `prove_general_recursive_function_exists` on `contraction_pair` with
  `contraction_hat` (one function on a sum type) took 24 s; the
  recursion by `WF_REC` on the measure, with the congruence proved by
  cases on the sum and on the result of `pop_first_letter`, takes 0.5 s.
  A proof of `define` that takes more than a few seconds is worth
  replacing.
- `Library/iter.ml` (`ITER`, used for the bound of a perturbation) fails
  to load under `type_invention_error := true`, so the port loads it
  with the flag off.
- Evaluation in the logic (`Compute.CBV_CONV`) builds the whole
  construction, without memoization: `smith_homology_group` of the
  boundary of the tetrahedron takes seconds, `H_1` of the projective
  plane with 6 vertices 36 s, of the torus with 7 vertices more than a
  minute; the homology of `fibration_total_space` took more than 5
  minutes even in degree 0.  So `tests/run.ml` stops at the twisted
  product, the twisting perturbation and the bounds.

### Tactics

- With the group laws among the assumptions, `ASM_SIMP_TAC` loops (the
  uniqueness of inverses rewrites everything); use the instances that
  are needed.  An induction principle among the assumptions (conclusion
  `P x` with `P` a variable) makes it loop too: state it as a theorem
  (`TENSOR_GENERATOR_INDUCT`) and use it with `MATCH_MP_TAC`.
- `ASM_REWRITE_TAC` after `MP_TAC` of an instance of an assumption
  rewrites the instance to `T`: discharge its hypotheses with `ANTS_TAC`.
  It also rewrites the instance of a lemma with the labelled
  assumptions, so that a statement can come out changed (a nested
  `IMAGE`); `DISCH_THEN(ASSUME_TAC o REWRITE_RULE[...])` keeps it as it
  is.
- The defining equations of abbreviations are best turned around
  (`expression = v`), so that `ASM_REWRITE_TAC` does not expand them;
  `EXPAND_TAC "v"` takes any assumption `t = v` (also
  `map_target h = v`).
- `MATCH_CONV` leaves a `match` on a pair with a constructor partly
  unreduced (`UNWIND_CONV`, `EXISTS_UNIQUE_REFL` and `SELECT_REFL`
  finish it), and under a lambda (`ALL` of a `match`) it mangles the
  term, so for words a lemma such as `VERTICAL_BAR_CONS` is used.
- Unfolding a definition with `let`s and then `let_CONV` also removes
  the inner `let`s, so lemmas about the parts are stated, or passed
  through `CONV_RULE(TOP_DEPTH_CONV let_CONV)`, in that form;
  `find_term` names the components of a paired `let`.
- In HOL Light `p + &1 - &1` is `p + (&1 - &1)` and `d + &1 + m` is
  `d + (&1 + m)`.  Terms in `SUBGOAL_THEN` and `UNDISCH_TAC` are parsed
  with the integer priority without types from the goal: `num`
  variables need annotations there.
- Among 30 to 50 assumptions, `INT_ASM_ARITH_TAC`
  (`proof/classifying_sets.ml`), which keeps only the arithmetic ones,
  is much faster than `ASM_ARITH_TAC`; where it is not enough,
  `INT_ASM_ARITH_TAC ORELSE ASM_ARITH_TAC`.  `ASM_MESON_TAC` among 30
  assumptions took 5.9 s where three explicit steps take no time, and a
  goal that is a tautology up to the symmetry of an equation goes by
  `TAUT` after `MP_TAC` of the instance of `EQ_SYM_EQ`.
- `term_match` does not match a pattern `P t` with `P` a variable and
  `t` not a bound variable: an assumption of that shape is picked by its
  structure (`dest_forall`, the antecedent).
- `INTEGER_TAC` does not prove `--a divides a`; `int_divides` with a
  witness does.  `INT_DIVIDES_ONE` and `INT_CONG_MOD_0` are in
  `Library/integer.ml`, which the port does not load: `INT_DIVIDES_LE`
  and `INTEGER_RULE` with the shape needed (`(x == y) (mod &0) <=>
  x = y`) do the same.
- `MATCH_CONV` under `ONCE_DEPTH_CONV` also takes apart the matches
  inside lambdas; `MATCH_ON_CONSTRUCTOR_CONV` of `proof/bicones.ml`
  reduces only the matches on given constructors (``[`Mtrx`]``, or the
  typed `[]` and `CONS` of a list).
- Two runs of one recursion side by side (`COLUMN_REDUCE_MODULO`):
  after `ONCE_REWRITE_TAC` of the definition and `LET_TAC`, the second
  copy of a shared `let` is `let x = x' in ...`, which
  `TRIVIAL_LET_CONV` (in `proof/cohomology.ml`) removes.
- With an assumption `Q = {...}`, `ASM_REWRITE_TAC` expands `Q` in the
  goal and the hypotheses of a lemma no longer match: discharge them
  with `FIRST_ASSUM ACCEPT_TAC`.  `ASM_REWRITE_TAC` can also undo a
  rewrite just made, with a labelled assumption, or drop the antecedent
  of an instance of an implication; `ANTS_TAC` with
  `FIRST_ASSUM ACCEPT_TAC` avoids both.

### The structure of the proofs

- The perturbation lemmas are proved once for abstract families of
  additive maps on carriers, and then instantiated with `map_frag`.
- `valid_reduction` states the sources and targets of `f`, `g`, `h` as
  equalities of complexes, which holds literally for everything Terzo
  builds; where a construction changes a complex only up to membership,
  `VALID_REDUCTION_EXTENSIONAL` replaces it.
- Write the formal statements first, with `HOLE_TAC` proofs, and review
  them against the blueprint before proving them: a statement written
  for the skeleton was more than once weaker than the blueprint, or
  weaker than what a later part needs (`BAR_TWISTED_COMPLEXES`,
  `VALID_EILENBERG_MACLANE_TOWER`, `VALID_WHITEHEAD_TWISTING`).  Where
  `EL` is taken beyond the end of a list, the statements need the
  hypotheses that keep it inside.
- Agents (at most three at a time, for the memory) prove groups of
  lemmas well once the statements and the skeleton are fixed (20 to 60
  minutes each).  They prove the same helpers under different names:
  find duplicates by comparing the conclusions of all theorems with
  `aconv` in a session with `terzo.ml` loaded, keep the one of the
  earliest file (even if that means a further `needs`), and load from
  scratch afterwards, since a proof may use the name of a bound variable
  that `REPEAT STRIP_TAC` takes from the lemma.

## Size: the estimate and the outcome

(Section 7 of `README.md` until 2026-12-09.)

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
