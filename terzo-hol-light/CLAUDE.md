# Terzo in HOL Light

The HOL Light port of Terzo, with the proofs that it computes homology.
`PLAN.md` is the outline of the work: read it first.  The design of Terzo
and all decisions are in `../CLAUDE.md`, which holds here too, with the
additions below.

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
  except the bridge to singular homology (M3 of the plan), and `hol-lib
  Multivariate/homology.ml` for that.  The second takes 6 minutes to
  make and is 970 MB, so every clone of it counts for about a gigabyte:
  make it only for M3, and kill it and its clones when the work goes
  back to the algebra.  `hol-slots` says how many sessions fit.  The
  machine has 8 GB for everything, and it has thrashed before.
- When no tmux server is running, the first `hol-root` starts one.  The
  server with a memory limit is Freek's to start (see
  `~/claude/hol-light/kit/README.md`).

## The rules of the HOL Light text

- Section 2 of `PLAN.md`: what may differ from the OCaml text, and
  nothing else.  A definition in `ml/port/` is changed only together
  with its OCaml counterpart.
- No name is used twice, not in the two texts together and not against
  the constants of the HOL Light files that are loaded: ask `hol-find -n
  '^NAME$'` before choosing one.
- Every definition and theorem has a comment that says what it means, as
  in the OCaml text; a ported definition has the comment of the OCaml
  definition.
- Theorems are named in capitals after what they say
  (`CHAIN_ADD_COMBINATIONS`), not numbered.
- Lines of `.ml` files are at most 72 characters outside comments, as in
  HOL Light's own files (`hol-fmt`); everything else at most 79.
- No proof step that takes more than a few seconds without a comment
  that says how long and why.  A file should load in a time that makes
  `hol-check` usable: split it before it takes minutes.
- `HOLE_TAC` and `CHEAT_TAC` are for work in progress.  A commit may
  have them, a milestone may not, and the number of them goes into the
  commit message while there are any.

## Layout

- `PLAN.md` -- the outline of the work; `MILESTONES.md` -- a line for
  each finished milestone.
- `ml/port/` -- the definitions of Terzo, a file for each file of
  `../terzo-ocaml/src`, and `prelude.ml`.
- `ml/proof/` -- the theorems.
- `ml/tests/` -- the tests by evaluation.
- `ml/terzo.ml` -- loads everything and prints the number of axioms.
- `tools/` -- `parallel.py` and other scripts of this port.
- The proofs on paper are in `../doc`.
