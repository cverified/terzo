# Open questions

Only questions that are not yet settled are kept here; decisions are in
`CLAUDE.md`, and questions to be settled by measuring are listed under
"Experiments" there.

## The HOL Light port (proposal of 2026-12-03, not yet decided)

The wish: the functions of Terzo defined as HOL Light functions, with a
proof that they compute homology, in the end singular homology, and with
the naming and the caching abstracted away.  The proposal below keeps
that realistic.  When it is accepted (or changed), move it to
`CLAUDE.md`.

### The target theorem

Terzo computes the _simplicial_ homology of the simplicial sets that it
builds: the homology of the normalized chain complex `chains X`, defined
in HOL with the groups of `Library/grouptheory.ml`.  With a predicate
`is_space` that says that the reductions of a space are reductions, that
the left complex is `chains X` and that the basis is a basis:

    is_space sx ==> group_of (homology_group (space_efhm sx) n)
                    isomorphic_group
                    simplicial_homology n (space_simplicial_set sx)
    is_space sx /\ is_space sy ==> is_space (product_space sx sy)

and one closure theorem like the second one for every construction.
Singular homology comes in through one separate theorem that does not
mention Terzo's algorithms: the simplicial homology of `X` is the
singular homology (of `Multivariate/homology.ml`) of the realization of
`X`.

### The HOL text

A parallel text made by hand in `terzo-hol-light/`: one HOL file for each
OCaml file, with the same names and the same equations, except that

- the names are dropped (the string of `Chcm` and `Smst`, and the name
  arguments of the constructions);
- the memoizers are not ported: they are called in five places only (in
  `chain_complexes.ml` and `whitehead.ml`), which use the plain function
  in HOL;
- `invalid_arg` is an unspecified value, the integers are those of HOL,
  and the theorems have the membership predicates as hypotheses.

No translator.  The correspondence is checked by reading, and by
evaluating small cases in the logic and comparing them with OCaml.  Large
computations stay in OCaml.  Where a formula or a recursion is awkward
to verify, Terzo is changed (top-level functions instead of local
`let rec`, structural recursion, and for instance the recursive
definition of Eilenberg and MacLane for the Eilenberg-Zilber homotopy
instead of the closed formula, as the ACL2 verification seems to have
done), so that the two texts stay parallel.

### The steps

1. **Linear algebra.**  Stage 1 and the chains of finite simplicial
   sets.  Theorem: for an effective complex `E`, `homology_group E n`
   denotes a group isomorphic to `H_n(E)`.  Needs only
   `Library/grouptheory.ml`, which has the structure theory of finitely
   generated abelian groups but no matrices.
2. **The bridge for finite simplicial complexes.**  For a subcomplex `K`
   of `Delta^k` (simplices `Vertices`; Terzo needs a constructor for
   such a subcomplex from its maximal simplices): `H_n(chains K)` is the
   singular homology of the polyhedron of `K`, a subspace of the
   `standard_simplex k` of `homology.ml`.  With step 1 this is the first
   complete theorem of the kind wished for.  Independent of step 3.
3. **The engine.**  Reductions and equivalences preserve homology; the
   four perturbation lemmas; composition, cones, bicones and tensor
   products; Eilenberg-Zilber; twisted Eilenberg-Zilber and Serre; the
   nerve `K(Z, 1)` with the circle reduction.  Theorems: `is_space` for
   products and for total spaces of fibrations.  Example: the first
   stage of the Whitehead tower of `S^2` (the Hopf fibration).  Every
   piece has been machine checked before: the basic perturbation lemma
   in Isabelle (Aransay, Ballarin, Rubio), Eilenberg-Zilber in ACL2
   (Lamban, Martin-Mateos, Rubio, Ruiz-Reina), cones and bicomplexes in
   Coq (Dominguez, Rubio), the Smith normal form in Coq and Isabelle.
4. **One construction at a time,** each a decision of its own: the bar
   construction and `W-bar` (`K(pi, n)`), Kan's loop group and the cobar
   construction (loop spaces), the stages of the Whitehead tower.  No
   machine checked precedent, and the published proofs are sketches
   (the Kenzo documentation, the notes of Rubio and Sergeraert), so the
   proof on paper comes first.

Later and independent: the realization of arbitrary simplicial sets and
simplicial = singular in general, which turns every theorem of steps 3
and 4 into one about singular homology.

Not planned: that the realizations are the spaces that topologists mean
(`|G X|` is the loop space of `|X|`, `|W-bar G|` is the classifying
space, the tower computes `pi_n`: Kan, Milnor, Hurewicz), so the theorem
for the Whitehead tower would be about `H_n` of the stage; running large
computations inside the logic; verifying the hash tables.

### Questions

- Is this the plan?  In particular: simplicial homology as the target,
  and steps 1 to 3 as the commitment.
- Step 2 before step 3 (the wish for singular homology is tested first),
  or the other way around (the heart of Kenzo first)?
