# Open questions

Only questions that are not yet settled are kept here; decisions are in
`CLAUDE.md`, and questions to be settled by measuring are listed under
"Experiments" there.

1. **Our constructor names or Kenzo's?**  `CLAUDE.md` has our own names
   now.  Kenzo's abbreviations all have exactly four letters; ours have
   two to five.  Kenzo has a name for these (the Kenzo column gives the
   name as it would be as a constructor, and how Kenzo prints the value):

   | type or constructor        | now             | Kenzo                    |
   |----------------------------|-----------------|--------------------------|
   | `degeneracy`               | `Dgn`           | `Dgop`                   |
   | `abstract_simplex`         | `Abs`           | `Absm`, `<AbSm 3-1 S3>`  |
   | `combination`              | `Comb`          | `Cmbn`, `{CMBN 3}`       |
   | product simplex            | `Pair`          | `Crpr`, `<CrPr ...>`     |
   | loop                       | `Loop`          | `Loop`, `<<Loop...>>`    |
   | simplex of `W-bar`         | `Wbar`          | `Gbar`, `<<GBar...>>`    |
   | tensor                     | `Tensor`        | `Tnpr`, `<TnPr ...>`     |
   | cone, target and source    | `Cone_target`   | `Con0`, `<CONE 0 ...>`   |
   |                            | `Cone_source`   | `Con1`, `<CONE 1 ...>`   |
   | bicone of `B -> C <- D`    | `Bicone_left`   | `Bcnb`, `<BcnB ...>`     |
   |                            | `Bicone_middle` | `Bcnc`, `<BcnC ...>`     |
   |                            | `Bicone_right`  | `Bcnd`, `<BcnD ...>`     |
   | bar word                   | `Bar`           | `Abar`, `<<Abar...>>`    |
   | cobar word                 | `Cobar`         | `Allp`, `<<AlLp...>>`    |
   | `chain_complex`            | `Cplx`          | `Chcm`                   |
   | `linear_map`               | `Lin`           | `Mrph`                   |
   | `reduction`                | `Rdct`          | `Rdct`                   |
   | `equivalence`              | `Equiv`         | `Hmeq`                   |
   | `effective_homology`       | `Efhm`          | `Efhm`                   |
   | `simplicial_set`           | `Sset`          | `Smst`                   |
   | `simplicial_map`           | `Smap`          | `Smmr`                   |
   | `simplicial_group`         | `Sgrp`          | `Smgr`                   |

   Kenzo has no name that could be a constructor for the others:

   - `Cell` and `Symbol` are Lisp symbols in Kenzo, `Vertices` is an
     integer (a bit mask), and `Nerve` is a plain list.
   - `Simplex` does not exist in Kenzo, where a simplex _is_ a generator.
     Kenzo's word for a non-degenerate simplex is `gmsm`, so `Gmsm` would
     be the name in its style.
   - `Deg`: Kenzo has the functions `brgn` and `cbgn`, which pair a
     generator with its (shifted) degree for bar and cobar words, and the
     slots `degr1` and `degr2` of a `tnpr`.
   - `Zero`, `On_generators`, `On_combinations`: Kenzo has the function
     `zero-mrph` and the strategy keywords `:gnrt` and `:cmbn`.
   - `Eff`, `Pert`, `Coch`, `Space`, `Ab`: no counterpart (a cohomology
     class is a morphism in Kenzo, built by `chml-clss`).
   - `Sab`: Kenzo's class is `ab-simplicial-group`, built by
     `build-ab-smgr`.

   The choices:

   - Keep our names.
   - Kenzo's names for the one-constructor types (`Dgop`, `Absm`, `Cmbn`,
     `Chcm`, `Mrph`, `Rdct`, `Hmeq`, `Efhm`, `Smst`, `Smmr`, `Smgr`), and
     whole words for the other constructors.  This is the proposal: those
     names are abbreviations either way, so they can as well be the ones
     that the Kenzo sources and handbook use, and it costs one letter in
     `Dgop` and `Absm`.  `Pair`, `Tensor`, `Wbar`, `Bar` and `Cobar` are
     short already and say more than `Crpr`, `Tnpr`, `Gbar`, `Abar` and
     `Allp`.
   - Kenzo's names wherever Kenzo has one, which also makes the cone and
     bicone constructors short (`Con0`, `Con1`, `Bcnb`, `Bcnc`, `Bcnd`).
     A value then reads
     `Gmsm (Crpr (Absm (Dgop [4; 2], Cell "s3"), Absm (Dgop [1], Cell
     "s2")))` and
     `Cmbn (5, [(1, Tnpr (Deg (3, Gmsm (Cell "s3")), Deg (2, Gmsm (Cell
     "s2"))))])`.
