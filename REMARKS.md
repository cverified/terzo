# Open questions

Only questions that are not yet settled are kept here; decisions are in
`CLAUDE.md`, and questions to be settled by measuring are listed under
"Experiments" there.

1. **How far does "maybe not even modules" go?**  `CLAUDE.md` now reads
   it like this ("Purity rules"): the source files are the only modules;
   there are no nested modules, functors, private or abstract types, and
   no `.mli` files; all names are unique in the project, a file opens the
   files before it, and no name is ever qualified with a file name.  What
   is left of the module system is the division of the code into files
   that dune compiles into a library.  There are two ways to move from
   here:

   - Further: no library at all, but files that are loaded into the
     toplevel one after the other with `#use`, as in HOL Light (dune is
     then only used to run the tests), or even a single file.
   - Back: keep the `.mli` files, as the place where the types and the
     functions are listed with their comments, without the code.  The
     price is that every type is defined twice, since nothing is hidden.

2. **The constructor names.**  The one-constructor types have these
   constructors (the full list is under "Coding conventions" in
   `CLAUDE.md`): `Dgn` (degeneracy), `Abs` (abstract simplex), `Deg`
   (graded generator), `Comb` (combination), `Ab` (abelian group), and for
   the structures `Cplx`, `Eff`, `Lin`, `Pert`, `Rdct`, `Equiv`, `Efhm`,
   `Coch`, `Sset`, `Smap`, `Sgrp`, `Sab`, `Space`.  They are abbreviations
   of the names of the types, not Kenzo's own four-letter names (`Dgop`,
   `Absm`, `Cmbn`, `Chcm`, `Mrph`, `Hmeq`, `Smst`, `Smmr`, `Smgr`), which
   would be the alternative.  The constructors of the types with several
   constructors were left as whole words (`Vertices`, `Simplex`,
   `Cone_target`, `Bicone_middle`).  Are these the names to use, and
   should the long ones among the whole words be shortened as well?
