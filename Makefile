# make pdf: the documents in doc/; make dist: the two distributions in
# _dist/ (from the last commit); make examples: the manual and the
# tutorial with their examples run again in the toplevel (after a change
# of Terzo); make check: the tests of Terzo and of the tutorial, and the
# HOL Light check (about 20 minutes).

# (recipes start with ">" instead of a tab)
.RECIPEPREFIX = >

LATEX = pdflatex -interaction=nonstopmode -halt-on-error

.PHONY: pdf dist examples check

pdf:
> cd doc && for f in tutorial blueprint design manual paper; do \
>   $(LATEX) $$f.tex > /dev/null || exit 1; \
>   if [ $$f = manual ]; then makeindex -q manual; fi; \
>   if [ $$f = paper ]; then bibtex -terse paper || exit 1; fi; \
>   for i in 1 2 3; do \
>     $(LATEX) $$f.tex > /dev/null || exit 1; \
>     grep -q "Rerun to get" $$f.log || break; \
>   done; \
> done
> cd doc && grep -l "Warning\|Overfull\|Underfull" \
>   tutorial.log blueprint.log design.log manual.log paper.log; \
>   test $$? = 1

dist: pdf
> ./make-dist.sh

examples:
> cd doc/manual-src && python3 gen_ref.py && python3 build.py
> cd doc && ./tutorial-check.sh --update

check:
> cd terzo-ocaml && dune build && dune test
> cd doc && ./tutorial-check.sh
> terzo-hol-light/tools/check.sh tests
