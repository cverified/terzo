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
> cd doc && for f in tutorial blueprint design; do \
>   $(LATEX) $$f.tex > /dev/null && \
>   $(LATEX) $$f.tex > /dev/null || exit 1; \
> done
> cd doc && $(LATEX) manual.tex > /dev/null && \
>   makeindex -q manual && \
>   $(LATEX) manual.tex > /dev/null && \
>   $(LATEX) manual.tex > /dev/null
> cd doc && $(LATEX) paper.tex > /dev/null && \
>   bibtex -terse paper && \
>   $(LATEX) paper.tex > /dev/null && \
>   $(LATEX) paper.tex > /dev/null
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
