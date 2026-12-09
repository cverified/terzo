# make pdf: the documents in doc/; make dist: the two distributions in
# _dist/ (from the last commit); make check: the tests of Terzo and the
# tutorial, and the HOL Light check (about 20 minutes).

# (recipes start with ">" instead of a tab)
.RECIPEPREFIX = >

.PHONY: pdf dist check

pdf:
> cd doc && for f in tutorial manual blueprint design; do \
>   pdflatex -interaction=nonstopmode $$f.tex > /dev/null && \
>   pdflatex -interaction=nonstopmode $$f.tex > /dev/null || exit 1; \
> done
> cd doc && pdflatex -interaction=nonstopmode paper.tex > /dev/null && \
>   bibtex paper > /dev/null && \
>   pdflatex -interaction=nonstopmode paper.tex > /dev/null && \
>   pdflatex -interaction=nonstopmode paper.tex > /dev/null

dist: pdf
> ./make-dist.sh

check:
> cd terzo-ocaml && dune build && dune test
> cd doc && ./tutorial-check.sh
> terzo-hol-light/tools/check.sh tests
