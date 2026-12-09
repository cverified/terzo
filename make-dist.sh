#!/bin/sh
# Makes the two distributions in _dist/ from the last commit (HEAD) and
# the PDFs in doc/ (make pdf first):
# - terzo-1.0.tar.gz: Terzo alone (terzo-ocaml, with the tutorial and the
#   manual, without the test that writes terms for the HOL Light text);
# - terzo-hol-light-1.0.tar.gz: everything (Terzo, the HOL Light text and
#   proofs, and all documents).
# Both are the product, not the process: the instructions and notes of the
# development (CLAUDE.md, terzo-hol-light/CLAUDE.md, REMARKS.md) and the
# making of the distributions (this script, the rule dist of the Makefile)
# are left out, and no file that is shipped refers to them.
set -e
cd "$(dirname "$0")"
version=1.0
for f in tutorial manual paper blueprint design; do
  test -f doc/$f.pdf || { echo "doc/$f.pdf is missing: make pdf"; exit 1; }
done
rm -rf _dist/stage
mkdir -p _dist/stage

# Terzo alone, with the layout of the repository (terzo-ocaml next to
# doc), which the tutorial assumes
one=terzo-$version
mkdir -p _dist/stage/$one/doc
git archive --format=tar --prefix=$one/terzo-ocaml/ HEAD:terzo-ocaml \
  | tar -x -C _dist/stage
rm _dist/stage/$one/terzo-ocaml/test/hol_expected.ml
python3 - _dist/stage/$one/terzo-ocaml/test/dune <<'PYEOF'
import sys
f = sys.argv[1]
t = open(f).read()
stanza = ("\n(executable\n (name hol_expected)\n (modules hol_expected)\n"
          " (libraries terzo))\n")
assert stanza in t
open(f, "w").write(t.replace(stanza, ""))
PYEOF
cp doc/tutorial.pdf doc/manual.pdf doc/tutorial.ml _dist/stage/$one/doc/
cp LICENSE _dist/stage/$one/
cat > _dist/stage/$one/README.md <<'MDEOF'
# Terzo 1.0

Terzo is a reimplementation, in purely functional OCaml, of the basic
functionality of Kenzo, the Common Lisp system for constructive algebraic
topology (effective homology) by Francis Sergeraert and his collaborators.

- `terzo-ocaml/`: Terzo, a dune project; `terzo-ocaml/README.md` says
  how to build, test and use it.
- `doc/tutorial.pdf`: a short introduction through examples, with all
  its input in `doc/tutorial.ml`.
- `doc/manual.pdf`: the user's manual.

BSD 2-clause license, see `LICENSE`.
MDEOF
tar -C _dist/stage -czf _dist/$one.tar.gz $one

# everything
two=terzo-hol-light-$version
git archive --format=tar --prefix=$two/ HEAD | tar -x -C _dist/stage
rm _dist/stage/$two/CLAUDE.md _dist/stage/$two/terzo-hol-light/CLAUDE.md \
  _dist/stage/$two/REMARKS.md _dist/stage/$two/make-dist.sh
python3 - _dist/stage/$two/Makefile <<'PYEOF'
import sys
f = sys.argv[1]
t = open(f).read()
for old, new in [
    ("# make pdf: the documents in doc/; make dist: the two distributions in\n"
     "# _dist/ (from the last commit); make examples:",
     "# make pdf: the documents in doc/; make examples:"),
    (".PHONY: pdf dist examples check", ".PHONY: pdf examples check"),
    ("dist: pdf\n> ./make-dist.sh\n\n", "")]:
    assert t.count(old) == 1, old
    t = t.replace(old, new)
open(f, "w").write(t)
PYEOF
cp doc/tutorial.pdf doc/manual.pdf doc/paper.pdf doc/blueprint.pdf \
  doc/design.pdf _dist/stage/$two/doc/
tar -C _dist/stage -czf _dist/$two.tar.gz $two

rm -rf _dist/stage
ls -l _dist
