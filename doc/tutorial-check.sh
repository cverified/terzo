#!/bin/sh
# Checks the examples of the tutorial (tutorial.tex) against Terzo.
#
#   ./tutorial-check.sh           compare the outputs with tutorial-out/
#   ./tutorial-check.sh --update  write the outputs to tutorial-out/
#
# Run it from the directory doc.  It feeds tutorial.ml to the OCaml
# toplevel in ../terzo-ocaml (ocaml -short-paths -init top.ml), with a
# phrase printing a marker after every phrase of the file, so that the
# output can be cut into the outputs of the phrases.  Each chunk of
# tutorial.ml (a line "(* @chunk name *)") becomes the listing
# tutorial-out/name.txt: the phrases with the prompt "# " and their
# outputs, shortened where the file says "(* @show n *)".  It also runs
# the benchmark program of terzo-ocaml (native code) for the listing
# tutorial-out/bench.txt.  Timings are not compared.  After --update,
# run pdflatex twice on tutorial.tex.  Takes about a minute.

set -e
cd "$(dirname "$0")"
test -f tutorial.ml && test -d ../terzo-ocaml

(cd ../terzo-ocaml && dune build 2>&1)

python3 -I - "$@" <<'EOF'
import difflib, os, re, subprocess, sys

update = sys.argv[1:] == ['--update']
if sys.argv[1:] not in ([], ['--update']):
    sys.exit('usage: tutorial-check.sh [--update]')

MARK = '@@@'
FEED_MARK = 'let () = print_string "\\n%s\\n";;\n' % MARK

# parse tutorial.ml into chunks of phrases (input lines, show limit)
chunks = []
show = None
in_comment = False
phrase = []
for line in open('tutorial.ml').read().split('\n'):
    if in_comment or (not phrase and line.startswith('(*')):
        m = re.match(r'\(\* @chunk (\S+) \*\)$', line)
        if m:
            chunks.append((m.group(1), []))
        m = re.match(r'\(\* @show (\d+) \*\)$', line)
        if m:
            show = int(m.group(1))
        in_comment = not line.rstrip().endswith('*)')
        continue
    if not phrase and not line.strip():
        continue
    phrase.append(line)
    if line.rstrip().endswith(';;'):
        if not chunks:
            sys.exit('tutorial.ml: a phrase before the first chunk')
        chunks[-1][1].append((phrase, show))
        phrase, show = [], None
if phrase:
    sys.exit('tutorial.ml: the last phrase does not end with ;;')

phrases = [p for _, ps in chunks for p in ps]
feed = ''.join('\n'.join(lines) + '\n' + FEED_MARK for lines, _ in phrases)
run = subprocess.run(['ocaml', '-short-paths', '-init', 'top.ml'],
                     input=feed, capture_output=True, text=True,
                     cwd='../terzo-ocaml')
if run.stderr.strip():
    sys.exit('toplevel errors:\n' + run.stderr)
segments = run.stdout.split('\n' + MARK + '\n')
if len(segments) != len(phrases) + 1:
    sys.exit('expected %d outputs, got %d'
             % (len(phrases), len(segments) - 1))

def phrase_output(segment, first):
    if first:
        segment = segment.split('\n\n', 1)[1]  # the banner
    segment = re.sub(r'(# |  )*\Z', '', segment.rstrip('\n'))
    segment = re.sub(r'\A(# |  )*', '', segment)
    return segment.rstrip('\n').split('\n') if segment else []

listings = {}
k = 0
for name, ps in chunks:
    text = []
    for lines, limit in ps:
        out = phrase_output(segments[k], k == 0)
        k += 1
        if any(l.startswith('Error') for l in out):
            sys.exit('error in the phrase\n' + '\n'.join(lines + out))
        text += ['@@' + ('# ' if i == 0 else '  ') + l + '@@'
                 for i, l in enumerate(lines)]
        if limit is not None and len(out) > limit:
            out = out[:limit] + ['...']
        text += out
    listings[name + '.txt'] = text

# the benchmarks, in native code
bench = []
for args in (['pi', 's3', '6'], ['pi', 's2', '6'], ['omega2-s3', '7', '8'],
             ['kz2-4', '10', '11']):
    run = subprocess.run(['./_build/default/bench/bench.exe'] + args,
                         capture_output=True, text=True, check=True,
                         cwd='../terzo-ocaml')
    bench.append('@@$ ./_build/default/bench/bench.exe %s@@' % ' '.join(args))
    bench += run.stdout.rstrip('\n').split('\n')
listings['bench.txt'] = bench

for name, text in listings.items():
    for l in text:
        if '@@' in l.strip('@') or len(l.strip('@')) > 84:
            sys.exit('%s: line cannot be typeset: %s' % (name, l))

def untimed(lines):
    return [re.sub(r'\(\d+\.\d+ ?s\)', '(T s)', l) for l in lines]

tex = open('tutorial.tex').read()
failed = False
for name, text in listings.items():
    path = os.path.join('tutorial-out', name)
    if '\\session{%s}' % name[:-len('.txt')] not in tex:
        print('not included in tutorial.tex: ' + path)
        failed = True
    if update:
        os.makedirs('tutorial-out', exist_ok=True)
        with open(path, 'w') as f:
            f.write('\n'.join(text) + '\n')
        continue
    old = open(path).read().rstrip('\n').split('\n') \
        if os.path.exists(path) else []
    if untimed(old) != untimed(text):
        failed = True
        sys.stdout.writelines(difflib.unified_diff(
            [l + '\n' for l in old], [l + '\n' for l in text],
            path, 'new output'))
if failed:
    sys.exit('the tutorial does not match Terzo')
print('wrote' if update else 'checked', len(listings), 'listings')
EOF
