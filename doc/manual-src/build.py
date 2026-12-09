#!/usr/bin/env python3
"""Build doc/manual*.tex from the templates in templates/, replacing each
'%SESSION label' by a listing with the real transcript of the block
'label' of a session in sessions/*.ml, run in the OCaml toplevel.

In a session file, a line '(*@ label *)' starts the displayed block
'label'; '(*@ - *)' starts a hidden block.  A phrase that starts with
'(*-*)' is run but not displayed.  Phrases end with ';;' at the end of
a line."""

import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
TERZO = os.path.join(HERE, "..", "..", "terzo-ocaml")
INIT = os.path.join(HERE, "init.ml")
OUT = os.path.join(HERE, "..")


SEP = 'let () = print_string "\\n@@SEP@@\\n";;'


def split_phrases(text):
    """The phrases of a session: (raw text, block, hidden, shown text)."""
    lines = text.split("\n")
    phrases = []
    current = []
    block = None
    for line in lines:
        current.append(line)
        if line.rstrip().endswith(";;"):
            body = []
            hidden = False
            for l in current:
                m = re.match(r"^\(\*@ (\S+) \*\)\s*$", l)
                if m:
                    block = None if m.group(1) == "-" else m.group(1)
                    continue
                body.append(l)
            while body and body[0].strip() == "":
                body.pop(0)
            if body and body[0].startswith("(*-*)"):
                hidden = True
                body[0] = body[0][5:].lstrip()
            phrases.append(("\n".join(current), block, hidden,
                            "\n".join(body)))
            current = []
    return phrases


def run_session(path):
    text = open(path).read()
    phrases = split_phrases(text)
    fed = "".join(raw + "\n" + SEP + "\n" for (raw, _, _, _) in phrases)
    res = subprocess.run(
        ["ocaml", "-short-paths", "-init", INIT],
        input=fed, capture_output=True, text=True, cwd=TERZO,
        timeout=900)
    out = res.stdout + res.stderr
    segments = out.split("@@SEP@@\n")
    if len(segments) != len(phrases) + 1:
        sys.exit("%s: %d outputs for %d phrases\n%s"
                 % (path, len(segments) - 1, len(phrases), out))
    # the first segment has the banner; the prompt of a phrase is the
    # last "# " before its output
    blocks = {}
    order = []
    for i, (raw, block, hidden, body) in enumerate(phrases):
        seg = segments[i]
        if i == 0:
            seg = seg[seg.index("\n# ") + 1:]
        assert seg.startswith("# ") and seg.endswith("# \n"), repr(seg)
        seg = seg[2:-3]
        k = 2 * (raw.count("\n"))
        if seg[:k].strip() == "":
            seg = seg[k:]
        seg = seg.rstrip("\n")
        failed = "Error" in seg or "Exception" in seg
        if block is None or hidden:
            if failed:
                print("WARNING hidden phrase in %s failed: %s\n%s"
                      % (path, body, seg))
            continue
        if block not in blocks:
            blocks[block] = []
            order.append(block)
        shown = body.split("\n")
        lines = ["# " + shown[0]] + ["  " + l if l else "" for l in shown[1:]]
        if seg.strip():
            lines += seg.split("\n")
        blocks[block].append("\n".join(l.rstrip() for l in lines))
    return {b: "\n".join(blocks[b]) for b in order}


def main():
    sessions = {}
    sdir = os.path.join(HERE, "sessions")
    only = sys.argv[1:]
    for f in sorted(os.listdir(sdir)):
        if f.endswith(".ml"):
            cache = os.path.join(HERE, "cache", f + ".out")
            src = os.path.join(sdir, f)
            if (only and f[:-3] not in only and os.path.exists(cache)
                    and os.path.getmtime(cache) > os.path.getmtime(src)):
                blocks = eval(open(cache).read())
            else:
                print("running", f)
                blocks = run_session(src)
                os.makedirs(os.path.dirname(cache), exist_ok=True)
                open(cache, "w").write(repr(blocks))
            for b in blocks:
                if b in sessions:
                    sys.exit("duplicate block " + b)
                sessions[b] = blocks[b]
    used = set()
    tdir = os.path.join(HERE, "templates")
    for f in sorted(os.listdir(tdir)):
        if not (f.startswith("manual") and f.endswith(".tex")):
            continue
        out = []
        for line in open(os.path.join(tdir, f)).read().split("\n"):
            m = re.match(r"^%SESSION (\S+)\s*$", line)
            if m:
                label = m.group(1)
                if label not in sessions:
                    sys.exit("unknown session block " + label)
                used.add(label)
                out.append("\\begin{lstlisting}")
                out.append(sessions[label])
                out.append("\\end{lstlisting}")
            else:
                out.append(line)
        text = "\n".join(out)
        for i, l in enumerate(text.split("\n")):
            if len(l) > 79:
                print("LONG %s:%d (%d): %s" % (f, i + 1, len(l), l))
            if l != l.rstrip():
                print("TRAILING %s:%d" % (f, i + 1))
            if "\t" in l:
                print("TAB %s:%d" % (f, i + 1))
        open(os.path.join(OUT, f), "w").write(text)
    for b in sessions:
        if b not in used:
            print("unused block", b)


main()
