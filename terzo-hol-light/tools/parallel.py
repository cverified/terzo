#!/usr/bin/env python3
"""Pair the definitions of the OCaml text and of the HOL Light text.

For every file ml/port/NAME.ml with a counterpart terzo-ocaml/src/NAME.ml,
list the names that only one of the two defines, and say whether the names
the two have in common come in the same order.  The differences that
section 2 of PLAN.md allows are listed below with their reason; anything
else is reported.  Exit status 1 when something is reported.

Usage: tools/parallel.py   (from terzo-hol-light, or with any working
directory: the paths are found from the location of this script)
"""

import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
PORT = os.path.join(HERE, "..", "ml", "port")
OCAML = os.path.join(HERE, "..", "..", "terzo-ocaml", "src")

# places where the order may differ, with the reason: (OCaml, HOL)
ORDER_OK = {
    ("linear_map", "action"):
        "define_type needs action before linear_map",
    ("compare_simplex", "compare_abstract_simplex"):
        "one new_specification defines both, in the order of the recursion",
}

# names that only the OCaml text has, with the reason
ONLY_OCAML = {
    "simplicial_set_name": "names of objects are dropped (rule 1)",
    "complex_name": "names of objects are dropped (rule 1)",
    "abelian_group_string": "only prints, not ported",
    "group_and_generators": "not used by M0-M3",
}

# names that only the HOL Light text has, with the reason
ONLY_HOL = {
      "compare_simplex_spec": "the recursion over simplices by hand",
    "compare_generator_spec": "the recursion over generators by hand",
    "simplex_constructor_index": "the recursion over simplices by hand",
    "generator_constructor_index": "the recursion over generators by hand",
    "compare_abstract_simplex_list": "auxiliary of the recursion",
    "compare_letter_list": "auxiliary of the recursion",
    "compare_letter": "auxiliary of the recursion",
    "compare_graded_generator_list": "auxiliary of the recursion",
}

OCAML_DEF = re.compile(r"^(?:let|and)(?: rec)? +([a-z_][A-Za-z0-9_']*)", re.M)
OCAML_TYPE = re.compile(r"^(?:type|and) +([a-z_][A-Za-z0-9_']*) *=", re.M)
HOL_LET = re.compile(r"^let +([A-Za-z_][A-Za-z0-9_']*)(?: *, *"
                     r"([A-Za-z_][A-Za-z0-9_']*))? *=", re.M)
HOL_TYPE = re.compile(r'define_type\s*"\s*([a-z_][A-Za-z0-9_]*)\s*=', re.S)
HOL_MUTUAL = re.compile(r";\s*([a-z_][A-Za-z0-9_]*)\s*=")


def strip_ocaml_comments(text):
    """The text without (* ... *) comments, which may nest."""
    out, depth, i = [], 0, 0
    while i < len(text):
        if text.startswith("(*", i):
            depth, i = depth + 1, i + 2
        elif text.startswith("*)", i) and depth > 0:
            depth, i = depth - 1, i + 2
        else:
            if depth == 0:
                out.append(text[i])
            i += 1
    return "".join(out)


def ocaml_names(path):
    text = strip_ocaml_comments(open(path).read())
    names = []
    for m in re.finditer(r"^(?:let|and)(?: rec)? +([a-z_][A-Za-z0-9_']*)"
                         r"|^(?:type|and) +([a-z_][A-Za-z0-9_']*) *=",
                         text, re.M):
        name = m.group(1) or m.group(2)
        if name not in names:
            names.append(name)
    return names


def hol_names(path):
    text = strip_ocaml_comments(open(path).read())
    names = []
    for m in re.finditer(r'^let +([A-Za-z_][A-Za-z0-9_\']*)'
                         r'(?: *, *[A-Za-z_][A-Za-z0-9_\']*)? *=(.*?);;',
                         text, re.M | re.S):
        binder, body = m.group(1), m.group(2)
        t = re.match(r'\s*define_type\s*"(.*?)"', body, re.S)
        if t:
            spec = t.group(1)
            for part in spec.split(";"):
                tm = re.match(r"\s*([a-z_][A-Za-z0-9_]*)\s*=", part)
                if tm:
                    names.append(tm.group(1))
            continue
        if re.search(r"[A-Z]", binder):
            continue  # a theorem
        c = re.search(r"`\s*\(*\s*([a-z_][A-Za-z0-9_']*)", body)
        if c and c.group(1) != binder and binder.endswith("_def"):
            binder = c.group(1)
        s = re.search(r'\[\s*"([A-Za-z_][A-Za-z0-9_]*)"', body)
        if s and re.search(r"new_specification|_definition\s*\[", body):
            for n in re.findall(r'"([A-Za-z_][A-Za-z0-9_]*)"',
                                body[:body.index("]") + 1]):
                names.append(n)
            continue
        names.append(binder)
    seen, out = set(), []
    for n in names:
        if n not in seen:
            seen.add(n)
            out.append(n)
    return out


def main():
    problems = 0
    for f in sorted(os.listdir(PORT)):
        if not f.endswith(".ml"):
            continue
        hol_path = os.path.join(PORT, f)
        oc_path = os.path.join(OCAML, f)
        if not os.path.exists(oc_path):
            print(f"{f}: no OCaml counterpart (allowed for prelude.ml)"
                  if f == "prelude.ml" else f"{f}: no OCaml counterpart")
            problems += f != "prelude.ml"
            continue
        oc, hol = ocaml_names(oc_path), hol_names(hol_path)
        only_oc = [n for n in oc if n not in hol and n not in ONLY_OCAML]
        only_hol = [n for n in hol if n not in oc and n not in ONLY_HOL]
        common_oc = [n for n in oc if n in hol]
        common_hol = [n for n in hol if n in oc]
        msgs = []
        if only_oc:
            msgs.append("only in OCaml: " + ", ".join(only_oc))
        if only_hol:
            msgs.append("only in HOL Light: " + ", ".join(only_hol))
        for a, b in ORDER_OK:
            if a in common_hol and b in common_hol:
                i, j = common_hol.index(a), common_hol.index(b)
                if j == i - 1:
                    common_hol[i], common_hol[j] = b, a
        if common_oc != common_hol:
            for a, b in zip(common_oc, common_hol):
                if a != b:
                    msgs.append(f"order differs from {a} (OCaml) / {b} (HOL)")
                    break
        if msgs:
            problems += 1
            print(f"{f}:")
            for m in msgs:
                print("  " + m)
        else:
            print(f"{f}: {len(common_oc)} definitions, same names and order")
    sys.exit(1 if problems else 0)


if __name__ == "__main__":
    main()
