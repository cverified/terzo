#!/bin/sh
# Checks the HOL Light text with a plain HOL Light: loads ml/terzo.ml
# (all definitions and proofs, from nothing) and, with the argument
# "tests", also ml/tests/run.ml (the tests by evaluation); 19 minutes
# for both on a machine with 4 ARM cores.  Passes when no phrase fails
# and terzo.ml reports 3 axioms (extensionality, choice and infinity),
# and with "tests" when no test fails.  The command
# that starts HOL Light is $HOL, by default hol.sh (the script of the
# opam package hol_light); run this from any directory.
HOL=${HOL:-hol.sh}
dir=$(cd "$(dirname "$0")/../ml" && pwd)
out=$(mktemp)
input='needs "terzo.ml";;'
if [ "$1" = "tests" ]; then
  input="$input
loadt \"tests/run.ml\";;"
fi
cd "$dir" && printf '%s\n' "$input" | LINE_EDITOR=env $HOL > "$out" 2>&1
fail=0
if grep -n "^Exception\|^Error\|Unbound" "$out"; then
  fail=1
fi
grep "^Terzo: " "$out"
grep -q "^Terzo: 3 axioms" "$out" || fail=1
if [ "$1" = "tests" ]; then
  grep "tests, .* failed" "$out"
  grep -q "tests, 0 failed" "$out" || fail=1
fi
if [ $fail = 0 ]; then
  echo "check passed (output in $out)"
else
  echo "check FAILED (output in $out)"
fi
exit $fail
