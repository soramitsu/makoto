#!/bin/sh
# Check the comparison of two functions.
#   check.sh TOOLS MAKOTOC [GROUP ...]
# TOOLS is a directory that build.sh made. MAKOTOC only checks the sources and
# prints their Core programs.
#   units        the tests of the modules
#   cases        cases.txt: equal and different functions in every mode
#   refinements  refinements.txt: functions that may differ in a stated way
#   pairs        pairs.txt: Core programs that the language has no text for, and
#                the Lean texts of some of them
#   kernel       Lean 4.30.0 accepts these texts and refuses changed ones
#   tampered     a wrong expectation in a list is noticed
set -eu
if [ "$#" -lt 2 ]; then echo "usage: check.sh TOOLS MAKOTOC [GROUP ...]" >&2; exit 2; fi
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
case $1 in /*) tools=$1 ;; *) tools=$PWD/$1 ;; esac
case $2 in /*) front=$2 ;; *) front=$PWD/$2 ;; esac
shift 2
[ "$#" -gt 0 ] || set -- units cases refinements pairs kernel tampered
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-compare.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "check.sh: $*" >&2; exit 1; }

units() { "$tools/tests" > "$tmp/log" 2>&1 || { cat "$tmp/log" >&2; fail "a unit test failed"; }; }
cases() { sh "$here/cases.sh" "$front" "$tools/engine"; }
refinements() { sh "$here/cases.sh" "$front" "$tools/engine" "$here/refinements.txt"; }
pairs() { sh "$here/pairs.sh" "$tools/engine"; }
kernel() { sh "$here/kernel.sh" "$tools/engine"; }

tampered() {
    awk '/^== / { n++ } n < 2' "$here/cases.txt" > "$tmp/few"
    sh "$here/cases.sh" "$front" "$tools/engine" "$tmp/few" > "$tmp/log" 2>&1 || { cat "$tmp/log" >&2; fail "the first case fails"; }
    awk '/^-- / && !done { done = 1; if ($5 == "ok") $5 = "no"; else $5 = "ok" } { print }' "$tmp/few" > "$tmp/other"
    if cmp -s "$tmp/few" "$tmp/other"; then fail "the list did not change"; fi
    if sh "$here/cases.sh" "$front" "$tools/engine" "$tmp/other" > "$tmp/log" 2>&1; then fail "a wrong verdict in the list passes"; fi
}

for group do
    case $group in units|cases|refinements|pairs|kernel|tampered) "$group" ;; *) fail "unknown group $group" ;; esac
    echo "$group passed"
done
