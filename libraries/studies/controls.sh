#!/bin/sh
# Check that each edit of a table reopens exactly the goals that it must.
#   controls.sh KAMOTSU PROOFS PACKAGE REPORT TABLE
# KAMOTSU is the prover, PROOFS the program of proofs.sh, PACKAGE an exported
# package and REPORT its coverage report. The packages beside PACKAGE are its
# dependencies. A line of TABLE has six fields between tabs: the source below
# the directory of PACKAGE, the item, its goals that are open without the edit,
# its goals that are open with it, the text before and the text after. Goals are
# statement suffixes between spaces, or - for none. A line that starts with # is
# a comment. \n is a line end. Keep the types and the control flow well formed:
# a parse error or other goals cannot replace a refusal.
set -eu
export LC_ALL=C
[ "$#" = 5 ] || { echo "usage: controls.sh KAMOTSU PROOFS PACKAGE REPORT TABLE" >&2; exit 2; }
absolute() { case $1 in /*) echo "$1" ;; *) echo "$PWD/$1" ;; esac; }
tool=$(absolute "$1")
proofs=$(absolute "$2")
package=$(CDPATH='' cd "$3" && pwd -P)
report=$(absolute "$4")
table=$(absolute "$5")
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
. "$here/prover.sh"
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-controls.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

name=${package##*/}
copy_packages "${package%/*}" "$tmp/work"
checked=0
tab=$(printf '\t')
while IFS="$tab" read -r file item known open before after extra <&3; do
    case $file in ''|'#'*) continue ;; esac
    if [ -z "$after" ] || [ -n "$extra" ]; then echo "controls.sh: expected six fields for $item" >&2; exit 2; fi
    module=${file##*/}
    item=${module%%.*}::$item
    # The end of a declaration depends on the kind of source.
    case $file in *.spec.mkt) original=$tmp/original.spec.mkt ;; *) original=$tmp/original.mkt ;; esac
    cp "$tmp/work/$file" "$original"
    "$proofs" edit "$original" "${item##*::}" "$before" "$after" > "$tmp/changed"
    cp "$tmp/changed" "$tmp/work/$file"
    prove "$tmp/work/$name" "$item" "$tmp/answer"
    cp "$original" "$tmp/work/$file"
    "$proofs" outcome --report "$report" "$item" "$status" "$tmp/answer" "$known" "$open" "$before"
    checked=$((checked + 1))
done 3< "$table"
[ "$checked" -gt 0 ] || { echo "controls.sh: no edits in $table" >&2; exit 1; }
