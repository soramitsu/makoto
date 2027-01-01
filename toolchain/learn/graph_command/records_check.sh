#!/bin/sh
# Compare how records with links are read and presented with what the command
# answered before the port: the words of each refusal, the digest of the
# inputs and the names of the features, and its model on every row.
#   records_check.sh COMPILER MAKOTOC [PROGRAM]
# PROGRAM is that of records_build.sh. MAKOTOC lowers a package with emit-core.
set -eu
if [ "$#" != 2 ] && [ "$#" != 3 ]; then echo "usage: records_check.sh COMPILER MAKOTOC [PROGRAM]" >&2; exit 2; fi
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../.." && pwd -P)
whole() { echo "$(CDPATH='' cd "$(dirname "$1")" && pwd -P)/$(basename "$1")"; }
makotoc=$(whole "$2")
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-records.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
program=$tmp/records
if [ "$#" = 3 ]; then program=$(whole "$3"); else sh "$here/records_build.sh" "$1" "$program"; fi
mkdir "$tmp/std"
cp "$root/std/intrinsics.spec.mkt" "$tmp/std/"
cd "$tmp"
for name in recursive tree links; do
    from=$root/examples/learn-$name
    if [ "$name" = links ]; then from=$here/packages/links; fi
    "$makotoc" emit-core --std "$tmp/std" "$from" > "$name.core" 2> log || { cat log >&2; exit 1; }
done
# Every refusal of a file with such records.
awk -v out="$tmp" -f "$here/requests.awk" "$here/refused.txt"
count=0
for name in $(cat order); do
    case "$name" in rec-gnn) continue ;; rec-*) ;; *) continue ;; esac
    [ -f "$name/data.json" ] || continue
    read -r _ package item _ < "$name/head"
    sed 's/^error.K0603.: //' "$name/says" > want
    if "$program" "${package#own/}.core" "$item" "$name/data.json" > out 2> said; then echo "$name was read" >&2; exit 1; fi
    cmp want said || { cat said >&2; echo "$name gives other words" >&2; exit 1; }
    [ ! -s out ]
    count=$((count+1))
done
rows() { # PACKAGE FUNCTION FILE REPORT
    "$program" "$1.core" "$2" "$root/examples/learn-$1/$3" > out
    jq -r '.validation.inputs_digest, .model.features[]' "$here/published/$4.json" > want
    size=$(wc -l < want)
    head -n "$size" out | sed 's/ .*//' > got
    cmp want got
    # The model of the report, with floor division, on each row.
    { jq -r '.model | "\(.divisor) \(.linear.bias) \(.linear.weights | map(tostring) | join(" "))"' "$here/published/$4.json"
      tail -n "+$((size+1))" out; } | awk -v rows="$(jq .validation.exact "$here/published/$4.json")" '
        NR == 1 { divisor = $1; bias = $2; for (i = 3; i <= NF; i++) weight[i-2] = $i; next }
        { sum = bias; for (i = 1; i < NF-1; i++) sum += weight[i]*$i
          quotient = int(sum/divisor); if (quotient*divisor > sum) quotient--
          if ($(NF-1) != "->" || quotient != $NF) { print "another answer in row " NR-2; exit 1 }
          seen++ }
        END { if (seen != rows) { print "expected " rows " rows, found " seen+0; exit 1 } }'
}
rows recursive history::score histories.json history
rows tree tree::score trees.json projection
echo "Records: $count refusals and 2 reports passed"
