#!/bin/sh
# usage: test.sh [TOOLS]
# Audit a modeled batch and follow its 60 paths. The report, the refusals
# and the digests of the terms and clauses are those of the Python audit on
# the same words. TOOLS holds the built symbolic_batch, path_schedule and
# symbolic_circuit. Z3 names the solver.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
z3=${Z3:-z3}
dir=$(mktemp -d "${TMPDIR:-/tmp}/symbolic-batch.XXXXXXXX")
finished=
trap 'status=$?; rm -rf "$dir"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" -gt 0 ]; then tools=$(CDPATH='' cd -- "$1" && pwd)
else
    tools=$dir
    for name in symbolic_batch path_schedule symbolic_circuit; do
        sh "$here/../../toolchain.sh" --ordinary "${MAKOTO_DRIVER:?set MAKOTO_DRIVER to the self-hosted package driver}" \
            "$here/../$name" "$dir/$name" >&2
    done
fi
digest() { if command -v sha256sum >/dev/null; then sha256sum; else shasum -a 256; fi | cut -c1-64; }
session() { sh "$here/../solver_terms/run.sh" "$z3" "$tools/symbolic_batch" "$@"; }
cd "$dir"
gzip -dc "$here/fixtures/batch.gz" >batch
session audit report.json batch "$here/fixtures/edits.json"
jq -c 'del(.selectors)' report.json | cmp - "$here/fixtures/report.json"

# The audit replaced this sum of the kinds by one bounded selector.
jq -c '.selectors[]' report.json >selectors
test -s selectors
while read -r row; do
    printf '%s\n' "$row" >selector.json
    "$tools/symbolic_circuit" selector base selector.json >selected
    test -s selected
done <selectors

# An edit without a counterexample stops the audit with its reason.
while IFS='|' read -r edit reason; do
    printf '[%s]' "$edit" >edit
    if session audit refused.json batch edit 2>refusal; then exit 1; fi
    if [ -e refused.json ] || ! grep -Fxq "$reason" refusal; then
        cat refusal >&2
        exit 1
    fi
done <<'CASES'
[31,3531603986]|batch[31]: uninitialized register
[866,2837315683]|batch[866]: missing typed memory event
[961,1384120336]|batch[961]: no symbolic witness
CASES

# Every path has the terms of the Python one, in the same order.
paths() {
    "$tools/symbolic_batch" edges "$1" >edges.json &&
        "$tools/path_schedule" plan edges.json >plan.json &&
        session selector "$2.terms" "$1" plan.json &&
        "$tools/path_schedule" pairs "$2.terms" >order.json &&
        session replay "$2" "$1" plan.json order.json
}
paths batch graphs.json
while read -r want label; do
    jq -c --arg label "$label" '.[$label][:1]' graphs.json >graph.json
    printf '%s  %s\n' "$(digest <graph.json)" "$label"
done <"$here/fixtures/graphs.sha256" >graphs
cmp graphs "$here/fixtures/graphs.sha256"
test "$(jq length graphs.json)" = 60

# The clauses of the shortest path equal the recorded formula.
jq -c '.["0-10-return"][:1]' graphs.json >graph.json
test "$("$tools/symbolic_circuit" expression paths graph.json | digest)" = \
    f6215226abf050505b09413ef9bc40efc34bbe2432709044da0e1392736206dd

# Word 173 reads a selector input before the loop has set all of them.
{ head -c 692 batch; printf '\001\006\300\075'; tail -c +697 batch; } >other
if paths other other.json 2>refusal; then exit 1; fi
test ! -e other.json
grep -Fxq 'selector inputs' refusal
echo 'symbolic batch: ok'
finished=yes
