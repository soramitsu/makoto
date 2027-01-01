#!/bin/sh
# Compare the full checked policy before and after a repair, and verify the
# native measurements separately from the replayable claims.
set -eu
[ "$#" -ge 2 ] || { echo 'usage: refine-check.sh SEED KAMOTSU [CASE ...]' >&2; exit 2; }
absolute() { case "$1" in /*) printf '%s\n' "$1" ;; *) printf '%s\n' "$PWD/$1" ;; esac; }
seed=$(absolute "$1")
driver=$(absolute "$2")
shift 2
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../../.." && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/learn-repair.XXXXXXXX")
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
mkdir "$tmp/home" "$tmp/work"
export LC_ALL=C HOME="$tmp/home" TMPDIR="$tmp/work" XDG_CACHE_HOME="$tmp/cache" ELAN_HOME="$tmp/no-elan"
export KAMOTSU_EVIDENCE_CACHE=off OPTIMIZE=${OPTIMIZE:--O0}
sh "$here/build.sh" "$seed" "$tmp/check"
fail() {
    echo "refinement case $name failed" >&2
    for f in events log; do if [ -f "$f" ]; then tail -2 "$f" | cut -c1-300 >&2; fi; done
    exit 1
}
learn() {
    requested=$1
    shift
    "$driver" --package "$PWD/$requested" --message-format json learn "$@" >events 2>log
}
reject() {
    code=0
    learn "$@" || code=$?
    [ "$code" = 1 ] && [ ! -e rejected ] && [ ! -L rejected ] || fail
    "$tmp/check" refused events || fail
}
repair() {
    set -- --item lookup::original --as lookup::indexed --prove-refinement strict --predicate lookup::at_least_as_good
    learn input --compare "$@" --out "$PWD/plain" || fail
    [ ! -e input/learn.json ] || fail
    sed 's/Outcome::Found(key)/Outcome::Timeout/g' input/src/lookup.mkt >broken
    if cmp -s broken input/src/lookup.mkt; then fail; fi
    cp broken input/src/lookup.mkt
    learn input --synthesize "$@" --out "$PWD/chosen" || fail
    [ ! -e input/learn.json ] || fail
    cmp broken input/src/lookup.mkt
    cmp input/src/lookup.spec.mkt chosen/src/lookup.spec.mkt
    grep -Fq 'Outcome::Found(key)' chosen/src/lookup.mkt || fail
    pin=$("$tmp/check" repair chosen/learn.json chosen/synthesis.json plain/learn.json) || fail
    mv chosen/synthesis.json search
    "$driver" --package "$PWD/chosen" test >log 2>&1 || fail
    set -- --predicate lookup::at_least_as_good --expect-policy
    learn chosen --check-refinement --prove-refinement strict "$@" "$pin" || fail
    reject chosen --check-refinement --prove-refinement behavioral "$@" "$pin"
    reject chosen --check-refinement --prove-refinement strict "$@" "$(printf '%064d' 0)"
    reject chosen --check-equivalence
    printf '\nfn tie(a: Outcome, b: Outcome) -> bool { true }\n' >>input/src/lookup.mkt
    reject input --synthesize --item lookup::original --as lookup::indexed --prove-refinement strict \
        --predicate lookup::tie --out "$PWD/rejected"
}
measured() {
    printf '%s\n' '[[0],[1],[42],[255]]' >rows.json
    set -- --compare --item lookup::original --as lookup::indexed --prove-refinement strict \
        --predicate lookup::at_least_as_good --selection native --optimize latency --inputs "$PWD/rows.json" \
        --max-ns 100000000 --max-call-ns 1000000000 --max-allocations 0 --max-memory-bytes 0 --max-io-bytes 0
    learn input "$@" --out "$PWD/chosen" || fail
    "$tmp/check" measured chosen/learn.json chosen/latency.json || fail
    mv chosen/latency.json times
    learn chosen --check-refinement || fail
    printf '%s\n' '[[256]]' >rows.json
    reject input "$@" --out "$PWD/rejected"
}
mutable() {
    awk '
        /^; measures_fresh_mutable_transitions_under_a_state_predicate/ {active=1}
        active && /^run / {exit}
        active && /^put / {
            if (file!="") close(file)
            file=$2
            if (file !~ /^(inputs\.json|input\/Kamotsu\.toml|input\/src\/step(\.spec)?\.mkt)$/) exit 1
            next
        }
        active && /^\|/ {print substr($0,2) >file}
        active && /^>/ {printf "%s",substr($0,2) >file}
    ' "$here/../../refine_command/recorded/measured.txt"
    learn input --synthesize --item step::clear --as step::preserve --prove-refinement strict \
        --state-predicate 0=step::retained --inputs "$PWD/inputs.json" --optimize latency \
        --selection native --out "$PWD/chosen" || fail
    "$tmp/check" mutable chosen/learn.json chosen/synthesis.json || fail
    learn chosen --check-refinement || fail
}
[ "$#" != 0 ] || set -- measured repair mutable
for name do
    case "$name" in measured|repair|mutable) ;; *) echo "unknown case $name" >&2; exit 2 ;; esac
    mkdir "$tmp/$name"
    cd "$tmp/$name"
    mkdir -p input/src
    if [ "$name" != mutable ]; then
        cp "$root/examples/learn-refinement/Kamotsu.toml" input/
        cp "$root/examples/learn-refinement/src/"*.mkt input/src/
    fi
    "$name"
    echo "$name passed"
done
