#!/usr/bin/env bash
# Compare the path graphs, the control table and the refusals with those
# of the retired engine. Then check how the host treats solver answers.
set -euo pipefail
# This script uses <( ), which bash 3.2 refuses in POSIX mode. So errexit
# is off inside $( ), and every step of such a function returns its failure.
here=$(cd "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
# Bash 3.2 leaves an EXIT trap with status 0 after a failed ${name:?}.
# Only a run that reaches its end may report success.
finished=
trap 'status=$?; rm -rf "$dir"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
build() {
    sh "$here/../../selfhost.sh" --ordinary \
        "${MAKOTO_DRIVER:?set MAKOTO_DRIVER to the self-hosted package driver}" "$here/../$1" "$dir/$1" >&2 || return 1
    echo "$dir/$1"
}
BATCH_PATHS=${BATCH_PATHS:-$(build batch_paths)}
SYMBOLIC_CIRCUIT=${SYMBOLIC_CIRCUIT:-$(build symbolic_circuit)}
ADAPTIVE_CHECKS=${ADAPTIVE_CHECKS:-$(build adaptive_checks)}
export BATCH_PATHS SYMBOLIC_CIRCUIT ADAPTIVE_CHECKS
host=$here/../batch_paths.sh
cases=$here/fixtures/cases.json
digest() {
    if command -v sha256sum >/dev/null; then sha256sum | cut -c1-64
    else shasum -a 256 | cut -c1-64
    fi
}
same() {
    # Two failed commands would both give an empty text or null.
    if [[ ! $1 || $1 == null || $1 != "$2" ]]; then echo "$3: expected $1, got $2" >&2; exit 1; fi
}
refuse() {
    local reason=$1 status=0
    shift
    "$@" >"$dir/out" 2>"$dir/error" || status=$?
    [[ $status == 1 && ! -s $dir/out ]] || { echo "status $status for $reason" >&2; exit 1; }
    same "$reason" "$(cat "$dir/error")" refusal
}

for name in adaptive valid payment; do
    gzip -dc "$here/fixtures/$name.bin.gz" >"$dir/$name"
    same "$(jq -r ".bodies.$name.sha256" "$cases")" "$(digest <"$dir/$name")" "$name body"
    same "$(jq -r ".bodies.$name.graphs" "$cases")" "$("$BATCH_PATHS" formulas "$dir/$name" | digest)" "$name graphs"
    same "$(jq -r ".bodies.$name.edits" "$cases")" "$("$BATCH_PATHS" edits "$dir/$name" | digest)" "$name controls"
done
same "$(jq -r .row "$cases")" "$("$BATCH_PATHS" row | digest)" 'row model'
cmp "$here/../symbolic_circuit/trace.json" <("$BATCH_PATHS" operators; echo)

# A changed word gives the graphs or the refusal that the case records.
count=0
while IFS=$'\t' read -r name pc word graphs refusal; do
    "$BATCH_PATHS" replace "$dir/$name" "$pc" "$word" >"$dir/changed"
    if cmp -s "$dir/$name" "$dir/changed"; then echo "case $count has no change" >&2; exit 1; fi
    "$BATCH_PATHS" formulas "$dir/changed" >"$dir/graphs"
    if [[ $graphs == - ]]; then same "refused $refusal" "$(tail -n 1 "$dir/graphs")" "case $count"
    else same "$graphs" "$(digest <"$dir/graphs")" "case $count"
    fi
    count=$((count+1))
done < <(jq -r '.changes[]|[.body,.pc,.word,.graphs//"-",.refusal//"-"]|@tsv' "$cases")
same "$(jq '.changes|length' "$cases")" "$count" cases

# The selector of the payment body, first alone and then with changes of
# its gate, a comparison and its threshold.
jq -c '[.sample.layout,.sample.edits]' "$cases" >"$dir/layout"
bash "$host" --sample-graph "$dir/payment" "$dir/layout" --mutations >"$dir/sample"
same "$(jq -r .sample.graph "$cases")" "$(jq -cj '.[0]' "$dir/sample" | digest)" selector
same "$(jq -c .sample.refusals "$cases")" "$(jq -c '.[1]' "$dir/sample")" 'selector refusals'
same '{"gate_assignments":64,"word_pairs":256,"word_outputs":20,"selector_changes":4,"wsp_masks":31}' \
    "$(bash "$host" --circuit-controls)" 'circuit controls'

# The row archive has its own host. A stand-in records the arguments that
# it receives and ends with a chosen status.
rows=$dir/row-host
mkdir "$rows"
cp "$host" "$here/../reservation_host.sh" "$rows/"
cat >"$rows/adaptive_rows.sh" <<'S'
#!/bin/sh
printf '%s\n' "$@" >"$ROWS_SEEN"
if [ "$ROWS_STATUS" != 0 ]; then echo 'row archive refused' >&2; exit "$ROWS_STATUS"; fi
echo 'row archive report'
S
machine() {
    ROWS_SEEN=$dir/seen ROWS_STATUS=$1 bash "$rows/batch_paths.sh" --machine "$dir/a machine" "${@:2}"
}
for variant in default residual; do
    for mode in replay produce; do
        for changes in '' --mutations; do
            printf '%s\n' "$dir/a machine" --certify "$variant" "--$mode" "$dir/a proof" >"$dir/wanted"
            set -- "--$mode" "$dir/a proof"
            if [[ $variant != default ]]; then set -- "--$variant" "$@"; fi
            if [[ $mode == produce ]]; then
                set -- "$@" --cadical "$dir/a solver"
                printf '%s\n' --cadical "$dir/a solver" >>"$dir/wanted"
            fi
            if [[ $changes ]]; then
                set -- "$@" "$changes"
                echo "$changes" >>"$dir/wanted"
            fi
            rm -f "$dir/seen"
            machine 0 "$@" >"$dir/out" 2>"$dir/error" ||
                { echo "row archive $variant $mode ended with status $?" >&2; exit 1; }
            cmp "$dir/wanted" "$dir/seen"
            same 'row archive report' "$(cat "$dir/out")" "row archive $variant $mode"
            [[ ! -s $dir/error ]]
            rm "$dir/seen"
            refuse 'row archive refused' machine 1 "$@"
            cmp "$dir/wanted" "$dir/seen"
        done
    done
done
for code in 2 7; do
    status=0
    machine "$code" --replay "$dir/a proof" >"$dir/out" 2>"$dir/error" || status=$?
    [[ $status == "$code" && ! -s $dir/out ]] || { echo "row archive status $status for $code" >&2; exit 1; }
done

# A solver that repeats a fixed verdict for one question.
cat >"$dir/solver" <<'S'
#!/bin/sh
if [ "$1" = -version ]; then echo 'Z3 version 5.5.0 - 64 bit'; exit; fi
awk -v answer="$ANSWER" '
    /^\(echo "/ {
        sub(/^\(echo "/,""); sub(/"\)$/,"")
        if (answer=="short" && /^done/) exit
        if (answer=="fewer" && /^done/) $0="done 89"
        print; next
    }
    $0=="(check-sat)" {
        n++
        if (n==3 && answer!="short" && answer!="fewer") print answer
        else print "unsat"
        next
    }
    /reason-unknown/ {
        if (n==3 && answer=="unknown") print "(:reason-unknown \"timeout\")"
        else print "(:reason-unknown \"\")"
    }' "$1"
S
chmod +x "$dir/solver"
prove() { ANSWER=$1 Z3=$dir/solver bash "$host" --observations "$dir/payment"; }
prove unsat >"$dir/report"
same "$(jq -c .report "$cases")" "$(jq -c .batch "$dir/report")" report
refuse "$(jq -r .texts.sat "$cases")" prove sat
refuse "$(jq -r .texts.unknown "$cases")" prove unknown
refuse 'unexpected solver answer: (error "line 9")' prove '(error "line 9")'
refuse 'incomplete solver answers' prove short
refuse 'incomplete solver answers' prove fewer
head -c 3952 "$dir/payment" >"$dir/short"
refuse 'unexpected batch size' bash "$host" --observations "$dir/short"
refuse 'invalid solver timeout' bash "$host" --observations "$dir/payment" --timeout 0

if command -v "${Z3:-z3}" >/dev/null; then
    bash "$host" --observations "$dir/payment" --mutations >"$dir/proof"
    same "$(jq -cS '.report|del(.solver)' "$cases")" "$(jq -cS '.batch|del(.solver)' "$dir/proof")" proof
    same "$(jq -cS .controls "$cases")" "$(jq -cS .controls "$dir/proof")" 'instruction controls'
    echo "batch paths passed with Z3 ($count changed bodies)"
else
    echo "batch paths passed without Z3 ($count changed bodies)"
fi
finished=yes
