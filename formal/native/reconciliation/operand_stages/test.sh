#!/bin/sh
# Compare the driver projections and its command line with results recorded
# from the original driver. Usage: test.sh [EXECUTABLE [COMMAND_LINES]]
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
finished=
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
work=$(mktemp -d)
trap 'status=$?; rm -rf "$work"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
if [ $# -gt 0 ]; then checker=$1
else
    "${KAMOTSU:-kamotsu}" --package "$here" build >&2
    checker=$here/target/debug/operand_stages
fi
cases=$here/cases
commands=${2:-$cases/options}
for name in graph paths labels headers targets signatures rows bits formals report changed; do
    jq ".$name" "$cases/tables.json" >"$work/$name"
done

# Each projection is followed by its recorded output.
projections=0
: >"$work/actual"
grep -E '^[a-z][a-z-]+ [a-z]+( [a-z0-9]+)*$' "$cases/expected" >"$work/commands"
while read -r mode first rest; do
    echo "$mode $first${rest:+ $rest}" >>"$work/actual"
    set -- "$work/$first"
    for word in $rest; do
        if [ -e "$work/$word" ]; then set -- "$@" "$work/$word"; else set -- "$@" "$word"; fi
    done
    "$checker" "$mode" "$@" >"$work/output"
    # A few documents end without a line feed.
    { cat "$work/output"; echo; } | sed '/^$/d' >>"$work/actual"
    projections=$((projections + 1))
done <"$work/commands"
cmp "$cases/expected" "$work/actual"
"$checker" replace "$cases/rows.txt" target4,696 target4,697 | cmp "$cases/replaced.txt" -

refusals=0
refuse() {
    reason=$1
    shift
    if "$checker" "$@" >"$work/output" 2>"$work/error"; then
        echo "accepted $*" >&2
        exit 1
    fi
    [ ! -s "$work/output" ]
    if [ -n "$reason" ]; then grep -Fx "$reason" "$work/error" >/dev/null; fi
    refusals=$((refusals + 1))
}
refuse 'return graph' return-counts "$work/changed"
refuse 'missing control' replace "$cases/rows.txt" target4,698 x
printf '{"two words":1}' >"$work/spaced"
refuse 'target name' lookup-names "$work/spaced"
printf '[["a","two words",1,2,0,1]]' >"$work/spaced"
refuse 'target name' lookup-rows "$work/spaced"
printf '[["a","b",1,2,0]]' >"$work/short"
refuse '' lookup-rows "$work/short"
printf '[["zdecode_a",2,"x"]]' >"$work/outside"
refuse '' exits "$work/graph" "$work/paths" "$work/outside"
printf '{"zexecute_b":{"parameters":[]}}' >"$work/partial"
refuse '' bindings "$work/targets" "$work/partial"
printf '[[2,true]]' >"$work/bits"
refuse '' verdicts "$work/bits"
refuse '' moved "$work/formals" 4
refuse '' tally "$work/rows" 9
refuse '' unknown "$work/rows"

# The first column is the status of the original option parser.
lines=0
stages=$here/../operand_audit/stages.json
interaction=$here/../operand_audit/interaction.json
while read -r expected options; do
    status=0
    # shellcheck disable=SC2086
    "$checker" options "$stages" "$interaction" $options >"$work/output" 2>"$work/error" || status=$?
    if [ "$status" != "$expected" ]; then
        echo "status $status instead of $expected for $options" >&2
        exit 1
    fi
    if [ "$status" = 0 ]; then jq -e '.stage | type == "string"' "$work/output" >/dev/null
    else grep '^operand_proofs.sh: error: ' "$work/error" >/dev/null
    fi
    lines=$((lines + 1))
done <"$commands"
echo "Checked $projections projections, $refusals refusals and $lines command lines."
finished=yes
