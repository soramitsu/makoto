#!/bin/sh
# Repeat the reader checks on inputs supplied by branch_readback. Set
# MAKOTO_TEST_SAIL_C to the pinned Sail 0.19 model to check its dispatch
# guards too, and MAKOTO_TEST_REGENERATED to the archived observations.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
usage() { echo 'usage: regenerated_controls.sh --controls'; }
case ${1:-} in --help|-h) usage; exit 0 ;; esac
if [ "$#" -ne 1 ] || [ "$1" != --controls ]; then usage >&2; exit 2; fi
. "$here/proof_host.sh"
. "$here/branch_host.sh"
. "$here/model_probe.sh"
. "$here/regenerated_host.sh"
proof_start
# macOS sh can end early with status 0. Only a finished run may succeed.
finished=
trap 'status=$?; rm -rf "$work"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
# Find every reader first. A missing tool must not pass for a refusal.
for name in branch_readback recorder_checks compiler_views branch_projection branch_routes body_syntax \
    branch_programs; do proof_reader "$name"; done
proof_call "$work/probes" branch_readback probes
proof_call "$work/manifest" branch_routes manifest
data=$work/data

# input FILE FILTER [JQ-ARGUMENT...] writes one string of the probe set.
input() {
    file=$1 filter=$2
    shift 2
    jq -ej "$@" "$filter" "$work/probes" >"$file" || proof_die 'missing probe input'
}

# verdict COMMAND... appends one byte: 1 for a refusal, else 0.
verdict() {
    branch_attempt "$@" >"$work/tmp/ignored" 2>&1
    if [ "$outcome" = 0 ]; then printf '\000'; else printf '\001'; fi >>"$work/bits"
}

# token MODE JSON calls one of the token readers on a small value.
token() {
    printf '%s' "$2" >"$work/tmp/value"
    proof_call "$work/tmp/token" branch_readback "$1" "$work/tmp/value"
}

record() { proof_call "$work/record" recorder_checks record "$1"; }
compare() { proof_call "$work/kind" compiler_views category "$1" "$2"; }
selected() { proof_call "$work/tmp/reply" compiler_views selected "$data/subset" "$1" "$2"; }
signature() { proof_call "$work/normalized" branch_projection signature AddrTop "$data/expected" "$1"; }
render() { proof_call "$work/tmp/reply" branch_programs render "$1"; }

# program FILE reads the body of BranchNotTaken and its fall-through.
program() {
    { printf 'function BranchNotTaken (branchtype, branch_conditional) = {'; cat "$1"; printf ' }'; } \
        >"$work/tmp/program"
    branch_parse BranchNotTaken sail "$work/tmp/program" "$work/tmp/parsed"
    branch_canonical "$work/tmp/parsed" "$work/tmp/trees"
    proof_call "$work/fall" branch_programs fall "$work/tmp/trees"
}

# fact JSON adds an observation, kind adds a comparison result.
fact() { jq -ac --argjson v "$1" '. + [$v]' "$work/facts" >"$work/next"; mv "$work/next" "$work/facts"; }
kind() { jq -ac --slurpfile v "$work/kind" '. + $v' "$work/kinds" >"$work/next"; mv "$work/next" "$work/kinds"; }

count() { jq --arg k "$1" '.[$k] | length' "$work/probes"; }

portable() {
    header=$here/regenerated_run.h
    : >"$work/bits"
    echo '[]' >"$work/facts"
    echo '[]' >"$work/kinds"
    record "$header"
    fact "$(jq '.body | index("zBranchType_RET") != null' "$work/record")"
    jq -acS '{old: ["a"], current: ["b"]} + .
        | (.body | index("<<")) as $i | if $i == null then error("missing shift") else del(.body[$i]) end' \
        "$work/record" >"$data/row"
    i=0
    while [ "$i" -lt "$(count recorder)" ]; do
        input "$data/extra" ".recorder[$i]"
        cat "$header" "$data/extra" >"$data/changed"
        verdict record "$data/changed"
        i=$((i+1))
    done
    cat "$header" "$header" >"$data/changed"
    verdict record "$data/changed"
    verdict proof_call "$work/tmp/reply" recorder_checks witness "$header" "$data/row" \
        "$here/recorder_checks/RecorderReadback.lean.in"

    # Compare the first family member with itself, the comment and the rest.
    input "$data/a" '.family[0]'
    input "$data/b" '.family[1]'
    others=$(jq '.family | range(3; length)' "$work/probes")
    for i in 0 2 1 $others; do
        input "$data/other" ".family[$i]"
        compare "$data/a" "$data/other"
        kind
    done
    proof_call "$work/mapping" compiler_views mapping "$data/a" "$data/b"
    for sample in capture literals; do
        input "$data/first" ".${sample}[0]"
        i=1
        while [ "$i" -lt "$(count "$sample")" ]; do
            input "$data/other" ".${sample}[$i]"
            compare "$data/first" "$data/other"
            kind
            i=$((i+1))
        done
    done
    jq -ac --slurpfile m "$work/mapping" --slurpfile k "$work/kinds" '. + [($m[0] | length), $k[0]]' \
        "$work/facts" >"$work/next"
    mv "$work/next" "$work/facts"

    echo '{"sample":["zf"]}' >"$data/subset"
    input "$data/a" '.definitions[0]'
    input "$data/older" '.definitions[0] + .definitions[1]'
    input "$data/newer" '.definitions[2] + .definitions[0]'
    proof_call "$work/inventory" compiler_views complete "$data/subset" "$data/older" "$data/newer"
    fact "$(jq -ac '[.added, .removed, .totals]' "$work/inventory")"
    others=$(jq '.definitions | range(3; length)' "$work/probes")
    for i in $others 1; do
        input "$data/other" ".definitions[$i]"
        verdict selected "$data/a" "$data/other"
    done

    jq -ej '.[1].AddrTop[1]' "$work/manifest" >"$data/expected"
    jq -ej '.[1].AddrTop[1] + "\n{\n  foo(zcbz3776);\n}"' "$work/manifest" >"$data/earlier"
    jq -ej '.[1].AddrTop[1] + "\n{\n  foo(zcbz3776);\n}" | gsub("zcbz3776"; "zcbz3801")' "$work/manifest" \
        >"$data/fresh"
    signature "$data/fresh"
    # The command ends its answer with a newline.
    echo >>"$data/earlier"
    if cmp -s "$data/earlier" "$work/normalized"; then fact true; else fact false; fi
    i=0
    while [ "$i" -lt "$(count signatures)" ]; do
        input "$data/changed" '.signatures[$i] as $p | $text | split($p[0]) | join($p[1])' --argjson i "$i" \
            --rawfile text "$data/fresh"
        verdict signature "$data/changed"
        i=$((i+1))
    done

    input "$data/body" '.bodies[0]'
    program "$data/body"
    fact "$(jq -ac . "$work/fall")"
    token suffix '["cleanup_0","cleanup_"]'
    fact "$(cat "$work/tmp/token")"
    i=1
    while [ "$i" -lt "$(count bodies)" ]; do
        input "$data/body" ".bodies[$i]"
        verdict program "$data/body"
        i=$((i+1))
    done
    i=0
    while [ "$i" -lt "$(count labels)" ]; do
        value=$(jq -ac "[.labels[$i], \"cleanup_\"]" "$work/probes")
        verdict token suffix "$value"
        i=$((i+1))
    done
    i=0
    while [ "$i" -lt "$(count unsafe)" ]; do
        value=$(jq -ac "[.unsafe[$i]]" "$work/probes")
        verdict token strings "$value"
        jq -ac "[[.unsafe[$i]], [\".done (.lit .unit)\"]]" "$work/probes" >"$data/trees"
        verdict render "$data/trees"
        i=$((i+1))
    done
    i=0
    while [ "$i" -lt "$(count routes)" ]; do
        value=$(jq -ac ".routes[$i] as \$r | [range(64) | \$r]" "$work/probes")
        verdict token routes "$value"
        i=$((i+1))
    done
    value=$(jq -nac '["old", [[], []], [[], []], [range(10) | true], true]')
    verdict token declare "$value"
    answer controls
}

# answer MODE checks the facts and the refusals and prints the verdict.
answer() {
    branch_canonical "$work/facts" "$data/facts"
    proof_call "$work/answer" branch_readback "$1" "$data/facts" "$work/bits"
    cat "$work/answer"
}

layout() { proof_call "$1" sail_arguments layout "$3" "$4" "$2"; }

# slots MODEL adds the refusal of the dispatch slots, or an empty string.
slots() {
    : >"$work/refusal"
    branch_attempt proof_call "$work/tmp/reply" sail_arguments slots 1 "$1" "$data/tables" 2>"$work/refusal"
    if [ "$outcome" = 0 ]; then : >"$work/refusal"; fi
    jq -ac --rawfile r "$work/refusal" '. + [$r | sub("^\\s+"; "") | sub("\\s+$"; "")]' "$work/slots" >"$work/next"
    mv "$work/next" "$work/slots"
}

# guard FUNCTION GROUP checks the first dispatch clause of a decoder.
guard() {
    layout "$work/tmp/cases" "$1" "$2" 1
    jq -ej '.[0][0]' "$work/tmp/cases" >"$work/tmp/row"
    clause=$(grep -oE '&zSEE, INT64_C\([0-9]+\)' "$work/tmp/row" | sed -n '1s/.*(\([0-9]*\)).*/\1/p')
    [ -n "$clause" ] || proof_die 'missing first dispatch clause'
    jq -ej '.[0][0] | split("CONVERT_OF(sail_int, mach_int)(&zSEE,")[0]' "$work/tmp/cases" >"$work/tmp/head"
    branch=$(jq -r '.[0][1]' "$work/tmp/cases") || exit 1
    proof_call "$work/tmp/packet" sail_arguments guard "$work/tmp/head" "$clause" "$branch"
    { printf '['; cat "$work/tmp/packet"; printf ']'; } >"$work/tmp/guards"
    proof_call "$work/tmp/reply" hidden_graph guards "$work/tmp/guards"
}

# slice FILE START STOP prints a range of bytes.
slice() { tail -c "+$(($2+1))" "$1" | head -c "$(($3-$2))"; }

emission() {
    for name in sail_arguments hidden_graph; do proof_reader "$name"; done
    model=$work/model
    probe_model "$1" "$model" regenerated
    : >"$work/bits"
    echo '[]' >"$work/slots"
    echo '[]' >"$work/sizes"
    proof_call "$work/index" compiler_views index "$model"
    proof_call "$work/groups" sail_arguments groups
    jq -ac 'map_values([range(.) | [.]])' "$work/groups" >"$data/tables"
    first=$(jq -e '.z__DecodeA64_Reserved[0]' "$work/index")
    last=$(jq -e '.z__DecodeA64_Reserved[1]' "$work/index")
    slice "$model" "$first" "$last" >"$data/reserved"
    grep -oE 'zghz3[0-9]+' "$data/reserved" >"$data/entries"
    a=$(sed -n 1p "$data/entries")
    b=$(sed -n 3p "$data/entries")
    if [ -z "$b" ] || [ "${#a}" != "${#b}" ]; then proof_die 'different dispatch storage widths'; fi
    { head -c "$first" "$model"; sed "s/$a/$b/g" "$data/reserved"; tail -c "+$((last+1))" "$model"; } >"$work/changed"
    slots "$work/changed"
    for text in "  CREATE(sail_int)(&$a);" "  KILL(sail_int)(&$b);"; do
        LC_ALL=C grep -obF "$text" "$model" >"$data/places"
        [ "$(($(wc -l <"$data/places")))" = 1 ] || proof_die 'ambiguous dispatch lifetime'
        at=$(cut -d: -f1 "$data/places")
        { head -c "$at" "$model"; printf "%${#text}s" ''; tail -c "+$((at+${#text}+1))" "$model"; } >"$work/changed"
        slots "$work/changed"
    done
    { cat "$model"; printf '\nvoid unexpected(void) { KILL(sail_int)(&%s); }\n' "$a"; } >"$work/changed"
    slots "$work/changed"
    rm -f "$work/changed"
    groups=$(jq -r 'keys_unsorted[]' "$work/groups")
    for group in $groups; do
        first=$(jq -e --arg k "z__DecodeA64_$group" '.[$k][0]' "$work/index")
        last=$(jq -e --arg k "z__DecodeA64_$group" '.[$k][1]' "$work/index")
        slice "$model" "$first" "$last" >"$data/original"
        layout "$data/rows" "$data/original" "$group" 1
        jq -ac --slurpfile r "$data/rows" '. + [$r[0] | length]' "$work/sizes" >"$work/next"
        mv "$work/next" "$work/sizes"
        verdict layout "$work/tmp/cases" "$data/original" "$group" 0
        i=0
        while [ "$i" -lt "$(count guard)" ]; do
            input "$data/changed" '
                (.guard[$i] | map(split("#") | join($rows[0][0][1]) | split("@") | join($rows[0][0][2]))) as $p |
                $text | split($p[0]) | if length < 2 then error("dispatch control missed its target") else
                    .[0] + $p[1] + (.[1:] | join($p[0])) end' \
                --argjson i "$i" --slurpfile rows "$data/rows" --rawfile text "$data/original"
            ! cmp -s "$data/original" "$data/changed" || proof_die 'dispatch control missed its target'
            verdict guard "$data/changed" "$group"
            i=$((i+1))
        done
    done
    jq -acn --slurpfile a "$work/sizes" --slurpfile b "$work/slots" '[$a[0], $b[0]]' >"$work/facts"
    answer emission
}

# retained DIRECTORY checks the reports and Lean modules of a replay.
retained() {
    for name in operand_checks translation_tables; do proof_reader "$name"; done
    projection_file "$work/record" "$1/observations.json" 2097152 "$projection_report"
    branch_canonical "$1/reports.json" "$work/reports"
    proof_call "$work/tally" operand_checks replay-count "$here" "$work/reports"
    : >"$work/bits"
    i=0
    total=$(jq length "$work/reports")
    while [ "$i" -lt "$total" ]; do
        jq -acS --argjson i "$i" 'keys_unsorted[$i] as $k | .[$k] += "unexpected axiom\n"' "$work/reports" \
            >"$data/changed"
        verdict proof_call "$work/tmp/reply" operand_checks replay-count "$here" "$data/changed"
        i=$((i+1))
    done
    for key in programs address context; do projection_member "$work/record" "$key" "$data/$key"; done
    jq -acS '[.old, .fresh, .sail.table, .generated.table]' "$work/record" >"$data/observed"
    proof_call "$data/BranchCode" branch_programs witness "$data/programs"
    proof_call "$data/BranchObservations" branch_readback witness "$data/observed"
    proof_call "$data/AddressInstances" translation_tables flow witness "$data/address"
    proof_call "$data/ContextTables" translation_tables context witness "$data/context"
    echo '[]' >"$work/actual"
    echo '[]' >"$work/saved"
    for name in BranchCode BranchObservations AddressInstances ContextTables; do
        branch_file "$data/saved" "$1/$name.lean" 16777216 "bad input $name.lean"
        jq -ac --rawfile v "$data/$name" '. + [$v]' "$work/actual" >"$work/next"
        mv "$work/next" "$work/actual"
        jq -ac --rawfile v "$data/saved" '. + [$v]' "$work/saved" >"$work/next"
        mv "$work/next" "$work/saved"
    done
    i=0
    while [ "$i" -lt "$(count ops)" ]; do
        jq -acS --argjson i "$i" --slurpfile p "$work/probes" '.current[0][0] = $p[0].ops[$i]' "$data/address" \
            >"$data/changed"
        verdict proof_call "$work/tmp/reply" translation_tables flow witness "$data/changed"
        i=$((i+1))
    done
    jq -acS '.generated.contexts[0][0] = "changed.axiom"' "$data/context" >"$data/changed"
    verdict proof_call "$work/tmp/reply" translation_tables context witness "$data/changed"
    jq -ac '.address as $a | .context as $c |
        [.old[1] != .fresh[1], .sail == .generated, .sail != .prior, $a.current == $a.output,
         $a.current != $a.snapshot, $c.sail == $c.generated, ($c.controls | length)]' "$work/record" >"$work/facts"
    keys=$(jq -r '.keys[]' "$work/probes")
    for key in $keys; do
        jq -acS --arg k "$key" 'del(.[$k])' "$work/record" >"$data/changed"
        pin=$(proof_archive digest "$data/changed")
        if [ "$pin" = "$projection_report" ]; then fact false; else fact true; fi
    done
    jq -ac --slurpfile r "$work/reports" --slurpfile n "$work/tally" --slurpfile s "$1/summary.json" \
        '[($r[0] | length), $n[0], $s[0].conclusions, .]' "$work/facts" >"$work/next"
    mv "$work/next" "$work/facts"
    branch_canonical "$work/facts" "$data/facts"
    proof_call "$work/answer" branch_readback retained "$data/facts" "$work/bits" "$work/actual" "$work/saved"
    cat "$work/answer"
}

portable
if [ -n "${MAKOTO_TEST_SAIL_C:-}" ]; then emission "$MAKOTO_TEST_SAIL_C"; fi
if [ -n "${MAKOTO_TEST_REGENERATED:-}" ]; then retained "$MAKOTO_TEST_REGENERATED"; fi
finished=yes
