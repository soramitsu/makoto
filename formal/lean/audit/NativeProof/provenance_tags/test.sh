#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/provenance_tags.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [[ -z ${PROVENANCE_TAGS:-} ]]; then
    cp -R "$here/"{Kamotsu.toml,src} "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    PROVENANCE_TAGS=$work/target/debug/provenance_tags
fi
reject() {
    local rc=0 reason=$1
    shift
    "$PROVENANCE_TAGS" "$@" >"$work/out" 2>"$work/error" || rc=$?
    test "$rc" -eq 1
    test ! -s "$work/out"
    grep -Fxq "$reason" "$work/error"
}

"$PROVENANCE_TAGS" driver "$here/../table_cases.c" "$here/driver.json" >"$work/driver"
"$PROVENANCE_TAGS" observer "$here/../payload_observe.c" "$here/observer.json" >"$work/observer"
printf '%s\n' \
    "e9e1b118c21fac94e1d317ab3e1f5dfe06c203440a74fe97c82d54405611a8cd  $work/driver" \
    "e554396b2aed971e9c09a8e89323046d5034fc6b29b70ab4b71c0f628990f892  $work/observer" |
    shasum -a 256 -c -
printf '136 56 10 7 6 10 6\n' >"$work/counts"
"$PROVENANCE_TAGS" coverage "$work/counts" >"$work/out"
grep -Fq '136 key byte reads, 56 bucket probes' "$work/out"
printf '136 56 10 7 6 10 7\n' >"$work/counts"
reject 'changed origin coverage' coverage "$work/counts"
printf '1' >"$work/one"
printf '2' >"$work/two"
printf 'table call 8 at key read, origin 9: not live\n' >"$work/stderr"
test "$("$PROVENANCE_TAGS" control "$here/controls.tsv" "$work/one")" = 8
"$PROVENANCE_TAGS" response "$here/controls.tsv" "$work/one" "$work/one" "$work/stderr"
reject 'missed pointer origin control 2' response "$here/controls.tsv" "$work/two" "$work/one" "$work/stderr"
reject 'missed pointer origin control 1' response "$here/controls.tsv" "$work/one" "$work/two" "$work/stderr"
if [[ $# == 1 ]]; then
    inputs=("$1/table_cases.json" "$1/payload_owners.json")
    "$PROVENANCE_TAGS" reads "${inputs[@]}" >"$work/inc"
    "$PROVENANCE_TAGS" theorem "${inputs[@]}" "$here/../ProvenanceReads.lean.inc" >"$work/theorem"
    "$PROVENANCE_TAGS" process "$1/process.c" "$here/types.json" "$here/before.json" "$here/table.json" >"$work/process"
    printf '%s\n' \
        "dd5a966fc644b9ef189f65312948484583b1bdf7f37b0102d5743e8ba99f4c0d  $work/process" \
        "713c315fdc3b7c2926191eee17df7d6ac3551ee961e540404fb913bdc71c316a  $work/inc" \
        "06aefffcd052f6b6dc00a7e7fb751eae91880719e34bf7a752f998821d97b917  $work/theorem" |
        shasum -a 256 -c -
fi
echo 'Checked origin hooks, coverage and rejection sites.'
