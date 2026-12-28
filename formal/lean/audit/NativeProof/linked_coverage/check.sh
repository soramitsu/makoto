#!/usr/bin/env bash
# Pass observed inputs to two independent readers. The schema reader sees
# the Rust implementations. The coverage reader sees the generated report.
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd -P)
root=$(cd "$here/../../../.." && pwd -P)
[[ $# -eq 4 || ( $# -eq 5 && $5 == --controls ) ]] || exit 2
package=$1
observed=$2
compiler=$3
report=$4
mode=coverage
if [[ $# -eq 5 ]]; then mode=controls; fi
case $package in
    makoto_text) sources=(std/text) ;;
    makoto_collections) sources=(std/text std/collections) ;;
    kvstore) sources=(std/text std/collections examples/0.2/kvstore) ;;
    *) exit 2 ;;
esac
work=$(mktemp -d "${TMPDIR:-/tmp}/linked-coverage.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
build() {
    local name=$1
    mkdir "$work/$name"
    cp -R "$here/$name"/{Kamotsu.toml,src} "$work/$name/"
    "${KAMOTSU:-kamotsu}" --package "$work/$name" build >&2
}
if [[ -z ${EVIDENCE_SCHEMA:-} ]]; then
    build evidence_schema
    EVIDENCE_SCHEMA="$work/evidence_schema/target/debug/evidence_schema"
fi
if [[ -z ${LINKED_COVERAGE:-} ]]; then
    build linked_coverage
    LINKED_COVERAGE="$work/linked_coverage/target/debug/linked_coverage"
fi
main="$root/${sources[${#sources[@]}-1]}"
{
    printf '%s\n' "$package" "$main/Kamotsu.toml"
    if [[ -f $main/Kotowari.toml ]]; then printf '%s\n' "$main/Kotowari.toml"; fi
    for directory in "${sources[@]}"; do
        printf '%s\n' "$root/$directory/src/"*.mkt
    done
} > "$work/files"
"$LINKED_COVERAGE" paths "$work/files" > "$work/sources"
"$EVIDENCE_SCHEMA" coverage "$root" "$here/evidence_schema" > "$work/schema"
"$compiler" --version > "$work/version"
"$LINKED_COVERAGE" "$mode" "$work/sources" "$observed/inventory.tsv" "$observed/Defs.lean" \
    "$root/formal/lean/Makoto/Prelude.lean" "$work/version" "$work/schema" "$report"
