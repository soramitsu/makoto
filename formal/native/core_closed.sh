#!/bin/bash
# Closed Unit fixtures of a linked library, executed against summaries of
# certified callees. Lean checks that every fixture returns.
set -euo pipefail
[ -z "${BASH_VERSION:-}" ] || set -o posix
usage() {
    cat <<'EOF'
usage: core_closed.sh checked IMAGE CORE OUT CALLEES RECORD
       core_closed.sh package IMAGE CORE OUT RESULTS RECORD
       core_closed.sh literals|units IMAGE CORE FIXTURES CALLEES OUT RECORD
       core_closed.sh catalog
       core_closed.sh edits|mutations IMAGE CORE

checked runs the fixtures that need only the CALLEES array of certified
names. package needs the RESULTS object of every checker, including the
formatter's cache helper. literals and units run the FIXTURES array of a
release library. Each writes its receipts to RECORD and its Lean modules
to OUT. edits prints the reason for refusing each changed instruction.
mutations also changes loans, the large Text frame and proof identities.
EOF
}
bad() { usage >&2; exit 2; }
mode=${1-}
case $mode in
    -h|--help) usage; exit 0 ;;
    checked|package) [ "$#" = 6 ] || bad ;;
    literals|units) [ "$#" = 7 ] || bad ;;
    catalog) [ "$#" = 1 ] || bad ;;
    edits|mutations) [ "$#" = 3 ] || bad ;;
    *) bad ;;
esac
native=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)
if [ "$mode" = catalog ]; then
    exec jq -j '.core+.package|sort|map(tojson)|"["+join(", ")+"]"' "$native/closed_fixtures/cases.json"
fi
work=$(mktemp -d "${TMPDIR:-/tmp}/core-closed.XXXXXXXX")
finished=
trap 'rm -rf "$work"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
work=$(cd "$work" && pwd -P)
# shellcheck source=formal/native/release/literal_tools.sh
. "$native/release/literal_tools.sh"
# shellcheck source=formal/native/closed_fixtures/tools.sh
. "$native/closed_fixtures/tools.sh"
closed_start "$2" "$3"
given=$work/given

# text_proof OUT CALLEES checked|release: the Text fixture's own stack
# frame, whose uninitialized bytes stay unreadable. Its row goes to work/row.
text_proof() {
    local id folder library=$formal/.lake/build/lib/lean name
    id=$(closed_id text owns_validated_bytes_and_preserves_failures)
    text_stack "$given" "$id" "$3" "$work/plan" closed
    closed_run "$given" text package "$2" "$work/plan" >"$work/text"
    mkdir -p -- "$1/closed-text-fixture"
    folder=$(cd -- "$1/closed-text-fixture" && pwd -P)
    {
        printf 'import Lean\nimport Std.Tactic\nimport TextObject\nset_option linter.unusedVariables false\n'
        jq -j .source "$work/text"
        cat <<'EOF'

run_cmd do
  for a in ← Lean.collectAxioms `textFixture do
    unless #[`propext,`Classical.choice,`Quot.sound].contains a do throwError "unexpected axiom {a}"
EOF
    } >"$folder/ClosedTextFixture.lean"
    for name in TextCopy TextObject; do
        closed_compile "$native" "$folder" "$folder:$library" "$name"
    done
    literal_lean "$folder" ClosedTextFixture plain "$library"
    jq -c .row "$work/text" >"$work/row"
}

case $mode in
    checked)
        jq -ce .core "$cases" >"$work/names"
        cp -- "$5" "$work/available"
        closed_units "$given" "$4" plain "$work/available" "$work/names"
        jq -cj . "$work/rows" >"$6" ;;
    package)
        jq -c '[.[][]]' "$5" >"$work/proved"
        jq -e 'any(.[]; .name == "literal::format" and .cache_helper_total == true)' "$work/proved" >/dev/null ||
            { echo 'closed literal fixture needs the cache-hit and cache-miss helper proof' >&2; exit 1; }
        jq -ce 'map(.name)|unique' "$work/proved" >"$work/available"
        jq -ce .package "$cases" >"$work/names"
        closed_cache
        closed_units "$given" "$4/package-closed" "$cache" "$work/available" "$work/names"
        text_proof "$4" "$work/available" checked
        jq -cj --slurpfile row "$work/row" '.+$row' "$work/rows" >"$6" ;;
    literals|units)
        jq -ce unique "$4" >"$work/names"
        jq -ce unique "$5" >"$work/available"
        if [ "$mode" = literals ]; then
            closed_cache
            closed_units "$given" "$6/closed" "$cache" "$work/available" "$work/names"
            refused=
            loan_controls literals
            jq -cjS --argjson controls "$refused" '{closed:.,$controls}' "$work/rows" >"$7"
        else
            closed_units "$given" "$6/units" package "$work/available" "$work/names"
            text_proof "$6" "$work/available" release
            jq -cjS --slurpfile row "$work/row" '.+$row' "$work/rows" >"$7"
        fi ;;
    edits)
        controls=${MAKOTO_IMAGE_CONTROLS:-$(literal_build image_controls)}
        jq -cS --slurpfile ranges "$given/ranges" '{fns:(.fns|map(.name)),entries:$ranges[0]}' "$work/core" >"$work/metadata"
        jq -ce .loans "$cases" >"$work/available"
        size=$(wc -c <"$given/image")
        mkdir "$work/edited"
        index=0
        last=false
        while [ "$last" != true ]; do
            checked "$work/change" "$controls" closed "$work/metadata" "$given/image" "$index"
            head -n 1 "$work/change" >"$work/header"
            tail -n +2 "$work/change" >"$work/edited/image"
            [ "$(wc -c <"$work/edited/image")" -eq "$size" ] || { echo 'invalid control image length' >&2; exit 1; }
            closed_open "$work/edited"
            label=$(jq -er .label "$work/header")
            jq -ce '[.name]' "$work/header" >"$work/names"
            status=0
            closed_units "$work/edited" "$work/proof$index" plain "$work/available" "$work/names" 2>"$work/reason" || status=$?
            case $status in
                3) reason=$(cat "$work/reason"); echo "Rejected $label $reason" ;;
                4) cat "$work/reason" >&2; echo "Rejected $label (unprovable universal obligation)" ;;
                0) echo "accepted $label" >&2; exit 1 ;;
                *) cat "$work/reason" >&2; exit 1 ;;
            esac
            last=$(jq -r .last "$work/header")
            index=$((index+1))
        done ;;
    mutations)
        refused=
        loan_controls plan
        echo "$refused closed-proof and identity mutations rejected." ;;
esac
finished=yes
