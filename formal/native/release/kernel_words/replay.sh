#!/usr/bin/env bash
# Rebuild the exact reverse import closure of the five replacements.
set -euo pipefail
[[ $# = 3 ]] || exit 1
destination=$3
# shellcheck source=formal/native/release/entry_archive/imports.sh
. "$(dirname "$0")/../entry_archive/imports.sh"
entry_setup
checker=${MAKOTO_KERNEL_WORDS:-$(literal_build release/kernel_words)}
pins=${MAKOTO_CONCRETE_RECEIPTS:-$(literal_build saniwa/concrete_receipts)}
archive "$2" receipt
cp "$1" "$work/image"
"$pins" pins >"$work/pins"
jq -ascS '{receipt:.[0],pins:.[1]}' "$work/receipt" "$work/pins" >"$work/binding"
"$checker" identity "$work/binding" "$work/image" >/dev/null

search=("$record_dir" "$record_dir/imports" "$lib")
args=()
for path in "${search[@]}"; do args+=(-I "$path" --root "$path"); done
bash "$release/module_identity/resolve.sh" --graph "${args[@]}" -- \
    "$record_dir/PreparedCrcMachine.olean" >"$work/closure"
jq -ascS '.[0]+.[1]' "$work/binding" "$work/closure" >"$work/request"
"$checker" plan "$work/request" "$work/image" >"$work/plan"
jq -er '.jobs[]|@tsv' "$work/plan" >"$work/jobs"
: >"$work/empty"
: >"$work/refutations"
original=$(IFS=:; echo "${search[*]}")
rebuilt=$stage:$original
compile() {
    sh "$release/guard_observer/compile.sh" "$1/$2.lean" "$1" "$3"
}
while IFS=$'\t' read -r module recipe; do
    [[ $module =~ ^[A-Za-z_][A-Za-z_0-9]*$ ]] || exit 1
    source=$(jq -er --arg name "$module" '.sources[$name]' "$work/closure")
    hash=$(jq -er --arg name "$module" '.objects[$name].source_sha256' "$work/closure")
    cp "$source" "$work/source"
    "$suite" check-hash "$work/source" "$hash" >/dev/null
    if [[ $recipe = refute ]]; then
        trial=$stage/refutations/$module
        mkdir -p "$trial"
        cp "$work/source" "$trial/$module.lean"
        bash "$release/header_writer.sh" --sat "$trial" "$module" "$rebuilt" >"$work/proof"
        jq -c --arg name "$module" '{($name):.}' "$work/proof" >>"$work/refutations"
        cp "$trial/$module.lean" "$trial/$module.olean" "$stage/"
    else
        template=$work/empty
        if [[ $recipe != import ]]; then
            [[ $recipe =~ ^[a-z0-9_]+$ ]] || exit 1
            template=$release/$recipe.lean.inc
        fi
        "$checker" rewrite "$module" "$work/source" "$template" >"$stage/$module.lean"
        compile "$stage" "$module" "$rebuilt"
    fi
done <"$work/jobs"

search=("$stage" "${search[@]}")
archive_resolve "$stage/PreparedCrcMachine.olean" >"$work/after"
for label in Before After; do
    dir=$stage/$label
    mkdir "$dir"
    jq -ejr '.inspect' "$work/plan" >"$dir/Inspect.lean"
    imports=$original
    if [[ $label = After ]]; then imports=$rebuilt; fi
    compile "$dir" Inspect "$dir:$imports"
done
jq -acS --arg directory "${stage##*/}" --slurpfile after "$work/after" --slurpfile jobs "$work/refutations" \
    --rawfile before_log "$stage/Before/Inspect-axioms.log" --rawfile after_log "$stage/After/Inspect-axioms.log" \
    '.+{$directory,after:$after[0],refutations:($jobs|add),$before_log,$after_log}' "$work/request" >"$work/completed"
"$checker" complete "$work/completed" "$work/image" >"$work/result"
publish_entry kernel-words.json >/dev/null
jq -r '"\(.removed_axioms|length) reflected assertions eliminated from \(.theorem)"' "$out/kernel-words.json"
