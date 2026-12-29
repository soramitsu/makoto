#!/usr/bin/env bash
# Run in the disposable directory populated by linked_text/observe.sh.
# Mutations touch only private copies. Leave the two raw declaration
# files for the caller's Lean counterexample checks.
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd -P)
root=$(cd "$here/../../../.." && pwd -P)
[[ $# == 2 || ( $# == 3 && $3 == --release ) ]] || exit 2
mode=$1
source_dir=$(cd "$2" && pwd -P)
shift 2
case $mode in
    --states) work=$source_dir/execution ;;
    --inputs) work=$source_dir/libraries ;;
    *) exit 2 ;;
esac
store=$work/store
text=$work/text
coll=$work/collections
mkdir "$work"
. "$here/linked_text/library.sh"
if [[ -z ${LINKED_CONTROLS:-} ]]; then
    build_library_tool linked_controls
    LINKED_CONTROLS="$work/linked_controls/target/debug/linked_controls"
fi

if [[ $mode == --states ]]; then
    sh "$here/interpreter_driver.sh" --linked "$source_dir/artifacts" "$here/wide_execution.rs" "$work/wide"
    "$work/wide" "$source_dir/core.json"
    "$LINKED_CONTROLS" overreserve "$source_dir/core.json" > "$work/overreserve.json"
    if "$work/wide" "$work/overreserve.json" > "$work/out" 2> "$work/err" ||
        ! grep -Fq 'unexpected store state at step 0' "$work/err"; then
        echo 'Expected an excessive bucket capacity on the first insert.' >&2
        exit 1
    fi
    echo 'Detected a second slot requested by the first insert.'
    exit 0
fi

mkdir "$store" "$text" "$coll"
library_tools
library_observer "$@"
export LC_ALL=C
cp "$source_dir"/{Defs.lean,inventory.tsv} "$source_dir"/*.goal "$store/"
cp "$here"/Store*.lean.inc "$store/"
cp "$here"/Text*.lean.inc "$text/"
cp "$here"/Collection*.lean.inc "$here"/Store*.lean.inc "$coll/"
"$work/text-observer" "$text" makoto_text "$root"/std/text/src/*.mkt
"$work/text-observer" "$coll" makoto_collections "$root"/std/text/src/*.mkt "$root"/std/collections/src/*.mkt

check_store() { "$LINKED_TEXT" kvstore store-remaining "$store" "$prelude" "$store" "$pins"; }
check_text() { "$LINKED_TEXT" makoto_text checks "$text" "$prelude" "$text" "$text"; }
check_collection() { "$LINKED_TEXT" makoto_collections compare "$coll" "$prelude" "$text"; }
check_helpers() {
    library_selection makoto_collections "$coll" helper || return
    library_module makoto_collections "$coll" "$coll" helpers
}
check_lemmas() {
    library_selection makoto_collections "$coll" lemma || return
    library_module makoto_collections "$coll" "$coll" lemmas
}
check_operations() {
    library_module makoto_collections "$coll" "$coll" operations
}

# Require the designated check to refuse the edit, produce no proof bytes
# and return the expected error. A missing tool or input does not qualify.
reject() {
    local check=$1 code=$2 file=$3 mode=$4 status=0
    shift 4
    "$LINKED_CONTROLS" "$mode" "$file" "$@" > "$work/edit"
    cp "$file" "$work/before"
    cp "$work/edit" "$file"
    "$check" > "$work/out" 2> "$work/err" || status=$?
    cp "$work/before" "$file"
    if [[ $status != "$code" || -s $work/out || ! -s $work/err ]]; then
        echo "Expected $check to refuse $mode on $file with $code, got $status." >&2
        cat "$work/err" >&2
        exit 1
    fi
}
restore() {
    "$1" > "$work/repeated"
    cmp "$work/repeated" "$work/original"
}

success='kvstore::undo#s34.postcondition.4'
failure='kvstore::undo#s34.postcondition.5'
check_store > "$work/original"
for mode in drop repeat-next swap; do
    reject check_store 12 "$store/inventory.tsv" "$mode" "$success"
done
undo=$store/StoreUndo.lean.inc
reject check_store 15 "$undo" replace "$success" "$failure"
reject check_store 17 "$undo" replace 'theorem finalHistory :' 'private theorem finalHistory :'
reject check_store 9 "$undo" replace 'checkNativeProofAxioms ``finalHistory' ''
reject check_store 5 "$store/$success.goal" suffix
reject check_store 16 "$store/$success.goal" digest
reject check_store 16 "$store/$success.goal" exchange "$store/$failure.goal"
caller='main::show#s12.variant.1'
reject check_store 13 "$store/inventory.tsv" drop "$caller"
demo=$store/StoreDemo.lean.inc
reject check_store 15 "$demo" replace "$caller" 'main::show#s4.variant.1'
reject check_store 17 "$demo" replace 'theorem hitResult :' 'private theorem hitResult :'
reject check_store 9 "$demo" replace 'checkNativeProofAxioms ``hitResult' ''
reject check_store 6 "$demo" comment
map='collections::collections::HashMap<string::String,Vec<u8>>::try_get_clone'
reject check_store 14 "$store/inventory.tsv" double "$map#s2.bounds.1"
reject check_store 15 "$store/StoreMapGet.lean.inc" replace "$map#s2.bounds.1" "$map#s18.postcondition.1"
restore check_store

# Removing a site must produce precisely its row, even if another site
# proves the same proposition. Selecting it twice must fail.
site='collections::untouched_cell#d.spec_wf.1'
library_selection kvstore "$store" helper
library_selection kvstore "$store" lemma
"$LINKED_CONTROLS" row "$store/inventory.tsv" "$site" > "$work/missing"
"$LINKED_CONTROLS" drop "$store/lemma.ids" "$site" > "$work/fewer"
mv "$store/lemma.ids" "$work/all"
cp "$work/fewer" "$store/lemma.ids"
library_scope "$store" > "$work/gap"
read -r selected distinct < "$work/gap"
total=$(wc -l < "$store/inventory.tsv")
(( selected + 1 == total ))
tail -n +2 "$work/gap" > "$work/rest"
cmp "$work/missing" "$work/rest"
mv "$work/all" "$store/lemma.ids"
printf '%s\n' "$site" >> "$store/helper.ids"
status=0
library_scope "$store" > "$work/out" 2> "$work/err" || status=$?
[[ $status == 21 && ! -s $work/out && -s $work/err ]]

check_text > "$work/original"
for mode in drop repeat-next swap; do reject check_text 3 "$text/inventory.tsv" "$mode" ''; done
reject check_text 4 "$text/statements" truncate
reject check_text 5 "$text/statements" prefix
transfer=$text/TextTransfer.lean.inc
reject check_text 7 "$transfer" replace 'string::transfer#d.spec_wf.1' 'string::transfer#d.spec_wf.2'
reject check_text 10 "$transfer" replace 'theorem transferValid :' 'private theorem transferValid :'
reject check_text 9 "$transfer" replace 'checkNativeProofAxioms ``appendValid' ''
restore check_text

check_collection > "$work/count"
check_helpers > "$work/original"
capacity='collections::append_entry#s8.precondition.1'
reject check_helpers 1 "$coll/inventory.tsv" drop "$capacity"
append=$coll/CollectionAppend.lean.inc
reject check_helpers 7 "$append" replace "$capacity" 'collections::append_entry#s7.postcondition.1'
reject check_helpers 22 "$append" replace 'theorem pushCapacity :' 'private theorem pushCapacity :'
reject check_helpers 9 "$append" replace 'checkNativeProofAxioms ``pushCapacity' ''
restore check_helpers

check_lemmas > "$work/original"
reject check_lemmas 1 "$coll/inventory.tsv" shared
reject check_lemmas 1 "$coll/inventory.tsv" double "$site"
reject check_lemmas 1 "$coll/inventory.tsv" swap 'collections::include_zero#d.spec_wf.1'
reject check_lemmas 7 "$coll/CollectionPushLemmas.lean.inc" replace "$site" 'collections::other_cell#d.spec_wf.1'
valid=$coll/CollectionValidityLemmas.lean.inc
reject check_lemmas 22 "$valid" replace 'theorem includeZeroResult :' 'private theorem includeZeroResult :'
reject check_lemmas 6 "$valid" replace 'theorem includeZeroResult :' \
    $'variable (extra : False)\ninclude extra\ntheorem includeZeroResult :'
reject check_lemmas 7 "$coll/CollectionTablePush.lean.inc" replace 'collections::pushed_table#s5.assert.1' \
    'collections::pushed_table#d.lemma.1'
ranges=$coll/CollectionTableRange.lean.inc
reject check_lemmas 8 "$ranges" replace '@bounds@' True
reject check_lemmas 9 "$ranges" replace 'checkNativeProofAxioms ``definedAtSite' ''
reject check_lemmas 9 "$ranges" replace 'run_cmd do' 'def ignored : Lean.Elab.Command.CommandElabM Unit := do'
restore check_lemmas

check_operations > "$work/original"
for name in 'string::transfer#d.spec_wf.1' 'collections::table_hit#d.lemma.1'; do
    reject check_collection 19 "$coll/inventory.tsv" drop "$name"
done
reject check_operations 7 "$coll/StoreLookup.lean.inc" replace 'collections::table_hit#d.lemma.1' \
    'collections::include_zero#d.lemma.1'
reject check_operations 22 "$coll/StoreExamples.lean.inc" replace 'theorem emptyShape :' 'private theorem emptyShape :'
restore check_operations
echo 'Rejected 16 store, 8 text and 18 collection changes and reproduced the original theorem types.'
echo 'Detected an omitted ID with a shared digest and rejected overlapping proof selections.'
