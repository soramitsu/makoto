#!/bin/sh
# Rebuild the linked SHA call proofs. Keep the native memory observer
# separate from the projection and replay each generated Lean module.
set -eu
native=$(CDPATH='' cd -- "$(dirname "$0")/.." && pwd -P)
usage() { echo 'usage: sha_loans.sh {loans,domains} IMAGE CORE OUT'; }
bad() { usage >&2; exit 2; }
case "${1:-}" in
    loans|domains) mode=$1 ;;
    --help|-h) usage; exit 0 ;;
    *) bad ;;
esac
[ "$#" = 4 ] || bad
mkdir -p "$4"
out=$(CDPATH='' cd -- "$4" && pwd -P)
work=$(mktemp -d "$(dirname "$out")/.sha-loans.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
cp "$2" "$work/image"
cp "$3" "$work/core"
# shellcheck source=formal/native/release/literal_tools.sh
. "$native/release/literal_tools.sh"
reader=${MAKOTO_IMAGE_READER:-$(literal_build image)}
packer=${MAKOTO_RETURN_REPLAY:-$(literal_build release/return_replay)}
loans=${MAKOTO_SHA_LOANS:-$(literal_build release/sha_loans)}
if [ "$mode" = loans ]; then
    lift=${MAKOTO_LINKED_FLOW:-$(literal_build linked_flow)}
else
    wrappers=${MAKOTO_SHA_WRAPPERS:-$(literal_build sha_wrappers)}
    initial=${MAKOTO_INITIAL_EFFECTS:-$(literal_build initial_effects)}
fi
src=$release/sha_loans
cd "$work"
mkdir out
if [ "$mode" = loans ]; then
    # Existing source files are part of a repeated run's hash inventory.
    for source in "$out/"*.lean; do
        if [ -f "$source" ]; then cp "$source" out/; fi
    done
fi
"$reader" index image >index
"$reader" linkage image >links
"$reader" ranges image core >ranges
"$packer" depths index links image >packet
head -n1 packet >layout
sed -n '2p;2q' packet >environment
tail -n+3 packet >code
compile() {
    sh "$release/guard_observer/compile.sh" "$1" "$work/out"
}
prepare() {
    { echo 'import Flow'; cat "$release/compose_sha.lean.inc"; } >out/ShaLoans.lean
    compile "$native/Flow.lean"
    compile out/ShaLoans.lean
}
if [ "$mode" = loans ]; then
    "$loans" linked compressors >bindings
    "$loans" linked calls >scan
    "$loans" scan scan code >scanned
    "$lift" batch environment code >marks
    "$packer" pack layout marks >depths
    "$loans" linked tasks >tasks
    prepare
    while read -r pc skip size data; do
        printf '%s' "$data" >request
        dd if=code of=raw bs=4 skip="$skip" count="$size" 2>dd.log || { cat dd.log >&2; exit 1; }
        "$loans" caller request raw "$src/Caller.lean.inc" "$src/Call.lean.inc" \
            "$src/Mutations.lean.inc" "$src/Call.json.in" >"result-$pc"
        jq -erj '.[0]' "result-$pc" >"out/ShaLoansAt$pc.lean"
        compile "out/ShaLoansAt$pc.lean"
    done <tasks
    jq -erj '.[0]' scanned >out/ShaLoanInventory.lean
    compile out/ShaLoanInventory.lean
    "$loans" linked receipt >receipt
    file=composition.json
else
    "$loans" abi core "$src/Abi.json.in" >admitted
    [ "$(cat admitted)" = true ] || exit 1
    "$loans" linked entries >bindings
    "$initial" baselines core >baselines
    "$wrappers" digest-domains image index links core ranges baselines >trace
    "$loans" linked records >records
    "$loans" domains records >proposals
    "$loans" linked incoming >transfers
    "$loans" transfers transfers code >edges
    "$loans" linked controls >controls
    while read -r kind data; do
        printf '%s' "$data" >edit
        "$loans" linked change >changed
        "$reader" index changed >edited-index
        "$reader" linkage changed >edited-links
        "$reader" ranges changed core >edited-ranges
        status=0
        "$wrappers" digest-domains changed edited-index edited-links core edited-ranges baselines \
            >mutant 2>rejection || status=$?
        case "$kind" in
            reject)
                [ "$status" = 1 ] && [ ! -s mutant ] || exit 1
                "$loans" linked rejected >verified ;;
            alias)
                [ "$status" = 0 ] || exit 1
                "$loans" linked alias >selected
                "$loans" alias selected >"alias" ;;
            *) exit 1 ;;
        esac
    done <controls
    "$loans" linked metadata >metadata
    prepare
    { jq -erj '.[0]' proposals; cat alias; } >out/FinalizerDomains.lean
    jq -erj '.[0]' edges >out/FinalizerTransfers.lean
    compile out/FinalizerDomains.lean
    compile out/FinalizerTransfers.lean
    "$loans" report metadata out/FinalizerDomains.lean out/FinalizerTransfers.lean "$src/Report.json.in" >report
    "$loans" linked report >receipt
    file=domains.json
fi
sed '1d' receipt >checked
# Copy the sources that were compiled here. Leave unrelated sources in
# the destination untouched even if a previous run supplied them.
for object in out/*.olean; do
    source=${object%.olean}.lean
    if [ -f "$source" ] && [ "$source" != out/Flow.lean ]; then cp "$source" "$out/"; fi
    cp "$object" "$out/"
done
mv checked "$out/$file"
head -n1 receipt
