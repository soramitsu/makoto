#!/bin/sh
# Run the independent observers on immutable inputs. Replay each generated
# Lean module before publishing it together with its receipt.
set -eu
native=$(CDPATH='' cd -- "$(dirname "$0")/.." && pwd -P)
usage() {
    cat <<'EOF'
usage: sha_ranks.sh {rounds,sha2,sha512,loops,stream,finalize} IMAGE CORE OUT
       sha_ranks.sh compose IMAGE OUT SHA2 SHA512 LOOPS
       sha_ranks.sh entries IMAGE CORE OUT STREAM FINALIZER
       sha_ranks.sh digest IMAGE CORE OUT STREAM ENTRIES FINALIZER DOMAINS
       sha_ranks.sh fixtures IMAGE CORE OUT ENTRIES DOMAINS
       sha_ranks.sh wide IMAGE CORE OUT [COMPRESSOR]
       sha_ranks.sh rebind IMAGE CORE OUT COMPRESSOR PREVIOUS
       sha_ranks.sh closed IMAGE CORE OUT STREAM ENTRIES FINALIZER DIGEST DOMAINS FIXTURES [SMALL]
EOF
}
bad() { usage >&2; exit 2; }
dir() { CDPATH='' cd -- "$1" && pwd -P; }
case "${1:-}" in
    rounds|sha2|sha512|loops|stream|finalize) [ "$#" = 4 ] || bad ;;
    compose|entries|fixtures|checked-entries) [ "$#" = 6 ] || bad ;;
    checked-finalize) [ "$#" = 5 ] || bad ;;
    digest) [ "$#" = 8 ] || bad ;;
    wide) [ "$#" = 4 ] || [ "$#" = 5 ] || bad ;;
    rebind) [ "$#" = 6 ] || bad ;;
    closed) [ "$#" = 10 ] || [ "$#" = 11 ] || bad ;;
    --help|-h) usage; exit 0 ;;
    *) bad ;;
esac
mode=$1
dest=$4
if [ "$mode" = compose ]; then dest=$3; fi
mkdir -p "$dest"
out=$(dir "$dest")
work=$(mktemp -d "$(dirname "$out")/.sha-ranks.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
mkdir "$work/out"
cp "$2" "$work/image"
if [ "$mode" != compose ]; then cp "$3" "$work/core"; fi
# shellcheck source=formal/native/release/literal_tools.sh
. "$native/release/literal_tools.sh"
reader=${MAKOTO_IMAGE_READER:-$(literal_build image)}
packer=${MAKOTO_RETURN_REPLAY:-$(literal_build release/return_replay)}
ranks=${MAKOTO_SHA_RANKS:-$(literal_build release/sha_ranks)}
src=$release/sha_ranks
case "$mode" in
    loops|stream|fixtures|wide|rebind|closed) loans=${MAKOTO_SHA_LOANS:-$(literal_build release/sha_loans)} ;;
esac
case "$mode" in
    fixtures|wide|rebind|closed) wrappers=${MAKOTO_SHA_WRAPPERS:-$(literal_build sha_wrappers)} ;;
esac
if [ "$mode" = closed ]; then
    audit=${MAKOTO_PROGRESS_AUDIT:-$(literal_build release/progress_audit)}
    lift=${MAKOTO_LINKED_FLOW:-$(literal_build linked_flow)}
fi
if [ "$mode" = fixtures ] || [ "$mode" = closed ]; then
    initial=${MAKOTO_INITIAL_EFFECTS:-$(literal_build initial_effects)}
fi

# Joining independent runs must never overwrite two different modules
# with the same name, even in a prepopulated destination.
import_one() {
    file=${1##*/}
    if [ -f "$out/$file" ]; then cmp "$1" "$out/$file"; fi
    if [ -f "$work/out/$file" ]; then
        cmp "$1" "$work/out/$file"
    else
        cp "$1" "$work/out/$file"
    fi
}
import_module() {
    import_one "$1/$2.lean"
    import_one "$1/$2.olean"
}
case "$mode" in
    compose)
        cp "$4/fixed-rounds.json" "$work/small"
        cp "$5/fixed-rounds.json" "$work/large"
        import_module "$4" FixedRounds
        import_module "$4" CompressorSha2
        import_module "$5" FixedRounds
        import_module "$5" CompressorSha512
        import_module "$6" ShaLoopModel
        import_module "$6" ShaStreamLoops
        import_one "$6/Flow.olean"
        import_one "$6/loop-progress.json" ;;
    wide|rebind)
        if [ "$#" = 4 ]; then
            MAKOTO_IMAGE_READER=$reader MAKOTO_RETURN_REPLAY=$packer MAKOTO_SHA_RANKS=$ranks \
                sh "$release/sha_ranks.sh" sha512 "$work/image" "$work/core" "$out/compressor" >/dev/null
            compressor=$(dir "$out/compressor")
        else
            compressor=$(dir "$5")
        fi
        ln -s "$compressor" "$work/compressor"
        if [ "$mode" = rebind ]; then
            previous=$(dir "$6")
            ln -s "$previous" "$work/previous"
            printf '%s' "$previous" >"$work/previous-path"
            printf '%s' "$compressor" >"$work/compressor-path"
        fi ;;
    closed)
        streams=$(dir "$5")
        entries=$(dir "$6")
        final=$(dir "$7")
        digests=$(dir "$8")
        domains=$(dir "$9")
        fixtures=$(dir "${10}")
        small=${11:-$entries}
        paths=$work/out:$digests:$final:$entries:$streams:$domains:$fixtures:$final/control
        cp "$streams/stream-bounds.json" "$work/streams"
        cp "$streams/ShaStreamCost.lean" "$work/stream-source"
        cp "$small/finalize-progress.json" "$work/small"
        cp "$entries/FinalizeProgress.lean" "$work/small-source"
        cp "$final/sha512-final-progress.json" "$work/big"
        cp "$final/Sha512FinalProgress.lean" "$work/big-source"
        cp "$digests/sha512-digest-progress.json" "$work/digest"
        cp "$digests/Sha512DigestProgress.lean" "$work/digest-source"
        cp "$domains/domains.json" "$work/domains"
        cp "$domains/FinalizerDomains.lean" "$work/domain-source"
        cp "$domains/FinalizerTransfers.lean" "$work/transfer-source"
        cp "$fixtures/ShaTests.lean" "$work/tests" ;;
    checked-finalize)
        cp "$5" "$work/callee"
        cp "$out/CompressorSha2.lean" "$work/compressor-source" ;;
    checked-entries)
        cp "$5" "$work/streams"
        cp "$6" "$work/finalizer"
        cp "$out/ShaStreamCost.lean" "$work/stream-source"
        cp "$out/FinalizeProgress.lean" "$work/final-source" ;;
    entries)
        for path in "$5" "$6"; do
            for file in "$path/"*.lean "$path/"*.olean; do
                if [ -f "$file" ]; then import_one "$file"; fi
            done
        done
        cp "$5/stream-bounds.json" "$work/streams"
        cp "$6/finalize-progress.json" "$work/finalizer"
        cp "$work/out/ShaStreamCost.lean" "$work/stream-source"
        cp "$work/out/FinalizeProgress.lean" "$work/final-source" ;;
    digest)
        cp "$5/stream-bounds.json" "$work/streams"
        cp "$7/sha512-final-progress.json" "$work/finalizer"
        cp "$5/ShaStreamCost.lean" "$work/stream-source"
        cp "$7/Sha512FinalProgress.lean" "$work/final-source"
        cp "$8/domains.json" "$work/domains"
        final=$(dir "$7")
        entries=$(dir "$6")
        streams=$(dir "$5")
        paths=$work/out:$final:$entries:$streams:$final/control ;;
    fixtures)
        cp "$5/sha-entry-progress.json" "$work/entries"
        cp "$5/ShaEntryProgress.lean" "$work/entry-source"
        cp "$6/domains.json" "$work/domains"
        cp "$6/FinalizerDomains.lean" "$work/domain-source"
        cp "$6/FinalizerTransfers.lean" "$work/transfer-source"
        entries=$(dir "$5")
        domains=$(dir "$6")
        paths=$work/out:$entries:$domains ;;
esac
cd "$work"
"$reader" index image >index
"$reader" linkage image >links
"$packer" depths index links image >packet
head -n1 packet >layout
sed -n '2p;2q' packet >environment
tail -n+3 packet >code
if [ "$mode" != compose ]; then
    "$reader" ranges image core >ranges
    "$ranks" linked names >names
fi
request() {
    "$ranks" linked "$1" >packet
    head -n1 packet >metadata
    tail -n+2 packet >body
}
compile() {
    case "$mode" in
        checked-entries|checked-finalize) literal_lean "$work/out" "$1" plain "$out" ;;
        *) literal_lean "$work/out" "$1" plain ;;
    esac
}
proof() {
    jq -erj '.[0]' proposal >"out/$1.lean"
}
report() {
    "$ranks" linked report >"out/$1.json"
}
rounds() {
    request "$1"
    cp "$release/FixedRounds.lean.inc" out/FixedRounds.lean
    "$ranks" rounds metadata body out/FixedRounds.lean "$src/Compressor.lean.inc" \
        "$src/Rounds.json.in" "$src/Compressor.json.in" >proposal
    compile FixedRounds
    jq -er '.[0][][0]' proposal >modules
    while read -r name; do
        case "$name" in CompressorSha2|CompressorSha512) ;; *) exit 1 ;; esac
        jq -erj --arg name "$name" '.[0][]|select(.[0]==$name)|.[1]' proposal >"out/$name.lean"
        compile "$name"
    done <modules
    report fixed-rounds
}
single() { sh "$release/guard_observer/compile.sh" "$1" "$work/out"; }
loops() {
    "$loans" linked compressors >bindings
    request loops
    { echo 'import Flow'; cat "$release/compose_sha_loops.lean.inc"; } >out/ShaLoopModel.lean
    "$ranks" loops metadata body out/ShaLoopModel.lean "$src/Loop.lean.inc" \
        "$src/Loops.json.in" "$src/Site.json.in" "$src/Forged.lean.inc" >proposal
    proof ShaStreamLoops
    single "$native/Flow.lean"
    single out/ShaLoopModel.lean
    single out/ShaStreamLoops.lean
    report loop-progress
}
cost() {
    request cost
    cp "$release/StreamBounds.lean.inc" out/StreamBounds.lean
    "$ranks" cost metadata body out/StreamBounds.lean "$src/Bound.lean.inc" \
        "$src/Cost.json.in" "$src/CostSite.json.in" >proposal
    proof ShaStreamCost
    compile StreamBounds
    compile ShaStreamCost
    report stream-bounds
}
collect_domains() {
    "$loans" abi core "$release/sha_loans/Abi.json.in" >abi
    [ "$(cat abi)" = true ] || exit 1
    "$loans" linked entries >bindings
    "$initial" baselines core >baselines
    "$wrappers" digest-domains image index links core ranges baselines >trace
    "$loans" linked records >records
    "$loans" domains records >proposals
    "$loans" linked incoming >transfers
}
wide_check() (
    dir=$1
    module=$2
    cd "$formal"
    export LEAN_PATH="$dir:$3"
    if [ "$mode" = wide ]; then
        lean -j4 -DElab.async=true -DwarningAsError=true -R "$dir" -o "$dir/$module.olean" "$dir/$module.lean"
    else
        lean -DwarningAsError=true -R "$dir" -o "$dir/$module.olean" "$dir/$module.lean" 2>&1
    fi
    leanchecker "$module" >&2
)
case "$mode" in
    wide|rebind)
        "$loans" abi core "$release/sha_loans/Abi.json.in" >abi
        [ "$(cat abi)" = true ] || exit 1
        "$ranks" linked-wide trace >packet
        head -n1 packet >metadata
        tail -n+2 packet >body
        "$wrappers" final-trace image index links metadata body >traces
        "$ranks" linked-wide widths >requested
        "$reader" text image requested >widths
        "$ranks" linked-wide callee >callee
        "$ranks" linked-wide "$mode" >packet
        head -n1 packet >metadata
        tail -n+2 packet >body
        if [ "$mode" = wide ]; then
            template=Wide
            module=Sha512FinalProgress
            action=proof
            mkdir -p out/control
            cp "$native/Flow.lean" out/control/Flow.lean
            cp "$release/ControlBounds.lean.inc" out/control/ControlBounds.lean
            wide_check "$work/out/control" Flow "$work/out:$compressor" >/dev/null
            wide_check "$work/out/control" ControlBounds "$work/out:$compressor" >/dev/null
            paths=$work/out/control:$compressor
        else
            template=Rebound
            module=Sha512FinalRebound
            action=transport
            paths=$previous:$previous/control:$compressor
            "$ranks" linked-wide dependencies >dependencies
        fi
        "$ranks" "$mode" metadata body "$src/$template.lean.inc" "$src/Trail.lean.inc" \
            "$src/$template.json.in" callee widths "$release/sha512_final_progress.lean.inc" \
            "$release/sha512_final_progress_cert.lean.inc" >proposal
        proof "$module"
        wide_check "$work/out" "$module" "$paths" >out/axiom-audit.log
        "$ranks" linked-wide "$action" >receipt
        "$ranks" linked-wide report >out/sha512-final-progress.json
        "$ranks" linked-wide display >status
        if [ "$mode" = wide ]; then
            mkdir -p "$out/control"
            cp out/control/*.lean out/control/*.olean "$out/control/"
        fi
        cp out/axiom-audit.log "$out/" ;;
    rounds|sha2|sha512)
        rounds "$mode"
        jq -er '.[1].entries|to_entries[]|"\(.key) \(.value.instructions_including_ret) instructions"' proposal >status ;;
    loops)
        loops
        jq -er '"Checked \(.[1].sites|length) SHA byte loops"' proposal >status ;;
    stream|compose)
        if [ "$mode" = stream ]; then
            rounds rounds
            loops
        else
            "$ranks" linked join >out/fixed-rounds.json
        fi
        cost
        jq -er '"Checked \(.[1].sites|length) byte phases including the linked compressors"' proposal >status ;;
    finalize|checked-finalize)
        if [ "$mode" = finalize ]; then
            rounds sha2
            jq -ec '.[1].entries["sha2::compress"]' proposal >callee
            cp out/CompressorSha2.lean compressor-source
        fi
        request finalize
        "$ranks" linked callee >compressor
        "$ranks" final metadata body "$release/FinalizeProgress.lean.inc" "$src/Finalize.lean.inc" \
            "$src/Finalize.json.in" compressor compressor-source >proposal
        proof FinalizeProgress
        cp "$native/Flow.lean" out/Flow.lean
        cp "$release/ControlBounds.lean.inc" out/ControlBounds.lean
        compile Flow
        compile ControlBounds
        compile FinalizeProgress
        report finalize-progress
        jq -er '.[1].complete_instruction_bound' proposal >status ;;
    entries|checked-entries)
        request entries
        "$ranks" entries metadata body "$src/Entries.lean.inc" "$src/Entry.lean.inc" \
            "$src/Entries.json.in" "$src/Entry.json.in" "$release/ShaEntryProgress.lean.inc" >proposal
        proof ShaEntryProgress
        compile ShaEntryProgress
        "$ranks" linked claims >out/sha-entry-progress.json
        jq -er '"Whole SHA entries: \(.[1].entries|length)"' proposal >status ;;
    closed)
        "$ranks" linked-closed jobs >fixture-list
        {
            printf 'import %s\n' Sha512DigestProgress ShaLoans FinalizerDomains ShaTests Lean
            cat "$release/sha_closed_progress.lean.inc"
        } >out/ShaClosedModel.lean
        sh "$release/guard_observer/compile.sh" out/ShaClosedModel.lean "$work/out" "$paths"
        collect_domains
        "$loans" linked compressors >compressors
        while read -r pc data; do
            printf '%s' "$data" >job
            "$ranks" linked-closed edges >packet
            head -n1 packet >metadata
            tail -n+2 packet >raw
            "$audit" edges metadata raw >graph
            "$ranks" linked-closed stack >request
            "$lift" one request raw >stack
            "$ranks" linked-closed writes >request
            "$wrappers" fixture-writes image index links core ranges request raw >writes
            "$ranks" linked-closed frame >caller
            if [ "$(cat caller)" = null ]; then
                echo null >frame
            else
                base=$release/sha_loans
                "$loans" caller caller raw "$base/Caller.lean.inc" "$base/Call.lean.inc" \
                    "$base/Mutations.lean.inc" "$base/Call.json.in" >frame
            fi
            "$ranks" linked-closed observe >packet
            head -n1 packet >metadata
            tail -n+2 packet >body
            "$ranks" closed metadata body "$src/Closed.lean.inc" "$src/ClosedPhase.lean.inc" \
                "$src/Closed.json.in" "$src/ClosedCompressor.lean.inc" "$src/ClosedChild.lean.inc" \
                "$src/ClosedFinal.lean.inc" tests >proposal
            proof "ClosedFixture$pc"
            sh "$release/guard_observer/compile.sh" "out/ClosedFixture$pc.lean" "$work/out" "$paths"
            mv proposal "result-$pc"
        done <fixture-list
        "$ranks" linked-closed report >out/sha-closed-progress.json
        "$ranks" linked-closed display >status ;;
    digest|fixtures)
        if [ "$mode" = digest ]; then
            name=Sha512DigestProgress
            request digest
            "$ranks" digest metadata body "$src/Digest.lean.inc" "$src/Entry.lean.inc" \
                "$src/Digest.json.in" "$src/Entry.json.in" domains >proposal
            result=sha512-digest-progress
            action=digest-report
        else
            name=ShaFixtureProgress
            collect_domains
            request fixtures
            "$ranks" fixtures metadata body "$src/Fixtures.lean.inc" "$src/Fixture.lean.inc" \
                "$src/Fixtures.json.in" "$src/Fixture.json.in" >proposal
            result=sha-fixture-progress
            action=fixture-report
        fi
        proof "$name"
        sh "$release/guard_observer/compile.sh" "out/$name.lean" "$work/out" "$paths"
        "$ranks" linked "$action" >"out/$result.json"
        "$ranks" linked display >status ;;
esac
for file in out/*.lean out/*.olean out/*-axioms.log; do
    if [ -f "$file" ]; then cp "$file" "$out/"; fi
done
for file in out/*.json; do mv "$file" "$out/"; done
cat status
