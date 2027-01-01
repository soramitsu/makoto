#!/bin/sh
# Run the linked call-rank proof with the independent Flow and Saniwa checkers.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../.." && pwd -P)
usage() {
    echo "usage: $0 IMAGE OUT [--replay BUNDLE] [--expect-sources SHA256]"
    echo "       $0 --emit|--branches|--mutations IMAGE"
    exit "$1"
}
action='' image='' out='' previous='' expected=''
while [ "$#" -gt 0 ]; do
    case $1 in
        --help|-h) usage 0 ;;
        --emit|--branches|--mutations)
            [ -z "$action" ] || usage 2 >&2
            action=${1#--} ;;
        --replay|--expect-sources)
            [ -n "${2-}" ] || usage 2 >&2
            if [ "$1" = --replay ]; then previous=$2; else expected=$2; fi
            shift ;;
        -*) usage 2 >&2 ;;
        *)
            if [ -z "$image" ]; then image=$1
            elif [ -z "$out" ]; then out=$1
            else usage 2 >&2
            fi ;;
    esac
    shift
done
[ -n "$image" ] || usage 2 >&2
if [ -n "$action" ]; then
    [ -z "$out$previous$expected" ] || usage 2 >&2
    tmp=$(mktemp -d "${TMPDIR:-/tmp}/call-graph.XXXXXXXX")
else
    [ -n "$out" ] || usage 2 >&2
    mkdir -p "$out"
    out=$(CDPATH='' cd "$out" && pwd -P)
    tmp=$(mktemp -d "$out/.call-graph.XXXXXXXX")
fi
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
image=$(realpath "$image")
candidate=$tmp/candidate.dylib
cp "$image" "$candidate"
check=$tmp/checker/target/debug/call_rank
mkdir "$tmp/checker"
cp -R "$here/call_rank/src" "$here/call_rank/Kamotsu.toml" "$tmp/checker/"
"${KAMOTSU:-kamotsu}" --package "$tmp/checker" build >&2
templates() {
    rule=$(cat "$here/call_graph.lean.inc")
    theorem=$(cat "$here/call_graph_branches.lean.inc")
    printf "%s" "$rule" >"$tmp/rule"
    printf "%s" "$theorem" >"$tmp/theorem"
}
observe() {
    sh "$here/../flow.sh" --image "$candidate" --output "$tmp/view" --call-rank "$1"
    "$check" layout "$candidate" "$tmp/view" >"$tmp/layout"
}
lift() {
    "$check" "$1" "$candidate" "$tmp/layout" "$tmp/rule" "$tmp/theorem" >"$tmp/$1.json"
}
spaced() {
    "$check" spaced "$1"
    printf '\n'
}
control() (
    lift "$1"
    export LEAN_PATH="$tmp"
    cd "$root/formal/lean"
    if [ "$1" = branches ]; then
        name=Branches
        lean -DwarningAsError=true -R "$root/formal/native" -o "$tmp/Flow.olean" "$root/formal/native/Flow.lean" >&2
    else
        name=CallGraphMutations
    fi
    jq -ejr .source "$tmp/$1.json" >"$tmp/$name.lean"
    lean -DwarningAsError=true -R "$tmp" -o "$tmp/$name.olean" "$tmp/$name.lean" >&2
    leanchecker "$name" >&2
)
if [ -n "$action" ]; then
    templates
    observe "$action"
    case $action in
        emit) lift emit; spaced "$tmp/emit.json" ;;
        branches)
            control branches
            jq -cS .result "$tmp/branches.json" >"$tmp/summary"
            spaced "$tmp/summary" ;;
        mutations)
            control mutations
            jq -er '"Rejected " + (.result | join(", "))' "$tmp/mutations.json" ;;
    esac
    exit 0
fi

# Keep the program that makes and replays the evidence tied to the sources
# that the inventory lists. A program from elsewhere has no such list.
unset MAKOTO_LINKED_PROOFS
prover=$(sh "$here/../saniwa/linked_proofs/build.sh")
sh "$here/../saniwa/linked_proofs/build.sh" --sources >"$tmp/prover.sources"
test -s "$tmp/prover.sources"
# The checker hashes the actual list again after every external invocation
# has finished, including the independent --emit call.
inventory() (
    cd "$root"
    {
        printf '%s\0' formal/native/release/call_graph.sh formal/native/release/call_graph*.lean.inc \
            formal/native/release/call_rank/Kamotsu.toml formal/native/Flow.lean formal/native/flow.sh \
            formal/native/linked_flow/Kamotsu.toml formal/native/image/Kamotsu.toml
        find formal/native/release/call_rank/src formal/native/image/src formal/native/linked_flow/src -name '*.mkt' -print0
        # This includes formal/saniwa and the Lean library of the base.
        tr '\n' '\0' <"$tmp/prover.sources"
    } >"$tmp/paths"
    "$check" sources "$tmp/paths" >"$tmp/$1"
)
inventory before
# Cover edits made during checker compilation, before its first source snapshot.
cmp "$here/call_rank/Kamotsu.toml" "$tmp/checker/Kamotsu.toml"
diff -r "$here/call_rank/src" "$tmp/checker/src"
templates
fingerprint=$(shasum -a 256 "$tmp/before")
if [ -n "$expected" ] && [ "$expected" != "${fingerprint%% *}" ]; then
    echo 'call-graph verification sources differ from the requested digest' >&2
    exit 1
fi
mode=produce
if [ -n "$previous" ]; then
    mode=replay
    cat <"$previous" >"$tmp/evidence.json"
fi
# A second process derives the goals from the copied image. The program
# compares the image with the digest that they name.
if ! sh "$here/call_graph.sh" --emit "$candidate" >"$tmp/goals" 2>"$tmp/call-graph.log" ||
    ! "$prover" graph "$mode" "$candidate" "$tmp/goals" "$tmp" "$tmp/evidence.json" >"$tmp/call-graph.log" 2>&1; then
    tail -c 3500 "$tmp/call-graph.log" >&2
    exit 1
fi
tail -n 1 "$tmp/call-graph.log" >"$tmp/summary"
observe branches
control branches
control mutations
inventory after
cmp "$image" "$candidate"
jq -cn --arg root "$root" --arg image "$image" --arg out "$out" --arg mode "$mode" \
    '{root:$root,image:$image,out:$out,mode:$mode}' >"$tmp/request"
"$check" report "$candidate" "$tmp/summary" "$tmp/evidence.json" "$tmp/branches.json" \
    "$tmp/mutations.json" "$tmp/before" "$tmp/after" "$tmp/request" >"$tmp/report.json"
printf '\n' >>"$tmp/report.json"
jq -cS 'del(.reproduce,.verification_sources)' "$tmp/report.json" >"$tmp/summary"
mv -f "$tmp/evidence.json" "$out/call-graph.a2.json"
mv -f "$tmp/call-graph.log" "$out/call-graph.log"
mv -f "$tmp/report.json" "$out/report.json"
spaced "$tmp/summary"
