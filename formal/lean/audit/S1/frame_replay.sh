#!/usr/bin/env bash
# Makoto selects and hashes the source closure, encodes proof records and
# validates reports. This launcher schedules the five checks and Lean.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
root=$(cd "$here/../../../.." && pwd -P)
pin="$here/frame_replay/current.sha256"
usage() { echo "usage: $0 (--work DIR | --archive DIR | --history-inputs) [--jobs 1|2]"; }
fail() { echo "$*" >&2; exit 1; }
invalid() { usage >&2; exit 2; }
mode=
jobs=1
while (( $# )); do
    case "$1" in
        --history-inputs)
            [[ -z $mode ]] || invalid
            mode=$1
            shift ;;
        --archive|--work)
            [[ -z $mode && $# -gt 1 && -n $2 ]] || invalid
            mode=$1
            path=$2
            shift 2 ;;
        --jobs)
            [[ $# -gt 1 && ( $2 == 1 || $2 == 2 ) ]] || invalid
            jobs=$2
            shift 2 ;;
        -h|--help) usage; exit 0 ;;
        *) invalid ;;
    esac
done
[[ -n $mode ]] || invalid
stage=$(mktemp -d "${TMPDIR:-/tmp}/frame-proof.XXXXXXXX")
stage=$(cd "$stage" && pwd -P)
trap 'rm -r "$stage"' EXIT
trap 'exit 1' INT TERM HUP
build() {
    local package=$1 source=$2
    mkdir "$stage/$package"
    cp -R "$source/$package"/{Kamotsu.toml,src} "$stage/$package/"
    "${KAMOTSU:-kamotsu}" --package "$stage/$package" build >&2
}
if [[ -z ${FRAME_REPLAY:-} ]]; then
    build frame_replay "$here"
    FRAME_REPLAY=$stage/frame_replay/target/debug/frame_replay
fi
# Read the published revision locally, without replacing any object. Only
# the Lean imports and the Python text used as data need paths on disk.
history_inputs() {
    local rev=75826d8bebaf4d58fb26e4975809433e58be82864cdcf63fac33b1cf3953cb5f
    local sources=$stage/reviewed size file
    local -a repo=(git -C "$root" --no-replace-objects)
    local -x GIT_NO_LAZY_FETCH=1 GIT_ALLOW_PROTOCOL= LC_ALL=C
    mkdir "$sources"
    "${repo[@]}" archive "$rev" -- ':(glob)formal/lean/audit/NativeProof/*.lean' \
        formal/lean/audit/NativeProof/{runtime_arithmetic,runtime_frames,runtime_rvalues,runtime_entry,runtime_refinement,rust_lexical,source_mutations}.py \
        formal/lean/audit/S1/{frame_replay,loan_machine,corevc_mixed}.py \
        formal/lean/audit/S1/nested_loan/borrow_cert_replay.py | tar -xf - -C "$sources"
    "${repo[@]}" ls-tree -rl "$rev" -- crates/makoto-core/src crates/makoto-interp/src \
        crates/kamotsu/src/native_proof/kernel.rs formal/lean/audit/NativeProof/runtime_arithmetic.rs |
        awk '$1=="100644" && $2=="blob" && $5 ~ /\.rs$/ && NF==5 {print $4, $5}' > "$sources/history.list"
    while read -r size file; do
        "${repo[@]}" cat-file blob "$rev:$file" || exit 1
    done < "$sources/history.list" | "$FRAME_REPLAY" "$1" "$sources" "${@:2}"
}
if [[ $mode == --history-inputs ]]; then
    history_inputs history > "$stage/inputs"
    cat "$stage/inputs"
    exit 0
fi
if [[ $mode == --archive ]]; then
    archive=$(cd "$path" && pwd -P)
    kind=$("$FRAME_REPLAY" identify "$archive/report.json" "$pin") || fail "wrong frame audit report"
    case "$kind" in
        historical)
            history_inputs historical "$archive/logs" > "$stage/report.json"
            refusals=25
            modules=43 ;;
        current)
            "$FRAME_REPLAY" current "$root" "$archive/logs" > "$stage/report.json"
            refusals=91
            modules=46 ;;
        *) fail "unexpected source revision" ;;
    esac
    cmp "$stage/report.json" "$archive/report.json"
    echo "Matched five source checks, $modules Lean modules, $refusals extraction refusals and five failed proofs."
    echo "Verified the $kind archive without rerunning Rust or Lean."
    exit 0
fi

mkdir -- "$path"
work=$(cd "$path" && pwd -P)
tree=$work/project
folder=$tree/formal/lean/audit/NativeProof
logs=$work/logs
build_dir=$tree/formal/lean/.lake/build/lib/lean
mkdir -p "$logs" "$build_dir/audit/NativeProof" "$stage/proof"
"$FRAME_REPLAY" capture "$root" "$tree" > "$stage/inputs"
"$FRAME_REPLAY" inputs "$tree" > "$stage/snapshot"
cmp "$stage/inputs" "$stage/snapshot"
"$FRAME_REPLAY" plan "$tree" > "$stage/plan"

# Use one checked reader for every invocation, including mutations.
if [[ -z ${HOST_CALL:-} ]]; then
    build host_call "$folder"
    HOST_CALL=$stage/host_call/target/debug/host_call
fi
export HOST_CALL
export LEAN_NUM_THREADS=1
export LEAN_PATH=$build_dir
for name in arithmetic frames rvalues entry refinement; do
    script=runtime_$name.sh
    bash "$folder/$script" > "$logs/$script.txt" 2>&1 || { cat "$logs/$script.txt" >&2; exit 1; }
    cat "$logs/$script.txt"
done

verify_module() {
    local module=$1 rel=audit/NativeProof/$1
    echo "Checking audit.NativeProof.$module"
    cp "$folder/$module.lean" "$build_dir/$rel.lean"
    (
        cd "$build_dir"
        lean -j1 -s131072 -M6800 -DwarningAsError=true -o "$rel.olean" "$rel.lean" &&
            leanchecker "audit.NativeProof.$module"
    ) > "$stage/proof/$module.txt" 2>&1 || { cat "$stage/proof/$module.txt" >&2; exit 1; }
    cmp "$folder/$module.lean" "$build_dir/$rel.lean"
}
running=0
pids=()
finish_level() {
    local pid failed=0
    if (( running )); then
        for pid in "${pids[@]}"; do
            wait "$pid" || failed=1
        done
    fi
    (( failed == 0 )) || fail "frame proof failed"
    running=0
    pids=()
}
level=
while read -r rank module; do
    if [[ $level != "$rank" || $running -ge $jobs ]]; then finish_level; fi
    level=$rank
    verify_module "$module" &
    pids+=("$!")
    running=$((running+1))
done < "$stage/plan"
finish_level
"$FRAME_REPLAY" proof "$tree" "$stage/proof" > "$logs/proof.json"
{
    bash "$folder/host_call/test.sh" --list &&
        bash "$folder/runtime_refinement.sh" --mutations
} > "$logs/mutations.txt" 2>&1 ||
    { cat "$logs/mutations.txt" >&2; exit 1; }
"$FRAME_REPLAY" inputs "$root" > "$stage/after"
cmp "$stage/inputs" "$stage/after"
"$FRAME_REPLAY" inputs "$tree" > "$stage/snapshot"
cmp "$stage/inputs" "$stage/snapshot"
"$FRAME_REPLAY" current "$tree" "$logs" > "$work/report.json"
"$FRAME_REPLAY" digest "$work/report.json"
kind=$("$FRAME_REPLAY" identify "$work/report.json" "$pin") || fail "changed frame audit report"
[[ $kind == current ]] || fail "wrong frame proof revision"
echo "Matched five source checks, 46 Lean modules, 91 extraction refusals and five failed proofs."
