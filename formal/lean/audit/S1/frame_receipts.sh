#!/usr/bin/env bash
# Compare the actual direct verifier inputs of production with the independent
# package replay. Every trace is untrusted input to the Lean program.
set -euo pipefail
set -f
s1=$(cd "$(dirname "$0")" && pwd -P)
root=$(cd "$s1/../../../.." && pwd -P)
here=$root/formal/lean/audit/NativeProof
pkg=$root/formal/native/s1_package
usage() {
    echo "usage: $0 --work NEW --release entry|structured PACKAGE CORE OFUDA"
    echo "          [--checked FRAME_OBJECTS] [--observer PROOF_OBSERVE] [--runner AUDIT_EXE]"
    echo "Use --checked with a trusted frame_raw.sh --scalar lean tree for faster replay."
}
fail() { echo "$*" >&2; exit 2; }
work='' checked='' route='' observer='' runner=''
while (( $# )); do
    case "$1" in -h|--help) usage; exit 0 ;; esac
    if [[ $1 == --release ]]; then
        [[ $# -ge 5 && ( $2 == entry || $2 == structured ) ]] || fail "invalid --release arguments"
        route=$2 package=$3 core=$4 ofuda=$5
        [[ $ofuda == *.ofuda ]] || fail "expected an .ofuda file"
        evidence=${ofuda%.ofuda}.evidence
        [[ -f $core && -f $ofuda && -d $evidence ]] || fail "missing package input"
        package=$(cd "$package" && pwd -P)
        shift 5
        continue
    fi
    [[ $# -gt 1 && -n $2 ]] || fail "missing value for $1"
    case "$1" in
        --work) work=$2 ;;
        --checked) checked=$(cd "$2" && pwd -P) ;;
        --observer) observer=$2 ;;
        --runner) runner=$2 ;;
        *) fail "unexpected option $1" ;;
    esac
    shift 2
done
[[ $work && $route ]] || fail "--work and --release are required"
mkdir -- "$work"
work=$(cd "$work" && pwd -P)
tree=$work/lean logs=$work/logs
mkdir "$tree" "$logs"
job=$(mktemp -d "${TMPDIR:-/tmp}/frame-receipts.XXXXXXXX")
job=$(cd "$job" && pwd -P)
trap 'rm -r "$job"' EXIT
trap 'exit 1' INT TERM HUP
if [[ -z ${S1_PACKAGE:-} ]]; then S1_PACKAGE=$(sh "$s1/service_build.sh" s1_package "$job"); fi
source "$here/core_decoder/build.sh"
if [[ -z ${KERNEL_MODEL:-} ]]; then
    build_kernel_tool kernel_model
    KERNEL_MODEL=$work/kernel_model/target/debug/kernel_model
fi
select_runner
if [[ -z $observer ]]; then
    observer=$work/proof-observe
    MAKOTO_SEED=${MAKOTO_SEED:-$root/target/toolchain/makoto-seed} \
        sh "$root/toolchain/nativeproof/observe/build.sh" "$observer" >&2
fi
# The front end that emits the Core of the package, beside the release tool.
if [[ -z ${MAKOTOC:-} ]]; then
    MAKOTOC=$(dirname "$(command -v "${KAMOTSU:-kamotsu}")")/makotoc
fi
[[ -x $MAKOTOC ]] || fail "missing makotoc, set MAKOTOC"
export MAKOTOC
if [[ -z $checked ]]; then
    S1_PACKAGE="$S1_PACKAGE" KERNEL_MODEL="$KERNEL_MODEL" bash "$s1/frame_raw.sh" \
        --work "$work/frame" --scalar --runner "$runner"
    checked=$work/frame/lean
fi
collect() {
    local dest=$1
    mkdir "$dest"
    cp "$s1/frame_receipts.lean.inc" "$dest/check.lean"
    cp "$s1/frame_receipt_reader.lean.inc" "$dest/read.lean"
    cp "$s1/frame_receipt_execution.lean.inc" "$dest/FrameReceiptExecution.lean"
    cp "$s1/frame_receipt_events.lean.inc" "$dest/FrameReceiptEvents.lean"
    cp "$s1/frame_raw_release.lean.inc" "$dest/FrameRawRelease.lean"
    cp "$s1/frame_raw_header.lean.inc" "$dest/header"
    cp "$root/toolchain/nativeproof/np_audited.mkt" "$dest/np_audited.mkt"
    "$runner" --core > "$dest/frame"
    "$KERNEL_MODEL" pinned "$dest/frame" "$dest/np_audited.mkt" "$dest/header" "$dest"
    cat "$dest/Matched.lean" "$s1/frame_raw_kernel.lean.inc" > "$dest/FrameRawPinned.lean"
    cp "$root/formal/lean/Makoto/Prelude.lean" "$dest/prelude"
    cp "$core" "$dest/core"
    cp "$ofuda" "$dest/ofuda"
    cp -R "$evidence/." "$dest/evidence"
}
input=$logs/inputs
collect "$input"
printf '%s\n' FrameReceiptCoverage FrameRawEventWords > "$logs/roots"
"$S1_PACKAGE" layers "$logs/roots" "$s1" "$tree" > "$logs/all"
cp "$input/check.lean" "$logs/check.lean"
cp "$input/FrameRawPinned.lean" "$input/FrameRawRelease.lean" "$input/FrameReceiptExecution.lean" "$input/FrameReceiptEvents.lean" "$tree/"
: > "$logs/layers"
: > "$logs/parents"
while IFS= read -r level; do
    for module in $level; do
        if [[ $module == FrameReceipt* ]]; then
            echo "$module" >> "$logs/layers"
        else
            echo "$module" >> "$logs/parents"
        fi
    done
done < "$logs/all"
printf '%s\n' FrameRawPinned FrameRawRelease >> "$logs/parents"
printf '%s\n' FrameReceiptExecution FrameReceiptEvents >> "$logs/layers"
bash "$pkg/reuse.sh" "$tree" "$logs/parents" "$checked"
echo "Trusting $(wc -l < "$logs/parents") checked prerequisites with matching sources."
sh "$pkg/replay.sh" "$tree" "$logs" 1
cat "$logs/audit"

mkdir "$logs/observations"
jq -er '
  if (.obligations | type == "array" and length > 0) then .obligations[]
  else error("no obligations") end |
  if (.id | type == "string" and length > 0 and all(explode[]; . != 0 and . != 10 and . != 13))
      and (.evidence | type == "string" and test("^sha256:[0-9a-f]{64}$"))
  then .id, .evidence else error("invalid obligation") end
' "$input/ofuda" > "$logs/index"
count=0
while IFS= read -r id; do
    IFS= read -r digest
    file=$input/evidence/${digest#sha256:}
    [[ -f $file ]] || fail "missing evidence for $id"
    output=$logs/observations/$count.json
    PROOF_OBSERVE=$observer sh "$root/toolchain/nativeproof/observe/observe.sh" replay --output "$output" \
      --package "$package" --goal "$id" --evidence "$file" --archive "$input/ofuda" \
      </dev/null >> "$logs/observer.log" 2>&1 ||
      { tail -n 24 "$logs/observer.log" >&2; fail "the replay refused $id"; }
    [[ -s $output ]] || fail "missing trace for $id"
    count=$((count + 1))
done < "$logs/index"
(( count > 0 )) || fail "no traces"
echo "The replay exported $count direct receipts."
LEAN_PATH="$tree" lean -j1 -s131072 -M6800 -DwarningAsError=true --run "$input/read.lean" \
    "$route" "$input" "$logs/observations" "$count" "$input/frame" > "$logs/pairs"
awk 'NR % 2' "$logs/pairs" > "$logs/requests"
awk '!(NR % 2)' "$logs/pairs" > "$logs/expected"
calls=$(wc -l < "$logs/requests")
[[ $calls -gt 0 && $(wc -l < "$logs/expected") -eq $calls ]] || exit 1
"$runner" < "$logs/requests" > "$logs/observed"
cmp "$logs/expected" "$logs/observed"

collect "$job/inputs"
diff -r "$input" "$job/inputs"
mkdir "$job/after"
"$S1_PACKAGE" layers "$logs/roots" "$s1" "$job/after" > "$logs/after"
cmp "$logs/all" "$logs/after"
while IFS= read -r level; do
    for module in $level; do
        file=${module//.//}.lean
        cmp "$tree/$file" "$job/after/$file"
    done
done < "$logs/all"
echo "Matched $count receipts and $calls ordered calls, including arguments, verdicts and statement counts."
