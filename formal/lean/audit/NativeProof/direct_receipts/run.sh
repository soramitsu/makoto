#!/usr/bin/env bash
# Ask the independent statement printer to regenerate every declaration
# in source order before passing the selected graphs to the proof writer.
set -euo pipefail
data=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
here=$(CDPATH='' cd "$data/.." && pwd -P)
formal=$(CDPATH='' cd "$here/../.." && pwd -P)
root=$(CDPATH='' cd "$formal/../.." && pwd -P)
mode=branch
case ${1:-} in closure|transfer|rows) mode=$1; shift ;; esac
usage() {
    case $mode in
        branch) echo 'usage: direct_branch_receipt.sh --package PATH --archive FILE --artifact FILE --verifier FILE --harness FILE --runner FILE [--lean-path DIR] [--lean-bin DIR] [--save-proof FILE]' ;;
        closure) echo 'usage: direct_closure.sh [--controls] [--package PATH --archive FILE] [--harness FILE] [--runner FILE] [--lean-path DIR] [--lean-bin DIR] [--inventory FILE] [--prove-widths [--width-cache DIR]]' ;;
        transfer) echo 'usage: direct_closure_base.sh --package PATH --from-archive FILE --to-archive FILE --harness FILE [--lean-path DIR] [--lean-bin DIR] [--save-prefix-proof FILE]' ;;
        rows) echo 'usage: direct_row_receipts.sh --package PATH --archive FILE --harness FILE [--shape pair|sum] [--lean-path DIR] [--lean-bin DIR] [--inventory FILE]' ;;
    esac
}
invalid() { usage >&2; exit 2; }
package=
archive=
target=
artifact=
verifier=
harness=
runner=
bin=
modules=$formal/.lake/build/lib/lean
save=
inventory=
controls=no
proofs=quick
cache=
shape=pair
while (( $# )); do
    case $1 in
        -h|--help) usage; exit 0 ;;
        --controls) [[ $mode == closure ]] || invalid; controls=yes; shift; continue ;;
        --prove-widths) [[ $mode == closure ]] || invalid; proofs=widths; shift; continue ;;
        --*=*) key=${1%%=*}; value=${1#*=} ;;
        --*) (( $# >= 2 )) || invalid; key=$1; shift; value=$1 ;;
        *) invalid ;;
    esac
    [[ -n $value && $value != --* ]] || invalid
    if [[ $key == --shape ]]; then
        [[ $mode == rows && ( $value == pair || $value == sum ) ]] || invalid
        shape=$value
        shift
        continue
    fi
    case $value in /*) ;; *) value=$PWD/$value ;; esac
    case $key in
        --package) package=$value ;;
        --archive) [[ $mode != transfer ]] || invalid; archive=$value ;;
        --from-archive) [[ $mode == transfer ]] || invalid; archive=$value ;;
        --to-archive) [[ $mode == transfer ]] || invalid; target=$value ;;
        --artifact) [[ $mode == branch ]] || invalid; artifact=$value ;;
        --verifier) [[ $mode == branch ]] || invalid; verifier=$value ;;
        --harness) harness=$value ;;
        --runner) [[ $mode == branch || $mode == closure ]] || invalid; runner=$value ;;
        --lean-bin) bin=$value ;;
        --lean-path) modules=$value ;;
        --save-proof) [[ $mode == branch ]] || invalid; save=$value ;;
        --save-prefix-proof) [[ $mode == transfer ]] || invalid; save=$value ;;
        --inventory) [[ $mode == closure || $mode == rows ]] || invalid; inventory=$value ;;
        --width-cache) [[ $mode == closure ]] || invalid; cache=$value ;;
        *) invalid ;;
    esac
    shift
done
[[ -z $cache || $proofs == widths ]] || invalid
if [[ $mode == branch ]]; then
    [[ -f $artifact && -x $verifier && -x $harness && -x $runner ]] || invalid
elif [[ $mode == transfer ]]; then
    [[ -f $target && -x $harness ]] || invalid
elif [[ $mode == rows ]]; then
    [[ -x $harness ]] || invalid
fi
if [[ -n $package || -n $archive || $controls != yes ]]; then
    [[ -d $package && -f $archive ]] || invalid
fi
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-direct.XXXXXXXX")
work=$(CDPATH='' cd "$work" && pwd -P)
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
build() {
    mkdir "$work/$1"
    cp -R "$here/$1"/{Kamotsu.toml,src} "$work/$1/"
    "${KAMOTSU:-kamotsu}" --package "$work/$1" build >&2
}
if [[ -z ${DIRECT_RECEIPTS:-} ]]; then
    build direct_receipts
    DIRECT_RECEIPTS=$work/direct_receipts/target/debug/direct_receipts
fi
if [[ $controls == yes ]]; then
    "$DIRECT_RECEIPTS" ports "$data/fixture/closure/graphs.json" > "$work/selected.jsonl"
    cmp "$data/fixture/closure/selected.jsonl" "$work/selected.jsonl"
    echo 'Checked modus ponens, its false converse, direct closure selection, the false conjunction converse and distinct graph atoms.'
    if [[ -z $package ]]; then exit 0; fi
fi
archive=$(realpath "$archive")
stem=$archive
case ${archive##*/} in *.*) stem=${archive%.*} ;; esac
modules=$(CDPATH='' cd "$modules" && pwd -P)
package=$(CDPATH='' cd "$package" && pwd -P)
if [[ -z $bin ]]; then
    lean=$(cd "$formal" && lake env which lean)
    bin=${lean%/*}
fi
cp "$archive" "$work/release.ofuda"
if [[ $mode == branch ]]; then
    rehearsal=
    help_text=$("$verifier" --help 2>&1)
    if [[ $help_text =~ (^|[[:space:]])--unreviewed([[:space:]]|$) ]]; then rehearsal=--unreviewed; fi
    (cd "$work" && "$verifier" --package "$package" verify ${rehearsal:+"$rehearsal"} "$archive" "$artifact")
fi
if [[ -z ${RECEIPT_IDENTITY:-} ]]; then
    build receipt_identity
    RECEIPT_IDENTITY=$work/receipt_identity/target/debug/receipt_identity
fi
if [[ ( $mode == closure || $mode == branch ) && -z ${KERNEL_MODEL:-} ]]; then
    build kernel_model
    KERNEL_MODEL=$work/kernel_model/target/debug/kernel_model
fi
observe() (
    cd "$root"
    export MAKOTO_AUDIT_PACKAGE=$package MAKOTO_AUDIT_ARCHIVE=${3:-$archive} MAKOTO_AUDIT_TRACE=$work/$2
    unset MAKOTO_AUDIT_GOAL MAKOTO_AUDIT_GOALS MAKOTO_AUDIT_SELECTOR
    if [[ -n $harness ]]; then
        "$harness" --exact "native_proof::audit::$1" --ignored
    else
        cargo test --locked --offline -p kamotsu --lib "native_proof::audit::$1" -- --exact --ignored
    fi
    [[ -s $work/$2 ]]
)
verify_module() (
    cd "$work"
    local name=$1
    shift
    "$bin/lean" -DwarningAsError=true "$@" -o "$name.olean" "$name.lean" </dev/null
    "$bin/leanchecker" "$name" </dev/null
)
observe export_statement_syntax syntax
observe export_direct_receipts graphs
cmp "$archive" "$work/release.ofuda"
export LEAN_PATH="$work:$modules:$formal/.lake/build/lib/lean"
cp "$here/StatementRun.lean.in" "$work/Print.lean"
"$RECEIPT_IDENTITY" inputs inventory "$work/syntax" > "$work/input.jsonl"
(cd "$work" && "$bin/lean" -DwarningAsError=true --run Print.lean input.jsonl) > "$work/printed.jsonl"
"$RECEIPT_IDENTITY" compare audit "$work/syntax" "$work/printed.jsonl" "$work/release.ofuda" \
    "$formal/Makoto/Prelude.lean" "$stem.evidence"
if [[ $mode == transfer ]]; then
    target=$(realpath "$target")
    name=$target
    case ${target##*/} in *.*) name=${target%.*} ;; esac
    cp "$target" "$work/next.ofuda"
    "$RECEIPT_IDENTITY" compare audit "$work/syntax" "$work/printed.jsonl" "$work/next.ofuda" \
        "$formal/Makoto/Prelude.lean" "$name.evidence" > "$work/second.report"
    observe export_direct_receipts second "$target"
    cmp "$target" "$work/next.ofuda"
    "$DIRECT_RECEIPTS" transfer "$work/release.ofuda" "$stem.evidence" "$work/next.ofuda" "$name.evidence" \
        "$work/graphs" "$work/second" "$data/SignedBase.lean.in" "$work" > "$work/report"
    verify_module SignedBase
    if [[ -n $save ]]; then
        [[ ! -d $save ]] || invalid
        cp "$work/SignedBase.lean" "$save"
    fi
    cat "$work/report"
    exit 0
fi
inputs=("$work/release.ofuda" "$stem.evidence" "$work/syntax" "$work/graphs")
if [[ $mode == rows ]]; then
    "$DIRECT_RECEIPTS" "$shape" "${inputs[@]}" "$work" "$data" > "$work/report"
    verify_module SignedDefs -Dlinter.unusedVariables=false
else
    if [[ -n $runner ]]; then
        "$runner" --core > "$work/core.raw"
    else
        (cd "$root" && cargo run --locked --offline -p kamotsu --example native_kernel_audit -- --core) > "$work/core.raw"
    fi
    "$KERNEL_MODEL" pinned "$work/core.raw" "$root/crates/kamotsu/src/native_proof/kernel.rs" \
        "$here/kernel_model/Header.lean.in" "$work"
    if [[ $mode == branch ]]; then
        "$DIRECT_RECEIPTS" branch "${inputs[@]}" "$work/kernel" "$data/Branch.lean.in" "$work" > "$work/report"
        verify_module Matched
        verify_module SignedDefs -Dlinter.unusedVariables=false
        verify_module SignedBranch
        if [[ -n $save ]]; then
            [[ ! -d $save ]] || invalid
            cp "$work/SignedBranch.lean" "$save"
        fi
        cat "$work/report"
        exit 0
    fi
    "$DIRECT_RECEIPTS" plan "${inputs[@]}" "$work"
    (cd "$work" && "$bin/lean" -DwarningAsError=true --run Print.lean edits.jsonl) > "$work/changes.jsonl"
    "$DIRECT_RECEIPTS" edits "$work/syntax" "$work/positions.json" "$work/changes.jsonl" "$work"
    for file in first-edit selected-edits; do
        "$RECEIPT_IDENTITY" derive "$work/release.ofuda" "$formal/Makoto/Prelude.lean" "$work/$file.json" > "$work/$file.derived"
    done
    "$DIRECT_RECEIPTS" "$proofs" "${inputs[@]}" "$work" "$data" > "$work/report"
    verify_module Matched
    verify_module SignedDefs -Dlinter.unusedVariables=false
    verify_module ClosureKernel
fi

# Check at most two modules at once. Wait for both checks even if one
# fails, and never publish the inventory on a failed verification.
job() {
    if [[ $1 == rows ]]; then
        if [[ $shape == pair ]]; then verify_module "PairBatch$2"; else verify_module "WeightedBatch$2"; fi
    elif [[ $1 == width ]]; then
        if [[ -n $cache && -f $cache/ClosureWidth$2.olean ]]; then
            (cd "$work" && "$bin/leanchecker" "ClosureWidth$2" </dev/null)
        else
            verify_module "ClosureWidth$2"
        fi
    else
        verify_module "ClosureBatch$2"
        echo "Checked signed fallback receipts $(( $2+1 ))–$3 of $4."
    fi
}
run_queue() {
    local active= child last total code=0
    while read -r child last total; do
        job "$1" "$child" "$last" "$total" &
        if [[ -z $active ]]; then active=$!; else
            local second=$!
            wait "$active" || code=1
            wait "$second" || code=1
            active=
            (( code == 0 )) || return 1
        fi
    done
    if [[ -n $active ]]; then wait "$active"; fi
}
if [[ $proofs == widths ]]; then
    if [[ -n $cache ]]; then
        cache=$(CDPATH='' cd "$cache" && pwd -P)
        export LEAN_PATH="$LEAN_PATH:$cache"
    fi
    run_queue width < "$work/widths.list"
    count=$(wc -l < "$work/widths.list")
    echo "Kernel-checked the audited Core invocation at all $(( count )) projected widths."
fi
if [[ $mode == rows ]]; then
    run_queue rows < "$work/batches.list"
else
    run_queue batch < "$work/batches.list"
    if [[ -s $work/batches.list ]]; then verify_module ClosureRefusals; fi
fi
if [[ -n $inventory ]]; then
    [[ ! -d $inventory ]] || invalid
    temporary=$(mktemp "$inventory.XXXXXXXX")
    cp "$work/inventory.json" "$temporary"
    mv "$temporary" "$inventory"
fi
cat "$work/report"
