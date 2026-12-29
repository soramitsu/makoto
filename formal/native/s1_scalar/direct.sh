#!/bin/sh
# Render one observed program only after independently binding the release,
# lifting each statement, checking the calls and matching the pinned kernel.
set -eu
[ "$#" = 5 ] || exit 2
table=$1 mode=$2 tree=$3 job=$4 plan=$5
pkg=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd -- "$pkg/../../.." && pwd -P)
s1=$root/formal/lean/audit/S1
audit=$s1/../NativeProof
render=$s1/render
mkdir "$job/evidence"
: >"$job/empty"
case "$mode" in
    long|short)
        case "$table" in
            minimum|distance) program=calls name=Distance example=$job/empty;;
            loop) program=loop name=Count example=$s1/CoreVCLoopExample.lean;;
            rec) program=rec name=Climb example=$s1/CoreVCRecExample.lean;;
            *) exit 2;;
        esac
        "$S1_SCALAR" stage "$pkg/templates" "$pkg/templates/$table.json" "$tree" "$job" >"$job/tasks";;
    joined)
        case "$table" in
            Count|Guarded|Nested) group=Mixed;;
            Branch|Loop) group=Structured;;
            *) exit 2;;
        esac
        archive=$5
        plan=$job/trace-plan
        folder=$archive/arith.evidence
        for file in "$folder"/* "$folder"/.[!.]* "$folder"/..?*; do
            if [ ! -e "$file" ] && [ ! -L "$file" ]; then continue; fi
            [ -f "$file" ] && [ ! -L "$file" ] || exit 1
            printf '%s\000' "${file##*/}"
        done >"$job/names"
        "$S1_SCALAR" joined-stage "$pkg/templates" "$table" "$archive" "$job" >"$job/tasks";;
    *) exit 2;;
esac
"$RECEIPT_IDENTITY" receipt "$job/manifest" "$job/statements" \
    "$root/formal/lean/Makoto/Prelude.lean" "$job/evidence" >/dev/null
while read -r kind num; do
    case "$kind" in
        source)
            "$SCALAR_SOURCES" --mixed "$job/$num.source" >"$job/$num.terms"
            if [ "$mode" = joined ]; then
                "$S1_RENDER_DRIVER" --direct "$job/$num.request" "$job/empty" >"$job/$num.limits"
            fi;;
        matrix) "$KERNEL_CASES" matrix "$job/$num.matrix" >"$job/$num.call";;
        *) exit 1;;
    esac
done <"$job/tasks"

"$S1_PRODUCTION_DRIVER" templates "$render/templates/direct" 0 >"$job/templates"
if [ "$mode" = joined ]; then
    "$S1_SCALAR" joined-table "$job/templates" "$pkg/templates" "$job" >"$job/summary"
else
    "$S1_PRODUCTION_DRIVER" templates "$render/templates/corevc" 0 >"$job/core-templates"
    "$S1_PRODUCTION_DRIVER" core-request witness "$program" "$render/fixtures/corevc.json" "$name" \
        "$tree/inventory.json" "$job/core-templates" 1 >"$job/witness"
    "$S1_PRODUCTION_DRIVER" tree "$tree/core.json" >"$job/tree"
    "$S1_RENDER_DRIVER" --core "$job/witness" "$tree/core.json" "$job/tree" >"$job/observed"
    "$S1_SCALAR" direct-witness "$table" "$job/observed" >"$tree/CoreVCNativeObserved.lean"
    "$S1_SCALAR" direct-table "$job/templates" "$program" "$job" >"$job/summary"
fi
"$KERNEL_MODEL" pinned "$job/frame" "$root/crates/kamotsu/src/native_proof/kernel.rs" \
    "$audit/scalar_sources/receipts/Header.lean.in" "$job" >"$job/kernel-log"
"$S1_SCALAR" direct-kernel "$job/templates" "$job" >"$job/kernel-request"
"$S1_RENDER_DRIVER" --direct "$job/kernel-request" "$job/Matched.lean" >"$tree/CoreVCNativeKernel.lean"
while read -r i _id key; do
    path=$tree/CoreVCNativeGoal$i.lean
    "$S1_RENDER_DRIVER" --direct "$job/$i.unit" "$job/evidence/$key" >"$path"
    if [ "$mode" != long ]; then
        "$S1_RENDER_DRIVER" --direct "$job/$i.split" "$path" >"$job/$i.parts"
        "$S1_SCALAR" direct-split "$job/$i.parts" "$tree" "$i" >"$path"
    fi
    if [ "$mode" = joined ]; then
        cp "$archive/trace$i.json" "$tree/"
        cp "$job/$i.step" "$tree/CoreVC${group}Step$i.lean"
    fi
done <"$plan"
if [ "$mode" != joined ]; then
    cat "$job/kernel-log"
    "$S1_RENDER_DRIVER" --direct "$job/complete" "$example" >"$tree/CoreVCNativeExample.lean"
fi
cat "$job/summary"
