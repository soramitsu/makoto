#!/bin/sh
# Run the production interpreter and changed validators on the programs of one
# family. The obligations for calls take part only in the three loan families.
#   call_generation.sh FAMILY TREE SCHEDULE RAW_RUNS DRIVER WORK
# TREE is the checkout whose toolchain and generators take part. SCHEDULE has
# FAMILY.runs with the controls and changes.json with the edits of the
# validator. The compiler is makoto-seed in MAKOTO_TOOLS or in the target
# directory of TREE.
set -eu
family=$1 tree=$2 assets=$3 bin=$4 driver=$5 work=$6
case "$family" in
    values) batches=100 suffix=;;
    loans) batches=60 suffix=-duty;;
    slices) batches=100 suffix=-duty;;
    vectors) batches=80 suffix=-duty;;
    *) exit 1;;
esac
build=$tree/formal/native/raw_runs/generate/build.sh
compiler=${MAKOTO_TOOLS:-$tree/target/toolchain}/makoto-seed
mkdir "$work/changed" "$work/scratch" "$work/programs" "$work/generated"
programs=$work/programs
sh "$build" "$compiler" "$programs/calls" calls
"$programs/calls" "$work/generated" "$family" "$batches"
if [ -n "$suffix" ]; then
    sh "$build" "$compiler" "$programs/duty" duty
    "$programs/duty" "$work/generated"
fi
while read -r mode label cases; do
    output=$work/scratch/$label
    selected=$work/changed/$label
    mkdir "$selected"
    case "$mode" in
        validator)
            # The text of a control occurs once in one of the two modules.
            mkdir "$programs/$label" "$output"
            changed=
            for module in val_body val_flow; do
                if "$driver" validator "$family" "$assets/changes.json" "$label" "$tree/toolchain/validate/$module.mkt" \
                        >"$programs/$label/$module.mkt" 2>/dev/null; then
                    changed="$changed $module"
                fi
            done
            case "$changed" in
                " val_body"|" val_flow") module=${changed# };;
                *) echo "The control $label has no single place in the validator" >&2; exit 1;;
            esac
            sh "$build" "$compiler" "$programs/$label/calls" calls "$module=$programs/$label/$module" </dev/null
            "$programs/$label/calls" "$output" "$family" 0 </dev/null
            "$bin" "$output" select-cases "$work/generated" "$selected" "$cases"
            echo "Ran changed validator $label";;
        record)
            name=case_$cases.accepted
            "$bin" "$work/generated" "pack$suffix" "$name" >"$output.before"
            "$driver" record "$family" "$assets/plans.json" "$label" "$output.before" >"$output.after"
            "$bin" "$selected" "unpack$suffix" "$name" "$output.after";;
        *) exit 1;;
    esac
done <"$assets/$family.runs"
