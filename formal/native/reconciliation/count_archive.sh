#!/usr/bin/env bash
# Replay the retained count-first qualification. Run only trusted local
# readers. Archived code, tools and Lean imports are data throughout.
set -euo pipefail
# shellcheck source=count_sources.sh
source "$(dirname "$0")/count_sources.sh"
usage() { echo 'usage: count_archive.sh --archive DIR [--controls]'; }
bad() { usage >&2; exit 2; }
archive='' controls=0
while (( $# )); do
    case $1 in
        -h|--help) usage; exit ;;
        --archive) [[ $# -ge 2 ]] || bad; archive=$2; shift ;;
        --archive=*) archive=${1#*=} ;;
        --controls) controls=1 ;;
        *) bad ;;
    esac
    shift
done
[[ $archive && $archive != --* ]] || bad
[[ $archive == /* ]] || archive=$PWD/$archive
count_init
bench=$here/../../../crates/makoto-cgen/benchmarks/reconciliation
run=$archive/count-run
if (( ! controls )); then
    if [[ -e $archive/SHA256SUMS ]]; then
        stack=${STACK_CHECKS:-$(build_reader stack_checks)}
        "$stack" archive-identity "$archive" >"$work/identity"
        study identity
    fi
    study releases
fi

if (( controls )); then count_inputs --controls; else count_inputs; fi
mutations=${ARCHIVE_MUTATIONS:-$(build_reader archive_mutations)}
private_copy "$run/package" "$work/current"
package=$work/current
project >"$work/projection"
if (( ! controls )); then
    prior=$(MACHO_IMAGE=$image BATCH_ADAPTER=$adapter CLOSURE_CHECKS=$checks MAKOTO_LLVM_BATCH=$llvm \
        GOAL_TRANSITIONS=$transitions bash "$here/selector_retained.sh" grouped "$archive")
    [[ $prior == 54 ]] || { echo "expected 54 modules of the grouped selector, found $prior" >&2; exit 1; }
    "$adapter" project "$start" "$target" "$work/bridge" >"$work/adapter"
    study replay
    n=$("$mutations" source-count "$archive" "$catalog")
    echo "$n source edits rejected in the changed function"
fi

study targets >"$work/names"
listing=$work/count-llvm.txt
decode "$listing" "$work/body" >"$work/decoded"
if (( ! controls )); then count_generate "$archive"; fi
"$mutations" listing "$work/body" "$listing" >"$work/listing-edits"
study words >"$work/word-plan"
while IFS=$'\t' read -r key part label reason; do
    if [[ $part == word ]]; then
        reject "$label" "$reason" decode "$listing" "$work/$key"
    else
        decode "$work/$key" "$work/body" >"$work/changed"
        if cmp -s "$work/decoded" "$work/changed"; then echo "unchanged $reason" >&2; exit 1; fi
        printf '%s\n' "$label" >>"$work/rejected"
    fi
done <"$work/word-plan"

projection_controls count

# Rebind each changed CSV to its manifest, then exercise the existing
# benchmark readers. These two drivers accept only archived observations.
private_copy "$archive/paired" "$work/pair"
first=$work/pair/count-first
other=$work/pair/grouped-first
pair() { "$python" -OB "$bench/count_pair.py" "$archive" --replay "$work/pair"; }
pair >"$work/paired"
mv "$other/manifest.json" "$work/manifest"
mv "$other/trials.csv" "$work/trials"
cp "$first/trials.csv" "$other/trials.csv"
"$mutations" ordered "$work/manifest" "$other/trials.csv" trials.csv >"$other/manifest.json"
reject 'duplicate timings' 'repeated trial stream' pair
mv "$work/manifest" "$other/manifest.json"
mv "$work/trials" "$other/trials.csv"
cp "$first/kernel.o" "$first/grouped.o"
reject 'wrong object' 'different compiled objects' pair

private_copy "$archive/seeds" "$work/ledger"
seeds() { "$python" -OB "$bench/seed_checks.py" "$run" --count --replay "$work/ledger"; }
seeds >"$work/seeds"
mv "$work/ledger/snapshots.csv" "$work/snapshots"
mv "$work/ledger/manifest.json" "$work/manifest"
"$mutations" holdout "$work/snapshots" >"$work/ledger/snapshots.csv"
"$mutations" ordered "$work/manifest" "$work/ledger/snapshots.csv" snapshots.csv >"$work/ledger/manifest.json"
reject holdout 'changed holdout snapshots' seeds

while IFS= read -r name; do
    "$adapter" axioms "$work/$name.targets" "$work/$name.log" >"$work/$name.checked"
    "$mutations" axiom "$work/$name.log" >"$work/changed"
    reject "$name dependencies" 'unexpected dependencies' "$adapter" axioms "$work/$name.targets" "$work/changed"
done <"$work/names"
if (( controls )); then study controls; exit; fi
study proofs
study controls >"$work/inputs"
projection=${COUNT_PROJECTION:-$(build_reader count_projection)}
"$projection" transcript >"$work/transcript"
"$python" -OB "$bench/room_linux.py" --archive "$archive" --count >"$work/linux"
"$python" -OB "$bench/room_linux_tests.py" --archive "$archive" >"$work/linux-controls"
study results
for group in primary repeat; do
    dir=$archive
    if [[ $group == repeat ]]; then dir=$archive/recheck; fi
    "$python" -OB "$bench/count_runs.py" "$run" --replay "$dir" >"$work/$group"
    "$python" -OB "$bench/count_runs.py" "$run" --replay "$dir" --markdown >"$work/$group.md"
done
study timing
