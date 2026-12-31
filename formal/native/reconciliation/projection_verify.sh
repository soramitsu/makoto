#!/usr/bin/env bash
# Extend a fresh local stack rebuild. Only data and expected inventories
# are read from the preceding archive. All Lean imports come from output.
set -euo pipefail
source "$(dirname "$0")/reservation_host.sh"
source "$(dirname "$0")/proof_extension.sh"

usage() {
    echo 'usage: bash projection_verify.sh --archive PREVIOUS --output NEW --lean-bin DIR'
    echo '       [--stage capture|seed|projection|boundary|refill|push|bridge|lifetime]'
    echo '       [--image FILE] [--jobs 1..16] [--objdump FILE]'
}
bad() { usage >&2; exit 2; }
fail() { echo "$1" >&2; exit 1; }
stage=projection archive='' output='' image='' lean_bin='' jobs=2 objdump='' emit=0
while (( $# )); do
    case $1 in
        -h|--help) usage; exit ;;
        --emit) emit=1; shift; continue ;;
        --*=*) set -- "${1%%=*}" "${1#*=}" "${@:2}" ;;
    esac
    [[ $# -ge 2 && $2 && $2 != --* ]] || bad
    case $1 in
        --stage) stage=$2 ;;
        --archive) archive=$2 ;;
        --output) output=$2 ;;
        --lean-bin) lean_bin=$2 ;;
        --jobs) jobs=$2 ;;
        --image) image=$2 ;;
        --objdump) objdump=$2 ;;
        *) bad ;;
    esac
    shift 2
done
[[ $archive && $output && ( $jobs == [1-9] || $jobs == 1[0-6] ) ]] || bad
case $stage in
    capture|seed|projection) ;;
    boundary|refill|push|bridge|lifetime) [[ $image ]] || bad ;;
    *) bad ;;
esac
if (( emit )); then
    [[ ! $lean_bin && ! $objdump ]] || bad
else
    [[ $lean_bin ]] || bad
    lean_bin=$(cd "$lean_bin" && pwd -P)
fi
[[ ! -e $output && ! -L $output ]] || fail 'choose a fresh proof directory'
archive=$(cd "$archive" && pwd -P)
reservation_init
proof_init

# Keep the measured-image readers and the linked-image decoders independent.
# The Makoto projector supplies the template fields and local module text.
generate() {
    local at=$1 prior=$2 dest=$3 run=caller/arm/validation/delta-run
    case $at in
        capture) bash "$here/capture_code.sh" --run "$prior/$run" ;;
        seed) bash "$here/seed_image.sh" --run "$prior/stack/$run" ;;
        projection) printf null ;;
        boundary) bash "$here/boundary_image.sh" --image "$image" --run "$prior/seeded/capture/stack/$run" ;;
        refill|push|bridge|lifetime) bash "$here/${at}_image.sh" --image "$image" ;;
        *) bad ;;
    esac >"$work/observed"
    "$PROOF_SERIES" project "$at" "$plan" "$here" "$work/observed" "$dest/machine" >"$dest/sources"
}

# Archive readers can request a single regenerated graph without importing
# any retained object, running Lean or trusting a previously emitted source.
if (( emit )); then
    mkdir "$output"
    generate "$stage" "$archive" "$output"
    exit
fi

"$PROOF_SERIES" route "$stage" "$plan" >"$work/route"
read -r first stack <"$work/route"
[[ $first == capture ]] || fail 'missing capture predecessor'
STACK_CHECKS=${STACK_CHECKS:-$(build_reader stack_checks)}
S1_PACKAGE=${S1_PACKAGE:-$(build_reader s1_package)}
MAKOTO_DELTA_ROWS=${MAKOTO_DELTA_ROWS:-$(build_reader delta_rows)}
export STACK_CHECKS S1_PACKAGE MAKOTO_DELTA_ROWS PROOF_SERIES
set -- --archive "$archive/$stack/caller" --output "$output" --lean-bin "$lean_bin" --jobs "$jobs"
if [[ $objdump ]]; then set -- "$@" --objdump "$objdump"; fi
bash "$here/stack_verify.sh" "$@" >&2
output=$(cd "$output" && pwd -P)
MAKOTO_IMAGE_READER=${MAKOTO_IMAGE_READER:-$(build_reader image)}
MEASURED_CODE=${MEASURED_CODE:-$(build_reader measured_code)}
export MAKOTO_IMAGE_READER MEASURED_CODE
if [[ $image ]]; then
    BOUNDARY_BINDINGS=${BOUNDARY_BINDINGS:-$(build_reader boundary_bindings)}
    export BOUNDARY_BINDINGS
fi
while read -r at relative; do
    previous=$archive/$relative/proof
    dir=$work/$at
    mkdir "$dir"
    "$PROOF_SERIES" inventory "$at" "$output" >"$dir/rebuilt"
    "$PROOF_SERIES" inventory "$at" "$previous" >"$dir/expected"
    cmp -s "$dir/rebuilt" "$dir/expected" || fail 'different prior rebuild'
    generate "$at" "$archive/$relative" "$dir" </dev/null
    proof_compile "$at" "$output" "$dir/sources" "$dir/layers"
    "$PROOF_SERIES" inspect "$at" "$plan" "$previous" "$output" "$dir/sources" "$dir/machine" >"$dir/report"
    "$MAKOTO_DELTA_ROWS" delta-report "$dir/report" >"$dir/pretty"
    (set -C; cat "$dir/pretty" >"$output/$at-report.json")
done <"$work/route"
"$STACK_CHECKS" proof-summary "$work/$stage/report"
