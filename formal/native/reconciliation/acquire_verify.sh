#!/usr/bin/env bash
# Use a trusted local lifetime rebuild for imports. The archive supplies
# only expected hashes. Neither retained object code nor a relink is run.
set -euo pipefail
source "$(dirname "$0")/reservation_host.sh"
source "$(dirname "$0")/proof_extension.sh"
usage() {
    echo 'usage: bash acquire_verify.sh --lifetime DIR --observed DIR'
    echo '       (--tests | --check DIR | --base DIR --output NEW --lean-bin DIR [--jobs 1..16])'
}
bad() { usage >&2; exit 2; }
fail() { echo "$1" >&2; exit 1; }
lifetime='' observed='' base='' output='' lean_bin='' checked='' jobs=3 tests=0
while (( $# )); do
    case $1 in
        -h|--help) usage; exit ;;
        --tests) tests=1; shift; continue ;;
        --*=*) set -- "${1%%=*}" "${1#*=}" "${@:2}" ;;
    esac
    [[ $# -ge 2 && $2 && $2 != --* ]] || bad
    case $1 in
        --lifetime) lifetime=$2 ;;
        --observed) observed=$2 ;;
        --base) base=$2 ;;
        --output) output=$2 ;;
        --lean-bin) lean_bin=$2 ;;
        --jobs) jobs=$2 ;;
        --check) checked=$2 ;;
        *) bad ;;
    esac
    shift 2
done
[[ $lifetime && $observed && ( $jobs == [1-9] || $jobs == 1[0-6] ) ]] || bad
if (( tests )); then
    [[ ! $base && ! $output && ! $lean_bin && ! $checked ]] || bad
elif [[ $checked ]]; then
    [[ ! $base && ! $output && ! $lean_bin ]] || bad
else
    [[ $base && $output && $lean_bin ]] || bad
fi

reservation_init
proof_init
ACQUIRE_WORDS=${ACQUIRE_WORDS:-$(build_reader acquire_words)}
printf %s '12695dd04eadc95caa62f1f9233ef2372a59b9f0eea8e5d6344bc6e8d0c10947' >"$work/pin"
printf '{}\n' >"$work/machine"
lifetime=$(cd "$lifetime" && pwd -P)

pin() {
    "$PROOF_SERIES" inventory acquire "$1" >"$2"
    "$ACQUIRE_WORDS" pin "$2" || fail 'changed lifetime proof inventory'
}

separate() {
    [[ $1/ != "$lifetime/"* ]] || fail 'supply a trusted rebuild outside the archive'
}

bind() {
    "$ACQUIRE_WORDS" "$1" "$work/first/image" "$here/AcquireImage.lean" \
        "$here/AcquireGrow.lean" "$here/AcquireCopy.lean" "$work/pin"
}

# Exercise the real build entry point. Guard failures must precede all
# copying, linking and attempts to invoke Lean.
reject() {
    if PROOF_SERIES=$PROOF_SERIES ACQUIRE_WORDS=$ACQUIRE_WORDS \
        bash "$here/acquire_verify.sh" --lifetime "$1" --observed "$observed" \
        --base "$2" --output "$3" --lean-bin "$work/no-tools" \
        >"$work/stdout" 2>"$work/stderr"; then
        fail "accepted $4"
    fi
    grep -Fxq "$4" "$work/stderr"
    [[ ! -e $3 && ! -L $3 ]] || fail 'copied an unqualified module'
}

if (( tests )); then
    count=$(pin "$lifetime/proof" "$work/prior")
    load_reservation "$observed" "$work/first"
    [[ $(bind tests) == '{"image_changes":8,"report_controls":2}' ]] || fail 'wrong control count'
    mkdir -p "$work/archive/proof" "$work/local"
    printf 'invalid' >"$work/local/Altered.olean"
    cp "$work/local/Altered.olean" "$work/archive/proof/"
    ln -s "$lifetime/proof" "$work/alias"
    reject "$work/archive" "$work/local" "$work/out" 'changed lifetime proof inventory'
    reject "$lifetime" "$work/local" "$work/out" 'changed lifetime proof inventory'
    reject "$lifetime" "$work/alias" "$work/out" 'supply a trusted rebuild outside the archive'
    reject "$lifetime" "$work/local" "$work/local/out" 'choose a new output outside the base'
    echo "Pinned files $count image changes 8 base controls 4 report controls 2"
    exit
fi

if [[ $checked ]]; then
    output=$(cd "$checked" && pwd -P)
    separate "$output"
else
    base=$(cd "$base" && pwd -P)
    separate "$base"
    output=$(cd "$(dirname "$output")" && pwd -P)/$(basename "$output")
    separate "$output"
    [[ ! -e $output && ! -L $output && $output/ != "$base/"* ]] || fail 'choose a new output outside the base'
    pin "$lifetime/proof" "$work/prior" >/dev/null
    pin "$base" "$work/trusted" >/dev/null
    lean_bin=$(cd "$lean_bin" && pwd -P)
    mkdir "$output"
    cp -R "$base/." "$output/"
    pin "$output" "$work/copied" >/dev/null
    "$PROOF_SERIES" sources acquire "$plan" "$here" "$work/empty" >"$work/sources"
    proof_compile acquire "$output" "$work/sources" "$work/layers"
fi

# Re-read local sources and inventory after compilation. Recreate the
# sealed report independently of any previously stored report bytes.
pin "$lifetime/proof" "$work/prior" >/dev/null
"$PROOF_SERIES" sources acquire "$plan" "$here" "$work/empty" >"$work/sources"
"$PROOF_SERIES" inventory acquire "$output" >"$work/files"
"$PROOF_SERIES" collect acquire "$plan" "$work/sources" "$work/prior" \
    "$work/files" "$output" "$work/machine" >"$work/verified"
load_reservation "$observed" "$work/first"
bind bind >/dev/null
"$RESERVATION_WORDS" projection "$work/first/image" "$observed/allocation.json" >"$work/observer"
"$RESERVATION_WORDS" paths "$work/first/image" >"$work/paths"
"$ACQUIRE_WORDS" assemble "$work/verified" "$work/first/image" "$work/observer" "$work/paths" >"$work/report"
if [[ ! $checked ]]; then
    (set -C; cat "$work/report" >"$output/acquire-report.json")
    "$PROOF_SERIES" inventory acquire "$output" >"$work/files"
fi
"$ACQUIRE_WORDS" report "$output/acquire-report.json" "$work/report" "$work/pin" >/dev/null
"$ACQUIRE_WORDS" totals "$work/report" "$work/files"
