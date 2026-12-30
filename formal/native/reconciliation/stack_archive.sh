#!/usr/bin/env bash
# Check a retained stack qualification offline. Keep the independent
# caller reader, LLVM listing and benchmark observations as data.
set -euo pipefail
source "$(dirname "$0")/reservation_host.sh"
usage() {
    echo 'usage: bash stack_archive.sh --archive DIR [--controls | [--independent] [--rebuilt DIR]]'
}
bad() { usage >&2; exit 2; }
archive='' rebuilt='' independent=0 controls=0
while (( $# )); do
    case $1 in
        -h|--help) usage; exit ;;
        --controls) controls=1; shift; continue ;;
        --independent) independent=1; shift; continue ;;
        --*=*) set -- "${1%%=*}" "${1#*=}" "${@:2}" ;;
    esac
    [[ $# -ge 2 && $2 && $2 != --* ]] || bad
    case $1 in
        --archive) archive=$2 ;;
        --rebuilt) rebuilt=$2 ;;
        *) bad ;;
    esac
    shift 2
done
[[ $archive ]] || bad
if (( controls )); then [[ ! $rebuilt && $independent == 0 ]] || bad; fi
reservation_init
STACK_CHECKS=${STACK_CHECKS:-$(build_reader stack_checks)}
export STACK_CHECKS
previous=$archive/caller
out=$archive/proof
if (( ! controls )); then
    "$STACK_CHECKS" archive-check "$archive" >"$work/files"
    set -- --archive "$previous"
    if (( independent )); then set -- "$@" --independent; fi
    bash "$here/deferred_archive.sh" --caller "$@" >"$work/prior"
fi

[[ -f $out/deferred-llvm.txt && ! -L $out/deferred-llvm.txt ]] || {
    echo 'missing or indirect LLVM listing' >&2
    exit 1
}
sh "$here/deferred_verify.sh" --archive "$previous/arm/validation" --emit \
    --listing "$out/deferred-llvm.txt" --output "$work/input"
"$STACK_CHECKS" proof-sources "$here" >"$work/sources"
report() {
    "$STACK_CHECKS" proof-report "$here" "$previous/proof" "$1" "$work/sources" \
        "$work/input/body" "$work/input/ops"
}
qualify() {
    report "$1" >"$work/report" || return 1
    "$STACK_CHECKS" archive-proof "$previous/proof" "$1" "$work/report"
}
qualify "$out" >"$work/proof"
if (( ! controls )); then
    bash "$here/stack_timing.sh" --previous "$previous" --campaign "$archive/full" >"$work/timing"
    : >"$work/fresh"
    if [[ $rebuilt ]]; then
        "$STACK_CHECKS" archive-rebuild "$out" "$rebuilt" >"$work/fresh"
    fi
    "$STACK_CHECKS" archive-summary "$archive" "$work"
    exit
fi

# Exercise the same report reader using only a private, verified copy.
reject() {
    local reason=$1
    shift
    if "$@" >"$work/stdout" 2>"$work/error" || [[ -s $work/stdout ]]; then
        echo "accepted change to $reason" >&2
        exit 1
    fi
    grep -Fq "$reason" "$work/error"
}
copy=$work/copy
cp -R "$out" "$copy"
"$STACK_CHECKS" archive-rebuild "$out" "$copy" >/dev/null
"$STACK_CHECKS" operands "$work/input/body" "$work/input/ops" >"$work/operands"
"$STACK_CHECKS" reader "$work/sources" "$copy/SpillImage.log" >"$work/edits"
for (( i=0; i<13; i++ )); do
    file=$("$STACK_CHECKS" archive-edit "$work/edits" "$work/change" "$i")
    case $file in
        *.lean) reason='changed stack source' ;;
        *.log) reason='unexpected dependencies' ;;
        *.olean) reason='changed caller proof' ;;
        *) exit 1 ;;
    esac
    mv "$copy/$file" "$work/saved"
    mv "$work/change" "$copy/$file"
    reject "$reason" report "$copy"
    mv "$work/saved" "$copy/$file"
done
mv "$copy/SpillRun.olean" "$work/saved"
: >"$copy/SpillRun.olean"
reject 'changed data' qualify "$copy"
reject 'different proof rebuild' "$STACK_CHECKS" archive-rebuild "$out" "$copy"
mv "$work/saved" "$copy/SpillRun.olean"
: >"$copy/unknown.log"
reject 'stack proof inventory' qualify "$copy"
bash "$here/stack_timing.sh" --controls --previous "$previous" --campaign "$archive/full" >"$work/timing"
"$STACK_CHECKS" archive-controls "$work"
