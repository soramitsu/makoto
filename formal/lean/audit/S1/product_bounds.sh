#!/usr/bin/env bash
# Verify the selected product receipts or the entire product release.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
root=$(cd "$here/../../../.." && pwd -P)
source "$here/data_replay.sh"
usage() {
    echo 'Usage: bash product_bounds.sh --work NEW_DIR (--archive DIR | --compiler DIR)'
    echo '  [--historical-kernel] [--stage bounds|replay|package] [--reuse DIR]... [--jobs 1..8]'
}
bad() { usage >&2; exit 2; }
stage=bounds work='' archive='' compiler='' jobs=2
reuse=()
historical_kernel=0
while (( $# )); do
    case $1 in
        --help|-h) usage; exit 0 ;;
        --historical-kernel) historical_kernel=1; shift; continue ;;
    esac
    [[ $# -ge 2 && $2 && $2 != --* ]] || bad
    case $1 in
        --work) work=$2 ;;
        --stage) stage=$2 ;;
        --archive) archive=$2 ;;
        --compiler) compiler=$2 ;;
        --reuse) reuse+=("$2") ;;
        --jobs) jobs=$2 ;;
        *) bad ;;
    esac
    shift 2
done
case $stage in bounds|replay|package) ;; *) bad ;; esac
[[ $work && $jobs == [1-8] && ( ( $archive && ! $compiler ) || ( $compiler && ! $archive ) ) ]] || bad
mkdir "$work"
work=$(cd "$work" && pwd -P)
job=$(mktemp -d "${TMPDIR:-/tmp}/product-proof.XXXXXXXX")
job=$(cd "$job" && pwd -P)
trap 'rm -rf "$job"' EXIT
trap 'exit 1' HUP INT TERM
data_init
S1_PRODUCT=${S1_PRODUCT:-$(build s1_product)}
if [[ $compiler ]]; then
    compiler=$(cd "$compiler" && pwd -P)
    archive=$work/generated
    source "$here/data_capture.sh"
    prove_product
else
    archive=$(cd "$archive" && pwd -P)
    if [[ -d $archive/generated ]]; then archive=$archive/generated; fi
fi
"$S1_DATA" snapshot "$archive" >"$job/before"
observe_archive "$archive" product "$job"
checked_kernel "$job"
tree=$work
if [[ $stage == bounds ]]; then tree=$work/lean; mkdir "$tree"; fi
proofs=$native/s1_product/templates
"$S1_DATA" request "$job" "$proofs" "$stage" >"$job/request"
"$S1_DATA" schedule "$job" "$templates/product.json" "$stage" >"$job/stage"
read -r module entry <"$job/stage"
"$S1_CALLS" theorems "$job/roots" "$job/names" "$job/targets" >"$job/check.lean"
mkdir "$job/staged"
"$S1_PRODUCT" "$job/request" "$job/core" "$job/checker" >"$job/staged/$module.lean"
replay_sources
run_lean --stdin <"$job/check.lean" | tee "$job/audit"
cp "$proofs/$stage.vm.lean.in" "$tree/$entry.lean"
if [[ $stage == package ]]; then
    run_lean --run "$entry.lean" | tee "$job/vm"
else
    cp "$job/core" "$tree/core.json"
    run_lean --run "$entry.lean" core.json | tee "$job/vm"
fi
printf '%s %s.lean\n' "$entry" "$entry" >>"$job/list"
"$S1_DATA" modules "$tree" "$job/list" >"$job/sources"
"$S1_PACKAGE" digests "$job/sources" >"$job/inputs"
"$S1_DATA" report "$job" >"$job/result"
"$S1_DATA" snapshot "$archive" >"$job/now"
cmp "$job/before" "$job/now"
cp "$job/result" "$work/report.json"
