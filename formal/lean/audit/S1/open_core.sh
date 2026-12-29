#!/usr/bin/env bash
# Rebuild the mixed parent proof and check the OpenCore extension.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
pkg=$here/../../../native/s1_package
cases=$here/loan_cases
plan=$cases/open_core.json
usage() {
    echo "Usage: bash open_core.sh --bundle DIR [--jobs 1|2]"
    echo "  (--archive DIR [--export-sources FILE] | --work NEW_DIR [--checked DIR]...)"
}
bad() { usage >&2; exit 2; }
bundle='' archive='' tree='' output='' jobs=1
checked=()
while (( $# )); do
    case $1 in --help|-h) usage; exit 0 ;; esac
    [[ $# -ge 2 && $2 && $2 != --* ]] || bad
    case $1 in
        --bundle) bundle=$2 ;;
        --archive) archive=$2 ;;
        --jobs) [[ $2 = 1 || $2 = 2 ]] || bad; jobs=$2 ;;
        --checked) checked+=("$2") ;;
        --work) tree=$2 ;;
        --export-sources) output=$2 ;;
        *) bad ;;
    esac
    shift 2
done
[[ $bundle && ( ( $archive && ! $tree ) || ( $tree && ! $archive ) ) ]] || bad
if [[ $archive ]]; then
    (( ${#checked[@]} == 0 )) || { echo 'offline comparison takes no objects' >&2; exit 1; }
    [[ -f $archive/report.json ]] || { echo 'missing OpenCore report' >&2; exit 1; }
    [[ ! $output || ( ! -e $output && ! -L $output ) ]] || { echo 'use a new output file' >&2; exit 1; }
else
    [[ ! $output ]] || bad
    [[ ! -e $tree && ! -L $tree ]] || { echo 'use a fresh directory' >&2; exit 1; }
fi
mixed=$(cd "$bundle/mixed" && pwd -P)
[[ -f $mixed/report.json ]] || { echo 'missing mixed proof report' >&2; exit 1; }
work=$(mktemp -d "${TMPDIR:-/tmp}/s1-open.XXXXXXXX")
work=$(cd "$work" && pwd -P)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
build() { sh "$here/service_build.sh" "$1" "$work/build-$1"; }
S1_ARCHIVE=${S1_ARCHIVE:-$(build s1_archive)}
S1_PACKAGE=${S1_PACKAGE:-$(build s1_package)}
export S1_ARCHIVE S1_PACKAGE
if [[ ! ${S1_LOAN_DRIVER:-} ]]; then
    sh "$cases/build.sh" "$work/loan"
    S1_LOAN_DRIVER=$work/loan/target/debug/s1_loan_cases
fi

projection() {
    local dir=$1
    mkdir "$dir"
    bash "$here/corevc_mixed.sh" --bundle "$mixed" --tree "$dir/checked" \
        --check-report "$mixed/report.json" >/dev/null
    "$S1_PACKAGE" parent "$mixed/report.json" "$dir/checked" Count >"$dir/parents"
    "$S1_ARCHIVE" open-core stage "$dir" "$here" >"$dir/all"
    "$S1_LOAN_DRIVER" open_core "$plan" "$cases/Audit.lean.in" >"$dir/audit"
    "$S1_LOAN_DRIVER" walk "$plan" "$cases/Receipt.lean.in" >"$dir/walk"
    echo OpenCore >"$dir/root"
    "$S1_PACKAGE" closure "$dir/all" "$dir/root" >"$dir/closure"
    "$S1_PACKAGE" imports "$dir/vm" >"$dir/vm-imports"
    "$S1_ARCHIVE" open-core project "$dir" "$mixed"
    "$S1_PACKAGE" digests "$dir/prior" >"$dir/prior-digests"
    "$S1_PACKAGE" digests "$dir/proof" >"$dir/proof-digests"
    "$S1_ARCHIVE" open-core bind "$dir" "$here" >"$dir/inputs"
}
job=$work/first
projection "$job"
if [[ $archive ]]; then
    "$S1_LOAN_DRIVER" archive "$plan" "$job/inputs" "$archive/report.json" >/dev/null
    if [[ $output ]]; then "$S1_ARCHIVE" publish "$job/selected" "$output"; fi
    echo 'Matched the S1 proof, mixed receipts and controls. No Lean execution.'
    exit 0
fi

mkdir "$tree"
tree=$(cd "$tree" && pwd -P)
mkdir "$job/before" "$job/after"
"$S1_PACKAGE" stage "$job/prior" "$tree" >"$job/before/layers"
if (( ${#checked[@]} )); then
    for i in "${!checked[@]}"; do checked[$i]=$(cd "${checked[$i]}" && pwd -P); done
    bash "$pkg/reuse.sh" "$tree" "$job/before/layers" "${checked[@]}"
    echo 'Trusting earlier objects with matching regenerated sources.'
else
    sh "$pkg/replay.sh" "$tree" "$job/before" "$jobs" --modules-only
    "$S1_PACKAGE" transcript "$job/prior" "$tree" "$job/before" >/dev/null
fi
"$S1_PACKAGE" incremental "$job/proof" "$tree" >"$job/after/layers"
sh "$pkg/replay.sh" "$tree" "$job/after" "$jobs" --modules-only
"$S1_PACKAGE" transcript "$job/proof" "$tree" "$job/after" >"$job/logs"
execute() (
    cd "$tree"
    export LEAN_PATH="$tree" LEAN_NUM_THREADS=1
    if [[ $1 = --run ]]; then ulimit -s "$(ulimit -H -s)"; fi
    lean -j1 -s131072 -M6800 -DwarningAsError=true "$@" 2>&1
)
execute --stdin <"$job/audit" >"$job/assumptions" || { tail -c 3500 "$job/assumptions" >&2; exit 1; }
execute --stdin <"$job/walk" >"$job/dependencies" || { tail -c 3500 "$job/dependencies" >&2; exit 1; }
"$S1_ARCHIVE" publish "$job/vm" "$tree/OpenCoreVM.lean"
for table in Count Guarded Nested; do
    files=()
    while IFS= read -r file; do files+=("$file"); done <"$job/files-$table"
    execute --run OpenCoreVM.lean "$mixed/$table" "${files[@]}" >"$job/vm-$table" ||
        { tail -c 3500 "$job/vm-$table" >&2; exit 1; }
    echo "$table"
    cat "$job/vm-$table"
done
projection "$work/recheck" >/dev/null
cmp "$job/inputs" "$work/recheck/inputs"
"$S1_ARCHIVE" open-core record "$job" "$here" >"$job/report.json"
"$S1_LOAN_DRIVER" record "$plan" "$job/inputs" "$job/report.json" >/dev/null
"$S1_ARCHIVE" publish "$job/report.json" "$tree/report.json"
cat "$job/assumptions" "$job/dependencies"
shasum -a 256 "$tree/report.json" | cut -d' ' -f1
