#!/usr/bin/env bash
# Replay the ranked specification equations and the package implication.
set -euo pipefail
set -f
usage() { echo 'Usage: bash ranked.sh --work NEW [--jobs N] [--checked TRUSTED_TREE]'; }
work='' jobs=1
checked=()
while (( $# )); do
    case "$1" in --help|-h) usage; exit 0;; esac
    [[ $# -ge 2 && -n $2 ]] || { usage >&2; exit 2; }
    case "$1" in
        --work) work=$2;;
        --jobs) jobs=$2;;
        --checked) checked+=("$(cd "$2" && pwd -P)");;
        *) usage >&2; exit 2;;
    esac
    shift 2
done
[[ $work && $jobs =~ ^[1-9][0-9]*$ ]] || { usage >&2; exit 2; }
mkdir -- "$work"
work=$(cd "$work" && pwd -P)
here=$(cd "$(dirname "$0")" && pwd -P)
pkg=$(cd "$here/../../../native/s1_package" && pwd -P)
tree=$work/lean logs=$work/logs
mkdir "$tree" "$logs" "$work/recheck"
if [[ -z ${S1_PACKAGE:-} ]]; then
    S1_PACKAGE=$(sh "$here/service_build.sh" s1_package "$work/driver")
fi
printf '%s\n' DataRankedNested DataRankedPrefixPackage DataRankedResidualCases DataRankedBytes DataRankedDigitCases DataRankedFiniteCases DataRankedAbsorbCases DataRankedBindingCases DataRankedIntervalCases DataRankedBooleanCases DataRankedSequentialCases DataRankedOrderedCases > "$logs/roots"
cp "$here/ranked.lean.inc" "$logs/check.lean"
"$S1_PACKAGE" layers "$logs/roots" "$here" "$tree" > "$logs/all"
: > "$logs/parents"
: > "$logs/layers"
while IFS= read -r layer; do
    pending=''
    for m in $layer; do
        if [[ $m != DataRanked* && ${#checked[@]} -gt 0 ]]; then
            echo "$m" >> "$logs/parents"
        else
            pending="$pending $m"
        fi
    done
    if [[ $pending ]]; then echo "${pending# }" >> "$logs/layers"; fi
done < "$logs/all"
if (( ${#checked[@]} )); then
    bash "$pkg/reuse.sh" "$tree" "$logs/parents" "${checked[@]}"
    echo "Trusting $(wc -l < "$logs/parents") checked prerequisites with matching sources."
fi
sh "$pkg/replay.sh" "$tree" "$logs" "$jobs"
"$S1_PACKAGE" layers "$logs/roots" "$here" "$work/recheck" > "$logs/after"
cmp "$logs/all" "$logs/after"
cmp "$here/ranked.lean.inc" "$logs/check.lean"
while IFS= read -r layer; do
    for m in $layer; do
        file=${m//.//}.lean
        cmp "$tree/$file" "$work/recheck/$file"
    done
done < "$logs/all"
cat "$logs/audit"
