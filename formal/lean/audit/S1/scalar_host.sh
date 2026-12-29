#!/usr/bin/env bash
# Compile the scalar release and interpreter connection without an archive.
set -euo pipefail
set -f
here=$(cd "$(dirname "$0")" && pwd -P)
root=$(cd "$here/../../../.." && pwd -P)
pkg=$root/formal/native/s1_package
usage() {
    echo "usage: $0 --work NEW [--jobs 1..4] [--checked TRUSTED_OBJECTS]"
    echo "Omit --checked for a fresh run. For a later run, supply the preceding lean tree."
}
fail() { echo "$*" >&2; exit 2; }
work='' checked='' jobs=2
while (( $# )); do
    case "$1" in -h|--help) usage; exit 0 ;; esac
    [[ $# -gt 1 && -n $2 ]] || fail "missing value for $1"
    case "$1" in
        --work) work=$2 ;;
        --checked) checked=$2 ;;
        --jobs) jobs=$2 ;;
        *) fail "unexpected option $1" ;;
    esac
    shift 2
done
[[ $work ]] || fail '--work is required'
[[ $jobs == [1-4] ]] || fail '--jobs must be between 1 and 4'
if [[ $checked ]]; then checked=$(cd "$checked" && pwd -P); fi
mkdir -- "$work"
work=$(cd "$work" && pwd -P)
tree=$work/lean
logs=$work/logs
mkdir "$tree" "$logs"
job=$(mktemp -d "${TMPDIR:-/tmp}/scalar-host.XXXXXXXX")
job=$(cd "$job" && pwd -P)
trap 'rm -r "$job"' EXIT
trap 'exit 1' INT TERM HUP
if [[ -z ${S1_PACKAGE:-} ]]; then S1_PACKAGE=$(sh "$here/service_build.sh" s1_package "$job"); fi

printf '%s\n' ScalarHostControls ScalarHostStructured > "$logs/roots"
"$S1_PACKAGE" layers "$logs/roots" "$here" "$tree" > "$logs/all"
cp "$here/scalar_host.lean.inc" "$logs/check.lean"
: > "$logs/layers"
: > "$logs/parents"
while IFS= read -r level; do
    layer=''
    for module in $level; do
        if [[ $module != ScalarHost* && $checked ]]; then
            echo "$module" >> "$logs/parents"
        else
            layer="$layer $module"
        fi
    done
    if [[ $layer ]]; then echo "${layer# }" >> "$logs/layers"; fi
done < "$logs/all"
if [[ $checked ]]; then
    bash "$pkg/reuse.sh" "$tree" "$logs/parents" "$checked"
    echo "Trusting $(wc -l < "$logs/parents") checked prerequisites with matching sources."
fi
sh "$pkg/replay.sh" "$tree" "$logs" "$jobs"
# Collect the source a second time so movement of a dependency, the
# proof text or the list of imported modules invalidates this run.
mkdir "$job/after"
"$S1_PACKAGE" layers "$logs/roots" "$here" "$job/after" > "$logs/after"
cmp "$logs/all" "$logs/after"
cmp "$here/scalar_host.lean.inc" "$logs/check.lean"
while IFS= read -r level; do
    for module in $level; do
        file=${module//.//}.lean
        cmp "$tree/$file" "$job/after/$file"
    done
done < "$logs/all"
cat "$logs/audit"
echo 'Verified the direct host observations and the two scalar entry routes.'
