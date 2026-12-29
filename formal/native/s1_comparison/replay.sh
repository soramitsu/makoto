#!/bin/sh
# Observe the same Core files with the independent Lean generator.
set -eu
set -f
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
root=$(CDPATH='' cd -- "$here/../../.." && pwd)
s1=$root/formal/lean/audit/S1
package=$root/formal/native/s1_package
work=$1 job=$2 profile=$3 jobs=$4
shift 4
tree=$work/lean
version=$(sed 's/^leanprover\/lean4:v//' "$root/formal/lean/lean-toolchain")
case "$(lean --version)" in
    "Lean (version $version,"*) ;;
    *) echo "expected Lean $version" >&2; exit 1;;
esac
mkdir "$tree"
"$S1_COMPARISON" lean-printer "$s1/DataGoalVM.lean" "$here/$profile/printer.in" >"$job/printer"
sh "$package/sources.sh" --basis >"$job/basis"
{
    printf 'RealGoalsGenerator\000'
    cat "$here/$profile/RealGoalsGenerator.lean"
    printf '\000RealGoalsPrinter\000'
    cat "$job/printer"
    printf '\000'
} >>"$job/basis"
"$S1_CALLS" sources RealGoals "$job/basis" "$s1" >"$job/closure"
"$S1_PACKAGE" stage "$job/closure" "$tree" >"$job/all"
"$S1_COMPARISON" lean "$job/closure" >"$job/lean"

# Host comparisons check *all* supplied sources for a parent and use
# the object next to the first one. Ordinary comparisons select the
# first object and check just its adjoining source.
reuse() {
    rel=$(printf %s "$1" | tr . /)
    obj=''
    while IFS= read -r cache; do
        if [ "$profile" = host ]; then
            if [ ! -f "$cache/$rel.lean" ]; then continue; fi
            cmp "$cache/$rel.lean" "$tree/$rel.lean"
            if [ -z "$obj" ]; then obj=$cache/$rel.olean; fi
        elif [ -f "$cache/$rel.olean" ]; then
            cmp "$cache/$rel.lean" "$tree/$rel.lean"
            obj=$cache/$rel.olean
            break
        fi
    done <"$job/cache"
    if [ ! -f "$obj" ]; then echo "Missing cached module $1" >&2; exit 1; fi
    ln -s "$obj" "$tree/$rel.olean"
}
if [ ! -s "$job/cache" ]; then
    cp "$job/all" "$job/layers"
elif [ "$profile" = host ]; then
    mkdir "$job/package"
    sh "$package/sources.sh" >"$job/package.json"
    "$S1_PACKAGE" stage "$job/package.json" "$job/package" >"$job/package-layers"
    while IFS= read -r layer; do
        for name in $layer; do
            file=$(printf %s "$name" | tr . /).lean
            if [ -f "$job/package/$file" ]; then
                cmp "$job/package/$file" "$tree/$file" >&2
                reuse "$name" >&2
            else
                printf '%s ' "$name"
            fi
        done
        printf '\n'
    done <"$job/all" >"$job/layers"
else
    while IFS= read -r layer; do
        for name in $layer; do
            case "$name" in
                RealGoals|RealGoalsGenerator|RealGoalsPrinter) ;;
                *) reuse "$name";;
            esac
        done
    done <"$job/all"
fi
cd "$tree"
ulimit -s "$(ulimit -Hs)"
export LEAN_PATH="$tree" LEAN_NUM_THREADS=1
run_lean() { lean -j1 -s131072 -M6800 -DwarningAsError=true "$@"; }
if [ -s "$job/cache" ] && [ "$profile" = base ]; then
    for name in RealGoalsPrinter RealGoalsGenerator; do
        run_lean -o "$name.olean" "$name.lean"
    done
else
    sh "$package/replay.sh" "$tree" "$job" "$jobs" --modules-only
fi
if [ "$profile" = host ]; then
    "$S1_CALLS" theorems "$here/host/roots" "$here/host/modules" "$here/host/targets" >"$job/audit.lean"
    run_lean --stdin <"$job/audit.lean"
fi
run_lean --run RealGoals.lean "$@"
# Bind the receipt to the files actually left in the checked tree.
mkdir "$job/expected"
"$S1_PACKAGE" stage "$job/closure" "$job/expected" >"$job/after"
cmp "$job/after" "$job/all"
while IFS= read -r layer; do
    for name in $layer; do
        file=$(printf %s "$name" | tr . /).lean
        cmp "$job/expected/$file" "$tree/$file"
    done
done <"$job/all"
