#!/usr/bin/env bash
# Compile each extracted lift and its consumers in order. Case zero must
# compile. Later cases must reach a located error in the requested module.
# Pass "-" as BROKEN_MODULE to take each rejection module from N.broken.
set -euo pipefail
die() { echo "$*" >&2; exit 1; }
if (( $# < 4 )); then
    die "usage: $0 DIR SOURCE_NAME.lean BROKEN_MODULE MODULE1 [MODULE2 ...]"
fi
cases=$(CDPATH='' cd -- "$1" && pwd -P)
source_name=$2
broken=$3
shift 3
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd -P)
formal=$(dirname "$(dirname "$here")")
modules=("$@")
has_module() {
    local module
    for module in "${modules[@]}"; do
        if [[ $module == "$1" ]]; then return 0; fi
    done
    return 1
}
for module in "${modules[@]}"; do
    [[ $module =~ ^[A-Za-z_][A-Za-z_0-9]*$ ]] || die "Invalid Lean module: $module"
done
if [[ $source_name != *.lean ]] || ! has_module "${source_name%.lean}"; then
    die "Source module is missing: $source_name"
fi
if [[ $broken != - ]] && ! has_module "$broken"; then die "Unknown rejection module: $broken"; fi
[[ -f $cases/0.lean ]] || die "Expected a baseline in $cases/0.lean"
count=0
for file in "$cases"/[1-9]*.lean; do
    [[ -f $file && ${file##*/} =~ ^[1-9][0-9]*\.lean$ ]] || continue
    count=$((count+1))
done
(( count > 0 )) || die "No mutations in $cases"

work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-proof-mutation.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' INT TERM HUP
work=$(CDPATH='' cd -- "$work" && pwd -P)
paths=${LEAN_PATH:-}
lean=lean
if [[ -z $paths ]]; then
    paths=$(cd "$formal" && lake env printenv LEAN_PATH)
    lean=$(cd "$formal" && lake env which lean)
fi
# Resolve relative entries before moving to the pinned toolchain directory.
IFS=: read -r -a bases <<< "$paths"
paths=
deps="$work/deps"
mkdir "$deps"
shopt -s nullglob
for base in "${bases[@]}"; do
    [[ -d $base ]] || continue
    base=$(CDPATH='' cd -- "$base" && pwd -P)
    paths=${paths:+$paths:}$base
    # Lean resolves the audit package in the first root containing it.
    # Preserve that path precedence while excluding every module under test.
    links=()
    for dep in "$base"/audit/NativeProof/*.olean*; do
        [[ -f $dep && ! -L $deps/${dep##*/} ]] && links+=("$dep")
    done
    if (( ${#links[@]} )); then ln -s "${links[@]}" "$deps/"; fi
done
for module in "${modules[@]}"; do
    rm -f "$deps/$module.olean"*
done

cd "$formal"
for (( i=0; i<=count; i++ )); do
    [[ -f $cases/$i.lean ]] || die "Missing numbered mutation $i.lean"
    target=
    if (( i > 0 )); then
        target=$broken
        if [[ $broken == - ]]; then
            [[ -f $cases/$i.broken ]] || die "Missing expected rejection module in $i.broken"
            target=$(<"$cases/$i.broken")
        fi
        has_module "$target" || die "Unknown rejection module for $i.lean: $target"
    fi
    root="$work/$i"
    directory="$root/audit/NativeProof"
    mkdir -p "$root/audit"
    cp -RP "$deps" "$directory"
    cp "$cases/$i.lean" "$directory/$source_name"
    for module in "${modules[@]}"; do
        unit=$module.lean
        if [[ $unit != "$source_name" ]]; then cp "$here/$unit" "$directory/$unit"; fi
        if LEAN_PATH="$root:$paths" "$lean" -DwarningAsError=true --root "$root" \
                -o "$directory/$module.olean" "$directory/$unit" > "$work/log" 2>&1; then
            if [[ $module == "$target" ]]; then
                cat "$work/log" >&2
                die "Expected the changed $module proof to fail for $i.lean"
            fi
        elif [[ $module == "$target" ]] &&
                grep -Eq "(^|/)$module\\.lean:[0-9]+:[1-9][0-9]*: error(\\([^)]*\\))?:" "$work/log"; then
            echo "Mutation rejected by $module: $i.lean"
            break
        else
            cat "$work/log" >&2
            die "$module failed unexpectedly for $i.lean (expected rejection: ${target:-none})"
        fi
    done
done
