#!/usr/bin/env bash
# Ask Lean for direct dependencies in the caller's search order. The Makoto
# checker decides which source to query next and hashes each pair of files.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
project=$(cd "$here/../../../lean" && pwd -P)
usage() {
    echo 'usage: bash resolve.sh [--graph] [-I SEARCH_DIR ...] [--root ARTIFACT_DIR ...] -- SEED.olean ...' >&2
    exit 2
}
stage=$(mktemp -d)
trap 'rm -rf "$stage"' EXIT
trap 'exit 1' HUP INT TERM
stage=$(cd "$stage" && pwd -P)
: >"$stage/roots"
search=
step=step
while (( $# )); do
    case $1 in
        --graph) step=graph; shift ;;
        -I|--root)
            (( $# >= 2 )) || usage
            dir=$(cd "$2" && pwd -P)
            [[ $dir != *$'\n'* && $dir != *$'\r'* && $dir != *:* ]] || usage
            printf '%s\n' "$dir" >>"$stage/roots"
            if [[ $1 == -I ]]; then search=$search${search:+:}$dir; fi
            shift 2 ;;
        --) shift; break ;;
        *) usage ;;
    esac
done
[[ -n $search && $# -gt 0 ]] || usage
for file in "$@"; do
    [[ -f $file && $file != *$'\n'* && $file != *$'\r'* ]] || usage
    realpath "$file"
done >"$stage/seeds"
if [[ -n ${MAKOTO_MODULE_IDENTITY:-} ]]; then
    reader=$(realpath "$MAKOTO_MODULE_IDENTITY")
else
    cp -R "$here/src" "$here/Kamotsu.toml" "$stage/"
    "${KAMOTSU:-kamotsu}" --package "$stage" build >&2
    reader=$stage/target/debug/module_identity
fi
cd "$project"
prefix=$(lean --print-prefix)
builtins=$(cd "$prefix/lib/lean" && pwd -P)
library=$project/.lake/build/lib/lean
if [[ -d $library ]]; then library=$(cd "$library" && pwd -P); fi
"$reader" init "$project" "$library" "$builtins" "$stage/roots" "$stage/seeds" >"$stage/task"
"$reader" probe "$stage/task" >"$stage/Imports.lean"

observe() {
    local source=$1 dep
    shift
    LEAN_PATH="$search" lean --deps "$source" >"$stage/paths"
    while IFS= read -r dep || [[ $dep ]]; do
        [[ $dep == /*.olean && $dep != *$'\r'* ]] || {
            echo "unexpected Lean import resolution: $dep" >&2
            exit 1
        }
        realpath "$dep"
    done <"$stage/paths" >"$stage/deps"
    "$reader" record "$stage/task" "$stage/deps" "$@" >"$stage/next"
    mv "$stage/next" "$stage/task"
}

observe "$stage/Imports.lean"
while :; do
    "$reader" "$step" "$stage/task" "$stage/request" >"$stage/reply"
    if [[ ! -f $stage/request ]]; then
        cat "$stage/reply"
        break
    fi
    source=$(cat "$stage/reply")
    [[ $source == /*.lean && -f $source ]] || {
        echo "missing checked Lean text for $source" >&2
        exit 1
    }
    observe "$source" "$stage/request"
    rm "$stage/request"
done
