#!/usr/bin/env bash
# Rebuild the prepared encoder modules and replay their retained imports.
set -euo pipefail
export LC_ALL=C
[[ $# -ge 3 ]] || exit 2
native=$(cd "$(dirname "$0")/../.." && pwd -P)
work=$(cd "$1" && pwd -P)
stage=$(cd "$2" && pwd -P)
shift 2
# shellcheck source=formal/native/release/literal_tools.sh
. "$native/release/literal_tools.sh"
# shellcheck source=formal/native/release/string_evidence/objects.sh
. "$release/string_evidence/objects.sh"
suite=${MAKOTO_STRING_EVIDENCE:-$(literal_build release/string_evidence)}
MAKOTO_MODULE_IDENTITY=${MAKOTO_MODULE_IDENTITY:-$(literal_build release/module_identity)}
export MAKOTO_MODULE_IDENTITY
mkdir -p "$work/cache"

# Resolve each archive against its own path before loading the combined
# search order. The public proof has a shorter path in the start stage.
paths() {
    local dir
    search=()
    while IFS= read -r dir; do
        [[ -d $dir && $dir != *:* ]] || return 1
        search+=("$(cd "$dir" && pwd -P)")
    done <"$1"
    (( ${#search[@]} ))
}
while IFS= read -r entry; do
    case $entry in public|text|start|seal) ;; *) exit 1 ;; esac
    if [[ -e $work/$entry-paths ]]; then paths "$work/$entry-paths"; else paths "$work/paths"; fi
    archive_compare "$work/$entry" "$(cd "$work/$entry-folder" && pwd -P)"
done <"$work/imports"
while IFS= read -r directory; do literal_rup "$directory"; done <"$work/replay"

paths "$work/paths"
join_paths() { local IFS=:; printf '%s' "$*"; }
includes=$(join_paths "${search[@]}")
: >"$work/ordinary"
: >"$work/assertions"
for module in "$@"; do
    [[ $module =~ ^((bits|callee)/)?[A-Za-z][A-Za-z0-9_]*$ ]] || exit 1
    name=${module##*/}
    dir=$stage
    if [[ $module = */* ]]; then dir=$stage/${module%/*}; fi
    if jq -e --arg name "$name" 'has($name)' "$work/sources" >/dev/null; then
        jq -ejr --arg name "$name" '.[$name]|select(type=="string")' "$work/sources" >"$dir/$name.lean"
    else
        cp "$work/$name" "$dir/$name.lean"
    fi
    if [[ $dir = "$stage" ]]; then
        sh "$release/guard_observer/compile.sh" "$dir/$name.lean" "$dir" "$includes"
        printf '%s\n' "$name" >>"$work/ordinary"
    else
        [[ ! -s $work/assertions ]] || exit 1
        bash "$release/header_writer.sh" --sat "$dir" "$name" "$includes" >"$work/assertions"
    fi
done
archive_objects "$stage"
archive_stale "$stage"
# The dependency reader hashed each source alongside the exact object Lean
# selected. Retain the source hashes for ordinary modules in compiler order.
jq -ceS --rawfile names "$work/ordinary" --rawfile stale "$work/stale" --slurpfile sat "$work/assertions" '
    . as $objects |
    {compiled_modules:$objects, stale_module_control:$stale,
     modules:(reduce ($names|split("\n")[:-1][]) as $name ({};
        .[$name]=($objects[$name].source_sha256 // error("unresolved module " + $name))))}
    + if ($sat|length)==1 then {sat:$sat[0]} else {} end' "$work/objects" >"$work/observations"
