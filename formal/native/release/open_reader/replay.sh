#!/usr/bin/env bash
# Bind the selected CRC objects to the recompilation of the signed reader.
set -euo pipefail
export LC_ALL=C
[[ $# = 3 ]] || exit 2
native=$(cd "$(dirname "$0")/../.." && pwd -P)
work=$2
stage=$3
# shellcheck source=formal/native/release/entry_archive/imports.sh
. "$native/release/entry_archive/imports.sh"
# shellcheck source=formal/native/release/entry_archive/rebuild.sh
. "$native/release/entry_archive/rebuild.sh"
entry_tools
archive "$1" rollup
crc=$record_dir
first=("$crc" "$crc/imports" "$lib")
search=("${first[@]}")
generation rollup "$crc/PreparedCrcMachine.olean"
jq -ceS '.files | map_values(.identity)' "$work/plan" >"$work/readers.objects"
jq -ceS '.assertions' "$work/plan" >"$work/assertions"
jq -er '.files|keys[]' "$work/plan" >"$work/list"
mkdir "$work/readers"
while IFS= read -r name; do
    [[ $name =~ ^[A-Za-z_][A-Za-z_0-9]*(\.[A-Za-z_][A-Za-z_0-9]*)*$ ]] || exit 1
    folder=$(jq -er --arg name "$name" '.files[$name].folder' "$work/plan")
    folder=$(cd "$folder" && pwd -P)
    rel=${name//.//}
    target=$work/readers/$rel
    mkdir -p "${target%/*}"
    cp "$folder/$rel.olean" "$target.olean"
    if [[ $folder = "$lib" ]]; then folder=$formal; fi
    cp "$folder/$rel.lean" "$target.lean"
    if jq -e --arg name "$name" 'has($name)' "$work/assertions" >/dev/null; then
        mkdir -p "$stage/assertions/$name"
        cp "$folder/problem.cnf" "$folder/refutation.lrat" "$stage/assertions/$name/"
    fi
done <"$work/list"
second=("$work/readers")
merge_imports "$work/rollup.objects" "$work/readers.objects"
root=$stage/imports
rebuild_archive "$root" "$work/readers.objects" "$work/assertions"
mkdir "$stage/registers"
cp "$work/OpenRegisters" "$stage/registers/OpenRegisters.lean"
bash "$release/header_writer.sh" --sat "$stage/registers" OpenRegisters "$root" >"$work/sat"
cp "$release/frame_open_physical.lean.inc" "$stage/OpenPhysical.lean"
sh "$release/guard_observer/compile.sh" "$stage/OpenPhysical.lean" "$stage" "$stage:$stage/registers:$root"
search=("$stage" "$stage/registers" "$root")
archive_resolve "$stage/OpenPhysical.olean" >"$work/modules"
jq -cnS --slurpfile bound "$work/bound" --slurpfile sat "$work/sat" --slurpfile modules "$work/modules" \
    '{bound:$bound[0],sat:$sat[0],modules:$modules[0]}' >"$work/resolved"
