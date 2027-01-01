#!/bin/sh
# Build `kamotsu learn` with only the comparison, the searches and the checks.
#   package_build.sh COMPILER NEW_DIRECTORY STAGES
# STAGES has the programs that `kamotsu` starts, libexec/makoto of an
# installation. NEW_DIRECTORY gets bin/learn-compare and a copy of them, and
# bin/kamotsu, which starts the program of that installation.
set -eu
if [ "$#" != 3 ]; then echo "usage: package_build.sh COMPILER NEW_DIRECTORY STAGES" >&2; exit 2; fi
root=$(CDPATH='' cd "$(dirname "$0")/../../.." && pwd -P)
compiler=$(CDPATH='' cd "$(dirname "$1")" && pwd -P)/$(basename "$1")
stages=$(CDPATH='' cd "$3" && pwd -P)
mkdir "$2"
out=$(CDPATH='' cd "$2" && pwd -P)
cd "$root"
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-compare.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
modules=
add() { # DIRECTORY PREFIX NAME ...
    prefix=toolchain/$1/$2
    shift 2
    for name do modules="$modules $prefix$name"; done
}
add certify cert_ text value names toml codes schema semver report manifest files sources digest policy number json \
    lock inventory ofuda verdict
add base '' diag
add sources src_ toml object strict lock git graph control index solve fetch
add commands cmd_ record replace flags lessons report help graph needs inputs tools history approval generate bundle \
    settings
add recipe rc_ archive base target pe win_services units host provider screen macos elf linux win_tools win_provider \
    windows native kept
add image '' core_ids image core_types
add core '' wire declarations specs execution
add syntax syn_ ast codes unicode lex check parse debug profile format
add cgen cg_ text files core types walk memo unit profile identity sha known layout own abi int big expr const crc \
    range plan route exact fold group sym skip cursor suite call mask emit reuse hints program
add lean ln_ process measure toolchain
add front fr_ codes state core init calls env flow big fnvalues derives gate load sema facts body value pat spec \
    checks exec_val exec_match exec_synth exec_loans exec exec_drops exec_alloc bodies items declare final records \
    intrinsics program package strict review
add validate val_ print diag types graph spec flow profile body records items
add wasm wasm_ fault vec num module body exec fuel load run generator files
add release rel_ log review package profile core assemble windows
add driver dr_ table load stage prove tool speed build
add learn/compare_command lcmp_ model rows digest code order words sym contract path predicate witness laws control \
    align loops reserve fusion induct symbolic prove refine typed finite cases domain lean_hint lean_body lean_text \
    lean_module lean claim prices request options load command
add learn/evaluate_command leval_ pure json types options
add learn/equivalence '' contract_id bdd word core_integer lean_terms lean_layout lean_places lean_expr lean_rank
add learn/minimize_command lmin_ json
add prove pv_ pretty
add learn/benchmark_command lbench_ json types typed times state library native runner cases values symbols fixture report \
    measure abi bands paired tune
add interp int_ big heap types code eval body sched world state builtin exec run admit
add learn/package lpkg_ snapshot publish
add learn/refine_command lref_ text rules admission trial harness measure output neighbors search native payload plain paths \
    guards pairs shared slots schedules fit repairs refine command
add learn '' real point history pool
add learn/bit_tree '' forest
hash() { if command -v sha256sum >/dev/null 2>&1; then sha256sum < "$1"; else shasum -a 256 < "$1"; fi | cut -c1-64; }
main=toolchain/learn/compare_command/package_main.mkt
mkdir "$out/bin" "$out/libexec"
cp -R "$stages" "$out/libexec/makoto"
installed=$(dirname "$(dirname "$stages")")/bin/kamotsu
if [ -x "$installed" ]; then
    { echo '#!/bin/sh'; printf "exec '%s' \"\$@\"\n" "$(printf '%s' "$installed" | sed "s/'/'\\\\''/g")"; } > "$out/bin/kamotsu"
    chmod +x "$out/bin/kamotsu"
fi
for path in "$out/libexec/makoto"/*; do echo "${path##*/} $(hash "$path")"; done > "$tmp/stages"
sh toolchain/recipe/archive.sh "$tmp/archive" --stages "$tmp/stages" "$main"
# The module names have no spaces.
# shellcheck disable=SC2086
sh toolchain/build-tool.sh "$compiler" "$main" "$out/bin/learn-compare" --embed "$tmp/archive" \
    --std "binary64 byte_index byte_writer bytes decimal directory file_buffer file_snapshot float_shortest fs git_tree hex json json_filter json_object json_order json_string json_text json_value little_endian path sha256 unicode utf8" -- $modules
