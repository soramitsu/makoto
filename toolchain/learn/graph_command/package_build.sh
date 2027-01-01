#!/bin/sh
# Build the test program that learns one function of a package.
#   package_build.sh COMPILER NEW_DIRECTORY STAGES
# STAGES has the programs that `kamotsu` starts, libexec/makoto of an
# installation. NEW_DIRECTORY gets bin/learn-package and a copy of them.
set -eu
if [ "$#" != 3 ]; then echo "usage: package_build.sh COMPILER NEW_DIRECTORY STAGES" >&2; exit 2; fi
root=$(CDPATH='' cd "$(dirname "$0")/../../.." && pwd -P)
compiler=$(CDPATH='' cd "$(dirname "$1")" && pwd -P)/$(basename "$1")
stages=$(CDPATH='' cd "$3" && pwd -P)
mkdir "$2"
out=$(CDPATH='' cd "$2" && pwd -P)
cd "$root"
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-package.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
modules=
add() { # DIRECTORY PREFIX NAME ...
    prefix=toolchain/$1/$2
    shift 2
    for name do modules="$modules $prefix$name"; done
}
# Copy a module that shares its name with another one. Each further argument
# is a name that the copy uses and the name of that module here.
take() {
    from=$1 name=$2
    shift 2
    cp "toolchain/$from.mkt" "$tmp/$name.mkt"
    for pair do
        sed "s/\\([^A-Za-z_0-9:]\\)${pair%=*}::/\\1${pair#*=}::/g" "$tmp/$name.mkt" > "$tmp/next"
        mv "$tmp/next" "$tmp/$name.mkt"
    done
    modules="$modules $tmp/$name"
}
add core '' wire declarations execution specs
add image '' image core_ids core_types
add base '' diag
add syntax syn_ unicode codes ast lex check parse profile debug format
add validate val_ print diag types spec flow profile body records graph items
add front fr_ codes state big core body flow init calls gate derives fnvalues load env sema declare checks value pat \
    spec exec_val exec_synth exec_match exec_loans exec exec_drops exec_alloc bodies items records final intrinsics facts \
    program review package strict
add certify cert_ text names value toml digest semver codes schema report manifest files sources policy lock number \
    json inventory verdict ofuda
add sources src_ toml object git strict lock index graph solve fetch control
add cgen cg_ text files core types memo unit walk profile
add recipe rc_ target archive base screen units host provider macos elf linux pe win_services win_provider win_tools \
    windows native kept
add lean ln_ process measure toolchain
add wasm wasm_ vec fault num module body fuel load exec run generator files
add prove pv_ pretty
add commands cmd_ lessons report record replace graph help flags bundle needs settings inputs history tools approval \
    generate
add interp int_ big body code eval heap sched state types world builtin exec run admit
add release rel_ log core package profile assemble review windows
add driver dr_ table stage load prove tool speed build
add learn/evaluate_command leval_ types json pure
add learn/package lpkg_ snapshot publish options body
add learn/general '' distinct model ordered parameters write general_pool
add learn/extrema '' heap
add source-pinned/ed25519_dalek/src '' ed25519_dalek
add source-pinned/curve25519_dalek/src '' edwards
add source-pinned/ed25519/src '' ed25519
add norito-pinned/sha2/src '' sha512
add learn/minimize_command lmin_ wide shape json
add learn/numeric_command lnum_ read shape dynamic exact fit heads measure report rows text
add src '' lex
add learn '' emissions readout real
add learn/writers '' labels row_layout observe tree_input
add learn/records '' branches panel record_core emit
add learn/hidden_fold '' forest train
add learn/hidden_graph '' data network
add learn/sequence '' decoder encoder fit handoff heads sequence trials
add learn/stream '' count rows stream
add learn/stop '' guard stop terminal
add learn/predicate '' classify decision feedback predicate split
add learn/function '' deadline expressions full function ordering program rules
add learn/length '' gate
add learn/structured '' affine attributes beam scalar
add learn/dynamic '' element inputs layout columns
add learn/graph_command lgra_ text clip decision program handoff stream loop stop sequence units edges columns hidden \
    outputs feature graph dynamic records
add learn/structured_command lstr_ text rows model body tree scalar vector ranks outputs task json report inputs \
    forest observe fit ending decoder fits custom fold graphs train
add learn/refine_command lref_ rules text admission trial
add learn/compare_command lcmp_ align cases claim code contract control digest domain finite fusion induct laws lean \
    lean_body lean_hint lean_module lean_text load loops model order path predicate prove refine reserve rows sym symbolic \
    typed witness words
add learn/benchmark_command lbench_ cases json state times typed types
add learn/lookup_command llook_ signature
add learn/equivalence '' bdd contract_id core_integer lean_expr lean_layout lean_places lean_rank lean_terms word
add learn/geometry '' forms views
add learn/plane '' report
take learn/general/fit general_fit
take learn/general/network general_network fit=general_fit
take learn/general/tree general_tree
take learn/general/boosted boosted tree=general_tree
take learn/general/bounded bounded tree=general_tree
take learn/general/general_search general_search fit=general_fit network=general_network tree=general_tree
take learn/length/tree length_tree
take learn/length/graph graph_length search=hidden_search
take learn/hidden_graph/search hidden_search
hash() { if command -v sha256sum >/dev/null 2>&1; then sha256sum < "$1"; else shasum -a 256 < "$1"; fi | cut -c1-64; }
mkdir "$out/bin" "$out/libexec"
cp -R "$stages" "$out/libexec/makoto"
for path in "$out/libexec/makoto"/*; do echo "${path##*/} $(hash "$path")"; done > "$tmp/stages"
sh toolchain/recipe/archive.sh "$tmp/archive" --stages "$tmp/stages" toolchain/learn/graph_command/package_main.mkt
# The module names have no spaces.
# shellcheck disable=SC2086
sh toolchain/build-tool.sh "$compiler" toolchain/learn/graph_command/package_main.mkt "$out/bin/learn-package" --embed "$tmp/archive" \
    --std "binary64 byte_index byte_writer bytes decimal directory file_args file_buffer file_snapshot float_shortest fs git_tree hex json json_filter json_object json_order json_string json_text json_value little_endian makoto_digest path sha256 unicode utf8" -- $modules
