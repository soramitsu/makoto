#!/bin/sh
# Qualify Arm translations from local Sail builds against the parent model.
# Makoto reads the recipes, the generation record and the inventory of
# definitions, compares the instruction dispatch and prepares the local
# build. The instruction handlers, the continuous run and the corrected
# profile still need compiler_execution.py.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
compiler_source=d380f1f1990f292ebc5477c9a2a55cdcf7c1c8fe6185a1f400cd1b02eefed96f
compiler_reads=98e77c9cd278d1a351fbde92be11c3f637d77e7c4d3f560b0828b5e4f7c4b436
compiler_stock=ab457ba8338739e152a52cc057c2b1f256776736fba93196a8bc6d40ac839748
usage() {
    echo 'usage: compiler_execution.sh --controls --packet DIR --tests DIR'
    echo '       compiler_execution.sh --profile fixed|no-fold --packet DIR --tests DIR --build DIR'
    echo '           --gmp DIR --out DIR [--base DIR --dispatch DIR [--select inventory|dispatch|retail]]'
    echo 'The options --evidence and --archive and the corrected profile are those of compiler_execution.py.'
}
refuse() { usage >&2; echo "compiler_execution.sh: error: $1" >&2; exit 2; }
original() { "${PYTHON:-python3.12}" -OB "$here/compiler_execution.py" "$@"; }
# The Python driver takes every request that names one of these options.
controls='' select='' other=''
previous=''
for value do
    case $value in
    --help|-h) usage; exit 0 ;;
    --controls) controls=1 ;;
    --select=*) select=${value#*=} ;;
    --evidence|--evidence=*|--archive|--archive=*|--profile=corrected) other=1 ;;
    corrected) [ "$previous" != --profile ] || other=1 ;;
    esac
    [ "$previous" != --select ] || select=$value
    previous=$value
done
case $select in ''|inventory|dispatch) ;; *) other=1 ;; esac
if [ -z "$controls" ] && [ -n "$other" ]; then original "$@"; exit; fi

packet='' tests='' build='' base='' dispatch='' gmp='' out='' profile=''
while [ "$#" -gt 0 ]; do
    case $1 in
    --controls) shift; continue ;;
    --*=*) name=${1%%=*} value=${1#*=}; shift ;;
    --*) [ "$#" -gt 1 ] || refuse "expected a value for $1"; name=$1 value=$2; shift 2 ;;
    *) refuse "unexpected argument $1" ;;
    esac
    case $controls$name in
    1--packet|--packet) packet=$value ;;
    1--tests|--tests) tests=$value ;;
    --build) build=$value ;;
    --base) base=$value ;;
    --dispatch) dispatch=$value ;;
    --gmp) gmp=$value ;;
    --out) out=$value ;;
    --profile) profile=$value ;;
    --select) ;;
    *) refuse "unexpected argument $name" ;;
    esac
done
if [ -z "$packet" ] || [ -z "$tests" ]; then refuse '--packet and --tests are required'; fi
if [ -z "$controls" ]; then
    case $profile in fixed|no-fold) ;; *) refuse '--profile takes fixed or no-fold' ;; esac
    for value in "$build" "$gmp" "$out"; do
        [ -n "$value" ] || refuse 'supply --build, --gmp and --out'
    done
    if [ -n "$select$base$dispatch" ] && { [ -z "$base" ] || [ -z "$dispatch" ]; }; then
        refuse 'supply --base and --dispatch to inspect compiler inputs'
    fi
fi
. "$here/proof_host.sh"
. "$here/branch_host.sh"
. "$here/model_probe.sh"
. "$here/dispatch_host.sh"
proof_start
# macOS sh can end early with status 0. Only a finished run may succeed.
finished=
trap 'status=$?; rm -rf "$work"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT

# input OUTPUT FILE LIMIT SHA256 reads one file of the parent archives.
input() {
    branch_file "$1" "$2" "$3" "bad input ${2##*/}"
    branch_pinned "$1" "$4" "different bytes for ${2##*/}"
}

# recipe MODE OUTPUT rebuilds the compiler arguments from the parent record.
recipe() {
    proof_reader arm_sources
    "$reader" recipe "$1" "$(jq -er '.arm.commands[1]' "$work/prior")" >"$work/tmp/recipe" ||
        proof_die 'invalid Sail input or destination'
    jq -acRs '[splits("\\s+") | select(. != "")]' "$work/tmp/recipe" >"$2"
}

input "$work/prior" "$packet/toolchain/inputs.json" 1048576 "$compiler_source"
input "$work/reads" "$tests/report.json" 1048576 "$compiler_reads"
if [ -n "$controls" ]; then
    recipe fixed "$work/fixed"
    recipe no-fold "$work/no-fold"
    proof_call "$work/answer" compiler_inputs controls "$work/prior" "$work/reads" "$work/fixed" "$work/no-fold"
    cat "$work/answer"
    finished=yes
    exit 0
fi
recipe "$profile" "$work/flags"
proof_call "$work/identity" compiler_inputs verify "$profile" "$work/prior" "$work/reads" "$work/flags" "$build"
code=$build/arm-v9.4-a/c/armv9.c
branch_pinned "$code" "$(cat "$work/identity")" 'model changed'

# record JSON-FILE OUTPUT writes a report in the indented form.
record() {
    branch_canonical "$1" "$work/ordered"
    proof_reader sail_generation
    "$reader" report "$work/ordered" "$2" >/dev/null 2>&1 || proof_die 'invalid Sail input or destination'
}

# Build the observer for the certified model and run its reset cases.
compile() {
    gmp=$(CDPATH='' cd -- "$gmp" && pwd -P) || exit 1
    mkdir -- "$out" "$out/native" || exit 1
    out=$(CDPATH='' cd -- "$out" && pwd -P)
    folder=$out/native
    proof_reader sail_library
    SAIL_LIBRARY=$reader sh "$here/sail_library/stage.sh" "$packet/inputs/releases/sail-0.19.tbz" "$folder/lib" \
        >/dev/null || proof_die 'different bytes for sail-0.19.tbz or staging failure'
    cp "$code" "$folder/armv9.c"
    probe_runtime "$folder/lib" "$folder" regenerated
    proof_reader sail_snapshot
    "$reader" instrument "$folder/rts.c" >"$work/tmp/rts" || proof_die 'changed observation site'
    mv "$work/tmp/rts" "$folder/rts.c"
    "$reader" adapter "$folder/armv9.c" "$folder" || proof_die 'missing branch type'
    "$reader" continuous "$here" "$folder" || proof_die 'changed observation site'
    for path in "$folder"/*; do
        [ -d "$path" ] || printf '%s %s\n' "$(proof_archive digest "$path")" "${path##*/}"
    done >"$work/tmp/digests"
    jq -acRnS '[inputs | split(" ") | {(.[1]): .[0]}] | add' "$work/tmp/digests" >"$work/files"
    proof_call "$work/checked" compiler_views prepare "$profile" "$(cat "$work/identity")" \
        "$packet/native/continuous/build.json" "$work/files"
    echo "Compiling $(cat "$work/identity")"
    probe_object "$folder" "$folder/armv9.c" "$gmp"
    (
        cd "$folder" || exit 1
        clang -I "$gmp/include" -DHAVE_SETCONFIG -DMAKOTO_SAIL_TRACE -DMAKOTO_SAIL_CONTINUOUS \
            -O2 -o "$folder/sail-steps" vector_sail.c armv9.o elf.c rts.c sail.c sail_failure.c \
            sail_config.c cJSON.c -L "$gmp/lib" -lgmp -lz
    ) || exit 1
    jq -acS --arg object "$(proof_archive digest "$folder/armv9.o")" \
        --arg program "$(proof_archive digest "$folder/sail-steps")" \
        '{inputs: ., object_sha256: $object, executable_sha256: $program}' "$work/checked" >"$work/proof"
    record "$work/proof" "$out/build.json"
    sh "$here/thumb_reset.sh" --model "$folder/armv9.c" --object "$folder/armv9.o" --runtime "$folder/lib" \
        --gmp "$gmp" --clang /usr/bin/clang --output "$out/thumb" >"$work/reset" || exit 1
    echo "Reset observations $(cat "$work/reset")"
}
if [ -z "$dispatch" ]; then
    compile
    finished=yes
    exit 0
fi
if [ -z "$select" ] || [ ! -d "$out" ]; then mkdir -- "$out" || exit 1; fi

# Compare the decoders of the certified model with the Sail source and the
# parent record. Then run every decoder entry in a C harness.
compare_dispatch() {
    dispatch_read "$work/parent" "$dispatch/report.json" 2097152 "$(dispatch_pin dispatch)"
    branch_attempt dispatch_arm "$packet"
    [ "$outcome" = 0 ] || proof_die 'invalid Sail input or destination'
    dispatch_source
    dispatch_generated "$code" "$work/c"
    proof_call "$work/stats" dispatch_tables compare "$work/source.json" "$work/c/model.json"
    proof_call "$work/files" dispatch_tables modules "$work/source.json" "$work/c/model.json"
    jq -c '.[0]' "$work/source.json" >"$work/tables"
    proof_call "$work/tmp/classes" dispatch_tables classification "$work/tables"
    jq -c --rawfile text "$work/tmp/classes" '.DispatchClassification = $text' "$work/files" >"$work/modules"
    proof_call "$work/tmp/hashes" compiler_views modules "$work/parent" "$work/stats" "$work/modules"
    echo "Matched $(jq length "$work/tmp/hashes") generated dispatch modules."
    probe_dispatch
    proof_call "$work/selected" compiler_views dispatch "$work/parent" "$work/stats" "$work/modules" \
        "$work/probe" "$code"
    record "$work/selected" "$out/dispatch.json"
}
probe_dispatch() {
    folder=$work/trial
    mkdir "$folder"
    branch_attempt dispatch_library "$packet" "$folder/lib"
    [ "$outcome" = 0 ] || proof_die 'different bytes for sail-0.19.tbz or staging failure'
    jq -c .library "$work/library.json" >"$work/tmp/library"
    proof_call "$work/tmp/reply" dispatch_trials runtime "$work/tmp/library"
    first=1
    while read -r name _; do
        [ -n "$first" ] || echo
        first=
        cat "$work/c/regions/$name"
    done <"$work/c/groups" >"$work/regions"
    proof_call "$folder/dispatch.c" dispatch_trials harness "$work/tables" "$code" "$work/regions"
    (
        cd "$folder" || exit 1
        clang -std=gnu11 -O0 -I "$gmp/include" -Ilib dispatch.c lib/sail.c -L "$gmp/lib" -lgmp -o probe
    ) || exit 1
    proof_call "$work/streams" dispatch_trials expected "$work/source.json" "$work/c/checked.json"
    dispatch_split "$work/streams" "$work/requests" "$work/responses" "$work/expected"
    (cd "$folder" && ./probe <"$work/requests" >"$work/observed") || proof_die 'the dispatch probe failed'
    proof_call "$work/tmp/reply" dispatch_trials check "$work/responses" "$work/observed"
    jq -acS --arg harness "$(proof_archive digest "$folder/dispatch.c")" \
        --arg requests "$(proof_archive digest "$work/requests")" \
        --arg responses "$(proof_archive digest "$work/observed")" \
        '. + {harness: $harness, requests: $requests, responses: $responses}' "$work/expected" >"$work/probe"
}
compare_inventory() {
    input "$work/stock" "$packet/toolchain/arm-v9.4-a/armv9.c" 536870912 "$compiler_stock"
    jq -eacS '.bindings // error("missing")' "$packet/arm64/replay/observations.json" >"$work/bindings" 2>/dev/null ||
        proof_die 'missing observation bindings'
    proof_call "$work/inventory" compiler_views inventory "$work/bindings" "$work/stock" "$code"
    jq -c .totals "$work/inventory" >"$work/totals"
    echo "Definitions compared to stock $(probe_text "$work/totals")"
    record "$work/inventory" "$out/inventory.json"
}
case $gmp in /*) ;; *) gmp=$PWD/$gmp ;; esac
[ "$select" = inventory ] || compare_dispatch
# The readers of the instruction handlers are not ported.
[ -n "$select" ] || original --select retail --profile "$profile" --packet "$packet" --tests "$tests" --build "$build" \
    --base "$base" --dispatch "$dispatch" --gmp "$gmp" --out "$out" || exit 1
[ "$select" = dispatch ] || compare_inventory
finished=yes
