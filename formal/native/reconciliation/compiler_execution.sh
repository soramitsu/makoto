#!/bin/sh
# Qualify Arm translations from local Sail builds against the parent model.
# Makoto reads the recipes, the generation record and the inventory of
# definitions, compares the instruction dispatch and handlers, prepares the
# local build and checks a continuous run of it. The corrected profile
# repairs the parent model instead of reading a new translation.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
compiler_source=d380f1f1990f292ebc5477c9a2a55cdcf7c1c8fe6185a1f400cd1b02eefed96f
compiler_reads=98e77c9cd278d1a351fbde92be11c3f637d77e7c4d3f560b0828b5e4f7c4b436
compiler_stock=ab457ba8338739e152a52cc057c2b1f256776736fba93196a8bc6d40ac839748
usage() {
    echo 'usage: compiler_execution.sh --controls --packet DIR --tests DIR'
    echo '       compiler_execution.sh --profile fixed|no-fold --packet DIR --tests DIR --build DIR'
    echo '           --gmp DIR --out NEW-DIR [--evidence DIR [--unicorn-sdk DIR]]'
    echo '       compiler_execution.sh --profile fixed|no-fold --packet DIR --tests DIR --build DIR'
    echo '           --gmp DIR --out DIR --base DIR --dispatch DIR [--select inventory|dispatch|retail]'
    echo '       compiler_execution.sh --profile corrected --packet DIR --evidence DIR [--unicorn-sdk DIR]'
    echo '           (--gmp DIR --out NEW-DIR | --archive DIR)'
    echo 'The Unicorn folder holds include and lib. It can also be set in UNICORN_SDK.'
}
refuse() { usage >&2; echo "compiler_execution.sh: error: $1" >&2; exit 2; }
controls=''
for value do
    case $value in
    --help|-h) usage; exit 0 ;;
    --controls) controls=1 ;;
    esac
done

packet='' tests='' build='' base='' dispatch='' gmp='' out='' profile='' select='' evidence='' archive=''
sdk=${UNICORN_SDK:-}
while [ "$#" -gt 0 ]; do
    case $1 in
    --controls) shift; continue ;;
    --*=*) name=${1%%=*} value=${1#*=}; shift ;;
    --*) [ "$#" -gt 1 ] || refuse "expected a value for $1"; name=$1 value=$2; shift 2 ;;
    *) refuse "unexpected argument $1" ;;
    esac
    [ -n "$value" ] || refuse "expected a value for $name"
    case $controls$name in
    1--packet|--packet) packet=$value ;;
    1--tests|--tests) tests=$value ;;
    --build) build=$value ;;
    --base) base=$value ;;
    --dispatch) dispatch=$value ;;
    --gmp) gmp=$value ;;
    --out) out=$value ;;
    --profile) profile=$value ;;
    --select) select=$value ;;
    --evidence) evidence=$value ;;
    --archive) archive=$value ;;
    --unicorn-sdk) sdk=$value ;;
    *) refuse "unexpected argument $name" ;;
    esac
done
[ -n "$packet" ] || refuse '--packet and --tests are required'
if [ -n "$controls" ]; then
    [ -n "$tests" ] || refuse '--packet and --tests are required'
else
    case $profile in fixed|no-fold|corrected) ;; *) refuse '--profile takes fixed, no-fold or corrected' ;; esac
    case $select in ''|inventory|dispatch|retail) ;; *) refuse '--select takes inventory, dispatch or retail' ;; esac
    if [ -n "$out" ] && [ -n "$archive" ]; then refuse 'choose --out or --archive'; fi
    [ -n "$out$archive" ] || refuse 'choose --out or --archive'
    if [ -n "$out" ] && [ -z "$gmp" ]; then refuse 'supply --gmp for local execution'; fi
    if [ "$profile" = corrected ]; then
        if [ -z "$evidence" ] || [ -n "$build$tests$dispatch" ]; then
            refuse 'use --evidence with the corrected profile and omit --build, --tests and --dispatch'
        fi
    elif [ -n "$archive" ] || [ -z "$build" ] || [ -z "$tests" ]; then
        refuse 'supply --build, --tests and --out for compiler variants'
    fi
    if [ -n "$dispatch" ] && { [ -z "$base" ] || [ -n "$evidence" ]; }; then
        refuse 'supply --base with --dispatch and run --evidence separately'
    fi
    if [ -z "$dispatch" ] && [ -n "$select$base" ]; then refuse 'supply --dispatch to inspect compiler inputs'; fi
    if [ -n "$evidence" ] && [ -z "$sdk" ]; then refuse 'supply --unicorn-sdk or UNICORN_SDK with --evidence'; fi
fi
. "$here/proof_host.sh"
. "$here/branch_host.sh"
. "$here/model_probe.sh"
. "$here/dispatch_host.sh"
. "$here/regenerated_host.sh"
. "$here/handler_host.sh"
. "$here/step_host.sh"
if [ -n "$evidence" ]; then
    absolute() { case $1 in /*) echo "$1" ;; *) echo "$PWD/$1" ;; esac; }
    evidence=$(absolute "$evidence")
    sdk=$(absolute "$sdk")
    . "$here/segment_host.sh"
    . "$here/retail_host.sh"
fi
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
    command=$(jq -er '.arm.commands[1]' "$work/prior") || proof_die 'missing compiler recipe'
    "$reader" recipe "$1" "$command" >"$work/tmp/recipe" ||
        proof_die 'invalid Sail input or destination'
    probe_written 'no answer from arm_sources' "$work/tmp/recipe"
    jq -acRs '[splits("\\s+") | select(. != "")]' "$work/tmp/recipe" >"$2"
}

# record JSON-FILE OUTPUT writes a report in the indented form.
record() {
    branch_canonical "$1" "$work/ordered"
    proof_reader sail_generation
    "$reader" report "$work/ordered" "$2" >/dev/null 2>&1 || proof_die 'invalid Sail input or destination'
    probe_written 'no report from sail_generation' "$2"
}

# build_observer CODE FOLDER compiles a model with the step observer. An
# optional third argument is the patch that made the model.
build_observer() {
    folder=$2
    proof_reader sail_library
    SAIL_LIBRARY=$reader sh "$here/sail_library/stage.sh" "$packet/inputs/releases/sail-0.19.tbz" "$folder/lib" \
        >"$work/reply" || proof_die 'different bytes for sail-0.19.tbz or staging failure'
    [ -s "$work/reply" ] || proof_die 'no answer from sail_library'
    cp "$1" "$folder/armv9.c"
    probe_observer "$folder" "$folder/lib" regenerated continuous
    probe_digests "$folder" "$work/files"
    proof_call "$work/checked" compiler_views prepare "$profile" "$identity" \
        "$packet/native/continuous/build.json" "$work/files"
    echo "Compiling $identity"
    probe_object "$folder" "$folder/armv9.c" "$gmp"
    probe_steps "$folder" "$gmp" continuous || exit 1
    patch=''
    if [ "$#" = 3 ]; then patch=$(probe_digest "$3") || exit 1; fi
    object=$(probe_digest "$folder/armv9.o") || exit 1
    program=$(probe_digest "$folder/sail-steps") || exit 1
    jq -acS --arg object "$object" --arg program "$program" --arg patch "$patch" \
        '{inputs: ., object_sha256: $object, executable_sha256: $program}
         + if $patch == "" then {} else {patch: $patch} end' "$work/checked" >"$work/proof"
    record "$work/proof" "$out/build.json"
}

# continuous FOLDER runs the program in FOLDER, unless a saved run is
# checked, and compares the run with the parent report.
continuous() {
    retail_trial "$evidence"
    if [ -n "$out" ]; then
        echo 'Continuous execution'
        retail_execute "$1/sail-steps" "$out/run" continuous 1
    fi
    echo '{}' >"$work/none"
    retail_verify "$out$archive/run" continuous regenerated "$work/none" "$work/trace"
    retail_versions regenerated "$work/versions"
    set -- "$profile" "$identity" "$packet/native/continuous/report.json" "$work/versions" "$work/trace"
    if [ -n "$out" ]; then
        proof_call "$work/report" compiler_views observed "$@"
        record "$work/report" "$out/report.json"
    else
        proof_call "$work/report" compiler_views replay "$@" "$archive/report.json"
    fi
    jq -r '"Matched \(.steps) retired steps and \(.packet_bytes) bytes. Final PC 0x340000000"' "$work/trace"
}

if [ "$profile" = corrected ]; then
    identity=$(jq -ejr .model "$here/wrapper_repair/plan.json")
    if [ -n "$archive" ]; then
        archive=$(CDPATH='' cd -- "$archive" && pwd -P)
        continuous ''
        finished=yes
        exit 0
    fi
    gmp=$(CDPATH='' cd -- "$gmp" && pwd -P)
    probe_model "$packet/toolchain/arm-v9.4-a/armv9.c" "$work/original.c" regenerated
    step_emission "$work/original.c" "$work/correction.patch" "$work/corrected.c"
    rm "$work/original.c"
    mkdir -- "$out" "$work/native"
    out=$(CDPATH='' cd -- "$out" && pwd -P)
    build_observer "$work/corrected.c" "$work/native" "$work/correction.patch"
    rm "$work/corrected.c"
    continuous "$work/native"
    finished=yes
    exit 0
fi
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
identity=$(cat "$work/identity")
branch_pinned "$code" "$identity" 'model changed'

# Build the observer for the certified model and run its reset cases.
compile() {
    gmp=$(CDPATH='' cd -- "$gmp" && pwd -P) || exit 1
    mkdir -- "$out" "$out/native" || exit 1
    out=$(CDPATH='' cd -- "$out" && pwd -P)
    build_observer "$code" "$out/native"
    sh "$here/thumb_reset.sh" --model "$folder/armv9.c" --object "$folder/armv9.o" --runtime "$folder/lib" \
        --gmp "$gmp" --clang /usr/bin/clang --output "$out/thumb" >"$work/reset" || exit 1
    probe_written 'no answer from thumb_reset.sh' "$work/reset"
    printf 'Reset observations '
    cat "$work/reset"
}
if [ -z "$dispatch" ]; then
    compile
    if [ -n "$evidence" ]; then continuous "$out/native"; fi
    finished=yes
    exit 0
fi
if [ -z "$select" ] || [ ! -d "$out" ]; then mkdir -- "$out" || exit 1; fi

# Compare the decoders of the certified model with the Sail source and the
# parent record. Then run every decoder entry in a C harness.
compare_dispatch() {
    pin=$(dispatch_pin dispatch) || exit 1
    dispatch_read "$work/parent" "$dispatch/report.json" 2097152 "$pin"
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
    total=$(jq length "$work/tmp/hashes") || exit 1
    echo "Matched $total generated dispatch modules."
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
    probe_written 'the dispatch probe printed nothing' "$work/observed"
    proof_call "$work/tmp/reply" dispatch_trials check "$work/responses" "$work/observed"
    harness=$(probe_digest "$folder/dispatch.c") || exit 1
    requests=$(probe_digest "$work/requests") || exit 1
    responses=$(probe_digest "$work/observed") || exit 1
    jq -acS --arg harness "$harness" --arg requests "$requests" --arg responses "$responses" \
        '. + {harness: $harness, requests: $requests, responses: $responses}' "$work/expected" >"$work/probe"
}
# Repeat the symbolic readers of the handlers with the parent record.
compare_retail() {
    : >"$work/cells"
    if [ "$profile" = no-fold ]; then handler_scope "$packet/inputs/releases/sail-0.19.tbz" "$code"; fi
    projection_handlers "$base" "$packet/inputs/new/arm-v9.4-a" "$code" "$identity" 1 "$work/handlers"
    proof_call "$work/retail" compiler_views exports "$packet/arm64/handler-new.json" "$work/handlers"
    branch_canonical "$work/retail" "$out/handlers.json"
}
compare_inventory() {
    input "$work/stock" "$packet/toolchain/arm-v9.4-a/armv9.c" 536870912 "$compiler_stock"
    jq -eacS '.bindings // error("missing")' "$packet/arm64/replay/observations.json" >"$work/bindings" 2>/dev/null ||
        proof_die 'missing observation bindings'
    proof_call "$work/inventory" compiler_views inventory "$work/bindings" "$work/stock" "$code"
    jq -c .totals "$work/inventory" >"$work/totals"
    text=$(probe_text "$work/totals") || exit 1
    echo "Definitions compared to stock $text"
    record "$work/inventory" "$out/inventory.json"
}
case $gmp in /*) ;; *) gmp=$PWD/$gmp ;; esac
case $select in ''|dispatch) compare_dispatch ;; esac
case $select in ''|retail) compare_retail ;; esac
case $select in ''|inventory) compare_inventory ;; esac
finished=yes
