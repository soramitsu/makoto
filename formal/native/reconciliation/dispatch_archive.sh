#!/bin/sh
# Validate a dispatch and mixed-ownership evidence archive. The Makoto
# readers regenerate every proof input from the pinned sources. No saved
# code runs, and Lean and the C compiler are not started.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
# The packet host finds the S1 checks from the root of the checkout.
# shellcheck disable=SC2034
root=$(CDPATH='' cd -- "$here/../../.." && pwd -P)
# shellcheck source=proof_host.sh
. "$here/proof_host.sh"
# shellcheck source=step_host.sh
. "$here/step_host.sh"
# shellcheck source=dispatch_host.sh
. "$here/dispatch_host.sh"
# shellcheck source=packet_host.sh
. "$here/packet_host.sh"
usage() {
    cat <<'END'
usage: dispatch_archive.sh [--recordings ZIP] PACKET
       dispatch_archive.sh --condition DIR PACKET
       dispatch_archive.sh --variant DIR --model FILE PACKET

  --recordings ZIP  also check the identity of the continuous recordings
  --condition DIR   regenerate a recorded T16 condition archive
  --variant DIR     regenerate a recorded wrapper variant from the fixed Arm C model
END
}
bad() { usage >&2; printf 'dispatch_archive.sh: %s\n' "$*" >&2; exit 2; }
packet='' recordings='' condition='' variant='' model=''
while [ "$#" -gt 0 ]; do
    case $1 in
        -h|--help) usage; exit 0 ;;
        --*=*) option=${1%%=*} value=${1#*=}; shift ;;
        --*) [ "$#" -gt 1 ] || bad "$1 needs a value"; option=$1 value=$2; shift 2 ;;
        *) [ -z "$packet" ] && [ -n "$1" ] || bad "unexpected argument $1"; packet=$1; shift; continue ;;
    esac
    [ -n "$value" ] || bad "$option needs a value"
    case $option in
        --recordings) recordings=$value ;;
        --condition) condition=$value ;;
        --variant) variant=$value ;;
        --model) model=$value ;;
        *) bad "unknown option $option" ;;
    esac
done
[ -n "$packet" ] || bad 'supply the packet'
[ -z "$condition" ] || [ -z "$variant" ] || bad 'use one of --condition and --variant'
[ "${variant:+set}" = "${model:+set}" ] || bad 'use --model with --variant'
[ -z "$recordings" ] || [ -z "$condition$variant" ] || bad '--recordings requires a full packet'

pinned() { dispatch_pin "archive/$1"; }

# artifact OUTPUT DIRECTORY SHA256 [REPORT] checks a flat folder.
artifact() {
    dispatch_read "$1" "$2/${4:-report.json}" 2097152 "$3"
    jq -r '.files | to_entries[] | .value + " " + .key' "$1" >"$work/tmp/listed" || exit 1
    while IFS= read -r line; do
        name=${line#* }
        case $name in ''|.|..|*/*) proof_die "changed case file $name" ;; esac
        step_match "$2/$name" "${line%% *}" "changed case file $name"
    done <"$work/tmp/listed"
}

# The receipt readers check the files of an archive and the native readers
# of this checkout against the pinned lists.
receipt() { proof_call "$work/tmp/reply" wrapper_records "$@"; }
# depth MODE ARCHIVE FOLDER [CHECKOUT]. The reader also pins the drivers of
# this checkout that replay the archived proof. The files of a variant are
# read from a flat folder, so its caller names the checkout.
depth() {
    depth_mode=$1 depth_archive=$2 depth_folder=$3
    shift 3
    proof_call "$work/tmp/reply" wrapper_depth "$depth_mode" "$depth_folder/top_depth.json" \
        "$depth_archive" "$depth_folder" "$@"
}

texts() { # DIRECTORY SUFFIX NAME...: the files as one JSON object of texts
    texts_folder=$1 texts_suffix=$2
    shift 2
    : >"$work/tmp/texts"
    for name do
        jq -Rs --arg name "$name" '{($name): .}' "$texts_folder/$name$texts_suffix" >>"$work/tmp/texts" || exit 1
    done
    jq -cs add "$work/tmp/texts"
}

wrappers() {
    artifact "$work/tmp/raw" "$arm/wrappers/final-raw" "$(pinned raw)"
    artifact "$work/tmp/corrected" "$arm/wrappers/final-corrected" "$(pinned wrapper)"
    sh "$here/top_compare.sh" --raw "$arm/wrappers/final-raw" --corrected "$arm/wrappers/final-corrected" \
        --output "$work/comparison.json" || exit 1
    cmp -s "$work/comparison.json" "$arm/wrappers/comparison.json" || proof_die 'changed wrapper comparison'
}

# Derive both repaired models and the choices, goals and observations of the
# instruction width.
resets() {
    data=$work/resets
    mkdir "$data"
    plan=$here/thumb_trials/plan.json
    reset=$here/step_control/reset.json
    step_pin "$plan" 6351a12087a3f337139a274ce4818c7c55c09fb9890934d1adc431f02a39830b
    proof_json "$plan" /profiles >"$data/traces"
    artifact "$data/collection" "$arm/thumb/collection" "$(pinned collection)" collection.json
    artifact "$data/audit" "$arm/thumb/audit" "$(pinned observed)"
    jq -en --slurpfile report "$data/audit" --slurpfile traces "$data/traces" --arg collection "$(pinned collection)" \
        '$report[0].collection == $collection and $report[0].trace == $traces[0]' >/dev/null || proof_die 'reset inputs'
    depth control-archive "$arm/thumb/audit" "$here"
    jq -c .files "$data/audit" >"$data/files"
    receipt audit "$arm/thumb/audit" "$here" "$here/wrapper_records/readers.json" "$data/files"
    step_pin "$old/toolchain/arm-v9.4-a/armv9.c" "$(proof_value "$reset" /models/original)" "$data/original.c"
    step_emission "$data/original.c" "$data/wrapper.patch" "$data/wrapper.c"
    step_match "$data/wrapper.c" "$(proof_value "$reset" /models/wrapper)" 'wrong C identities'
    step_read "$data/packet" thumb_trials width "$data/wrapper.c"
    head -n 1 "$data/packet" >"$data/sites"
    tail -n +2 "$data/packet" >"$data/tail"
    step_control split "$data/tail" "$data/width.patch" "$data/extended.c"
    step_match "$data/extended.c" "$(proof_value "$reset" /models/extended)" 'wrong C identities'
    for name in wrapper.patch width.patch; do
        cmp -s "$arm/thumb/collection/$name" "$data/$name" || proof_die 'changed patches'
    done
    dispatch_same "$arm/thumb/collection/sites.json" "$data/sites" 'changed patches'
    set --
    for name in original wrapper extended; do
        step_read "$data/bodies" thumb_trials bodies "$data/$name.c"
        step_control split "$data/bodies" "$data/$name.a32" "$data/$name.rest"
        step_control split "$data/$name.rest" "$data/$name.a64" "$data/$name.pc"
        step_read "$data/$name.choices" thumb_width choices "$data/$name.c" "$data/$name.a32" \
            "$data/$name.a64" "$data/$name.pc"
        step_pin "$arm/thumb/collection/$name.json" "$(proof_value "$plan" "/profiles/$name")"
        set -- "$@" "$name" "$data/$name.choices"
    done
    proof_archive object "$@" >"$data/choices"
    proof_archive object original "$arm/thumb/collection/original.json" \
        wrapper "$arm/thumb/collection/wrapper.json" extended "$arm/thumb/collection/extended.json" >"$data/rows"
    step_read "$data/inputs" thumb_width emit "$plan" "$data/choices" "$data/rows"
    proof_value "$data/inputs" /cases >"$data/cases"
    cmp -s "$arm/thumb/audit/ThumbCases.lean" "$data/cases" || proof_die 'reset goals'
    proof_json "$data/inputs" /differences >"$data/differences"
    dispatch_same "$arm/thumb/audit/differences.json" "$data/differences" 'different reset observations'
    rm "$data/original.c" "$data/wrapper.c" "$data/extended.c"
    echo 'Matched all reset observations and proof inputs.'
}

# The steps of thumb_condition.sh before its reset trials. Each function
# takes the folder with the selected procedures and a prefix for its files.
gate_setup() {
    mkdir "$2.setup" || exit 3
    dispatch_output "$2.log" step_control setup "$1" "$2.setup"
    dispatch_call "$2.lean" thumb_predicates setup "$2.setup/programs.json"
}
gate_dispatch() {
    dispatch_call "$2.clauses" dispatch_clauses group T16 src/instrs32.sail "$1/instrs32.sail"
    dispatch_call "$2.unit" dispatch_decode unit T16 "$1/__DecodeT16"
    # A refusal of the archive reader is not a refusal of the edit.
    (
        dispatch_refusal=1
        dispatch_call "$2.rows" proof_archive get "$2.unit" /0
        dispatch_call "$2.pair" proof_archive array "$2.clauses" "$2.rows"
    ) || exit 1
    dispatch_call "$2.dispatch" thumb_predicates dispatch "$2.pair"
}
gate_definitions() { dispatch_call "$2.sail" step_control definitions "$1"; }
gate_values() {
    gate_definitions "$1" "$2"
    dispatch_call "$2.c" step_control procedures "$1"
    dispatch_call "$2.values" thumb_predicates values "$2.sail" "$2.c"
}
gate_sail() {
    gate_definitions "$1" "$2"
    dispatch_call "$1.matrix" thumb_predicates sail "$2.sail"
}
# Each edit must be refused or change the statement tree.
gate_controls() {
    proof_json "$plan" /controls >"$data/edits"
    total=$(dispatch_count "$data/edits")
    i=0
    : >"$data/verdicts"
    while [ "$i" -lt "$total" ]; do
        changed=$data/edit$i
        mkdir "$changed"
        title=$(step_control edit "$plan" "$i" "$data/gate" "$changed")
        name=$(proof_value "$data/edits" "/$i/1")
        [ -n "$title" ] && [ -n "$name" ] || proof_die "missing edit $i"
        for file in "$data/gate"/*; do [ -e "$changed/${file##*/}" ] || cp "$file" "$changed/"; done
        case $name in
            instrs32.sail) trial=gate_sail ;;
            __DecodeT16) trial=gate_dispatch ;;
            __DefaultCond|__SetThisInstrDetails) trial=gate_setup ;;
            *) trial=gate_values ;;
        esac
        if dispatch_trial "$changed.reason" "$trial" "$changed" "$changed.out"; then
            if [ "$trial" != gate_setup ] || dispatch_equal "$changed.out.lean" "$data/base.lean"; then
                proof_die "undetected edit $title"
            fi
            printf 'changed statement tree' >"$changed.reason"
        fi
        jq -Rs --arg title "$title" '{($title): rtrimstr("\n")}' "$changed.reason" >>"$data/verdicts"
        i=$((i + 1))
    done
    jq -cs add "$data/verdicts" >"$data/mutations"
}
# The files that the issued condition archive shares with this checkout.
condition_scripts='["thumb_condition.c","thumb_condition.py","ThumbCondition.lean","thumb_reset.py",
"top_control.py","top_lower.py","top_reader.py","decode_syntax.py","TopControl.lean",
"regenerated_tokens.py","regenerated_binding.py"]'

# condition PACKET ARCHIVE regenerates the statement trees, the predicate
# tables and the 224 reset claims.
condition() {
    data=$work/condition
    mkdir "$data" "$data/gate"
    plan=$here/step_control/condition.json
    dispatch_read "$data/saved" "$2/report.json" 4194304 "$(dispatch_pin condition)"
    receipt flat "$2" "$data/saved"
    depth control-archive "$2" "$here"
    jq -c .files "$data/saved" >"$data/files"
    printf '%s' "$condition_scripts" >"$data/scripts"
    receipt readers "$2" "$here" "$here/wrapper_records/readers.json" "$data/files" "$data/scripts"
    step_control gate "$plan" "$1/inputs/new/arm-v9.4-a/src" "$1/toolchain/arm-v9.4-a/armv9.c" "$data/gate"
    gate_setup "$data/gate" "$data/base"
    for side in fromSail fromC; do
        proof_call "$data/$side" thumb_predicates links "$data/base.setup/$side.json"
    done
    gate_values "$data/gate" "$data/base"
    gate_dispatch "$data/gate" "$data/base"
    step_pin "$2/observations.txt" "$(proof_value "$plan" /observations)"
    step_control certificate "$data/base.values" "$2/observations.txt" >"$data/observed"
    gate_controls
    jq -r 'keys_unsorted[]' "$data/gate/functions.json" >"$data/names"
    # The names of the procedures contain no spaces.
    # shellcheck disable=SC2046
    texts "$data/gate" '' $(cat "$data/names") >"$data/c"
    jq -cn --rawfile abi "$data/gate/thumb_abi.h" --rawfile setup "$data/base.lean" \
        --rawfile observed "$data/observed" --slurpfile c "$data/c" --slurpfile plan "$plan" \
        --slurpfile probes "$here/top_probes/abi.json" --slurpfile mutations "$data/mutations" \
        --slurpfile sail "$data/fromSail" --slurpfile native "$data/fromC" \
        --slurpfile dispatch "$data/base.dispatch" --slurpfile tables "$data/base.values" '
        {abi: $abi, c: $c[0], setup: $setup, observed: $observed, claims: $plan[0].theorems,
         native: {model: $plan[0].model, runtime: $probes[0].runtime}, mutations: $mutations[0],
         bindings: {sources: $plan[0].sources, fetch_links: {fromSail: $sail[0], fromC: $native[0]},
                    dispatch: $dispatch[0], tables: $tables[0]}}' >"$data/actual"
    receipt condition "$2" "$data/saved" "$data/actual"
    echo 'Regenerated 224 reset claims and the two condition tables from the pinned inputs.'
}

# Place the proof sources and the reader inputs that the issued variant
# shares with this checkout. The parsers of the archive are retired. Their
# digests and the readers that replaced them are in readers.json.
variant_inputs() { # ARCHIVE DIRECTORY
    proof_json "$here/top_depth.json" /modules >"$data/modules"
    for name in TopControl TopWrappers TopPaths TopRepair TopCorrected; do
        step_pin "$1/$name.lean" "$(proof_value "$data/modules" "/$name")" "$2/$name.lean"
    done
    step_pin "$here/TopDepth.lean" "$(proof_value "$plan" /depth)" "$2/TopDepth.lean"
    step_pin "$here/sail-runtime-reads.patch" "$(proof_value "$plan" /patch)" "$2/sail-runtime-reads.patch"
    for name in TopVariant.lean RuntimeWidth.lean RuntimeClasses.lean top_depth.json top_probe.h top_variant_probe.h; do
        cp "$here/$name" "$2/$name"
    done
    for file in top_probes/src/main.mkt top_probes/Kamotsu.toml top_probes/abi.json wrapper_repair/src/main.mkt \
                wrapper_repair/Kamotsu.toml wrapper_repair/plan.json; do
        cp "$here/$file" "$2/${file%%/*}.${file##*.}"
    done
    cp "$here/wrapper_repair/corrected.lean.in" "$2/wrapper_repair.lean.in"
}
classify() { # sail|c SIZE BODY OUTPUT
    if [ "$1" = sail ]; then
        dispatch_call "$4" exception_classes sail "$2" "$data/tags0" "$3"
    else
        dispatch_call "$data/class" step_control classifier "zAArch$2_ExceptionClass" "$3"
        dispatch_call "$4" exception_classes c "$2" "$data/tags1" "$data/class"
    fi
}
# Every edited classifier must be refused or read as different control.
class_controls() {
    proof_call "$data/class-edits" exception_classes edits "$fresh/c/zAArch32_ExceptionClass.c" \
        "$fresh/c/zAArch64_ExceptionClass.c"
    total=$(dispatch_count "$data/class-edits")
    i=0
    : >"$data/verdicts"
    while [ "$i" -lt "$total" ]; do
        title=$(proof_value "$data/class-edits" "/$i/0")
        name=$(proof_value "$data/class-edits" "/$i/1")
        [ -n "$title" ] && [ -n "$name" ] || proof_die "missing edit $i"
        dispatch_call "$data/changed.c" proof_archive text "$data/class-edits" "/$i/2"
        size=${name#zAArch}
        size=${size%%_*}
        if dispatch_trial "$data/reason" classify c "$size" "$data/changed.c" "$data/verdict"; then
            if dispatch_equal "$data/verdict" "$data/c$size"; then proof_die "undetected class mutation $title"; fi
            jq -cn --arg title "$title" --arg symbol "$name" \
                '{($title): {symbol: $symbol, changed_control_or_data: true}}' >>"$data/verdicts"
        else
            jq -cn --arg title "$title" --arg symbol "$name" --rawfile reason "$data/reason" \
                '{($title): {symbol: $symbol, reader_rejection: ($reason | rtrimstr("\n"))}}' >>"$data/verdicts"
        fi
        i=$((i + 1))
    done
    jq -cs add "$data/verdicts" >"$data/class-controls"
}

# variant PACKET ARCHIVE MODEL runs the wrapper readers again.
variant() {
    data=$work/variant
    fresh=$data/fresh
    mkdir "$data" "$data/depth" "$data/shared" "$fresh" "$data/probe"
    plan=$here/step_control/variant.json
    probes=$here/top_probes/abi.json
    dispatch_read "$data/saved" "$2/report.json" 4194304 "$(dispatch_pin variant)"
    receipt tree "$2" "$data/saved"
    step_pin "$3" "$(proof_value "$plan" /model)"
    variant_inputs "$2" "$data/shared"
    depth variant-archive "$2" "$data/shared" "$here"
    receipt prepared "$2" "$data/shared"
    classes=reconciliation/exception_classes
    mkdir -p "$data/classes/$classes"
    cp "$here/proof_host.sh" "$data/classes/reconciliation/proof_host.sh"
    [ ! -e "$here/../core_binding.py" ] || cp "$here/../core_binding.py" "$data/classes/core_binding.py"
    cp -R "$here/exception_classes/src" "$here/exception_classes/Kamotsu.toml" "$data/classes/$classes/"
    jq -c .files "$data/saved" >"$data/files"
    receipt variant-readers "$2" "$here" "$here/wrapper_records/readers.json" "$data/files"
    receipt class-readers "$2" "$data/classes" "$here/wrapper_records/readers.json" "$data/files"
    dispatch_library "$1" "$data/lib"
    step_runtime "$data/lib" "$data/probe"

    # Read both programs, the live helpers and the exception classifiers.
    base=$1/inputs/new/arm-v9.4-a/src
    step_control extract "$plan" "$base" "$data/lib" "$3" "$fresh" "$data"
    step_control failure "$data/zUnreachable.c" >"$data/unreachable"
    proof_call "$data/tags" exception_classes tags "$base/v8_base.sail" "$3" "$data/unreachable"
    proof_json "$data/tags" /0 >"$data/tags0"
    proof_json "$data/tags" /1 >"$data/tags1"
    for size in 32 64; do
        classify sail "$size" "$fresh/sail/AArch${size}_ExceptionClass.sail" "$data/sail$size"
        classify c "$size" "$fresh/c/zAArch${size}_ExceptionClass.c" "$data/c$size"
        proof_archive object sail "$data/sail$size" c "$data/c$size" >"$data/both$size"
    done
    proof_archive object zAArch32_ExceptionClass "$data/both32" zAArch64_ExceptionClass "$data/both64" >"$data/pairs"
    proof_call "$data/classes.lean" exception_classes lean "$data/pairs"
    step_control emission "$fresh" "$data/classes.lean" >"$data/emission"
    step_control controls "$plan" "$fresh" "$data/classes.lean" "$data"
    class_controls

    # Repeat the instrumentation and read both saved transcripts.
    step_control spans "$3" >"$data/spans"
    step_read "$data/patches" top_probes instrument "$probes" corrected "$data/signatures.json" "$data/spans" \
        "$3" "$data/top_model.c"
    sed '1,/int main(void)/s/int main(void)/static int wrapper_probe(void)/' "$here/top_probe.h" >"$data/header"
    if dispatch_equal "$here/top_probe.h" "$data/header"; then proof_die 'inactive edit int main\(void\)'; fi
    printf '\n#include "top_variant_probe.h"\n' >>"$data/header"
    step_pin "$2/native.txt" "$(proof_value "$plan" /wrapper_trace)"
    step_read "$data/witnesses" top_probes witnesses "$probes" corrected "$2/native.txt"
    proof_value "$data/witnesses" /0 >"$data/events"
    proof_json "$data/witnesses" /1 >"$data/names1"
    sed 's/import TopDepth/import TopVariant/g; s/inspect corrected /inspect patched /g' "$data/events" >"$data/scripted"
    step_read "$data/BadPayload.lean" top_probes wrong-payload "$data/scripted"
    step_pin "$2/live.txt" "$(proof_value "$plan" /width_trace)"
    step_control witnesses "$2/live.txt" "$data/names2" >"$data/live"
    proof_json "$plan" /theorems >"$data/names0"
    step_control joined "$data/names0" "$data/names1" "$data/names2" >"$data/claims"

    names=$(find "$fresh/sail" -name '*.sail' | sed 's,.*/,,;s,\.sail$,,')
    # The names of the procedures contain no spaces.
    # shellcheck disable=SC2086
    texts "$fresh/sail" .sail $names >"$data/sources"
    names=$(find "$fresh/c" -name '*.c' | sed 's,.*/,,;s,\.c$,,')
    # shellcheck disable=SC2086
    texts "$fresh/c" .c $names >"$data/emitted"
    texts "$data" .lean BadDivision BadRethrow BadPayload >"$data/negative"
    jq -cn --slurpfile plan "$plan" --slurpfile summary "$data/summary.json" --slurpfile sail "$data/sources" \
        --slurpfile c "$data/emitted" --slurpfile bindings "$fresh/bindings.json" \
        --slurpfile arithmetic "$fresh/arithmetic.json" --slurpfile trees "$fresh/trees.json" \
        --slurpfile tags "$data/tags" --slurpfile classes "$data/pairs" --slurpfile edits "$data/controls.json" \
        --slurpfile more "$data/class-controls" --rawfile emission "$data/emission" --slurpfile probes "$probes" \
        --arg instrumented "$(dispatch_sha "$data/top_model.c")" --slurpfile patches "$data/patches" \
        --rawfile header "$data/header" --rawfile probe "$data/scripted" --rawfile live "$data/live" \
        --slurpfile modules "$data/negative" --slurpfile claims "$data/claims" '
        {provenance: {model: $plan[0].model, compiler_patch: $plan[0].patch,
                      definitions_indexed: $summary[0].definitions_indexed},
         sail: $sail[0], c: $c[0], bindings: $bindings[0], arithmetic: $arithmetic[0], trees: $trees[0],
         classes: {tags: $tags[0], classifiers: $classes[0]}, edits: ($edits[0] + $more[0]), emission: $emission,
         native: {runtime: $probes[0].runtime, instrumented: $instrumented},
         patches: ($patches[0] + {header: $header}), probe: $probe, live: $live, modules: $modules[0],
         negative: ["BadDivision", "BadRethrow", "BadPayload"], claims: $claims[0]}' >"$data/actual"
    dispatch_sound
    receipt variant "$2" "$data/saved" "$data/actual"
    rm "$data/top_model.c"
    echo 'Reconstructed both wrapper trees, width and class helpers, native instrumentation and claims.'
}

# observations DIRECTORY PROFILE MODEL-SHA256 checks a continuous run.
observations() {
    dispatch_read "$work/build.json" "$1/build.json" 1048576
    jq -ec .inputs "$work/build.json" >"$work/tmp/inputs" || proof_die 'missing build inputs'
    proof_call "$work/tmp/reply" compiler_views prepare "$2" "$3" "$old/native/continuous/build.json" "$work/tmp/inputs"
    if [ "$2" = corrected ]; then
        expected=$(pinned corrected)
        step_match "$1/build.json" "$expected" 'different bytes for build.json'
        expected=$(jq -r '.patch // ""' "$work/build.json")
        step_match "$arm/thumb/collection/wrapper.patch" "$expected" 'different correction'
    fi
    proof_call "$work/tmp/saved" compiler_views saved "$2" "$3" "$old/native/continuous/report.json" "$1/report.json"
    echo "Matched $(jq .steps "$work/tmp/saved") retirements on $2"
}

# certify DIRECTORY PROFILE prints the digest of a certified translation.
certify() {
    dispatch_read "$work/prior" "$old/toolchain/inputs.json" 1048576 "$compiler_source"
    dispatch_read "$work/reads" "$arm/compiler/reads/report.json" 1048576 "$compiler_reads"
    recorded=$(jq -er '.arm.commands[1]' "$work/prior") || proof_die 'invalid Sail input or destination'
    (proof_call "$work/tmp/recipe" arm_sources recipe "$2" "$recorded") || proof_die 'invalid Sail input or destination'
    jq -acRs '[splits("\\s+") | select(. != "")]' "$work/tmp/recipe" >"$work/flags"
    proof_call "$work/tmp/identity" compiler_inputs verify "$2" "$work/prior" "$work/reads" "$work/flags" "$1"
    cat "$work/tmp/identity"
}
compiler_source=d380f1f1990f292ebc5477c9a2a55cdcf7c1c8fe6185a1f400cd1b02eefed96f
compiler_reads=98e77c9cd278d1a351fbde92be11c3f637d77e7c4d3f560b0828b5e4f7c4b436

# One digest covers the names and contents of all files of a profile.
compiler_files() {
    (
        CDPATH='' cd -- "$1" || exit 1
        [ -z "$(find . ! -type f ! -type d)" ] || proof_die 'unexpected link'
        find . -type f | sed 's,^\./,,'
    ) >"$work/tmp/listed" || exit 1
    : >"$work/tmp/rows"
    while IFS= read -r name; do
        jq -cn --arg name "$name" --arg digest "$(dispatch_sha "$1/$name")" '{($name): $digest}' >>"$work/tmp/rows"
    done <"$work/tmp/listed"
    dispatch_sound
    jq -acsS add "$work/tmp/rows" >"$work/tmp/digests"
    spaced=$(step_control spaced "$work/tmp/digests")
    printf '%s' "$spaced" >"$work/tmp/spaced"
    dispatch_sha "$work/tmp/spaced"
}

# The helpers of a translation without constant folding must have the
# definitions that the instruction reader assumes for them.
nofold() { # MODEL
    proof_call "$work/tmp/scope" reader_checks nofold "$1"
    [ "$(jq '.helpers | length' "$work/tmp/scope")" = 2 ] || proof_die 'invalid Core inputs'
    proof_call "$work/tmp/index" compiler_views index "$1"
    proof_call "$work/tmp/references" reader_checks references
    for number in 0 1; do
        jq -er --slurpfile scope "$work/tmp/scope" ".[\$scope[0].helpers[$number]] | \"\\(.[0]) \\(.[1])\"" \
            "$work/tmp/index" >"$work/tmp/span" || proof_die 'invalid Core inputs'
        read -r start stop <"$work/tmp/span"
        tail -c "+$((start + 1))" "$1" | head -c "$((stop - start))" >"$work/tmp/helper"
        jq -j ".[$number]" "$work/tmp/references" >"$work/tmp/reference"
        proof_call "$work/tmp/reply" compiler_views mapping "$work/tmp/reference" "$work/tmp/helper"
    done
    [ -d "$work/runtime" ] || dispatch_library "$old" "$work/runtime"
    proof_call "$work/tmp/reply" reader_checks runtime "$work/runtime/sail.c" "$work/runtime/sail.h"
}

# select_dispatch PROFILE MODEL reconstructs every generated proof input and
# the exact native request list of one translation.
select_dispatch() {
    dispatch_read "$work/stock.json" "$arm/dispatch/report.json" 2097152 "$(dispatch_pin dispatch)"
    dispatch_arm "$old"
    dispatch_source
    dispatch_generated "$2" "$work/$1"
    proof_call "$work/$1/stats" dispatch_tables compare "$work/source.json" "$work/$1/model.json"
    proof_call "$work/$1/files" dispatch_tables modules "$work/source.json" "$work/$1/model.json"
    dispatch_streams "$2" "$work/$1"
    proof_call "$work/tmp/classes" dispatch_tables classification "$work/tables.json"
    jq -c --rawfile text "$work/tmp/classes" '.DispatchClassification = $text' "$work/$1/files" >"$work/$1/modules"
    proof_call "$work/tmp/reply" compiler_views archived "$work/stock.json" "$work/$1/stats" "$work/$1/modules" \
        "$work/$1/probe.json" "$2" "$arm/compiler/$1/dispatch.json"
}

# qualify PROFILE CELLS BITS: the recorded files of one translation and its
# two kinds of static scratch storage.
qualify() {
    folder=$arm/compiler/$1
    actual=$(compiler_files "$folder")
    expected=$(pinned "$1")
    [ -n "$actual" ] && [ "$actual" = "$expected" ] || proof_die "unexpected $1 compiler files"
    identity=$(certify "$folder" "$1")
    code=$folder/arm-v9.4-a/c/armv9.c
    observations "$folder" "$1" "$identity"
    trace=$(proof_value "$here/thumb_trials/plan.json" /profiles/extended)
    dispatch_read "$work/tmp/traces" "$folder/thumb/observations.json" 1048576 "$trace"
    jq -c --arg source "$identity" --arg trace "$trace" --slurpfile build "$work/build.json" \
        --slurpfile plan "$here/thumb_trials/plan.json" '
        {source: $source, object: ($build[0].object_sha256 // error("missing object digest")), trace: $trace, profiles: ["extended"], trials: length,
         fields: ($plan[0].fields | length), steps: ([.[] | length - 1] | add)}' "$work/tmp/traces" >"$work/tmp/expected"
    dispatch_same "$folder/thumb/report.json" "$work/tmp/expected" 'unexpected reset results'
    [ "$1" != no-fold ] || nofold "$code"
    select_dispatch "$1" "$code"
    jq -en --slurpfile prior "$old/arm64/handler-new.json" --slurpfile saved "$folder/handlers.json" \
        --arg model "$identity" '$saved[0].model == $model and ($prior[0] | has("exports")) and $saved[0].exports == $prior[0].exports' >/dev/null ||
        proof_die 'different instruction proofs'
    jq -e --argjson cells "$2" --argjson bits "$3" '
        .scratch.static_cells == {sail_int: $cells, lbits: $bits} and .scratch.distinct_requests == 808 and
        .predicates == 288 and .transfers == 2560' "$folder/handlers.json" >/dev/null ||
        proof_die 'different static storage or memory checks'
    echo "Matched $1 emission, proofs and boot cases."
    packet_tool "$here/terminal_boot.sh" --matrix --packet "$old" --condition "$arm/thumb/condition" --profile "$1" \
        --archive "$folder"
}

# loans BUNDLE DIRECTORY replays the ownership proofs of the S1 audit.
# alone and both start a check with the bundle, or with the bundle and the
# combined packet. LEAD holds the options that select its stage.
alone() { # SCRIPT LEAD ARGUMENT...
    script=$1 lead=$2
    shift 2
    # The leading options contain no other spaces.
    # shellcheck disable=SC2086,SC2154
    packet_tool "$s1/$script.sh" $lead --bundle "$bundle" "$@"
}
both() { script=$1 lead=$2; shift 2; alone "$script" "$lead" --combined "$loans/combined" "$@"; }
loans() {
    bundle=$1 loans=$2
    prefix=$loans/rebase/observed.json.gz
    suffix=$loans/weights/observed.json.gz
    dispatch_read "$work/repeated.json" "$loans/repeated.json" 1048576 "$(pinned counter)"
    # packet_tool copies the output to this file.
    # shellcheck disable=SC2034
    packet_keep=$work/executions.json
    packet_tool "$s1/loan_counter.sh" "$loans/combined" --trace "$loans/rust.json"
    # shellcheck disable=SC2034
    packet_keep=
    jq -en --slurpfile seen "$work/executions.json" --slurpfile saved "$work/repeated.json" \
        '$seen[0] == ($saved[0] | del(.refused))' >/dev/null || proof_die 'wrong observed executions'
    both loan_machine '' --check-report "$loans/machine/loan-machine.json" --mutations
    dispatch_read "$work/claims.json" "$loans/claims/report.json" 1048576 "$(pinned claims)"
    expected=$(jq -r '.modules.LoanCounterClaims // ""' "$work/claims.json")
    step_match "$loans/claims/LoanCounterClaims.lean" "$expected" 'statement transport mismatch'
    both loan_counter_final '--stage direct' --trace "$loans/rust.json" --archive "$loans/loop"
    both loan_counter_final '--stage control' --trace "$loans/rust.json" --archive "$loans/control"
    both loan_counter_final '--stage nested' --nested "$loans/nested" --trace "$loans/nested-rust.json" \
        --archive "$loans/nested-proof"
    both loan_counter_rebase '' --observed "$prefix" --check-report "$loans/rebase/report.json"
    both loan_counter_rebase --stage=weights --rebase-observed "$prefix" --observed "$suffix" \
        --check-report "$loans/weights/report.json"
    for stage in vacancy inner; do
        both loan_counter_rebase "--stage=$stage" --observed "$suffix" --rebase-observed "$prefix" \
            --check-report "$loans/$stage/report.json"
    done
    both loan_counter_final '' --rebase "$prefix" --weights "$suffix" --archive "$loans/final"
    alone loan_nested_sparse '--stage claims' --nested "$loans/nested" --observed "$loans/nested-observed.json.gz" \
        --archive "$loans/nested-claims"
    both loan_nested_sparse '--stage binding' --nested "$loans/nested" --observed "$loans/nested-observed.json.gz" \
        --archive "$loans/binding"
    both loan_trace '' --trace "$loans/rust.json" --rebase "$prefix" --weights "$suffix" --nested "$loans/nested" \
        --nested-trace "$loans/nested-rust.json" --archive "$loans/traced"
    both loan_trace --stage=order --rebase "$prefix" --weights "$suffix" --nested "$loans/nested" \
        --archive "$loans/ordered"
    both loan_trace --stage=frame --rebase "$prefix" --weights "$suffix" --nested "$loans/nested" \
        --archive "$loans/frame"
    alone loan_lengths '' --artifacts "$loans" --check-report "$loans/lengths/report.json"
    alone loan_lengths --summaries --artifacts "$loans" --check-report "$loans/summaries/report.json"
    alone loan_nested_sparse '--stage flow' --dispatch "$loans" --archive "$loans/flow"
    alone loan_nested_sparse '' --dispatch "$loans" --archive "$loans/sparse"
    alone loan_lengths --forward --artifacts "$loans" --check-report "$loans/forward/report.json"
    alone loan_recognize --canonical --dispatch "$loans" --archive "$loans/canonical"
    alone loan_recognize --frames --dispatch "$loans" --archive "$loans/canonical-frames"
    alone loan_recognize --rules --dispatch "$loans" --archive "$loans/canonical-rules"
    alone loan_recognize '' --dispatch "$loans" --archive "$loans/recognize"
    alone loan_trace --stage=cold --dispatch "$loans" --archive "$loans/cold" --controls
}

# The complete packet, in the order of its dependencies.
full() {
    (proof_call "$work/tmp/reply" sail_archive files "$packet" "$here/../../..") ||
        proof_die 'invalid Sail input or destination'
    cat "$work/tmp/reply"
    arm=$packet/arm64
    old=$(packet_unpack "$packet/base.zip" "$(pinned sail)" "$work/old")
    earlier=$(packet_unpack "$old/base.zip" "$(pinned s1)" "$work/earlier")
    (proof_call "$work/tmp/reply" sail_archive generation "$old/toolchain") ||
        proof_die 'invalid Sail input or destination'
    wrappers
    resets
    condition "$old" "$arm/thumb/condition"
    sh "$here/security_replay.sh" --bundle "$arm/security/arm-security" >"$work/tmp/reply" || exit 1
    [ -s "$work/tmp/reply" ] || proof_die 'the security replay printed nothing'
    packet_tool "$here/runtime_reads.sh" --packet "$old" --archive "$arm/compiler/reads"
    packet_tool "$here/dispatch_audit.sh" "$old" --archive "$arm/dispatch"
    dispatch_read "$work/tmp/retail" "$arm/retail/report.json" 1048576 "$(pinned retail)"
    packet_tool "$here/dispatch_audit.sh" --retail --bundle "$earlier" --packet "$old" --dispatch "$arm/dispatch" \
        --archive "$arm/retail"
    observations "$arm/corrected" corrected "$(proof_value "$here/step_control/reset.json" /models/wrapper)"
    dispatch_read "$work/tmp/continuous" "$arm/continuous.json" 1048576 "$(pinned continuous)"
    [ -z "$recordings" ] ||
        packet_tool "$here/recording_identity.sh" --recordings "$recordings" --verify "$arm/continuous.json"
    qualify fixed 1194 489
    qualify no-fold 1214 509
    compiler=$arm/compiler
    fixed=$compiler/fixed/arm-v9.4-a/c/armv9.c
    formals=$compiler/formals/formals.json
    variant "$old" "$compiler/variant" "$fixed"
    packet_tool "$here/dispatch_audit.sh" --reset-faults --packet "$old" --reference "$arm/thumb/collection" --model "$fixed" \
        --build "$compiler/fixed/build.json" --archive "$compiler/pending"
    packet_tool "$here/dispatch_audit.sh" --linked --dispatch "$arm/dispatch" --wrappers "$compiler/variant" \
        --selection "$compiler/fixed/dispatch.json" --pending "$compiler/pending" --archive "$compiler/linked"
    packet_tool "$here/dispatch_audit.sh" --signatures --packet "$old" --model "$fixed" --archive "$compiler/formals"
    packet_tool "$here/dispatch_audit.sh" --bindings --packet "$old" --arm "$arm" --selection "$compiler/fixed/dispatch.json" \
        --formals "$formals" --archive "$compiler/bindings"
    packet_tool "$here/terminal_boot.sh" --edges --packet "$old" --model "$fixed" --formals "$formals" \
        --archive "$compiler/edges"
    packet_tool "$here/operand_proofs.sh" --run-formals --packet "$old" --model "$fixed" --archive "$compiler/execution-formals"
    packet_tool "$here/terminal_boot.sh" --calls --packet "$old" --arm "$arm" --archive "$compiler/terminal"
    packet_tool "$here/terminal_boot.sh" --packet "$old" --arm "$arm" --archive "$compiler/terminal-boot"
    packet_tool "$here/terminal_boot.sh" --retry --packet "$old" --arm "$arm" --archive "$compiler/retry"
    loans "$old/s1" "$packet/s1"
    echo 'Validated recorded data and regenerated inputs. No native executable or kernel run.'
}

dispatch_start
packet=$(dispatch_folder "$packet")
[ -z "$condition" ] || condition=$(dispatch_folder "$condition")
[ -z "$variant" ] || variant=$(dispatch_folder "$variant")
if [ -n "$condition" ]; then condition "$packet" "$condition"
elif [ -n "$variant" ]; then variant "$packet" "$variant" "$model"
else full
fi
dispatch_done
