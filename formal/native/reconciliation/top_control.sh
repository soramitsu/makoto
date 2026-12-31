#!/bin/sh
# Extract the pinned Arm Sail and generated C wrappers and recheck the
# theorems. The native readers own the parsed trees, controls and reports.
# This file selects inputs and launches Clang and Lean.
set -efu
# Bash keeps set -e in command substitutions only in POSIX mode.
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
# shellcheck source=formal/native/reconciliation/proof_host.sh
. "$here/proof_host.sh"
# shellcheck source=formal/native/reconciliation/step_host.sh
. "$here/step_host.sh"

usage() {
    cat <<'END'
usage: top_control.sh --arm DIR --model FILE --lean-bin DIR --output NEW_DIRECTORY
                      [--corrected]
                      [--native-runtime DIR --gmp PREFIX --clang PATH | --native-trace FILE]

  --arm             Arm v9.4-A tree with src/
  --model           fresh uncompressed armv9.c
  --lean-bin        directory with lean and leanchecker
  --output          new evidence directory
  --corrected       also prove and probe a separate two-edit private copy
  --native-runtime  Sail runtime lib/ for a fresh scripted probe
  --native-trace    only recheck recorded script observations
  --gmp             prefix with include/ and lib/
  --clang           host C compiler
END
}
invalid() { usage >&2; exit 2; }
arm='' model='' bin='' output='' corrected='' runtime='' trace='' gmp='' clang=''
while [ "$#" -gt 0 ]; do
    case "$1" in
        --help|-h) usage; exit 0 ;;
        --corrected) corrected=1; shift; continue ;;
        --*=*) option=${1%%=*} value=${1#*=}; shift ;;
        --*) [ "$#" -ge 2 ] || invalid; option=$1 value=$2; shift 2 ;;
        *) invalid ;;
    esac
    case "$option" in
        --arm) arm=$value ;;
        --model) model=$value ;;
        --lean-bin) bin=$value ;;
        --output) output=$value ;;
        --native-runtime) runtime=$value ;;
        --native-trace) trace=$value ;;
        --gmp) gmp=$value ;;
        --clang) clang=$value ;;
        *) invalid ;;
    esac
done
if [ -z "$arm" ] || [ -z "$model" ] || [ -z "$bin" ] || [ -z "$output" ]; then invalid; fi
[ -z "$runtime" ] || [ -z "$trace" ] || invalid
if [ -n "$runtime" ]; then
    if [ -z "$gmp" ] || [ -z "$clang" ]; then proof_die 'native probe requires --gmp and --clang'; fi
fi

step_start
arm=$(step_folder "$arm")
lean=$(step_folder "$bin")
model=$(step_folder "$(dirname "$model")")/$(basename "$model")
if [ -n "$runtime" ]; then
    runtime=$(step_folder "$runtime")
    gmp=$(step_folder "$gmp")
    clang=$(step_folder "$(dirname "$clang")")/$(basename "$clang")
fi
if [ -n "$trace" ]; then trace=$(step_folder "$(dirname "$trace")")/$(basename "$trace"); fi
plan=$here/step_control/plan.json
step_inputs
step_new "$output"

# The packet of the first program: trees, bindings, spans and controls.
step_control compare "$plan" "$arm/src" "$model" "$out" "$work/data"
step_judged "$out/controls.json"
for file in TopControl.lean TopPaths.lean TopRepair.lean TopDepth.lean top_depth.json \
            top_probe.h top_control.sh step_host.sh proof_host.sh; do
    cp "$here/$file" "$out/$file"
done
step_copy step_control top_probes wrapper_repair
extra='[]'
mkdir "$work/bad"
printf 'wrong A64 callee' >"$work/bad/0.label"
mv "$work/data/negative.lean" "$work/bad/0"
negatives=1
if [ -n "$runtime" ] && [ -z "$corrected" ]; then
    # The probe is made from the bytes that were compared.
    current=$work/data/model.c
    step_pin "$model" "$(proof_value "$plan" /model)" "$current"
fi
if [ -n "$corrected" ]; then
    # Apply the two edits to a private copy and prove all fourteen trees.
    step_emission "$model" "$out/correction.patch" "$work/data/model.c"
    current=$work/data/model.c
    step_read "$work/data/both.c" wrapper_repair both "$repair" "$work/data/repair.c"
    mkdir "$work/data/fixed"
    step_control corrected "$plan" "$model" "$work/data/both.c" "$work/data/fixed" "$current" "$out"
    step_read "$out/TopCorrected.lean" wrapper_repair corrected "$repair" "$work/data/sail-graph.json" \
        "$work/data/fixed/graph.json" "$here/wrapper_repair/corrected.lean.in"
    for case in 'rethrow width left at four' 'width unmatched exception still falls through'; do
        edit=${case%% *}
        step_read "$work/data/$edit.c" wrapper_repair "$edit" "$repair" "$work/data/repair.c"
        mkdir "$work/data/$edit"
        step_control corrected "$plan" "$model" "$work/data/$edit.c" "$work/data/$edit"
        step_read "$work/bad/$negatives" wrapper_repair rollback "$repair" "$work/data/sail-graph.json" \
            "$work/data/$edit/graph.json" "$here/wrapper_repair/corrected.lean.in"
        printf '%s' "${case#* }" >"$work/bad/$negatives.label"
        negatives=$((negatives + 1))
    done
fi
profile=generated
[ -z "$corrected" ] || profile=corrected
if [ -n "$runtime" ]; then
    # Replace the 41 callbacks by scripted ones and run every scenario.
    probe=$work/data/probe
    mkdir "$probe"
    step_runtime "$runtime" "$probe"
    cp "$here/top_probe.h" "$probe/"
    proof_call "$work/data/spans.json" step_control spans "$current"
    step_read "$work/data/patches.json" top_probes instrument "$probes" "$profile" \
        "$work/data/signatures.json" "$work/data/spans.json" "$current" "$probe/top_model.c"
    proof_call "$out/instrumentation.json" step_control indented "$work/data/patches.json"
    (
        CDPATH='' cd -- "$probe" || exit 1
        "$clang" -O0 -w -DHAVE_SETCONFIG -I "$gmp/include" -o probe top_model.c elf.c rts.c sail.c \
            sail_failure.c sail_config.c cJSON.c -L "$gmp/lib" -lgmp -lz || exit 1
        step_built probe
        ./probe >"$out/native.txt" 2>"$work/tmp/diagnostic"
    )
    if [ -s "$work/tmp/diagnostic" ]; then
        echo 'unexpected runtime diagnostic' >&2
        head -c 200 "$work/tmp/diagnostic" >&2
        exit 1
    fi
    step_sum "$work/tmp/trace" "$out/native.txt"
    step_sum "$work/tmp/instrumented" "$probe/top_model.c"
    step_compiler "$work/tmp/compiler"
    proof_call "$work/tmp/declarations" proof_archive get "$work/data/patches.json" /declarations
    proof_call "$work/tmp/callbacks" proof_archive count "$work/tmp/declarations"
    set -- callbacks "$work/tmp/callbacks" runtime "$work/runtime.json" \
        model_with_callbacks "$work/tmp/instrumented" trace "$work/tmp/trace" compiler "$work/tmp/compiler"
elif [ -n "$trace" ]; then
    cp "$trace" "$out/native.txt"
    step_sum "$work/tmp/trace" "$out/native.txt"
    step_quote "$work/tmp/mode" 'read supplied observations only'
    set -- trace "$work/tmp/trace" mode "$work/tmp/mode"
fi
if [ -n "$runtime$trace" ]; then
    step_read "$work/data/witnesses.json" top_probes witnesses "$probes" "$profile" "$out/native.txt"
    proof_call "$out/TopProbe.lean" proof_archive text "$work/data/witnesses.json" /0
    extra=$(step_ask get "$work/data/witnesses.json" /1)
    printf 'changed native SError payload' >"$work/bad/$negatives.label"
    step_read "$work/bad/$negatives" top_probes wrong-payload "$out/TopProbe.lean"
    negatives=$((negatives + 1))
    printf '%s' "$extra" >"$work/tmp/extra"
    proof_call "$work/tmp/observations" proof_archive count "$work/tmp/extra"
    grep -c '^event ' "$out/native.txt" >"$work/tmp/events" || :
    grep -c '^attempt ' "$out/native.txt" >"$work/tmp/attempts" || :
    proof_call "$work/data/native.json" proof_archive object "$@" observations "$work/tmp/observations" \
        events "$work/tmp/events" attempts "$work/tmp/attempts"
fi

# Compile each module, check its export and read back the axioms.
modules='TopControl TopWrappers TopPaths'
proof_call "$work/tmp/names0" proof_archive get "$plan" /theorems
set -- "$work/tmp/names0"
if [ -n "$corrected" ]; then
    modules="$modules TopRepair TopCorrected TopDepth"
    proof_call "$work/tmp/names1" proof_archive get "$repair" /theorems
    step_pin "$here/top_depth.json" 273c0f96efd4fe475ead75c35a25853c49132020f62a7c66d2812fc786c0888a
    proof_call "$work/tmp/names2" proof_archive get "$here/top_depth.json" /theorems
    set -- "$@" "$work/tmp/names1" "$work/tmp/names2"
fi
if [ "$extra" != '[]' ]; then
    modules="$modules TopProbe"
    set -- "$@" "$work/tmp/extra"
fi
proof_call "$work/data/names.json" step_control joined "$@"
proof_call "$out/TopAxioms.lean" step_control queries \
    "${modules##* }" NiuePay.TopControl. "$work/data/names.json"
step_transcript log
step_version
# The module names contain no spaces.
# shellcheck disable=SC2086
step_modules $modules
step_lean pass TopAxioms.lean
proof_call "$work/data/axioms.json" step_control ledger "$out/TopAxioms.lean" "$log" \
    'unexpected axiom output ' 'extra axiom ' 'incomplete proof ledger'
i=0
while [ "$i" -lt "$negatives" ]; do
    cp "$work/bad/$i" "$out/TopBad.lean"
    step_lean false TopBad.lean
    rm "$out/TopBad.lean"
    i=$((i + 1))
done
step_objects

step_quote "$work/tmp/lean" "$version"
# shellcheck disable=SC2086
step_list $modules >"$work/tmp/modules"
i=0
set --
while [ "$i" -lt "$negatives" ]; do
    set -- "$@" "$work/bad/$i.label"
    i=$((i + 1))
done
proof_call "$work/tmp/negative" proof_archive strings "$@"
proof_call "$work/data/proof.json" proof_archive object lean "$work/tmp/lean" modules "$work/tmp/modules" \
    axioms "$work/data/axioms.json" negative "$work/tmp/negative"
set -- proof "$work/data/proof.json"
[ -z "$corrected" ] || set -- "$@" corrected "$work/data/fixed/corrected.json"
[ -z "$runtime$trace" ] || set -- "$@" native "$work/data/native.json"
proof_call "$work/data/more.json" proof_archive object "$@"
proof_call "$work/data/report.json" proof_archive overlay "$work/data/summary.json" "$work/data/more.json"
wrappers=$(step_ask get "$work/data/summary.json" /wrappers)
signatures=$(step_ask get "$work/data/summary.json" /signatures)
controls=$(step_ask get "$work/data/summary.json" /controls)
observations=0
[ "$extra" = '[]' ] || observations=$(cat "$work/tmp/observations")
checks=$(step_count "$work/data/axioms.json")
step_control report "$out" "$work/data/report.json"
printf '%s wrappers, %s C signatures, %s source/C controls, %s native observations, %s proof checks\n' \
    "$wrappers" "$signatures" "$controls" "$observations" "$checks"
finished=yes
