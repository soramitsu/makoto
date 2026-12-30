#!/bin/sh
# Extract the pinned Arm Sail and generated C wrappers and recheck the
# theorems. The native readers own the parsed trees, controls and reports.
# This file selects inputs and launches Clang and Lean.
set -efu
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
repair=$here/wrapper_repair/plan.json
probes=$here/top_probes/abi.json
step_pin "$repair" 14e6b953c59fccb835bb9c4074e69bd496c217a88583c8a642857d08ca5b6c33
step_pin "$probes" 094e9296af96fdfb11efa69fa45eb8a9d78c2abb57e45bcd9b5550736dbc6412
step_control agreement "$probes" "$repair"
step_new "$output"

# The packet of the first program: trees, bindings, spans and controls.
step_control compare "$plan" "$arm/src" "$model" "$out" "$work/data"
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
current=$model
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
    step_control spans "$current" >"$work/data/spans.json"
    step_read "$work/data/patches.json" top_probes instrument "$probes" "$profile" \
        "$work/data/signatures.json" "$work/data/spans.json" "$current" "$probe/top_model.c"
    step_control indented "$work/data/patches.json" >"$out/instrumentation.json"
    (
        CDPATH='' cd -- "$probe" || exit 1
        "$clang" -O0 -w -DHAVE_SETCONFIG -I "$gmp/include" -o probe top_model.c elf.c rts.c sail.c \
            sail_failure.c sail_config.c cJSON.c -L "$gmp/lib" -lgmp -lz || exit 1
        ./probe >"$out/native.txt" 2>"$work/tmp/diagnostic"
    )
    if [ -s "$work/tmp/diagnostic" ]; then
        echo 'unexpected runtime diagnostic' >&2
        head -c 200 "$work/tmp/diagnostic" >&2
        exit 1
    fi
    step_quote "$(step_digest "$out/native.txt")" >"$work/tmp/trace"
    step_quote "$(step_digest "$probe/top_model.c")" >"$work/tmp/instrumented"
    step_quote "$("$clang" --version | head -n 1)" >"$work/tmp/compiler"
    proof_json "$work/data/patches.json" /declarations >"$work/tmp/declarations"
    proof_archive count "$work/tmp/declarations" >"$work/tmp/callbacks"
    set -- callbacks "$work/tmp/callbacks" runtime "$work/runtime.json" \
        model_with_callbacks "$work/tmp/instrumented" trace "$work/tmp/trace" compiler "$work/tmp/compiler"
elif [ -n "$trace" ]; then
    cp "$trace" "$out/native.txt"
    step_quote "$(step_digest "$out/native.txt")" >"$work/tmp/trace"
    step_quote 'read supplied observations only' >"$work/tmp/mode"
    set -- trace "$work/tmp/trace" mode "$work/tmp/mode"
fi
if [ -n "$runtime$trace" ]; then
    step_read "$work/data/witnesses.json" top_probes witnesses "$probes" "$profile" "$out/native.txt"
    proof_value "$work/data/witnesses.json" /0 >"$out/TopProbe.lean"
    extra=$(proof_json "$work/data/witnesses.json" /1)
    printf 'changed native SError payload' >"$work/bad/$negatives.label"
    step_read "$work/bad/$negatives" top_probes wrong-payload "$out/TopProbe.lean"
    negatives=$((negatives + 1))
    printf '%s' "$extra" >"$work/tmp/extra"
    proof_archive count "$work/tmp/extra" >"$work/tmp/observations"
    grep -c '^event ' "$out/native.txt" >"$work/tmp/events" || :
    grep -c '^attempt ' "$out/native.txt" >"$work/tmp/attempts" || :
    proof_archive object "$@" observations "$work/tmp/observations" \
        events "$work/tmp/events" attempts "$work/tmp/attempts" >"$work/data/native.json"
fi

# Compile each module, check its export and read back the axioms.
modules='TopControl TopWrappers TopPaths'
proof_json "$plan" /theorems >"$work/tmp/names0"
set -- "$work/tmp/names0"
if [ -n "$corrected" ]; then
    modules="$modules TopRepair TopCorrected TopDepth"
    proof_json "$repair" /theorems >"$work/tmp/names1"
    step_pin "$here/top_depth.json" 273c0f96efd4fe475ead75c35a25853c49132020f62a7c66d2812fc786c0888a
    proof_json "$here/top_depth.json" /theorems >"$work/tmp/names2"
    set -- "$@" "$work/tmp/names1" "$work/tmp/names2"
fi
if [ "$extra" != '[]' ]; then
    modules="$modules TopProbe"
    set -- "$@" "$work/tmp/extra"
fi
step_control joined "$@" >"$work/data/names.json"
step_control queries "${modules##* }" NiuePay.TopControl. "$work/data/names.json" >"$out/TopAxioms.lean"
step_transcript log
step_run pass lean --version
version=$(cat "$log")
# The module names contain no spaces.
# shellcheck disable=SC2086
step_modules $modules
step_lean pass TopAxioms.lean
step_control ledger "$out/TopAxioms.lean" "$log" 'unexpected axiom output ' 'extra axiom ' \
    'incomplete proof ledger' >"$work/data/axioms.json"
i=0
while [ "$i" -lt "$negatives" ]; do
    cp "$work/bad/$i" "$out/TopBad.lean"
    step_lean false TopBad.lean
    rm "$out/TopBad.lean"
    i=$((i + 1))
done
step_objects

step_quote "$version" >"$work/tmp/lean"
# shellcheck disable=SC2086
step_list $modules >"$work/tmp/modules"
i=0
set --
while [ "$i" -lt "$negatives" ]; do
    set -- "$@" "$work/bad/$i.label"
    i=$((i + 1))
done
proof_archive strings "$@" >"$work/tmp/negative"
proof_archive object lean "$work/tmp/lean" modules "$work/tmp/modules" \
    axioms "$work/data/axioms.json" negative "$work/tmp/negative" >"$work/data/proof.json"
set -- proof "$work/data/proof.json"
[ -z "$corrected" ] || set -- "$@" corrected "$work/data/fixed/corrected.json"
[ -z "$runtime$trace" ] || set -- "$@" native "$work/data/native.json"
proof_archive object "$@" >"$work/data/more.json"
proof_archive overlay "$work/data/summary.json" "$work/data/more.json" >"$work/data/report.json"
step_control report "$out" "$work/data/report.json"
printf '%s wrappers, %s C signatures, %s source/C controls, %s native observations, %s proof checks\n' \
    "$(proof_json "$work/data/summary.json" /wrappers)" \
    "$(proof_json "$work/data/summary.json" /signatures)" \
    "$(proof_json "$work/data/summary.json" /controls)" \
    "$([ "$extra" = '[]' ] && echo 0 || cat "$work/tmp/observations")" \
    "$(proof_archive count "$work/data/axioms.json")"
finished=yes
