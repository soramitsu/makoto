#!/bin/sh
# Qualify the Sail compiler repair against the Arm wrapper sources. The
# native readers own the parsed trees, controls and reports. This file
# selects inputs and launches Clang and Lean.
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
usage: top_variant.sh --arm DIR --model FILE --runtime DIR --reference DIR --gmp PREFIX
                      --lean-bin DIR --output NEW_DIRECTORY [--clang PATH]
END
}
invalid() { usage >&2; exit 2; }
arm='' model='' runtime='' reference='' gmp='' bin='' output='' clang=/usr/bin/clang
while [ "$#" -gt 0 ]; do
    case "$1" in
        --help|-h) usage; exit 0 ;;
        --*=*) option=${1%%=*} value=${1#*=}; shift ;;
        --*) [ "$#" -ge 2 ] || invalid; option=$1 value=$2; shift 2 ;;
        *) invalid ;;
    esac
    case "$option" in
        --arm) arm=$value ;;
        --model) model=$value ;;
        --runtime) runtime=$value ;;
        --reference) reference=$value ;;
        --gmp) gmp=$value ;;
        --lean-bin) bin=$value ;;
        --output) output=$value ;;
        --clang) clang=$value ;;
        *) invalid ;;
    esac
done
for value in "$arm" "$model" "$runtime" "$reference" "$gmp" "$bin" "$output" "$clang"; do
    [ -n "$value" ] || invalid
done
step_start
arm=$(step_folder "$arm")
runtime=$(step_folder "$runtime")
reference=$(step_folder "$reference")
gmp=$(step_folder "$gmp")
lean=$(step_folder "$bin")
model=$(step_folder "$(dirname "$model")")/$(basename "$model")
clang=$(step_folder "$(dirname "$clang")")/$(basename "$clang")
plan=$here/step_control/variant.json
step_inputs
step_new "$output"

# Prepare the packet from the authenticated parent modules.
step_pin "$here/top_depth.json" 273c0f96efd4fe475ead75c35a25853c49132020f62a7c66d2812fc786c0888a
proof_json "$here/top_depth.json" /modules >"$work/data/modules.json"
parents='TopControl TopWrappers TopPaths TopRepair TopCorrected'
[ "$(proof_archive count "$work/data/modules.json")" = 5 ] || proof_die 'unexpected parent modules'
for name in $parents; do
    step_pin "$reference/$name.lean" "$(proof_value "$work/data/modules.json" "/$name")" "$out/$name.lean"
done
step_pin "$here/TopDepth.lean" "$(proof_value "$plan" /depth)" "$out/TopDepth.lean"
step_pin "$here/sail-runtime-reads.patch" "$(proof_value "$plan" /patch)" "$out/sail-runtime-reads.patch"
for file in TopVariant.lean RuntimeWidth.lean RuntimeClasses.lean top_depth.json top_probe.h \
            top_variant_probe.h top_variant.sh step_host.sh proof_host.sh; do
    cp "$here/$file" "$out/$file"
done
step_copy step_control top_probes wrapper_repair exception_classes

# Read both programs, the live helpers and the exception classifiers.
data=$work/data
step_control extract "$plan" "$arm/src" "$runtime" "$model" "$out" "$data"
# The other readers take the same bytes from private copies.
step_pin "$arm/src/v8_base.sail" "$(proof_value "$plan" /sources/v8_base.sail)" "$data/v8_base.sail"
step_pin "$model" "$(proof_value "$plan" /model)" "$data/model.c"
model=$data/model.c
step_control failure "$data/zUnreachable.c" >"$data/unreachable.json"
# classify sail|c SIZE BODY OUTPUT
classify() {
    if [ "$1" = sail ]; then
        proof_call "$4" exception_classes sail "$2" "$data/tags0" "$3"
    else
        step_control classifier "zAArch$2_ExceptionClass" "$3" >"$data/class.json" || exit 1
        proof_call "$4" exception_classes c "$2" "$data/tags1" "$data/class.json"
    fi
}
proof_call "$data/tags.json" exception_classes tags "$data/v8_base.sail" "$model" "$data/unreachable.json"
proof_json "$data/tags.json" /0 >"$data/tags0"
proof_json "$data/tags.json" /1 >"$data/tags1"
for size in 32 64; do
    classify sail "$size" "$out/sail/AArch${size}_ExceptionClass.sail" "$data/sail$size"
    classify c "$size" "$out/c/zAArch${size}_ExceptionClass.c" "$data/c$size"
    proof_archive object sail "$data/sail$size" c "$data/c$size" >"$data/both$size"
done
proof_archive object zAArch32_ExceptionClass "$data/both32" \
    zAArch64_ExceptionClass "$data/both64" >"$data/classes.json"
proof_call "$data/classes.lean" exception_classes lean "$data/classes.json"
proof_archive object tags "$data/tags.json" classifiers "$data/classes.json" >"$data/all.json"
step_control pretty "$data/all.json" >"$out/classes.json"
step_control emission "$out" "$data/classes.lean" >"$out/RuntimeEmission.lean"

# Every edited body must be refused or read as different control or data.
step_control controls "$plan" "$out" "$data/classes.lean" "$data"
step_judged "$data/controls.json"
proof_call "$data/edits.json" exception_classes edits "$out/c/zAArch32_ExceptionClass.c" \
    "$out/c/zAArch64_ExceptionClass.c"
total=$(proof_archive count "$data/edits.json")
i=0
set --
printf true >"$data/yes"
while [ "$i" -lt "$total" ]; do
    title=$(proof_value "$data/edits.json" "/$i/0")
    name=$(proof_value "$data/edits.json" "/$i/1")
    proof_value "$data/edits.json" "/$i/2" >"$data/changed.c"
    size=${name#zAArch}
    size=${size%%_*}
    step_quote "$name" >"$data/symbol"
    if (classify c "$size" "$data/changed.c" "$data/verdict") 2>"$data/reason"; then
        step_differ "$data/verdict" "$data/c$size" || proof_die "undetected class mutation $title"
        proof_archive object symbol "$data/symbol" changed_control_or_data "$data/yes" >"$data/edit$i"
    else
        step_judged "$data/reason"
        step_quote "$(cat "$data/reason")" >"$data/refusal"
        proof_archive object symbol "$data/symbol" reader_rejection "$data/refusal" >"$data/edit$i"
    fi
    set -- "$@" "$title" "$data/edit$i"
    i=$((i + 1))
done
proof_archive object "$@" >"$data/class-controls.json"
proof_archive overlay "$data/controls.json" "$data/class-controls.json" >"$data/all-controls.json"
step_control pretty "$data/all-controls.json" >"$out/controls.json"

# Run the scripted wrapper trials, then call the live helpers directly.
probe=$data/probe
mkdir "$probe"
step_control spans "$model" >"$data/spans.json"
step_read "$data/patches.json" top_probes instrument "$probes" corrected "$data/signatures.json" \
    "$data/spans.json" "$model" "$probe/top_model.c"
step_runtime "$runtime" "$probe"
sed '1,/int main(void)/s/int main(void)/static int wrapper_probe(void)/' "$here/top_probe.h" >"$probe/top_probe.h"
step_differ "$here/top_probe.h" "$probe/top_probe.h" || proof_die 'inactive edit int main\(void\)'
printf '\n#include "top_variant_probe.h"\n' >>"$probe/top_probe.h"
cp "$here/top_variant_probe.h" "$probe/"
set -- "$clang" -O0 -w -DHAVE_SETCONFIG -I "$gmp/include" -o probe top_model.c elf.c rts.c sail.c \
    sail_failure.c sail_config.c cJSON.c -L "$gmp/lib" -lgmp -lz
i=0
mkdir "$data/words"
for word in "$@"; do
    printf '%s' "$word" >"$data/words/$(printf %03d "$i")"
    i=$((i + 1))
done
set +f
proof_archive strings "$data/words"/* >"$data/compile"
set -f
proof_archive strings "$probe/top_probe.h" >"$data/header"
proof_json "$data/header" /0 >"$data/text"
proof_archive object header "$data/text" compile "$data/compile" >"$data/more"
proof_archive overlay "$data/patches.json" "$data/more" >"$data/instrumentation"
step_control pretty "$data/instrumentation" >"$out/instrumentation.json"
(CDPATH='' cd -- "$probe" && "$@")
for file in native.txt live.txt; do
    status=0
    if [ "$file" = live.txt ]; then set -- width; else set --; fi
    (CDPATH='' cd -- "$probe" && ./probe "$@") >"$out/$file" 2>"$work/tmp/diagnostic" || status=$?
    if [ "$status" != 0 ] || [ -s "$work/tmp/diagnostic" ]; then
        echo "probe $file status $status" >&2
        head -c 300 "$work/tmp/diagnostic" >&2
        tail -c 300 "$out/$file" >&2
        exit 1
    fi
done
step_match "$out/native.txt" "$(proof_value "$plan" /wrapper_trace)" 'wrapper observations changed'
step_match "$out/live.txt" "$(proof_value "$plan" /width_trace)" 'helper observations changed'

# Turn both transcripts into theorems about the program that was read.
step_read "$data/witnesses.json" top_probes witnesses "$probes" corrected "$out/native.txt"
proof_value "$data/witnesses.json" /0 >"$data/probe.lean"
proof_json "$data/witnesses.json" /1 >"$data/names1"
if [ "$(awk '{ n += gsub(/inspect corrected /, "") } END { print n + 0 }' "$data/probe.lean")" != 11 ] ||
    [ "$(proof_archive count "$data/names1")" != 11 ]; then proof_die 'missing scripted probes'; fi
sed 's/import TopDepth/import TopVariant/g; s/inspect corrected /inspect patched /g' \
    "$data/probe.lean" >"$out/VariantProbe.lean"
step_read "$data/BadPayload.lean" top_probes wrong-payload "$out/VariantProbe.lean"
step_control witnesses "$out/live.txt" "$data/names2" >"$out/LiveProbe.lean"
proof_json "$plan" /theorems >"$data/names0"
step_control joined "$data/names0" "$data/names1" "$data/names2" >"$data/names.json"
step_control queries 'VariantProbe LiveProbe' NiuePay.TopControl. "$data/names.json" >"$out/VariantAxioms.lean"
modules="$parents TopDepth RuntimeWidth RuntimeClasses RuntimeEmission TopVariant VariantProbe LiveProbe"
step_transcript output
step_run pass lean --version
version=$(cat "$log")
# The module names contain no spaces.
# shellcheck disable=SC2086
step_modules $modules
step_lean pass VariantAxioms.lean
step_control ledger "$out/VariantAxioms.lean" "$log" 'unexpected proof output ' 'unexpected axioms ' \
    'incomplete proof ledger' >"$data/axioms.json"
for name in BadDivision BadRethrow BadPayload; do
    cp "$data/$name.lean" "$out/$name.lean"
    step_lean false "$name.lean"
done
step_objects

# Describe the packet and close it with the digest of every file.
step_quote "$version" >"$data/version"
# shellcheck disable=SC2086
step_list $modules >"$data/list"
step_list BadDivision BadRethrow BadPayload >"$data/negative"
proof_archive object version "$data/version" modules "$data/list" axioms "$data/axioms.json" \
    negative "$data/negative" >"$data/proof.json"
proof_json "$data/patches.json" /declarations >"$data/declarations"
proof_archive count "$data/declarations" >"$data/callbacks"
step_sum "$data/instrumented" "$probe/top_model.c"
step_compiler "$data/compiler"
proof_json "$plan" /wrapper_trace >"$data/trace1"
proof_json "$plan" /width_trace >"$data/trace2"
proof_archive object callbacks "$data/callbacks" runtime "$work/runtime.json" \
    instrumented "$data/instrumented" wrapper_trace "$data/trace1" width_trace "$data/trace2" \
    compiler "$data/compiler" >"$data/native.json"
proof_json "$data/classes.json" /zAArch32_ExceptionClass/c/0 >"$data/rows32"
proof_json "$data/classes.json" /zAArch64_ExceptionClass/c/0 >"$data/rows64"
printf '{"zAArch32_ExceptionClass":%s,"zAArch64_ExceptionClass":%s}' \
    "$(proof_archive count "$data/rows32")" "$(proof_archive count "$data/rows64")" >"$data/classifiers"
proof_json "$plan" /model >"$data/pin"
proof_json "$plan" /patch >"$data/patch"
proof_json "$plan" /sources >"$data/sources"
proof_archive count "$data/all-controls.json" >"$data/edits"
cat >"$data/fixed.json" <<'END'
{"helpers": ["z__id", "zfdiv_int", "zThisInstrLength", "zNextInstrAddr"],
 "wrapper_trials": 11, "address_slices": 1024, "width_reads": 4,
 "signed_divisions": 48, "exception_results": 16,
 "scope": "Open execution of 14 wrappers, signed width helpers, exception classifiers and pointwise dispatch composition. Runtime operations and the source readers are trusted. Other callees remain parameters."}
END
proof_archive object model "$data/pin" compiler_patch "$data/patch" \
    reference_modules "$data/modules.json" sources "$data/sources" classifiers "$data/classifiers" \
    control_edits "$data/edits" proof "$data/proof.json" native "$data/native.json" >"$data/first"
proof_archive overlay "$data/first" "$data/summary.json" >"$data/second"
proof_archive overlay "$data/second" "$data/fixed.json" >"$data/report.json"
step_control report "$out" "$data/report.json"
printf 'Rechecked %s theorems, %s C edits and 3 negative Lean proofs. All 11 wrapper traces and 1,092 helper results matched.\n' \
    "$(proof_archive count "$data/axioms.json")" "$(cat "$data/edits")"
finished=yes
