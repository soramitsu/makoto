#!/bin/sh
# Extract scratch lifetimes and exceptional control flow from the inputs of
# the qualified Arm object.
#
# --out compiles the repaired model and runtime to LLVM text and requires the
# text to give the qualified object again. --archive restores the recorded
# text. Both derive the control flow certificate and its report from it.
# --abi compares the C exception constructors with the Lean layout instead.
#
# The functions options and readers assign variables by name.
# One step of semantics_archive.sh runs in a subshell with its own $work.
# shellcheck disable=SC2154,SC2031
set -eu
# Bash keeps set -e inside $( ) only in this mode.
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
usage() {
    echo 'usage: semantics_ir.sh --packet DIR --arm DIR (--archive DIR | --out DIR --build DIR --gmp DIR)'
    echo '       semantics_ir.sh --abi --packet DIR --arm DIR --semantics DIR --integrated DIR'
    echo '       (--archive DIR | --out DIR --build DIR --gmp DIR --lean-bin DIR [--jobs 1..5])'
}
# shellcheck source=integrated_host.sh
. "$here/integrated_host.sh"
# shellcheck source=semantics_host.sh
. "$here/semantics_host.sh"
guard
# shellcheck source=semantics_archive.sh
. "$here/semantics_archive.sh"
options 'packet arm' 'build gmp lean-bin semantics integrated jobs out archive' abi "$@"
one_of out archive
at_most 5
lean=$lean_bin
if [ -n "$abi" ]; then
    [ -n "$semantics" ] && [ -n "$integrated" ] || misuse '--abi requires --semantics and --integrated'
else
    [ -z "$semantics$integrated$lean" ] || misuse 'use --semantics, --integrated and --lean-bin with --abi'
fi
readers semantics_extract semantics_records semantics_controls gzip_member

# Compile the staged C to LLVM text in $work/ir. Clang has to turn the text
# of the model into the qualified object.
compile_ir() {
    include=$(absolute "$gmp")/include
    mkdir "$work/ir/rt"
    cp "$work/joint/armv9.c" "$work/ir/"
    cp "$work/joint/lib"/*.h "$work/ir/"
    cp "$work/joint/lib"/* "$work/ir/rt/"
    set -- -I "$include" -O0 -DHAVE_SETCONFIG -w
    (
        cd "$work/ir" || exit 1
        # The shell ignores set -e on the left of ||.
        /usr/bin/clang "$@" -Dmain=armv9main -c -emit-llvm armv9.c -o armv9.bc &&
            /usr/bin/clang -S -emit-llvm -O0 armv9.bc -o armv9.ll &&
            /usr/bin/clang -O0 -c armv9.ll -o roundtrip.o
    ) || proof_die 'model compilation failed'
    cmp -s "$work/ir/roundtrip.o" "$work/joint/armv9.o" || proof_die 'different machine code'
    for file in "$work/ir/rt"/*.c; do
        name=${file##*/}
        (cd "$work/ir/rt" && /usr/bin/clang "$@" -S -emit-llvm "$name" -o "../$name.ll") ||
            proof_die 'runtime compilation failed'
    done
}

# The statistics in the notation of a Python Counter: the largest first and
# ties in the order in which the extraction counts them.
counter() {
    jq -r '["edges", "guards", "events", "blocks", "resets", "operands", "raises", "callsMayThrow", "catches",
        "cleanupCalls", "pendingBlocks", "maxUnwind", "calls", "definitions", "functions", "external", "decoders",
        "startupPairs", "owners", "maxCells", "rank", "throws", "cleanup"] as $order | .stats as $s
        | [$order[] | select($s[.] != null) | [., $s[.]]] | sort_by(-.[1])
        | map("\u0027\(.[0])\u0027: \(.[1])") | "Counter({" + join(", ") + "})"' "$1"
}

extraction() {
    mkdir "$work/ir"
    if [ -n "$out" ]; then
        [ -n "$build" ] && [ -n "$gmp" ] || proof_die 'need --build and --gmp'
        joint "$packet" "$arm" "$build"
        compile_ir
    else
        joint "$packet" "$arm"
        names=$(jq -r '.modules | keys[]' "$plan")
        for name in $names; do restored "$archive/$name.gz" "$work/ir/$name"; done
    fi
    "$semantics_extract" flow pinned "$work/ir" "$work/data/flow.bin" >"$work/graph.json"
    [ "$(sha256 "$work/data/flow.bin")" = "$(jq -r .flow "$plan")" ] &&
        [ "$(proof_archive count "$work/graph.json" /runtime/indirect)" = 0 ] || proof_die 'changed control flow'
    jq --slurpfile policy "$policy" '{model: $policy[0].model, object: $policy[0].object,
        runtimeSources: $policy[0].runtime, modules, roots}' "$plan" >"$work/tmp/build"
    proof_archive overlay "$work/graph.json" "$work/tmp/build" >"$work/tmp/report" || exit 1
    proof_archive compact "$work/tmp/report" >"$work/data/report.json" || exit 1
    identity=$(sha256 "$work/data/report.json")
    echo "Control flow $identity $(counter "$work/data/report.json")"
    [ "$identity" = "$(report_pin ir)" ] || proof_die 'different report'
    if [ -n "$archive" ]; then
        sized "$archive/report.json" 1048576
        sized "$archive/flow.bin" 33554432
        jq -r '"flow.bin", "report.json", (.modules | keys[] + ".gz")' "$plan" | LC_ALL=C sort >"$work/tmp/names"
        if ! cmp -s "$archive/report.json" "$work/data/report.json" ||
            ! cmp -s "$archive/flow.bin" "$work/data/flow.bin" || ! holds "$archive" "$work/tmp/names"; then
            proof_die 'flow inventory'
        fi
    else
        mkdir -p "$(dirname "$out")"
        mkdir "$out"
        cp "$work/data/flow.bin" "$work/data/report.json" "$out/"
        names=$(jq -r '.modules | keys[]' "$plan")
        for name in $names; do gzip -4 -n -c "$work/ir/$name" >"$out/$name.gz"; done
    fi
}

# Link the generated constructors with the qualified object and compare the
# tags and payloads that they store with the layout in SemanticsABI.lean.
constructors() {
    if [ -n "$out" ]; then
        [ -n "$gmp" ] && [ -n "$build" ] && [ -n "$lean" ] || proof_die 'need native toolchain'
        joint "$packet" "$arm" "$build"
    else joint "$packet" "$arm"
    fi
    restored "$semantics/ir/armv9.ll.gz" "$work/armv9.ll"
    [ "$(sha256 "$work/armv9.ll")" = "$(jq -r '.modules["armv9.ll"]' "$plan")" ] || proof_die 'different LLVM module'
    "$semantics_records" driver "$work/joint/armv9.c" "$work/armv9.ll" "$here/SemanticsABI.lean" \
        "$here/semantics_abi.c" >"$work/data/trial.c"
    rm "$work/armv9.ll"
    component_logs
    cp "$here/SemanticsABI.lean" "$work/data/"
    printf 'tags 128\n' >"$work/data/native.txt"
    if [ -n "$out" ]; then
        closure
        joined link "$work/link.logs" pending "$work/pending.logs" expected "$work/expected.json" \
            previous "$work/previous.json" >"$work/parents.json"
        "$semantics_records" plan "$cases" >"$work/plan.json"
        mkdir "$work/link"
        exe=$(joint_link policy "$gmp" "$work/data/trial.c" "$work/joint" "$work/link")
        (cd "$work/link" && "$exe") >"$work/native.txt" || proof_die 'exception tag round trip'
        cmp -s "$work/native.txt" "$work/data/native.txt" || proof_die 'exception tag round trip'
        proof_lean "$lean"
        proof_replay "$work/closure" "$work/proof" "$jobs"
        proof_archive modules "$work/proof/logs" .log >"$work/all.json" || exit 1
        "$semantics_records" abi-logs "$work/all.json" "$work/parents.json" >"$work/logs.json"
        proof_json "$work/plan.json" /abi/controls >"$work/controls.json"
        imports=$(proof_value "$work/plan.json" /abi/imports)
        proof_reject "$work/proof" "$imports" "$work/controls.json"
    else
        proof_archive read "$archive/report.json" 1048576 "$(report_pin abi)" >"$work/tmp/recorded" || exit 1
        proof_json "$work/tmp/recorded" /logs >"$work/logs.json"
    fi
    mkdir "$work/source"
    cp "$here/SemanticsABI.lean" "$work/source/"
    proof_archive logs "$work/source" "$work/logs.json" "$work/transcripts" >/dev/null || exit 1
    proof_validate "$work/source" "$work/transcripts"
    printf '"%s"\n' "$(report_pin link)" >"$work/tmp/link"
    printf '"%s"\n' "$(report_pin pending)" >"$work/tmp/pending"
    printf '"%s"\n' "$(report_pin ir)" >"$work/tmp/ir"
    printf '%s\n' "$audited" >"$work/tmp/audited"
    joined link "$work/tmp/link" pending "$work/tmp/pending" ir "$work/tmp/ir" logs "$work/logs.json" \
        audited "$work/tmp/audited" >"$work/meta.json"
    "$semantics_records" abi "$cases" "$work/meta.json" "$here/SemanticsABI.lean" "$work/data/trial.c" \
        >"$work/data/report.json"
    delivered "$(report_pin abi)"
    echo 'Matched all 8 constructor tags, 128 payload transfers and the byte-level wrapper result.'
}

if [ -n "$abi" ]; then constructors; else extraction; fi
finished=yes
