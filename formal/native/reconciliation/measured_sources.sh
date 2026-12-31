#!/usr/bin/env bash
# The archived reports describe observers built with a Rust compiler. A
# fresh run links the Makoto driver to the same pinned kernel object and
# must reproduce the transcript behind the archived report. The capture
# transcript also holds Rust layout and capacity numbers, which the driver
# reads without a claim. A fresh run writes a short record. The archived
# report itself never changes.
# Compiler arguments come from the local Makoto model. Read one argument
# per line and pass the resulting array directly, without shell expansion.
set -euo pipefail

driver=$(cd "$(dirname "${BASH_SOURCE[0]}")/../../../crates/makoto-cgen/benchmarks/reconciliation/driver" && pwd -P)

digest() {
    if command -v sha256sum >/dev/null; then sha256sum "$1"; else shasum -a 256 "$1"; fi | cut -c1-64
}

# DIRECTORY holds the pinned kernel.c. Remaining arguments select the build.
measured_compile() (
    local directory=$1 output=$2 option
    local -a cc_flags
    shift 2
    cd "$directory"
    "$CAPTURE_ROWS" cc-flags >cc-flags
    cc_flags=()
    while IFS= read -r option; do cc_flags+=("$option"); done <cc-flags
    clang "${cc_flags[@]}" -c kernel.c -o kernel.o
    "$CAPTURE_ROWS" input kernel.o kernel.o >/dev/null
    sh "$driver/build.sh" "$@" "$output" kernel.o
)

# Bind a reproduced transcript to the archived report and the driver sources.
fresh_record() {
    local report=$1 transcript=$2 object=$3 sources
    sources=$work/driver-sources
    (cd "$driver"; cat bind.awk build.sh ./*.mkt host.c host.h observer.c) >"$sources"
    printf '{"archived_report_sha256":"%s","driver_sha256":"%s","kernel_object_sha256":"%s","transcript_sha256":"%s"}\n' \
        "$(digest "$report")" "$(digest "$sources")" "$(digest "$object")" "$(digest "$transcript")"
}
