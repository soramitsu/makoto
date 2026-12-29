#!/usr/bin/env bash
# Compiler arguments come from the local Makoto model. Read one argument
# per line and pass the resulting arrays directly, without shell expansion.
set -euo pipefail

measured_compile() (
    local directory=$1 main=$2 output=$3 option
    local -a cc_flags rust_flags
    shift 3
    cd "$directory"
    rustc -vV >version
    "$CAPTURE_ROWS" compiler version >/dev/null || { echo 'different rustc or host' >&2; exit 1; }
    "$CAPTURE_ROWS" cc-flags >cc-flags
    "$CAPTURE_ROWS" rust-flags >rust-flags
    cc_flags=()
    rust_flags=()
    while IFS= read -r option; do cc_flags+=("$option"); done <cc-flags
    while IFS= read -r option; do rust_flags+=("$option"); done <rust-flags
    clang "${cc_flags[@]}" -c kernel.c -o kernel.o
    "$CAPTURE_ROWS" input kernel.o kernel.o >/dev/null
    rustc "${rust_flags[@]}" "$@" "$main" -o "$output"
)
