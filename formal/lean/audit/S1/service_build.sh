#!/bin/sh
# Stage only the trusted checker and its declared dependencies.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
root=$(CDPATH='' cd -- "$here/../../../.." && pwd)
pkg=$2/formal/native/$1
src=$root/formal/native/$1
case "$1" in
    s1_goals|s1_validator|s1_erased|s1_calls|s1_sites|s1_package|s1_transfer|s1_host|s1_archive|s1_echo_rows|s1_counter_matrix|s1_counter_proof|s1_product|s1_joint|raw_runs) ;;
    s1_scalar|s1_production)
        mkdir -p "$2/formal/native/core_tree"
        cp -R "$root/formal/native/core_tree/src" "$root/formal/native/core_tree/Kamotsu.toml" "$2/formal/native/core_tree/";;
    s1_comparison|s1_data)
        mkdir -p "$2/libraries/toml_v1"
        cp -R "$root/libraries/toml_v1/src" "$root/libraries/toml_v1/Kamotsu.toml" "$2/libraries/toml_v1/";;
    s1_contracts|s1_counter|s1_borrow)
        mkdir -p "$2/libraries/flate2"
        cp -R "$root/libraries/flate2/src" "$root/libraries/flate2/Kamotsu.toml" "$2/libraries/flate2/";;
    s1_loans) src=$here/nested_loan/observer;;
    receipt_identity|kernel_cases|scalar_sources|kernel_model) src=$here/../NativeProof/$1;;
    *) exit 2;;
esac
mkdir -p "$pkg"
cp -R "$src/src" "$src/Kamotsu.toml" "$pkg/"
"${KAMOTSU:-kamotsu}" --package "$pkg" build >&2
echo "$pkg/target/debug/$1"
