#!/bin/sh
# Deterministic candidate ordering, retry, and selection with recorded times.
set -eu
[ "$#" = 1 ] || { echo 'usage: selection-check.sh SEED' >&2; exit 2; }
case $1 in /*) seed=$1 ;; *) seed=$PWD/$1 ;; esac
cd "$(dirname "$0")/../../.."
tmp=$(mktemp -d "${TMPDIR:-/tmp}/learn-selection.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
export OPTIMIZE=${OPTIMIZE:--O0} XDG_CACHE_HOME="$tmp/cache" TMPDIR="$tmp"
printf 'fn main() {}\n' > "$tmp/main.mkt"
sh toolchain/build-tool.sh "$seed" "$tmp/main.mkt" "$tmp/program" --tests "$tmp/tests" --host \
    --std 'binary64 byte_index byte_writer bytes decimal directory file_args file_buffer float_parse float_shortest fs hex json json_object json_order json_string json_text json_value little_endian makoto_digest path sha256 unicode utf8' -- \
    toolchain/base/diag toolchain/certify/cert_text toolchain/certify/cert_number toolchain/certify/cert_value \
    toolchain/certify/cert_json toolchain/certify/cert_digest toolchain/prove/pv_pretty \
    toolchain/learn/minimize_command/lmin_json toolchain/learn/benchmark_command/lbench_json \
    toolchain/learn/package/lpkg_options toolchain/learn/training/ltrain_report toolchain/learn/training/ltrain_summary toolchain/learn/training/ltrain_report_tests \
    toolchain/learn/training/ltrain_selection toolchain/learn/training/ltrain_selection_tests
"$tmp/tests"
echo 'Learn candidate selection and report checks passed'
