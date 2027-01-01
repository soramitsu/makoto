#!/bin/sh
# The first line of recorded-array.txt is the input. Then come learn.json
# and stdout from the prebuilt reference at 48cecfbf with output path rows.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../.." && pwd -P)
seed=${1:-$root/target/toolchain/makoto-seed}
case "$seed" in /*) ;; *) seed=$PWD/$seed ;; esac
cd "$root"
tmp=$(mktemp -d "${TMPDIR:-/tmp}/learn-exact-report.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
export OPTIMIZE=${OPTIMIZE:--O0} XDG_CACHE_HOME="$tmp/cache"
modules="toolchain/base/diag toolchain/prove/pv_pretty"
for m in text value number json digest; do modules="$modules toolchain/certify/cert_$m"; done
for m in domain quotient index; do modules="$modules toolchain/learn/big/$m"; done
for m in types json cells file rows table; do modules="$modules toolchain/learn/evaluate_command/leval_$m"; done
modules="$modules toolchain/learn/general/distinct toolchain/learn/extrema/heap"
for m in sampler options features models ratio interval linear minimax basis compact fitting cuts segments \
    planes planes_tree search lex_request lex_formula lex_division lex_result lex_render lex_columns \
    lex_miss lex_partition lex_observed lex_samples lex_examples lex_select lex_coverage lex_probe \
    lex_heads lex_heads_tests lex_empirical lex_empirical_tests lex_summary lex_summary_tests lex_report; do
    modules="$modules toolchain/learn/exact/$m"
done
# The module paths contain no spaces.
# shellcheck disable=SC2086
sh toolchain/build-tool.sh "$seed" "$here/report_test.mkt" "$tmp/format" --tests "$tmp/tests" --host \
    --std 'binary64 byte_index byte_writer bytes decimal directory float_shortest fs hex json json_string little_endian path sha256 unicode utf8' -- $modules
cd "$tmp"
"$tmp/tests"
sed -n '1p' "$here/recorded-array.txt" > rows.json
sed '1d' "$here/recorded-array.txt" > expected
"$tmp/format" > actual
diff -u expected actual
echo 'Exact example reports matched the recorded library'
