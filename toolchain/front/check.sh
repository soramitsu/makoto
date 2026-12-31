#!/bin/sh
# Build the front end, run its tests and compare its diagnostics with the
# stored cases.
# usage: check.sh [COMPILER]   (default target/toolchain/makoto-seed)
#
# cases.txt holds the diagnostics that the Rust front end of revision
# 48cecfbf printed for each case. The form of the file is described in
# fr_test_main.mkt.
# cases_items.txt holds cases in the same form that need the items pass. They
# are not run until it exists.
set -eu
root=$(CDPATH='' cd "$(dirname "$0")/../.." && pwd -P)
cd "$root"
compiler=${1:-target/toolchain/makoto-seed}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/front.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
modules=
for name in syn_unicode syn_codes syn_ast syn_lex syn_check syn_parse syn_profile; do
    modules="$modules toolchain/syntax/$name"
done
for name in codes state big core body flow init calls gate derives load env sema declare checks \
    state_test big_test body_test init_test load_test; do
    modules="$modules toolchain/front/fr_$name"
done
# The module names have no spaces.
sh toolchain/build-tool.sh "$compiler" toolchain/front/fr_test_main.mkt "$tmp/front" --tests "$tmp/tests" \
    --std "bytes decimal json sha256 byte_writer little_endian hex json_value json_string utf8 json_object json_text byte_index file_args file_buffer file_snapshot path fs" \
    -- toolchain/core/wire toolchain/core/declarations toolchain/core/execution toolchain/core/specs \
    toolchain/image/image toolchain/image/core_ids toolchain/image/core_types toolchain/base/diag $modules
"$tmp/tests"
"$tmp/front" toolchain/front/cases.txt

# A changed expectation and a damaged case file are noticed.
sed 's/duplicate variant `A`/duplicate variant `B`/' toolchain/front/cases.txt > "$tmp/changed"
if "$tmp/front" "$tmp/changed" > "$tmp/out" 2>&1; then echo "check.sh: missed a changed case" >&2; exit 1; fi
grep -q 'but found' "$tmp/out"
sed 1d toolchain/front/cases.txt > "$tmp/damaged"
if "$tmp/front" "$tmp/damaged" > "$tmp/out" 2>&1; then echo "check.sh: accepted a damaged case file" >&2; exit 1; fi
