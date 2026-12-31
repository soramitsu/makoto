#!/bin/sh
# Check the reference interpreter for Core.
# usage: check.sh [--quick] [COMPILER]   (default target/toolchain/makoto-seed)
#
# --quick leaves out the operators at every pair of 8-bit operands.
set -eu
root=$(CDPATH='' cd "$(dirname "$0")/../.." && pwd -P)
cd "$root"
quick=
if [ "${1:-}" = --quick ]; then quick=1; shift; fi
compiler=${1:-target/toolchain/makoto-seed}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/core-run.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "interp/check.sh: $*" >&2; exit 1; }
here=toolchain/interp
std="bytes decimal json sha256 byte_writer little_endian hex json_value json_string utf8 json_object json_text byte_index file_args file_buffer file_snapshot path fs"
modules="toolchain/core/wire toolchain/core/declarations toolchain/core/execution toolchain/core/specs
    toolchain/image/image toolchain/image/core_ids toolchain/image/core_types"
for m in print diag types spec flow profile body records graph items; do modules="$modules toolchain/validate/val_$m"; done
for m in big heap types code eval sched body world state builtin exec run report cover options show cases candidate normal model contract admit; do
    modules="$modules $here/int_$m"
done
sh toolchain/build-tool.sh "$compiler" $here/main.mkt "$tmp/core-run" --std "$std" -- $modules
sh toolchain/build-tool.sh "$compiler" $here/cases.mkt "$tmp/core-cases" --tests "$tmp/tests" \
    --std "$std" -- $modules $here/int_facts $here/int_operators $here/int_tests

"$tmp/tests" > "$tmp/out" 2>&1 || { cat "$tmp/out" >&2; fail "unit tests"; }

# What the reference's own tests state about its programs.
"$tmp/core-cases" check $here/cases/*.txt

# Integer operators against a second model.
"$tmp/core-cases" operators
if [ -z "$quick" ]; then "$tmp/core-cases" operators bytes; fi

# Every #[test] function and companion example of the stored programs, with
# the counts that the reference prints for them.
golden=crates/makoto-core/tests/golden
while read -r name count; do
    "$tmp/core-run" test "$golden/$name.core.json" > "$tmp/out" 2> "$tmp/err" || {
        cat "$tmp/out" "$tmp/err" >&2; fail "$name"; }
    grep "$count of $count tests and examples passed" "$tmp/out" "$tmp/err" > /dev/null || {
        cat "$tmp/out" "$tmp/err" >&2; fail "$name: not $count tests"; }
done < $here/cases/golden.counts
