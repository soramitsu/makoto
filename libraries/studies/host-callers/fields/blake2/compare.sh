#!/bin/sh
# Run the BLAKE2 tests and compare the library with another implementation of
# RFC 7693. The first false assertion names its test.
#   sh compare.sh BLAKE2
# BLAKE2 is the trial export. The ten original tests run with a count of every
# assertion. The comparison uses the library of adapter.sh with the accessors
# of access.mkt. BIN names the toolchain directory. CHECKED=1 checks every
# contract while both run, which is slower. Otherwise the copies have no
# contracts (../../plain.awk).
set -eu
export LC_ALL=C
[ "$#" = 1 ] || { echo "usage: compare.sh BLAKE2" >&2; exit 2; }
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../../../.." && pwd -P)
bin=${BIN:-"$root/target/toolchain"}
compiler=$bin/makoto-seed
[ "${CHECKED:-0}" != 1 ] || compiler=$bin/makoto-checked
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-blake2.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

# Copy a module, without its contracts in a plain build.
library() {
    if [ "${CHECKED:-0}" = 1 ]; then cat "$1"; else awk -f "$here/../../plain.awk" "$1"; fi
}

# Visits of the 27 assertions in source order, with the block edges and the
# eleven splits of a range
cat > "$tmp/visits" <<'END'
output_width_and_block_boundaries 1 1 1 1 1 1
invalid_digest_size_preserves_output 1
bounded_digest 1
streaming_block_edges_and_forks 14 385 1
full_stream_preserves_state 1
personalized_512_digest_and_range_rollback 1
streamed_512_crosses_a_full_block 129 1
range_updates_match_byte_pushes_at_every_block_join_and_refuse_atomically 385 11 1
personalized_256_resumes_after_a_full_block 1 1 1
blake2s_block_and_finalization_boundaries 1 1 1 1 1 1
END
mkdir "$tmp/tests" "$tmp/adapter"
awk -f "$here/original.awk" "$1/src/blake2.mkt" > "$tmp/original"
awk -f "$here/runtime.awk" "$tmp/original" > "$tmp/counted"
library "$tmp/counted" > "$tmp/tests/blake2.mkt"
sed -n 's/^pub fn \([a-z_0-9]*\)() -> bool uses io {$/\1/p' "$tmp/tests/blake2.mkt" > "$tmp/names"
cut -d ' ' -f 1 "$tmp/visits" | cmp -s - "$tmp/names" || { echo "compare.sh: review the BLAKE2 test inventory" >&2; exit 1; }
cp "$1/src/blake2.spec.mkt" "$1/src/blake2.proof.mkt" "$tmp/tests/"
{ echo 'fn main() -> u8 uses io {'; awk '{ print "    let ok" NR " = blake2::" $0 "();\n    if !ok" NR " { return " NR "; }" }' "$tmp/names"; echo '    0'; echo '}'; } > "$tmp/tests/run.mkt"
sh "$root/toolchain/build-tool.sh" "$compiler" "$tmp/tests/run.mkt" "$tmp/run" -- "$tmp/tests/blake2"
failed=0
"$tmp/run" > "$tmp/evaluated" || failed=$?
if [ "$failed" != 0 ]; then
    if [ "$failed" -gt 10 ]; then echo "compare.sh: the tests stopped with exit status $failed" >&2
    else echo "compare.sh: $(sed -n "${failed}p" "$tmp/names") failed" >&2; fi
    exit 1
fi
awk '{ for (i = 2; i <= NF; i++) print ++n, $i }' "$tmp/visits" > "$tmp/expected"
sort -n "$tmp/evaluated" | uniq -c | awk '{ print $2, $1 }' | diff "$tmp/expected" - >&2 ||
    { echo "compare.sh: other assertions ran" >&2; exit 1; }
echo "All 10 BLAKE2 test bodies passed ($(($(wc -l < "$tmp/expected"))) conditions, $(($(wc -l < "$tmp/evaluated"))) evaluations)"

sh "$here/adapter.sh" "$1" "$tmp/adapter/package"
cp "$tmp/adapter/package/src/"blake2.*.mkt "$tmp/adapter/"
library "$tmp/adapter/package/src/blake2.mkt" > "$tmp/adapter/blake2.mkt"
cat "$here/access.mkt" >> "$tmp/adapter/blake2.mkt"
sh "$root/toolchain/build-tool.sh" "$compiler" "$here/compare.mkt" "$tmp/compare" \
    --std "bytes byte_writer json hex utf8 little_endian fs file_args" \
    -- "$here/../../diagnostics/reference" "$here/digests" "$tmp/adapter/blake2"
"$tmp/compare" "$1/src/blake2.mkt"
