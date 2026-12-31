#!/bin/sh
# Run the writer tests, then compile the specialized rules a second time.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../.." && pwd -P)
seed=${1:-$here/../../../target/toolchain/makoto-seed}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-writers.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
sh "$here/../hidden-build.sh" "$seed" writers "$tmp/write" "$tmp/tests"
"$tmp/tests"
"$tmp/write" --records > "$tmp/records"
diff -u "$here/expected.jsonl" "$tmp/records"
reject() {
    status=0
    "$tmp/write" "$@" > "$tmp/out" 2> "$tmp/err" || status=$?
    test "$status" = 2 && test ! -s "$tmp/out" && grep -q '^usage: writers ' "$tmp/err"
}
reject
reject --source-extra
reject --records --source
reject --loops --arrays
reject --counts --records
reject --graphs --source
reject --graph
reject --count
reject ''
"$tmp/write" --source > "$tmp/code.mkt"
cat "$here/replay.mkt" >> "$tmp/code.mkt"
"$seed" < "$tmp/code.mkt" > "$tmp/code.c"
set --
if [ "${SANITIZE:-0}" = 1 ]; then
    set -- -fsanitize=address,undefined -fno-sanitize-recover=all
fi
set -- -std=c11 -O2 -fwrapv -fno-strict-aliasing -Werror=return-type -Werror=incompatible-pointer-types "$@"
"${CC:-cc}" "$@" -DMAKOTO_TEST "$tmp/code.c" -o "$tmp/replay"
"$tmp/replay"

"$tmp/write" --loops > "$tmp/loops.mkt"
cat "$here/loop_replay.mkt" >> "$tmp/loops.mkt"
"$seed" < "$tmp/loops.mkt" > "$tmp/loops.c"
"${CC:-cc}" "$@" -DMAKOTO_TEST "$tmp/loops.c" -o "$tmp/loops"
"$tmp/loops"

"$tmp/write" --counts > "$tmp/counts.mkt"
cat "$here/count_replay.mkt" "$here/direct_replay.mkt" "$here/fold_replay.mkt" >> "$tmp/counts.mkt"
"$seed" < "$tmp/counts.mkt" > "$tmp/counts.c"
"${CC:-cc}" "$@" -DMAKOTO_TEST "$tmp/counts.c" -o "$tmp/counts"
"$tmp/counts"

"$tmp/write" --graphs > "$tmp/graphs.mkt"
cat "$here/graph_replay.mkt" >> "$tmp/graphs.mkt"
"$seed" < "$tmp/graphs.mkt" > "$tmp/graphs.c"
"${CC:-cc}" "$@" -DMAKOTO_TEST "$tmp/graphs.c" -o "$tmp/graphs"
"$tmp/graphs"

# The seed executes flat bytes. Check the fixed-width row declarations
# and parse both forms with the independent Makoto syntax modules.
"$tmp/write" --arrays > "$tmp/arrays.mkt"
for width in 1 2 3 4 5 6 7 8; do
    grep -Fq "fn alternate$width(x0: u8, count: usize) -> Vec<[u8; $width]>" "$tmp/arrays.mkt"
done
grep -Fq 'Result<Vec<[u8; 8]>, AllocError>' "$tmp/arrays.mkt"
grep -Fq 'fn raw_size(node: &Branch, remaining: u64)' "$tmp/arrays.mkt"
grep -Fq 'let units = raw_size(&node, u64::MAX);' "$tmp/arrays.mkt"
grep -Fq 'fn raw_fast(node: &Branch) -> Result<Vec<[u8; 1]>, AllocError>' "$tmp/arrays.mkt"
mkdir "$tmp/parse"
cp "$here/parse_rows.mkt" "$tmp/parse/main.mkt"
cp "$root"/std/utf8*.mkt "$root/toolchain/base/diag.mkt" "$tmp/parse/"
mods='syn_ast syn_unicode syn_codes syn_lex syn_check syn_parse'
for name in $mods; do cp "$root/toolchain/syntax/$name.mkt" "$tmp/parse/"; done
# shellcheck disable=SC2086
sh "$root/toolchain/input.sh" "$tmp/parse" utf8 diag $mods > "$tmp/input"
"$seed" < "$tmp/input" > "$tmp/parse.c"
"${CC:-cc}" "$@" "$tmp/parse.c" -o "$tmp/parser"
"$tmp/parser" < "$tmp/arrays.mkt"
"$tmp/parser" < "$tmp/loops.mkt"
"$tmp/parser" < "$tmp/counts.mkt"
"$tmp/parser" < "$tmp/graphs.mkt"
printf '%s\n' 'fn broken() -> Vec<[u8; 2> uses alloc { vec_new() }' > "$tmp/bad.mkt"
status=0
"$tmp/parser" < "$tmp/bad.mkt" 2> "$tmp/error" || status=$?
test "$status" = 1 && grep -q 'rows.mkt:' "$tmp/error"
