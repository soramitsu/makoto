#!/bin/sh
# Run the writer tests, then compile the specialized rules a second time.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../.." && pwd -P)
seed=${1:-$here/../../../target/toolchain/makoto-seed}
tool="$root/toolchain"
identity="$here/../identity/src"
core_std="bytes decimal json sha256 byte_writer little_endian hex json_value json_string utf8 json_object json_text byte_index"
build_replay() {
    sh "$here/build-core.sh" "$seed" "$here/compare.mkt" "$@" \
        --std "$core_std binary64 statistics file_args file_buffer file_snapshot path fs json_order" \
        -- "$here/comparison" "$here/finite" "$here/case_text" "$here/paired" "$here/prefixes" \
        "$here/../lookup/lookup_replay" "$here/../lookup/panel" "$here/../lookup/stride" \
        "$here/../hidden_graph/data" \
        "$here/graph_args" "$here/graph_rows" "$here/graph_domain" "$here/tree_input" "$here/tree_domain" \
        "$identity/ids" "$identity/layout" "$identity/literals" "$identity/values" "$identity/blocks" "$identity/graph" \
        "$here/layout_check" "$here/layout_tests" "$here/tree_input_tests" "$here/allocation_tests"
}
if [ "$seed" = --build-replay ]; then
    test "$#" -eq 3 || exit 2
    seed=$2
    build_replay "$3"
    exit
fi
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-writers.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
sh "$here/../hidden-build.sh" "$seed" writers "$tmp/write" "$tmp/tests"
"$tmp/tests"
# Link Core types separately from the model studies. These tests use
# canonical Core programs and the interpreter's heap representation.
build_replay "$tmp/learn-replay" --tests "$tmp/layout-tests"
"$tmp/layout-tests"
# Compile a canonical partial program independently of the comparison tool.
sh "$tool/build-tool.sh" "$seed" "$here/replay_fixture.mkt" "$tmp/replay-fixture" \
    --std "$core_std" -- "$tool"/core/wire "$tool"/core/declarations "$tool"/core/execution \
    "$tool"/core/specs "$tool"/image/image "$tool"/image/core_ids "$tool"/image/core_types "$tool"/validate/val_asm
"$tmp/replay-fixture" > "$tmp/program.json"
printf '%s\n' '{"kind":"graph","max_nodes":2,"max_edges":1,"values":[0,1]}' > "$tmp/ordinary"
printf '%s\n' '{"values":[0,1],"max_edges":1,"max_nodes":2,"kind":"gr\u0061ph","allocation":"success"}' > "$tmp/default"
printf '%s\n' '{"kind":"graph","max_nodes":2,"max_edges":1,"values":[0,1],"allocation":"all"}' > "$tmp/all"
compare_rows() {
    "$tmp/learn-replay" "$tmp/program.json" model::teacher model::candidate "$@"
}
refuse_replay() {
    status=0
    "$tmp/learn-replay" "$@" > "$tmp/out" 2> "$tmp/err" || status=$?
    test "$status" = 1 && test ! -s "$tmp/out" && grep -q '^learn-replay: finite comparison refused' "$tmp/err"
}
compare_rows "$tmp/ordinary" > "$tmp/normal.json"
grep -q '"method":"exhaustive-interpreter-v1"' "$tmp/normal.json"
compare_rows "$tmp/default" "$tmp/normal.json" > "$tmp/out"
test ! -s "$tmp/out"
compare_rows "$tmp/all" > "$tmp/all.json"
grep -q '"method":"exhaustive-allocations-v1"' "$tmp/all.json"
grep -q '"max_queries":1,' "$tmp/all.json"
grep -q '"paths":48,' "$tmp/all.json"
# Each successful call executes six statements. The failed path skips the push.
for key in candidate_steps teacher_steps; do
    grep -q "\"$key\":144[,}]" "$tmp/normal.json"
    grep -q "\"$key\":264[,}]" "$tmp/all.json"
done
for report in "$tmp/normal.json" "$tmp/all.json"; do
    grep -q '"inputs":24,' "$report"
    grep -q '"output_rows":24,' "$report"
    grep -q '"coordinates":24,' "$report"
done
compare_rows "$tmp/all" "$tmp/all.json" > "$tmp/out"
test ! -s "$tmp/out"
for other in model::teacher model::wrong model::absent candidate; do
    refuse_replay "$tmp/program.json" model::teacher "$other" "$tmp/all"
done
# The result values still agree after this capacity change. The executable
# identity changes, so the old report must no longer verify.
sed 's/"value":"20"/"value":"21"/' "$tmp/program.json" > "$tmp/changed"
"$tmp/learn-replay" "$tmp/changed" model::teacher model::candidate "$tmp/all" > "$tmp/new"
refuse_replay "$tmp/changed" model::teacher model::candidate "$tmp/all" "$tmp/all.json"
sed 's/"paths":48/"paths":47/' "$tmp/all.json" > "$tmp/incomplete"
refuse_replay "$tmp/program.json" model::teacher model::candidate "$tmp/all" "$tmp/incomplete"
refuse_replay "$tmp/program.json" model::teacher model::candidate "$tmp/all" "$tmp/normal.json"
refuse_replay "$tmp/program.json" model::teacher model::candidate "$tmp/all" "$tmp/all.json" extra
# Reject an invalid declaration even if neither function calls it.
sed 's/"local":0/"local":999/' "$tmp/program.json" > "$tmp/invalid"
refuse_replay "$tmp/invalid" model::teacher model::candidate "$tmp/all"
sed 's/"consts":\[\],"entry":null/"entry":null,"consts":[]/' "$tmp/program.json" > "$tmp/reordered"
refuse_replay "$tmp/reordered" model::teacher model::candidate "$tmp/all"
# Four labels per vertex give 4 singletons and 2*16 two-node trees.
# Each has two step choices and a successful or failed reservation.
printf '%s\n' '{"kind":"tree","max_nodes":2,"values":[-128,127],"steps":[0,18446744073709551615],"allocation":"all"}' > "$tmp/tree"
"$tmp/learn-replay" "$tmp/program.json" model::tree model::wide "$tmp/tree" > "$tmp/tree.json"
grep -q '"inputs":72,' "$tmp/tree.json"
grep -q '"paths":144,' "$tmp/tree.json"
grep -q '"output_rows":72,' "$tmp/tree.json"
grep -Fq '"steps":[0,18446744073709551615],"values":[-128,127]' "$tmp/tree.json"
"$tmp/learn-replay" "$tmp/program.json" model::tree model::wide "$tmp/tree" "$tmp/tree.json" > "$tmp/out"
test ! -s "$tmp/out"
refuse_replay "$tmp/program.json" model::tree model::wide "$tmp/all"
refuse_replay "$tmp/program.json" model::teacher model::candidate "$tmp/tree"
sed 's/-128/-129/' "$tmp/tree" > "$tmp/range"
refuse_replay "$tmp/program.json" model::tree model::wide "$tmp/range"
sh "$here/../lookup/replay-check.sh" "$tmp/learn-replay"
# Exercise the same comparison with a package lowered by the Makoto frontend.
KEEP="$tmp/front" sh "$tool/front/check.sh" "$seed" makotoc
sh "$here/equivalence/check.sh" "$tmp/front/makotoc" "$tmp/learn-replay"
sh "$here/../dynamic/check.sh" "$seed" "$tmp/front/makotoc"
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
reject --vertices --graphs
reject --postorder --counts
reject --post
reject --vertex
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

"$tmp/write" --vertices > "$tmp/vertices.mkt"
cat "$here/vertex_replay.mkt" >> "$tmp/vertices.mkt"
"$seed" < "$tmp/vertices.mkt" > "$tmp/vertices.c"
"${CC:-cc}" "$@" -DMAKOTO_TEST "$tmp/vertices.c" -o "$tmp/vertices"
"$tmp/vertices"

"$tmp/write" --postorder > "$tmp/postorder.mkt"
cat "$here/tree_replay.mkt" >> "$tmp/postorder.mkt"
"$seed" < "$tmp/postorder.mkt" > "$tmp/postorder.c"
"${CC:-cc}" "$@" -DMAKOTO_TEST "$tmp/postorder.c" -o "$tmp/postorder"
"$tmp/postorder"

# The seed executes flat bytes. Check the fixed-width row declarations
# and parse both forms with the independent Makoto syntax modules.
"$tmp/write" --arrays > "$tmp/arrays.mkt"
for width in 1 2 3 4 5 6 7 8; do
    grep -Fq "fn alternate$width(x0: u8, count: usize) -> Vec<[u8; $width]>" "$tmp/arrays.mkt"
    ty="Vec<[u8; $width]>"
    if [ "$width" = 8 ]; then ty="Result<$ty, AllocError>"; fi
    grep -Fq "fn vertex_array$width(v0: &[u8], v1: &[u8], src: &[u32], dst: &[u32]) -> $ty" "$tmp/arrays.mkt"
    grep -Fq "fn tree_array$width(input: &[u64]) -> $ty" "$tmp/arrays.mkt"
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
"$tmp/parser" < "$tmp/vertices.mkt"
"$tmp/parser" < "$tmp/postorder.mkt"
printf '%s\n' 'fn broken() -> Vec<[u8; 2> uses alloc { vec_new() }' > "$tmp/bad.mkt"
status=0
"$tmp/parser" < "$tmp/bad.mkt" 2> "$tmp/error" || status=$?
test "$status" = 1 && grep -q 'rows.mkt:' "$tmp/error"
