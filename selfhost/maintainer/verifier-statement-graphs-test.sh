#!/bin/sh
# Exercise the public graph, projection, selection and bounds modules together.
# Use the statement parser and in-memory helpers from the installed verifier.
# The full statement archive and stream boundaries were checked against S0.
set -eu
if [ "$#" -lt 2 ] || [ "$#" -gt 3 ]; then
    echo "usage: $0 BIN LIFT_LOANS [NEW_PACKAGE]" >&2
    exit 2
fi
bin=$1
lift=$2
here=$(CDPATH='' cd "$(dirname "$0")/.." && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-statement-graphs.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
pkg=${3:-$work/pkg}
mkdir "$pkg"
mkdir "$pkg/src"
cp "$here/Kamotsu.toml" "$here/Kotowari.toml" "$pkg/"
sed '/^\/\/ Only ENOENT/,/^pub fn put_decimal/{ /^pub fn put_decimal/!d; }' "$here/tools/files.mkt" > "$pkg/src/files.mkt"
sed '/^pub fn argument_absent/,/^pub fn put_decimal/{ /^pub fn put_decimal/!d; }' "$here/tools/files.spec.mkt" > "$pkg/src/files.spec.mkt"
sed -n '/^pub fn witness_unsigned(/,/^}/p' "$here/tools/witness.mkt" > "$pkg/src/witness.mkt"
sed -n '/^pub fn witness_unsigned(/,/^example witness_unsigned.*forbids 0;/p' "$here/tools/witness.spec.mkt" > "$pkg/src/witness.spec.mkt"
sed '/^\/\/ A stream of many/,$d' "$here/tools/statement.mkt" > "$pkg/src/statement.mkt"
sed '/^pub fn read_statements/,/^example read_statements.*forbids/d' "$here/tools/statement.spec.mkt" > "$pkg/src/statement.spec.mkt"
cp "$here/tools/reduce.mkt" "$here/tools/reduce.spec.mkt" "$pkg/src/"
for name in lower projection ranges selection; do
    "$lift" < "$here/tools/$name.mkt" > "$pkg/src/$name.mkt"
    cp "$here/tools/$name.spec.mkt" "$pkg/src/"
done
{
    for name in files lower projection ranges reduce selection statement witness; do
        echo "mod $name;"
    done
    echo 'fn main() {}'
} > "$pkg/src/main.mkt"
"$bin/makoto-package" source "$pkg" > "$work/source"
"$bin/makoto-derive" inventory-full "$work/source" > "$work/archive"
if command -v sha256sum >/dev/null 2>&1; then
    hash=$(sha256sum < "$work/archive")
else
    hash=$(shasum -a 256 < "$work/archive")
fi
test "${hash%% *}" = 4b2d51edc982050ea445911d2fb6816f33a9a81d21a3bb53e25193c67b8868df
# Commit each of the 95 nonempty function groups, followed by the 104
# obligations contributed by all 52 public examples as a final group.
"$bin/makoto-derive" replay-stream "$work/source" > "$work/stream"
echo 'makoto-stream-replay/1 2832 sha256:6f6c6f44965f3bd0817763fa031d7a1d0fe79d2363f58f9b544552699ef906da' | cmp - "$work/stream"

reject() {
    mode=$1
    item=$2
    edit=$3
    sed "$edit" "$work/source" > "$work/fault"
    if cmp -s "$work/source" "$work/fault"; then echo "Mutation absent $edit" >&2; exit 1; fi
    rc=0
    "$bin/makoto-derive" "$mode" "$work/fault" > "$work/bad" 2> "$work/err" || rc=$?
    test "$rc" -eq 1
    test ! -s "$work/bad"
    grep -q "^Cannot establish $item#" "$work/err"
}
reject inventory-full lower::lower_gcd '/if r >= y { return 0; }/d'
reject inventory-full lower::scalar_form '/invariant j >= 3$/d'
reject inventory-full projection::make '/invariant k < 32749$/d'
reject inventory-full projection::case_term '/if bit > 1 { return 0; }/d'
reject replay-stream ranges::bounds_only '/if key == 0 || key > 65529 { return false; }/d'
reject replay-stream ranges::cover_reads '/^    if table.len() != 49143 || xs == 0/s/ || length == 0//'
reject replay-stream selection::rank_premises '/if left >= before { return false; }/d'
reject replay-stream selection::rank_premises '/if marked > 1 || overlap >= 1024 { return false; }/d'
reject inventory-full ranges::@example2 '/^example bounds_only(/s/forbids true/forbids false/'
reject inventory-full selection::@example4 '/^example frame_premises(/s/forbids false/forbids true/'

sed '/^fn main() {}/,$d' "$work/source" > "$work/run"
cat >> "$work/run" <<'MKT'
use files::bytes_equal;
use lower::statement_graph;
use lower::tree_graph;
use projection::boolean_source;
use projection::case_choice;
use projection::case_rewrite;
use projection::focus_make;
use ranges::bounds_only;
use selection::frame_premises;
use selection::select_premises;
use statement::statement_tree;

fn check_projection() uses alloc {
    let mut m: [u64; 65535] = [0; 65535];
    let mut ctx: [u64; 65535] = [0; 65535];
    let mut goal: [u64; 1026] = [0; 1026];
    let ok = boolean_source(b"True", &mut m, &mut ctx, &mut goal);
    let same = focus_make(&mut m, &mut ctx, 2, 1, 0);
    let bad = focus_make(&mut m, &mut ctx, 55, 1, 0);
    assert ok && same == 4 && goal[1] == 4 && bad == 0;
    let v = focus_make(&mut m, &mut ctx, 5, 1, 2);
    let yes = focus_make(&mut m, &mut ctx, 4, 1, 0);
    let no = focus_make(&mut m, &mut ctx, 3, 0, 0);
    let left = focus_make(&mut m, &mut ctx, 16, v as u64, yes as u64);
    let right = focus_make(&mut m, &mut ctx, 16, v as u64, no as u64);
    let either = focus_make(&mut m, &mut ctx, 23, left as u64, right as u64);
    assert left != 0 && right != 0 && left != right && either != 0;
    goal[0] = 1;
    goal[1] = left as u64;
    goal[2] = either as u64;
    let a = case_choice(&m, &goal, false);
    let b = case_choice(&m, &goal, true);
    assert a == left && b == right;
    let changed = case_rewrite(true, &mut m, &mut ctx, &mut goal, a);
    assert changed && goal[0] == 2 && goal[1] == 4 && goal[3] == left as u64;
    goal[0] = 1025;
    let rejected = case_rewrite(false, &mut m, &mut ctx, &mut goal, 0);
    assert !rejected && goal[0] == 1025;
}

fn check_selection() {
    let mut m: [u64; 65535] = [0; 65535];
    m[4] = 5;
    m[5] = 1;
    m[8] = 5;
    m[9] = 2;
    let mut goal: [u64; 1026] = [0; 1026];
    goal[0] = 2;
    goal[1] = 4;
    goal[2] = 8;
    goal[3] = 4;
    let selected = select_premises(&m, &mut goal, 1);
    assert selected && goal[0] == 1 && goal[2] == 4;
    let framed = frame_premises(&m, &mut goal, true);
    assert framed && goal[0] == 1 && goal[2] == 4;
    let cleared = select_premises(&m, &mut goal, 0);
    assert cleared && goal[0] == 0;
    goal[1] = 65532;
    let rejected = select_premises(&m, &mut goal, 1);
    assert !rejected;
}

fn check_graphs() uses alloc {
    let mut tree: [u64; 65535] = [0; 65535];
    let claim = statement_tree(b"True", &mut tree);
    let mut direct: Vec<u8> = vec_new();
    let mut lowered: Vec<u8> = vec_new();
    let ok = statement_graph(b"True", false, &mut direct);
    let parsed = tree_graph(&tree, claim, &mut lowered);
    let exact = bytes_equal(&direct, b"1,1,1\n0,1\n0,0\n");
    let equal = bytes_equal(&direct, &lowered);
    assert ok && parsed && exact && equal;
    let overwritten = statement_graph(b"False", false, &mut direct);
    let retained = bytes_equal(&direct, &lowered);
    assert !overwritten && retained;
    let proven = bounds_only(b"(((2 : Int) * (3 : Int)) < (7 : Int))");
    let refuted = bounds_only(b"(((2 : Int) * (3 : Int)) < (6 : Int))");
    let malformed = bounds_only(b"((2 : Int) < (4 : Int)");
    assert proven && !refuted && !malformed;
}

fn main() uses alloc {
    check_projection();
    check_selection();
    check_graphs();
}
MKT
sed -n '/^#file files/,$p' "$work/source" >> "$work/run"
for tool in makoto-seed makoto-checked; do
    "$bin/$tool" < "$work/run" > "$work/run.c"
    set -- -std=c11 -Werror=return-type -O1
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$work/run.c" -o "$work/program"
    "$work/program"
done
echo 'Matched both 2832-goal inventories, rejected ten mutations and ran twelve assertions in both modes.'
