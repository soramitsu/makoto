#!/bin/sh
# Run the original recursive program and tests with both compiler entries.
# Mutate only isolated streams, checking both exit status and diagnostics.
set -eu
seed=${1:?supply a bootstrap compiler}
here=$(dirname "$0")
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-recursive.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

if [ "$#" -eq 2 ]; then
    checked=$2
else
    cp -R "$here/src" "$tmp/checked"
    sed 's/::compile;/::compile_checked;/;s/return compile(/return compile_checked(/' \
        "$here/src/main.mkt" > "$tmp/checked/main.mkt"
    sh "$here/input.sh" "$tmp/checked" compiler statements expr storage scan modules symbols tokens number emit lex > "$tmp/driver"
    "$seed" < "$tmp/driver" > "$tmp/checked.c"
    "${CC:-cc}" -std=c11 -O2 -Werror=return-type "$tmp/checked.c" -o "$tmp/compiler"
    checked=$tmp/compiler
fi

run() {
    label=$1
    expected=$2
    shift 2
    "${CC:-cc}" -std=c11 -O2 -Werror=return-type "$@" "$tmp/program.c" -o "$tmp/program"
    code=0
    "$tmp/program" > "$tmp/out" 2> "$tmp/err" || code=$?
    if [ "$code" -ne "$expected" ]; then
        cat "$tmp/err" >&2
        printf '%s returned %d, expected %d\n' "$label" "$code" "$expected" >&2
        exit 1
    fi
    if [ "$expected" -eq 101 ]; then grep -q 'Makoto runtime check failed' "$tmp/err"; fi
}

reject() {
    code=0
    printf '%s\n' "$2" | "$checked" > "$tmp/bad.c" 2> "$tmp/err" || code=$?
    if [ "$code" -ne 1 ]; then
        printf '%s expected compiler refusal, got status %d\n' "$1" "$code" >&2
        exit 1
    fi
}

cat > "$tmp/input" <<'MKT'
mod tree;
use tree::size;

fn countdown(k: u16) -> u16
    requires k <= 20
    ensures result == k
    decreases k
{
    if k == 0 { return 0; }
    return 1u16 + countdown(k - 1);
}

fn stop(n: u64)
    decreases n
{
    if n == u64::MAX { stop(0); }
}

fn main() {
    assert size(6) == 64;
    assert size(6) == 64;
    assert countdown(19) == 19;
    stop(u64::MAX);
    stop(u64::MAX);
}

#file tree
pub fn size(depth: usize) -> usize { return expand(depth); }
fn expand(depth: usize) -> usize {
    if depth == 0 { return 1; }
    let left: usize = expand(depth - 1);
    let right: usize = expand(depth - 1);
    return left + right;
}

#spec tree
pub fn size(depth: usize) -> usize requires depth <= 6;
fn expand(depth: usize) -> usize decreases depth ensures result > 0;
MKT

for compiler in "$seed" "$checked"; do
    "$compiler" < "$tmp/input" > "$tmp/program.c"
    run recursive 0

    # Equal sibling measures are valid after a return. Neither equal nor
    # increasing measures are valid when descending into a child.
    for mutation in \
        's/expand(depth - 1)/expand(depth)/' \
        's/expand(depth - 1)/expand(depth + 1)/' \
        's/countdown(k - 1)/countdown(k)/' \
        's/countdown(k - 1)/countdown(k + 1)/' \
        's/stop(0)/stop(u64::MAX)/'
    do
        sed "$mutation" "$tmp/input" > "$tmp/changed"
        if cmp -s "$tmp/input" "$tmp/changed"; then exit 1; fi
        "$compiler" < "$tmp/changed" > "$tmp/program.c"
        run "$mutation" 101
    done
done

sed 's/result > 0/result == 0/' "$tmp/input" | "$checked" > "$tmp/program.c"
run postcondition 101
for key in '' 'true' 'other' 'result' '0' 'depth + 1' 'depth, depth' 'depth decreases depth'; do
    sed "s/decreases depth/decreases $key/" "$tmp/input" > "$tmp/changed"
    reject "measure $key" "$(cat "$tmp/changed")"
done
reject boolean 'fn f(k: bool) decreases k {} fn main() {}'
reject signed 'fn f(k: i32) decreases k {} fn main() {}'
reject mutable 'fn f(k: &mut usize) decreases k {} fn main() {}'
reject local 'fn f(k: usize) decreases n { let n: usize = k; } fn main() {}'
reject duplicate 'fn f(k: usize) decreases k decreases k {} fn main() {}'
reject late 'fn f(k: usize) decreases k requires k < 2 {} fn main() {}'
printf 'Makoto recursive scalar measure tests passed\n'
