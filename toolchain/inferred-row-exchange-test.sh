#!/bin/sh
# A projected mem_replace inherits the complete field type, while
# vec_new still needs an explicit row element type.
set -eu
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-row-exchange.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
test "$#" -gt 0
cat > "$tmp/source" <<'MKT'
struct Batch {
    items: Vec<Vec<u8>>,
    amount: usize,
}
fn collect(n: u8) -> Option<u8> uses alloc {
    let mut rows: Vec<Vec<u8>> = vec_new();
    if !vec_try_reserve(&mut rows,1) { return None; }
    let mut row: Vec<u8> = vec_new();
    if !vec_try_reserve(&mut row,1) { return None; }
    vec_push(&mut row,n);
    vec_push(&mut rows,row);
    let mut batch = Batch { items:rows, amount:1 };
    let empty: Vec<Vec<u8>> = vec_new();
    let saved = mem_replace(&mut batch.items,empty);
    if saved.len() != batch.amount || batch.items.len() != 0 { return None; }
    Some(first(&saved[0]))
}
fn first(row: &[u8]) -> u8 { row[0] }
fn main() -> u8 uses alloc {
    if collect(42) != Some(42) { return 1; }
    0
}
MKT
build() {
    "$tool" < "$1" > "$tmp/code.c"
    set -- -std=c11 -Werror=return-type -Werror=incompatible-pointer-types
    if test "${SANITIZE:-0}" = 1; then set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all; fi
    "${CC:-cc}" "$@" "$tmp/code.c" -o "$tmp/run"
}
mutate() {
    sed "$1" "$tmp/source" > "$tmp/bad"
    if cmp -s "$tmp/source" "$tmp/bad"; then echo "Missing control for $1" >&2; exit 1; fi
}
reject() {
    mutate "$1"
    code=0
    "$tool" < "$tmp/bad" > "$tmp/invalid.c" 2> "$tmp/err" || code=$?
    test "$code" = 1 && grep -q 'unsupported or invalid' "$tmp/err" || {
        echo "Expected rejection for $1" >&2; exit 1;
    }
}
for tool do
    build "$tmp/source"
    "$tmp/run"
    mutate 's/let saved =/let saved: Vec<Vec<u8>> =/'
    build "$tmp/bad"
    "$tmp/run"
    reject 's/let mut batch/let batch/'
    reject 's/mem_replace(\&mut batch/mem_replace(\&batch/'
    reject 's/let empty: Vec<Vec<u8>>/let empty/'
    reject 's/let empty: Vec<Vec<u8>>/let empty: Vec<u8>/'
    reject 's/let saved =/let saved: Vec<u8> =/'
    reject 's/batch.items,empty/batch.amount,empty/'
    reject 's/if saved.len()/let stale = empty.len();if saved.len()/'
done
echo 'Inferred and annotated row exchanges passed with seven refusal controls.'
