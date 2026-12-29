#!/bin/sh
# A removed byte row replaces a local owner's storage only after
# evaluating its index. Other rows keep their order and ownership.
set -eu
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-removed-row.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
ulimit -c 0
test "$#" -gt 0
cat > "$tmp/source" <<'MKT'
fn make(n: u8) -> Option<Vec<u8>> uses alloc {
    let mut row: Vec<u8> = vec_new();
    if !vec_try_reserve(&mut row,1) { return None; }
    vec_push(&mut row,n);
    Some(row)
}
fn replace(start: usize) -> Option<u8> uses alloc {
    let mut rows: Vec<Vec<u8>> = vec_new();
    if !vec_try_reserve(&mut rows,3) { return None; }
    let first = make(3)?;
    vec_push(&mut rows,first);
    let second = make(5)?;
    vec_push(&mut rows,second);
    let last = make(7)?;
    vec_push(&mut rows,last);
    let mut item = make(1)?;
    item = vec_remove(&mut rows,start);
    if rows.len() != 2 { return None; }
    let saved = item[0];
    item = vec_remove(&mut rows,item.len()-1);
    if rows.len() != 1 { return None; }
    let answer = saved * 10 + item[0];
    Some(answer)
}
fn main() -> u8 uses alloc {
    if replace(0) != Some(35) { return 1; }
    if replace(1) != Some(53) { return 2; }
    if replace(2) != Some(73) { return 3; }
    0
}
MKT
build() {
    "$tool" < "$1" > "$tmp/code.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types "$tmp/code.c" -o "$tmp/run"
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
    reject 's/let mut item/let item/'
    reject 's/vec_remove(\&mut rows,start)/vec_remove(\&rows,start)/'
    reject 's/rows,start/rows,true/'
    reject 's/rows,start/rows,start,start/'
    reject 's/rows,start/item,start/'
    reject 's/rows,start/rows,rows.len()-1/'
    reject 's/rows,start);/rows,start) + 1;/'
    reject 's/item = vec_remove/item += vec_remove/'
    reject 's/let saved =/let bad = second[0];let saved =/'
    mutate 's/replace(2)/replace(3)/'
    build "$tmp/bad"
    code=0
    "$tmp/run" > "$tmp/out" 2>&1 || code=$?
    test "$code" = 101 && grep -q 'Makoto runtime check failed' "$tmp/out" || {
        echo "Expected bounds trap for missing row" >&2; exit 1;
    }
done
echo 'Removed rows transferred ownership and retained order with nine refusals and a bounds trap.'
