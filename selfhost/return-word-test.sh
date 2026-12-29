#!/bin/sh
# A None on the left exits before the right call. A None on the right
# cannot skip cleanup of locals which are still in scope.
set -eu
test "$#" -gt 0
ulimit -c 0
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-return-word.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$tmp/input" <<'MKT'
fn read(n: u32) -> Option<u32> uses io {
    print_uint(n as u64);
    if n == 0 { return None; }
    Some(n)
}
fn pair(x: u32, y: u32) -> Option<u32> uses io, alloc {
    let mut row: Vec<u8> = vec_new();
    let ok = vec_try_reserve(&mut row,1);
    if !ok { return None; }
    vec_push(&mut row, 11);
    return Some(read(x)? -% read(y)?);
}
fn mask(op: u32, bits: Option<u32>) -> Option<u32> {
    Some(op | bits?)
}
fn align(bits: Option<u64>, amount: Option<u32>) -> Option<u64>
    requires match amount { Some(n) => n < 64, None => true, }
{
    Some(bits? <<% amount?)
}
fn offset(value: Option<u8>) -> Option<u8> {
    Some(value? +% 1)
}
fn checked(value: Option<u8>) -> Option<u8>
    requires match value { Some(n) => n < 255, None => true, }
{
    Some(value? + 1)
}
fn main() -> u8 uses io, alloc {
    let left = pair(0,9);
    if left != None { return 1; }
    let right = pair(9,0);
    if right != None { return 2; }
    let both = pair(9,4);
    if both != Some(5) { return 3; }
    if mask(256,Some(35)) != Some(291) || mask(4,None) != None { return 4; }
    if align(Some(7),Some(3)) != Some(56) || align(None,Some(0)) != None { return 5; }
    if offset(Some(255)) != Some(0) || checked(None) != None { return 6; }
    if checked(Some(254)) != Some(255) { return 7; }
    0
}
MKT
build() {
    "$compiler" < "$1" > "$tmp/app.c"
    set -- -std=c11 -Werror=return-type -Werror=incompatible-pointer-types
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$tmp/app.c" -o "$tmp/app"
}
for compiler do
    build "$tmp/input"
    "$tmp/app" > "$tmp/output"
    printf '09094' | cmp - "$tmp/output"
    for edit in 's/checked(Some(254))/checked(Some(255))/' 's/ -% / - /;s/pair(9,4)/pair(1,4)/'; do
        sed "$edit" "$tmp/input" > "$tmp/trap"
        build "$tmp/trap"
        rc=0
        "$tmp/app" > "$tmp/out" 2> "$tmp/err" || rc=$?
        test "$rc" = 101
        grep -q 'Makoto runtime check failed' "$tmp/err"
    done
    for edit in 's/op | bits?/op | bits/' 's/op | bits?/op | bits??/' \
        's/op | bits?/op? | bits?/' 's/op | bits?/op | bits?, 1/' \
        's/op | bits?/op || bits?/' 's/op | bits?/op | bits? as u64/' \
        's/amount: Option<u32>/amount: Option<u64>/' \
        's/Some(value? + 1)/Some(value? + 1u64)/' \
        's/Some(value? + 1)/Some(value? + None?)/' \
        's/fn pair(/fn next_word(row: \&mut Vec<u8>) -> Option<u32> { Some(3) } fn pair(/;s/read(y)?/next_word(\&mut row)?/'; do
        sed "$edit" "$tmp/input" > "$tmp/bad"
        if cmp -s "$tmp/bad" "$tmp/input"; then exit 1; fi
        rc=0
        "$compiler" < "$tmp/bad" > "$tmp/bad.c" 2> "$tmp/err" || rc=$?
        if test "$rc" != 1; then echo "Expected refusal for $edit" >&2; exit 1; fi
        grep -q 'unsupported or invalid' "$tmp/err"
    done
done
echo 'Returned word operations passed ordered propagation, two traps and ten refusal checks.'
