#!/bin/sh
# Replace a fixed parameter after evaluating every element of its new value.
set -eu
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-array-assign.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
ulimit -c 0
fail() { echo "Fixed array assignment failed ($1)" >&2; exit 1; }
cat > "$tmp/start" <<'MKT'
fn swap(a: &mut [u64; 2], left: bool)
    ensures a[1] == old(a)[0]
{
    a = [if left { a[1] } else { 0 }, a[0]];
}
fn put(a: &mut [u16; 2]) {
    let pair = [7u16, 8u16];
    a = pair;
}
fn clear(a: &mut [u8; 2]) { a = [0u8; 2]; }
fn reset(a: &mut [u32; 2]) { a = [100u32, 101u32]; }
fn locate(a: &mut [usize; 2]) { a = [3usize, 4usize]; }
fn main() {
    let mut longs = [9u64, 12u64];
    swap(&mut longs, true);
    assert longs[0] == 12 && longs[1] == 9;
    swap(&mut longs, false);
    assert longs[0] == 0 && longs[1] == 12;
    let mut shorts = [0u16; 2];
    put(&mut shorts);
    assert shorts[0] == 7 && shorts[1] == 8;
    let mut bytes = [22u8; 2];
    clear(&mut bytes);
    assert bytes[0] == 0 && bytes[1] == 0;
    let mut words = [0u32; 2];
    reset(&mut words);
    assert words[0] == 100 && words[1] == 101;
    let mut indices = [0usize; 2];
    locate(&mut indices);
    assert indices[0] == 3 && indices[1] == 4;
}
MKT
build() {
    "$tool" < "$1" > "$tmp/out.c"
    set -- -std=c11 -Werror=return-type -Werror=incompatible-pointer-types "$tmp/out.c"
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" -o "$tmp/out"
}
for tool in "$1" "$2"; do
    build "$tmp/start"
    "$tmp/out" || fail swap
    sed 's/== old(a)/!= old(a)/' "$tmp/start" > "$tmp/trap"
    build "$tmp/trap"
    if "$tmp/out" > "$tmp/out.log" 2>&1; then fail postcondition; fi
    count=0
    for t in u8 u16 u32 u64 usize; do
        for form in "&[$t; 2]" "&mut [$t]" "&mut [$t; 1]" "&mut [$t; 3]"; do
            echo "fn write(a: $form) { a = [0$t; 2]; } fn main(){}" > "$tmp/bad"
            if "$tool" < "$tmp/bad" > "$tmp/out.c" 2> "$tmp/err"; then fail "$form"; fi
            count=$((count+1))
        done
    done
    for value in '[0u8; 2]' '[0u16; 1]' '[0u16; 3]' '[if true { 0u16 } else { 0u8 }, 1u16]' \
        'if true { [0u16; 2] } else { [0u16; 1] }' 'data' '&mut data'; do
        echo "fn write(a: &mut [u16; 2], data: &[u16]) { a = $value; } fn main(){}" > "$tmp/bad"
        if "$tool" < "$tmp/bad" > "$tmp/out.c" 2> "$tmp/err"; then fail "$value"; fi
        count=$((count+1))
    done
done
echo "Fixed arrays passed five element types, a snapshot trap and $count refusals in both modes."
