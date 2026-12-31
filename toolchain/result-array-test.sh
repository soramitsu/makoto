#!/bin/sh
# A successful Result owns its bytes independent of the callee frame.
set -eu
test "$#" -gt 0
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-result-array.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$tmp/source" <<'MKT'
fn block(x: u8) -> [u8;3] {
    [x, 12, 15]
}
fn load(x: u8) -> Result<[u8;3],i64>
    ensures match result { Ok(_) => true, Err(e) => e == -12, }
{
    if x == 0 { return Err(-12); }
    Ok(block(x))
}
fn twice(x: u8) -> Result<[u8;3], i64> {
    let first = match load(x) {
        Ok(a) => a,
        Err(e) => { return Err(e); },
    };
    let next = match load(27) {
        Ok(b) => b,
        Err(e) => { return Err(e); },
    };
    if next[0] != 27 { return Err(-8); }
    Ok(first)
}
fn main() -> u8 {
    let result1 = twice(9);
    match result1 {
        Ok(v) => { if v.len() != 3 || v[0] != 9 || v[1] != 12 || v[2] != 15 { return 1; } },
        Err(_) => { return 2; },
    }
    let result2 = twice(0);
    match result2 {
        Ok(_) => { return 3; },
        Err(e) => { if e != -12 { return 4; } },
    }
    0
}
MKT
for tool do
    "$tool" < "$tmp/source" > "$tmp/out.c"
    set -- -std=c11 -Werror=incompatible-pointer-types -Werror=return-type
    if [ "${SANITIZE:-0}" = 1 ]; then set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all; fi
    "${CC:-cc}" "$@" "$tmp/out.c" -o "$tmp/out"
    "$tmp/out"
    for edit in 's/Ok(block(x))/Ok([1u8,2])/' \
        's/Ok(first)/Ok([1u8,2,3,4])/' \
        's/Ok(first)/Ok([1u32,2,3])/' \
        's/Ok(first)/Ok(\&first)/' \
        's/\[u8;3\],i64/[u8;65536],i64/' \
        's/\[u8;3\],i64/[u8;3],u64/' \
        's/Err(-12)/Err(false)/' \
        's/let first = match/let first: [u8;2] = match/'
    do
        sed "$edit" "$tmp/source" > "$tmp/bad"
        if cmp -s "$tmp/source" "$tmp/bad" || "$tool" < "$tmp/bad" > "$tmp/bad.c" 2> "$tmp/err"; then
            echo "Invalid array result accepted for $edit" >&2
            exit 1
        fi
    done
done
echo 'Checked returned array results, error propagation and eight invalid shapes.'
