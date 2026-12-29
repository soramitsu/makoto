#!/bin/sh
# Check ownership of all live rows after a successful return or a later failure.
set -eu
test "$#" -gt 0
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-row-result.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$tmp/source" <<'MKT'
fn assemble(ok: bool) -> Result<Vec<Vec<u8>>, i64> uses alloc
    ensures match result { Ok(rows) => rows.len() == 1, Err(e) => e == -12, }
{
    let mut out: Vec<Vec<u8>> = vec_new();
    let space = vec_try_reserve(&mut out, 1);
    if !space { return Err(-12); }
    let mut row: Vec<u8> = vec_new();
    let room = vec_try_reserve(&mut row, 1);
    if !room { return Err(-12); }
    vec_push(&mut row, 97);
    vec_push(&mut out, row);
    if !ok { return Err(-12); }
    Ok(out)
}
fn forward(ok: bool, cancel: bool) -> Result<Vec<Vec<u8> >, i64> uses alloc {
    let packet = assemble(ok);
    if cancel { return Err(-5); }
    packet
}
fn main() -> u8 uses alloc {
    let a = forward(true, false);
    match a {
        Ok(v) => { if v.len() != 1 { return 1; } },
        Err(_) => { return 2; },
    }
    let b = forward(false, false);
    match b {
        Ok(_) => { return 3; },
        Err(e) => { if e != -12 { return 4; } },
    }
    let c = forward(true, true);
    match c {
        Ok(_) => { return 5; },
        Err(e) => { if e != -5 { return 6; } },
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
    for edit in 's/Ok(out)/Ok(row)/' \
        's/Ok(out)/Ok(\&out)/' \
        's/Ok(out)/Ok(vec_new())/' \
        's/Err(-5)/Err(false)/' \
        's/Vec<Vec<u8>>, i64/Vec<Vec<u16>>, i64/' \
        's/Vec<Vec<u8>>, i64/Vec<Vec<u8>>, usize/' \
        's/let packet = assemble(ok);/let packet = assemble(ok); let duplicate = packet;/' \
        's/let packet = assemble(ok);/let packet = assemble(ok); let duplicate = assemble(ok); duplicate = packet;/'
    do
        sed "$edit" "$tmp/source" > "$tmp/bad"
        if cmp -s "$tmp/source" "$tmp/bad" || "$tool" < "$tmp/bad" > "$tmp/bad.c" 2> "$tmp/err"; then
            echo "Invalid row result accepted for $edit" >&2
            exit 1
        fi
    done
done
echo 'Checked successful, failed and discarded row results with eight refusals.'
