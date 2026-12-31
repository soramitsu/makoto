#!/bin/sh
# A direct Result returns exactly one fresh vector. Only its successful
# capture may initialize an owner and failure must leave the function.
set -eu
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-fresh-result.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
ulimit -c 0
test "$#" -gt 0
cat > "$tmp/source" <<'MKT'
fn batch(ok: bool) -> Result<Vec<Vec<u8>>,i64> uses alloc {
    let mut rows: Vec<Vec<u8>> = vec_new();
    if !vec_try_reserve(&mut rows,1) { return Err(-12); }
    let mut row: Vec<u8> = vec_new();
    if !vec_try_reserve(&mut row,1) { return Err(-12); }
    vec_push(&mut row,41);
    vec_push(&mut rows,row);
    if !ok { return Err(-1); }
    Ok(rows)
}
fn unit(ok: bool) -> Result<Vec<u8>,i64> uses alloc {
    let mut out: Vec<u8> = vec_new();
    if !vec_try_reserve(&mut out,1) { return Err(-12); }
    vec_push(&mut out,1);
    if !ok { return Err(-1); }
    Ok(out)
}
fn byte(row: &[u8]) -> u8 { row[0] }
fn run(a: bool, b: bool) -> Option<u8> uses alloc {
    let all = match batch(a) {
        Ok(rows) => rows,
        Err(_) => { return None; },
    };
    let single = match unit(b) {
        Ok(row) => row,
        Err(_) => { return None; },
    };
    if all.len() != 1 || all[0].len() != 1 { return None; }
    Some(byte(&all[0]) + single[0])
}
fn main() -> u8 uses alloc {
    if run(false,true) != None { return 1; }
    if run(true,false) != None { return 2; }
    if run(true,true) != Some(42) { return 3; }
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
    mutate 's/let all =/let all: Vec<Vec<u8>> =/;s/let single =/let single: Vec<u8> =/'
    build "$tmp/bad"
    "$tmp/run"
    reject 's/let all =/let all: Vec<u8> =/'
    reject 's/let single =/let single: Vec<Vec<u8>> =/'
    reject 's/Ok(rows) => rows/Ok(_) => rows/'
    reject 's/Ok(rows) => rows/Ok(rows) => all/'
    reject 's/Ok(rows) => rows/Ok(rows) => rows[0]/'
    reject 's/Ok(row) => row/Ok(row) => all/'
    reject 's/Err(_) => { return None; }/Err(_) => { }/'
    reject 's/let all = match batch(a)/let slot = batch(a);let all = match slot/'
    reject 's/let single = match unit(b)/let slot = unit(b);let single = match slot/'
    reject 's/let single =/let saved = rows.len();let single =/'
    reject '/^fn run/s/ uses alloc//'
done
echo 'Fresh Result vector transfers passed both payload types and eleven refusal controls.'
