#!/bin/sh
# Transfer a fresh byte allocation from a terminal Result match. Free
# unreturned successful payloads on an early exit from the arm.
set -eu
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-result-option.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
test "$#" -gt 0
cat > "$tmp/source" <<'MKT'
fn make(n: u8) -> Result<Vec<u8>,i64> uses alloc {
    let mut data: Vec<u8> = vec_new();
    if !vec_try_reserve(&mut data,1) { return Err(-12); }
    vec_push(&mut data,n);
    if n == 0 { return Err(-1); }
    Ok(data)
}
fn filter(n: u8) -> Option<Vec<u8>> uses alloc {
    match make(n) {
        Ok(bytes) => {
            if bytes.len() != 1 || bytes[0] == 1 { return None; }
            Some(bytes)
        },
        Err(_) => None,
    }
}
fn forward(n: u8) -> Option<Vec<u8>> uses alloc {
    match make(n) {
        Ok(bytes) => Some(bytes),
        Err(_) => None,
    }
}
fn sample(n: u8) -> Option<u8> uses alloc {
    let a = forward(n)?;
    let b = filter(n)?;
    Some(a[0]+b[0])
}
fn main() -> u8 uses alloc {
    if sample(0) != None { return 1; }
    if sample(1) != None { return 2; }
    if sample(2) != Some(4) { return 3; }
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
    mutate 's/>,i64>/>,AllocError>/;s/Err(-12)/Err(AllocError)/;s/Err(-1)/Err(AllocError)/'
    build "$tmp/bad"
    "$tmp/run"
    reject 's/Ok(bytes) => Some(bytes)/Ok(bytes) => Some(n)/'
    reject 's/Ok(bytes) => Some(bytes)/Ok(bytes) => Some(\&bytes)/'
    reject 's/Ok(bytes) => Some(bytes)/Ok(other) => Some(bytes)/'
    reject 's/Err(_) => None/Err(_) => Some(bytes)/'
    reject 's/match make(n)/let stored = make(n);match stored/'
    reject '/^fn filter/s/ uses alloc//'
    reject 's/if bytes.len()/bytes[0] = 1; if bytes.len()/'
    reject 's/match make(n)/match make(true)/'
done
echo 'Terminal Result conversion passed both error types and eight refusal controls.'
