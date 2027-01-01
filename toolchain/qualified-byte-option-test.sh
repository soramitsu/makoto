#!/bin/sh
# A qualified call can move an optional byte vector through ?.
set -eu
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-qualified-bytes.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Qualified byte vector propagation failed (%s)\n' "$1" >&2; exit 1; }
cat > "$tmp/source" <<'MKT'
mod buffers;
fn extend(input: &[u8]) -> Option<Vec<u8>> uses alloc {
    let mut data = buffers::copy(&input)?;
    if !vec_try_reserve(&mut data, 1) { return None; }
    vec_push(&mut data, 33);
    Some(data)
}
fn verify(input: &[u8]) -> usize uses alloc {
    let slot: Option<Vec<u8>> = extend(&input);
    let bytes: Vec<u8> = match slot {
        Some(buffer) => buffer,
        None => { return 0; }
    };
    assert bytes.len() > 0;
    assert bytes[bytes.len() - 1] == 33;
    bytes.len()
}
fn main() uses alloc {
    assert verify(b"") == 0;
    assert verify(b"ab") == 3;
}
#file buffers
pub fn copy(input: &[u8]) -> Option<Vec<u8>> {
    if input.len() == 0 { return None; }
    let mut out: Vec<u8> = vec_new();
    if !vec_try_reserve(&mut out, input.len()) { return None; }
    vec_extend_from_slice(&mut out, &input);
    Some(out)
}
#spec buffers
pub fn copy(input: &[u8]) -> Option<Vec<u8>> uses alloc
    ensures match result { Some(bytes) => bytes.len() == input.len(), None => true, };
MKT
reject() {
    sed "$1" "$tmp/source" > "$tmp/bad"
    if cmp -s "$tmp/source" "$tmp/bad";then fail "missing $1";fi
    rc=0
    "$tool" < "$tmp/bad" > "$tmp/invalid.c" 2> "$tmp/err" ||rc=$?
    [ "$rc" = 1 ] && grep -q 'unsupported or invalid' "$tmp/err" || fail "$1"
}
for tool in "$1" "$2"; do
    "$tool" < "$tmp/source" > "$tmp/out.c"
    cc -std=c11 -Werror=return-type -Werror=incompatible-pointer-types "$tmp/out.c" -o "$tmp/out"
    "$tmp/out"
    reject 's/buffers::copy/absent::copy/'
    reject 's/buffers::copy/buffers::absent/'
    reject 's/buffers::copy/buffers::wrong::copy/'
    reject 's/copy(\&input)?/copy(\&input)??/'
    reject 's/let mut data =/let mut data: Vec<usize> =/'
    reject 's/let mut data =/let data =/'
    reject '/^fn extend/s/ uses alloc//'
    reject 's/let mut data = buffers::copy(\&input)?/let x = buffers::copy(\&input); let mut data = x?/'
done
echo 'Qualified byte vector calls passed both activation paths and eight refusal controls.'
