#!/bin/sh
# Only the selected call runs. It either yields one owned byte
# vector or unwinds through the locals already in scope.
set -eu
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-conditional-bytes.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
ulimit -c 0
test "$#" -gt 0
cat > "$tmp/source" <<'MKT'
fn fresh(counter: &mut [u8], source: &[u8]) -> Option<Vec<u8>> uses alloc {
    counter[0] = counter[0] + 1;
    if source.len() == 0 { return None; }
    let mut bytes: Vec<u8> = vec_new();
    if !vec_try_reserve(&mut bytes,1) { return None; }
    vec_push(&mut bytes,source[0]);
    Some(bytes)
}
fn select(counter: &mut [u8], input: &[u8], first: bool) -> Option<u8> uses alloc {
    let mut scratch: Vec<u8> = vec_new();
    if !vec_try_reserve(&mut scratch,1) { return None; }
    vec_push(&mut scratch,1);
    let data = if first { fresh(&mut counter,&input[0..1])? } else { fresh(&mut counter,&input)? };
    Some(data[0] + scratch[0])
}
fn main() -> u8 uses alloc {
    let mut hits: [u8;1] = [0;1];
    if select(&mut hits,b"",false) != None || hits[0] != 1 { return 1; }
    if select(&mut hits,b"A",true) != Some(66) || hits[0] != 2 { return 2; }
    if select(&mut hits,b"B",false) != Some(67) || hits[0] != 3 { return 3; }
    0
}
MKT
cat > "$tmp/qualified" <<'MKT'
mod bytes;
fn choose(input: &[u8], a: bool) -> Option<u8> uses alloc {
    let data = if a { bytes::copy(&input[1..input.len()])? } else { bytes::copy(&input)? };
    Some(data[0])
}
fn main() -> u8 uses alloc {
    if choose(b"B",true) != None { return 1; }
    if choose(b"BA",false) != Some(66) { return 2; }
    if choose(b"BA",true) != Some(65) { return 3; }
    0
}
#file bytes
pub fn copy(input: &[u8]) -> Option<Vec<u8>> {
    if input.len() == 0 { return None; }
    let mut out: Vec<u8> = vec_new();
    if !vec_try_reserve(&mut out, input.len()) { return None; }
    vec_extend_from_slice(&mut out, &input);
    Some(out)
}
#spec bytes
pub fn copy(input: &[u8]) -> Option<Vec<u8>> uses alloc
    ensures match result { Some(bytes) => bytes.len() == input.len(), None => true, };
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
    build "$tmp/qualified"
    "$tmp/run"
    build "$tmp/source"
    "$tmp/run"
    mutate 's/let data =/let data: Vec<u8> =/'
    build "$tmp/bad"
    "$tmp/run"
    reject 's/let data =/let data: Vec<usize> =/'
    reject 's/if first/if 1/'
    reject 's/else { fresh/else { missing/'
    reject 's/1\])?/1])/'
    reject 's/input)? }/input)?? }/'
    reject 's/1\])?/1])??/'
    reject 's/else { fresh(\&mut counter,\&input)?/else { scratch/'
    reject 's/let data =/let saved: Option<Vec<u8>> = fresh(\&mut counter,\&input);let data =/;s/else { fresh(\&mut counter,\&input)?/else { saved?/'
    reject 's/else { fresh(\&mut counter/else { fresh(\&counter/'
    reject '/^fn select/s/ uses alloc//'
    mutate 's/b"",false/b"",true/'
    build "$tmp/bad"
    code=0
    "$tmp/run" > "$tmp/out" 2>&1 || code=$?
    test "$code" = 101 && grep -q 'Makoto runtime check failed' "$tmp/out" || {
        echo 'Expected bounds trap in the selected arm' >&2; exit 1;
    }
done
echo 'Conditional byte vector calls passed with ten refusals and one bounds trap.'
