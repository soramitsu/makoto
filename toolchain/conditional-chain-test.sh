#!/bin/sh
# Every guard and arm must type check. Preserve effects of only the reached ones.
set -eu
ulimit -c 0
test "$#" -gt 0
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-conditional-chain.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$tmp/source" <<'MKT'
fn guard(hits: &mut [u8], value: bool) -> bool {
    hits[0] += 1;
    value
}
fn fresh(hits: &mut [u8], source: &[u8]) -> Option<Vec<u8>> uses alloc {
    hits[1] += 1;
    if source.len() == 0 { return None; }
    let mut bytes: Vec<u8> = vec_new();
    if !vec_try_reserve(&mut bytes,1) { return None; }
    vec_push(&mut bytes,source[0]);
    Some(bytes)
}
fn select(hits: &mut [u8], input: &[u8], first: bool, second: bool) -> Option<u8> uses alloc {
    let mut scratch: Vec<u8> = vec_new();
    if !vec_try_reserve(&mut scratch,1) { return None; }
    vec_push(&mut scratch,1);
    let data = if first { fresh(&mut hits,&input[0..1])? }
               else if guard(&mut hits,second) { fresh(&mut hits,&input[1..input.len()])? }
               else { fresh(&mut hits,&input)? };
    Some(data[0] + scratch[0])
}
fn value(ok: bool) -> Option<usize> {
    if ok { return Some(8); }
    None
}
fn scalar(first: bool, second: bool, ok: bool) -> Option<usize> {
    let x: usize = if first { 1usize } else if second { value(ok)? } else { 3usize };
    let y = if first { 4usize } else if second { 5usize } else { value(ok)? };
    Some(x+y)
}
fn text(first: bool, second: bool) -> u8 {
    let bytes = if first { b"e" } else if second { b"f" } else { b"g" };
    bytes[0]
}
fn main() -> u8 uses alloc {
    let mut hits: [u8;2] = [0;2];
    if select(&mut hits,b"AB",true,true) != Some(66) || hits[0] != 0 || hits[1] != 1 { return 1; }
    if select(&mut hits,b"CD",false,true) != Some(69) || hits[0] != 1 || hits[1] != 2 { return 2; }
    if select(&mut hits,b"EF",false,false) != Some(70) || hits[0] != 2 || hits[1] != 3 { return 3; }
    if select(&mut hits,b"",false,false) != None || hits[0] != 3 || hits[1] != 4 { return 4; }
    if select(&mut hits,b"G",false,true) != None || hits[0] != 4 || hits[1] != 5 { return 5; }
    if scalar(true,true,false) != Some(5) || scalar(false,true,true) != Some(13) { return 6; }
    if scalar(false,false,true) != Some(11) || scalar(false,true,false) != None { return 7; }
    if scalar(false,false,false) != None { return 8; }
    if text(true,true) != 101 || text(false,true) != 102 || text(false,false) != 103 { return 9; }
    0
}
MKT
build() {
    "$tool" < "$1" > "$tmp/program.c"
    set -- -std=c11 -Werror=return-type -Werror=incompatible-pointer-types
    if [ "${SANITIZE:-0}" = 1 ]; then set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all; fi
    "${CC:-cc}" "$@" "$tmp/program.c" -o "$tmp/run"
}
refuse() {
    rc=0
    "$tool" < "$tmp/bad" > "$tmp/invalid.c" 2> "$tmp/error" || rc=$?
    test "$rc" = 1 && grep -q 'unsupported or invalid' "$tmp/error" || {
        echo "Expected refusal for $1" >&2; exit 1;
    }
}
reject() {
    sed "$1" "$tmp/source" > "$tmp/bad"
    if cmp -s "$tmp/source" "$tmp/bad"; then echo "Missing control for $1" >&2; exit 1; fi
    refuse "$1"
}
depth_case() {
    printf 'fn main() -> u8 { let v = '
    i=0
    while [ "$i" -lt "$1" ]; do printf 'if false { b"x" } else '; i=$((i+1)); done
    printf '{ b"y" }; v[0] - 121 }\n'
}
for tool do
    build "$tmp/source"
    "$tmp/run"
    reject 's/guard(\&mut hits,second)/1/'
    reject '/else if guard/s/fresh/missing/'
    reject '/else if guard/s/])?/])/'
    reject '/else if guard/s/])?/])??/'
    reject '/else if guard/s/])?/])?; scratch/'
    reject '/else if guard/s/{ fresh.* }/{ scratch }/'
    reject '/else if guard/s/{ fresh.* }/{ Some(scratch)? }/'
    reject '/else if guard/s/{ fresh.* }/{ value(true)? }/'
    reject '/^fn select/s/ uses alloc//'
    reject '/else if guard/s/{ fresh.* }/{ }/'
    reject 's/let data =/let saved: Option<Vec<u8>> = fresh(\&mut hits,\&input);let data =/; /else if guard/s/{ fresh.* }/{ saved? }/'
    reject 's/else { fresh(\&mut hits,\&input)? };//; /else if guard/s/$/;/'
    reject 's/else { fresh(\&mut hits,\&input)? };/else { fresh(\&mut hits,\&input)? } else { fresh(\&mut hits,\&input)? };/'
    reject 's/second { value(ok)?/second { false/'
    reject 's/second { value(ok)?/second { value(ok)??/'
    reject 's/second { b"f"/second { b"f"[0]/'
    reject 's/let bytes =/let local = b"f"; let bytes =/;s/second { b"f"/second { local/'
    depth_case 64 > "$tmp/deep"
    build "$tmp/deep"
    "$tmp/run"
    depth_case 65 > "$tmp/bad"
    refuse depth
    sed 's/b"",false,false/b"",false,true/' "$tmp/source" > "$tmp/bad"
    build "$tmp/bad"
    rc=0
    "$tmp/run" > "$tmp/out" 2>&1 || rc=$?
    test "$rc" = 101 && grep -q 'Makoto runtime check failed' "$tmp/out" || {
        echo 'Expected bounds trap in the selected middle arm' >&2; exit 1;
    }
done
echo 'Passed lazy guards, owned, scalar and literal arms, 18 refusals and a bounds trap.'

