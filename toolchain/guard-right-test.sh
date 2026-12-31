#!/bin/sh
# A right-hand scalar Option may exit only a reached direct guard.
set -eu
ulimit -c 0
test "$#" -gt 0
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-right-guard.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$tmp/source" <<'MKT'
fn probe(counter: &mut [u8], ok: bool) -> Option<usize> {
    counter[0] += 1;
    if !ok { return None; }
    Some(7)
}
fn identity(value: bool) -> bool { value }
fn check(counter: &mut [u8], enabled: bool, ok: bool) -> Option<bool> uses alloc {
    let mut scratch: Vec<u8> = vec_new();
    if !vec_try_reserve(&mut scratch,1) { return None; }
    vec_push(&mut scratch,7);
    let expected = 7usize;
    if enabled && expected == probe(&mut counter,ok)? { return Some(true); }
    Some(false)
}
fn other(counter: &mut [u8], bypass: bool, ok: bool) -> Option<u8> {
    let target = 3usize;
    if bypass || target > probe(&mut counter,ok)? { return Some(1); }
    let saved = probe(&mut counter,ok);
    if target >= saved? { return Some(2); }
    Some(3)
}
fn compare(counter: &mut [u8], ok: bool, row: usize, index: usize) -> Option<u8> uses alloc {
    let mut scratch: Vec<u8> = vec_new();
    if !vec_try_reserve(&mut scratch,1) { return None; }
    vec_push(&mut scratch,8);
    if row != probe(&mut counter,ok)? || scratch[index] == 0 { return Some(1); }
    Some(scratch[0])
}
fn main() -> u8 uses alloc {
    let mut hits: [u8;1] = [0;1];
    if check(&mut hits,false,false) != Some(false) || hits[0] != 0 { return 1; }
    if check(&mut hits,true,false) != None || hits[0] != 1 { return 2; }
    if check(&mut hits,true,true) != Some(true) || hits[0] != 2 { return 3; }
    if other(&mut hits,true,false) != Some(1) || hits[0] != 2 { return 4; }
    if other(&mut hits,false,false) != None || hits[0] != 3 { return 5; }
    if other(&mut hits,false,true) != Some(3) || hits[0] != 5 { return 6; }
    if compare(&mut hits,false,7,1) != None || hits[0] != 6 { return 7; }
    if compare(&mut hits,true,6,1) != Some(1) || hits[0] != 7 { return 8; }
    if compare(&mut hits,true,7,0) != Some(8) || hits[0] != 8 { return 9; }
    0
}
MKT
build() {
    "$tool" < "$1" > "$tmp/program.c"
    set -- -std=c11 -O0 -Werror=return-type -Werror=incompatible-pointer-types
    if [ "${SANITIZE:-0}" = 1 ]; then set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all; fi
    "${CC:-cc}" "$@" "$tmp/program.c" -o "$tmp/run"
}
reject() {
    sed "$1" "$tmp/source" > "$tmp/bad"
    if cmp -s "$tmp/source" "$tmp/bad"; then echo "Missing control for $1" >&2; exit 1; fi
    rc=0
    "$tool" < "$tmp/bad" > "$tmp/bad.c" 2> "$tmp/error" || rc=$?
    test "$rc" = 1 && grep -q 'unsupported or invalid' "$tmp/error" || {
        echo "Expected refusal for $1" >&2; exit 1;
    }
}
for tool do
    build "$tmp/source"
    "$tmp/run"
    reject 's/target >= saved?/target >= saved??/'
    reject 's/target >= saved?/target >= saved/'
    reject 's/target >= saved?/bypass == saved?/'
    reject 's/target >= saved?/target >= bypass?/'
    reject 's/if target >= saved?/let side = target >= saved?; if side/'
    reject 's/if target >= saved?/if identity(target >= saved?)/'
    reject 's/if target >= saved?/if saved? >= saved?/'
    reject 's/if target >= saved?/if (target + 1) >= saved?/'
    reject 's/if target >= saved?/if target >= saved? + 1/'
    reject 's/expected = 7usize/expected = 7u64/'
    reject 's/expected == probe(\&mut counter/expected == probe(\&counter/'
    reject '/^fn check/s/ uses alloc//'
    reject 's/fn main()/fn invalid(n: usize, x: Option<usize>) -> bool { if n == x? { return true; } false } fn main()/'
    reject 's/fn main()/fn invalid(n: usize, x: Option<usize>) -> Option<usize> requires n == x? { x } fn main()/'
    sed 's/compare(\&mut hits,true,7,0)/compare(\&mut hits,true,7,1)/' "$tmp/source" > "$tmp/bad"
    build "$tmp/bad"
    rc=0
    "$tmp/run" > "$tmp/out" 2>&1 || rc=$?
    test "$rc" = 101 && grep -q 'Makoto runtime check failed' "$tmp/out" || {
        echo 'Expected selected guard bounds trap' >&2; exit 1;
    }
done
echo 'Right-hand guard evaluation, 14 refusals and one selected bounds trap passed.'

