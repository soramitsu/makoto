#!/bin/sh
# A skipped branch must never call the producer. On the taken path,
# the producer runs once, and None returns before the comparison.
set -eu
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-guarded-question.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
ulimit -c 0
test "$#" -gt 0
cat > "$tmp/guard" <<'MKT'
fn probe(counter: &mut [u8], ok: bool) -> Option<usize> {
    counter[0] = counter[0] + 1;
    if !ok { return None; }
    Some(7)
}
fn check(counter: &mut [u8], enabled: bool, ok: bool) -> Option<bool> uses alloc {
    let mut scratch: Vec<u8> = vec_new();
    if !vec_try_reserve(&mut scratch,1) { return None; }
    vec_push(&mut scratch,7);
    if enabled && probe(&mut counter,ok)? >= 7 { return Some(true); }
    Some(false)
}
fn other(counter: &mut [u8], bypass: bool, ok: bool) -> Option<u8> {
    if bypass || probe(&mut counter,ok)? == 3 { return Some(1); }
    let saved = probe(&mut counter,ok);
    if saved? != 7 { return Some(2); }
    Some(3)
}
fn main() -> u8 uses alloc {
    let mut hits: [u8;1] = [0;1];
    if check(&mut hits,false,false) != Some(false) || hits[0] != 0 { return 1; }
    if check(&mut hits,true,false) != None || hits[0] != 1 { return 2; }
    if check(&mut hits,true,true) != Some(true) || hits[0] != 2 { return 3; }
    if other(&mut hits,true,false) != Some(1) || hits[0] != 2 { return 4; }
    if other(&mut hits,false,false) != None || hits[0] != 3 { return 5; }
    if other(&mut hits,false,true) != Some(3) || hits[0] != 5 { return 6; }
    0
}
MKT
reject() {
    sed "$1" "$tmp/guard" > "$tmp/bad"
    if cmp -s "$tmp/guard" "$tmp/bad"; then echo "Missing control for $1" >&2; exit 1; fi
    code=0
    "$tool" < "$tmp/bad" > "$tmp/invalid.c" 2> "$tmp/err" || code=$?
    test "$code" = 1 && grep -q 'unsupported or invalid' "$tmp/err" || {
        echo "Expected rejection for $1" >&2; exit 1;
    }
}
for tool do
    "$tool" < "$tmp/guard" > "$tmp/guard.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types "$tmp/guard.c" -o "$tmp/check"
    "$tmp/check"
    reject 's/)? >=/)?? >=/'
    reject 's/)? >=/) >=/'
    reject 's/saved? != 7/saved? != true/'
    reject 's/saved? != 7/bypass? != 7/'
    reject 's/if saved? != 7/let side = saved? != 7; if side/'
    reject 's/if saved? != 7/if probe(\&mut counter,saved? != 7) == None/'
    reject 's/probe(\&mut counter,ok)? >=/probe(\&counter,ok)? >=/'
    reject '/^fn check/s/ uses alloc//'
    reject 's/fn main()/fn invalid(n: usize) -> bool { let x = Some(n); if x? == 7 { return true; } false } fn main()/'
    reject 's/fn main()/fn invalid(n: Option<usize>) -> Option<usize> requires n? != 0 { n } fn main()/'
done
echo 'Guarded Option propagation preserved short-circuit and single evaluation with ten refusal controls.'
