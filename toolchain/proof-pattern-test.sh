#!/bin/sh
# Match dispatch in proof blocks must check the selected payload while
# rejecting ill-typed or effectful statements even in unreachable arms.
set -eu
regular=${1:?supply the regular compiler}
checked=${2:?supply the checked compiler}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-proof-pattern.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$tmp/source" <<'MKT'
fn sample(p: Option<usize>, q: Result<u8, u8>, full: bool) -> usize {
    proof {
        match p {
            Some(n) => {
                assert full;
                assert n == 7;
                match q {
                    Err(e) => { assert e == 3; },
                    Ok(x) => { assert x == 9; },
                }
            },
            None => { assert !full; }
        }
        match p {
            None => { assert !full; }
            Some(_) => { assert full; }
        }
    }
    match p {
        Some(value) => value,
        None => 1,
    }
}
fn main() uses io {
    let first: Option<usize> = Some(7);
    let last: Option<usize> = None;
    let good: Result<u8, u8> = Ok(9);
    let bad: Result<u8, u8> = Err(3);
    let a = sample(first, good, true);
    let b = sample(first, bad, true);
    let c = sample(last, bad, false);
    print_uint((a + b + c) as u64);
}
MKT
build() {
    set -- -std=c11 -pthread -Werror=return-type
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$tmp/client.c" -o "$tmp/client"
}
fail() { echo "Proof match failed ($1)" >&2; exit 1; }
modify() {
    sed "$1" "$tmp/source" > "$tmp/mutant"
    if cmp -s "$tmp/source" "$tmp/mutant"; then fail "missing $1"; fi
}
for tool in "$regular" "$checked";do
    "$tool" < "$tmp/source" > "$tmp/client.c"
    build
    [ "$("$tmp/client")" = 15 ] || fail output
    n=0
    while IFS= read -r change; do
        modify "$change"
        rc=0
        "$tool" < "$tmp/mutant" > "$tmp/refused.c" 2> "$tmp/error" || rc=$?
        [ "$rc" -eq 1 ] || fail "accepted $change"
        n=$((n + 1))
    done <<'CHANGES'
s/Some(n)/Ok(n)/
s/Some(n)/None/
s/None => { assert !full; }/Some(u) => { assert !full; }/
s/None => { assert !full; }//g
s/None => { assert !full; }/None => { assert !full; }, None => {}/
s/Some(n)/Some(n,n)/
s/Some(n)/Some(full)/
s/Some(n)/Some(_)/
s/match q {/match full {/
s/match q {/match missing {/
s/match q {/match q.is_ok() {/
s/Err(e)/Some(e)/
s/Ok(x)/Err(x)/
s/Ok(x) => { assert x == 9; },//
s/assert n == 7;/assert e == 3;/
s/assert n == 7;/assert n == true;/
s/assert n == 7;/return 7;/
s/assert n == 7;/let mut z = 1;/
s/assert n == 7;/print_uint(7);/
s/assert n == 7;/n = 3;/
s/assert x == 9;/assert e == 3;/
s/assert !full;/assert n == 7;/
s/Some(value) => value/Some(value) => n/
CHANGES
    traps=0
    for change in 's/assert n == 7;/assert n == 6;/' 's/assert e == 3;/assert e == 2;/' 's/assert x == 9;/assert x == 8;/' 's/assert !full;/assert full;/';do
        modify "$change"
        "$tool" < "$tmp/mutant" > "$tmp/client.c"
        build
        rc=0
        "$tmp/client" > "$tmp/result" 2> "$tmp/error" || rc=$?
        [ "$rc" -eq 101 ] || fail "did not trap $change"
        traps=$((traps + 1))
    done
done
echo "Proof matches passed both modes, $traps traps and $n refusals."

