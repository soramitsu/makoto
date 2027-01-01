#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-error-arm.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Error arm failed (%s)\n' "$1" >&2; exit 1; }
cat > "$work/input" <<'MKT'
mod sample;
fn main() { assert sample::pair(true) == -3; assert sample::pair(false) == -3; }
#file sample
struct Failure { code: i64 }
fn status(e: Failure) -> i64 { e.code }
fn read(ok: bool) -> Result<usize, Failure> {
    if ok { return Ok(2); }
    Err(Failure { code: -5 })
}
fn left(e: Failure, extra: i64) -> i64 { e.code + extra }
pub fn pair(ok: bool) -> i64 {
    let x: Result<usize, Failure> = read(ok);
    let a: i64 = match x {
        Ok(n) => n as i64,
        Err(e) => status(e),
    };
    let y: Result<usize, Failure> = read(!ok);
    let b: i64 = match y {
        Ok(n) => n as i64,
        Err(e) => status(e),
    };
    a + b
}
MKT
for tool in "$seed" "$checked"; do
    "$tool" < "$work/input" > "$work/test.c" || fail build
    [ "$(grep -c ' = take_record_.*(&v_e);' "$work/test.c")" -eq 2 ] || fail move
    set -- -std=c11 -Werror=return-type -O1
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$work/test.c" -o "$work/test"
    "$work/test" || fail runtime
    for change in 's/status(e),/status(e) + status(e),/' \
        's/status(e),/status(e) + e.code,/' \
        's/status(e),/left(e, e.code),/' \
        's/status(e),/left(e, status(e)),/' \
        's/status(e),/status(missing),/' \
        's/Ok(n) => n as i64/Ok(n) => status(e)/' \
        's/status(e),/status(n),/' \
        's/status(e),/status(\&e),/' \
        's/^    a + b/    a + b + e.code/' \
        's/Err(e) => status(e)/Err(other) => status(e)/'
    do
        sed "$change" "$work/input" > "$work/mutant"
        if cmp -s "$work/input" "$work/mutant"; then fail "missing $change"; fi
        rc=0
        "$tool" < "$work/mutant" > "$work/bad.c" 2> "$work/error" || rc=$?
        [ "$rc" -eq 1 ] || fail "$change"
    done
done
echo "Disjoint error arms passed both modes and ten refusals."
