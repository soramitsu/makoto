#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-contract-arm.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Branch-local model bindings in option contracts failed (%s)\n' "$1" >&2; exit 1; }
build() {
    "$1" < "$2" > "$work/test.c" || fail "$2"
    set -- -std=c11 -Werror=return-type -O1
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$work/test.c" -o "$work/test"
}
mutate() {
    sed "$1" "$work/main.mkt" > "$work/bad.mkt"
    if cmp -s "$work/main.mkt" "$work/bad.mkt"; then fail "$1 absent"; fi
}
trap_bad() {
    mutate "$1"
    build "$checked" "$work/bad.mkt"
    rc=0
    "$work/test" > "$work/out" 2> "$work/err" || rc=$?
    [ "$rc" -eq 101 ] || fail "$1"
}
cat > "$work/main.mkt" <<'MKT'
mod check;
fn main() {
    let a = check::select(1, false);
    let b = check::select(2, false);
    let c = check::select(1, true);
}
#file check
pub fn select(n: u8, missing: bool) -> Option<[u8; 2]>
    ensures result == (if missing { None } else {
        let v = fill(n);
        if (v[1] & 1) == 1 { Some(v) } else { None }
    })
{
    if missing { return None; }
    let bytes = [n; 2];
    if (bytes[1] & 1) == 1 { return Some(bytes); }
    None
}
#spec check
spec fn fill(n: u8) -> [u8; 2] { [n; 2] }
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
done
trap_bad 's/v\[1\]/v[2]/'
trap_bad 's/if missing { None/if !missing { None/'
trap_bad 's/Some(v)/None/'
for change in 's/if missing { None/if missing { Some(v)/' \
    's/let v = fill(n);/let v = fill(false);/' \
    's/let v = fill(n);/let v = fill(n); let v = fill(n);/' \
    's/Some(v)/Some([1u8; 3])/' \
    's/v\[1\]/v[false]/' \
    's/Some(v)/Some(n)/' \
    's/Some(v)/Some(q)/' \
    's/})$/}) ensures v[0] == 1/'
do
    mutate "$change"
        rc=0
        "$checked" < "$work/bad.mkt" > "$work/test.c" 2> "$work/error" || rc=$?
        [ "$rc" = 1 ] || fail "$change"
        grep -q "unsupported or invalid" "$work/error" || fail "diagnostic $change"
done
echo "Branch-local model bindings in option contracts passed both modes, 3 traps and 8 refusals."
