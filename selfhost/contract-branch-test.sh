#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-contract-branch.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Scoped branch locals in companion clauses failed (%s)\n' "$1" >&2; exit 1; }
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
    let a = check::score(3, true);
    let b = check::score(6, false);
    assert a == 3 && b == 6;
}
#file check
pub fn score(n: usize, ok: bool) -> usize { n }
#spec check
pub fn score(n: usize, ok: bool) -> usize
    requires (if ok { let k = n; k < 10 } else { let k = n; k <= 6 })
    ensures result == (if ok { let v = n; v } else { let v = n; v })
    ensures result < 10;
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
done
trap_bad 's/k <= 6/k < 6/'
trap_bad 's/let v = n; v } else/let v = n; v + 1 } else/'
trap_bad 's/let v = n; v })/let v = n; v + 1 })/'
trap_bad 's/ensures result < 10/ensures result < 6/'
for change in 's/k < 10/k < result/' \
    's/k < 10/k < old(n)/' \
    's/let k = n; k <= 6/k <= 6/' \
    's/let v = n; v })/v })/' \
    's/ensures result < 10/ensures v < 10/' \
    's/let k =/let mut k =/' \
    's/let k = n;/let k = n; uses io;/' \
    's/let k = n;/let k = n; ensures false;/' \
    's/let v = n;/let v = n; assume false;/' \
    's/let v = n;/let v = n; fn f();/' \
    's/let k = n;/let k = n; #spec injected;/' \
    's/let v = n;/let v = n;;/'
do
    mutate "$change"
        rc=0
        "$checked" < "$work/bad.mkt" > "$work/test.c" 2> "$work/error" || rc=$?
        [ "$rc" = 1 ] || fail "$change"
        case "$change" in
            *'#spec injected'*) grep -q 'invalid or oversized module graph' "$work/error" || fail "module diagnostic" ;;
            *) grep -q "unsupported or invalid" "$work/error" || fail "diagnostic $change" ;;
        esac
done
echo "Scoped branch locals in companion clauses passed both modes, 4 traps and 12 refusals."
