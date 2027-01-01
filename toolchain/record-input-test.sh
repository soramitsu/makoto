#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-record-input.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Optional record input failed (%s)\n' "$1" >&2; exit 1; }
build() {
    "$1" < "$2" > "$work/test.c" || fail "$2"
    set -- -std=c11 -Werror=return-type -O1 -DMAKOTO_TEST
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
    build "$tool" "$work/bad.mkt"
    rc=0
    "$work/test" > "$work/out" 2> "$work/err" || rc=$?
    [ "$rc" -eq 101 ] || fail "$1"
}
cat > "$work/main.mkt" <<'MKT'
mod scan;
fn main() {}
#file scan
fn local(n: u8) -> Amount { Amount { units: [n; 2], scale: 0 } }
pub fn present(cap: u8, balance: Option<Amount>) -> bool { false }
#spec scan
#[derive(Copy)]
struct Amount { units: [u8; 2], scale: u32 }
#[derive(Copy)]
struct Other { units: [u8; 2], scale: u32 }
spec fn whole(n: u8) -> Amount {
    Amount { units: [0u8; 2].update(0, n), scale: 0 }
}
pub fn present(cap: u8, balance: Option<Amount>) -> bool
    ensures match balance {
        Some(b) => result == (b.scale == 0 && b.units[0] <= cap),
        None => !result,
    };
example present(100, Some(whole(100))) == true;
example present(50, Some(whole(80))) == false;
example present(80, Some(Amount { units: [50u8, 0], scale: 1 })) == false;
example present(70, Some(Amount { units: [70u8, 8], scale: 0 })) admits true;
example present(0, None) forbids true;
MKT
build "$seed" "$work/main.mkt"
"$work/test"
tool=$checked
build "$tool" "$work/main.mkt"
[ "$(grep -c '^m_bool admitted=1;' "$work/test.c")" -eq 5 ] || fail 'proposal count'
"$work/test"
trap_bad 's/100, Some/99, Some/'
trap_bad 's/whole(80)/whole(40)/'
trap_bad 's/scale: 1/scale: 0/'
trap_bad 's/70u8/71u8/'
trap_bad 's/forbids true/admits true/'
for change in 's/whole(100)/whole(cap)/' \
    's/whole(100)/whole(256)/' \
    's/whole(100)/local(100)/' \
    's/whole(100)/unknown(100)/' \
    's/whole(100)/whole(100, 1)/' \
    's/whole(100)/whole(100), whole(0)/' \
    's/whole(100)/balance/' \
    's/Amount { units: \[50u8/Other { units: [50u8/' \
    's/50u8, 0/50u8, 0, 1/' \
    's/scale: 1/scale: cap/'
do
    mutate "$change"
    rc=0
    "$tool" < "$work/bad.mkt" > "$work/test.c" 2> "$work/error" || rc=$?
    [ "$rc" -eq 1 ] || fail "$change"
done
echo "Optional record inputs passed five proposals, five traps and ten refusals in checked mode."
