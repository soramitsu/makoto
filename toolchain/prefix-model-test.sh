#!/bin/sh
# Visit every child precondition and combine frames in reverse order.
# Near misses retain ordinary measured recursion.
set -eu
regular=${1:?supply the regular compiler}
checked=${2:?supply the checked compiler}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-prefix-model.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$tmp/good" <<'MKT'
mod checks;
fn main() {
    let mut d = [2u8; 4096];
    d[0] = 7;
    d[83] = 4;
    d[4095] = 99;
    let count = checks::length(&d);
    assert count == 4096;
}
#file checks
pub fn length(data: &[u8]) -> usize {
    proof {
        assert total(5, data, 0, data.len()) == 8301;
        assert total(5, data, 1, 4095) == 8195;
        assert total(9, data, 84, 84) == 9;
    }
    data.len()
}
#spec checks
spec fn combine(acc: u64, byte: u8) -> u64 {
    acc +% (byte as u64)
}
spec fn total(initial: u64, data: Seq<u8>, lo: int, hi: int) -> u64
    requires 0 <= lo <= hi <= data.len()
    requires hi != 9000
    decreases hi - lo
{
    if hi == lo { initial }
    else { combine(total(initial, data, lo, hi - 1), data[hi - 1]) }
}
pub fn length(data: &[u8]) -> usize
    requires data.len() == 4096
    ensures result == data.len();
example length([2u8; 4096]) admits 4096;
example length([2u8; 4096]) forbids 14;
MKT
fail() { echo "Prefix model failed ($1)" >&2; exit 1; }
mutate() {
    sed "$1" "$tmp/good" > "$tmp/change"
    if cmp -s "$tmp/change" "$tmp/good"; then fail "missing $1"; fi
}
build() {
    "$tool" < "$1" > "$tmp/program.c"
    set -- -std=c11 -Werror=return-type -pthread
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$tmp/program.c" -o "$tmp/program"
}
for tool in "$regular" "$checked"; do
    build "$tmp/good"
    "$tmp/program" || fail long
    refusals=0
    while IFS= read -r change; do
        mutate "$change"
        rc=0
        "$tool" < "$tmp/change" > "$tmp/refused.c" 2>"$tmp/error" || rc=$?
        [ "$rc" = 1 ] || fail "accepted $change"
        refusals=$((refusals + 1))
    done <<'REFUSE'
/decreases hi - lo/d
s/hi - lo$/hi - missing/
s/initial, data, lo, hi - 1/initial, data, lo, false/
s/combine(total(/missing(total(/
s/), data\[hi - 1\]/), false/
s/), data\[hi - 1\]/), data[unknown]/
s/initial, data, lo, hi - 1/initial, lo, data, hi - 1/
s/initial, data, lo, hi - 1/initial, data, hi - 1/
s/{ initial }/{ false }/
s/{ initial }/{ unknown }/
REFUSE
    traps=0
    while IFS= read -r change; do
        mutate "$change"
        build "$tmp/change"
        rc=0
        "$tmp/program" > "$tmp/out" 2> "$tmp/error" || rc=$?
        [ "$rc" = 101 ] || fail "missed trap $change"
        traps=$((traps + 1))
    done <<'TRAP'
s/hi != 9000/hi != 2000/
s/hi != 9000/hi != 0/
s/hi - 1),/hi - 0),/
s/hi - 1),/hi + 1),/
s/decreases hi - lo/decreases lo - hi/
s/== 8301/== 8300/
s/data\[hi - 1\]/data[hi]/
s/total(5, data, 0, data.len())/total(5, data, 0, 4097)/
TRAP
    # A changing accumulator cannot be treated as invariant. The
    # unoptimized recurrence still computes the correct short result.
    mutate 's/total(initial, data, lo, hi - 1)/total(initial +% 1, data, lo, hi - 1)/;s/0, data.len()) == 8301/0, 3) == 19/;s/1, 4095) == 8195/1, 3) == 11/'
    build "$tmp/change"
    "$tmp/program" || fail varying
done
echo "Recursive prefix models passed both modes, $traps traps and $refusals refusals."

