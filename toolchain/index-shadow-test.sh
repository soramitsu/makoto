#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-index-shadow.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Quantified index shadowing failed (%s)\n' "$1" >&2; exit 1; }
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
mod lookup;
fn main() {
    let ok = lookup::valid(b"ABC", 3);
    assert ok;
    let bad = lookup::valid(b"ABd", 3);
    assert !bad;
}

#file lookup
#[derive(Copy)]
struct Span { start: usize, end: usize }
pub fn valid(data: &[u8], mid: usize) -> bool {
    if mid > data.len() { return false; }
    let start: usize = 0;
    let k = Span { start: start, end: mid };
    let mut j = start;
    while j < mid
        invariant start <= j <= mid
        invariant forall |k in start..j| upper(data[k])
        decreases mid - j
    {
        let c = data[j];
        if c < 65 || c > 90 { return false; }
        j += 1;
    }
    return k.end == j && k.start == 0;
}

#spec lookup
spec fn upper(c: u8) -> bool { c >= 65 && c <= 90 }
pub fn valid(data: &[u8], mid: usize) -> bool
    ensures result ==> mid <= data.len();
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
    for change in 's/data\[k\]/data[k.start]/' \
        's/data\[k\]/data[k[0]]/' \
        's/upper(data\[k\])/k.end == mid/' \
        's/upper(data\[k\])/k == k.end/' \
        's/k.end == j/k == j/'
    do
        mutate "$change"
        rc=0
        "$tool" < "$work/bad.mkt" > "$work/test.c" 2> "$work/error" || rc=$?
        [ "$rc" -eq 1 ] || fail "$change"
        grep -q "unsupported or invalid" "$work/error" || fail "diagnostic $change"
    done
done
trap_bad 's/c >= 65/c > 65/'
trap_bad 's/k.end == j/k.end != j/'
echo "Quantified index shadowing passed both modes, 2 traps and 5 refusals."

