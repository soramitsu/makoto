#!/bin/sh
# Check both fixed-array tails and execute only the chosen proof.
set -eu
ulimit -c 0
test "$#" -ge 1
w=$(mktemp -d "${TMPDIR:-/tmp}/makoto-branch-array.XXXXXXXX")
trap 'rm -rf "$w"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$w/input" <<'MKT'
mod pick;
fn main() -> u8 {
    let a = pick::choose(true, 7);
    let b = pick::choose(false, 9);
    if a[0] != 0 || a[1] != 2 { return 1; }
    if b[0] != 9 || b[1] != 4 { return 2; }
    0
}
#file pick
fn seed(x: u8) -> [u8; 2] { [x, 2u8] }
pub fn choose(guard: bool, base: u8) -> [u8; 2] {
    let left = if guard {
        proof { selected(guard); assert guard; }
        [0u8, 1u8]
    } else { seed(base) };
    let right: [u8; 2] = if guard {
        seed(base)
    } else {
        proof { assert !guard; }
        [3u8, 4u8]
    };
    [left[0], right[1]]
}
#spec pick
pub fn choose(guard: bool, base: u8) -> [u8; 2]
    ensures !guard || result[0] == 0
    ensures guard || result[1] == 4;
example choose(true, 7) admits [0, 2];
example choose(false, 9) admits [9, 4];
example choose(true, 9) forbids [9, 4];
#proof pick
lemma selected(yes: bool)
    requires yes
    ensures yes
{}
MKT
build() {
    "$tool" < "$1" > "$w/output.c"
    set -- -std=c11 -O0 -Werror=return-type -Werror=incompatible-pointer-types
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all -fsanitize-address-use-after-scope
    fi
    "${CC:-cc}" "$@" "$w/output.c" -o "$w/program"
}
edit() {
    sed "$1" "$w/input" > "$w/edit"
    if cmp -s "$w/input" "$w/edit"; then echo "Missing control $1" >&2; exit 1; fi
}
reject() {
    edit "$1"
    rc=0
    "$tool" < "$w/edit" > "$w/invalid.c" 2> "$w/diagnostic" || rc=$?
    if test "$rc" != 1 || ! grep -q 'unsupported or invalid' "$w/diagnostic"; then
        echo "Expected a refusal for $1" >&2
        exit 1
    fi
}
fault() {
    edit "$1"
    build "$w/edit"
    rc=0
    "$w/program" > "$w/out" 2> "$w/log" || rc=$?
    if test "$rc" != 101 || ! grep -q 'Makoto runtime check failed' "$w/log"; then
        echo "Expected a selected proof failure for $1" >&2
        exit 1
    fi
}
for tool do
    build "$w/input"
    "$w/program"
    test "$(grep -c '^m_u8 buf_left\[2\];' "$w/output.c")" = 1
    test "$(grep -c '^m_u8 buf_right\[2\];' "$w/output.c")" = 1
    test "$(grep -c '^memmove(buf_left,' "$w/output.c")" = 2
    test "$(grep -c '^memmove(buf_right,' "$w/output.c")" = 2
    test "$(grep -Ec '^model_[0-9]+\(t[0-9_]+\);' "$w/output.c")" = 1
    reject 's/selected(guard)/missing(guard)/'
    reject 's/selected(guard)/selected(base)/'
    reject 's/selected(guard)/selected()/'
    reject 's/selected(guard);/selected(guard)/'
    reject 's/selected(guard);/seed(base);/'
    reject 's/assert guard;/assert base;/'
    reject 's/assert !guard;/assert !missing;/'
    reject 's/proof { selected/proof selected/'
    reject 's/proof { assert !guard; }/proof { return [0u8, 0u8]; }/'
    reject 's/\[0u8, 1u8\]/[0u8]/'
    reject 's/\[0u8, 1u8\]/[0u8, 1u8, 2u8]/'
    reject 's/\[0u8, 1u8\]/[0u64, 1u64]/'
    reject 's/\[3u8, 4u8\]/[3u8]/'
    reject 's/\[3u8, 4u8\]/[3u8, true]/'
    reject 's/let right: \[u8; 2\]/let right: [u8; 3]/'
    reject 's/else { seed(base) }/else { [1u8] }/'
    reject 's/else { seed(base) }/else { [1u8, false] }/'
    reject 's/let left = if guard/let left = if base/'
    reject 's/\[0u8, 1u8\]/left/'
    reject 's/\[0u8, 1u8\]//'
    reject 's/selected(guard);/let saved = 0u8; selected(guard);/;s/\[0u8, 1u8\]/[saved, 1u8]/'
    reject 's/let left = if guard/let left = if false/;s/selected(guard)/unknown(guard)/'
    fault 's/selected(guard)/selected(!guard)/'
    fault 's/assert guard;/assert !guard;/'
    fault 's/assert !guard;/assert guard;/'
    # The same failing lemma must be inert when the first arm is skipped.
    edit 's/selected(guard)/selected(!guard)/;s/choose(true, 7);/choose(false, 7);/;s/a\[0\] != 0 || a\[1\] != 2/a[0] != 7 || a[1] != 4/'
    build "$w/edit"
    "$w/program"
done
echo 'Fixed-array branches passed four transfers, 22 refusals, three selected faults and an unreachable bad proof.'
