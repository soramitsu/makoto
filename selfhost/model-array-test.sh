#!/bin/sh
set -eu
compiler=$1
package=$2
checked=$3
catalog=$4
export LC_ALL=C
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-model-arrays.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Array model regression failed (%s)\n' "$1" >&2; exit 1; }
build() {
    "$1" < "$2" > "$tmp/test.c" || fail "$2"
    shift 2
    cc -std=c11 -O1 -Werror=return-type "$@" "$tmp/test.c" -o "$tmp/test"
}
run() {
    code=0
    "$tmp/test" </dev/null 2>"$tmp/stderr" || code=$?
    if [ "$code" -ne "$2" ]; then cat "$tmp/stderr" >&2; fail "$1 exited $code"; fi
    if [ "$2" -eq 101 ]; then
        grep -q 'Makoto runtime check failed' "$tmp/stderr" || fail "missing trap for $1"
    fi
}
cat > "$tmp/direct" <<'MK'
mod cells;
fn main() { cells::exercise(); }
#file cells
pub fn write(a: &mut [u16;2]) {
    a[0] = 1;
    a[1] = 2;
}
pub fn bytes() -> [u8;2] { [9u8, 7] }
pub fn fresh() -> State { NEW }
pub fn append(s: &mut State) { s.data[1] = 4; }
pub fn exercise() {
    let mut a = [0u16;2];
    write(&mut a);
    assert a[0] == 1 && a[1] == 2;
    let part = bytes();
    assert part[0] == 9 && part[1] == 7;
    let mut s = fresh();
    let t = fresh();
    assert s == t;
    append(&mut s);
    assert s != t;
    let tag = Tag::Long;
    let words = match tag { Tag::Short => FIRST, Tag::Long => LAST };
    assert words[1] == 99;
}
#spec cells
enum Tag { Short, Long }
struct State { data: [u8;2] }
const FIRST: [u64;2] = [5, 7];
const LAST: [u64;2] = [8, 99];
const NEW: State = State { data: [5, 6] };
spec fn fill(a: [u16;2], n: int) -> [u16;2]
    requires 0 <= n <= 2
    decreases n
{
    if n == 0 { a }
    else { fill(a, n - 1).update(n - 1, n as u16) }
}
spec fn full() -> [u8;4] {
    let row = [5u8;4];
    row.update(1, 9).update(2, 7)
}
spec fn initial() -> State { NEW }
spec fn after(s: State) -> State { State { data: s.data.update(1, 4) } }
pub fn write(a: &mut [u16;2]) ensures a == fill(old(a), 2);
pub fn bytes() -> [u8;2] ensures result == full().subrange(1, 3);
pub fn fresh() -> State ensures result == initial();
pub fn append(s: &mut State) ensures s == after(old(s));
pub fn exercise() ensures true;
example fresh() == initial();
example fresh() != State { data: [0, 0] };
example append(NEW => State { data: [5u8;2].update(1, 4) });
example append(initial() => NEW) != ();
MK
for tool in "$compiler" "$checked"; do
    build "$tool" "$tmp/direct"
    run direct 0
done
build "$checked" "$tmp/direct" -DMAKOTO_TEST
[ "$(grep -c '^m_bool admitted=1;' "$tmp/test.c")" -eq 4 ] || fail 'example count'
run examples 0

refusals=0
reject() {
    code=0
    "$1" < "$tmp/bad" > "$tmp/bad.c" 2> "$tmp/diagnostic" || code=$?
    [ "$code" -eq 1 ] || fail "expected rejection for $fault"
    if grep -q "return code;}" "$tmp/bad.c"; then fail "complete translation for $fault"; fi
    refusals=$((refusals+1))
}
mutate() {
    sed "$fault" "$tmp/direct" > "$tmp/bad"
    if cmp -s "$tmp/direct" "$tmp/bad"; then fail "mutation $fault"; fi
}
while IFS= read -r fault; do
    mutate
    reject "$compiler"
    reject "$checked"
done <<'MK'
s/-> \[u16;2\]/-> [u16;3]/
s/if n == 0 { a }/if n == 0 { [0u16;3] }/
s/decreases n//
s/n as u16/n as u8/
s/\.update(n - 1, n as u16)/.update(true, n as u16)/
s/fill(a, n - 1)/fill([0u16;1], n - 1)/
s/if n == 0 { a }/if n == 0 { old(a) }/
s/row.update(1, 9)/row.update(1, 256)/
s/row.update(1, 9)/row.update(1, 1u32)/
s/row.update(1, 9)/row.update(1)/
s/row.update(1, 9)/row.update(1, 9, 4)/
s/s.data.update(1, 4)/s.other.update(1, 4)/
s/after(s: State)/after(s: \&mut State)/
s/State { data: s.data.update(1, 4) }/State { data: [1u8;1] }/
s/Tag::Long => LAST/Tag::Long => [4u64;3]/
s/Tag::Long => LAST/Tag::Long => [4u32;2]/
s/Tag::Long => LAST/Tag::Short => LAST/
s/let t = fresh();/let t = s;/
s/assert s == t;/assert s > t;/
s/row.update(1, 9)/bytes().update(1, 9)/
MK
while IFS= read -r fault; do
    mutate
    reject "$checked"
done <<'MK'
s/NEW => State/NEW => s/
s/initial() => NEW/initial() => s/
s/initial() => NEW/initial() => old(s)/
s/initial() => NEW/initial() => State { data: [1u8;3] }/
s/result == full().subrange(1, 3)/result == full()/
s/full().subrange(1, 3)/full().subrange(1)/
s/fill(old(a), 2)/fill([0u16;1], 2)/
s/fill(old(a), 2)/fill([0u8;2], 2)/
MK
traps=0
while IFS= read -r fault; do
    mutate
    build "$checked" "$tmp/bad"
    run "$fault" 101
    traps=$((traps+1))
done <<'MK'
s/fill(a, n - 1)/fill(a, n)/
s/fill(a, n - 1)/fill(a, n + 1)/
s/fill(old(a), 2)/fill(old(a), 3)/
s/n as u16/(n - 5) as u16/
s/n as u16/(65536 + n) as u16/
s/\.update(n - 1, n as u16)/.update(n, n as u16)/
s/\.update(n - 1, n as u16)/.update(n - 3, n as u16)/
s/\.subrange(1, 3)/.subrange(2, 5)/
s/\.subrange(1, 3)/.subrange(0, 2)/
s/s.data\[1\] = 4/s.data[1] = 6/
MK
fault='s/initial() => NEW/initial() => after(NEW)/'
mutate
build "$checked" "$tmp/bad" -DMAKOTO_TEST
run 'false rejection example' 101
traps=$((traps+1))

# Preserve every module, test and companion in the locked library source.
"$package" lock "$catalog/sha2" > "$tmp/lock"
"$package" locked "$catalog/sha2" "$tmp/lock" > "$tmp/library"
[ "$(grep -c '^#\[test\]' "$tmp/library")" -eq 6 ] || fail 'missing tests'
[ "$(grep -c '^example ' "$tmp/library")" -eq 20 ] || fail 'missing examples'
for tool in "$compiler" "$checked"; do
    build "$tool" "$tmp/library" -DMAKOTO_TEST
    [ "$(grep -c '^f_[0-9][0-9]*_.*();$' "$tmp/test.c")" -eq 6 ] || fail 'test runner'
    [ "$(grep -c '^static .*model_.*) {$' "$tmp/test.c")" -eq 30 ] || fail 'missing model'
    if [ "$tool" = "$checked" ]; then
        [ "$(grep -c '^m_bool admitted=1;' "$tmp/test.c")" -eq 20 ] || fail 'example runner'
    fi
    run sha2 0
done
printf 'Array models passed both modes, 6 SHA-2 tests, 20 checked examples, %d refusals and %d runtime checks\n' "$refusals" "$traps"
