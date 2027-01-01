#!/bin/sh
# Boolean guards do not decide the result type of a pure conditional.
set -eu
test "$#" -gt 0
ulimit -c 0
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-integer-branches.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$tmp/input" <<'MKT'
mod order;
fn main() {
    let ok = order::probe(true, true);
    assert ok;
}
#file order
pub fn probe(a: bool, b: bool) -> bool {
    assert score(a, b) == (if a && b { 1 } else { 0 });
    assert score(false, true) == 0;
    assert score(true, false) == 0;
    assert score(true, true) == 1;
    true
}
#spec order
spec fn flag(a: bool) -> bool { a }
spec fn score(a: bool, b: bool) -> int {
    let add = if flag(a) { if flag(b) { 1 } else { 0 } } else { 0 };
    add
}
pub fn probe(a: bool, b: bool) -> bool ensures result;
MKT
for compiler do
    "$compiler" < "$tmp/input" > "$tmp/score.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types -fsanitize=address,undefined -fno-sanitize-recover=all "$tmp/score.c" -o "$tmp/score"
    "$tmp/score"
    sed 's/if flag(b) { 1 }/if flag(b) { 0 }/' "$tmp/input" > "$tmp/false"
    "$compiler" < "$tmp/false" > "$tmp/false.c"
    "${CC:-cc}" -std=c11 "$tmp/false.c" -o "$tmp/false.bin"
    rc=0
    "$tmp/false.bin" > "$tmp/out" 2> "$tmp/err" || rc=$?
    test "$rc" = 101
    grep -q 'Makoto runtime check failed' "$tmp/err"
    for edit in 's/if flag(b) { 1 }/if flag(b) { true }/' 's/if flag(b)/if 1/' 's/if flag(a)/if unknown(a)/' 's/1 } else { 0 } } else { 0 }/1 } else { 0 } } else { false }/' 's/let add =/let add: bool =/'; do
        sed "$edit" "$tmp/input" > "$tmp/bad"
        if cmp -s "$tmp/input" "$tmp/bad"; then exit 1; fi
        rc=0
        "$compiler" < "$tmp/bad" > "$tmp/bad.c" 2> "$tmp/err" || rc=$?
        if [ "$rc" != 1 ]; then echo "Expected refusal for $edit" >&2; exit 1; fi
        grep -q 'unsupported or invalid' "$tmp/err"
    done
done
echo 'Nested integer branches passed both guards, a trap and five refusals per compiler.'
