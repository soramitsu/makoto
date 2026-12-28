#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-option-slots.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Optional offset and word vector proposals failed (%s)\n' "$1" >&2; exit 1; }
build() {
    "$1" < "$2" > "$work/test.c" || fail "$2"
    if [ "$1" = "$checked" ]; then
        [ "$(grep -c '^m_bool admitted=1;' "$work/test.c")" -eq 6 ] || fail "proposal count"
    fi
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
    build "$checked" "$work/bad.mkt"
    rc=0
    "$work/test" > "$work/out" 2> "$work/err" || rc=$?
    [ "$rc" -eq 101 ] || fail "$1"
}
cat > "$work/main.mkt" <<'MKT'
mod check;
fn main() {}
#file check
pub fn offsets(doc: &[u8]) -> Option<Vec<usize>> {
    let mut out: Vec<usize> = vec_new();
    if doc.len() == 0 { return None; }
    let ok = vec_try_reserve(&mut out, 1);
    if !ok { return None; }
    vec_push(&mut out, 1);
    if out.len() != 1 || out[0] > doc.len() { return None; }
    Some(out)
}
pub fn words(doc: &[u8]) -> Option<Vec<u64>> {
    let mut out: Vec<u64> = vec_new();
    if doc.len() == 0 { return None; }
    let ok = vec_try_reserve(&mut out, 1);
    if !ok { return None; }
    vec_push(&mut out, 7);
    if out.len() != 1 || out[0] != 7 { return None; }
    Some(out)
}
#spec check
pub fn offsets(doc: &[u8]) -> Option<Vec<usize>> uses alloc
    ensures match result { Some(v) => v.len() == 1 && v[0] <= doc.len(), None => true, };
example offsets(b"abc") admits Some([3]);
example offsets(b"") admits None;
example offsets(b"abc") forbids Some([4]);
example offsets(b"abc") forbids Some([]);
pub fn words(doc: &[u8]) -> Option<Vec<u64>> uses alloc
    ensures match result { Some(w) => w.len() == 1 && w[0] == 7, None => true, };
example words(b"x") admits Some([7]);
example words(b"x") forbids Some([9]);
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
done
trap_bad 's/admits Some(\[3\])/admits Some([4])/'
trap_bad 's/admits Some(\[7\])/admits Some([9])/'
trap_bad 's/forbids Some(\[4\])/forbids Some([1])/'
trap_bad 's/1 \&\& v\[0\]/1 \&\& v[1]/'
for change in 's/v.len()/missing.len()/' \
    's/v\[0\]/v[true]/' \
    's/w\[0\] == 7/w[0] == false/' \
    's/v\[0\]/w[0]/' \
    's/Some(\[3\])/Some([true])/' \
    's/Some(\[3\])/Some([1u8])/' \
    's/Some(\[3\])/Some([7], [6])/' \
    's/admits None/admits None(1)/' \
    's/Some(\[7\])/Some([2usize])/'
do
    mutate "$change"
        rc=0
        "$checked" < "$work/bad.mkt" > "$work/test.c" 2> "$work/error" || rc=$?
        [ "$rc" = 1 ] || fail "$change"
        grep -q "unsupported or invalid" "$work/error" || fail "diagnostic $change"
done
echo "Optional offset and word vector proposals passed both modes, 4 traps and 9 refusals."
