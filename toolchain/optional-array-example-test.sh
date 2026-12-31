#!/bin/sh
# Optional proposals must copy typed array constants before applying updates.
set -eu
regular=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-optional-array-example.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "Optional array example failed ($1)" >&2; exit 1; }
cat > "$tmp/source" <<'MKT'
mod sample;
fn main() {}
#file sample
pub fn values(ok: bool) -> Option<[u8; 3]> {
    if !ok { return None; }
    Some([3u8, 5, 8])
}
pub fn widths(ok: bool) -> Option<[u32; 2]> {
    if !ok { return None; }
    Some([11u32, 13])
}
pub fn valid(a: Option<[u8; 3]>, b: Option<[u32; 2]>) -> bool {
    let left = match a { Some(v) => v[1] == 5, None => false, };
    let right = match b { Some(v) => v[0] == 11 && v[1] == 13, None => true, };
    return left && right;
}
#spec sample
const DATA: [u8; 3] = [3, 5, 8];
const SHORT: [u8; 2] = [3, 5];
const WRONG: [u32; 3] = [3, 5, 8];
const ROW: [u32; 2] = [11, 13];
spec fn base() -> [u8; 3] { [3u8; 3] }
pub fn values(ok: bool) -> Option<[u8; 3]>
    ensures match result {
        Some(v) => ok && v[0] == 3 && v[1] == 5 && v[2] == 8,
        None => !ok,
    };
example values(true) == Some(DATA);
example values(true) != Some(DATA.update(1, 7));
example values(true) == Some(DATA);
example values(true) == Some(base().update(1, 5).update(2, 8));
example values(false) == None;
example values(false) != Some(DATA);
pub fn widths(ok: bool) -> Option<[u32; 2]>
    ensures match result {
        Some(v) => ok && v[0] == 11 && v[1] == 13,
        None => !ok,
    };
example widths(true) == Some(ROW);
example widths(true) != Some(ROW.update(0, 4u32));
example widths(false) == None;
example widths(false) != Some(ROW);
pub fn valid(a: Option<[u8; 3]>, b: Option<[u32; 2]>) -> bool
    ensures match a { Some(v) => result == (v[1] == 5 && (b == None || b == Some(ROW))), None => !result, };
example valid(None, None) == false;
example valid(Some(DATA), Some(ROW)) == true;
example valid(Some(DATA.update(1, 6)), None) != true;
example valid(Some(DATA), Some(ROW.update(0, 4u32))) == false;
example valid(Some(DATA), None) == true;
example valid(Some(base().update(1, 5)), Some([11u32, 13])) == true;
MKT
build() {
    "$1" < "$tmp/$2" > "$tmp/case.c" || fail "compile $2"
    set -- -std=c11 -pthread -Werror=return-type -DMAKOTO_TEST
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$tmp/case.c" -o "$tmp/program"
}
mutate() {
    sed "$1" "$tmp/source" > "$tmp/mutant"
    if cmp -s "$tmp/source" "$tmp/mutant"; then fail "missing $1"; fi
}
reject() {
    mutate "$1"
    rc=0
    "$checked" < "$tmp/mutant" > "$tmp/refused.c" 2> "$tmp/error" || rc=$?
    [ "$rc" -eq 1 ] || fail "accepted $1"
}
trap_bad() {
    mutate "$1"
    build "$checked" mutant
    rc=0
    "$tmp/program" > "$tmp/out" 2> "$tmp/error" || rc=$?
    [ "$rc" -eq 101 ] || fail "missing trap $1"
}
build "$regular" source
"$tmp/program" || fail ordinary
build "$checked" source
[ "$(grep -c '^m_bool admitted=1;' "$tmp/case.c")" -eq 16 ] || fail count
"$tmp/program" || fail checked
trap_bad 's/== Some(DATA);/!= Some(DATA);/'
trap_bad 's/1, 7/1, 5/'
trap_bad 's/2, 8/2, 9/'
trap_bad 's/false) != Some(ROW)/false) == Some(ROW)/'
trap_bad 's/ROW.update(0, 4u32)/ROW.update(0, 11u32)/'
for name in SHORT WRONG UNKNOWN ok 'DATA, DATA' 'DATA[0]' 'DATA.update(3, 8)' 'DATA.update(1, 300)' 'DATA.update(0, 0u64)' 'DATA.update(ok, 1)' 'base(0)' 'base(ok)' 'values(true)' 'base().update(0, 1u32)'; do
    reject "s/Some(DATA);/Some($name);/"
done
trap_bad 's/valid(None, None) == false/valid(None, None) == true/'
trap_bad 's/valid(Some(DATA), None) == true/valid(Some(DATA), None) == false/'
trap_bad 's/valid(Some(DATA.update(1, 6)),/valid(Some(DATA.update(1, 5)),/'
for name in SHORT WRONG UNKNOWN 'DATA, DATA' 'DATA[0]' 'DATA.update(3, 8)' 'DATA.update(1, 0u32)' 'base(1)' 'values(false)'; do
    reject "s/valid(Some(DATA), None)/valid(Some($name), None)/"
done
reject 's/valid(None, None)/valid(None(), None)/'
reject 's/valid(None, None)/valid(None, Some(DATA))/'
echo 'Sixteen optional array proposals, eight traps and 25 refusals passed.'
