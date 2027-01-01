#!/bin/sh
# A payload used in a comparison inherits the selector's array width.
set -eu
regular=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-bound-array.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "Matched array comparison failed ($1)" >&2; exit 1; }
cat > "$tmp/source" <<'MKT'
mod sample;
fn main() {}
#file sample
pub fn parse(used: bool) -> Option<[u8; 4]> {
    if used { return Some([1u8, 0, 0, 0]); }
    None
}
pub fn pair() -> Option<[u32; 2]> { Some([5u32, 7]) }
#spec sample
pub fn parse(used: bool) -> Option<[u8; 4]>
    ensures match result {
        Some(id) => id != [0u8; 4] && id[0] == 1 && used,
        None => !used,
    };
example parse(true) == Some([1, 2, 3, 4]);
example parse(true) != Some([0, 0, 0, 0]);
example parse(false) == None;
pub fn pair() -> Option<[u32; 2]>
    ensures match result {
        Some(words) => words == [5u32, 7],
        None => false,
    };
example pair() == Some([5u32, 7]);
example pair() != Some([7u32, 5]);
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
[ "$(grep -c '^m_bool admitted=1;' "$tmp/case.c")" -eq 5 ] || fail count
"$tmp/program" || fail checked
trap_bad 's/id !=/id ==/'
trap_bad 's/words ==/words !=/'
trap_bad 's/true) == Some/true) != Some/'
trap_bad 's/false) == None/false) != None/'
reject 's/0u8; 4/0u8; 3/'
reject 's/0u8; 4/0u8; 5/'
reject 's/0u8; 4/0u32; 4/'
reject 's/0u8; 4/256; 4/'
reject 's/id !=/id </'
reject 's/id !=/other !=/'
reject 's/words ==/id ==/'
reject 's/words == \[5u32, 7\]/words == [5u32, 7, 0]/'
reject 's/words == \[5u32, 7\]/words == [5u8, 7]/'
reject 's/None => !used/None => id == [0u8; 4]/'
echo 'Five matched array proposals, four traps and ten refusals passed.'
