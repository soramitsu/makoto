#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-clause-let.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Contract block bindings failed (%s)\n' "$1" >&2; exit 1; }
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
    let n = check::sample(7);
    assert n == 7;
}
#file check
pub fn sample(n: usize) -> usize { n }
#spec check
struct Entry {
    id: usize,
}
spec fn entry(n: usize) -> Entry { Entry { id: n } }
pub fn sample(n: usize) -> usize
    requires ({ let row = entry(n); row.id == 7 })
    ensures ({
        let row = entry(result);
        let again = entry(row.id);
        again.id == n
    })
    ensures ({
        let row = entry(n);
        forall |k in 0..3| k < 3 ==> row.id == result
    });
example sample(7) admits 7;
example sample(7) forbids 0;
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
done
trap_bad 's/row.id == 7/row.id == 8/'
trap_bad 's/again.id == n/again.id != n/'
trap_bad 's/row.id == result/row.id != result/'
trap_bad 's/k < 3 ==> row.id == result/k == 2 ==> row.id != result/'
for change in 's/again.id == n/again.id == false/' \
    's/row.id == result/again.id == result/' \
    's/let again/let row/' \
    's/let again/let n/' \
    's/entry(result)/entry(missing)/' \
    's/row.id == 7/row.id == result/' \
    's/row.id == 7/row.id == old(n)/' \
    's/let again/let mut again/' \
    's/let again/assume true; let again/' \
    's/let again/uses io; let again/' \
    's/let again/#spec rogue; let again/' \
    's/let again/ensures true; let again/' \
    's/let again/fn other(); let again/' \
    's/entry(result);/entry(result)/' \
    's/entry(result);/entry(result);;/' \
    's/again.id == n/again.id/'
do
    mutate "$change"
        rc=0
        "$checked" < "$work/bad.mkt" > "$work/test.c" 2> "$work/error" || rc=$?
        [ "$rc" = 1 ] || fail "$change"
        case "$change" in
            *'#spec rogue'*) grep -q "invalid or oversized module graph" "$work/error" || fail "module diagnostic" ;;
            *) grep -q "unsupported or invalid" "$work/error" || fail "diagnostic $change" ;;
        esac
done
echo "Contract block bindings passed both modes, 4 traps and 16 refusals."
