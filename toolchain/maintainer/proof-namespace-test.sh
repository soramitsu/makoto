#!/bin/sh
# A private executable in a different module cannot hide a local lemma.
set -eu
regular=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-lemma-scope.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "Proof namespace failed ($1)" >&2; exit 1; }
cat > "$tmp/main" <<'MKT'
mod arithmetic;
mod transform;
fn main() uses io { print_uint(arithmetic::offset(5)); print_uint(transform::number(9)); }
#file arithmetic
fn twice(x: u64) -> u64 { x + x }
pub fn offset(n: u64) -> u64 { twice(n) }
#file transform
pub fn number(x: u64) -> u64 { proof { twice(x); } x }
#spec arithmetic
fn twice(x: u64) -> u64 requires x <= 100 ensures result == x + x;
example twice(3) == 6;
example twice(4) != 9;
pub fn offset(n: u64) -> u64 requires n <= 100 ensures result == n + n;
example offset(5) == 10;
example offset(5) != 9;
#spec transform
pub fn number(x: u64) -> u64 ensures result == x;
example number(7) == 7;
example number(2) != 3;
#proof transform
lemma twice(n: u64) ensures n == n { assert n == n; }
MKT
link() {
    set -- -std=c11 -pthread -Werror=return-type "$@"
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$tmp/client.c" -o "$tmp/client"
}


sed 's/^fn twice/pub fn twice/' "$tmp/main" > "$tmp/public"
for tool in "$regular" "$checked"; do
    for f in main public; do
        "$tool" < "$tmp/$f" > "$tmp/client.c" || fail "compile $f"
        link
        out=$("$tmp/client") || fail "run $f"
        [ "$out" = 109 ] || fail "result $out"
    done
done
[ "$(grep -c '^m_bool admitted=' "$tmp/client.c")" = 6 ] || fail proposals
link -DMAKOTO_TEST
"$tmp/client" >/dev/null || fail examples
sed 's/assert n == n/assert n != n/' "$tmp/main" | "$checked" > "$tmp/client.c" || fail mutation
link
rc=0
"$tmp/client" > "$tmp/out" 2> "$tmp/diag" || rc=$?
[ "$rc" = 101 ] || fail "accepted false lemma $rc"
grep -q 'Makoto runtime check failed' "$tmp/diag" || fail "runtime diagnostic"

n=0
reject() {
    sed "$2" "$tmp/main" > "$tmp/bad"
    if cmp -s "$tmp/main" "$tmp/bad"; then fail "unchanged $1"; fi
    for tool in "$regular" "$checked"; do
        if "$tool" < "$tmp/bad" > "$tmp/client.c" 2> "$tmp/diag"; then fail "$1"; fi
        grep -Eq 'unsupported or invalid|invalid or oversized module graph' "$tmp/diag" || fail "diagnostic $1"
    done
    n=$((n+1))
}
reject same-file 's/^#file transform/#file transform\
fn twice(n: u64) -> u64 { n }/'
reject model 's/^#spec transform/#spec transform\
spec fn twice(n: u64) -> u64 { n }/'
reject duplicate 's/^#proof transform/#proof transform\
lemma twice(n: u64) ensures n == n { assert n == n; }/'
reject missing '/^lemma twice/d'
reject explicit 's/proof { twice(x)/proof { arithmetic::twice(x)/'
reject runtime 's/proof { twice(x); } x/twice(x)/'
cp "$tmp/public" "$tmp/main"
reject imported 's/^#file transform/#file transform\
use arithmetic::twice;/'
reject imported-spec 's/^#spec transform/#spec transform\
use arithmetic::twice;/'
echo "Proof scope passed both modes, six proposals, one checked trap and $n refusals."
