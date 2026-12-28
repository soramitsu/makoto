#!/bin/sh
# A semicolon after [] terminates the example, including a vector result.
set -eu
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-empty-vector.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "Empty proposed vectors failed ($1)" >&2; exit 1; }
cat > "$tmp/main" <<'MKT'
mod sample;
fn main() {}
#file sample
pub fn empty(n: u8) -> Vec<u8> { vec_new() }
#spec sample
pub fn empty(n: u8) -> Vec<u8> uses alloc
    ensures result.len() == 0;
example empty(0) admits [];
example empty(0) forbids [1];
example empty(7) admits [8; 0];
example empty(2) forbids [8; 1];
MKT
link() {
    set -- -std=c11 -pthread -DMAKOTO_TEST -Werror=return-type "$@"
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$tmp/client.c" -o "$tmp/client"
}
"$checked" < "$tmp/main" > "$tmp/client.c" || fail compile
[ "$(grep -c '^m_bool admitted=1;' "$tmp/client.c")" -eq 4 ] || fail coverage
link
"$tmp/client" || fail run
sed 's/admits \[\];/forbids [];/' "$tmp/main" > "$tmp/trap"
"$checked" < "$tmp/trap" > "$tmp/client.c" || fail mutation
link
rc=0
"$tmp/client" > "$tmp/out" 2> "$tmp/err" || rc=$?
[ "$rc" -eq 101 ] || fail "trap $rc"
for literal in '[; 0]' '[true; 0]' '[256; 0]' '[8;]' '[8; 65536]' '[] 1'; do
    sed "s/admits \\[\\];/admits $literal;/" "$tmp/main" > "$tmp/bad"
    if cmp -s "$tmp/main" "$tmp/bad"; then fail "unchanged $literal"; fi
    if "$checked" < "$tmp/bad" > "$tmp/client.c" 2> "$tmp/err"; then fail "$literal"; fi
    grep -q 'unsupported or invalid' "$tmp/err" || fail "diagnostic $literal"
done
echo 'Empty vectors passed four checked proposals, one inverted proposal and six refusals.'
