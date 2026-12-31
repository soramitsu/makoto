#!/bin/sh
# Empty bodies may be paired with complete type declarations in the companion.
set -eu
regular=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-companion-data.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "Companion-only data failed ($1)" >&2; exit 1; }
cat > "$tmp/main" <<'MKT'
mod names;
mod use_names;
fn main() uses io { print_bool(use_names::found(true)); }
#file names
#file use_names
use names::Key;
pub fn found(value: bool) -> bool { let row: Key = Key { valid: value }; row.valid && row == row }
#spec names
#[derive(Copy, Eq)]
enum Kind { Only, }
#[derive(Eq, Copy)] pub struct Key { pub valid: bool }
#spec use_names
pub fn found(value: bool) -> bool ensures result == value;
example found(true) == true;
example found(false) != true;
MKT
link() {
    set -- -std=c11 -pthread -Werror=return-type "$@"
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$tmp/client.c" -o "$tmp/client"
}

for tool in "$regular" "$checked"; do
    "$tool" < "$tmp/main" > "$tmp/client.c" || fail compile
    link
    out=$("$tmp/client") || fail run
    [ "$out" = true ] || fail "$out"
done
[ "$(grep -c '^m_bool admitted=' "$tmp/client.c")" = 2 ] || fail examples
link -DMAKOTO_TEST
"$tmp/client" >/dev/null || fail proposals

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
reject missing-implementation 's/enum Kind { Only, }/enum Kind { Only, } pub fn absent() -> bool ensures result;/'
reject duplicate 's/enum Kind { Only, }/enum Kind { Only, Only, }/'
reject malformed 's/enum Kind { Only, }/enum Kind { Only,/'
reject missing 's/^#file names/#file other/'
reject private 's/pub struct Key/struct Key/'
reject empty 's/enum Kind { Only, }/enum Kind {}/'
reject wrong-attribute 's/derive(Copy, Eq)/derive(Unknown)/'
reject mismatch 's/^#spec names/#spec other/'
reject derive-copy 's/Copy, Eq/Copy, Copy/'
reject derive-eq 's/Copy, Eq/Eq, Eq/'
reject extra 's/Copy, Eq/Copy, Eq, Copy/'
echo "Companion data passed both modes, two example checks and $n refusals."
