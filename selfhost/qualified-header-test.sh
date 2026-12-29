#!/bin/sh
set -eu
regular=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-qualified-header.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "Qualified declaration failed ($1)" >&2; exit 1; }
cat > "$tmp/main" <<'MKT'
mod settings;
mod second;
mod receiver;
fn main() uses io {
    let mut c: settings::Counter = settings::Counter { value: 3 };
    let n: u64 = receiver::count(&c);
    receiver::bump(&mut c);
    let after: u64 = receiver::count(&c);
    let doubled: settings::Counter = receiver::twice(c);
    print_uint(n);
    print_uint(after);
    print_uint(doubled.value);
}
#file settings
pub fn initial() -> u64 { 3 }
#file second
pub fn other() -> u64 { 2 }
#file receiver
use settings::Counter;
pub fn count(c: &Counter) -> u64 { c.value }
pub fn bump(c: &mut settings::Counter) { c.value = c.value + 1; }
pub fn twice(c: Counter) -> settings::Counter { Counter { value: c.value * 2 } }
#spec settings
#[derive(Copy)]
pub struct Counter { pub value: u64 }
pub fn initial() -> u64 ensures result == 3;
#spec second
#[derive(Copy)]
pub struct Counter { pub value: u64 }
pub fn other() -> u64 ensures result == 2;
#spec receiver
pub fn count(c: &settings::Counter) -> u64 ensures result == c.value;
pub fn bump(c: &mut Counter) ensures c.value == old(c).value + 1;
pub fn twice(c: settings::Counter) -> Counter ensures result.value == c.value * 2;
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
    [ "$("$tmp/client")" = 348 ] || fail client
done
sed 's/old(c).value + 1/old(c).value + 2/' "$tmp/main" > "$tmp/trap"
"$checked" < "$tmp/trap" > "$tmp/client.c" || fail contract
link
rc=0
"$tmp/client" > "$tmp/output" 2> "$tmp/diag" || rc=$?
[ "$rc" -eq 101 ] || fail "missed postcondition"
n=0
reject() {
    sed "$2" "$tmp/main" > "$tmp/bad"
    if cmp -s "$tmp/main" "$tmp/bad"; then fail "unchanged $1"; fi
    for tool in "$regular" "$checked"; do
        if "$tool" < "$tmp/bad" > "$tmp/client.c" 2> "$tmp/diag"; then fail "$1"; fi
        grep -q 'unsupported or invalid' "$tmp/diag" || fail "diagnostic $1"
    done
    n=$((n+1))
}
reject same-spelling 's/count(c: \&settings::Counter)/count(c: \&second::Counter)/'
reject owned-mismatch 's/twice(c: settings::Counter)/twice(c: second::Counter)/'
reject result-mismatch 's/-> Counter ensures/-> second::Counter ensures/'
reject borrowed-mismatch 's/bump(c: \&mut settings::Counter)/bump(c: \&mut second::Counter)/'
reject absent 's/count(c: \&settings::Counter)/count(c: \&missing::Counter)/'
reject extra-path 's/count(c: \&settings::Counter)/count(c: \&settings::Counter::Counter)/'
reject missing-import '/^use settings::Counter;/d'
reject wrong-import 's/use settings::Counter;/use second::Counter;/'
reject lost-mutation 's/bump(c: \&mut Counter)/bump(c: \&Counter)/'
reject gained-mutation 's/count(c: \&settings::Counter)/count(c: \&mut settings::Counter)/'
reject by-value 's/count(c: \&settings::Counter)/count(c: settings::Counter)/'
reject argument 's/count(c: \&settings::Counter)/count(other: \&settings::Counter)/'
reject label-path 's/count(c: \&settings::Counter)/count(settings::c: \&settings::Counter)/'
reject unknown-record 's/count(c: \&settings::Counter)/count(c: \&settings::Other)/'
reject qualified-value 's/count(c: \&settings::Counter)/count(c: \&settings::initial)/'
reject changed-result 's/-> u64 ensures result == c.value/-> usize ensures result == c.value/'
reject private 's/pub struct Counter/struct Counter/'
reject inline-contract 's/-> u64 { c.value }/-> u64 ensures true { c.value }/'
reject duplicate-contract 's/-> u64 ensures result == c.value/-> u64 uses thread uses thread ensures result == c.value/'
echo "Qualified declarations passed both modes, one checked trap and $n refusals."
