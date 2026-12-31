#!/bin/sh
# A qualified example checks the exported contract. Caller constants and
# the callee's parameters live in different files, even for equal names.
set -eu
seed=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-qualified-example.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "Qualified examples failed ($1)" >&2; exit 1; }
cat > "$tmp/source" <<'MKT'
mod checks;
mod rules;
mod values;
fn main() {}
#file checks
const TARGET: u32 = 9;
fn allows(value: u32, enabled: bool) -> bool
    ensures result == !enabled
{ !enabled }
example rules::allows(values::LIMIT, false) == false;
example rules::allows(rules::LIMIT, true) == true;
example rules::allows(TARGET, true) != true;
example rules::allows(7u32, true) admits true;
example rules::allows(values::LIMIT, true) forbids false;
#file rules
const HIDDEN: u32 = 7;
const TARGET: u32 = 7;
fn private(value: u32, enabled: bool) -> bool
    ensures result == enabled
{ enabled }
pub fn allows(value: u32, enabled: bool) -> bool {
    enabled && value == 7
}
#file values
fn local() -> u32 { 7 }
#spec checks
pub const DEFAULT: u32 = 7;
#spec rules
pub const LIMIT: u32 = 7;
pub fn allows(value: u32, enabled: bool) -> bool
    requires value <= 9
    ensures result == (enabled && value == 7);
example allows(7, true) == true;
example allows(8, true) != true;
#spec values
pub const LIMIT: u32 = 7;
MKT
build() {
    "$1" < "$tmp/$2" > "$tmp/case.c" || fail "$2"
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
    "$tool" < "$tmp/mutant" > "$tmp/refused.c" 2> "$tmp/error" || rc=$?
    [ "$rc" -eq 1 ] || fail "accepted $1"
}
trap_bad() {
    mutate "$1"
    build "$tool" mutant
    rc=0
    "$tmp/program" > "$tmp/out" 2> "$tmp/error" || rc=$?
    [ "$rc" -eq 101 ] || fail "missing trap $1"
}
for tool in "$seed" "$checked"; do
    build "$tool" source
    count=5
    if [ "$tool" = "$checked" ]; then count=7; fi
    [ "$(grep -c '^m_bool admitted=1;' "$tmp/case.c")" -eq "$count" ] || fail count
    "$tmp/program" || fail run
    trap_bad 's/false) == false/false) == true/'
    trap_bad 's/true) forbids false/true) admits false/'
    trap_bad 's/TARGET, true) != true/TARGET, true) == true/'
    trap_bad 's/7u32, true/10u32, true/'
    reject 's/rules::allows/rules::private/'
    reject 's/rules::allows/values::allows/'
    reject 's/rules::allows/checks::allows/'
    reject 's/rules::allows/rules::unknown/'
    reject 's/rules::allows/unknown::allows/'
    reject 's/rules::allows/rules::allows::inner/'
    reject 's/values::LIMIT/rules::HIDDEN/'
    reject 's/values::LIMIT/values::UNKNOWN/'
    reject 's/values::LIMIT/values::local()/'
    reject 's/values::LIMIT/value/'
    reject 's/values::LIMIT/HIDDEN/'
    reject 's/values::LIMIT/values::LIMIT + 0/'
    reject 's/7u32, true/7u64, true/'
    reject 's/7u32, true/7u32/'
    reject 's/7u32, true/7u32, true, true/'
    reject 's/7u32, true/7u32, 1/'
    reject 's/true) admits true/true) admits 7/'
    reject 's/true) forbids false;/true) forbids false/'
done
echo 'Qualified examples passed five external proposals, four traps and 18 refusals in both modes.'
