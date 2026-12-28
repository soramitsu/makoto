#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-parameter-move.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Parameter move failed (%s)\n' "$1" >&2; exit 1; }
cat > "$work/input" <<'MKT'
mod event;
mod status;
fn main() {
    assert status::number(event::Event { code: 11, value: 37 }) == 11;
    assert status::exact(event::Event { code: 5, value: -40 });
}
#file event
pub struct Event { pub code: u8, pub value: i64 }
#file status
fn take(e: event::Event) -> u8 { e.code }
fn check_value(e: event::Event) -> bool { e.value == -40 }
pub fn number(e: event::Event) -> u8 {
    let code = take(e);
    code
}
pub fn exact(e: event::Event) -> bool {
    let exact_value: bool = check_value(e);
    exact_value
}
MKT
for tool in "$seed" "$checked"; do
    "$tool" < "$work/input" > "$work/test.c" || fail build
    [ "$(grep -c ' = take_record_.*(&v_e);' "$work/test.c")" -eq 2 ] || fail move
    set -- -std=c11 -Werror=return-type -O1
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$work/test.c" -o "$work/test"
    "$work/test" || fail runtime
    for change in 's/^    code$/    e.code/' \
        's/^    code$/    take(e)/' \
        's/let code = take(e);/let code = take(e); assert e.value == 37;/' \
        's/let code = take(e);/let code = take(e); let again = take(e);/' \
        's/let code = take(e);/let code = take(e, e);/' \
        's/let code = take(e);/let code = take(\&e);/' \
        's/let code = take(e);/let code = take(missing);/' \
        's/pub fn number(e: event::Event)/pub fn number(e: \&event::Event)/' \
        's/let code = take(e);/let code = take(e.code);/' \
        's/let code = take(e);/while true decreases 1 { let x = take(e); } let code = 1u8;/'
    do
        sed "$change" "$work/input" > "$work/mutant"
        if cmp -s "$work/input" "$work/mutant"; then fail "missing $change"; fi
        rc=0
        "$tool" < "$work/mutant" > "$work/bad.c" 2> "$work/error" || rc=$?
        [ "$rc" -eq 1 ] || fail "$change"
    done
done
echo "Record parameter moves passed both modes and ten refusals."
