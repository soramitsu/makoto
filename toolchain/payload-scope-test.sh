#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-payload-scope.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Pattern and owner scope failed (%s)\n' "$1" >&2; exit 1; }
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
fn maybe(flag: bool) -> Option<usize> {
    if flag { return Some(7); }
    None
}

fn select(flag: bool) -> usize {
    let next = maybe(flag);
    let mut at: usize = 0;
    at = match next {
        Some(next) => next,
        None => { return 0; }
    };
    let later = match next {
        None => 0usize,
        Some(next) => next + 1,
    };
    at + later
}

struct Change { amount: usize, record: bool }

fn prepare(amount: usize) -> Change {
    Change { amount: amount, record: true }
}

fn apply(out: &mut usize, scale: usize, change: Change) {
    if change.record { out += scale * change.amount; }
}

fn update(out: &mut usize, amount: usize) {
    let item = prepare(amount);
    if item.amount == 0 { return; }
    out += item.amount;
    apply(&mut out, 2, item);
}

fn main() {
    let value = select(true);
    let absent = select(false);
    assert value == 15 && absent == 0;
    let mut output: usize = 2;
    update(&mut output, 4);
    update(&mut output, 0);
    assert output == 14;
}
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
    for change in 's/Some(next) => next,/Some(next) => missing,/' \
        's/Some(next) => next,/Some(at) => at,/' \
        's/Some(next) => next,/Some(next) => Some(next),/' \
        's/at + later/at + next/' \
        's/apply(\&mut out, 2, item);/& out += item.amount;/' \
        's/apply(\&mut out, 2, item);/& &/' \
        's/apply(\&mut out, 2, item)/apply(\&mut out, item.amount, item)/' \
        's/apply(\&mut out, 2, item)/apply(\&mut item.amount, 2, item)/' \
        's/apply(\&mut out, 2, item)/apply(\&mut out, 2, \&item)/' \
        's/apply(\&mut out, 2, item);/while out < 20 decreases 20 - out { & }/' \
        's/out += item.amount;/let second = item;/' \
        's/scale: usize, change: Change/scale: usize, change: bool/'
    do
        mutate "$change"
        rc=0
        "$tool" < "$work/bad.mkt" > "$work/test.c" 2> "$work/error" || rc=$?
        [ "$rc" -eq 1 ] || fail "$change"
        grep -q "unsupported or invalid" "$work/error" || fail "diagnostic $change"
    done
done
trap_bad 's/value == 15/value == 16/'
trap_bad 's/output == 14/output == 15/'
echo "Pattern and owner scopes passed both modes, 2 traps and 12 refusals."

