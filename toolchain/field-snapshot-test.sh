#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-field-save.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Scalar field snapshot failed (%s)\n' "$1" >&2; exit 1; }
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
#[derive(Copy)]
struct Cursor { at: usize, limit: usize, state: i64, ready: bool }

fn advance(cursor: &mut Cursor) -> usize {
    ghost let start = cursor.at;
    ghost let original = cursor.state;
    ghost let was_ready = cursor.ready;
    ghost let end = cursor.limit;
    while cursor.at < cursor.limit
        invariant start <= cursor.at && cursor.at <= end && end == cursor.limit
        decreases cursor.limit - cursor.at
    {
        ghost let step = cursor.at;
        cursor.at += 1;
        proof { assert step + 1 == cursor.at; }
    }
    cursor.state -= 1;
    cursor.ready = false;
    proof {
        assert was_ready && !cursor.ready;
        assert original == cursor.state + 1;
        assert start == 2 && end == 9;
    }
    return cursor.at;
}
fn main() {
    let mut state = Cursor { at: 2, limit: 9, state: -1, ready: true };
    ghost let saved = state.at;
    let moved = advance(&mut state);
    assert moved == 9;
    proof { assert saved == 2; }
}
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
    for change in 's/return cursor.at;/return start;/' \
        's/let moved =/let leaked = saved; let moved =/' \
        's/let moved =/if saved == 2 { return; } let moved =/' \
        's/cursor.ready = false;/cursor.ready = was_ready;/' \
        's/cursor.state -= 1;/cursor.state = original;/' \
        's/let moved =/state.at = saved; let moved =/' \
        's/let moved =/saved = 5; let moved =/' \
        's/ghost let saved/ghost let state/' \
        's/saved = state.at;/saved = state.other;/' \
        's/saved = state.at;/saved = absent.at;/' \
        's/assert saved == 2;/assert step == 2;/'
    do
        mutate "$change"
        rc=0
        "$tool" < "$work/bad.mkt" > "$work/test.c" 2> "$work/error" || rc=$?
        [ "$rc" -eq 1 ] || fail "$change"
    done
done
trap_bad 's/assert saved == 2;/assert saved == 9;/'
trap_bad 's/step + 1 ==/step ==/'
trap_bad 's/assert original ==/assert original !=/'
trap_bad 's/assert was_ready/assert !was_ready/'
echo "Scalar field snapshots passed both modes, four traps and eleven refusals per mode."
