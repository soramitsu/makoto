#!/bin/sh
# Bool and inline Copy record ghosts are proof inputs, never executable values.
set -eu
test "$#" -gt 0
ulimit -c 0
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-ghost-model.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$work/input" <<'MKT'
#[derive(Copy)]
struct Model { entry: usize }
#[derive(Copy)]
struct Other { entry: usize }
spec fn named(x: usize) -> Model {
    Model { entry: x }
}
fn visible(x: usize) -> usize {
    x
}
fn inspect(ghost active: bool, ghost m: Model) -> usize
    requires active && m.entry == 7
    ensures result == m.entry
{
    proof {
        assert active;
        assert m.entry == 7;
    }
    7
}
fn main() {
    let value = inspect(true, named(7));
    assert value == 7;
}
MKT
build() {
    "$tool" < "$1" > "$work/code.c"
    set -- -std=c11 -O0 -Werror=return-type -Werror=incompatible-pointer-types
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$work/code.c" -o "$work/app"
}
edit() {
    sed "$1" "$work/input" > "$work/bad"
    if cmp -s "$work/input" "$work/bad"; then echo "Edit missing $1" >&2; exit 1; fi
}
for tool do
    build "$work/input"
    "$work/app"
    # Remove the root specification entirely to isolate ownership
    # rejection at the formal, independently of the model body check.
    sed '/^spec fn named(/,/^}/d;s/named(7)/Model { entry: 7 }/' "$work/input" > "$work/plain"
    build "$work/plain"
    "$work/app"
    sed '1d' "$work/plain" > "$work/bad"
    rc=0
    "$tool" < "$work/bad" > "$work/output.c" 2> "$work/log" || rc=$?
    test "$rc" = 1
    grep -q '^makoto-seed: unsupported or invalid source near: fn inspect(' "$work/log"
    grep -q '^#error Makoto translation failed' "$work/output.c"
    for change in 's/ghost //g' 's/ghost m:/m:/' 's/ghost m: Model/ghost m: Other/' \
        's/ghost m: Model/ghost m: \&Model/' 's/ghost active: bool/ghost active: usize/' \
        's/inspect(true, named(7))/inspect(true, true)/' 's/inspect(true, named(7))/inspect(true, named(visible(7)))/' \
        's/^    7$/    m.entry/' 's/^    7$/    if active { return 1; } 7/' \
        's/^    7$/    visible(m.entry)/' 's/^    7$/    let alias = m; alias.entry/' \
        's/^    7$/    let flag = active; if flag { return 1; } 7/' \
        '1d' 's/struct Model { entry: usize }/struct Model { entry: usize, extra: Vec<u8> }/'; do
        edit "$change"
        rc=0
        "$tool" < "$work/bad" > "$work/output.c" 2>"$work/log" || rc=$?
        # Invalid Copy records fail during type emission, before translation.
        # That path currently leaves an incomplete C declaration. Check both
        # the diagnostic and the C compiler's rejection of every output.
        if [ "$rc" != 1 ] || ! grep -q '^makoto-seed: unsupported or invalid source near:' "$work/log" ||
            "${CC:-cc}" -std=c11 -fsyntax-only "$work/output.c" > "$work/cc" 2>&1; then
            echo "Expected rejection for $change ($rc)" >&2
            exit 1
        fi
    done
    for change in 's/inspect(true/inspect(false/' 's/named(7)/named(8)/' \
        's/assert m.entry == 7/assert m.entry == 8/' 's/ensures result == m.entry/ensures result != m.entry/'; do
        edit "$change"
        build "$work/bad"
        rc=0
        "$work/app" > "$work/log" 2>&1 || rc=$?
        if [ "$rc" != 101 ] || ! grep -q 'Makoto runtime check failed' "$work/log"; then
            echo "Expected trap for $change ($rc)" >&2
            exit 1
        fi
    done
done
echo 'Ghost models passed with 15 refusals and four traps.'
