#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-grouped-record.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Grouped record example failed (%s)\n' "$1" >&2; exit 1; }
build() {
    "$1" < "$2" > "$work/test.c" || fail "$2"
    set -- -std=c11 -Werror=return-type -O1 -DMAKOTO_TEST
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
    build "$tool" "$work/bad.mkt"
    rc=0
    "$work/test" > "$work/out" 2> "$work/err" || rc=$?
    [ "$rc" -eq 101 ] || fail "$1"
}
cat > "$work/main.mkt" <<'MKT'
mod acts;
fn main() {}
#file acts
struct Effect { charge: u64, write: bool, value: u64 }
struct Other { charge: u64, write: bool, value: u64 }
fn apply(budget: u64) -> Effect
    requires budget <= 40
    ensures result.charge == budget && result.write && result.value == 0
{
    Effect { charge: budget, write: true, value: 0 }
}
example apply(16) == (Effect { charge: 16, write: true, value: 0 });
example apply(20) != ((Effect { charge: 21, write: true, value: 0 }));
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    [ "$(grep -c '^m_bool admitted=1;' "$work/test.c")" -eq 2 ] || fail 'proposal count'
    "$work/test"
    trap_bad 's/charge: 16/charge: 17/'
    trap_bad 's/charge: 21/charge: 20/'
    for change in 's/charge: 16/charge: budget/' \
        's/charge: 16/charge: true/' \
        's/(Effect { charge: 16/(Other { charge: 16/' \
        's/charge: 16/charge: 16, charge: 16/' \
        's/write: true, value: 0 });/write: true });/' \
        's/0 });/0 }, 1);/' \
        's/0 });/0 }) 4;/' \
        's/0 }));/0 });/'
    do
        mutate "$change"
        rc=0
        "$tool" < "$work/bad.mkt" > "$work/test.c" 2> "$work/error" || rc=$?
        [ "$rc" -eq 1 ] || fail "$change"
    done
done
echo "Grouped record examples passed both modes, two proposals, two traps and eight refusals."
