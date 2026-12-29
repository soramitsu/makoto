#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-match-statement.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Unit matches with explicit terminators failed (%s)\n' "$1" >&2; exit 1; }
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
cat > "$work/main.mkt" <<'MKT'
enum Verdict { Good, Bad }
fn inspect(v: Verdict) -> usize {
    let mut count: usize = 0;
    match v {
        Verdict::Good => { count += 1; }
        Verdict::Bad => { count += 2; }
    };
    count + 3
}
fn choose(v: bool) -> usize {
    return match v { true => 1, false => 2 };
}
fn main() {
    let left = inspect(Verdict::Good);
    let right = inspect(Verdict::Bad);
    let n = choose(false);
    assert left == 4 && right == 5 && n == 2;
}
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
done
for change in 's/^    };/    };;/' \
    's/Verdict::Bad =>/Verdict::Good =>/' \
    's/count += 1;/count += true;/' \
    's/count += 1;/4/' \
    's/count += 2;/count += absent;/' \
    's/return match v/match v/' \
    's/false => 2 };/false => 2 }/' \
    's/    count + 3/    ;/'
do
    mutate "$change"
    for tool in "$seed" "$checked"; do
        rc=0
        "$tool" < "$work/bad.mkt" > "$work/test.c" 2> "$work/error" || rc=$?
        [ "$rc" = 1 ] || fail "$change"
        grep -q "unsupported or invalid" "$work/error" || fail "diagnostic $change"
    done
done
echo "Unit matches with explicit terminators passed both modes, 0 traps and 8 refusals."
