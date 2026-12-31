#!/bin/sh
# At -O0 the recursive calls retain the 65,535-byte record on each
# frame. No stack-size linker option or shell limit change is needed.
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-wide-entry.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "Wide record entry failed ($1)" >&2; exit 1; }
cat > "$work/entry.mkt" <<'MKT'
#[derive(Copy)]
struct Page { data: [u8; 65535] }

fn count(n: usize, p: Page) -> usize
    ensures result == n
    decreases n
{
    if n == 0 { return 0; }
    let prior = count(n - 1, p);
    return prior + (p.data[n] as usize);
}

fn main() -> u8 uses env, io {
    let mut arg: [u8; 8] = [0; 8];
    let length = os_arg(1, &mut arg);
    assert length == 3 && arg[0] == 97 && arg[2] == 99;
    let p = Page { data: [1u8; 65535] };
    assert count(144, p) == 144;
    print_str("ok\n");
    return 23;
}

#[test]
fn nested() {
    let p = Page { data: [1u8; 65535] };
    assert count(144, p) == 144;
}
MKT
compile() {
    set -- -std=c11 -O0 -Werror=return-type -Werror=incompatible-pointer-types -pthread "$@"
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$work/entry.c" -o "$work/program"
}
run() {
    status=0
    "$work/program" abc > "$work/out" 2> "$work/err" || status=$?
    [ "$status" -eq "$1" ] || { head -10 "$work/err" >&2; fail "expected $1 got $status"; }
}
for tool in "$seed" "$checked"; do
    "$tool" < "$work/entry.mkt" > "$work/entry.c"
    grep -q m_wide_root "$work/entry.c" || fail "missing worker"
    compile
    run 23
    printf 'ok\n' | cmp - "$work/out"
    compile -DMAKOTO_TEST
    run 0
    test ! -s "$work/out"
    sed -e 's/65535/16383/g' -e 's/144/2/g' "$work/entry.mkt" > "$work/small.mkt"
    "$tool" < "$work/small.mkt" > "$work/entry.c"
    if grep -q m_wide_root "$work/entry.c"; then fail "ordinary entry"; fi
    compile
    run 23
done
sed 's/ensures result == n/ensures result != n/' "$work/entry.mkt" > "$work/false.mkt"
"$checked" < "$work/false.mkt" > "$work/entry.c"
compile
run 101
grep -q 'Makoto runtime check failed' "$work/err"
echo "Large record recursion, argv, exit code, test runner, small record and false postcondition passed."

