#!/bin/sh
# Exercise optional array fields through the generated C11 runtime.
set -eu
compiler=${1:?expected compiler}
checked=${2:?expected checked compiler}
here=$(CDPATH='' cd "$(dirname "$0")/../.." && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-array-options.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Array option check failed (%s)\n' "$1" >&2; exit 1; }
build() {
    set -- -std=c11 -O1 -Werror=return-type -Werror=incompatible-pointer-types "$@"
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$work/program.c" -o "$work/program"
}
reject() {
    rc=0
    "$tool" < "$work/bad.mkt" > "$work/bad.c" 2> "$work/log" || rc=$?
    [ "$rc" = 1 ] && grep -q 'unsupported or invalid' "$work/log" || fail "$1"
}
trap_case() {
    rc=0
    "$work/program" > "$work/log" 2>&1 || rc=$?
    [ "$rc" = 101 ] && grep -q 'Makoto runtime check failed' "$work/log" || fail "$1"
}
cat > "$work/main.mkt" <<'MKT'
mod panel;
use panel::Reading;
use panel::Signal;

type Pair = [u16;2];
#[derive(Copy)]
struct Extra {
    words: Option<Pair>, code: Option<[u64;1]>,
    sizes: Option<[usize;2]>, empty: Option<[u8;0]>,
}
fn last(history: Option<[u32;2]>) -> u32
    ensures match history { Some(x) => result == x[1], None => result == 0, }
{
    match history { Some(p) => p[1], None => 0u32, }
}
fn main() {
    let signal = Signal { level: 2147483649, peak: 9 };
    let mut r = Reading { channels: [255u8;24], history: None, signal: signal };
    assert last(r.history) == 0;
    let old_row = r;
    let pair = [8u32,9];
    r.history = Some(pair);
    assert old_row != r;
    assert last(r.history) == 9;
    assert panel::level(&r) == 2147483649;
    let previous = r;
    r.history = Some([8u32,10]);
    assert previous != r;
    assert panel::level(&r) == 0;
    assert last(previous.history) == 9;
    r.history = None;
    assert r == old_row;
    let mut extra = Extra { words: Some([1u16,2]), code: Some([u64::MAX]),
                          sizes: Some([1usize,2]), empty: Some([0u8;0]) };
    let copy = extra;
    assert extra == copy;
    extra.empty = None;
    assert extra != copy;
}
MKT
cat > "$work/panel.mkt" <<'MKT'
pub fn level(r: &Reading) -> u32 {
    let peak: u32 = match r.history { Some(p) => p[1], None => 0u32, };
    if peak == r.signal.peak { r.signal.level } else { 0u32 }
}
MKT
cat > "$work/panel.spec.mkt" <<'MKT'
#[derive(Copy)]
pub struct Signal { pub level: u32, pub peak: u32 }
#[derive(Copy)]
pub struct Reading {
    pub channels: [u8;24], pub history: Option<[u32;2]>, pub signal: Signal,
}
pub fn level(r: &Reading) -> u32
    ensures result == 0 || result == r.signal.level;
spec fn reading(h: Option<[u32;2]>) -> Reading {
    Reading { channels: [255;24], history: h, signal: Signal { level: 2147483649, peak: 9 } }
}
example level(reading(None)) admits 0;
example level(reading(Some([8,9]))) admits 2147483649;
example level(reading(Some([8,9]))) forbids 9;
MKT
sh "$here/input.sh" "$work" panel > "$work/input.mkt"

cat > "$work/wide.mkt" <<'MKT'
#[derive(Copy)] struct Page { data: Option<[u64;65535]> }
fn main() {
    let a = Page { data: Some([1u64;65535]) };
    let b = Page { data: None };
    assert a != b;
}
MKT
cat > "$work/refusals" <<'MKT'
struct T { a:Option<[u32;2]> } fn main() {}
#[linear] struct T { a:Option<[u32;2]> } fn main() {}
#[derive(Copy)] struct T { a:Option<[u32;2]>, b:Vec<u8> } fn main() {}
#[derive(Copy)] struct T { a:Option<[u32;2]>, b:T } fn main() {}
#[derive(Copy)] struct T { a:Option<&[u32;2]> } fn main() {}
#[derive(Copy)] struct T { a:Option<[u32]> } fn main() {}
#[derive(Copy)] struct T { a:Option<[u32;2] } fn main() {}
#[derive(Copy)] struct T { a:Option<[u32;65536]> } fn main() {}
#[derive(Copy)] struct T { a:Option<[i32;2]> } fn main() {}
#[derive(Copy)] struct T { a:Option<[BigInt;2]> } fn main() {}
#[derive(Copy)] struct T { a:Option<[u32;2]> } fn main() { let t = T { a:Some([0u32;3]) }; }
#[derive(Copy)] struct T { a:Option<[u32;2]> } fn main() { let t = T { a:Some([0u16;2]) }; }
#[derive(Copy)] struct T { a:Option<[u32;2]> } fn main() { let t = T { a:None }; let x = match t.a { Some(p)=>p[0], None=>p[1], }; }
#[derive(Copy)] struct T { a:Option<[u64;65535]>, flag:bool } fn main() {}
#[derive(Copy)] struct T { a:Option<[u64;32768]> } #[derive(Copy)] struct B { a:T, b:T } fn main() {}
MKT
for tool in "$compiler" "$checked"; do
    "$tool" < "$work/input.mkt" > "$work/program.c"
    build
    "$work/program"
    if [ "$tool" = "$checked" ]; then
        [ "$(grep -c '^m_bool admitted=1;' "$work/program.c")" = 3 ] || fail 'missing examples'
        build -DMAKOTO_TEST -DMAKOTO_REQUIRE_ALL_EXAMPLES
        "$work/program"
    fi
    "$tool" < "$work/wide.mkt" > "$work/program.c"
    grep -q m_wide_root "$work/program.c" || fail 'missing wide entry'
    build -pthread
    "$work/program"
    count=0
    while IFS= read -r program; do
        printf '%s\n' "$program" > "$work/bad.mkt"
        reject "$program"
        count=$((count+1))
    done < "$work/refusals"
done

sed 's/result == x\[1\]/result == x[0]/' "$work/input.mkt" > "$work/bad.mkt"
"$checked" < "$work/bad.mkt" > "$work/program.c"
build
trap_case 'false payload contract'
sed 's/admits 2147483649/admits 9/' "$work/input.mkt" > "$work/bad.mkt"
"$checked" < "$work/bad.mkt" > "$work/program.c"
build -DMAKOTO_TEST -DMAKOTO_REQUIRE_ALL_EXAMPLES
trap_case 'false example'
printf 'Array option fields passed both compilers, %s refusals each, three examples and two negative controls.\n' "$count"
