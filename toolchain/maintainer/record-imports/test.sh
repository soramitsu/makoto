#!/bin/sh
# Compare even the C prefix emitted on rejection. Also run the clients.
set -eu
seed=${1:?expected baseline}
out=${2:?expected development build directory}
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
host=$here/../..
tmp=$(mktemp -d "$out/tests.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
compare() {
    for mode in baseline variant; do
        if [ "$mode" = baseline ]; then tool=$seed; else tool=$out/compiler; fi
        rc=0
        "$tool" < "$1" > "$tmp/$mode.c" 2> "$tmp/$mode.err" || rc=$?
        if [ "$rc" -ne "$2" ]; then
            echo "Unexpected $mode status $rc for $1 (${edit:-original})" >&2
            cat "$tmp/$mode.err" >&2
            exit 1
        fi
    done
    cmp "$tmp/baseline.c" "$tmp/variant.c"
    cmp "$tmp/baseline.err" "$tmp/variant.err"
    if [ "$2" = 0 ]; then test ! -s "$tmp/variant.err"; else test -s "$tmp/variant.err"; fi
}
run() {
    compare "$1" 0
    "${CC:-cc}" -std=c11 -O0 -Werror=return-type "$tmp/variant.c" -o "$tmp/client"
    "$tmp/client"
}
mutate() {
    sed "$edit" "$here/scopes.mkt" > "$tmp/case.mkt"
    if cmp -s "$here/scopes.mkt" "$tmp/case.mkt"; then echo "Missing edit $edit" >&2; exit 1; fi
}

run "$here/scopes.mkt"
{ echo '#io01'; cat "$here/scopes.mkt"; } > "$tmp/legacy.mkt"
run "$tmp/legacy.mkt"
cat > "$tmp/enum.mkt" <<'MKT'
mod paint;
use paint::Color;
fn main() {
    let c: Color = Color::Blue;
    assert c == Color::Blue;
}
#file paint
#[derive(Copy)] pub enum Color { Red, Blue }
MKT
run "$tmp/enum.mkt"
while IFS= read -r edit; do
    mutate
    run "$tmp/case.mkt"
done <<'ACCEPT'
/^#spec consumer/,$ { /^use second::Row;/d; }; /^#file consumer/s/$/ use second::Row;/
/^#spec main/,/^#spec second/ { /^use second::Row;/d; }; /^mod consumer;/s/$/ use second::Row;/; /^pub fn read(.*ensures/s/r: Row/r: second::Row/
s/^use second::Row;/use \/* #spec side *\/ second::Row;/
ACCEPT
while IFS= read -r edit; do
    mutate
    compare "$tmp/case.mkt" 1
done <<'REFUSE'
/^#spec main/,/^#spec second/ { /^use second::Row;/d; }
/^#spec consumer/,$ { /^use second::Row;/d; }
/^#spec consumer/,$s/^use second::Row;/use first::Row;/
s/^use first::Row;/use second::Row;/
s/^use first::Row;/use first::Range;/
s/^use first::Row;/use first::Row; use first::Row;/
s/pub struct Row { pub code: u8/struct Row { pub code: u8/
s/pub struct Row { pub code: u32/pub struct Row { code: u32/
s/first::Row = first::Row/first::Row = second::Row/
s/^use second::Row;/use second::Row/
s/^use second::Row;/use second:::Row;/
s/^#spec consumer/#spec main/
s/^#file side/#file consumer/
s/^#file side/#file/
s/^#file consumer/#/
s/^#spec consumer/#proof consumer/
s/^#spec consumer/#spec/
REFUSE
echo 'Six clients and 17 refusal comparisons passed.'

compare "$here/workload.mkt" 0
"${CC:-cc}" -std=c11 -O0 -Werror=return-type "$tmp/variant.c" -o "$tmp/generate"
for fixture in d s; do
    printf %s "$fixture" | "$tmp/generate" > "$tmp/input"
    run "$tmp/input"
done
printf f | "$tmp/generate" > "$tmp/input"
compare "$tmp/input" 1
grep -q 'near: type Padding' "$tmp/variant.err"
echo 'Dense, sparse and overflowing type table comparisons passed.'

for suite in record-index module-graph indexed-section later-import; do
    sh "$host/$suite-test.sh" "$out/compiler" "$out/checked"
done
