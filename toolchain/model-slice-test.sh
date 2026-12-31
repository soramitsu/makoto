#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-model-slice.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Model comparison failed (%s)\n' "$1" >&2; exit 1; }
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
mod scan;
fn main() {}
#file scan
pub fn equal(data: &[u8]) -> bool { data.len() == 3 }
pub fn admits_row(value: Option<[u8; 3]>) -> bool { true }
#spec scan
spec fn reference() -> [u8; 3] { [10u8, 20, 30] }
spec fn marked(row: [u8; 3]) -> bool { row[2] == 30 }
pub fn equal(data: &[u8]) -> bool
    ensures result == (reference() == data)
    ensures !result == (data != reference());
example equal([10u8, 20, 30]) == true;
example equal([10u8, 20]) == false;
example equal([10u8, 20, 31]) == false;
pub fn admits_row(value: Option<[u8; 3]>) -> bool
    ensures result ==> (match value {
        Some(row) => marked(row),
        None => true,
    });
example admits_row(Some([10u8, 20, 30])) == true;
example admits_row(None) == true;
example admits_row(Some([1u8, 2, 3])) != true;
MKT
build "$seed" "$work/main.mkt"
"$work/test"
tool=$checked
build "$tool" "$work/main.mkt"
[ "$(grep -c '^m_bool admitted=1;' "$work/test.c")" -eq 6 ] || fail 'proposal count'
"$work/test"
trap_bad 's/30]) == true/30]) == false/'
trap_bad 's/20]) == false/20]) == true/'
trap_bad 's/31]) == false/31]) == true/'
trap_bad 's/3])) != true/3])) == true/'
trap_bad 's/None => true/None => false/'
for change in 's/reference() == data/reference() <= data/' \
    's/reference() == data/reference() == other/' \
    's/reference() == data/reference(1) == data/' \
    's/marked(row: \[u8; 3\])/marked(row: [u8; 4])/' \
    's/marked(row: \[u8; 3\])/marked(row: [u32; 3])/' \
    's/Some(row) => marked(row)/Some(row) => marked(other)/' \
    's/None => true/None => marked(row)/' \
    's/Some(row) => marked(row)/Some(value) => marked(value)/' \
    's/None => true/Some(other) => true/' \
    's/Some(row) => marked(row)/Some(row) => marked(row[0])/'
do
    mutate "$change"
    rc=0
    "$tool" < "$work/bad.mkt" > "$work/test.c" 2> "$work/error" || rc=$?
    [ "$rc" -eq 1 ] || fail "$change"
done
echo "Model comparisons and matched inputs passed six proposals, five traps and ten refusals in checked mode."
