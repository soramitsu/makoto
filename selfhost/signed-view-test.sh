#!/bin/sh
# A read-only signed slice preserves both endpoints, signed literals,
# nominal element types and the bounds check at each access.
set -eu
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-signed-view.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
ulimit -c 0
test "$#" -gt 0
cat > "$tmp/values" <<'MKT'
fn get(values: &[i64], index: usize) -> i64
    requires index < values.len()
    ensures result == values[index]
{
    let value = values[index];
    value
}
fn forward(values: &[i64]) -> i64 {
    get(&values, 0)
}
fn main() -> u8 {
    let data: [i64;4] = [i64::MIN,-7,0,i64::MAX];
    if get(&data,0) != i64::MIN { return 1; }
    if get(&data,3) != i64::MAX { return 2; }
    if forward(&data[1..3]) != -7 { return 3; }
    if get(&data[1..4],1) != 0 { return 4; }
    0
}
MKT
cat > "$tmp/tags" <<'MKT'
mod checks;
fn main() {}
#file checks
pub fn begins(upper: usize, values: &[i64]) -> Option<bool> {
    if values.len() == 0 || upper == 0 { return None; }
    Some(values[0] < 0)
}
#spec checks
pub fn begins(upper: usize, values: &[i64]) -> Option<bool>
    ensures values.len() == 0 || upper == 0 ==> result == None
    ensures values.len() != 0 && upper != 0 ==> result == Some(values[0] < 0);
example begins(1,[i64::MIN,0]) admits Some(true);
example begins(1,[-1]) forbids Some(false);
example begins(1,[i64::MAX]) admits Some(false);
example begins(0,[1]) admits None;
example begins(1,[]) admits None;
MKT
build() {
    "$tool" < "$1" > "$tmp/code.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types "$2" "$tmp/code.c" -o "$tmp/run"
}
reject() {
    sed "$2" "$tmp/$1" > "$tmp/bad"
    if cmp -s "$tmp/$1" "$tmp/bad" || "$tool" < "$tmp/bad" > "$tmp/rejected.c" 2> "$tmp/err";then
        echo "Invalid signed slice accepted for $2" >&2
        exit 1
    fi
}
trap_edit() {
    sed "$2" "$tmp/$1" > "$tmp/bad"
    build "$tmp/bad" "$3"
    code=0
    "$tmp/run" > "$tmp/out" 2>&1 || code=$?
    test "$code" = 101 || { echo "Missing failure for $2" >&2;exit 1; }
}
for tool do
    build "$tmp/values" -UMAKOTO_TEST
    "$tmp/run"
    reject values 's/get(\&data,0)/get(\&mut data,0)/'
    reject values 's/let value =/values[0] = 1;let value =/'
    reject values 's/values: \&\[i64\]/values: \&mut [i64]/'
    reject values 's/let value =/let value: u64 =/'
    reject values 's/let data: \[i64;4\] = .*;/let data: [u64;4] = [0;4];/'
    reject values 's/let value =/let saved: \&[i64] = \&values;let value =/'
    reject values 's/fn main()/fn escape(v: \&[i64]) -> \&[i64] { \&v } fn main()/'
    trap_edit values 's/get(\&data,3)/get(\&data,4)/' -UMAKOTO_TEST
    trap_edit values 's/1\.\.3/2..1/' -UMAKOTO_TEST
    trap_edit values 's/1\.\.4/1..5/' -UMAKOTO_TEST
done
build "$tmp/tags" -DMAKOTO_TEST
"$tmp/run"
reject tags 's/\[-1\]/[-9223372036854775809]/'
trap_edit tags 's/forbids Some(false)/admits Some(false)/' -DMAKOTO_TEST
echo 'Checked signed 64-bit slice views and proposals with eight refusals and four traps.'
