#!/bin/sh
# A fresh scalar record may move into a fallible procedure's final
# argument. Neither the first nor the second failure may be ignored.
set -eu
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-unit-record.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
test "$#" -gt 0
cat > "$tmp/source" <<'MKT'
struct Record { digit: u8, next: usize }
fn read(data: &[u8], pos: usize) -> Option<Record> {
    if pos >= data.len() || data[pos] == 0 { return None; }
    Some(Record { digit:data[pos], next:pos+1 })
}
fn emit(dest: &mut [u8], row: Record) -> Option<()> {
    if row.next > dest.len() || row.digit == 9 { return None; }
    dest[row.next-1] = row.digit;
    Some(())
}
fn write(dest: &mut [u8], input: &[u8]) -> Option<usize> {
    let mut pos = 0usize;
    while pos < input.len()
        decreases input.len()-pos
    {
        let record = read(&input,pos)?;
        let next = record.next;
        emit(&mut dest,record)?;
        pos = next;
    }
    Some(pos)
}
fn main() -> u8 {
    let mut out: [u8;2] = [0;2];
    let good: [u8;2] = [4,5];
    let bad: [u8;2] = [6,0];
    let stop: [u8;2] = [7,9];
    if write(&mut out,&good) != Some(2) || out[0] != 4 || out[1] != 5 { return 1; }
    if write(&mut out,&bad) != None || out[0] != 6 || out[1] != 5 { return 2; }
    if write(&mut out,&stop) != None || out[0] != 7 || out[1] != 5 { return 3; }
    0
}
MKT
build() {
    "$tool" < "$1" > "$tmp/code.c"
    set -- -std=c11 -Werror=return-type -Werror=incompatible-pointer-types
    if test "${SANITIZE:-0}" = 1; then set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all; fi
    "${CC:-cc}" "$@" "$tmp/code.c" -o "$tmp/run"
}
mutate() {
    sed "$1" "$tmp/source" > "$tmp/bad"
    if cmp -s "$tmp/source" "$tmp/bad"; then echo "Missing control for $1" >&2; exit 1; fi
}
reject() {
    mutate "$1"
    code=0
    "$tool" < "$tmp/bad" > "$tmp/invalid.c" 2> "$tmp/err" || code=$?
    test "$code" = 1 && grep -q 'unsupported or invalid' "$tmp/err" || {
        echo "Expected rejection for $1" >&2; exit 1;
    }
}
for tool do
    build "$tmp/source"
    "$tmp/run"
    reject 's/pos = next;/pos = record.next;/'
    reject 's/let next =/let alias = record;let next =/'
    reject 's/emit(\&mut dest,record)?;/& &/'
    reject 's/emit(\&mut dest,record)?;/emit(\&mut dest,\&record)?;/'
    reject 's/emit(\&mut dest,record)?;/emit(\&mut dest[0..record.next],record)?;/'
    reject 's/read(\&input,pos)?/read(\&input,pos)/'
    reject 's/emit(\&mut dest,record)?;/emit(\&mut dest,record)??;/'
    reject 's/let mut pos =/let record = read(\&input,0)?;let mut pos =/;/let record = read(\&input,pos)?;/d'
done
echo 'Fallible procedures consumed scalar records once and rejected eight invalid transfers.'
