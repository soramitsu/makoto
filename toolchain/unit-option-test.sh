#!/bin/sh
# A unit Option only carries a presence tag. A failed propagation must
# skip subsequent mutations, and a discarded unit call must still run.
set -eu
seed=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-unit-option.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
ulimit -c 0
cat > "$tmp/unit" <<'MKT'
fn hit(out: &mut [u8], ok: bool) -> Option<()>
    requires out.len() > 0
    ensures match result { Some(_) => ok, None => !ok }
{
    out[0] = out[0] + 1;
    if !ok { return None; }
    Some(())
}
fn mark(out: &mut [u8]) {
    out[0] = out[0] + 1;
}
fn run(out: &mut [u8], ok: bool) -> Option<u8> {
    hit(&mut out,ok)?;
    let _ = mark(&mut out);
    Some(7)
}
fn main() -> u8 {
    let mut buf: [u8;1] = [0;1];
    if run(&mut buf,true) != Some(7) { return 1; }
    if buf[0] != 2 { return 2; }
    if run(&mut buf,false) != None { return 3; }
    if buf[0] != 3 { return 4; }
    let outcome: Option<()> = hit(&mut buf, true);
    if outcome != Some(()) || buf[0] != 4 { return 5; }
    let another = Some(());
    if another == None { return 6; }
    match outcome { Some(_) => { return 0; } None => { return 7; } }
}
MKT
cat > "$tmp/compare" <<'MKT'
fn ready(x: bool) -> Option<()> {
    if x { return Some(()); }
    None
}
fn checked(x: Option<()>) -> bool { x == Some(()) }
fn main() -> u8 {
    if !checked(ready(true)) { return 1; }
    if checked(ready(false)) { return 2; }
    0
}
MKT
cat > "$tmp/relay" <<'MKT'
fn ready(x: bool) -> Option<()> {
    if x { return Some(()); }
    None
}
fn relay(x: bool) -> Option<()> {
    ready(x)?;
    Some(())
}
fn main() -> u8 {
    let value = relay(true);
    match value { Some(_) => { return 0; } None => { return 1; } }
}
MKT
build() {
    "$tool" < "$1" > "$tmp/code.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types "$tmp/code.c" -o "$tmp/run"
}
reject() {
    sed "$1" "$tmp/unit" > "$tmp/bad"
    if cmp -s "$tmp/unit" "$tmp/bad" || "$tool" < "$tmp/bad" > "$tmp/code.c" 2> "$tmp/err"; then
        echo "Invalid Option<()> accepted by $tool for $1" >&2
        exit 1
    fi
}
for tool in "$seed" "$checked"; do
    for name in unit compare relay; do
        build "$tmp/$name"
        "$tmp/run"
    done
    reject 's/Some(())/Some(true)/'
    reject 's/Some(())/Some(0)/'
    reject 's/Some(())/Some()/'
    reject 's/Some(())/Some((), 0)/'
    reject 's/Option<()>/Option<(u8)>/'
    reject 's/Option<u8>/Result<u8,i64>/'
    reject 's/let another = Some(());/let another: Option<u8> = Some(());/'
    reject 's/let _ = mark(\&mut out);/let _ = mark(\&out);/'
    reject 's/^    hit(\&mut out,ok)?;/    let x: u8 = hit(\&mut out,ok)?;/'
done
for edit in 's/Some(_) => ok/Some(_) => !ok/' 's/None => !ok/None => ok/'; do
    sed "$edit" "$tmp/unit" > "$tmp/bad"
    build "$tmp/bad"
    code=0
    "$tmp/run" > "$tmp/out" 2>&1 || code=$?
    test "$code" = 101 || { echo "Missed Option<()> contract trap for $edit" >&2;exit 1; }
done
echo 'Unit Options passed propagation, mutation, matching and comparison with nine refusals and two checked traps.'
