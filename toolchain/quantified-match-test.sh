#!/bin/sh
# Keep quantifier indices and option payloads in their own scopes.
set -eu
regular=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-quantified.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "Quantified match failed ($1)" >&2; exit 1; }
cat > "$work/input" <<'MKT'
mod mark;
fn main() {
    let mut data = [0u8; 3];
    let miss = mark::write(&mut data, false);
    assert miss == None && data[0] == 0;
    let hit = mark::write(&mut data, true);
    assert hit == Some(1usize) && data[0] == 7;
}
#file mark
pub fn write(out: &mut [u8], enabled: bool) -> Option<usize> {
    if !enabled || out.len() == 0 { return None; }
    out[0] = 7;
    Some(1usize,)
}
#spec mark
pub fn write(out: &mut [u8], enabled: bool) -> Option<usize>
    ensures forall |i in 0..out.len()| (match result { Some(n) => i < n, None => false }) ==> out[i] == 7
    ensures forall |i in 0..out.len()| (match result { None => true, Some(n) => i >= n }) ==> out[i] == old(out)[i];
example write([0, 1] => [7, 1], true) == Some(1);
example write([0, 1] => [7, 9], true) != Some(1);
example write([0, 1] => [0, 1], false) == None;
example write([0, 1] => [0, 4], false) != None;
MKT
run() {
    "${CC:-cc}" -std=c11 -Werror=return-type "$work/client.c" -o "$work/client" "$@" || fail link
    "$work/client"
}
for tool in "$regular" "$checked"; do
    "$tool" < "$work/input" > "$work/client.c" || fail compile
    run
done
[ "$(grep -c '^m_bool admitted=1;' "$work/client.c")" = 4 ] || fail proposals
run -DMAKOTO_TEST
for edit in 's/Some(n) => i < n/Some(i) => i < i/' \
            's/None => false/None => i < n/' \
            's/out\[i\] == 7/out[i] == n/' \
            's/Some(n) => i < n/Some(n) => j < n/' \
            's/Some(n) => i >= n/Some(n) => i >= unknown/'; do
    sed "$edit" "$work/input" > "$work/changed"
    if "$checked" < "$work/changed" > "$work/client.c" 2> "$work/log"; then fail "$edit"; fi
    grep -q 'unsupported or invalid' "$work/log" || fail diagnostic
done
for edit in 's/out\[0\] = 7;/out[0] = 8;/' \
            's/out\[0\] = 7;/out[0] = 7; out[2] = 1;/' \
            's/if !enabled/if !enabled { out[1] = 2; return None; } if !enabled/'; do
    sed "$edit" "$work/input" > "$work/changed"
    sed '/^    assert /d' "$work/changed" > "$work/contract-only"
    "$checked" < "$work/contract-only" > "$work/client.c" || fail "$edit"
    rc=0
    run 2> "$work/log" || rc=$?
    [ "$rc" = 101 ] || fail "expected trap $edit"
done
echo "Quantified option matches passed four examples, five scope refusals and three runtime traps."
