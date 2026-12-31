# Two parts of a slice that touch, lent to one call: the caller knows both
# parts afterwards from the join of them. Evidence of this kind has a profile
# of its own. It is not used when the parts leave a gap or miss an end.
. "$here/lib-proof.sh"
halves() { # DIRECTORY
    rm -rf "$1"
    one_module "$1" halves makoto-linear/4 << 'END'

fn keep(l: &mut [u8], r: &mut [u8])
    ensures l@ == old(l)@ && r@ == old(r)@
{}
fn check_halves(v: &mut [u8], m: usize)
    requires m <= v.len()
    ensures v@.subrange(0, m) == old(v)@.subrange(0, m)
    ensures v@.subrange(m, v.len()) == old(v)@.subrange(m, old(v).len())
{
    keep(&mut v[0..m], &mut v[m..v.len()]);
}
END
}
kind=makoto-linear/4-contiguous/1
halves halves
coverage halves
selected=$(awk -v kind=$kind '$5 == kind { print $1 }' rows)
must test "$(echo "$selected" | grep -c .)" = 2
native_release halves halves
for id in $selected; do
    evidence_has "$id" ".profile \"$kind\"" '.prepared true'
    with_evidence 'not prepared' "$id" 'drop .prepared'
    with_evidence 'a later version' "$id" 'set .profile "makoto-linear/4-contiguous/2"'
    without_weights "$id"
done
note 'The left part is not the right part'
once halves/src/window.mkt '== old(v)@.subrange(0, m)' '== old(v)@.subrange(m, old(v).len())'
json --package halves check
brief
json --package halves build --release --unreviewed
brief
for lent in 'v[0..m], &mut v[m+1..v.len()]' 'v[1..m], &mut v[m..v.len()]' 'v[0..m], &mut v[m..v.len()-1]'; do
    note "$lent"
    halves apart
    once apart/src/window.mkt 'm <= v.len()' '1 <= m && m < v.len()'
    once apart/src/window.mkt 'v[0..m], &mut v[m..v.len()]' "$lent"
    coverage apart
    must test -s rows
    if grep -qF " $kind " rows; then echo "$0: the parts were joined" >&2; exit 1; fi
done
