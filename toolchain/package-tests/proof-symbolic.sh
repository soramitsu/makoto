# Models of functions whose inputs are not known: each exit of the definition
# is a case of the caller, under the guards of the caller. The evidence has a
# profile of its own, and only the goals that need it are changed.
. "$here/lib-model.sh"
one_module symbolic symbolic makoto-linear/4 << 'END'

fn inc(x: u32) -> u32 requires x < 1000 { x + 1 }
fn advance(x: &mut u32) -> u32 requires x < 1000 {
    if x == 0 { x = 17; return 9; }
    let before = x;
    x = inc(x);
    before
}
END
source=symbolic/src/window.mkt
cp $source plain
pin_model symbolic 'fn advance'
cat > callers << 'END'

fn wrapper(x: &mut u32) -> u32
    requires x < 1000
    ensures old(x) == 0 ==> result == 9 && x == 17
    ensures old(x) != 0 ==> result == old(x) && x == old(x) + 1
{
    advance(&mut x)
}
fn inspect(x: u32) requires x < 1000 {
    let mut v = x;
    let y = advance(&mut v);
    if x > 0 {
        assert y == x;
        assert v == x + 1;
    }
}
fn chain(x: u32) requires x > 0 && x < 999 {
    let mut v = x;
    advance(&mut v);
    let again = advance(&mut v);
    assert again == x + 1 && v == x + 2;
}
fn guarded(x: u32, active: bool) requires active ==> (x > 0 && x < 1000) {
    let mut v = x;
    if active { advance(&mut v); }
    assert (active ==> v == x + 1) && (!active ==> v == x);
}
END
cat callers >> $source
cp $source original
cat plain callers > $source
note 'Without the model'
coverage symbolic
cp rows before
must test "$(open_rows | wc -l)" -eq 7
note 'With the model'
cp original $source
coverage symbolic
cp rows first
must test -z "$(open_rows)"
kind=makoto-linear/4-symbolic-models/1
# Exactly the goals that were open have the profile and another digest.
cut -d' ' -f1-6 rows > now
cut -d' ' -f1-6 before | paste -d ' ' - now | KIND=$kind awk '
    $1 != $7 || ($3 == "open") != ($11 == ENVIRON["KIND"]) || ($3 == "open") != ($6 != $12) { exit 1 }' ||
    { echo "$0: another goal changed" >&2; exit 1; }
note 'exactly the goals that were open have the new profile'
one_open() { # TEXT NEW_TEXT ID
    note "$1 becomes $2"
    cp original $source
    once $source "$1" "$2"
    coverage symbolic
    must test "$(open_rows)" = "$3"
}
one_open 'result == 9' 'result == 8' 'window::wrapper#s1.postcondition.1'
one_open 'x == old(x) + 1' 'x == old(x)' 'window::wrapper#s1.postcondition.2'
one_open 'assert y == x;' 'assert y == v;' 'window::inspect#s5.assert.1'
one_open 'again == x + 1' 'again == x' 'window::chain#s4.assert.1'
one_open 'x < 999' 'x < 1000' 'window::chain#s2.precondition.1'
# The other arm can have the largest u32, for which inc would overflow.
one_open '!active ==> v == x' '!active ==> v < 4294967295' 'window::guarded#s3.assert.1'
one_open 'requires x < 1000
    ensures' 'requires x <= 1000
    ensures' 'window::wrapper#s0.precondition.1'

cp original $source
native_release symbolic symbolic
id='window::inspect#s6.assert.1'
evidence_has "$id" ".profile \"$kind\"" '.prepared true'
with_evidence 'not prepared' "$id" 'drop .prepared'
for profile in makoto-linear/4 makoto-linear/4-contract-models/1; do with_evidence "of $profile" "$id" "set .profile \"$profile\""; done
with_evidence 'the profile for a goal without a call' 'window::wrapper#s0.precondition.1' "ahead .profile \"prepared\":true
set .profile \"$kind\""
without_weights "$id"
once $source '{ x + 1 }' '{ x + 2 }'
coverage symbolic
verify_release
