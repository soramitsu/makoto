# A model of a function with a helper and a mutable parameter: a caller with
# any inputs is proved from it. A change anywhere in the definition, also in
# a branch that no caller reaches, is refused, and so is evidence of another
# kind.
. "$here/lib-model.sh"
reference='
fn choose(x: u8) -> u8 { if x == 254 { return 1; } x }
fn apply(x: &mut u8) -> u8 {
    let v = choose(x);
    x = v;
    9
}
'
printf '%s' "$reference" | one_module models models makoto-linear/4
source=models/src/window.mkt
pin_model models 'fn apply'
cp $source declared
cat >> $source << 'END'

#[test]
fn sample() {
    let mut x: u8 = 42;
    let y = apply(&mut x);
    assert x == 42 && y == 9;
}
END
cp $source original
coverage models
must test -z "$(open_rows)"
id=$(awk '$2 == "assert" && $5 == "makoto-linear/4-contract-models/1" { print $1; exit }' rows)
must test -n "$id"
edited() { # FILE TEXT NEW_TEXT [TEXT NEW_TEXT]
    note "$2 becomes ${3:-nothing}"
    cp "$1" $source
    once $source "$2" "$3"
    [ $# -lt 5 ] || once $source "$4" "$5"
    coverage models
}
edited original '= 42;' '= 254;' 'x == 42' 'x == 1'
must test -z "$(open_rows)"
open() { edited original "$@"; must test -n "$(open_rows)"; }
open 'x == 42' 'x == 1'
open 'y == 9' 'y == 8'
open "#[contract_model(\"sha256:$pin\")]
" ''
open '-> u8 {
    let v' '-> u8 requires x != 42 {
    let v'
edited original 'return 1;' 'return 2;'
edited declared 'x = v;' 'x = 3;'
edited declared "$pin" $zero

cp original $source
native_release models models
json --package models verify --unreviewed "$certificate" "$artifact"
grep -c '1 pure contract model' "$log/$step.out" | record 'lines that name 1 pure contract model'
brief
for profile in makoto-linear/4 makoto-linear/4-finite-contracts/1; do with_evidence "of $profile" "$id" "set .profile \"$profile\""; done
with_evidence 'not prepared' "$id" 'drop .prepared'
with_evidence 'without weights' "$id" 'set .weights []'
once $source 'return 1;' 'return 2;'
verify_release
