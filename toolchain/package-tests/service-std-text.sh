# Owned strings: the coverage of the package, and each copy that a proof
# depends on. Then the carry of U256 in a program without capabilities.
. "$here/lib.sh"
export KAMOTSU_EVIDENCE_CACHE="$work/evidence"
start() { rm -rf text; copy "$root/std/text" text; chmod -R u+w text; pkg=text; }
start
json --package text proof-coverage --report "$work/text.json"
brief
flat text.json > flat
grep '^\.unadmitted_definitions' flat | record 'definitions without a proof of admission'
note "$(grep -c '^\.obligations\[[0-9]*\]\.id ' flat) goals, $(grep -c '^\.obligations\[[0-9]*\]\.replayed true$' flat) replayed, $(grep -c '^\.obligations\[[0-9]*\]\.class "example"$' flat) of examples"

note 'An append needs every byte'
start
changing=src/string.proof.mkt
change ' && s[i + 3] == t[j + 3]' ''
item text string::width_4
start
changing=src/string.mkt
change 'vec_extend_from_slice(&mut self.storage, &text);' ''
item text string::string::String::try_push_str
note 'A copy that is left out'
for method in try_clone try_from; do
    start
    item text "string::string::String::$method"
    case $method in
        try_clone) change 'vec_extend_from_slice(&mut copy, &self.storage);' '' ;;
        try_from) change 'vec_extend_from_slice(&mut v, &text);' '' ;;
    esac
    item text "string::string::String::$method"
done

note 'A carry of U256 is no overflow'
copy "$root/examples/0.2/settlement" carry
chmod -R u+w carry
file carry/src/main.mkt 'use std::uint::U256;
use std::uint::checked_add;
use std::uint::from_u128;

fn main() {
    let one = from_u128(1);
    let max = U256 { hi: u128::MAX, lo: u128::MAX };
    let overflow = checked_add(max, one);
    assert overflow == None;
    match checked_add(from_u128(u128::MAX), one) {
        Some(n) => {
            assert n.hi == 1;
            assert n.lo == 0;
        }
        None => { assert false; }
    }
}'
json --package carry run
pkg=carry changing=
change 'overflow == None' 'overflow != None'
open_goals carry
