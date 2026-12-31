# Changes to the packages of examples/0.2 but the store, each refused at the
# stated place (kotowari/09 section 4).
. "$here/lib-package.sh"
mutant() { # NAME FILE TEXT NEW_TEXT
    note "$1: $2"
    example "$1"
    changing=$2
    change "$3" "$4"
}
mutant amount src/amount.mkt '    let start: usize = 0;
' '    let start: usize = if s[0] == 43 { 1 } else { 0 };
'
open_goals amount
note 'The tag and the value of a result'
for wrong in 'Ok(m) => m == 1251, Err(_) => false' 'Ok(_) => false, Err(_) => true'; do
    mutant amount src/main.mkt 'Ok(m) => m == 1250, Err(_) => false' "$wrong"
    item amount main::parses_and_formats_canonically
    cite amount
done

left='    merge_halves(&mut a[0..m], &mut a[m..a.len()]);
'
overlap='    merge_halves(&mut a[0..m + 1], &mut a[m..a.len()]);
'
mutant split src/split.mkt "$left" "$overlap"
open_goals split
note 'Only the call with the overlap leaves its halves open'
for call in "$left" "$overlap"; do
    example split
    printf '\nfn probe(a: &mut [u32], m: usize)\n    requires m < a.len()\n    requires forall |i in 0..m| a[i] <= a[i + 1]\n    requires forall |i in 0..a.len() - m - 1| a[m + i] <= a[m + i + 1]\n{\n%s}\n' "$call" >> split/src/split.mkt
    json --package split prove --item split::probe
    brief every
done

mutant sorted src/key.mkt '    lemma le_trans(a: Key, b: Key, c: Key)
        requires Key::le(a, b) && Key::le(b, c)
        ensures Key::le(a, c)
    {}

' ''
refused sorted

mutant router src/router.mkt '        ensures 100 <= result.status && result.status < 600 && result.body.len() <= 64
' '        ensures (100 <= result.status && result.status < 600 && result.body.len() <= 64) || result.status == 0
'
open_goals router

mutant fees src/fees.mkt '    (s.overage as u128) * (diff as u128)
' '    (s.overage * diff) as u128
'
open_goals fees
mutant fees src/main.mkt 'collected1 + collected2 == 3' 'collected1 + collected2 == collected'
open_goals fees
