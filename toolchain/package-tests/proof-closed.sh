# Tests without inputs are evaluated for their goals when the manifest asks
# for makoto-linear/5. The evidence has the number of visits and steps, which
# the verifier counts again, and the goal has the body of what is called in it.
. "$here/lib-proof.sh"
one_module finite finite makoto-linear/4 << 'END'

fn sample() -> u8 { 7 }
fn flag() -> bool { false }
#[test]
fn check_sample() {
    let x = sample();
    assert x == 7;
    let b = flag();
    if b { assert false; }
    assert true;
}
END
source=finite/src/window.mkt
coverage finite
cp rows modular
must test "$(open_rows | wc -l)" -eq 2
once finite/Kamotsu.toml makoto-linear/4 makoto-linear/5
coverage finite
cp rows exact
# The same goals, whose digest is another one and names the modular goal.
cut -d' ' -f1 modular > names
cut -d' ' -f1 exact | must cmp - names
awk '{ print $1, $6 }' modular > before
awk '{ print $1, $7 }' exact | must cmp - before
if awk '{ print $1, $6 }' exact | grep -qxFf - before; then echo "$0: a goal has the digest of the modular one" >&2; exit 1; fi
must test "$(awk '$4 == "closed_test" { print $8 }' exact | tr '\n' ' ')" = '1 0 '
note 'visits 1 and 0'
json --package finite check
brief
native_release finite finite
json --package finite verify --unreviewed "$certificate" "$artifact"
grep -c 'Ukehi rules 3' "$log/$step.out" | record 'lines that name rules 3'
brief
note 'The lock of this checkout has no part in the verification'
cp finite/Kamotsu.lock lock
every finite/Kamotsu.lock makoto-linear/5 makoto-linear/4
coverage finite
verify_release
cp lock finite/Kamotsu.lock
id=$(sed -n '1s/ .*//p' exact)
for field in visits steps; do with_evidence "$field of 0" "$id" "set .test_reduction.$field 0"; done
evidence_has "$id" '.translation "closed_test"'
if grep -q '^\.weights' "$log/evidence"; then edit=set at=.weights text='[[1]]'; else edit=put at=. text='"weights":[[1]]'; fi
with_evidence 'with weights' "$id" "$edit $at $text"
with_evidence 'of the other profile' "$id" 'set .profile "makoto-linear/4"'
note 'Another body'
once $source 'u8 { 7 }' 'u8 { 6 }'
coverage finite
must test "$(sed -n 1p rows | cut -d' ' -f7)" = "$(sed -n 1p exact | cut -d' ' -f7)"
must test "$(sed -n 1p rows | cut -d' ' -f6)" != "$(sed -n 1p exact | cut -d' ' -f6)"
json --package finite check
brief
json --package finite build --release --unreviewed
brief
verify_release
