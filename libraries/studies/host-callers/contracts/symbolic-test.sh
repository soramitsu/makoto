#!/bin/sh
# Test symbolic.mkt on small declarations and symbolic.sh with a stand-in for
# the prover, whose reports are changed one at a time.
#   symbolic-test.sh PROOFS
# PROOFS is the program of ../../proofs.sh. BIN names the toolchain directory,
# or SYMBOLIC the program of symbolic-build.sh.
set -eu
export LC_ALL=C
[ "$#" = 1 ] || { echo "usage: symbolic-test.sh PROOFS" >&2; exit 2; }
case $1 in /*) proofs=$1 ;; *) proofs=$PWD/$1 ;; esac
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-symbolic-test.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
symbolic=${SYMBOLIC:-$tmp/symbolic}
[ -n "${SYMBOLIC:-}" ] || sh "$here/symbolic-build.sh" "$symbolic"
count=0
fail() { echo "symbolic-test.sh: $1" >&2; exit 1; }
sum() { digest=$(shasum -a 256); echo "${digest%% *}"; }
one=sha256:$(printf '%064d' 0 | tr 0 1)
two=sha256:$(printf '%064d' 0 | tr 0 2)

# accepts DECLARATION < CALLER  The declaration of rate::price has this caller.
accepts() {
    count=$((count + 1))
    printf 'const A: u8 = 1;\n#[contract_model("%s")]\n%s\n' "$one" "$1" > "$tmp/rate.spec.mkt"
    printf 'rate::fee\t%s\nrate::price\t%s\nrate::price2\t%s\n' "$two" "$one" "$two" > "$tmp/models"
    "$symbolic" "$tmp/rate.spec.mkt" "$tmp/models" > "$tmp/callers" || fail "refused $1"
    cat > "$tmp/wanted"
    cmp "$tmp/wanted" "$tmp/callers" || fail "another caller for $1"
}
accepts 'pub fn price(a: &mut [u8], b: &mut [u8], src: &[u8], n: usize) -> bool
    requires n <= a.len() && n <= b.len() && n <= src.len()
    ensures result ==> n > 0;' <<'END'

fn symbolic_pair_price(a: &mut [u8], b: &mut [u8], src: &[u8], n: usize, other_a: &mut [u8], other_b: &mut [u8], other_n: usize)
    requires n <= a.len() && n <= b.len() && n <= src.len()
    requires other_n <= other_a.len() && other_n <= other_b.len() && other_n <= src.len()
    requires a == other_a && b == other_b && n == other_n
{
    let first_value = price(&mut a, &mut b, &src, n);
    let second_value = price(&mut other_a, &mut other_b, &src, other_n);
    assert first_value == second_value && a == other_a && b == other_b;
}
END
accepts 'fn price(a: &mut u8, b: &mut u8) {' <<'END'

fn symbolic_pair_price(a: &mut u8, b: &mut u8, other_a: &mut u8, other_b: &mut u8)
    requires a == other_a && b == other_b
{
    price(&mut a, &mut b);
    price(&mut other_a, &mut other_b);
    assert a == other_a && b == other_b;
}
END
accepts 'fn price(n: usize) -> Option<[u8; 16]> requires n < 2;' <<'END'

fn symbolic_pair_price(n: usize, other_n: usize)
    requires n < 2
    requires other_n < 2
    requires n == other_n
{
    let first_value = price(n);
    let second_value = price(other_n);
    assert first_value == second_value;
}
END
accepts 'pub fn price(
    key: &[u8; 16],
    rest: &[u8],
) -> [u8;32];' <<'END'

fn symbolic_pair_price(key: &[u8; 16], rest: &[u8])
{
    let first_value = price(&key, &rest);
    let second_value = price(&key, &rest);
    assert first_value == second_value;
}
END

# refuses TEXT SOURCE [MODELS]
refuses() {
    count=$((count + 1))
    printf '%s\n' "$2" > "$tmp/rate.mkt"
    printf "${3:-rate::price\t$one\n}" > "$tmp/models"
    status=0
    "$symbolic" "$tmp/rate.mkt" "$tmp/models" > "$tmp/callers" 2> "$tmp/errors" || status=$?
    [ "$status" = 1 ] && [ ! -s "$tmp/callers" ] && grep -qF "$1" "$tmp/errors" || { cat "$tmp/errors" >&2; fail "exit $status for $2"; }
}
model="#[contract_model(\"$one\")]"
refuses 'unknown model signature price' "$model
fn price<T>(x: T) -> T {"
refuses 'unknown model signature' "$model
const price: u8 = 1;"
refuses 'unknown model signature price' "$model
fn price(x: (u8, u8)) -> u8 {"
refuses 'unknown model signature price' "$model
fn price(x: u8"
refuses 'unsupported contract for price' "$model
fn price(x: u8) uses io {"
refuses 'unsupported contract for price' "$model
fn price(x: u8) -> (u8, u8) {"
refuses 'no observable outputs for price' "$model
fn price() {"
refuses 'no observable outputs for price' "$model
fn price(x: u8) {"
refuses 'unsupported parameter self' "$model
fn price(self) -> u8 {"
refuses 'an attribute without an end' "#[contract_model(\"$one\""
refuses 'unexpected model price' "$model
fn price(x: u8) -> u8 {" "rate::price\t$two\n"
refuses 'unexpected model price' "$model
fn price(x: u8) -> u8 {" "rate::fee\t$one\nrates::price\t$one\nrate::prices\t$one\n"
refuses 'unexpected model price' "$model
fn price(x: u8) -> u8 {" "rate::price\t$one\nrate::price\t$one\n"

# A copy of the scripts with an inventory of three models and one other goal
study=$tmp/study
mkdir -p "$study/host-callers/contracts" "$tmp/export/iroha_config/src"
cp "$here/../../prover.sh" "$study/"
cp "$here/symbolic.sh" "$study/host-callers/contracts/"
printf 'rate::fee\t%s\nrate::price\t%s\nrate::unit\t%s\n' "$one" "$two" "$one" > "$study/host-callers/contracts/models.tsv"
printf '[package]\nname = "iroha_config"\n' > "$tmp/export/iroha_config/Kamotsu.toml"
printf '#[contract_model("%s")]\npub fn price(x: u8) -> u8;\n' "$two" > "$tmp/export/iroha_config/src/rate.spec.mkt"
for item in fee unit; do printf '#[contract_model("%s")]\nfn %s(x: u8) -> u8 { x }\n' "$one" "$item"; done \
    > "$tmp/export/iroha_config/src/rate.mkt"
cp -R "$tmp/export" "$tmp/untouched"
# The stand-in answers `check` with the source tree and `proof-coverage` with
# the report, and keeps the module that it was given.
cat > "$tmp/prover" <<END
#!/bin/sh
case "\$*" in
    *check) echo '{"kind":"check","sources":"'"\$(cat "$tmp/tree")"'"}' ;;
    *proof-coverage*) cp src/rate.mkt "$tmp/given"; for file; do :; done; cp "$tmp/report" "\$file" ;;
    *) exit 1 ;;
esac
END
chmod +x "$tmp/prover"

# rows LINE...  Write a report. A line has the identity, the class, the profile
# and the reason between spaces, with - for none.
rows() {
    replayed=0
    total=0
    list=
    for line; do
        # shellcheck disable=SC2086
        set -- $line
        total=$((total + 1))
        if [ "$4" = - ]; then
            replayed=$((replayed + 1))
            rest='"replayed":true,"open_reason":null,"translation":"direct","evidence_profile":"'$3'"'
        else
            rest='"replayed":false,"open_reason":"'$4'","translation":null,"evidence_profile":null'
        fi
        list=$list${list:+,}'{"id":"'$1'","class":"'$2'","goal_digest":"sha256:'$(printf %s "$1" | sum)'",'$rest'}'
    done
    open=$((total - replayed))
    reasons=
    [ "$open" = 0 ] || reasons='"unknown":'$open
    echo '{"package":"iroha_config","profile":"makoto-linear/4","source_tree":"'"$one"'","obligations":['"$list"'],' \
        '"total":'$total',"replayed":'$replayed',"open":'$open',"definition_admission_error":null,' \
        '"unadmitted_definitions":[],"translation_counts":{"direct":'$replayed'},"open_reasons":{'"$reasons"'}}' > "$tmp/report"
}
inventory() {
    echo '{"iroha_config":{"strengthened":"'"$one"'","functions":'"${1:-3}"',"total":1,"ordered_ids_and_classes":"'"$(
        printf 'rate::original#s2.assert.1\tassert\n' | sum)"'","symbolic_assertions_sha256":"'"$(
        printf 'rate::symbolic_pair_fee#s2.assert.1\nrate::symbolic_pair_price#s2.assert.1\n' | sum)"'"}}' \
        > "$study/host-callers/contracts/inventory.json"
}
base=makoto-linear/4
symbols=$base-symbolic-models/1
original="rate::original#s2.assert.1 assert $base -"
price="rate::symbolic_pair_price#s2.assert.1 assert $symbols -"
fee="rate::symbolic_pair_fee#s2.assert.1 assert $symbols -"
unit="rate::symbolic_pair_unit#s2.assert.1 assert $base -"
guard="rate::symbolic_pair_unit#s1.precondition.1 precondition $base -"
run() {
    count=$((count + 1))
    status=0
    SYMBOLIC=$symbolic sh "$study/host-callers/contracts/symbolic.sh" "$tmp/prover" "$proofs" "$tmp/export" iroha_config "$@" \
        > "$tmp/output" 2> "$tmp/errors" || status=$?
}
stops() {
    text=$1
    shift
    run "$@"
    [ "$status" = 1 ] && grep -qF "$text" "$tmp/errors" || { cat "$tmp/output" "$tmp/errors" >&2; fail "exit $status in place of: $text"; }
}
inventory
echo "$one" > "$tmp/tree"
rows "$original" "$price" "$guard" "$fee" "$unit"
run --report "$tmp/kept"
echo 'iroha_config replayed 4 extra obligations across 3 callers, 2 assertions used the symbolic selector' > "$tmp/wanted"
[ "$status" = 0 ] && cmp -s "$tmp/wanted" "$tmp/output" || { cat "$tmp/output" "$tmp/errors" >&2; fail "exit $status for the good report"; }
cmp "$tmp/report" "$tmp/kept" || fail "kept another report"
diff -r "$tmp/untouched" "$tmp/export" || fail "changed the export"
[ "$(grep '^fn symbolic' "$tmp/given" | cut -d '(' -f 1)" = "$(printf 'fn symbolic_pair_fee\nfn symbolic_pair_unit\nfn symbolic_pair_price')" ] ||
    fail "gave the prover other callers"

rows "rate::other#s2.assert.1 assert $base -" "$price" "$fee" "$unit"
stops 'changed the original goals'
rows "rate::original#s2.assert.1 bounds $base -" "$price" "$fee" "$unit"
stops 'changed the original goals'
rows "$price" "$fee" "$unit"
stops 'changed the original goals'
rows "$original" "$price" "$fee" "rate::symbolic_pair_price#s3.assert.1 assert $base -"
stops 'needs one assertion for every model'
rows "$original" "$price" "$fee" "$unit" "rate::symbolic_pair_unit#s3.assert.1 assert $base -"
stops 'needs one assertion for every model'
rows "$original" "$price" "$fee"
stops 'needs one assertion for every model'
# The same number of symbolic proofs, but for other callers
rows "$original" "$price" "rate::symbolic_pair_fee#s2.assert.1 assert $base -" "rate::symbolic_pair_unit#s2.assert.1 assert $symbols -"
stops 'has other symbolic assertions'
rows "$original" "rate::symbolic_pair_price#s2.assert.1 assert $base -" "rate::symbolic_pair_fee#s2.assert.1 assert $base -" "$unit"
stops 'has other symbolic assertions'
for profile in contract-models finite-contracts; do
    rows "$original" "$price" "$fee" "rate::symbolic_pair_unit#s2.assert.1 assert $base-$profile/1 -"
    stops 'has a caller with another kind of proof'
done
rows "$original" "$price" "$fee" "rate::symbolic_pair_unit#s2.assert.1 assert $base unknown"
stops 'open goal rate::symbolic_pair_unit#s2.assert.1'
rows "$original" "$price" "$fee" "$unit"
sed 's/"direct":4/"direct":1/' "$tmp/report" > "$tmp/changed"
mv "$tmp/changed" "$tmp/report"
run
[ "$status" = 1 ] || fail "accepted wrong translation counts"
rows "$original" "$price" "$fee" "$unit"
inventory 4
stops 'has other model declarations'
inventory
echo "$two" > "$tmp/tree"
stops 'is not the pinned export with contract models'
echo "$one" > "$tmp/tree"
sed "s/$two/$one/" "$tmp/untouched/iroha_config/src/rate.spec.mkt" > "$tmp/export/iroha_config/src/rate.spec.mkt"
run
[ "$status" = 1 ] && grep -qF 'unexpected model price' "$tmp/errors" || fail "accepted another digest"
cp "$tmp/untouched/iroha_config/src/rate.spec.mkt" "$tmp/export/iroha_config/src/rate.spec.mkt"
mkdir "$tmp/taken"
stops 'needs a new directory for the release' --release "$tmp/taken"
run --release
[ "$status" = 2 ] || fail "accepted an option without its value"
echo "$count symbolic caller cases passed"
