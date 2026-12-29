#!/bin/sh
# Replay both row formats, theorem generation and mutation selection.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/dispatch_tables
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi

expect() {
    hash=$1
    shift
    "$bin" "$@" >out
    if command -v sha256sum >/dev/null; then actual=$(sha256sum out | cut -c1-64)
    else actual=$(shasum -a 256 out | cut -c1-64)
    fi
    test "$actual" = "$hash"
}

reject() {
    if "$bin" "$@" >out 2>err; then exit 1; fi
    test ! -s out
    test "$(cat err)" = 'invalid Arm dispatch table or proof input'
}

cd "$dir"
for name in source.json generated.json tables.json functions.lean symbols.json; do
    gzip -dc "$here/fixtures/$name.gz" >"$name"
done
expect 588e3e2e0a37aeab2fbf3c7e84466103ea90aa22b138a8468a4c750fd78eac57 classify tables.json
expect 04ec663706ee0403137283ac7c4791d319ae4c2f46a78015ea53ab8b73c07b5d classification tables.json
expect 3bf0b089fbb67357fd140daaddef3c9e6ab61bffa1c31237db7be7c150f1a408 handlers tables.json functions.lean symbols.json
expect 6f7a3bb398188563a7d5ee93be3e2bdfb94ec5b00f3409e84a1a881e5bfd141c compare source.json generated.json
expect 23a33c6ece0eca918e1742bfac8535a0e5564bac0e85c74c9a44641d4e5d5be9 modules source.json generated.json
expect 3bf0b089fbb67357fd140daaddef3c9e6ab61bffa1c31237db7be7c150f1a408 bridge tables.json functions.lean symbols.json

# Last-import-first traversal ignores missing modules outside the selected
# closure. A shared dependency is returned only once.
printf '%s' '{"A":"import B\nimport C","B":"import D","C":"import D","D":"import Std","X":"import Missing"}' >deps
test "$("$bin" closure A deps)" = '["A","C","D","B"]'
reject closure X deps
reject closure Missing deps
printf '%s' '{"SailFields":"same","Body":"x"}' >prior
printf '%s' '{"SailFields":"same","Dispatch":"y"}' >support
test "$("$bin" shared prior support)" = ok
reject shared prior prior
sed 's/same/different/' support >wrong
reject shared prior wrong

# The retail bridge has seven conclusions with a stronger dependency
# restriction on inventory. Test both fresh and trusted-parent counts.
printf '%s' '{"Parent":"s","DispatchHandlers":"h","DispatchRetail":"r"}' >files
printf '%s' '{"DispatchHandlers":"","DispatchRetail":"' >logs
for name in inventory link requests effects trajectory everyStep retail; do
    axioms='propext, Classical.choice, Quot.sound'
    if [ "$name" = inventory ]; then axioms=propext; fi
    printf "'NiuePay.FullRetail.%s' depends on axioms: [%s]\\\\n" "$name" "$axioms" >>logs
done
printf '%s' '"}' >>logs
printf '0' >count
"$bin" retail files logs count >out
grep -q '"trusted":0' out
printf '1' >count
"$bin" retail files logs count >out
grep -q '"trusted":1' out
for text in true false -1 1.0 2; do
    printf '%s' "$text" >bad
    reject retail files logs bad
done
for edit in 's/Quot.sound/sorryAx/' 's/requests/effects/' 's/inventory/link/' 's/propext]/Classical.choice]/'; do
    sed "$edit" logs >wrong
    reject retail files wrong count
done
expect 06d6e4660ee93c95cbec7eeff6e4536cf58577a1a05b5a1ce7c3ec531466a17d controls

printf '%s' '[[[60,3,5],[0,0,7]],[],[[59,4]]]' >fields
"$bin" convert fields >normalized
test "$(cat normalized)" = '[[[3,4,5],[0,0,7]],[],[[4,5]]]'
printf '%s' '[[[65,3,5]]]' >fields
reject convert fields
sed 's/"invalid":\[\[10,0\]\]/"invalid":[]/' tables.json >wrong
reject classify wrong
reject classification wrong
sed 's/generated1 xs/generated2 xs/' functions.lean >wrong
reject handlers tables.json wrong symbols.json
sed 's/zdecode_branch_7"/zdecode_branch_6"/' symbols.json >wrong
reject handlers tables.json functions.lean wrong
for change in 's/\[59,0\]/[59,1]/' 's/\[63,31,0\]/[63,31,1]/' \
              's/"nested":false/"nested":true/' 's/"tag":1,/"tag":9,/'; do
    sed "$change" generated.json >wrong
    reject compare source.json wrong
done
sed 's/decode_end.sail/missing.sail/' generated.json >wrong
reject modules source.json wrong
reject compare source.json wrong
sed 's/"A64_Second":/"A64_Extra":/' generated.json >wrong
reject modules source.json wrong
reject compare source.json wrong
printf '%s\n' 'before' 'unit z__DecodeA64_Reserved() {' '  lt(zSEE, 1);' '}' 'after' >region
"$bin" mutate 0 region >changed
printf '%s\n%s\n%s' 'unit z__DecodeA64_Reserved() {' '  gt(zSEE, 1);' '}' >expected
cmp expected changed
reject mutate 0 changed
reject mutate 30 region
printf '%s\n' 'function clause __DecodeA64_LoadStore SEE < 661) = {' '    SEE = 661;' '}' >clause
"$bin" mutate 28 clause >changed
grep -q '    SEE = 660;' changed
reject mutate 28 changed
echo 'Verified Arm dispatch comparison, Lean generation, forced exceptions and controls.'
