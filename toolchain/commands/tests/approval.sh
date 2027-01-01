# Replacements, records of plans and approvals.
. "$tests/lib.sh"
profile=makoto-linear/3
diamond . app
package alt/leaf leaf word
file alt/leaf/src/word.mkt 'pub fn value() -> u8 { 13 }'
package same/leaf leaf word
package stray stray stray
package binary/leaf leaf -
package bare/left left left
package bare/right right right
language=0.3.0
package newer/leaf leaf word
language=
cd app
run plan --replace leaf=../alt/leaf
json plan --replace leaf=../alt/leaf
json plan --replace "leaf=$work/same/leaf"
json why leaf --all-paths --replace leaf=../alt/leaf
run why leaf --all-paths --replace leaf=../alt/leaf
json plan --replace left=../bare/left --replace leaf=../alt/leaf
package ../alt/left left left extra=../extra
package ../alt/extra extra extra
json plan --replace left=../alt/left
json plan --replace left=../alt/left --replace extra=../alt/extra
note 'Replacements that are refused'
for words in leaf=../right leaf=../binary/leaf leaf=../newer/leaf stray=../stray app=../alt/leaf \
    'leaf=../alt/leaf --replace leaf=../leaf' leaf=../absent leaf=. \
    'left=../bare/left --replace right=../bare/right --replace leaf=../alt/leaf'; do
    # shellcheck disable=SC2086
    run plan --replace $words
done
json plan --replace stray=../stray
note 'Records and approvals'
json plan
check=$(approval check)
source=$(member plan_digest)
json plan --release
release=$(approval 'build --release')
run plan --expect-plan "$check"
json plan --expect-plan "$check"
run plan --release --expect-plan "$release"
run plan --expect-plan "$release"
run plan --release --expect-plan "$check"
run plan --expect-plan "$source"
json plan --expect-plan "$source"
run plan --expect-plan "sha256:$(printf '%064d' 0)"
run plan --emit ../old.json
json plan --emit ../old.json --for build
show ../old.json
run plan --emit ../test.json --for test-native
run plan --emit ../release.json --for release
run plan --release --emit ../release.json
run plan --expect-plan "$check" --plan-file ../old.json
file ../leaf/src/word.mkt 'pub fn value() -> u8 { 21 }'
file ../leaf/src/more.txt more
json plan
now=$(approval check)
run plan --expect-plan "$check"
json plan --expect-plan "$check"
run plan --expect-plan "$check" --plan-file ../old.json
json plan --expect-plan "$check" --plan-file ../old.json
run plan --expect-plan "$now" --plan-file ../old.json
run plan --expect-plan "$now"
for text in '' '{}' '[]' 'text' '{"format":1}'; do
    file ../bad.json "$text"
    run plan --expect-plan "$check" --plan-file ../bad.json
done
sed 's|"makoto-linear/3"|"saniwa/0.1"|' ../old.json > ../bad.json
run plan --expect-plan "$check" --plan-file ../bad.json
sed 's|"0.1.0"|"0.2.0"|' ../old.json > ../bad.json
run plan --expect-plan "$check" --plan-file ../bad.json
run plan --expect-plan "$check" --plan-file ../absent.json
ln -s old.json ../link.json
ln -s absent.json ../dangling.json
run plan --expect-plan "$check" --plan-file ../link.json
run plan --expect-plan "$check" --plan-file ../dangling.json
run plan --expect-plan "$check" --plan-file ..
run plan --emit ../no/such/directory.json
mkdir ../directory
run plan --emit ../directory
cd ..
note 'Plans that are incomplete'
package broken broken broken missing=../missing
run --package broken plan --expect-plan "$check"
json --package broken plan --expect-plan "$check"
profile=saniwa/0.1
package lean lean lean
run --package lean plan
json --package lean plan
run --package lean plan --expect-plan "$check"
json --package lean plan --expect-plan "$check"
run --package lean plan --emit lean.json --for check
run --package lean plan --resolve-tools
json --package lean plan --resolve-tools
tree .
note 'Records with the tools of a native build, which this plan does not have'
cd app
sum=$(printf '%064d' 1)
tools="\"recipe\":\"sha256:$sum\",\"compiler\":\"sha256:$sum\",\"linker\":\"sha256:$sum\",\"sdk\":\"sha256:$sum\",\"inspector\":\"sha256:$sum\""
library() { printf '{"name":"%s","headers":"sha256:%s","libraries":{"%s":"sha256:%s"}}' "$1" "$sum" "$2" "$sum"; }
compared() { # MEMBER OF THE RECORD, ITS NEW VALUE
    sed "s|\"$1\":null|\"$1\":$2|" ../old.json > ../tools.json
    run plan --expect-plan "$check" --plan-file ../tools.json
    own=$(sed -n 's/.*its recomputed approval digest is \(sha256:[0-9a-f]*\).*/\1/p' "$log/$step.err" | head -1)
    [ -z "$own" ] || run plan --expect-plan "$own" --plan-file ../tools.json
}
compared native "{$tools}"
compared native "{$tools,\"host_libraries\":[$(library blst lib/libblst.a),$(library openssl lib/libcrypto.a)]}"
compared native "{$tools,\"host_runtime\":\"sha256:$sum\"}"
compared native "{$tools,\"host_libraries\":{}}"
compared native "{$tools,\"other\":1}"
compared kernel "{\"name\":\"lean4\",\"version\":\"4.30.0\",\"build\":\"sha256:$sum\"}"
cd ..
note 'Records that another program wrote'
# record.json is the record of the check of app that kamotsu 48cecfbf wrote, with
# the digest of a toolchain that does not exist. The digest of a record depends
# on nothing else, so it stays in the transcript.
for change in 's/^//' 's|"makoto-linear/3"|"saniwa/0.1"|' 's|"locked":false|"locked":true|' "s|\"native\":null|\"native\":{$tools}|" \
    "s|\"native\":null|\"native\":{$tools,\"host_libraries\":[$(library blst lib/libblst.a),$(library openssl lib/libcrypto.a)]}|" \
    "s|\"native\":null|\"native\":{$tools,\"host_runtime\":\"sha256:$sum\"}|" \
    "s|\"kernel\":null|\"kernel\":{\"name\":\"lean4\",\"version\":\"4.30.0\",\"build\":\"sha256:$sum\"}|"; do
    sed "$change" "$tests/record.json" > foreign.json
    run --package app plan --expect-plan "sha256:$(printf '%064d' 0)" --plan-file foreign.json
    # The plan was shown above.
    : > "$log/$step.out"
done
