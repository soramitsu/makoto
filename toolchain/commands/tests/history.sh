# `why --rebuild`, and the comparison of an approved plan with the history.
# histories.txt has records that real builds of a small library left: the
# first build, a build after an edit of one file, a second release, a build
# with a replacement, a build that failed and one whose plan was refused.
. "$tests/lib.sh"
profile=makoto-linear/3
package word word word
cd word
store=target/kamotsu/build-history-v1.json
run why --rebuild check
json why --rebuild check
run why --rebuild mystery
tree .
while read -r title record; do
    note "$title"
    file "$store" "$record"
    for name in check goals search replay native policy publish; do
        run why --rebuild "$name"
        json why --rebuild "$name"
    done
done < "$tests/histories.txt"
note 'Records that cannot be read'
for record in '' '{' '[]' '{}' '{"baselines":{}}' '{"baselines":{},"latest":null}' '{"baselines":{},"latest":{}}' '{"baselines":{},"latest":1}'; do
    file "$store" "$record"
    run why --rebuild check
    json why --rebuild check
done
rm -f "$store"
mkdir "$store"
run why --rebuild check
rmdir "$store"
ln -s ../../Kamotsu.toml "$store"
run why --rebuild check
rm -f "$store"
note 'The plan in a history that the approved digest names'
json plan --emit ../plan.json --for check
check=$(approval check)
latest='"root":"word","mode":"build","exit_code":0,"plan":null,"steps":["check"],"compared":false,"changes":[],"lean_attempted":false,"work":null'
file "$store" "{\"baselines\":{\"build\":{\"inputs\":{\"files\":null,\"values\":{}},\"store\":null,\"available\":{},\"plan\":$(cat ../plan.json)}},\"latest\":{$latest}}"
run why --rebuild check
run plan --expect-plan "$check"
file src/word.mkt 'pub fn value() -> u8 { 13 }'
file src/more.spec.mkt ''
run plan --expect-plan "$check"
json plan --expect-plan "$check"
rm -f src/more.spec.mkt
run plan --expect-plan "$check"
