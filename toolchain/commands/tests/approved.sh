# The approvals of the checks, of the native build and of the release of a
# program, and a release under its approval. The packages and what has to
# hold are those of `binary_classes_and_the_approved_release_on_arm64` in
# crates/kamotsu/tests/replace_and_approval.rs at revision ffcb95ce7.
. "$tests/lib.sh"
export KAMOTSU_JOBS=1
profile=makoto-linear/3
bare=yes
diamond . -
bare=
file leaf/src/word.mkt 'pub fn value() -> u8 { 12 }'
file leaf/src/word.spec.mkt 'pub fn value() -> u8 ensures result == 12;
example value() == 12;
example value() != 11;'
cd app
json plan --resolve-tools
check=$(approval check) build=$(approval build)
if [ "$build" = "$(approval 'test --native')" ] && [ "$build" != "$check" ]; then
    note 'one approval for the build and the native tests, and another for the check'
fi
json plan --release --emit ../release.json
released=$(approval 'build --release')
note 'The approval of another command'
json build --expect-plan "$check"
json build --release --unreviewed --expect-plan "$build"
json test --native --expect-plan "$check"
tree .
note 'Its own. In words, so that the transcript learns the digest of the recipe'
run build --release --unreviewed --expect-plan "$released" --plan-file ../release.json
link=$(readlink target/release)
note 'One byte of a dependency is another. The time of the file is the same'
cp -p ../leaf/src/word.mkt ../before
edit ../leaf/src/word.mkt 12 13
touch -r ../before ../leaf/src/word.mkt
json build --release --unreviewed --expect-plan "$released" --plan-file ../release.json
json plan --release --resolve-tools
[ "$link" != "$(readlink target/release)" ] || note 'the release is the one from before'
