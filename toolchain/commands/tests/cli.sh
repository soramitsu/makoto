# The arguments: global options, usage errors, explanations and `new`.
. "$tests/lib.sh"
mkdir empty
cd empty
run help
if "$tool" help | cmp -s - "$tests/help.txt"; then note 'The help is that of tests/help.txt'
else note 'The help differs from tests/help.txt'; fi
run --version
for word in -h --help '--message-format json --help' '--classroom help'; do
    # shellcheck disable=SC2086
    run $word
done
run
run --classroom --classroom help
run --message-format xml help
run --message-format
run --package
run frobnicate
run repair
run add x
run publish
run doc
while read -r words; do
    # shellcheck disable=SC2086
    run $words
done <<'END'
plan --emit out --for release
plan --workspace --emit out
plan --for check
plan --for everything --emit x
plan --for check --for build --emit x
plan --emit
plan --emit a --emit b
plan --release --emit x --for check
plan --locked
plan --native-proofs
plan --member a
plan --workspace --member
plan --workspace --member --release
plan --release --lean-proofs --native-proofs
plan --all-paths
plan --explain-performance
plan extra
plan --workspace --replace a=b
plan --workspace --expect-plan sha256:0000000000000000000000000000000000000000000000000000000000000000
plan --plan-file x
plan --expect-plan sha256:12
plan --expect-plan
plan --replace
plan --replace a
plan --replace =b
plan --replace a=
plan --replace 9a=b
plan --expect-review sha256:0000000000000000000000000000000000000000000000000000000000000000
plan --unreviewed
plan --unreviewed --unreviewed
plan --reviews DIR
plan --reviews
plan --policy FILE
build --locked
build --member a
build --release --lean-proofs --native-proofs
build --expect-review sha256:12
build --policy
build --policy a --policy b
build --reviews a --reviews b
build --unreviewed
build --release --unreviewed --reviews x
build --workspace --expect-plan sha256:0000000000000000000000000000000000000000000000000000000000000000
build --emit x
build --explain-performance --explain-performance
build --what
why
why --all-paths
why a b
why a --all-paths --all-paths
why a --release
why --rebuild
why --rebuild --all-paths
why --rebuild check --replace a=b
new
new a b
fmt x
fmt --what
fmt --check x
fmt --expect-plan sha256:0000000000000000000000000000000000000000000000000000000000000000
fmt --replace a=b
fmt --resolve-tools
generate --check --inputs-digest
generate x
explain
explain a b
registry
registry digest
registry diff only-one
registry frob x
bundle
bundle export
bundle export a b
bundle verify
bundle verify x --expect-source-lock bad
bundle verify x --expect-source-lock
bundle verify x y
fetch --version ^1
fetch --version
fetch --catalog
fetch --catalog x --index y
fetch --catalog x --catalog y
fetch --index
fetch --index x --expect-index bad
fetch --index x --expect-index
fetch --expect-index sha256:0000000000000000000000000000000000000000000000000000000000000000
fetch --previous-index x
fetch --index x --previous-index
fetch --pin a=1.0.0
fetch --index x --pin
fetch --index x --pin a
fetch --index x --pin a=1
fetch --index x --pin 9a=1.0.0
fetch --index x --pin a=1.0.0 --pin a=1.0.1
fetch --root
fetch --preview
fetch --online --online
fetch x
update
update a
update a --catalog x
update a --catalog x --preview --apply sha256:0000000000000000000000000000000000000000000000000000000000000000
update a --index x --preview --apply digest
update a --index x --apply
update a a --index x --preview
update a --index x --preview --preview
update a --root b
update a --index x --version ^1
update a --index x --preview --cert-dir
update --index x --preview
END
note 'Commands that never take a replacement'
for words in prove 'build --release' fetch update 'bundle export x'; do
    # shellcheck disable=SC2086
    run $words --replace a=b
done
for code in K0008 K0009 K0010 K0011 K0012 K0209 K0210 K0211 K0508 K0509 K0510; do run explain "$code"; done
json explain K0008
note 'A package that does not exist'
for words in plan 'why a' fmt generate; do
    # shellcheck disable=SC2086
    run --package absent $words
    # shellcheck disable=SC2086
    json --package absent $words
done
run plan
run --classroom plan
json --classroom plan
tree .
