# Help, usage errors and options that do not belong together.
if [ "${replay:-}" != part ]; then echo "$0: check.sh runs this part" >&2; exit 2; fi
. "$shared/lib.sh"
. "$parts/objects.lib"
D=sha256:0000000000000000000000000000000000000000000000000000000000000000
run
run --help
run -h
run help
run --classroom --help
run --message-format json --help
run --package missing help
run new --help
run new -h
run verify --policy --help
run --package --help
run --classroom --classroom
run --classroom
run --message-format
run --message-format text
run --message-format JSON
run --message-format json
run --message-format json frobnicate
run --package
run --package x
run frobnicate
run ''
run --frobnicate
run -x
run repair
run add x
run publish
run doc --open
run run help
run Help
run "$(printf 'a\033[31mb')"

run new
run new a b
run new a --replace a=b
run explain
run explain a b
run generate --check --inputs-digest
run generate --check extra
run generate x
run review x
run review --write
run review --write -x
run review --write ''
run review --write a b
run review --expect-review bad
run review --workspace --expect-review "$D"
run proof-coverage --report
run proof-coverage x
run proof-coverage --report a b
run lint --deny-division extra
run lint --fix
run check --plan-file missing
run check --plan-file missing --expect-plan "$D" --workspace
run check x
run check --frob
run check x --frob
run check --strict-dependencies --strict-dependencies
run check --strict-dependencies x
run fmt x
run fmt --write
run fmt --check x

run plan --emit out --for release
run plan --workspace --emit out
run plan --for check
run plan --for all
run plan --for
run plan --for check --for build --emit x
run plan --emit a --emit b
run plan --emit
run plan --emit --for
run plan --emit x --for check --release
run plan --emit x --for release
run plan --explain-performance
run plan --policy x
run plan x
run build --policy x
run build --policy x --policy y --release
run build --policy
run build --resolve-tools
run build --for check
run build --emit x
run build --locked
run build --native-proofs
run build --lean-proofs
run build --member a
run build --member
run build --member -x --workspace
run build --member '' --workspace
run build --release --lean-proofs --native-proofs
run build --release --native-proofs --native-proofs
run build --release --replace a=local
run build --explain-performance --explain-performance
run build x
run build --replace a
run build --replace a=
run build --replace 9a=b
run build --replace =b
run build --replace
run build --replace a=b --workspace
run build --unreviewed
run build --unreviewed --unreviewed --release
run build --unreviewed --reviews x --release
run build --reviews x
run build --reviews x --reviews y --release
run build --reviews
run build --reviews --release
run build --expect-review
run build --expect-review abc
run build --expect-review sha256:00
run build --expect-review sha256:000000000000000000000000000000000000000000000000000000000000000G
run build --expect-review sha256:000000000000000000000000000000000000000000000000000000000000000A
run build --expect-review "$D" --expect-review "$D"
run build --expect-review "$D" --workspace
run build --expect-plan x
run build --expect-plan
run build --expect-plan "$D" --expect-plan "$D"
run build --expect-plan "$D" --workspace
run build --expect-plan "$D" --plan-file
run build --expect-plan "$D" --plan-file a --plan-file b

run prove --item
run prove --export
run prove --report
run prove --lean-proofs --native-proofs
run prove --search x
run prove --item a --search
run prove x
run prove --replace a=b
run prove --expect-review "$D"
run prove --expect-plan "$D"
run fetch --replace a=b
run update --replace a=b
run bundle --replace a=b
run explain x --replace a=b
run learn --replace a=b
run learn --unreviewed
run test --replace a=b --bounds
run test --replace a=b --workspace
run test --expect-plan "$D" --bounds
run why --rebuild x --replace a=b

run test --bounds --native
run test --bounds --bounds
run test --bounds --workspace
run test --bounds --member a
run test --bounds --index
run test --bounds --index -x
run test --bounds --index a --index b
run test --bounds --expect-index "$D"
run test --bounds --expect-index bad
run test --bounds --expect-index
run test --bounds --expect-index "$D" --expect-index "$D"
run test --bounds --pin
run test --bounds --pin bad
run test --bounds --pin a=1
run test --bounds --pin 9=1.0.0
run test --bounds --pin a=1.0.0
run test --bounds --pin a=1.0.0 --pin a=1.0.1
run test --bounds x
run test --bounds --sanitize
run test --coverage --coverage-report out
run test --coverage --coverage
run test --coverage-report
run test --coverage-report -x
run test --sanitize
run test x
run test --sched-seed
run test --sched-seed -1
run test --sched-seed x
run test --sched-seed ''
run test --sched-seed --native
run test --sched-seed 18446744073709551616
run test --sched-seed +
run test --sched-seed 1 --sched-seed 2
run test --alloc-fail-at 0
run test --alloc-fail-at +0
run test --alloc-fail-at 1 --alloc-fail-seed 2
run test --alloc-fail-seed 1 --alloc-fail-at x
run test --alloc-fail-seed x
run test --world
run run x
run run --native
run run --world
run run --alloc-fail-at 00
run run --sched-seed 1 --sched-seed

run why
run why --all-paths
run why --rebuild
run why --rebuild -x
run why a b
run why -a
run why --all-paths -a
run why a --rebuild
run compat
run compat x
run compat --from
run compat --from a
run compat --to b
run compat --from a --from b
run compat --from a --to
run compat --from a --to -b
run compat --from a --to b --replay c --cert-dir d
run compat --from a --to b --other
run fetch x
run fetch --version '^1'
run fetch --version
run fetch --catalog x --index y
run fetch --catalog
run fetch --catalog a --catalog b
run fetch --index x --expect-index bad
run fetch --index
run fetch --index x --index y
run fetch --expect-index "$D"
run fetch --pin a=1.0.0
run fetch --index x --pin a
run fetch --index x --pin
run fetch --index x --pin a=01.0.0
run fetch --index x --pin a=1.0.4294967296
run fetch --index x --pin a=1.0.0 --pin a=2.0.0
run fetch --online --online
run fetch --preview
run fetch --root
run fetch --root a --root b
run fetch --previous-index
run fetch --previous-index a
run fetch --cert-dir a
run update
run update a
run update a a
run update a --index x
run update a --index x --preview --apply digest
run update a --preview
run update --index x --preview
run update a --catalog x --index y --preview
run update a --root b
run update a --apply
run update a --cert-dir
run update a --cert-dir x --cert-dir y
run update a --preview --preview
run bundle
run bundle x
run bundle export
run bundle export a b
run bundle verify
run bundle verify x --expect-source-lock bad
run bundle verify x --expect-source-lock
run bundle verify x --other "$D"
run registry
run registry digest
run registry digest a b
run registry diff only-one
run registry diff a b c
run registry other a
run audit x
run audit --online
run audit --catalog x
run audit --pin a=1.0.0
run audit --expect-index bad
run audit --expect-index "$D"
run audit --index
run audit --index a --index b
run verify
run verify a
run verify a b c
run verify a b --policy
run verify a b --policy x --policy y
run verify a b --frob
run verify a b --expect-source-lock bad
run verify a b --expect-source-lock
run verify a b --expect-source-lock "$D" --expect-source-lock "$D"
run verify a b --unreviewed --reviews x
run verify a b --workspace --expect-review "$D"
files .
