# One command after another on the same package: what a proof, a build, a
# lock, a history and an approval leave for the next one. The packages are
# those of the Rust command tests at revision 48cecfbf.
# shellcheck disable=SC2046
. "$tests/lib.sh"
export KAMOTSU_JOBS=1
profile=makoto-linear/3
begin() { cd "$work"; mkdir "$1"; cd "$1"; note "$2"; }
word() { # DIRECTORY
    package "$1" word word
    file "$1/src/word.spec.mkt" 'pub fn value() -> u8 ensures result == 12;
example value() == 12;
example value() != 13;'
}
body() { file src/word.mkt "pub fn value() -> u8 { $1 }${2:-}"; }
release='build --release --unreviewed'
# shellcheck disable=SC2086
build() { json $release "$@"; }

begin usage 'Arguments that are refused before a package is read'
while read -r words; do
    # shellcheck disable=SC2086
    run $words
done << 'END'
build --release --replace a=local
prove --item
prove --lean-proofs --native-proofs
test --coverage --coverage-report out
check --plan-file missing
lint --deny-division extra
verify a b --expect-source-lock bad
audit --expect-index bad
proof-coverage --report
run --sched-seed
run --sched-seed -1
run --sched-seed x
run --world
run --sched-seed 1 --alloc-fail-seed 9 --world missing.json
run --sched-seed 1 --sched-seed 2
run --alloc-fail-at 0
run --alloc-fail-at 1 --alloc-fail-seed 2
run --world missing.json
run --verbose
test --sanitize
test --alloc-fail-seed x
END
tree .

begin item 'The proof of one item, and its lock when the proof no longer holds'
word .
id='word::value#s0.postcondition.1'
json proof-coverage --report coverage.json
show coverage.json
json explain "$id"
tree .
json prove --native-proofs --item word::value --report proof.json
show proof.json
show Kamotsu.lock
json explain "$id"
json prove --item word::missing
body 10
json explain "$id"
json prove --item word::value
show Kamotsu.lock
json explain "$id"

begin export 'The request for a goal that stays open'
word .
body 3
json prove --item word::value --report report.json --export open
show report.json
tree open
for path in open/*; do show "$path"; done
word .
json prove --export closed
tree closed

begin again 'A release that is built and verified again'
word .
build
mkdir ../kept
cp -R target/release/word.ofuda target/release/word target/release/word.evidence ../kept
json verify --unreviewed ../kept/word.ofuda ../kept/word
build --locked
json why --rebuild replay
{ cat ../kept/word; printf ' '; } > changed
json verify --unreviewed ../kept/word.ofuda changed
body 12 ' // edited'
build --locked
json why --rebuild publish
run why --rebuild check
json verify --unreviewed ../kept/word.ofuda ../kept/word
body 12
json verify --unreviewed ../kept/word.ofuda ../kept/word

begin profile 'The history names one profile for all native ones, and its goals and proofs are read again'
for number in 3 4; do
    if [ "$number" = 4 ]; then language=0.2.0; fi
    profile=makoto-linear/$number
    word "$number"
    cd "$number"
    build
    note "$(sed 's/.*"proof profile":\(\[[^]]*\]\).*/\1/' target/kamotsu/build-history-v1.json)"
    build
    for name in goals search replay; do json why --rebuild "$name"; done
    body 12 ' // edited'
    build
    json why --rebuild search
    cd ..
done
language= profile=makoto-linear/3

begin locked 'Locks that --locked refuses'
word .
build --locked
if [ ! -e Kamotsu.lock ]; then note 'No lock was written'; fi
build
cp target/release/word.ofuda ../published
cp Kamotsu.lock ../original
echo 'invalid lock' > Kamotsu.lock
build --locked
show Kamotsu.lock
cp ../original Kamotsu.lock
body 13
build --locked
for name in goals search publish; do json why --rebuild "$name"; done
if cmp -s ../original Kamotsu.lock && cmp -s ../published target/release/word.ofuda; then note 'The lock and the release are those of before'; fi
word .
build --locked

begin damaged 'A stricter policy, and evidence that is damaged'
word .
build
cp target/release/word.ofuda copy.ofuda
cp target/release/word copy
cp -R target/release/word.evidence copy.evidence
json verify --unreviewed copy.ofuda copy
printf '[specification]\npositive_examples = 3\n' > strict.toml
json verify --unreviewed copy.ofuda copy --policy strict.toml
# The postcondition already appeared in proof.json. Damage a distinct
# example by ID, since the order of evidence digests varies by build.
path=$(grep -Fl '"id":"word::@example1#d.example.1"' copy.evidence/*)
test -f "$path"
mv "$path" ../witness
json verify --unreviewed copy.ofuda copy
echo 'unrelated bytes' > "$path"
json verify --unreviewed copy.ofuda copy
cp ../witness "$path"
json verify --unreviewed copy.ofuda copy

begin stale 'An approval that no longer fits'
word .
run why --rebuild publish
json plan --release --emit original.json --for release
expected=$(approval 'build --release')
build --expect-plan "$expected"
cp Kamotsu.lock ../approved
body 13
json plan --release --emit changed.json --for release
build --expect-plan "$expected"
build --expect-plan "$expected" --plan-file original.json
build --expect-plan "$expected" --plan-file changed.json
echo '{}' > changed.json
build --expect-plan "$expected" --plan-file changed.json
echo invalid > target/kamotsu/build-history-v1.json
run why --rebuild publish
build --expect-plan "$expected"
if cmp -s ../approved Kamotsu.lock; then note 'The lock is that of before'; fi

begin divergent 'A release that fails, and one whose published bytes differ'
word .
build
cp target/release/word.ofuda ../first
body 0
build
json why --rebuild replay
word .
printf '[specification]\npositive_examples = 3\n' > Kotowari.toml
build
json why --rebuild replay
json why --rebuild policy
rm Kotowari.toml
if cmp -s ../first target/release/word.ofuda; then note 'The release is that of before'; fi
chmod u+w target/release/word.ofuda
echo different > target/release/word.ofuda
build
json why --rebuild publish
show target/release/word.ofuda
cat ../first > target/release/word.ofuda
build

begin absent 'Lean that is not installed'
word .
json prove
cp Kamotsu.lock ../native
json plan --release --lean-proofs --resolve-tools
run plan --release --lean-proofs
run plan --release --lean-proofs --resolve-tools
echo 'prior approval' > approved.json
json plan --release --lean-proofs --emit approved.json --for release
show approved.json
json prove --lean-proofs
build --lean-proofs
if cmp -s ../native Kamotsu.lock; then note 'The lock is that of before'; fi
json check

begin assumed 'An assumption, and an assertion that follows from it'
package app app -
file app/src/main.mkt 'fn main() { assume false; assert false; }'
cd app
json audit
for words in check "$release" test run; do
    # shellcheck disable=SC2086
    json $words
done
tree .

begin division 'Division in the package and in what it links'
word word
language=0.2.0 profile=
package app app - word=../word
language=
cd app
file src/main.mkt 'fn main() { let _v = word::value(); }'
json lint --deny-division
file ../word/src/word.mkt 'fn half(x: u8) -> u8 { x / 2 }
pub fn value() -> u8 { half(24) }'
json lint
json lint --deny-division
profile=makoto-linear/3
word ../word
file src/main.mkt 'fn wide(n: i128, d: i128) -> i128 {
    if d == 0 { return 0; }
    n % d
}
fn main() { let _v = wide(word::value() as i128, 3); }'
json lint
json lint --deny-division
run lint --deny-division

begin demo 'A new program'
run new demo
json --package demo run
cd demo
json audit
json fmt --check
json lint
json test --bounds
tree .

begin made 'A generator in a package that has a policy and proofs but no sources'
package . out out
file input.txt 'pub struct Item { pub n: u8 }'
copier copy.wasm
recipe . copy.wasm input.txt src/out.mkt >> Kamotsu.toml
rm src/out.mkt
rmdir src
file Kotowari.toml '[specification]
positive_examples = 1'
file proofs/out/unused.proof 'existing script'
json generate
show proofs/out/unused.proof
rm proofs/out/unused.proof
json generate --check
json check
json plan
run plan
file proofs/foreign/answer.proof other
run generate

begin coverage 'A checked approval is enough for coverage by the interpreter'
word .
rm Kamotsu.toml
package . demo -
file src/main.mkt 'mod word;
fn main() -> u8 { word::value() }
#[test]
fn answer() { let x = word::value(); assert x == 12; }'
json plan
checked=$(approval check)
json test --coverage --expect-plan "$checked"
show target/coverage/lcov.info

begin preflight 'A 0.2 package with a profile of 0.1'
language=0.2.0
for profile in makoto-linear/3 saniwa/0.1; do
    package svc svc -
    for words in check build "$release" test run plan; do
        # shellcheck disable=SC2086
        run --package svc $words
    done
    tree svc
done
language= profile=makoto-linear/3
package svc svc -
printf '\n[capabilities]\nio = true\n' >> svc/Kamotsu.toml
file svc/src/main.mkt 'fn main() uses io { print_int(1); }'
run --package svc check

begin options 'Options of the interpreter'
language=0.2.0 profile=makoto-linear/4
package . svc -
printf '\n[capabilities]\nio = true\n' >> Kamotsu.toml
file src/main.mkt 'fn main() uses io { print_int(1); }'
file world.json '{"env":{},"args":[],"steady_ms":[],"unix_ms":[],"random_hex":""}'
for words in 'run --sched-seed 7' 'test --alloc-fail-at 2' 'run --alloc-fail-seed 1' 'test --world world.json'; do
    # shellcheck disable=SC2086
    json $words
done
run run --sched-seed 0
note 'Worlds that are not read'
for text in '[]' '{"env":{},"args":[],"steady_ms":[],"unix_ms":[]}' \
    '{"env":{},"args":[],"steady_ms":[],"unix_ms":[],"random_hex":"","seed":1}' \
    '{"env":{"A":1},"args":[],"steady_ms":[],"unix_ms":[],"random_hex":""}' \
    '{"env":{},"args":[1],"steady_ms":[],"unix_ms":[],"random_hex":""}' \
    '{"env":{},"args":[],"steady_ms":[-1],"unix_ms":[],"random_hex":""}' \
    '{"env":{},"args":[],"steady_ms":[1.5],"unix_ms":[],"random_hex":""}' \
    '{"env":{},"args":[],"steady_ms":[],"unix_ms":[],"random_hex":"abc"}' \
    '{"env":{},"args":[],"steady_ms":[],"unix_ms":[],"random_hex":"AB"}' \
    '{"env":{},"args":[],"steady_ms":[9223372036854775808],"unix_ms":[],"random_hex":""}' \
    'not json'; do
    file bad.json "$text"
    run run --world bad.json
done

begin time 'A clock with one value and with none'
package . svc -
printf '\n[capabilities]\ntime = true\nio = true\n' >> Kamotsu.toml
file src/main.mkt 'fn main() -> u8 uses time {
    let t = os_unix_ms();
    if t == 1234 { 0 } else { 9 }
}
#[test]
fn now() uses time { let t = os_unix_ms(); }'
file world.json '{"env":{"HOME":"/h"},"args":["a","b"],"steady_ms":[1,2],"unix_ms":[1234],"random_hex":"00ff10"}'
for name in run test; do
    run "$name"
    json "$name" --world world.json
done
language= profile=makoto-linear/3

# A module without items, which no specification policy refuses, and a
# release of a library that has nothing else.
plain() { file "$1/src/$2.mkt" "// $2"; }
bare() { # NAME VERSION [DEPENDENCY ...]
    called=$1 number=$2
    shift 2
    publish "$called" "$number" "$called" "$@"
    plain "$repos/$called" "$called"
    commit "$called" "$number"
}
begin routes 'A registry root in a bundle, without its repositories'
repos=$work/routes/repos pins=$work/routes/pins
bare leaf 1.0.0
bare leaf 1.2.0
bare app 2.0.0 leaf@^1
index repos/index.toml app-2.0.0 leaf-1.0.0 leaf-1.2.0
mkdir control
cd control
json fetch $(reviewed ../repos/index.toml) --root app --version '^2' --pin leaf=1.0.0
lock=$(member source_lock)
json why leaf
run plan --release
json bundle export ../portable
mv ../repos ../offline
json bundle verify ../portable --expect-source-lock "$lock"
cd ../portable
json why leaf
json check

begin verified 'Releases of a plain, a pinned and an editable root, verified in each other'
repos=$work/verified/repos pins=$work/verified/pins
bare leaf 1.0.0
bare leaf 1.1.0
index repos/index.toml leaf-1.0.0 leaf-1.1.0
package plain leaf leaf
plain plain leaf
package mixed app app leaf@^1
plain mixed app
mkdir pinned
cd mixed
json fetch $(reviewed ../repos/index.toml) --pin leaf=1.0.0
local=$(member source_lock)
build
cd ../pinned
json fetch $(reviewed ../repos/index.toml) --root leaf --version '^1'
portable=$(member source_lock)
build
cd ../plain
build
cd ..
mv repos offline
check() { # ROOT RELEASE NAME [LOCK]
    [ "$#" -lt 4 ] || set -- "$1" "$2" "$3" --expect-source-lock "$4"
    at=$1 of=../$2/target/release/$3
    shift 3
    cd "$at"
    json verify --unreviewed "$of.ofuda" "$of" "$@"
    cd ..
}
check plain plain leaf
check plain pinned leaf "$portable"
check mixed mixed app "$local"
check mixed plain leaf
check plain plain leaf "$local"
check mixed pinned leaf
check plain pinned leaf "$local"
check plain mixed app
check pinned mixed app
check mixed mixed app "$portable"

begin sibling 'A replacement whose declarations differ from those that were reviewed'
repos=$work/sibling/repos pins=$work/sibling/pins
publish leaf 1.0.0 leaf
index repos/index.toml leaf-1.0.0
package app app app middle=middle
package app/middle middle middle leaf@^1 local=../local
package app/local local local
package app/other local local
cd app
run fetch $(reviewed ../repos/index.toml)
package alternate middle middle leaf@^1 local=../local
json plan --replace middle=alternate
package alternate middle middle leaf@^1 local=../other
json plan --replace middle=alternate
package alternate middle middle 'leaf@~1.0' local=../local
json plan --replace middle=alternate
registry=other
package alternate middle middle leaf@^1 local=../local
registry=
json plan --replace middle=alternate
package alternate middle middle leaf@^1 local=../local
package middle middle middle 'leaf@~1.0' other=../other
json plan --replace middle=alternate

begin remedy 'A finding in a pinned package'
repos=$work/remedy/repos pins=$work/remedy/pins
publish base 1.0.0 base
file repos/base/src/base.mkt 'pub struct S { pub v: u8 }'
commit base 1.0.0
publish leaf 1.0.0 leaf base@^1
edit repos/leaf/Kamotsu.toml 'edition = "2027"' 'edition = "2027"
strict_dependencies = true'
file repos/leaf/src/leaf.mkt 'pub struct T { pub s: base::S }'
commit leaf 1.0.0
index repos/index.toml base-1.0.0 leaf-1.0.0
package app app app leaf@^1
cd app
json fetch $(reviewed ../repos/index.toml)
run check
json check

begin audited 'The pins of a project in an index with notices'
repos=$work/audited/repos pins=$work/audited/pins
publish leaf 1.2.3 leaf
publish app 1.0.0 app leaf@^1
index repos/index.toml app-1.0.0 leaf-1.2.3
cp pins/app-1.0.0 pins/leaf-1.2.3 .
sed 's/^revision = ".*"/revision = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb"/' app-1.0.0 > pins/app-1.0.0
printf "yanked = true\nadvisory = 'Use a newer release'\n" >> pins/leaf-1.2.3
index known.toml app-1.0.0 leaf-1.2.3
mkdir control
cd control
json fetch $(reviewed ../repos/index.toml) --root app --version '^1'
cp Kamotsu.sources.lock ../before
json audit $(reviewed ../known.toml)
run audit $(reviewed ../known.toml)
run audit --index ../known.toml
run audit --index ../known.toml --expect-index "sha256:$(printf '%064d' 0)"
run audit
path=objects/$(sed -n 's/^sha256 = "\(.*\)"/\1/p' ../leaf-1.2.3)/src/leaf.mkt
chmod u+w "$path"
echo '// modified' > "$path"
json audit $(reviewed ../known.toml)
if cmp -s Kamotsu.sources.lock ../before; then note 'The lock is that of before'; fi
