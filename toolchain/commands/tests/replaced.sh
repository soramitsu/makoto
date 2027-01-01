# What an approval binds when a package is replaced or a library changes,
# which routes `why` shows, and worlds and clocks that a program reads. The
# packages are those of the Rust command tests at revision 48cecfbf.
. "$tests/lib.sh"
export KAMOTSU_JOBS=1
profile=makoto-linear/3
begin() { cd "$work"; mkdir "$1"; cd "$1"; note "$2"; }

begin routes 'An approval for a replaced leaf on two routes'
package original leaf leaf
package local leaf leaf
package left left left leaf=../original
package right right right leaf=../original
package app app app left=../left right=../right
for module in original/src/leaf local/src/leaf left/src/left right/src/right app/src/app; do : > $module.mkt; done
cd app
replaced='--replace leaf=../local'
# shellcheck disable=SC2086
{
    json why leaf --all-paths $replaced
    json plan $replaced --emit approved --for check
    expected=$(approval check)
    json check $replaced --plan-file approved --expect-plan "$expected"
    file ../local/src/leaf.mkt '// edited after approval'
    json check $replaced --plan-file approved --expect-plan "$expected"
    # It gives the digests that the refusal names.
    json plan $replaced
}
tree .

begin displaced 'A change of the package that a replacement hides'
package leaf leaf leaf
package mirror leaf leaf
package app app app leaf=../leaf
cd app
json plan --emit ../ordinary --for check
json plan --replace leaf=../mirror --emit ../reviewed --for check
expected=$(approval check)
file ../leaf/src/leaf.mkt 'pub const LIMIT: u8 = 42;'
json plan --replace leaf=../mirror --emit ../changed --for check
show ../reviewed
show ../changed
run plan --replace leaf=../mirror --expect-plan "$expected" --plan-file ../reviewed
json why leaf
json why absent --all-paths
tree .

begin library 'An approved library, and the same approval after a change'
package . words words
file src/words.mkt '#[test]
fn check_limit() { assert 1u8 < 2u8; }'
json plan --release --emit ../reviewed.json
expected=$(approval 'build --release')
show ../reviewed.json
cp ../reviewed.json ../kept.json
run plan --release --emit ../reviewed.json --for test-native
approved() { json "$@" --expect-plan "$expected" --plan-file ../reviewed.json; }
approved plan --release
approved build --release --unreviewed
release=target/release/words
cp Kamotsu.lock ../lock
cp $release.ofuda ../ofuda
# The report gives the evidence that the last verification names.
run prove --report ../report.json
show ../report.json
json verify --unreviewed $release.ofuda $release
build=$("$tool" --version | sed -n 's/.*build \(sha256:[0-9a-f]*\).*/\1/p')
if [ -n "$build" ] && grep -qF -- "$build" $release.ofuda; then note 'The certificate names the build of --version'; fi
file src/words.mkt 'pub const LIMIT: u8 = 42;'
approved plan --release
approved build --release --unreviewed
json verify --unreviewed $release.ofuda $release
# The base without goals depends on the toolchain.
mkdir ../bare
cp -R Kamotsu.toml src ../bare
cd ../bare
run prove
cd ../library
rm Kamotsu.toml
approved plan --release
if cmp -s ../lock Kamotsu.lock && cmp -s ../ofuda $release.ofuda && cmp -s ../kept.json ../reviewed.json
then note 'The lock, the certificate and the record are those of before'; fi

begin many 'Routes through several packages that declare one dependency'
for name in leaf unrelated; do package $name $name $name; done
for name in alpha beta gamma; do package $name $name $name leaf=../leaf; done
for name in east west; do
    package $name $name $name alpha=../alpha beta=../beta gamma=../gamma unrelated=../unrelated
done
package app app app east=../east west=../west
cd app
for name in leaf unrelated; do
    json why $name
    json why $name --all-paths
done
run why leaf
run why leaf --all-paths

begin sources 'A package, its files and the digests of the same bytes'
package app p -
printf '\n[capabilities]\nio = true\n' >> app/Kamotsu.toml
file app/src/main.mkt 'mod m;

fn main()
    uses io
{
    println();
}'
file app/src/m.mkt 'pub fn f() {}'
file app/src/m.spec.mkt 'pub fn f();'
file app/README.md 'not a source'
json --package app plan
json --package app check
file app/README.md 'other text, not a source'
json --package app check
file app/proofs/m/nothing.proof ''
run --package app check
rm app/proofs/m/nothing.proof
rm app/src/m.spec.mkt
file app/src/n.spec.mkt ''
run --package app check
rm app/src/n.spec.mkt
edit app/Kamotsu.toml 'io = true' ''
run --package app check
rm app/Kamotsu.toml
run --package app check

begin clock 'What a checked build that reads a clock needs of the host'
run new clock
cd clock
for body in 'let now = os_unix_seconds(); 0' 0; do
    file src/main.mkt "fn main() -> u8 uses io { $body }"
    json plan
done
run test --bounds --pin bad
cd ..
run new clock
cd clock
show Kamotsu.toml
show src/main.mkt

begin world 'A program that reads everything that a world has'
language=0.2.0 profile=makoto-linear/4
package . svc -
printf '\n[capabilities]\nenv = true\ntime = true\nrand = true\nio = true\n' >> Kamotsu.toml
file src/main.mkt 'fn shown(bytes: &[u8]) uses io {
    let mut i = 0usize;
    while i < bytes.len()
        invariant i <= bytes.len()
        decreases bytes.len() - i
    {
        print_uint(bytes[i] as u64);
        println();
        i += 1;
    }
}

fn main() uses env, time, rand, io {
    let mut text = [0u8; 5];
    let found = os_env_get(b"x", &mut text);
    print_int(found);
    println();
    shown(&text);
    let mut first = [0u8; 4];
    let one = os_arg(0, &mut first);
    print_int(one);
    println();
    shown(&first);
    let two = os_arg(1, &mut first);
    print_int(two);
    println();
    let steady = os_steady_ms();
    print_int(steady);
    println();
    let unix = os_unix_ms();
    print_int(unix);
    println();
    let mut random = [9u8; 3];
    let drawn = os_random(&mut random, 2);
    print_int(drawn);
    println();
    shown(&random);
}'
file world.json '{"env":{"x":"hello"},"args":["prog"],"steady_ms":[9],"unix_ms":[3],"random_hex":"00ff"}'
run run --world world.json
json run --sched-seed 8 --alloc-fail-at 1 --world world.json
json run --sched-seed 1 --alloc-fail-seed 9 --world world.json
note 'Clock values that the interpreter cannot give'
for value in 9223372036854775807 9223372036854775808 18446744073709551615; do
    file world.json "{\"env\":{\"x\":\"hello\"},\"args\":[\"prog\"],\"steady_ms\":[9],\"unix_ms\":[$value],\"random_hex\":\"00ff\"}"
    run run --world world.json
done
