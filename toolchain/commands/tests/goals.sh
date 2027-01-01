# Programs whose goals cannot be generated, or have no meaning for a replay,
# with every command that asks for goals: a contract case that the function
# does not satisfy, and a recursive definition that no schema admits.
. "$tests/lib.sh"
export KAMOTSU_JOBS=1
makotoc=${tool%/*}/makotoc
file half/Kamotsu.toml '[package]
name = "half"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"

[library]
modules = ["half"]'
program() { file half/src/half.mkt "pub fn half(x: u8) -> u8 { $1 }"; }
contract() { file half/src/half.spec.mkt "$1#[contract_cases(\"(2) => (1)\")]
pub fn half(x: u8) -> u8 ensures result <= x;
example half(2) == 1;
example half(2) != 9;"; }
schema='spec fn down(n: int) -> int decreases n+1 { if n > 0 { down(n-1) } else { 0 } }
'
every() {
    cd half
    for command in check prove audit proof-coverage 'explain half::half#s1.postcondition.1' 'build --release --unreviewed' test; do
        rm -rf target Kamotsu.lock
        # shellcheck disable=SC2086
        run $command
    done
    rm -rf target Kamotsu.lock
    json build --release --unreviewed
    json audit
    rm -rf target Kamotsu.lock
    kamotsu=$tool
    tool=$makotoc
    brief emit-core .
    run obligations .
    tool=$kamotsu
    rm -rf target
    cd ..
}
# The digest of a replay base names the build, and nothing else tells this one.
unnamed() {
    sed -e '/^error.*field `base` differs/,/presented:/s/\(regenerated: *\)"sha256:[0-9a-f]*"/\1(a base)/' \
        -e '/"message":"Ofuda field `base` differs/s/\(regenerated: *\)\\"sha256:[0-9a-f]*\\"/\1(a base)/' "$log/$step.$1" > "$log/unnamed"
    cp "$log/unnamed" "$log/$step.$1"
}
judged() {
    cd half
    run verify ../kept/half.ofuda ../kept/half.mklib --unreviewed
    unnamed err
    json verify ../kept/half.ofuda ../kept/half.mklib --unreviewed
    unnamed out
    cd ..
}
# The sources of half as another version, compared with the first in both directions.
compared() { # VERSION
    cp half/src/half.mkt half/src/half.spec.mkt repos/half/src/
    sed "s/0\.1\.0/$1/" half/Kamotsu.toml > repos/half/Kamotsu.toml
    commit half "$1"
    pinned new "$1"
    json compat --from old --to new --subject half
    json compat --from new --to old --subject half
}
pinned() { # DIRECTORY VERSION
    catalog repos/sources.toml app-0.1.0 "half-$2"
    rm -rf "$1"
    mkdir "$1"
    cd "$1"
    run fetch --catalog ../repos/sources.toml --root app
    cd ..
}

program x/2
contract ''
cd half
run build --release --unreviewed
cd ..
cp -RL half/target/release kept
rm -rf half/target half/Kamotsu.lock
repository half
mkdir repos/half/src
cp half/Kamotsu.toml repos/half/
cp half/src/half.mkt half/src/half.spec.mkt repos/half/src/
commit half 0.1.0
repository app
profile=makoto-linear/4 language=0.2.0
package repos/app app - half=../half
commit app 0.1.0
pinned old 0.1.0

note 'A contract case that is false'
program x/3
every
judged
compared 0.1.1
note 'A contract case that is false after another one, on the second line'
file half/src/half.mkt '// Half of a number.
pub fn half(x: u8) -> u8 { if x < 4 { x/2 } else { x } }'
file half/src/half.spec.mkt '#[contract_cases("(2) => (1)", "(8) => (4)")]
pub fn half(x: u8) -> u8 ensures result <= x;
example half(2) == 1;
example half(2) != 9;'
judged
note 'A definition that no schema admits'
program x/2
contract "$schema"
every
judged
compared 0.1.2
note 'Both'
program x/3
every
judged
