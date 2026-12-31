# `test --coverage` and `test --coverage-report FILE`: which lines the
# interpreter reached, as an lcov report. The tool runs outside of the
# package, so that paths of the package and of the shell differ.
. "$here/lib.sh"
default=target/coverage/lcov.info
# A package with the capability io.
probe() { # DIRECTORY NAME [TEXT FOR THE MANIFEST]
    package "$1" "$2" -
    rm "$1/src/main.mkt"
    printf '\n[capabilities]\nio = true\n%s' "${3:-}" >> "$1/Kamotsu.toml"
}
# Each count is 0 or 1, no line is there twice, and the sums are right.
sound() { # REPORT
    awk -F '[:,]' '
        /^SF:/ { split("", seen); lines = hit = 0 }
        /^DA:/ { if ($3 != 0 && $3 != 1) bad = 1; if ($2 in seen) bad = 1; seen[$2] = 1; lines++; hit += $3 }
        /^LF:/ { lf++; if ($2 != lines) bad = 1 }
        /^LH:/ { lh++; if ($2 != hit) bad = 1 }
        /^end_of_record/ { ends++ }
        END { exit bad || lf != ends || lh != ends }' "$1" || note "MISMATCH: the counts in $1"
}

note 'Tests and examples in one report'
mkdir both
cd both
probe pkg probe
file pkg/src/main.mkt 'mod calc;
fn main() {
    let dormant = 99u8;
}
#[test]
fn takes_left() {
    let first = pick(true);
    let again = pick(true);
}
fn pick(left: bool) -> u8 {
    if left {
        return 10;
    }
    return 20;
}'
file pkg/src/calc.mkt 'pub fn sample() -> u8 {
    return 42;
}'
file pkg/src/calc.spec.mkt 'pub fn sample() -> u8
    ensures result == 42;
example sample() == 42;
example sample() != 43;'
run --package pkg test
must test ! -e "pkg/$default"
run --package pkg test --coverage-report suite.info
show suite.info
sound suite.info
must test ! -e "pkg/$default"
run --package pkg test --coverage
must cmp "pkg/$default" suite.info
cd ..

note 'No tests, and no report for a source that is wrong'
mkdir none
cd none
probe pkg probe
file pkg/src/main.mkt 'fn main() {
    let idle = 1u8;
}'
run --package pkg test --coverage
show "pkg/$default"
sound "pkg/$default"
printf 'preserve me' > ordinary-file
run --package pkg test --coverage-report ordinary-file/report.info
show ordinary-file
file pkg/src/main.mkt 'fn main() { let broken = ; }'
run --package pkg test --coverage-report invalid.info
must test ! -e invalid.info
run --package pkg test --coverage-report
cd ..

note 'A test that stops keeps its status, and the report has what ran'
mkdir stops
cd stops
probe pkg probe
# It is larger than the workspace of the interpreter.
file pkg/src/main.mkt 'fn main() {}
fn consume(bytes: &mut [u8]) {
    let size = bytes.len();
}
#[test]
fn oversized() uses io {
    consume(&mut scratch_bytes(3000000));
    let after = 1u8;
}'
run --package pkg test --coverage
show "pkg/$default"
sound "pkg/$default"
cd ..

note 'A library without the code that it links, and names from the shell'
mkdir linked
cd linked
probe dep dep '[library]
modules = ["external"]
'
file dep/src/external.mkt 'pub fn value() -> u8 { return 7; }'
file dep/src/external.spec.mkt 'pub fn value() -> u8 ensures result == 7;
example value() == 7;
example value() != 8;'
probe pkg probe '[library]
modules = ["owned"]
[dependencies]
dep = { path = "../dep" }
'
file pkg/src/owned.mkt '#[test]
fn calls_dependency() {
    let observed = external::value();
}'
run --package pkg test --coverage
show "pkg/$default"
sound "pkg/$default"
note 'Only a type is left in the package'
file pkg/src/owned.mkt 'type Count = u8;'
json --package pkg test --coverage
brief
must test -f "pkg/$default"
must test ! -s "pkg/$default"
