# Two coverage reports with equal totals can have different open goals. The
# comparison by obligation ID names both.
. "$tests/lib.sh"
export KAMOTSU_JOBS=1
profile=makoto-linear/4 language=0.2.0
package app app -
cd app
# The two assertions are in separate functions, because a false assertion is a
# premise of the ones after it.
measure() { # NAME FIRST SECOND
    file src/main.mkt "spec fn down(n: int) -> int decreases n + 1 { if n > 0 { down(n - 1) } else { 0 } }
fn first() { assert $2; }
fn second() { assert $3; }
fn main() {}"
    run proof-coverage --report "../$1.json"
    run proof-coverage --report ../again.json
    if cmp -s "../$1.json" ../again.json; then note 'The second report has the same bytes'; else note 'The second report has other bytes'; fi
    show "../$1.json"
}
measure one true false
measure two false true
# The number or digest of an outer member of a report.
value() { sed -n "s/^  \"$2\": \"*\\([^\",]*\\)\"*,*\$/\\1/p" "../$1.json"; }
for member in total replayed open base source_tree; do
    one=$(value one "$member") two=$(value two "$member")
    if [ -z "$one" ] || [ -z "$two" ]; then note "A report has no $member"
    elif [ "$one" = "$two" ]; then note "Both reports have the same $member"
    else note "The reports have another $member"; fi
done
# The obligations of both reports by ID, in the order of the second one.
awk -F '"' '
    $2 == "id" { id = $4 }
    $2 == "replayed" && id != "" {
        now = $3 ~ /true/ ? "replayed" : "open"
        if (FNR == NR) before[id] = now
        else {
            if (!(id in before)) print id " is new"
            else if (before[id] != now) print id " was " before[id] " and is " now
            delete before[id]
        }
        id = ""
    }
    END { for (id in before) print id " is gone" }' ../one.json ../two.json > ../changes
while IFS= read -r line; do note "$line"; done < ../changes

note 'A lock of the Lean profile. The coverage is still that of the native checker'
cp "$tests/lean.lock" Kamotsu.lock
json proof-coverage --report ../lean.json
show ../lean.json
cd ..

note 'The goals of closed tests have the digest of the modular goal and the size of the run'
profile=makoto-linear/5
package window window window
file window/src/window.mkt 'fn sample() -> u8 { 7 }
#[test]
fn check() {
    let x = sample();
    assert x == 7;
}
#[test]
fn wrong() {
    let x = sample();
    assert x == 6;
}'
json --package window proof-coverage --report window.json
show window.json
