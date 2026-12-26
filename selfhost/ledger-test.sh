#!/bin/sh
# Run the original ledger program and tests with both compiler entries.
# Mutate only isolated streams, checking both exit status and diagnostics.
set -eu
seed=${1:?supply a bootstrap compiler}
here=$(dirname "$0")
src=${LEDGER_SRC:-"$here/../examples/ledger/src"}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-ledger.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

if [ "$#" -eq 2 ]; then
    checked=$2
else
    cp -R "$here/src" "$tmp/checked"
    sed 's/::compile;/::compile_checked;/;s/return compile(/return compile_checked(/' \
        "$here/src/main.mkt" > "$tmp/checked/main.mkt"
    sh "$here/input.sh" "$tmp/checked" compiler statements expr storage scan modules symbols tokens number emit lex > "$tmp/driver"
    "$seed" < "$tmp/driver" > "$tmp/checked.c"
    "${CC:-cc}" -std=c11 -O2 -Werror=return-type "$tmp/checked.c" -o "$tmp/compiler"
    checked=$tmp/compiler
fi

run() {
    label=$1
    expected=$2
    shift 2
    "${CC:-cc}" -std=c11 -O2 -Werror=return-type "$@" "$tmp/program.c" -o "$tmp/program"
    code=0
    "$tmp/program" > "$tmp/out" 2> "$tmp/err" || code=$?
    if [ "$code" -ne "$expected" ]; then
        cat "$tmp/err" >&2
        printf '%s returned %d, expected %d\n' "$label" "$code" "$expected" >&2
        exit 1
    fi
    if [ "$expected" -eq 101 ]; then grep -q 'Makoto runtime check failed' "$tmp/err"; fi
}

reject() {
    code=0
    printf '%s\n' "$2" | "$checked" > "$tmp/bad.c" 2> "$tmp/err" || code=$?
    if [ "$code" -ne 1 ]; then
        printf '%s expected compiler refusal, got status %d\n' "$1" "$code" >&2
        exit 1
    fi
}

sh "$here/input.sh" "$src" ledger > "$tmp/input"
printf 'true\n70\n50\n30\nfalse\n' > "$tmp/expected"

mutate() {
    sed "$1" "$tmp/input" > "$tmp/changed"
    if cmp -s "$tmp/input" "$tmp/changed"; then
        printf 'ledger mutation did not apply (%s)\n' "$1" >&2
        exit 1
    fi
}

for compiler in "$seed" "$checked"; do
    "$compiler" < "$tmp/input" > "$tmp/program.c"
    run ledger 0
    cmp "$tmp/expected" "$tmp/out"
    run ledger-tests 0 -DMAKOTO_TEST
    [ ! -s "$tmp/out" ]

    # The example runner checks proposed states against the contract,
    # including unconditional preconditions for a forbidden state.
    for change in \
        's/=> \[7, 3\]/=> [8, 2]/' \
        's/=> \[1, 0\]/=> [0, 1]/' \
        's/=> \[7, 4\]/=> [7, 3]/' \
        's/0, 1, 3) != true/0, 0, 3) != true/'
    do
        mutate "$change"
        "$compiler" < "$tmp/changed" > "$tmp/program.c"
        run "$change" 101 -DMAKOTO_TEST
    done
done

# The two recursive declarations must decrease independently. Observe
# the induction hypothesis, both assertion branches and the exit claim.
for change in \
    's/sum(s.subrange(0, s.len() - 1))/sum(s)/' \
    's/sum_update(init, i, v)/sum_update(s, i, v)/' \
    's/0 <= i < s.len()/0 < i < s.len()/' \
    's/ == init;/ != init;/' \
    's/ == init.update/ != init.update/' \
    's/ == sum(s) -/ != sum(s) -/' \
    's/let init = s.subrange(0, s.len() - 1)/let init = s.subrange(0, s.len() + 1)/' \
    's/ensures sum(s.update(i, v))/ensures sum(s.update(s.len(), v))/' \
    's/ledger\[i\] == old/ledger[i] != old/' \
    's/!result ==> ledger ==/!result ==> ledger !=/' \
    's/ensures sum(ledger) ==/ensures sum(ledger) !=/' \
    's/ensures result <==>/ensures !result <==>/' \
    's/ledger\[to\] += amount/ledger[to] += 1/' \
    's/0, 2, 30/0, 0, 30/'
do
    mutate "$change"
    "$checked" < "$tmp/changed" > "$tmp/program.c"
    run "$change" 101
done

# A ghost copy must retain values even after two later writes. Update
# a subrange at a nonzero offset and shadow an earlier update, keeping
# the base and both ghost values available for the final comparisons.
"$checked" > "$tmp/program.c" <<'MKT'
mod balances;
fn main() {
    let mut a: [u64; 3] = [u64::MAX, 1, 0];
    balances::move_unit(&mut a);
    assert a[0] == u64::MAX - 1 && a[1] == 2;
}
#file balances
pub fn move_unit(a: &mut [u64]) {
    ghost let before = a;
    a[0] -= 1;
    ghost let middle = a;
    a[1] += 1;
    proof { compare(before, middle, a); }
}
#spec balances
pub fn move_unit(a: &mut [u64])
    requires a.len() == 3 && 0 < a[0] && a[1] < u64::MAX
    ensures a[0] == old(a[0]) - 1 && a[1] == old(a)[1] + 1 && a[2] == old(a[2]);
#proof balances
lemma compare(before: Seq<u64>, middle: Seq<u64>, after: Seq<u64>)
    requires before.len() == 3 && middle.len() == 3 && after.len() == 3
    ensures before[0] == middle[0] + 1 && middle[1] + 1 == after[1]
{
    let changed = before.update(1, 9).subrange(1, 3).update(0, 2);
    assert changed == after.subrange(1, 3);
    assert changed[0] == 2 && before[1] == 1 && middle[1] == 1;
}
MKT
run snapshots 0

for body in 'a[0] += 1;' 'a[1] -= 1;' 'a[2] += 0;'; do
    printf 'fn main() { let mut a: [u64; 2] = [u64::MAX, 0]; %s }\n' "$body" | "$seed" > "$tmp/program.c"
    run "$body" 101
done

for change in \
    '/decreases s.len()/d' \
    's/decreases s.len()/decreases s/' \
    's/decreases s.len()/decreases unknown.len()/' \
    's/let init = s.subrange/let init = s.unknown/' \
    's/sum_update(init, i, v)/sum_update(init, i, false)/' \
    's/init.update(i, v)/init.update(i, false)/' \
    's/old(ledger\[from\])/old(ledger[ledger[to]])/' \
    's/ghost let before = ledger;/ghost let before = amount;/' \
    's/ghost let middle = ledger;/ghost let middle = ledger; ledger[to] = middle[from];/' \
    's/ghost let middle = ledger;/ghost let middle = ledger; let n: usize = middle.len();/' \
    's/ghost let before = ledger;/ghost let before = ledger; before[0] = 2;/' \
    's/=> \[7, 3\]/=> [7]/' \
    's/=> \[7, 3\]/=> [7, true]/'
do
    mutate "$change"
    reject "$change" "$(cat "$tmp/changed")"
done
reject alias 'fn f(a: &mut [u64], b: &[u64]) {} fn main() { let mut a: [u64; 1] = [0]; f(&mut a, &a); }'
reject shared 'fn f(a: &[u64]) { a[0] += 1; } fn main() {}'
reject fixed 'fn f(a: &mut [u64; 2]) {} fn g(b: &mut [u64]) { f(&mut b); } fn main() {}'
reject model-escape 'fn f(a: Seq<u64>) {} fn main() {}'
printf 'Makoto ledger, ghost snapshots, recursive models and transition examples passed\n'
