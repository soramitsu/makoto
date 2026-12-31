#!/bin/sh
# The source prover receives no external graphs, statements or verdicts.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
BIN=${1:?expected a tool directory}
export BIN
source_tool=$BIN/makoto-source
package=$BIN/makoto-package
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-source.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
pkg=$tmp/transfer
mkdir "$pkg"
cp -R "$here/../examples/transfer/src" "$here/../examples/transfer/Kamotsu.toml" "$pkg/"
pin=$tmp/source.lock
bundle=$tmp/release
"$package" lock "$pkg" > "$pin"
sh "$here/release.sh" build "$pkg" "$pin" "$bundle"
sh "$here/release.sh" verify "$pkg" "$pin" "$bundle"
"$bundle/program" > "$tmp/output"
printf 'true 70 50\nfalse 70 50\nfalse 70 18446744073709551614\n' | cmp - "$tmp/output"
proof=$bundle/source.proof
"$source_tool" prove "$pkg" "$pin" > "$tmp/again"
cmp "$proof" "$tmp/again"
"$source_tool" verify "$pkg" "$pin" "$proof" > "$tmp/status"
grep -qx '75 makoto-seed-affine/7 source obligations verified.' "$tmp/status"
"$source_tool" emit "$pkg" "$pin" "$proof" > "$tmp/accepted.c"
"$package" build-locked "$pkg" "$pin" > "$tmp/ordinary.c"
cmp "$tmp/accepted.c" "$tmp/ordinary.c"

reject() {
    why=$1
    shift
    code=0
    "$source_tool" "$@" > "$tmp/out" 2> "$tmp/log" || code=$?
    if [ "$code" != 1 ] || [ -s "$tmp/out" ]; then
        echo "Expected refusal for $why, got exit $code" >&2
        exit 1
    fi
}

reject_bytes() {
    if cmp -s "$proof" "$tmp/changed"; then echo "Ineffective mutation $1" >&2; exit 1; fi
    reject "$1" verify "$pkg" "$pin" "$tmp/changed"
    reject "$1" emit "$pkg" "$pin" "$tmp/changed"
}

sed '1s/affine\/7/affine\/8/' "$proof" > "$tmp/changed"
reject_bytes profile
sed '2s/seed\./bad./' "$proof" > "$tmp/changed"
reject_bytes identity
sed '2s/"goal":"sha256:/"goal":"sha256:0/' "$proof" > "$tmp/changed"
reject_bytes goal
sed '2s/\[\[1\]\]/[[0]]/' "$proof" > "$tmp/changed"
reject_bytes zero
# Keep well-formed positive weights but break coefficient cancellation.
sed 's/\[\[0,1,0/[[0,2,0/' "$proof" > "$tmp/changed"
reject_bytes arithmetic
sed '2d' "$proof" > "$tmp/changed"
reject_bytes missing
sed '2p' "$proof" > "$tmp/changed"
reject_bytes repeated
sed '$d' "$proof" > "$tmp/changed"
reject_bytes truncated
cat "$proof" "$proof" > "$tmp/changed"
reject_bytes trailing
printf 'x' >> "$bundle/program"
if sh "$here/release.sh" verify "$pkg" "$pin" "$bundle" > "$tmp/log" 2>&1; then exit 1; fi

mutate() {
    cp "$pkg/src/$1" "$tmp/original"
    sed "$2" "$tmp/original" > "$pkg/src/$1"
    if cmp -s "$tmp/original" "$pkg/src/$1"; then echo "Ineffective mutation $2" >&2; exit 1; fi
    reject drift verify "$pkg" "$pin" "$proof"
    "$package" lock "$pkg" > "$tmp/new.lock"
    reject refreshed verify "$pkg" "$tmp/new.lock" "$proof"
    reject "$2" prove "$pkg" "$tmp/new.lock"
    mv "$tmp/original" "$pkg/src/$1"
}
mutate bank.mkt 's/from < amount/from > amount/'
mutate bank.mkt 's/to > u64::MAX - amount/to < u64::MAX - amount/'
mutate bank.mkt 's/to += amount/to -= amount/'
mutate bank.spec.mkt 's/old(from) - amount/old(from) + amount/'
mutate bank.spec.mkt 's/10 => 7, 5 => 8/10 => 6, 5 => 8/'
mutate bank.spec.mkt 's/3) != true/3) == true/'
mutate main.mkt 's/assert a + b == 100/assert a + b == 99/'
mutate main.mkt 's/transfer(&mut a, &mut b, 30)/transfer(\&mut a, \&mut a, 30)/'

# Positive and negative cases over all inputs, including the largest u64,
# short-circuit evaluation, a callee's assumptions and a caller obligation.
rm "$pkg/src/bank.mkt" "$pkg/src/bank.spec.mkt"
cat > "$pkg/src/main.mkt" <<'MKT'
fn debit(n: u64) -> u64 requires n > 0 ensures result < n {
    return n - 1;
}
fn checked(x: u64, flag: bool) {
    assert x == u64::MAX || x + 1 > x;
    if flag { return; }
    assert !flag;
}
fn main() {
    let n: u64 = debit(3);
    assert n == 2;
}
MKT
"$package" lock "$pkg" > "$pin"
"$source_tool" prove "$pkg" "$pin" > "$tmp/small"
"$source_tool" verify "$pkg" "$pin" "$tmp/small"
"$source_tool" emit "$pkg" "$pin" "$tmp/small" > "$tmp/small.c"
"${CC:-cc}" -std=c11 -O2 "$tmp/small.c" -o "$tmp/small"
"$tmp/small"
for edit in 's/requires n > 0//' 's/result < n/result > n/' 's/debit(3)/debit(0)/' \
    's/assert !flag/assert flag/' 's/x == u64::MAX || //' 's/return;/assert false; return;/'; do
    mutate main.mkt "$edit"
done
for body in 'assert false;' 'let a: u8 = 255; let b: u8 = a + 1; assert true;' \
    'while false decreases 1 {} assert true;' 'assert 7u32 == 7u64;' \
    'assert true; assume false;'; do
    printf 'fn main() { %s }\n' "$body" > "$pkg/src/main.mkt"
    "$package" lock "$pkg" > "$pin"
    reject "$body" prove "$pkg" "$pin"
done
printf 'fn main() { assert ' > "$pkg/src/main.mkt"
i=0
while [ "$i" -lt 70 ]; do printf '!' >> "$pkg/src/main.mkt"; i=$((i + 1)); done
printf 'true; }\n' >> "$pkg/src/main.mkt"
"$package" lock "$pkg" > "$pin"
reject depth prove "$pkg" "$pin"
echo 'Source proof, locked rebuild, false claims, unsupported forms and evidence mutations passed.'

# Generalize the writable counter at the loop head. An invalid invariant
# or measure must fail even when the call in main happens to terminate.
cat > "$pkg/src/main.mkt" <<'MKT'
fn remaining(n: usize) -> usize ensures result == n {
    let mut i: usize = 0;
    while i < n
        invariant i <= n
        decreases n - i
    {
        i += 1;
    }
    return i;
}
fn main() {
    let count: usize = remaining(5);
    assert count == 5;
}
MKT
"$package" lock "$pkg" > "$pin"
"$source_tool" prove "$pkg" "$pin" > "$proof"
"$source_tool" verify "$pkg" "$pin" "$proof"
for edit in 's/invariant i <= n/invariant i < n/' 's/n - i/n/' 's/i += 1/i += 2/' \
    's/i += 1/i += 0/' 's/ensures result == n/ensures result < n/' 's/invariant i <= n//'; do
    mutate main.mkt "$edit"
done

# Array safety and both pointwise postconditions. The second states that
# every word outside [lo, hi) is equal to the entry snapshot.
pkg=$tmp/fill
bundle=$tmp/words
mkdir "$pkg"
cp -R "$here/../examples/fill/src" "$here/../examples/fill/Kamotsu.toml" "$pkg/"
"$package" lock "$pkg" > "$pin"
sh "$here/release.sh" build "$pkg" "$pin" "$bundle"
sh "$here/release.sh" verify "$pkg" "$pin" "$bundle"
"$bundle/program" > "$tmp/words.output"
printf '0 7 7 7 \n0 7 7 7 \n3 3 7 7 \n' | cmp - "$tmp/words.output"
proof=$bundle/source.proof
"$source_tool" verify "$pkg" "$pin" "$proof" > "$tmp/status"
grep -qx '103 makoto-seed-affine/7 source obligations verified.' "$tmp/status"
sed '1s/affine\/7/affine\/6/' "$proof" > "$tmp/changed"
reject_bytes earlier-profile
mutate buffer.mkt 's/a\[i\] = v/a[i] = 0/'
mutate buffer.mkt 's/a\[i\] = v/a[hi] = v/'
mutate buffer.mkt 's/i += 1/i += 2/'
mutate buffer.mkt 's/i < hi/i <= hi/'
mutate buffer.mkt 's/decreases hi - i/decreases hi/'
mutate buffer.mkt 's/k < lo || i <= k/k < lo || lo <= k/'
mutate buffer.spec.mkt 's/lo <= hi <= a.len()/lo <= hi/'
mutate buffer.spec.mkt 's/a\[i\] == v/a[i] != v/'
mutate buffer.spec.mkt 's/i < lo || hi <= i/i < hi || hi <= i/'
mutate buffer.spec.mkt 's/1, 9, 9/1, 9, 8/'
mutate main.mkt 's/fill(&mut buf, 1, 4, 7)/fill(\&mut buf, 1, 5, 7)/'
echo 'Scalar induction, quantified range fill, bounds, frame and measure controls passed.'

# Constructor splits, nested calls and ordered symbolic reads. The contract
# and two narrowing branches must hold for every sorted u32 sequence.
pkg=$tmp/search
bundle=$tmp/indices
mkdir "$pkg"
cp -R "$here/../examples/search/src" "$here/../examples/search/Kamotsu.toml" "$pkg/"
"$package" lock "$pkg" > "$pin"
sh "$here/release.sh" build "$pkg" "$pin" "$bundle"
sh "$here/release.sh" verify "$pkg" "$pin" "$bundle"
"$bundle/program" > "$tmp/indices.output"
printf '3\nnone\n0\n5\nnone\nfound at 4\n' | cmp - "$tmp/indices.output"
proof=$bundle/source.proof
"$source_tool" verify "$pkg" "$pin" "$proof" > "$tmp/status"
grep -qx '101 makoto-seed-affine/7 source obligations verified.' "$tmp/status"
sed '/\.10\.[0-9]*"/d' "$proof" > "$tmp/changed"
reject_bytes missing-midpoints
mutate search.mkt 's/lo < hi/lo <= hi/'
mutate search.mkt 's/lo = mid + 1/lo = mid/'
mutate search.mkt 's/hi = mid/hi = mid + 1/'
mutate search.mkt 's/hi - lo) \/ 2/hi - lo) \/ 1/'
mutate search.mkt 's/lo + (hi/hi + (hi/'
mutate search.mkt 's/v < target/v <= target/'
mutate search.mkt 's/v > target/v >= target/'
mutate search.mkt 's/return Some(mid)/return Some(lo)/'
mutate search.mkt 's/return Some(mid)/return None/'
mutate search.mkt 's/data\[i\] < target/data[i] > target/'
mutate search.mkt 's/data\[i\] > target/data[i] < target/'
mutate search.mkt 's/decreases hi - lo/decreases hi/'
mutate search.spec.mkt 's/requires sorted(data)//'
mutate search.spec.mkt 's/a\[i\] <= a\[j\]/a[i] <= a[i]/'
mutate search.spec.mkt 's/j in i\.\./j in 1../'
mutate search.spec.mkt 's/data\[k\] == target/data[k] != target/'
mutate search.spec.mkt 's/data\[i\] != target/data[i] == target/'
mutate search.spec.mkt 's/== Some(1)/== Some(2)/'
mutate main.mkt 's/1, 3, 5, 7/1, 5, 3, 7/'
mutate main.mkt 's/r != None/r == None/'
mutate main.mkt 's/None => print_str("none")/None => print_uint(0u64 - 1u64)/'

# Rename the predicate and both binders. They are resolved from source,
# and the proof header must be rebuilt over the changed input.
sed 's/sorted/ordered/g;/j in i/s/|i in/|left in/g;s/j in i/next_index in left/g;s/a\[i\] <= a\[j\]/a[left] <= a[next_index]/g' "$pkg/src/search.spec.mkt" > "$tmp/renamed"
cp "$tmp/renamed" "$pkg/src/search.spec.mkt"
"$package" lock "$pkg" > "$pin"
"$source_tool" prove "$pkg" "$pin" > "$tmp/names"
"$source_tool" verify "$pkg" "$pin" "$tmp/names"
echo 'Search induction, option arms, sorted reads, midpoint and mutation checks passed.'

# Bitwise expressions use a parity set of input words and a literal mask.
# Both the lemma declaration and all reached proof calls are obligations.
pkg=$tmp/mask
bundle=$tmp/toggled
mkdir "$pkg"
cp -R "$here/../examples/mask/src" "$here/../examples/mask/Kamotsu.toml" "$pkg/"
"$package" lock "$pkg" > "$pin"
sh "$here/release.sh" build "$pkg" "$pin" "$bundle"
sh "$here/release.sh" verify "$pkg" "$pin" "$bundle"
"$bundle/program" > "$tmp/mask.output"
printf '61455\n61680\n' | cmp - "$tmp/mask.output"
proof=$bundle/source.proof
"$source_tool" verify "$pkg" "$pin" "$proof" > "$tmp/status"
grep -qx '17 makoto-seed-affine/7 source obligations verified.' "$tmp/status"
sed '$d' "$proof" > "$tmp/changed"
reject_bytes missing-lemma
mutate mask.mkt 's/x \^ m/x ^ x/'
mutate mask.spec.mkt 's/x \^ m/x ^ 1u32/'
mutate mask.spec.mkt 's/result == toggled/result != toggled/'
mutate mask.spec.mkt 's/== 0b1100/== 0b1110/'
mutate mask.proof.mkt 's/assert (x \^ m) \^ m/assert (x ^ m) ^ x/'
mutate mask.proof.mkt 's/== x by bits/!= x by bits/'
mutate mask.proof.mkt 's/by bits/by assumed/'
mutate mask.proof.mkt 's/) == x$/) != x/'
mutate mask.proof.mkt 's/ensures toggled/requires x == 0 ensures toggled/'
mutate mask.proof.mkt 's/pub lemma/lemma/'
mutate main.mkt 's/toggle_twice(w, 0xFF)/toggle(w, 0xFF)/'
mutate main.mkt 's/0b101);/0b100);/'
# Test symbolic cancellation with another input, a different operand order
# and nonzero constants. Changing a single bit invalidates the theorem.
cat > "$pkg/src/mask.proof.mkt" <<'MKT'
pub lemma toggle_twice(x: u32, m: u32)
    ensures toggled(m, toggled(x, m)) == x
{
    assert (x ^ m ^ 0x80000000u32) ^ x ^ 0x80000000u32 == m by bits;
}
MKT
"$package" lock "$pkg" > "$pin"
"$source_tool" prove "$pkg" "$pin" > "$tmp/parity"
"$source_tool" verify "$pkg" "$pin" "$tmp/parity"
proof=$tmp/parity
mutate mask.proof.mkt 's/0x80000000u32)/0x80000001u32)/'
echo 'Symbolic XOR cancellation, lemma calls and proof companion controls passed.'

# Byte pair decomposition proves both directions for arbitrary words,
# independently of the original executable cases.
pkg=$tmp/codec
bundle=$tmp/encoded
mkdir "$pkg"
cp -R "$here/../examples/codec/src" "$here/../examples/codec/Kamotsu.toml" "$pkg/"
"$package" lock "$pkg" > "$pin"
sh "$here/release.sh" build "$pkg" "$pin" "$bundle"
sh "$here/release.sh" verify "$pkg" "$pin" "$bundle"
"$bundle/program" > "$tmp/encoded.output"
printf '48879\n52 18\n' | cmp - "$tmp/encoded.output"
proof=$bundle/source.proof
"$source_tool" verify "$pkg" "$pin" "$proof" > "$tmp/status"
grep -qx '86 makoto-seed-affine/7 source obligations verified.' "$tmp/status"
sed '/\.11\.[0-9]*"/d' "$proof" > "$tmp/changed"
reject_bytes missing-narrowing
mutate codec.mkt 's/(x \& 0xFF) as u8/x as u8/'
mutate codec.mkt 's/(x >> 8) as u8/(x \& 255) as u8/'
mutate codec.mkt 's/b\[1\]/b[0]/'
mutate codec.mkt 's/b\[0\]/b[2]/'
mutate codec.mkt 's/<< 8/<< 7/'
mutate codec.mkt 's/0xFF/0xFE/'
mutate codec.spec.mkt 's/push(x % 256)/push(x \/ 256)/'
mutate codec.spec.mkt 's/push(x \/ 256)/push(x % 256)/'
mutate codec.spec.mkt 's/lo + 256 \* hi/lo + 256 * lo/'
mutate codec.spec.mkt 's/ensures result\[1\]/ensures result[0]/'
mutate codec.spec.mkt 's/== \[0x34, 0x12\]/== [0x12, 0x34]/'
mutate codec.proof.mkt 's/x < 65536/x < 65537/'
mutate codec.proof.mkt 's/hi < 256/hi < 257/'
mutate codec.proof.mkt 's/== lo by arith/== hi by arith/'
mutate codec.proof.mkt 's/== hi by arith/== lo by arith/'
mutate codec.proof.mkt 's/== x by arith/!= x by arith/'
mutate codec.proof.mkt 's/== \[lo, hi\]/== [hi, lo]/'
mutate codec.proof.mkt 's/encode_spec(x)\[1\]/encode_spec(x)[0]/'
mutate wire.spec.mkt 's/ensures result == x/ensures result != x/'
mutate wire.mkt 's/let bytes = encode(x)/let bytes = encode(0)/'
mutate main.mkt 's/assert y == 0/assert y != 0/'
# Switch operand order while retaining disjoint byte positions.
sed 's/lo + 256 \* hi/256 * hi + lo/' "$pkg/src/codec.spec.mkt" > "$tmp/commuted"
cp "$tmp/commuted" "$pkg/src/codec.spec.mkt"
"$package" lock "$pkg" > "$pin"
"$source_tool" prove "$pkg" "$pin" > "$tmp/commuted.proof"
"$source_tool" verify "$pkg" "$pin" "$tmp/commuted.proof"
echo 'Byte array round trips, narrowing, mathematical models and mutation controls passed.'

# Signed machine division must establish both definedness conditions.
# The proof companion also covers MIN / -1 in the mathematical domain.
pkg=$tmp/divrem
bundle=$tmp/quotients
mkdir "$pkg"
cp -R "$here/../examples/divrem/src" "$here/../examples/divrem/Kamotsu.toml" "$pkg/"
"$package" lock "$pkg" > "$pin"
sh "$here/release.sh" build "$pkg" "$pin" "$bundle"
sh "$here/release.sh" verify "$pkg" "$pin" "$bundle"
"$bundle/program" > "$tmp/quotients.output"
printf '%s\n' -3 -1 -3 1 undefined undefined undefined | cmp - "$tmp/quotients.output"
proof=$bundle/source.proof
"$source_tool" verify "$pkg" "$pin" "$proof" > "$tmp/status"
grep -qx '51 makoto-seed-affine/7 source obligations verified.' "$tmp/status"
for class in 12 13; do
    sed "/\\.$class\\.[0-9]*\"/d" "$proof" > "$tmp/changed"
    reject_bytes missing-sign-or-divisor
done
mutate divrem.mkt 's/if y == 0 {/if y == 1 {/'
mutate divrem.mkt 's/x == i32::MIN/x == i32::MAX/'
mutate divrem.mkt 's/y == -1/y == 1/'
mutate divrem.mkt 's/x \/ y/x % y/'
mutate divrem.mkt 's/x % y/x \/ y/'
mutate divrem.mkt 's/Some(x \/ y)/Some(y \/ x)/'
mutate divrem.mkt 's/Some(x % y)/Some(y % x)/'
mutate divrem.spec.mkt 's/!(x == i32::MIN/!(x == i32::MAX/'
mutate divrem.spec.mkt 's/if v < 0/if v > 0/'
mutate divrem.spec.mkt 's/if x >= 0/if x > 0/'
mutate divrem.spec.mkt 's/{ -(-x \/ y) }/{ x \/ y }/'
mutate divrem.spec.mkt 's/x - tquot(x, y)/x + tquot(x, y)/'
mutate divrem.spec.mkt 's/q == tquot/q == trem/'
mutate divrem.spec.mkt 's/r == trem/r == tquot/'
mutate divrem.spec.mkt 's/Some(-3)/Some(-4)/'
mutate divrem.proof.mkt 's/if x >= 0/if x >= -1/'
mutate divrem.proof.mkt 's/requires y != 0/requires x != 0/'
mutate divrem.proof.mkt 's/== x \/ y/!= x \/ y/'
mutate divrem.proof.mkt 's/== -(-x \/ y)/== x \/ y/'
mutate divrem.proof.mkt 's/ \* y +/ * x +/'
mutate divrem.proof.mkt 's/ + trem/ - trem/'
mutate divrem.proof.mkt 's/ < abs/ >= abs/'
mutate divrem.proof.mkt 's/== (x < 0)/== (x > 0)/'
mutate main.mkt 's/Some(-1)/Some(1)/'
# Model recognition follows the declaration and parameters, not their names.
for file in divrem.spec.mkt divrem.proof.mkt; do
    sed 's/tquot/trunc_q/g;s/trem/trunc_r/g;s/abs(/magnitude(/g' "$pkg/src/$file" > "$tmp/renamed"
    cp "$tmp/renamed" "$pkg/src/$file"
done
"$package" lock "$pkg" > "$pin"
"$source_tool" prove "$pkg" "$pin" > "$tmp/renamed.proof"
"$source_tool" verify "$pkg" "$pin" "$tmp/renamed.proof"
echo 'Signed quotient, remainder, sign split and definedness controls passed.'

# Transfer between two arbitrary slots. The checked induction derives the
# sum-update rule from the recursive definition and both prefix cases.
pkg=$tmp/ledger
bundle=$tmp/balances
mkdir "$pkg"
cp -R "$here/../examples/ledger/src" "$here/../examples/ledger/Kamotsu.toml" "$pkg/"
"$package" lock "$pkg" > "$pin"
sh "$here/release.sh" build "$pkg" "$pin" "$bundle"
sh "$here/release.sh" verify "$pkg" "$pin" "$bundle"
"$bundle/program" > "$tmp/balances.output"
printf 'true\n70\n50\n30\nfalse\n' | cmp - "$tmp/balances.output"
proof=$bundle/source.proof
"$source_tool" verify "$pkg" "$pin" "$proof" > "$tmp/status"
grep -qx '218 makoto-seed-affine/7 source obligations verified.' "$tmp/status"
for class in 14 15 16 17; do
    sed "/\\.$class\\.[0-9]*\"/d" "$proof" > "$tmp/changed"
    reject_bytes missing-index-or-induction
done
mutate ledger.mkt 's/ledger\[from\] < amount/ledger[from] > amount/'
mutate ledger.mkt 's/ledger\[to\] > u64::MAX/ledger[to] >= u64::MAX/'
mutate ledger.mkt 's/ledger\[from\] -=/ledger[from] +=/'
mutate ledger.mkt 's/ledger\[to\] += amount/ledger[to] += 0/'
mutate ledger.mkt 's/ledger\[to\] +=/ledger[from] +=/'
mutate ledger.mkt '/sum_update(before/d'
mutate ledger.mkt 's/sum_update(middle, to/sum_update(before, to/'
mutate ledger.mkt 's/middle\[from\]/middle[to]/'
mutate ledger.mkt 's/from as int/to as int/'
mutate ledger.mkt 's/ghost let middle = ledger/ghost let middle = before/'
mutate ledger.spec.mkt 's/ + s\[s.len()/ - s[s.len()/'
mutate ledger.spec.mkt 's/subrange(0, s.len() - 1)/subrange(0, s.len())/'
mutate ledger.spec.mkt 's/ \&\& from != to//'
mutate ledger.spec.mkt 's/from < ledger.len()/from <= ledger.len()/'
mutate ledger.spec.mkt 's/ledger\[from\] == old(ledger\[from\])/ledger[from] == old(ledger[to])/'
mutate ledger.spec.mkt 's/i != from \&\& i != to/i != from/'
mutate ledger.spec.mkt 's/sum(ledger) == sum/sum(ledger) != sum/'
mutate ledger.spec.mkt 's/sum(ledger) == sum(old(ledger))/sum(ledger) == sum(old(ledger)) + 1/'
mutate ledger.spec.mkt 's/\[7, 3\]/[7, 4]/'
mutate ledger.proof.mkt 's/0 <= i < s.len()/0 <= i <= s.len()/'
mutate ledger.proof.mkt 's/sum(s) - s\[i\]/sum(s) + s[i]/'
mutate ledger.proof.mkt 's/decreases s.len()/decreases i/'
mutate ledger.proof.mkt 's/if i ==/if i !=/'
mutate ledger.proof.mkt 's/sum_update(init/sum_update(s/'
mutate ledger.proof.mkt 's/== init.update(i, v)/== init/'
mutate main.mkt 's/0, 2, 30/0, 3, 30/'
mutate main.mkt 's/i += 1/i += 0/'
mutate main.mkt 's/assert !ok;/assert ok;/'
# Exact recognition is by token identity modulo binder renaming.
for file in ledger.mkt ledger.spec.mkt ledger.proof.mkt; do
    sed 's/sum_update/replace_balance/g;s/sum(/balances(/g;s/init/prefix/g' "$pkg/src/$file" > "$tmp/renamed"
    cp "$tmp/renamed" "$pkg/src/$file"
done
"$package" lock "$pkg" > "$pin"
"$source_tool" prove "$pkg" "$pin" > "$tmp/balances.proof"
"$source_tool" verify "$pkg" "$pin" "$tmp/balances.proof"
echo 'Checked updates, frame, prefix induction and balance controls passed.'
