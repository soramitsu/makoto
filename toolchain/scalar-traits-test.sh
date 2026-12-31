#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-scalar-traits.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Trait dispatch failed (%s)\n' "$1" >&2; exit 1; }
build() {
    "$1" < "$2" > "$work/test.c" || fail "$2"
    set -- -std=c11 -Werror=return-type -O1
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$work/test.c" -o "$work/test"
}
mutate() {
    sed "$1" "$work/main.mkt" > "$work/bad.mkt"
    if cmp -s "$work/main.mkt" "$work/bad.mkt"; then fail "$1 absent"; fi
}
trap_bad() {
    mutate "$1"
    build "$checked" "$work/bad.mkt"
    rc=0
    "$work/test" > "$work/out" 2> "$work/err" || rc=$?
    [ "$rc" -eq 101 ] || fail "$1"
}
cat > "$work/main.mkt" <<'MKT'
mod check;
use check::Choice;
use check::Retain;
fn main() {
    let a = 11u64;
    let b = 4u64;
    let x = u64::choose(&a, &b);
    assert x == 11;
    let y = u64::choose(&b, &a);
    assert y == 11;
    let same = u64::hold(&x);
    assert same == x;
}
#file check
impl Marker for u64 {}
impl Retain for u64 {}
impl Choice for u64 {
    spec fn before(a: u64, b: u64) -> bool { a <= b }
    fn choose(&self, other: &u64) -> u64 {
        if self < other { other } else { self }
    }
    lemma reflexive(a: u64) {}
}
#spec check
pub trait Marker {}
pub trait Retain {
    fn hold(&self) -> Self
        ensures result == self
    { self }
}
pub trait Choice: Marker {
    spec fn before(a: Self, b: Self) -> bool;
    fn choose(&self, other: &Self) -> Self
        ensures Self::before(self, result) && Self::before(other, result)
        ensures result == self || result == other;
    lemma reflexive(a: Self)
        ensures Self::before(a, a);
}
example u64::choose(1, 7) admits 7;
example u64::choose(5, 2) forbids 2;
example u64::hold(7) admits 7;
example u64::hold(7) forbids 8;
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
done
trap_bad 's/if self < other/if self > other/'
trap_bad 's/result == self$/result != self/'
trap_bad 's/a <= b/a > b/'
trap_bad 's/ensures result == self || result == other;/ensures result == self \&\& result == other;/'
for change in '/use check::Choice;/d' \
    '/use check::Retain;/d' \
    's/use check::Choice;/use check::Marker;/' \
    's/use check::Choice;/use wrong::Choice;/' \
    's/use check::Choice;/use check::Choice; use check::Choice;/' \
    's/choose(\&a, \&b)/choose(a, b)/' \
    's/choose(\&a, \&b)/choose(\&a, b)/' \
    's/choose(\&a, \&b)/choose(\&a, \&mut b)/' \
    's/choose(\&a, \&b)/choose(\&a, \&b, \&a)/' \
    's/choose(\&a, \&b)/choose(\&a)/' \
    's/choose(\&a, \&b)/choose(\&a, \&unknown)/' \
    's/Choice: Marker/Choice: Absent/' \
    's/impl Choice for u64/impl Choice for u32/' \
    's/impl Choice for u64/impl Absent for u64/' \
    's/impl Retain for u64 {}/impl Retain for u64 { fn extra(\&self) -> u64 { self } }/' \
    's/other: \&u64/other: \&u32/' \
    's/other: \&u64/other: \&mut u64/' \
    's/other: \&u64/second: \&u64/' \
    's/other: \&Self/other: Self/' \
    's/other: \&u64) -> u64/other: \&u64) -> u32/' \
    '/lemma reflexive(a: u64)/d' \
    's/{ self }$/{ unknown }/' \
    's/let a = 11u64;/let __mk_receiver = 1u64; let a = 11u64;/'
do
    mutate "$change"
    rc=0
    "$checked" < "$work/bad.mkt" > "$work/test.c" 2> "$work/error" || rc=$?
    [ "$rc" = 1 ] || fail "$change"
done
echo "Scalar trait dispatch passed both modes, 4 traps and 23 refusals."

# Check the same owned return directly and through an imported trait.
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
sh "$here/input.sh" "$here/maintainer/imported_teacher" cases_shape learn_failure learn_geometry >"$work/teacher"
sed 's/Err(hushed(e))/Err(e)/' "$work/teacher" >"$work/unsuppressed"
if cmp -s "$work/teacher" "$work/unsuppressed"; then fail 'missing error conversion'; fi
printf '1956\n' >"$work/expected"
for mode in regular guarded; do
    compiler=$seed
    expected=4
    if [ "$mode" = guarded ]; then compiler=$checked; expected=101; fi
    for f in "$here/maintainer/message_arms.mkt" "$work/teacher"; do
        build "$compiler" "$f"
        "$work/test" >"$work/actual" 2>"$work/errors" || fail "$mode owned result"
        cmp "$work/actual" "$work/expected"
        test ! -s "$work/errors"
    done
    build "$compiler" "$work/unsuppressed"
    rc=0
    "$work/test" >"$work/actual" 2>"$work/errors" || rc=$?
    test "$rc" = "$expected" || fail "$mode imported contract"
    test ! -s "$work/actual"
    if [ "$mode" = guarded ]; then
        grep -Fxq 'Makoto runtime check failed' "$work/errors"
    else
        test ! -s "$work/errors"
    fi
done
echo "Owned match arms and imported teacher passed both modes, including a checked contract failure."

# Both implementations import the same trait and return an owned result.
sh "$here/input.sh" "$here/maintainer/nominal_teachers" cases_shape learn_failure learn_geometry >"$work/pair"
sed '/^#file cases_shape$/,/^#file learn_failure$/s/Err(hushed(e))/Err(e)/' "$work/pair" >"$work/table"
sed '/^#file learn_geometry$/,/^#spec cases_shape$/s/Err(hushed(e))/Err(e)/' "$work/pair" >"$work/always"
printf '19563\n' >"$work/full"
printf '1956' >"$work/partial"
for file in table always; do
    if cmp -s "$work/pair" "$work/$file"; then fail "$file conversion absent"; fi
done
for mode in regular guarded; do
    compiler=$seed
    if [ "$mode" = guarded ]; then compiler=$checked; fi
    build "$compiler" "$work/pair"
    "$work/test" >"$work/actual" 2>"$work/errors" || fail "$mode both receivers"
    cmp "$work/full" "$work/actual"
    test ! -s "$work/errors"
    for file in table always; do
        build "$compiler" "$work/$file"
        rc=0
        "$work/test" >"$work/actual" 2>"$work/errors" || rc=$?
        if [ "$file" = table ]; then
            test ! -s "$work/actual"
            expected=4
        else
            cmp "$work/partial" "$work/actual"
            expected=8
        fi
        if [ "$mode" = guarded ]; then
            expected=101
            grep -Fxq 'Makoto runtime check failed' "$work/errors"
        else
            test ! -s "$work/errors"
        fi
        test "$rc" = "$expected" || fail "$mode $file contract"
    done
done
echo 'Both Teacher implementations and the two separate error paths passed.'

# Keep typed error transfer, allocation and the reserved path separate.
samples=$here/maintainer
cp "$samples/signed_copy_error.mkt" "$work/signed"
cp "$samples/signed_reserved.mkt" "$work/reserved"
sh "$here/input.sh" "$samples/signed_filled" learn_failure ml_vec >"$work/filled"
sed 's/old(v).len() + 1/old(v).len() + 2/' "$work/reserved" >"$work/length"
sed 's/== capacity(old(v))/!= capacity(old(v))/' "$work/reserved" >"$work/capacity"
sed 's/vec_try_reserve(\&mut data, 3)/true/' "$work/reserved" >"$work/exhausted"
for altered in length capacity exhausted; do
    if cmp -s "$work/reserved" "$work/$altered"; then fail "$altered control absent"; fi
done
for compiler in "$seed" "$checked"; do
    for sample in signed filled reserved; do
        build "$compiler" "$work/$sample"
        "$work/test" >"$work/actual" 2>"$work/errors"
        test ! -s "$work/errors"
        case "$sample" in
            signed) expected=217 ;;
            filled) expected=310 ;;
            reserved) expected=3 ;;
        esac
        printf '%s\n' "$expected" | cmp - "$work/actual"
    done
    for altered in length capacity exhausted; do
        build "$compiler" "$work/$altered"
        rc=0
        "$work/test" >"$work/actual" 2>"$work/errors" || rc=$?
        test "$rc" = 101 || fail "$altered contract"
        test ! -s "$work/actual"
        printf 'Makoto runtime check failed\n' | cmp - "$work/errors"
    done
done
echo 'Signed vectors, fallible filling, stable capacity and three contract traps passed in both modes.'

# Shared receivers of a Copy record are read without changing either
# operand. A changed model is detectable only when checking contracts.
sh "$here/input.sh" "$samples/record_key" ml_sort learn_bit_tree >"$work/order"
printf '20739\n' >"$work/pairs"
sed 's/a.bit <= b.bit/a.bit < b.bit/' "$work/order" >"$work/strict-model"
sed 's/self.bit <= other.bit/self.bit < other.bit/' "$work/order" >"$work/strict-code"
for mode in regular guarded; do
    compiler=$seed
    if [ "$mode" = guarded ]; then compiler=$checked; fi
    for sample in order strict-model strict-code; do
        build "$compiler" "$work/$sample"
        rc=0
        "$work/test" >"$work/actual" 2>"$work/errors" || rc=$?
        case "$sample/$mode" in
            strict-code/*|strict-model/guarded)
                test "$rc" = 101 || fail "$sample $mode contract"
                test ! -s "$work/actual"
                printf 'Makoto runtime check failed\n' | cmp - "$work/errors"
                ;;
            *)
                test "$rc" = 0 || fail "$sample $mode"
                cmp "$work/pairs" "$work/actual"
                test ! -s "$work/errors"
                ;;
        esac
    done
    while IFS= read -r change; do
        sed "$change" "$work/order" >"$work/invalid-order"
        if cmp -s "$work/order" "$work/invalid-order"; then fail "$change absent"; fi
        rc=0
        "$compiler" <"$work/invalid-order" >"$work/invalid.c" 2>"$work/errors" || rc=$?
        test "$rc" = 1 || fail "$change $mode"
    done <<'CHANGES'
/^use ml_sort::Key;/d
s/pub trait Key/trait Key/
s/use ml_sort::Key;/use ml_sort::Key; use ml_sort::Key;/
/derive(Copy)/d
s/pub column: usize/column: usize/
/lemma le_total(a: Bit/d
/lemma le_trans(a: Bit/d
s/Self::le(self, other)/Self::le(other, self)/
s/Self::le(a, c)/Self::le(c, a)/
s/other: \&Bit/other: Bit/
s/at_most(\&a, \&b)/at_most(\&a, \&mut b)/
s/at_most(\&a, \&b)/at_most(\&i, \&j)/
s/example Bit::/example Self::/
s/let v =/let __mk_receiver = true; let v =/
CHANGES
done
echo 'Record order passed 20,739 pairs, changed code and model, and 14 refusals per mode.'

# Read a named receiver and a single indexed element in either order.
sh "$here/input.sh" "$samples/indexed_key" ml_sort learn_bit_tree >"$work/search"
printf '18719\n' >"$work/search.expected"
sed 's/set\[i\].at_most(\&x)/x.at_most(\&set[i])/' "$work/search" >"$work/reverse"
sed 's/ \&\& set\[i\].at_most(\&x)//' "$work/search" >"$work/dropped"
sed 's/i < set.len()/i <= set.len()/' "$work/search" >"$work/one-past"
for compiler in "$seed" "$checked"; do
    build "$compiler" "$work/search"
    "$work/test" >"$work/actual" 2>"$work/errors"
    cmp "$work/search.expected" "$work/actual"
    test ! -s "$work/errors"
    for edit in reverse dropped one-past; do
        if cmp -s "$work/search" "$work/$edit"; then fail "unchanged $edit"; fi
        build "$compiler" "$work/$edit"
        rc=0
        "$work/test" >"$work/actual" 2>"$work/errors" || rc=$?
        test "$rc" = 101 && test ! -s "$work/actual" || fail "$edit"
        printf 'Makoto runtime check failed\n' | cmp - "$work/errors"
    done
    while IFS= read -r change; do
        sed "$change" "$work/search" >"$work/invalid-search"
        if cmp -s "$work/search" "$work/invalid-search"; then fail "$change absent"; fi
        rc=0
        "$compiler" <"$work/invalid-search" >"$work/invalid.c" 2>"$work/errors" || rc=$?
        test "$rc" = 1 || fail "$change"
    done <<'CHANGES'
s/at_most(\&a\[mid\])/at_most(a[mid])/
s/at_most(\&a\[mid\])/at_most(\&mut a[mid])/
s/at_most(\&a\[mid\])/at_most(\&a[false])/
s/at_most(\&a\[mid\])/at_most(\&lo)/
s/at_most(\&a\[mid\])/at_most(\&a[mid], \&x)/
s/set\[i\].at_most/i.at_most/
s/set\[i\].at_most/set[true].at_most/
s/set\[i\].at_most/set[i].le/
CHANGES
done
echo 'Record search passed 18,705 prefix queries, nine gap and empty queries, five endpoint pairs, three traps and eight refusals per mode.'

# The two runs use independent cursors. Even on an empty right run,
# a guarded merge never reads its first item. Removing its guard must
# compile with inferred bool and then fail at the actual indexed read.
for compiler in "$seed" "$checked"; do
    while IFS= read -r change; do
        sed "$change" "$work/search" >"$work/altered-merge"
        if cmp -s "$work/search" "$work/altered-merge"; then fail "$change absent"; fi
        build "$compiler" "$work/altered-merge"
        rc=0
        "$work/test" >"$work/actual" 2>"$work/errors" || rc=$?
        test "$rc" = 101 && test ! -s "$work/actual" || fail "$change"
        printf 'Makoto runtime check failed\n' | cmp - "$work/errors"
    done <<'CHANGES'
s/j >= hi || //
s/keys\[a\[i\]\]/keys[a[hi]]/
s/keys\[a\[j\]\]/keys[a[hi]]/
s/keys\[a\[i\]\].at_most(\&keys\[a\[j\]\])/keys[a[j]].at_most(\&keys[a[i]])/
CHANGES
    while IFS= read -r change; do
        sed "$change" "$work/search" >"$work/invalid-merge"
        if cmp -s "$work/search" "$work/invalid-merge"; then fail "$change absent"; fi
        rc=0
        "$compiler" <"$work/invalid-merge" >"$work/invalid.c" 2>"$work/errors" || rc=$?
        test "$rc" = 1 || fail "$change"
    done <<'CHANGES'
s/keys\[a\[j\]\]/keys[a[false]]/
s/keys\[a\[i\]\]/keys[keys[i]]/
s/keys\[a\[j\]\]/keys[a[a[j]]]/
s/keys\[a\[j\]\]/keys[a[j + 0]]/
s/\&keys\[a\[j\]\]/\&mut keys[a[j]]/
s/\&keys\[a\[j\]\]/keys[a[j]]/
s/let left = j >= hi || /let left = (i < false) || /
s/let left = j >= hi || /let left = ((i < mid) \&\& ) || /
CHANGES
done
echo 'Stable merge passed 23,120 ranks, four traps and eight refusals per mode.'

# One Copy-bounded signed producer, its private helper and their lemma.
# The helper keeps its sequence contract, ghost copy and proof block.
sh "$here/input.sh" "$samples/signed_generic" ml_vec >"$work/generic"
sed 's/put<T>/put/;s/pushed<T>/pushed/;s/filled<T: Copy>/filled/;s/Seq<T>/Seq<i64>/g;s/Vec<T>/Vec<i64>/g;s/x: T)/x: i64)/' \
    "$work/generic" >"$work/closed"
sed 's/ensures v@ == old(v)@.push(x)/ensures v@ == old(v)@.push(17i64)/' "$work/generic" >"$work/post"
sed 's/requires t == s.push(x)/requires t == s.push(17i64)/' "$work/generic" >"$work/premise"
sed 's/ensures t.len() == s.len() + 1/ensures t.len() == s.len() + 2/' "$work/generic" >"$work/law"
for altered in closed post premise law; do
    if cmp -s "$work/generic" "$work/$altered"; then fail "$altered control absent"; fi
done
for compiler in "$seed" "$checked"; do
    build "$compiler" "$work/generic"
    "$work/test" >"$work/actual" 2>"$work/errors"
    printf '310\n' | cmp - "$work/actual"
    test ! -s "$work/errors"
    # The instance must be exactly the program written for i64 by hand.
    "$compiler" <"$work/generic" >"$work/instance.c"
    "$compiler" <"$work/closed" >"$work/closed.c"
    cmp "$work/instance.c" "$work/closed.c"
    for altered in post premise law; do
        build "$compiler" "$work/$altered"
        rc=0
        "$work/test" >"$work/actual" 2>"$work/errors" || rc=$?
        test "$rc" = 101 && test ! -s "$work/actual" || fail "$altered contract"
        printf 'Makoto runtime check failed\n' | cmp - "$work/errors"
    done
    while IFS= read -r change; do
        sed "$change" "$work/generic" >"$work/invalid-generic"
        if cmp -s "$work/generic" "$work/invalid-generic"; then fail "$change absent"; fi
        rc=0
        "$compiler" <"$work/invalid-generic" >"$work/invalid.c" 2>"$work/errors" || rc=$?
        test "$rc" = 1 || fail "$change"
    done <<'CHANGES'
s/^\(pub fn filled<T\): Copy\(.*Error>\)$/\1\2/
s/^\(pub fn filled<T: \)Copy\(.*Error>\)$/\1Unknown\2/
s/^\(pub fn filled<T: Copy>(n: usize, x: \)T\(.*Error>\)$/\1i64\2/
s/^use ml_vec::filled;$//
s/^#proof ml_vec$/#proof wrong/
s/^    let empty: Result<Vec<i64>, Error> = filled(0, -1i64);$/    let empty: Result<Vec<u64>, Error> = filled(0, 1u64);/
s/^    let row: Result<Vec<i64>, Error> = filled/    let row = filled/
s/^    let row: Result<Vec<i64>, Error> = filled/&::<u64>/
s/^        put(\&mut v, x);$/        put(\&mut v, 17i64);/
s/^        pushed(v@, old(v)@, item);$/        pushed(v@, old(v)@, 17i64);/
s/^    vec_push(\&mut v, x);$/    put(\&mut v, x);/
s/^    vec_push(\&mut v, x);$/    vec_push(\&mut v, item);/
s/^    requires v.len() < capacity(v)$/    requires v.len() <= capacity(v)/
CHANGES
done
echo 'A generic signed producer matched its closed form, with three contract traps and thirteen refusals per mode.'

# A Copy-bounded client that converts the producer's error. It must compile
# to exactly the C of the i64 fixture above, which spells the types out.
sh "$here/input.sh" "$samples/signed_filled" learn_failure ml_vec >"$work/owned"
sed 's/made(n: usize, x: i64) -> Result<Vec<i64>, Failure>/made<T: Copy>(n: usize, x: T) -> Result<Vec<T>, Failure>/' \
    "$work/owned" >"$work/made"
test "$(grep -c '^pub fn made<T: Copy>' "$work/made")" = 2 || fail 'generic client absent'
sed '/^pub fn made.*Failure>$/,/^    };$/s/v.len() == n,/v.len() == n + 1,/' "$work/made" >"$work/made-length"
if cmp -s "$work/made" "$work/made-length"; then fail 'made length control absent'; fi
for compiler in "$seed" "$checked"; do
    build "$compiler" "$work/made"
    "$work/test" >"$work/actual" 2>"$work/errors"
    printf '310\n' | cmp - "$work/actual"
    test ! -s "$work/errors"
    "$compiler" <"$work/made" >"$work/instance.c"
    "$compiler" <"$work/owned" >"$work/closed.c"
    cmp "$work/instance.c" "$work/closed.c"
    while IFS= read -r change; do
        sed "$change" "$work/made" >"$work/invalid-made"
        if cmp -s "$work/made" "$work/invalid-made"; then fail "$change absent"; fi
        rc=0
        "$compiler" <"$work/invalid-made" >"$work/invalid.c" 2>"$work/errors" || rc=$?
        test "$rc" = 1 || fail "$change"
    done <<'CHANGES'
s/made<T: Copy>/made<T>/
s/made<T: Copy>/made<T: Unknown>/
s/^\(pub fn made<T\): Copy\(.*{\)$/\1\2/
s/^\(pub fn made<T: Copy>(n: usize, x: \)T\(.*{\)$/\1i64\2/
s/^    let empty: Result<Vec<i64>, Failure> = made(0, -1i64);$/    let empty: Result<Vec<u64>, Failure> = made(0, 1u64);/
s/match filled(n, x) {/match filled(n, 17u64) {/
s/match filled(n, x) {/match made(n, x) {/
s/^use learn_failure::made;$//
s/Err(e) => Err(plain(e)),/Err(e) => Err(e),/
/^pub fn made.*Failure>$/,/^    };$/d
CHANGES
done
# The client's own contract is enforced in the checked mode.
build "$checked" "$work/made-length"
rc=0
"$work/test" >"$work/actual" 2>"$work/errors" || rc=$?
test "$rc" = 101 && test ! -s "$work/actual" || fail 'made length contract'
printf 'Makoto runtime check failed\n' | cmp - "$work/errors"
echo 'A generic error-converting client matched its closed form, with a checked contract trap and ten refusals per mode.'
