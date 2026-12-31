#!/bin/sh
# Repeat a Copy result once and keep both mutable-word snapshots distinct.
set -eu
ulimit -c 0
test "$#" -ge 1
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-entry-words.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$tmp/rows" <<'MKT'
mod frames;
fn main() -> u8 uses io {
    frames::run(0)
}
#file frames
fn dirty() -> Row uses io {
    print_str("d");
    Row { value: 7 }
}
fn visit(r: &mut [usize]) -> usize uses io
    requires r.len() == 2 && r[1] == 7
    ensures r[1] == 8
    ensures result == 1 || result == 15
{
    let mut rows = [dirty(); 4];
    rows[1] = Row { value: 8 };
    r[1] = 8;
    proof { changed(old(r)@, r@); }
    if rows[0].value != 7 || rows[1].value != 8 || rows[3].value != 7 { return 1; }
    15
}
pub fn run(mode: u8) -> u8 {
    if mode != 0 { return 1; }
    let mut words = [0usize, 7usize];
    let value = visit(&mut words);
    if value != 15 || words[1] != 8 { return 1; }
    0
}
#spec frames
#[derive(Copy)]
struct Row { value: usize }
pub fn run(mode: u8) -> u8 uses io
    ensures result <= 1;
example run(0) admits 0;
example run(0) forbids 2;
#proof frames
lemma changed(entry: Seq<usize>, live: Seq<usize>)
    requires entry.len() == 2 && entry[1] == 7
    requires live.len() == 2 && live[1] == 8
    ensures entry[1] != live[1]
{
    assert entry[1] == 7;
    assert live[1] == 8;
}
MKT
sed 's/let mut rows = \[dirty(); 4\];/let empty = [dirty(); 0]; if empty.len() != 0 { return 1; } let mut rows = [dirty(); 4];/' \
    "$tmp/rows" > "$tmp/zero"
sed -e 's/r: \&mut \[usize\]/r: \&[usize]/' -e '/^    r\[1\] = 8;/d' \
    -e 's/visit(\&mut words)/visit(\&words)/' -e 's/ensures r\[1\] == 8/ensures r[1] == 7/' \
    -e 's/words\[1\] != 8/words[1] != 7/' -e 's/live\[1\] == 8/live[1] == 7/g' \
    -e 's/entry\[1\] != live\[1\]/entry[1] == live[1]/g' "$tmp/rows" > "$tmp/stable"
cat > "$tmp/cap" <<'MKT'
fn exercise(n: usize) -> bool uses alloc {
    let mut table: Vec<usize> = vec_new();
    let room = vec_try_reserve(&mut table,n);
    if !room { return false; }
    let mut i = 0usize;
    while i < n
        invariant i <= n
        invariant capacity(table) >= n
        decreases n - i
    {
        if table.len() >= n { return false; }
        vec_push(&mut table,i);
        i = i + 1;
    }
    if table.len() != n { return false; }
    if table.len() >= 3 && table[2] != 2 { return false; }
    true
}
fn main() -> u8 uses alloc {
    if !exercise(4) || !exercise(0) { return 1; }
    0
}
MKT
if test -n "${CHECK_RECORD_INPUTS:-}"; then
    cmp "$tmp/rows" "$CHECK_RECORD_INPUTS/mode.input"
    cmp "$tmp/zero" "$CHECK_RECORD_INPUTS/zero.input"
    cmp "$tmp/stable" "$CHECK_RECORD_INPUTS/stable.input"
    cmp "$tmp/cap" "$CHECK_RECORD_INPUTS/cap.input"
fi
build() {
    "$tool" < "$1" > "$tmp/output.c"
    set -- -std=c11 -O0 -Werror=return-type -Werror=incompatible-pointer-types
    if test "${SANITIZE:-0}" = 1; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all -fsanitize-address-use-after-scope
    fi
    "${CC:-cc}" "$@" "$tmp/output.c" -o "$tmp/try"
}
edit() {
    sed "$2" "$tmp/$1" > "$tmp/edited"
    if cmp -s "$tmp/$1" "$tmp/edited"; then echo "Missing edit $2" >&2; exit 1; fi
}
reject() {
    edit "$1" "$2"
    rc=0
    "$tool" < "$tmp/edited" > "$tmp/invalid.c" 2> "$tmp/log" || rc=$?
    if test "$rc" != 1 || ! grep -q 'unsupported or invalid' "$tmp/log"; then
        echo "Expected refusal for $2" >&2
        exit 1
    fi
}
fault() {
    edit "$1" "$2"
    build "$tmp/edited"
    rc=0
    "$tmp/try" > "$tmp/out" 2> "$tmp/log" || rc=$?
    if test "$rc" != 101 || ! grep -q "Makoto runtime check failed" "$tmp/log"; then
        echo "Expected runtime check failure for $2" >&2
        exit 1
    fi
}
for tool do
    build "$tmp/rows"
    "$tmp/try" > "$tmp/out"
    test "$(cat "$tmp/out")" = d
    test "$(grep -c ' = f_[0-9]*_dirty();' "$tmp/output.c")" = 1
    grep -q ' = prior_v_r;' "$tmp/output.c"
    if grep -q '^m_bool admitted=1;' "$tmp/output.c"; then
        test "$(grep -c '^m_bool admitted=1;' "$tmp/output.c")" = 2
        "${CC:-cc}" -std=c11 -O0 -DMAKOTO_TEST -DMAKOTO_REQUIRE_ALL_EXAMPLES \
            -Werror=return-type -Werror=incompatible-pointer-types "$tmp/output.c" -o "$tmp/tests"
        "$tmp/tests"
    fi
    build "$tmp/zero"
    "$tmp/try" > "$tmp/out"
    test "$(cat "$tmp/out")" = dd
    test "$(grep -c ' = f_[0-9]*_dirty();' "$tmp/output.c")" = 2
    build "$tmp/stable"
    "$tmp/try" > "$tmp/out"
    test "$(cat "$tmp/out")" = d
    if grep -q 'prior_v_r' "$tmp/output.c"; then exit 1; fi
    build "$tmp/cap"
    "$tmp/try"
    grep -q ' = v_table.cap;' "$tmp/output.c"
    reject rows 's/old(r)@/old(other)@/'
    reject rows 's/old(r)@/old(rows)@/'
    reject rows 's/old(r)@/old(r[0])@/'
    reject rows 's/old(r)@/old(r, r)@/'
    reject rows 's/old(r)@/old(r)@@/'
    reject rows 's/old(r)@/old(r)@ + 1/'
    reject rows 's/old(r)@/old(r)@[0]/'
    reject rows 's/entry: Seq<usize>/entry: Seq<u8>/'
    reject rows 's/let mut rows/let rows/'
    reject rows 's/\[dirty(); 4\]/[missing(); 4]/'
    reject rows 's/\[dirty(); 4\]/[dirty(1); 4]/'
    reject rows 's/\[dirty(); 4\]/[dirty(); 1025]/'
    reject rows 's/\[dirty(); 4\]/[dirty(); 2 + 2]/'
    reject rows 's/\[dirty(); 4\]/[dirty(); true]/'
    reject rows 's/\[dirty(); 4\]/[dirty(); 4,]/'
    reject rows '/^#\[derive(Copy)\]/d'
    reject cap 's/capacity(table)/capacity(n)/'
    reject cap 's/capacity(table)/capacity(table[0])/'
    reject cap 's/capacity(table)/capacity(table, n)/'
    reject cap 's/capacity(table)/capacity(old(table))/'
    fault rows 's/changed(old(r)@, r@)/changed(r@, r@)/'
    fault rows 's/assert entry\[1\] == 7/assert entry[1] == 8/'
    fault rows 's/rows\[3\].value/rows[4].value/'
    fault cap 's/capacity(table) >= n/capacity(table) < n/'
done
echo 'Copy repeats including zero, mutable and stable entry views and capacity passed, including 20 refusals and four faults.'
