#!/bin/sh
# S0 verified the three Ofuda pins below with native sparse selector
# weights. The independent observer exported all signed matrix cells
# for those five statements, including the 14-premise selection case.
# The two source packages have identical empty main bodies at runtime.
# Only read the common artifact as data.
set -eu
derive=${1:?expected path to makoto-derive}
seed=${2:?expected bootstrap compiler}
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
fixture=$here/maintainer/complete-replay
cases=$here/maintainer/sparse-replay
kernel=$here/../crates/kamotsu/src/native_proof/kernel.mkt
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-sparse-replay.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
export LC_ALL=C

digest() {
    { printf 'makoto.%s.v1\000' "$1"; cat "$2"; } > "$work/tagged"
    if command -v sha256sum >/dev/null 2>&1; then
        sum=$(sha256sum < "$work/tagged")
    else
        sum=$(shasum -a 256 < "$work/tagged")
    fi
    printf '%s' "${sum%% *}"
}

pkg=$work/package
artifact=$work/artifact
evidence=$work/evidence
ofuda=$work/release.ofuda
cp -R "$fixture/package" "$pkg"
gzip -dc "$fixture/artifact.gz" > "$artifact"
cp "$fixture/release.ofuda" "$ofuda"
mkdir "$evidence"
while IFS= read -r line; do
    printf '%s' "$line" > "$work/object"
    key=$(digest evidence "$work/object")
    mv "$work/object" "$evidence/$key"
done < "$fixture/receipts"

check() {
    rc=0
    "$derive" "replay-complete-v$1" "$ofuda" "$(digest ofuda "$ofuda")" "$artifact" "$evidence" "$pkg" \
        > "$work/out" 2> "$work/err" || rc=$?
    if [ "$rc" != "$2" ]; then
        echo "v$1 returned $rc, expected $2 for $3" >&2
        cat "$work/err" >&2
        exit 1
    fi
    if [ "$rc" = 0 ]; then
        [ ! -s "$work/err" ]
        grep -Fq " $3 sparse witnesses replayed with makoto-sparse-data/1. " "$work/out"
        grep -Fq ' 0 other envelopes decoded only.' "$work/out"
        grep -Fxq "$4 pinned statements regenerated from source and independently established." "$work/out"
    else
        [ ! -s "$work/out" ]
        if [ -n "$3" ]; then grep -Fxq "$3" "$work/err"; fi
    fi
}

# Replace a single receipt and repin both layers. The full releases
# below must also reproduce the pins independently accepted by S0.
replace() {
    old=$(digest evidence "$1")
    next=$(digest evidence "$2")
    [ "$next" != "$old" ]
    grep -Fq "$old" "$ofuda"
    rm "$evidence/$old"
    cp "$2" "$evidence/$next"
    printf '%s' "$(sed "s/$old/$next/" "$ofuda")" > "$work/changed"
    mv "$work/changed" "$ofuda"
}
original() {
    grep -Fl "\"id\":\"$1\"" "$evidence"/*
}
last='window::@example4#d.example.2'
replace "$(original "$last")" "$cases/last.receipt"
[ "$(digest ofuda "$ofuda")" = 4d7b85c68e0e140e16840362b894e75d8dcc5b94e28995588e5f0e11c44fa929 ]
check 1 1 "No replay rule for $last"
check 2 0 1 14
overflow='window::advance#s2.overflow.1'
replace "$(original "$overflow")" "$cases/overflow.receipt"
replace "$(original 'window::first#s4.bounds.1')" "$cases/bounds.receipt"
[ "$(digest ofuda "$ofuda")" = 42414f33a241980b022928f7121768efcb30a035f103656426895152bb734f99 ]
check 2 0 3 14

# Move a weight without changing shape. Also exercise missing, extra,
# zero and negative coefficients, wrong profile and prepared evidence.
bad() {
    printf '%s' "$(sed "$1" "$cases/overflow.receipt")" > "$work/bad"
    replace "$cases/overflow.receipt" "$work/bad"
    if [ "$#" = 1 ]; then
        check 2 1 "Cannot replay receipt for $overflow"
    else
        # The bundle profile fails before witness dispatch.
        check 2 1 ''
    fi
    replace "$work/bad" "$cases/overflow.receipt"
}
bad 's/\[\[1,0/[[0,1/'
bad 's/\[\[1,0/[[1/'
bad 's/\[\[1,0/[[1,0,0/'
bad 's/\[\[1,0,0,0,0,0,1/[[0,0,0,0,0,0,0/'
bad 's/\[\[1/[[-1/'
bad 's/\],\[0,0,0,1,0,1,0,1\]/]/'
bad 's/]]}/],[1]]}/'
bad 's/linear\/4/linear\/3/' bundle
bad 's/"profile"/"prepared":true,"profile"/'

# Both obligations in this package use the sparse rule, with more
# than 14 hypotheses before the selector runs.
rm "$pkg/src/window.mkt" "$pkg/src/window.spec.mkt"
cp "$cases/many.mkt" "$pkg/src/main.mkt"
cp "$cases/many.ofuda" "$ofuda"
evidence=$work/many
mkdir "$evidence"
for name in rich1 rich2; do
    cp "$cases/$name.receipt" "$evidence/$(digest evidence "$cases/$name.receipt")"
done
[ "$(digest ofuda "$ofuda")" = 19bdf0249f791b951e81df62cd1bd846de3f7f5663522dd783eaf2479ec34979 ]
check 2 0 2 2

# Expose the receipt dispatcher only in this disposable test package.
set -- receipts intro focused observed projection selection countdown focus component ranges lower branches binding claim logic reduce statement variant witness bundle digest files
for name do
    cp "$here/tools/$name.mkt" "$here/tools/$name.spec.mkt" "$work/"
done
sed 's/^fn receipt_kind(/pub fn receipt_kind(/' "$here/tools/receipts.mkt" > "$work/receipts.mkt"
[ "$(tail -n 1 "$kernel")" = 'fn main() {}' ]
for name in branches focus; do sed '$d' "$kernel" >> "$work/$name.mkt"; done
for name do printf 'mod %s;\n' "$name"; done > "$work/main.mkt"
cat >> "$work/main.mkt" <<'MKT'
use files::argument;
use files::read_file;
use files::bytes_equal;
use statement::statement_tree;
use claim::matches_statement;
use receipts::receipt_kind;
fn main() -> u8 uses io, fs, alloc, env {
    let mut path: Vec<u8> = vec_new();
    let mut file: Vec<u8> = vec_new();
    let mut mode: Vec<u8> = vec_new();
    let mut s: Vec<u8> = vec_new();
    let mut evidence: Vec<u8> = vec_new();
    let mut base: Vec<u8> = vec_new();
    let mut goal: Vec<u8> = vec_new();
    let mut id: Vec<u8> = vec_new();
    if !argument(1, &mut path) || !argument(2, &mut file) || !argument(3, &mut mode)
        || !argument(4, &mut base) || !argument(5, &mut goal) || !argument(6, &mut id) { return 2; }
    if !read_file(&path, &mut s) || !read_file(&file, &mut evidence) { return 2; }
    // Only a formula mutation may bypass the outer goal digest. Its
    // syntax and the proof itself are still checked against the new goal.
    if bytes_equal(&mode, b"inner") {
        let mut a: [u64; 65535] = [0; 65535];
        if statement_tree(&s, &mut a) == 0 { return 3; }
    } else if !matches_statement(&s, &goal) { return 2; }
    let mut level: usize = 34;
    if bytes_equal(&mode, b"old") { level = 33; }
    let kind = receipt_kind(&s, &evidence, &base, &goal, &id, level);
    if bytes_equal(&mode, b"matrix") {
        let mut graph: Vec<u8> = vec_new();
        if kind != 29 || !focused::sparse_graph(&s, &mut graph) { return 4; }
        if !branches::matrices(&graph) { return 4; }
        return 0;
    }
    print_uint(kind as u64);
    return 0;
}
MKT
sh "$here/input.sh" "$work" "$@" > "$work/input"
"$seed" < "$work/input" > "$work/probe.c"
"${CC:-cc}" -std=c11 -O0 -Werror=return-type "$work/probe.c" -o "$work/probe"


# Parse only pinned fixture metadata. The checker reads and validates
# the complete certificate bytes, including base and goal identities.
probe() {
    cert=$cases/$1.receipt
    base=$(sed -n 's/^{"base":"\([^"]*\)".*/\1/p' "$cert")
    goal=$(sed -n 's/.*"goal":"\([^"]*\)".*/\1/p' "$cert")
    id=$(sed -n 's/.*"id":"\([^"]*\)".*/\1/p' "$cert")
    "$work/probe" "$2" "$cert" "$3" "$base" "$goal" "$id"
}
for name in last overflow bounds rich1 rich2; do
    [ "$(probe "$name" "$cases/$name.statement" old)" = 1 ]
    probe "$name" "$cases/$name.statement" matrix > "$work/cells"
    cmp "$cases/$name.rows" "$work/cells"
done

# These four statements are the sparse goals in the source-verifier
# coverage report. S0 reproduced each goal digest on a reduced source
# closure and exported the matrices and the exact weights. The scan
# goal starts with 971 premises and exceeds 1,024 after splitting.
for name in renderer wrapped scale scan; do
    gzip -dc "$cases/$name.statement.gz" > "$work/source"
    [ "$(probe "$name" "$work/source" old)" = 1 ]
    probe "$name" "$work/source" matrix > "$work/cells"
    cmp "$cases/$name.rows" "$work/cells"
done

# Mutate parseable statements independently of the outer hash. Altering
# the claim, guard, selected binder or upper bound must break replay.
# An irrelevant weaker premise and sufficient direct bounds still work.
alter() {
    printf '%s' "$(sed "$3" "$cases/$1.statement")" > "$work/edited"
    if cmp -s "$cases/$1.statement" "$work/edited"; then exit 1; fi
    actual=$(probe "$1" "$work/edited" inner)
    if [ "$actual" != "$2" ]; then
        echo "mutation $3 on $1 returned $actual, expected $2" >&2
        exit 1
    fi
}
alter last 0 's/(2 : Int)/(0 : Int)/'
alter bounds 0 '/^  (h5 :/s/= false/= true/'
alter overflow 0 '/^  (h4 :/s/= true/= false/'
alter rich1 0 '/^  (h17 :/s/x0_h < x0_n/x0_h ≤ x0_n/'
alter rich1 0 '/^  (h17 :/s/x0_h < x0_n/False → (x0_h < x0_n)/'
alter rich1 0 '/^  (h9 :/s/x0_n ≤/x0_a ≤/'
alter rich1 0 '$s/(1 : Int)/(2 : Int)/g'
alter rich1 0 '/^  (h8 :/s/(0 : Int) ≤ x0_h/(-2 : Int) ≤ x0_h/'
alter rich1 29 '/^  (h10 :/s/x0_a < x0_b/x0_a ≤ x0_b/'
alter rich2 0 '$s/t0_0 ≤ x0_n/t0_0 < x0_n/'
alter rich2 0 '/^  (h17 :/s/x0_h < x0_n/x0_n < x0_h/'
alter rich2 0 '/^  (h18 :/s/1 : Int/2 : Int/'
alter rich1 29 '/^  (h17 :/s/x0_h < x0_n/x0_h ≤ (18446744073709551614 : Int)/'
alter rich1 0 '/^  (h17 :/s/x0_h < x0_n/x0_h ≤ (18446744073709551615 : Int)/'
alter rich1 29 '/^  (h17 :/s/x0_h < x0_n/x0_h < (18446744073709551615 : Int)/'
alter rich1 0 '$s/x0_h + (1/x0_h + (18446744073709551615/g'
alter rich1 0 '$s/18446744073709551615/0/'
alter rich1 0 '/^  (h9 :/s/x0_n ≤ (18446744073709551615 : Int)/False → (x0_n ≤ (18446744073709551615 : Int))/'
alter rich1 0 '/^  (h8 :/s/(0 : Int) ≤ x0_h/False → ((0 : Int) ≤ x0_h)/'
printf '%s\n' 'Checked nine S0 sparse receipts, 2,597 signed matrix cells, complete-v1 refusal and complete-v2 replay.'
