#!/bin/sh
# Compare std::leb128 and modified Option record returns with
# source inventories independently observed on the bootstrap compiler.
set -eu
export LC_ALL=C
derive=$1
driver=$2
test "$#" = 3
standard=$3
fixtures=$(dirname "$0")/maintainer/option-record
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-option-record.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
digest() {
    if command -v sha256sum >/dev/null 2>&1; then
        hash=$(sha256sum)
    else
        hash=$(shasum -a 256)
    fi
    printf '%s\n' "${hash%% *}"
}
reject() {
    expected=$1
    shift
    rc=0
    "$derive" "$@" > "$work/out" 2> "$work/diagnostic" || rc=$?
    if test "$rc" != "$expected" || test -s "$work/out"; then
        echo "Unexpected status or output for $1 ($rc)" >&2
        cat "$work/diagnostic" >&2
        exit 1
    fi
}
pkg=$work/pkg
mkdir -p "$pkg/src"
cat > "$pkg/Kamotsu.toml" <<'TOML'
[package]
name = "probe"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.2.0"
[capabilities]
io = true
fs = true
env = true
net = true
alloc = true
time = true
rand = true
thread = true
TOML
# The package resolver and receipt checker each receive a real import.
printf '%s\n' 'use std::leb128::Word;' 'fn main() {}' > "$pkg/src/main.mkt"
"$driver" lock "$pkg" > "$work/lock"
"$driver" locked "$pkg" "$work/lock" > "$work/input"
seed=9b9e5172a08e99a147d9d99ce6295d2a3c1822303e4f189750108ef7bdb95e0c
source=4567c1c70baa23e494f591a9f5e3ad7b677560750ef5304a3a5fcd16e11bf13f
archive=70e5b2664f6f1cdfef8ace40e16cf1164091c12583f332d457bb21bb9023a3f4
printf 'makoto-seed/1 sha256:%s\n' "$seed" > "$work/expected"
cmp "$work/lock" "$work/expected"
test "$(digest < "$work/input")" = "$source"
printf 'makoto-source-payload/1 sha256:%s sha256:%s sha256:%s 33\n' "$seed" "$source" "$archive" > "$work/expected"
check() {
    "$derive" source-payload-candidate-v1 "$1" > "$work/pin"
    cmp "$work/pin" "$work/expected"
    "$derive" issue-payload-v1 "$1" "$work/pin" > "$work/evidence"
    "$derive" source-payload-v1 "$1" "$work/pin" "$work/evidence" > "$work/verified"
    grep -Fx '33 declared source payload proofs independently replayed.' "$work/verified" > /dev/null
}
check "$pkg"
cp "$work/evidence" "$work/imported"
sed '$d' "$work/evidence" > "$work/short"
reject 1 source-payload-v1 "$pkg" "$work/pin" "$work/short"

# Explicit companion files let each mutation keep its own S0 identity.
variant() {
    dir=$work/$1
    mkdir -p "$dir/src"
    cp "$pkg/Kamotsu.toml" "$dir/"
    tag=Word
    if test "$1" = names; then tag=Decoded; fi
    printf '%s\n' 'mod leb128;' "use leb128::$tag;" 'fn main() {}' > "$dir/src/main.mkt"
    sed "$2" "$standard/leb128.mkt" > "$dir/src/leb128.mkt"
    sed "$3" "$standard/leb128.spec.mkt" > "$dir/src/leb128.spec.mkt"
    if test "$1" != baseline && cmp -s "$standard/leb128.mkt" "$dir/src/leb128.mkt" &&
        cmp -s "$standard/leb128.spec.mkt" "$dir/src/leb128.spec.mkt"; then
        echo "No mutation for $1" >&2
        exit 1
    fi
}
refuse() {
    variant "$@"
    reject 1 source-payload-candidate-v1 "$dir"
}
variant baseline '' ''
variant typed '' 's/624485, next: 4/624485u64, next: 4usize/'
variant maxword '' 's/18446744073709551615/u64::MAX/'
variant shifted 's/group \* 7/group * 6/' ''
variant captured '' 's/Some(w)/Some(out)/;s/w\.next/out.next/g'
variant names 's/Word/Decoded/g' 's/Word/Decoded/g'
variant fields 's/next:/after:/g' 's/next:/after:/g;s/w\.next/w.after/g'
variant commas '' 's/next: 4 }/next: 4, }/'
variant same_value '' 's/624485/624484/'
variant invalid_offset '' 's/next: 4/next: 1/'
variant false_polarity '' 's/!= Some(Word/== Some(Word/'
variant false_match '' 's/None => true/None => false/'
variant unsafe_shift 's/group \* 7/group * 8/' ''
refuse mixed_width '' 's/624485/624485usize/'
refuse wrong_offset '' 's/next: 4/next: 4u64/'
refuse wrong_max '' 's/18446744073709551615/usize::MAX/'
refuse wrong_width '' 's/value: u64/value: u32/'
refuse signed '' 's/next: usize/next: i64/'
refuse overflow '' 's/18446744073709551615/18446744073709551616/'
refuse omitted '' 's/, next: 4//'
refuse duplicate '' 's/next: 4/value: 4/'
refuse order '' 's/value: 624485, next: 4/next: 4, value: 624485/'
refuse duplicate_type '' 's/pub struct Word/pub struct Other { x: u64, } pub struct Word/'
refuse duplicate_field '' 's/pub next: usize/pub value: usize/'
refuse bad_owner '' 's/Some(Word/Some(other::Word/'
refuse mismatch_type '' 's/Some(Word/Some(Other/'
refuse unsupported_arm '' 's/None => true/None => missing/'
refuse unknown_field '' 's/w\.next/w.out/g'
refuse wrong_input 's/Word { value:/Other { value:/' ''
refuse body_omitted 's/, next: pos//' ''
refuse bad_tag '' 's/== None;/== Missing;/'

# Replace all changed statement hashes and the package binding in the
# original evidence. The proof method must fail on the changed proposition.
verified=0
refused=0
while read -r name status key log input archive count; do
    dir=$work/$name
    test "$count" = 33
    printf 'makoto-source-payload/1 %s %s %s %s\n' "$log" "$input" "$archive" "$count" > "$work/expected"
    if test "$status" = 0; then
        check "$dir"
        if test "$name" = baseline; then
            cp "$work/evidence" "$work/original"
            reject 1 source-payload-v1 "$dir" "$work/pin" "$work/imported"
        else
            reject 1 source-payload-v1 "$dir" "$work/pin" "$work/original"
        fi
        verified=$((verified+1))
    else
        test "$status" = 3
        reject 3 source-payload-candidate-v1 "$dir"
        grep -Fx "Cannot establish $key" "$work/diagnostic" > /dev/null
        reject 3 issue-payload-v1 "$dir" "$work/expected"
        grep -Fx "Cannot establish $key" "$work/diagnostic" > /dev/null
        base=sha256:$( { printf 'makoto.payload-selection.v1\000'; cat "$work/expected"; } | digest)
        awk -F'"' -v name="$name" -v base="$base" '
            BEGIN { OFS = FS }
            NR == FNR {
                split($0, row, " ")
                if (row[1] == name) changed[row[2]] = row[3]
                next
            }
            {
                $4 = base
                if ($12 in changed) $8 = changed[$12]
                print
            }
        ' "$fixtures/changes" "$work/original" > "$work/rebound"
        reject 1 source-payload-v1 "$dir" "$work/expected" "$work/rebound"
        grep -F "$key" "$work/diagnostic" > /dev/null
        refused=$((refused+1))
    fi
done < "$fixtures/pins"
test "$verified" = 9
test "$refused" = 4
echo 'std::leb128 and 9 explicit packages replayed 33 claims each. Four false goals and 18 unsupported inputs were rejected.'
