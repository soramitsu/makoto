#!/bin/sh
# Reconstruct the input and both return paths of a fallible byte read.
set -eu
export LC_ALL=C
derive=$1
driver=$2
test "$#" = 3
standard=$3
fixtures=$(dirname "$0")/maintainer/byte-reads
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-byte-reads.XXXXXXXX")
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
printf '%s\n' 'use std::binary_io::read_le;' 'fn main() {}' > "$pkg/src/main.mkt"
"$driver" lock "$pkg" > "$work/lock"
"$driver" locked "$pkg" "$work/lock" > "$work/input"
seed=b546d9f21e91c4544d14be2e3cc05f615257ca9b362bc5d572681da89d42dba2
source=0e962111053a6382ab7f5f3dc57d50b50878ff209456a587830cf7cdfb04b85c
archive=7e4db2d96b47407ffb59fa089f9c16dad5e6130906610a01254be8817371e863
rows=22
first='__std_binary_io::@example3#d.example.2'
if grep -q '^pub fn write_frame(' "$work/input"; then
    seed=4330fe008f063e124302673eb471f197ea8b7df35fea6425a3e06874f8c3fb83
    source=4d8221d2725a0a1349783bb7342f3585c8d79a1c223810296c900856e3d20194
    archive=c1dac42efb8a19dc534909823eeac0b38478105f9ae37f5a428c943ccbcf5228
    rows=58
    first='__std_binary_io::@example2#d.example.2'
fi
printf 'makoto-seed/1 sha256:%s\n' "$seed" > "$work/expected"
cmp "$work/lock" "$work/expected"
test "$(digest < "$work/input")" = "$source"
printf 'makoto-source-payload/2 sha256:%s sha256:%s sha256:%s %s\n' "$seed" "$source" "$archive" "$rows" > "$work/expected"
check() {
    "$derive" source-payload-candidate-v2 "$1" > "$work/pin"
    cmp "$work/pin" "$work/expected"
    "$derive" issue-payload-v2 "$1" "$work/pin" > "$work/evidence"
    "$derive" source-payload-v2 "$1" "$work/pin" "$work/evidence" > "$work/verified"
    grep -Fx "$rows declared source payload proofs independently replayed." "$work/verified" > /dev/null
}
check "$pkg"
cp "$work/evidence" "$work/imported"
test "$(wc -l < "$work/evidence")" -eq "$rows"
tail -1 "$work/evidence" | grep -F '"method":1228}' > /dev/null
"$derive" evidence-lock-v1 payload-v2 "$work/pin" > "$work/direct"
cmp "$work/direct" "$work/lock"
for mode in build build-checked; do
    "$derive" source-payload-v2 "$pkg" "$work/pin" "$work/evidence" "--$mode" > "$work/verified.c"
    "$driver" "$mode-locked" "$pkg" "$work/lock" > "$work/locked.c"
    test -s "$work/verified.c"
    cmp "$work/verified.c" "$work/locked.c"
done
reject 3 source-payload-candidate-v1 "$pkg"
grep -F "$first" "$work/diagnostic" > /dev/null
reject 1 source-payload-v1 "$pkg" "$work/pin" "$work/evidence"
release=$(dirname "$0")/source-release.sh
mkdir "$work/tools"
ln -s "$(cd "$(dirname "$derive")" && pwd -P)/$(basename "$derive")" "$work/tools/makoto-derive"
ln -s "$(cd "$(dirname "$driver")" && pwd -P)/$(basename "$driver")" "$work/tools/makoto-package"
export BIN=$work/tools
for mode in ordinary checked; do
    set -- --payload-v2
    if test "$mode" = checked; then set -- "$@" --checked; fi
    bundle=$work/$mode
    sh "$release" build "$pkg" "$work/pin" "$bundle" "$@"
    cmp "$bundle/source.proof" "$work/imported"
    sh "$release" verify "$pkg" "$work/pin" "$bundle" "$@"
    sed '$d' "$work/imported" > "$bundle/source.proof"
    if sh "$release" verify "$pkg" "$work/pin" "$bundle" "$@" > "$work/out" 2>&1; then exit 1; fi
    cp "$work/imported" "$bundle/source.proof"
    printf x >> "$bundle/program"
    if sh "$release" verify "$pkg" "$work/pin" "$bundle" "$@" > "$work/out" 2>&1; then exit 1; fi
done
if sh "$release" build "$pkg" "$work/pin" "$work/wrong" --payload > "$work/out" 2>&1; then exit 1; fi
test ! -e "$work/wrong"
for edit in '$d' 's/"method":1228/"method":1227/' 's/"method":1228/"method":1229/' \
    's/selection\/2/selection\/1/' 's/"method":1228/"method":01228/' '1p'; do
    sed "$edit" "$work/evidence" > "$work/edited"
    if cmp -s "$work/edited" "$work/evidence"; then exit 1; fi
    reject 1 source-payload-v2 "$pkg" "$work/pin" "$work/edited"
done

# Keep the 22-statement read_le mutation corpus unchanged even on the
# larger import. Each reduced module still has to match its original pin.
imported_rows=$rows
if test "$rows" = 58; then
    sh "$(dirname "$0")/source-binary-frames-test.sh" "$derive" "$driver" "$standard"
fi
mkdir "$work/reads"
sed -n '/^pub fn read_le(/,$p' "$standard/binary_io.mkt" > "$work/reads/binary_io.mkt"
sed -n '/^\/\/\/ Read a little-endian unsigned integer/,$p' "$standard/binary_io.spec.mkt" > "$work/reads/binary_io.spec.mkt"
standard=$work/reads
rows=22
variant() {
    dir=$work/$1
    mkdir -p "$dir/src"
    cp "$pkg/Kamotsu.toml" "$dir/"
    printf '%s\n' 'mod binary_io;' 'use binary_io::read_le;' 'fn main() {}' > "$dir/src/main.mkt"
    sed "$2" "$standard/binary_io.mkt" > "$dir/src/binary_io.mkt"
    sed "$3" "$standard/binary_io.spec.mkt" > "$dir/src/binary_io.spec.mkt"
    if test "$1" != baseline && cmp -s "$standard/binary_io.mkt" "$dir/src/binary_io.mkt" &&
        cmp -s "$standard/binary_io.spec.mkt" "$dir/src/binary_io.spec.mkt"; then
        echo "No mutation for $1" >&2
        exit 1
    fi
}
variant baseline '' ''
variant byte_name 's/byte = read_byte/part = read_byte/;s/byte as/part as/' ''
variant ff '' 's/!= Some(1u64)/!= Some(255u64)/'
variant max '' 's/!= Some(1u64)/!= Some(u64::MAX)/'
variant bound '' 's/read_le(9)/read_le(17)/'
variant none '' 's/!= Some(1u64)/!= None/'
variant same '' 's/!= Some(1u64)/!= Some(0u64)/'
variant both '' 's/!= Some(1u64)/!= Some(0)/'
variant maybe '' 's/read_le(0) !=/read_le(1) !=/'
variant absent '' 's/read_le(0) != Some(1u64)/read_le(10) != None/'

# The Optional payload shares an integer representation with usize.
# The example parser must retain the declared type.
refuse() {
    variant "$@"
    reject 1 source-payload-candidate-v2 "$dir"
}
refuse wrong_size '' 's/!= Some(1u64)/!= Some(1usize)/'
refuse wrong_width '' 's/!= Some(1u64)/!= Some(1u32)/'
refuse wrong_max '' 's/!= Some(1u64)/!= Some(usize::MAX)/'
refuse extra_argument 's/read_byte()/read_byte(1)/' ''
refuse repeated 's/read_byte()?/read_byte()??/' ''
refuse other 's/read_byte()?/other()?/' ''
refuse local 's/let byte/let width/' ''

# Replace all changed statement hashes and the package binding in the
# original evidence. The proof method must fail on the changed proposition.
verified=0
refused=0
while read -r name status key log input archive count; do
    dir=$work/$name
    test "$count" = 22
    printf 'makoto-source-payload/2 %s %s %s %s\n' "$log" "$input" "$archive" "$count" > "$work/expected"
    if test "$status" = 0; then
        check "$dir"
        if test "$name" = baseline; then
            cp "$work/evidence" "$work/original"
            reject 1 source-payload-v2 "$dir" "$work/pin" "$work/imported"
        else
            reject 1 source-payload-v2 "$dir" "$work/pin" "$work/original"
        fi
        verified=$((verified+1))
    else
        test "$status" = 3
        reject 3 source-payload-candidate-v2 "$dir"
        grep -Fx "Cannot establish $key" "$work/diagnostic" > /dev/null
        reject 3 issue-payload-v2 "$dir" "$work/expected"
        grep -Fx "Cannot establish $key" "$work/diagnostic" > /dev/null
        base=sha256:$( { printf 'makoto.payload-selection.v2\000'; cat "$work/expected"; } | digest)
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
        reject 1 source-payload-v2 "$dir" "$work/expected" "$work/rebound"
        grep -F "$key" "$work/diagnostic" > /dev/null
        refused=$((refused+1))
    fi
done < "$fixtures/pins"
test "$verified" = 6
test "$refused" = 4
echo "Replayed $imported_rows binary I/O proofs on the import and 22 on each of six read_le variants. Rejected four rebound proofs and seven unsupported inputs."
