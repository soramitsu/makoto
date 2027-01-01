#!/bin/sh
# Exercise modules carried directly under std/. Keep their sources intact.
# Each module gets its own temporary manifest, lock and checked example runner.
set -eu
bin=${BIN:-target/toolchain}
src=${1:-std}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-standard.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
run() {
    "${CC:-cc}" -std=c11 -Werror=return-type -DMAKOTO_TEST "$1" -o "$tmp/test"
    "$tmp/test"
}

module() {
    name=$1
    count=$2
    dir=$tmp/$name
    mkdir -p "$dir/src"
    cp "$src/$name.mkt" "$src/$name.spec.mkt" "$dir/src/"
    if [ -f "$src/$name.proof.mkt" ]; then cp "$src/$name.proof.mkt" "$dir/src/"; fi
    cat > "$dir/Kamotsu.toml" <<MANIFEST
[package]
name = "std_$name"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.2.0"
[capabilities]
$3
[library]
modules = ["$name"]
MANIFEST
    "$bin/makoto-package" lock "$dir" > "$dir/pin"
    "$bin/makoto-package" locked "$dir" "$dir/pin" > "$dir/input"
    [ "$(grep -c '^example ' "$dir/input")" -eq "$count" ]
    for mode in seed checked; do
        "$bin/makoto-$mode" < "$dir/input" > "$dir/$mode.c"
        if [ "$mode" = checked ]; then
            [ "$(grep -c '^m_bool admitted=1;' "$dir/$mode.c")" -eq "$count" ]
        fi
        run "$dir/$mode.c"
    done
    echo "$name passed $count checked examples."
}

module binary64 15 ''
module bytes 16 'alloc = true'
module binary_io 3 'io = true'
module little_endian 7 ''
module csv 6 ''
module decimal 12 'env = true'
module float_parse 12 ''
module json 12 ''
module mt19937 13 ''
module utf8 7 ''
module leb128 8 ''
module shell_words 8 'alloc = true'
module json_string 34 'alloc = true'
module sha256 3 ''
module statistics 23 ''
module net 6 'net = true'
module path 4 'alloc = true'
module fs 22 'alloc = true
fs = true'
module json_text 23 'alloc = true'
module env 4 'env = true
alloc = true'

# A proposed result must be checked against the actual contract. In
# particular, mutating the second vector cannot change old(out).
wrong() {
    sed "$2" "$tmp/$1/input" > "$tmp/bad"
    if cmp -s "$tmp/bad" "$tmp/$1/input"; then exit 1; fi
    "$bin/makoto-checked" < "$tmp/bad" > "$tmp/bad.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -DMAKOTO_TEST "$tmp/bad.c" -o "$tmp/negative"
    rc=0
    "$tmp/negative" 2> "$tmp/error" || rc=$?
    [ "$rc" = 101 ]
    grep -q 'Makoto runtime check failed' "$tmp/error"
}
wrong utf8 's/valid(\[\]) == true/valid([]) == false/'
wrong leb128 's/value: 624485, next: 4/value: 624485, next: 1/'
wrong shell_words 's/0, 0, 97, 98, 99, 0/0, 0, 97, 98, 99, 1/'
wrong json_string 's/forbids Some(\[1, 2\])/admits Some([1, 2])/'
wrong bytes 's/=> \[65, 0, 66\]/=> [64, 0, 66]/'
wrong csv 's/end: 1, next: 2/end: 3, next: 2/'
wrong decimal 's/argument(65535, 10) admits None/argument(65535, 10) admits Some(11)/'
wrong mt19937 's/\[1\] => \[1\]) forbids false/[1] => [1]) admits false/'
wrong sha256 's/admits b"ba7816/admits b"za7816/'
# Independently reconstruct a one-module lock from all three original
# files, including the lemma companion that is invisible to consumers.
testdir=$tmp/import
mkdir -p "$testdir/src"
cat > "$testdir/Kamotsu.toml" <<'EOF'
[package]
name = "link_test"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.2.0"
EOF
cat > "$testdir/src/main.mkt" <<'EOF'
use std::bytes::find;
fn main() { assert find(b"ababa", b"ba", 0) == 1; }
EOF
{
    printf 'makoto.seed.sources.v1\000'
    cat "$testdir/Kamotsu.toml"
    printf '\000'
    cat "$testdir/src/main.mkt"
    printf '\000makoto.seed.std.v1\000__std_bytes\000'
    for file in bytes.mkt bytes.spec.mkt bytes.proof.mkt; do
        cat "$src/$file"
        printf '\000'
    done
} > "$tmp/log"
if command -v sha256sum >/dev/null 2>&1; then
    hash=$(sha256sum < "$tmp/log")
else
    hash=$(shasum -a 256 < "$tmp/log")
fi
printf 'makoto-seed/1 sha256:%s\n' "${hash%% *}" > "$tmp/pin"
"$bin/makoto-package" locked "$testdir" "$tmp/pin" > "$tmp/source"
"$bin/makoto-checked" < "$tmp/source" > "$tmp/source.c"
"${CC:-cc}" -std=c11 -Werror=return-type "$tmp/source.c" -o "$tmp/source-app"
"$tmp/source-app"

# Exercise reached proof hints and the quantified claim separately.
# Example admission alone does not execute the implementation.
sed 's/fn main() {}/fn main() { assert bytes::find(b"ababa", b"ba", 0) == 1; }/' "$tmp/bytes/input" > "$tmp/probe"
"$bin/makoto-checked" < "$tmp/probe" > "$tmp/probe.c"
"${CC:-cc}" -std=c11 -Werror=return-type "$tmp/probe.c" -o "$tmp/find"
"$tmp/find"
for edit in 's/assert p == i;/assert false;/' 's/^        p .* != ys by {/        false by {/' ; do
    sed "$edit" "$tmp/probe" > "$tmp/changed"
    if cmp -s "$tmp/changed" "$tmp/probe"; then exit 1; fi
    "$bin/makoto-checked" < "$tmp/changed" > "$tmp/change.c"
    "${CC:-cc}" -std=c11 -Werror=return-type "$tmp/change.c" -o "$tmp/change"
    rc=0
    "$tmp/change" 2> "$tmp/error" || rc=$?
    [ "$rc" = 101 ]
    grep -q 'Makoto runtime check failed' "$tmp/error"
done
sed 's/assert p == i;/assume p == i;/' "$tmp/probe" > "$tmp/changed"
if "$bin/makoto-checked" < "$tmp/changed" > "$tmp/change.c" 2> "$tmp/error"; then exit 1; fi

# Read exactly eight bytes, exercise zero-width and oversize reads,
# then propagate EOF from the second byte of an incomplete word.
sed 's/fn main() {}/fn main() uses io { assert binary_io::read_le(9) == None; assert binary_io::read_le(0) == Some(0u64); assert binary_io::read_le(8) == Some(0x8807060504030201u64); assert binary_io::read_le(2) == None; assert binary_io::read_le(1) == None; }/' "$tmp/binary_io/input" > "$tmp/read"
for mode in seed checked; do
    "$bin/makoto-$mode" < "$tmp/read" > "$tmp/read.c"
    "${CC:-cc}" -std=c11 -Werror=return-type "$tmp/read.c" -o "$tmp/read-word"
    printf '\001\002\003\004\005\006\007\210\011' | "$tmp/read-word"
done
echo 'Twenty standalone standard modules passed both modes, 238 checked examples including dependencies, input tests and mutation controls.'
