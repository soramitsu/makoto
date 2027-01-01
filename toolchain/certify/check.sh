#!/bin/sh
# Check the certificate formats: manifests, locks, policies, certificates,
# evidence bundles, source inventories and their diagnostics.
# usage: check.sh [COMPILER [PART ...]]   (default target/toolchain/makoto-seed)
# Each part builds and runs one program, so parts can run side by side. A call
# without PART runs all of them, JOBS at a time (default 2).
set -eu
root=$(CDPATH='' cd "$(dirname "$0")/../.." && pwd -P)
cd "$root"
compiler=${1:-target/toolchain/makoto-seed}
[ "$#" -eq 0 ] || shift
here=toolchain/certify
parts="names toml manifest lock ofuda compare inventory snapshot evidence json policy files"
if [ "$#" -eq 0 ]; then
    # shellcheck disable=SC2086
    printf '%s\n' $parts | xargs -n 1 -P "${JOBS:-2}" sh "$here/check.sh" "$compiler"
    exit
fi

tmp=$(mktemp -d "${TMPDIR:-/tmp}/certify-check.XXXXXXXX")
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
windows=
case $(uname -s) in MINGW*|MSYS*|CYGWIN*) windows=1 ;; esac
finish() {
    if [ -z "$windows" ]; then chmod -R u+rwx "$tmp"; fi
    rm -rf "$tmp" || { echo "certify: cannot remove $tmp" >&2; exit 1; }
}
trap finish EXIT
trap 'exit 1' HUP INT TERM
std="bytes byte_index decimal hex unicode json json_string utf8 fs path directory file_buffer little_endian byte_writer
    float_shortest binary64 sha256 file_snapshot file_args"
modules=toolchain/base/diag
for m in "$here"/cert_*.mkt; do modules="$modules ${m%.mkt}"; done
fail() { echo "check.sh: $*" >&2; exit 1; }

tests() {
    # shellcheck disable=SC2086
    sh toolchain/build-tool.sh "$compiler" "$here/tests/$1.mkt" "$tmp/$1" --tests "$tmp/$1.tests" --std "$std" --host \
        -- $modules "$here/tests/cert_expect" "$here/tests/cert_sample"
    mkdir "$tmp/$1.work"
    (cd "$tmp/$1.work" && "$tmp/$1.tests") > "$tmp/$1.out" 2>&1 || { cat "$tmp/$1.out" >&2; fail "$1"; }
    [ ! -s "$tmp/$1.out" ] || { cat "$tmp/$1.out" >&2; fail "$1 is not silent"; }
    echo "certify $1: $(grep -c '^#\[test\]' "$here/tests/$1.mkt") tests"
}

# refused FILE COMMAND CODE : what the program answers names this code.
refused() {
    if "$program" --json "$2" "$1" > "$tmp/answer" 2>&1; then fail "accepted a changed $2"; fi
    grep -q "^{\"code\":\"$3\"" "$tmp/answer" || { cat "$tmp/answer" >&2; fail "a changed $2 without $3"; }
}

# Certificates and locks that earlier releases wrote have one spelling: the
# one that is written back. The releases below target/ are not under version
# control and are read where they exist.
stored() {
    count=0
    for file in toolchain/maintainer/*/*.ofuda toolchain/release/tests/*/*.ofuda \
        examples/*/target/releases/*/*.ofuda libraries/*/target/releases/*/*.ofuda; do
        [ -f "$file" ] || continue
        "$program" ofuda "$file" | cmp - "$file" || fail "$file"
        { cat "$file"; echo; } > "$tmp/copy"
        refused "$tmp/copy" ofuda O0602
        sed 's/"proved"/"Proved"/' "$file" > "$tmp/copy"
        refused "$tmp/copy" ofuda O0606
        evidence=${file%.ofuda}.evidence
        if [ -d "$evidence" ]; then "$program" evidence "$evidence" "$file" > /dev/null || fail "$evidence"; fi
        count=$((count+1))
    done
    [ "$count" -ge 4 ] || fail "found $count certificates"
    locks=0
    for file in examples/*/Kamotsu.lock libraries/*/conformance/Kamotsu.lock toolchain/release/tests/*/*.lock; do
        "$program" lock "$file" | cmp - "$file" || fail "$file"
        { echo; cat "$file"; } > "$tmp/copy"
        refused "$tmp/copy" lock O0301
        locks=$((locks+1))
    done
    [ "$locks" -ge 12 ] || fail "found $locks locks"
    echo "certify files: $count certificates and $locks locks are written back as they are, and changed ones are refused"
}

files() {
    program=$tmp/ofuda
    if [ -n "$windows" ]; then program=$tmp/ofuda.exe; fi
    # shellcheck disable=SC2086
    sh toolchain/build-tool.sh "$compiler" "$here/main.mkt" "$program" --std "$std" --host -- $modules
    sh "$here/tests/directories.sh" "$program" "$tmp/directories"
    stored
}

# The reader of sources with its private functions.
snapshot() {
    cat std/file_snapshot.mkt "$here/tests/snapshot.mkt" > "$tmp/measured.mkt"
    cp std/file_snapshot.spec.mkt "$tmp/measured.spec.mkt"
    echo 'fn main() {}' > "$tmp/main.mkt"
    sh toolchain/build-tool.sh "$compiler" "$tmp/main.mkt" "$tmp/snapshot" --tests "$tmp/snapshot.tests" \
        --std "bytes byte_index little_endian directory file_buffer sha256 path fs" --host -- "$tmp/measured"
    mkdir "$tmp/snapshot.work"
    (cd "$tmp/snapshot.work" && "$tmp/snapshot.tests") > "$tmp/snapshot.out" 2>&1 || { cat "$tmp/snapshot.out" >&2; fail snapshot; }
    echo "certify snapshot: $(grep -c '^#\[test\]' "$here/tests/snapshot.mkt") tests"
}

for part do
    case " $parts " in *" $part "*) ;; *) fail "no part $part" ;; esac
    case $part in files|snapshot) "$part" ;; *) tests "$part" ;; esac
done
