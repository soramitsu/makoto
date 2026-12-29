#!/bin/bash
# Test timings and the production Rust identity checker against a real
# disposable Git repository, including both tracked and untracked files.
set -euo pipefail
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
bench=$here/../../examples/norito/benchmark
sh "$here/timings/test.sh"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp -R "$bench/reference/Kamotsu.toml" "$bench/reference/src" "$tmp/"
"${KAMOTSU:-kamotsu}" --package "$tmp" build
reference() {
    "$bench/rust_reference.sh" --checker "$tmp/target/debug/rust_identity" "$@"
}
repo="$tmp/checkout with spaces"
git init --quiet "$repo"
mkdir -p "$repo/crates/norito/src"
source_file=$repo/crates/norito/src/lib.rs
printf 'pub const FLAG: u8 = 2;' > "$source_file"
git -C "$repo" add -f crates/norito/src/lib.rs
git -C "$repo" -c user.name=fixture -c user.email=fixture@example.invalid \
    -c core.hooksPath=/dev/null commit --no-gpg-sign --quiet -m fixture
revision=$(git -C "$repo" rev-parse HEAD)
printf 'pair\n' > "$repo/crates/norito/src/a b"
printf 'newline\n' > "$repo/crates/norito/src/"$'a\nb'
echo 'ignored' > "$repo/.gitignore"
echo debris > "$repo/crates/norito/ignored"
archive=$tmp/libnorito.rlib
printf '!<arch>\nreference' > "$archive"
source_digest=0ce23240e062b202da64fdd4eb7d10da3e1b09f23a0184df426137a9d2215fb2
library_digest=946c29dc531d45ba8a1125c89d62fb5bb9a1d00b2083c1e22e7ba66d03c8b324
[ "$(reference sources "$repo")" = "$source_digest" ]
log=$tmp/build.log
cat > "$log" <<LOG
Iroha $revision; crates/norito source SHA-256 $source_digest
Rust Norito rlib SHA-256 $library_digest
rustc 1.99.1 (example 2026-12-01)
LOG
reference check "$log" "$repo" "$archive" > "$tmp/identity"
jq -e --arg rev "$revision" --arg src "$source_digest" --arg lib "$library_digest" \
    '. == {iroha_revision:$rev, crates_norito_sha256:$src, rlib_sha256:$lib,
           rustc:"1.99.1 (example 2026-12-01)"}' "$tmp/identity" >/dev/null
reject() {
    if reference check "$log" "$repo" "$archive" > "$tmp/out" 2> "$tmp/error" ||
            [ -s "$tmp/out" ] || ! grep -Fq "$1" "$tmp/error"; then
        echo "expected rejection for $1" >&2
        cat "$tmp/error" >&2
        exit 1
    fi
}
printf 'pub const FLAG: u8 = 1;' > "$source_file"
reject 'sources differ'
printf 'pub const FLAG: u8 = 2;' > "$source_file"
printf '!<arch>\ndifferent' > "$archive"
reject 'rlib differs'
printf 'uncompiled' > "$archive"
reject 'compiled Rust library'
printf '!<arch>\nreference' > "$archive"
cp "$log" "$tmp/base"
echo 'Rust crate sources changed during the build' >> "$log"
reject 'changed during'
for edit in '1p' '2p' '3p' '1d' '2d' '3d' '2s/.$/g/' '3s/)$//'; do
    sed "$edit" "$tmp/base" > "$log"
    reject 'expected one Rust compiler'
done
echo 'Rust revision, source, build and library checks passed.'
