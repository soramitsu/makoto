#!/bin/sh
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/word-terms.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
mkdir "$work/word_terms" "$work/test" "$work/test/src"
cp -R "$here/src" "$here/Kamotsu.toml" "$work/word_terms/"
cp "$here/test.mkt" "$work/test/src/main.mkt"
cat > "$work/test/Kamotsu.toml" <<'MANIFEST'
[package]
name = "word_checks"
version = "0.1.0"
edition = "2027"
strict_dependencies = true

[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"

[capabilities]
io = true
alloc = true

[dependencies]
word_terms = { path = "../word_terms" }
MANIFEST
"${KAMOTSU:-kamotsu}" --package "$work/test" build >&2
cd "$work"
test/target/debug/word_checks > WordTest.lean
# The original Python term arena rendered the same proposition.
echo 'e27513a67e46a3db740d8fa2ecf8027c7c8011fee2e609da1770219297109255  WordTest.lean' | shasum -a 256 -c -
