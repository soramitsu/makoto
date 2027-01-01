#!/bin/sh
# Independent S0 exports cover every definition, ordered ID and claim.
set -eu
if [ "$#" != 2 ]; then echo "usage: $0 DERIVE DRIVER" >&2; exit 2; fi
derive=$1
driver=$2
export LC_ALL=C
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-scope-v38.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
pkg=$work/meter
mkdir -p "$pkg/src"
body=$pkg/src/meter.mkt
pin=$work/pin
cat > "$pkg/Kamotsu.toml" <<'SOURCE'
[package]
name = "meter"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"

[library]
modules = ["types", "header", "meter"]

[verification]
memory_safety = "required"
arithmetic_safety = "required"
functional_correctness = "required"
concurrency_safety = "required"
verified_dependencies = true
verified_codegen = false
allow_unproven_assumptions = false
SOURCE
cat > "$pkg/src/types.spec.mkt" <<'SOURCE'
#[derive(Copy)]
pub struct Span {
    pub start: usize,
    pub end: usize,
}
#[derive(Copy)]
pub enum Layout {
    Tight,
    Loose,
}
pub fn nonempty(span: Span) -> bool
    ensures result == (span.start < span.end);
example nonempty(Span { start: 1, end: 2 }) == true;
example nonempty(Span { start: 2, end: 1 }) != true;
SOURCE
cat > "$pkg/src/types.mkt" <<'SOURCE'
pub fn nonempty(span: Span) -> bool { span.start < span.end }
SOURCE
cat > "$pkg/src/header.spec.mkt" <<'SOURCE'
use types::Layout;
pub fn offset(mode: Layout) -> usize
    ensures result <= 8;
example offset(Layout::Tight) == 4;
example offset(Layout::Loose) != 4;
SOURCE
cat > "$pkg/src/header.mkt" <<'SOURCE'
const HEADER: usize = 4;

pub fn offset(mode: Layout) -> usize {
    if mode == Layout::Tight { return HEADER; }
    8
}
SOURCE
cat > "$pkg/src/meter.spec.mkt" <<'SOURCE'
use types::Span;
#[contract_model("sha256:ae82a32ff912ab3a369e3f8d85d92ed55dd1bb11a8b0bb21befcb0f86a5536f6")]
pub fn length(span: Span, capacity: usize) -> Option<usize>
    ensures result != Some(0usize);
example length(Span { start: 1, end: 3 }, 6) == Some(6usize);
example length(Span { start: 1, end: 3 }, 5) != Some(6usize);
SOURCE
cat > "$pkg/src/meter.mkt" <<'SOURCE'
use types::Layout;

fn room(span: Span, tail: &[u8], at: usize, cap: usize) -> bool {
    types::nonempty(span) && tail.len() == 0 && at <= cap && span.end - span.start <= cap - at
}

pub fn length(span: Span, capacity: usize) -> Option<usize> {
    let tail = b"";
    let at = header::offset(Layout::Tight);
    if !room(span, &tail, at, capacity) { return None; }
    Some(at + (span.end - span.start))
}

#[test]
fn intervals() {
    let short = length(Span { start: 1, end: 3 }, 5);
    let reversed = length(Span { start: 2, end: 1 }, 4);
    let fits = length(Span { start: 0, end: 2 }, 6);
    assert short == None && reversed == None && fits == Some(6usize);
}
SOURCE
reject() {
    rc=0
    "$derive" "$@" > "$work/rejected" 2> "$work/errors" || rc=$?
    test "$rc" = 1 && test ! -s "$work/rejected"
}
archives() {
    "$driver" lock "$pkg" > "$work/lock"
    grep -Fxq "makoto-seed/1 sha256:$1" "$work/lock"
    printf 'makoto-source-model/38 archive-coverage-v238 sha256:%s sha256:%s sha256:%s 22\n' "$1" "$2" "$3" > "$pin"
    "$derive" export-model-v1 "$pkg" "$pin" --ordinary > "$work/ordinary"
    "$derive" export-model-v1 "$pkg" "$pin" --published > "$work/published"
    test "$(shasum -a 256 < "$work/ordinary" | cut -d' ' -f1)" = "$2"
    test "$(shasum -a 256 < "$work/published" | cut -d' ' -f1)" = "$3"
    printf 'makoto-source-model/38 archive-coverage-v238 sha256:%s sha256:%s sha256:%s 22\n' "$1" "$3" "$2" > "$work/swapped"
    reject export-model-v1 "$pkg" "$work/swapped" --published
}
archives bf433a29fdc1a91def301ea83aed28c9b228e068c310d0c8e4f5fc9ca9e39cce \
    a4b662f73a14600b49d731424b6a4b8ad8aa0a8da181e723270034bcee1dc9b3 \
    c11c7d52fbafd4ddffffcc9addb6069bdb5661aa12f2d2e1a2f0bd9b629200bc
sed 's@model/38 archive-coverage-v238@model/36 archive-coverage-v234@' "$pin" > "$work/old"
reject export-model-v1 "$pkg" "$work/old" --published
sed 's/fits == Some(6usize)/fits == Some(5usize)/' "$body" > "$work/wrong"
cp "$work/wrong" "$body"
reject export-model-v1 "$pkg" "$pin" --ordinary
archives 57d6b57987c537510948cde5b9bcb412cf0eecceb53589de4ef36c6a0197ea6b \
    7d0eecd2bb9f11adce1138d1830a6cb5ef2aa5f01c76e35d3540ba6cfa8b0bbc \
    68edc9b2ec3c384cf44a1030b7277027d89f95f2a00c0dac72b5c2993656100e
rc=0
"$derive" source-model-v38 "$pkg" "$pin" > "$work/coverage" || rc=$?
test "$rc" = 3
grep -Fxq 'open meter::intervals#s9.assert.1' "$work/coverage"
grep -q '^total 22 .* open [1-9]' "$work/coverage"
rc=0
"$derive" source-model-candidate-v38 "$pkg" "$work/lock" > "$work/receipt" 2> "$work/diagnostic" || rc=$?
test "$rc" = 3
test ! -s "$work/receipt"
grep -Fxq 'open meter::intervals#s9.assert.1' "$work/diagnostic"
