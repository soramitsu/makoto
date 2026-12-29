#!/bin/sh
# Independent S0 exports cover every definition, ordered ID and claim.
set -eu
if [ "$#" != 2 ]; then echo "usage: $0 DERIVE DRIVER" >&2; exit 2; fi
derive=$1
driver=$2
export LC_ALL=C
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-machine-v40.XXXXXXXX")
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
    let got = match length(Span { start: 1, end: 3 }, 6) {
        Some(v) => v,
        None => { assert false; return; }
    };
    let known = true || got - 7 == 1;
    let empty = false && got - 7 == 1;
    assert known && !empty && got == 6;
    let mut i: usize = 0;
    while i < 3
        decreases 3 - i
    {
        let current = got - i;
        assert current + i == got;
        i += 1;
    }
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
    printf 'makoto-source-model/40 archive-coverage-v242 sha256:%s sha256:%s sha256:%s 29\n' "$1" "$2" "$3" > "$pin"
    "$derive" export-model-v1 "$pkg" "$pin" --ordinary > "$work/ordinary"
    "$derive" export-model-v1 "$pkg" "$pin" --published > "$work/published"
    test "$(shasum -a 256 < "$work/ordinary" | cut -d' ' -f1)" = "$2"
    test "$(shasum -a 256 < "$work/published" | cut -d' ' -f1)" = "$3"
    printf 'makoto-source-model/40 archive-coverage-v242 sha256:%s sha256:%s sha256:%s 29\n' "$1" "$3" "$2" > "$work/swapped"
    reject export-model-v1 "$pkg" "$work/swapped" --published
}
# The first assertion lives in the unselected arm. Both short-circuit
# expressions would underflow on their right side. The last assertion
# has three distinct reached states in the independent export.
archives 949eeb2ef368bdb9fcc317a31cd7fad7dbd13b2309532dd706b79bf76929839f \
    877960a634289f6e1c6d047b157e16029792f3ce2e02805f4995131fd5563ee2 \
    45977c1129947e3cc439984ebe0e3aef9dd123aa87fcfd675479c3f1bfb4cd61
sed 's@model/40 archive-coverage-v242@model/39 archive-coverage-v240@' "$pin" > "$work/old"
reject export-model-v1 "$pkg" "$work/old" --published
sed 's/!empty && got == 6/!empty \&\& got == 5/' "$body" > "$work/wrong"
cp "$work/wrong" "$body"
reject export-model-v1 "$pkg" "$pin" --ordinary
archives 7bd960941591a267cc2394d4f2a4f87c26d6e026670decb89058ed1bbc7bbe88 \
    33db42a8d9a6b8949f381f8e2c1a491e59ead4a2589680266e30bdef40b3933a \
    71eb61a2725eae86731a3d5918e0c846f0b423cb078d6275d99235b62ce17fd0
rc=0
"$derive" source-model-v40 "$pkg" "$pin" > "$work/coverage" || rc=$?
test "$rc" = 3
grep -Fxq 'open meter::intervals#s19.assert.1' "$work/coverage"
grep -q '^total 29 .* open [1-9]' "$work/coverage"
rc=0
"$derive" source-model-candidate-v40 "$pkg" "$work/lock" > "$work/receipt" 2> "$work/diagnostic" || rc=$?
test "$rc" = 3
test ! -s "$work/receipt"
grep -Fxq 'open meter::intervals#s19.assert.1' "$work/diagnostic"
