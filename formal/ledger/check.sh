#!/bin/sh
# Exercise the publication check on real sources and validation failures on
# a small independent document. No edits to the checkout's ledger or page.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
"$here/ledger.sh"
ledger=$here/target/debug/proof_ledger
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
mkdir -p "$tmp/formal/ledger" "$tmp/docs"
input=$tmp/formal/ledger/ledger.toml
page=$tmp/docs/assurance-ledger.md
cat > "$tmp/source" <<'SOURCE'
  private noncomputable def step (x : Nat) := x
pub(crate) fn run() {}
partial fn retry(x: u32) -> u32
pub spec fn is_digit(b: u8) -> bool
pub spec missing_fn()
// pub spec fn hidden()
lemma gap(low: int, high: int)
abbrev Mode := Nat
// lemma ignored()
// partial fn skipped()
partial missing()
// theorem commented : True
theorem longer : True
SOURCE
echo 'example reproduction' > "$tmp/guide.md"
cat > "$tmp/base" <<'TOML'
about = """
Fixture with a \u03bb.
"""
[[entry]]
id = "A"
area = "First"
title = "A claim"
status = "conditional"
proof = ["source::step"]
source = ["source::run", "source::retry", "source::is_digit", "source::gap", "source::Mode"]
depends = ["B"]
assumes = "An assumption"
remaining = "Resolve the premise"
guide = ["guide.md"]
controls = "Corrupt the input"
[[entry]]
id = "B"
area = "Second"
title = "A premise"
status = "open"
remaining = "Find a proof"
depends = []
[[entry]]
id = "C"
area = "First"
title = "A result"
status = "tested"
remaining = "Check other inputs"
run = "make test"
controls = "Omit a case"
TOML
cp "$tmp/base" "$input"
"$ledger" "$tmp" --render > "$page"
"$ledger" "$tmp" > "$tmp/counts"
grep -Fx "Checked 3 ledger entries. {'conditional': 1, 'open': 1, 'tested': 1}" "$tmp/counts"
grep -Fxq 'Fixture with a λ.' "$page"
grep -Fxq '**Proof:** [step](../source)' "$page"
grep -Fxq '**Reproduce:** [guide.md](../guide.md)' "$page"
grep -Fxq 'make test' "$page"
[ "$(grep '^### ' "$page" | cut -d' ' -f2 | tr -d '\n')" = ACB ]
echo stale >> "$page"
if "$ledger" "$tmp" > "$tmp/out" 2> "$tmp/error"; then
    echo 'accepted an outdated page' >&2
    exit 1
fi
grep -Fq 'out of date' "$tmp/error"

reject() {
    sed "$1" "$tmp/base" > "$input"
    if "$ledger" "$tmp" --render > "$tmp/out" 2> "$tmp/error" || [ -s "$tmp/out" ] || ! grep -Fq "$2" "$tmp/error"; then
        echo "unexpected outcome for $1" >&2
        cat "$tmp/error" >&2
        exit 1
    fi
}
reject 's/^id = "B"/id = "A"/' 'repeated ledger id'
reject 's/^depends = \[\]/depends = ["A"]/' 'circular dependency'
reject 's/^depends = \["B"\]/depends = ["A"]/' 'unknown dependency'
reject 's/^depends = \["B"\]/depends = ["D"]/' 'unknown dependency'
reject 's/status = "open"/status = "invalid"/' 'invalid ledger entry'
reject 's/^title/unknown/' 'invalid ledger entry'
reject 's/^title = "A claim"/title = 1/' 'invalid ledger entry'
reject 's/^proof = .*/proof = []/' 'cites no proof'
reject 's/^assumes = .*/assumes = ""/' 'names no premise'
reject '/^remaining = "Find/d' 'names no remaining work'
reject '/^controls = "Omit/d' 'lacks a command or a negative control'
reject '/^guide =/d' 'lacks a command or a negative control'
reject 's/guide.md/missing.md/' 'missing or unreadable file'
reject 's/source::step/source::commented/' 'missing declaration'
reject 's/source::run/source::long/' 'missing declaration'
reject 's/source::retry/source::retr/' 'missing declaration'
reject 's/source::retry/source::skipped/' 'missing declaration'
reject 's/source::retry/source::missing/' 'missing declaration'
reject 's/source::is_digit/source::is_dig/' 'missing declaration'
reject 's/source::is_digit/source::hidden/' 'missing declaration'
reject 's/source::is_digit/source::missing_fn/' 'missing declaration'
reject 's/source::gap/source::ga/' 'missing declaration'
reject 's/source::gap/source::ignored/' 'missing declaration'
reject 's/source::Mode/source::Mod/' 'missing declaration'
reject 's/\[\[entry\]\]/[[entry]/' 'invalid TOML'
echo 'Ledger validation, rendering and rejection controls passed.'
