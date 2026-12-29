#!/bin/sh
# Run against an assembled native producer. Generate the statement archive
# and the expected wire independently, without an Ofuda or witness cache.
set -eu
if [ "$#" != 1 ]; then
    echo "usage: $0 PRODUCER" >&2
    exit 2
fi
producer=$1
PATH=/usr/bin:/bin
export PATH
ulimit -s "$(ulimit -Hs)"
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-constructors.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
base=sha256:aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
other=sha256:bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb

# Reconstruct the Ukehi formulas for appending one byte to an empty
# vector. The well-formedness goal ranges over the actual element lists.
byte_range() {
    len="(Makoto.Seq.len $1)"
    elem="(Makoto.Seq.get $1 w0)"
    printf '%s' "(∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < $len) → (((0 : Int) ≤ $elem) ∧ ($elem ≤ (255 : Int)))))"
}

vec_domain() {
    len="(Makoto.Seq.len ($1.elems))"
    cap="(Makoto.V2.cap $1)"
    printf '%s' "(($len ≤ $cap) ∧ (($cap ≤ $max) ∧ $(byte_range "($1.elems)")))"
}

max='(18446744073709551615 : Int)'
one='([(65 : Int)] : List Int)'
empty='({ elems := ([] : List Int), cap := (0 : Int) } : Makoto.V2.Vec Int)'
full="({ elems := $one, cap := (1 : Int) } : Makoto.V2.Vec Int)"
before="(Makoto.Seq.len ($empty.elems))"
after="(Makoto.Seq.len ($full.elems))"
n="(Makoto.Seq.len $one)"
bytes="((0 : Int) ≤ $n) ∧ (($n ≤ $max) ∧ $(byte_range "$one"))"
domain="$(vec_domain "$empty") ∧ (($bytes) ∧ $(vec_domain "$full"))"

append_result() {
    printf '%s' "(true = true) → (($1 = ($before + $n)) ∧ ($1 ≤ (16777216 : Int)))"
}

success=$(append_result "$after")
failure="¬($(append_result "$before"))"
dot='(Makoto.Seq.len ([(46 : Int)] : List Int))'
zero='(Makoto.Seq.len ([] : List Int))'
vacuous="(false = true) → ((($dot > (0 : Int)) ∧ ($zero > (0 : Int))) ∧ ($before = (0 : Int)))"

# Each formula is one line and contains no JSON escapes. Recompute the
# digest even on false claims so a stale identity cannot mask acceptance.
goal_digest() {
    {
        printf 'makoto.goal.v1\000'
        printf '{"definitions":"sha256:6ad32853a39239ba8faed87316232c3af2752e61b3981298d8bea8812167148f",'
        printf '"prelude":"sha256:e34334bf6cb7d4c13ab776306208f1026b99f853817a715413b9595721a603cf","rules":2,"statement":"%s"}' "$1"
    } | if command -v sha256sum >/dev/null 2>&1; then
        sha256sum
    else
        shasum -a 256
    fi
}

header() {
    printf 'import Makoto.Prelude\nimport Makoto.Proof.Termination\n\nnamespace MakotoPkg\nnoncomputable section\n\nend\nend MakotoPkg\n\000'
}

# Give the kit formulas fresh IDs. Neither route nor witness depends on
# the release ID or the base from which a statement originally came.
add_claim() {
    id="sample::@example$1#d.example.1"
    printf '%s\000%s\000' "$id" "$2" >> "$work/claims"
    digest=$(goal_digest "$2")
    rule=$3
    profile='"profile":"makoto-linear/4"'
    if [ "$rule" = constructor ]; then
        profile='"prepared":true,"profile":"makoto-linear/4-closed-constructor/1"'
        rule=contextual
    fi
    printf '{"base":"%s","goal":"sha256:%s","id":"%s",%s,"translation":"%s","weights":[[1]]}\n' \
        "$base" "${digest%% *}" "$id" "$profile" "$rule" >> "$work/expected"
}

refuse() {
    status=0
    "$producer" "$@" > "$work/out" 2> "$work/err" || status=$?
    if [ "$status" != 1 ] || [ -s "$work/out" ]; then
        echo "Expected refusal with empty output from $*" >&2
        cat "$work/err" >&2
        exit 1
    fi
}

# The former routing selected bounds for the first statement and direct
# for the next three. Compare the canonical record, including the rule.
header > "$work/claims"
add_claim 1 "$domain" constructor
add_claim 2 "$success" contextual
add_claim 3 "$failure" integer_relations
add_claim 4 "$vacuous" congruence
"$producer" produce "$base" "$work/claims" > "$work/wire"
cmp "$work/expected" "$work/wire"
"$producer" verify "$base" "$work/claims" "$work/wire" > "$work/count"
printf '4\n' | cmp - "$work/count"
refuse verify "$other" "$work/claims" "$work/wire"
sed '4s/}$//' "$work/wire" > "$work/changed"
refuse verify "$base" "$work/claims" "$work/changed"
sed '1s|/4-closed-constructor/1|/4|' "$work/wire" > "$work/changed"
refuse verify "$base" "$work/claims" "$work/changed"
sed '2s|\[\[1\]\]|[[0]]|' "$work/wire" > "$work/changed"
refuse verify "$base" "$work/claims" "$work/changed"

# A false tail must withhold the valid prefix. Check replay independently
# with a well-formed unit witness rebound to each changed proposition.
false_tail() {
    header > "$work/claims"
    : > "$work/expected"
    add_claim 1 "$success" contextual
    add_claim 2 "$1" "$2"
    refuse produce "$base" "$work/claims"
    refuse verify "$base" "$work/claims" "$work/expected"
}

false_tail "$(printf '%s' "$domain" | sed 's/cap := (1 : Int)/cap := (0 : Int)/g')" constructor
false_tail "$(printf '%s' "$domain" | sed 's/(65 : Int)/(256 : Int)/g')" constructor
false_tail "$(append_result "$before")" contextual
false_tail "¬($success)" integer_relations
false_tail "$(printf '%s' "$vacuous" | sed 's/false = true/true = true/')" congruence
echo 'Verified four constructor routes and rejected false claims and altered evidence.'
