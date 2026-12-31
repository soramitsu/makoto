#!/bin/sh
# Exercise the singleton producer on synthetic Ukehi statements. Neither
# the claims nor the expected witnesses require a release or proof cache.
set -eu
if [ "$#" -lt 1 ] || [ "$#" -gt 2 ]; then
    echo "usage: $0 PRODUCER [PREVIOUS_PRODUCER]" >&2
    exit 2
fi
producer=$1
previous=${2:-}
PATH=/usr/bin:/bin
LC_ALL=C
export PATH LC_ALL
ulimit -s "$(ulimit -Hs)"
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-selectors.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
base=sha256:aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa

# One read at x0 is an opaque integer vertex. The quotient adds one
# more vertex for its numerator. Each order graph also has a zero vertex.
# All premises involving the left term belong to the claim's component.
order_claim() {
    kind=$1
    last=$2
    variant=${3:-plain}
    printf '∀'
    case "$kind" in
        read|split)
            printf ' (x0_s : List Int)'
            lhs='(Makoto.Seq.get x0_s x0)' ;;
        quotient|slice|short|known)
            lhs='(x0 / x1)' ;;
        *) exit 2 ;;
    esac
    i=0
    while [ "$i" -le "$last" ]; do
        printf ' (x%s : Int)' "$i"
        i=$((i+1))
    done
    if [ "$kind" = split ]; then
        printf ' (t0 : Bool) (t1 : Bool) (t2 : Bool) (t3 : Bool)'
    elif [ "$kind" = known ]; then
        printf ' (x80 : Int) (x99_unused : Int)'
    elif [ "$kind" = short ]; then
        printf ' (x99_unused : Int)'
    elif [ "$kind" = slice ]; then
        unused=$(printf 'x9%0116d' 0)
        printf ' (%s : Int)' "$unused"
    fi
    printf ',\n  '
    if [ "$kind" = split ]; then
        # The inner split on t0 exposes the two edges of the contradiction.
        # Three later disjunctions are split first, giving 31 order visits.
        printf '(h1 : (t0 = true) → (%s ≤ x1)) →\n  ' "$lhs"
        printf '(h2 : (t0 = false) → (%s ≤ x1)) →\n  ' "$lhs"
        printf '(h3 : (t0 = true) → (x1 ≤ x2)) →\n  '
        printf '(h4 : (t0 = false) → (x1 ≤ x2)) →\n  '
        h=5
    else
        printf '(h1 : %s ≤ x1) →\n  (h2 : x1 ≤ x2) →\n  ' "$lhs"
        h=3
    fi
    i=3
    while [ "$i" -le "$last" ]; do
        printf '(h%s : %s ≤ x%s) →\n  ' "$h" "$lhs" "$i"
        i=$((i+1))
        h=$((h+1))
    done
    if [ "$variant" = alias ]; then
        printf '(h%s : x%s = x%s) →\n  ' "$h" "$last" "$((last-1))"
        h=$((h+1))
    fi
    if [ "$kind" = split ]; then
        for i in 1 2 3; do
            printf '(h%s : (t%s = true) ∨ (t%s = false)) →\n  ' "$h" "$i" "$i"
            h=$((h+1))
        done
    elif [ "$kind" = known ]; then
        # The concrete assignment makes the two upper bounds identical.
        # The assignment simplifies to True before order propagation.
        printf '(h%s : x80 = (1 : Int)) →\n  ' "$h"
        printf '(h%s : %s ≤ (2 : Int)) →\n  ' "$((h+1))" "$lhs"
        printf '(h%s : %s ≤ (x80 + (1 : Int))) →\n  ' "$((h+2))" "$lhs"
        printf '(h%s : x99_unused ≤ x99_unused) →\n  ' "$((h+3))"
    elif [ "$kind" = short ]; then
        printf '(h%s : x99_unused ≤ x99_unused) →\n  ' "$h"
    elif [ "$kind" = slice ]; then
        # A disconnected premise group takes the original above 65535
        # bytes. Removing it retains exactly the quotient component.
        atom="$unused ≤ $unused"
        for i in 1 2 3 4 5; do atom="($atom) ∧ ($atom)"; done
        for i in 1 2 3 4 5 6 7 8; do
            printf '(h%s : %s) →\n  ' "$h" "$atom"
            h=$((h+1))
        done
    fi
    if [ "$variant" = false ]; then printf 'x2 < %s' "$lhs"
    else printf '%s ≤ x2' "$lhs"
    fi
}

# The only JSON escapes in these formulas are newline escapes.
goal_digest() {
    {
        printf 'makoto.goal.v1\000'
        printf '{"definitions":"sha256:6ad32853a39239ba8faed87316232c3af2752e61b3981298d8bea8812167148f",'
        printf '"prelude":"sha256:e34334bf6cb7d4c13ab776306208f1026b99f853817a715413b9595721a603cf","rules":2,"statement":"'
        printf '%s\n' "$1" | awk 'NR>1 {printf "\\n"} {printf "%s",$0}'
        printf '"}'
    } | if command -v sha256sum >/dev/null 2>&1; then
        sha256sum
    else
        shasum -a 256
    fi
}

reset_claims() {
    printf 'import Makoto.Prelude\nimport Makoto.Proof.Termination\n\nnamespace MakotoPkg\nnoncomputable section\n\nend\nend MakotoPkg\n\000' > "$work/claims"
    : > "$work/expected"
    : > "$work/legacy"
}

wire() {
    printf '{"base":"%s","goal":"sha256:%s","id":"%s","profile":"makoto-linear/4","translation":"%s","weights":%s}\n' \
        "$base" "${digest%% *}" "$id" "$1" "$2"
}

add_claim() {
    id="sample::selector#s$1.assert.1"
    printf '%s\000%s\000' "$id" "$2" >> "$work/claims"
    digest=$(goal_digest "$2")
    wire "$3" "${4:-[[1]]}" >> "$work/expected"
    wire "${5:-$3}" '[[1]]' >> "$work/legacy"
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

check_old_routes() {
    # Existing replay profiles still accept their own bounded searches.
    "$producer" verify-v34 "$base" "$work/claims" "$work/legacy" > "$work/count"
    printf '%s\n' "$1" | cmp - "$work/count"
    if [ -n "$previous" ]; then
        "$previous" produce "$base" "$work/claims" > "$work/previous"
        cmp "$work/legacy" "$work/previous"
    fi
}

# The wider read graph and the more expensive split are still provable
# with explicit matrices. Generate their two weight layouts independently.
zeros() {
    i=0
    while [ "$i" -lt "$1" ]; do printf ',0'; i=$((i+1)); done
}
wide="[[1,1,1$(zeros 61)]]"
branches="[[1$(zeros 56),1,1],[1$(zeros 55),1,1,0]]"
same=$(printf '∀ (x0_s : List Int) (x1 : Int) (x2 : Int),\n  (h1 : x1 = x2) →\n  (Makoto.Seq.get x0_s x1) = (Makoto.Seq.get x0_s x2)')
flipped=$(printf '∀ (x0_s : List Int) (x1 : Int) (x2 : Int) (t0 : Bool),\n  (h1 : t0 = (decide ((Makoto.Seq.get x0_s x1) ≥ x2))) →\n  (h2 : t0 = true) →\n  x2 ≤ (Makoto.Seq.get x0_s x1)')
reset_claims
add_claim 1 "$same" congruence
add_claim 2 "$flipped" integer_relations '[[1]]' congruence
add_claim 3 "$(order_claim read 62)" integer_relations
add_claim 4 "$(order_claim read 63)" arithmetic_classes "$wide" integer_relations
# 31 * 57^3 fits 6000000. 31 * 58^3 exceeds it.
add_claim 5 "$(order_claim split 55)" integer_relations
add_claim 6 "$(order_claim split 56)" focused "$branches" integer_relations
add_claim 7 "$(order_claim quotient 61)" affine
add_claim 8 "$(order_claim quotient 62 alias)" affine
add_claim 9 "$(order_claim slice 61)" sliced
add_claim 10 "$(order_claim short 61)" sliced
add_claim 11 "$(order_claim known 60)" sliced
"$producer" produce "$base" "$work/claims" > "$work/wire"
# The split proof permits either matrix rule. Both derive the same rows.
sed '6s/"translation":"focused"/"translation":"contextual"/' "$work/expected" > "$work/alternate"
cmp -s "$work/expected" "$work/wire" || cmp "$work/alternate" "$work/wire"
"$producer" verify "$base" "$work/claims" "$work/wire" > "$work/count"
printf '11\n' | cmp - "$work/count"
check_old_routes 11
sed '9s/\[\[1\]\]/[[0]]/' "$work/wire" > "$work/changed"
refuse verify "$base" "$work/claims" "$work/changed"
sed '5d' "$work/wire" > "$work/changed"
refuse verify "$base" "$work/claims" "$work/changed"

# Over budget and false both withhold even a valid prefix. Only the
# genuine over-budget proposition replays with the historical route.
for kind in quotient slice short known; do
    edge=61
    if [ "$kind" = known ]; then edge=60; fi
    if [ "$kind" = quotient ]; then rule=affine; else rule=sliced; fi
    reset_claims
    add_claim 1 "$same" congruence
    add_claim 2 "$(order_claim "$kind" "$((edge+1))")" "$rule"
    refuse produce "$base" "$work/claims"
    check_old_routes 2
    # The old singleton has a derivation under the earlier limits.
    # The current ordered component must fit the sliced selector budget.
    if [ "$rule" = sliced ]; then
        refuse verify "$base" "$work/claims" "$work/legacy"
    fi
    sed '2s/\[1\]/[0]/' "$work/legacy" > "$work/changed"
    refuse verify-v34 "$base" "$work/claims" "$work/changed"
    reset_claims
    add_claim 1 "$same" congruence
    add_claim 2 "$(order_claim "$kind" "$edge" false)" "$rule"
    refuse produce "$base" "$work/claims"
    refuse verify "$base" "$work/claims" "$work/expected"
    refuse verify-v34 "$base" "$work/claims" "$work/expected"
done
echo 'Verified eleven producer routes and legacy replay across width and cubic order limits.'

# The contextual selector introduces the implication before interval
# inference. This is the division bound observed on the claims helper.
# The expanded selector on the same source has a different matrix.
division='∀ (x0_i : Int) (t0_0 : Bool) (t1_0 : Int) (t2_0 : Int),
  (h1 : ((0 : Int) ≤ x0_i) ∧ (x0_i ≤ (18446744073709551615 : Int))) →
  (h2 : t0_0 = (decide (x0_i < (6 : Int)))) →
  (h3 : t0_0 = false) →
  (h4 : t1_0 = (x0_i / (6 : Int))) →
  (h5 : ((0 : Int) ≤ t1_0) ∧ (t1_0 ≤ (18446744073709551615 : Int))) →
  (h6 : t2_0 = (t1_0 + (4 : Int))) →
  (h7 : ((0 : Int) ≤ t2_0) ∧ (t2_0 ≤ (18446744073709551615 : Int))) →
  (x0_i < (65532 : Int)) → (t2_0 < (10926 : Int))'
reset_claims
add_claim 12 "$division" contextual
"$producer" verify "$base" "$work/claims" "$work/expected" > "$work/count"
printf '1\n' | cmp - "$work/count"
"$producer" produce "$base" "$work/claims" > "$work/wire"
cmp "$work/expected" "$work/wire"
for rows in '[[0]]' '[[1],[1]]' '[[6,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1]]'; do
    wire contextual "$rows" > "$work/changed"
    refuse verify "$base" "$work/claims" "$work/changed"
done
# At i = 65531 the result is exactly 10925. Bind the changed formula
# to its own digest so that rejection must reach arithmetic replay.
reset_claims
add_claim 13 "$(printf '%s' "$division" | sed 's/10926/10925/')" contextual
refuse verify "$base" "$work/claims" "$work/expected"
refuse produce "$base" "$work/claims"

# Neither a disjunct nor a guard inside the premise is a fact.
for outer in '(False ∨ True)' '(False → True)'; do
    reset_claims
    add_claim 14 "$outer → False" contextual
    refuse verify "$base" "$work/claims" "$work/expected"
done

# An indexed read from a replicated list reduces in a closed claim.
# Reading at a quantified index requires a separate computed proof.
seq='(List.replicate (2 : Nat) (7 : Int))'
reset_claims
add_claim 15 "((Makoto.Seq.get $seq (1 : Int)) = (7 : Int))" contextual
"$producer" verify "$base" "$work/claims" "$work/expected" > "$work/count"
printf '1\n' | cmp - "$work/count"
reset_claims
add_claim 16 "((Makoto.Seq.len $seq) = (2 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (2 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get $seq w0)) ∧ ((Makoto.Seq.get $seq w0) ≤ (18446744073709551615 : Int)))))" computed '[[1]]' contextual
"$producer" verify "$base" "$work/claims" "$work/expected" > "$work/count"
printf '1\n' | cmp - "$work/count"
refuse verify "$base" "$work/claims" "$work/legacy"
echo 'Verified the introduced division bound, rejected altered weights and false premises, and distinguished two replicated-list selectors.'


# Both polarities of t0 prove the two required order edges. Six other
# Boolean cases produce 128 terminal contradictions in the ungrounded
# tree. Each assignment of a fresh Bool contributes two terms.
guarded_integer() {
    extra=$1
    lhs='(Makoto.Seq.get x0_s x0)'
    printf '∀ (x0_s : List Int) (x0 : Int) (x1 : Int) (x2 : Int)'
    for i in 0 1 2 3 4 5 6 7; do printf ' (t%s : Bool)' "$i"; done
    i=1
    while [ "$i" -le "$extra" ]; do
        printf ' (x%s : Bool)' "$((i+2))"
        i=$((i+1))
    done
    printf ',\n  '
    printf '(h1 : (t0 = true) → (%s ≤ x1)) →\n  ' "$lhs"
    printf '(h2 : (t0 = false) → (%s ≤ x1)) →\n  ' "$lhs"
    printf '(h3 : (t0 = true) → (x1 ≤ x2)) →\n  '
    printf '(h4 : (t0 = false) → (x1 ≤ x2)) →\n  '
    i=1
    while [ "$i" -le "$extra" ]; do
        printf '(h%s : x%s = true) →\n  ' "$((i+4))" "$((i+2))"
        i=$((i+1))
    done
    h=$((5+extra))
    for i in 1 2 3 4 5 6; do
        printf '(h%s : (t%s = true) ∨ (t%s = false)) →\n  ' "$h" "$i" "$i"
        h=$((h+1))
    done
    printf '((t7 = true) ∨ (t7 = false)) → '
    if [ "${2:-true}" = false ]; then printf '(x2 < %s)' "$lhs"
    else printf '(%s ≤ x2)' "$lhs"
    fi
}

# The ordered search makes 702 propagation passes, plus one sweep per
# terminal. The effective costs are 830 * 300 and 830 * 302, on opposite
# sides of 250000. Both singleton claims still replay under v34.
reset_claims
add_claim 17 "$(guarded_integer 126)" integer_relations
add_claim 18 "$(guarded_integer 127)" focused '[[1,0,0,1,1],[1,0,1,1,0]]' integer_relations
"$producer" verify-v34 "$base" "$work/claims" "$work/legacy" > "$work/count"
printf '2\n' | cmp - "$work/count"
refuse verify "$base" "$work/claims" "$work/legacy"
"$producer" produce "$base" "$work/claims" > "$work/wire"
cmp "$work/expected" "$work/wire"
"$producer" verify "$base" "$work/claims" "$work/wire" > "$work/count"
printf '2\n' | cmp - "$work/count"
for row in 1 2; do
    sed "${row}s/\\[\\[1/[[0/" "$work/wire" > "$work/changed"
    refuse verify "$base" "$work/claims" "$work/changed"
done
reset_claims
add_claim 19 "$(guarded_integer 126 false)" integer_relations
refuse verify "$base" "$work/claims" "$work/expected"
refuse verify-v34 "$base" "$work/claims" "$work/expected"
refuse produce "$base" "$work/claims"
echo 'Verified integer and focused proofs around the disjunctive implication budget.'

# A dynamic index is not an enumerated read. The fixed-index form and
# the explicit premise about that same variable may each use bounds.
reads=$(printf '∀ (x0_s : List Int) (x0_i : Int),\n  (h1 : (Makoto.Seq.len x0_s) = (2 : Int)) →\n  (h2 : (Makoto.Seq.get x0_s (0 : Int)) ≤ (7 : Int)) →\n  (h3 : (Makoto.Seq.get x0_s (1 : Int)) ≤ (7 : Int)) →')
fixed=$(printf '%s\n  (Makoto.Seq.get x0_s (0 : Int)) ≤ (7 : Int)' "$reads")
variable=$(printf '%s\n  (Makoto.Seq.get x0_s x0_i) ≤ (7 : Int)' "$reads")
explicit=$(printf '%s\n  (h4 : (Makoto.Seq.get x0_s x0_i) ≤ (7 : Int)) →\n  (Makoto.Seq.get x0_s x0_i) ≤ (7 : Int)' "$reads")
bad=$(printf '%s\n  (Makoto.Seq.get x0_s (0 : Int)) ≤ (6 : Int)' "$reads")
reset_claims
add_claim 20 "$fixed" bounds
add_claim 21 "$explicit" bounds
"$producer" verify "$base" "$work/claims" "$work/expected" > "$work/count"
printf '2\n' | cmp - "$work/count"
sed '2s/\[1\]/[0]/' "$work/expected" > "$work/changed"
refuse verify "$base" "$work/claims" "$work/changed"
add_claim 22 "$variable" bounds
"$producer" verify-v34 "$base" "$work/claims" "$work/legacy" > "$work/count"
printf '3\n' | cmp - "$work/count"
refuse verify "$base" "$work/claims" "$work/expected"
reset_claims
add_claim 23 "$bad" bounds
refuse verify "$base" "$work/claims" "$work/expected"
refuse verify-v34 "$base" "$work/claims" "$work/expected"
refuse produce "$base" "$work/claims"
echo "Checked literal and variable list bounds, rejected altered weights and a false element bound."

# Only x1 has a defining equality. An unrelated Boolean assignment
# must not enable the concrete-encoding route for the parameter x0.
# Both differences still have direct proofs under ordinary arithmetic.
difference_claim() {
    printf '∀ (x0 : Int) (x1 : Int) (t0 : Bool),\n'
    printf '  (h1 : (%s : Int) ≤ x1) →\n' "$2"
    printf '  (h2 : t0 = true) →\n'
    printf '  (h3 : x1 = x0) →\n'
    printf '  ((0 : Int) ≤ (%s - (1 : Int))) ∧ ((0 : Int) ≤ x0)' "$1"
}

for term in x0 x1; do
    for lower in 1 0; do
        reset_claims
        id='sample::a#s1.assert.1'
        statement=$(difference_claim "$term" "$lower")
        printf '%s\000%s\000' "$id" "$statement" >> "$work/claims"
        digest=$(goal_digest "$statement")
        printf '{"base":"%s","components":["concrete_encodings","bounds"],"goal":"sha256:%s","id":"%s","profile":"makoto-linear/4","translation":"control","weights":[[1,1,1,0],[1]]}\n' \
            "$base" "${digest%% *}" "$id" > "$work/control"
        if [ "$lower" = 0 ]; then
            # A counterexample sets x0 and x1 to zero and t0 to true.
            refuse verify "$base" "$work/claims" "$work/control"
            refuse verify-v34 "$base" "$work/claims" "$work/control"
            refuse produce "$base" "$work/claims"
            continue
        fi
        "$producer" verify-v34 "$base" "$work/claims" "$work/control" > "$work/count"
        printf '1\n' | cmp - "$work/count"
        if [ "$term" = x0 ]; then
            refuse verify "$base" "$work/claims" "$work/control"
        else
            "$producer" verify "$base" "$work/claims" "$work/control" > "$work/count"
            printf '1\n' | cmp - "$work/count"
            sed 's/\[1,1,1,0\]/[0,0,0,0]/' "$work/control" > "$work/changed"
            refuse verify "$base" "$work/claims" "$work/changed"
            sed 's/\[1\]\]/[0]]/' "$work/control" > "$work/changed"
            refuse verify "$base" "$work/claims" "$work/changed"
        fi
        "$producer" produce "$base" "$work/claims" > "$work/wire"
        grep -Fq '"translation":"direct"' "$work/wire"
        "$producer" verify "$base" "$work/claims" "$work/wire" > "$work/count"
        printf '1\n' | cmp - "$work/count"
    done
done
echo 'Checked concrete subtraction with a free and a defined operand, false bounds and changed rows.'

# A read conjunction opens two leaves even when the same comparisons
# are already available in the context. Bind mutations to their own goal.
read_pair() {
    printf '∀ (x0_s : List Int) (x1_s : List Int) (x0_flag : Bool),\n'
    printf '  (h1 : (x0_flag = true) → (x0_s = x1_s)) →\n'
    printf '  (h2 : (0 : Int) ≤ (Makoto.Seq.get x0_s (0 : Int))) →\n'
    printf '  (h3 : (Makoto.Seq.get x0_s (0 : Int)) ≤ (7 : Int)) →\n'
    printf '  ((0 : Int) ≤ (Makoto.Seq.get x0_s (0 : Int))) ∧ ((Makoto.Seq.get x0_s (0 : Int)) ≤ (%s : Int))' "$1"
}
reset_claims
add_claim 26 "$(read_pair 7)" frames '[[1],[1]]'
"$producer" verify "$base" "$work/claims" "$work/expected" > "$work/count"
printf '1\n' | cmp - "$work/count"
"$producer" verify-v34 "$base" "$work/claims" "$work/legacy" > "$work/count"
printf '1\n' | cmp - "$work/count"
refuse verify "$base" "$work/claims" "$work/legacy"
for rows in '[[1],[0]]' '[[0],[1]]' '[[1],[1],[1]]'; do
    wire frames "$rows" > "$work/changed"
    refuse verify "$base" "$work/claims" "$work/changed"
done
"$producer" produce "$base" "$work/claims" > "$work/issued"
"$producer" verify "$base" "$work/claims" "$work/issued" > "$work/count"
printf '1\n' | cmp - "$work/count"
reset_claims
add_claim 27 "$(read_pair 6)" frames '[[1],[1]]'
refuse verify "$base" "$work/claims" "$work/expected"
refuse produce "$base" "$work/claims"
echo "Verified both read bounds and refused missing, extra or zero rows and a false upper bound."

# Updating a list preserves its length. Projecting that length before
# premise selection retains h3 and the lower bound on the list length.
# Earlier frame replay also tried a graph which dropped h3 first.
frame_length='∀ (x0_s : List Int) (x0 : Int) (x1 : Int) (x2 : Int),
  (h1 : x0 ≤ x1) →
  (h2 : x1 < x2) →
  (h3 : x0 ≤ (Makoto.Seq.len (Makoto.Seq.update x0_s x0 (0 : Int)))) →
  x0 < x2'
reset_claims
add_claim 28 "$frame_length" frames '[[1,0,1,1,0]]'
wire frames '[[1,1,1]]' > "$work/old"
"$producer" verify-v34 "$base" "$work/claims" "$work/old" > "$work/count"
printf '1\n' | cmp - "$work/count"
refuse verify "$base" "$work/claims" "$work/old"
"$producer" verify "$base" "$work/claims" "$work/expected" > "$work/count"
printf '1\n' | cmp - "$work/count"
for rows in '[[1,0,1,1]]' '[[1,0,1,0,1]]' '[[0,0,0,0,0]]'; do
    wire frames "$rows" > "$work/changed"
    refuse verify "$base" "$work/claims" "$work/changed"
done
# The non-strict premise admits all three integers equal to zero.
reset_claims
add_claim 29 "$(printf '%s' "$frame_length" | sed 's/x1 < x2/x1 ≤ x2/')" frames '[[1,0,1,1,0]]'
refuse verify "$base" "$work/claims" "$work/expected"
refuse produce "$base" "$work/claims"
echo 'Verified frame premises after length projection and rejected the shorter historical row.'
