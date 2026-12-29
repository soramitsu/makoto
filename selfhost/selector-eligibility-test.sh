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
    "$producer" verify "$base" "$work/claims" "$work/legacy" > "$work/count"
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
    reset_claims
    add_claim 1 "$same" congruence
    add_claim 2 "$(order_claim "$kind" "$edge" false)" "$rule"
    refuse produce "$base" "$work/claims"
    refuse verify "$base" "$work/claims" "$work/expected"
done
echo 'Verified eleven producer routes and legacy replay across width and cubic order limits.'

