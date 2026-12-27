#!/bin/sh
# This profile takes independently pinned statement and witness archives.
# Rebuild the identity chain around each bad case to exercise inner checks.
set -eu
export LC_ALL=C
derive=${1:?makoto-derive}
d=$(mktemp -d "${TMPDIR:-/tmp}/archive-replay.XXXXXXXX")
trap 'rm -rf "$d"' EXIT
trap 'exit 1' HUP INT TERM
hash() {
    if command -v sha256sum >/dev/null 2>&1; then sha256sum;else shasum -a 256;fi | cut -d ' ' -f 1
}
tagged() {
    { printf 'makoto.%s.v1\000' "$1"; cat; } | hash
}
prelude=e34334bf6cb7d4c13ab776306208f1026b99f853817a715413b9595721a603cf
kernel=aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
definitions='demo
'
defs=$(printf '%s' "$definitions" | tagged definitions)
one='z::tiny#s1.assert.1'
two='z::tiny#s2.assert.1'
goal() {
    printf '{"definitions":"sha256:%s","prelude":"sha256:%s","rules":1,"statement":"%s"}' "$defs" "$prelude" "$1" | tagged goal
}
statement() {
    first=$1
    second=$2
    printf '%s\000%s\000%b\000%s\000%s\000' "$definitions" "$one" "$first" "$two" "$second" > "$d/archive"
    a=$(goal "$first")
    b=$(goal "$second")
    base=$(printf '{"definitions":"sha256:%s","goals":[["%s","sha256:%s"],["%s","sha256:%s"]],"kernel":"sha256:%s","prelude":"sha256:%s","support":[]}' \
        "$defs" "$one" "$a" "$two" "$b" "$kernel" "$prelude" | tagged base)
    archive=$(hash < "$d/archive")
}
slot() {
    printf '{"base":"sha256:%s","goal":"sha256:%s","id":"%s","profile":"makoto-linear/%s","translation":"%s","weights":%s}\000' \
        "$base" "$1" "$2" "${5:-3}" "$3" "$4"
}
mode="archive-replay-v1"
test_archive() {
    rc=0
    "$derive" "$mode" "$d/archive" "$archive" "$kernel" "$base" "$d/slots" "${3:-$(hash < "$d/slots")}" > "$d/out" || rc=$?
    if [ "$rc" != "$2" ]; then
        echo "Unexpected status $rc for $1" >&2
        exit 1
    fi
    if [ "$2" = 1 ]; then [ ! -s "$d/out" ];fi
}
statement '(0 : Int) = (0 : Int)' '(1 : Int) < (2 : Int)'
slot "$a" "$one" direct '[[1]]' > "$d/slots"
slot "$b" "$two" bounds '[[1]]' >> "$d/slots"
test_archive direct-and-bounds 0
grep -q '^makoto-archive-replay/1 total 2 replayed 2 direct 1 bounds 1 congruence 0 integer 0 omitted 0$' "$d/out"
test_archive stale-witness-pin 1 "$archive"
old=$archive
archive=$kernel
test_archive stale-archive-pin 1
archive=$old
slot "$a" "$one" congruence '[[1]]' > "$d/slots"
slot "$b" "$two" integer_relations '[[1]]' >> "$d/slots"
test_archive congruence-and-integer 0
grep -q '^makoto-archive-replay/1 total 2 replayed 2 direct 0 bounds 0 congruence 1 integer 1 omitted 0$' "$d/out"
slot "$a" "$one" direct '[[1]]' > "$d/slots"
test_archive truncated 1
printf '\000' >> "$d/slots"
test_archive explicit-omission 3
grep -q '^makoto-archive-replay/1 total 2 replayed 1 direct 1 bounds 0 congruence 0 integer 0 omitted 1$' "$d/out"
printf '\000' >> "$d/slots"
test_archive extra-slot 1
printf '\000\000' > "$d/slots"
test_archive all-omitted 1
for malformed in '[[0]]' '[[01]]' '[[1],[1]]' '[[1,0]]' '[[-1]]';do
    slot "$a" "$one" direct "$malformed" > "$d/slots"
    slot "$b" "$two" bounds '[[1]]' >> "$d/slots"
    test_archive malformed 1
done
slot "$b" "$two" bounds '[[1]]' > "$d/slots"
slot "$a" "$one" direct '[[1]]' >> "$d/slots"
test_archive reordered 1
slot "$a" "$one" direct '[[1]]' > "$d/slots"
slot "$b" "$two" bounds '[[1]]' 4 >> "$d/slots"
test_archive profile 1
slot "$a" "$one" direct '[[1]]' > "$d/slots"
slot "$b" "$two" unknown '[[1]]' >> "$d/slots"
test_archive unsupported 1
slot "$a" "$one" direct '[[1]]' > "$d/slots"
slot "$b" "$two" bounds '[[1]]' >> "$d/slots"
old=$kernel
kernel=$archive
test_archive kernel 1
kernel=$old
statement '(0 : Int) = (1 : Int)' '(1 : Int) < (2 : Int)'
slot "$a" "$one" direct '[[1]]' > "$d/slots"
slot "$b" "$two" bounds '[[1]]' >> "$d/slots"
test_archive false-direct 1
statement '(0 : Int) = (0 : Int)' '(2 : Int) < (1 : Int)'
slot "$a" "$one" direct '[[1]]' > "$d/slots"
slot "$b" "$two" bounds '[[1]]' >> "$d/slots"
test_archive false-bounds 1
statement '∀ (x0_x : Int),\n  (h1 : x0_x < (5 : Int)) →\n  x0_x ≤ (4 : Int)' '(1 : Int) < (2 : Int)'
slot "$a" "$one" direct '[[1,1]]' > "$d/slots"
slot "$b" "$two" bounds '[[1]]' >> "$d/slots"
test_archive two-rows 0
old=$base
base=$archive
test_archive base 1
base=$old
slot "$a" "$one" direct '[[2,1]]' > "$d/slots"
slot "$b" "$two" bounds '[[1]]' >> "$d/slots"
test_archive unbalanced 1
statement '∀ (x0_x : Int),\n  (h1 : x0_x < (5 : Int)) →\n  x0_x ≤ (3 : Int)' '(1 : Int) < (2 : Int)'
slot "$a" "$one" direct '[[1,1]]' > "$d/slots"
slot "$b" "$two" bounds '[[1]]' >> "$d/slots"
test_archive false-two-rows 1
echo 'Rule-1 witness identity, replay and refusal controls passed.'
# The fallback is opt-in. The prefix "x = opaque()" still visits x,
# even when the rest of that whole positive premise gets omitted.
mode="archive-replay-v2"
assume() {
    statement "$1" '(1 : Int) < (2 : Int)'
    slot "$a" "$one" direct "${2:-[[1,1]]}" > "$d/slots"
    slot "$b" "$two" bounds '[[1]]' >> "$d/slots"
}
assume '∀ (x0_y : Int) (x0_x : Int),\n  (h1 : x0_y = (MakotoPkg.m_demo.sf_value x0_x)) →\n  (h2 : x0_x < (5 : Int)) →\n  x0_x ≤ (4 : Int)'
test_archive visit-before-unsupported 0
grep -q '^makoto-archive-replay/2 total 2 replayed 2 direct 0 bounds 1 congruence 0 integer 0 projected 1 omitted 0$' "$d/out"
mode="archive-replay-v1"
test_archive v1-isolated 1
mode="archive-replay-v2"
assume '∀ (x0_y : Int) (x0_x : Int),\n  (h1 : x0_y = (MakotoPkg.m_demo.sf_value x0_x)) →\n  (h2 : x0_x < (5 : Int)) →\n  x0_x ≤ (4 : Int)' '[[1,1,0]]'
test_archive extra-weight 1
# The length fact occurs between the conclusion and ordinary premises.
assume '∀ (x0_y : List Int) (x0_x : Int),\n  (h1 : (Makoto.Seq.len x0_y) = (MakotoPkg.m_demo.sf_value x0_x)) →\n  (h2 : x0_x < (5 : Int)) →\n  x0_x ≤ (4 : Int)' '[[1,0,1]]'
test_archive length-fact 0
slot "$a" "$one" direct '[[1,1]]' > "$d/slots"
slot "$b" "$two" bounds '[[1]]' >> "$d/slots"
test_archive missing-length-weight 1
slot "$a" "$one" direct '[[1,1,0]]' > "$d/slots"
slot "$b" "$two" bounds '[[1]]' >> "$d/slots"
test_archive moved-length-weight 1
assume '∀ (x0_x : Int) (t0_case : Option MakotoPkg.m_demo.T_Frame),\n  (h1 : t0_case = t0_case) →\n  (h2 : x0_x < (5 : Int)) →\n  x0_x ≤ (4 : Int)'
test_archive erased-option 0
assume '∀ (x0_x : Int) (x0_x : MakotoPkg.m_demo.T_Frame),\n  (h1 : x0_x < (5 : Int)) →\n  x0_x ≤ (4 : Int)'
test_archive duplicate-binder 1
assume '∀ (x0_x : Int) (t0_case : MakotoPkg.m_demo.T_Frame),\n  (h1 : x0_x < (5 : Int)) →\n  t0_case.f_length ≤ (4 : Int)'
test_archive retained-reference 1
assume '∀ (x0_x : Int),\n  (h1 : ¬(MakotoPkg.m_demo.sf_enabled x0_x)) →\n  (h2 : x0_x < (5 : Int)) →\n  x0_x ≤ (3 : Int)'
test_archive unchanged-false-goal 1
assume '∀ (x0_x : Int),\n  (h1 : (MakotoPkg.m_demo.sf_value x0_x) = (1 : Int))) →\n  (h2 : x0_x < (5 : Int)) →\n  x0_x ≤ (4 : Int)'
test_archive close-mismatch 1
assume '∀ (x0_x : Int),\n  (h1 : MakotoPkg.m_demo.sf_enabled x0_x) →\n  (h3 : x0_x < (5 : Int)) →\n  x0_x ≤ (4 : Int)'
test_archive missing-hypothesis 1
assume '∀ (x0_x : Int),\n  (h1 : x0_x < (5 : Int)) →\n  (MakotoPkg.m_demo.sf_enabled x0_x) ∧ (x0_x ≤ (4 : Int))'
test_archive unsupported-claim 1
mode="archive-replay-v1"
echo 'Projected direct witness identity and refusal controls passed.'
# A one-to-one renaming must leave independent quantified variables
# independent. Rebuild every digest for the changed claim and scopes.
assume '∀ (b0_x : Int),\n  (h1 : b0_x < (5 : Int)) →\n  b0_x ≤ (4 : Int)'
mode="archive-replay-v2"
test_archive previous-profile 1
mode="archive-replay-v3"
test_archive pattern-variable 0
grep -q '^makoto-archive-replay/3 total 2 replayed 2 direct 0 bounds 1 congruence 0 integer 0 projected 0 normalized 1 omitted 0$' "$d/out"
assume '∀ (b0_x : Int) (x9_b0_x : Int),\n  (h1 : b0_x < (5 : Int)) →\n  x9_b0_x ≤ (4 : Int)'
test_archive name-capture 1
assume '∀ (b0_x : Int) (b1_x : Int),\n  (h1 : b0_x < (5 : Int)) →\n  b1_x ≤ (4 : Int)'
test_archive distinct-names 1
assume '∀ (b0_x : Int),\n  (h1 : b0_x < (5 : Int)) →\n  b0_x ≤ (3 : Int)'
test_archive false-renamed 1
assume '(18446744073709551615 : Int) < (18446744073709551616 : Int)' '[[1]]'
test_archive modulus 0
assume '(18446744073709551616 : Int) ≤ (18446744073709551615 : Int)' '[[1]]'
test_archive no-wrap 1
assume '(18446744073709551615 : Int) < (18446744073709551617 : Int)' '[[1]]'
test_archive beyond-modulus 1
assume '∀ (x0_y : MakotoPkg.m_demo.T_Value),\n  (h1 : x0_y = x0_y) →\n  True' '[[1]]'
test_archive vacuous-binder 0
assume '∀ (x0_y : MakotoPkg.m_demo.T_Value),\n  (h1 : x0_y = x0_y) →\n  False' '[[1]]'
test_archive vacuous-false 1
assume '∀ (x0_y : MakotoPkg.m_demo.T_Value),\n  (h1 : x0_y = x0_y) →\n  x9_unused = x9_unused' '[[1]]'
test_archive fresh-name 1
assume '∀ (x0_x : Int),\n  (h1 : ([x0_x] : List Int) = (MakotoPkg.m_demo.sf_list x0_x)) →\n  (h2 : x0_x < (5 : Int)) →\n  x0_x ≤ (4 : Int)'
test_archive literal-list 0
assume '∀ (x0_x : Int),\n  (h1 : ([x0_x] : List Int) = (MakotoPkg.m_demo.sf_list x0_x)) →\n  (h2 : x0_x < (5 : Int)) →\n  x0_x ≤ (3 : Int)'
test_archive literal-false 1
assume '∀ (x0_x : Int) (x0_y : Int),\n  (h1 : (x0_x / x0_y) = (MakotoPkg.m_demo.sf_value x0_y)) →\n  (h2 : x0_x < (5 : Int)) →\n  x0_x ≤ (4 : Int)'
test_archive division-prefix 0
assume '∀ (x0_x : Int) (x0_y : Int),\n  (h1 : (x0_x / x0_y) = (MakotoPkg.m_demo.sf_value x0_y)) →\n  (h2 : x0_x < (5 : Int)) →\n  x0_y ≤ (4 : Int)'
test_archive division-false 1
assume '∀ (x0_x : Int),\n  (h1 : x0_x = (x0_x * (Makoto.pow2 x0_x))) →\n  (h2 : x0_x < (5 : Int)) →\n  x0_x ≤ (4 : Int)'
test_archive opaque-factor 0
slot "$a" "$one" direct '[[1,2]]' > "$d/slots"
slot "$b" "$two" bounds '[[1]]' >> "$d/slots"
test_archive changed-prefix-weight 1
echo 'Normalized direct matrix, scalar and alpha-renaming controls passed.'
mode="archive-replay-v1"
# Identical statements still require their individual obligation IDs.
mode="archive-replay-v3"
statement '(0 : Int) = (0 : Int)' '(0 : Int) = (0 : Int)'
slot "$a" "$one" direct '[[1]]' > "$d/slots"
slot "$b" "$two" direct '[[1]]' >> "$d/slots"
test_archive repeated-goal 0
slot "$a" "$one" direct '[[1]]' > "$d/slots"
slot "$b" "$one" direct '[[1]]' >> "$d/slots"
test_archive repeated-id-refused 1
# Bounds require an independent interval proof before the supplied
# singleton is replayed. All changes here have fresh goal and base IDs.
interval() {
    statement "$1" '(1 : Int) < (2 : Int)'
    slot "$a" "$one" bounds "${2:-[[1]]}" > "$d/slots"
    slot "$b" "$two" bounds '[[1]]' >> "$d/slots"
}
interval 'MakotoPkg.m_demo.sf_value = MakotoPkg.m_demo.sf_value'
test_archive v3-refuses-closed-bounds 1
mode="archive-replay-v4"
test_archive closed-equality 0
grep -q '^makoto-archive-replay/4 total 2 replayed 2 direct 0 bounds 2 congruence 0 integer 0 projected 0 normalized 0 omitted 0$' "$d/out"
for malformed in '[[0]]' '[[]]' '[[01]]' '[[1,0]]' '[[1],[1]]';do
    interval 'MakotoPkg.m_demo.sf_value = MakotoPkg.m_demo.sf_value' "$malformed"
    test_archive malformed-bounds 1
done
interval 'MakotoPkg.m_demo.sf_x = MakotoPkg.m_demo.sf_y'
test_archive distinct-values 1
interval '(MakotoPkg.m_demo.sf_x MakotoPkg.m_demo.T_Kind.v_A) = (MakotoPkg.m_demo.sf_x MakotoPkg.m_demo.T_Kind.v_A)'
test_archive identical-constructor 0
interval '(MakotoPkg.m_demo.sf_x MakotoPkg.m_demo.T_Kind.v_A) = (MakotoPkg.m_demo.sf_x MakotoPkg.m_demo.T_Kind.v_B)'
test_archive distinct-constructors 1
interval '∀ (x0_a : Int),\n  (h1 : (MakotoPkg.m_demo.sf_x x0_a) ≤ (7 : Int)) →\n  (MakotoPkg.m_demo.sf_x x0_a) < (8 : Int)'
test_archive abstract-bound 0
interval '∀ (x0_a : Int),\n  (h1 : (MakotoPkg.m_demo.sf_x x0_a) ≤ (7 : Int)) →\n  (MakotoPkg.m_demo.sf_y x0_a) < (8 : Int)'
test_archive abstract-distinct 1
interval '∀ (x0_a : Int),\n  (h1 : (MakotoPkg.m_demo.sf_x x0_a) ≤ (7 : Int)) →\n  (MakotoPkg.m_demo.sf_x x0_a) < (7 : Int)'
test_archive abstract-off-by-one 1
# Scalar projection interns exact names directly. An x9_b prefix is
# ordinary source text here and must never alias a pattern binding.
interval '∀ (b4_j : Int) (x9_buffer : Int),\n  (h1 : b4_j ≤ (7 : Int)) →\n  b4_j < (8 : Int)'
test_archive independent-names 0
interval '∀ (b4_j : Int) (x9_b4_j : Int),\n  (h1 : b4_j ≤ (7 : Int)) →\n  x9_b4_j < (8 : Int)'
test_archive no-alpha-alias 1
interval '∀ (b4_j : Int) (b4_j : Int),\n  (h1 : b4_j ≤ (7 : Int)) →\n  b4_j < (8 : Int)'
test_archive duplicate-scalar 1
interval '∀ (b4_j : Int),\n  (h2 : b4_j ≤ (7 : Int)) →\n  b4_j < (8 : Int)'
test_archive skipped-scalar 1
# A complete positive invariant for one list cannot be transferred to a
# different list or taken from a disjunction.
lists='∀ (x0_x : List Int) (x0_y : List Int) (x0_i : Int) (r0 : Option Int),\n  (h1 : (Option.isSome r0) = true) →\n  '
byte='∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_x)) → (((0 : Int) ≤ (Makoto.Seq.get x0_x w0)) ∧ ((Makoto.Seq.get x0_x w0) ≤ (255 : Int))))'
interval "${lists}(h2 : $byte) →\\n  ((Makoto.Seq.get x0_x x0_i) * (2 : Int)) ≤ (510 : Int)"
test_archive byte-range 0
interval "${lists}(h2 : $byte) →\\n  ((Makoto.Seq.get x0_x x0_i) * (2 : Int)) ≤ (509 : Int)"
test_archive byte-boundary 1
interval "${lists}(h2 : $byte) →\\n  (Makoto.Seq.get x0_y x0_i) ≤ (255 : Int)"
test_archive different-list 1
interval "${lists}(h2 : ($byte) ∨ (True)) →\\n  (Makoto.Seq.get x0_x x0_i) ≤ (255 : Int)"
test_archive disjunction 1
# A contradiction needs both positive premises on the same scalar and
# the same index. Recomputing the pins tests the strict inequality itself.
zero='∀ (x0_n : Int) (x0_m : Int) (b0_i : Int) (b1_j : Int),\n  (h1 : x0_n = (0 : Int)) →\n  '
interval "${zero}(h2 : ((0 : Int) ≤ b0_i) ∧ (b0_i < x0_n)) →\\n  (1 : Int) < (0 : Int)"
test_archive empty-index 0
interval "${zero}(h2 : ((0 : Int) ≤ b0_i) ∧ (b0_i ≤ x0_n)) →\\n  (1 : Int) < (0 : Int)"
test_archive inclusive-index 1
interval "${zero}(h2 : ((0 : Int) ≤ b0_i) ∧ (b1_j < x0_n)) →\\n  (1 : Int) < (0 : Int)"
test_archive mixed-index 1
interval "${zero}(h2 : ((0 : Int) ≤ b0_i) ∧ (b0_i < x0_m)) →\\n  (1 : Int) < (0 : Int)"
test_archive mixed-upper 1
interval "${zero}(h2 : ((0 : Int) ≤ b0_i) → (b0_i < x0_n)) →\\n  (1 : Int) < (0 : Int)"
test_archive guarded-index 1
interval "${zero}(h2 : ((0 : Int) ≤ b0_i) ∧ (b0_i < x0_n)) →\\n  missing"
test_archive empty-unknown-claim 1
# Both branches of a conditional must satisfy the interval.
conditional='(if x0_n = (0 : Int) then (0 : Int) else (Makoto.bor (8 : Nat) false x0_n (3 : Int)))'
interval "∀ (x0_n : Int),\\n  ((0 : Int) ≤ $conditional) ∧ ($conditional ≤ (255 : Int))"
test_archive unsigned-result 0
interval "∀ (x0_n : Int),\\n  ((0 : Int) ≤ $conditional) ∧ ($conditional ≤ (254 : Int))"
test_archive unsigned-limit 1
choice='∀ (x0_k : MakotoPkg.m_demo.T_Kind) (x0_i : Int),\n  (h1 : x0_i = (1 : Int)) →\n  '
branch='(if x0_k = MakotoPkg.m_demo.T_Kind.v_A then (8 : Int) else (2 : Int))'
interval "${choice}(x0_i + $branch) ≤ (9 : Int)"
test_archive alternatives 0
interval "${choice}(x0_i + $branch) ≤ (8 : Int)"
test_archive first-alternative-false 1
interval "${choice}(3 : Int) < (x0_i + $branch)"
test_archive second-alternative-false 1
interval "${choice}(h2 : $branch ≤ (2 : Int)) →\\n  (if x0_k = MakotoPkg.m_demo.T_Kind.v_B then (8 : Int) else (2 : Int)) ≤ (2 : Int)"
test_archive different-choice 1
echo 'Bounds projection, list, empty interval, split and singleton controls passed.'
# Keep the two relation selectors independent. Every mutation gets a
# new archive pin, statement ID, witness envelope and base digest.
relation() {
    statement "$1" '(1 : Int) < (2 : Int)'
    slot "$a" "$one" "${2:-congruence}" "${3:-[[1]]}" > "$d/slots"
    slot "$b" "$two" bounds '[[1]]' >> "$d/slots"
}
alias='∀ (x0_n : Int) (t0_0 : Int),\n  (h1 : t0_0 = x0_n) →\n  (h2 : MakotoPkg.m_demo.sf_p x0_n) →\n  MakotoPkg.m_demo.sf_p t0_0'
relation "$alias"
test_archive v4-refuses-alias 1
mode="archive-replay-v5"
test_archive exact-alias 0
grep -q '^makoto-archive-replay/5 total 2 replayed 2 direct 0 bounds 1 congruence 1 integer 0 projected 0 normalized 0 omitted 0$' "$d/out"
for selector in congruence integer_relations;do
    for malformed in '[[0]]' '[[]]' '[[01]]' '[[1,0]]' '[[1],[1]]';do
        relation "$alias" "$selector" "$malformed"
        test_archive changed-relation-envelope 1
    done
    relation '∀ (x0_n : Int) (t0_0 : Int),\n  (h1 : t0_0 = x0_n) →\n  (h2 : MakotoPkg.m_demo.sf_p x0_n) →\n  MakotoPkg.m_demo.sf_q t0_0' "$selector"
    test_archive distinct-predicate 1
    relation '∀ (x0_n : Int) (t0_0 : Int),\n  (h1 : (True) ∨ (t0_0 = x0_n)) →\n  (h2 : MakotoPkg.m_demo.sf_p x0_n) →\n  MakotoPkg.m_demo.sf_p t0_0' "$selector"
    test_archive no-disjunctive-alias 1
    relation '∀ (x0_n : Int) (t0_0 : Int),\n  (h1 : (False) → (t0_0 = x0_n)) →\n  (h2 : MakotoPkg.m_demo.sf_p x0_n) →\n  MakotoPkg.m_demo.sf_p t0_0' "$selector"
    test_archive no-guarded-alias 1
    relation '∀ (x0_n : Int) (t0_0 : Int),\n  (h1 : t0_0 = x0_n) →\n  (h2 : ∀ b0_i : Int, MakotoPkg.m_demo.sf_equal x0_n b0_i) →\n  ∀ b1_j : Int, MakotoPkg.m_demo.sf_equal b1_j t0_0' "$selector"
    test_archive bound-and-free 1
    relation '∀ (x0_n : Int) (b0_i : Int),\n  (h1 : x0_n = b0_i) →\n  (h2 : ∀ b0_i : Int, MakotoPkg.m_demo.sf_equal x0_n b0_i) →\n  ∀ b0_i : Int, MakotoPkg.m_demo.sf_equal b0_i b0_i' "$selector"
    test_archive capture-in-alias 1
    relation '∀ (x0_n : Int) (t0_0 : Int),\n  (h1 : t0_0 = x0_n) →\n  (h3 : MakotoPkg.m_demo.sf_p x0_n) →\n  MakotoPkg.m_demo.sf_p t0_0' "$selector"
    test_archive invalid-ordinal 1
done
predicate='∀ (x0_n : Int),\n  (h1 : ∀ b0_i : Int, MakotoPkg.m_demo.sf_equal x0_n b0_i) →\n  '
relation "${predicate}∀ b1_j : Int, MakotoPkg.m_demo.sf_equal x0_n b1_j"
test_archive alpha-universal 0
relation "${predicate}∀ b1_j : Int, MakotoPkg.m_demo.sf_equal b1_j x0_n"
test_archive alpha-order 1
relation '∀ (t0_0 : MakotoPkg.m_demo.T_Pair),\n  (h1 : t0_0 = ({ f_a := (2 : Int), f_b := (5 : Int) } : MakotoPkg.m_demo.T_Pair)) →\n  t0_0.f_a = (2 : Int)'
test_archive literal-projection 0
relation '∀ (t0_0 : MakotoPkg.m_demo.T_Pair),\n  (h1 : t0_0 = ({ f_a := (2 : Int), f_b := (5 : Int) } : MakotoPkg.m_demo.T_Pair)) →\n  t0_0.f_b = (2 : Int)'
test_archive different-field 1
record='∀ (x0_old : MakotoPkg.m_demo.T_Pair) (x1_new : MakotoPkg.m_demo.T_Pair),\n  (h1 : x1_new = ({ x0_old with f_a := (7 : Int) })) →\n  '
relation "${record}x1_new.f_a = (7 : Int)"
test_archive updated-field 0
relation "${record}x1_new.f_b = (7 : Int)"
test_archive untouched-field 1
# Both implications are required for a choice, and no result may be
# inferred on the other branch.
choice='∀ (x0_b : Bool) (x0_x : Int),\n  (h1 : (x0_b = true) → (x0_x = (7 : Int))) →\n  (h2 : (x0_b = false) → (x0_x = (2 : Int))) →\n  '
relation "${choice}x0_x = (if x0_b = true then (7 : Int) else (2 : Int))"
test_archive guarded-if 0
relation "${choice}x0_x = (if x0_b = true then (7 : Int) else (3 : Int))"
test_archive guarded-else 1
relation "${choice}x0_x = (if x0_b = true then (6 : Int) else (2 : Int))"
test_archive guarded-then 1
option='∀ (t0_0 : Option Int) (t1_0 : Option Int),\n  (h1 : t0_0 = (none : Option Int)) →\n  '
relation "${option}match t0_0 with | some b0_i => False | none => True" integer_relations
test_archive literal-none 0
relation "${option}match t1_0 with | some b0_i => False | none => True" integer_relations
test_archive different-discriminant 1
relation "${option}match t0_0 with | some b0_i => True | none => False" integer_relations
test_archive false-none 1
# The logical projection supplies no word or list interval facts.
relation '∀ (x0_i : Int),\n  (Makoto.band (8 : Nat) false x0_i (7 : Int)) ≤ (7 : Int)' integer_relations
test_archive no-word-bounds 1
relation '∀ (x0_s : List Int),\n  (Makoto.Seq.len (Makoto.Seq.update x0_s (0 : Int) (7 : Int))) = (Makoto.Seq.len x0_s)'
test_archive no-list-rewrite 1
order='∀ (x0_a : Int) (x0_b : Int) (x0_c : Int),\n  (h1 : (MakotoPkg.m_demo.sf_id x0_a) ≤ x0_b) →\n  (h2 : x0_b < x0_c) →\n  (MakotoPkg.m_demo.sf_id x0_a) < x0_c'
relation "$order" integer_relations
test_archive integer-order 0
relation "$order" congruence
test_archive congruence-does-not-order 1
echo 'Relation selector, alias, scope, conditional and record controls passed.'
guards='∀ (x0_c : Bool) (x0_d : Bool) (x0_r : MakotoPkg.m_demo.T_Pair) (x1_r : MakotoPkg.m_demo.T_Pair) (x2_r : MakotoPkg.m_demo.T_Pair),\n  (h1 : (x0_c = true) → (x1_r = ({ x0_r with f_a := (7 : Int) }))) →\n  '
relation "${guards}(h2 : (x0_c = true) → (x2_r = x1_r)) →\\n  (x0_c = true) → (x2_r.f_a = (7 : Int))"
test_archive propagated-field 0
relation "${guards}(h2 : (x0_d = true) → (x2_r = x1_r)) →\\n  (x0_c = true) → (x2_r.f_a = (7 : Int))"
test_archive different-guards 1
relation "${guards}(h2 : (x0_c = true) → (x2_r = x1_r)) →\\n  x2_r.f_a = (7 : Int)"
test_archive dropped-guard 1
relation "${guards}(h2 : (x0_c = true) → (x2_r = x1_r)) →\\n  (x0_c = true) → (x2_r.f_b = (7 : Int))"
test_archive wrong-propagated-field 1
# Nested Euclidean quotients require two independent strict-positive
# divisors, the same numerator and their exact product.
quotient='∀ (x0_x : Int) (x0_y : Int) (x0_a : Int) (x0_b : Int) (x0_c : Int),\n  '
nested='((x0_x / x0_a) / x0_b) = (x0_x / x0_c)'
positive='(h1 : x0_a > (0 : Int)) →\n  (h2 : x0_b > (0 : Int)) →\n  '
product='(h3 : x0_c = (x0_a * x0_b)) →\n  '
relation "$quotient$positive$product$nested" integer_relations
test_archive nested-quotient 0
relation "$quotient$positive$product$nested" congruence
test_archive no-quotient-in-congruence 1
relation "$quotient$positive${product}((x0_x / x0_a) / x0_b) = (x0_y / x0_c)" integer_relations
test_archive changed-dividend 1
relation "$quotient${positive}(h3 : x0_c = (x0_a + x0_b)) →\\n  $nested" integer_relations
test_archive changed-divisor 1
relation "${quotient}(h1 : x0_a ≥ (0 : Int)) →\\n  (h2 : x0_b > (0 : Int)) →\\n  $product$nested" integer_relations
test_archive first-divisor-may-be-zero 1
relation "${quotient}(h1 : x0_a > (0 : Int)) →\\n  (h2 : x0_b ≥ (0 : Int)) →\\n  $product$nested" integer_relations
test_archive second-divisor-may-be-zero 1
echo 'Guarded field projection and integer quotient controls passed.'
# Integer relations on the original proposition. Equal indices force
# equal reads of the same list, without an index-domain assumption.
readers='∀ (x0_s : List Int) (x0_t : List Int) (x0_i : Int) (x0_j : Int),\n  '
same='(h1 : x0_i ≤ x0_j) →\n  (h2 : x0_j ≤ x0_i) →\n  '
claim='(Makoto.Seq.get x0_s x0_i) = (Makoto.Seq.get x0_s x0_j)'
relation "$readers$same$claim" integer_relations
mode="archive-replay-v6"
test_archive integer-read 0
grep -q '^makoto-archive-replay/6 total 2 replayed 2 direct 0 bounds 1 congruence 0 integer 1 projected 0 normalized 0 omitted 0$' "$d/out"
relation "$readers$same$claim" integer_relations '[[0]]'
test_archive integer-read-zero 1
relation "$readers$same$claim" congruence
test_archive read-needs-order 1
relation "$readers${same}(Makoto.Seq.get x0_s x0_i) = (Makoto.Seq.get x0_t x0_j)" integer_relations
test_archive read-different-lists 1
relation "${readers}(h1 : x0_i ≤ x0_j) →\\n  $claim" integer_relations
test_archive read-missing-bound 1
relation "${readers}(h1 : x0_j = (x0_i + (1 : Int))) →\\n  (Makoto.Seq.get x0_s (x0_i + (1 : Int))) = (Makoto.Seq.get x0_s x0_j)" integer_relations
test_archive read-shift 0
relation "${readers}(h1 : x0_j = (x0_i + (1 : Int))) →\\n  (Makoto.Seq.get x0_s (x0_i + (2 : Int))) = (Makoto.Seq.get x0_s x0_j)" integer_relations
test_archive read-shift-mismatch 1
guard='∀ (x0_s : List Int) (x0_i : Int) (x0_b : Bool),\n  (h1 : (x0_b = true) → (x0_i = (Makoto.Seq.len x0_s))) →\n  '
relation "${guard}(h2 : (x0_b = true) → (MakotoPkg.m_demo.sf_p x0_i)) →\\n  (x0_b = true) → (MakotoPkg.m_demo.sf_p (Makoto.Seq.len x0_s))" integer_relations
test_archive conditional-length 0
relation "${guard}(h2 : (x0_b = false) → (MakotoPkg.m_demo.sf_p x0_i)) →\\n  (x0_b = false) → (MakotoPkg.m_demo.sf_p (Makoto.Seq.len x0_s))" integer_relations
test_archive mismatched-length-guard 1
relation "${guard}(h2 : (x0_b = true) → (MakotoPkg.m_demo.sf_p x0_i)) →\\n  MakotoPkg.m_demo.sf_p (Makoto.Seq.len x0_s)" integer_relations
test_archive unconditional-length 1
present='∀ (t0_0 : Option Int) (t1_0 : Option Int) (x0_x : Int),\n  (h1 : t0_0 = (some x0_x)) →\n  '
relation "${present}match t0_0 with | some b0_i => (b0_i = x0_x) | none => False" integer_relations
test_archive some-discriminant 0
relation "${present}match t1_0 with | some b0_i => (b0_i = x0_x) | none => False" integer_relations
test_archive some-mismatch 1
relation "${present}match t0_0 with | some b0_i => (b0_i ≠ x0_x) | none => True" integer_relations
test_archive some-false 1
relation "${present}match t0_0 with | some b0_i => (∀ b0_i : Int, b0_i = x0_x) | none => True" integer_relations
test_archive shadowed-payload 1
swap='∀ (x0_x : Int) (x0_y : Int),\n  (if (decide (x0_x ≠ x0_y)) = true then (1 : Int) else (2 : Int)) = '
relation "${swap}(if x0_x = x0_y then (2 : Int) else (1 : Int))" integer_relations
test_archive complemented-guard 0
relation "${swap}(if x0_x = x0_y then (1 : Int) else (2 : Int))" integer_relations
test_archive unexchanged-arms 1
guarded='∀ (t0_0 : Option Int),\n  (h1 : match t0_0 with | some b0_i => (b0_i = (0 : Int)) | none => True) →\n  match t0_0 with | some b0_i => '
relation "${guarded}(((true = true) → (b0_i = (0 : Int))) ∧ ((¬(true = true)) → False)) | none => True" integer_relations
test_archive literal-implications 0
relation "${guarded}(((true = true) → (b0_i = (1 : Int))) ∧ ((¬(true = true)) → True)) | none => True" integer_relations
test_archive literal-changed-branch 1
relation "${guarded}(((true = true) → (b0_i = (0 : Int))) ∧ ((true = true) → False)) | none => True" integer_relations
test_archive literal-changed-guard 1
echo 'Read congruence, guarded length, Some and literal branch controls passed.'
# Only whole closed propositions may reach these two singleton rules.
# Recompute the complete archive and base, including changed definitions.
definitions='namespace MakotoPkg

def m_sample.sf_count (x0_ok : Bool) (x0_a : Int) (x0_b : Int) : Prop :=
  ((x0_ok = true) → (x0_a < x0_b)) ∧ ((x0_ok = false) → (x0_a = x0_b))

def m_sample.sf_adjust (x1_arg : Int) (x1_mod : Int) : Int :=
  if x1_arg < (128 : Int) then x1_arg else (x1_arg - x1_mod)

def m_sample.sf_counter (x0_n : Int) : Int :=
  if g0 : x0_n ≥ (0 : Int) then (if c1 : x0_n = (0 : Int) then (0 : Int) else (MakotoPkg.m_sample.sf_counter (x0_n - (1 : Int)))) else (0 : Int)
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_sample.sf_flag (x0_n : Int) : Prop :=
  (MakotoPkg.m_sample.sf_counter x0_n) = (0 : Int)

end MakotoPkg
'
defs=$(printf '%s' "$definitions" | tagged definitions)
predicate='MakotoPkg.m_sample.sf_count true (1 : Int) (7 : Int)'
adjustment='(MakotoPkg.m_sample.sf_adjust (255 : Int) (256 : Int)) = (-1 : Int)'
statement "$predicate" "$adjustment"
slot "$a" "$one" contextual '[[1]]' > "$d/slots"
slot "$b" "$two" computed '[[1]]' >> "$d/slots"
test_archive v6-refuses-closed 1
mode="archive-replay-v7"
test_archive closed-evaluation 0
grep -q '^makoto-archive-replay/7 total 2 replayed 2 direct 0 bounds 0 congruence 0 integer 0 projected 0 normalized 0 contextual 1 computed 1 omitted 0$' "$d/out"
relation "$adjustment" contextual
test_archive no-computed-fallback 1
relation 'MakotoPkg.m_sample.sf_count false (1 : Int) (7 : Int)' contextual
test_archive contextual-guard 1
relation '(MakotoPkg.m_sample.sf_adjust (255 : Int) (256 : Int)) = (0 : Int)' computed
test_archive computed-result 1
for selector in contextual computed;do
    for malformed in '[[0]]' '[[]]' '[[01]]' '[[1,0]]' '[[1],[1]]';do
        relation "$predicate" "$selector" "$malformed"
        test_archive closed-width 1
    done
    relation '¬(MakotoPkg.m_sample.sf_unknown (1 : Int))' "$selector"
    test_archive closed-unknown 1
    relation '∀ (x0_n : Int),\n  (h1 : x0_n = (1 : Int)) →\n  (1 : Int) = (1 : Int)' "$selector"
    test_archive closed-outer-context 1
    relation '(Makoto.Seq.get ([(1 : Int), (4 : Int)] : List Int) (1 : Int)) = (4 : Int)' "$selector"
    test_archive closed-read 0
    relation '(Makoto.Seq.get ([(1 : Int), (4 : Int)] : List Int) (0 : Int)) = (4 : Int)' "$selector"
    test_archive closed-index 1
done
relation 'True ∨ (MakotoPkg.m_sample.sf_flag (1 : Int))' contextual
test_archive closed-indirect-recursion 1
relation 'True ∨ ((MakotoPkg.m_sample.sf_counter (1 : Int)) = (1 : Int))' contextual
test_archive closed-direct-recursion 1
relation 'True ∨ (MakotoPkg.m_sample.sf_count false (2 : Int) (1 : Int))' contextual
test_archive closed-short-circuit 0
definitions=$(printf '%s' "$definitions" | sed 's/x0_a < x0_b/x0_b < x0_a/g;s/(128 : Int)/(512 : Int)/g')
defs=$(printf '%s' "$definitions" | tagged definitions)
relation "$predicate" contextual
test_archive contextual-declaration 1
relation "$adjustment" computed
test_archive computed-declaration 1
echo 'Closed declaration evaluation and singleton refusal controls passed.'

# Require a checked result for the same scrutinee, including a proof
# that the opposite arm is impossible. Keep the whole conclusion.
options='∀ (x0_src : List Int) (cr1 : Option Int) (cr2 : Option Int) (x0_result : Option Int),\n  '
data='x0_src = ([(7 : Int), (9 : Int)] : List Int)'
value='b0_n = (Makoto.Seq.len x0_src)'
failure='(Makoto.Seq.len x0_src) < (2 : Int)'
alias_result='x0_result = cr1'
success='x0_result = (some (2 : Int))'
empty='x0_result = (none : Option Int)'
encoded() {
    relation "${options}(h1 : $data) →\\n  (h2 : match cr1 with | some b0_n => ($1) | none => ($2)) →\\n  (h3 : $alias_result) →\\n  $3" concrete_encodings "${4:-[[1]]}"
}
encoded "$value" "$failure" "$success"
test_archive v7-refuses-encoding 1
mode="archive-replay-v8"
test_archive encoding-success 0
grep -q '^makoto-archive-replay/8 total 2 replayed 2 direct 0 bounds 1 congruence 0 integer 0 projected 0 normalized 0 contextual 0 computed 0 encodings 1 omitted 0$' "$d/out"
for malformed in '[[0]]' '[[]]' '[[01]]' '[[1,0]]' '[[1],[1]]';do
    encoded "$value" "$failure" "$success" "$malformed"
    test_archive encoding-width 1
done
encoded "$value" "$failure" "$empty"
test_archive encoding-wrong-constructor 1
encoded "$value" "$failure" 'x0_result = (some (3 : Int))'
test_archive encoding-wrong-integer 1
encoded "$value" "$failure" "($success) ∧ ($empty)"
test_archive encoding-false-conjunct 1
encoded "False → ($value)" "$failure" "$success"
test_archive encoding-conditional-result 1
encoded "$value" "False → ($failure)" "$success"
test_archive encoding-conditional-refusal 1
encoded "$value" 'True' "$success"
test_archive encoding-missing-exclusion 1
encoded "$value" "$failure" "($success) ∧ (cr1 = (some (2 : Int)))"
test_archive encoding-paired 0
encoded "$failure" 'True' "$empty"
test_archive encoding-none 0
encoded 'True' 'True' "$empty"
test_archive encoding-no-contradiction 1
alias_result='(x0_result = cr1) ∨ True'
encoded "$value" "$failure" "$success"
test_archive encoding-hidden-alias 1
alias_result='x0_result = cr2'
encoded "$value" "$failure" "$success"
test_archive encoding-different-alias 1
alias_result='x0_result = cr1'
data='x0_src = ([(7 : Int)] : List Int)'
encoded "$value" "$failure" "$success"
test_archive encoding-different-input 1
relation '(1 : Int) = (1 : Int)' concrete_encodings
test_archive encoding-no-premises 1
for name in b0_n w1 z0_local;do
    relation "∀ ($name : Int) (x0_src : List Int) (cr1 : Option Int),\\n  (h1 : $name = (7 : Int)) →\\n  (h2 : x0_src = ([(8 : Int)] : List Int)) →\\n  (h3 : match cr1 with | some $name => ($name = $name) | none => False) →\\n  cr1 = (some (7 : Int))" concrete_encodings
    test_archive encoding-shadow 1
done
definitions='namespace MakotoPkg

def m_sample.sf_observed (x0_cells : List Int) : Prop :=
  (Makoto.Seq.get x0_cells (1 : Int)) = (3 : Int)

end MakotoPkg
'
defs=$(printf '%s' "$definitions" | tagged definitions)
stored_claim() {
    relation "∀ (x0_cells : List Int) (x1_cells : List Int) (x2_cells : List Int) (t0_0 : Int) (t1_0 : Int) (cr0 : Option Int) (t2_0 : Option Int),\\n  (h1 : x0_cells = ([(4 : Int), (5 : Int), (6 : Int)] : List Int)) →\\n  (h2 : t0_0 = (1 : Int)) →\\n  (h3 : $1) →\\n  (h4 : x1_cells = (Makoto.Seq.update x0_cells t0_0 (8 : Int))) →\\n  (h5 : t1_0 = ($2 : Int)) →\\n  (h6 : t1_0 < (Makoto.Seq.len x1_cells)) →\\n  (h7 : x2_cells = (Makoto.Seq.update x1_cells t1_0 (3 : Int))) →\\n  (h8 : match cr0 with | some b0_x => (MakotoPkg.m_sample.sf_observed x2_cells) | none => True) →\\n  (h9 : t2_0 = cr0) →\\n  t2_0 = (none : Option Int)" concrete_encodings
}
bound='t0_0 < (Makoto.Seq.len x0_cells)'
stored_claim "$bound" 2
test_archive encoding-stored 0
stored_claim "$bound" 1
test_archive encoding-overwritten 1
stored_claim 'True' 2
test_archive encoding-unbounded 1
echo 'Concrete option contracts and singleton refusal controls passed.'

# Check the original result, the recursive guard, and exact declaration.
definitions='namespace MakotoPkg

inductive m_sample.T_Mode where
  | v_Low | v_High
deriving DecidableEq

structure m_sample.T_Set where
  f_words : List Int
  f_at : Int
  f_mode : MakotoPkg.m_sample.T_Mode
deriving DecidableEq

def m_sample.sf_initial : MakotoPkg.m_sample.T_Set :=
  ({ f_words := ([(256 : Int), (300 : Int)] : List Int), f_at := (1 : Int), f_mode := MakotoPkg.m_sample.T_Mode.v_High } : MakotoPkg.m_sample.T_Set)

def m_sample.sf_second : MakotoPkg.m_sample.T_Set :=
  ({ f_words := ([(256 : Int), (301 : Int)] : List Int), f_at := (1 : Int), f_mode := MakotoPkg.m_sample.T_Mode.v_High } : MakotoPkg.m_sample.T_Set)

def m_sample.sf_choose (x0_tag : MakotoPkg.m_sample.T_Mode) (x0_i : Int) : Int :=
  if x0_tag = MakotoPkg.m_sample.T_Mode.v_High then (Makoto.band (64 : Nat) false x0_i (7 : Int)) else (0 : Int)

def m_sample.sf_factor (x0_base : Int) (x0_count : Int) : Int :=
  if g0 : (x0_base > (0 : Int)) ∧ (x0_count ≥ (0 : Int)) then (if c1 : x0_count = (0 : Int) then (1 : Int) else (x0_base * (MakotoPkg.m_sample.sf_factor x0_base (x0_count - (1 : Int))))) else (0 : Int)
termination_by (x0_count + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_sample.sf_steps (x0_src : List Int) (x0_n : Int) : List Int :=
  @dite (List Int) (((Makoto.Seq.len x0_src) = (2 : Int)) ∧ ((0 : Int) ≤ x0_n)) (Classical.propDecidable _) (fun g0 => if c1 : x0_n = (0 : Int) then x0_src else (MakotoPkg.m_sample.sf_steps x0_src (x0_n - (1 : Int)))) (fun g0 => ([] : List Int))
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

end MakotoPkg
'
defs=$(printf '%s' "$definitions" | tagged definitions)
entry='∀ (x0_values : List Int) (x0_first : Int) (x0_second : Int) (x0_i : Int),\n  (h1 : (Makoto.Seq.len x0_values) = (2 : Int)) →\n  (h2 : x0_i = (0 : Int)) →\n  (h3 : x0_first = (Makoto.Seq.get x0_values x0_i)) →\n  (h4 : x0_second = (Makoto.Seq.get x0_values (1 : Int))) →\n  ([x0_first, x0_second] : List Int) = (MakotoPkg.m_sample.sf_steps x0_values x0_i)'
step='∀ (x0_scale : Int) (x0_n : Int) (x0_value : Int),\n  (h1 : x0_scale > (0 : Int)) →\n  (h2 : x0_n > (0 : Int)) →\n  (MakotoPkg.m_sample.sf_factor x0_scale x0_n) = (x0_scale * (MakotoPkg.m_sample.sf_factor x0_scale (x0_n - (1 : Int))))'
initial='∀ (x0_scale : Int) (x0_n : Int) (x0_value : Int),\n  (h1 : x0_scale > (0 : Int)) →\n  (h2 : x0_n = (0 : Int)) →\n  (MakotoPkg.m_sample.sf_factor x0_scale x0_n) = (1 : Int)'
carry='∀ (x0_q : Int) (x1_q : Int) (x0_v : Int) (x0_n : Int) (x1_n : Int),\n  (h1 : (0 : Int) ≤ x0_n) →\n  (h2 : x1_n = (x0_n + (1 : Int))) →\n  (h3 : x0_q = (x0_v / (MakotoPkg.m_sample.sf_factor (3 : Int) x0_n))) →\n  (h4 : x1_q = (x0_q / (3 : Int))) →\n  x1_q = (x0_v / (MakotoPkg.m_sample.sf_factor (3 : Int) x1_n))'
computed='(MakotoPkg.m_sample.sf_initial.f_at) = (MakotoPkg.m_sample.sf_choose MakotoPkg.m_sample.T_Mode.v_High (9 : Int))'
relation "$entry" recursive
test_archive v8-refuses-entry 1
mode="archive-replay-v9"
test_archive recursive-entry 0
grep -q '^makoto-archive-replay/9 total 2 replayed 2 direct 0 bounds 1 congruence 0 integer 0 projected 0 normalized 0 contextual 0 computed 0 encodings 0 recursive 1 functions 0 omitted 0$' "$d/out"
# A valid base equation can still have a wider native matrix. Keep
# composite counters out of singleton replay, even at a known zero.
relation "$(printf '%s' "$entry" | sed 's/sf_steps x0_values x0_i/sf_steps x0_values (x0_i - (0 : Int))/')" recursive
test_archive recursive-composite-counter 1
relation "$(printf '%s' "$initial" | sed 's/x0_scale x0_n)/x0_scale (x0_n - (0 : Int)))/')" function_bounds
test_archive power-composite-counter 1
relation "$step" function_bounds
test_archive power-step 0
relation "$initial" function_bounds
test_archive power-start 0
relation "$carry" function_bounds
test_archive power-division 0
relation "$computed" computed
test_archive closed-constant 0
relation "¬($computed)" computed
test_archive closed-opposite 1
relation "$step" recursive
test_archive wrong-recursive-selector 1
relation "$entry" function_bounds
test_archive wrong-power-selector 1
for malformed in '[[0]]' '[[]]' '[[01]]' '[[1,0]]' '[[1],[1]]';do
    relation "$entry" recursive "$malformed"
    test_archive recursive-width 1
    relation "$step" function_bounds "$malformed"
    test_archive power-width 1
done
relation "$(printf '%s' "$entry" | sed 's/, x0_second]/, x0_first]/')" recursive
test_archive recursive-duplicate-value 1
relation "$(printf '%s' "$entry" | sed 's/h4 : /h4 : False → /')" recursive
test_archive recursive-conditional-value 1
relation "$(printf '%s' "$entry" | sed 's/ = (2 : Int)/ = (3 : Int)/')" recursive
test_archive recursive-wrong-domain 1
relation "$(printf '%s' "$step" | sed 's/x0_n > (0 : Int)/x0_n ≥ (0 : Int)/')" function_bounds
test_archive power-missing-positive 1
relation "$(printf '%s' "$step" | sed 's/ - (1 : Int)/ - (2 : Int)/')" function_bounds
test_archive power-wrong-step 1
relation "$(printf '%s' "$carry" | sed 's/x0_q \/ (3/x0_q \/ (2/')" function_bounds
test_archive power-mixed-base 1
relation "$(printf '%s' "$initial" | sed 's/ = (0 : Int)/ = (1 : Int)/')" function_bounds
test_archive power-nonzero-base-case 1
saved_defs=$definitions
definitions=$(printf '%s' "$saved_defs" | sed 's/x0_base \*/x0_count */')
defs=$(printf '%s' "$definitions" | tagged definitions)
relation "$step" function_bounds
test_archive power-changed-recurrence 1
definitions=$(printf '%s' "$saved_defs" | sed 's/then x0_src else/then ([] : List Int) else/')
defs=$(printf '%s' "$definitions" | tagged definitions)
relation "$entry" recursive
test_archive recursive-changed-result 1
echo 'Recursive entry, power, quotient and constant replay controls passed.'

# A closed computation has no premises. Grounded list equivalence must
# follow from actual positive equations and a complete declaration.
definitions='namespace MakotoPkg

def m_sample.sf_fill (x0_data : List Int) (x0_n : Int) : List Int :=
  @dite (List Int) ((((Makoto.Seq.len x0_data) = (3 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (3 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int)))))) ∧ (((0 : Int) ≤ x0_n) ∧ (x0_n ≤ (3 : Int)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_n = (0 : Int) then (List.replicate (3 : Nat) (0 : Int)) else (let b0_prev : List Int := MakotoPkg.m_sample.sf_fill x0_data (x0_n - (1 : Int)); let b1_i : Int := x0_n - (1 : Int); Makoto.Seq.update b0_prev b1_i (Makoto.bxor (8 : Nat) false (Makoto.Seq.get x0_data b1_i) (x0_n * (7 : Int))))) (fun g0 => ([] : List Int))
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_sample.sf_restore (x0_n : Int) : Int :=
  (x0_n + (1 : Int)) - (1 : Int)

end MakotoPkg
'
defs=$(printf '%s' "$definitions" | tagged definitions)
concrete='∀ (x0_input : List Int) (x0_values : List Int) (t0_0 : List Int) (x0_expect : List Int),\n  (h1 : x0_input = ([(1 : Int), (2 : Int), (4 : Int)] : List Int)) →\n  (h2 : t0_0 = (MakotoPkg.m_sample.sf_fill x0_input (2 : Int))) →\n  (h3 : x0_values = t0_0) →\n  (h4 : x0_expect = ([(6 : Int), (12 : Int), (0 : Int)] : List Int)) →\n  x0_values = x0_expect'
zero_case='∀ (x0_src : List Int) (x0_values : List Int) (x0_i : Int),\n  (h1 : ((Makoto.Seq.len x0_src) = (3 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (3 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_src w0)) ∧ ((Makoto.Seq.get x0_src w0) ≤ (255 : Int)))))) →\n  (h2 : x0_values = (List.replicate (3 : Nat) (0 : Int))) →\n  (h3 : x0_i = (0 : Int)) →\n  x0_values = (MakotoPkg.m_sample.sf_fill x0_src x0_i)'
evaluated='([(6 : Int), (12 : Int), (17 : Int)] : List Int) = (MakotoPkg.m_sample.sf_fill ([(1 : Int), (2 : Int), (4 : Int)] : List Int) (3 : Int))'
wide_result='(MakotoPkg.m_sample.sf_restore (18446744073709551615 : Int)) = (18446744073709551615 : Int)'
relation "$concrete" grounded
test_archive v9-refuses-grounded 1
relation "$evaluated" computed
test_archive v9-refuses-finite 1
mode="archive-replay-v10"
relation "$concrete" grounded
test_archive ground-lists 0
grep -q '^makoto-archive-replay/10 total 2 replayed 2 direct 0 bounds 1 congruence 0 integer 0 projected 0 normalized 0 contextual 0 computed 0 encodings 0 recursive 0 functions 0 grounded 1 omitted 0$' "$d/out"
relation "$zero_case" grounded
test_archive ground-entry 0
relation "$evaluated" computed
test_archive finite-call 0
relation "$wide_result" computed
test_archive finite-carry 0
relation "$concrete" computed
test_archive refuse-grounded-as-closed 1
relation "$evaluated" grounded
test_archive refuse-closed-as-grounded 1
relation "¬($evaluated)" computed
test_archive finite-opposite 1
relation "¬($wide_result)" computed
test_archive finite-wrong-carry 1
for malformed in '[[0]]' '[[]]' '[[01]]' '[[1,0]]' '[[1],[1]]'; do
    relation "$concrete" grounded "$malformed"
    test_archive grounded-width 1
    relation "$evaluated" computed "$malformed"
    test_archive computed-width 1
done
relation "$(printf '%s' "$concrete" | sed 's/(12 : Int)/(13 : Int)/')" grounded
test_archive ground-changed-value 1
relation "$(printf '%s' "$concrete" | sed 's/h2 : /h2 : False → /')" grounded
test_archive ground-conditional-value 1
relation "$(printf '%s' "$concrete" | sed 's/x0_values = t0_0/x0_values = x0_values/')" grounded
test_archive ground-circular 1
relation "$(printf '%s' "$concrete" | sed 's/(x0_values : List Int)/(x0_values : Int)/')" grounded
test_archive ground-wrong-sort 1
relation "$(printf '%s' "$concrete" | sed 's/(x0_values : List Int)/(x0_input : List Int)/')" grounded
test_archive ground-duplicate 1
relation "$(printf '%s' "$zero_case" | sed 's/x0_i = (0 : Int)/x0_i = (1 : Int)/')" grounded
test_archive ground-nonzero 1
relation "$(printf '%s' "$zero_case" | sed 's/(3 : Nat)/(2 : Nat)/')" grounded
test_archive ground-wrong-length 1
relation "$(printf '%s' "$zero_case" | sed 's/h3 : /h3 : False → /')" grounded
test_archive ground-conditional-zero 1
saved_defs=$definitions
definitions=$(printf '%s\n' "$saved_defs" | sed 's/(7 : Int)/(8 : Int)/')
defs=$(printf '%s' "$definitions" | tagged definitions)
relation "$evaluated" computed
test_archive finite-changed-body 1
relation "$concrete" grounded
test_archive ground-changed-body 1
definitions=$(printf '%s\n' "$saved_defs" | sed 's/(255 : Int)/(3 : Int)/')
defs=$(printf '%s' "$definitions" | tagged definitions)
relation "$concrete" grounded
test_archive ground-outside-domain 1
relation "$evaluated" computed
test_archive finite-outside-domain 1
echo 'Finite evaluation and grounded witness controls passed.'

# A recursive application is one opaque list for all occurrences.
# The branch coefficients below are for the two bounds, in order.
definitions='namespace MakotoPkg

def m_sample.sf_copy (x0_data : List Int) (x0_n : Int) : List Int :=
  @dite (List Int) (((Makoto.Seq.len x0_data) = (64 : Int)) ∧ ((0 : Int) ≤ x0_n)) (Classical.propDecidable _) (fun g0 => if c1 : x0_n = (0 : Int) then x0_data else (MakotoPkg.m_sample.sf_copy x0_data (x0_n - (1 : Int)))) (fun g0 => ([] : List Int))
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

end MakotoPkg
'
defs=$(printf '%s' "$definitions" | tagged definitions)
copy_call='(MakotoPkg.m_sample.sf_copy x0_data (x0_n - (1 : Int)))'
copy_input='∀ (x0_data : List Int) (x0_n : Int),\n  (h1 : ((Makoto.Seq.len x0_data) = (64 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (64 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int)))))) →\n  (h2 : ((0 : Int) ≤ x0_n) ∧ (x0_n ≤ (16 : Int))) →\n  (h3 : ¬(x0_n = (0 : Int))) →\n  '
copy_domain="(h4 : ((Makoto.Seq.len $copy_call) = (64 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (64 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get $copy_call w0)) ∧ ((Makoto.Seq.get $copy_call w0) ≤ (255 : Int)))))) →\n  "
copy_index='((4 : Int) * (x0_n - (1 : Int)))'
copy_goal="((0 : Int) ≤ $copy_index) ∧ ($copy_index < (Makoto.Seq.len x0_data))"
copy_text=$copy_input$copy_domain$copy_goal
lower='[0,0,0,0,0,0,1,0,0,1]'
upper='[0,0,0,1,0,4,0,0,0,0,1]'
both="[$lower,$upper]"
relation "$copy_text" contextual "$both"
test_archive v10-refuses-list-context 1
mode="archive-replay-v11"
test_archive list-context 0
grep -q '^makoto-archive-replay/11 total 2 replayed 2 direct 0 bounds 1 congruence 0 integer 0 projected 0 normalized 0 contextual 0 computed 0 encodings 0 recursive 0 functions 0 grounded 0 list_context 1 omitted 0$' "$d/out"
for changed in '[[1]]' "[$lower]" "[$upper,$lower]" "[$lower,$upper,$upper]" \
    "[$lower,[0,0,0,1,0,3,0,0,0,0,1]]" "[$lower,[0,0,0,1,0,4,0,0,0,0,0,1]]"; do
    relation "$copy_text" contextual "$changed"
    test_archive list-weight-refusal 1
done
relation "$copy_text" computed "$both"
test_archive list-wrong-selector 1
relation "$(printf '%s' "$copy_text" | sed 's/x0_n ≤ (16/x0_n ≤ (17/')" contextual "$both"
test_archive list-false-upper 1
relation "$(printf '%s' "$copy_text" | sed 's/¬(x0_n = (0/¬(x0_n = (1/')" contextual "$both"
test_archive list-false-lower 1
relation "$(printf '%s' "$copy_text" | sed 's/x0_n/x9_result/g')" contextual "$both"
test_archive list-capture 1
relation "$(printf '%s' "$copy_text" | sed 's/h4 : /h4 : False → /')" contextual "$both"
test_archive list-conditional-length 1
relation "$(printf '%s' "$copy_text" | sed 's/sf_copy x0_data (x0_n - (1/sf_copy x0_data (x0_n - (2/')" contextual "$both"
test_archive list-inconsistent-index 1
relation "$(printf '%s' "$copy_text" | sed 's/ w0) ≤ (255/ x0_n) ≤ (255/')" contextual "$both"
test_archive list-range-binder 1
saved_defs=$definitions
definitions=$(printf '%s\n' "$saved_defs" | sed 's/x0_n - (1/x0_n - (2/')
defs=$(printf '%s' "$definitions" | tagged definitions)
relation "$copy_text" contextual "$both"
test_archive list-mismatched-step 1
definitions=$(printf '%s\n' "$saved_defs" | sed 's/) : List Int :=/) : Int :=/')
defs=$(printf '%s' "$definitions" | tagged definitions)
relation "$copy_text" contextual "$both"
test_archive list-wrong-result-type 1
definitions=$saved_defs$saved_defs
defs=$(printf '%s' "$definitions" | tagged definitions)
relation "$copy_text" contextual "$both"
test_archive list-ambiguous-declaration 1
echo 'Recursive list contextual matrices and refusal controls passed.'

# Prove every selected result, including the preserved list on failure.
definitions='namespace MakotoPkg

def m_sample.sf_ramp (x0_start : Int) (x0_out : List Int) : Prop :=
  ((0 : Int) ≤ x0_start) ∧ (∀ b0_i : Int, (((0 : Int) ≤ b0_i) ∧ (b0_i < (Makoto.Seq.len x0_out))) → ((Makoto.Seq.get x0_out b0_i) = (x0_start + b0_i)))

def m_sample.sf_count (x0_n : Int) : Int :=
  if g0 : ((0 : Int) ≤ x0_n) ∧ (x0_n ≤ (4 : Int)) then (if c1 : x0_n = (0 : Int) then (0 : Int) else ((2 : Int) + (MakotoPkg.m_sample.sf_count (x0_n - (1 : Int))))) else (0 : Int)
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_sample.sf_item (x0_arg : Option Int) : Prop :=
  match x0_arg with | some b0_item => ((Makoto.Seq.get ([(3 : Int)] : List Int) b0_item) = (0 : Int)) | none => False

end MakotoPkg
'
defs=$(printf '%s' "$definitions" | tagged definitions)
outcome='∀ (x0_orig : List Int) (x0_expected : List Int) (cr1 : Bool) (cw1_0 : List Int) (x0_ok : Bool) (x1_out : List Int),\n  (h1 : x0_expected = ([(7 : Int), (8 : Int), (9 : Int)] : List Int)) →\n  (h2 : x0_orig = (List.replicate (3 : Nat) (0 : Int))) →\n  (h3 : (Makoto.Seq.len cw1_0) = (Makoto.Seq.len x0_orig)) →\n  (h4 : (cr1 = true) ↔ ((Makoto.Seq.len cw1_0) = (3 : Int))) →\n  (h5 : (cr1 = true) → (MakotoPkg.m_sample.sf_ramp (7 : Int) cw1_0)) →\n  (h6 : (¬(cr1 = true)) → (cw1_0 = x0_orig)) →\n  (h7 : x0_ok = cr1) →\n  (h8 : x1_out = cw1_0) →\n  (x0_ok = true) ∧ (x1_out = x0_expected)'
numbers='∀ (x0_a : Int) (x0_b : Int),\n  (h1 : x0_a = (MakotoPkg.m_sample.sf_count (3 : Int))) →\n  (h2 : x0_b = (MakotoPkg.m_sample.sf_count (2 : Int))) →\n  (x0_a = (6 : Int)) ∧ (x0_b = (4 : Int))'
optional_item='MakotoPkg.m_sample.sf_item (some (1 : Int))'
relation "$outcome" grounded
test_archive v11-refuses-grounded-pair 1
mode="archive-replay-v12"
test_archive grounded-pair 0
grep -q '^makoto-archive-replay/12 total 2 replayed 2 direct 0 bounds 1 congruence 0 integer 0 projected 0 normalized 0 contextual 0 computed 0 encodings 0 recursive 0 functions 0 grounded 1 list_context 0 omitted 0$' "$d/out"
refused=$(printf '%s' "$outcome" | sed 's/cw1_0) = (3/cw1_0) = (4/;s/(x0_ok = true) ∧ (x1_out = x0_expected)/(¬(x0_ok = true)) ∧ (x1_out = x0_orig)/')
relation "$refused" grounded
test_archive grounded-refusal 0
relation "$numbers" grounded
test_archive grounded-counts 0
relation "$optional_item" computed
test_archive paired-optional-call 0
relation "¬($optional_item)" computed
test_archive paired-optional-false 1
relation "$numbers" computed
test_archive no-premises-computed 1
relation "$optional_item" grounded
test_archive no-closed-grounded 1
for malformed in '[[0]]' '[[]]' '[[01]]' '[[1,0]]' '[[1],[1]]'; do
    relation "$outcome" grounded "$malformed"
    test_archive pair-grounded-weights 1
    relation "$optional_item" computed "$malformed"
    test_archive pair-computed-weights 1
done
relation "$(printf '%s' "$outcome" | sed 's/(8 : Int)/(7 : Int)/')" grounded
test_archive pair-wrong-cell 1
relation "$(printf '%s' "$outcome" | sed 's/cw1_0) = (3/cw1_0) = (4/')" grounded
test_archive pair-wrong-flag 1
relation "$(printf '%s' "$outcome" | sed 's/ ↔ / → /')" grounded
test_archive pair-missing-equivalence 1
relation "$(printf '%s' "$refused" | sed 's/cw1_0 = x0_orig/cw1_0 = x0_expected/')" grounded
test_archive pair-wrong-refusal 1
relation "$(printf '%s' "$numbers" | sed 's/x0_b = (4/x0_b = (5/')" grounded
test_archive paired-wrong-number 1
relation "$(printf '%s' "$numbers" | sed 's/(x0_a : Int)/(x0_a : Bool)/')" grounded
test_archive paired-mistyped-number 1
relation "$(printf '%s' "$numbers" | sed 's/h1 : /h1 : False → /')" grounded
test_archive paired-guarded-number 1
saved_defs=$definitions
definitions=$(printf '%s\n' "$saved_defs" | sed 's/≤ b0_i/< b0_i/')
defs=$(printf '%s' "$definitions" | tagged definitions)
relation "$outcome" grounded
test_archive paired-incomplete-output 1
definitions=$(printf '%s\n' "$saved_defs" | sed 's/b0_item) = (0/b0_item) = (1/')
defs=$(printf '%s' "$definitions" | tagged definitions)
relation "$optional_item" computed
test_archive paired-changed-definition 1
echo 'Grounded pairs, refusal branches and closed computation controls passed.'

definitions='namespace MakotoPkg

inductive m_sample.T_Mode where
  | v_Low | v_High
deriving DecidableEq

structure m_sample.T_Set where
  f_words : List Int
  f_at : Int
  f_mode : MakotoPkg.m_sample.T_Mode
deriving DecidableEq

def m_sample.sf_initial : MakotoPkg.m_sample.T_Set :=
  ({ f_words := ([(256 : Int), (300 : Int)] : List Int), f_at := (1 : Int), f_mode := MakotoPkg.m_sample.T_Mode.v_High } : MakotoPkg.m_sample.T_Set)

def m_sample.sf_second : MakotoPkg.m_sample.T_Set :=
  ({ f_words := ([(256 : Int), (301 : Int)] : List Int), f_at := (1 : Int), f_mode := MakotoPkg.m_sample.T_Mode.v_High } : MakotoPkg.m_sample.T_Set)

def m_sample.sf_choose (x0_tag : MakotoPkg.m_sample.T_Mode) (x0_i : Int) : Int :=
  if x0_tag = MakotoPkg.m_sample.T_Mode.v_High then (Makoto.band (64 : Nat) false x0_i (7 : Int)) else (0 : Int)

def m_sample.sf_counter (x0_n : Int) : Int :=
  if g0 : x0_n ≥ (0 : Int) then (if c1 : x0_n = (0 : Int) then (0 : Int) else (MakotoPkg.m_sample.sf_counter (x0_n - (1 : Int)))) else (0 : Int)
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_sample.sf_adjust (x1_arg : Int) (x1_mod : Int) : Int :=
  if x1_arg < (128 : Int) then x1_arg else (x1_arg - x1_mod)

end MakotoPkg
'
defs=$(printf '%s' "$definitions" | tagged definitions)
projection='(MakotoPkg.m_sample.sf_initial.f_mode) = MakotoPkg.m_sample.T_Mode.v_High'
unequal_records='¬(MakotoPkg.m_sample.sf_initial = MakotoPkg.m_sample.sf_second)'
absent='match (none : Option MakotoPkg.m_sample.T_Set) with | some b0_set => (b0_set.f_at = (MakotoPkg.m_sample.sf_choose MakotoPkg.m_sample.T_Mode.v_High (9 : Int))) | none => True'
# Contextual data evaluation requires every referenced declaration to
# unfold finitely, including declarations in unselected match arms.
relation "$projection" contextual
test_archive v12-refuses-projection 1
mode="archive-replay-v13"
test_archive closed-projection 0
grep -q '^makoto-archive-replay/13 total 2 replayed 2 direct 0 bounds 1 congruence 0 integer 0 projected 0 normalized 0 contextual 1 computed 0 encodings 0 recursive 0 functions 0 grounded 0 list_context 0 omitted 0$' "$d/out"
relation "¬($projection)" contextual
test_archive closed-wrong-field 1
relation "$unequal_records" contextual
test_archive contextual-distinct-records 0
relation "¬($unequal_records)" contextual
test_archive contextual-not-equal 1
enum_choice='match (some (1 : Int)) with | some b0_n => (b0_n = (if MakotoPkg.m_sample.T_Mode.v_Low = MakotoPkg.m_sample.T_Mode.v_High then (2 : Int) else (1 : Int))) | none => False'
relation "$enum_choice" contextual
test_archive contextual-enum-choice 0
relation "$(printf '%s' "$enum_choice" | sed 's/v_Low/v_High/')" contextual
test_archive contextual-enum-other-arm 1
relation "$(printf '%s' "$enum_choice" | sed 's/v_Low/v_Unknown/')" contextual
test_archive contextual-enum-undeclared 1
relation "$absent" computed
test_archive closed-absent 0
relation "¬($absent)" computed
test_archive closed-wrong-arm 1
relation "$absent" contextual
test_archive contextual-absent 0
relation "$(printf '%s' "$absent" | sed 's/Option MakotoPkg.m_sample.T_Set/Option MakotoPkg.m_sample.T_Unknown/')" computed
test_archive closed-unknown-sort 1
relation "$(printf '%s' "$absent" | sed 's/ | none => True/ | none => False/')" contextual
test_archive contextual-false-absence 1
relation "$(printf '%s' "$absent" | sed 's/sf_choose MakotoPkg.m_sample.T_Mode.v_High/sf_counter/')" contextual
test_archive contextual-hidden-recursion 1
relation "$adjustment" contextual
test_archive contextual-still-refuses-signed-computation 1
for malformed in '[[0]]' '[[]]' '[[01]]' '[[1,0]]' '[[1],[1]]'; do
    relation "$projection" contextual "$malformed"
    test_archive projection-weights 1
    relation "$absent" computed "$malformed"
    test_archive absence-weights 1
done
saved_defs=$definitions
definitions=$(printf '%s\n' "$saved_defs" | sed 's/f_mode := MakotoPkg.m_sample.T_Mode.v_High/f_mode := MakotoPkg.m_sample.T_Mode.v_Low/')
defs=$(printf '%s' "$definitions" | tagged definitions)
relation "$projection" contextual
test_archive contextual-changed-declaration 1
definitions=$(printf '%s\n' "$saved_defs" | sed 's/(301 : Int)/(300 : Int)/')
defs=$(printf '%s' "$definitions" | tagged definitions)
relation "$unequal_records" contextual
test_archive contextual-changed-element 1
echo 'Closed data declarations, literal option and constructor controls passed.'

# The first two new rows are -1-q and q. Both valid witnesses below
# depend on their exact positions, and on the original lower bound.
cut_range='∀ (x0_y : Int),\n  (h1 : ((0 : Int) < x0_y) ∧ (x0_y < (7 : Int))) →\n  '
remainder='(((7 : Int) - x0_y) % (11 : Int)) < (7 : Int)'
quotient='(((7 : Int) - x0_y) / (11 : Int)) ≥ (0 : Int)'
relation "$cut_range$remainder" integer_cuts '[[1,1,0,0,0,0,11]]'
test_archive v13-refuses-cuts 1
mode="archive-replay-v14"
test_archive cut-lower 0
grep -q '^makoto-archive-replay/14 total 2 replayed 2 direct 0 bounds 1 congruence 0 integer 0 projected 0 normalized 0 contextual 0 computed 0 encodings 0 recursive 0 functions 0 grounded 0 list_context 0 cuts 1 omitted 0$' "$d/out"
relation "$cut_range$remainder" integer_cuts '[[0,0,1,1,0,11,0]]'
test_archive cut-upper 0
relation "$cut_range$quotient" integer_cuts '[[1,0,0,0,0,1]]'
test_archive cut-quotient 0
relation "${cut_range}((x0_y + (1 : Int)) % (9 : Int)) > (0 : Int)" integer_cuts '[[1,1,0,0,0,9,0]]'
test_archive cut-alternate-sign 0
relation "${cut_range}((x0_y - (8 : Int)) % (13 : Int)) > (5 : Int)" integer_cuts '[[0,0,0,0,0,1,1]]'
test_archive cut-negative-dividend 0
for changed in '[[1]]' '[[0,0,0,0,0,0,0]]' '[[1,1,0,0,0,11,0]]' '[[1,1,0,0,0,0,10]]' \
    '[[1,1,0,0,0,0,11,0]]' '[[1,1,0,0,0,0,011]]' '[[1,1,0,0,0,0,11],[1]]'; do
    relation "$cut_range$remainder" integer_cuts "$changed"
    test_archive cut-weight-refusal 1
done
# y=0 now gives 7 mod 11, so the upper bound is false.
relation "$(printf '%s' "$cut_range" | sed 's/ < x0_y/ ≤ x0_y/')$remainder" integer_cuts '[[1,1,0,0,0,0,11]]'
test_archive cut-false-remainder 1
relation "$(printf '%s' "$cut_range" | sed 's/x0_y < (7/x0_y < (9/')$quotient" integer_cuts '[[1,0,0,0,0,1]]'
test_archive cut-false-quotient 1
relation "${cut_range}(x0_y % (7 : Int)) < (7 : Int)" integer_cuts '[[1,0,0,1,0]]'
test_archive cut-no-extension 1
relation "${cut_range}((x0_y - (8 : Int)) % (18446744073709551615 : Int)) > (5 : Int)" integer_cuts '[[0,0,0,0,0,1,1]]'
test_archive cut-coefficient-overflow 1
relation "${cut_range}(((7 : Int) - x0_y) % (0 : Int)) < (7 : Int)" integer_cuts '[[1,1,0,0,0,0,11]]'
test_archive cut-zero-divisor 1
relation "${cut_range}(((7 : Int) - x0_y) % (11 : Int)) < (x0_y % (7 : Int))" integer_cuts '[[1,1,0,0,0,0,11]]'
test_archive cut-mixed-divisors 1
relation "$cut_range$remainder" contextual '[[1,1,0,0,0,0,11]]'
test_archive cut-unrelated-selector 1
echo 'Signed integer cuts, quotient and ordered branch controls passed.'

# Two positive whole facts establish the guard. Changing either fact,
# the actual state, the carrier or the declaration must break replay.
definitions='namespace MakotoPkg
structure m_demo.T_State where
  f_used : Int
  f_bad : Bool
  f_done : Bool
def m_demo.sf_stays (x0_old : MakotoPkg.m_demo.T_State) (x0_new : MakotoPkg.m_demo.T_State) (x0_prior : List Int) (x0_next : List Int) (x0_flag : Bool) : Prop :=
  ((x0_new.f_bad = true) → ((x0_new.f_used = x0_old.f_used) ∧ (x0_next = x0_prior))) ∧ ((¬(x0_new.f_bad = true)) → (x0_flag = true))
end MakotoPkg
'
defs=$(printf '%s' "$definitions" | tagged definitions)
guarded='∀ (x0_s : MakotoPkg.m_demo.T_State) (x0_t : MakotoPkg.m_demo.T_State) (x0_out : List Int) (x0_orig : List Int) (t0_0 : Bool),\n  (h1 : t0_0 = x0_s.f_bad) →\n  (h2 : t0_0 = true) →\n  MakotoPkg.m_demo.sf_stays x0_s x0_s x0_out x0_out false'
relation "$guarded" contextual
test_archive v14-refuses-guarded 1
mode="archive-replay-v15"
test_archive inactive-state 0
grep -q ' contextual 1 computed 0 ' "$d/out"
for change in 't0_0 = true/t0_0 = false' 'x0_s.f_bad/x0_s.f_done' 'x0_s x0_s/x0_s x0_t' \
    'x0_out x0_out/x0_out x0_orig' 'sf_stays/sf_unknown' 'x0_s : MakotoPkg/x0_s : Option MakotoPkg' \
    't0_0 = true/¬(t0_0 = true)' 'h2 :/h3 :' 'x0_out false/x0_out (0 : Int)'; do
    relation "$(printf '%s' "$guarded" | sed "s/$change/")" contextual
    test_archive guard-shape 1
done
# Positive scaling is legal only with the matching archive pin.
relation "$guarded" contextual
old_pin=$(hash < "$d/slots")
relation "$guarded" contextual '[[2]]'
test_archive guard-stale-pin 1 "$old_pin"
test_archive guard-positive-scale 0
for changed in '[[0]]' '[[18446744073709551616]]'  '[[1,1]]' '[[1],[1]]' '[[01]]';do
    relation "$guarded" contextual "$changed"
    test_archive guard-weights 1
done
relation "$guarded" computed
test_archive guard-selector 1
saved_defs=$definitions
for change in 'x0_new.f_used = x0_old.f_used/x0_new.f_used = (0 : Int)' 'x0_new.f_bad/x0_new.f_done' \
    'x0_prior : List Int/x0_prior : Int' 'x0_prior :/x0_flag :';do
    definitions=$(printf '%s\n' "$saved_defs" | sed "s/$change/g")
    defs=$(printf '%s' "$definitions" | tagged definitions)
    relation "$guarded" contextual
    test_archive guard-declaration 1
done
definitions=$saved_defs$saved_defs
defs=$(printf '%s' "$definitions" | tagged definitions)
relation "$guarded" contextual
test_archive guard-duplicate 1
definitions=$saved_defs
defs=$(printf '%s' "$definitions" | tagged definitions)
empty_read='∀ (x0_out : List Int) (x0_n : Int),\n  (h1 : x0_n = (0 : Int)) →\n  ∀ b0_i : Int, (((0 : Int) ≤ b0_i) ∧ (b0_i < x0_n)) → ((Makoto.Seq.get x0_out b0_i) = (1 : Int))'
relation "$empty_read" computed
mode="archive-replay-v14"
test_archive v14-refuses-empty-read 1
mode="archive-replay-v15"
test_archive empty-read 0
grep -q ' contextual 0 computed 1 ' "$d/out"
for change in 'x0_n = (0/x0_n = (1' 'x0_n = (0 : Int)/¬(x0_n = (0 : Int))' 'b0_i < x0_n/b0_i ≤ x0_n' \
    'b0_i < x0_n/b0_i < x0_m' 'b0_i : Int/x0_n : Int' '∧/∨' 'x0_out : List Int/x0_out : Int';do
    relation "$(printf '%s' "$empty_read" | sed "s/$change/")" computed
    test_archive interval-shape 1
done
relation "$empty_read" contextual
test_archive interval-selector 1
relation "$empty_read" computed '[[0]]'
test_archive interval-weight 1
echo 'Guarded predicate and empty read controls passed.'

# The compact contextual route requires successful interval inference
# after projection. General arithmetic proof alone is insufficient.
definitions='namespace MakotoPkg

inductive m_demo.T_Mode where
  | v_Fast | v_Slow
deriving DecidableEq

def m_demo.sf_room (x0_data : List Int) : Prop :=
  (Makoto.Seq.len x0_data) ≥ (8 : Int)

end MakotoPkg
'
defs=$(printf '%s' "$definitions" | tagged definitions)
room='∀ (x0_bytes : List Int) (x0_more : List Int),\n  (h1 : MakotoPkg.m_demo.sf_room x0_bytes) →\n  '
length='((1 : Int) + (7 : Int)) ≤ (Makoto.Seq.len x0_bytes)'
relation "$room$length" contextual
test_archive v15-refuses-length-context 1
mode="archive-replay-v16"
test_archive domain-length 0
grep -q ' contextual 1 computed 0 ' "$d/out"
relation "${room}((1 : Int) + (8 : Int)) ≤ (Makoto.Seq.len x0_bytes)" contextual
test_archive domain-length-overrun 1
relation "${room}((1 : Int) + (7 : Int)) ≤ (Makoto.Seq.len x0_more)" contextual
test_archive domain-other-list 1
relation "$(printf '%s' "$room" | sed 's/h1 : MakotoPkg.m_demo.sf_room x0_bytes/h1 : (MakotoPkg.m_demo.sf_room x0_bytes) ∨ (True)/')$length" contextual
test_archive domain-disjunction 1
relation "$room$length" contextual '[[0]]'
test_archive domain-bad-weight 1
relation "$room$length" computed
test_archive domain-wrong-selector 1

width='∀ (x0_mode : MakotoPkg.m_demo.T_Mode) (x0_stride : Int) (x0_n : Int),\n  (h1 : x0_stride = (match x0_mode with | MakotoPkg.m_demo.T_Mode.v_Fast => (2 : Int) | MakotoPkg.m_demo.T_Mode.v_Slow => (4 : Int))) →\n  (h2 : x0_n = x0_stride) →\n  '
nonzero='x0_n ≠ (0 : Int)'
relation "$width$nonzero" contextual
test_archive enum-range 0
word='((0 : Int) ≤ (x0_n * x0_stride)) ∧ ((x0_n * x0_stride) ≤ (18446744073709551615 : Int))'
relation "$width$word" contextual
test_archive enum-product 0
relation "${width}((0 : Int) ≤ (x0_n - (2 : Int))) ∧ ((x0_n - (2 : Int)) ≤ (18446744073709551615 : Int))" contextual
test_archive enum-subtraction 0
relation "${width}((0 : Int) ≤ (x0_n - (3 : Int))) ∧ ((x0_n - (3 : Int)) ≤ (18446744073709551615 : Int))" contextual
test_archive enum-underflow 1
relation "${width}((0 : Int) ≤ (x0_n + (18446744073709551612 : Int))) ∧ ((x0_n + (18446744073709551612 : Int)) ≤ (18446744073709551615 : Int))" contextual
test_archive enum-overflow 1
for change in 'v_Slow => (4/v_Slow => (0' 'v_Slow => (4/v_New => (4' 'v_Fast => (2/v_Slow => (2' 'x0_n = x0_stride/x0_n = x0_n';do
    relation "$(printf '%s' "$width" | sed "s/$change/")$nonzero" contextual
    test_archive enum-range-mutation 1
done
saved_defs=$definitions
definitions=$saved_defs$saved_defs
defs=$(printf '%s' "$definitions" | tagged definitions)
relation "$width$word" contextual
test_archive enum-duplicate 1
relation "$room$length" contextual
test_archive domain-duplicate 1
definitions=$(printf '%s\n' "$saved_defs" | sed 's/≥ (8 : Int)/≥ (7 : Int)/')
defs=$(printf '%s' "$definitions" | tagged definitions)
relation "$room$length" contextual
test_archive domain-too-small 1
echo 'Contextual length and enumeration interval controls passed.'

# A closed guard can decide a proposition without interpreting a
# recursive call. Reversing the order can require the missing column.
definitions='namespace MakotoPkg

def m_demo.sf_down (x0_n : Int) : Int :=
  if g0 : (0 : Int) < x0_n then (MakotoPkg.m_demo.sf_down (x0_n - (1 : Int))) else (0 : Int)
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

end MakotoPkg
'
defs=$(printf '%s' "$definitions" | tagged definitions)
opaque_call='((MakotoPkg.m_demo.sf_down (2 : Int)) = (1 : Int))'
left='((0 : Int) = (1 : Int))'
right='((0 : Int) < (1 : Int))'
relation "$left → $opaque_call" contextual
test_archive v16-refuses-opaque 1
mode="archive-replay-v17"
test_archive inactive-implication 0
grep -q ' contextual 1 computed 0 ' "$d/out"
relation "$right ∨ $opaque_call" contextual
test_archive inactive-alternative 0
relation "¬($left ∧ $opaque_call)" contextual
test_archive inactive-conjunct 0
relation "match (none : Option Int) with | some b0_n => $opaque_call | none => $right" contextual
test_archive inactive-match 0
for item in "$right → $opaque_call" "$left ∨ $opaque_call" "¬($right ∧ $opaque_call)" \
    "$opaque_call ∨ $right" "¬($opaque_call ∧ $left)" "$opaque_call → $right" \
    "match (none : Option Int) with | some b0_n => $right | none => $opaque_call";do
    relation "$item" contextual
    test_archive opaque-unresolved 1
done
for changed in '[[0]]' '[[1,0]]' '[[1],[1]]' '[[+1]]'; do
    relation "$left → $opaque_call" contextual "$changed"
    test_archive opaque-weights 1
done
saved_defs=$definitions
definitions=$saved_defs$saved_defs
defs=$(printf '%s' "$definitions" | tagged definitions)
relation "$left → $opaque_call" contextual
test_archive opaque-duplicate 1
for change in 's/def m_demo.sf_down/def m_demo.sf_other/' 's/makoto_decreasing/unknown/' \
    's/then (MakotoPkg.m_demo.sf_down/then (MakotoPkg.m_demo.sf_down2/' 's/termination_by /missing /'; do
    definitions=$(printf '%s\n' "$saved_defs" | sed "$change")
    defs=$(printf '%s' "$definitions" | tagged definitions)
    relation "$left → $opaque_call" contextual
    test_archive opaque-malformed 1
done
echo 'Opaque recursive call and ordered evaluation controls passed.'

# The Option payload is bound in a fresh environment. Only a false
# left conjunct may prevent evaluation of the opaque equation.
definitions='namespace MakotoPkg

def m_demo.sf_count (x0_n : Int) : Int :=
  if g0 : (0 : Int) < x0_n then (MakotoPkg.m_demo.sf_count (x0_n - (1 : Int))) else (0 : Int)
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_demo.sf_valid (x0_payload : Option Int) : Prop :=
  match x0_payload with | some b0_n => ((b0_n = (2 : Int)) ∧ ((MakotoPkg.m_demo.sf_count b0_n) = (1 : Int))) | none => False

end MakotoPkg
'
defs=$(printf '%s' "$definitions" | tagged definitions)
selected='¬(MakotoPkg.m_demo.sf_valid (some (1 : Int)))'
relation "$selected" contextual
test_archive v17-refuses-selected 1
mode="archive-replay-v18"
test_archive selected-false-left 0
grep -q ' contextual 1 computed 0 ' "$d/out"
relation 'MakotoPkg.m_demo.sf_valid (some (1 : Int))' contextual
test_archive selected-false-claim 1
relation '¬(MakotoPkg.m_demo.sf_valid (some (2 : Int)))' contextual
test_archive selected-opaque-needed 1
relation "$selected" contextual '[[1,0]]'
test_archive selected-width 1
relation "$selected" contextual '[[0]]'
test_archive selected-weight 1
saved_defs=$definitions
for change in 'b0_n = (2/b0_n = (1' 'b0_n = (2/b1_n = (2' '∧/∨' 'sf_count b0_n/sf_missing b0_n'; do
    definitions=$(printf '%s\n' "$saved_defs" | sed "s/$change/")'
'
    defs=$(printf '%s' "$definitions" | tagged definitions)
    relation "$selected" contextual
    test_archive selected-altered-definition 1
done
echo 'Closed Option and Boolean evaluation controls passed.'

# Computed scalar results must have complete positive equations.
# Rehash changed definitions and claims, including the false cases.
numeric_defs='namespace MakotoPkg

def m_demo.sf_count (x0_radix : Int) (x0_n : Int) : Int :=
  if g0 : (x0_radix > (0 : Int)) ∧ (x0_n ≥ (0 : Int)) then (if c1 : x0_n = (0 : Int) then (1 : Int) else (x0_radix * (MakotoPkg.m_demo.sf_count x0_radix (x0_n - (1 : Int))))) else (0 : Int)
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_demo.sf_subtract (x0_x : Int) (x0_y : Int) : Int :=
  x0_x - x0_y

def m_demo.sf_choose (x0_i : Int) : Int :=
  if x0_i = (1 : Int) then (3 : Int) else (4 : Int)

end MakotoPkg
'
definitions=$numeric_defs
defs=$(printf '%s' "$definitions" | tagged definitions)
initial='∀ (x0_n : Int),\n  (h1 : x0_n = (0 : Int)) →\n  (MakotoPkg.m_demo.sf_count (256 : Int) x0_n) = (1 : Int)'
word='∀ (x0_x : Int),\n  (h1 : ((0 : Int) ≤ x0_x) ∧ (x0_x ≤ (18446744073709551615 : Int))) →\n  ((8 : Int) ≤ (8 : Int)) ∧ (x0_x < (MakotoPkg.m_demo.sf_count (256 : Int) (8 : Int)))'
number='∀ (x0_x : Int) (t0_0 : Int),\n  (h1 : t0_0 = (MakotoPkg.m_demo.sf_subtract (9 : Int) (4 : Int))) →\n  (h2 : x0_x = t0_0) →\n  x0_x = (5 : Int)'
both='∀ (x0_x : Int) (x0_y : Int),\n  (h1 : x0_x = (MakotoPkg.m_demo.sf_choose (0 : Int))) →\n  (h2 : x0_y = (MakotoPkg.m_demo.sf_choose (1 : Int))) →\n  (x0_x = (4 : Int)) ∧ (x0_y = (3 : Int))'
relation "$initial" computed
test_archive v18-refuses-scalar 1
mode="archive-replay-v19"
for numeric in "$initial" "$word" "$number" "$both"; do
    relation "$numeric" computed
    test_archive numeric-endpoint 0
    grep -q ' contextual 0 computed 1 ' "$d/out"
    relation "$numeric" computed '[[1,0]]'
    test_archive numeric-width 1
    relation "$numeric" computed '[[0]]'
    test_archive numeric-weight 1
done
for numeric in \
    "$(printf '%s' "$initial" | sed 's/x0_n = (0/x0_n = (2/')" \
    "$(printf '%s' "$word" | sed 's/(256 : Int)/(128 : Int)/')" \
    "$(printf '%s' "$word" | sed 's/((8 : Int)/((9 : Int)/')" \
    "$(printf '%s' "$word" | sed 's/18446744073709551615/18446744073709551616/')" \
    "$(printf '%s' "$number" | sed 's/(5 : Int)/(4 : Int)/')" \
    "$(printf '%s' "$number" | sed 's/x0_x = t0_0/x0_x = (5 : Int)/')" \
    "$(printf '%s' "$both" | sed 's/(3 : Int)/(4 : Int)/')" \
    "$(printf '%s' "$both" | sed 's/x0_x = (4/x0_y = (4/')"; do
    relation "$numeric" computed
    test_archive numeric-unsupported 1
done
for change in 'then (1 :/then (0 :' 'x0_x - x0_y/x0_y - x0_x' 'then (3 :/then (4 :'; do
    definitions=$(printf '%s' "$numeric_defs" | sed "s/$change/")'
'
    defs=$(printf '%s' "$definitions" | tagged definitions)
    case "$change" in
        'x0_x'*) numeric=$number ;;
        'then (3'*) numeric=$both ;;
        *) numeric=$initial ;;
    esac
    relation "$numeric" computed
    test_archive numeric-altered-definition 1
done
echo 'Numeric result controls passed.'

# The right declaration exports a bound only as a positive conjunct.
# Test both branches of conditionals and the entire record constructor.
domain_defs='namespace MakotoPkg

structure m_demo.T_Word where
  f_data : List Int
  f_size : Int
deriving DecidableEq

def m_demo.sf_init : MakotoPkg.m_demo.T_Word :=
  ({ f_data := List.replicate (3 : Nat) (0 : Int), f_size := (0 : Int) } : MakotoPkg.m_demo.T_Word)

def m_demo.sf_math (x0_a : Int) : Int :=
  Makoto.bxor (64 : Nat) false x0_a (2 : Int)

def m_demo.sf_inner (x0_data : List Int) (x0_p : Int) : Prop :=
  ((0 : Int) ≤ x0_p) ∧ (x0_p ≤ (Makoto.Seq.len x0_data))

def m_demo.sf_outer (x0_data : List Int) (x0_n : Int) : Prop :=
  ((0 : Int) ≤ x0_n) ∧ (MakotoPkg.m_demo.sf_inner x0_data x0_n)

end MakotoPkg
'
definitions=$domain_defs
defs=$(printf '%s' "$definitions" | tagged definitions)
constant='∀ (t0_0 : List Int) (t1_0 : MakotoPkg.m_demo.T_Word),\n  (h1 : t0_0 = (List.replicate (3 : Nat) (0 : Int))) →\n  (h2 : t1_0 = ({ f_data := t0_0, f_size := (0 : Int) } : MakotoPkg.m_demo.T_Word)) →\n  t1_0 = MakotoPkg.m_demo.sf_init'
branch='(if x0_x = (0 : Int) then (1 : Int) else (MakotoPkg.m_demo.sf_math x0_x))'
domain="∀ (x0_x : Int),\n  ((0 : Int) ≤ $branch) ∧ ($branch ≤ (18446744073709551615 : Int))"
nested='∀ (x0_s : List Int) (x0_i : Int),\n  (h1 : MakotoPkg.m_demo.sf_outer x0_s x0_i) →\n  x0_i ≤ (Makoto.Seq.len x0_s)'
relation "$constant" contextual
test_archive v19-refuses-value 1
mode="archive-replay-v20"
for claim in "$constant" "$domain" "$nested"; do
    relation "$claim" contextual
    test_archive declaration-domain 0
    grep -q ' contextual 1 computed 0 ' "$d/out"
    relation "$claim" contextual '[[1,0]]'
    test_archive declaration-width 1
    relation "$claim" contextual '[[0]]'
    test_archive declaration-weight 1
done
for claim in \
    "$(printf '%s' "$constant" | sed 's/f_size := (0/f_size := (1/')" \
    "$(printf '%s' "$constant" | sed 's/(3 : Nat)/(4 : Nat)/')" \
    "$(printf '%s' "$domain" | sed 's/then (1 :/then (18446744073709551616 :/g')" \
    "$(printf '%s' "$domain" | sed 's/18446744073709551615/255/')" \
    "$(printf '%s' "$nested" | sed 's/x0_i ≤/(x0_i + (1 : Int)) ≤/')" \
    "$(printf '%s' "$nested" | sed 's/h1 : \(MakotoPkg[^)]*\)/h1 : ¬(\1)/')"; do
    relation "$claim" contextual
    test_archive altered-domain 1
done
for change in 'f_size := (0/f_size := (1' 'Makoto.bxor (64 : Nat) false x0_a (2 : Int)/x0_a' \
    'x0_n) ∧/x0_n) ∨' 'x0_n) ∧/x0_n) →' 'x0_p ≤/x0_p ≥'; do
    definitions=$(printf '%s' "$domain_defs" | sed "s/$change/")'
'
    defs=$(printf '%s' "$definitions" | tagged definitions)
    case "$change" in
        'f_size'*) claim=$constant ;;
        'Makoto'*) claim=$domain ;;
        *) claim=$nested ;;
    esac
    relation "$claim" contextual
    test_archive altered-domain-definition 1
done
echo 'Definition range, record and nested premise controls passed.'

# Both prefixes have the same bounds. An update is allowed only at
# the previous end, using the corresponding source cell.
definitions='namespace MakotoPkg

def m_demo.sf_prefix (x0_s : List Int) (x0_j : Int) : Prop :=
  @dite Prop (((0 : Int) ≤ x0_j) ∧ (x0_j ≤ (Makoto.Seq.len x0_s))) (Classical.propDecidable _) (fun g0 => if c1 : x0_j = (0 : Int) then True else (MakotoPkg.m_demo.sf_prefix x0_s (x0_j - (1 : Int)))) (fun g0 => False)
termination_by (x0_j + (1 : Int)).toNat
decreasing_by makoto_decreasing

end MakotoPkg
'
defs=$(printf '%s' "$definitions" | tagged definitions)
prefix_step='∀ (x0_src : List Int) (x0_dst : List Int) (x1_dst : List Int) (x0_i : Int) (x1_i : Int),\n  (h1 : (0 : Int) ≤ x0_i) →\n  (h2 : x0_i < (Makoto.Seq.len x0_src)) →\n  (h3 : x0_i < (Makoto.Seq.len x0_dst)) →\n  (h4 : (Makoto.Seq.subrange x0_dst (0 : Int) x0_i) = (Makoto.Seq.subrange x0_src (0 : Int) x0_i)) →\n  (h5 : x1_dst = (Makoto.Seq.update x0_dst x0_i (Makoto.Seq.get x0_src x0_i))) →\n  (h6 : x1_i = (x0_i + (1 : Int))) →\n  (Makoto.Seq.subrange x1_dst (0 : Int) x1_i) = (Makoto.Seq.subrange x0_src (0 : Int) x1_i)'
prefix_zero='∀ (x0_data : List Int) (x0_i : Int),\n  (h1 : x0_i = (0 : Int)) →\n  (h2 : x0_i ≤ (Makoto.Seq.len x0_data)) →\n  MakotoPkg.m_demo.sf_prefix x0_data x0_i'
relation "$prefix_step" recursive
test_archive v20-refuses-prefix-advance 1
mode="archive-replay-v21"
for claim in "$prefix_step" "$prefix_zero"; do
    relation "$claim" recursive
    test_archive exact-prefix-step 0
    grep -q ' recursive 1 functions 0 ' "$d/out"
    relation "$claim" recursive '[[1,0]]'
    test_archive prefix-step-width 1
    relation "$claim" recursive '[[0]]'
    test_archive prefix-step-weight 1
done
for change in 'x0_i + (1/x0_i + (2' 'get x0_src x0_i/get x0_src x1_i' \
    'update x0_dst x0_i/update x0_dst x1_i' 'subrange x0_dst (0/subrange x0_src (0' \
    'h2 : x0_i </h2 : x0_i ≤' 'h3 : x0_i </h3 : x0_i ≤' \
    'subrange x1_dst (0/subrange x1_dst (1'; do
    altered=$(printf '%s' "$prefix_step" | sed "s/$change/")
    relation "$altered" recursive
    test_archive altered-prefix-copy 1
done
saved_defs=$definitions
for change in 'then True/then False' 'x0_j ≤/x0_j <' 'termination_by (x0_j/termination_by (x0_k'; do
    definitions=$(printf '%s' "$saved_defs" | sed "s/$change/")'
'
    defs=$(printf '%s' "$definitions" | tagged definitions)
    relation "$prefix_zero" recursive
    test_archive altered-prefix-base 1
done
echo 'Recursive prefix update and initial branch controls passed.'

# Both Option matches must refer to the same discriminant. A positive
# fact in the Some arm says nothing about the None arm, or conversely.
output_defs='namespace MakotoPkg

structure m_demo.T_State where
  f_end : Int
  f_bad : Bool
deriving DecidableEq

def m_demo.sf_image (x0_src : List Int) (x0_dst : List Int) (x0_start : Int) (x0_stop : Int) : Prop :=
  ((0 : Int) ≤ x0_start) ∧ ((x0_start ≤ x0_stop) ∧ ((Makoto.Seq.len x0_src) = (Makoto.Seq.len x0_dst)))

def m_demo.sf_transfer (x0_before : MakotoPkg.m_demo.T_State) (x0_after : MakotoPkg.m_demo.T_State) (x0_data : List Int) (x0_out : List Int) : Prop :=
  ((x0_after.f_bad = true) → ((x0_after.f_end = x0_before.f_end) ∧ (x0_out = x0_data))) ∧ ((¬(x0_after.f_bad = true)) → (MakotoPkg.m_demo.sf_image x0_data x0_out x0_before.f_end x0_after.f_end))

end MakotoPkg
'
definitions=$output_defs
defs=$(printf '%s' "$definitions" | tagged definitions)
outputs='∀ (x0_old : MakotoPkg.m_demo.T_State) (x0_new : MakotoPkg.m_demo.T_State) (x0_src : List Int) (x0_dst : List Int) (x0_a : Option Int) (x0_b : Option Int) (x0_c : Option Int) (x0_idx : Int),\n  (h1 : x0_old.f_bad = false) →\n  (h2 : x0_idx = x0_old.f_end) →\n  (h3 : x0_b = x0_a) →\n  (h4 : match x0_a with | some b0_n => MakotoPkg.m_demo.sf_image x0_src x0_dst x0_idx b0_n | none => x0_dst = x0_src) →\n  (h5 : match x0_b with | some b0_n => ((x0_new.f_end = b0_n) ∧ ((x0_new.f_bad = true) ↔ (x0_old.f_bad = true))) | none => ((x0_new.f_bad = true) ∧ (x0_new.f_end = x0_old.f_end))) →\n  MakotoPkg.m_demo.sf_transfer x0_old x0_new x0_src x0_dst'
relation "$outputs" relational
test_archive v21-refuses-outputs 1
mode="archive-replay-v22"
test_archive checked-outputs 0
grep -q ' relational 1 omitted 0$' "$d/out"
for change in 'match x0_b/match x0_c' 'x0_b = x0_a/x0_c = x0_a' \
    'x0_old.f_bad = false/x0_old.f_bad = true' 'x0_new.f_end = b0_n/x0_new.f_end = x0_idx' \
    'x0_idx b0_n/x0_idx x0_idx' 'x0_dst = x0_src/x0_dst = x0_dst' \
    'x0_new.f_end = x0_old.f_end/x0_new.f_end = x0_new.f_end' \
    'x0_new.f_bad = true) ↔/x0_new.f_bad = true) →' \
    'x0_b with | some b0_n/x0_b with | some b1_n' 'h3 : x0_b = x0_a/h3 : ¬(x0_b = x0_a)' \
    'x0_new.f_end = b0_n) ∧/x0_new.f_end = b0_n) ∨'; do
    altered=$(printf '%s' "$outputs" | sed "s/$change/")
    [ "$altered" != "$outputs" ]
    relation "$altered" relational
    test_archive changed-output-arm 1
done
for malformed in '[[0]]' '[[]]' '[[01]]' '[[1,0]]' '[[1],[1]]'; do
    relation "$outputs" relational "$malformed"
    test_archive altered-output-witness 1
done
for change in 'x0_before.f_end x0_after.f_end/x0_after.f_end x0_before.f_end' \
    'x0_after.f_bad = true/x0_after.f_bad = false' 'sf_image x0_data/sf_missing x0_data'; do
    definitions=$(printf '%s' "$output_defs" | sed "s/$change/")'
'
    defs=$(printf '%s' "$definitions" | tagged definitions)
    relation "$outputs" relational
    test_archive altered-output-contract 1
done
echo 'Two-arm output contract controls passed.'

# Probe the complete guard, unary recurrence, absent option and literal remainder.
observation_defs='namespace MakotoPkg

def m_sample.sf_count (x0_n : Int) : Int :=
  if g0 : x0_n ≥ (0 : Int) then (if c1 : x0_n < (10 : Int) then (1 : Int) else ((1 : Int) + (MakotoPkg.m_sample.sf_count (x0_n / (10 : Int))))) else (0 : Int)
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_sample.sf_choose (x0_a : Int) : Int :=
  @ite Int (x0_a = (2 : Int)) (Classical.propDecidable _) (4 : Int) (5 : Int)

def m_sample.sf_contains (x0_n : Int) (x0_result : Option Int) : Prop :=
  match x0_result with | some b0_i => True | none => (¬(∃ b1_i : Int, (((2 : Int) ≤ b1_i) ∧ (b1_i < (5 : Int))) ∧ ((MakotoPkg.m_sample.sf_choose b1_i) = x0_n)))

def m_sample.sf_tokens (x0_data : List Int) (x0_at : Int) (x0_n : Int) (x0_radix : Int) (x0_marker : Int) (x0_value : Int) : Prop :=
  @dite Prop ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ ((((x0_radix > (0 : Int)) ∧ (x0_n ≥ (0 : Int))) ∧ ((0 : Int) ≤ x0_at)) ∧ ((x0_at + x0_n) ≤ (Makoto.Seq.len x0_data)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_n = (0 : Int) then True else (if c2 : (Makoto.Seq.get x0_data x0_at) = (x0_marker + (x0_value % x0_radix)) then (MakotoPkg.m_sample.sf_tokens x0_data (x0_at + (1 : Int)) (x0_n - (1 : Int)) x0_radix x0_marker (x0_value / x0_radix)) else False)) (fun g0 => False)
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

end MakotoPkg
'
definitions=$observation_defs
defs=$(printf '%s' "$definitions" | tagged definitions)
observation='∀ (x0_data : List Int) (x0_index : Int) (x0_read : Int),\n  (h1 : x0_index = (2 : Int)) →\n  (h2 : x0_read = (Makoto.Seq.get x0_data x0_index)) →\n  (h3 : x0_read ≥ (9 : Int)) →\n  ¬(∀ b0_i : Int, (((1 : Int) ≤ b0_i) ∧ (b0_i < (3 : Int))) → ((Makoto.Seq.get x0_data b0_i) < (9 : Int)))'
width='∀ (x0_input : Int),\n  (h1 : ((0 : Int) ≤ x0_input) ∧ (x0_input ≤ (18446744073709551615 : Int))) →\n  ((1 : Int) ≤ (MakotoPkg.m_sample.sf_count x0_input)) ∧ ((MakotoPkg.m_sample.sf_count x0_input) ≤ (20 : Int))'
absent_result='∀ (x0_arg : Int) (cr1 : Option Int) (cr2 : Option Int) (t0_0 : Option Int),\n  (h1 : x0_arg = (4 : Int)) →\n  (h2 : MakotoPkg.m_sample.sf_contains x0_arg cr1) →\n  (h3 : t0_0 = cr1) →\n  (h4 : (Option.isSome t0_0) = false) →\n  False'
remainder='∀ (x0_data : List Int) (x0_at : Int) (x0_n : Int) (x0_value : Int),\n  (h1 : MakotoPkg.m_sample.sf_tokens x0_data x0_at x0_n (256 : Int) (0 : Int) x0_value) →\n  (h2 : ¬(x0_n = (0 : Int))) →\n  (Makoto.Seq.get x0_data x0_at) = (x0_value % (256 : Int))'
relation "$observation" recursive
test_archive v22-refuses-observed 1
mode="archive-replay-v23"
for claim in "$observation" "$width" "$absent_result" "$remainder"; do
    selector=recursive
    case "$claim" in
        "$width") selector=function_bounds ;;
        "$absent_result") selector=concrete_encodings ;;
    esac
    relation "$claim" "$selector"
    test_archive observation 0
    relation "$claim" "$selector" '[[1,0]]'
    test_archive observation-width 1
    relation "$claim" "$selector" '[[0]]'
    test_archive observation-weight 1
done
for change in 'x0_index = (2/x0_index = (3' 'x0_read ≥ (9/x0_read ≥ (8' 'b0_i : Int/b0_i : Bool'; do
    relation "$(printf '%s' "$observation" | sed "s/$change/")" recursive
    test_archive altered-read 1
done
for change in 'x0_arg = (4/x0_arg = (9' 't0_0 = cr1/t0_0 = cr2' 'isSome t0_0) = false/isSome t0_0) = true'; do
    relation "$(printf '%s' "$absent_result" | sed "s/$change/")" concrete_encodings
    test_archive altered-absence 1
done
relation "$(printf '%s' "$width" | sed 's/≤ (20 :/≤ (19 :/')" function_bounds
test_archive insufficient-width 1
relation "$(printf '%s' "$remainder" | sed 's/% (256 :/% (128 :/')" recursive
test_archive changed-radix 1
relation "$(printf '%s' "$remainder" | sed 's/¬(x0_n = (0 : Int))/(x0_n = (0 : Int))/')" recursive
test_archive empty-remainder 1
definitions=$(printf '%s' "$observation_defs" | sed 's/x0_n < (10/x0_n < (11/')'
'
defs=$(printf '%s' "$definitions" | tagged definitions)
relation "$width" function_bounds
test_archive inconsistent-recurrence 1
echo 'Guarded observations and declared digit count controls passed.'


digit_defs='namespace MakotoPkg


def m_sample.sf_factor (x0_base : Int) (x0_count : Int) : Int :=
  if g0 : (x0_base > (0 : Int)) ∧ (x0_count ≥ (0 : Int)) then (if c1 : x0_count = (0 : Int) then (1 : Int) else (x0_base * (MakotoPkg.m_sample.sf_factor x0_base (x0_count - (1 : Int))))) else (0 : Int)
termination_by (x0_count + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_sample.sf_tokens (x0_data : List Int) (x0_at : Int) (x0_n : Int) (x0_radix : Int) (x0_marker : Int) (x0_value : Int) : Prop :=
  @dite Prop ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ ((((x0_radix > (0 : Int)) ∧ (x0_n ≥ (0 : Int))) ∧ ((0 : Int) ≤ x0_at)) ∧ ((x0_at + x0_n) ≤ (Makoto.Seq.len x0_data)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_n = (0 : Int) then True else (if c2 : (Makoto.Seq.get x0_data x0_at) = (x0_marker + (x0_value % x0_radix)) then (MakotoPkg.m_sample.sf_tokens x0_data (x0_at + (1 : Int)) (x0_n - (1 : Int)) x0_radix x0_marker (x0_value / x0_radix)) else False)) (fun g0 => False)
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

end MakotoPkg
'
definitions=$digit_defs
defs=$(printf '%s' "$definitions" | tagged definitions)
digit_step='∀ (x0_buf : List Int) (x0_pos : Int) (x0_left : Int) (x0_v : Int),\n  (h1 : MakotoPkg.m_sample.sf_tokens x0_buf x0_pos x0_left (7 : Int) (4 : Int) x0_v) →\n  (h2 : ¬(x0_left = (0 : Int))) →\n  MakotoPkg.m_sample.sf_tokens x0_buf (x0_pos + (1 : Int)) (x0_left - (1 : Int)) (7 : Int) (4 : Int) (x0_v / (7 : Int))'
digit_offset='∀ (x0_buf : List Int) (x0_pos : Int) (x0_left : Int) (x0_v : Int),\n  (h1 : MakotoPkg.m_sample.sf_tokens x0_buf x0_pos x0_left (7 : Int) (4 : Int) x0_v) →\n  (h2 : (Makoto.Seq.get x0_buf (x0_pos + x0_left)) = ((4 : Int) + ((x0_v / (MakotoPkg.m_sample.sf_factor (7 : Int) x0_left)) % (7 : Int)))) →\n  (h3 : ((x0_v / (7 : Int)) / (MakotoPkg.m_sample.sf_factor (7 : Int) (x0_left - (1 : Int)))) = (x0_v / (MakotoPkg.m_sample.sf_factor (7 : Int) x0_left))) →\n  (Makoto.Seq.get x0_buf ((x0_pos + (1 : Int)) + (x0_left - (1 : Int)))) = ((4 : Int) + (((x0_v / (7 : Int)) / (MakotoPkg.m_sample.sf_factor (7 : Int) (x0_left - (1 : Int)))) % (7 : Int)))'
relation "$digit_step" recursive_core
test_archive v23-refuses-digit-step 1
mode="archive-replay-v24"
for selector in recursive_core affine; do
    claim=$digit_step
    wrong=affine
    if [ "$selector" = affine ]; then claim=$digit_offset; wrong=recursive_core; fi
    relation "$claim" "$selector"
    test_archive digit-step 0
    relation "$claim" "$wrong"
    test_archive digit-selector 1
    for changed in '[[0]]' '[[1,0]]' '[[1],[1]]'; do
        relation "$claim" "$selector" "$changed"
        test_archive digit-weight 1
    done
done
for change in 'x0_pos + (1/x0_pos + (2' 'x0_left - (1/x0_left - (2' '¬(x0_left = (0/(x0_left = (0' 'x0_v \/ (7/x0_v \/ (8' 'x0_left : Int/x0_left : Bool'; do
    relation "$(printf '%s' "$digit_step" | sed "s/$change/")" recursive_core
    test_archive digit-input 1
done
for change in 'x0_pos + (1/x0_pos + (2' 'x0_pos + x0_left/x0_pos + x0_v' 'h3 : ((x0_v/h3 : ((x0_left'; do
    relation "$(printf '%s' "$digit_offset" | sed "s/$change/")" affine
    test_archive digit-offset 1
done
definitions=$(printf '%s' "$digit_defs" | sed 's/x0_at + (1/x0_at + (2/')'
'
defs=$(printf '%s' "$definitions" | tagged definitions)
relation "$digit_step" recursive_core
test_archive changed-digit-recurrence 1
echo 'Digit recursion and affine read controls passed.'


# A closed numeral comes from an actual enum member and all its aliases.
# An absent option selects exactly its own None branch.
selection_defs='namespace MakotoPkg

inductive m_sample.T_Mode where
  | v_Byte | v_Count
deriving DecidableEq

def m_sample.sf_count (x0_n : Int) : Int :=
  if g0 : x0_n ≥ (0 : Int) then (if c1 : x0_n < (10 : Int) then (1 : Int) else ((1 : Int) + (MakotoPkg.m_sample.sf_count (x0_n / (10 : Int))))) else (0 : Int)
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

end MakotoPkg
'
definitions=$selection_defs
defs=$(printf '%s' "$definitions" | tagged definitions)
measured='∀ (t0_0 : MakotoPkg.m_sample.T_Mode) (t1_0 : MakotoPkg.m_sample.T_Mode) (x0_a : Int) (x0_b : Int) (x0_v : Int),\n  (h1 : t0_0 = MakotoPkg.m_sample.T_Mode.v_Byte) →\n  (h2 : t1_0 = MakotoPkg.m_sample.T_Mode.v_Count) →\n  (h3 : x0_a = (if t0_0 = MakotoPkg.m_sample.T_Mode.v_Byte then (8 : Int) else (MakotoPkg.m_sample.sf_count (900 : Int)))) →\n  (h4 : x0_b = (if t1_0 = MakotoPkg.m_sample.T_Mode.v_Byte then (8 : Int) else (MakotoPkg.m_sample.sf_count (125 : Int)))) →\n  (h5 : x0_v = x0_b) →\n  (x0_a = (8 : Int)) ∧ (x0_v = (3 : Int))'
chosen_arm='∀ (x0_data : List Int) (x1_data : List Int) (x0_value : Option Int) (x1_value : Option Int),\n  (h1 : x0_value = (none : Option Int)) →\n  match x0_value with | some b0_x => (b0_x < (0 : Int)) | none => (x0_data = x0_data)'
relation "$measured" computed
test_archive v24-refuses-measures 1
mode="archive-replay-v25"
for selector in computed contextual; do
    claim=$measured
    if [ "$selector" = contextual ]; then claim=$chosen_arm; fi
    relation "$claim" "$selector"
    test_archive absent-result 0
    for changed in '[[1,0]]' '[[0]]' '[[1],[1]]'; do
        relation "$claim" "$selector" "$changed"
        test_archive absent-result-weight 1
    done
done
for change in 'v_Count/v_Byte' 'v_Count/v_Missing' 'x0_v = x0_b/x0_v = x0_a' 'x0_v = (3/x0_v = (2' '125 : Int/12 : Int'; do
    relation "$(printf '%s' "$measured" | sed "s/$change/")" computed
    test_archive absent-integer 1
done
for change in 'match x0_value/match x1_value' 'x0_data = x0_data/x0_data = x1_data' 'x0_value = (none : Option Int)/x0_value = (some (1 : Int))'; do
    relation "$(printf '%s' "$chosen_arm" | sed "s/$change/")" contextual
    test_archive absent-option 1
done
echo 'Numeric constructor selection and absent option controls passed.'


update_defs='namespace MakotoPkg

def m_test.sf_fill (x0_data : List Int) (x0_n : Int) : List Int :=
  @dite (List Int) (((Makoto.Seq.len x0_data) = (8 : Int)) ∧ (((0 : Int) ≤ x0_n) ∧ (x0_n ≤ (8 : Int)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_n = (0 : Int) then x0_data else (Makoto.Seq.update (MakotoPkg.m_test.sf_fill x0_data (x0_n - (1 : Int))) (x0_n - (1 : Int)) (7 : Int))) (fun g0 => ([] : List Int))
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

end MakotoPkg
'
definitions=$update_defs
defs=$(printf '%s' "$definitions" | tagged definitions)
list_step='∀ (x0_data : List Int) (x1_buf : List Int) (x2_buf : List Int) (x1_i : Int) (x2_i : Int) (t0_0 : Int),\n  (h1 : (Makoto.Seq.len x0_data) = (8 : Int)) →\n  (h2 : ((0 : Int) ≤ x1_i) ∧ (x1_i < (8 : Int))) →\n  (h3 : x2_i = (x1_i + (1 : Int))) →\n  (h4 : t0_0 = x1_i) →\n  (h5 : x2_buf = (Makoto.Seq.update x1_buf t0_0 (7 : Int))) →\n  (h6 : x1_buf = (MakotoPkg.m_test.sf_fill x0_data x1_i)) →\n  x2_buf = (MakotoPkg.m_test.sf_fill x0_data x2_i)'
point_step='∀ (x0_src : List Int) (x1_buf : List Int) (x2_buf : List Int) (x1_i : Int) (x2_i : Int) (t0_0 : Int) (t1_0 : Int),\n  (h1 : x2_i = (x1_i + (1 : Int))) →\n  (h2 : t0_0 = x1_i) →\n  (h3 : ((0 : Int) ≤ t0_0) ∧ (t0_0 < (Makoto.Seq.len x1_buf))) →\n  (h4 : ∀ b1_k : Int, (((0 : Int) ≤ b1_k) ∧ (b1_k < x1_i)) → ((Makoto.Seq.get x1_buf b1_k) = (Makoto.Seq.get x0_src b1_k))) →\n  (h5 : t1_0 = (Makoto.Seq.get x0_src x1_i)) →\n  (h6 : x2_buf = (Makoto.Seq.update x1_buf t0_0 t1_0)) →\n  ∀ b1_k : Int, (((0 : Int) ≤ b1_k) ∧ (b1_k < x2_i)) → ((Makoto.Seq.get x2_buf b1_k) = (Makoto.Seq.get x0_src b1_k))'
relation "$list_step" recursive
test_archive v25-refuses-list-step 1
mode="archive-replay-v26"
for selector in recursive pointwise_store; do
    claim=$list_step
    wrong=pointwise_store
    if [ "$selector" = pointwise_store ]; then claim=$point_step; wrong=recursive; fi
    relation "$claim" "$selector"
    test_archive updated-list 0
    relation "$claim" "$wrong"
    test_archive list-selector 1
    for changed in '[[1,0]]' '[[0]]' '[[1],[1]]'; do
        relation "$claim" "$selector" "$changed"
        test_archive list-weight 1
    done
    for change in 'x1_i + (1/x1_i + (2' 't0_0 = x1_i/t0_0 = x2_i'; do
        relation "$(printf '%s' "$claim" | sed "s/$change/")" "$selector"
        test_archive list-address 1
    done
done
for change in 'h6 : /h6 : (false = true) → ' 't0_0 (7/t0_0 (8' 'x1_i < (8/x1_i ≤ (8'; do
    relation "$(printf '%s' "$list_step" | sed "s/$change/")" recursive
    test_archive list-rule 1
done
for change in 'h4 : /h4 : (false = true) → ' 'x0_src x1_i/x0_src x2_i' 't0_0 < (Makoto/t0_0 ≤ (Makoto'; do
    relation "$(printf '%s' "$point_step" | sed "s/$change/")" pointwise_store
    test_archive pointwise-update 1
done
definitions=$(printf '%s' "$update_defs" | sed 's/(7 : Int)/(8 : Int)/')'
'
defs=$(printf '%s' "$definitions" | tagged definitions)
relation "$list_step" recursive
test_archive changed-list-declaration 1
echo 'Recursive list and pointwise store controls passed.'


# Only a strict subset of the original premises can use this rule.
# The original binder list and order are retained after slicing.
definitions='namespace MakotoPkg

end MakotoPkg
'
defs=$(printf '%s' "$definitions" | tagged definitions)
slice_read='∀ (x0_data : List Int) (x0_unused : Int) (x0_n : Int),\n  (h1 : (0 : Int) ≤ x0_unused) →\n  (h2 : x0_n = (5 : Int)) →\n  (h3 : x0_n ≤ (Makoto.Seq.len x0_data)) →\n  (Makoto.Seq.len x0_data) ≥ (5 : Int)'
relation "$slice_read" sliced
test_archive v26-refuses-slice 1
mode="archive-replay-v27"
relation "$slice_read" sliced
test_archive slice-subset 0
for changed in '[[1,0]]' '[[0]]' '[[1],[1]]'; do
    relation "$slice_read" sliced "$changed"
    test_archive slice-weight 1
done
for change in 'x0_n = (5/x0_n = (4' '≥ (5/≥ (6' '≤ x0_unused/≤ (Makoto.Seq.len x0_data)' '(0 : Int) ≤ x0_unused/x0_unused = (0 : Int)' 'h3 : /h3 : (true = true) ∨ '; do
    relation "$(printf '%s' "$slice_read" | sed "s/$change/")" sliced
    test_archive slice-change 1
done
echo 'Disconnected premise and literal alias controls passed.'


endpoint_defs='namespace MakotoPkg

structure m_test.T_Value where
  f_count : Int
deriving DecidableEq

def m_test.sf_fill (x0_list : List Int) (x0_end : Int) : Prop :=
  (((1 : Int) ≤ x0_end) ∧ (x0_end ≤ (Makoto.Seq.len x0_list))) ∧ (∀ b0_i : Int, (((1 : Int) ≤ b0_i) ∧ (b0_i < x0_end)) → ((Makoto.Seq.get x0_list b0_i) = (7 : Int)))

def m_test.sf_count (x0_value : Int) : Int :=
  x0_value

end MakotoPkg
'
definitions=$endpoint_defs
defs=$(printf '%s' "$definitions" | tagged definitions)
same_read='∀ (x0_buf : List Int) (x1_buf : List Int) (x0_i : Int),\n  (h1 : (0 : Int) ≤ x0_i) →\n  ∀ b0_j : Int, (((0 : Int) ≤ b0_j) ∧ (b0_j < (Makoto.Seq.len x0_buf))) → ((Makoto.Seq.get x0_buf b0_j) = (Makoto.Seq.get x0_buf b0_j))'
next_read='∀ (x0_data : List Int) (x0_at : Int) (x0_end : Int),\n  (h1 : ((0 : Int) ≤ x0_at) ∧ ((x0_at ≤ x0_end) ∧ (x0_end ≤ (Makoto.Seq.len x0_data)))) →\n  (h2 : ¬((MakotoPkg.m_test.sf_count (Makoto.Seq.get x0_data x0_at)) ≤ (0 : Int))) →\n  (h3 : ((x0_at + (1 : Int)) + (MakotoPkg.m_test.sf_count (Makoto.Seq.get x0_data x0_at))) ≤ x0_end) →\n  ((0 : Int) ≤ ((x0_at + (1 : Int)) + (MakotoPkg.m_test.sf_count (Makoto.Seq.get x0_data x0_at)))) ∧ ((((x0_at + (1 : Int)) + (MakotoPkg.m_test.sf_count (Makoto.Seq.get x0_data x0_at))) ≤ x0_end) ∧ (x0_end ≤ (Makoto.Seq.len x0_data)))'
first_slot='∀ (x0_buf : List Int) (x0_end : Int),\n  (h1 : x0_end = (1 : Int)) →\n  (h2 : (1 : Int) ≤ (Makoto.Seq.len x0_buf)) →\n  MakotoPkg.m_test.sf_fill x0_buf x0_end'
integer_arms='∀ (cr0 : Option Int) (t0_0 : Option Int) (x0_a : Int),\n  (h1 : match cr0 with | some b0_v => ((b0_v = x0_a) ∧ ((0 : Int) ≤ x0_a)) | none => (x0_a = (2 : Int))) →\n  (h2 : t0_0 = cr0) →\n  match t0_0 with | some b0_v => (b0_v = x0_a) | none => (x0_a = (2 : Int))'
record_arms='∀ (cr0 : Option MakotoPkg.m_test.T_Value) (t0_0 : Option MakotoPkg.m_test.T_Value) (x0_a : Int),\n  (h1 : match cr0 with | some b0_v => ((true = true) ∧ (b0_v.f_count = x0_a)) | none => (x0_a = (2 : Int))) →\n  (h2 : t0_0 = cr0) →\n  match t0_0 with | some b0_v => (b0_v.f_count = x0_a) | none => (x0_a = (2 : Int))'
relation "$first_slot" focused
test_archive v27-refuses-focused 1
mode="archive-replay-v28"
for claim in "$same_read" "$next_read" "$first_slot" "$integer_arms" "$record_arms"; do
    selector=contextual
    case "$claim" in
        "$first_slot") selector=focused ;;
        "$integer_arms"|"$record_arms") selector=relational ;;
    esac
    relation "$claim" "$selector"
    test_archive endpoint 0
    relation "$claim" "$selector" '[[1,0]]'
    test_archive endpoint-columns 1
    relation "$claim" "$selector" '[[0]]'
    test_archive endpoint-zero 1
done
relation "$(printf '%s' "$same_read" | sed 's/= (Makoto.Seq.get x0_buf/= (Makoto.Seq.get x1_buf/')" contextual
test_archive changed-read 1
relation "$(printf '%s' "$next_read" | sed 's/x0_end ≤ (Makoto.Seq.len x0_data)/x0_end ≤ (999 : Int)/')" contextual
test_archive changed-extent 1
relation "$(printf '%s' "$first_slot" | sed 's/x0_end = (1/x0_end = (2/')" focused
test_archive nonempty-interval 1
for claim in "$integer_arms" "$record_arms"; do
    relation "$(printf '%s' "$claim" | sed 's/t0_0 = cr0/t0_0 = t0_0/')" relational
    test_archive wrong-option 1
    relation "$(printf '%s' "$claim" | sed 's/= (2 : Int))$/= (3 : Int))/')" relational
    test_archive wrong-arm 1
done
echo 'Guarded reads, initial intervals and matched arms passed.'


component_slot() {
    statement "$1" '(1 : Int) < (2 : Int)'
    printf '{"base":"sha256:%s","components":%s,"goal":"sha256:%s","id":"%s","profile":"makoto-linear/%s","translation":"%s","weights":%s}\000' \
        "${6:-$base}" "$2" "${7:-$a}" "${8:-$one}" "${4:-3}" "${5:-components}" "${3:-[[1]]}" > "$d/slots"
    slot "$b" "$two" bounds '[[1]]' >> "$d/slots"
}
definitions='namespace MakotoPkg

structure m_test.T_Record where
  f_value : Int
deriving DecidableEq

def m_test.sf_valid (x0_count : Int) : Prop :=
  (1 : Int) ≤ x0_count

end MakotoPkg
'
defs=$(printf '%s' "$definitions" | tagged definitions)
single_component='["integer_relations"]'
none_claim='∀ (x0_count : Int) (t0_0 : Option MakotoPkg.m_test.T_Record),\n  (h1 : x0_count = (0 : Int)) →\n  (h2 : t0_0 = (none : Option MakotoPkg.m_test.T_Record)) →\n  match t0_0 with | some b0_v => (b0_v.f_value = x0_count) | none => (¬(MakotoPkg.m_test.sf_valid x0_count))'
component_slot "$none_claim" "$single_component"
test_archive v28-refuses-components 1
mode="archive-replay-v29"
test_archive none-leaf 0
grep -q ' components 1 omitted 0$' "$d/out"
for items in '[]' '["bounds"]' '["integer_relations","integer_relations"]' '[ "integer_relations"]'; do
    component_slot "$none_claim" "$items"
    test_archive component-selectors 1
done
for weights in '[[]]' '[[0]]' '[[1,0]]' '[[1],[1]]' '[[01]]'; do
    component_slot "$none_claim" "$single_component" "$weights"
    test_archive component-weight 1
done
component_slot "$none_claim" "$single_component" '[[1]]' 4
test_archive component-edition 1
component_slot "$none_claim" "$single_component" '[[1]]' 3 integer_relations
test_archive component-rule 1
component_slot "$none_claim" "$single_component" '[[1]]' 3 components "$kernel"
test_archive component-base 1
component_slot "$none_claim" "$single_component" '[[1]]' 3 components "$base" "$b"
test_archive component-goal 1
component_slot "$none_claim" "$single_component" '[[1]]' 3 components "$base" "$a" "$two"
test_archive component-id 1
for change in 's/x0_count = (0/x0_count = (1/' 's/t0_0 = (none/t0_0 = (some/' 's/none : Option MakotoPkg.m_test.T_Record/none : Option Int/' 's/¬(MakotoPkg/(MakotoPkg/' 's/\\n  match/\\n  True ∧ match/'; do
    component_slot "$(printf '%s' "$none_claim" | sed "$change")" "$single_component"
    test_archive component-conclusion 1
done
echo 'Single component selector, leaf shape and identity controls passed.'


repeat_defs='namespace MakotoPkg

structure m_test.T_Layout where
  f_cells : List Int
  f_used : Int
deriving DecidableEq

def m_test.sf_layout : MakotoPkg.m_test.T_Layout :=
  ({ f_cells := List.replicate (4097 : Nat) (255 : Int), f_used := (0 : Int) } : MakotoPkg.m_test.T_Layout)

end MakotoPkg
'
repeat_range='∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (4097 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get (MakotoPkg.m_test.sf_layout.f_cells) w0)) ∧ ((Makoto.Seq.get (MakotoPkg.m_test.sf_layout.f_cells) w0) ≤ (255 : Int))))'
repeat_count='((0 : Int) ≤ (MakotoPkg.m_test.sf_layout.f_used)) ∧ ((MakotoPkg.m_test.sf_layout.f_used) ≤ (18446744073709551615 : Int))'
repeat_claim="($repeat_count) ∧ ($repeat_range)"
three_leaves='["bounds","bounds","bounds"]'
three_rows='[[1],[1],[1]]'
definitions=$repeat_defs
defs=$(printf '%s' "$definitions" | tagged definitions)
component_slot "$repeat_claim" "$three_leaves" "$three_rows"
test_archive v29-refuses-bounds-leaves 1
mode="archive-replay-v30"
test_archive folded-count 0
grep -q ' components 1 omitted 0$' "$d/out"
component_slot "$repeat_range" '["bounds","bounds"]' '[[1],[1]]'
test_archive opened-range 0
component_slot "($repeat_range) ∧ ($repeat_range)" '["bounds","bounds","bounds","bounds"]' '[[1],[1],[1],[1]]'
test_archive repeated-range 0
for weights in '[[1],[1]]' '[[1],[1],[1],[1]]' '[[0],[1],[1]]' '[[1],[0],[1]]' '[[1],[1],[0]]' '[[1],[1,0],[1]]' '[[1],[1],[01]]'; do
    component_slot "$repeat_claim" "$three_leaves" "$weights"
    test_archive repeated-leaf-row 1
done
for items in '["bounds","integer_relations","bounds"]' '["bounds","bounds"]' '["bounds","bounds","bounds","bounds"]'; do
    component_slot "$repeat_claim" "$items" "$three_rows"
    test_archive repeated-leaf-order 1
done
component_slot "$repeat_claim" '["bounds","bounds"]' '[[1],[1]]'
test_archive repeated-missing-pair 1
for change in 's/(255 : Int)/(254 : Int)/' 's/4097/4098/' 's/w0) ≤ (255/(0 : Int)) ≤ (255/' 's/18446744073709551615/-1/'; do
    component_slot "$(printf '%s' "$repeat_claim" | sed "$change")" "$three_leaves" "$three_rows"
    test_archive repeated-false-or-unsupported 1
done
for size in 4096 65535 65536; do
    definitions=$(printf '%s' "$repeat_defs" | sed "s/4097/$size/g")
    definitions="$definitions
"
    defs=$(printf '%s' "$definitions" | tagged definitions)
    component_slot "$(printf '%s' "$repeat_claim" | sed "s/4097/$size/g")" "$three_leaves" "$three_rows"
    case $size in
        65535) test_archive largest-repeated-list 0 ;;
        *) test_archive unsupported-list-size 1 ;;
    esac
done
for change in 's/255/256/' 's/f_cells : List Int/f_cells : Int/' 's/f_used : Int/f_used : Bool/' 's/4097/4098/'; do
    definitions=$(printf '%s' "$repeat_defs" | sed "$change")
    definitions="$definitions
"
    defs=$(printf '%s' "$definitions" | tagged definitions)
    component_slot "$repeat_claim" "$three_leaves" "$three_rows"
    test_archive repeated-declaration-mismatch 1
done
echo 'Repeated-list domains, folded leaves and component rows passed.'


cases_defs='namespace MakotoPkg

inductive m_sample.T_Tag where
  | v_A | v_B
deriving DecidableEq

structure m_sample.T_Row where
  f_value : Int
deriving DecidableEq

def m_sample.sf_number (x0_key : Bool) (x0_n : Int) : Prop :=
  x0_n = (if x0_key = true then (9 : Int) else (3 : Int))

end MakotoPkg
'
definitions=$cases_defs
defs=$(printf '%s' "$definitions" | tagged definitions)
read_case='∀ (x0_data : Int) (x0_tag : MakotoPkg.m_sample.T_Tag) (t0_0 : MakotoPkg.m_sample.T_Tag) (t1_0 : Bool) (cr1 : Option MakotoPkg.m_sample.T_Row) (t2_0 : Option MakotoPkg.m_sample.T_Row),\n  (h1 : t0_0 = MakotoPkg.m_sample.T_Tag.v_A) →\n  (h2 : t1_0 = (decide (x0_tag = t0_0))) →\n  (h3 : match cr1 with | some b0_r => (MakotoPkg.m_sample.sf_number t1_0 b0_r.f_value) | none => (¬(MakotoPkg.m_sample.sf_number t1_0 x0_data))) →\n  (h4 : t2_0 = cr1) →\n  match t2_0 with | some b0_r => (MakotoPkg.m_sample.sf_number (Makoto.toBool (x0_tag = MakotoPkg.m_sample.T_Tag.v_A)) b0_r.f_value) | none => (¬(MakotoPkg.m_sample.sf_number (Makoto.toBool (x0_tag = MakotoPkg.m_sample.T_Tag.v_A)) x0_data))'
write_case='∀ (x0_data : List Int) (x0_tag : MakotoPkg.m_sample.T_Tag) (t0_0 : MakotoPkg.m_sample.T_Tag) (t1_0 : Bool) (cr1 : Option Int) (cw1_0 : List Int) (x1_data : List Int) (t2_0 : Option Int),\n  (h1 : t0_0 = MakotoPkg.m_sample.T_Tag.v_A) →\n  (h2 : t1_0 = (decide (x0_tag = t0_0))) →\n  (h3 : match cr1 with | some b0_v => ((b0_v = (if t1_0 = true then (9 : Int) else (3 : Int))) ∧ (MakotoPkg.m_sample.sf_number t1_0 b0_v)) | none => ((cw1_0 = x0_data) ∧ ((if t1_0 = true then (9 : Int) else (3 : Int)) > (Makoto.Seq.len cw1_0)))) →\n  (h4 : x1_data = cw1_0) →\n  (h5 : t2_0 = cr1) →\n  match t2_0 with | some b0_v => (MakotoPkg.m_sample.sf_number (Makoto.toBool (x0_tag = MakotoPkg.m_sample.T_Tag.v_A)) b0_v) | none => ((x1_data = x0_data) ∧ ((if x0_tag = MakotoPkg.m_sample.T_Tag.v_A then (9 : Int) else (3 : Int)) > (Makoto.Seq.len x1_data)))'
read_order='["bounds","bounds","bounds","bounds"]'
write_order='["bounds","bounds","congruence","congruence"]'
case_rows='[[1],[1],[1],[1]]'
component_slot "$read_case" "$read_order" "$case_rows" 3 cases
test_archive v30-refuses-cases 1
mode="archive-replay-v31"
for item in "$read_case" "$write_case"; do
    order=$read_order
    if [ "$item" = "$write_case" ]; then order=$write_order; fi
    component_slot "$item" "$order" "$case_rows" 3 cases
    test_archive ordered-cases 0
    grep -q ' cases 1 omitted 0$' "$d/out"
    component_slot "$item" "$order" "$case_rows"
    test_archive plain-components 1
    component_slot "$item" "$order" '[[1],[1],[1],[1,0]]' 3 cases
    test_archive excess-case-column 1
    component_slot "$item" "$order" '[[1],[1],[1]]' 3 cases
    test_archive missing-case-row 1
    for change in 's/(decide (x0_tag = t0_0))/(decide (x0_tag ≠ t0_0))/' 's/t2_0 = cr1/t2_0 = t2_0/' 's/Tag.v_A/Tag.v_X/g'; do
        component_slot "$(printf '%s' "$item" | sed "$change")" "$order" "$case_rows" 3 cases
        test_archive case-identity 1
    done
done
component_slot "$write_case" '["congruence","congruence","bounds","bounds"]' "$case_rows" 3 cases
test_archive reversed-option-order 1
component_slot "$(printf '%s' "$write_case" | sed 's/(3 : Int)) > (Makoto.Seq.len x1_data)/(2 : Int)) > (Makoto.Seq.len x1_data)/')" "$write_order" "$case_rows" 3 cases
test_archive wrong-final-branch 1
for change in 's/v_A | v_B/v_A | v_A/' 's/v_A | v_B/v_A | v_B | v_C/'; do
    definitions=$(printf '%s' "$cases_defs" | sed "$change")
    definitions="$definitions
"
    defs=$(printf '%s' "$definitions" | tagged definitions)
    component_slot "$read_case" "$read_order" "$case_rows" 3 cases
    test_archive changed-case-count 1
done
echo 'Option and enum case order, aliases and branch controls passed.'


equation_defs='namespace MakotoPkg

def m_sample.sf_shift (x0_value : Int) (x0_n : Int) : Int :=
  x0_value / (Makoto.pow2 x0_n)

def m_sample.sf_mask (x0_a : Int) (x0_b : Int) : Int :=
  Makoto.bor (8 : Nat) false (Makoto.band (8 : Nat) false x0_a (31 : Int)) x0_b

end MakotoPkg
'
definitions=$equation_defs
defs=$(printf '%s' "$definitions" | tagged definitions)
shift_eq='∀ (x0_value : Int) (x0_n : Int) (t0_0 : Int),\n  (h1 : t0_0 = (x0_value / (Makoto.pow2 x0_n))) →\n  t0_0 = (MakotoPkg.m_sample.sf_shift x0_value x0_n)'
mask_eq='∀ (x0_a : Int) (x0_b : Int) (t0_0 : Int) (t1_0 : Int),\n  (h1 : t0_0 = (Makoto.band (8 : Nat) false x0_b (31 : Int))) →\n  (h2 : t1_0 = (Makoto.bor (8 : Nat) false t0_0 x0_a)) →\n  t1_0 = (MakotoPkg.m_sample.sf_mask x0_b x0_a)'
relation "$shift_eq" function_bounds
test_archive v31-refuses-equations 1
mode="archive-replay-v32"
for claim in "$shift_eq" "$mask_eq"; do
    yes_rule=contextual
    no_rule=function_bounds
    if [ "$claim" = "$shift_eq" ]; then yes_rule=function_bounds;no_rule=contextual; fi
    relation "$claim" "$yes_rule"
    test_archive integer-equation 0
    relation "$claim" "$no_rule"
    test_archive different-equation-selector 1
    relation "$claim" "$yes_rule" '[[1],[1]]'
    test_archive equation-branch 1
    relation "$claim" "$yes_rule" '[[1,0]]'
    test_archive equation-columns 1
done
relation "$(printf '%s' "$shift_eq" | sed 's/sf_shift x0_value x0_n/sf_shift x0_n x0_value/')" function_bounds
test_archive swapped-shift-arguments 1
relation "$(printf '%s' "$mask_eq" | sed 's/(31 : Int)/(30 : Int)/')" contextual
test_archive changed-mask 1
relation "$(printf '%s' "$mask_eq" | sed 's/sf_mask x0_b x0_a/sf_mask x0_b/')" contextual
test_archive missing-mask-argument 1
definitions=$(printf '%s' "$equation_defs" | sed 's/pow2 x0_n/pow2 x0_value/')
definitions="$definitions
"
defs=$(printf '%s' "$definitions" | tagged definitions)
relation "$shift_eq" function_bounds
test_archive changed-equation 1
echo 'Integer equation, operator, argument and selector controls passed.'


exit_definitions='namespace MakotoPkg

def m_fold.sf_count (x0_data : List Int) (x0_n : Int) : Int :=
  if c0 : x0_n ≤ (0 : Int) then (0 : Int) else (MakotoPkg.m_fold.sf_count x0_data (x0_n - (1 : Int))) + (1 : Int)
termination_by x0_n.toNat
decreasing_by makoto_decreasing

def m_fold.sf_clear (x0_data : List Int) (x0_n : Int) : List Int :=
  if c0 : x0_n ≤ (0 : Int) then x0_data else Makoto.Seq.update (MakotoPkg.m_fold.sf_clear x0_data (x0_n - (1 : Int))) (x0_n - (1 : Int)) (0 : Int)
termination_by x0_n.toNat
decreasing_by makoto_decreasing

end MakotoPkg
'
definitions=$exit_definitions
defs=$(printf '%s' "$definitions" | tagged definitions)
exit_loop='∀ (x0_data : List Int) (x1_i : Int) (x1_result : Int) (t0_0 : Bool),\n  (h1 : x1_i ≤ (8 : Int)) →\n  (h2 : x1_result = (MakotoPkg.m_fold.sf_count x0_data x1_i)) →\n  (h3 : t0_0 = (decide (x1_i < (8 : Int)))) →\n  (h4 : t0_0 = false) →\n  x1_result = (MakotoPkg.m_fold.sf_count x0_data (8 : Int))'
exit_list=$(printf '%s' "$exit_loop" | sed 's/x1_result : Int/x1_result : List Int/g;s/sf_count/sf_clear/g')
relation "$exit_loop" contextual
test_archive v32-refuses-loop-exit 1
mode="archive-replay-v33"
for claim in "$exit_loop" "$exit_list"; do
    relation "$claim" contextual
    test_archive exact-loop-exit 0
    grep -q ' exits 1 omitted 0$' "$d/out"
    relation "$claim" contextual '[[1,0]]'
    test_archive extra-exit-weight 1
    relation "$claim" contextual '[[1],[1]]'
    test_archive extra-exit-branch 1
    relation "$claim" contextual '[[0]]'
    test_archive zero-exit-weight 1
    relation "$(printf '%s' "$claim" | sed 's/≤ (8 : Int)/≤ (9 : Int)/')" contextual
    test_archive index-can-pass-exit 1
    relation "$(printf '%s' "$claim" | sed 's/< (8 : Int)/< (7 : Int)/')" contextual
    test_archive wrong-exit-guard 1
    relation "$(printf '%s' "$claim" | sed 's/= false/= true/')" contextual
    test_archive taken-exit 1
    relation "$(printf '%s' "$claim" | sed 's/x1_i/x9_z0/g')" contextual
    test_archive captured-exit-argument 1
    relation "$(printf '%s' "$claim" | sed 's/x0_data (8 : Int)/x0_data (7 : Int)/')" contextual
    test_archive different-exit-bound 1
done
relation "$(printf '%s' "$exit_list" | sed 's/x0_data (8 : Int)/x1_result (8 : Int)/')" contextual
test_archive different-exit-list 1
definitions=$exit_definitions$exit_definitions
defs=$(printf '%s' "$definitions" | tagged definitions)
relation "$exit_list" contextual
test_archive ambiguous-exit-declaration 1
definitions=$(printf '%s' "$exit_definitions" | sed 's/x0_n : Int/x0_n : Bool/g')
definitions="$definitions
"
defs=$(printf '%s' "$definitions" | tagged definitions)
relation "$exit_loop" contextual
test_archive mistyped-exit-declaration 1
echo 'Integer and list loop exit controls passed.'


writer_defs='namespace MakotoPkg

def m_sink.sf_frame (x0_old : List Int) (x0_new : List Int) (x0_lo : Int) (x0_hi : Int) : Prop :=
  ((((0 : Int) ≤ x0_lo) ∧ ((x0_lo ≤ x0_hi) ∧ (x0_hi ≤ (Makoto.Seq.len x0_new)))) ∧ ((Makoto.Seq.len x0_old) = (Makoto.Seq.len x0_new))) ∧ (∀ b4_i : Int, (((0 : Int) ≤ b4_i) ∧ (b4_i < (Makoto.Seq.len x0_old))) → (((b4_i < x0_lo) ∨ (b4_i ≥ x0_hi)) → ((Makoto.Seq.get x0_new b4_i) = (Makoto.Seq.get x0_old b4_i))))

def m_sink.sf_power (x0_base : Int) (x0_n : Int) : Int :=
  if c0 : x0_n ≤ (0 : Int) then (1 : Int) else (x0_base * (MakotoPkg.m_sink.sf_power x0_base (x0_n - (1 : Int))))
termination_by x0_n.toNat
decreasing_by makoto_decreasing

def m_sink.sf_placed (x0_data : List Int) (x0_at : Int) (x0_n : Int) (x0_base : Int) (x0_extra : Int) (x0_value : Int) : Prop :=
  if c0 : x0_n ≤ (0 : Int) then True else ((Makoto.Seq.get x0_data x0_at) = (x0_extra + (x0_value % x0_base))) ∧ (MakotoPkg.m_sink.sf_placed x0_data (x0_at + (1 : Int)) (x0_n - (1 : Int)) x0_base x0_extra (x0_value / x0_base))
termination_by x0_n.toNat
decreasing_by makoto_decreasing

end MakotoPkg
'
definitions=$writer_defs
defs=$(printf '%s' "$definitions" | tagged definitions)
writer_exit='∀ (x0_out : List Int) (x0_at : Int) (x0_limit : Int) (x0_value : Int) (x1_out : List Int) (x1_rest : Int) (x1_i : Int) (t0_0 : Bool),\n  (h1 : (x0_limit ≤ (5 : Int)) ∧ (x0_value < (MakotoPkg.m_sink.sf_power (10 : Int) x0_limit))) →\n  (h2 : x1_i ≤ x0_limit) →\n  (h3 : MakotoPkg.m_sink.sf_frame x0_out x1_out x0_at (x0_at + x1_i)) →\n  (h4 : MakotoPkg.m_sink.sf_placed x1_out x0_at x1_i (10 : Int) (48 : Int) x0_value) →\n  (h5 : (MakotoPkg.m_sink.sf_power (10 : Int) x1_i) > (0 : Int)) →\n  (h6 : x1_rest = (x0_value / (MakotoPkg.m_sink.sf_power (10 : Int) x1_i))) →\n  (h7 : t0_0 = (decide (x1_i < x0_limit))) →\n  (h8 : t0_0 = false) →\n  MakotoPkg.m_sink.sf_placed x1_out x0_at x0_limit (10 : Int) (48 : Int) x0_value'
relation "$writer_exit" contextual
test_archive v33-refuses-writer 1
mode="archive-replay-v34"
test_archive writer-exit 0
grep -q ' exits 1 omitted 0$' "$d/out"
for weights in '[[1,0]]' '[[0]]' '[[1],[1]]'; do
    relation "$writer_exit" contextual "$weights"
    test_archive writer-shape 1
done
for edit in 's/x1_i ≤ x0_limit/x1_i ≤ (9 : Int)/' 's/= false/= true/' 's/sf_placed x1_out x0_at x0_limit/sf_placed x0_out x0_at x0_limit/' 's/sf_power (10 : Int) x0_limit/sf_power (9 : Int) x0_limit/' 's/x0_limit (10 : Int)/x0_limit (12 : Int)/' 's/x0_at + x1_i/x0_at + x0_value/' 's/x1_rest/x9_z1/g'; do
    relation "$(printf '%s' "$writer_exit" | sed "$edit")" contextual
    test_archive changed-writer 1
done
for edit in 's/b4_i ≥ x0_hi/b4_i ≥ x0_lo/' 's/x0_n : Int/x0_n : Bool/' 's/termination_by /invalid /'; do
    definitions=$(printf '%s' "$writer_defs" | sed "$edit")
    definitions="$definitions
"
    defs=$(printf '%s' "$definitions" | tagged definitions)
    relation "$writer_exit" contextual
    test_archive changed-writer-declaration 1
done
echo 'Writer predicate, extent and recursive declaration controls passed.'


walk_defs='namespace MakotoPkg

def m_visit.sf_scan (x0_data : List Int) (x0_at : Int) (x0_end : Int) (x0_n : Int) : Prop :=
  True

def m_visit.sf_trailing (x0_lead : Int) : Int :=
  if x0_lead < (224 : Int) then (1 : Int) else (if x0_lead < (240 : Int) then (2 : Int) else (3 : Int))

def m_visit.sf_second_ok (x0_lead : Int) (x0_second : Int) : Prop :=
  (((¬((x0_lead = (224 : Int)) ∧ (x0_second < (160 : Int)))) ∧ (¬((x0_lead = (237 : Int)) ∧ (x0_second ≥ (160 : Int))))) ∧ (¬((x0_lead = (240 : Int)) ∧ (x0_second < (144 : Int))))) ∧ (¬((x0_lead = (244 : Int)) ∧ (x0_second ≥ (144 : Int))))

def m_visit.sf_walk (x0_data : List Int) (x0_at : Int) (x0_end : Int) : Prop :=
  @dite Prop ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ (((0 : Int) ≤ x0_at) ∧ ((x0_at ≤ x0_end) ∧ (x0_end ≤ (Makoto.Seq.len x0_data))))) (Classical.propDecidable _) (fun g0 => if c1 : x0_at = x0_end then True else (let b4_lead : Int := Makoto.Seq.get x0_data x0_at; if c2 : b4_lead < (128 : Int) then (MakotoPkg.m_visit.sf_walk x0_data (x0_at + (1 : Int)) x0_end) else (if c3 : (x0_end - x0_at) ≥ (16 : Int) then (MakotoPkg.m_visit.sf_scan x0_data x0_at x0_end (0 : Int)) else (@dite Prop (if c5 : b4_lead < (194 : Int) then True else (b4_lead > (244 : Int))) (Classical.propDecidable _) (fun c4 => False) (fun c4 => if c6 : (MakotoPkg.m_visit.sf_trailing (Makoto.Seq.get x0_data x0_at)) ≤ (0 : Int) then False else (let b5_stop : Int := (x0_at + (1 : Int)) + (MakotoPkg.m_visit.sf_trailing b4_lead); @dite Prop (@dite Prop (if c9 : b5_stop ≤ x0_end then (MakotoPkg.m_visit.sf_second_ok b4_lead (Makoto.Seq.get x0_data (x0_at + (1 : Int)))) else False) (Classical.propDecidable _) (fun c8 => let m0 : Int := x0_at + (1 : Int); let m1 : Int := b5_stop; ∀ b6_i : Int, if c10 : (m0 ≤ b6_i) ∧ (b6_i < m1) then (let b7_chain : Int := (128 : Int); let b8_chain : Int := Makoto.Seq.get x0_data b6_i; let b9_chain : Int := (191 : Int); if c11 : b7_chain ≤ b8_chain then (b8_chain ≤ b9_chain) else False) else True) (fun c8 => False)) (Classical.propDecidable _) (fun c7 => MakotoPkg.m_visit.sf_walk x0_data b5_stop x0_end) (fun c7 => False))))))) (fun g0 => False)
termination_by ((x0_end - x0_at) + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_visit.sf_accepts (x0_data : List Int) (x0_at : Int) (x0_end : Int) : Prop :=
  (((0 : Int) ≤ x0_at) ∧ ((x0_at ≤ x0_end) ∧ (x0_end ≤ (Makoto.Seq.len x0_data)))) ∧ (MakotoPkg.m_visit.sf_walk x0_data x0_at x0_end)

end MakotoPkg
'
definitions=$walk_defs
defs=$(printf '%s' "$definitions" | tagged definitions)
walk_claim='∀ (x0_data : List Int) (x0_at : Int) (x0_end : Int) (t0_0 : Int) (t1_0 : Bool) (t2_0 : Bool) (t3_0 : Bool) (t2_1 : Bool) (t2_2 : Bool) (x0_pos : Int) (x1_pos : Int) (t4_0 : Bool) (t5_0 : Int) (x0_lead : Int) (t6_0 : Int) (t7_0 : Int) (x2_pos : Int) (t8_0 : Bool) (t9_0 : Int) (t10_0 : Bool) (t13_0 : Bool) (t14_0 : Bool) (t15_0 : Bool) (t14_1 : Bool) (t14_2 : Bool),\n  (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_data)) ∧ (((Makoto.Seq.len x0_data) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))))) →\n  (h2 : ((0 : Int) ≤ x0_at) ∧ (x0_at ≤ (18446744073709551615 : Int))) →\n  (h3 : ((0 : Int) ≤ x0_end) ∧ (x0_end ≤ (18446744073709551615 : Int))) →\n  (h4 : ((0 : Int) ≤ x1_pos) ∧ (x1_pos ≤ (18446744073709551615 : Int))) →\n  (h5 : (x0_at ≤ x1_pos) ∧ ((x1_pos ≤ x0_end) ∧ (x0_end ≤ (Makoto.Seq.len x0_data)))) →\n  (h6 : (MakotoPkg.m_visit.sf_walk x0_data x0_at x0_end) ↔ (MakotoPkg.m_visit.sf_walk x0_data x1_pos x0_end)) →\n  (h7 : t4_0 = (decide (x1_pos < x0_end))) →\n  (h8 : t4_0 = true) →\n  (h9 : t5_0 = x1_pos) →\n  (h10 : x0_lead = (Makoto.Seq.get x0_data t5_0)) →\n  (h11 : t6_0 = x1_pos) →\n  (h12 : t7_0 = (t6_0 + (1 : Int))) →\n  (h13 : x2_pos = t7_0) →\n  (h14 : t8_0 = (decide (x0_lead ≥ (128 : Int)))) →\n  (h15 : t8_0 = true) →\n  (h16 : t9_0 = (x0_end - x2_pos)) →\n  (h17 : t10_0 = (decide (t9_0 ≥ (15 : Int)))) →\n  (h18 : t10_0 = false) →\n  (h19 : t13_0 = (decide (x0_lead < (194 : Int)))) →\n  (h20 : (t13_0 = true) ∨ (t13_0 = false)) →\n  (h21 : (t13_0 = true) → (t14_0 = true)) →\n  (h22 : (t13_0 = false) → (t15_0 = (decide (x0_lead > (244 : Int))))) →\n  (h23 : (t13_0 = false) → (t14_1 = t15_0)) →\n  (h24 : (t13_0 = true) → (t14_2 = t14_0)) →\n  (h25 : (t13_0 = false) → (t14_2 = t14_1)) →\n  (h26 : t14_2 = true) →\n  (false = true) ↔ (MakotoPkg.m_visit.sf_accepts x0_data x0_at x0_end)'
walk_rows='[[1],[1],[1],[1],[1]]'
relation "$walk_claim" recursive "$walk_rows"
test_archive v34-refuses-walk 1
mode="archive-replay-v35"
test_archive walk-domain-and-guards 0
for weights in '[[1]]' '[[1],[1],[1],[1]]' '[[1],[1],[1],[1],[1],[1]]' '[[1],[1],[1],[0],[1]]' '[[1],[1],[1],[1],[1,0]]'; do
    relation "$walk_claim" recursive "$weights"
    test_archive walk-shape 1
done
for edit in 's/x1_pos < x0_end/x1_pos > x0_end/' 's/t14_2 = true/t14_2 = false/' 's/x1_pos x0_end/x0_at x0_end/' 's/(15 : Int)/(14 : Int)/' 's/t9_0 = (x0_end - x2_pos)/t9_0 = (x0_end - x1_pos)/'; do
    relation "$(printf '%s' "$walk_claim" | sed "$edit")" recursive "$walk_rows"
    test_archive altered-walk 1
done
definitions=$(printf '%s' "$walk_defs" | sed 's/(194 : Int)/(193 : Int)/')
definitions="$definitions
"
defs=$(printf '%s' "$definitions" | tagged definitions)
relation "$walk_claim" recursive "$walk_rows"
test_archive altered-walk-definition 1
echo 'Scalar guard, short input and recursive walk controls passed.'


definitions=$walk_defs
defs=$(printf '%s' "$definitions" | tagged definitions)
suffix_step='∀ (x0_data : List Int) (x0_at : Int) (x0_end : Int) (x3_pos : Int) (x0_stop : Int) (x0_byte : Int) (t43_0 : Int) (t44_0 : Int) (x4_pos : Int),\n  (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_data)) ∧ (((Makoto.Seq.len x0_data) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))))) →\n  (h2 : (MakotoPkg.m_visit.sf_walk x0_data x0_at x0_end) ↔ ((∀ b32_i : Int, ((x3_pos ≤ b32_i) ∧ (b32_i < x0_stop)) → (((128 : Int) ≤ (Makoto.Seq.get x0_data b32_i)) ∧ ((Makoto.Seq.get x0_data b32_i) ≤ (191 : Int)))) ∧ (MakotoPkg.m_visit.sf_walk x0_data x0_stop x0_end))) →\n  (h3 : x3_pos < x0_stop) →\n  (h4 : x0_byte = (Makoto.Seq.get x0_data x3_pos)) →\n  (h5 : ((128 : Int) ≤ x0_byte) ∧ (x0_byte ≤ (191 : Int))) →\n  (h6 : t43_0 = x3_pos) →\n  (h7 : t44_0 = (t43_0 + (1 : Int))) →\n  (h8 : x4_pos = t44_0) →\n  (MakotoPkg.m_visit.sf_walk x0_data x0_at x0_end) ↔ ((∀ b32_i : Int, ((x4_pos ≤ b32_i) ∧ (b32_i < x0_stop)) → (((128 : Int) ≤ (Makoto.Seq.get x0_data b32_i)) ∧ ((Makoto.Seq.get x0_data b32_i) ≤ (191 : Int)))) ∧ (MakotoPkg.m_visit.sf_walk x0_data x0_stop x0_end))'
suffix_bad='∀ (x0_data : List Int) (x0_at : Int) (x0_end : Int) (x3_pos : Int) (x0_stop : Int) (x0_byte : Int) (t43_0 : Int) (t44_0 : Int) (x4_pos : Int),\n  (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_data)) ∧ (((Makoto.Seq.len x0_data) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))))) →\n  (h2 : (MakotoPkg.m_visit.sf_walk x0_data x0_at x0_end) ↔ ((∀ b32_i : Int, ((x3_pos ≤ b32_i) ∧ (b32_i < x0_stop)) → (((128 : Int) ≤ (Makoto.Seq.get x0_data b32_i)) ∧ ((Makoto.Seq.get x0_data b32_i) ≤ (191 : Int)))) ∧ (MakotoPkg.m_visit.sf_walk x0_data x0_stop x0_end))) →\n  (h3 : x3_pos < x0_stop) →\n  (h4 : x0_byte = (Makoto.Seq.get x0_data x3_pos)) →\n  (h5 : x0_byte < (128 : Int)) →\n  (false = true) ↔ (MakotoPkg.m_visit.sf_accepts x0_data x0_at x0_end)'
relation "$suffix_step" recursive '[[1],[1]]'
test_archive v35-refuses-suffix 1
mode="archive-replay-v36"
test_archive checked-suffix 0
for weights in '[[1]]' '[[1],[1],[1]]' '[[1,0],[1]]' '[[1],[0]]'; do
    relation "$suffix_step" recursive "$weights"
    test_archive suffix-shape 1
done
for edit in 's/t43_0 + (1 : Int)/t43_0 + (2 : Int)/' 's/(191 : Int))/(192 : Int))/' 's/x4_pos ≤ b32_i/x0_at ≤ b32_i/' 's/x0_byte ≤ (191 : Int)/x0_byte ≤ (192 : Int)/' 's/get x0_data x3_pos/get x0_data x0_at/'; do
    relation "$(printf '%s' "$suffix_step" | sed "$edit")" recursive '[[1],[1]]'
    test_archive different-suffix 1
done
relation "$suffix_bad" recursive
test_archive refuted-suffix 0
relation "$suffix_bad" recursive '[[1],[1]]'
test_archive extra-refutation 1
relation "$(printf '%s' "$suffix_bad" | sed 's/x0_byte < (128 : Int)/x0_byte < (192 : Int)/')" recursive
test_archive plausible-suffix-byte 1
relation "$(printf '%s' "$suffix_bad" | sed 's/x3_pos < x0_stop/x3_pos ≤ x0_stop/')" recursive
test_archive endpoint-outside-suffix 1
echo 'Two-sided interval, advancing suffix and out-of-range byte controls passed.'


validate_defs='namespace MakotoPkg

def m_code.sf_pass (x0_a : Int) (x0_b : Int) : Prop :=
  (((Makoto.band (64 : Nat) false x0_a (4 : Int)) = (0 : Int)) → True) ∧ ((¬((Makoto.band (64 : Nat) false x0_a (4 : Int)) = (0 : Int))) → ((Makoto.bxor (64 : Nat) false x0_b (if (Makoto.band (64 : Nat) false x0_a (2 : Int)) = (0 : Int) then (0 : Int) else (Makoto.bor (64 : Nat) false x0_a (16 : Int)))) = (0 : Int)))

end MakotoPkg
'
definitions=$validate_defs
defs=$(printf '%s' "$definitions" | tagged definitions)
validate_prefix='∀ (x0_x : Int) (x0_y : Int) (t0_0 : Int) (t1_0 : Bool) (t2_0 : Int) (t3_0 : Bool) (t4_0 : Int) (t4_1 : Int) (t4_2 : Int) (t5_0 : Int) (t6_0 : Bool),\n  (h1 : t0_0 = (Makoto.band (64 : Nat) false x0_x (4 : Int))) →\n  (h2 : t1_0 = (decide (t0_0 = (0 : Int)))) →\n  '
validate_terms='(MakotoPkg.m_code.sf_pass x0_x x0_y)'
validate_quick="$validate_prefix"'(h3 : t1_0 = true) →\n  (true = true) ↔ '"$validate_terms"
validate_join="$validate_prefix"'(h3 : t1_0 = false) →\n  (h4 : t2_0 = (Makoto.band (64 : Nat) false x0_x (2 : Int))) →\n  (h5 : t3_0 = (decide (t2_0 = (0 : Int)))) →\n  (h6 : (t3_0 = true) → (t4_0 = (0 : Int))) →\n  (h7 : (t3_0 = false) → (t4_1 = (Makoto.bor (64 : Nat) false x0_x (16 : Int)))) →\n  (h8 : (t3_0 = true) → (t4_2 = t4_0)) →\n  (h9 : (t3_0 = false) → (t4_2 = t4_1)) →\n  (h10 : t5_0 = (Makoto.bxor (64 : Nat) false x0_y t4_2)) →\n  (h11 : t6_0 = (decide (t5_0 = (0 : Int)))) →\n  (t6_0 = true) ↔ '"$validate_terms"
relation "$validate_quick" recursive
test_archive v36-refuses-validation 1
mode="archive-replay-v37"
for claim in "$validate_quick" "$validate_join"; do
    relation "$claim" recursive
    test_archive typed-validation 0
    relation "$claim" recursive '[[1],[1]]'
    test_archive validation-two-branches 1
    relation "$claim" recursive '[[1,0]]'
    test_archive validation-extra-column 1
    relation "$(printf '%s' "$claim" | sed 's/(4 : Int)/(8 : Int)/')" recursive
    test_archive wrong-validation-mask 1
done
for edit in 's/t4_2 = t4_1/t4_2 = t4_0/' 's/(16 : Int)/(15 : Int)/' 's/t1_0 = false/t1_0 = true/' 's/h8 : (t3_0 = true/h8 : (t3_0 = false/'; do
    relation "$(printf '%s' "$validate_join" | sed "$edit")" recursive
    test_archive altered-validation-arm 1
done
definitions=$(printf '%s' "$validate_defs" | sed 's/then (0 : Int)/then (1 : Int)/')
definitions="$definitions
"
defs=$(printf '%s' "$definitions" | tagged definitions)
relation "$validate_join" recursive
test_archive changed-validation-branch 1
echo 'Predicate flag, short-circuit and guarded arm controls passed.'


stride_defs='namespace MakotoPkg

def m_blocks.sf_check (x0_word : Int) (x0_carry : Int) : Prop :=
  x0_word = x0_carry

def m_blocks.sf_chunk (x0_list : List Int) (x0_index : Int) : Int :=
  Makoto.bor (64 : Nat) false (Makoto.bor (64 : Nat) false (Makoto.bor (64 : Nat) false (Makoto.bor (64 : Nat) false (Makoto.bor (64 : Nat) false (Makoto.bor (64 : Nat) false (Makoto.bor (64 : Nat) false (Makoto.Seq.get x0_list x0_index) (((Makoto.Seq.get x0_list (x0_index + (1 : Int))) * (256 : Int)) % (18446744073709551616 : Int))) (((Makoto.Seq.get x0_list (x0_index + (2 : Int))) * (65536 : Int)) % (18446744073709551616 : Int))) (((Makoto.Seq.get x0_list (x0_index + (3 : Int))) * (16777216 : Int)) % (18446744073709551616 : Int))) (((Makoto.Seq.get x0_list (x0_index + (4 : Int))) * (4294967296 : Int)) % (18446744073709551616 : Int))) (((Makoto.Seq.get x0_list (x0_index + (5 : Int))) * (1099511627776 : Int)) % (18446744073709551616 : Int))) (((Makoto.Seq.get x0_list (x0_index + (6 : Int))) * (281474976710656 : Int)) % (18446744073709551616 : Int))) (((Makoto.Seq.get x0_list (x0_index + (7 : Int))) * (72057594037927936 : Int)) % (18446744073709551616 : Int))

def m_blocks.sf_suffix (x0_list : List Int) (x0_index : Int) (x0_end : Int) : Int :=
  @dite Int ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_list)) → (((0 : Int) ≤ (Makoto.Seq.get x0_list w0)) ∧ ((Makoto.Seq.get x0_list w0) ≤ (255 : Int))))) ∧ (((0 : Int) ≤ x0_index) ∧ ((x0_index ≤ x0_end) ∧ (x0_end ≤ (Makoto.Seq.len x0_list))))) (Classical.propDecidable _) (fun g0 => if c1 : x0_index = x0_end then (0 : Int) else (Makoto.bor (64 : Nat) false (((MakotoPkg.m_blocks.sf_suffix x0_list (x0_index + (1 : Int)) x0_end) * (256 : Int)) % (18446744073709551616 : Int)) (Makoto.Seq.get x0_list x0_index))) (fun g0 => (0 : Int))
termination_by ((x0_end - x0_index) + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_blocks.sf_chunks (x0_list : List Int) (x0_index : Int) (x0_end : Int) (x0_previous : Int) : Prop :=
  @dite Prop (((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_list)) → (((0 : Int) ≤ (Makoto.Seq.get x0_list w0)) ∧ ((Makoto.Seq.get x0_list w0) ≤ (255 : Int))))) ∧ (((0 : Int) ≤ x0_previous) ∧ (x0_previous ≤ (18446744073709551615 : Int)))) ∧ (((0 : Int) ≤ x0_index) ∧ ((x0_index ≤ x0_end) ∧ (x0_end ≤ (Makoto.Seq.len x0_list))))) (Classical.propDecidable _) (fun g0 => if c1 : (x0_end - x0_index) < (8 : Int) then (MakotoPkg.m_blocks.sf_check (MakotoPkg.m_blocks.sf_suffix x0_list x0_index x0_end) x0_previous) else (let b4_word : Int := MakotoPkg.m_blocks.sf_chunk x0_list x0_index; @dite Prop (MakotoPkg.m_blocks.sf_check b4_word x0_previous) (Classical.propDecidable _) (fun c2 => MakotoPkg.m_blocks.sf_chunks x0_list (x0_index + (8 : Int)) x0_end b4_word) (fun c2 => False))) (fun g0 => False)
termination_by ((x0_end - x0_index) + (1 : Int)).toNat
decreasing_by makoto_decreasing

end MakotoPkg
'
definitions=$stride_defs
defs=$(printf '%s' "$definitions" | tagged definitions)
stride_prefix='∀ (x0_s : List Int) (x0_a : Int) (x0_n : Int) (x0_p : Int) (x0_v : Int) (x0_w : Int) (x0_i : Int) (x0_j : Int) (x0_next : Int) (x0_c : Int) (x0_last : Int) (cr3 : Bool) (x0_ans : Bool) (x0_bad : Bool) (x0_gap : Int) (x0_whole : Bool),\n  (h1 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_s)) → (((0 : Int) ≤ (Makoto.Seq.get x0_s w0)) ∧ ((Makoto.Seq.get x0_s w0) ≤ (255 : Int))))) →\n  (h2 : (MakotoPkg.m_blocks.sf_chunks x0_s x0_a x0_n (0 : Int)) ↔ (MakotoPkg.m_blocks.sf_chunks x0_s x0_p x0_n x0_c)) →\n  (h3 : ((0 : Int) ≤ x0_p) ∧ (x0_p ≤ (18446744073709551615 : Int))) →\n  (h4 : ((0 : Int) ≤ x0_c) ∧ (x0_c ≤ (18446744073709551615 : Int))) →\n  (h5 : (x0_a ≤ x0_p) ∧ ((x0_p ≤ x0_n) ∧ (x0_n ≤ (Makoto.Seq.len x0_s)))) →\n  (h6 : x0_v = (Makoto.bor (64 : Nat) false (Makoto.bor (64 : Nat) false (Makoto.bor (64 : Nat) false (Makoto.bor (64 : Nat) false (Makoto.bor (64 : Nat) false (Makoto.bor (64 : Nat) false (Makoto.bor (64 : Nat) false (Makoto.Seq.get x0_s x0_p) (((Makoto.Seq.get x0_s (x0_p + (1 : Int))) * (256 : Int)) % (18446744073709551616 : Int))) (((Makoto.Seq.get x0_s (x0_p + (2 : Int))) * (65536 : Int)) % (18446744073709551616 : Int))) (((Makoto.Seq.get x0_s (x0_p + (3 : Int))) * (16777216 : Int)) % (18446744073709551616 : Int))) (((Makoto.Seq.get x0_s (x0_p + (4 : Int))) * (4294967296 : Int)) % (18446744073709551616 : Int))) (((Makoto.Seq.get x0_s (x0_p + (5 : Int))) * (1099511627776 : Int)) % (18446744073709551616 : Int))) (((Makoto.Seq.get x0_s (x0_p + (6 : Int))) * (281474976710656 : Int)) % (18446744073709551616 : Int))) (((Makoto.Seq.get x0_s (x0_p + (7 : Int))) * (72057594037927936 : Int)) % (18446744073709551616 : Int)))) →\n  (h7 : x0_w = x0_v) →\n  (h8 : (cr3 = true) ↔ (MakotoPkg.m_blocks.sf_check x0_w x0_c)) →\n  (h9 : x0_ans = cr3) →\n  (h10 : x0_bad = (!x0_ans)) →\n  (h11 : x0_gap = (x0_n - x0_p)) →\n  (h12 : x0_whole = (decide (x0_gap ≥ (8 : Int)))) →\n  (h13 : x0_whole = true) →\n'
stride_stop="$stride_prefix"'  (h14 : x0_bad = true) →\n  ((x0_a ≤ x0_n) ∧ (x0_n ≤ (Makoto.Seq.len x0_s))) → ((false = true) ↔ (MakotoPkg.m_blocks.sf_chunks x0_s x0_a x0_n (0 : Int)))'
stride_step="$stride_prefix"'  (h14 : x0_bad = false) →\n  (h15 : x0_last = x0_w) →\n  (h16 : x0_next = (x0_p + (8 : Int))) →\n  (MakotoPkg.m_blocks.sf_chunks x0_s x0_a x0_n (0 : Int)) ↔ (MakotoPkg.m_blocks.sf_chunks x0_s x0_next x0_n x0_last)'
stride_weights='[[1],[1],[1],[1],[1],[1]]'
relation "$stride_step" recursive "$stride_weights"
test_archive v37-refuses-strides 1
mode="archive-replay-v38"
for claim in "$stride_stop" "$stride_step"; do
    relation "$claim" recursive "$stride_weights"
    test_archive exact-stride 0
    for weights in '[[1]]' '[[1],[1],[1],[1],[1]]' '[[1],[1],[1],[1],[1],[1],[1]]' '[[1],[0],[1],[1],[1],[1]]'; do
        relation "$claim" recursive "$weights"
        test_archive stride-width 1
    done
    for edit in 's/x0_whole = true/x0_whole = false/' 's/x0_gap ≥ (8 : Int)/x0_gap ≥ (7 : Int)/' 's/x0_w = x0_v/x0_w = x0_p/' 's/(!x0_ans)/x0_ans/' 's/x0_c ≤ (18446744073709551615 : Int)/x0_p ≤ (18446744073709551615 : Int)/'; do
        relation "$(printf '%s' "$claim" | sed "$edit")" recursive "$stride_weights"
        test_archive altered-stride 1
    done
done
relation "$(printf '%s' "$stride_step" | sed 's/x0_next = (x0_p + (8 : Int))/x0_next = (x0_p + (7 : Int))/')" recursive "$stride_weights"
test_archive short-stride 1
definitions=$(printf '%s' "$stride_defs" | sed 's/(65536 : Int)/(65535 : Int)/')
definitions="$definitions
"
defs=$(printf '%s' "$definitions" | tagged definitions)
relation "$stride_step" recursive "$stride_weights"
test_archive different-word-assembly 1
echo 'Recursive block guard, carry and stride controls passed.'


inverse_defs='namespace MakotoPkg

def m_join.sf_bulk (x0_s : List Int) (x0_p : Int) (x0_r : Int) (x0_c : Int) : Prop :=
  x0_c = (0 : Int)

def m_join.sf_follow (x0_a : Int) (x0_b : Int) : Prop :=
  (((¬((x0_a = (224 : Int)) ∧ (x0_b < (160 : Int)))) ∧ (¬((x0_a = (237 : Int)) ∧ (x0_b ≥ (160 : Int))))) ∧ (¬((x0_a = (240 : Int)) ∧ (x0_b < (144 : Int))))) ∧ (¬((x0_a = (244 : Int)) ∧ (x0_b ≥ (144 : Int))))

def m_join.sf_need (x0_lead : Int) : Int :=
  if x0_lead < (224 : Int) then (1 : Int) else (if x0_lead < (240 : Int) then (2 : Int) else (3 : Int))

def m_join.sf_step (x0_buf : List Int) (x0_i : Int) (x0_cap : Int) : Prop :=
  @dite Prop ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_buf)) → (((0 : Int) ≤ (Makoto.Seq.get x0_buf w0)) ∧ ((Makoto.Seq.get x0_buf w0) ≤ (255 : Int))))) ∧ (((0 : Int) ≤ x0_i) ∧ ((x0_i ≤ x0_cap) ∧ (x0_cap ≤ (Makoto.Seq.len x0_buf))))) (Classical.propDecidable _) (fun g0 => if c1 : x0_i = x0_cap then True else (let b4_lead : Int := Makoto.Seq.get x0_buf x0_i; if c2 : b4_lead < (128 : Int) then (MakotoPkg.m_join.sf_step x0_buf (x0_i + (1 : Int)) x0_cap) else (if c3 : (x0_cap - x0_i) ≥ (16 : Int) then (MakotoPkg.m_join.sf_bulk x0_buf x0_i x0_cap (0 : Int)) else (@dite Prop (if c5 : b4_lead < (194 : Int) then True else (b4_lead > (244 : Int))) (Classical.propDecidable _) (fun c4 => False) (fun c4 => if c6 : (MakotoPkg.m_join.sf_need (Makoto.Seq.get x0_buf x0_i)) ≤ (0 : Int) then False else (let b5_stop : Int := (x0_i + (1 : Int)) + (MakotoPkg.m_join.sf_need b4_lead); @dite Prop (@dite Prop (if c9 : b5_stop ≤ x0_cap then (MakotoPkg.m_join.sf_follow b4_lead (Makoto.Seq.get x0_buf (x0_i + (1 : Int)))) else False) (Classical.propDecidable _) (fun c8 => let m0 : Int := x0_i + (1 : Int); let m1 : Int := b5_stop; ∀ b6_i : Int, if c10 : (m0 ≤ b6_i) ∧ (b6_i < m1) then (let b7_chain : Int := (128 : Int); let b8_chain : Int := Makoto.Seq.get x0_buf b6_i; let b9_chain : Int := (191 : Int); if c11 : b7_chain ≤ b8_chain then (b8_chain ≤ b9_chain) else False) else True) (fun c8 => False)) (Classical.propDecidable _) (fun c7 => MakotoPkg.m_join.sf_step x0_buf b5_stop x0_cap) (fun c7 => False))))))) (fun g0 => False)
termination_by ((x0_cap - x0_i) + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_join.sf_ok (x0_buf : List Int) (x0_i : Int) (x0_cap : Int) : Prop :=
  (((0 : Int) ≤ x0_i) ∧ ((x0_i ≤ x0_cap) ∧ (x0_cap ≤ (Makoto.Seq.len x0_buf)))) ∧ (MakotoPkg.m_join.sf_step x0_buf x0_i x0_cap)

def m_join.sf_two (x0_first : Int) (x0_second : Int) : Prop :=
  ((x0_first < (128 : Int)) ∧ (x0_second < (128 : Int))) ∨ ((((194 : Int) ≤ x0_first) ∧ (x0_first ≤ (223 : Int))) ∧ (((128 : Int) ≤ x0_second) ∧ (x0_second ≤ (191 : Int))))

end MakotoPkg
'
definitions=$inverse_defs
defs=$(printf '%s' "$definitions" | tagged definitions)
inverse_claim='∀ (x0_s : List Int) (x0_a : Int) (x0_n : Int) (x0_p : Int) (x0_v : Int) (x0_j : Int) (x0_lim : Int) (x0_next : Int) (x0_i : Int) (x0_flag : Bool),\n  (h1 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_s)) → (((0 : Int) ≤ (Makoto.Seq.get x0_s w0)) ∧ ((Makoto.Seq.get x0_s w0) ≤ (255 : Int))))) →\n  (h2 : (MakotoPkg.m_join.sf_step x0_s x0_a x0_n) ↔ (MakotoPkg.m_join.sf_step x0_s x0_i x0_n)) →\n  (h3 : (x0_i = (x0_a + (1 : Int))) → ((Makoto.Seq.get x0_s x0_a) < (128 : Int))) →\n  (h4 : ((0 : Int) ≤ x0_i) ∧ ((x0_i < x0_n) ∧ (x0_n ≤ (Makoto.Seq.len x0_s)))) →\n  (h5 : x0_j = x0_i) →\n  (h6 : x0_v = (Makoto.Seq.get x0_s x0_j)) →\n  (h7 : (x0_flag = true) → ((MakotoPkg.m_join.sf_step x0_s x0_a x0_n) ↔ ((∀ b3_j : Int, ((x0_p ≤ b3_j) ∧ (b3_j < x0_lim)) → (((128 : Int) ≤ (Makoto.Seq.get x0_s b3_j)) ∧ ((Makoto.Seq.get x0_s b3_j) ≤ (191 : Int)))) ∧ (MakotoPkg.m_join.sf_step x0_s x0_lim x0_n)))) →\n  (h8 : (x0_flag = true) → ((x0_n = (x0_a + (2 : Int))) → (((((194 : Int) ≤ (Makoto.Seq.get x0_s x0_a)) ∧ ((Makoto.Seq.get x0_s x0_a) ≤ (223 : Int))) ∧ (x0_lim = x0_n)) ∧ ((x0_p = x0_lim) → (((128 : Int) ≤ (Makoto.Seq.get x0_s (x0_a + (1 : Int)))) ∧ ((Makoto.Seq.get x0_s (x0_a + (1 : Int))) ≤ (191 : Int))))))) →\n  (h9 : (x0_flag = true) → (x0_p = x0_lim)) →\n  (h10 : (x0_flag = true) → (x0_next = x0_lim)) →\n  (h11 : (x0_flag = false) → (x0_next = (x0_i + (1 : Int)))) →\n  (h12 : (x0_flag = false) → (x0_v < (128 : Int))) →\n  ((x0_n = (x0_a + (2 : Int))) ∧ (x0_next = x0_n)) → (MakotoPkg.m_join.sf_two (Makoto.Seq.get x0_s x0_a) (Makoto.Seq.get x0_s (x0_a + (1 : Int))))'
inverse_leaf='["integer_relations"]'
component_slot "$inverse_claim" "$inverse_leaf" '[[1]]' 3 inverted_cases
test_archive v38-refuses-inversion 1
mode="archive-replay-v39"
test_archive exact-inversion 0
for leaf in '[]' '["bounds"]' '["integer_relations","integer_relations"]'; do
    component_slot "$inverse_claim" "$leaf" '[[1]]' 3 inverted_cases
    test_archive inverted-components 1
done
for weights in '[[0]]' '[[1,1]]' '[[1],[1]]' '[[1],]'; do
    component_slot "$inverse_claim" "$inverse_leaf" "$weights" 3 inverted_cases
    test_archive inverted-width 1
done
for tag in components cases; do
    component_slot "$inverse_claim" "$inverse_leaf" '[[1]]' 3 "$tag"
    test_archive inverted-selector 1
done
for edit in 's/x0_v < (128 : Int)/x0_v < (129 : Int)/' 's/x0_flag = true) → ((x0_n/x0_flag = false) → ((x0_n/' 's/x0_p = x0_lim/x0_p < x0_lim/g' 's/x0_next = x0_n/x0_next = x0_a/' 's/(194 : Int)/(193 : Int)/'; do
    altered=$(printf '%s' "$inverse_claim" | sed "$edit")
    [ "$altered" != "$inverse_claim" ]
    component_slot "$altered" "$inverse_leaf" '[[1]]' 3 inverted_cases
    test_archive inverted-join 1
done
definitions=$(printf '%s' "$inverse_defs" | sed 's/x0_second ≤ (191 : Int)/x0_second ≤ (190 : Int)/')
definitions="$definitions
"
defs=$(printf '%s' "$definitions" | tagged definitions)
component_slot "$inverse_claim" "$inverse_leaf" '[[1]]' 3 inverted_cases
test_archive inverted-equation 1
echo 'Inverted predicate, SSA join and singleton leaf controls passed.'


alignment_defs='namespace MakotoPkg

inductive m_alignment.T_Kind where
  | v_Packed | v_Other
deriving DecidableEq
instance : Inhabited MakotoPkg.m_alignment.T_Kind := ⟨MakotoPkg.m_alignment.T_Kind.v_Packed⟩

def m_offset.sf_start (x0_kind : MakotoPkg.m_alignment.T_Kind) (x0_a : Int) : Int :=
  if (x0_a = (0 : Int)) ∨ ((Makoto.band (64 : Nat) false x0_a ((x0_a - (1 : Int)) % (18446744073709551616 : Int))) ≠ (0 : Int)) then (0 : Int) else (if (x0_kind = MakotoPkg.m_alignment.T_Kind.v_Packed) ∨ (x0_a ≤ (8 : Int)) then (40 : Int) else (if x0_a = (16 : Int) then (48 : Int) else (if x0_a = (32 : Int) then (64 : Int) else x0_a)))

end MakotoPkg
'
definitions=$alignment_defs
defs=$(printf '%s' "$definitions" | tagged definitions)
alignment_leaf='["integer_relations"]'
alignment_invalid='∀ (x0_layout : MakotoPkg.m_alignment.T_Kind) (x0_n : Int) (x0_zero : Bool) (x0_p : Int) (x0_mask : Int) (x0_bad : Bool) (x0_entry : MakotoPkg.m_alignment.T_Kind) (x0_kind : Bool) (x0_small : Bool) (x0_ret : Int) (x0_other : Int),\n  (h1 : x0_zero = (decide (x0_n = (0 : Int)))) →\n  (h2 : (x0_zero = false) → (x0_p = (x0_n - (1 : Int)))) →\n  (h3 : (x0_zero = false) → (x0_mask = (Makoto.band (64 : Nat) false x0_n x0_p))) →\n  (h4 : (x0_zero = false) → (x0_bad = (decide (x0_mask ≠ (0 : Int))))) →\n  (h5 : (x0_zero = true) ∨ (x0_bad = true)) →\n  (0 : Int) = (MakotoPkg.m_offset.sf_start x0_layout x0_n)'
alignment_flat='∀ (x0_layout : MakotoPkg.m_alignment.T_Kind) (x0_n : Int) (x0_zero : Bool) (x0_p : Int) (x0_mask : Int) (x0_bad : Bool) (x0_entry : MakotoPkg.m_alignment.T_Kind) (x0_kind : Bool) (x0_small : Bool) (x0_ret : Int) (x0_other : Int),\n  (h1 : x0_zero = (decide (x0_n = (0 : Int)))) →\n  (h2 : (x0_zero = false) → (x0_p = (x0_n - (1 : Int)))) →\n  (h3 : (x0_zero = false) → (x0_mask = (Makoto.band (64 : Nat) false x0_n x0_p))) →\n  (h4 : (x0_zero = false) → (x0_bad = (decide (x0_mask ≠ (0 : Int))))) →\n  (h5 : (x0_zero = false) ∧ (x0_bad = false)) →\n  (h6 : x0_entry = MakotoPkg.m_alignment.T_Kind.v_Packed) →\n  (h7 : x0_kind = (decide (x0_layout = x0_entry))) →\n  (h8 : (x0_kind = false) → (x0_small = (decide (x0_n ≤ (8 : Int))))) →\n  (h9 : (x0_kind = true) ∨ (x0_small = true)) →\n  (40 : Int) = (MakotoPkg.m_offset.sf_start x0_layout x0_n)'
alignment_rounded='∀ (x0_layout : MakotoPkg.m_alignment.T_Kind) (x0_n : Int) (x0_zero : Bool) (x0_p : Int) (x0_mask : Int) (x0_bad : Bool) (x0_entry : MakotoPkg.m_alignment.T_Kind) (x0_kind : Bool) (x0_small : Bool) (x0_ret : Int) (x0_other : Int),\n  (h1 : x0_zero = (decide (x0_n = (0 : Int)))) →\n  (h2 : (x0_zero = false) → (x0_p = (x0_n - (1 : Int)))) →\n  (h3 : (x0_zero = false) → (x0_mask = (Makoto.band (64 : Nat) false x0_n x0_p))) →\n  (h4 : (x0_zero = false) → (x0_bad = (decide (x0_mask ≠ (0 : Int))))) →\n  (h5 : (x0_zero = false) ∧ (x0_bad = false)) →\n  (h6 : x0_entry = MakotoPkg.m_alignment.T_Kind.v_Packed) →\n  (h7 : x0_kind = (decide (x0_layout = x0_entry))) →\n  (h8 : (x0_kind = false) → (x0_small = (decide (x0_n ≤ (8 : Int))))) →\n  (h9 : (x0_kind = false) ∧ (x0_small = false)) →\n  (h10 : (x0_n = (16 : Int)) → (x0_ret = (48 : Int))) →\n  (h11 : (x0_n = (32 : Int)) → (x0_ret = (64 : Int))) →\n  (h12 : ((x0_n ≠ (16 : Int)) ∧ (x0_n ≠ (32 : Int))) → (x0_ret = x0_n)) →\n  x0_ret = (MakotoPkg.m_offset.sf_start x0_layout x0_n)'

component_slot "$alignment_invalid" "$alignment_leaf"
test_archive v39-refuses-alignment 1
mode="archive-replay-v40"
for claim in "$alignment_invalid" "$alignment_flat" "$alignment_rounded"; do
    component_slot "$claim" "$alignment_leaf"
    test_archive integer-alignment 0
    for leaf in '[]' '["integer_relations","bounds"]' '["bounds"]'; do
        component_slot "$claim" "$leaf"
        test_archive alignment-components 1
    done
    component_slot "$claim" "$alignment_leaf" '[[1,0]]'
    test_archive alignment-width 1
    component_slot "$claim" "$alignment_leaf" '[[1]]' 3 inverted_cases
    test_archive alignment-translation 1
    for edit in 's/(64 : Nat)/(32 : Nat)/' 's/x0_n - (1 : Int)/x0_n - (2 : Int)/' 's/false x0_n x0_p/false x0_n x0_other/' 's/offset.sf_start x0_layout x0_n/offset.sf_start x0_layout x0_other/'; do
        altered=$(printf '%s' "$claim" | sed "$edit")
        [ "$altered" != "$claim" ]
        component_slot "$altered" "$alignment_leaf"
        test_archive alignment-test 1
    done
done
component_slot "$(printf '%s' "$alignment_rounded" | sed 's/x0_ret = (48 : Int)/x0_ret = (47 : Int)/')" "$alignment_leaf"
test_archive alignment-rounded-result 1
definitions=$(printf '%s' "$alignment_defs" | sed 's/then (64 : Int)/then (63 : Int)/')
definitions="$definitions
"
defs=$(printf '%s' "$definitions" | tagged definitions)
component_slot "$alignment_rounded" "$alignment_leaf"
test_archive alignment-model 1
echo 'Alignment, result, component and declaration controls passed.'


forwarded_defs='namespace MakotoPkg

def m_check.sf_allowed (x0_w : Int) : Prop :=
  (((x0_w = (1 : Int)) ∨ (x0_w = (2 : Int))) ∨ (x0_w = (4 : Int))) ∨ (x0_w = (8 : Int))

def m_check.sf_capacity (x0_radix : Int) (x0_n : Int) : Int :=
  if g0 : (x0_radix > (0 : Int)) ∧ (x0_n ≥ (0 : Int)) then (if c1 : x0_n = (0 : Int) then (1 : Int) else (x0_radix * (MakotoPkg.m_check.sf_capacity x0_radix (x0_n - (1 : Int))))) else (0 : Int)
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_check.sf_valid (x0_data : List Int) (x0_a : Int) (x0_n : Int) : Prop :=
  x0_n > x0_a

end MakotoPkg
'
definitions=$forwarded_defs
defs=$(printf '%s' "$definitions" | tagged definitions)
forwarded_claim='∀ (x0_o : List Int) (x0_s : List Int) (x0_at : Int) (x0_n : Int) (x0_w : Int) (x0_value : Int) (x0_ok : Bool) (cr7 : Option Int) (cw7_0 : List Int) (x1_o : List Int) (t1_0 : Option Int),\n  (h1 : x0_n = (Makoto.Seq.len x0_s)) →\n  (h2 : (x0_ok = true) ↔ (MakotoPkg.m_check.sf_valid x0_s (0 : Int) x0_n)) →\n  (h3 : x0_ok = true) →\n  (h4 : match cr7 with | some b0_i => (b0_i = x0_at) | none => ((cw7_0 = x0_o) ∧ (x0_at > (Makoto.Seq.len cw7_0)))) →\n  (h5 : x1_o = cw7_0) →\n  (h6 : t1_0 = cr7) →\n  match t1_0 with | some b0_i => ((b0_i = x0_at) ∧ (MakotoPkg.m_check.sf_valid x0_s (0 : Int) (Makoto.Seq.len x0_s))) | none => ((x1_o = x0_o) ∧ ((¬(MakotoPkg.m_check.sf_valid x0_s (0 : Int) (Makoto.Seq.len x0_s))) ∨ (x0_at > (Makoto.Seq.len x1_o))))'
relation "$forwarded_claim" frame_return '[[1]]'
test_archive v40-refuses-forwarded 1
mode="archive-replay-v41"
test_archive exact-forwarding 0
for weights in '[[0]]' '[[1,1]]' '[[1],[1]]' '[[1],]'; do
    relation "$forwarded_claim" frame_return "$weights"
    test_archive forwarded-width 1
done
for edit in 's/x0_ok = true) →/x0_ok = false) →/' 's/x0_n = (Makoto.Seq.len x0_s)/x0_n = (Makoto.Seq.len x0_o)/' 's/t1_0 = cr7/t1_0 = t1_0/' 's/sf_valid x0_s (0 : Int) x0_n/sf_valid x0_o (0 : Int) x0_n/' 's/x1_o = cw7_0/x1_o = x0_s/' 's/x0_at > (Makoto.Seq.len x1_o)/x0_at < (Makoto.Seq.len x1_o)/' 's/b0_i/x0_at/g'; do
    altered=$(printf '%s' "$forwarded_claim" | sed "$edit")
    [ "$altered" != "$forwarded_claim" ]
    relation "$altered" frame_return '[[1]]'
    test_archive forwarded-alias 1
done
definitions=$(printf '%s' "$forwarded_defs" | sed 's/x0_data : List Int/x0_data : Int/')
definitions="$definitions
"
defs=$(printf '%s' "$definitions" | tagged definitions)
relation "$forwarded_claim" frame_return '[[1]]'
test_archive forwarded-sorts 1
echo 'Forwarded option, observation and arm controls passed.'


marked_defs='namespace MakotoPkg

def m_number.sf_limit (x0_radix : Int) (x0_n : Int) : Int :=
  if g0 : (x0_radix > (0 : Int)) ∧ (x0_n ≥ (0 : Int)) then (if c1 : x0_n = (0 : Int) then (1 : Int) else (x0_radix * (MakotoPkg.m_number.sf_limit x0_radix (x0_n - (1 : Int))))) else (0 : Int)
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

end MakotoPkg
'
definitions=$marked_defs
defs=$(printf '%s' "$definitions" | tagged definitions)
marked_claim='∀ (x0_data : List Int) (x0_out : List Int) (x0_at : Int) (x1_pos : Int) (x0_original : Int) (x0_i : Int) (x0_length : Int) (x0_n : Int) (x0_v : Int) (x0_a : Int) (x0_b : Int) (x0_byte : Int),\n  (h1 : ((0 : Int) ≤ x0_at) ∧ (x0_at ≤ (18446744073709551615 : Int))) →\n  (h2 : x0_original = x0_at) →\n  (h3 : ((0 : Int) ≤ x0_original) ∧ (x0_original ≤ (18446744073709551615 : Int))) →\n  (h4 : ((0 : Int) ≤ x1_pos) ∧ (x1_pos ≤ (18446744073709551615 : Int))) →\n  (h5 : (x0_at ≤ x1_pos) ∧ (x1_pos < (x0_at + x0_length))) →\n  (h6 : x0_i = x1_pos) →\n  (h7 : ((0 : Int) ≤ x0_i) ∧ (x0_i ≤ (18446744073709551615 : Int))) →\n  (h8 : x0_i < (Makoto.Seq.len x0_data)) →\n  (h9 : x0_v = (x0_n / (MakotoPkg.m_number.sf_limit (128 : Int) (x1_pos - x0_at)))) →\n  (h10 : x0_a = (Makoto.band (64 : Nat) false x0_v (127 : Int))) →\n  (h11 : x0_b = x0_a) →\n  (h12 : x0_byte = (Makoto.bor (8 : Nat) false x0_b (128 : Int))) →\n  (h13 : x0_out = (Makoto.Seq.update x0_data x0_i x0_byte)) →\n  (Makoto.Seq.get x0_out (x0_at + (x1_pos - x0_at))) = ((128 : Int) + ((x0_n / (MakotoPkg.m_number.sf_limit (128 : Int) (x1_pos - x0_at))) % (128 : Int)))'
relation "$marked_claim" recursive '[[1],[1]]'
test_archive v41-refuses-marked 1
mode="archive-replay-v42"
test_archive exact-marked-digit 0
for weights in '[[0],[1]]' '[[1],[0]]' '[[1]]' '[[1,1],[1]]' '[[1],[1],[1]]'; do
    relation "$marked_claim" recursive "$weights"
    test_archive marked-digit-width 1
done
for edit in 's/x0_i = x1_pos/x0_i = x0_at/' 's/x0_i < (Makoto.Seq.len/x0_i ≤ (Makoto.Seq.len/' 's/x0_v (127 : Int)/x0_v (126 : Int)/' 's/x0_b (128 : Int)/x0_b (64 : Int)/' 's/x0_b = x0_a/x0_b = x0_v/' 's/x0_at + (x1_pos - x0_at)/x0_at + (x0_at - x1_pos)/' 's/18446744073709551615/18446744073709551614/'; do
    altered=$(printf '%s' "$marked_claim" | sed "$edit")
    [ "$altered" != "$marked_claim" ]
    relation "$altered" recursive '[[1],[1]]'
    test_archive altered-marked-digit 1
done
definitions=$(printf '%s' "$marked_defs" | sed 's/x0_n - (1 : Int)/x0_n - (2 : Int)/')
definitions="$definitions
"
defs=$(printf '%s' "$definitions" | tagged definitions)
relation "$marked_claim" recursive '[[1],[1]]'
test_archive marked-recursive-declaration 1
echo 'Marked digit, address, declaration and width controls passed.'


layout_defs='namespace MakotoPkg

inductive m_sizes.T_Layout where
  | v_Long | v_Short | v_Unit
deriving DecidableEq
instance : Inhabited MakotoPkg.m_sizes.T_Layout := ⟨MakotoPkg.m_sizes.T_Layout.v_Long⟩

def m_sizes.sf_limit (x0_r : Int) (x0_k : Int) : Int :=
  if g0 : (x0_r > (0 : Int)) ∧ (x0_k ≥ (0 : Int)) then (if c1 : x0_k = (0 : Int) then (1 : Int) else (x0_r * (MakotoPkg.m_sizes.sf_limit x0_r (x0_k - (1 : Int))))) else (0 : Int)
termination_by (x0_k + (1 : Int)).toNat
decreasing_by makoto_decreasing

end MakotoPkg
'
definitions=$layout_defs
defs=$(printf '%s' "$definitions" | tagged definitions)
layout_claim='∀ (x0_mode : MakotoPkg.m_sizes.T_Layout) (cr1 : Int) (t0_0 : Int) (x0_step : Int) (t1_0 : Bool) (x0_n : Int),\n  (h1 : cr1 = (match x0_mode with | MakotoPkg.m_sizes.T_Layout.v_Long => (9 : Int) | MakotoPkg.m_sizes.T_Layout.v_Short => (2 : Int) | MakotoPkg.m_sizes.T_Layout.v_Unit => (1 : Int))) →\n  (h2 : t0_0 = cr1) →\n  (h3 : x0_step = t0_0) →\n  (h4 : t1_0 = (decide (x0_step > (1 : Int)))) →\n  (h5 : t1_0 = true) →\n  (h6 : x0_n = (x0_step - (1 : Int))) →\n  (x0_n ≤ (8 : Int)) ∧ ((1 : Int) < (MakotoPkg.m_sizes.sf_limit (256 : Int) x0_n))'
layout_leaves='["bounds","bounds","bounds"]'
layout_weights='[[1],[1],[1]]'
component_slot "$layout_claim" "$layout_leaves" "$layout_weights" 3 cases
test_archive v42-refuses-layout 1
mode="archive-replay-v43"
test_archive exact-layout 0
for leaves in '["bounds","bounds"]' '["congruence","bounds","bounds"]' '["bounds","bounds","bounds","bounds"]'; do
    component_slot "$layout_claim" "$leaves" "$layout_weights" 3 cases
    test_archive layout-leaves 1
done
for weights in '[[1],[1]]' '[[1],[0],[1]]' '[[1],[1],[0]]' '[[1],[1],[1],[1]]' '[[1],[1,0],[1]]'; do
    component_slot "$layout_claim" "$layout_leaves" "$weights" 3 cases
    test_archive layout-widths 1
done
for edit in 's/MakotoPkg.m_sizes.sf_limit/unknown_fn/' 's/v_Long => (9/v_Long => (10/' 's/v_Short =>/v_Long =>/' 's/t1_0 = true/t1_0 = false/' 's/x0_step > (1/x0_step ≥ (1/' 's/x0_step - (1/x0_step - (2/' 's/256 : Int/1 : Int/' 's/x0_n ≤ (8/x0_n ≤ (7/' 's/x0_step = t0_0/x0_step = x0_n/'; do
    altered=$(printf '%s' "$layout_claim" | sed "$edit")
    [ "$altered" != "$layout_claim" ]
    component_slot "$altered" "$layout_leaves" "$layout_weights" 3 cases
    test_archive layout-arithmetic 1
done
for edit in 's/v_Long | v_Short/v_Short | v_Long/' 's/| v_Unit/| v_Unit | v_Packed/' 's/x0_k - (1/x0_k - (2/'; do
    definitions=$(printf '%s' "$layout_defs" | sed "$edit")
    definitions="$definitions
"
    [ "$definitions" != "$layout_defs" ]
    defs=$(printf '%s' "$definitions" | tagged definitions)
    component_slot "$layout_claim" "$layout_leaves" "$layout_weights" 3 cases
    test_archive layout-declarations 1
done
echo 'Layout constructors, guarded capacity and bounds leaf controls passed.'

mode="archive-replay-v1"
if [ "$#" = 1 ]; then exit 0; fi
[ "$#" = 2 ]
# Optional production corpus. Each line supplies an increasing one-based
# position and its unchanged witness. Reinsert explicit empty slots.
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
"$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$d/archive"
pack_slots() {
    count=0
    while IFS=' ' read -r ordinal data; do
        case "$ordinal" in ''|0*|*[!0-9]*) exit 1 ;; esac
        [ "${#ordinal}" -le 4 ]
        [ "$ordinal" -gt "$count" ]
        [ "$ordinal" -le 2804 ]
        [ -n "$data" ]
        while [ "$((count+1))" -lt "$ordinal" ]; do
            printf '\000'
            count=$((count+1))
        done
        printf '%s\000' "$data"
        count=$ordinal
    done < "$1"
    while [ "$count" -lt 2804 ]; do
        printf '\000'
        count=$((count+1))
    done
}
pack_slots "$here/norito.witnesses" > "$d/slots"
archive=369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c
kernel=a892c2e1f2f1e96ce872ab08dfd1aa2eea7ba5d2dc241a63db77e64c073011f9
base=510e0bcb7b81611208f3e57b083f3b4d258ca9b7ab315bfd84dd962c5e42e143
test_archive norito 3 349f50ffde9883bb85f57c68266148a3bcd841f47d647f1b4c2af94b483953d1
grep -q '^makoto-archive-replay/1 total 2804 replayed 284 direct 245 bounds 36 congruence 3 integer 0 omitted 2520$' "$d/out"
cat "$d/out"

sort -n "$here/norito.witnesses" "$here/norito.direct" > "$d/combined"
pack_slots "$d/combined" > "$d/slots"
test_archive v1-refuses-projections 1 15c53e120f4816b4585071f8b5b42464188e37a178f3d42a5101187079ed668d
mode="archive-replay-v2"
test_archive norito-projected 3 15c53e120f4816b4585071f8b5b42464188e37a178f3d42a5101187079ed668d
grep -q '^makoto-archive-replay/2 total 2804 replayed 891 direct 245 bounds 36 congruence 3 integer 0 projected 607 omitted 1913$' "$d/out"
cat "$d/out"

# All 1,185 direct goals. 1,172 envelopes are from distinct cache files,
# and 13 repeated goals use the native report's ID-specific evidence
# identity. No ID rebinding happens in this test or in the verifier.
sort -n "$d/combined" "$here/norito.normalized" > "$d/expanded"
pack_slots "$d/expanded" > "$d/slots"
test_archive v2-refuses-normalization 1 7de3fd16a647246bbeb14986e00b14ba61864999483af07f8b5e21f2138d8767
mode="archive-replay-v3"
test_archive norito-normalized 3 7de3fd16a647246bbeb14986e00b14ba61864999483af07f8b5e21f2138d8767
grep -q '^makoto-archive-replay/3 total 2804 replayed 1224 direct 250 bounds 36 congruence 3 integer 0 projected 611 normalized 324 omitted 1580$' "$d/out"
cat "$d/out"

# Mutate the second coefficient of a real five-row direct contradiction.
# The new pack digest is passed to reach the matrix check itself.
sed '/^216 /s/0,1,1,0,1/0,2,1,0,1/' "$d/expanded" > "$d/mutated"
grep -q '^216 .*"weights":\[\[0,2,1,0,1\]\]}$' "$d/mutated"
pack_slots "$d/mutated" > "$d/slots"
test_archive norito-modified-weight 1

# All 368 bounds envelopes match the production cache byte for byte.
sort -n "$d/expanded" "$here/norito.bounds" > "$d/intervals"
pack_slots "$d/intervals" > "$d/slots"
test_archive v3-refuses-intervals 1 60dd68f529537b5e2a9b47c9d0535cd1dc5d6e25ed8c52d05c3e4efa717f0287
mode="archive-replay-v4"
test_archive norito-intervals 3 60dd68f529537b5e2a9b47c9d0535cd1dc5d6e25ed8c52d05c3e4efa717f0287
grep -q '^makoto-archive-replay/4 total 2804 replayed 1556 direct 250 bounds 368 congruence 3 integer 0 projected 611 normalized 324 omitted 1248$' "$d/out"
cat "$d/out"
sed '/^3 /s/\[\[1\]\]/[[0]]/' "$d/intervals" > "$d/mutated"
grep -q '^3 .*"translation":"bounds","weights":\[\[0\]\]}$' "$d/mutated"
pack_slots "$d/mutated" > "$d/slots"
test_archive norito-zero-singleton 1

# Every added singleton is bound to its production goal and obligation.
sort -n "$d/intervals" "$here/norito.relations" > "$d/relations"
pack_slots "$d/relations" > "$d/slots"
test_archive v4-refuses-relations 1 8611545444950c1ffb631bd1bc836ec03661675d877363c5d6d1d4315a54f42a
mode="archive-replay-v5"
test_archive norito-relations 3 8611545444950c1ffb631bd1bc836ec03661675d877363c5d6d1d4315a54f42a
grep -q '^makoto-archive-replay/5 total 2804 replayed 1657 direct 250 bounds 368 congruence 78 integer 26 projected 611 normalized 324 omitted 1147$' "$d/out"
cat "$d/out"
sed '/^275 /s/\[\[1\]\]/[[1,0]]/' "$d/relations" > "$d/mutated"
grep -q '^275 .*"translation":"congruence","weights":\[\[1,0\]\]}$' "$d/mutated"
pack_slots "$d/mutated" > "$d/slots"
test_archive norito-invalid-congruence 1
sed '/^270 /s/\[\[1\]\]/[[1,0]]/' "$d/relations" > "$d/mutated"
grep -q '^270 .*"translation":"integer_relations","weights":\[\[1,0\]\]}$' "$d/mutated"
pack_slots "$d/mutated" > "$d/slots"
test_archive norito-invalid-integer-relations 1

# All 34 original integer-relations records. Every additional receipt
# is from the producer's cache with its original obligation ID.
sort -n "$d/relations" "$here/norito.ordered" > "$d/ordered"
pack_slots "$d/ordered" > "$d/slots"
test_archive v5-refuses-ordered 1 0ae599dae906c0a2d448b5a0bf1eb2f3b3719d872434c8db010c679977488047
mode="archive-replay-v6"
test_archive norito-ordered 3 0ae599dae906c0a2d448b5a0bf1eb2f3b3719d872434c8db010c679977488047
grep -q '^makoto-archive-replay/6 total 2804 replayed 1665 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 omitted 1139$' "$d/out"
cat "$d/out"
sed '/^873 /s/\[\[1\]\]/[[0]]/' "$d/ordered" > "$d/mutated"
grep -q '^873 .*"translation":"integer_relations","weights":\[\[0\]\]}$' "$d/mutated"
pack_slots "$d/mutated" > "$d/slots"
test_archive norito-invalid-ordered 1

# One-based positions in the original archive. Recheck exact canonical
# envelopes, including repeated propositions with different IDs.
sort -n "$d/ordered" "$here/norito.closed" > "$d/closed"
pack_slots "$d/closed" > "$d/slots"
test_archive v6-refuses-closed-pack 1 60034a1fdb3497c2c165c7705b8c9d78e02c725adbb00db12d30f6a6e26cc4f1
mode="archive-replay-v7"
test_archive norito-closed 3 60034a1fdb3497c2c165c7705b8c9d78e02c725adbb00db12d30f6a6e26cc4f1
grep -q '^makoto-archive-replay/7 total 2804 replayed 1903 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 170 computed 68 omitted 901$' "$d/out"
cat "$d/out"
for n in 75 76; do
    sed "/^$n /s/\\[\\[1\\]\\]/[[0]]/" "$d/closed" > "$d/mutated"
    grep -q "^$n .*\\[\\[0\\]\\]}" "$d/mutated"
    pack_slots "$d/mutated" > "$d/slots"
    test_archive norito-invalid-closed 1
done
# These true statements have a further zero column in the production
# matrix. Their recursive dependencies are outside this closed rule.
printf '%s\n' '2696 {"base":"sha256:510e0bcb7b81611208f3e57b083f3b4d258ca9b7ab315bfd84dd962c5e42e143","goal":"sha256:f2120033ace129f53794bc31ef6006f7394b00fa2c08a75655cf9721e1b22077","id":"payload::@example24#d.example.2","profile":"makoto-linear/3","translation":"contextual","weights":[[1]]}' > "$d/opaque"
pack_slots "$d/opaque" > "$d/slots"
test_archive norito-retained-column-2696 1
printf '%s\n' '2800 {"base":"sha256:510e0bcb7b81611208f3e57b083f3b4d258ca9b7ab315bfd84dd962c5e42e143","goal":"sha256:4750c8a0b8565cddbfd6beebb60d3ad15238d3b0e386f4fb0fabd62d4611f293","id":"text::@example6#d.example.2","profile":"makoto-linear/3","translation":"contextual","weights":[[1]]}' > "$d/opaque"
pack_slots "$d/opaque" > "$d/slots"
test_archive norito-retained-column-2800 1

# Concrete Option results recovered from positive contracts and stored
# cell facts. The original integer and canonical witness are both required.
sort -n "$d/closed" "$here/norito.encodings" > "$d/encodings"
pack_slots "$d/encodings" > "$d/slots"
test_archive v7-refuses-encodings 1 4df4af82de12d1138fec10d3932b5187a732032232fdd9aa48af93cd09c7617e
mode="archive-replay-v8"
test_archive norito-encodings 3 4df4af82de12d1138fec10d3932b5187a732032232fdd9aa48af93cd09c7617e
grep -q '^makoto-archive-replay/8 total 2804 replayed 1922 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 170 computed 68 encodings 19 omitted 882$' "$d/out"
cat "$d/out"
for n in 1514 1542; do
    sed "/^$n /s/\\[\\[1\\]\\]/[[0]]/" "$here/norito.encodings" > "$d/changed"
    grep -q "^$n .*\\[\\[0\\]\\]}" "$d/changed"
    pack_slots "$d/changed" > "$d/slots"
    test_archive norito-encoding-weight 1
done

sort -n "$d/encodings" "$here/norito.recurrences" > "$d/recurrences"
pack_slots "$d/recurrences" > "$d/slots"
test_archive v8-refuses-recurrences 1 b9b221ec28e4997b29c2ad4e98f1326fddd9fb9b08bf3a4f5c87ff535680f459
mode="archive-replay-v9"
test_archive norito-recurrences 3 b9b221ec28e4997b29c2ad4e98f1326fddd9fb9b08bf3a4f5c87ff535680f459
grep -q '^makoto-archive-replay/9 total 2804 replayed 1940 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 170 computed 70 encodings 19 recursive 11 functions 5 omitted 864$' "$d/out"
cat "$d/out"
for n in 390 465 2606; do
    sed "/^$n /s/\\[\\[1\\]\\]/[[0]]/" "$here/norito.recurrences" > "$d/changed"
    grep -q "^$n .*\\[\\[0\\]\\]}" "$d/changed"
    pack_slots "$d/changed" > "$d/slots"
    test_archive norito-recurrence-weight 1
done

# Freshly bind a truncated witness for each genuine non-singleton
# declaration. A carried value in the first argument retains two rows
# of evidence. The computed counter and power exponent have additional
# columns, including zeros. Exercise the first profile admitting them.
while IFS= read -r record; do
    printf '%s\n' "$record" > "$d/short-recurrence"
    pack_slots "$d/short-recurrence" > "$d/slots"
    test_archive norito-short-recurrence 1
done <<'RETAINED_RECURRENCE'
1338 {"base":"sha256:510e0bcb7b81611208f3e57b083f3b4d258ca9b7ab315bfd84dd962c5e42e143","goal":"sha256:61388d0fd321d6b4b334dc27404935849a5d6a0e4e056128c86411d37d320945","id":"frame::extend_crc_range#s11.invariant_entry.2","profile":"makoto-linear/3","translation":"recursive","weights":[[1]]}
2104 {"base":"sha256:510e0bcb7b81611208f3e57b083f3b4d258ca9b7ab315bfd84dd962c5e42e143","goal":"sha256:d6831ad9f6ee12ff58007e06de983e92744be904ae1b7848f16b93b2de6904a9","id":"payload::get_le#s2.invariant_entry.2","profile":"makoto-linear/3","translation":"recursive","weights":[[1]]}
2160 {"base":"sha256:510e0bcb7b81611208f3e57b083f3b4d258ca9b7ab315bfd84dd962c5e42e143","goal":"sha256:b3140d786b373199584d815d3f22ef9598843e5c193afadbbab9043debfc0f82","id":"payload::put_prefix#s16.invariant_entry.5","profile":"makoto-linear/3","translation":"function_bounds","weights":[[1]]}
RETAINED_RECURRENCE
echo 'Shortened recurrence receipts refused.'

sort -n "$d/recurrences" "$here/norito.finite" > "$d/finite"
pack_slots "$d/finite" > "$d/slots"
test_archive v9-refuses-finite 1 9ff252870c1aac01178a96e0446b862e40431356fb4dd1875c8d98d26d2e137d
mode="archive-replay-v10"
test_archive norito.finite 3 9ff252870c1aac01178a96e0446b862e40431356fb4dd1875c8d98d26d2e137d
grep -q '^makoto-archive-replay/10 total 2804 replayed 1975 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 170 computed 86 encodings 19 recursive 11 functions 5 grounded 19 omitted 829$' "$d/out"
cat "$d/out"
for n in 437 623 2465 2630; do
    sed "/^$n /s/\\[\\[1\\]\\]/[[0]]/" "$here/norito.finite" > "$d/changed"
    grep -q "^$n .*\\[\\[0\\]\\]}" "$d/changed"
    pack_slots "$d/changed" > "$d/slots"
    test_archive norito-finite-weight 1
done

sort -n "$d/finite" "$here/norito.list-context" > "$d/list-context"
pack_slots "$d/list-context" > "$d/slots"
test_archive v10-refuses-list-pack 1 2496fc0d0931005ac68dd84bf3386ff376ad33402fc1c87b5fd4d8e9084ea159
mode="archive-replay-v11"
test_archive norito-list-pack 3 2496fc0d0931005ac68dd84bf3386ff376ad33402fc1c87b5fd4d8e9084ea159
grep -q '^makoto-archive-replay/11 total 2804 replayed 1987 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 170 computed 86 encodings 19 recursive 11 functions 5 grounded 19 list_context 12 omitted 817$' "$d/out"
cat "$d/out"
for n in 5 86 118 198; do
    sed "/^$n /s/,1,/,0,/" "$here/norito.list-context" > "$d/changed"
    if cmp -s "$here/norito.list-context" "$d/changed"; then exit 1; fi
    pack_slots "$d/changed" > "$d/slots"
    test_archive norito-list-weight 1
done

sort -n "$d/list-context" "$here/norito.pairs" > "$d/pairs"
pack_slots "$d/pairs" > "$d/slots"
test_archive v11-refuses-paired-pack 1 f8b16c3654a6c882938f0a2b8c771a59dfe6aaf6cb0110a2fcdc01c14c1714ec
mode="archive-replay-v12"
test_archive norito-pairs 3 f8b16c3654a6c882938f0a2b8c771a59dfe6aaf6cb0110a2fcdc01c14c1714ec
grep -q '^makoto-archive-replay/12 total 2804 replayed 2012 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 170 computed 104 encodings 19 recursive 11 functions 5 grounded 26 list_context 12 omitted 792$' "$d/out"
cat "$d/out"
for n in 821 825 1808 2510; do
    sed "/^$n /s/\\[\\[1\\]\\]/[[0]]/" "$here/norito.pairs" > "$d/changed"
    grep -q "^$n .*\\[\\[0\\]\\]}" "$d/changed"
    pack_slots "$d/changed" > "$d/slots"
    test_archive norito-pair-weight 1
done

sort -n "$d/pairs" "$here/norito.values" > "$d/values"
pack_slots "$d/values" > "$d/slots"
test_archive v12-refuses-data-pack 1 6b8ea0e26d32770adc5a1fb3f7270dafae78b6f47bf00e95111eff95136b16da
mode="archive-replay-v13"
test_archive norito-values 3 6b8ea0e26d32770adc5a1fb3f7270dafae78b6f47bf00e95111eff95136b16da
grep -q '^makoto-archive-replay/13 total 2804 replayed 2024 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 180 computed 106 encodings 19 recursive 11 functions 5 grounded 26 list_context 12 omitted 780$' "$d/out"
cat "$d/out"
for n in 2460 2522 2598 2682; do
    sed "/^$n /s/\\[\\[1\\]\\]/[[0]]/" "$here/norito.values" > "$d/changed"
    grep -q "^$n .*\\[\\[0\\]\\]}" "$d/changed"
    pack_slots "$d/changed" > "$d/slots"
    test_archive norito-value-weight 1
done
# A true closed example can still leave zero-coefficient columns.
# The compact singleton interpretation excludes these original receipts.
check_retained_columns() {
while IFS= read -r record; do
    printf '%s\n' "$record" > "$d/opaque"
    pack_slots "$d/opaque" > "$d/slots"
    test_archive norito-retained-context-columns 1
done <<'RETAINED'
2467 {"base":"sha256:510e0bcb7b81611208f3e57b083f3b4d258ca9b7ab315bfd84dd962c5e42e143","goal":"sha256:ab89b21a53730bcfe453dbbda4ee54293d70009bf88042f7f52f874fbf69223f","id":"sha2::@example4#d.example.2","profile":"makoto-linear/3","translation":"contextual","weights":[[1]]}
2488 {"base":"sha256:510e0bcb7b81611208f3e57b083f3b4d258ca9b7ab315bfd84dd962c5e42e143","goal":"sha256:9f1c939e090d6920606e11f89d36e85e7fcf24ebda1d71afc8d0b275c9b308c7","id":"sha512::@example4#d.example.2","profile":"makoto-linear/3","translation":"contextual","weights":[[1]]}
2696 {"base":"sha256:510e0bcb7b81611208f3e57b083f3b4d258ca9b7ab315bfd84dd962c5e42e143","goal":"sha256:f2120033ace129f53794bc31ef6006f7394b00fa2c08a75655cf9721e1b22077","id":"payload::@example24#d.example.2","profile":"makoto-linear/3","translation":"contextual","weights":[[1]]}
2800 {"base":"sha256:510e0bcb7b81611208f3e57b083f3b4d258ca9b7ab315bfd84dd962c5e42e143","goal":"sha256:4750c8a0b8565cddbfd6beebb60d3ad15238d3b0e386f4fb0fabd62d4611f293","id":"text::@example6#d.example.2","profile":"makoto-linear/3","translation":"contextual","weights":[[1]]}
RETAINED
}
check_retained_columns

sort -n "$d/values" "$here/norito.cuts" > "$d/cuts"
pack_slots "$d/cuts" > "$d/slots"
test_archive v13-refuses-integer-cuts 1 7bf72afaadfc58faf1ccf72e7a46c19f561a139ae57514abf2c7476fb5a097ee
mode="archive-replay-v14"
test_archive norito-cuts 3 7bf72afaadfc58faf1ccf72e7a46c19f561a139ae57514abf2c7476fb5a097ee
grep -q '^makoto-archive-replay/14 total 2804 replayed 2026 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 180 computed 106 encodings 19 recursive 11 functions 5 grounded 26 list_context 12 cuts 2 omitted 778$' "$d/out"
cat "$d/out"
for n in 2 114; do
    sed "/^$n /s/,1,1\\]/,1,0]/" "$here/norito.cuts" > "$d/changed"
    grep -q "^$n .*,1,0\\]\\]}" "$d/changed"
    pack_slots "$d/changed" > "$d/slots"
    test_archive norito-cut-weight 1
done

sort -n "$d/cuts" "$here/norito.inactive" > "$d/inactive"
pack_slots "$d/inactive" > "$d/slots"
test_archive v14-refuses-inactive-pack 1 26a4083b5a9445c3f88d1a4e01c0c2f761b69aab32094603069b5b52d404dae4
mode="archive-replay-v15"
test_archive norito-inactive 3 26a4083b5a9445c3f88d1a4e01c0c2f761b69aab32094603069b5b52d404dae4
grep -q '^makoto-archive-replay/15 total 2804 replayed 2048 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 196 computed 112 encodings 19 recursive 11 functions 5 grounded 26 list_context 12 cuts 2 omitted 756$' "$d/out"
cat "$d/out"
for n in 678 1102 1133 1135 1743; do
    sed "/^$n /s/\\[\\[1\\]\\]/[[0]]/" "$here/norito.inactive" > "$d/changed"
    grep -q "^$n .*\\[\\[0\\]\\]}" "$d/changed"
    pack_slots "$d/changed" > "$d/slots"
    test_archive norito-inactive-weight 1
done

sort -n "$d/inactive" "$here/norito.intervals" > "$d/intervals"
pack_slots "$d/intervals" > "$d/slots"
test_archive v15-refuses-interval-pack 1 6997ee54768f24af94979ce3bb71e99d3836eff1bdfe6c7c255b252f5e80892a
mode="archive-replay-v16"
test_archive norito-intervals 3 6997ee54768f24af94979ce3bb71e99d3836eff1bdfe6c7c255b252f5e80892a
grep -q '^makoto-archive-replay/16 total 2804 replayed 2063 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 211 computed 112 encodings 19 recursive 11 functions 5 grounded 26 list_context 12 cuts 2 omitted 741$' "$d/out"
cat "$d/out"
for n in 317 1290 1937 1959 1971 2252; do
    sed "/^$n /s/\\[\\[1\\]\\]/[[0]]/" "$here/norito.intervals" > "$d/changed"
    grep -q "^$n .*\\[\\[0\\]\\]}" "$d/changed"
    pack_slots "$d/changed" > "$d/slots"
    test_archive norito-interval-weight 1
done
# Native contextual matrices here have multiple rows, even though
# the original proposition can be established by other methods.
# A single fabricated weight must fail with fresh pack credentials.
while IFS= read -r record; do
    printf '%s\n' "$record" > "$d/too-small"
    pack_slots "$d/too-small" > "$d/slots"
    test_archive norito-context-shortened 1
done <<'MULTI_ROW'
836 {"base":"sha256:510e0bcb7b81611208f3e57b083f3b4d258ca9b7ab315bfd84dd962c5e42e143","goal":"sha256:78408f9d05d47dcc7eac322bf5cae38eb6eade61d37c77da78caa6be697570ea","id":"simdutf8::valid_utf8#d.spec_wf.8","profile":"makoto-linear/3","translation":"contextual","weights":[[1]]}
1072 {"base":"sha256:510e0bcb7b81611208f3e57b083f3b4d258ca9b7ab315bfd84dd962c5e42e143","goal":"sha256:f9c2a6c954bb829f6f25bbfc2cc869ae7346eb653f07a9fb71ce08f7932bd9e5","id":"collections::next_element#s23.overflow.1","profile":"makoto-linear/3","translation":"contextual","weights":[[1]]}
1815 {"base":"sha256:510e0bcb7b81611208f3e57b083f3b4d258ca9b7ab315bfd84dd962c5e42e143","goal":"sha256:650506f49f452723c48480b8a83595e90ea85405679eaa987088ed9f6eaceeae","id":"payload::write_word#d.spec_wf.1","profile":"makoto-linear/3","translation":"contextual","weights":[[1]]}
1864 {"base":"sha256:510e0bcb7b81611208f3e57b083f3b4d258ca9b7ab315bfd84dd962c5e42e143","goal":"sha256:bcc7ee388e4b575500013ec082f2129c68cefb617ad408c799cdcf5acc885057","id":"payload::write_wide#d.spec_wf.2","profile":"makoto-linear/3","translation":"contextual","weights":[[1]]}
2258 {"base":"sha256:510e0bcb7b81611208f3e57b083f3b4d258ca9b7ab315bfd84dd962c5e42e143","goal":"sha256:afc23ad81f5e4b7404ba51b4ef6fb04e08f3c865f6b79956c9d02569e47602e2","id":"payload::get_span#s14.overflow.1","profile":"makoto-linear/3","translation":"contextual","weights":[[1]]}
MULTI_ROW

sort -n "$d/intervals" "$here/norito.opaque" > "$d/opaque-contexts"
pack_slots "$d/opaque-contexts" > "$d/slots"
test_archive v16-refuses-opaque-pack 1 823d3d8864310317be622fda8eee8a15fb76aedda0fb6f027471f2fdd951a1d8
mode="archive-replay-v17"
test_archive norito-opaque 3 823d3d8864310317be622fda8eee8a15fb76aedda0fb6f027471f2fdd951a1d8
grep -q '^makoto-archive-replay/17 total 2804 replayed 2095 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 243 computed 112 encodings 19 recursive 11 functions 5 grounded 26 list_context 12 cuts 2 omitted 709$' "$d/out"
cat "$d/out"
for n in 2504 2518 2616 2622 2672 2716 2758 2804; do
    sed "/^$n /s/\\[\\[1\\]\\]/[[0]]/" "$here/norito.opaque" > "$d/changed"
    grep -q "^$n .*\\[\\[0\\]\\]}" "$d/changed"
    pack_slots "$d/changed" > "$d/slots"
    test_archive norito-opaque-weight 1
done
check_retained_columns

sort -n "$d/opaque-contexts" "$here/norito.selected" > "$d/selected-contexts"
pack_slots "$d/selected-contexts" > "$d/slots"
test_archive v17-refuses-selected-pack 1 92b18bb3285d7f1ea2bb6745b8fc8edd4c1fb17105b079927b2b6bcf11f25765
mode="archive-replay-v18"
test_archive norito-selected 3 92b18bb3285d7f1ea2bb6745b8fc8edd4c1fb17105b079927b2b6bcf11f25765
grep -q '^makoto-archive-replay/18 total 2804 replayed 2100 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 248 computed 112 encodings 19 recursive 11 functions 5 grounded 26 list_context 12 cuts 2 omitted 704$' "$d/out"
cat "$d/out"
for n in 2494 2496 2512 2516 2624; do
    sed "/^$n /s/\\[\\[1\\]\\]/[[0]]/" "$here/norito.selected" > "$d/changed"
    grep -q "^$n .*\\[\\[0\\]\\]}" "$d/changed"
    pack_slots "$d/changed" > "$d/slots"
    test_archive norito-selected-weight 1
done
check_retained_columns

sort -n "$d/selected-contexts" "$here/norito.numeric" > "$d/numeric-contexts"
pack_slots "$d/numeric-contexts" > "$d/slots"
test_archive v18-refuses-numeric-pack 1 e75f12ce11a1034668c3b2039288acac803744000d1e6af62df6148f54fea66d
mode="archive-replay-v19"
test_archive norito-numeric 3 e75f12ce11a1034668c3b2039288acac803744000d1e6af62df6148f54fea66d
grep -q '^makoto-archive-replay/19 total 2804 replayed 2108 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 248 computed 120 encodings 19 recursive 11 functions 5 grounded 26 list_context 12 cuts 2 omitted 696$' "$d/out"
cat "$d/out"
for n in 418 1503 1511 1513 1867 1870 2067 2150; do
    sed "/^$n /s/\\[\\[1\\]\\]/[[0]]/" "$here/norito.numeric" > "$d/changed"
    grep -q "^$n .*\\[\\[0\\]\\]}" "$d/changed"
    pack_slots "$d/changed" > "$d/slots"
    test_archive norito-numeric-weight 1
done
# The actual quotient has a larger matrix. No scalar selector may
# erase its zero coefficients, even when the denominator is one.
printf '%s\n' '2070 {"base":"sha256:510e0bcb7b81611208f3e57b083f3b4d258ca9b7ab315bfd84dd962c5e42e143","goal":"sha256:fd3ce8ed4dfba209fcc53a23bf3ae8dd6c1dabaf71c44e6382985c373c8485e6","id":"payload::put_le#s2.invariant_entry.5","profile":"makoto-linear/3","translation":"computed","weights":[[1]]}' > "$d/quotient"
pack_slots "$d/quotient" > "$d/slots"
test_archive norito-refuse-short-quotient 1

sort -n "$d/numeric-contexts" "$here/norito.domains" > "$d/domains-contexts"
pack_slots "$d/domains-contexts" > "$d/slots"
test_archive v19-refuses-domains-pack 1 c08813e84741a6b45dc182bae88f4b343202ba6f437c19f68e94c2872c6876fd
mode="archive-replay-v20"
test_archive norito-domains 3 c08813e84741a6b45dc182bae88f4b343202ba6f437c19f68e94c2872c6876fd
grep -q '^makoto-archive-replay/20 total 2804 replayed 2115 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 255 computed 120 encodings 19 recursive 11 functions 5 grounded 26 list_context 12 cuts 2 omitted 689$' "$d/out"
cat "$d/out"
for n in 281 285 289 371 372 434 2397; do
    sed "/^$n /s/\\[\\[1\\]\\]/[[0]]/" "$here/norito.domains" > "$d/changed"
    grep -q "^$n .*\\[\\[0\\]\\]}" "$d/changed"
    pack_slots "$d/changed" > "$d/slots"
    test_archive norito-domains-weight 1
done

sort -n "$d/domains-contexts" "$here/norito.prefix" > "$d/prefix-contexts"
pack_slots "$d/prefix-contexts" > "$d/slots"
test_archive v20-refuses-prefix-pack 1 d53ff1b8851325c955b6f9b984a411c39114a811c2bf1400f930250c0321cd22
mode="archive-replay-v21"
test_archive norito-prefix 3 d53ff1b8851325c955b6f9b984a411c39114a811c2bf1400f930250c0321cd22
grep -q '^makoto-archive-replay/21 total 2804 replayed 2118 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 255 computed 120 encodings 19 recursive 14 functions 5 grounded 26 list_context 12 cuts 2 omitted 686$' "$d/out"
cat "$d/out"
for n in 584 2065 2386; do
    sed "/^$n /s/\\[\\[1\\]\\]/[[0]]/" "$here/norito.prefix" > "$d/changed"
    grep -q "^$n .*\\[\\[0\\]\\]}" "$d/changed"
    pack_slots "$d/changed" > "$d/slots"
    test_archive norito-prefix-weight 1
done
# These real recursive receipts retain nontrivial matrices. Supplying
# a single contradiction weight must fail after recomputing the pack.
while IFS= read -r record; do
    printf '%s\n' "$record" > "$d/short-recursion"
    pack_slots "$d/short-recursion" > "$d/slots"
    test_archive norito-recursive-shortened 1
done <<'LONG_RECURSION'
1338 {"base":"sha256:510e0bcb7b81611208f3e57b083f3b4d258ca9b7ab315bfd84dd962c5e42e143","goal":"sha256:61388d0fd321d6b4b334dc27404935849a5d6a0e4e056128c86411d37d320945","id":"frame::extend_crc_range#s11.invariant_entry.2","profile":"makoto-linear/3","translation":"recursive","weights":[[1]]}
2104 {"base":"sha256:510e0bcb7b81611208f3e57b083f3b4d258ca9b7ab315bfd84dd962c5e42e143","goal":"sha256:d6831ad9f6ee12ff58007e06de983e92744be904ae1b7848f16b93b2de6904a9","id":"payload::get_le#s2.invariant_entry.2","profile":"makoto-linear/3","translation":"recursive","weights":[[1]]}
2158 {"base":"sha256:510e0bcb7b81611208f3e57b083f3b4d258ca9b7ab315bfd84dd962c5e42e143","goal":"sha256:3e80af9977a3624c522a69f84d2dd70d1fd819cb576b02846cdec965fd17db70","id":"payload::put_prefix#s16.invariant_entry.4","profile":"makoto-linear/3","translation":"recursive","weights":[[1]]}
2163 {"base":"sha256:510e0bcb7b81611208f3e57b083f3b4d258ca9b7ab315bfd84dd962c5e42e143","goal":"sha256:e6144871035ca7843e7882b2cb35e64c5c1028c1f11411bdc287c05aba6ca622","id":"payload::put_prefix#s16.invariant_entry.6","profile":"makoto-linear/3","translation":"recursive","weights":[[1]]}
2203 {"base":"sha256:510e0bcb7b81611208f3e57b083f3b4d258ca9b7ab315bfd84dd962c5e42e143","goal":"sha256:2b96ef3b4a7a86a5c4b8cf57790ec293d6a9d9dceac1736fe9136fb90f3b5e54","id":"payload::get_prefix#s16.invariant_entry.4","profile":"makoto-linear/3","translation":"recursive","weights":[[1]]}
LONG_RECURSION

sort -n "$d/prefix-contexts" "$here/norito.relational" > "$d/relational-contexts"
pack_slots "$d/relational-contexts" > "$d/slots"
test_archive v21-refuses-relational-pack 1 cd01796f4d48e02e876f217da51b1132a52ee1527b0aadc0e599c6b5a490ca3c
mode="archive-replay-v22"
test_archive norito-relational 3 cd01796f4d48e02e876f217da51b1132a52ee1527b0aadc0e599c6b5a490ca3c
grep -q '^makoto-archive-replay/22 total 2804 replayed 2134 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 255 computed 120 encodings 19 recursive 14 functions 5 grounded 26 list_context 12 cuts 2 relational 16 omitted 670$' "$d/out"
cat "$d/out"
for n in 1105 1118 1122 1134 1136 1159; do
    sed "/^$n /s/\\[\\[1\\]\\]/[[0]]/" "$here/norito.relational" > "$d/changed"
    grep -q "^$n .*\\[\\[0\\]\\]}" "$d/changed"
    pack_slots "$d/changed" > "$d/slots"
    test_archive norito-relational-weight 1
done
# Four other relational matrices have multiple branches. Truncating
# any one to a single weight cannot yield an output contract receipt.
while IFS= read -r record; do
    printf '%s\n' "$record" > "$d/short-relation"
    pack_slots "$d/short-relation" > "$d/slots"
    test_archive norito-relational-shortened 1
done <<'LONG_RELATION'
1909 {"base":"sha256:510e0bcb7b81611208f3e57b083f3b4d258ca9b7ab315bfd84dd962c5e42e143","goal":"sha256:9c427951a6eb25d1f3ea5e06c17be52513c7edca8629d6a4e3fe59a14bac2e76","id":"payload::read_length#s3.postcondition.1","profile":"makoto-linear/3","translation":"relational","weights":[[1]]}
1912 {"base":"sha256:510e0bcb7b81611208f3e57b083f3b4d258ca9b7ab315bfd84dd962c5e42e143","goal":"sha256:0cbd5677c80830a9c5f799684b5516100c9835b3fcfa23204466057e6c15a00a","id":"payload::read_count#s3.postcondition.1","profile":"makoto-linear/3","translation":"relational","weights":[[1]]}
2013 {"base":"sha256:510e0bcb7b81611208f3e57b083f3b4d258ca9b7ab315bfd84dd962c5e42e143","goal":"sha256:3f48f86f5a6f9bcc421780fa18a39f4dcba4137ea530290ecc21182ad64ef25e","id":"payload::write_option#s9.postcondition.1","profile":"makoto-linear/3","translation":"relational","weights":[[1]]}
2251 {"base":"sha256:510e0bcb7b81611208f3e57b083f3b4d258ca9b7ab315bfd84dd962c5e42e143","goal":"sha256:a711f76282ceeea841d58ba80f5cb528774412b880b103b3816e115c93b5bb2e","id":"payload::put_span#s21.precondition.1","profile":"makoto-linear/3","translation":"relational","weights":[[1]]}
LONG_RELATION

sort -n "$d/relational-contexts" "$here/norito.observed" > "$d/observed-contexts"
pack_slots "$d/observed-contexts" > "$d/slots"
test_archive v22-refuses-observed-pack 1 d5238f16c624ba58bab1011d10e77727db7f536147e26916856fc88ddbdda510
mode="archive-replay-v23"
test_archive norito-observed 3 d5238f16c624ba58bab1011d10e77727db7f536147e26916856fc88ddbdda510
grep -q '^makoto-archive-replay/23 total 2804 replayed 2145 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 255 computed 120 encodings 22 recursive 20 functions 7 grounded 26 list_context 12 cuts 2 relational 16 omitted 659$' "$d/out"
cat "$d/out"
for n in 424 887 926 1086 1092 2126 2142; do
    sed "/^$n /s/\\[\\[1\\]\\]/[[0]]/" "$here/norito.observed" > "$d/changed"
    grep -q "^$n .*\\[\\[0\\]\\]}" "$d/changed"
    pack_slots "$d/changed" > "$d/slots"
    test_archive norito-observed-weight 1
done
# An extra marker term and a composite exponent have larger matrices.
# Check fresh singleton substitutions under the newest profile.
while IFS= read -r record; do
    printf '%s\n' "$record" > "$d/short-observation"
    pack_slots "$d/short-observation" > "$d/slots"
    test_archive norito-observation-shortened 1
done <<'LONG_OBSERVATION'
404 {"base":"sha256:510e0bcb7b81611208f3e57b083f3b4d258ca9b7ab315bfd84dd962c5e42e143","goal":"sha256:c2f79f17a928af0740bfe08488a4d054403fc6c0447ab80a6df54caec1b38c36","id":"payload::append_digit#s5.assert.1","profile":"makoto-linear/3","translation":"recursive","weights":[[1]]}
2160 {"base":"sha256:510e0bcb7b81611208f3e57b083f3b4d258ca9b7ab315bfd84dd962c5e42e143","goal":"sha256:b3140d786b373199584d815d3f22ef9598843e5c193afadbbab9043debfc0f82","id":"payload::put_prefix#s16.invariant_entry.5","profile":"makoto-linear/3","translation":"function_bounds","weights":[[1]]}
LONG_OBSERVATION

sort -n "$d/observed-contexts" "$here/norito.core" > "$d/core-contexts"
pack_slots "$d/core-contexts" > "$d/slots"
test_archive v23-refuses-core-pack 1 80f5c0a471d6b3fb7b101ee849c75a266067c3e3f90816f3f78f5e1aaa1a010b
mode="archive-replay-v24"
test_archive norito-core 3 80f5c0a471d6b3fb7b101ee849c75a266067c3e3f90816f3f78f5e1aaa1a010b
grep -q '^makoto-archive-replay/24 total 2804 replayed 2148 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 255 computed 120 encodings 22 recursive 20 functions 7 grounded 26 list_context 12 cuts 2 relational 16 recursive_core 2 affine 1 omitted 656$' "$d/out"
cat "$d/out"
for n in 408 411 427; do
    sed "/^$n /s/\\[\\[1\\]\\]/[[0]]/" "$here/norito.core" > "$d/changed"
    grep -q "^$n .*\\[\\[0\\]\\]}" "$d/changed"
    pack_slots "$d/changed" > "$d/slots"
    test_archive norito-core-weight 1
done

sort -n "$d/core-contexts" "$here/norito.absent" > "$d/absent-contexts"
pack_slots "$d/absent-contexts" > "$d/slots"
test_archive v24-refuses-absent-pack 1 a36a3381406ab70520fa4465b404a710643b57670b884169ad2af4fb784faa87
mode="archive-replay-v25"
test_archive norito-absent 3 a36a3381406ab70520fa4465b404a710643b57670b884169ad2af4fb784faa87
grep -q '^makoto-archive-replay/25 total 2804 replayed 2152 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 258 computed 121 encodings 22 recursive 20 functions 7 grounded 26 list_context 12 cuts 2 relational 16 recursive_core 2 affine 1 omitted 652$' "$d/out"
cat "$d/out"
for n in 1155 1183 1186 2298; do
    sed "/^$n /s/\\[\\[1\\]\\]/[[0]]/" "$here/norito.absent" > "$d/changed"
    grep -q "^$n .*\\[\\[0\\]\\]}" "$d/changed"
    pack_slots "$d/changed" > "$d/slots"
    test_archive norito-absent-weight 1
done
# The retained columns in these cases require a different matrix.
while IFS= read -r record; do
    printf '%s\n' "$record" > "$d/short-absent"
    pack_slots "$d/short-absent" > "$d/slots"
    test_archive norito-absent-shortened 1
done <<'ABSENT_WIDTH'
1066 {"base":"sha256:510e0bcb7b81611208f3e57b083f3b4d258ca9b7ab315bfd84dd962c5e42e143","goal":"sha256:9fa6deca8c32900871a9ae3ae13f43f8eb5d9d172514cf65b7bcc4229b558e66","id":"simdutf8::utf8_cross_word_and_bounded_tail#s35.assert.1","profile":"makoto-linear/3","translation":"computed","weights":[[1]]}
1185 {"base":"sha256:510e0bcb7b81611208f3e57b083f3b4d258ca9b7ab315bfd84dd962c5e42e143","goal":"sha256:3280757e2b5ffd44ce71798e84274800f55ed751fe5dc5c69bb91211aa2058d8","id":"frame::seal_frame#s24.postcondition.1","profile":"makoto-linear/3","translation":"contextual","weights":[[1]]}
2325 {"base":"sha256:510e0bcb7b81611208f3e57b083f3b4d258ca9b7ab315bfd84dd962c5e42e143","goal":"sha256:0f0372b42e6a60bf802fc6dfa31256b324da97575054ea8a39e6d41b09e77319","id":"payload::byte_and_string_payloads#s43.assert.1","profile":"makoto-linear/3","translation":"computed","weights":[[1]]}
ABSENT_WIDTH

sort -n "$d/absent-contexts" "$here/norito.updates" > "$d/updates-contexts"
pack_slots "$d/updates-contexts" > "$d/slots"
test_archive v25-refuses-updates-pack 1 03a666c56a64d487ec8a6016fc5f32b58fcd0e89d8c9935b64be2d9f687e6138
mode="archive-replay-v26"
test_archive norito-updates 3 03a666c56a64d487ec8a6016fc5f32b58fcd0e89d8c9935b64be2d9f687e6138
grep -q '^makoto-archive-replay/26 total 2804 replayed 2162 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 258 computed 121 encodings 22 recursive 28 functions 7 grounded 26 list_context 12 cuts 2 relational 16 recursive_core 2 affine 1 pointwise 2 omitted 642$' "$d/out"
cat "$d/out"
for n in 441 469 602 614 684 712 728 795 807 1615; do
    sed "/^$n /s/\\[\\[1\\]\\]/[[0]]/" "$here/norito.updates" > "$d/changed"
    grep -q "^$n .*\\[\\[0\\]\\]}" "$d/changed"
    pack_slots "$d/changed" > "$d/slots"
    test_archive norito-updates-weight 1
done
# The retained columns in these cases require a different matrix.
while IFS= read -r record; do
    printf '%s\n' "$record" > "$d/short-updates"
    pack_slots "$d/short-updates" > "$d/slots"
    test_archive norito-updates-shortened 1
done <<'UPDATES_WIDTH'
1338 {"base":"sha256:510e0bcb7b81611208f3e57b083f3b4d258ca9b7ab315bfd84dd962c5e42e143","goal":"sha256:61388d0fd321d6b4b334dc27404935849a5d6a0e4e056128c86411d37d320945","id":"frame::extend_crc_range#s11.invariant_entry.2","profile":"makoto-linear/3","translation":"recursive","weights":[[1]]}
2104 {"base":"sha256:510e0bcb7b81611208f3e57b083f3b4d258ca9b7ab315bfd84dd962c5e42e143","goal":"sha256:d6831ad9f6ee12ff58007e06de983e92744be904ae1b7848f16b93b2de6904a9","id":"payload::get_le#s2.invariant_entry.2","profile":"makoto-linear/3","translation":"recursive","weights":[[1]]}
UPDATES_WIDTH

sort -n "$d/updates-contexts" "$here/norito.slice" > "$d/slice-contexts"
pack_slots "$d/slice-contexts" > "$d/slots"
test_archive v26-refuses-slice-pack 1 e095b59ae89334847bd0fd4452f6bb030c8f39ce1847b2ff1a5f43397fc16029
mode="archive-replay-v27"
test_archive norito-slice 3 e095b59ae89334847bd0fd4452f6bb030c8f39ce1847b2ff1a5f43397fc16029
grep -q '^makoto-archive-replay/27 total 2804 replayed 2172 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 258 computed 121 encodings 22 recursive 28 functions 7 grounded 26 list_context 12 cuts 2 relational 16 recursive_core 2 affine 1 pointwise 2 sliced 10 omitted 632$' "$d/out"
cat "$d/out"
for n in 315 683 1398 1400 1798 1942 1992 2098 2120 2244; do
    sed "/^$n /s/\\[\\[1\\]\\]/[[0]]/" "$here/norito.slice" > "$d/changed"
    grep -q "^$n .*\\[\\[0\\]\\]}" "$d/changed"
    pack_slots "$d/changed" > "$d/slots"
    test_archive norito-slice-weight 1
done
# Both receipts are valid for the pinned native checker. This rule
# must refuse them until their retained proposition can be proved.
while IFS= read -r record; do
    printf '%s\n' "$record" > "$d/unsupported-slice"
    pack_slots "$d/unsupported-slice" > "$d/slots"
    test_archive norito-slice-unsupported 1
done <<'SLICE_UNSUPPORTED'
1500 {"base":"sha256:510e0bcb7b81611208f3e57b083f3b4d258ca9b7ab315bfd84dd962c5e42e143","goal":"sha256:9fded75edd091494e0137365c36873936fdb9ee856f6c8ab485f4a725a30b636","id":"frame::write_header#s47.postcondition.2","profile":"makoto-linear/3","translation":"sliced","weights":[[1]]}
2454 {"base":"sha256:510e0bcb7b81611208f3e57b083f3b4d258ca9b7ab315bfd84dd962c5e42e143","goal":"sha256:e749c903dbe9a64e0f94980dea4a51b159752c9d5e5a7e2d7b9e421b407333f9","id":"text::owns_validated_bytes_and_preserves_failures#s13.assert.1","profile":"makoto-linear/3","translation":"sliced","weights":[[1]]}
SLICE_UNSUPPORTED

sort -n "$d/slice-contexts" "$here/norito.endpoints" > "$d/endpoints-contexts"
pack_slots "$d/endpoints-contexts" > "$d/slots"
test_archive v27-refuses-endpoints-pack 1 f2bdd076fa6de9fdb5aa38cd9106a1a2c5a0b43bda09de958149a40e26197c75
mode="archive-replay-v28"
test_archive norito-endpoints 3 f2bdd076fa6de9fdb5aa38cd9106a1a2c5a0b43bda09de958149a40e26197c75
grep -q '^makoto-archive-replay/28 total 2804 replayed 2180 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 262 computed 121 encodings 22 recursive 28 functions 7 grounded 26 list_context 12 cuts 2 relational 19 recursive_core 2 affine 1 pointwise 2 sliced 10 focused 1 omitted 624$' "$d/out"
cat "$d/out"
for n in 271 1157 1377 1471 1607 2020 2023 2434; do
    sed "/^$n /s/\\[\\[1\\]\\]/[[0]]/" "$here/norito.endpoints" > "$d/changed"
    grep -q "^$n .*\\[\\[0\\]\\]}" "$d/changed"
    pack_slots "$d/changed" > "$d/slots"
    test_archive norito-endpoints-weight 1
done
# The retained columns in these cases require a different matrix.
while IFS= read -r record; do
    printf '%s\n' "$record" > "$d/short-endpoints"
    pack_slots "$d/short-endpoints" > "$d/slots"
    test_archive norito-endpoints-shortened 1
done <<'ENDPOINTS_WIDTH'
1909 {"base":"sha256:510e0bcb7b81611208f3e57b083f3b4d258ca9b7ab315bfd84dd962c5e42e143","goal":"sha256:9c427951a6eb25d1f3ea5e06c17be52513c7edca8629d6a4e3fe59a14bac2e76","id":"payload::read_length#s3.postcondition.1","profile":"makoto-linear/3","translation":"relational","weights":[[1]]}
1912 {"base":"sha256:510e0bcb7b81611208f3e57b083f3b4d258ca9b7ab315bfd84dd962c5e42e143","goal":"sha256:0cbd5677c80830a9c5f799684b5516100c9835b3fcfa23204466057e6c15a00a","id":"payload::read_count#s3.postcondition.1","profile":"makoto-linear/3","translation":"relational","weights":[[1]]}
ENDPOINTS_WIDTH

sort -n "$d/endpoints-contexts" "$here/norito.leaves" > "$d/leaves-contexts"
pack_slots "$d/leaves-contexts" > "$d/slots"
test_archive v28-refuses-leaves-pack 1 bd9d51ea9657df314325e2764482b1c42c0c382754b2fd383fe64fe5c4402ea3
mode="archive-replay-v29"
test_archive norito-leaves 3 bd9d51ea9657df314325e2764482b1c42c0c382754b2fd383fe64fe5c4402ea3
grep -q '^makoto-archive-replay/29 total 2804 replayed 2184 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 262 computed 121 encodings 22 recursive 28 functions 7 grounded 26 list_context 12 cuts 2 relational 19 recursive_core 2 affine 1 pointwise 2 sliced 10 focused 1 components 4 omitted 620$' "$d/out"
cat "$d/out"
for n in 1263 1300 1303 1722; do
    sed "/^$n /s/\\[\\[1\\]\\]/[[0]]/" "$here/norito.leaves" > "$d/changed"
    grep -q "^$n .*\\[\\[0\\]\\]}" "$d/changed"
    pack_slots "$d/changed" > "$d/slots"
    test_archive norito-leaves-weight 1
done

sort -n "$d/leaves-contexts" "$here/norito.repeated" > "$d/repeated-contexts"
pack_slots "$d/repeated-contexts" > "$d/slots"
test_archive v29-refuses-repeated-pack 1 ecba3a86aff99192d1254e5e8ff4d77062f48042cf47df6a86bfe9a730da2625
mode="archive-replay-v30"
test_archive norito-repeated 3 ecba3a86aff99192d1254e5e8ff4d77062f48042cf47df6a86bfe9a730da2625
grep -q '^makoto-archive-replay/30 total 2804 replayed 2193 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 262 computed 121 encodings 22 recursive 28 functions 7 grounded 26 list_context 12 cuts 2 relational 19 recursive_core 2 affine 1 pointwise 2 sliced 10 focused 1 components 13 omitted 611$' "$d/out"
cat "$d/out"
for n in 2601 2603 2789 2793 2795 2797 2799 2801 2803; do
    sed "/^$n /s/\\[1\\]\\]}/[0]]}/" "$here/norito.repeated" > "$d/changed"
    grep -q "^$n .*\\[0\\]\\]}" "$d/changed"
    pack_slots "$d/changed" > "$d/slots"
    test_archive norito-repeated-weight 1
done

sort -n "$d/repeated-contexts" "$here/norito.outcomes" > "$d/outcomes-contexts"
pack_slots "$d/outcomes-contexts" > "$d/slots"
test_archive v30-refuses-outcomes-pack 1 fb6ae92de97c51416051cf55af4e76c4337ae91cc82d53e77b41ad24143c2bf5
mode="archive-replay-v31"
test_archive norito-outcomes 3 fb6ae92de97c51416051cf55af4e76c4337ae91cc82d53e77b41ad24143c2bf5
grep -q '^makoto-archive-replay/31 total 2804 replayed 2196 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 262 computed 121 encodings 22 recursive 28 functions 7 grounded 26 list_context 12 cuts 2 relational 19 recursive_core 2 affine 1 pointwise 2 sliced 10 focused 1 components 13 cases 3 omitted 608$' "$d/out"
cat "$d/out"
for n in 1911 1923 1926; do
    sed "/^$n /s/\\[1\\]\\]}/[0]]}/" "$here/norito.outcomes" > "$d/changed"
    grep -q "^$n .*\\[0\\]\\]}" "$d/changed"
    pack_slots "$d/changed" > "$d/slots"
    test_archive norito-outcomes-weight 1
done

sort -n "$d/outcomes-contexts" "$here/norito.equations" > "$d/equations-contexts"
pack_slots "$d/equations-contexts" > "$d/slots"
test_archive v31-refuses-equations-pack 1 2530ed4914f7cd9bf2d9e8da2b48155c876060bfbfcb8aed0ca9d71d00dd7aff
mode="archive-replay-v32"
test_archive norito-equations 3 2530ed4914f7cd9bf2d9e8da2b48155c876060bfbfcb8aed0ca9d71d00dd7aff
grep -q '^makoto-archive-replay/32 total 2804 replayed 2200 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 263 computed 121 encodings 22 recursive 28 functions 10 grounded 26 list_context 12 cuts 2 relational 19 recursive_core 2 affine 1 pointwise 2 sliced 10 focused 1 components 13 cases 3 omitted 604$' "$d/out"
cat "$d/out"
for n in 594 705 977 1807; do
    sed "/^$n /s/\\[\\[1\\]\\]/[[0]]/" "$here/norito.equations" > "$d/changed"
    grep -q "^$n .*\\[\\[0\\]\\]}" "$d/changed"
    pack_slots "$d/changed" > "$d/slots"
    test_archive norito-equations-weight 1
done

sort -n "$d/equations-contexts" "$here/norito.extents" > "$d/extents-contexts"
pack_slots "$d/extents-contexts" > "$d/slots"
test_archive v32-refuses-extents-pack 1 a7822c10a9492385a4781438f830a5b74f3e6ef8c073c756678ff346f2b89abc
mode="archive-replay-v33"
test_archive norito-extents 3 a7822c10a9492385a4781438f830a5b74f3e6ef8c073c756678ff346f2b89abc
grep -q '^makoto-archive-replay/33 total 2804 replayed 2205 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 263 computed 121 encodings 22 recursive 28 functions 10 grounded 26 list_context 12 cuts 2 relational 19 recursive_core 2 affine 1 pointwise 2 sliced 10 focused 1 components 13 cases 3 exits 5 omitted 599$' "$d/out"
cat "$d/out"
for n in 606 622 799 820 1417; do
    sed "/^$n /s/\\[\\[1\\]\\]/[[0]]/" "$here/norito.extents" > "$d/changed"
    grep -q "^$n .*\\[\\[0\\]\\]}" "$d/changed"
    pack_slots "$d/changed" > "$d/slots"
    test_archive norito-extents-weight 1
done

sort -n "$d/extents-contexts" "$here/norito.predicates" > "$d/predicates-contexts"
pack_slots "$d/predicates-contexts" > "$d/slots"
test_archive v33-refuses-predicates-pack 1 39b2a8a745183b9df2997cf3f520489cdecb848a387ef2a9619d518d67579399
mode="archive-replay-v34"
test_archive norito-predicates 3 39b2a8a745183b9df2997cf3f520489cdecb848a387ef2a9619d518d67579399
grep -q '^makoto-archive-replay/34 total 2804 replayed 2206 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 263 computed 121 encodings 22 recursive 28 functions 10 grounded 26 list_context 12 cuts 2 relational 19 recursive_core 2 affine 1 pointwise 2 sliced 10 focused 1 components 13 cases 3 exits 6 omitted 598$' "$d/out"
cat "$d/out"
sed "/^2097 /s/\\[\\[1\\]\\]/[[0]]/" "$here/norito.predicates" > "$d/changed"
grep -q "^2097 .*\\[\\[0\\]\\]}" "$d/changed"
pack_slots "$d/changed" > "$d/slots"
test_archive norito-predicates-weight 1

sort -n "$d/predicates-contexts" "$here/norito.traversal" > "$d/traversal-contexts"
pack_slots "$d/traversal-contexts" > "$d/slots"
test_archive v34-refuses-traversal-pack 1 47c2f63264e0525632de2759db617896d268101c0906c9a3582bfd902573dbf3
mode="archive-replay-v35"
test_archive norito-traversal 3 47c2f63264e0525632de2759db617896d268101c0906c9a3582bfd902573dbf3
grep -q '^makoto-archive-replay/35 total 2804 replayed 2210 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 263 computed 121 encodings 22 recursive 32 functions 10 grounded 26 list_context 12 cuts 2 relational 19 recursive_core 2 affine 1 pointwise 2 sliced 10 focused 1 components 13 cases 3 exits 6 omitted 594$' "$d/out"
cat "$d/out"
for n in 892 899 915 933; do
    sed -n "/^$n /p" "$here/norito.traversal" > "$d/original-walk"
    for edit in 's/\[1\]/[0]/' 's/,\[1\]//' 's/\[1\]/[1,0]/' 's/\[1\]\]/[1],[1]]/'; do
        sed "$edit" "$d/original-walk" > "$d/changed"
        if cmp -s "$d/original-walk" "$d/changed"; then exit 1;fi
        pack_slots "$d/changed" > "$d/slots"
        test_archive altered-walk-evidence 1
    done
done

sort -n "$d/traversal-contexts" "$here/norito.suffixes" > "$d/suffixes-contexts"
pack_slots "$d/suffixes-contexts" > "$d/slots"
test_archive v35-refuses-suffixes-pack 1 dc4a049e1c817dbf0e6f4dd29d51eca81c332214b69797b6b827f542702cc616
mode="archive-replay-v36"
test_archive norito-suffixes 3 dc4a049e1c817dbf0e6f4dd29d51eca81c332214b69797b6b827f542702cc616
grep -q '^makoto-archive-replay/36 total 2804 replayed 2212 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 263 computed 121 encodings 22 recursive 34 functions 10 grounded 26 list_context 12 cuts 2 relational 19 recursive_core 2 affine 1 pointwise 2 sliced 10 focused 1 components 13 cases 3 exits 6 omitted 592$' "$d/out"
cat "$d/out"
for n in 959 968; do
    sed -n "/^$n /p" "$here/norito.suffixes" > "$d/original-suffix"
    for edit in 's/\[1\]/[0]/' 's/\[1\]/[1,0]/' 's/\[1\]\]/[1],[1]]/'; do
        sed "$edit" "$d/original-suffix" > "$d/changed"
        if cmp -s "$d/original-suffix" "$d/changed"; then exit 1;fi
        pack_slots "$d/changed" > "$d/slots"
        test_archive altered-suffix-evidence 1
    done
done
sed -n '/^959 /s/,\[1\]//p' "$here/norito.suffixes" > "$d/changed"
pack_slots "$d/changed" > "$d/slots"
test_archive missing-suffix-upper-bound 1

sort -n "$d/suffixes-contexts" "$here/norito.validators" > "$d/validators-contexts"
pack_slots "$d/validators-contexts" > "$d/slots"
test_archive v36-refuses-validators-pack 1 67d009d7614fe7df2d506464edcfdbeb5d184217559cb3cc4099dc969fbf4d53
mode="archive-replay-v37"
test_archive norito-validators 3 67d009d7614fe7df2d506464edcfdbeb5d184217559cb3cc4099dc969fbf4d53
grep -q '^makoto-archive-replay/37 total 2804 replayed 2216 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 263 computed 121 encodings 22 recursive 38 functions 10 grounded 26 list_context 12 cuts 2 relational 19 recursive_core 2 affine 1 pointwise 2 sliced 10 focused 1 components 13 cases 3 exits 6 omitted 588$' "$d/out"
cat "$d/out"
for n in 966 979 992 1052; do
    sed "/^$n /s/\\[\\[1\\]\\]/[[0]]/" "$here/norito.validators" > "$d/changed"
    grep -q "^$n .*\\[\\[0\\]\\]}" "$d/changed"
    pack_slots "$d/changed" > "$d/slots"
    test_archive norito-validators-weight 1
done
# The retained columns in these cases require a different matrix.
while IFS= read -r record; do
    printf '%s\n' "$record" > "$d/short-validators"
    pack_slots "$d/short-validators" > "$d/slots"
    test_archive norito-validators-shortened 1
done <<'VALIDATORS_WIDTH'
879 {"base":"sha256:510e0bcb7b81611208f3e57b083f3b4d258ca9b7ab315bfd84dd962c5e42e143","goal":"sha256:f984dac139e6c5d5de74269a62dae05fb4e8694c1034b5163158c732f7a0e2fb","id":"simdutf8::valid_utf8#s9.invariant_preserved.6","profile":"makoto-linear/3","translation":"recursive","weights":[[1]]}
1003 {"base":"sha256:510e0bcb7b81611208f3e57b083f3b4d258ca9b7ab315bfd84dd962c5e42e143","goal":"sha256:82996cefc916200ae017559f2071272aa7215a47d7b0f4158a29678853a62e05","id":"simdutf8::utf8_words#s2.invariant_preserved.2","profile":"makoto-linear/3","translation":"recursive","weights":[[1]]}
1036 {"base":"sha256:510e0bcb7b81611208f3e57b083f3b4d258ca9b7ab315bfd84dd962c5e42e143","goal":"sha256:69c6272a73af4cc03085fc9eec385fca3167312b4cf4be973262b1cc7ff97371","id":"simdutf8::utf8_words#s53.postcondition.1","profile":"makoto-linear/3","translation":"recursive","weights":[[1]]}
VALIDATORS_WIDTH

sort -n "$d/validators-contexts" "$here/norito.strides" > "$d/strides-contexts"
pack_slots "$d/strides-contexts" > "$d/slots"
test_archive v37-refuses-strides-pack 1 4037aa09bae7a0bb8c18bb5c26d9906899f69edc5bde3d6c01d784b6db0bd335
mode="archive-replay-v38"
test_archive norito-strides 3 4037aa09bae7a0bb8c18bb5c26d9906899f69edc5bde3d6c01d784b6db0bd335
grep -q '^makoto-archive-replay/38 total 2804 replayed 2219 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 263 computed 121 encodings 22 recursive 41 functions 10 grounded 26 list_context 12 cuts 2 relational 19 recursive_core 2 affine 1 pointwise 2 sliced 10 focused 1 components 13 cases 3 exits 6 omitted 585$' "$d/out"
cat "$d/out"
for n in 879 1003 1036; do
    sed -n "/^$n /p" "$here/norito.strides" > "$d/original-stride"
    for edit in 's/\[1\]/[0]/' 's/,\[1\]//' 's/\[1\]/[1,0]/' 's/\[1\]\]/[1],[1]]/'; do
        sed "$edit" "$d/original-stride" > "$d/changed"
        if cmp -s "$d/original-stride" "$d/changed"; then exit 1;fi
        pack_slots "$d/changed" > "$d/slots"
        test_archive altered-stride-evidence 1
    done
done

sort -n "$d/strides-contexts" "$here/norito.inverted" > "$d/inverted-contexts"
pack_slots "$d/inverted-contexts" > "$d/slots"
test_archive v38-refuses-inverted-pack 1 1168de0b71d768a53e19c1e2263a96af0bb4c8cc78ab91f12f0d0b461a7a89eb
mode="archive-replay-v39"
test_archive norito-inverted 3 1168de0b71d768a53e19c1e2263a96af0bb4c8cc78ab91f12f0d0b461a7a89eb
grep -q '^makoto-archive-replay/39 total 2804 replayed 2220 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 263 computed 121 encodings 22 recursive 41 functions 10 grounded 26 list_context 12 cuts 2 relational 19 recursive_core 2 affine 1 pointwise 2 sliced 10 focused 1 components 13 cases 3 exits 6 inverted_cases 1 omitted 584$' "$d/out"
cat "$d/out"
for edit in 's/\[1\]/[0]/' 's/\[1\]/[1,0]/' 's/integer_relations/bounds/' 's/inverted_cases/components/' 's/inverted_cases/cases/'; do
    sed "$edit" "$here/norito.inverted" > "$d/changed"
    if cmp -s "$here/norito.inverted" "$d/changed"; then exit 1; fi
    pack_slots "$d/changed" > "$d/slots"
    test_archive altered-inverted-evidence 1
done

sort -n "$d/inverted-contexts" "$here/norito.offsets" > "$d/offsets-contexts"
pack_slots "$d/offsets-contexts" > "$d/slots"
test_archive v39-refuses-offsets-pack 1 fae8da876d3945c175018f051129530b31e29fa57811dde2071b65f9ed6dd779
mode="archive-replay-v40"
test_archive norito-offsets 3 fae8da876d3945c175018f051129530b31e29fa57811dde2071b65f9ed6dd779
grep -q '^makoto-archive-replay/40 total 2804 replayed 2223 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 263 computed 121 encodings 22 recursive 41 functions 10 grounded 26 list_context 12 cuts 2 relational 19 recursive_core 2 affine 1 pointwise 2 sliced 10 focused 1 components 16 cases 3 exits 6 inverted_cases 1 omitted 581$' "$d/out"
cat "$d/out"
for n in 1168 1170 1172; do
    sed "/^$n /s/\\[\\[1\\]\\]/[[0]]/" "$here/norito.offsets" > "$d/changed"
    grep -q "^$n .*\\[\\[0\\]\\]}" "$d/changed"
    pack_slots "$d/changed" > "$d/slots"
    test_archive norito-offsets-weight 1
done

sort -n "$d/offsets-contexts" "$here/norito.forwarded" > "$d/forwarded-contexts"
pack_slots "$d/forwarded-contexts" > "$d/slots"
test_archive v40-refuses-forwarded-pack 1 f4bdf5b5367416c32fc1a924fb7c032ef378030153f5218e76710ac94f2a8d07
mode="archive-replay-v41"
test_archive norito-forwarded 3 f4bdf5b5367416c32fc1a924fb7c032ef378030153f5218e76710ac94f2a8d07
grep -q '^makoto-archive-replay/41 total 2804 replayed 2224 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 263 computed 121 encodings 22 recursive 41 functions 10 grounded 26 list_context 12 cuts 2 relational 19 recursive_core 2 affine 1 pointwise 2 sliced 10 focused 1 components 16 cases 3 exits 6 inverted_cases 1 frame_return 1 omitted 580$' "$d/out"
cat "$d/out"
for edit in 's/\[1\]/[0]/' 's/\[1\]/[1,0]/' 's/\[1\]/[1],[1]/' 's/frame_return/frames/'; do
    sed "$edit" "$here/norito.forwarded" > "$d/changed"
    if cmp -s "$here/norito.forwarded" "$d/changed"; then exit 1; fi
    pack_slots "$d/changed" > "$d/slots"
    test_archive altered-forwarded-evidence 1
done

sort -n "$d/forwarded-contexts" "$here/norito.marked" > "$d/marked-contexts"
pack_slots "$d/marked-contexts" > "$d/slots"
test_archive v41-refuses-marked-pack 1 9f932c6212af2edc992b3249e34d84b8345069f4a5293a855ca68795631c9d9e
mode="archive-replay-v42"
test_archive norito-marked 3 9f932c6212af2edc992b3249e34d84b8345069f4a5293a855ca68795631c9d9e
grep -q '^makoto-archive-replay/42 total 2804 replayed 2225 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 263 computed 121 encodings 22 recursive 42 functions 10 grounded 26 list_context 12 cuts 2 relational 19 recursive_core 2 affine 1 pointwise 2 sliced 10 focused 1 components 16 cases 3 exits 6 inverted_cases 1 frame_return 1 omitted 579$' "$d/out"
cat "$d/out"
for edit in 's/\[1\]/[0]/' 's/,\[1\]/,[0]/' 's/\[1\]/[1,0]/' 's/,\[1\]//' 's/\[1\]/[1],[1]/'; do
    sed "$edit" "$here/norito.marked" > "$d/changed"
    if cmp -s "$here/norito.marked" "$d/changed"; then exit 1; fi
    pack_slots "$d/changed" > "$d/slots"
    test_archive altered-marked-evidence 1
done

sort -n "$d/marked-contexts" "$here/norito.layouts" > "$d/layouts-contexts"
pack_slots "$d/layouts-contexts" > "$d/slots"
test_archive v42-refuses-layouts-pack 1 17c2570b807e4b81c7cbc5a4efbbc1b28affcb8c513af835cbe4406d04e7053f
mode="archive-replay-v43"
test_archive norito-layouts 3 17c2570b807e4b81c7cbc5a4efbbc1b28affcb8c513af835cbe4406d04e7053f
grep -q '^makoto-archive-replay/43 total 2804 replayed 2226 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 263 computed 121 encodings 22 recursive 42 functions 10 grounded 26 list_context 12 cuts 2 relational 19 recursive_core 2 affine 1 pointwise 2 sliced 10 focused 1 components 16 cases 4 exits 6 inverted_cases 1 frame_return 1 omitted 578$' "$d/out"
cat "$d/out"
for edit in 's/\[1\]/[0]/' 's/,\[1\]/,[0]/' 's/\[1\]/[1,0]/' 's/,\[1\]//' 's/\[1\]/[1],[1]/' 's/"bounds"/"congruence"/'; do
    sed "$edit" "$here/norito.layouts" > "$d/changed"
    if cmp -s "$here/norito.layouts" "$d/changed"; then exit 1; fi
    pack_slots "$d/changed" > "$d/slots"
    test_archive altered-layout-evidence 1
done
