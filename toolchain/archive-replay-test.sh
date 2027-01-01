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


join_defs='namespace MakotoPkg

def m_sample.sf_slice (x0_seed : Int) (x0_data : List Int) (x0_begin : Int) (x0_end : Int) : Int :=
  x0_seed

end MakotoPkg
'
definitions=$join_defs
defs=$(printf '%s' "$definitions" | tagged definitions)
join_single='∀ (x0_data : List Int) (x0_at : Int) (x1_at : Int) (t0_0 : Bool) (cr4 : Option Int) (t1_0 : Option Int),\n  (h1 : x0_data = ([(0 : Int), (255 : Int), (1 : Int)] : List Int)) →\n  (h2 : ((Makoto.Seq.len x0_data) = (3 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (3 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int)))))) →\n  (h3 : x0_at = (0 : Int)) →\n  (h4 : ((0 : Int) ≤ x0_at) ∧ (x0_at ≤ (18446744073709551615 : Int))) →\n  (h5 : ((0 : Int) ≤ x1_at) ∧ (x1_at ≤ (18446744073709551615 : Int))) →\n  (h6 : t0_0 = (decide (x1_at ≤ (3 : Int)))) →\n  (h7 : t0_0 = true) →\n  (h8 : ∀ w0 : Int, (cr4 = (some w0)) → (((0 : Int) ≤ w0) ∧ (w0 ≤ (18446744073709551615 : Int)))) →\n  (h9 : match cr4 with | some b0_value => ((((0 : Int) ≤ x1_at) ∧ (x1_at ≤ (Makoto.Seq.len x0_data))) ∧ (b0_value = (MakotoPkg.m_sample.sf_slice (0 : Int) x0_data (0 : Int) x1_at))) | none => ((x1_at < (0 : Int)) ∨ (x1_at > (Makoto.Seq.len x0_data)))) →\n  (h10 : t1_0 = cr4) →\n  (h11 : (Option.isSome t1_0) = false) →\n  False'
join_pair='∀ (x0_data : List Int) (x0_at : Int) (x1_at : Int) (t0_0 : Bool) (cr7 : Option Int) (t6_0 : Option Int) (x0_bad : Option Int) (cr8 : Option Int) (t7_0 : Option Int) (x0_over : Option Int),\n  (h1 : x0_data = ([(0 : Int), (255 : Int), (1 : Int)] : List Int)) →\n  (h2 : ((Makoto.Seq.len x0_data) = (3 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (3 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int)))))) →\n  (h3 : x0_at = (0 : Int)) →\n  (h4 : ((0 : Int) ≤ x0_at) ∧ (x0_at ≤ (18446744073709551615 : Int))) →\n  (h5 : ((0 : Int) ≤ x1_at) ∧ (x1_at ≤ (18446744073709551615 : Int))) →\n  (h6 : t0_0 = (decide (x1_at ≤ (3 : Int)))) →\n  (h7 : t0_0 = false) →\n  (h8 : ∀ w0 : Int, (cr7 = (some w0)) → (((0 : Int) ≤ w0) ∧ (w0 ≤ (18446744073709551615 : Int)))) →\n  (h9 : match cr7 with | some b0_value => ((((3 : Int) ≤ (2 : Int)) ∧ ((2 : Int) ≤ (Makoto.Seq.len x0_data))) ∧ (b0_value = (MakotoPkg.m_sample.sf_slice (11 : Int) x0_data (3 : Int) (2 : Int)))) | none => (((2 : Int) < (3 : Int)) ∨ ((2 : Int) > (Makoto.Seq.len x0_data)))) →\n  (h10 : t6_0 = cr7) →\n  (h11 : x0_bad = t6_0) →\n  (h12 : ∀ w0 : Int, (x0_bad = (some w0)) → (((0 : Int) ≤ w0) ∧ (w0 ≤ (18446744073709551615 : Int)))) →\n  (h13 : ∀ w0 : Int, (cr8 = (some w0)) → (((0 : Int) ≤ w0) ∧ (w0 ≤ (18446744073709551615 : Int)))) →\n  (h14 : match cr8 with | some b0_value => ((((2 : Int) ≤ (4 : Int)) ∧ ((4 : Int) ≤ (Makoto.Seq.len x0_data))) ∧ (b0_value = (MakotoPkg.m_sample.sf_slice (3 : Int) x0_data (2 : Int) (4 : Int)))) | none => (((4 : Int) < (2 : Int)) ∨ ((4 : Int) > (Makoto.Seq.len x0_data)))) →\n  (h15 : t7_0 = cr8) →\n  (h16 : x0_over = t7_0) →\n  (h17 : ∀ w0 : Int, (x0_over = (some w0)) → (((0 : Int) ≤ w0) ∧ (w0 ≤ (18446744073709551615 : Int)))) →\n  (x0_bad = (none : Option Int)) ∧ (x0_over = (none : Option Int))'
for claim in "$join_single" "$join_pair"; do
    relation "$claim" contextual
    mode="archive-replay-v43"
    test_archive v43-refuses-join 1
    mode="archive-replay-v44"
    test_archive join-original 0
    for weights in '[]' '[[1,0]]' '[[0]]' '[[1],[1]]'; do
        relation "$claim" contextual "$weights"
        test_archive join-weights 1
    done
    for edit in 's/(255 : Int),/(256 : Int),/' 's/x0_data) = (3/x0_data) = (4/' 's/x0_at = (0/x0_at = (1/' 's/x1_at ≤ (3/x1_at ≤ (4/' 's/x1_at/x9_z0/g' 's/sf_slice/sf_missing/' 's/none =>/some =>/'; do
        altered=$(printf '%s' "$claim" | sed "$edit")
        [ "$altered" != "$claim" ]
        relation "$altered" contextual
        test_archive join-terms 1
    done
done
for edit in 's/t0_0 = true/t0_0 = false/' 's/x1_at > (Makoto/x1_at ≥ (Makoto/' 's/isSome t1_0) = false/isSome t1_0) = true/' 's/False$/True/'; do
    altered=$(printf '%s' "$join_single" | sed "$edit")
    [ "$altered" != "$join_single" ]
    relation "$altered" contextual
    test_archive join-guard 1
done
for edit in 's/x0_over = t7_0/x0_bad = t7_0/' 's/(4 : Int)/(3 : Int)/g' 's/(2 : Int)/(3 : Int)/g' 's/x0_bad = (none : Option Int)/x0_bad = (some (0 : Int))/'; do
    altered=$(printf '%s' "$join_pair" | sed "$edit")
    [ "$altered" != "$join_pair" ]
    relation "$altered" contextual
    test_archive join-pair 1
done
for edit in 's/x0_end : Int/x0_begin : Int/' 's/x0_data : List Int/x0_data : Int/' 's/) : Int :=/) : Bool :=/'; do
    definitions=$(printf '%s' "$join_defs" | sed "$edit")
    definitions="$definitions
"
    [ "$definitions" != "$join_defs" ]
    defs=$(printf '%s' "$definitions" | tagged definitions)
    relation "$join_single" contextual
    test_archive join-declaration 1
done
echo 'Guarded option intervals, ordered aliases and complete witness rows passed.'


prefix_defs='namespace MakotoPkg

def m_copy.sf_update (x0_before : List Int) (x0_after : List Int) (x0_at : Int) (x0_next : Int) : Prop :=
  ((((0 : Int) ≤ x0_at) ∧ ((x0_at ≤ x0_next) ∧ (x0_next ≤ (Makoto.Seq.len x0_after)))) ∧ ((Makoto.Seq.len x0_before) = (Makoto.Seq.len x0_after))) ∧ (∀ b4_i : Int, (((0 : Int) ≤ b4_i) ∧ (b4_i < (Makoto.Seq.len x0_before))) → (((b4_i < x0_at) ∨ (b4_i ≥ x0_next)) → ((Makoto.Seq.get x0_after b4_i) = (Makoto.Seq.get x0_before b4_i))))

end MakotoPkg
'
definitions=$prefix_defs
defs=$(printf '%s' "$definitions" | tagged definitions)
prefix_complete='∀ (x0_dest : List Int) (x0_at : Int) (x0_src : List Int) (x0_done : Int),\n  (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_dest)) ∧ (((Makoto.Seq.len x0_dest) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_dest)) → (((0 : Int) ≤ (Makoto.Seq.get x0_dest w0)) ∧ ((Makoto.Seq.get x0_dest w0) ≤ (255 : Int))))))) →\n  (h2 : ((0 : Int) ≤ x0_at) ∧ (x0_at ≤ (18446744073709551615 : Int))) →\n  (h3 : ((0 : Int) ≤ (Makoto.Seq.len x0_src)) ∧ (((Makoto.Seq.len x0_src) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_src)) → (((0 : Int) ≤ (Makoto.Seq.get x0_src w0)) ∧ ((Makoto.Seq.get x0_src w0) ≤ (255 : Int))))))) →\n  (h4 : (x0_at ≤ (Makoto.Seq.len x0_dest)) ∧ ((Makoto.Seq.len x0_src) ≤ ((Makoto.Seq.len x0_dest) - x0_at))) →\n  (h5 : x0_done = (0 : Int)) →\n  (h6 : ((0 : Int) ≤ x0_done) ∧ (x0_done ≤ (18446744073709551615 : Int))) →\n  (h7 : x0_done ≤ (Makoto.Seq.len x0_src)) →\n  (h8 : MakotoPkg.m_copy.sf_update x0_dest x0_dest x0_at (x0_at + x0_done)) →\n  ∀ b3_k : Int, (((0 : Int) ≤ b3_k) ∧ (b3_k < x0_done)) → ((Makoto.Seq.get x0_dest (x0_at + b3_k)) = (Makoto.Seq.get x0_src b3_k))'
prefix_counted='∀ (x0_dest : List Int) (x0_at : Int) (x0_src : List Int) (x0_count : Int) (x0_done : Int),\n  (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_dest)) ∧ (((Makoto.Seq.len x0_dest) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_dest)) → (((0 : Int) ≤ (Makoto.Seq.get x0_dest w0)) ∧ ((Makoto.Seq.get x0_dest w0) ≤ (255 : Int))))))) →\n  (h2 : ((0 : Int) ≤ x0_at) ∧ (x0_at ≤ (18446744073709551615 : Int))) →\n  (h3 : ((0 : Int) ≤ (Makoto.Seq.len x0_src)) ∧ (((Makoto.Seq.len x0_src) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_src)) → (((0 : Int) ≤ (Makoto.Seq.get x0_src w0)) ∧ ((Makoto.Seq.get x0_src w0) ≤ (255 : Int))))))) →\n  (h4 : ((0 : Int) ≤ x0_count) ∧ (x0_count ≤ (18446744073709551615 : Int))) →\n  (h5 : ((x0_at ≤ (Makoto.Seq.len x0_dest)) ∧ (x0_count ≤ ((Makoto.Seq.len x0_dest) - x0_at))) ∧ (x0_count ≤ (Makoto.Seq.len x0_src))) →\n  (h6 : x0_done = (0 : Int)) →\n  (h7 : ((0 : Int) ≤ x0_done) ∧ (x0_done ≤ (18446744073709551615 : Int))) →\n  (h8 : x0_done ≤ x0_count) →\n  ∀ b3_k : Int, (((0 : Int) ≤ b3_k) ∧ (b3_k < x0_done)) → ((Makoto.Seq.get x0_dest (x0_at + b3_k)) = (Makoto.Seq.get x0_src b3_k))'
for claim in "$prefix_counted" "$prefix_complete"; do
    relation "$claim" contextual
    mode="archive-replay-v44"
    test_archive v44-refuses-prefix 1
    mode="archive-replay-v45"
    test_archive copy-empty-prefix 0
    for weights in '[]' '[[0]]' '[[1,0]]' '[[1],[1]]'; do
        relation "$claim" contextual "$weights"
        test_archive copy-prefix-weight 1
    done
    for edit in 's/x0_done = (0/x0_done = (1/' 's/b3_k < x0_done/b3_k ≤ x0_done/' 's/x0_at + b3_k/x0_at + x0_done/' 's/∀ b3_k/∀ b3_m/' 's/x0_done/x9_index/g' 's/(x0_done : Int)/(x0_done : Bool)/' 's/67108864/67108863/'; do
        altered=$(printf '%s' "$claim" | sed "$edit")
        [ "$altered" != "$claim" ]
        relation "$altered" contextual
        test_archive copy-prefix-term 1
    done
done
for edit in 's/x0_dest x0_dest/x0_dest x0_src/' 's/x0_at + x0_done/x0_at + (1 : Int)/' 's/sf_update/sf_other/'; do
    altered=$(printf '%s' "$prefix_complete" | sed "$edit")
    [ "$altered" != "$prefix_complete" ]
    relation "$altered" contextual
    test_archive copy-prefix-frame 1
done
for edit in 's/x0_after b4_i/x0_before b4_i/' 's/x0_at ≤ x0_next/x0_at < x0_next/' 's/x0_next : Int/x0_at : Int/'; do
    definitions=$(printf '%s' "$prefix_defs" | sed "$edit")
    definitions="$definitions
"
    [ "$definitions" != "$prefix_defs" ]
    defs=$(printf '%s' "$definitions" | tagged definitions)
    relation "$prefix_complete" contextual
    test_archive copy-prefix-contract 1
done
echo 'Empty copy ranges, list reads, frame declaration and witness rows passed.'


writer_defs='namespace MakotoPkg

def m_early.sf_update (x0_before : List Int) (x0_after : List Int) (x0_at : Int) (x0_next : Int) : Prop :=
  ((((0 : Int) ≤ x0_at) ∧ ((x0_at ≤ x0_next) ∧ (x0_next ≤ (Makoto.Seq.len x0_after)))) ∧ ((Makoto.Seq.len x0_before) = (Makoto.Seq.len x0_after))) ∧ (∀ b4_i : Int, (((0 : Int) ≤ b4_i) ∧ (b4_i < (Makoto.Seq.len x0_before))) → (((b4_i < x0_at) ∨ (b4_i ≥ x0_next)) → ((Makoto.Seq.get x0_after b4_i) = (Makoto.Seq.get x0_before b4_i))))

def m_early.sf_word (x0_data : List Int) (x0_at : Int) (x0_width : Int) : Int :=
  @dite Int ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ ((((0 : Int) ≤ x0_at) ∧ ((0 : Int) ≤ x0_width)) ∧ ((x0_at + x0_width) ≤ (Makoto.Seq.len x0_data)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_width = (0 : Int) then (0 : Int) else ((Makoto.Seq.get x0_data x0_at) + ((256 : Int) * (MakotoPkg.m_early.sf_word x0_data (x0_at + (1 : Int)) (x0_width - (1 : Int)))))) (fun g0 => (0 : Int))
termination_by (x0_width + (1 : Int)).toNat
decreasing_by makoto_decreasing

end MakotoPkg
'
definitions=$writer_defs
defs=$(printf '%s' "$definitions" | tagged definitions)
writer_byte='∀ (x0_dst : List Int) (x0_position : Int) (x0_value : Bool) (t0_0 : Int) (t1_0 : Bool) (t2_0 : Option Int),\n  (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_dst)) ∧ (((Makoto.Seq.len x0_dst) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_dst)) → (((0 : Int) ≤ (Makoto.Seq.get x0_dst w0)) ∧ ((Makoto.Seq.get x0_dst w0) ≤ (255 : Int))))))) →\n  (h2 : ((0 : Int) ≤ x0_position) ∧ (x0_position ≤ (18446744073709551615 : Int))) →\n  (h3 : t0_0 = (Makoto.Seq.len x0_dst)) →\n  (h4 : ((0 : Int) ≤ t0_0) ∧ (t0_0 ≤ (18446744073709551615 : Int))) →\n  (h5 : t1_0 = (decide (x0_position ≥ t0_0))) →\n  (h6 : t1_0 = true) →\n  (h7 : t2_0 = (none : Option Int)) →\n  (h8 : ∀ w0 : Int, (t2_0 = (some w0)) → (((0 : Int) ≤ w0) ∧ (w0 ≤ (18446744073709551615 : Int)))) →\n  match t2_0 with | some b0_n => (((MakotoPkg.m_early.sf_update x0_dst x0_dst x0_position b0_n) ∧ (b0_n = (x0_position + (1 : Int)))) ∧ ((Makoto.Seq.get x0_dst x0_position) = (if x0_value = true then (1 : Int) else (0 : Int)))) | none => ((x0_dst = x0_dst) ∧ (x0_position ≥ (Makoto.Seq.len x0_dst)))'
writer_scalar='∀ (x0_dst : List Int) (x0_position : Int) (x0_value : Int) (t0_0 : Int) (cr1 : Bool) (t1_0 : Bool) (t2_0 : Bool) (t3_0 : Option Int),\n  (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_dst)) ∧ (((Makoto.Seq.len x0_dst) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_dst)) → (((0 : Int) ≤ (Makoto.Seq.get x0_dst w0)) ∧ ((Makoto.Seq.get x0_dst w0) ≤ (255 : Int))))))) →\n  (h2 : ((0 : Int) ≤ x0_position) ∧ (x0_position ≤ (18446744073709551615 : Int))) →\n  (h3 : ((0 : Int) ≤ x0_value) ∧ (x0_value ≤ (4294967295 : Int))) →\n  (h4 : t0_0 = x0_value) →\n  (h5 : ((0 : Int) ≤ t0_0) ∧ (t0_0 ≤ (18446744073709551615 : Int))) →\n  (h6 : (cr1 = true) ↔ ((t0_0 ≤ (1114111 : Int)) ∧ ((t0_0 < (55296 : Int)) ∨ (t0_0 > (57343 : Int))))) →\n  (h7 : t1_0 = cr1) →\n  (h8 : t2_0 = (!t1_0)) →\n  (h9 : t2_0 = true) →\n  (h10 : t3_0 = (none : Option Int)) →\n  (h11 : ∀ w0 : Int, (t3_0 = (some w0)) → (((0 : Int) ≤ w0) ∧ (w0 ≤ (18446744073709551615 : Int)))) →\n  match t3_0 with | some b0_n => (((((MakotoPkg.m_early.sf_update x0_dst x0_dst x0_position b0_n) ∧ (b0_n = (x0_position + (4 : Int)))) ∧ (x0_value ≤ (1114111 : Int))) ∧ ((x0_value < (55296 : Int)) ∨ (x0_value > (57343 : Int)))) ∧ ((MakotoPkg.m_early.sf_word x0_dst x0_position (4 : Int)) = x0_value)) | none => ((x0_dst = x0_dst) ∧ ((((x0_position + (4 : Int)) > (Makoto.Seq.len x0_dst)) ∨ (x0_value > (1114111 : Int))) ∨ (((55296 : Int) ≤ x0_value) ∧ (x0_value ≤ (57343 : Int)))))'
writer_pair='∀ (x0_dst : List Int) (x0_position : Int) (x0_low : Int) (x0_high : Int) (t0_0 : Int) (cr1 : Bool) (t1_0 : Bool) (t2_0 : Bool) (t3_0 : Option Int),\n  (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_dst)) ∧ (((Makoto.Seq.len x0_dst) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_dst)) → (((0 : Int) ≤ (Makoto.Seq.get x0_dst w0)) ∧ ((Makoto.Seq.get x0_dst w0) ≤ (255 : Int))))))) →\n  (h2 : ((0 : Int) ≤ x0_position) ∧ (x0_position ≤ (18446744073709551615 : Int))) →\n  (h3 : ((0 : Int) ≤ x0_low) ∧ (x0_low ≤ (18446744073709551615 : Int))) →\n  (h4 : ((0 : Int) ≤ x0_high) ∧ (x0_high ≤ (18446744073709551615 : Int))) →\n  (h5 : t0_0 = (Makoto.Seq.len x0_dst)) →\n  (h6 : ((0 : Int) ≤ t0_0) ∧ (t0_0 ≤ (18446744073709551615 : Int))) →\n  (h7 : (cr1 = true) ↔ ((x0_position + (16 : Int)) ≤ t0_0)) →\n  (h8 : t1_0 = cr1) →\n  (h9 : t2_0 = (!t1_0)) →\n  (h10 : t2_0 = true) →\n  (h11 : t3_0 = (none : Option Int)) →\n  (h12 : ∀ w0 : Int, (t3_0 = (some w0)) → (((0 : Int) ≤ w0) ∧ (w0 ≤ (18446744073709551615 : Int)))) →\n  match t3_0 with | some b0_n => ((((MakotoPkg.m_early.sf_update x0_dst x0_dst x0_position b0_n) ∧ (b0_n = (x0_position + (16 : Int)))) ∧ ((MakotoPkg.m_early.sf_word x0_dst x0_position (8 : Int)) = x0_low)) ∧ ((MakotoPkg.m_early.sf_word x0_dst (x0_position + (8 : Int)) (8 : Int)) = x0_high)) | none => ((x0_dst = x0_dst) ∧ ((x0_position + (16 : Int)) > (Makoto.Seq.len x0_dst)))'
for claim in "$writer_byte" "$writer_scalar" "$writer_pair"; do
    relation "$claim" contextual
    mode="archive-replay-v45"
    test_archive v45-refuses-return 1
    mode="archive-replay-v46"
    test_archive failed-write 0
    for weights in '[]' '[[1,0]]' '[[0]]' '[[1],[1]]'; do
        relation "$claim" contextual "$weights"
        test_archive failed-write-weight 1
    done
    for edit in 's/(none : Option Int)/(some (1 : Int))/' 's/x0_position/x9_spec_result/g' 's/sf_update/sf_missing/' 's/(x0_position : Int)/(x0_position : Bool)/' 's/none =>/some =>/'; do
        altered=$(printf '%s' "$claim" | sed "$edit")
        [ "$altered" != "$claim" ]
        relation "$altered" contextual
        test_archive failed-write-term 1
    done
done
for edit in 's/t1_0 = true/t1_0 = false/' 's/x0_position ≥ (Makoto/x0_position > (Makoto/'; do
    altered=$(printf '%s' "$writer_byte" | sed "$edit")
    [ "$altered" != "$writer_byte" ]
    relation "$altered" contextual
    test_archive failed-byte-guard 1
done
for edit in 's/1114111 : Int/1114112 : Int/' 's/55296 : Int/55297 : Int/' 's/t2_0 = true/t2_0 = false/'; do
    altered=$(printf '%s' "$writer_scalar" | sed "$edit")
    [ "$altered" != "$writer_scalar" ]
    relation "$altered" contextual
    test_archive failed-scalar-domain 1
done
for edit in 's/(16 : Int)/(15 : Int)/' 's/(!t1_0)/(t1_0)/' 's/(8 : Int)/(7 : Int)/' 's/x0_low : Int/x0_low : Bool/'; do
    altered=$(printf '%s' "$writer_pair" | sed "$edit")
    [ "$altered" != "$writer_pair" ]
    relation "$altered" contextual
    test_archive failed-pair-guard 1
done
for edit in 's/x0_after b4_i/x0_before b4_i/' 's/256 : Int/128 : Int/' 's/x0_width - (1/x0_width - (2/' 's/x0_data : List Int/x0_data : Int/'; do
    definitions=$(printf '%s' "$writer_defs" | sed "$edit")
    definitions="$definitions
"
    [ "$definitions" != "$writer_defs" ]
    defs=$(printf '%s' "$definitions" | tagged definitions)
    relation "$writer_pair" contextual
    test_archive failed-write-declaration 1
done
echo 'Failed byte, code point and paired word writes, guards and witness shapes passed.'


array_defs='namespace MakotoPkg

inductive m_sample.T_Order where
  | v_Wide | v_Thin | v_Byte
deriving DecidableEq
instance : Inhabited MakotoPkg.m_sample.T_Order := ⟨MakotoPkg.m_sample.T_Order.v_Wide⟩

def m_sample.sf_width (x0_layout : MakotoPkg.m_sample.T_Order) : Int :=
  match x0_layout with | MakotoPkg.m_sample.T_Order.v_Wide => (9 : Int) | MakotoPkg.m_sample.T_Order.v_Thin => (2 : Int) | MakotoPkg.m_sample.T_Order.v_Byte => (1 : Int)

def m_sample.sf_written (x0_before : List Int) (x0_after : List Int) (x0_at : Int) (x0_next : Int) : Prop :=
  ((((0 : Int) ≤ x0_at) ∧ ((x0_at ≤ x0_next) ∧ (x0_next ≤ (Makoto.Seq.len x0_after)))) ∧ ((Makoto.Seq.len x0_before) = (Makoto.Seq.len x0_after))) ∧ (∀ b4_i : Int, (((0 : Int) ≤ b4_i) ∧ (b4_i < (Makoto.Seq.len x0_before))) → (((b4_i < x0_at) ∨ (b4_i ≥ x0_next)) → ((Makoto.Seq.get x0_after b4_i) = (Makoto.Seq.get x0_before b4_i))))

def m_sample.sf_word (x0_data : List Int) (x0_at : Int) (x0_width : Int) : Int :=
  @dite Int ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ ((((0 : Int) ≤ x0_at) ∧ ((0 : Int) ≤ x0_width)) ∧ ((x0_at + x0_width) ≤ (Makoto.Seq.len x0_data)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_width = (0 : Int) then (0 : Int) else ((Makoto.Seq.get x0_data x0_at) + ((256 : Int) * (MakotoPkg.m_sample.sf_word x0_data (x0_at + (1 : Int)) (x0_width - (1 : Int)))))) (fun g0 => (0 : Int))
termination_by (x0_width + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_sample.sf_headers (x0_data : List Int) (x0_at : Int) (x0_count : Int) (x0_stride : Int) : Prop :=
  (((((0 : Int) ≤ x0_at) ∧ ((0 : Int) ≤ x0_count)) ∧ (x0_stride ≥ (1 : Int))) ∧ ((x0_at + (x0_count * x0_stride)) ≤ (Makoto.Seq.len x0_data))) ∧ ((x0_stride = (1 : Int)) ∨ (∀ b0_i : Int, (((0 : Int) ≤ b0_i) ∧ (b0_i < x0_count)) → ((MakotoPkg.m_sample.sf_word x0_data (x0_at + (b0_i * x0_stride)) (x0_stride - (1 : Int))) = (1 : Int))))

end MakotoPkg
'
definitions=$array_defs
defs=$(printf '%s' "$definitions" | tagged definitions)
array_fixed='∀ (x0_src : List Int) (x0_dst : List Int) (t0_0 : MakotoPkg.m_sample.T_Order) (cr3 : Option Int) (cw3_0 : List Int) (x1_dst : List Int) (t1_0 : Option Int) (x0_selected : Option Int),\n  (h1 : x0_src = ([(17 : Int), (86 : Int)] : List Int)) →\n  (h2 : ((Makoto.Seq.len x0_src) = (2 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (2 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_src w0)) ∧ ((Makoto.Seq.get x0_src w0) ≤ (255 : Int)))))) →\n  (h3 : x0_dst = (List.replicate (20 : Nat) (0 : Int))) →\n  (h4 : ((Makoto.Seq.len x0_dst) = (20 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (20 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_dst w0)) ∧ ((Makoto.Seq.get x0_dst w0) ≤ (255 : Int)))))) →\n  (h5 : t0_0 = MakotoPkg.m_sample.T_Order.v_Wide) →\n  (h6 : ∀ w0 : Int, (cr3 = (some w0)) → (((0 : Int) ≤ w0) ∧ (w0 ≤ (18446744073709551615 : Int)))) →\n  (h7 : ((0 : Int) ≤ (Makoto.Seq.len cw3_0)) ∧ (((Makoto.Seq.len cw3_0) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len cw3_0)) → (((0 : Int) ≤ (Makoto.Seq.get cw3_0 w0)) ∧ ((Makoto.Seq.get cw3_0 w0) ≤ (255 : Int))))))) →\n  (h8 : (Makoto.Seq.len cw3_0) = (Makoto.Seq.len x0_dst)) →\n  (h9 : match cr3 with | some b0_n => ((((MakotoPkg.m_sample.sf_written x0_dst cw3_0 (0 : Int) b0_n) ∧ (b0_n = ((0 : Int) + ((Makoto.Seq.len x0_src) * (MakotoPkg.m_sample.sf_width t0_0))))) ∧ (MakotoPkg.m_sample.sf_headers cw3_0 (0 : Int) (Makoto.Seq.len x0_src) (MakotoPkg.m_sample.sf_width t0_0))) ∧ (∀ b1_i : Int, (((0 : Int) ≤ b1_i) ∧ (b1_i < (Makoto.Seq.len x0_src))) → ((Makoto.Seq.get cw3_0 (((0 : Int) + ((b1_i + (1 : Int)) * (MakotoPkg.m_sample.sf_width t0_0))) - (1 : Int))) = (Makoto.Seq.get x0_src b1_i)))) | none => ((cw3_0 = x0_dst) ∧ (((0 : Int) + ((Makoto.Seq.len x0_src) * (MakotoPkg.m_sample.sf_width t0_0))) > (Makoto.Seq.len cw3_0)))) →\n  (h10 : x1_dst = cw3_0) →\n  (h11 : t1_0 = cr3) →\n  (h12 : x0_selected = t1_0) →\n  (h13 : ∀ w0 : Int, (x0_selected = (some w0)) → (((0 : Int) ≤ w0) ∧ (w0 ≤ (18446744073709551615 : Int)))) →\n  ((((x0_selected = (some (18 : Int))) ∧ ((Makoto.Seq.get x1_dst (0 : Int)) = (1 : Int))) ∧ ((Makoto.Seq.get x1_dst (8 : Int)) = (17 : Int))) ∧ ((Makoto.Seq.get x1_dst (9 : Int)) = (1 : Int))) ∧ ((Makoto.Seq.get x1_dst (17 : Int)) = (86 : Int))'
array_short='∀ (x0_src : List Int) (x0_dst : List Int) (t0_0 : MakotoPkg.m_sample.T_Order) (cr3 : Option Int) (cw3_0 : List Int) (x1_dst : List Int) (t1_0 : Option Int) (x0_selected : Option Int),\n  (h1 : x0_src = ([(17 : Int), (86 : Int)] : List Int)) →\n  (h2 : ((Makoto.Seq.len x0_src) = (2 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (2 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_src w0)) ∧ ((Makoto.Seq.get x0_src w0) ≤ (255 : Int)))))) →\n  (h3 : x0_dst = (List.replicate (20 : Nat) (0 : Int))) →\n  (h4 : ((Makoto.Seq.len x0_dst) = (20 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (20 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_dst w0)) ∧ ((Makoto.Seq.get x0_dst w0) ≤ (255 : Int)))))) →\n  (h5 : t0_0 = MakotoPkg.m_sample.T_Order.v_Thin) →\n  (h6 : ∀ w0 : Int, (cr3 = (some w0)) → (((0 : Int) ≤ w0) ∧ (w0 ≤ (18446744073709551615 : Int)))) →\n  (h7 : ((0 : Int) ≤ (Makoto.Seq.len cw3_0)) ∧ (((Makoto.Seq.len cw3_0) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len cw3_0)) → (((0 : Int) ≤ (Makoto.Seq.get cw3_0 w0)) ∧ ((Makoto.Seq.get cw3_0 w0) ≤ (255 : Int))))))) →\n  (h8 : (Makoto.Seq.len cw3_0) = (Makoto.Seq.len x0_dst)) →\n  (h9 : match cr3 with | some b0_n => ((((MakotoPkg.m_sample.sf_written x0_dst cw3_0 (0 : Int) b0_n) ∧ (b0_n = ((0 : Int) + ((Makoto.Seq.len x0_src) * (MakotoPkg.m_sample.sf_width t0_0))))) ∧ (MakotoPkg.m_sample.sf_headers cw3_0 (0 : Int) (Makoto.Seq.len x0_src) (MakotoPkg.m_sample.sf_width t0_0))) ∧ (∀ b1_i : Int, (((0 : Int) ≤ b1_i) ∧ (b1_i < (Makoto.Seq.len x0_src))) → ((Makoto.Seq.get cw3_0 (((0 : Int) + ((b1_i + (1 : Int)) * (MakotoPkg.m_sample.sf_width t0_0))) - (1 : Int))) = (Makoto.Seq.get x0_src b1_i)))) | none => ((cw3_0 = x0_dst) ∧ (((0 : Int) + ((Makoto.Seq.len x0_src) * (MakotoPkg.m_sample.sf_width t0_0))) > (Makoto.Seq.len cw3_0)))) →\n  (h10 : x1_dst = cw3_0) →\n  (h11 : t1_0 = cr3) →\n  (h12 : x0_selected = t1_0) →\n  (h13 : ∀ w0 : Int, (x0_selected = (some w0)) → (((0 : Int) ≤ w0) ∧ (w0 ≤ (18446744073709551615 : Int)))) →\n  ((((x0_selected = (some (4 : Int))) ∧ ((Makoto.Seq.get x1_dst (0 : Int)) = (1 : Int))) ∧ ((Makoto.Seq.get x1_dst (1 : Int)) = (17 : Int))) ∧ ((Makoto.Seq.get x1_dst (2 : Int)) = (1 : Int))) ∧ ((Makoto.Seq.get x1_dst (3 : Int)) = (86 : Int))'
array_plain='∀ (x0_src : List Int) (x0_dst : List Int) (t0_0 : MakotoPkg.m_sample.T_Order) (cr3 : Option Int) (cw3_0 : List Int) (x1_dst : List Int) (t1_0 : Option Int) (x0_selected : Option Int),\n  (h1 : x0_src = ([(17 : Int), (86 : Int)] : List Int)) →\n  (h2 : ((Makoto.Seq.len x0_src) = (2 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (2 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_src w0)) ∧ ((Makoto.Seq.get x0_src w0) ≤ (255 : Int)))))) →\n  (h3 : x0_dst = (List.replicate (20 : Nat) (0 : Int))) →\n  (h4 : ((Makoto.Seq.len x0_dst) = (20 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (20 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_dst w0)) ∧ ((Makoto.Seq.get x0_dst w0) ≤ (255 : Int)))))) →\n  (h5 : t0_0 = MakotoPkg.m_sample.T_Order.v_Byte) →\n  (h6 : ∀ w0 : Int, (cr3 = (some w0)) → (((0 : Int) ≤ w0) ∧ (w0 ≤ (18446744073709551615 : Int)))) →\n  (h7 : ((0 : Int) ≤ (Makoto.Seq.len cw3_0)) ∧ (((Makoto.Seq.len cw3_0) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len cw3_0)) → (((0 : Int) ≤ (Makoto.Seq.get cw3_0 w0)) ∧ ((Makoto.Seq.get cw3_0 w0) ≤ (255 : Int))))))) →\n  (h8 : (Makoto.Seq.len cw3_0) = (Makoto.Seq.len x0_dst)) →\n  (h9 : match cr3 with | some b0_n => ((((MakotoPkg.m_sample.sf_written x0_dst cw3_0 (0 : Int) b0_n) ∧ (b0_n = ((0 : Int) + ((Makoto.Seq.len x0_src) * (MakotoPkg.m_sample.sf_width t0_0))))) ∧ (MakotoPkg.m_sample.sf_headers cw3_0 (0 : Int) (Makoto.Seq.len x0_src) (MakotoPkg.m_sample.sf_width t0_0))) ∧ (∀ b1_i : Int, (((0 : Int) ≤ b1_i) ∧ (b1_i < (Makoto.Seq.len x0_src))) → ((Makoto.Seq.get cw3_0 (((0 : Int) + ((b1_i + (1 : Int)) * (MakotoPkg.m_sample.sf_width t0_0))) - (1 : Int))) = (Makoto.Seq.get x0_src b1_i)))) | none => ((cw3_0 = x0_dst) ∧ (((0 : Int) + ((Makoto.Seq.len x0_src) * (MakotoPkg.m_sample.sf_width t0_0))) > (Makoto.Seq.len cw3_0)))) →\n  (h10 : x1_dst = cw3_0) →\n  (h11 : t1_0 = cr3) →\n  (h12 : x0_selected = t1_0) →\n  (h13 : ∀ w0 : Int, (x0_selected = (some w0)) → (((0 : Int) ≤ w0) ∧ (w0 ≤ (18446744073709551615 : Int)))) →\n  ((x0_selected = (some (2 : Int))) ∧ ((Makoto.Seq.get x1_dst (0 : Int)) = (17 : Int))) ∧ ((Makoto.Seq.get x1_dst (1 : Int)) = (86 : Int))'
for claim in "$array_fixed" "$array_short" "$array_plain"; do
    relation "$claim" concrete_encodings
    mode="archive-replay-v46"
    test_archive v46-refuses-array 1
    mode="archive-replay-v47"
    test_archive encoded-array 0
    for weights in '[]' '[[1,0]]' '[[0]]' '[[1],[1]]'; do
        relation "$claim" concrete_encodings "$weights"
        test_archive array-weights 1
    done
    for edit in 's/17 : Int), (86/18 : Int), (86/' 's/x0_selected = t1_0/x0_selected = x0_selected/' 's/none =>/some =>/' 's/(255 : Int)/(256 : Int)/g' 's/(9 : Int))/(8 : Int))/g;s/(86 : Int))/(87 : Int))/g'; do
        altered=$(printf '%s' "$claim" | sed "$edit")
        [ "$altered" != "$claim" ]
        relation "$altered" concrete_encodings
        test_archive array-byte 1
    done
done
for edit in 's/20 : Nat/17 : Nat/g;s/20 : Int/17 : Int/g' 's/v_Wide/v_Thin/' 's/(18 : Int)/(17 : Int)/' 's/b1_i < (/b1_i ≤ (/' 's/(8 : Int))/(7 : Int))/' 's/+ ((b1_i + (1/+ ((b1_i + (2/' 's/x1_dst (0 : Int)) = (1/x1_dst (0 : Int)) = (0/'; do
    altered=$(printf '%s' "$array_fixed" | sed "$edit")
    [ "$altered" != "$array_fixed" ]
    relation "$altered" concrete_encodings
    test_archive array-store 1
done
for edit in 's/v_Wide => (9/v_Wide => (8/' 's/v_Wide | v_Thin/v_Thin | v_Wide/' 's/256 : Int/16 : Int/' 's/x0_width - (1/x0_width - (2/' 's/x0_stride - (1/x0_stride - (2/' 's/b0_i < x0_count/b0_i ≤ x0_count/' 's/after b4_i/before b4_i/'; do
    definitions=$(printf '%s' "$array_defs" | sed "$edit")
    definitions="$definitions
"
    [ "$definitions" != "$array_defs" ]
    defs=$(printf '%s' "$definitions" | tagged definitions)
    relation "$array_fixed" concrete_encodings
    test_archive array-specification 1
done
echo 'Concrete array headers, payload offsets, aliases and width controls passed.'


definitions=$array_defs
defs=$(printf '%s' "$definitions" | tagged definitions)
array_read='∀ (x0_src : List Int) (x0_dst : List Int) (t0_0 : MakotoPkg.m_sample.T_Order) (cr3 : Option Int) (cw3_0 : List Int) (x1_dst : List Int) (t1_0 : Option Int) (x0_selected : Option Int) (x0_raw : List Int) (t2_0 : MakotoPkg.m_sample.T_Order) (cr8 : Option Int) (cw8_0 : List Int) (x1_raw : List Int) (t3_0 : Option Int) (x0_copied : Option Int),\n  (h1 : x0_src = ([(17 : Int), (86 : Int)] : List Int)) →\n  (h2 : ((Makoto.Seq.len x0_src) = (2 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (2 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_src w0)) ∧ ((Makoto.Seq.get x0_src w0) ≤ (255 : Int)))))) →\n  (h3 : x0_dst = (List.replicate (20 : Nat) (0 : Int))) →\n  (h4 : ((Makoto.Seq.len x0_dst) = (20 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (20 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_dst w0)) ∧ ((Makoto.Seq.get x0_dst w0) ≤ (255 : Int)))))) →\n  (h5 : t0_0 = MakotoPkg.m_sample.T_Order.v_Wide) →\n  (h6 : ∀ w0 : Int, (cr3 = (some w0)) → (((0 : Int) ≤ w0) ∧ (w0 ≤ (18446744073709551615 : Int)))) →\n  (h7 : ((0 : Int) ≤ (Makoto.Seq.len cw3_0)) ∧ (((Makoto.Seq.len cw3_0) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len cw3_0)) → (((0 : Int) ≤ (Makoto.Seq.get cw3_0 w0)) ∧ ((Makoto.Seq.get cw3_0 w0) ≤ (255 : Int))))))) →\n  (h8 : (Makoto.Seq.len cw3_0) = (Makoto.Seq.len x0_dst)) →\n  (h9 : match cr3 with | some b0_n => ((((MakotoPkg.m_sample.sf_written x0_dst cw3_0 (0 : Int) b0_n) ∧ (b0_n = ((0 : Int) + ((Makoto.Seq.len x0_src) * (MakotoPkg.m_sample.sf_width t0_0))))) ∧ (MakotoPkg.m_sample.sf_headers cw3_0 (0 : Int) (Makoto.Seq.len x0_src) (MakotoPkg.m_sample.sf_width t0_0))) ∧ (∀ b1_i : Int, (((0 : Int) ≤ b1_i) ∧ (b1_i < (Makoto.Seq.len x0_src))) → ((Makoto.Seq.get cw3_0 (((0 : Int) + ((b1_i + (1 : Int)) * (MakotoPkg.m_sample.sf_width t0_0))) - (1 : Int))) = (Makoto.Seq.get x0_src b1_i)))) | none => ((cw3_0 = x0_dst) ∧ (((0 : Int) + ((Makoto.Seq.len x0_src) * (MakotoPkg.m_sample.sf_width t0_0))) > (Makoto.Seq.len cw3_0)))) →\n  (h10 : x1_dst = cw3_0) →\n  (h11 : t1_0 = cr3) →\n  (h12 : x0_selected = t1_0) →\n  (h13 : ∀ w0 : Int, (x0_selected = (some w0)) → (((0 : Int) ≤ w0) ∧ (w0 ≤ (18446744073709551615 : Int)))) →\n  (h14 : ((((x0_selected = (some (18 : Int))) ∧ ((Makoto.Seq.get x1_dst (0 : Int)) = (1 : Int))) ∧ ((Makoto.Seq.get x1_dst (8 : Int)) = (17 : Int))) ∧ ((Makoto.Seq.get x1_dst (9 : Int)) = (1 : Int))) ∧ ((Makoto.Seq.get x1_dst (17 : Int)) = (86 : Int))) →\n  (h15 : x0_raw = (List.replicate (2 : Nat) (0 : Int))) →\n  (h16 : ((Makoto.Seq.len x0_raw) = (2 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (2 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_raw w0)) ∧ ((Makoto.Seq.get x0_raw w0) ≤ (255 : Int)))))) →\n  (h17 : t2_0 = MakotoPkg.m_sample.T_Order.v_Wide) →\n  (h18 : ∀ w0 : Int, (cr8 = (some w0)) → (((0 : Int) ≤ w0) ∧ (w0 ≤ (18446744073709551615 : Int)))) →\n  (h19 : ((0 : Int) ≤ (Makoto.Seq.len cw8_0)) ∧ (((Makoto.Seq.len cw8_0) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len cw8_0)) → (((0 : Int) ≤ (Makoto.Seq.get cw8_0 w0)) ∧ ((Makoto.Seq.get cw8_0 w0) ≤ (255 : Int))))))) →\n  (h20 : (Makoto.Seq.len cw8_0) = (Makoto.Seq.len x0_raw)) →\n  (h21 : match cr8 with | some b0_n => ((((((0 : Int) ≤ b0_n) ∧ ((b0_n ≤ (18 : Int)) ∧ ((18 : Int) ≤ (Makoto.Seq.len x1_dst)))) ∧ (b0_n = ((0 : Int) + ((Makoto.Seq.len cw8_0) * (MakotoPkg.m_sample.sf_width t2_0))))) ∧ (MakotoPkg.m_sample.sf_headers x1_dst (0 : Int) (Makoto.Seq.len cw8_0) (MakotoPkg.m_sample.sf_width t2_0))) ∧ (∀ b5_i : Int, (((0 : Int) ≤ b5_i) ∧ (b5_i < (Makoto.Seq.len cw8_0))) → ((Makoto.Seq.get cw8_0 b5_i) = (Makoto.Seq.get x1_dst (((0 : Int) + ((b5_i + (1 : Int)) * (MakotoPkg.m_sample.sf_width t2_0))) - (1 : Int)))))) | none => ((cw8_0 = x0_raw) ∧ ((((18 : Int) > (Makoto.Seq.len x1_dst)) ∨ (((0 : Int) + ((Makoto.Seq.len cw8_0) * (MakotoPkg.m_sample.sf_width t2_0))) > (18 : Int))) ∨ (¬(MakotoPkg.m_sample.sf_headers x1_dst (0 : Int) (Makoto.Seq.len cw8_0) (MakotoPkg.m_sample.sf_width t2_0)))))) →\n  (h22 : x1_raw = cw8_0) →\n  (h23 : t3_0 = cr8) →\n  (h24 : x0_copied = t3_0) →\n  (h25 : ∀ w0 : Int, (x0_copied = (some w0)) → (((0 : Int) ≤ w0) ∧ (w0 ≤ (18446744073709551615 : Int)))) →\n  (x0_copied = (some (18 : Int))) ∧ (x1_raw = x0_src)'
array_damaged='∀ (x0_src : List Int) (x0_dst : List Int) (t0_0 : MakotoPkg.m_sample.T_Order) (cr3 : Option Int) (cw3_0 : List Int) (x1_dst : List Int) (t1_0 : Option Int) (x0_selected : Option Int) (t6_0 : Int) (x3_out : List Int) (t7_0 : List Int) (x2_raw : List Int) (t8_0 : MakotoPkg.m_sample.T_Order) (cr20 : Option Int) (cw20_0 : List Int) (x3_raw : List Int) (t9_0 : Option Int) (x0_bad : Option Int),\n  (h1 : x0_src = ([(17 : Int), (86 : Int)] : List Int)) →\n  (h2 : ((Makoto.Seq.len x0_src) = (2 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (2 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_src w0)) ∧ ((Makoto.Seq.get x0_src w0) ≤ (255 : Int)))))) →\n  (h3 : x0_dst = (List.replicate (20 : Nat) (0 : Int))) →\n  (h4 : ((Makoto.Seq.len x0_dst) = (20 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (20 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_dst w0)) ∧ ((Makoto.Seq.get x0_dst w0) ≤ (255 : Int)))))) →\n  (h5 : t0_0 = MakotoPkg.m_sample.T_Order.v_Thin) →\n  (h6 : ∀ w0 : Int, (cr3 = (some w0)) → (((0 : Int) ≤ w0) ∧ (w0 ≤ (18446744073709551615 : Int)))) →\n  (h7 : ((0 : Int) ≤ (Makoto.Seq.len cw3_0)) ∧ (((Makoto.Seq.len cw3_0) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len cw3_0)) → (((0 : Int) ≤ (Makoto.Seq.get cw3_0 w0)) ∧ ((Makoto.Seq.get cw3_0 w0) ≤ (255 : Int))))))) →\n  (h8 : (Makoto.Seq.len cw3_0) = (Makoto.Seq.len x0_dst)) →\n  (h9 : match cr3 with | some b0_n => ((((MakotoPkg.m_sample.sf_written x0_dst cw3_0 (0 : Int) b0_n) ∧ (b0_n = ((0 : Int) + ((Makoto.Seq.len x0_src) * (MakotoPkg.m_sample.sf_width t0_0))))) ∧ (MakotoPkg.m_sample.sf_headers cw3_0 (0 : Int) (Makoto.Seq.len x0_src) (MakotoPkg.m_sample.sf_width t0_0))) ∧ (∀ b1_i : Int, (((0 : Int) ≤ b1_i) ∧ (b1_i < (Makoto.Seq.len x0_src))) → ((Makoto.Seq.get cw3_0 (((0 : Int) + ((b1_i + (1 : Int)) * (MakotoPkg.m_sample.sf_width t0_0))) - (1 : Int))) = (Makoto.Seq.get x0_src b1_i)))) | none => ((cw3_0 = x0_dst) ∧ (((0 : Int) + ((Makoto.Seq.len x0_src) * (MakotoPkg.m_sample.sf_width t0_0))) > (Makoto.Seq.len cw3_0)))) →\n  (h10 : x1_dst = cw3_0) →\n  (h11 : t1_0 = cr3) →\n  (h12 : x0_selected = t1_0) →\n  (h13 : ∀ w0 : Int, (x0_selected = (some w0)) → (((0 : Int) ≤ w0) ∧ (w0 ≤ (18446744073709551615 : Int)))) →\n  (h14 : ((((x0_selected = (some (4 : Int))) ∧ ((Makoto.Seq.get x1_dst (0 : Int)) = (1 : Int))) ∧ ((Makoto.Seq.get x1_dst (1 : Int)) = (17 : Int))) ∧ ((Makoto.Seq.get x1_dst (2 : Int)) = (1 : Int))) ∧ ((Makoto.Seq.get x1_dst (3 : Int)) = (86 : Int))) →\n  (h15 : t6_0 = (2 : Int)) →\n  (h16 : ((0 : Int) ≤ t6_0) ∧ (t6_0 ≤ (18446744073709551615 : Int))) →\n  (h17 : t6_0 < (Makoto.Seq.len x1_dst)) →\n  (h18 : x3_out = (Makoto.Seq.update x1_dst t6_0 (2 : Int))) →\n  (h19 : ((Makoto.Seq.len x3_out) = (20 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (20 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x3_out w0)) ∧ ((Makoto.Seq.get x3_out w0) ≤ (255 : Int)))))) →\n  (h20 : t7_0 = ([(55 : Int), (66 : Int)] : List Int)) →\n  (h21 : ((Makoto.Seq.len t7_0) = (2 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (2 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get t7_0 w0)) ∧ ((Makoto.Seq.get t7_0 w0) ≤ (255 : Int)))))) →\n  (h22 : x2_raw = t7_0) →\n  (h23 : ((Makoto.Seq.len x2_raw) = (2 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (2 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x2_raw w0)) ∧ ((Makoto.Seq.get x2_raw w0) ≤ (255 : Int)))))) →\n  (h24 : t8_0 = MakotoPkg.m_sample.T_Order.v_Thin) →\n  (h25 : ∀ w0 : Int, (cr20 = (some w0)) → (((0 : Int) ≤ w0) ∧ (w0 ≤ (18446744073709551615 : Int)))) →\n  (h26 : ((0 : Int) ≤ (Makoto.Seq.len cw20_0)) ∧ (((Makoto.Seq.len cw20_0) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len cw20_0)) → (((0 : Int) ≤ (Makoto.Seq.get cw20_0 w0)) ∧ ((Makoto.Seq.get cw20_0 w0) ≤ (255 : Int))))))) →\n  (h27 : (Makoto.Seq.len cw20_0) = (Makoto.Seq.len x2_raw)) →\n  (h28 : match cr20 with | some b0_n => ((((((0 : Int) ≤ b0_n) ∧ ((b0_n ≤ (4 : Int)) ∧ ((4 : Int) ≤ (Makoto.Seq.len x3_out)))) ∧ (b0_n = ((0 : Int) + ((Makoto.Seq.len cw20_0) * (MakotoPkg.m_sample.sf_width t8_0))))) ∧ (MakotoPkg.m_sample.sf_headers x3_out (0 : Int) (Makoto.Seq.len cw20_0) (MakotoPkg.m_sample.sf_width t8_0))) ∧ (∀ b5_i : Int, (((0 : Int) ≤ b5_i) ∧ (b5_i < (Makoto.Seq.len cw20_0))) → ((Makoto.Seq.get cw20_0 b5_i) = (Makoto.Seq.get x3_out (((0 : Int) + ((b5_i + (1 : Int)) * (MakotoPkg.m_sample.sf_width t8_0))) - (1 : Int)))))) | none => ((cw20_0 = x2_raw) ∧ ((((4 : Int) > (Makoto.Seq.len x3_out)) ∨ (((0 : Int) + ((Makoto.Seq.len cw20_0) * (MakotoPkg.m_sample.sf_width t8_0))) > (4 : Int))) ∨ (¬(MakotoPkg.m_sample.sf_headers x3_out (0 : Int) (Makoto.Seq.len cw20_0) (MakotoPkg.m_sample.sf_width t8_0)))))) →\n  (h29 : x3_raw = cw20_0) →\n  (h30 : t9_0 = cr20) →\n  (h31 : x0_bad = t9_0) →\n  (h32 : ∀ w0 : Int, (x0_bad = (some w0)) → (((0 : Int) ≤ w0) ∧ (w0 ≤ (18446744073709551615 : Int)))) →\n  (x0_bad = (none : Option Int)) ∧ (x3_raw = ([(55 : Int), (66 : Int)] : List Int))'
for claim in "$array_read" "$array_damaged"; do
    relation "$claim" concrete_encodings
    mode="archive-replay-v47"
    test_archive v47-refuses-array-read 1
    mode="archive-replay-v48"
    test_archive decoded-array 0
    for weights in '[]' '[[1,0]]' '[[0]]' '[[1],[1]]'; do
        relation "$claim" concrete_encodings "$weights"
        test_archive decoded-array-weights 1
    done
    for edit in 's/b5_i < (/b5_i ≤ (/' 's/b5_i + (1/b5_i + (2/' 's/sf_headers/sf_missing/' 's/b1_i + (1/b1_i + (2/'; do
        altered=$(printf '%s' "$claim" | sed "$edit")
        [ "$altered" != "$claim" ]
        relation "$altered" concrete_encodings
        test_archive array-reader-terms 1
    done
done
for edit in 's/x1_raw = x0_src/x1_raw = x0_dst/' 's/t2_0 = MakotoPkg.m_sample.T_Order.v_Wide/t2_0 = MakotoPkg.m_sample.T_Order.v_Thin/' 's/18 : Int/17 : Int/g' 's/x0_raw = (List.replicate (2/x0_raw = (List.replicate (1/;s/len x0_raw) = (2/len x0_raw) = (1/'; do
    altered=$(printf '%s' "$array_read" | sed "$edit")
    [ "$altered" != "$array_read" ]
    relation "$altered" concrete_encodings
    test_archive array-reader-length 1
done
for edit in 's/t6_0 (2 : Int)/t6_0 (1 : Int)/' 's/t6_0 = (2/t6_0 = (3/' 's/x3_raw = (\[(55/x3_raw = ([(56/' 's/(none : Option Int)/(some (4 : Int))/' 's/x2_raw = t7_0/x2_raw = x0_src/'; do
    altered=$(printf '%s' "$array_damaged" | sed "$edit")
    [ "$altered" != "$array_damaged" ]
    relation "$altered" concrete_encodings
    test_archive array-damaged 1
done
echo 'Array reads, matching layouts, header corruption and preserved output checked.'


sample_defs='namespace MakotoPkg

def m_code.sf_wrote (x0_before : List Int) (x0_after : List Int) (x0_at : Int) (x0_next : Int) : Prop :=
  ((((0 : Int) ≤ x0_at) ∧ ((x0_at ≤ x0_next) ∧ (x0_next ≤ (Makoto.Seq.len x0_after)))) ∧ ((Makoto.Seq.len x0_before) = (Makoto.Seq.len x0_after))) ∧ (∀ b4_i : Int, (((0 : Int) ≤ b4_i) ∧ (b4_i < (Makoto.Seq.len x0_before))) → (((b4_i < x0_at) ∨ (b4_i ≥ x0_next)) → ((Makoto.Seq.get x0_after b4_i) = (Makoto.Seq.get x0_before b4_i))))

def m_code.sf_word_width (x0_width : Int) : Prop :=
  (((x0_width = (1 : Int)) ∨ (x0_width = (2 : Int))) ∨ (x0_width = (4 : Int))) ∨ (x0_width = (8 : Int))

def m_code.sf_capacity (x0_radix : Int) (x0_n : Int) : Int :=
  if g0 : (x0_radix > (0 : Int)) ∧ (x0_n ≥ (0 : Int)) then (if c1 : x0_n = (0 : Int) then (1 : Int) else (x0_radix * (MakotoPkg.m_code.sf_capacity x0_radix (x0_n - (1 : Int))))) else (0 : Int)
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_code.sf_le_value (x0_data : List Int) (x0_at : Int) (x0_width : Int) : Int :=
  @dite Int ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ ((((0 : Int) ≤ x0_at) ∧ ((0 : Int) ≤ x0_width)) ∧ ((x0_at + x0_width) ≤ (Makoto.Seq.len x0_data)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_width = (0 : Int) then (0 : Int) else ((Makoto.Seq.get x0_data x0_at) + ((256 : Int) * (MakotoPkg.m_code.sf_le_value x0_data (x0_at + (1 : Int)) (x0_width - (1 : Int)))))) (fun g0 => (0 : Int))
termination_by (x0_width + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_code.sf_signed_word (x0_bits : Int) (x0_width : Int) : Int :=
  if x0_bits < (if x0_width = (1 : Int) then (128 : Int) else (if x0_width = (2 : Int) then (32768 : Int) else (if x0_width = (4 : Int) then (2147483648 : Int) else (9223372036854775808 : Int)))) then x0_bits else (x0_bits - ((2 : Int) * (if x0_width = (1 : Int) then (128 : Int) else (if x0_width = (2 : Int) then (32768 : Int) else (if x0_width = (4 : Int) then (2147483648 : Int) else (9223372036854775808 : Int))))))

end MakotoPkg
'
definitions=$sample_defs
defs=$(printf '%s' "$definitions" | tagged definitions)
sample_signed='∀ (x0_number : Int) (x0_data : List Int) (cr8 : Option Int) (cw8_0 : List Int) (x1_data : List Int) (x0_count : Option Int),\n  (h1 : x0_number = (-32768 : Int)) →\n  (h2 : x0_data = (List.replicate (20 : Nat) (16 : Int))) →\n  (h3 : (Makoto.Seq.len cw8_0) = (Makoto.Seq.len x0_data)) →\n  (h4 : match cr8 with | some b0_end => ((((MakotoPkg.m_code.sf_wrote x0_data cw8_0 (1 : Int) b0_end) ∧ (MakotoPkg.m_code.sf_word_width (2 : Int))) ∧ (b0_end = ((1 : Int) + (2 : Int)))) ∧ ((MakotoPkg.m_code.sf_signed_word (MakotoPkg.m_code.sf_le_value cw8_0 (1 : Int) (2 : Int)) (2 : Int)) = x0_number)) | none => ((cw8_0 = x0_data) ∧ ((((¬(MakotoPkg.m_code.sf_word_width (2 : Int))) ∨ (((1 : Int) + (2 : Int)) > (Makoto.Seq.len cw8_0))) ∨ (((2 : Int) * x0_number) < ((0 : Int) - (MakotoPkg.m_code.sf_capacity (256 : Int) (2 : Int))))) ∨ (((2 : Int) * x0_number) ≥ (MakotoPkg.m_code.sf_capacity (256 : Int) (2 : Int)))))) →\n  (h5 : x1_data = cw8_0) →\n  (h6 : x0_count = cr8) →\n  (h7 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len cw8_0)) → (((0 : Int) ≤ (Makoto.Seq.get cw8_0 w0)) ∧ ((Makoto.Seq.get cw8_0 w0) ≤ (255 : Int))))) →\n  ((x0_count = (some (3 : Int))) ∧ ((Makoto.Seq.get x1_data (1 : Int)) = (0 : Int))) ∧ ((Makoto.Seq.get x1_data (2 : Int)) = (128 : Int))'
sample_plain='∀ (x0_number : Int) (x0_data : List Int) (cr8 : Option Int) (cw8_0 : List Int) (x1_data : List Int) (x0_count : Option Int),\n  (h1 : x0_number = (65535 : Int)) →\n  (h2 : x0_data = (List.replicate (20 : Nat) (16 : Int))) →\n  (h3 : (Makoto.Seq.len cw8_0) = (Makoto.Seq.len x0_data)) →\n  (h4 : match cr8 with | some b0_end => (((((MakotoPkg.m_code.sf_wrote x0_data cw8_0 (1 : Int) b0_end) ∧ (MakotoPkg.m_code.sf_word_width (2 : Int))) ∧ (b0_end = ((1 : Int) + (2 : Int)))) ∧ ((MakotoPkg.m_code.sf_le_value cw8_0 (1 : Int) (2 : Int)) = x0_number)) ∧ (x0_number < (MakotoPkg.m_code.sf_capacity (256 : Int) (2 : Int)))) | none => ((cw8_0 = x0_data) ∧ (((¬(MakotoPkg.m_code.sf_word_width (2 : Int))) ∨ (((1 : Int) + (2 : Int)) > (Makoto.Seq.len cw8_0))) ∨ (x0_number ≥ (MakotoPkg.m_code.sf_capacity (256 : Int) (2 : Int)))))) →\n  (h5 : x1_data = cw8_0) →\n  (h6 : x0_count = cr8) →\n  (h7 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len cw8_0)) → (((0 : Int) ≤ (Makoto.Seq.get cw8_0 w0)) ∧ ((Makoto.Seq.get cw8_0 w0) ≤ (255 : Int))))) →\n  ((((Makoto.Seq.get x1_data (0 : Int)) = (16 : Int)) ∧ ((Makoto.Seq.get x1_data (1 : Int)) = (255 : Int))) ∧ ((Makoto.Seq.get x1_data (2 : Int)) = (255 : Int))) ∧ ((Makoto.Seq.get x1_data (4 : Int)) = (16 : Int))'
sample_wide='∀ (x0_number : Int) (x0_data : List Int) (cr8 : Option Int) (cw8_0 : List Int) (x1_data : List Int) (x0_count : Option Int),\n  (h1 : x0_number = (9223372036854775808 : Int)) →\n  (h2 : x0_data = (List.replicate (20 : Nat) (16 : Int))) →\n  (h3 : (Makoto.Seq.len cw8_0) = (Makoto.Seq.len x0_data)) →\n  (h4 : match cr8 with | some b0_end => ((((MakotoPkg.m_code.sf_wrote x0_data cw8_0 (1 : Int) b0_end) ∧ (b0_end = ((1 : Int) + (16 : Int)))) ∧ ((MakotoPkg.m_code.sf_le_value cw8_0 (1 : Int) (8 : Int)) = x0_number)) ∧ ((MakotoPkg.m_code.sf_le_value cw8_0 ((1 : Int) + (8 : Int)) (8 : Int)) = (0 : Int))) | none => ((cw8_0 = x0_data) ∧ (((1 : Int) + (16 : Int)) > (Makoto.Seq.len cw8_0)))) →\n  (h5 : x1_data = cw8_0) →\n  (h6 : x0_count = cr8) →\n  (h7 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len cw8_0)) → (((0 : Int) ≤ (Makoto.Seq.get cw8_0 w0)) ∧ ((Makoto.Seq.get cw8_0 w0) ≤ (255 : Int))))) →\n  ((Makoto.Seq.get x1_data (8 : Int)) = (128 : Int)) ∧ ((Makoto.Seq.get x1_data (9 : Int)) = (0 : Int))'
sample_parts='["concrete_encodings","concrete_encodings","concrete_encodings"]'
sample_rows='[[1],[1],[1]]'
component_slot "$sample_signed" "$sample_parts" "$sample_rows"
test_archive v48-refuses-signed-observation 1
mode="archive-replay-v49"
test_archive signed-observation 0
for weights in '[[1]]' '[[1],[1],[1],[1]]' '[[1],[0],[1]]' '[[1],[1,0],[1]]'; do
    component_slot "$sample_signed" "$sample_parts" "$weights"
    test_archive signed-observation-rows 1
done
for parts in '["concrete_encodings","concrete_encodings"]' '["concrete_encodings","bounds","concrete_encodings"]'; do
    component_slot "$sample_signed" "$parts" "$sample_rows"
    test_archive signed-observation-parts 1
done
for change in 's/(128 : Int)/(127 : Int)/' 's/(some (3 : Int))/(some (4 : Int))/' 's/-32768/-32769/' 's/x0_count = cr8/x0_count = x0_count/' 's/x1_data = cw8_0/x1_data = x0_data/' 's/h7 :/h6 :/'; do
    bad=$(printf '%s' "$sample_signed" | sed "$change")
    [ "$bad" != "$sample_signed" ]
    component_slot "$bad" "$sample_parts" "$sample_rows"
    test_archive signed-observation-premise 1
done
relation "$sample_signed" grounded
test_archive endpoint-requires-components 1
for claim in "$sample_plain" "$sample_wide"; do
    relation "$claim" grounded
    mode="archive-replay-v48"
    test_archive v48-refuses-byte-observation 1
    mode="archive-replay-v49"
    test_archive byte-observation 0
    for weights in '[[1,0]]' '[[0]]' '[[1],[1]]'; do
        relation "$claim" grounded "$weights"
        test_archive byte-observation-rows 1
    done
done
for change in 's/(16 : Int))$/(17 : Int))/' 's/65535/65536/' 's/(255 : Int))) ∧ ((Makoto.Seq.get x1_data/(254 : Int))) ∧ ((Makoto.Seq.get x1_data/'; do
    bad=$(printf '%s' "$sample_plain" | sed "$change")
    [ "$bad" != "$sample_plain" ]
    relation "$bad" grounded
    test_archive byte-observation-claim 1
done
bad=$(printf '%s' "$sample_wide" | sed 's/(128 : Int)/(129 : Int)/')
relation "$bad" grounded
test_archive wide-byte-observation 1
for change in 's/((256 : Int) \*/((255 : Int) */' 's/then (128 : Int)/then (129 : Int)/' 's/b4_i ≥ x0_next/b4_i > x0_next/'; do
    definitions=$(printf '%s' "$sample_defs" | sed "$change";printf x)
    definitions=${definitions%x}
    [ "$definitions" != "$sample_defs" ]
    defs=$(printf '%s' "$definitions" | tagged definitions)
    component_slot "$sample_signed" "$sample_parts" "$sample_rows"
    test_archive signed-observation-schema 1
done
echo 'Scalar byte observations, endpoint conjunctions and component refusals passed.'

fold_defs='namespace MakotoPkg

def m_stream.sf_nibble (x0_word : Int) : Int :=
  Makoto.bxor (64 : Nat) false (x0_word / (16 : Int)) (Makoto.Seq.get ([(3 : Int), (10 : Int), (17 : Int), (24 : Int), (31 : Int), (38 : Int), (45 : Int), (52 : Int), (59 : Int), (66 : Int), (73 : Int), (80 : Int), (87 : Int), (94 : Int), (101 : Int), (108 : Int)] : List Int) (Makoto.band (64 : Nat) false x0_word (15 : Int)))

def m_stream.sf_step (x0_previous : Int) (x0_byte : Int) : Int :=
  (18446744073709551615 : Int) - (MakotoPkg.m_stream.sf_nibble (MakotoPkg.m_stream.sf_nibble (Makoto.bxor (64 : Nat) false ((18446744073709551615 : Int) - x0_previous) x0_byte)))

def m_stream.sf_continued (x0_previous : Int) (x0_data : List Int) (x0_start : Int) (x0_end : Int) : Int :=
  @dite Int (((((0 : Int) ≤ x0_previous) ∧ (x0_previous ≤ (18446744073709551615 : Int))) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int)))))) ∧ (((0 : Int) ≤ x0_start) ∧ ((x0_start ≤ x0_end) ∧ (x0_end ≤ (Makoto.Seq.len x0_data))))) (Classical.propDecidable _) (fun g0 => if c1 : x0_end = x0_start then x0_previous else (MakotoPkg.m_stream.sf_step (MakotoPkg.m_stream.sf_continued x0_previous x0_data x0_start (x0_end - (1 : Int))) (Makoto.Seq.get x0_data (x0_end - (1 : Int))))) (fun g0 => (0 : Int))
termination_by ((x0_end - x0_start) + (1 : Int)).toNat
decreasing_by makoto_decreasing


def m_stream.sf_sequence (x0_data : List Int) (x0_n : Int) : List Int :=
  if x0_n > (0 : Int) then (MakotoPkg.m_stream.sf_sequence x0_data (x0_n - (1 : Int))) else x0_data
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_stream.sf_apply (x0_data : List Int) (x0_seq : List Int) (x0_n : Int) : List Int :=
  if x0_n > (0 : Int) then (MakotoPkg.m_stream.sf_apply x0_seq x0_data (x0_n - (1 : Int))) else x0_data
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

end MakotoPkg
'
definitions=$fold_defs
defs=$(printf '%s' "$definitions" | tagged definitions)
fold_list='∀ (x0_data : List Int) (x0_seq : List Int),\n  (h1 : ((Makoto.Seq.len x0_data) = (2 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (2 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int)))))) →\n  (h2 : ((Makoto.Seq.len x0_seq) = (2 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (2 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_seq w0)) ∧ ((Makoto.Seq.get x0_seq w0) ≤ (255 : Int)))))) →\n  ((Makoto.Seq.len ([((Makoto.Seq.get x0_data (0 : Int)) + (Makoto.Seq.get (MakotoPkg.m_stream.sf_apply x0_data (MakotoPkg.m_stream.sf_sequence x0_seq (2 : Int)) (2 : Int)) (0 : Int))) % (16 : Int), ((Makoto.Seq.get x0_data (1 : Int)) + (Makoto.Seq.get (MakotoPkg.m_stream.sf_apply x0_data (MakotoPkg.m_stream.sf_sequence x0_seq (2 : Int)) (2 : Int)) (1 : Int))) % (16 : Int)] : List Int)) = (2 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (2 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get ([((Makoto.Seq.get x0_data (0 : Int)) + (Makoto.Seq.get (MakotoPkg.m_stream.sf_apply x0_data (MakotoPkg.m_stream.sf_sequence x0_seq (2 : Int)) (2 : Int)) (0 : Int))) % (16 : Int), ((Makoto.Seq.get x0_data (1 : Int)) + (Makoto.Seq.get (MakotoPkg.m_stream.sf_apply x0_data (MakotoPkg.m_stream.sf_sequence x0_seq (2 : Int)) (2 : Int)) (1 : Int))) % (16 : Int)] : List Int) w0)) ∧ ((Makoto.Seq.get ([((Makoto.Seq.get x0_data (0 : Int)) + (Makoto.Seq.get (MakotoPkg.m_stream.sf_apply x0_data (MakotoPkg.m_stream.sf_sequence x0_seq (2 : Int)) (2 : Int)) (0 : Int))) % (16 : Int), ((Makoto.Seq.get x0_data (1 : Int)) + (Makoto.Seq.get (MakotoPkg.m_stream.sf_apply x0_data (MakotoPkg.m_stream.sf_sequence x0_seq (2 : Int)) (2 : Int)) (1 : Int))) % (16 : Int)] : List Int) w0) ≤ (15 : Int)))))'
fold_entry='∀ (x0_previous : Int) (x0_data : List Int) (x0_start : Int) (x0_crc : Int) (x0_i : Int),\n  (h1 : ((0 : Int) ≤ x0_previous) ∧ (x0_previous ≤ (18446744073709551615 : Int))) →\n  (h2 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) →\n  (h3 : (0 : Int) ≤ x0_start) →\n  (h4 : x0_start ≤ (Makoto.Seq.len x0_data)) →\n  (h5 : x0_crc = x0_previous) →\n  (h6 : x0_i = x0_start) →\n  x0_crc = (MakotoPkg.m_stream.sf_continued x0_previous x0_data x0_start x0_i)'
fold_round='∀ (x0_state : Int) (x0_byte : Int) (x0_final : Int) (x0_bytes : List Int) (x0_i : Int) (x0_at : Int) (x0_n : Int) (x0_seed : Int) (x0_table : List Int) (x0_input : Int) (x0_mask : Int) (x0_top : Int) (x0_entry : Int) (x0_word : Int) (x1_mask : Int) (x1_top : Int) (x1_entry : Int) (x1_word : Int) (x0_result : Int),\n  (h1 : x0_table = ([(3 : Int), (10 : Int), (17 : Int), (24 : Int), (31 : Int), (38 : Int), (45 : Int), (52 : Int), (59 : Int), (66 : Int), (73 : Int), (80 : Int), (87 : Int), (94 : Int), (101 : Int), (108 : Int)] : List Int)) →\n  (h2 : x0_input = (Makoto.bxor (64 : Nat) false x0_state x0_byte)) →\n  (h3 : x0_mask = (Makoto.band (64 : Nat) false x0_input (15 : Int))) →\n  (h4 : x0_top = (x0_input / (16 : Int))) →\n  (h5 : x0_entry = (Makoto.Seq.get x0_table x0_mask)) →\n  (h6 : x0_word = (Makoto.bxor (64 : Nat) false x0_top x0_entry)) →\n  (h7 : x1_mask = (Makoto.band (64 : Nat) false x0_word (15 : Int))) →\n  (h8 : x1_top = (x0_word / (16 : Int))) →\n  (h9 : x1_entry = (Makoto.Seq.get x0_table x1_mask)) →\n  (h10 : x1_word = (Makoto.bxor (64 : Nat) false x1_top x1_entry)) →\n  (h11 : x0_state = ((18446744073709551615 : Int) - x0_seed)) →\n  (h12 : x0_final = ((18446744073709551615 : Int) - x1_word)) →\n  x0_final = (MakotoPkg.m_stream.sf_step x0_seed x0_byte)'
for claim in "$fold_list" "$fold_entry"; do
    relation "$claim" recursive '[[1],[1]]'
    mode="archive-replay-v49"
    test_archive v49-refuses-recursive-pair 1
    mode="archive-replay-v50"
    test_archive recursive-pair 0
    for weights in '[]' '[[1]]' '[[1],[1],[1]]' '[[0],[1]]' '[[1],[0]]' '[[1,0],[1]]'; do
        relation "$claim" recursive "$weights"
        test_archive recursive-pair-rows 1
    done
done
relation "$fold_round" recursive
mode="archive-replay-v49"
test_archive v49-refuses-two-rounds 1
mode="archive-replay-v50"
test_archive two-rounds 0
relation "$fold_round" recursive '[[1],[1]]'
test_archive two-rounds-extra 1
for change in 's/(15 : Int)/(14 : Int)/' 's/% (16 : Int)/% (0 : Int)/g' 's/(x0_seq : List Int)/(x0_seq : Int)/'; do
    bad=$(printf '%s' "$fold_list" | sed "$change")
    [ "$bad" != "$fold_list" ]
    relation "$bad" recursive '[[1],[1]]'
    test_archive recursive-list-range 1
done
for change in 's/x0_crc = x0_previous/x0_crc = x0_start/' 's/x0_i = x0_start/x0_i = x0_previous/' 's/≤ (255 : Int)/≤ (256 : Int)/'; do
    bad=$(printf '%s' "$fold_entry" | sed "$change")
    [ "$bad" != "$fold_entry" ]
    relation "$bad" recursive '[[1],[1]]'
    test_archive recursive-entry-domain 1
done
for change in 's/16 : Int/15 : Int/' 's/x0_input \/ (16/x0_state \/ (16/' 's/(64 : Nat)/(32 : Nat)/'; do
    bad=$(printf '%s' "$fold_round" | sed "$change")
    [ "$bad" != "$fold_round" ]
    relation "$bad" recursive
    test_archive folded-lookup 1
done
definitions=$(printf '%s' "$fold_defs" | sed 's/then x0_previous/then x0_start/'; printf x)
definitions=${definitions%x}
defs=$(printf '%s' "$definitions" | tagged definitions)
relation "$fold_entry" recursive '[[1],[1]]'
test_archive wrong-fold-entry 1
echo 'Recursive list ranges, guarded entry and lookup equations checked.'

joint_defs='namespace MakotoPkg

structure m_writer.T_State where
  f_pos : Int
  f_bad : Bool
deriving DecidableEq

def m_writer.sf_span (x0_before : List Int) (x0_after : List Int) (x0_at : Int) (x0_next : Int) : Prop :=
  ((((0 : Int) ≤ x0_at) ∧ ((x0_at ≤ x0_next) ∧ (x0_next ≤ (Makoto.Seq.len x0_after)))) ∧ ((Makoto.Seq.len x0_before) = (Makoto.Seq.len x0_after))) ∧ (∀ b4_i : Int, (((0 : Int) ≤ b4_i) ∧ (b4_i < (Makoto.Seq.len x0_before))) → (((b4_i < x0_at) ∨ (b4_i ≥ x0_next)) → ((Makoto.Seq.get x0_after b4_i) = (Makoto.Seq.get x0_before b4_i))))

inductive m_test.T_Kind where
  | v_Short | v_Long
deriving DecidableEq
instance : Inhabited MakotoPkg.m_test.T_Kind := ⟨MakotoPkg.m_test.T_Kind.v_Short⟩

structure m_test.T_Meta where
  f_layout : MakotoPkg.m_test.T_Kind
  f_size : Int
  f_checksum : Int
deriving DecidableEq

structure m_test.T_View where
  f_start : Int
  f_layout : MakotoPkg.m_test.T_Kind
deriving DecidableEq

def m_test.sf_metadata (x0_data : List Int) (x0_schema : List Int) : Prop :=
  (Makoto.Seq.len x0_schema) = (16 : Int)

def m_test.sf_declared (x0_data : List Int) : MakotoPkg.m_test.T_Kind :=
  MakotoPkg.m_test.T_Kind.v_Long

def m_test.sf_offset (x0_layout : MakotoPkg.m_test.T_Kind) (x0_alignment : Int) : Int :=
  x0_alignment

def m_test.sf_word (x0_data : List Int) (x0_pos : Int) (x0_n : Int) : Int :=
  Makoto.Seq.get x0_data x0_pos

def m_test.sf_checksum (x0_data : List Int) (x0_a : Int) (x0_b : Int) : Int :=
  Makoto.Seq.get x0_data (0 : Int)

def m_test.sf_padded (x0_data : List Int) (x0_start : Int) : Prop :=
  (((40 : Int) ≤ x0_start) ∧ (x0_start ≤ (Makoto.Seq.len x0_data))) ∧ (∀ b3_i : Int, (((40 : Int) ≤ b3_i) ∧ (b3_i < x0_start)) → ((Makoto.Seq.get x0_data b3_i) = (0 : Int)))

def m_test.sf_valid (x0_data : List Int) (x0_used : Int) (x0_schema : List Int) (x0_alignment : Int) : Prop :=
  ((((x0_used < (40 : Int)) ∨ (x0_used > (Makoto.Seq.len x0_data))) ∨ (¬(MakotoPkg.m_test.sf_metadata x0_data x0_schema))) → False) ∧ ((¬(((x0_used < (40 : Int)) ∨ (x0_used > (Makoto.Seq.len x0_data))) ∨ (¬(MakotoPkg.m_test.sf_metadata x0_data x0_schema)))) → ((((((40 : Int) ≤ (MakotoPkg.m_test.sf_offset (MakotoPkg.m_test.sf_declared x0_data) x0_alignment)) ∧ ((MakotoPkg.m_test.sf_offset (MakotoPkg.m_test.sf_declared x0_data) x0_alignment) ≤ x0_used)) ∧ ((MakotoPkg.m_test.sf_word x0_data (23 : Int) (8 : Int)) = (x0_used - (MakotoPkg.m_test.sf_offset (MakotoPkg.m_test.sf_declared x0_data) x0_alignment)))) ∧ (MakotoPkg.m_test.sf_padded x0_data (MakotoPkg.m_test.sf_offset (MakotoPkg.m_test.sf_declared x0_data) x0_alignment))) ∧ ((MakotoPkg.m_test.sf_word x0_data (31 : Int) (8 : Int)) = (MakotoPkg.m_test.sf_checksum x0_data (MakotoPkg.m_test.sf_offset (MakotoPkg.m_test.sf_declared x0_data) x0_alignment) x0_used))))

inductive m_codec.T_Tag where
  | v_Fixed | v_Compact | v_Dense
deriving DecidableEq
instance : Inhabited MakotoPkg.m_codec.T_Tag := ⟨MakotoPkg.m_codec.T_Tag.v_Fixed⟩

structure m_codec.T_Header where
  f_layout : MakotoPkg.m_codec.T_Tag
  f_size : Int
  f_checksum : Int
deriving DecidableEq

def m_codec.sf_word (x0_data : List Int) (x0_at : Int) (x0_count : Int) : Int :=
  @dite Int ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ ((((0 : Int) ≤ x0_at) ∧ (((0 : Int) ≤ x0_count) ∧ (x0_count ≤ (8 : Int)))) ∧ ((x0_at + x0_count) ≤ (Makoto.Seq.len x0_data)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_count = (0 : Int) then (0 : Int) else (let b3_last : Int := x0_count - (1 : Int); Makoto.bor (64 : Nat) false (MakotoPkg.m_codec.sf_word x0_data x0_at b3_last) (((Makoto.Seq.get x0_data (x0_at + b3_last)) * (Makoto.pow2 (b3_last * (8 : Int)))) % (18446744073709551616 : Int)))) (fun g0 => (0 : Int))
termination_by (x0_count + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_codec.sf_magic (x0_data : List Int) : Prop :=
  ((((((Makoto.Seq.len x0_data) ≥ (40 : Int)) ∧ ((Makoto.Seq.get x0_data (0 : Int)) = (78 : Int))) ∧ ((Makoto.Seq.get x0_data (1 : Int)) = (82 : Int))) ∧ ((Makoto.Seq.get x0_data (2 : Int)) = (84 : Int))) ∧ ((Makoto.Seq.get x0_data (3 : Int)) = (48 : Int))) ∧ ((Makoto.Seq.get x0_data (4 : Int)) = (0 : Int))

def m_codec.sf_bounded_metadata (x0_data : List Int) (x0_schema : List Int) (x0_maximum : Int) : Prop :=
  (((((((Makoto.Seq.len x0_data) ≥ (40 : Int)) ∧ ((Makoto.Seq.len x0_schema) = (16 : Int))) ∧ (MakotoPkg.m_codec.sf_magic x0_data)) ∧ ((Makoto.Seq.get x0_data (22 : Int)) = (0 : Int))) ∧ ((((Makoto.Seq.get x0_data (5 : Int)) = (0 : Int)) ∧ (((Makoto.Seq.get x0_data (39 : Int)) = (0 : Int)) ∨ ((Makoto.Seq.get x0_data (39 : Int)) = (2 : Int)))) ∨ (((Makoto.Seq.get x0_data (5 : Int)) = (1 : Int)) ∧ ((Makoto.Seq.get x0_data (39 : Int)) = (0 : Int))))) ∧ (∀ b0_i : Int, (((0 : Int) ≤ b0_i) ∧ (b0_i < (16 : Int))) → ((Makoto.Seq.get x0_data ((6 : Int) + b0_i)) = (Makoto.Seq.get x0_schema b0_i)))) ∧ ((MakotoPkg.m_codec.sf_word x0_data (23 : Int) (8 : Int)) ≤ x0_maximum)

def m_codec.sf_metadata (x0_data : List Int) (x0_schema : List Int) : Prop :=
  MakotoPkg.m_codec.sf_bounded_metadata x0_data x0_schema (67108864 : Int)

def m_codec.sf_declared (x0_data : List Int) : MakotoPkg.m_codec.T_Tag :=
  if (Makoto.Seq.get x0_data (5 : Int)) = (1 : Int) then MakotoPkg.m_codec.T_Tag.v_Dense else (if (Makoto.Seq.get x0_data (39 : Int)) = (2 : Int) then MakotoPkg.m_codec.T_Tag.v_Compact else MakotoPkg.m_codec.T_Tag.v_Fixed)

def m_writer.sf_groups (x0_value : Int) : Int :=
  if g0 : x0_value ≥ (0 : Int) then (if c1 : x0_value < (128 : Int) then (1 : Int) else ((1 : Int) + (MakotoPkg.m_writer.sf_groups (x0_value / (128 : Int))))) else (0 : Int)
termination_by (x0_value + (1 : Int)).toNat
decreasing_by makoto_decreasing

end MakotoPkg
'
definitions=$joint_defs
defs=$(printf '%s' "$definitions" | tagged definitions)
joint_byte='∀ (x0_a : MakotoPkg.m_writer.T_State) (x0_b : MakotoPkg.m_writer.T_State) (x1_b : MakotoPkg.m_writer.T_State) (x0_s : List Int) (x0_t : List Int) (x1_t : List Int) (x0_ok : Bool) (x0_at : Int) (x0_other : Int) (x0_read : Option Int) (x0_dup : Option Int) (x0_res : Option Int),\n  (h1 : x0_at = x0_a.f_pos) →\n  (h2 : x1_t = x0_t) →\n  (h3 : x1_b = x0_b) →\n  (h4 : x0_dup = x0_read) →\n  (h5 : x0_res = x0_dup) →\n  (h6 : match x0_read with | some b1_n => (((MakotoPkg.m_writer.sf_span x0_s x0_t x0_at b1_n) ∧ (b1_n = (x0_at + (1 : Int)))) ∧ ((Makoto.Seq.get x0_t x0_at) = (if x0_ok = true then (1 : Int) else (0 : Int)))) | none => ((x0_t = x0_s) ∧ (x0_at ≥ (Makoto.Seq.len x0_t)))) →\n  (h7 : match x0_res with | some b2_i => ((x0_b.f_pos = b2_i) ∧ ((x0_b.f_bad = true) ↔ (x0_a.f_bad = true))) | none => ((x0_b.f_bad = true) ∧ (x0_b.f_pos = x0_at))) →\n  (¬(x1_b.f_bad = true)) → ((x1_b.f_pos = (x0_a.f_pos + (1 : Int))) ∧ ((Makoto.Seq.get x1_t x0_a.f_pos) = (if x0_ok = true then (1 : Int) else (0 : Int))))'
joint_empty='∀ (x0_in : List Int) (x0_key : List Int) (x0_n : Int) (x0_a : Int) (x0_h : MakotoPkg.m_test.T_Meta) (x0_tmp : MakotoPkg.m_test.T_Meta) (x0_head : MakotoPkg.m_test.T_Meta) (x0_call : Option MakotoPkg.m_test.T_Meta) (x0_copy : Option MakotoPkg.m_test.T_Meta) (x0_tag : MakotoPkg.m_test.T_Kind) (x0_pos : Int) (x0_start : Int) (x0_i : Int) (x0_value : Int) (x0_obj : MakotoPkg.m_test.T_View) (x0_ret : Option MakotoPkg.m_test.T_View),\n  (h1 : match x0_call with | some b0_h => (((((((Makoto.Seq.len x0_key) = (16 : Int)) ∧ (b0_h.f_size ≤ (67108864 : Int))) ∧ (MakotoPkg.m_test.sf_metadata x0_in x0_key)) ∧ (b0_h.f_layout = (MakotoPkg.m_test.sf_declared x0_in))) ∧ (b0_h.f_size = (MakotoPkg.m_test.sf_word x0_in (23 : Int) (8 : Int)))) ∧ (b0_h.f_checksum = (MakotoPkg.m_test.sf_word x0_in (31 : Int) (8 : Int)))) | none => (¬(MakotoPkg.m_test.sf_metadata x0_in x0_key))) →\n  (h2 : x0_copy = x0_call) →\n  (h3 : (Option.isSome x0_copy) = false) →\n  (h4 : x0_ret = (none : Option MakotoPkg.m_test.T_View)) →\n  match x0_ret with | some b2_f => (((((((((40 : Int) ≤ b2_f.f_start) ∧ (b2_f.f_start ≤ x0_n)) ∧ (x0_n ≤ (Makoto.Seq.len x0_in))) ∧ ((Makoto.Seq.len x0_key) = (16 : Int))) ∧ ((x0_n - b2_f.f_start) ≤ (67108864 : Int))) ∧ (MakotoPkg.m_test.sf_valid x0_in x0_n x0_key x0_a)) ∧ (b2_f.f_layout = (MakotoPkg.m_test.sf_declared x0_in))) ∧ (b2_f.f_start = (MakotoPkg.m_test.sf_offset b2_f.f_layout x0_a))) | none => (¬(MakotoPkg.m_test.sf_valid x0_in x0_n x0_key x0_a))'
joint_bad='∀ (x0_in : List Int) (x0_key : List Int) (x0_n : Int) (x0_a : Int) (x0_h : MakotoPkg.m_test.T_Meta) (x0_tmp : MakotoPkg.m_test.T_Meta) (x0_head : MakotoPkg.m_test.T_Meta) (x0_call : Option MakotoPkg.m_test.T_Meta) (x0_copy : Option MakotoPkg.m_test.T_Meta) (x0_tag : MakotoPkg.m_test.T_Kind) (x0_pos : Int) (x0_start : Int) (x0_i : Int) (x0_value : Int) (x0_obj : MakotoPkg.m_test.T_View) (x0_ret : Option MakotoPkg.m_test.T_View),\n  (h1 : match x0_call with | some b0_h => (((((((Makoto.Seq.len x0_key) = (16 : Int)) ∧ (b0_h.f_size ≤ (67108864 : Int))) ∧ (MakotoPkg.m_test.sf_metadata x0_in x0_key)) ∧ (b0_h.f_layout = (MakotoPkg.m_test.sf_declared x0_in))) ∧ (b0_h.f_size = (MakotoPkg.m_test.sf_word x0_in (23 : Int) (8 : Int)))) ∧ (b0_h.f_checksum = (MakotoPkg.m_test.sf_word x0_in (31 : Int) (8 : Int)))) | none => (¬(MakotoPkg.m_test.sf_metadata x0_in x0_key))) →\n  (h2 : x0_copy = x0_call) →\n  (h3 : (Option.isSome x0_copy) = true) →\n  (h4 : ((Option.isSome x0_copy) = true) → (x0_copy = (some x0_h))) →\n  (h5 : ((Option.isSome x0_copy) = true) → (x0_tmp = x0_h)) →\n  (h6 : x0_head = x0_tmp) →\n  (h7 : x0_tag = x0_head.f_layout) →\n  (h8 : x0_pos = (MakotoPkg.m_test.sf_offset x0_tag x0_a)) →\n  (h9 : x0_start = x0_pos) →\n  (h10 : x0_value = (MakotoPkg.m_test.sf_checksum x0_in x0_start x0_n)) →\n  (h11 : x0_value ≠ x0_head.f_checksum) →\n  (h12 : x0_ret = (none : Option MakotoPkg.m_test.T_View)) →\n  match x0_ret with | some b2_f => (((((((((40 : Int) ≤ b2_f.f_start) ∧ (b2_f.f_start ≤ x0_n)) ∧ (x0_n ≤ (Makoto.Seq.len x0_in))) ∧ ((Makoto.Seq.len x0_key) = (16 : Int))) ∧ ((x0_n - b2_f.f_start) ≤ (67108864 : Int))) ∧ (MakotoPkg.m_test.sf_valid x0_in x0_n x0_key x0_a)) ∧ (b2_f.f_layout = (MakotoPkg.m_test.sf_declared x0_in))) ∧ (b2_f.f_start = (MakotoPkg.m_test.sf_offset b2_f.f_layout x0_a))) | none => (¬(MakotoPkg.m_test.sf_valid x0_in x0_n x0_key x0_a))'
joint_wrapper='∀ (x0_s : List Int) (x0_key : List Int) (x0_max : Int) (x0_n : Int) (x0_i : Int) (x0_j : Int) (x0_p : Int) (x0_q : Int) (x0_result : Option MakotoPkg.m_codec.T_Header) (x0_prev : Option MakotoPkg.m_codec.T_Header),\n  (h1 : match x0_prev with | some b0_h => (((((MakotoPkg.m_codec.sf_bounded_metadata x0_s x0_key (67108864 : Int)) ∧ (b0_h.f_size ≤ (67108864 : Int))) ∧ (b0_h.f_layout = (MakotoPkg.m_codec.sf_declared x0_s))) ∧ (b0_h.f_size = (MakotoPkg.m_codec.sf_word x0_s (23 : Int) (8 : Int)))) ∧ (b0_h.f_checksum = (MakotoPkg.m_codec.sf_word x0_s (31 : Int) (8 : Int)))) | none => (¬(MakotoPkg.m_codec.sf_bounded_metadata x0_s x0_key (67108864 : Int)))) →\n  (h2 : x0_result = x0_prev) →\n  match x0_result with | some b0_h => (((((((((((((((Makoto.Seq.len x0_s) ≥ (40 : Int)) ∧ ((Makoto.Seq.len x0_key) = (16 : Int))) ∧ (b0_h.f_size ≤ (67108864 : Int))) ∧ ((Makoto.Seq.get x0_s (0 : Int)) = (78 : Int))) ∧ ((Makoto.Seq.get x0_s (1 : Int)) = (82 : Int))) ∧ ((Makoto.Seq.get x0_s (2 : Int)) = (84 : Int))) ∧ ((Makoto.Seq.get x0_s (3 : Int)) = (48 : Int))) ∧ ((Makoto.Seq.get x0_s (4 : Int)) = (0 : Int))) ∧ ((Makoto.Seq.get x0_s (22 : Int)) = (0 : Int))) ∧ (∀ b3_i : Int, (((0 : Int) ≤ b3_i) ∧ (b3_i < (16 : Int))) → ((Makoto.Seq.get x0_s ((6 : Int) + b3_i)) = (Makoto.Seq.get x0_key b3_i)))) ∧ (MakotoPkg.m_codec.sf_metadata x0_s x0_key)) ∧ (b0_h.f_layout = (MakotoPkg.m_codec.sf_declared x0_s))) ∧ (b0_h.f_size = (MakotoPkg.m_codec.sf_word x0_s (23 : Int) (8 : Int)))) ∧ (b0_h.f_checksum = (MakotoPkg.m_codec.sf_word x0_s (31 : Int) (8 : Int)))) | none => (¬(MakotoPkg.m_codec.sf_metadata x0_s x0_key))'
joint_width='∀ (x0_before : Int) (x0_index : Int) (x1_index : Int),\n  (h1 : ((0 : Int) ≤ x0_before) ∧ (x0_before ≤ (18446744073709551615 : Int))) →\n  (h2 : (1 : Int) ≤ x0_index) →\n  (h3 : (MakotoPkg.m_writer.sf_groups x0_before) ≤ ((11 : Int) - x0_index)) →\n  (h4 : x0_before ≥ (128 : Int)) →\n  (h5 : x1_index = (x0_index + (1 : Int))) →\n  ((1 : Int) ≤ x1_index) ∧ (x1_index ≤ (10 : Int))'
relation "$joint_byte" relational
test_archive v50-refuses-joint 1
mode="archive-replay-v51"
test_archive writer-joint 0
for change in 's/x0_res = x0_dup/x0_res = x0_res/' 's/x0_b.f_pos = b2_i/x0_b.f_pos = x0_other/' 's/x1_t x0_a.f_pos/x1_t x1_b.f_pos/' 's/b2_i/x0_other/g' 's/x0_b.f_bad = true/x0_b.f_bad = false/g'; do
    bad=$(printf '%s' "$joint_byte" | sed "$change")
    [ "$bad" != "$joint_byte" ]
    relation "$bad" relational
    test_archive broken-writer-joint 1
done
for claim in "$joint_empty" "$joint_bad" "$joint_wrapper"; do
    method='["relational"]'
    other='["frame_return"]'
    if [ "$claim" = "$joint_bad" ]; then method='["frame_return"]'; other='["relational"]'; fi
    component_slot "$claim" "$method"
    mode="archive-replay-v50"
    test_archive v50-refuses-header-component 1
    mode="archive-replay-v51"
    test_archive header-component 0
    component_slot "$claim" "$other"
    test_archive wrong-header-selector 1
    component_slot "$claim" "$method" '[[1],[1]]'
    test_archive extra-header-row 1
    component_slot "$claim" '["relational","frame_return"]' '[[1],[1]]'
    test_archive mixed-header-methods 1
done
bad=$(printf '%s' "$joint_empty" | sed 's/(Option.isSome x0_copy) = false/(Option.isSome x0_copy) = true/')
component_slot "$bad" '["relational"]'
test_archive false-early-refusal 1
bad=$(printf '%s' "$joint_bad" | sed 's/x0_value ≠ x0_head.f_checksum/x0_value = x0_head.f_checksum/')
component_slot "$bad" '["frame_return"]'
test_archive matching-checksum-refusal 1
bad=$(printf '%s' "$joint_wrapper" | sed 's/x0_result = x0_prev/x0_result = x0_result/')
component_slot "$bad" '["relational"]'
test_archive unrelated-header 1
ordered_parts='["bounds","bounded_words"]'
component_slot "$joint_width" "$ordered_parts" '[[1],[1]]'
mode="archive-replay-v50"
test_archive v50-refuses-width-components 1
mode="archive-replay-v51"
test_archive width-components 0
component_slot "$joint_width" '["bounded_words","bounds"]' '[[1],[1]]'
test_archive reversed-width-components 1
component_slot "$joint_width" "$ordered_parts" '[[1]]'
test_archive missing-width-component 1
bad=$(printf '%s' "$joint_width" | sed 's/(10 : Int)/(9 : Int)/')
component_slot "$bad" "$ordered_parts" '[[1],[1]]'
test_archive false-width-upper 1
echo 'Writer cursor, header return and ordered component replay checked.'

frame_defs='namespace MakotoPkg

def m_sample.sf_range (x0_before : List Int) (x0_after : List Int) (x0_low : Int) (x0_high : Int) : Prop :=
  ((((0 : Int) ≤ x0_low) ∧ ((x0_low ≤ x0_high) ∧ (x0_high ≤ (Makoto.Seq.len x0_after)))) ∧ ((Makoto.Seq.len x0_before) = (Makoto.Seq.len x0_after))) ∧ (∀ b7_k : Int, (((0 : Int) ≤ b7_k) ∧ (b7_k < (Makoto.Seq.len x0_before))) → (((b7_k < x0_low) ∨ (b7_k ≥ x0_high)) → ((Makoto.Seq.get x0_after b7_k) = (Makoto.Seq.get x0_before b7_k))))

structure m_sample.T_Book where
  f_count : Int
  f_begin : Int
  f_limit : Int
  f_ok : Bool
deriving DecidableEq

end MakotoPkg
'
definitions=$frame_defs
defs=$(printf '%s' "$definitions" | tagged definitions)
frame_record='∀ (x0_initial : MakotoPkg.m_sample.T_Book) (x1_result : MakotoPkg.m_sample.T_Book) (x2_result : MakotoPkg.m_sample.T_Book) (x0_flag : Bool),\n  (h1 : (x0_flag = true) → (x1_result = ({ x0_initial with f_ok := false }))) →\n  (h2 : (x0_flag = true) → (x2_result = x1_result)) →\n  (h3 : x0_flag = true) →\n  ((x2_result.f_count = x0_initial.f_count) ∧ (x2_result.f_begin = x0_initial.f_begin)) ∧ (x2_result.f_limit = x0_initial.f_limit)'
frame_start='∀ (x0_data : List Int) (x0_at : Int) (x0_n : Int),\n  (h1 : ((0 : Int) ≤ x0_at) ∧ (x0_at ≤ (Makoto.Seq.len x0_data))) →\n  (h2 : x0_n = (0 : Int)) →\n  MakotoPkg.m_sample.sf_range x0_data x0_data x0_at (x0_at + x0_n)'
frame_suffix='∀ (x0_data : List Int) (x1_data : List Int) (x0_n : Int),\n  (h1 : ((0 : Int) ≤ x0_n) ∧ (x0_n ≤ (Makoto.Seq.len x0_data))) →\n  (h2 : (Makoto.Seq.len x0_data) = (Makoto.Seq.len x1_data)) →\n  (h3 : ∀ b2_i : Int, ((x0_n ≤ b2_i) ∧ (b2_i < (Makoto.Seq.len x1_data))) → ((Makoto.Seq.get x1_data b2_i) = (Makoto.Seq.get x0_data b2_i))) →\n  MakotoPkg.m_sample.sf_range x0_data x1_data (0 : Int) x0_n'
fields_rows='[[1],[1],[1]]'
start_rows='[[1],[1],[1],[1],[1]]'
suffix_rows='[[1],[1],[1],[1],[1],[1]]'
for claim in "$frame_record" "$frame_start" "$frame_suffix"; do
    weights=$fields_rows
    if [ "$claim" = "$frame_start" ]; then weights=$start_rows; fi
    if [ "$claim" = "$frame_suffix" ]; then weights=$suffix_rows; fi
    relation "$claim" frames "$weights"
    mode="archive-replay-v51"
    test_archive v51-refuses-frames 1
    mode="archive-replay-v52"
    test_archive ordered-frames 0
    for rows in '[[1]]' '[[1],[1]]' '[[1],[1],[1],[1],[1],[1],[1]]'; do
        relation "$claim" frames "$rows"
        test_archive wrong-frame-leaves 1
    done
done
relation "$frame_start" frames "$suffix_rows"
test_archive duplicate-frame-side 1
relation "$frame_suffix" frames "$start_rows"
test_archive missing-frame-side 1
relation "$frame_suffix" frames '[[1],[1],[1],[1],[1],[0]]'
test_archive zero-final-frame-row 1
for change in 's/x0_initial.f_begin/x0_initial.f_count/' 's/f_ok := false/f_begin := (8 : Int)/' 's/h3 : x0_flag = true/h3 : x0_flag = false/'; do
    bad=$(printf '%s' "$frame_record" | sed "$change")
    [ "$bad" != "$frame_record" ]
    relation "$bad" frames "$fields_rows"
    test_archive changed-record-frame 1
done
bad=$(printf '%s' "$frame_start" | sed 's/x0_n = (0/x0_n = (1/')
relation "$bad" frames "$start_rows"
test_archive shifted-frame-start 1
for change in 's/x0_n ≤ b2_i/x0_n < b2_i/' 's/x0_data b2_i/x0_data x0_n/' 's/h2 : (Makoto.Seq.len x0_data)/h2 : (Makoto.Seq.len x1_data)/'; do
    bad=$(printf '%s' "$frame_suffix" | sed "$change")
    [ "$bad" != "$frame_suffix" ]
    relation "$bad" frames "$suffix_rows"
    test_archive changed-frame-suffix 1
done
definitions=$(printf '%s' "$frame_defs" | sed 's/x0_high ≤/x0_high </'; printf x)
definitions=${definitions%x}
[ "$definitions" != "$frame_defs" ]
defs=$(printf '%s' "$definitions" | tagged definitions)
relation "$frame_start" frames "$start_rows"
test_archive changed-frame-schema 1
echo 'Frame field leaves, initial equality and both interval sides checked.'

# Successful Option payloads require every pointwise observation and
# each constructor field in the original order.
success_pack() {
    rows='['
    separator=''
    n=$1
    while [ "$n" -gt 0 ]; do
        rows="$rows${separator}[1]"
        separator=','
        n=$((n-1))
    done
    rows="$rows]"
}

success_check() {
    defs=$(printf '%s' "$definitions" | tagged definitions)
    success_pack "$1"
    relation "$claim" frame_return "$rows"
    mode="archive-replay-v52"
    test_archive v52-refuses-success 1
    mode="archive-replay-v53"
    test_archive successful-payload 0
    for size in 1 "$(($1-1))" "$(($1+1))"; do
        success_pack "$size"
        relation "$claim" frame_return "$rows"
        test_archive wrong-success-arity 1
    done
    success_pack "$1"
    relation "$claim" frame_return "[[0],${rows#*,}"
    test_archive missing-first-success 1
    relation "$claim" frame_return "${rows%,*},[0]]"
    test_archive missing-final-success 1
    relation "$claim" frames "$rows"
    test_archive wrong-success-selector 1
    shift
    for change do
        bad=$(printf '%s' "$claim" | sed "$change")
        [ "$bad" != "$claim" ]
        relation "$bad" frame_return "$rows"
        test_archive changed-success-field 1
    done
}

definitions='namespace MakotoPkg

inductive m_codec.T_Tag where
  | v_Fixed | v_Compact | v_Dense
deriving DecidableEq
instance : Inhabited MakotoPkg.m_codec.T_Tag := ⟨MakotoPkg.m_codec.T_Tag.v_Fixed⟩

def m_codec.sf_word (x0_data : List Int) (x0_at : Int) (x0_count : Int) : Int :=
  @dite Int ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ ((((0 : Int) ≤ x0_at) ∧ (((0 : Int) ≤ x0_count) ∧ (x0_count ≤ (8 : Int)))) ∧ ((x0_at + x0_count) ≤ (Makoto.Seq.len x0_data)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_count = (0 : Int) then (0 : Int) else (let b3_last : Int := x0_count - (1 : Int); Makoto.bor (64 : Nat) false (MakotoPkg.m_codec.sf_word x0_data x0_at b3_last) (((Makoto.Seq.get x0_data (x0_at + b3_last)) * (Makoto.pow2 (b3_last * (8 : Int)))) % (18446744073709551616 : Int)))) (fun g0 => (0 : Int))
termination_by (x0_count + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_codec.sf_magic (x0_data : List Int) : Prop :=
  ((((((Makoto.Seq.len x0_data) ≥ (40 : Int)) ∧ ((Makoto.Seq.get x0_data (0 : Int)) = (78 : Int))) ∧ ((Makoto.Seq.get x0_data (1 : Int)) = (82 : Int))) ∧ ((Makoto.Seq.get x0_data (2 : Int)) = (84 : Int))) ∧ ((Makoto.Seq.get x0_data (3 : Int)) = (48 : Int))) ∧ ((Makoto.Seq.get x0_data (4 : Int)) = (0 : Int))

def m_codec.sf_bounded_metadata (x0_data : List Int) (x0_schema : List Int) (x0_maximum : Int) : Prop :=
  (((((((Makoto.Seq.len x0_data) ≥ (40 : Int)) ∧ ((Makoto.Seq.len x0_schema) = (16 : Int))) ∧ (MakotoPkg.m_codec.sf_magic x0_data)) ∧ ((Makoto.Seq.get x0_data (22 : Int)) = (0 : Int))) ∧ ((((Makoto.Seq.get x0_data (5 : Int)) = (0 : Int)) ∧ (((Makoto.Seq.get x0_data (39 : Int)) = (0 : Int)) ∨ ((Makoto.Seq.get x0_data (39 : Int)) = (2 : Int)))) ∨ (((Makoto.Seq.get x0_data (5 : Int)) = (1 : Int)) ∧ ((Makoto.Seq.get x0_data (39 : Int)) = (0 : Int))))) ∧ (∀ b0_i : Int, (((0 : Int) ≤ b0_i) ∧ (b0_i < (16 : Int))) → ((Makoto.Seq.get x0_data ((6 : Int) + b0_i)) = (Makoto.Seq.get x0_schema b0_i)))) ∧ ((MakotoPkg.m_codec.sf_word x0_data (23 : Int) (8 : Int)) ≤ x0_maximum)

def m_codec.sf_metadata (x0_data : List Int) (x0_schema : List Int) : Prop :=
  MakotoPkg.m_codec.sf_bounded_metadata x0_data x0_schema (67108864 : Int)

def m_codec.sf_declared (x0_data : List Int) : MakotoPkg.m_codec.T_Tag :=
  if (Makoto.Seq.get x0_data (5 : Int)) = (1 : Int) then MakotoPkg.m_codec.T_Tag.v_Dense else (if (Makoto.Seq.get x0_data (39 : Int)) = (2 : Int) then MakotoPkg.m_codec.T_Tag.v_Compact else MakotoPkg.m_codec.T_Tag.v_Fixed)

def m_codec.sf_offset (x0_layout : MakotoPkg.m_codec.T_Tag) (x0_alignment : Int) : Int :=
  x0_alignment

def m_codec.sf_step (x0_a : Int) (x0_b : Int) : Int :=
  x0_a + x0_b

def m_codec.sf_padded (x0_data : List Int) (x0_start : Int) : Prop :=
  (((40 : Int) ≤ x0_start) ∧ (x0_start ≤ (Makoto.Seq.len x0_data))) ∧ (∀ b3_i : Int, (((40 : Int) ≤ b3_i) ∧ (b3_i < x0_start)) → ((Makoto.Seq.get x0_data b3_i) = (0 : Int)))

def m_codec.sf_checksum (x0_data : List Int) (x0_start : Int) (x0_end : Int) : Int :=
  @dite Int ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ (((0 : Int) ≤ x0_start) ∧ ((x0_start ≤ x0_end) ∧ (x0_end ≤ (Makoto.Seq.len x0_data))))) (Classical.propDecidable _) (fun g0 => if c1 : x0_end = x0_start then (0 : Int) else (MakotoPkg.m_codec.sf_step (MakotoPkg.m_codec.sf_checksum x0_data x0_start (x0_end - (1 : Int))) (Makoto.Seq.get x0_data (x0_end - (1 : Int))))) (fun g0 => (0 : Int))
termination_by ((x0_end - x0_start) + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_codec.sf_fits (x0_cap : Int) (x0_schema_len : Int) (x0_start : Int) (x0_used : Int) : Prop :=
  ((x0_schema_len = (16 : Int)) ∧ (((40 : Int) ≤ x0_start) ∧ ((x0_start ≤ x0_used) ∧ (x0_used ≤ x0_cap)))) ∧ ((x0_used - x0_start) ≤ (67108864 : Int))

def m_codec.sf_wrote (x0_before : List Int) (x0_after : List Int) (x0_at : Int) (x0_next : Int) : Prop :=
  ((((0 : Int) ≤ x0_at) ∧ ((x0_at ≤ x0_next) ∧ (x0_next ≤ (Makoto.Seq.len x0_after)))) ∧ ((Makoto.Seq.len x0_before) = (Makoto.Seq.len x0_after))) ∧ (∀ b4_i : Int, (((0 : Int) ≤ b4_i) ∧ (b4_i < (Makoto.Seq.len x0_before))) → (((b4_i < x0_at) ∨ (b4_i ≥ x0_next)) → ((Makoto.Seq.get x0_after b4_i) = (Makoto.Seq.get x0_before b4_i))))

def m_codec.sf_valid (x0_data : List Int) (x0_used : Int) (x0_schema : List Int) (x0_alignment : Int) : Prop :=
  ((((x0_used < (40 : Int)) ∨ (x0_used > (Makoto.Seq.len x0_data))) ∨ (¬(MakotoPkg.m_codec.sf_metadata x0_data x0_schema))) → False) ∧ ((¬(((x0_used < (40 : Int)) ∨ (x0_used > (Makoto.Seq.len x0_data))) ∨ (¬(MakotoPkg.m_codec.sf_metadata x0_data x0_schema)))) → ((((((40 : Int) ≤ (MakotoPkg.m_codec.sf_offset (MakotoPkg.m_codec.sf_declared x0_data) x0_alignment)) ∧ ((MakotoPkg.m_codec.sf_offset (MakotoPkg.m_codec.sf_declared x0_data) x0_alignment) ≤ x0_used)) ∧ ((MakotoPkg.m_codec.sf_word x0_data (23 : Int) (8 : Int)) = (x0_used - (MakotoPkg.m_codec.sf_offset (MakotoPkg.m_codec.sf_declared x0_data) x0_alignment)))) ∧ (MakotoPkg.m_codec.sf_padded x0_data (MakotoPkg.m_codec.sf_offset (MakotoPkg.m_codec.sf_declared x0_data) x0_alignment))) ∧ ((MakotoPkg.m_codec.sf_word x0_data (31 : Int) (8 : Int)) = (MakotoPkg.m_codec.sf_checksum x0_data (MakotoPkg.m_codec.sf_offset (MakotoPkg.m_codec.sf_declared x0_data) x0_alignment) x0_used))))

end MakotoPkg
'
claim='∀ (x0_align : Int) (x0_sum : Int) (x0_end : Int) (x0_size : Int) (x0_progress : Int) (x0_begin : Int) (x0_before : List Int) (x0_stored : List Int) (x0_final : List Int) (x0_header : List Int) (x0_initial : List Int) (x0_bytes : List Int) (x0_key : List Int) (x0_answer : Option Int) (x0_tag : MakotoPkg.m_codec.T_Tag),\n  (h1 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_header)) → (((0 : Int) ≤ (Makoto.Seq.get x0_header w0)) ∧ ((Makoto.Seq.get x0_header w0) ≤ (255 : Int))))) →\n  (h2 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_stored)) → (((0 : Int) ≤ (Makoto.Seq.get x0_stored w0)) ∧ ((Makoto.Seq.get x0_stored w0) ≤ (255 : Int))))) →\n  (h3 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_initial)) → (((0 : Int) ≤ (Makoto.Seq.get x0_initial w0)) ∧ ((Makoto.Seq.get x0_initial w0) ≤ (255 : Int))))) →\n  (h4 : x0_begin = (MakotoPkg.m_codec.sf_offset x0_tag x0_align)) →\n  (h5 : (40 : Int) ≤ x0_begin) →\n  (h6 : (Makoto.Seq.len x0_key) = (16 : Int)) →\n  (h7 : MakotoPkg.m_codec.sf_wrote x0_before x0_stored (31 : Int) ((31 : Int) + (8 : Int))) →\n  (h8 : (MakotoPkg.m_codec.sf_word x0_stored (31 : Int) (8 : Int)) = x0_sum) →\n  (h9 : x0_final = x0_stored) →\n  (h10 : x0_answer = (some x0_end)) →\n  (h11 : ∀ b1_idx : Int, (((0 : Int) ≤ b1_idx) ∧ (b1_idx < (8 : Int))) → ((Makoto.Seq.get x0_header ((23 : Int) + b1_idx)) = ((x0_size / (Makoto.pow2 (b1_idx * (8 : Int)))) % (256 : Int)))) →\n  (h12 : ∀ b2_idx : Int, (((0 : Int) ≤ b2_idx) ∧ (b2_idx < (8 : Int))) → ((Makoto.Seq.get x0_stored ((31 : Int) + b2_idx)) = ((x0_sum / (Makoto.pow2 (b2_idx * (8 : Int)))) % (256 : Int)))) →\n  (h13 : x0_begin ≤ x0_end) →\n  (h14 : x0_end ≤ (Makoto.Seq.len x0_initial)) →\n  (h15 : x0_before = x0_header) →\n  (h16 : MakotoPkg.m_codec.sf_wrote x0_initial x0_header (0 : Int) x0_begin) →\n  (h17 : x0_size = (x0_end - x0_begin)) →\n  (h18 : (MakotoPkg.m_codec.sf_metadata x0_header x0_key) ∧ ((MakotoPkg.m_codec.sf_declared x0_header) = x0_tag)) →\n  (h19 : ((MakotoPkg.m_codec.sf_word x0_header (23 : Int) (8 : Int)) = x0_size) ∧ (MakotoPkg.m_codec.sf_padded x0_header x0_begin)) →\n  (h20 : x0_sum = (MakotoPkg.m_codec.sf_checksum x0_initial x0_begin x0_end)) →\n  match x0_answer with | some b0_count => (((((40 : Int) ≤ (MakotoPkg.m_codec.sf_offset x0_tag x0_align)) ∧ (((MakotoPkg.m_codec.sf_offset x0_tag x0_align) ≤ b0_count) ∧ (b0_count ≤ (Makoto.Seq.len x0_final)))) ∧ (∀ b6_idx : Int, (((0 : Int) ≤ b6_idx) ∧ (b6_idx < (8 : Int))) → ((Makoto.Seq.get x0_final ((23 : Int) + b6_idx)) = (((b0_count - (MakotoPkg.m_codec.sf_offset x0_tag x0_align)) / (Makoto.pow2 (b6_idx * (8 : Int)))) % (256 : Int))))) ∧ (∀ b7_idx : Int, (((0 : Int) ≤ b7_idx) ∧ (b7_idx < (8 : Int))) → ((Makoto.Seq.get x0_final ((31 : Int) + b7_idx)) = (((MakotoPkg.m_codec.sf_checksum x0_initial (MakotoPkg.m_codec.sf_offset x0_tag x0_align) b0_count) / (Makoto.pow2 (b7_idx * (8 : Int)))) % (256 : Int))))) | none => True'
success_check 9 's/(31 : Int) + b/(30 : Int) + b/' 's/none => True/none => False/' 's/x0_answer = (some x0_end)/x0_answer = (some x0_align)/'

definitions='namespace MakotoPkg

inductive m_test.T_Kind where
  | v_Short | v_Long
deriving DecidableEq
instance : Inhabited MakotoPkg.m_test.T_Kind := ⟨MakotoPkg.m_test.T_Kind.v_Short⟩

structure m_test.T_Meta where
  f_layout : MakotoPkg.m_test.T_Kind
  f_size : Int
  f_checksum : Int
deriving DecidableEq

structure m_test.T_View where
  f_start : Int
  f_layout : MakotoPkg.m_test.T_Kind
deriving DecidableEq

def m_test.sf_metadata (x0_data : List Int) (x0_schema : List Int) : Prop :=
  (Makoto.Seq.len x0_schema) = (16 : Int)

def m_test.sf_declared (x0_data : List Int) : MakotoPkg.m_test.T_Kind :=
  MakotoPkg.m_test.T_Kind.v_Long

def m_test.sf_offset (x0_layout : MakotoPkg.m_test.T_Kind) (x0_alignment : Int) : Int :=
  x0_alignment

def m_test.sf_word (x0_data : List Int) (x0_pos : Int) (x0_n : Int) : Int :=
  Makoto.Seq.get x0_data x0_pos

def m_test.sf_checksum (x0_data : List Int) (x0_a : Int) (x0_b : Int) : Int :=
  Makoto.Seq.get x0_data (0 : Int)

def m_test.sf_padded (x0_data : List Int) (x0_start : Int) : Prop :=
  (((40 : Int) ≤ x0_start) ∧ (x0_start ≤ (Makoto.Seq.len x0_data))) ∧ (∀ b3_i : Int, (((40 : Int) ≤ b3_i) ∧ (b3_i < x0_start)) → ((Makoto.Seq.get x0_data b3_i) = (0 : Int)))

def m_test.sf_valid (x0_data : List Int) (x0_used : Int) (x0_schema : List Int) (x0_alignment : Int) : Prop :=
  ((((x0_used < (40 : Int)) ∨ (x0_used > (Makoto.Seq.len x0_data))) ∨ (¬(MakotoPkg.m_test.sf_metadata x0_data x0_schema))) → False) ∧ ((¬(((x0_used < (40 : Int)) ∨ (x0_used > (Makoto.Seq.len x0_data))) ∨ (¬(MakotoPkg.m_test.sf_metadata x0_data x0_schema)))) → ((((((40 : Int) ≤ (MakotoPkg.m_test.sf_offset (MakotoPkg.m_test.sf_declared x0_data) x0_alignment)) ∧ ((MakotoPkg.m_test.sf_offset (MakotoPkg.m_test.sf_declared x0_data) x0_alignment) ≤ x0_used)) ∧ ((MakotoPkg.m_test.sf_word x0_data (23 : Int) (8 : Int)) = (x0_used - (MakotoPkg.m_test.sf_offset (MakotoPkg.m_test.sf_declared x0_data) x0_alignment)))) ∧ (MakotoPkg.m_test.sf_padded x0_data (MakotoPkg.m_test.sf_offset (MakotoPkg.m_test.sf_declared x0_data) x0_alignment))) ∧ ((MakotoPkg.m_test.sf_word x0_data (31 : Int) (8 : Int)) = (MakotoPkg.m_test.sf_checksum x0_data (MakotoPkg.m_test.sf_offset (MakotoPkg.m_test.sf_declared x0_data) x0_alignment) x0_used))))

end MakotoPkg
'
claim='∀ (x0_in : List Int) (x0_key : List Int) (x0_n : Int) (x0_a : Int) (x0_h : MakotoPkg.m_test.T_Meta) (x0_tmp : MakotoPkg.m_test.T_Meta) (x0_head : MakotoPkg.m_test.T_Meta) (x0_call : Option MakotoPkg.m_test.T_Meta) (x0_copy : Option MakotoPkg.m_test.T_Meta) (x0_tag : MakotoPkg.m_test.T_Kind) (x0_pos : Int) (x0_start : Int) (x0_i : Int) (x0_value : Int) (x0_obj : MakotoPkg.m_test.T_View) (x0_ret : Option MakotoPkg.m_test.T_View),\n  (h1 : match x0_call with | some b0_h => (((((((Makoto.Seq.len x0_key) = (16 : Int)) ∧ (b0_h.f_size ≤ (67108864 : Int))) ∧ (MakotoPkg.m_test.sf_metadata x0_in x0_key)) ∧ (b0_h.f_layout = (MakotoPkg.m_test.sf_declared x0_in))) ∧ (b0_h.f_size = (MakotoPkg.m_test.sf_word x0_in (23 : Int) (8 : Int)))) ∧ (b0_h.f_checksum = (MakotoPkg.m_test.sf_word x0_in (31 : Int) (8 : Int)))) | none => (¬(MakotoPkg.m_test.sf_metadata x0_in x0_key))) →\n  (h2 : x0_copy = x0_call) →\n  (h3 : (Option.isSome x0_copy) = true) →\n  (h4 : ((Option.isSome x0_copy) = true) → (x0_copy = (some x0_h))) →\n  (h5 : ((Option.isSome x0_copy) = true) → (x0_tmp = x0_h)) →\n  (h6 : x0_head = x0_tmp) →\n  (h7 : x0_tag = x0_head.f_layout) →\n  (h8 : x0_pos = (MakotoPkg.m_test.sf_offset x0_tag x0_a)) →\n  (h9 : x0_start = x0_pos) →\n  (h10 : x0_value = (MakotoPkg.m_test.sf_checksum x0_in x0_start x0_n)) →\n  (h11 : x0_value = x0_head.f_checksum) →\n  (h12 : (((40 : Int) ≤ x0_start) ∧ (x0_start ≤ x0_n)) ∧ (x0_n ≤ (Makoto.Seq.len x0_in))) →\n  (h13 : x0_head.f_size = (x0_n - x0_start)) →\n  (h14 : MakotoPkg.m_test.sf_padded x0_in x0_i) →\n  (h15 : x0_start = x0_i) →\n  (h16 : x0_obj = ({ f_start := x0_start, f_layout := x0_tag } : MakotoPkg.m_test.T_View)) →\n  (h17 : x0_ret = (some x0_obj)) →\n  match x0_ret with | some b2_f => (((((((((40 : Int) ≤ b2_f.f_start) ∧ (b2_f.f_start ≤ x0_n)) ∧ (x0_n ≤ (Makoto.Seq.len x0_in))) ∧ ((Makoto.Seq.len x0_key) = (16 : Int))) ∧ ((x0_n - b2_f.f_start) ≤ (67108864 : Int))) ∧ (MakotoPkg.m_test.sf_valid x0_in x0_n x0_key x0_a)) ∧ (b2_f.f_layout = (MakotoPkg.m_test.sf_declared x0_in))) ∧ (b2_f.f_start = (MakotoPkg.m_test.sf_offset b2_f.f_layout x0_a))) | none => (¬(MakotoPkg.m_test.sf_valid x0_in x0_n x0_key x0_a))'
success_check 12 's/x0_value = x0_head.f_checksum/x0_value ≠ x0_head.f_checksum/' 's/x0_head.f_size = (x0_n - x0_start)/x0_head.f_size = (x0_n + x0_start)/' 's/x0_ret = (some x0_obj)/x0_ret = x0_ret/'

definitions='namespace MakotoPkg

inductive m_codec.T_Tag where
  | v_Fixed | v_Compact | v_Dense
deriving DecidableEq
instance : Inhabited MakotoPkg.m_codec.T_Tag := ⟨MakotoPkg.m_codec.T_Tag.v_Fixed⟩

structure m_codec.T_Header where
  f_layout : MakotoPkg.m_codec.T_Tag
  f_size : Int
  f_checksum : Int
deriving DecidableEq

def m_codec.sf_word (x0_data : List Int) (x0_at : Int) (x0_count : Int) : Int :=
  @dite Int ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ ((((0 : Int) ≤ x0_at) ∧ (((0 : Int) ≤ x0_count) ∧ (x0_count ≤ (8 : Int)))) ∧ ((x0_at + x0_count) ≤ (Makoto.Seq.len x0_data)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_count = (0 : Int) then (0 : Int) else (let b3_last : Int := x0_count - (1 : Int); Makoto.bor (64 : Nat) false (MakotoPkg.m_codec.sf_word x0_data x0_at b3_last) (((Makoto.Seq.get x0_data (x0_at + b3_last)) * (Makoto.pow2 (b3_last * (8 : Int)))) % (18446744073709551616 : Int)))) (fun g0 => (0 : Int))
termination_by (x0_count + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_codec.sf_magic (x0_data : List Int) : Prop :=
  ((((((Makoto.Seq.len x0_data) ≥ (40 : Int)) ∧ ((Makoto.Seq.get x0_data (0 : Int)) = (78 : Int))) ∧ ((Makoto.Seq.get x0_data (1 : Int)) = (82 : Int))) ∧ ((Makoto.Seq.get x0_data (2 : Int)) = (84 : Int))) ∧ ((Makoto.Seq.get x0_data (3 : Int)) = (48 : Int))) ∧ ((Makoto.Seq.get x0_data (4 : Int)) = (0 : Int))

def m_codec.sf_bounded_metadata (x0_data : List Int) (x0_schema : List Int) (x0_maximum : Int) : Prop :=
  (((((((Makoto.Seq.len x0_data) ≥ (40 : Int)) ∧ ((Makoto.Seq.len x0_schema) = (16 : Int))) ∧ (MakotoPkg.m_codec.sf_magic x0_data)) ∧ ((Makoto.Seq.get x0_data (22 : Int)) = (0 : Int))) ∧ ((((Makoto.Seq.get x0_data (5 : Int)) = (0 : Int)) ∧ (((Makoto.Seq.get x0_data (39 : Int)) = (0 : Int)) ∨ ((Makoto.Seq.get x0_data (39 : Int)) = (2 : Int)))) ∨ (((Makoto.Seq.get x0_data (5 : Int)) = (1 : Int)) ∧ ((Makoto.Seq.get x0_data (39 : Int)) = (0 : Int))))) ∧ (∀ b0_i : Int, (((0 : Int) ≤ b0_i) ∧ (b0_i < (16 : Int))) → ((Makoto.Seq.get x0_data ((6 : Int) + b0_i)) = (Makoto.Seq.get x0_schema b0_i)))) ∧ ((MakotoPkg.m_codec.sf_word x0_data (23 : Int) (8 : Int)) ≤ x0_maximum)

def m_codec.sf_metadata (x0_data : List Int) (x0_schema : List Int) : Prop :=
  MakotoPkg.m_codec.sf_bounded_metadata x0_data x0_schema (67108864 : Int)

def m_codec.sf_declared (x0_data : List Int) : MakotoPkg.m_codec.T_Tag :=
  if (Makoto.Seq.get x0_data (5 : Int)) = (1 : Int) then MakotoPkg.m_codec.T_Tag.v_Dense else (if (Makoto.Seq.get x0_data (39 : Int)) = (2 : Int) then MakotoPkg.m_codec.T_Tag.v_Compact else MakotoPkg.m_codec.T_Tag.v_Fixed)

end MakotoPkg
'
claim='∀ (x0_s : List Int) (x0_key : List Int) (x0_max : Int) (x0_count : Int) (x0_go : Bool) (x0_tag : MakotoPkg.m_codec.T_Tag) (x0_size : Int) (x0_sum : Int) (x0_obj : MakotoPkg.m_codec.T_Header) (x0_result : Option MakotoPkg.m_codec.T_Header) (x1_i0 : Int) (x1_b0 : Int) (x1_i1 : Int) (x1_b1 : Int) (x1_i2 : Int) (x1_b2 : Int) (x1_i3 : Int) (x1_b3 : Int) (x1_i4 : Int) (x1_b4 : Int) (x1_i22 : Int) (x1_b22 : Int) (x1_i5 : Int) (x1_b5 : Int) (x1_i39 : Int) (x1_b39 : Int),\n  (h1 : (Makoto.Seq.len x0_s) ≥ (40 : Int)) →\n  (h2 : (Makoto.Seq.len x0_key) = (16 : Int)) →\n  (h3 : x0_go = false) →\n  (h4 : x1_i0 = (0 : Int)) →\n  (h5 : x1_b0 = (Makoto.Seq.get x0_s x1_i0)) →\n  (h6 : x1_b0 = (78 : Int)) →\n  (h7 : x1_i1 = (1 : Int)) →\n  (h8 : x1_b1 = (Makoto.Seq.get x0_s x1_i1)) →\n  (h9 : x1_b1 = (82 : Int)) →\n  (h10 : (x0_go = false) → (x1_i2 = (2 : Int))) →\n  (h11 : (x0_go = false) → (x1_b2 = (Makoto.Seq.get x0_s x1_i2))) →\n  (h12 : x1_b2 = (84 : Int)) →\n  (h13 : x1_i3 = (3 : Int)) →\n  (h14 : x1_b3 = (Makoto.Seq.get x0_s x1_i3)) →\n  (h15 : x1_b3 = (48 : Int)) →\n  (h16 : x1_i4 = (4 : Int)) →\n  (h17 : x1_b4 = (Makoto.Seq.get x0_s x1_i4)) →\n  (h18 : x1_b4 = (0 : Int)) →\n  (h19 : x1_i22 = (22 : Int)) →\n  (h20 : x1_b22 = (Makoto.Seq.get x0_s x1_i22)) →\n  (h21 : x1_b22 = (0 : Int)) →\n  (h22 : x1_i5 = (5 : Int)) →\n  (h23 : x1_b5 = (Makoto.Seq.get x0_s x1_i5)) →\n  (h24 : x1_b5 = (0 : Int)) →\n  (h25 : x1_i39 = (39 : Int)) →\n  (h26 : x1_b39 = (Makoto.Seq.get x0_s x1_i39)) →\n  (h27 : x1_b39 = (0 : Int)) →\n  (h28 : x0_tag = MakotoPkg.m_codec.T_Tag.v_Fixed) →\n  (h29 : x0_count = (16 : Int)) →\n  (h30 : ∀ b4_i : Int, (((0 : Int) ≤ b4_i) ∧ (b4_i < x0_count)) → ((Makoto.Seq.get x0_s ((6 : Int) + b4_i)) = (Makoto.Seq.get x0_key b4_i))) →\n  (h31 : x0_size = (MakotoPkg.m_codec.sf_word x0_s (23 : Int) (8 : Int))) →\n  (h32 : x0_sum = (MakotoPkg.m_codec.sf_word x0_s (31 : Int) (8 : Int))) →\n  (h33 : x0_size ≤ x0_max) →\n  (h34 : x0_obj = ({ f_layout := x0_tag, f_size := x0_size, f_checksum := x0_sum } : MakotoPkg.m_codec.T_Header)) →\n  (h35 : x0_result = (some x0_obj)) →\n  match x0_result with | some b0_h => (((((MakotoPkg.m_codec.sf_bounded_metadata x0_s x0_key x0_max) ∧ (b0_h.f_size ≤ x0_max)) ∧ (b0_h.f_layout = (MakotoPkg.m_codec.sf_declared x0_s))) ∧ (b0_h.f_size = (MakotoPkg.m_codec.sf_word x0_s (23 : Int) (8 : Int)))) ∧ (b0_h.f_checksum = (MakotoPkg.m_codec.sf_word x0_s (31 : Int) (8 : Int)))) | none => (¬(MakotoPkg.m_codec.sf_bounded_metadata x0_s x0_key x0_max))'
success_check 33 's/x0_count = (16 : Int)/x0_count = (15 : Int)/' 's/x0_tag = MakotoPkg.m_codec.T_Tag.v_Fixed/x0_tag = MakotoPkg.m_codec.T_Tag.v_Dense/' 's/x0_result = (some x0_obj)/x0_result = x0_result/'

definitions='namespace MakotoPkg

inductive m_test.T_Layout where
  | v_Wide | v_Short | v_Unit
deriving DecidableEq
instance : Inhabited MakotoPkg.m_test.T_Layout := ⟨MakotoPkg.m_test.T_Layout.v_Wide⟩

def m_test.sf_word (x0_data : List Int) (x0_pos : Int) (x0_n : Int) : Int :=
  Makoto.Seq.get x0_data x0_pos

def m_test.sf_mark (x0_data : List Int) (x0_left : Int) (x0_right : Int) : Prop :=
  ∀ b0_k : Int, ((x0_left ≤ b0_k) ∧ (b0_k < x0_right)) → ((Makoto.Seq.get x0_data b0_k) = (28 : Int))

end MakotoPkg
'
defs=$(printf '%s' "$definitions" | tagged definitions)
claim='∀ (x0_data : List Int) (x0_tag : MakotoPkg.m_test.T_Layout) (x0_bound : Int) (x0_idx : Int) (x0_val : Int) (x0_free : Int),\n  (h1 : x0_tag = MakotoPkg.m_test.T_Layout.v_Unit) →\n  (h2 : x0_free < (6 : Int)) →\n  (h3 : x0_idx = (x0_bound + (1 : Int))) →\n  (h4 : (MakotoPkg.m_test.sf_word x0_data (23 : Int) (8 : Int)) = x0_val) →\n  (h5 : MakotoPkg.m_test.sf_mark x0_data (0 : Int) x0_idx) →\n  ((MakotoPkg.m_test.sf_word x0_data (23 : Int) (8 : Int)) = x0_val) ∧ (MakotoPkg.m_test.sf_mark x0_data (0 : Int) (x0_bound + (1 : Int)))'
relation "$claim" sliced
mode="archive-replay-v53"
test_archive prior-enum-slice 1
mode="archive-replay-v54"
test_archive enum-slice 0
for change in 's/v_Unit/v_Unknown/' 's/x0_tag : MakotoPkg.m_test.T_Layout/x0_tag : Int/' 's/x0_idx = (x0_bound + (1/x0_idx = (x0_bound + (2/' 's/x0_val) ∧/x0_idx) ∧/'; do
    bad=$(printf '%s' "$claim" | sed "$change")
    [ "$bad" != "$claim" ]
    relation "$bad" sliced
    test_archive unequal-enum-slice 1
done
relation "$claim" sliced '[[1],[1]]'
test_archive extra-slice-branch 1
relation "$claim" sliced '[[0]]'
test_archive zero-slice-branch 1

definitions='namespace MakotoPkg

inductive m_test.T_Layout where
  | v_Wide | v_Short | v_Unit
deriving DecidableEq
instance : Inhabited MakotoPkg.m_test.T_Layout := ⟨MakotoPkg.m_test.T_Layout.v_Wide⟩

def m_test.sf_step (x0_layout : MakotoPkg.m_test.T_Layout) : Int :=
  match x0_layout with | MakotoPkg.m_test.T_Layout.v_Wide => (6 : Int) | MakotoPkg.m_test.T_Layout.v_Short => (3 : Int) | MakotoPkg.m_test.T_Layout.v_Unit => (1 : Int)

def m_test.sf_scope (x0_src : List Int) (x0_dst : List Int) (x0_lo : Int) (x0_hi : Int) : Prop :=
  ((((0 : Int) ≤ x0_lo) ∧ ((x0_lo ≤ x0_hi) ∧ (x0_hi ≤ (Makoto.Seq.len x0_dst)))) ∧ ((Makoto.Seq.len x0_src) = (Makoto.Seq.len x0_dst))) ∧ (∀ b7_k : Int, (((0 : Int) ≤ b7_k) ∧ (b7_k < (Makoto.Seq.len x0_src))) → (((b7_k < x0_lo) ∨ (b7_k ≥ x0_hi)) → ((Makoto.Seq.get x0_dst b7_k) = (Makoto.Seq.get x0_src b7_k))))

def m_test.sf_read (x0_data : List Int) (x0_at : Int) (x0_width : Int) : Int :=
  @dite Int ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ ((((0 : Int) ≤ x0_at) ∧ ((0 : Int) ≤ x0_width)) ∧ ((x0_at + x0_width) ≤ (Makoto.Seq.len x0_data)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_width = (0 : Int) then (0 : Int) else ((Makoto.Seq.get x0_data x0_at) + ((256 : Int) * (MakotoPkg.m_test.sf_read x0_data (x0_at + (1 : Int)) (x0_width - (1 : Int)))))) (fun g0 => (0 : Int))
termination_by (x0_width + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_test.sf_array (x0_data : List Int) (x0_at : Int) (x0_n : Int) (x0_span : Int) : Prop :=
  (((((0 : Int) ≤ x0_at) ∧ ((0 : Int) ≤ x0_n)) ∧ (x0_span ≥ (1 : Int))) ∧ ((x0_at + (x0_n * x0_span)) ≤ (Makoto.Seq.len x0_data))) ∧ ((x0_span = (1 : Int)) ∨ (∀ b2_j : Int, (((0 : Int) ≤ b2_j) ∧ (b2_j < x0_n)) → ((MakotoPkg.m_test.sf_read x0_data (x0_at + (b2_j * x0_span)) (x0_span - (1 : Int))) = (13 : Int))))

end MakotoPkg
'
defs=$(printf '%s' "$definitions" | tagged definitions)
claim='∀ (x0_data : List Int) (x0_bytes : List Int) (x0_at : Int) (x0_layout : MakotoPkg.m_test.T_Layout) (x0_span : Int) (x0_count : Int) (x0_end : Int) (x0_seen : Int) (x0_reply : Option Int) (x0_old : List Int) (x0_flag : Bool),\n  (h1 : x0_span = (match x0_layout with | MakotoPkg.m_test.T_Layout.v_Wide => (6 : Int) | MakotoPkg.m_test.T_Layout.v_Short => (3 : Int) | MakotoPkg.m_test.T_Layout.v_Unit => (1 : Int))) →\n  (h2 : x0_count = (Makoto.Seq.len x0_bytes)) →\n  (h3 : x0_end = (x0_at + (x0_count * x0_span))) →\n  (h4 : x0_reply = (some x0_end)) →\n  (h5 : MakotoPkg.m_test.sf_scope x0_old x0_data x0_at x0_end) →\n  (h6 : MakotoPkg.m_test.sf_array x0_data x0_at x0_count x0_span) →\n  (h7 : ∀ b4_j : Int, (((0 : Int) ≤ b4_j) ∧ (b4_j < x0_count)) → ((Makoto.Seq.get x0_data ((x0_at + ((b4_j + (1 : Int)) * x0_span)) - (1 : Int))) = (Makoto.Seq.get x0_bytes b4_j))) →\n  match x0_reply with | some b0_n => ((((MakotoPkg.m_test.sf_scope x0_old x0_data x0_at b0_n) ∧ (b0_n = (x0_at + ((Makoto.Seq.len x0_bytes) * (MakotoPkg.m_test.sf_step x0_layout))))) ∧ (MakotoPkg.m_test.sf_array x0_data x0_at (Makoto.Seq.len x0_bytes) (MakotoPkg.m_test.sf_step x0_layout))) ∧ (∀ b5_j : Int, (((0 : Int) ≤ b5_j) ∧ (b5_j < (Makoto.Seq.len x0_bytes))) → ((Makoto.Seq.get x0_data ((x0_at + ((b5_j + (1 : Int)) * (MakotoPkg.m_test.sf_step x0_layout))) - (1 : Int))) = (Makoto.Seq.get x0_bytes b5_j)))) | none => (x0_count = x0_seen)'
writer_cases='["integer_relations","integer_relations","integer_relations"]'
component_slot "$claim" "$writer_cases" '[[1],[1],[1]]' 3 cases
mode="archive-replay-v53"
test_archive prior-layout-writer 1
mode="archive-replay-v54"
test_archive layout-writer 0
for change in 's/v_Unit =>/v_Wide =>/' 's/x0_bytes b5_j/x0_old b5_j/' 's/x0_reply = (some x0_end)/x0_reply = (some x0_at)/' 's/v_Wide => (6/v_Wide => (5/'; do
    bad=$(printf '%s' "$claim" | sed "$change")
    [ "$bad" != "$claim" ]
    component_slot "$bad" "$writer_cases" '[[1],[1],[1]]' 3 cases
    test_archive wrong-layout-writer 1
done
component_slot "$claim" '["integer_relations","bounds","integer_relations"]' '[[1],[1],[1]]' 3 cases
test_archive wrong-layout-component 1
for rows in '[[1],[1]]' '[[1],[1],[1],[1]]' '[[1],[0],[1]]'; do
    component_slot "$claim" "$writer_cases" "$rows" 3 cases
    test_archive wrong-layout-leaves 1
done

definitions='namespace MakotoPkg

def m_sample.sf_factor (x0_base : Int) (x0_count : Int) : Int :=
  if g0 : (x0_base > (0 : Int)) ∧ (x0_count ≥ (0 : Int)) then (if c1 : x0_count = (0 : Int) then (1 : Int) else (x0_base * (MakotoPkg.m_sample.sf_factor x0_base (x0_count - (1 : Int))))) else (0 : Int)
termination_by (x0_count + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_sample.sf_groups (x0_value : Int) : Int :=
  x0_value

end MakotoPkg
'
defs=$(printf '%s' "$definitions" | tagged definitions)
claim='∀ (x0_q : Int) (x1_q : Int) (x0_v : Int) (x0_n : Int) (x1_n : Int) (x0_case : Bool) (x0_off : Bool) (x0_width : Int) (x0_extra : Bool) (x0_other : Bool),\n  (h1 : x0_width = (if x0_case = true then (MakotoPkg.m_sample.sf_groups x0_v) else (8 : Int))) →\n  (h2 : x0_extra = (!x0_other)) →\n  (h3 : x0_off = (!x0_case)) →\n  (h4 : x0_off = false) →\n  (h5 : (0 : Int) ≤ x0_n) →\n  (h6 : x1_n = (x0_n + (1 : Int))) →\n  (h7 : x0_q = (x0_v / (MakotoPkg.m_sample.sf_factor (3 : Int) x0_n))) →\n  (h8 : x1_q = (x0_q / (3 : Int))) →\n  x1_q = (x0_v / (MakotoPkg.m_sample.sf_factor (3 : Int) x1_n))'
ratio_components='["affine","bounds"]'
component_slot "$claim" "$ratio_components" '[[1],[1]]' 3 inverted_cases
mode="archive-replay-v53"
test_archive prior-ratio-split 1
mode="archive-replay-v54"
test_archive ratio-split 0
for change in 's/x0_off = false/x0_off = true/' 's/(!x0_case)/(!x0_off)/' 's/if x0_case = true/if x0_case = false/' 's/x0_n + (1/x0_n + (2/' 's/x0_q \/ (3/x0_q \/ (4/'; do
    bad=$(printf '%s' "$claim" | sed "$change")
    [ "$bad" != "$claim" ]
    component_slot "$bad" "$ratio_components" '[[1],[1]]' 3 inverted_cases
    test_archive wrong-ratio-split 1
done
component_slot "$claim" '["bounds","affine"]' '[[1],[1]]' 3 inverted_cases
test_archive reordered-ratio-components 1
for rows in '[[1]]' '[[1],[1],[1]]' '[[1],[0]]'; do
    component_slot "$claim" "$ratio_components" "$rows" 3 inverted_cases
    test_archive wrong-ratio-leaves 1
done
echo 'Typed constructor slices, layout writer and inverted quotient branches checked.'

definitions='namespace MakotoPkg

inductive m_test.T_Kind where
  | v_Short | v_Long
deriving DecidableEq
instance : Inhabited MakotoPkg.m_test.T_Kind := ⟨MakotoPkg.m_test.T_Kind.v_Short⟩

structure m_test.T_Meta where
  f_layout : MakotoPkg.m_test.T_Kind
  f_size : Int
  f_checksum : Int
deriving DecidableEq

structure m_test.T_View where
  f_start : Int
  f_layout : MakotoPkg.m_test.T_Kind
deriving DecidableEq

def m_test.sf_metadata (x0_data : List Int) (x0_schema : List Int) : Prop :=
  (Makoto.Seq.len x0_schema) = (16 : Int)

def m_test.sf_declared (x0_data : List Int) : MakotoPkg.m_test.T_Kind :=
  MakotoPkg.m_test.T_Kind.v_Long

def m_test.sf_offset (x0_layout : MakotoPkg.m_test.T_Kind) (x0_alignment : Int) : Int :=
  x0_alignment

def m_test.sf_word (x0_data : List Int) (x0_pos : Int) (x0_n : Int) : Int :=
  Makoto.Seq.get x0_data x0_pos

def m_test.sf_checksum (x0_data : List Int) (x0_a : Int) (x0_b : Int) : Int :=
  Makoto.Seq.get x0_data (0 : Int)

def m_test.sf_padded (x0_data : List Int) (x0_start : Int) : Prop :=
  (((40 : Int) ≤ x0_start) ∧ (x0_start ≤ (Makoto.Seq.len x0_data))) ∧ (∀ b3_i : Int, (((40 : Int) ≤ b3_i) ∧ (b3_i < x0_start)) → ((Makoto.Seq.get x0_data b3_i) = (0 : Int)))

def m_test.sf_valid (x0_data : List Int) (x0_used : Int) (x0_schema : List Int) (x0_alignment : Int) : Prop :=
  ((((x0_used < (40 : Int)) ∨ (x0_used > (Makoto.Seq.len x0_data))) ∨ (¬(MakotoPkg.m_test.sf_metadata x0_data x0_schema))) → False) ∧ ((¬(((x0_used < (40 : Int)) ∨ (x0_used > (Makoto.Seq.len x0_data))) ∨ (¬(MakotoPkg.m_test.sf_metadata x0_data x0_schema)))) → ((((((40 : Int) ≤ (MakotoPkg.m_test.sf_offset (MakotoPkg.m_test.sf_declared x0_data) x0_alignment)) ∧ ((MakotoPkg.m_test.sf_offset (MakotoPkg.m_test.sf_declared x0_data) x0_alignment) ≤ x0_used)) ∧ ((MakotoPkg.m_test.sf_word x0_data (23 : Int) (8 : Int)) = (x0_used - (MakotoPkg.m_test.sf_offset (MakotoPkg.m_test.sf_declared x0_data) x0_alignment)))) ∧ (MakotoPkg.m_test.sf_padded x0_data (MakotoPkg.m_test.sf_offset (MakotoPkg.m_test.sf_declared x0_data) x0_alignment))) ∧ ((MakotoPkg.m_test.sf_word x0_data (31 : Int) (8 : Int)) = (MakotoPkg.m_test.sf_checksum x0_data (MakotoPkg.m_test.sf_offset (MakotoPkg.m_test.sf_declared x0_data) x0_alignment) x0_used))))

end MakotoPkg
'
defs=$(printf '%s' "$definitions" | tagged definitions)

claim='∀ (x0_in : List Int) (x0_key : List Int) (x0_n : Int) (x0_a : Int) (x0_h : MakotoPkg.m_test.T_Meta) (x0_tmp : MakotoPkg.m_test.T_Meta) (x0_head : MakotoPkg.m_test.T_Meta) (x0_call : Option MakotoPkg.m_test.T_Meta) (x0_copy : Option MakotoPkg.m_test.T_Meta) (x0_tag : MakotoPkg.m_test.T_Kind) (x0_pos : Int) (x0_start : Int) (x0_i : Int) (x0_value : Int) (x0_obj : MakotoPkg.m_test.T_View) (x0_ret : Option MakotoPkg.m_test.T_View),\n  (h1 : match x0_call with | some b0_h => (((((((Makoto.Seq.len x0_key) = (16 : Int)) ∧ (b0_h.f_size ≤ (67108864 : Int))) ∧ (MakotoPkg.m_test.sf_metadata x0_in x0_key)) ∧ (b0_h.f_layout = (MakotoPkg.m_test.sf_declared x0_in))) ∧ (b0_h.f_size = (MakotoPkg.m_test.sf_word x0_in (23 : Int) (8 : Int)))) ∧ (b0_h.f_checksum = (MakotoPkg.m_test.sf_word x0_in (31 : Int) (8 : Int)))) | none => (¬(MakotoPkg.m_test.sf_metadata x0_in x0_key))) →\n  (h2 : x0_copy = x0_call) →\n  (h3 : (Option.isSome x0_copy) = true) →\n  (h4 : ((Option.isSome x0_copy) = true) → (x0_copy = (some x0_h))) →\n  (h5 : ((Option.isSome x0_copy) = true) → (x0_tmp = x0_h)) →\n  (h6 : x0_head = x0_tmp) →\n  (h7 : x0_tag = x0_head.f_layout) →\n  (h8 : x0_pos = (MakotoPkg.m_test.sf_offset x0_tag x0_a)) →\n  (h9 : x0_start = x0_pos) →\n  (h10 : x0_start > x0_n) →\n  (h11 : x0_ret = (none : Option MakotoPkg.m_test.T_View)) →\n  match x0_ret with | some b2_f => (((((((((40 : Int) ≤ b2_f.f_start) ∧ (b2_f.f_start ≤ x0_n)) ∧ (x0_n ≤ (Makoto.Seq.len x0_in))) ∧ ((Makoto.Seq.len x0_key) = (16 : Int))) ∧ ((x0_n - b2_f.f_start) ≤ (67108864 : Int))) ∧ (MakotoPkg.m_test.sf_valid x0_in x0_n x0_key x0_a)) ∧ (b2_f.f_layout = (MakotoPkg.m_test.sf_declared x0_in))) ∧ (b2_f.f_start = (MakotoPkg.m_test.sf_offset b2_f.f_layout x0_a))) | none => (¬(MakotoPkg.m_test.sf_valid x0_in x0_n x0_key x0_a))'
layout_pair='["integer_relations","integer_relations"]'
layout_triple='["integer_relations","integer_relations","integer_relations"]'
component_slot "$claim" "$layout_pair" '[[1],[1]]' 3 case_components
mode="archive-replay-v54"
test_archive prior-range-exit 1
mode="archive-replay-v55"
test_archive outside-range-exit 0
component_slot "$claim" "$layout_triple" '[[1],[1],[1]]' 3 case_components
test_archive extra-range-selector 1
component_slot "$claim" "$layout_pair" '[[1],[0]]' 3 case_components
test_archive zero-range-selector 1
component_slot "$claim" "$layout_pair" '[[1],[1]]' 3 control
test_archive wrong-range-selector 1
relation "$claim" rejected_cell '[[1],[1]]'
test_archive absent-range-cell 1
for change in 's/x0_start > x0_n/x0_start ≥ x0_n/' 's/x0_tag = x0_head.f_layout/x0_tag = MakotoPkg.m_test.T_Kind.v_Long/'; do
    bad=$(printf '%s' "$claim" | sed "$change")
    [ "$bad" != "$claim" ]
    component_slot "$bad" "$layout_pair" '[[1],[1]]' 3 case_components
    test_archive false-range-exit 1
done

rejected_cell_check() {
    relation "$claim" rejected_cell '[[1],[1]]'
    mode="archive-replay-v54"
    test_archive prior-rejected-cell 1
    mode="archive-replay-v55"
    test_archive rejected-cell 0
    for rows in '[[1]]' '[[0],[1]]' '[[1],[0]]' '[[1],[1],[1]]'; do
        relation "$claim" rejected_cell "$rows"
        test_archive wrong-cell-guards 1
    done
    component_slot "$claim" "$layout_pair" '[[1],[1]]' 3 case_components
    test_archive mismatched-cell-selector 1
    for change in 's/x0_bad = true/x0_bad = false/' 's/≠/=/' "$@"; do
        bad=$(printf '%s' "$claim" | sed "$change")
        [ "$bad" != "$claim" ]
        relation "$bad" rejected_cell '[[1],[1]]'
        test_archive false-rejected-cell 1
    done
}

claim='∀ (x0_in : List Int) (x0_key : List Int) (x0_n : Int) (x0_a : Int) (x0_h : MakotoPkg.m_test.T_Meta) (x0_tmp : MakotoPkg.m_test.T_Meta) (x0_head : MakotoPkg.m_test.T_Meta) (x0_call : Option MakotoPkg.m_test.T_Meta) (x0_copy : Option MakotoPkg.m_test.T_Meta) (x0_tag : MakotoPkg.m_test.T_Kind) (x0_pos : Int) (x0_start : Int) (x0_i : Int) (x0_value : Int) (x0_obj : MakotoPkg.m_test.T_View) (x0_ret : Option MakotoPkg.m_test.T_View) (x0_bad : Bool),\n  (h1 : match x0_call with | some b0_h => (((((((Makoto.Seq.len x0_key) = (16 : Int)) ∧ (b0_h.f_size ≤ (67108864 : Int))) ∧ (MakotoPkg.m_test.sf_metadata x0_in x0_key)) ∧ (b0_h.f_layout = (MakotoPkg.m_test.sf_declared x0_in))) ∧ (b0_h.f_size = (MakotoPkg.m_test.sf_word x0_in (23 : Int) (8 : Int)))) ∧ (b0_h.f_checksum = (MakotoPkg.m_test.sf_word x0_in (31 : Int) (8 : Int)))) | none => (¬(MakotoPkg.m_test.sf_metadata x0_in x0_key))) →\n  (h2 : x0_copy = x0_call) →\n  (h3 : (Option.isSome x0_copy) = true) →\n  (h4 : ((Option.isSome x0_copy) = true) → (x0_copy = (some x0_h))) →\n  (h5 : ((Option.isSome x0_copy) = true) → (x0_tmp = x0_h)) →\n  (h6 : x0_head = x0_tmp) →\n  (h7 : x0_tag = x0_head.f_layout) →\n  (h8 : x0_pos = (MakotoPkg.m_test.sf_offset x0_tag x0_a)) →\n  (h9 : x0_start = x0_pos) →\n  (h10 : ((40 : Int) ≤ x0_i) ∧ (x0_i < x0_start)) →\n  (h11 : x0_value = (Makoto.Seq.get x0_in x0_i)) →\n  (h12 : x0_bad = (decide (x0_value ≠ (0 : Int)))) →\n  (h13 : x0_bad = true) →\n  (h14 : x0_ret = (none : Option MakotoPkg.m_test.T_View)) →\n  match x0_ret with | some b2_f => (((((((((40 : Int) ≤ b2_f.f_start) ∧ (b2_f.f_start ≤ x0_n)) ∧ (x0_n ≤ (Makoto.Seq.len x0_in))) ∧ ((Makoto.Seq.len x0_key) = (16 : Int))) ∧ ((x0_n - b2_f.f_start) ≤ (67108864 : Int))) ∧ (MakotoPkg.m_test.sf_valid x0_in x0_n x0_key x0_a)) ∧ (b2_f.f_layout = (MakotoPkg.m_test.sf_declared x0_in))) ∧ (b2_f.f_start = (MakotoPkg.m_test.sf_offset b2_f.f_layout x0_a))) | none => (¬(MakotoPkg.m_test.sf_valid x0_in x0_n x0_key x0_a))'
rejected_cell_check 's/(40 : Int) ≤ x0_i/(39 : Int) ≤ x0_i/' 's/x0_i < x0_start/x0_i ≤ x0_start/'

definitions='namespace MakotoPkg

inductive m_codec.T_Tag where
  | v_Fixed | v_Compact | v_Dense
deriving DecidableEq
instance : Inhabited MakotoPkg.m_codec.T_Tag := ⟨MakotoPkg.m_codec.T_Tag.v_Fixed⟩

structure m_codec.T_Header where
  f_layout : MakotoPkg.m_codec.T_Tag
  f_size : Int
  f_checksum : Int
deriving DecidableEq

def m_codec.sf_word (x0_data : List Int) (x0_at : Int) (x0_count : Int) : Int :=
  @dite Int ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ ((((0 : Int) ≤ x0_at) ∧ (((0 : Int) ≤ x0_count) ∧ (x0_count ≤ (8 : Int)))) ∧ ((x0_at + x0_count) ≤ (Makoto.Seq.len x0_data)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_count = (0 : Int) then (0 : Int) else (let b3_last : Int := x0_count - (1 : Int); Makoto.bor (64 : Nat) false (MakotoPkg.m_codec.sf_word x0_data x0_at b3_last) (((Makoto.Seq.get x0_data (x0_at + b3_last)) * (Makoto.pow2 (b3_last * (8 : Int)))) % (18446744073709551616 : Int)))) (fun g0 => (0 : Int))
termination_by (x0_count + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_codec.sf_magic (x0_data : List Int) : Prop :=
  ((((((Makoto.Seq.len x0_data) ≥ (40 : Int)) ∧ ((Makoto.Seq.get x0_data (0 : Int)) = (78 : Int))) ∧ ((Makoto.Seq.get x0_data (1 : Int)) = (82 : Int))) ∧ ((Makoto.Seq.get x0_data (2 : Int)) = (84 : Int))) ∧ ((Makoto.Seq.get x0_data (3 : Int)) = (48 : Int))) ∧ ((Makoto.Seq.get x0_data (4 : Int)) = (0 : Int))

def m_codec.sf_bounded_metadata (x0_data : List Int) (x0_schema : List Int) (x0_maximum : Int) : Prop :=
  (((((((Makoto.Seq.len x0_data) ≥ (40 : Int)) ∧ ((Makoto.Seq.len x0_schema) = (16 : Int))) ∧ (MakotoPkg.m_codec.sf_magic x0_data)) ∧ ((Makoto.Seq.get x0_data (22 : Int)) = (0 : Int))) ∧ ((((Makoto.Seq.get x0_data (5 : Int)) = (0 : Int)) ∧ (((Makoto.Seq.get x0_data (39 : Int)) = (0 : Int)) ∨ ((Makoto.Seq.get x0_data (39 : Int)) = (2 : Int)))) ∨ (((Makoto.Seq.get x0_data (5 : Int)) = (1 : Int)) ∧ ((Makoto.Seq.get x0_data (39 : Int)) = (0 : Int))))) ∧ (∀ b0_i : Int, (((0 : Int) ≤ b0_i) ∧ (b0_i < (16 : Int))) → ((Makoto.Seq.get x0_data ((6 : Int) + b0_i)) = (Makoto.Seq.get x0_schema b0_i)))) ∧ ((MakotoPkg.m_codec.sf_word x0_data (23 : Int) (8 : Int)) ≤ x0_maximum)

def m_codec.sf_metadata (x0_data : List Int) (x0_schema : List Int) : Prop :=
  MakotoPkg.m_codec.sf_bounded_metadata x0_data x0_schema (67108864 : Int)

def m_codec.sf_declared (x0_data : List Int) : MakotoPkg.m_codec.T_Tag :=
  if (Makoto.Seq.get x0_data (5 : Int)) = (1 : Int) then MakotoPkg.m_codec.T_Tag.v_Dense else (if (Makoto.Seq.get x0_data (39 : Int)) = (2 : Int) then MakotoPkg.m_codec.T_Tag.v_Compact else MakotoPkg.m_codec.T_Tag.v_Fixed)

end MakotoPkg
'
defs=$(printf '%s' "$definitions" | tagged definitions)

claim='∀ (x0_s : List Int) (x0_key : List Int) (x0_max : Int) (x0_n : Int) (x0_i : Int) (x0_j : Int) (x0_p : Int) (x0_q : Int) (x0_result : Option MakotoPkg.m_codec.T_Header) (x0_prev : Option MakotoPkg.m_codec.T_Header) (x0_bad : Bool),\n  (h1 : x0_result = (none : Option MakotoPkg.m_codec.T_Header)) →\n  (h2 : ((0 : Int) ≤ x0_i) ∧ (x0_i < (16 : Int))) →\n  (h3 : x0_j = ((6 : Int) + x0_i)) →\n  (h4 : x0_p = (Makoto.Seq.get x0_s x0_j)) →\n  (h5 : x0_q = (Makoto.Seq.get x0_key x0_i)) →\n  (h6 : x0_bad = (decide (x0_p ≠ x0_q))) →\n  (h7 : x0_bad = true) →\n  match x0_result with | some b0_h => (((((MakotoPkg.m_codec.sf_bounded_metadata x0_s x0_key x0_max) ∧ (b0_h.f_size ≤ x0_max)) ∧ (b0_h.f_layout = (MakotoPkg.m_codec.sf_declared x0_s))) ∧ (b0_h.f_size = (MakotoPkg.m_codec.sf_word x0_s (23 : Int) (8 : Int)))) ∧ (b0_h.f_checksum = (MakotoPkg.m_codec.sf_word x0_s (31 : Int) (8 : Int)))) | none => (¬(MakotoPkg.m_codec.sf_bounded_metadata x0_s x0_key x0_max))'
rejected_cell_check 's/(6 : Int) + x0_i/(7 : Int) + x0_i/' 's/x0_i < (16/x0_i ≤ (16/'

claim='∀ (x0_s : List Int) (x0_key : List Int) (x0_max : Int) (x0_n : Int) (x0_i : Int) (x0_j : Int) (x0_p : Int) (x0_q : Int) (x0_result : Option MakotoPkg.m_codec.T_Header) (x0_prev : Option MakotoPkg.m_codec.T_Header) (x0_tag : MakotoPkg.m_codec.T_Tag) (x0_bad : Bool),\n  (h1 : x0_result = (none : Option MakotoPkg.m_codec.T_Header)) →\n  (h2 : x0_n = (MakotoPkg.m_codec.sf_word x0_s (23 : Int) (8 : Int))) →\n  (h3 : x0_bad = (decide (x0_n > x0_max))) →\n  (h4 : x0_bad = true) →\n  (h5 : x0_i = (0 : Int)) →\n  (h6 : x0_i < (Makoto.Seq.len x0_s)) →\n  (h7 : x0_p = (Makoto.Seq.get x0_s x0_i)) →\n  match x0_result with | some b0_h => (((((MakotoPkg.m_codec.sf_bounded_metadata x0_s x0_key x0_max) ∧ (b0_h.f_size ≤ x0_max)) ∧ (b0_h.f_layout = (MakotoPkg.m_codec.sf_declared x0_s))) ∧ (b0_h.f_size = (MakotoPkg.m_codec.sf_word x0_s (23 : Int) (8 : Int)))) ∧ (b0_h.f_checksum = (MakotoPkg.m_codec.sf_word x0_s (31 : Int) (8 : Int)))) | none => (¬(MakotoPkg.m_codec.sf_bounded_metadata x0_s x0_key x0_max))'
component_slot "$claim" "$layout_triple" '[[1],[1],[1]]' 3 control
mode="archive-replay-v54"
test_archive prior-control-exit 1
mode="archive-replay-v55"
test_archive limit-control-exit 0
for change in 's/x0_n > x0_max/x0_n ≥ x0_max/' 's/x0_bad = true/x0_bad = false/' 's/x0_n = (MakotoPkg.m_codec.sf_word x0_s (23/x0_n = (MakotoPkg.m_codec.sf_word x0_s (31/'; do
    bad=$(printf '%s' "$claim" | sed "$change")
    [ "$bad" != "$claim" ]
    component_slot "$bad" "$layout_triple" '[[1],[1],[1]]' 3 control
    test_archive changed-control-exit 1
done
component_slot "$claim" "$layout_pair" '[[1],[1]]' 3 control
test_archive missing-layout-exit 1
component_slot "$claim" "$layout_triple" '[[1],[1],[1]]' 3 case_components
test_archive wrong-control-exit 1
component_slot "$claim" "$layout_triple" '[[1],[0],[1]]' 3 control
test_archive zero-control-exit 1
echo 'Frame rejection, both cell guards and typed layout branches checked.'

serialization_check() {
    relation "$claim" "$1"
    mode="archive-replay-v55"
    test_archive prior-serialization 1
    mode="archive-replay-v56"
    test_archive serialized-value 0
    bad=$(printf '%b' "$claim" | sed "$2")
    [ "$bad" != "$(printf '%b' "$claim")" ]
    bad=$(printf '%s\n' "$bad" | awk 'NR>1 {printf "\\n"} { printf "%s", $0 }')
    relation "$bad" "$1"
    test_archive wrong-serialization 1
    relation "$claim" "$1" '[[0]]'
    test_archive zero-serialization 1
    relation "$claim" "$1" '[[1],[1]]'
    test_archive extra-serialization 1
    relation "$claim" "$3"
    test_archive changed-serialization-selector 1
}

definitions='namespace MakotoPkg

structure m_code.T_Number where
  f_value : Int
  f_next : Int
deriving DecidableEq

structure m_code.T_Twin where
  f_low : Int
  f_high : Int
  f_next : Int
deriving DecidableEq

def m_code.sf_wrote (x0_before : List Int) (x0_after : List Int) (x0_at : Int) (x0_next : Int) : Prop :=
  ((((0 : Int) ≤ x0_at) ∧ ((x0_at ≤ x0_next) ∧ (x0_next ≤ (Makoto.Seq.len x0_after)))) ∧ ((Makoto.Seq.len x0_before) = (Makoto.Seq.len x0_after))) ∧ (∀ b4_i : Int, (((0 : Int) ≤ b4_i) ∧ (b4_i < (Makoto.Seq.len x0_before))) → (((b4_i < x0_at) ∨ (b4_i ≥ x0_next)) → ((Makoto.Seq.get x0_after b4_i) = (Makoto.Seq.get x0_before b4_i))))

def m_code.sf_word_width (x0_width : Int) : Prop :=
  (((x0_width = (1 : Int)) ∨ (x0_width = (2 : Int))) ∨ (x0_width = (4 : Int))) ∨ (x0_width = (8 : Int))

def m_code.sf_capacity (x0_radix : Int) (x0_n : Int) : Int :=
  if g0 : (x0_radix > (0 : Int)) ∧ (x0_n ≥ (0 : Int)) then (if c1 : x0_n = (0 : Int) then (1 : Int) else (x0_radix * (MakotoPkg.m_code.sf_capacity x0_radix (x0_n - (1 : Int))))) else (0 : Int)
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_code.sf_le_value (x0_data : List Int) (x0_at : Int) (x0_width : Int) : Int :=
  @dite Int ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ ((((0 : Int) ≤ x0_at) ∧ ((0 : Int) ≤ x0_width)) ∧ ((x0_at + x0_width) ≤ (Makoto.Seq.len x0_data)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_width = (0 : Int) then (0 : Int) else ((Makoto.Seq.get x0_data x0_at) + ((256 : Int) * (MakotoPkg.m_code.sf_le_value x0_data (x0_at + (1 : Int)) (x0_width - (1 : Int)))))) (fun g0 => (0 : Int))
termination_by (x0_width + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_code.sf_signed_word (x0_bits : Int) (x0_width : Int) : Int :=
  if x0_bits < (if x0_width = (1 : Int) then (128 : Int) else (if x0_width = (2 : Int) then (32768 : Int) else (if x0_width = (4 : Int) then (2147483648 : Int) else (9223372036854775808 : Int)))) then x0_bits else (x0_bits - ((2 : Int) * (if x0_width = (1 : Int) then (128 : Int) else (if x0_width = (2 : Int) then (32768 : Int) else (if x0_width = (4 : Int) then (2147483648 : Int) else (9223372036854775808 : Int))))))

end MakotoPkg
'
defs=$(printf '%s' "$definitions" | tagged definitions)
claim='∀ (x0_in : List Int) (cw1_0 : List Int) (cw2_0 : List Int) (cr1 : Option Int) (cr2 : Option Int),\n  (h1 : match cr1 with | some b1_n => (((((MakotoPkg.m_code.sf_wrote x0_in cw1_0 (0 : Int) b1_n) ∧ (MakotoPkg.m_code.sf_word_width (2 : Int))) ∧ (b1_n = ((0 : Int) + (2 : Int)))) ∧ ((MakotoPkg.m_code.sf_le_value cw1_0 (0 : Int) (2 : Int)) = (65536 : Int))) ∧ ((65536 : Int) < (MakotoPkg.m_code.sf_capacity (256 : Int) (2 : Int)))) | none => ((cw1_0 = x0_in) ∧ (((¬(MakotoPkg.m_code.sf_word_width (2 : Int))) ∨ (((0 : Int) + (2 : Int)) > (Makoto.Seq.len cw1_0))) ∨ ((65536 : Int) ≥ (MakotoPkg.m_code.sf_capacity (256 : Int) (2 : Int)))))) →\n  (h2 : match cr2 with | some b1_n => ((((MakotoPkg.m_code.sf_wrote cw1_0 cw2_0 (1 : Int) b1_n) ∧ (b1_n = ((1 : Int) + (16 : Int)))) ∧ ((MakotoPkg.m_code.sf_le_value cw2_0 (1 : Int) (8 : Int)) = (0 : Int))) ∧ ((MakotoPkg.m_code.sf_le_value cw2_0 ((1 : Int) + (8 : Int)) (8 : Int)) = (0 : Int))) | none => ((cw2_0 = cw1_0) ∧ (((1 : Int) + (16 : Int)) > (Makoto.Seq.len cw2_0)))) →\n  (h3 : (Makoto.Seq.len cw2_0) = (16 : Int)) →\n  ((cr1 = (none : Option Int)) ∧ (cr2 = (none : Option Int))) ∧ (x0_in = cw2_0)'
serialization_check concrete_encodings '/(h1 :/s/65536/65535/g' grounded
claim='∀ (x0_in : List Int) (cw5_0 : List Int) (cw6_0 : List Int) (cw7_0 : List Int) (cr5 : Option Int) (cr6 : Option Int) (cr7 : Option Int),\n  (h1 : match cr5 with | some b1_n => ((((MakotoPkg.m_code.sf_wrote x0_in cw5_0 (0 : Int) b1_n) ∧ (MakotoPkg.m_code.sf_word_width (1 : Int))) ∧ (b1_n = ((0 : Int) + (1 : Int)))) ∧ ((MakotoPkg.m_code.sf_signed_word (MakotoPkg.m_code.sf_le_value cw5_0 (0 : Int) (1 : Int)) (1 : Int)) = (128 : Int))) | none => ((cw5_0 = x0_in) ∧ ((((¬(MakotoPkg.m_code.sf_word_width (1 : Int))) ∨ (((0 : Int) + (1 : Int)) > (Makoto.Seq.len cw5_0))) ∨ (((2 : Int) * (128 : Int)) < ((0 : Int) - (MakotoPkg.m_code.sf_capacity (256 : Int) (1 : Int))))) ∨ (((2 : Int) * (128 : Int)) ≥ (MakotoPkg.m_code.sf_capacity (256 : Int) (1 : Int)))))) →\n  (h2 : match cr6 with | some b1_n => ((((MakotoPkg.m_code.sf_wrote cw5_0 cw6_0 (1 : Int) b1_n) ∧ (MakotoPkg.m_code.sf_word_width (2 : Int))) ∧ (b1_n = ((1 : Int) + (2 : Int)))) ∧ ((MakotoPkg.m_code.sf_signed_word (MakotoPkg.m_code.sf_le_value cw6_0 (1 : Int) (2 : Int)) (2 : Int)) = (-32769 : Int))) | none => ((cw6_0 = cw5_0) ∧ ((((¬(MakotoPkg.m_code.sf_word_width (2 : Int))) ∨ (((1 : Int) + (2 : Int)) > (Makoto.Seq.len cw6_0))) ∨ (((2 : Int) * (-32769 : Int)) < ((0 : Int) - (MakotoPkg.m_code.sf_capacity (256 : Int) (2 : Int))))) ∨ (((2 : Int) * (-32769 : Int)) ≥ (MakotoPkg.m_code.sf_capacity (256 : Int) (2 : Int)))))) →\n  (h3 : match cr7 with | some b1_n => ((((((MakotoPkg.m_code.sf_wrote cw6_0 cw7_0 (0 : Int) b1_n) ∧ (MakotoPkg.m_code.sf_word_width (2 : Int))) ∧ ((2 : Int) > (1 : Int))) ∧ (b1_n = ((0 : Int) + (2 : Int)))) ∧ ((0 : Int) > (0 : Int))) ∧ ((MakotoPkg.m_code.sf_le_value cw7_0 (0 : Int) (2 : Int)) = (0 : Int))) | none => ((cw7_0 = cw6_0) ∧ (((((¬(MakotoPkg.m_code.sf_word_width (2 : Int))) ∨ ((2 : Int) = (1 : Int))) ∨ ((0 : Int) = (0 : Int))) ∨ ((0 : Int) ≥ (MakotoPkg.m_code.sf_capacity (256 : Int) (2 : Int)))) ∨ (((0 : Int) + (2 : Int)) > (Makoto.Seq.len cw7_0))))) →\n  (h4 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len cw5_0)) → (((0 : Int) ≤ (Makoto.Seq.get cw5_0 w0)) ∧ ((Makoto.Seq.get cw5_0 w0) ≤ (255 : Int))))) →\n  (h5 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len cw6_0)) → (((0 : Int) ≤ (Makoto.Seq.get cw6_0 w0)) ∧ ((Makoto.Seq.get cw6_0 w0) ≤ (255 : Int))))) →\n  (((cr5 = (none : Option Int)) ∧ (cr6 = (none : Option Int))) ∧ (cr7 = (none : Option Int))) ∧ (cw7_0 = x0_in)'
serialization_check concrete_encodings '/(h2 :/s/-32769/-32768/g' grounded
claim='∀ (x0_in : List Int) (cw8_0 : List Int) (x0_saved : List Int) (x0_read : List Int) (cw10_0 : List Int) (cr8 : Option Int) (cr9 : Option MakotoPkg.m_code.T_Number) (cr10 : Option Int) (cr11 : Option MakotoPkg.m_code.T_Number),\n  (h1 : match cr8 with | some b1_n => ((((MakotoPkg.m_code.sf_wrote x0_in cw8_0 (1 : Int) b1_n) ∧ (MakotoPkg.m_code.sf_word_width (8 : Int))) ∧ (b1_n = ((1 : Int) + (8 : Int)))) ∧ ((MakotoPkg.m_code.sf_signed_word (MakotoPkg.m_code.sf_le_value cw8_0 (1 : Int) (8 : Int)) (8 : Int)) = (-9223372036854775808 : Int))) | none => ((cw8_0 = x0_in) ∧ ((((¬(MakotoPkg.m_code.sf_word_width (8 : Int))) ∨ (((1 : Int) + (8 : Int)) > (Makoto.Seq.len cw8_0))) ∨ (((2 : Int) * (-9223372036854775808 : Int)) < ((0 : Int) - (MakotoPkg.m_code.sf_capacity (256 : Int) (8 : Int))))) ∨ (((2 : Int) * (-9223372036854775808 : Int)) ≥ (MakotoPkg.m_code.sf_capacity (256 : Int) (8 : Int)))))) →\n  (h2 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len cw8_0)) → (((0 : Int) ≤ (Makoto.Seq.get cw8_0 w0)) ∧ ((Makoto.Seq.get cw8_0 w0) ≤ (255 : Int))))) →\n  (h3 : (Makoto.Seq.len cw8_0) = (9 : Int)) →\n  (h4 : x0_saved = cw8_0) →\n  (h5 : x0_read = x0_saved) →\n  (h6 : match cr9 with | some b2_v => ((((((((1 : Int) ≤ b2_v.f_next) ∧ ((b2_v.f_next ≤ (3 : Int)) ∧ ((3 : Int) ≤ (Makoto.Seq.len x0_read)))) ∧ (MakotoPkg.m_code.sf_word_width (2 : Int))) ∧ ((2 : Int) > (1 : Int))) ∧ (b2_v.f_next = ((1 : Int) + (2 : Int)))) ∧ (b2_v.f_value > (0 : Int))) ∧ (b2_v.f_value = (MakotoPkg.m_code.sf_le_value x0_read (1 : Int) (2 : Int)))) | none => (((((¬(MakotoPkg.m_code.sf_word_width (2 : Int))) ∨ ((2 : Int) = (1 : Int))) ∨ ((3 : Int) > (Makoto.Seq.len x0_read))) ∨ (((1 : Int) + (2 : Int)) > (3 : Int))) ∨ ((MakotoPkg.m_code.sf_le_value x0_read (1 : Int) (2 : Int)) = (0 : Int)))) →\n  (h7 : match cr10 with | some b1_n => ((((((MakotoPkg.m_code.sf_wrote x0_read cw10_0 (1 : Int) b1_n) ∧ (MakotoPkg.m_code.sf_word_width (2 : Int))) ∧ ((2 : Int) > (1 : Int))) ∧ (b1_n = ((1 : Int) + (2 : Int)))) ∧ ((9 : Int) > (0 : Int))) ∧ ((MakotoPkg.m_code.sf_le_value cw10_0 (1 : Int) (2 : Int)) = (9 : Int))) | none => ((cw10_0 = x0_read) ∧ (((((¬(MakotoPkg.m_code.sf_word_width (2 : Int))) ∨ ((2 : Int) = (1 : Int))) ∨ ((9 : Int) = (0 : Int))) ∨ ((9 : Int) ≥ (MakotoPkg.m_code.sf_capacity (256 : Int) (2 : Int)))) ∨ (((1 : Int) + (2 : Int)) > (Makoto.Seq.len cw10_0))))) →\n  (h8 : (Makoto.Seq.len cw10_0) = (9 : Int)) →\n  (h9 : match cr11 with | some b2_v => ((((((((1 : Int) ≤ b2_v.f_next) ∧ ((b2_v.f_next ≤ (3 : Int)) ∧ ((3 : Int) ≤ (Makoto.Seq.len cw10_0)))) ∧ (MakotoPkg.m_code.sf_word_width (2 : Int))) ∧ ((2 : Int) > (1 : Int))) ∧ (b2_v.f_next = ((1 : Int) + (2 : Int)))) ∧ (b2_v.f_value > (0 : Int))) ∧ (b2_v.f_value = (MakotoPkg.m_code.sf_le_value cw10_0 (1 : Int) (2 : Int)))) | none => (((((¬(MakotoPkg.m_code.sf_word_width (2 : Int))) ∨ ((2 : Int) = (1 : Int))) ∨ ((3 : Int) > (Makoto.Seq.len cw10_0))) ∨ (((1 : Int) + (2 : Int)) > (3 : Int))) ∨ ((MakotoPkg.m_code.sf_le_value cw10_0 (1 : Int) (2 : Int)) = (0 : Int)))) →\n  ((cr9 = (none : Option MakotoPkg.m_code.T_Number)) ∧ (cr10 = (some (3 : Int)))) ∧ (cr11 = (some ({ f_value := (9 : Int), f_next := (3 : Int) } : MakotoPkg.m_code.T_Number)))'
relation "$claim" concrete_encodings '[[1]]'
test_archive shortened-record-retry 1

definitions='namespace MakotoPkg

def m_part.sf_step (x0_initial : Int) (x0_count : Int) : Int :=
  if g0 : (((0 : Int) ≤ x0_initial) ∧ (x0_initial ≤ (65535 : Int))) ∧ ((0 : Int) ≤ x0_count) then (if c1 : x0_count = (0 : Int) then x0_initial else (let b0_previous : Int := MakotoPkg.m_part.sf_step x0_initial (x0_count - (1 : Int)); let b1_shifted : Int := (b0_previous * (2 : Int)) % (65536 : Int); if c2 : (Makoto.band (16 : Nat) false b0_previous (32768 : Int)) ≠ (0 : Int) then (Makoto.bxor (16 : Nat) false b1_shifted (4129 : Int)) else b1_shifted)) else (0 : Int)
termination_by (x0_count + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_part.sf_observe (x0_data : List Int) : Int :=
  Makoto.Seq.len x0_data

def m_part.sf_other (x0_data : List Int) : Int :=
  (0 : Int)

end MakotoPkg
'
defs=$(printf '%s' "$definitions" | tagged definitions)
claim='∀ (x0_data : List Int),\n  (h1 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) →\n  ((0 : Int) ≤ (if (Makoto.Seq.len x0_data) = (0 : Int) then (65535 : Int) else (MakotoPkg.m_part.sf_step (Makoto.bxor (16 : Nat) false (MakotoPkg.m_part.sf_observe (Makoto.Seq.subrange x0_data (0 : Int) ((Makoto.Seq.len x0_data) - (1 : Int)))) ((Makoto.Seq.get x0_data ((Makoto.Seq.len x0_data) - (1 : Int))) * (256 : Int))) (8 : Int)))) ∧ ((if (Makoto.Seq.len x0_data) = (0 : Int) then (65535 : Int) else (MakotoPkg.m_part.sf_step (Makoto.bxor (16 : Nat) false (MakotoPkg.m_part.sf_observe (Makoto.Seq.subrange x0_data (0 : Int) ((Makoto.Seq.len x0_data) - (1 : Int)))) ((Makoto.Seq.get x0_data ((Makoto.Seq.len x0_data) - (1 : Int))) * (256 : Int))) (8 : Int))) ≤ (65535 : Int))'
serialization_check function_bounds 's/then (65535/then (65536/g' recursive

definitions='namespace MakotoPkg

def m_part.sf_step (x0_initial : Int) (x0_count : Int) : Int :=
  if g0 : (((0 : Int) ≤ x0_initial) ∧ (x0_initial ≤ (65535 : Int))) ∧ ((0 : Int) ≤ x0_count) then (if c1 : x0_count = (0 : Int) then x0_initial else (let b0_previous : Int := MakotoPkg.m_part.sf_step x0_initial (x0_count - (1 : Int)); let b1_shifted : Int := (b0_previous * (2 : Int)) % (65536 : Int); if c2 : (Makoto.band (16 : Nat) false b0_previous (32768 : Int)) ≠ (0 : Int) then (Makoto.bxor (16 : Nat) false b1_shifted (4129 : Int)) else b1_shifted)) else (0 : Int)
termination_by (x0_count + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_part.sf_value (x0_data : List Int) : Int :=
  @dite Int (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) (Classical.propDecidable _) (fun g0 => if c1 : (Makoto.Seq.len x0_data) = (0 : Int) then (65535 : Int) else (let b0_last : Int := (Makoto.Seq.len x0_data) - (1 : Int); MakotoPkg.m_part.sf_step (Makoto.bxor (16 : Nat) false (MakotoPkg.m_part.sf_value (Makoto.Seq.subrange x0_data (0 : Int) b0_last)) ((Makoto.Seq.get x0_data b0_last) * (256 : Int))) (8 : Int))) (fun g0 => (0 : Int))
termination_by ((Makoto.Seq.len x0_data) + (1 : Int)).toNat
decreasing_by makoto_decreasing

end MakotoPkg
'
defs=$(printf '%s' "$definitions" | tagged definitions)
claim='∀ (x0_data : List Int) (x0_end : Int) (x0_i : Int) (x0_steps : Int) (x0_next : Int) (x0_before : Int) (x0_after : Int) (x0_acc : Int) (x0_mask : Int) (x0_test : Bool) (x0_shift : Int) (x0_t : Int) (x0_u : Int) (x0_v : Int) (x0_byte : Int),\n  (h1 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) →\n  (h2 : x0_end = (0 : Int)) →\n  (h3 : x0_after = (65535 : Int)) →\n  x0_after = (MakotoPkg.m_part.sf_value (Makoto.Seq.subrange x0_data (0 : Int) x0_end))'
serialization_check recursive '/(h3 :/s/65535/65534/' function_bounds
claim='∀ (x0_data : List Int) (x0_end : Int) (x0_i : Int) (x0_steps : Int) (x0_next : Int) (x0_before : Int) (x0_after : Int) (x0_acc : Int) (x0_mask : Int) (x0_test : Bool) (x0_shift : Int) (x0_t : Int) (x0_u : Int) (x0_v : Int) (x0_byte : Int),\n  (h1 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) →\n  (h2 : ((0 : Int) ≤ x0_i) ∧ (x0_i < (Makoto.Seq.len x0_data))) →\n  (h3 : x0_after = (MakotoPkg.m_part.sf_step (Makoto.bxor (16 : Nat) false (MakotoPkg.m_part.sf_value (Makoto.Seq.subrange x0_data (0 : Int) x0_i)) ((Makoto.Seq.get x0_data x0_i) * (256 : Int))) x0_steps)) →\n  (h4 : x0_steps = (8 : Int)) →\n  (h5 : x0_end = (x0_i + (1 : Int))) →\n  x0_after = (MakotoPkg.m_part.sf_value (Makoto.Seq.subrange x0_data (0 : Int) x0_end))'
serialization_check recursive '/(h4 :/s/(8 : Int)/(7 : Int)/' function_bounds
claim='∀ (x0_data : List Int) (x0_end : Int) (x0_i : Int) (x0_steps : Int) (x0_next : Int) (x0_before : Int) (x0_after : Int) (x0_acc : Int) (x0_mask : Int) (x0_test : Bool) (x0_shift : Int) (x0_t : Int) (x0_u : Int) (x0_v : Int) (x0_byte : Int),\n  (h1 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) →\n  (h2 : ((0 : Int) ≤ x0_i) ∧ (x0_i < (Makoto.Seq.len x0_data))) →\n  (h3 : x0_before = (MakotoPkg.m_part.sf_value (Makoto.Seq.subrange x0_data (0 : Int) x0_i))) →\n  (h4 : ((0 : Int) ≤ x0_before) ∧ (x0_before ≤ (65535 : Int))) →\n  (h5 : x0_steps = (0 : Int)) →\n  (h6 : x0_byte = (Makoto.Seq.get x0_data x0_i)) →\n  (h7 : x0_t = (x0_byte * (256 : Int))) →\n  (h8 : x0_after = (Makoto.bxor (16 : Nat) false x0_before x0_t)) →\n  x0_after = (MakotoPkg.m_part.sf_step (Makoto.bxor (16 : Nat) false (MakotoPkg.m_part.sf_value (Makoto.Seq.subrange x0_data (0 : Int) x0_i)) ((Makoto.Seq.get x0_data x0_i) * (256 : Int))) x0_steps)'
serialization_check function_bounds '/(h7 :/s/256/255/' recursive
claim='∀ (x0_data : List Int) (x0_end : Int) (x0_i : Int) (x0_steps : Int) (x0_next : Int) (x0_before : Int) (x0_after : Int) (x0_acc : Int) (x0_mask : Int) (x0_test : Bool) (x0_shift : Int) (x0_t : Int) (x0_u : Int) (x0_v : Int) (x0_byte : Int),\n  (h1 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) →\n  (h2 : ((0 : Int) ≤ x0_i) ∧ (x0_i < (Makoto.Seq.len x0_data))) →\n  (h3 : x0_before = (MakotoPkg.m_part.sf_value (Makoto.Seq.subrange x0_data (0 : Int) x0_i))) →\n  (h4 : ((0 : Int) ≤ x0_before) ∧ (x0_before ≤ (65535 : Int))) →\n  (h5 : x0_acc = (MakotoPkg.m_part.sf_step (Makoto.bxor (16 : Nat) false (MakotoPkg.m_part.sf_value (Makoto.Seq.subrange x0_data (0 : Int) x0_i)) ((Makoto.Seq.get x0_data x0_i) * (256 : Int))) x0_steps)) →\n  (h6 : (0 : Int) ≤ x0_steps) →\n  (h7 : x0_next = (x0_steps + (1 : Int))) →\n  (h8 : x0_mask = (Makoto.band (16 : Nat) false x0_acc (32768 : Int))) →\n  (h9 : x0_test = (decide (x0_mask ≠ (0 : Int)))) →\n  (h10 : x0_shift = ((x0_acc * (2 : Int)) % (65536 : Int))) →\n  (h11 : (x0_test = true) → (x0_t = x0_shift)) →\n  (h12 : (x0_test = true) → (x0_u = (Makoto.bxor (16 : Nat) false x0_t (4129 : Int)))) →\n  (h13 : (x0_test = true) → (x0_v = x0_u)) →\n  (h14 : (x0_test = true) → (x0_after = x0_v)) →\n  (h15 : (x0_test = false) → (x0_after = x0_shift)) →\n  x0_after = (MakotoPkg.m_part.sf_step (Makoto.bxor (16 : Nat) false (MakotoPkg.m_part.sf_value (Makoto.Seq.subrange x0_data (0 : Int) x0_i)) ((Makoto.Seq.get x0_data x0_i) * (256 : Int))) x0_next)'
serialization_check function_bounds '/(h5 :/s/x0_i/x0_end/g' recursive

definitions='namespace MakotoPkg

structure m_word.T_Region where
  f_start : Int
  f_end : Int
deriving DecidableEq

def m_word.sf_scan (x0_d : List Int) (x0_i : Int) (x0_j : Int) (x0_k : Int) : Prop :=
  False

def m_word.sf_second_ok (x0_a : Int) (x0_b : Int) : Prop :=
  False

def m_word.sf_trailing (x0_lead : Int) : Int :=
  if x0_lead < (224 : Int) then (1 : Int) else (if x0_lead < (240 : Int) then (2 : Int) else (3 : Int))

def m_word.sf_walk (x0_data : List Int) (x0_at : Int) (x0_end : Int) : Prop :=
  @dite Prop ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ (((0 : Int) ≤ x0_at) ∧ ((x0_at ≤ x0_end) ∧ (x0_end ≤ (Makoto.Seq.len x0_data))))) (Classical.propDecidable _) (fun g0 => if c1 : x0_at = x0_end then True else (let b4_lead : Int := Makoto.Seq.get x0_data x0_at; if c2 : b4_lead < (128 : Int) then (MakotoPkg.m_word.sf_walk x0_data (x0_at + (1 : Int)) x0_end) else (if c3 : (x0_end - x0_at) ≥ (16 : Int) then (MakotoPkg.m_word.sf_scan x0_data x0_at x0_end (0 : Int)) else (@dite Prop (if c5 : b4_lead < (194 : Int) then True else (b4_lead > (244 : Int))) (Classical.propDecidable _) (fun c4 => False) (fun c4 => if c6 : (MakotoPkg.m_word.sf_trailing (Makoto.Seq.get x0_data x0_at)) ≤ (0 : Int) then False else (let b5_stop : Int := (x0_at + (1 : Int)) + (MakotoPkg.m_word.sf_trailing b4_lead); @dite Prop (@dite Prop (if c9 : b5_stop ≤ x0_end then (MakotoPkg.m_word.sf_second_ok b4_lead (Makoto.Seq.get x0_data (x0_at + (1 : Int)))) else False) (Classical.propDecidable _) (fun c8 => let m0 : Int := x0_at + (1 : Int); let m1 : Int := b5_stop; ∀ b6_i : Int, if c10 : (m0 ≤ b6_i) ∧ (b6_i < m1) then (let b7_chain : Int := (128 : Int); let b8_chain : Int := Makoto.Seq.get x0_data b6_i; let b9_chain : Int := (191 : Int); if c11 : b7_chain ≤ b8_chain then (b8_chain ≤ b9_chain) else False) else True) (fun c8 => False)) (Classical.propDecidable _) (fun c7 => MakotoPkg.m_word.sf_walk x0_data b5_stop x0_end) (fun c7 => False))))))) (fun g0 => False)
termination_by ((x0_end - x0_at) + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_word.sf_accepts (x0_data : List Int) (x0_at : Int) (x0_end : Int) : Prop :=
  (((0 : Int) ≤ x0_at) ∧ ((x0_at ≤ x0_end) ∧ (x0_end ≤ (Makoto.Seq.len x0_data)))) ∧ (MakotoPkg.m_word.sf_walk x0_data x0_at x0_end)

def m_word.sf_bits (x0_initial : Int) (x0_count : Int) : Int :=
  if g0 : (((0 : Int) ≤ x0_initial) ∧ (x0_initial ≤ (65535 : Int))) ∧ ((0 : Int) ≤ x0_count) then (if c1 : x0_count = (0 : Int) then x0_initial else (let b0_previous : Int := MakotoPkg.m_word.sf_bits x0_initial (x0_count - (1 : Int)); let b1_shifted : Int := (b0_previous * (2 : Int)) % (65536 : Int); if c2 : (Makoto.band (16 : Nat) false b0_previous (32768 : Int)) ≠ (0 : Int) then (Makoto.bxor (16 : Nat) false b1_shifted (4129 : Int)) else b1_shifted)) else (0 : Int)
termination_by (x0_count + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_word.sf_crc (x0_data : List Int) : Int :=
  @dite Int (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) (Classical.propDecidable _) (fun g0 => if c1 : (Makoto.Seq.len x0_data) = (0 : Int) then (65535 : Int) else (let b0_last : Int := (Makoto.Seq.len x0_data) - (1 : Int); MakotoPkg.m_word.sf_bits (Makoto.bxor (16 : Nat) false (MakotoPkg.m_word.sf_crc (Makoto.Seq.subrange x0_data (0 : Int) b0_last)) ((Makoto.Seq.get x0_data b0_last) * (256 : Int))) (8 : Int))) (fun g0 => (0 : Int))
termination_by ((Makoto.Seq.len x0_data) + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_word.sf_hex_digit (x0_value : Int) (x0_index : Int) : Int :=
  if (Makoto.band (16 : Nat) false (x0_value / (Makoto.pow2 (((3 : Int) - x0_index) * (4 : Int)))) (15 : Int)) < (10 : Int) then ((48 : Int) + (Makoto.band (16 : Nat) false (x0_value / (Makoto.pow2 (((3 : Int) - x0_index) * (4 : Int)))) (15 : Int))) else ((55 : Int) + (Makoto.band (16 : Nat) false (x0_value / (Makoto.pow2 (((3 : Int) - x0_index) * (4 : Int)))) (15 : Int)))

def m_word.sf_valid (x0_tag : List Int) (x0_candidate : List Int) : Prop :=
  (((((((Makoto.Seq.len x0_tag) + (1 : Int)) < ((Makoto.Seq.len x0_candidate) - (5 : Int))) ∧ ((Makoto.Seq.get x0_candidate (Makoto.Seq.len x0_tag)) = (58 : Int))) ∧ ((Makoto.Seq.get x0_candidate ((Makoto.Seq.len x0_candidate) - (5 : Int))) = (35 : Int))) ∧ ((Makoto.Seq.subrange x0_candidate (0 : Int) (Makoto.Seq.len x0_tag)) = x0_tag)) ∧ (MakotoPkg.m_word.sf_accepts x0_candidate (0 : Int) ((Makoto.Seq.len x0_candidate) - (5 : Int)))) ∧ (∀ b1_i : Int, (((0 : Int) ≤ b1_i) ∧ (b1_i < (4 : Int))) → ((Makoto.Seq.get x0_candidate ((((Makoto.Seq.len x0_candidate) - (5 : Int)) + (1 : Int)) + b1_i)) = (MakotoPkg.m_word.sf_hex_digit (MakotoPkg.m_word.sf_crc (Makoto.Seq.subrange x0_candidate (0 : Int) ((Makoto.Seq.len x0_candidate) - (5 : Int)))) b1_i)))

def m_word.sf_can_format (x0_cap : Int) (x0_tag : List Int) (x0_body : List Int) : Prop :=
  (((((Makoto.Seq.len x0_tag) + (Makoto.Seq.len x0_body)) + (6 : Int)) ≤ x0_cap) ∧ (MakotoPkg.m_word.sf_accepts x0_tag (0 : Int) (Makoto.Seq.len x0_tag))) ∧ (MakotoPkg.m_word.sf_accepts x0_body (0 : Int) (Makoto.Seq.len x0_body))

end MakotoPkg
'
defs=$(printf '%s' "$definitions" | tagged definitions)
claim='∀ (x0_tag : List Int) (x0_body : List Int) (x0_old : List Int) (x0_new : List Int) (x0_copy : List Int) (x0_out : Option Int) (x0_saved : Option Int),\n  (h1 : x0_tag = ([(90 : Int)] : List Int)) →\n  (h2 : x0_body = ([(55 : Int)] : List Int)) →\n  (h3 : x0_old = (List.replicate (9 : Nat) (99 : Int))) →\n  (h4 : (Makoto.Seq.len x0_new) = (Makoto.Seq.len x0_old)) →\n  (h5 : match x0_out with | some b0_n => (((((((((MakotoPkg.m_word.sf_can_format (Makoto.Seq.len x0_new) x0_tag x0_body) ∧ (b0_n = (((Makoto.Seq.len x0_tag) + (Makoto.Seq.len x0_body)) + (6 : Int)))) ∧ (b0_n ≤ (Makoto.Seq.len x0_new))) ∧ ((Makoto.Seq.subrange x0_new (0 : Int) (Makoto.Seq.len x0_tag)) = x0_tag)) ∧ ((Makoto.Seq.get x0_new (Makoto.Seq.len x0_tag)) = (58 : Int))) ∧ ((Makoto.Seq.subrange x0_new ((Makoto.Seq.len x0_tag) + (1 : Int)) (b0_n - (5 : Int))) = x0_body)) ∧ ((Makoto.Seq.get x0_new (b0_n - (5 : Int))) = (35 : Int))) ∧ (∀ b1_i : Int, (((0 : Int) ≤ b1_i) ∧ (b1_i < (4 : Int))) → ((Makoto.Seq.get x0_new ((b0_n - (4 : Int)) + b1_i)) = (MakotoPkg.m_word.sf_hex_digit (MakotoPkg.m_word.sf_crc (Makoto.Seq.subrange x0_new (0 : Int) (b0_n - (5 : Int)))) b1_i)))) ∧ ((Makoto.Seq.subrange x0_new b0_n (Makoto.Seq.len x0_new)) = (Makoto.Seq.subrange x0_old b0_n (Makoto.Seq.len x0_new)))) | none => ((x0_new = x0_old) ∧ (¬(MakotoPkg.m_word.sf_can_format (Makoto.Seq.len x0_new) x0_tag x0_body)))) →\n  (h6 : x0_saved = x0_out) →\n  (h7 : x0_copy = x0_new) →\n  (x0_saved = (some (8 : Int))) ∧ (x0_copy = ([(90 : Int), (58 : Int), (55 : Int), (35 : Int), (70 : Int), (57 : Int), (55 : Int), (57 : Int), (99 : Int)] : List Int))'
serialization_check concrete_encodings '/∧ (x0_copy /s/70 :/71 :/' grounded
claim='∀ (x0_tag : List Int) (x0_body : List Int) (x0_old : List Int) (x0_new : List Int) (x0_copy : List Int) (x0_out : Option Int) (x0_saved : Option Int),\n  (h1 : x0_tag = ([(90 : Int)] : List Int)) →\n  (h2 : x0_body = ([(55 : Int)] : List Int)) →\n  (h3 : x0_old = (List.replicate (7 : Nat) (99 : Int))) →\n  (h4 : (Makoto.Seq.len x0_new) = (Makoto.Seq.len x0_old)) →\n  (h5 : match x0_out with | some b0_n => (((((((((MakotoPkg.m_word.sf_can_format (Makoto.Seq.len x0_new) x0_tag x0_body) ∧ (b0_n = (((Makoto.Seq.len x0_tag) + (Makoto.Seq.len x0_body)) + (6 : Int)))) ∧ (b0_n ≤ (Makoto.Seq.len x0_new))) ∧ ((Makoto.Seq.subrange x0_new (0 : Int) (Makoto.Seq.len x0_tag)) = x0_tag)) ∧ ((Makoto.Seq.get x0_new (Makoto.Seq.len x0_tag)) = (58 : Int))) ∧ ((Makoto.Seq.subrange x0_new ((Makoto.Seq.len x0_tag) + (1 : Int)) (b0_n - (5 : Int))) = x0_body)) ∧ ((Makoto.Seq.get x0_new (b0_n - (5 : Int))) = (35 : Int))) ∧ (∀ b1_i : Int, (((0 : Int) ≤ b1_i) ∧ (b1_i < (4 : Int))) → ((Makoto.Seq.get x0_new ((b0_n - (4 : Int)) + b1_i)) = (MakotoPkg.m_word.sf_hex_digit (MakotoPkg.m_word.sf_crc (Makoto.Seq.subrange x0_new (0 : Int) (b0_n - (5 : Int)))) b1_i)))) ∧ ((Makoto.Seq.subrange x0_new b0_n (Makoto.Seq.len x0_new)) = (Makoto.Seq.subrange x0_old b0_n (Makoto.Seq.len x0_new)))) | none => ((x0_new = x0_old) ∧ (¬(MakotoPkg.m_word.sf_can_format (Makoto.Seq.len x0_new) x0_tag x0_body)))) →\n  (h6 : x0_saved = x0_out) →\n  (h7 : x0_copy = x0_new) →\n  (x0_saved = (none : Option Int)) ∧ (x0_copy = (List.replicate (7 : Nat) (99 : Int)))'
serialization_check concrete_encodings '/(h3 /s/(7 :/(9 :/' grounded
claim='∀ (x0_tag : List Int) (x0_body : List Int) (x0_old : List Int) (x0_new : List Int) (x0_copy : List Int) (x0_out : Option Int) (x0_saved : Option Int),\n  (h1 : x0_tag = ([(90 : Int)] : List Int)) →\n  (h2 : x0_body = ([(255 : Int)] : List Int)) →\n  (h3 : x0_old = (List.replicate (9 : Nat) (99 : Int))) →\n  (h4 : (Makoto.Seq.len x0_new) = (Makoto.Seq.len x0_old)) →\n  (h5 : match x0_out with | some b0_n => (((((((((MakotoPkg.m_word.sf_can_format (Makoto.Seq.len x0_new) x0_tag x0_body) ∧ (b0_n = (((Makoto.Seq.len x0_tag) + (Makoto.Seq.len x0_body)) + (6 : Int)))) ∧ (b0_n ≤ (Makoto.Seq.len x0_new))) ∧ ((Makoto.Seq.subrange x0_new (0 : Int) (Makoto.Seq.len x0_tag)) = x0_tag)) ∧ ((Makoto.Seq.get x0_new (Makoto.Seq.len x0_tag)) = (58 : Int))) ∧ ((Makoto.Seq.subrange x0_new ((Makoto.Seq.len x0_tag) + (1 : Int)) (b0_n - (5 : Int))) = x0_body)) ∧ ((Makoto.Seq.get x0_new (b0_n - (5 : Int))) = (35 : Int))) ∧ (∀ b1_i : Int, (((0 : Int) ≤ b1_i) ∧ (b1_i < (4 : Int))) → ((Makoto.Seq.get x0_new ((b0_n - (4 : Int)) + b1_i)) = (MakotoPkg.m_word.sf_hex_digit (MakotoPkg.m_word.sf_crc (Makoto.Seq.subrange x0_new (0 : Int) (b0_n - (5 : Int)))) b1_i)))) ∧ ((Makoto.Seq.subrange x0_new b0_n (Makoto.Seq.len x0_new)) = (Makoto.Seq.subrange x0_old b0_n (Makoto.Seq.len x0_new)))) | none => ((x0_new = x0_old) ∧ (¬(MakotoPkg.m_word.sf_can_format (Makoto.Seq.len x0_new) x0_tag x0_body)))) →\n  (h6 : x0_saved = x0_out) →\n  (h7 : x0_copy = x0_new) →\n  (x0_saved = (none : Option Int)) ∧ (x0_copy = (List.replicate (9 : Nat) (99 : Int)))'
serialization_check concrete_encodings '/(h2 /s/255 :/32 :/' grounded

definitions='namespace MakotoPkg

inductive m_coder.T_Layout where
  | v_Fixed | v_Compact | v_Dense
deriving DecidableEq

def m_coder.sf_groups (x0_value : Int) : Int :=
  if g0 : x0_value ≥ (0 : Int) then (if c1 : x0_value < (128 : Int) then (1 : Int) else ((1 : Int) + (MakotoPkg.m_coder.sf_groups (x0_value / (128 : Int))))) else (0 : Int)
termination_by (x0_value + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_coder.sf_var_bytes (x0_data : List Int) (x0_at : Int) (x0_value : Int) : Prop :=
  @dite Prop ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ (x0_value ≥ (0 : Int))) (Classical.propDecidable _) (fun g0 => @dite Prop (let b0_chain : Int := (0 : Int); let b1_chain : Int := x0_at; let b2_chain : Int := Makoto.Seq.len x0_data; if c2 : b0_chain ≤ b1_chain then (b1_chain < b2_chain) else False) (Classical.propDecidable _) (fun c1 => if c3 : x0_value < (128 : Int) then ((Makoto.Seq.get x0_data x0_at) = x0_value) else (if c4 : (Makoto.Seq.get x0_data x0_at) = ((128 : Int) + (x0_value % (128 : Int))) then (MakotoPkg.m_coder.sf_var_bytes x0_data (x0_at + (1 : Int)) (x0_value / (128 : Int))) else False)) (fun c1 => False)) (fun g0 => False)
termination_by (x0_value + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_coder.sf_le_value (x0_data : List Int) (x0_at : Int) (x0_width : Int) : Int :=
  @dite Int ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ ((((0 : Int) ≤ x0_at) ∧ ((0 : Int) ≤ x0_width)) ∧ ((x0_at + x0_width) ≤ (Makoto.Seq.len x0_data)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_width = (0 : Int) then (0 : Int) else ((Makoto.Seq.get x0_data x0_at) + ((256 : Int) * (MakotoPkg.m_coder.sf_le_value x0_data (x0_at + (1 : Int)) (x0_width - (1 : Int)))))) (fun g0 => (0 : Int))
termination_by (x0_width + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_coder.sf_prefix (x0_data : List Int) (x0_at : Int) (x0_next : Int) (x0_compact : Bool) (x0_value : Int) : Prop :=
  ((((0 : Int) ≤ x0_at) ∧ ((x0_at < x0_next) ∧ (x0_next ≤ (Makoto.Seq.len x0_data)))) ∧ (x0_value ≥ (0 : Int))) ∧ (((x0_compact = true) → ((x0_next = (x0_at + (MakotoPkg.m_coder.sf_groups x0_value))) ∧ (MakotoPkg.m_coder.sf_var_bytes x0_data x0_at x0_value))) ∧ ((¬(x0_compact = true)) → ((x0_next = (x0_at + (8 : Int))) ∧ ((MakotoPkg.m_coder.sf_le_value x0_data x0_at (8 : Int)) = x0_value))))

def m_coder.sf_wrote (x0_before : List Int) (x0_after : List Int) (x0_at : Int) (x0_next : Int) : Prop :=
  ((((0 : Int) ≤ x0_at) ∧ ((x0_at ≤ x0_next) ∧ (x0_next ≤ (Makoto.Seq.len x0_after)))) ∧ ((Makoto.Seq.len x0_before) = (Makoto.Seq.len x0_after))) ∧ (∀ b4_i : Int, (((0 : Int) ≤ b4_i) ∧ (b4_i < (Makoto.Seq.len x0_before))) → (((b4_i < x0_at) ∨ (b4_i ≥ x0_next)) → ((Makoto.Seq.get x0_after b4_i) = (Makoto.Seq.get x0_before b4_i))))

end MakotoPkg
'
defs=$(printf '%s' "$definitions" | tagged definitions)
claim='∀ (x0_before : List Int) (x0_after : List Int) (x0_layout : MakotoPkg.m_coder.T_Layout) (x0_written : Option Int),\n  (h1 : (Makoto.Seq.len x0_after) = (9 : Int)) →\n  (h2 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_after)) → (((0 : Int) ≤ (Makoto.Seq.get x0_after w0)) ∧ ((Makoto.Seq.get x0_after w0) ≤ (255 : Int))))) →\n  (h3 : x0_layout = MakotoPkg.m_coder.T_Layout.v_Compact) →\n  (h4 : match x0_written with | some b0_k => ((MakotoPkg.m_coder.sf_wrote x0_before x0_after (1 : Int) b0_k) ∧ (MakotoPkg.m_coder.sf_prefix x0_after (1 : Int) b0_k (Makoto.toBool (x0_layout = MakotoPkg.m_coder.T_Layout.v_Dense)) (300 : Int))) | none => ((x0_after = x0_before) ∧ (((1 : Int) + (if x0_layout = MakotoPkg.m_coder.T_Layout.v_Dense then (MakotoPkg.m_coder.sf_groups (300 : Int)) else (8 : Int))) > (Makoto.Seq.len x0_after)))) →\n  (((Makoto.Seq.get x0_after (1 : Int)) = (44 : Int)) ∧ ((Makoto.Seq.get x0_after (2 : Int)) = (1 : Int))) ∧ ((Makoto.Seq.get x0_after (8 : Int)) = (0 : Int))'
serialization_check grounded 's/(44 :/(45 :/' concrete_encodings
claim='∀ (x0_before : List Int) (x0_after : List Int) (x0_layout : MakotoPkg.m_coder.T_Layout) (x0_written : Option Int),\n  (h1 : (Makoto.Seq.len x0_after) = (9 : Int)) →\n  (h2 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_after)) → (((0 : Int) ≤ (Makoto.Seq.get x0_after w0)) ∧ ((Makoto.Seq.get x0_after w0) ≤ (255 : Int))))) →\n  (h3 : x0_layout = MakotoPkg.m_coder.T_Layout.v_Dense) →\n  (h4 : match x0_written with | some b0_k => ((MakotoPkg.m_coder.sf_wrote x0_before x0_after (1 : Int) b0_k) ∧ (MakotoPkg.m_coder.sf_prefix x0_after (1 : Int) b0_k (Makoto.toBool (x0_layout = MakotoPkg.m_coder.T_Layout.v_Dense)) (300 : Int))) | none => ((x0_after = x0_before) ∧ (((1 : Int) + (if x0_layout = MakotoPkg.m_coder.T_Layout.v_Dense then (MakotoPkg.m_coder.sf_groups (300 : Int)) else (8 : Int))) > (Makoto.Seq.len x0_after)))) →\n  ((x0_written = (some (3 : Int))) ∧ ((Makoto.Seq.get x0_after (1 : Int)) = (172 : Int))) ∧ ((Makoto.Seq.get x0_after (2 : Int)) = (2 : Int))'
serialization_check concrete_encodings 's/(172 :/(44 :/' grounded
claim='∀ (x0_before : List Int) (x0_after : List Int) (x0_layout : MakotoPkg.m_coder.T_Layout) (x0_written : Option Int),\n  (h1 : (Makoto.Seq.len x0_after) = (9 : Int)) →\n  (h2 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_after)) → (((0 : Int) ≤ (Makoto.Seq.get x0_after w0)) ∧ ((Makoto.Seq.get x0_after w0) ≤ (255 : Int))))) →\n  (h3 : x0_layout = MakotoPkg.m_coder.T_Layout.v_Dense) →\n  (h4 : match x0_written with | some b0_k => ((MakotoPkg.m_coder.sf_wrote x0_before x0_after (1 : Int) b0_k) ∧ (((x0_layout = MakotoPkg.m_coder.T_Layout.v_Dense) → (MakotoPkg.m_coder.sf_prefix x0_after (1 : Int) b0_k true (300 : Int))) ∧ ((¬(x0_layout = MakotoPkg.m_coder.T_Layout.v_Dense)) → ((b0_k = ((1 : Int) + (4 : Int))) ∧ ((MakotoPkg.m_coder.sf_le_value x0_after (1 : Int) (4 : Int)) = (300 : Int)))))) | none => ((x0_after = x0_before) ∧ (((1 : Int) + (if x0_layout = MakotoPkg.m_coder.T_Layout.v_Dense then (MakotoPkg.m_coder.sf_groups (300 : Int)) else (4 : Int))) > (Makoto.Seq.len x0_after)))) →\n  ((x0_written = (some (3 : Int))) ∧ ((Makoto.Seq.get x0_after (1 : Int)) = (172 : Int))) ∧ ((Makoto.Seq.get x0_after (2 : Int)) = (2 : Int))'
serialization_check concrete_encodings 's/x0_after (1 : Int)) =/x0_after (0 : Int)) =/' grounded
echo 'Recursive prefixes, step bounds, rejected writes and serialized observations checked.'

payload_slot() {
    if [ "$2" = cases ];then
        component_slot "$1" '["concrete_encodings"]' "$3" 3 cases
    else
        relation "$1" "$2" "$3"
    fi
}
payload_check() {
    payload_slot "$claim" "$1" '[[1]]'
    mode="archive-replay-v56"
    test_archive prior-payload 1
    mode="archive-replay-v57"
    test_archive checked-payload 0
    bad=$(printf '%b' "$claim" | sed "$2")
    [ "$bad" != "$(printf '%b' "$claim")" ]
    bad=$(printf '%s\n' "$bad" | awk 'NR>1 {printf "\\n"} { printf "%s", $0 }')
    payload_slot "$bad" "$1" '[[1]]'
    test_archive corrupt-payload 1
    payload_slot "$claim" "$1" '[[0]]'
    test_archive zero-payload 1
    payload_slot "$claim" "$1" '[[1],[1]]'
    test_archive extra-payload 1
    if [ "$1" = cases ]; then
        component_slot "$claim" '["grounded"]' '[[1]]' 3 cases
        test_archive changed-payload-component 1
        component_slot "$claim" '["concrete_encodings","concrete_encodings"]' '[[1],[1]]' 3 cases
        test_archive extra-payload-component 1
        relation "$claim" concrete_encodings
    elif [ "$1" = grounded ]; then
        relation "$claim" concrete_encodings
    else
        relation "$claim" grounded
    fi
    test_archive changed-payload-selector 1
}

definitions='namespace MakotoPkg

inductive m_coder.T_Layout where
  | v_Fixed | v_Compact | v_Dense
deriving DecidableEq

structure m_coder.T_Number where
  f_value : Int
  f_next : Int
deriving DecidableEq

def m_coder.sf_groups (x0_value : Int) : Int :=
  if g0 : x0_value ≥ (0 : Int) then (if c1 : x0_value < (128 : Int) then (1 : Int) else ((1 : Int) + (MakotoPkg.m_coder.sf_groups (x0_value / (128 : Int))))) else (0 : Int)
termination_by (x0_value + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_coder.sf_var_bytes (x0_data : List Int) (x0_at : Int) (x0_value : Int) : Prop :=
  @dite Prop ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ (x0_value ≥ (0 : Int))) (Classical.propDecidable _) (fun g0 => @dite Prop (let b0_chain : Int := (0 : Int); let b1_chain : Int := x0_at; let b2_chain : Int := Makoto.Seq.len x0_data; if c2 : b0_chain ≤ b1_chain then (b1_chain < b2_chain) else False) (Classical.propDecidable _) (fun c1 => if c3 : x0_value < (128 : Int) then ((Makoto.Seq.get x0_data x0_at) = x0_value) else (if c4 : (Makoto.Seq.get x0_data x0_at) = ((128 : Int) + (x0_value % (128 : Int))) then (MakotoPkg.m_coder.sf_var_bytes x0_data (x0_at + (1 : Int)) (x0_value / (128 : Int))) else False)) (fun c1 => False)) (fun g0 => False)
termination_by (x0_value + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_coder.sf_le_value (x0_data : List Int) (x0_at : Int) (x0_width : Int) : Int :=
  @dite Int ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ ((((0 : Int) ≤ x0_at) ∧ ((0 : Int) ≤ x0_width)) ∧ ((x0_at + x0_width) ≤ (Makoto.Seq.len x0_data)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_width = (0 : Int) then (0 : Int) else ((Makoto.Seq.get x0_data x0_at) + ((256 : Int) * (MakotoPkg.m_coder.sf_le_value x0_data (x0_at + (1 : Int)) (x0_width - (1 : Int)))))) (fun g0 => (0 : Int))
termination_by (x0_width + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_coder.sf_prefix (x0_data : List Int) (x0_at : Int) (x0_next : Int) (x0_compact : Bool) (x0_value : Int) : Prop :=
  ((((0 : Int) ≤ x0_at) ∧ ((x0_at < x0_next) ∧ (x0_next ≤ (Makoto.Seq.len x0_data)))) ∧ (x0_value ≥ (0 : Int))) ∧ (((x0_compact = true) → ((x0_next = (x0_at + (MakotoPkg.m_coder.sf_groups x0_value))) ∧ (MakotoPkg.m_coder.sf_var_bytes x0_data x0_at x0_value))) ∧ ((¬(x0_compact = true)) → ((x0_next = (x0_at + (8 : Int))) ∧ ((MakotoPkg.m_coder.sf_le_value x0_data x0_at (8 : Int)) = x0_value))))

def m_coder.sf_low_groups (x0_data : List Int) (x0_at : Int) (x0_n : Int) : Int :=
  @dite Int ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ ((((0 : Int) ≤ x0_at) ∧ ((0 : Int) ≤ x0_n)) ∧ ((x0_at + x0_n) ≤ (Makoto.Seq.len x0_data)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_n = (0 : Int) then (0 : Int) else (((Makoto.Seq.get x0_data x0_at) % (128 : Int)) + ((128 : Int) * (MakotoPkg.m_coder.sf_low_groups x0_data (x0_at + (1 : Int)) (x0_n - (1 : Int)))))) (fun g0 => (0 : Int))
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_coder.sf_accepts_prefix (x0_data : List Int) (x0_at : Int) (x0_end : Int) (x0_n : Int) (x0_compact : Bool) (x0_limit : Int) (x0_include_child : Bool) : Prop :=
  (((if x0_compact = true then (MakotoPkg.m_coder.sf_low_groups x0_data x0_at x0_n) else (MakotoPkg.m_coder.sf_le_value x0_data x0_at x0_n)) ≤ x0_limit) ∧ ((¬(x0_include_child = true)) ∨ (((x0_at + x0_n) + (if x0_compact = true then (MakotoPkg.m_coder.sf_low_groups x0_data x0_at x0_n) else (MakotoPkg.m_coder.sf_le_value x0_data x0_at x0_n))) ≤ x0_end))) ∧ (MakotoPkg.m_coder.sf_prefix x0_data x0_at (x0_at + x0_n) x0_compact (if x0_compact = true then (MakotoPkg.m_coder.sf_low_groups x0_data x0_at x0_n) else (MakotoPkg.m_coder.sf_le_value x0_data x0_at x0_n)))

def m_coder.sf_has_prefix (x0_data : List Int) (x0_at : Int) (x0_end : Int) (x0_compact : Bool) (x0_limit : Int) (x0_include_child : Bool) : Prop :=
  (((0 : Int) ≤ x0_at) ∧ ((x0_at ≤ x0_end) ∧ (x0_end ≤ (Makoto.Seq.len x0_data)))) ∧ (∃ b4_n : Int, (((1 : Int) ≤ b4_n) ∧ (b4_n < (11 : Int))) ∧ (((x0_at + b4_n) ≤ x0_end) ∧ (MakotoPkg.m_coder.sf_accepts_prefix x0_data x0_at x0_end b4_n x0_compact x0_limit x0_include_child)))

end MakotoPkg
'
defs=$(printf '%s' "$definitions" | tagged definitions)
claim='∀ (x0_bytes : List Int) (x0_old : List Int) (x0_index : Int) (x0_layout : MakotoPkg.m_coder.T_Layout) (x0_read : Option MakotoPkg.m_coder.T_Number),\n  (h1 : x0_layout = MakotoPkg.m_coder.T_Layout.v_Dense) →\n  (h2 : ∀ w0 : MakotoPkg.m_coder.T_Number, (x0_read = (some w0)) → ((((0 : Int) ≤ w0.f_value) ∧ (w0.f_value ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ w0.f_next) ∧ (w0.f_next ≤ (18446744073709551615 : Int))))) →\n  (h3 : x0_bytes = ([(99 : Int), (172 : Int), (2 : Int)] : List Int)) →\n  (h4 : match x0_read with | some b0_w => (((((1 : Int) ≤ b0_w.f_next) ∧ (b0_w.f_next ≤ (3 : Int))) ∧ ((3 : Int) ≤ (Makoto.Seq.len x0_bytes))) ∧ (MakotoPkg.m_coder.sf_prefix x0_bytes (1 : Int) b0_w.f_next (Makoto.toBool (x0_layout ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) b0_w.f_value)) | none => (¬(MakotoPkg.m_coder.sf_has_prefix x0_bytes (1 : Int) (3 : Int) (Makoto.toBool (x0_layout ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) (18446744073709551615 : Int) false))) →\n  x0_read = (some ({ f_value := (300 : Int), f_next := (3 : Int) } : MakotoPkg.m_coder.T_Number))'
payload_check concrete_encodings 's/f_next := (3/f_next := (2/'
claim='∀ (x0_bytes : List Int) (x0_old : List Int) (x0_index : Int) (x0_layout : MakotoPkg.m_coder.T_Layout) (x0_read : Option MakotoPkg.m_coder.T_Number),\n  (h1 : x0_layout = MakotoPkg.m_coder.T_Layout.v_Dense) →\n  (h2 : ∀ w0 : MakotoPkg.m_coder.T_Number, (x0_read = (some w0)) → ((((0 : Int) ≤ w0.f_value) ∧ (w0.f_value ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ w0.f_next) ∧ (w0.f_next ≤ (18446744073709551615 : Int))))) →\n  (h3 : x0_bytes = ([(99 : Int), (172 : Int), (2 : Int)] : List Int)) →\n  (h4 : match x0_read with | some b0_w => ((((((1 : Int) ≤ b0_w.f_next) ∧ (b0_w.f_next ≤ (3 : Int))) ∧ ((3 : Int) ≤ (Makoto.Seq.len x0_bytes))) ∧ (b0_w.f_value ≤ (4294967295 : Int))) ∧ (((x0_layout = MakotoPkg.m_coder.T_Layout.v_Dense) → (MakotoPkg.m_coder.sf_prefix x0_bytes (1 : Int) b0_w.f_next true b0_w.f_value)) ∧ ((¬(x0_layout = MakotoPkg.m_coder.T_Layout.v_Dense)) → ((b0_w.f_next = ((1 : Int) + (4 : Int))) ∧ (b0_w.f_value = (MakotoPkg.m_coder.sf_le_value x0_bytes (1 : Int) (4 : Int))))))) | none => (((x0_layout = MakotoPkg.m_coder.T_Layout.v_Dense) → (¬(MakotoPkg.m_coder.sf_has_prefix x0_bytes (1 : Int) (3 : Int) true (4294967295 : Int) false))) ∧ ((¬(x0_layout = MakotoPkg.m_coder.T_Layout.v_Dense)) → (((3 : Int) > (Makoto.Seq.len x0_bytes)) ∨ (((1 : Int) + (4 : Int)) > (3 : Int)))))) →\n  x0_read = (some ({ f_value := (300 : Int), f_next := (3 : Int) } : MakotoPkg.m_coder.T_Number))'
payload_check concrete_encodings '/(h3 /s/172 :/171 :/'
claim='∀ (x0_bytes : List Int) (x0_old : List Int) (x0_index : Int) (x0_layout : MakotoPkg.m_coder.T_Layout) (x0_read : Option MakotoPkg.m_coder.T_Number),\n  (h1 : x0_layout = MakotoPkg.m_coder.T_Layout.v_Dense) →\n  (h2 : ∀ w0 : MakotoPkg.m_coder.T_Number, (x0_read = (some w0)) → ((((0 : Int) ≤ w0.f_value) ∧ (w0.f_value ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ w0.f_next) ∧ (w0.f_next ≤ (18446744073709551615 : Int))))) →\n  (h3 : x0_bytes = ([(99 : Int), (172 : Int), (0 : Int)] : List Int)) →\n  (h4 : match x0_read with | some b0_w => (((((1 : Int) ≤ b0_w.f_next) ∧ (b0_w.f_next ≤ (3 : Int))) ∧ ((3 : Int) ≤ (Makoto.Seq.len x0_bytes))) ∧ (MakotoPkg.m_coder.sf_prefix x0_bytes (1 : Int) b0_w.f_next (Makoto.toBool (x0_layout ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) b0_w.f_value)) | none => (¬(MakotoPkg.m_coder.sf_has_prefix x0_bytes (1 : Int) (3 : Int) (Makoto.toBool (x0_layout ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) (18446744073709551615 : Int) false))) →\n  x0_read = (none : Option MakotoPkg.m_coder.T_Number)'
payload_check concrete_encodings '/(h3 /s/(0 :/(2 :/'
claim='∀ (x0_bytes : List Int) (x0_old : List Int) (x0_index : Int) (x0_layout : MakotoPkg.m_coder.T_Layout) (x0_read : Option MakotoPkg.m_coder.T_Number),\n  (h1 : x0_layout = MakotoPkg.m_coder.T_Layout.v_Dense) →\n  (h2 : ∀ w0 : MakotoPkg.m_coder.T_Number, (x0_read = (some w0)) → ((((0 : Int) ≤ w0.f_value) ∧ (w0.f_value ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ w0.f_next) ∧ (w0.f_next ≤ (18446744073709551615 : Int))))) →\n  (h3 : x0_old = ([(99 : Int), (172 : Int), (2 : Int)] : List Int)) →\n  (h4 : x0_index = (2 : Int)) →\n  (h5 : x0_bytes = (Makoto.Seq.update x0_old x0_index (128 : Int))) →\n  (h6 : match x0_read with | some b0_w => (((((1 : Int) ≤ b0_w.f_next) ∧ (b0_w.f_next ≤ (3 : Int))) ∧ ((3 : Int) ≤ (Makoto.Seq.len x0_bytes))) ∧ (MakotoPkg.m_coder.sf_prefix x0_bytes (1 : Int) b0_w.f_next (Makoto.toBool (x0_layout ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) b0_w.f_value)) | none => (¬(MakotoPkg.m_coder.sf_has_prefix x0_bytes (1 : Int) (3 : Int) (Makoto.toBool (x0_layout ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) (18446744073709551615 : Int) false))) →\n  x0_read = (none : Option MakotoPkg.m_coder.T_Number)'
payload_check concrete_encodings '/(h4 /s/(2 :/(3 :/'

definitions='namespace MakotoPkg

inductive m_coder.T_Layout where
  | v_Fixed | v_Compact | v_Dense
deriving DecidableEq

structure m_coder.T_Number where
  f_value : Int
  f_next : Int
deriving DecidableEq

def m_coder.sf_groups (x0_value : Int) : Int :=
  if g0 : x0_value ≥ (0 : Int) then (if c1 : x0_value < (128 : Int) then (1 : Int) else ((1 : Int) + (MakotoPkg.m_coder.sf_groups (x0_value / (128 : Int))))) else (0 : Int)
termination_by (x0_value + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_coder.sf_var_bytes (x0_data : List Int) (x0_at : Int) (x0_value : Int) : Prop :=
  @dite Prop ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ (x0_value ≥ (0 : Int))) (Classical.propDecidable _) (fun g0 => @dite Prop (let b0_chain : Int := (0 : Int); let b1_chain : Int := x0_at; let b2_chain : Int := Makoto.Seq.len x0_data; if c2 : b0_chain ≤ b1_chain then (b1_chain < b2_chain) else False) (Classical.propDecidable _) (fun c1 => if c3 : x0_value < (128 : Int) then ((Makoto.Seq.get x0_data x0_at) = x0_value) else (if c4 : (Makoto.Seq.get x0_data x0_at) = ((128 : Int) + (x0_value % (128 : Int))) then (MakotoPkg.m_coder.sf_var_bytes x0_data (x0_at + (1 : Int)) (x0_value / (128 : Int))) else False)) (fun c1 => False)) (fun g0 => False)
termination_by (x0_value + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_coder.sf_le_value (x0_data : List Int) (x0_at : Int) (x0_width : Int) : Int :=
  @dite Int ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ ((((0 : Int) ≤ x0_at) ∧ ((0 : Int) ≤ x0_width)) ∧ ((x0_at + x0_width) ≤ (Makoto.Seq.len x0_data)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_width = (0 : Int) then (0 : Int) else ((Makoto.Seq.get x0_data x0_at) + ((256 : Int) * (MakotoPkg.m_coder.sf_le_value x0_data (x0_at + (1 : Int)) (x0_width - (1 : Int)))))) (fun g0 => (0 : Int))
termination_by (x0_width + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_coder.sf_prefix (x0_data : List Int) (x0_at : Int) (x0_next : Int) (x0_compact : Bool) (x0_value : Int) : Prop :=
  ((((0 : Int) ≤ x0_at) ∧ ((x0_at < x0_next) ∧ (x0_next ≤ (Makoto.Seq.len x0_data)))) ∧ (x0_value ≥ (0 : Int))) ∧ (((x0_compact = true) → ((x0_next = (x0_at + (MakotoPkg.m_coder.sf_groups x0_value))) ∧ (MakotoPkg.m_coder.sf_var_bytes x0_data x0_at x0_value))) ∧ ((¬(x0_compact = true)) → ((x0_next = (x0_at + (8 : Int))) ∧ ((MakotoPkg.m_coder.sf_le_value x0_data x0_at (8 : Int)) = x0_value))))

def m_coder.sf_low_groups (x0_data : List Int) (x0_at : Int) (x0_n : Int) : Int :=
  @dite Int ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ ((((0 : Int) ≤ x0_at) ∧ ((0 : Int) ≤ x0_n)) ∧ ((x0_at + x0_n) ≤ (Makoto.Seq.len x0_data)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_n = (0 : Int) then (0 : Int) else (((Makoto.Seq.get x0_data x0_at) % (128 : Int)) + ((128 : Int) * (MakotoPkg.m_coder.sf_low_groups x0_data (x0_at + (1 : Int)) (x0_n - (1 : Int)))))) (fun g0 => (0 : Int))
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_coder.sf_accepts_prefix (x0_data : List Int) (x0_at : Int) (x0_end : Int) (x0_n : Int) (x0_compact : Bool) (x0_limit : Int) (x0_include_child : Bool) : Prop :=
  (((if x0_compact = true then (MakotoPkg.m_coder.sf_low_groups x0_data x0_at x0_n) else (MakotoPkg.m_coder.sf_le_value x0_data x0_at x0_n)) ≤ x0_limit) ∧ ((¬(x0_include_child = true)) ∨ (((x0_at + x0_n) + (if x0_compact = true then (MakotoPkg.m_coder.sf_low_groups x0_data x0_at x0_n) else (MakotoPkg.m_coder.sf_le_value x0_data x0_at x0_n))) ≤ x0_end))) ∧ (MakotoPkg.m_coder.sf_prefix x0_data x0_at (x0_at + x0_n) x0_compact (if x0_compact = true then (MakotoPkg.m_coder.sf_low_groups x0_data x0_at x0_n) else (MakotoPkg.m_coder.sf_le_value x0_data x0_at x0_n)))

def m_coder.sf_has_prefix (x0_data : List Int) (x0_at : Int) (x0_end : Int) (x0_compact : Bool) (x0_limit : Int) (x0_include_child : Bool) : Prop :=
  (((0 : Int) ≤ x0_at) ∧ ((x0_at ≤ x0_end) ∧ (x0_end ≤ (Makoto.Seq.len x0_data)))) ∧ (∃ b4_n : Int, (((1 : Int) ≤ b4_n) ∧ (b4_n < (11 : Int))) ∧ (((x0_at + b4_n) ≤ x0_end) ∧ (MakotoPkg.m_coder.sf_accepts_prefix x0_data x0_at x0_end b4_n x0_compact x0_limit x0_include_child)))

def m_coder.sf_wrote (x0_before : List Int) (x0_after : List Int) (x0_at : Int) (x0_next : Int) : Prop :=
  ((((0 : Int) ≤ x0_at) ∧ ((x0_at ≤ x0_next) ∧ (x0_next ≤ (Makoto.Seq.len x0_after)))) ∧ ((Makoto.Seq.len x0_before) = (Makoto.Seq.len x0_after))) ∧ (∀ b4_i : Int, (((0 : Int) ≤ b4_i) ∧ (b4_i < (Makoto.Seq.len x0_before))) → (((b4_i < x0_at) ∨ (b4_i ≥ x0_next)) → ((Makoto.Seq.get x0_after b4_i) = (Makoto.Seq.get x0_before b4_i))))

end MakotoPkg
'
defs=$(printf '%s' "$definitions" | tagged definitions)
claim='∀ (x0_initial : List Int) (x0_prior : List Int) (x0_after : List Int) (x0_layout : MakotoPkg.m_coder.T_Layout) (x0_read : Option MakotoPkg.m_coder.T_Number) (x0_refused : Option Int) (x0_written : Option Int),\n  (h1 : x0_layout = MakotoPkg.m_coder.T_Layout.v_Compact) →\n  (h2 : x0_initial = (List.replicate (4 : Nat) (66 : Int))) →\n  (h3 : (Makoto.Seq.len x0_prior) = (Makoto.Seq.len x0_initial)) →\n  (h4 : match x0_read with | some b0_w => (((((7 : Int) ≤ b0_w.f_next) ∧ (b0_w.f_next ≤ (3 : Int))) ∧ ((3 : Int) ≤ (Makoto.Seq.len x0_initial))) ∧ (MakotoPkg.m_coder.sf_prefix x0_initial (7 : Int) b0_w.f_next (Makoto.toBool (x0_layout ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) b0_w.f_value)) | none => (¬(MakotoPkg.m_coder.sf_has_prefix x0_initial (7 : Int) (3 : Int) (Makoto.toBool (x0_layout ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) (18446744073709551615 : Int) false))) →\n  (h5 : match x0_refused with | some b0_n => (((MakotoPkg.m_coder.sf_wrote x0_initial x0_prior (6 : Int) b0_n) ∧ (b0_n = ((6 : Int) + (if x0_layout = MakotoPkg.m_coder.T_Layout.v_Fixed then (8 : Int) else (MakotoPkg.m_coder.sf_groups (1 : Int)))))) ∧ (MakotoPkg.m_coder.sf_prefix x0_prior (6 : Int) b0_n (Makoto.toBool (x0_layout ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) (1 : Int))) | none => ((x0_prior = x0_initial) ∧ (((6 : Int) + (if x0_layout = MakotoPkg.m_coder.T_Layout.v_Fixed then (8 : Int) else (MakotoPkg.m_coder.sf_groups (1 : Int)))) > (Makoto.Seq.len x0_prior)))) →\n  (x0_read = (none : Option MakotoPkg.m_coder.T_Number)) ∧ (x0_refused = (none : Option Int))'
payload_check concrete_encodings '/(h5 /s/(6 :/(1 :/g'
claim='∀ (x0_initial : List Int) (x0_prior : List Int) (x0_after : List Int) (x0_layout : MakotoPkg.m_coder.T_Layout) (x0_read : Option MakotoPkg.m_coder.T_Number) (x0_refused : Option Int) (x0_written : Option Int),\n  (h1 : x0_layout = MakotoPkg.m_coder.T_Layout.v_Compact) →\n  (h2 : x0_initial = (List.replicate (4 : Nat) (66 : Int))) →\n  (h3 : (Makoto.Seq.len x0_prior) = (Makoto.Seq.len x0_initial)) →\n  (h4 : match x0_refused with | some b0_n => (((MakotoPkg.m_coder.sf_wrote x0_initial x0_prior (6 : Int) b0_n) ∧ (b0_n = ((6 : Int) + (if x0_layout = MakotoPkg.m_coder.T_Layout.v_Fixed then (8 : Int) else (MakotoPkg.m_coder.sf_groups (1 : Int)))))) ∧ (MakotoPkg.m_coder.sf_prefix x0_prior (6 : Int) b0_n (Makoto.toBool (x0_layout ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) (1 : Int))) | none => ((x0_prior = x0_initial) ∧ (((6 : Int) + (if x0_layout = MakotoPkg.m_coder.T_Layout.v_Fixed then (8 : Int) else (MakotoPkg.m_coder.sf_groups (1 : Int)))) > (Makoto.Seq.len x0_prior)))) →\n  (h5 : (Makoto.Seq.len x0_after) = (Makoto.Seq.len x0_prior)) →\n  (h6 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_after)) → (((0 : Int) ≤ (Makoto.Seq.get x0_after w0)) ∧ ((Makoto.Seq.get x0_after w0) ≤ (255 : Int))))) →\n  (h7 : match x0_written with | some b0_n => (((MakotoPkg.m_coder.sf_wrote x0_prior x0_after (1 : Int) b0_n) ∧ (b0_n = ((1 : Int) + (if x0_layout = MakotoPkg.m_coder.T_Layout.v_Fixed then (8 : Int) else (MakotoPkg.m_coder.sf_groups (300 : Int)))))) ∧ (MakotoPkg.m_coder.sf_prefix x0_after (1 : Int) b0_n (Makoto.toBool (x0_layout ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) (300 : Int))) | none => ((x0_after = x0_prior) ∧ (((1 : Int) + (if x0_layout = MakotoPkg.m_coder.T_Layout.v_Fixed then (8 : Int) else (MakotoPkg.m_coder.sf_groups (300 : Int)))) > (Makoto.Seq.len x0_after)))) →\n  x0_after = ([(66 : Int), (172 : Int), (2 : Int), (66 : Int)] : List Int)'
payload_check grounded '/x0_after = (/s/172 :/44 :/'
claim='∀ (x0_before : List Int) (x0_after : List Int) (x0_data : List Int) (x0_layout : MakotoPkg.m_coder.T_Layout) (x0_selector : MakotoPkg.m_coder.T_Layout) (x0_written : Option Int) (x0_read : Option MakotoPkg.m_coder.T_Number),\n  (h1 : (Makoto.Seq.len x0_after) = (9 : Int)) →\n  (h2 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_after)) → (((0 : Int) ≤ (Makoto.Seq.get x0_after w0)) ∧ ((Makoto.Seq.get x0_after w0) ≤ (255 : Int))))) →\n  (h3 : x0_layout = MakotoPkg.m_coder.T_Layout.v_Compact) →\n  (h4 : match x0_written with | some b0_k => ((MakotoPkg.m_coder.sf_wrote x0_before x0_after (1 : Int) b0_k) ∧ (MakotoPkg.m_coder.sf_prefix x0_after (1 : Int) b0_k (Makoto.toBool (x0_layout = MakotoPkg.m_coder.T_Layout.v_Dense)) (300 : Int))) | none => ((x0_after = x0_before) ∧ (((1 : Int) + (if x0_layout = MakotoPkg.m_coder.T_Layout.v_Dense then (MakotoPkg.m_coder.sf_groups (300 : Int)) else (8 : Int))) > (Makoto.Seq.len x0_after)))) →\n  (h5 : x0_data = x0_after) →\n  (h6 : x0_selector = MakotoPkg.m_coder.T_Layout.v_Compact) →\n  (h7 : match x0_read with | some b0_w => (((((1 : Int) ≤ b0_w.f_next) ∧ (b0_w.f_next ≤ (9 : Int))) ∧ ((9 : Int) ≤ (Makoto.Seq.len x0_data))) ∧ (MakotoPkg.m_coder.sf_prefix x0_data (1 : Int) b0_w.f_next (Makoto.toBool (x0_selector = MakotoPkg.m_coder.T_Layout.v_Dense)) b0_w.f_value)) | none => (¬(MakotoPkg.m_coder.sf_has_prefix x0_data (1 : Int) (9 : Int) (Makoto.toBool (x0_selector = MakotoPkg.m_coder.T_Layout.v_Dense)) (18446744073709551615 : Int) false))) →\n  (x0_written = (some (9 : Int))) ∧ (x0_read = (some ({ f_value := (300 : Int), f_next := (9 : Int) } : MakotoPkg.m_coder.T_Number)))'
payload_check cases '/f_value :=/s/(300 :/(301 :/'
claim='∀ (x0_before : List Int) (x0_after : List Int) (x0_data : List Int) (x0_layout : MakotoPkg.m_coder.T_Layout) (x0_selector : MakotoPkg.m_coder.T_Layout) (x0_written : Option Int) (x0_read : Option MakotoPkg.m_coder.T_Number),\n  (h1 : (Makoto.Seq.len x0_after) = (9 : Int)) →\n  (h2 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_after)) → (((0 : Int) ≤ (Makoto.Seq.get x0_after w0)) ∧ ((Makoto.Seq.get x0_after w0) ≤ (255 : Int))))) →\n  (h3 : x0_layout = MakotoPkg.m_coder.T_Layout.v_Dense) →\n  (h4 : match x0_written with | some b0_k => ((MakotoPkg.m_coder.sf_wrote x0_before x0_after (1 : Int) b0_k) ∧ (((x0_layout = MakotoPkg.m_coder.T_Layout.v_Dense) → (MakotoPkg.m_coder.sf_prefix x0_after (1 : Int) b0_k true (300 : Int))) ∧ ((¬(x0_layout = MakotoPkg.m_coder.T_Layout.v_Dense)) → ((b0_k = ((1 : Int) + (4 : Int))) ∧ ((MakotoPkg.m_coder.sf_le_value x0_after (1 : Int) (4 : Int)) = (300 : Int)))))) | none => ((x0_after = x0_before) ∧ (((1 : Int) + (if x0_layout = MakotoPkg.m_coder.T_Layout.v_Dense then (MakotoPkg.m_coder.sf_groups (300 : Int)) else (4 : Int))) > (Makoto.Seq.len x0_after)))) →\n  (h5 : x0_data = x0_after) →\n  (h6 : x0_selector = MakotoPkg.m_coder.T_Layout.v_Dense) →\n  (h7 : match x0_read with | some b0_w => ((((((1 : Int) ≤ b0_w.f_next) ∧ (b0_w.f_next ≤ (3 : Int))) ∧ ((3 : Int) ≤ (Makoto.Seq.len x0_data))) ∧ (b0_w.f_value ≤ (4294967295 : Int))) ∧ (((x0_selector = MakotoPkg.m_coder.T_Layout.v_Dense) → (MakotoPkg.m_coder.sf_prefix x0_data (1 : Int) b0_w.f_next true b0_w.f_value)) ∧ ((¬(x0_selector = MakotoPkg.m_coder.T_Layout.v_Dense)) → ((b0_w.f_next = ((1 : Int) + (4 : Int))) ∧ (b0_w.f_value = (MakotoPkg.m_coder.sf_le_value x0_data (1 : Int) (4 : Int))))))) | none => (((x0_selector = MakotoPkg.m_coder.T_Layout.v_Dense) → (¬(MakotoPkg.m_coder.sf_has_prefix x0_data (1 : Int) (3 : Int) true (4294967295 : Int) false))) ∧ ((¬(x0_selector = MakotoPkg.m_coder.T_Layout.v_Dense)) → (((3 : Int) > (Makoto.Seq.len x0_data)) ∨ (((1 : Int) + (4 : Int)) > (3 : Int)))))) →\n  x0_read = (some ({ f_value := (300 : Int), f_next := (3 : Int) } : MakotoPkg.m_coder.T_Number))'
payload_check concrete_encodings '/f_value :=/s/(300 :/(301 :/'

definitions='namespace MakotoPkg

structure m_scalar.T_Symbol where
  f_value : Int
  f_next : Int
deriving DecidableEq

def m_scalar.sf_le_value (x0_data : List Int) (x0_at : Int) (x0_width : Int) : Int :=
  @dite Int ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ ((((0 : Int) ≤ x0_at) ∧ ((0 : Int) ≤ x0_width)) ∧ ((x0_at + x0_width) ≤ (Makoto.Seq.len x0_data)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_width = (0 : Int) then (0 : Int) else ((Makoto.Seq.get x0_data x0_at) + ((256 : Int) * (MakotoPkg.m_scalar.sf_le_value x0_data (x0_at + (1 : Int)) (x0_width - (1 : Int)))))) (fun g0 => (0 : Int))
termination_by (x0_width + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_scalar.sf_wrote (x0_before : List Int) (x0_after : List Int) (x0_at : Int) (x0_next : Int) : Prop :=
  ((((0 : Int) ≤ x0_at) ∧ ((x0_at ≤ x0_next) ∧ (x0_next ≤ (Makoto.Seq.len x0_after)))) ∧ ((Makoto.Seq.len x0_before) = (Makoto.Seq.len x0_after))) ∧ (∀ b4_i : Int, (((0 : Int) ≤ b4_i) ∧ (b4_i < (Makoto.Seq.len x0_before))) → (((b4_i < x0_at) ∨ (b4_i ≥ x0_next)) → ((Makoto.Seq.get x0_after b4_i) = (Makoto.Seq.get x0_before b4_i))))

end MakotoPkg
'
defs=$(printf '%s' "$definitions" | tagged definitions)
claim='∀ (x0_source : List Int) (x0_flagged : List Int) (x0_output : List Int) (x0_a : List Int) (x0_b : List Int) (x0_flag : Option Int) (x0_char : Option Int) (x0_readflag : Option MakotoPkg.m_scalar.T_Symbol) (x0_readchar : Option MakotoPkg.m_scalar.T_Symbol) (x0_bad : List Int) (x0_invalid : List Int),\n  (h1 : x0_source = (List.replicate (8 : Nat) (0 : Int))) →\n  (h2 : (Makoto.Seq.len x0_flagged) = (Makoto.Seq.len x0_source)) →\n  (h3 : match x0_flag with | some b0_n => (((MakotoPkg.m_scalar.sf_wrote x0_source x0_flagged (0 : Int) b0_n) ∧ (b0_n = ((0 : Int) + (1 : Int)))) ∧ ((Makoto.Seq.get x0_flagged (0 : Int)) = (if true = true then (1 : Int) else (0 : Int)))) | none => ((x0_flagged = x0_source) ∧ ((0 : Int) ≥ (Makoto.Seq.len x0_flagged)))) →\n  (h4 : x0_a = x0_flagged) →\n  (h5 : (Makoto.Seq.len x0_output) = (Makoto.Seq.len x0_a)) →\n  (h6 : match x0_char with | some b0_n => (((((MakotoPkg.m_scalar.sf_wrote x0_a x0_output (1 : Int) b0_n) ∧ (b0_n = ((1 : Int) + (4 : Int)))) ∧ ((65 : Int) ≤ (1114111 : Int))) ∧ (((65 : Int) < (55296 : Int)) ∨ ((65 : Int) > (57343 : Int)))) ∧ ((MakotoPkg.m_scalar.sf_le_value x0_output (1 : Int) (4 : Int)) = (65 : Int))) | none => ((x0_output = x0_a) ∧ (((((1 : Int) + (4 : Int)) > (Makoto.Seq.len x0_output)) ∨ ((65 : Int) > (1114111 : Int))) ∨ (((55296 : Int) ≤ (65 : Int)) ∧ ((65 : Int) ≤ (57343 : Int)))))) →\n  (h7 : x0_b = x0_output) →\n  (h8 : match x0_readflag with | some b0_w => (((((((0 : Int) ≤ b0_w.f_next) ∧ (b0_w.f_next ≤ (1 : Int))) ∧ ((1 : Int) ≤ (Makoto.Seq.len x0_b))) ∧ (b0_w.f_next = ((0 : Int) + (1 : Int)))) ∧ (b0_w.f_value = (Makoto.Seq.get x0_b (0 : Int)))) ∧ (b0_w.f_value ≤ (1 : Int))) | none => ((((1 : Int) > (Makoto.Seq.len x0_b)) ∨ ((0 : Int) ≥ (1 : Int))) ∨ ((Makoto.Seq.get x0_b (0 : Int)) > (1 : Int)))) →\n  x0_readflag = (some ({ f_value := (1 : Int), f_next := (1 : Int) } : MakotoPkg.m_scalar.T_Symbol))'
relation "$claim" concrete_encodings
test_archive shortened-grounded-read 1
claim='∀ (x0_source : List Int) (x0_flagged : List Int) (x0_output : List Int) (x0_a : List Int) (x0_b : List Int) (x0_flag : Option Int) (x0_char : Option Int) (x0_readflag : Option MakotoPkg.m_scalar.T_Symbol) (x0_readchar : Option MakotoPkg.m_scalar.T_Symbol) (x0_bad : List Int) (x0_invalid : List Int),\n  (h1 : x0_source = (List.replicate (8 : Nat) (0 : Int))) →\n  (h2 : (Makoto.Seq.len x0_flagged) = (Makoto.Seq.len x0_source)) →\n  (h3 : match x0_flag with | some b0_n => (((MakotoPkg.m_scalar.sf_wrote x0_source x0_flagged (0 : Int) b0_n) ∧ (b0_n = ((0 : Int) + (1 : Int)))) ∧ ((Makoto.Seq.get x0_flagged (0 : Int)) = (if true = true then (1 : Int) else (0 : Int)))) | none => ((x0_flagged = x0_source) ∧ ((0 : Int) ≥ (Makoto.Seq.len x0_flagged)))) →\n  (h4 : x0_a = x0_flagged) →\n  (h5 : (Makoto.Seq.len x0_output) = (Makoto.Seq.len x0_a)) →\n  (h6 : match x0_char with | some b0_n => (((((MakotoPkg.m_scalar.sf_wrote x0_a x0_output (1 : Int) b0_n) ∧ (b0_n = ((1 : Int) + (4 : Int)))) ∧ ((65 : Int) ≤ (1114111 : Int))) ∧ (((65 : Int) < (55296 : Int)) ∨ ((65 : Int) > (57343 : Int)))) ∧ ((MakotoPkg.m_scalar.sf_le_value x0_output (1 : Int) (4 : Int)) = (65 : Int))) | none => ((x0_output = x0_a) ∧ (((((1 : Int) + (4 : Int)) > (Makoto.Seq.len x0_output)) ∨ ((65 : Int) > (1114111 : Int))) ∨ (((55296 : Int) ≤ (65 : Int)) ∧ ((65 : Int) ≤ (57343 : Int)))))) →\n  (h7 : x0_b = x0_output) →\n  (h8 : match x0_readchar with | some b0_w => ((((((((1 : Int) ≤ b0_w.f_next) ∧ (b0_w.f_next ≤ (5 : Int))) ∧ ((5 : Int) ≤ (Makoto.Seq.len x0_b))) ∧ (b0_w.f_next = ((1 : Int) + (4 : Int)))) ∧ (b0_w.f_value = (MakotoPkg.m_scalar.sf_le_value x0_b (1 : Int) (4 : Int)))) ∧ (b0_w.f_value ≤ (1114111 : Int))) ∧ ((b0_w.f_value < (55296 : Int)) ∨ (b0_w.f_value > (57343 : Int)))) | none => (((((5 : Int) > (Makoto.Seq.len x0_b)) ∨ (((1 : Int) + (4 : Int)) > (5 : Int))) ∨ ((MakotoPkg.m_scalar.sf_le_value x0_b (1 : Int) (4 : Int)) > (1114111 : Int))) ∨ (((55296 : Int) ≤ (MakotoPkg.m_scalar.sf_le_value x0_b (1 : Int) (4 : Int))) ∧ ((MakotoPkg.m_scalar.sf_le_value x0_b (1 : Int) (4 : Int)) ≤ (57343 : Int))))) →\n  x0_readchar = (some ({ f_value := (65 : Int), f_next := (5 : Int) } : MakotoPkg.m_scalar.T_Symbol))'
relation "$claim" concrete_encodings
test_archive shortened-grounded-read 1
claim='∀ (x0_source : List Int) (x0_flagged : List Int) (x0_output : List Int) (x0_a : List Int) (x0_b : List Int) (x0_flag : Option Int) (x0_char : Option Int) (x0_readflag : Option MakotoPkg.m_scalar.T_Symbol) (x0_readchar : Option MakotoPkg.m_scalar.T_Symbol) (x0_bad : List Int) (x0_invalid : List Int),\n  (h1 : x0_bad = ([(2 : Int)] : List Int)) →\n  (h2 : x0_invalid = ([(0 : Int), (216 : Int), (0 : Int), (0 : Int)] : List Int)) →\n  (h3 : match x0_readflag with | some b0_w => (((((((0 : Int) ≤ b0_w.f_next) ∧ (b0_w.f_next ≤ (1 : Int))) ∧ ((1 : Int) ≤ (Makoto.Seq.len x0_bad))) ∧ (b0_w.f_next = ((0 : Int) + (1 : Int)))) ∧ (b0_w.f_value = (Makoto.Seq.get x0_bad (0 : Int)))) ∧ (b0_w.f_value ≤ (1 : Int))) | none => ((((1 : Int) > (Makoto.Seq.len x0_bad)) ∨ ((0 : Int) ≥ (1 : Int))) ∨ ((Makoto.Seq.get x0_bad (0 : Int)) > (1 : Int)))) →\n  (h4 : match x0_readchar with | some b0_w => ((((((((0 : Int) ≤ b0_w.f_next) ∧ (b0_w.f_next ≤ (4 : Int))) ∧ ((4 : Int) ≤ (Makoto.Seq.len x0_invalid))) ∧ (b0_w.f_next = ((0 : Int) + (4 : Int)))) ∧ (b0_w.f_value = (MakotoPkg.m_scalar.sf_le_value x0_invalid (0 : Int) (4 : Int)))) ∧ (b0_w.f_value ≤ (1114111 : Int))) ∧ ((b0_w.f_value < (55296 : Int)) ∨ (b0_w.f_value > (57343 : Int)))) | none => (((((4 : Int) > (Makoto.Seq.len x0_invalid)) ∨ (((0 : Int) + (4 : Int)) > (4 : Int))) ∨ ((MakotoPkg.m_scalar.sf_le_value x0_invalid (0 : Int) (4 : Int)) > (1114111 : Int))) ∨ (((55296 : Int) ≤ (MakotoPkg.m_scalar.sf_le_value x0_invalid (0 : Int) (4 : Int))) ∧ ((MakotoPkg.m_scalar.sf_le_value x0_invalid (0 : Int) (4 : Int)) ≤ (57343 : Int))))) →\n  (h5 : match x0_char with | some b0_n => (((((MakotoPkg.m_scalar.sf_wrote x0_b x0_output (0 : Int) b0_n) ∧ (b0_n = ((0 : Int) + (4 : Int)))) ∧ ((1114112 : Int) ≤ (1114111 : Int))) ∧ (((1114112 : Int) < (55296 : Int)) ∨ ((1114112 : Int) > (57343 : Int)))) ∧ ((MakotoPkg.m_scalar.sf_le_value x0_output (0 : Int) (4 : Int)) = (1114112 : Int))) | none => ((x0_output = x0_b) ∧ (((((0 : Int) + (4 : Int)) > (Makoto.Seq.len x0_output)) ∨ ((1114112 : Int) > (1114111 : Int))) ∨ (((55296 : Int) ≤ (1114112 : Int)) ∧ ((1114112 : Int) ≤ (57343 : Int)))))) →\n  ((x0_readflag = (none : Option MakotoPkg.m_scalar.T_Symbol)) ∧ (x0_readchar = (none : Option MakotoPkg.m_scalar.T_Symbol))) ∧ (x0_char = (none : Option Int))'
payload_check concrete_encodings '/(h1 /s/(2 :/(1 :/'

definitions='namespace MakotoPkg

inductive m_coder.T_Layout where
  | v_Fixed | v_Compact | v_Dense
deriving DecidableEq

structure m_coder.T_Number where
  f_value : Int
  f_next : Int
deriving DecidableEq

def m_coder.sf_groups (x0_value : Int) : Int :=
  if g0 : x0_value ≥ (0 : Int) then (if c1 : x0_value < (128 : Int) then (1 : Int) else ((1 : Int) + (MakotoPkg.m_coder.sf_groups (x0_value / (128 : Int))))) else (0 : Int)
termination_by (x0_value + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_coder.sf_var_bytes (x0_data : List Int) (x0_at : Int) (x0_value : Int) : Prop :=
  @dite Prop ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ (x0_value ≥ (0 : Int))) (Classical.propDecidable _) (fun g0 => @dite Prop (let b0_chain : Int := (0 : Int); let b1_chain : Int := x0_at; let b2_chain : Int := Makoto.Seq.len x0_data; if c2 : b0_chain ≤ b1_chain then (b1_chain < b2_chain) else False) (Classical.propDecidable _) (fun c1 => if c3 : x0_value < (128 : Int) then ((Makoto.Seq.get x0_data x0_at) = x0_value) else (if c4 : (Makoto.Seq.get x0_data x0_at) = ((128 : Int) + (x0_value % (128 : Int))) then (MakotoPkg.m_coder.sf_var_bytes x0_data (x0_at + (1 : Int)) (x0_value / (128 : Int))) else False)) (fun c1 => False)) (fun g0 => False)
termination_by (x0_value + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_coder.sf_le_value (x0_data : List Int) (x0_at : Int) (x0_width : Int) : Int :=
  @dite Int ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ ((((0 : Int) ≤ x0_at) ∧ ((0 : Int) ≤ x0_width)) ∧ ((x0_at + x0_width) ≤ (Makoto.Seq.len x0_data)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_width = (0 : Int) then (0 : Int) else ((Makoto.Seq.get x0_data x0_at) + ((256 : Int) * (MakotoPkg.m_coder.sf_le_value x0_data (x0_at + (1 : Int)) (x0_width - (1 : Int)))))) (fun g0 => (0 : Int))
termination_by (x0_width + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_coder.sf_prefix (x0_data : List Int) (x0_at : Int) (x0_next : Int) (x0_compact : Bool) (x0_value : Int) : Prop :=
  ((((0 : Int) ≤ x0_at) ∧ ((x0_at < x0_next) ∧ (x0_next ≤ (Makoto.Seq.len x0_data)))) ∧ (x0_value ≥ (0 : Int))) ∧ (((x0_compact = true) → ((x0_next = (x0_at + (MakotoPkg.m_coder.sf_groups x0_value))) ∧ (MakotoPkg.m_coder.sf_var_bytes x0_data x0_at x0_value))) ∧ ((¬(x0_compact = true)) → ((x0_next = (x0_at + (8 : Int))) ∧ ((MakotoPkg.m_coder.sf_le_value x0_data x0_at (8 : Int)) = x0_value))))

def m_coder.sf_low_groups (x0_data : List Int) (x0_at : Int) (x0_n : Int) : Int :=
  @dite Int ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ ((((0 : Int) ≤ x0_at) ∧ ((0 : Int) ≤ x0_n)) ∧ ((x0_at + x0_n) ≤ (Makoto.Seq.len x0_data)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_n = (0 : Int) then (0 : Int) else (((Makoto.Seq.get x0_data x0_at) % (128 : Int)) + ((128 : Int) * (MakotoPkg.m_coder.sf_low_groups x0_data (x0_at + (1 : Int)) (x0_n - (1 : Int)))))) (fun g0 => (0 : Int))
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_coder.sf_accepts_prefix (x0_data : List Int) (x0_at : Int) (x0_end : Int) (x0_n : Int) (x0_compact : Bool) (x0_limit : Int) (x0_include_child : Bool) : Prop :=
  (((if x0_compact = true then (MakotoPkg.m_coder.sf_low_groups x0_data x0_at x0_n) else (MakotoPkg.m_coder.sf_le_value x0_data x0_at x0_n)) ≤ x0_limit) ∧ ((¬(x0_include_child = true)) ∨ (((x0_at + x0_n) + (if x0_compact = true then (MakotoPkg.m_coder.sf_low_groups x0_data x0_at x0_n) else (MakotoPkg.m_coder.sf_le_value x0_data x0_at x0_n))) ≤ x0_end))) ∧ (MakotoPkg.m_coder.sf_prefix x0_data x0_at (x0_at + x0_n) x0_compact (if x0_compact = true then (MakotoPkg.m_coder.sf_low_groups x0_data x0_at x0_n) else (MakotoPkg.m_coder.sf_le_value x0_data x0_at x0_n)))

def m_coder.sf_has_prefix (x0_data : List Int) (x0_at : Int) (x0_end : Int) (x0_compact : Bool) (x0_limit : Int) (x0_include_child : Bool) : Prop :=
  (((0 : Int) ≤ x0_at) ∧ ((x0_at ≤ x0_end) ∧ (x0_end ≤ (Makoto.Seq.len x0_data)))) ∧ (∃ b4_n : Int, (((1 : Int) ≤ b4_n) ∧ (b4_n < (11 : Int))) ∧ (((x0_at + b4_n) ≤ x0_end) ∧ (MakotoPkg.m_coder.sf_accepts_prefix x0_data x0_at x0_end b4_n x0_compact x0_limit x0_include_child)))

def m_coder.sf_wrote (x0_before : List Int) (x0_after : List Int) (x0_at : Int) (x0_next : Int) : Prop :=
  ((((0 : Int) ≤ x0_at) ∧ ((x0_at ≤ x0_next) ∧ (x0_next ≤ (Makoto.Seq.len x0_after)))) ∧ ((Makoto.Seq.len x0_before) = (Makoto.Seq.len x0_after))) ∧ (∀ b4_i : Int, (((0 : Int) ≤ b4_i) ∧ (b4_i < (Makoto.Seq.len x0_before))) → (((b4_i < x0_at) ∨ (b4_i ≥ x0_next)) → ((Makoto.Seq.get x0_after b4_i) = (Makoto.Seq.get x0_before b4_i))))

structure m_coder.T_Region where
  f_start : Int
  f_end : Int
deriving DecidableEq

def m_coder.sf_scan (x0_d : List Int) (x0_i : Int) (x0_j : Int) (x0_k : Int) : Prop :=
  False

def m_coder.sf_second_ok (x0_lead : Int) (x0_second : Int) : Prop :=
  (((¬((x0_lead = (224 : Int)) ∧ (x0_second < (160 : Int)))) ∧ (¬((x0_lead = (237 : Int)) ∧ (x0_second ≥ (160 : Int))))) ∧ (¬((x0_lead = (240 : Int)) ∧ (x0_second < (144 : Int))))) ∧ (¬((x0_lead = (244 : Int)) ∧ (x0_second ≥ (144 : Int))))

def m_coder.sf_trailing (x0_lead : Int) : Int :=
  if x0_lead < (224 : Int) then (1 : Int) else (if x0_lead < (240 : Int) then (2 : Int) else (3 : Int))

def m_coder.sf_walk (x0_data : List Int) (x0_at : Int) (x0_end : Int) : Prop :=
  @dite Prop ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ (((0 : Int) ≤ x0_at) ∧ ((x0_at ≤ x0_end) ∧ (x0_end ≤ (Makoto.Seq.len x0_data))))) (Classical.propDecidable _) (fun g0 => if c1 : x0_at = x0_end then True else (let b4_lead : Int := Makoto.Seq.get x0_data x0_at; if c2 : b4_lead < (128 : Int) then (MakotoPkg.m_coder.sf_walk x0_data (x0_at + (1 : Int)) x0_end) else (if c3 : (x0_end - x0_at) ≥ (16 : Int) then (MakotoPkg.m_coder.sf_scan x0_data x0_at x0_end (0 : Int)) else (@dite Prop (if c5 : b4_lead < (194 : Int) then True else (b4_lead > (244 : Int))) (Classical.propDecidable _) (fun c4 => False) (fun c4 => if c6 : (MakotoPkg.m_coder.sf_trailing (Makoto.Seq.get x0_data x0_at)) ≤ (0 : Int) then False else (let b5_stop : Int := (x0_at + (1 : Int)) + (MakotoPkg.m_coder.sf_trailing b4_lead); @dite Prop (@dite Prop (if c9 : b5_stop ≤ x0_end then (MakotoPkg.m_coder.sf_second_ok b4_lead (Makoto.Seq.get x0_data (x0_at + (1 : Int)))) else False) (Classical.propDecidable _) (fun c8 => let m0 : Int := x0_at + (1 : Int); let m1 : Int := b5_stop; ∀ b6_i : Int, if c10 : (m0 ≤ b6_i) ∧ (b6_i < m1) then (let b7_chain : Int := (128 : Int); let b8_chain : Int := Makoto.Seq.get x0_data b6_i; let b9_chain : Int := (191 : Int); if c11 : b7_chain ≤ b8_chain then (b8_chain ≤ b9_chain) else False) else True) (fun c8 => False)) (Classical.propDecidable _) (fun c7 => MakotoPkg.m_coder.sf_walk x0_data b5_stop x0_end) (fun c7 => False))))))) (fun g0 => False)
termination_by ((x0_end - x0_at) + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_coder.sf_accepts (x0_data : List Int) (x0_at : Int) (x0_end : Int) : Prop :=
  (((0 : Int) ≤ x0_at) ∧ ((x0_at ≤ x0_end) ∧ (x0_end ≤ (Makoto.Seq.len x0_data)))) ∧ (MakotoPkg.m_coder.sf_walk x0_data x0_at x0_end)

def m_coder.sf_text_at (x0_data : List Int) (x0_at : Int) (x0_end : Int) (x0_n : Int) (x0_compact : Bool) : Prop :=
  (MakotoPkg.m_coder.sf_accepts_prefix x0_data x0_at x0_end x0_n x0_compact (18446744073709551615 : Int) true) ∧ (MakotoPkg.m_coder.sf_accepts x0_data (x0_at + x0_n) ((x0_at + x0_n) + (if x0_compact = true then (MakotoPkg.m_coder.sf_low_groups x0_data x0_at x0_n) else (MakotoPkg.m_coder.sf_le_value x0_data x0_at x0_n))))

def m_coder.sf_field_size (x0_compact : Bool) (x0_size : Int) : Int :=
  x0_size + (if x0_compact = true then (MakotoPkg.m_coder.sf_groups x0_size) else (8 : Int))

def m_coder.sf_bytes_after_prefix (x0_data : List Int) (x0_at : Int) (x0_end : Int) (x0_compact : Bool) (x0_bytes : List Int) : Prop :=
  ((((0 : Int) ≤ x0_at) ∧ ((x0_at ≤ (x0_end - (Makoto.Seq.len x0_bytes))) ∧ (((x0_end - (Makoto.Seq.len x0_bytes)) ≤ x0_end) ∧ (x0_end ≤ (Makoto.Seq.len x0_data))))) ∧ (MakotoPkg.m_coder.sf_prefix x0_data x0_at (x0_end - (Makoto.Seq.len x0_bytes)) x0_compact (Makoto.Seq.len x0_bytes))) ∧ ((Makoto.Seq.subrange x0_data (x0_end - (Makoto.Seq.len x0_bytes)) x0_end) = x0_bytes)

end MakotoPkg
'
defs=$(printf '%s' "$definitions" | tagged definitions)
claim='∀ (x0_bad : List Int) (x0_before : List Int) (x0_after : List Int) (x0_prior : List Int) (x0_packet : List Int) (x0_layout : MakotoPkg.m_coder.T_Layout) (x0_out : Option Int) (x0_raw : Option MakotoPkg.m_coder.T_Region) (x0_text : Option MakotoPkg.m_coder.T_Region),\n  (h1 : x0_bad = ([(244 : Int), (144 : Int), (128 : Int), (128 : Int)] : List Int)) →\n  (h2 : x0_layout = MakotoPkg.m_coder.T_Layout.v_Fixed) →\n  (h3 : x0_prior = x0_before) →\n  (h4 : match x0_out with | some b0_n => (((MakotoPkg.m_coder.sf_wrote x0_before x0_after (1 : Int) b0_n) ∧ (MakotoPkg.m_coder.sf_accepts x0_bad (0 : Int) (Makoto.Seq.len x0_bad))) ∧ (MakotoPkg.m_coder.sf_bytes_after_prefix x0_after (1 : Int) b0_n (Makoto.toBool (x0_layout ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) x0_bad)) | none => ((x0_after = x0_before) ∧ ((¬(MakotoPkg.m_coder.sf_accepts x0_bad (0 : Int) (Makoto.Seq.len x0_bad))) ∨ (((1 : Int) + (MakotoPkg.m_coder.sf_field_size (Makoto.toBool (x0_layout ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) (Makoto.Seq.len x0_bad))) > (Makoto.Seq.len x0_after))))) →\n  (x0_out = (none : Option Int)) ∧ (x0_prior = x0_after)'
payload_check concrete_encodings '/(h1 /s/144 :/143 :/'
claim='∀ (x0_bad : List Int) (x0_before : List Int) (x0_after : List Int) (x0_prior : List Int) (x0_packet : List Int) (x0_layout : MakotoPkg.m_coder.T_Layout) (x0_out : Option Int) (x0_raw : Option MakotoPkg.m_coder.T_Region) (x0_text : Option MakotoPkg.m_coder.T_Region),\n  (h1 : x0_packet = ([(2 : Int), (194 : Int), (255 : Int)] : List Int)) →\n  (h2 : x0_layout = MakotoPkg.m_coder.T_Layout.v_Dense) →\n  (h3 : match x0_text with | some b0_s => ((((((0 : Int) < b0_s.f_start) ∧ ((b0_s.f_start ≤ b0_s.f_end) ∧ (b0_s.f_end ≤ (3 : Int)))) ∧ ((3 : Int) ≤ (Makoto.Seq.len x0_packet))) ∧ (MakotoPkg.m_coder.sf_accepts x0_packet b0_s.f_start b0_s.f_end)) ∧ (MakotoPkg.m_coder.sf_prefix x0_packet (0 : Int) b0_s.f_start (Makoto.toBool (x0_layout ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) (b0_s.f_end - b0_s.f_start))) | none => (((3 : Int) > (Makoto.Seq.len x0_packet)) ∨ (¬(∃ b5_n : Int, (((1 : Int) ≤ b5_n) ∧ (b5_n < (11 : Int))) ∧ ((((0 : Int) + b5_n) ≤ (3 : Int)) ∧ (MakotoPkg.m_coder.sf_text_at x0_packet (0 : Int) (3 : Int) b5_n (Makoto.toBool (x0_layout ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)))))))) →\n  (h4 : match x0_raw with | some b0_s => (((((0 : Int) < b0_s.f_start) ∧ ((b0_s.f_start ≤ b0_s.f_end) ∧ (b0_s.f_end ≤ (3 : Int)))) ∧ ((3 : Int) ≤ (Makoto.Seq.len x0_packet))) ∧ (MakotoPkg.m_coder.sf_prefix x0_packet (0 : Int) b0_s.f_start (Makoto.toBool (x0_layout = MakotoPkg.m_coder.T_Layout.v_Dense)) (b0_s.f_end - b0_s.f_start))) | none => (¬(MakotoPkg.m_coder.sf_has_prefix x0_packet (0 : Int) (3 : Int) (Makoto.toBool (x0_layout = MakotoPkg.m_coder.T_Layout.v_Dense)) (18446744073709551615 : Int) true))) →\n  (x0_text = (none : Option MakotoPkg.m_coder.T_Region)) ∧ (x0_raw = (some ({ f_start := (1 : Int), f_end := (3 : Int) } : MakotoPkg.m_coder.T_Region)))'
payload_check concrete_encodings '/f_end :=/s/(3 :/(2 :/'
claim='∀ (x0_bytes : List Int) (x0_prior : List Int) (x0_post : List Int) (x0_data : List Int) (x0_layout : MakotoPkg.m_coder.T_Layout) (x0_selector : MakotoPkg.m_coder.T_Layout) (x0_write : Option Int) (x0_read : Option MakotoPkg.m_coder.T_Region),\n  (h1 : x0_bytes = ([(240 : Int), (159 : Int), (152 : Int), (128 : Int), (0 : Int)] : List Int)) →\n  (h2 : (Makoto.Seq.len x0_post) = (14 : Int)) →\n  (h3 : x0_layout = MakotoPkg.m_coder.T_Layout.v_Compact) →\n  (h4 : x0_selector = MakotoPkg.m_coder.T_Layout.v_Compact) →\n  (h5 : x0_data = x0_post) →\n  (h6 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_post)) → (((0 : Int) ≤ (Makoto.Seq.get x0_post w0)) ∧ ((Makoto.Seq.get x0_post w0) ≤ (255 : Int))))) →\n  (h7 : match x0_write with | some b0_n => ((MakotoPkg.m_coder.sf_wrote x0_prior x0_post (1 : Int) b0_n) ∧ (MakotoPkg.m_coder.sf_bytes_after_prefix x0_post (1 : Int) b0_n (Makoto.toBool (x0_layout = MakotoPkg.m_coder.T_Layout.v_Dense)) x0_bytes)) | none => ((x0_post = x0_prior) ∧ (((1 : Int) + (MakotoPkg.m_coder.sf_field_size (Makoto.toBool (x0_layout = MakotoPkg.m_coder.T_Layout.v_Dense)) (Makoto.Seq.len x0_bytes))) > (Makoto.Seq.len x0_post)))) →\n  (h8 : match x0_read with | some b0_s => (((((1 : Int) < b0_s.f_start) ∧ ((b0_s.f_start ≤ b0_s.f_end) ∧ (b0_s.f_end ≤ (14 : Int)))) ∧ ((14 : Int) ≤ (Makoto.Seq.len x0_data))) ∧ (MakotoPkg.m_coder.sf_prefix x0_data (1 : Int) b0_s.f_start (Makoto.toBool (x0_selector = MakotoPkg.m_coder.T_Layout.v_Dense)) (b0_s.f_end - b0_s.f_start))) | none => (¬(MakotoPkg.m_coder.sf_has_prefix x0_data (1 : Int) (14 : Int) (Makoto.toBool (x0_selector = MakotoPkg.m_coder.T_Layout.v_Dense)) (18446744073709551615 : Int) true))) →\n  (x0_write = (some (14 : Int))) ∧ (x0_read = (some ({ f_start := (9 : Int), f_end := (14 : Int) } : MakotoPkg.m_coder.T_Region)))'
payload_check cases '/f_start :=/s/(9 :/(8 :/'
claim='∀ (x0_bytes : List Int) (x0_prior : List Int) (x0_post : List Int) (x0_data : List Int) (x0_layout : MakotoPkg.m_coder.T_Layout) (x0_selector : MakotoPkg.m_coder.T_Layout) (x0_write : Option Int) (x0_read : Option MakotoPkg.m_coder.T_Region),\n  (h1 : x0_bytes = ([(240 : Int), (159 : Int), (152 : Int), (128 : Int), (0 : Int)] : List Int)) →\n  (h2 : (Makoto.Seq.len x0_post) = (14 : Int)) →\n  (h3 : x0_layout = MakotoPkg.m_coder.T_Layout.v_Compact) →\n  (h4 : x0_selector = MakotoPkg.m_coder.T_Layout.v_Compact) →\n  (h5 : x0_data = x0_post) →\n  (h6 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_post)) → (((0 : Int) ≤ (Makoto.Seq.get x0_post w0)) ∧ ((Makoto.Seq.get x0_post w0) ≤ (255 : Int))))) →\n  (h7 : match x0_write with | some b0_n => (((MakotoPkg.m_coder.sf_wrote x0_prior x0_post (0 : Int) b0_n) ∧ (MakotoPkg.m_coder.sf_accepts x0_bytes (0 : Int) (Makoto.Seq.len x0_bytes))) ∧ (MakotoPkg.m_coder.sf_bytes_after_prefix x0_post (0 : Int) b0_n (Makoto.toBool (x0_layout ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) x0_bytes)) | none => ((x0_post = x0_prior) ∧ ((¬(MakotoPkg.m_coder.sf_accepts x0_bytes (0 : Int) (Makoto.Seq.len x0_bytes))) ∨ (((0 : Int) + (MakotoPkg.m_coder.sf_field_size (Makoto.toBool (x0_layout ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) (Makoto.Seq.len x0_bytes))) > (Makoto.Seq.len x0_post))))) →\n  (h8 : match x0_read with | some b0_s => ((((((0 : Int) < b0_s.f_start) ∧ ((b0_s.f_start ≤ b0_s.f_end) ∧ (b0_s.f_end ≤ (6 : Int)))) ∧ ((6 : Int) ≤ (Makoto.Seq.len x0_data))) ∧ (MakotoPkg.m_coder.sf_accepts x0_data b0_s.f_start b0_s.f_end)) ∧ (MakotoPkg.m_coder.sf_prefix x0_data (0 : Int) b0_s.f_start (Makoto.toBool (x0_selector ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) (b0_s.f_end - b0_s.f_start))) | none => (((6 : Int) > (Makoto.Seq.len x0_data)) ∨ (¬(∃ b5_n : Int, (((1 : Int) ≤ b5_n) ∧ (b5_n < (11 : Int))) ∧ ((((0 : Int) + b5_n) ≤ (6 : Int)) ∧ (MakotoPkg.m_coder.sf_text_at x0_data (0 : Int) (6 : Int) b5_n (Makoto.toBool (x0_selector ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)))))))) →\n  (x0_write = (some (6 : Int))) ∧ (x0_read = (some ({ f_start := (1 : Int), f_end := (6 : Int) } : MakotoPkg.m_coder.T_Region)))'
payload_check concrete_encodings '/(h4 /s/v_Compact/v_Fixed/'
claim='∀ (x0_bytes : List Int) (x0_prior : List Int) (x0_post : List Int) (x0_data : List Int) (x0_layout : MakotoPkg.m_coder.T_Layout) (x0_selector : MakotoPkg.m_coder.T_Layout) (x0_write : Option Int) (x0_read : Option MakotoPkg.m_coder.T_Region),\n  (h1 : x0_bytes = ([(240 : Int), (159 : Int), (152 : Int), (128 : Int), (0 : Int)] : List Int)) →\n  (h2 : (Makoto.Seq.len x0_post) = (14 : Int)) →\n  (h3 : x0_layout = MakotoPkg.m_coder.T_Layout.v_Compact) →\n  (h4 : x0_selector = MakotoPkg.m_coder.T_Layout.v_Compact) →\n  (h5 : x0_data = x0_post) →\n  (h6 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_post)) → (((0 : Int) ≤ (Makoto.Seq.get x0_post w0)) ∧ ((Makoto.Seq.get x0_post w0) ≤ (255 : Int))))) →\n  (h7 : match x0_write with | some b0_n => (((MakotoPkg.m_coder.sf_wrote x0_prior x0_post (0 : Int) b0_n) ∧ (MakotoPkg.m_coder.sf_accepts x0_bytes (0 : Int) (Makoto.Seq.len x0_bytes))) ∧ (MakotoPkg.m_coder.sf_bytes_after_prefix x0_post (0 : Int) b0_n (Makoto.toBool (x0_layout ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) x0_bytes)) | none => ((x0_post = x0_prior) ∧ ((¬(MakotoPkg.m_coder.sf_accepts x0_bytes (0 : Int) (Makoto.Seq.len x0_bytes))) ∨ (((0 : Int) + (MakotoPkg.m_coder.sf_field_size (Makoto.toBool (x0_layout ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) (Makoto.Seq.len x0_bytes))) > (Makoto.Seq.len x0_post))))) →\n  (h8 : match x0_read with | some b0_s => ((((((0 : Int) < b0_s.f_start) ∧ ((b0_s.f_start ≤ b0_s.f_end) ∧ (b0_s.f_end ≤ (5 : Int)))) ∧ ((5 : Int) ≤ (Makoto.Seq.len x0_data))) ∧ (MakotoPkg.m_coder.sf_accepts x0_data b0_s.f_start b0_s.f_end)) ∧ (MakotoPkg.m_coder.sf_prefix x0_data (0 : Int) b0_s.f_start (Makoto.toBool (x0_selector ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) (b0_s.f_end - b0_s.f_start))) | none => (((5 : Int) > (Makoto.Seq.len x0_data)) ∨ (¬(∃ b5_n : Int, (((1 : Int) ≤ b5_n) ∧ (b5_n < (11 : Int))) ∧ ((((0 : Int) + b5_n) ≤ (5 : Int)) ∧ (MakotoPkg.m_coder.sf_text_at x0_data (0 : Int) (5 : Int) b5_n (Makoto.toBool (x0_selector ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)))))))) →\n  x0_read = (none : Option MakotoPkg.m_coder.T_Region)'
payload_check concrete_encodings '/(h8 /s/(5 :/(6 :/g'

definitions='namespace MakotoPkg

inductive m_coder.T_Layout where
  | v_Fixed | v_Compact | v_Dense
deriving DecidableEq

structure m_coder.T_Number where
  f_value : Int
  f_next : Int
deriving DecidableEq

def m_coder.sf_groups (x0_value : Int) : Int :=
  if g0 : x0_value ≥ (0 : Int) then (if c1 : x0_value < (128 : Int) then (1 : Int) else ((1 : Int) + (MakotoPkg.m_coder.sf_groups (x0_value / (128 : Int))))) else (0 : Int)
termination_by (x0_value + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_coder.sf_var_bytes (x0_data : List Int) (x0_at : Int) (x0_value : Int) : Prop :=
  @dite Prop ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ (x0_value ≥ (0 : Int))) (Classical.propDecidable _) (fun g0 => @dite Prop (let b0_chain : Int := (0 : Int); let b1_chain : Int := x0_at; let b2_chain : Int := Makoto.Seq.len x0_data; if c2 : b0_chain ≤ b1_chain then (b1_chain < b2_chain) else False) (Classical.propDecidable _) (fun c1 => if c3 : x0_value < (128 : Int) then ((Makoto.Seq.get x0_data x0_at) = x0_value) else (if c4 : (Makoto.Seq.get x0_data x0_at) = ((128 : Int) + (x0_value % (128 : Int))) then (MakotoPkg.m_coder.sf_var_bytes x0_data (x0_at + (1 : Int)) (x0_value / (128 : Int))) else False)) (fun c1 => False)) (fun g0 => False)
termination_by (x0_value + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_coder.sf_le_value (x0_data : List Int) (x0_at : Int) (x0_width : Int) : Int :=
  @dite Int ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ ((((0 : Int) ≤ x0_at) ∧ ((0 : Int) ≤ x0_width)) ∧ ((x0_at + x0_width) ≤ (Makoto.Seq.len x0_data)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_width = (0 : Int) then (0 : Int) else ((Makoto.Seq.get x0_data x0_at) + ((256 : Int) * (MakotoPkg.m_coder.sf_le_value x0_data (x0_at + (1 : Int)) (x0_width - (1 : Int)))))) (fun g0 => (0 : Int))
termination_by (x0_width + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_coder.sf_prefix (x0_data : List Int) (x0_at : Int) (x0_next : Int) (x0_compact : Bool) (x0_value : Int) : Prop :=
  ((((0 : Int) ≤ x0_at) ∧ ((x0_at < x0_next) ∧ (x0_next ≤ (Makoto.Seq.len x0_data)))) ∧ (x0_value ≥ (0 : Int))) ∧ (((x0_compact = true) → ((x0_next = (x0_at + (MakotoPkg.m_coder.sf_groups x0_value))) ∧ (MakotoPkg.m_coder.sf_var_bytes x0_data x0_at x0_value))) ∧ ((¬(x0_compact = true)) → ((x0_next = (x0_at + (8 : Int))) ∧ ((MakotoPkg.m_coder.sf_le_value x0_data x0_at (8 : Int)) = x0_value))))

def m_coder.sf_low_groups (x0_data : List Int) (x0_at : Int) (x0_n : Int) : Int :=
  @dite Int ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ ((((0 : Int) ≤ x0_at) ∧ ((0 : Int) ≤ x0_n)) ∧ ((x0_at + x0_n) ≤ (Makoto.Seq.len x0_data)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_n = (0 : Int) then (0 : Int) else (((Makoto.Seq.get x0_data x0_at) % (128 : Int)) + ((128 : Int) * (MakotoPkg.m_coder.sf_low_groups x0_data (x0_at + (1 : Int)) (x0_n - (1 : Int)))))) (fun g0 => (0 : Int))
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_coder.sf_accepts_prefix (x0_data : List Int) (x0_at : Int) (x0_end : Int) (x0_n : Int) (x0_compact : Bool) (x0_limit : Int) (x0_include_child : Bool) : Prop :=
  (((if x0_compact = true then (MakotoPkg.m_coder.sf_low_groups x0_data x0_at x0_n) else (MakotoPkg.m_coder.sf_le_value x0_data x0_at x0_n)) ≤ x0_limit) ∧ ((¬(x0_include_child = true)) ∨ (((x0_at + x0_n) + (if x0_compact = true then (MakotoPkg.m_coder.sf_low_groups x0_data x0_at x0_n) else (MakotoPkg.m_coder.sf_le_value x0_data x0_at x0_n))) ≤ x0_end))) ∧ (MakotoPkg.m_coder.sf_prefix x0_data x0_at (x0_at + x0_n) x0_compact (if x0_compact = true then (MakotoPkg.m_coder.sf_low_groups x0_data x0_at x0_n) else (MakotoPkg.m_coder.sf_le_value x0_data x0_at x0_n)))

def m_coder.sf_has_prefix (x0_data : List Int) (x0_at : Int) (x0_end : Int) (x0_compact : Bool) (x0_limit : Int) (x0_include_child : Bool) : Prop :=
  (((0 : Int) ≤ x0_at) ∧ ((x0_at ≤ x0_end) ∧ (x0_end ≤ (Makoto.Seq.len x0_data)))) ∧ (∃ b4_n : Int, (((1 : Int) ≤ b4_n) ∧ (b4_n < (11 : Int))) ∧ (((x0_at + b4_n) ≤ x0_end) ∧ (MakotoPkg.m_coder.sf_accepts_prefix x0_data x0_at x0_end b4_n x0_compact x0_limit x0_include_child)))

def m_coder.sf_wrote (x0_before : List Int) (x0_after : List Int) (x0_at : Int) (x0_next : Int) : Prop :=
  ((((0 : Int) ≤ x0_at) ∧ ((x0_at ≤ x0_next) ∧ (x0_next ≤ (Makoto.Seq.len x0_after)))) ∧ ((Makoto.Seq.len x0_before) = (Makoto.Seq.len x0_after))) ∧ (∀ b4_i : Int, (((0 : Int) ≤ b4_i) ∧ (b4_i < (Makoto.Seq.len x0_before))) → (((b4_i < x0_at) ∨ (b4_i ≥ x0_next)) → ((Makoto.Seq.get x0_after b4_i) = (Makoto.Seq.get x0_before b4_i))))

structure m_coder.T_Region where
  f_tag : Int
  f_start : Int
  f_end : Int
deriving DecidableEq

def m_coder.sf_field_size (x0_compact : Bool) (x0_size : Int) : Int :=
  x0_size + (if x0_compact = true then (MakotoPkg.m_coder.sf_groups x0_size) else (8 : Int))

def m_coder.sf_bytes_after_prefix (x0_data : List Int) (x0_at : Int) (x0_end : Int) (x0_compact : Bool) (x0_bytes : List Int) : Prop :=
  ((((0 : Int) ≤ x0_at) ∧ ((x0_at ≤ (x0_end - (Makoto.Seq.len x0_bytes))) ∧ (((x0_end - (Makoto.Seq.len x0_bytes)) ≤ x0_end) ∧ (x0_end ≤ (Makoto.Seq.len x0_data))))) ∧ (MakotoPkg.m_coder.sf_prefix x0_data x0_at (x0_end - (Makoto.Seq.len x0_bytes)) x0_compact (Makoto.Seq.len x0_bytes))) ∧ ((Makoto.Seq.subrange x0_data (x0_end - (Makoto.Seq.len x0_bytes)) x0_end) = x0_bytes)

end MakotoPkg
'
defs=$(printf '%s' "$definitions" | tagged definitions)
claim='∀ (x0_bytes : List Int) (x0_prior : List Int) (x0_post : List Int) (x0_data : List Int) (x0_layout : MakotoPkg.m_coder.T_Layout) (x0_selector : MakotoPkg.m_coder.T_Layout) (x0_write : Option Int) (x0_read : Option MakotoPkg.m_coder.T_Region),\n  (h1 : x0_bytes = ([(8 : Int), (0 : Int)] : List Int)) →\n  (h2 : (Makoto.Seq.len x0_post) = (14 : Int)) →\n  (h3 : x0_layout = MakotoPkg.m_coder.T_Layout.v_Compact) →\n  (h4 : x0_selector = MakotoPkg.m_coder.T_Layout.v_Compact) →\n  (h5 : x0_data = x0_post) →\n  (h6 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_post)) → (((0 : Int) ≤ (Makoto.Seq.get x0_post w0)) ∧ ((Makoto.Seq.get x0_post w0) ≤ (255 : Int))))) →\n  (h7 : match x0_write with | some b0_n => ((((MakotoPkg.m_coder.sf_wrote x0_prior x0_post (0 : Int) b0_n) ∧ ((0 : Int) < b0_n)) ∧ ((Makoto.Seq.get x0_post (0 : Int)) = (if true = true then (1 : Int) else (0 : Int)))) ∧ (((true = true) → (MakotoPkg.m_coder.sf_bytes_after_prefix x0_post ((0 : Int) + (1 : Int)) b0_n (Makoto.toBool (x0_layout ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) x0_bytes)) ∧ ((¬(true = true)) → (((Makoto.Seq.len x0_bytes) = (0 : Int)) ∧ (b0_n = ((0 : Int) + (1 : Int))))))) | none => ((x0_post = x0_prior) ∧ (((true = true) → ((((0 : Int) + (1 : Int)) + (MakotoPkg.m_coder.sf_field_size (Makoto.toBool (x0_layout ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) (Makoto.Seq.len x0_bytes))) > (Makoto.Seq.len x0_post))) ∧ ((¬(true = true)) → (((Makoto.Seq.len x0_bytes) ≠ (0 : Int)) ∨ ((0 : Int) ≥ (Makoto.Seq.len x0_post))))))) →\n  (h8 : match x0_read with | some b0_s => (((((((0 : Int) < b0_s.f_start) ∧ ((b0_s.f_start ≤ b0_s.f_end) ∧ (b0_s.f_end ≤ (4 : Int)))) ∧ ((4 : Int) ≤ (Makoto.Seq.len x0_data))) ∧ (b0_s.f_tag ≤ (1 : Int))) ∧ (b0_s.f_tag = (Makoto.Seq.get x0_data (0 : Int)))) ∧ (((b0_s.f_tag = (0 : Int)) → ((b0_s.f_start = ((0 : Int) + (1 : Int))) ∧ (b0_s.f_end = b0_s.f_start))) ∧ ((¬(b0_s.f_tag = (0 : Int))) → (MakotoPkg.m_coder.sf_prefix x0_data ((0 : Int) + (1 : Int)) b0_s.f_start (Makoto.toBool (x0_selector ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) (b0_s.f_end - b0_s.f_start))))) | none => (((((4 : Int) > (Makoto.Seq.len x0_data)) ∨ ((0 : Int) ≥ (4 : Int))) ∨ ((Makoto.Seq.get x0_data (0 : Int)) > (1 : Int))) ∨ (((Makoto.Seq.get x0_data (0 : Int)) ≠ (0 : Int)) ∧ (¬(MakotoPkg.m_coder.sf_has_prefix x0_data ((0 : Int) + (1 : Int)) (4 : Int) (Makoto.toBool (x0_selector ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) (18446744073709551615 : Int) true))))) →\n  x0_read = (some ({ f_tag := (1 : Int), f_start := (2 : Int), f_end := (4 : Int) } : MakotoPkg.m_coder.T_Region))'
relation "$claim" concrete_encodings
test_archive shortened-grounded-read 1
claim='∀ (x0_bytes : List Int) (x0_prior : List Int) (x0_post : List Int) (x0_data : List Int) (x0_layout : MakotoPkg.m_coder.T_Layout) (x0_selector : MakotoPkg.m_coder.T_Layout) (x0_write : Option Int) (x0_read : Option MakotoPkg.m_coder.T_Region),\n  (h1 : x0_bytes = ([(8 : Int), (0 : Int)] : List Int)) →\n  (h2 : (Makoto.Seq.len x0_post) = (14 : Int)) →\n  (h3 : x0_layout = MakotoPkg.m_coder.T_Layout.v_Compact) →\n  (h4 : x0_selector = MakotoPkg.m_coder.T_Layout.v_Compact) →\n  (h5 : x0_data = x0_post) →\n  (h6 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_post)) → (((0 : Int) ≤ (Makoto.Seq.get x0_post w0)) ∧ ((Makoto.Seq.get x0_post w0) ≤ (255 : Int))))) →\n  (h7 : match x0_write with | some b0_n => ((((MakotoPkg.m_coder.sf_wrote x0_prior x0_post (0 : Int) b0_n) ∧ ((0 : Int) < b0_n)) ∧ ((Makoto.Seq.get x0_post (0 : Int)) = (if false = true then (1 : Int) else (0 : Int)))) ∧ (MakotoPkg.m_coder.sf_bytes_after_prefix x0_post ((0 : Int) + (1 : Int)) b0_n (Makoto.toBool (x0_layout ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) x0_bytes)) | none => ((x0_post = x0_prior) ∧ ((((0 : Int) + (1 : Int)) + (MakotoPkg.m_coder.sf_field_size (Makoto.toBool (x0_layout ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) (Makoto.Seq.len x0_bytes))) > (Makoto.Seq.len x0_post)))) →\n  (h8 : match x0_read with | some b0_s => (((((((0 : Int) < b0_s.f_start) ∧ ((b0_s.f_start ≤ b0_s.f_end) ∧ (b0_s.f_end ≤ (4 : Int)))) ∧ ((4 : Int) ≤ (Makoto.Seq.len x0_data))) ∧ (b0_s.f_tag ≤ (1 : Int))) ∧ (b0_s.f_tag = (Makoto.Seq.get x0_data (0 : Int)))) ∧ (MakotoPkg.m_coder.sf_prefix x0_data ((0 : Int) + (1 : Int)) b0_s.f_start (Makoto.toBool (x0_selector ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) (b0_s.f_end - b0_s.f_start))) | none => (((((4 : Int) > (Makoto.Seq.len x0_data)) ∨ ((0 : Int) ≥ (4 : Int))) ∨ ((Makoto.Seq.get x0_data (0 : Int)) > (1 : Int))) ∨ (¬(MakotoPkg.m_coder.sf_has_prefix x0_data ((0 : Int) + (1 : Int)) (4 : Int) (Makoto.toBool (x0_selector ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) (18446744073709551615 : Int) true)))) →\n  (x0_write = (some (4 : Int))) ∧ (x0_read = (some ({ f_tag := (0 : Int), f_start := (2 : Int), f_end := (4 : Int) } : MakotoPkg.m_coder.T_Region)))'
payload_check concrete_encodings '/f_tag :=/s/f_start := (2/f_start := (1/'
claim='∀ (x0_bytes : List Int) (x0_prior : List Int) (x0_post : List Int) (x0_data : List Int) (x0_layout : MakotoPkg.m_coder.T_Layout) (x0_selector : MakotoPkg.m_coder.T_Layout) (x0_write : Option Int) (x0_read : Option MakotoPkg.m_coder.T_Region),\n  (h1 : x0_bytes = ([(8 : Int), (0 : Int)] : List Int)) →\n  (h2 : (Makoto.Seq.len x0_post) = (14 : Int)) →\n  (h3 : x0_layout = MakotoPkg.m_coder.T_Layout.v_Compact) →\n  (h4 : x0_selector = MakotoPkg.m_coder.T_Layout.v_Compact) →\n  (h5 : x0_data = x0_post) →\n  (h6 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_post)) → (((0 : Int) ≤ (Makoto.Seq.get x0_post w0)) ∧ ((Makoto.Seq.get x0_post w0) ≤ (255 : Int))))) →\n  (h7 : match x0_write with | some b0_n => ((((MakotoPkg.m_coder.sf_wrote x0_prior x0_post (0 : Int) b0_n) ∧ ((0 : Int) < b0_n)) ∧ ((Makoto.Seq.get x0_post (0 : Int)) = (if true = true then (1 : Int) else (0 : Int)))) ∧ (MakotoPkg.m_coder.sf_bytes_after_prefix x0_post ((0 : Int) + (1 : Int)) b0_n (Makoto.toBool (x0_layout ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) x0_bytes)) | none => ((x0_post = x0_prior) ∧ ((((0 : Int) + (1 : Int)) + (MakotoPkg.m_coder.sf_field_size (Makoto.toBool (x0_layout ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) (Makoto.Seq.len x0_bytes))) > (Makoto.Seq.len x0_post)))) →\n  (((x0_write = (some (4 : Int))) ∧ ((Makoto.Seq.get x0_data (0 : Int)) = (1 : Int))) ∧ ((Makoto.Seq.get x0_data (1 : Int)) = (2 : Int))) ∧ ((Makoto.Seq.get x0_data (2 : Int)) = (8 : Int))'
payload_check concrete_encodings '/x0_write =/s/(8 :/(9 :/'
echo 'Literal payload, capacity, constructor pair and record controls passed.'

# Include the two impossible tails followed by every exact exponent.
# These multiples are 0, 3 and 6.
stride='∀ (x0_pos : Int) (x0_at : Int) (x0_n : Int) (x0_shift : Int),\n  (h1 : ((0 : Int) ≤ x0_shift) ∧ (x0_shift ≤ (4294967295 : Int))) →\n  (h2 : x0_shift = ((x0_pos - x0_at) * (3 : Int))) →\n  (h3 : x0_shift ≤ (6 : Int)) →\n  (h4 : x0_n = (127 : Int)) →\n  ((0 : Int) ≤ (x0_n * (Makoto.pow2 x0_shift))) ∧ ((x0_n * (Makoto.pow2 x0_shift)) ≤ (18446744073709551615 : Int))'
stride_steps='["bounds","integer_relations","bounds","bounds","bounds"]'
stride_rows='[[1],[1],[1],[1],[1]]'
component_slot "$stride" "$stride_steps" "$stride_rows" 3 finite_range
mode="archive-replay-v57"
test_archive prior-stride 1
mode="archive-replay-v58"
test_archive exact-stride 0
for change in 's/127 :/18446744073709551615 :/' 's/(3 :/(2 :/' 's/(6 :/(5 :/' 's/(6 :/(64 :/' 's/≤ x0_shift/≤ x0_pos/' 's/(x0_pos - x0_at)/(x0_pos * x0_at)/' 's/pow2 x0_shift/pow2 x0_pos/g';do
    bad=$(printf '%s\n' "$stride" | sed "$change")
    [ "$bad" != "$stride" ]
    component_slot "$bad" "$stride_steps" "$stride_rows" 3 finite_range
    test_archive changed-stride 1
done
component_slot "$stride" '["integer_relations","bounds","bounds","bounds","bounds"]' "$stride_rows" 3 finite_range
test_archive exchanged-stride-tails 1
component_slot "$stride" '["bounds","integer_relations","bounds","bounds"]' '[[1],[1],[1],[1]]' 3 finite_range
test_archive absent-stride 1
component_slot "$stride" "$stride_steps" '[[1],[1],[1],[1],[0]]' 3 finite_range
test_archive zero-stride 1
component_slot "$stride" "$stride_steps" "$stride_rows" 3 cases
test_archive changed-stride-selector 1

nested_slot() {
    if [ "$2" = cases ];then
        component_slot "$1" '["concrete_encodings"]' "$3" 3 cases
    else
        relation "$1" "$2" "$3"
    fi
}
nested_check() {
    nested_slot "$claim" "$1" '[[1]]'
    mode="archive-replay-v57"
    test_archive prior-nested 1
    mode="archive-replay-v58"
    test_archive checked-nested 0
    bad=$(printf '%b' "$claim" | sed "$2")
    [ "$bad" != "$(printf '%b' "$claim")" ]
    bad=$(printf '%s\n' "$bad" | awk 'NR>1 {printf "\\n"} { printf "%s", $0 }')
    nested_slot "$bad" "$1" '[[1]]'
    test_archive corrupt-nested 1
    nested_slot "$claim" "$1" '[[0]]'
    test_archive zero-nested 1
    nested_slot "$claim" "$1" '[[1],[1]]'
    test_archive extra-nested 1
    if [ "$1" = cases ]; then
        component_slot "$claim" '["grounded"]' '[[1]]' 3 cases
        test_archive changed-nested-component 1
        component_slot "$claim" '["concrete_encodings","concrete_encodings"]' '[[1],[1]]' 3 cases
        test_archive extra-nested-component 1
        relation "$claim" concrete_encodings
    elif [ "$1" = grounded ]; then
        relation "$claim" concrete_encodings
    else
        relation "$claim" grounded
    fi
    test_archive changed-nested-selector 1
}

definitions='namespace MakotoPkg

inductive m_coder.T_Layout where
  | v_Fixed | v_Compact | v_Dense
deriving DecidableEq

structure m_coder.T_Number where
  f_value : Int
  f_next : Int
deriving DecidableEq

def m_coder.sf_groups (x0_value : Int) : Int :=
  if g0 : x0_value ≥ (0 : Int) then (if c1 : x0_value < (128 : Int) then (1 : Int) else ((1 : Int) + (MakotoPkg.m_coder.sf_groups (x0_value / (128 : Int))))) else (0 : Int)
termination_by (x0_value + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_coder.sf_var_bytes (x0_data : List Int) (x0_at : Int) (x0_value : Int) : Prop :=
  @dite Prop ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ (x0_value ≥ (0 : Int))) (Classical.propDecidable _) (fun g0 => @dite Prop (let b0_chain : Int := (0 : Int); let b1_chain : Int := x0_at; let b2_chain : Int := Makoto.Seq.len x0_data; if c2 : b0_chain ≤ b1_chain then (b1_chain < b2_chain) else False) (Classical.propDecidable _) (fun c1 => if c3 : x0_value < (128 : Int) then ((Makoto.Seq.get x0_data x0_at) = x0_value) else (if c4 : (Makoto.Seq.get x0_data x0_at) = ((128 : Int) + (x0_value % (128 : Int))) then (MakotoPkg.m_coder.sf_var_bytes x0_data (x0_at + (1 : Int)) (x0_value / (128 : Int))) else False)) (fun c1 => False)) (fun g0 => False)
termination_by (x0_value + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_coder.sf_le_value (x0_data : List Int) (x0_at : Int) (x0_width : Int) : Int :=
  @dite Int ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ ((((0 : Int) ≤ x0_at) ∧ ((0 : Int) ≤ x0_width)) ∧ ((x0_at + x0_width) ≤ (Makoto.Seq.len x0_data)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_width = (0 : Int) then (0 : Int) else ((Makoto.Seq.get x0_data x0_at) + ((256 : Int) * (MakotoPkg.m_coder.sf_le_value x0_data (x0_at + (1 : Int)) (x0_width - (1 : Int)))))) (fun g0 => (0 : Int))
termination_by (x0_width + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_coder.sf_prefix (x0_data : List Int) (x0_at : Int) (x0_next : Int) (x0_compact : Bool) (x0_value : Int) : Prop :=
  ((((0 : Int) ≤ x0_at) ∧ ((x0_at < x0_next) ∧ (x0_next ≤ (Makoto.Seq.len x0_data)))) ∧ (x0_value ≥ (0 : Int))) ∧ (((x0_compact = true) → ((x0_next = (x0_at + (MakotoPkg.m_coder.sf_groups x0_value))) ∧ (MakotoPkg.m_coder.sf_var_bytes x0_data x0_at x0_value))) ∧ ((¬(x0_compact = true)) → ((x0_next = (x0_at + (8 : Int))) ∧ ((MakotoPkg.m_coder.sf_le_value x0_data x0_at (8 : Int)) = x0_value))))

def m_coder.sf_low_groups (x0_data : List Int) (x0_at : Int) (x0_n : Int) : Int :=
  @dite Int ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ ((((0 : Int) ≤ x0_at) ∧ ((0 : Int) ≤ x0_n)) ∧ ((x0_at + x0_n) ≤ (Makoto.Seq.len x0_data)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_n = (0 : Int) then (0 : Int) else (((Makoto.Seq.get x0_data x0_at) % (128 : Int)) + ((128 : Int) * (MakotoPkg.m_coder.sf_low_groups x0_data (x0_at + (1 : Int)) (x0_n - (1 : Int)))))) (fun g0 => (0 : Int))
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_coder.sf_accepts_prefix (x0_data : List Int) (x0_at : Int) (x0_end : Int) (x0_n : Int) (x0_compact : Bool) (x0_limit : Int) (x0_include_child : Bool) : Prop :=
  (((if x0_compact = true then (MakotoPkg.m_coder.sf_low_groups x0_data x0_at x0_n) else (MakotoPkg.m_coder.sf_le_value x0_data x0_at x0_n)) ≤ x0_limit) ∧ ((¬(x0_include_child = true)) ∨ (((x0_at + x0_n) + (if x0_compact = true then (MakotoPkg.m_coder.sf_low_groups x0_data x0_at x0_n) else (MakotoPkg.m_coder.sf_le_value x0_data x0_at x0_n))) ≤ x0_end))) ∧ (MakotoPkg.m_coder.sf_prefix x0_data x0_at (x0_at + x0_n) x0_compact (if x0_compact = true then (MakotoPkg.m_coder.sf_low_groups x0_data x0_at x0_n) else (MakotoPkg.m_coder.sf_le_value x0_data x0_at x0_n)))

def m_coder.sf_has_prefix (x0_data : List Int) (x0_at : Int) (x0_end : Int) (x0_compact : Bool) (x0_limit : Int) (x0_include_child : Bool) : Prop :=
  (((0 : Int) ≤ x0_at) ∧ ((x0_at ≤ x0_end) ∧ (x0_end ≤ (Makoto.Seq.len x0_data)))) ∧ (∃ b4_n : Int, (((1 : Int) ≤ b4_n) ∧ (b4_n < (11 : Int))) ∧ (((x0_at + b4_n) ≤ x0_end) ∧ (MakotoPkg.m_coder.sf_accepts_prefix x0_data x0_at x0_end b4_n x0_compact x0_limit x0_include_child)))

def m_coder.sf_wrote (x0_before : List Int) (x0_after : List Int) (x0_at : Int) (x0_next : Int) : Prop :=
  ((((0 : Int) ≤ x0_at) ∧ ((x0_at ≤ x0_next) ∧ (x0_next ≤ (Makoto.Seq.len x0_after)))) ∧ ((Makoto.Seq.len x0_before) = (Makoto.Seq.len x0_after))) ∧ (∀ b4_i : Int, (((0 : Int) ≤ b4_i) ∧ (b4_i < (Makoto.Seq.len x0_before))) → (((b4_i < x0_at) ∨ (b4_i ≥ x0_next)) → ((Makoto.Seq.get x0_after b4_i) = (Makoto.Seq.get x0_before b4_i))))

structure m_coder.T_Region where
  f_tag : Int
  f_start : Int
  f_end : Int
deriving DecidableEq

def m_coder.sf_field_size (x0_compact : Bool) (x0_size : Int) : Int :=
  x0_size + (if x0_compact = true then (MakotoPkg.m_coder.sf_groups x0_size) else (8 : Int))

def m_coder.sf_bytes_after_prefix (x0_data : List Int) (x0_at : Int) (x0_end : Int) (x0_compact : Bool) (x0_bytes : List Int) : Prop :=
  ((((0 : Int) ≤ x0_at) ∧ ((x0_at ≤ (x0_end - (Makoto.Seq.len x0_bytes))) ∧ (((x0_end - (Makoto.Seq.len x0_bytes)) ≤ x0_end) ∧ (x0_end ≤ (Makoto.Seq.len x0_data))))) ∧ (MakotoPkg.m_coder.sf_prefix x0_data x0_at (x0_end - (Makoto.Seq.len x0_bytes)) x0_compact (Makoto.Seq.len x0_bytes))) ∧ ((Makoto.Seq.subrange x0_data (x0_end - (Makoto.Seq.len x0_bytes)) x0_end) = x0_bytes)

end MakotoPkg
'
defs=$(printf '%s' "$definitions" | tagged definitions)
claim='∀ (x0_bytes : List Int) (x0_prior : List Int) (x0_post : List Int) (x0_data : List Int) (x0_layout : MakotoPkg.m_coder.T_Layout) (x0_selector : MakotoPkg.m_coder.T_Layout) (x0_write : Option Int) (x0_read : Option MakotoPkg.m_coder.T_Region) (x0_bad : List Int) (x0_small : List Int) (x0_short : Option MakotoPkg.m_coder.T_Region) (x0_failure : Option Int),\n  (h1 : x0_bytes = ([(8 : Int), (0 : Int)] : List Int)) →\n  (h2 : (Makoto.Seq.len x0_post) = (12 : Int)) →\n  (h3 : x0_layout = MakotoPkg.m_coder.T_Layout.v_Compact) →\n  (h4 : x0_selector = MakotoPkg.m_coder.T_Layout.v_Fixed) →\n  (h5 : x0_data = x0_post) →\n  (h6 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_post)) → (((0 : Int) ≤ (Makoto.Seq.get x0_post w0)) ∧ ((Makoto.Seq.get x0_post w0) ≤ (255 : Int))))) →\n  (h7 : x0_bad = ([(255 : Int), (0 : Int)] : List Int)) →\n  (h8 : (Makoto.Seq.len x0_small) = (Makoto.Seq.len x0_data)) →\n  (h9 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_small)) → (((0 : Int) ≤ (Makoto.Seq.get x0_small w0)) ∧ ((Makoto.Seq.get x0_small w0) ≤ (255 : Int))))) →\n  (h10 : match x0_write with | some b0_n => ((((MakotoPkg.m_coder.sf_wrote x0_prior x0_post (0 : Int) b0_n) ∧ ((0 : Int) < b0_n)) ∧ ((Makoto.Seq.get x0_post (0 : Int)) = (if true = true then (1 : Int) else (0 : Int)))) ∧ (MakotoPkg.m_coder.sf_bytes_after_prefix x0_post ((0 : Int) + (1 : Int)) b0_n (Makoto.toBool (x0_layout ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) x0_bytes)) | none => ((x0_post = x0_prior) ∧ ((((0 : Int) + (1 : Int)) + (MakotoPkg.m_coder.sf_field_size (Makoto.toBool (x0_layout ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) (Makoto.Seq.len x0_bytes))) > (Makoto.Seq.len x0_post)))) →\n  (h11 : match x0_read with | some b0_s => (((((((0 : Int) < b0_s.f_start) ∧ ((b0_s.f_start ≤ b0_s.f_end) ∧ (b0_s.f_end ≤ (2 : Int)))) ∧ ((2 : Int) ≤ (Makoto.Seq.len x0_bad))) ∧ (b0_s.f_tag ≤ (1 : Int))) ∧ (b0_s.f_tag = (Makoto.Seq.get x0_bad (0 : Int)))) ∧ (((b0_s.f_tag = (0 : Int)) → ((b0_s.f_start = ((0 : Int) + (1 : Int))) ∧ (b0_s.f_end = b0_s.f_start))) ∧ ((¬(b0_s.f_tag = (0 : Int))) → (MakotoPkg.m_coder.sf_prefix x0_bad ((0 : Int) + (1 : Int)) b0_s.f_start (Makoto.toBool (x0_layout ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) (b0_s.f_end - b0_s.f_start))))) | none => (((((2 : Int) > (Makoto.Seq.len x0_bad)) ∨ ((0 : Int) ≥ (2 : Int))) ∨ ((Makoto.Seq.get x0_bad (0 : Int)) > (1 : Int))) ∨ (((Makoto.Seq.get x0_bad (0 : Int)) ≠ (0 : Int)) ∧ (¬(MakotoPkg.m_coder.sf_has_prefix x0_bad ((0 : Int) + (1 : Int)) (2 : Int) (Makoto.toBool (x0_layout ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) (18446744073709551615 : Int) true))))) →\n  (h12 : match x0_short with | some b0_s => (((((((0 : Int) < b0_s.f_start) ∧ ((b0_s.f_start ≤ b0_s.f_end) ∧ (b0_s.f_end ≤ (3 : Int)))) ∧ ((3 : Int) ≤ (Makoto.Seq.len x0_data))) ∧ (b0_s.f_tag ≤ (1 : Int))) ∧ (b0_s.f_tag = (Makoto.Seq.get x0_data (0 : Int)))) ∧ (MakotoPkg.m_coder.sf_prefix x0_data ((0 : Int) + (1 : Int)) b0_s.f_start (Makoto.toBool (x0_layout ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) (b0_s.f_end - b0_s.f_start))) | none => (((((3 : Int) > (Makoto.Seq.len x0_data)) ∨ ((0 : Int) ≥ (3 : Int))) ∨ ((Makoto.Seq.get x0_data (0 : Int)) > (1 : Int))) ∨ (¬(MakotoPkg.m_coder.sf_has_prefix x0_data ((0 : Int) + (1 : Int)) (3 : Int) (Makoto.toBool (x0_layout ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) (18446744073709551615 : Int) true)))) →\n  (h13 : match x0_failure with | some b0_n => ((((MakotoPkg.m_coder.sf_wrote x0_data x0_small (6 : Int) b0_n) ∧ ((6 : Int) < b0_n)) ∧ ((Makoto.Seq.get x0_small (6 : Int)) = (if false = true then (1 : Int) else (0 : Int)))) ∧ (MakotoPkg.m_coder.sf_bytes_after_prefix x0_small ((6 : Int) + (1 : Int)) b0_n (Makoto.toBool (x0_selector ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) x0_bytes)) | none => ((x0_small = x0_data) ∧ ((((6 : Int) + (1 : Int)) + (MakotoPkg.m_coder.sf_field_size (Makoto.toBool (x0_selector ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) (Makoto.Seq.len x0_bytes))) > (Makoto.Seq.len x0_small)))) →\n  (((x0_read = (none : Option MakotoPkg.m_coder.T_Region)) ∧ (x0_short = (none : Option MakotoPkg.m_coder.T_Region))) ∧ (x0_failure = (none : Option Int))) ∧ (x0_small = x0_data)'
nested_check concrete_encodings '/(h7 /s/(255 :/(0 :/'
claim='∀ (x0_raw : List Int) (x0_prior : List Int) (x0_post : List Int) (x0_data : List Int) (x0_layout : MakotoPkg.m_coder.T_Layout) (x0_write : Option Int),\n  (h1 : x0_raw = (List.replicate (16384 : Nat) (97 : Int))) →\n  (h2 : (Makoto.Seq.len x0_post) = (16386 : Int)) →\n  (h3 : x0_layout = MakotoPkg.m_coder.T_Layout.v_Compact) →\n  (h4 : (Makoto.Seq.len x0_prior) = (Makoto.Seq.len x0_post)) →\n  (h5 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_post)) → (((0 : Int) ≤ (Makoto.Seq.get x0_post w0)) ∧ ((Makoto.Seq.get x0_post w0) ≤ (255 : Int))))) →\n  (h6 : match x0_write with | some b0_n => ((MakotoPkg.m_coder.sf_wrote x0_prior x0_post (1 : Int) b0_n) ∧ (MakotoPkg.m_coder.sf_bytes_after_prefix x0_post (1 : Int) b0_n (Makoto.toBool (x0_layout ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) x0_raw)) | none => ((x0_post = x0_prior) ∧ (((1 : Int) + (MakotoPkg.m_coder.sf_field_size (Makoto.toBool (x0_layout ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) (Makoto.Seq.len x0_raw))) > (Makoto.Seq.len x0_post)))) →\n  (x0_write = (none : Option Int)) ∧ (x0_post = x0_prior)'
nested_check concrete_encodings '/(h2 /s/16386 :/16388 :/'
claim='∀ (x0_raw : List Int) (x0_prior : List Int) (x0_post : List Int) (x0_data : List Int) (x0_layout : MakotoPkg.m_coder.T_Layout) (x0_write : Option Int),\n  (h1 : x0_raw = (List.replicate (16384 : Nat) (97 : Int))) →\n  (h2 : (Makoto.Seq.len x0_post) = (16386 : Int)) →\n  (h3 : x0_layout = MakotoPkg.m_coder.T_Layout.v_Compact) →\n  (h4 : (Makoto.Seq.len x0_prior) = (Makoto.Seq.len x0_post)) →\n  (h5 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_post)) → (((0 : Int) ≤ (Makoto.Seq.get x0_post w0)) ∧ ((Makoto.Seq.get x0_post w0) ≤ (255 : Int))))) →\n  (h6 : match x0_write with | some b0_n => (((MakotoPkg.m_coder.sf_wrote x0_prior x0_post (0 : Int) b0_n) ∧ ((((0 : Int) + (if x0_layout = MakotoPkg.m_coder.T_Layout.v_Fixed then (8 : Int) else (1 : Int))) ≤ (16384 : Int)) ∧ ((16384 : Int) ≤ (Makoto.Seq.len x0_prior)))) ∧ (MakotoPkg.m_coder.sf_bytes_after_prefix x0_post (0 : Int) b0_n (Makoto.toBool (x0_layout ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) (Makoto.Seq.subrange x0_prior ((0 : Int) + (if x0_layout = MakotoPkg.m_coder.T_Layout.v_Fixed then (8 : Int) else (1 : Int))) (16384 : Int)))) | none => ((x0_post = x0_prior) ∧ ((((16384 : Int) > (Makoto.Seq.len x0_post)) ∨ (((0 : Int) + (if x0_layout = MakotoPkg.m_coder.T_Layout.v_Fixed then (8 : Int) else (1 : Int))) > (16384 : Int))) ∨ (((0 : Int) + (MakotoPkg.m_coder.sf_field_size (Makoto.toBool (x0_layout ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) (((16384 : Int) - (0 : Int)) - (if x0_layout = MakotoPkg.m_coder.T_Layout.v_Fixed then (8 : Int) else (1 : Int))))) > (Makoto.Seq.len x0_post))))) →\n  x0_write = (some (16385 : Int))'
nested_check concrete_encodings '/(h3 /s/v_Compact/v_Fixed/'
claim='∀ (x0_raw : List Int) (x0_prior : List Int) (x0_post : List Int) (x0_data : List Int) (x0_layout : MakotoPkg.m_coder.T_Layout) (x0_write : Option Int),\n  (h1 : x0_raw = (List.replicate (16384 : Nat) (97 : Int))) →\n  (h2 : (Makoto.Seq.len x0_post) = (16388 : Int)) →\n  (h3 : x0_layout = MakotoPkg.m_coder.T_Layout.v_Compact) →\n  (h4 : (Makoto.Seq.len x0_prior) = (Makoto.Seq.len x0_post)) →\n  (h5 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_post)) → (((0 : Int) ≤ (Makoto.Seq.get x0_post w0)) ∧ ((Makoto.Seq.get x0_post w0) ≤ (255 : Int))))) →\n  (h6 : match x0_write with | some b0_n => ((MakotoPkg.m_coder.sf_wrote x0_prior x0_post (1 : Int) b0_n) ∧ (MakotoPkg.m_coder.sf_bytes_after_prefix x0_post (1 : Int) b0_n (Makoto.toBool (x0_layout ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) x0_raw)) | none => ((x0_post = x0_prior) ∧ (((1 : Int) + (MakotoPkg.m_coder.sf_field_size (Makoto.toBool (x0_layout ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) (Makoto.Seq.len x0_raw))) > (Makoto.Seq.len x0_post)))) →\n  x0_write = (some (16388 : Int))'
nested_check concrete_encodings '/x0_write =/s/16388 :/16387 :/'

definitions='namespace MakotoPkg

inductive m_coder.T_Layout where
  | v_Fixed | v_Compact | v_Dense
deriving DecidableEq

structure m_coder.T_Number where
  f_value : Int
  f_next : Int
deriving DecidableEq

def m_coder.sf_groups (x0_value : Int) : Int :=
  if g0 : x0_value ≥ (0 : Int) then (if c1 : x0_value < (128 : Int) then (1 : Int) else ((1 : Int) + (MakotoPkg.m_coder.sf_groups (x0_value / (128 : Int))))) else (0 : Int)
termination_by (x0_value + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_coder.sf_var_bytes (x0_data : List Int) (x0_at : Int) (x0_value : Int) : Prop :=
  @dite Prop ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ (x0_value ≥ (0 : Int))) (Classical.propDecidable _) (fun g0 => @dite Prop (let b0_chain : Int := (0 : Int); let b1_chain : Int := x0_at; let b2_chain : Int := Makoto.Seq.len x0_data; if c2 : b0_chain ≤ b1_chain then (b1_chain < b2_chain) else False) (Classical.propDecidable _) (fun c1 => if c3 : x0_value < (128 : Int) then ((Makoto.Seq.get x0_data x0_at) = x0_value) else (if c4 : (Makoto.Seq.get x0_data x0_at) = ((128 : Int) + (x0_value % (128 : Int))) then (MakotoPkg.m_coder.sf_var_bytes x0_data (x0_at + (1 : Int)) (x0_value / (128 : Int))) else False)) (fun c1 => False)) (fun g0 => False)
termination_by (x0_value + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_coder.sf_le_value (x0_data : List Int) (x0_at : Int) (x0_width : Int) : Int :=
  @dite Int ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ ((((0 : Int) ≤ x0_at) ∧ ((0 : Int) ≤ x0_width)) ∧ ((x0_at + x0_width) ≤ (Makoto.Seq.len x0_data)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_width = (0 : Int) then (0 : Int) else ((Makoto.Seq.get x0_data x0_at) + ((256 : Int) * (MakotoPkg.m_coder.sf_le_value x0_data (x0_at + (1 : Int)) (x0_width - (1 : Int)))))) (fun g0 => (0 : Int))
termination_by (x0_width + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_coder.sf_prefix (x0_data : List Int) (x0_at : Int) (x0_next : Int) (x0_compact : Bool) (x0_value : Int) : Prop :=
  ((((0 : Int) ≤ x0_at) ∧ ((x0_at < x0_next) ∧ (x0_next ≤ (Makoto.Seq.len x0_data)))) ∧ (x0_value ≥ (0 : Int))) ∧ (((x0_compact = true) → ((x0_next = (x0_at + (MakotoPkg.m_coder.sf_groups x0_value))) ∧ (MakotoPkg.m_coder.sf_var_bytes x0_data x0_at x0_value))) ∧ ((¬(x0_compact = true)) → ((x0_next = (x0_at + (8 : Int))) ∧ ((MakotoPkg.m_coder.sf_le_value x0_data x0_at (8 : Int)) = x0_value))))

def m_coder.sf_low_groups (x0_data : List Int) (x0_at : Int) (x0_n : Int) : Int :=
  @dite Int ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ ((((0 : Int) ≤ x0_at) ∧ ((0 : Int) ≤ x0_n)) ∧ ((x0_at + x0_n) ≤ (Makoto.Seq.len x0_data)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_n = (0 : Int) then (0 : Int) else (((Makoto.Seq.get x0_data x0_at) % (128 : Int)) + ((128 : Int) * (MakotoPkg.m_coder.sf_low_groups x0_data (x0_at + (1 : Int)) (x0_n - (1 : Int)))))) (fun g0 => (0 : Int))
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_coder.sf_accepts_prefix (x0_data : List Int) (x0_at : Int) (x0_end : Int) (x0_n : Int) (x0_compact : Bool) (x0_limit : Int) (x0_include_child : Bool) : Prop :=
  (((if x0_compact = true then (MakotoPkg.m_coder.sf_low_groups x0_data x0_at x0_n) else (MakotoPkg.m_coder.sf_le_value x0_data x0_at x0_n)) ≤ x0_limit) ∧ ((¬(x0_include_child = true)) ∨ (((x0_at + x0_n) + (if x0_compact = true then (MakotoPkg.m_coder.sf_low_groups x0_data x0_at x0_n) else (MakotoPkg.m_coder.sf_le_value x0_data x0_at x0_n))) ≤ x0_end))) ∧ (MakotoPkg.m_coder.sf_prefix x0_data x0_at (x0_at + x0_n) x0_compact (if x0_compact = true then (MakotoPkg.m_coder.sf_low_groups x0_data x0_at x0_n) else (MakotoPkg.m_coder.sf_le_value x0_data x0_at x0_n)))

def m_coder.sf_has_prefix (x0_data : List Int) (x0_at : Int) (x0_end : Int) (x0_compact : Bool) (x0_limit : Int) (x0_include_child : Bool) : Prop :=
  (((0 : Int) ≤ x0_at) ∧ ((x0_at ≤ x0_end) ∧ (x0_end ≤ (Makoto.Seq.len x0_data)))) ∧ (∃ b4_n : Int, (((1 : Int) ≤ b4_n) ∧ (b4_n < (11 : Int))) ∧ (((x0_at + b4_n) ≤ x0_end) ∧ (MakotoPkg.m_coder.sf_accepts_prefix x0_data x0_at x0_end b4_n x0_compact x0_limit x0_include_child)))

def m_coder.sf_wrote (x0_before : List Int) (x0_after : List Int) (x0_at : Int) (x0_next : Int) : Prop :=
  ((((0 : Int) ≤ x0_at) ∧ ((x0_at ≤ x0_next) ∧ (x0_next ≤ (Makoto.Seq.len x0_after)))) ∧ ((Makoto.Seq.len x0_before) = (Makoto.Seq.len x0_after))) ∧ (∀ b4_i : Int, (((0 : Int) ≤ b4_i) ∧ (b4_i < (Makoto.Seq.len x0_before))) → (((b4_i < x0_at) ∨ (b4_i ≥ x0_next)) → ((Makoto.Seq.get x0_after b4_i) = (Makoto.Seq.get x0_before b4_i))))

structure m_coder.T_Region where
  f_start : Int
  f_end : Int
deriving DecidableEq

def m_coder.sf_field_size (x0_compact : Bool) (x0_size : Int) : Int :=
  x0_size + (if x0_compact = true then (MakotoPkg.m_coder.sf_groups x0_size) else (8 : Int))

def m_coder.sf_bytes_after_prefix (x0_data : List Int) (x0_at : Int) (x0_end : Int) (x0_compact : Bool) (x0_bytes : List Int) : Prop :=
  ((((0 : Int) ≤ x0_at) ∧ ((x0_at ≤ (x0_end - (Makoto.Seq.len x0_bytes))) ∧ (((x0_end - (Makoto.Seq.len x0_bytes)) ≤ x0_end) ∧ (x0_end ≤ (Makoto.Seq.len x0_data))))) ∧ (MakotoPkg.m_coder.sf_prefix x0_data x0_at (x0_end - (Makoto.Seq.len x0_bytes)) x0_compact (Makoto.Seq.len x0_bytes))) ∧ ((Makoto.Seq.subrange x0_data (x0_end - (Makoto.Seq.len x0_bytes)) x0_end) = x0_bytes)

end MakotoPkg
'
defs=$(printf '%s' "$definitions" | tagged definitions)
claim='∀ (x0_raw : List Int) (x0_prior : List Int) (x0_middle : List Int) (x0_child : List Int) (x0_post : List Int) (x0_layout : MakotoPkg.m_coder.T_Layout) (x0_selector : MakotoPkg.m_coder.T_Layout) (x0_write : Option Int) (x0_patch : Option Int) (x0_a : Option MakotoPkg.m_coder.T_Region) (x0_b : Option MakotoPkg.m_coder.T_Region),\n  (h1 : x0_raw = (List.replicate (128 : Nat) (200 : Int))) →\n  (h2 : (Makoto.Seq.len x0_post) = (133 : Int)) →\n  (h3 : x0_layout = MakotoPkg.m_coder.T_Layout.v_Compact) →\n  (h4 : x0_selector = MakotoPkg.m_coder.T_Layout.v_Dense) →\n  (h5 : (Makoto.Seq.len x0_middle) = (Makoto.Seq.len x0_post)) →\n  (h6 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_post)) → (((0 : Int) ≤ (Makoto.Seq.get x0_post w0)) ∧ ((Makoto.Seq.get x0_post w0) ≤ (255 : Int))))) →\n  (h7 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_middle)) → (((0 : Int) ≤ (Makoto.Seq.get x0_middle w0)) ∧ ((Makoto.Seq.get x0_middle w0) ≤ (255 : Int))))) →\n  (h8 : x0_child = x0_middle) →\n  (h9 : match x0_write with | some b0_n => ((MakotoPkg.m_coder.sf_wrote x0_prior x0_middle (2 : Int) b0_n) ∧ (MakotoPkg.m_coder.sf_bytes_after_prefix x0_middle (2 : Int) b0_n (Makoto.toBool (x0_layout ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) x0_raw)) | none => ((x0_middle = x0_prior) ∧ (((2 : Int) + (MakotoPkg.m_coder.sf_field_size (Makoto.toBool (x0_layout ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) (Makoto.Seq.len x0_raw))) > (Makoto.Seq.len x0_middle)))) →\n  (h10 : match x0_patch with | some b0_n => (((MakotoPkg.m_coder.sf_wrote x0_child x0_post (1 : Int) b0_n) ∧ ((((1 : Int) + (if x0_layout = MakotoPkg.m_coder.T_Layout.v_Fixed then (8 : Int) else (1 : Int))) ≤ (132 : Int)) ∧ ((132 : Int) ≤ (Makoto.Seq.len x0_child)))) ∧ (MakotoPkg.m_coder.sf_bytes_after_prefix x0_post (1 : Int) b0_n (Makoto.toBool (x0_layout ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) (Makoto.Seq.subrange x0_child ((1 : Int) + (if x0_layout = MakotoPkg.m_coder.T_Layout.v_Fixed then (8 : Int) else (1 : Int))) (132 : Int)))) | none => ((x0_post = x0_child) ∧ ((((132 : Int) > (Makoto.Seq.len x0_post)) ∨ (((1 : Int) + (if x0_layout = MakotoPkg.m_coder.T_Layout.v_Fixed then (8 : Int) else (1 : Int))) > (132 : Int))) ∨ (((1 : Int) + (MakotoPkg.m_coder.sf_field_size (Makoto.toBool (x0_layout ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) (((132 : Int) - (1 : Int)) - (if x0_layout = MakotoPkg.m_coder.T_Layout.v_Fixed then (8 : Int) else (1 : Int))))) > (Makoto.Seq.len x0_post))))) →\n  (((((Makoto.Seq.get x0_post (1 : Int)) = (130 : Int)) ∧ ((Makoto.Seq.get x0_post (2 : Int)) = (1 : Int))) ∧ ((Makoto.Seq.get x0_post (3 : Int)) = (128 : Int))) ∧ ((Makoto.Seq.get x0_post (4 : Int)) = (1 : Int))) ∧ ((Makoto.Seq.get x0_post (132 : Int)) = (200 : Int))'
nested_check concrete_encodings 's/= (130 :/= (128 :/'
claim='∀ (x0_raw : List Int) (x0_prior : List Int) (x0_middle : List Int) (x0_child : List Int) (x0_post : List Int) (x0_layout : MakotoPkg.m_coder.T_Layout) (x0_selector : MakotoPkg.m_coder.T_Layout) (x0_write : Option Int) (x0_patch : Option Int) (x0_a : Option MakotoPkg.m_coder.T_Region) (x0_b : Option MakotoPkg.m_coder.T_Region),\n  (h1 : x0_raw = (List.replicate (128 : Nat) (200 : Int))) →\n  (h2 : (Makoto.Seq.len x0_post) = (133 : Int)) →\n  (h3 : x0_layout = MakotoPkg.m_coder.T_Layout.v_Compact) →\n  (h4 : x0_selector = MakotoPkg.m_coder.T_Layout.v_Dense) →\n  (h5 : (Makoto.Seq.len x0_middle) = (Makoto.Seq.len x0_post)) →\n  (h6 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_post)) → (((0 : Int) ≤ (Makoto.Seq.get x0_post w0)) ∧ ((Makoto.Seq.get x0_post w0) ≤ (255 : Int))))) →\n  (h7 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_middle)) → (((0 : Int) ≤ (Makoto.Seq.get x0_middle w0)) ∧ ((Makoto.Seq.get x0_middle w0) ≤ (255 : Int))))) →\n  (h8 : x0_child = x0_middle) →\n  (h9 : match x0_write with | some b0_n => ((MakotoPkg.m_coder.sf_wrote x0_prior x0_middle (2 : Int) b0_n) ∧ (MakotoPkg.m_coder.sf_bytes_after_prefix x0_middle (2 : Int) b0_n (Makoto.toBool (x0_layout ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) x0_raw)) | none => ((x0_middle = x0_prior) ∧ (((2 : Int) + (MakotoPkg.m_coder.sf_field_size (Makoto.toBool (x0_layout ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) (Makoto.Seq.len x0_raw))) > (Makoto.Seq.len x0_middle)))) →\n  (h10 : match x0_patch with | some b0_n => (((MakotoPkg.m_coder.sf_wrote x0_child x0_post (1 : Int) b0_n) ∧ ((((1 : Int) + (if x0_layout = MakotoPkg.m_coder.T_Layout.v_Fixed then (8 : Int) else (1 : Int))) ≤ (132 : Int)) ∧ ((132 : Int) ≤ (Makoto.Seq.len x0_child)))) ∧ (MakotoPkg.m_coder.sf_bytes_after_prefix x0_post (1 : Int) b0_n (Makoto.toBool (x0_layout ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) (Makoto.Seq.subrange x0_child ((1 : Int) + (if x0_layout = MakotoPkg.m_coder.T_Layout.v_Fixed then (8 : Int) else (1 : Int))) (132 : Int)))) | none => ((x0_post = x0_child) ∧ ((((132 : Int) > (Makoto.Seq.len x0_post)) ∨ (((1 : Int) + (if x0_layout = MakotoPkg.m_coder.T_Layout.v_Fixed then (8 : Int) else (1 : Int))) > (132 : Int))) ∨ (((1 : Int) + (MakotoPkg.m_coder.sf_field_size (Makoto.toBool (x0_layout ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) (((132 : Int) - (1 : Int)) - (if x0_layout = MakotoPkg.m_coder.T_Layout.v_Fixed then (8 : Int) else (1 : Int))))) > (Makoto.Seq.len x0_post))))) →\n  (h11 : match x0_a with | some b0_s => (((((1 : Int) < b0_s.f_start) ∧ ((b0_s.f_start ≤ b0_s.f_end) ∧ (b0_s.f_end ≤ (133 : Int)))) ∧ ((133 : Int) ≤ (Makoto.Seq.len x0_post))) ∧ (MakotoPkg.m_coder.sf_prefix x0_post (1 : Int) b0_s.f_start (Makoto.toBool (x0_selector ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) (b0_s.f_end - b0_s.f_start))) | none => (¬(MakotoPkg.m_coder.sf_has_prefix x0_post (1 : Int) (133 : Int) (Makoto.toBool (x0_selector ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) (18446744073709551615 : Int) true))) →\n  (h12 : match x0_b with | some b0_s => (((((3 : Int) < b0_s.f_start) ∧ ((b0_s.f_start ≤ b0_s.f_end) ∧ (b0_s.f_end ≤ (133 : Int)))) ∧ ((133 : Int) ≤ (Makoto.Seq.len x0_post))) ∧ (MakotoPkg.m_coder.sf_prefix x0_post (3 : Int) b0_s.f_start (Makoto.toBool (x0_selector ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) (b0_s.f_end - b0_s.f_start))) | none => (¬(MakotoPkg.m_coder.sf_has_prefix x0_post (3 : Int) (133 : Int) (Makoto.toBool (x0_selector ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) (18446744073709551615 : Int) true))) →\n  (x0_a = (some ({ f_start := (3 : Int), f_end := (133 : Int) } : MakotoPkg.m_coder.T_Region))) ∧ (x0_b = (some ({ f_start := (5 : Int), f_end := (133 : Int) } : MakotoPkg.m_coder.T_Region)))'
nested_check cases 's/f_start := (5/f_start := (4/'
echo 'Finite stride, tagged failure and nested payload controls passed.'

view_slot() {
    case "$2" in
        present) component_slot "$1" '["relational","bounds"]' "$3" 3 case_components ;;
        missing) component_slot "$1" '["integer_relations","bounds"]' "$3" 3 case_components ;;
        inverted) component_slot "$1" '["concrete_encodings"]' "$3" 3 inverted_cases ;;
        *) relation "$1" "$2" "$3" ;;
    esac
}
view_check() {
    case "$1" in
        present|missing) view_rows='[[1],[1]]'; view_zero='[[1],[0]]' ;;
        *) view_rows='[[1]]'; view_zero='[[0]]' ;;
    esac
    view_slot "$claim" "$1" "$view_rows"
    mode="archive-replay-v58"
    test_archive prior-view 1
    mode="archive-replay-v59"
    test_archive exact-view 0
    bad=$(printf '%b' "$claim" | sed "$2")
    [ "$bad" != "$(printf '%b' "$claim")" ]
    bad=$(printf '%s\n' "$bad" | awk 'NR>1 {printf "\\n"} { printf "%s", $0 }')
    view_slot "$bad" "$1" "$view_rows"
    test_archive changed-view 1
    view_slot "$claim" "$1" "$view_zero"
    test_archive zero-view 1
    view_slot "$claim" "$1" '[[1],[1],[1]]'
    test_archive extra-view 1
    case "$1" in
        present) view_slot "$claim" missing "$view_rows" ;;
        missing) view_slot "$claim" present "$view_rows" ;;
        inverted) component_slot "$claim" '["concrete_encodings"]' "$view_rows" 3 cases ;;
        grounded) view_slot "$claim" inverted "$view_rows" ;;
        *) view_slot "$claim" grounded "$view_rows" ;;
    esac
    test_archive changed-view-selector 1
}

definitions='namespace MakotoPkg

inductive m_coder.T_Layout where
  | v_Fixed | v_Compact | v_Dense
deriving DecidableEq

structure m_coder.T_View where
  f_start : Int
  f_layout : MakotoPkg.m_coder.T_Layout
deriving DecidableEq

def m_coder.sf_nibble (x0_word : Int) : Int :=
  Makoto.bxor (64 : Nat) false (x0_word / (16 : Int)) (Makoto.Seq.get ([(0 : Int), (9051005139383707209 : Int), (18102010278767414418 : Int), (9704381199536204507 : Int), (7257036000092981153 : Int), (1814259000023245288 : Int), (11493583972846619443 : Int), (16292555063049989498 : Int), (14514072000185962306 : Int), (13040162471224305931 : Int), (3628518000046490576 : Int), (5746791986423309721 : Int), (12527462061959317731 : Int), (15006518869663149738 : Int), (6263731030979658865 : Int), (3131865515489829432 : Int)] : List Int) (Makoto.band (64 : Nat) false x0_word (15 : Int)))

def m_coder.sf_step (x0_previous : Int) (x0_byte : Int) : Int :=
  (18446744073709551615 : Int) - (MakotoPkg.m_coder.sf_nibble (MakotoPkg.m_coder.sf_nibble (Makoto.bxor (64 : Nat) false ((18446744073709551615 : Int) - x0_previous) x0_byte)))

def m_coder.sf_checksum (x0_data : List Int) (x0_start : Int) (x0_end : Int) : Int :=
  @dite Int ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ (((0 : Int) ≤ x0_start) ∧ ((x0_start ≤ x0_end) ∧ (x0_end ≤ (Makoto.Seq.len x0_data))))) (Classical.propDecidable _) (fun g0 => if c1 : x0_end = x0_start then (0 : Int) else (MakotoPkg.m_coder.sf_step (MakotoPkg.m_coder.sf_checksum x0_data x0_start (x0_end - (1 : Int))) (Makoto.Seq.get x0_data (x0_end - (1 : Int))))) (fun g0 => (0 : Int))
termination_by ((x0_end - x0_start) + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_coder.sf_offset (x0_layout : MakotoPkg.m_coder.T_Layout) (x0_alignment : Int) : Int :=
  if (x0_alignment = (0 : Int)) ∨ ((Makoto.band (64 : Nat) false x0_alignment ((x0_alignment - (1 : Int)) % (18446744073709551616 : Int))) ≠ (0 : Int)) then (0 : Int) else (if (x0_layout = MakotoPkg.m_coder.T_Layout.v_Dense) ∨ (x0_alignment ≤ (8 : Int)) then (40 : Int) else (if x0_alignment = (16 : Int) then (48 : Int) else (if x0_alignment = (32 : Int) then (64 : Int) else x0_alignment)))

def m_coder.sf_word (x0_data : List Int) (x0_at : Int) (x0_count : Int) : Int :=
  @dite Int ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ ((((0 : Int) ≤ x0_at) ∧ (((0 : Int) ≤ x0_count) ∧ (x0_count ≤ (8 : Int)))) ∧ ((x0_at + x0_count) ≤ (Makoto.Seq.len x0_data)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_count = (0 : Int) then (0 : Int) else (let b3_last : Int := x0_count - (1 : Int); Makoto.bor (64 : Nat) false (MakotoPkg.m_coder.sf_word x0_data x0_at b3_last) (((Makoto.Seq.get x0_data (x0_at + b3_last)) * (Makoto.pow2 (b3_last * (8 : Int)))) % (18446744073709551616 : Int)))) (fun g0 => (0 : Int))
termination_by (x0_count + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_coder.sf_magic (x0_data : List Int) : Prop :=
  ((((((Makoto.Seq.len x0_data) ≥ (40 : Int)) ∧ ((Makoto.Seq.get x0_data (0 : Int)) = (78 : Int))) ∧ ((Makoto.Seq.get x0_data (1 : Int)) = (82 : Int))) ∧ ((Makoto.Seq.get x0_data (2 : Int)) = (84 : Int))) ∧ ((Makoto.Seq.get x0_data (3 : Int)) = (48 : Int))) ∧ ((Makoto.Seq.get x0_data (4 : Int)) = (0 : Int))

def m_coder.sf_declared (x0_data : List Int) : MakotoPkg.m_coder.T_Layout :=
  if (Makoto.Seq.get x0_data (5 : Int)) = (1 : Int) then MakotoPkg.m_coder.T_Layout.v_Dense else (if (Makoto.Seq.get x0_data (39 : Int)) = (2 : Int) then MakotoPkg.m_coder.T_Layout.v_Compact else MakotoPkg.m_coder.T_Layout.v_Fixed)

def m_coder.sf_bounded_metadata (x0_data : List Int) (x0_schema : List Int) (x0_maximum : Int) : Prop :=
  (((((((Makoto.Seq.len x0_data) ≥ (40 : Int)) ∧ ((Makoto.Seq.len x0_schema) = (16 : Int))) ∧ (MakotoPkg.m_coder.sf_magic x0_data)) ∧ ((Makoto.Seq.get x0_data (22 : Int)) = (0 : Int))) ∧ ((((Makoto.Seq.get x0_data (5 : Int)) = (0 : Int)) ∧ (((Makoto.Seq.get x0_data (39 : Int)) = (0 : Int)) ∨ ((Makoto.Seq.get x0_data (39 : Int)) = (2 : Int)))) ∨ (((Makoto.Seq.get x0_data (5 : Int)) = (1 : Int)) ∧ ((Makoto.Seq.get x0_data (39 : Int)) = (0 : Int))))) ∧ (∀ b0_i : Int, (((0 : Int) ≤ b0_i) ∧ (b0_i < (16 : Int))) → ((Makoto.Seq.get x0_data ((6 : Int) + b0_i)) = (Makoto.Seq.get x0_schema b0_i)))) ∧ ((MakotoPkg.m_coder.sf_word x0_data (23 : Int) (8 : Int)) ≤ x0_maximum)

def m_coder.sf_metadata (x0_data : List Int) (x0_schema : List Int) : Prop :=
  MakotoPkg.m_coder.sf_bounded_metadata x0_data x0_schema (67108864 : Int)

def m_coder.sf_fits (x0_cap : Int) (x0_schema_len : Int) (x0_start : Int) (x0_used : Int) : Prop :=
  ((x0_schema_len = (16 : Int)) ∧ (((40 : Int) ≤ x0_start) ∧ ((x0_start ≤ x0_used) ∧ (x0_used ≤ x0_cap)))) ∧ ((x0_used - x0_start) ≤ (67108864 : Int))

def m_coder.sf_padded (x0_data : List Int) (x0_start : Int) : Prop :=
  (((40 : Int) ≤ x0_start) ∧ (x0_start ≤ (Makoto.Seq.len x0_data))) ∧ (∀ b3_i : Int, (((40 : Int) ≤ b3_i) ∧ (b3_i < x0_start)) → ((Makoto.Seq.get x0_data b3_i) = (0 : Int)))

def m_coder.sf_valid (x0_data : List Int) (x0_used : Int) (x0_schema : List Int) (x0_alignment : Int) : Prop :=
  ((((x0_used < (40 : Int)) ∨ (x0_used > (Makoto.Seq.len x0_data))) ∨ (¬(MakotoPkg.m_coder.sf_metadata x0_data x0_schema))) → False) ∧ ((¬(((x0_used < (40 : Int)) ∨ (x0_used > (Makoto.Seq.len x0_data))) ∨ (¬(MakotoPkg.m_coder.sf_metadata x0_data x0_schema)))) → ((((((40 : Int) ≤ (MakotoPkg.m_coder.sf_offset (MakotoPkg.m_coder.sf_declared x0_data) x0_alignment)) ∧ ((MakotoPkg.m_coder.sf_offset (MakotoPkg.m_coder.sf_declared x0_data) x0_alignment) ≤ x0_used)) ∧ ((MakotoPkg.m_coder.sf_word x0_data (23 : Int) (8 : Int)) = (x0_used - (MakotoPkg.m_coder.sf_offset (MakotoPkg.m_coder.sf_declared x0_data) x0_alignment)))) ∧ (MakotoPkg.m_coder.sf_padded x0_data (MakotoPkg.m_coder.sf_offset (MakotoPkg.m_coder.sf_declared x0_data) x0_alignment))) ∧ ((MakotoPkg.m_coder.sf_word x0_data (31 : Int) (8 : Int)) = (MakotoPkg.m_coder.sf_checksum x0_data (MakotoPkg.m_coder.sf_offset (MakotoPkg.m_coder.sf_declared x0_data) x0_alignment) x0_used))))

def m_coder.sf_wrote (x0_before : List Int) (x0_after : List Int) (x0_at : Int) (x0_next : Int) : Prop :=
  ((((0 : Int) ≤ x0_at) ∧ ((x0_at ≤ x0_next) ∧ (x0_next ≤ (Makoto.Seq.len x0_after)))) ∧ ((Makoto.Seq.len x0_before) = (Makoto.Seq.len x0_after))) ∧ (∀ b4_i : Int, (((0 : Int) ≤ b4_i) ∧ (b4_i < (Makoto.Seq.len x0_before))) → (((b4_i < x0_at) ∨ (b4_i ≥ x0_next)) → ((Makoto.Seq.get x0_after b4_i) = (Makoto.Seq.get x0_before b4_i))))

end MakotoPkg
'
defs=$(printf '%s' "$definitions" | tagged definitions)
claim='∀ (x0_prior : List Int) (x0_post : List Int) (x0_alias : List Int) (x0_data : List Int) (x0_mode : MakotoPkg.m_coder.T_Layout) (x0_schema : List Int) (x0_other : List Int) (x0_write : Option Int) (x0_finish : Option Int) (x0_read : Option MakotoPkg.m_coder.T_View),\n  (h1 : x0_alias = x0_post) →\n  (h2 : x0_mode = MakotoPkg.m_coder.T_Layout.v_Compact) →\n  (h3 : x0_finish = x0_write) →\n  (h4 : x0_finish = (some (51 : Int))) →\n  (h5 : match x0_write with | some b0_n => ((((((((((((((40 : Int) + (3 : Int)) ≤ b0_n) ∧ (b0_n ≤ (Makoto.Seq.len x0_post))) ∧ ((Makoto.Seq.len x0_schema) = (16 : Int))) ∧ ((3 : Int) ≤ (Makoto.Seq.len x0_data))) ∧ ((3 : Int) ≤ (67108864 : Int))) ∧ (b0_n = ((MakotoPkg.m_coder.sf_offset x0_mode (16 : Int)) + (3 : Int)))) ∧ (MakotoPkg.m_coder.sf_valid x0_post b0_n x0_schema (16 : Int))) ∧ ((MakotoPkg.m_coder.sf_declared x0_post) = x0_mode)) ∧ (MakotoPkg.m_coder.sf_wrote x0_prior x0_post (0 : Int) b0_n)) ∧ (∀ b4_j : Int, (((0 : Int) ≤ b4_j) ∧ (b4_j < (3 : Int))) → ((Makoto.Seq.get x0_post ((MakotoPkg.m_coder.sf_offset x0_mode (16 : Int)) + b4_j)) = (Makoto.Seq.get x0_data b4_j)))) ∧ (∀ b5_j : Int, (((0 : Int) ≤ b5_j) ∧ (b5_j < (8 : Int))) → ((Makoto.Seq.get x0_post ((23 : Int) + b5_j)) = (((3 : Int) / (Makoto.pow2 (b5_j * (8 : Int)))) % (256 : Int))))) ∧ (∀ b6_j : Int, (((0 : Int) ≤ b6_j) ∧ (b6_j < (8 : Int))) → ((Makoto.Seq.get x0_post ((31 : Int) + b6_j)) = (((MakotoPkg.m_coder.sf_checksum x0_data (0 : Int) (3 : Int)) / (Makoto.pow2 (b6_j * (8 : Int)))) % (256 : Int))))) | none => ((x0_post = x0_prior) ∧ (((3 : Int) > (Makoto.Seq.len x0_data)) ∨ (¬(MakotoPkg.m_coder.sf_fits (Makoto.Seq.len x0_post) (Makoto.Seq.len x0_schema) (MakotoPkg.m_coder.sf_offset x0_mode (16 : Int)) ((MakotoPkg.m_coder.sf_offset x0_mode (16 : Int)) + (3 : Int))))))) →\n  (h6 : match x0_read with | some b0_f => (((((((((40 : Int) ≤ b0_f.f_start) ∧ (b0_f.f_start ≤ (51 : Int))) ∧ ((51 : Int) ≤ (Makoto.Seq.len x0_alias))) ∧ ((Makoto.Seq.len x0_schema) = (16 : Int))) ∧ (((51 : Int) - b0_f.f_start) ≤ (67108864 : Int))) ∧ (MakotoPkg.m_coder.sf_valid x0_alias (51 : Int) x0_schema (16 : Int))) ∧ (b0_f.f_layout = (MakotoPkg.m_coder.sf_declared x0_alias))) ∧ (b0_f.f_start = (MakotoPkg.m_coder.sf_offset b0_f.f_layout (16 : Int)))) | none => (¬(MakotoPkg.m_coder.sf_valid x0_alias (51 : Int) x0_schema (16 : Int)))) →\n  x0_read = (some ({ f_start := (48 : Int), f_layout := MakotoPkg.m_coder.T_Layout.v_Compact } : MakotoPkg.m_coder.T_View))'
view_check concrete_encodings 's/f_start := (48/f_start := (40/'
claim='∀ (x0_prior : List Int) (x0_post : List Int) (x0_alias : List Int) (x0_data : List Int) (x0_mode : MakotoPkg.m_coder.T_Layout) (x0_schema : List Int) (x0_other : List Int) (x0_write : Option Int) (x0_finish : Option Int) (x0_read : Option MakotoPkg.m_coder.T_View),\n  (h1 : x0_alias = x0_post) →\n  (h2 : x0_mode = MakotoPkg.m_coder.T_Layout.v_Fixed) →\n  (h3 : x0_finish = x0_write) →\n  (h4 : x0_finish = (some (51 : Int))) →\n  (h5 : match x0_write with | some b0_n => ((((((((((((((40 : Int) + (3 : Int)) ≤ b0_n) ∧ (b0_n ≤ (Makoto.Seq.len x0_post))) ∧ ((Makoto.Seq.len x0_schema) = (16 : Int))) ∧ ((3 : Int) ≤ (Makoto.Seq.len x0_data))) ∧ ((3 : Int) ≤ (67108864 : Int))) ∧ (b0_n = ((MakotoPkg.m_coder.sf_offset x0_mode (16 : Int)) + (3 : Int)))) ∧ (MakotoPkg.m_coder.sf_valid x0_post b0_n x0_schema (16 : Int))) ∧ ((MakotoPkg.m_coder.sf_declared x0_post) = x0_mode)) ∧ (MakotoPkg.m_coder.sf_wrote x0_prior x0_post (0 : Int) b0_n)) ∧ (∀ b4_j : Int, (((0 : Int) ≤ b4_j) ∧ (b4_j < (3 : Int))) → ((Makoto.Seq.get x0_post ((MakotoPkg.m_coder.sf_offset x0_mode (16 : Int)) + b4_j)) = (Makoto.Seq.get x0_data b4_j)))) ∧ (∀ b5_j : Int, (((0 : Int) ≤ b5_j) ∧ (b5_j < (8 : Int))) → ((Makoto.Seq.get x0_post ((23 : Int) + b5_j)) = (((3 : Int) / (Makoto.pow2 (b5_j * (8 : Int)))) % (256 : Int))))) ∧ (∀ b6_j : Int, (((0 : Int) ≤ b6_j) ∧ (b6_j < (8 : Int))) → ((Makoto.Seq.get x0_post ((31 : Int) + b6_j)) = (((MakotoPkg.m_coder.sf_checksum x0_data (0 : Int) (3 : Int)) / (Makoto.pow2 (b6_j * (8 : Int)))) % (256 : Int))))) | none => ((x0_post = x0_prior) ∧ (((3 : Int) > (Makoto.Seq.len x0_data)) ∨ (¬(MakotoPkg.m_coder.sf_fits (Makoto.Seq.len x0_post) (Makoto.Seq.len x0_schema) (MakotoPkg.m_coder.sf_offset x0_mode (16 : Int)) ((MakotoPkg.m_coder.sf_offset x0_mode (16 : Int)) + (3 : Int))))))) →\n  (h6 : match x0_read with | some b0_f => (((((((((40 : Int) ≤ b0_f.f_start) ∧ (b0_f.f_start ≤ (51 : Int))) ∧ ((51 : Int) ≤ (Makoto.Seq.len x0_alias))) ∧ ((Makoto.Seq.len x0_schema) = (16 : Int))) ∧ (((51 : Int) - b0_f.f_start) ≤ (67108864 : Int))) ∧ (MakotoPkg.m_coder.sf_valid x0_alias (51 : Int) x0_schema (16 : Int))) ∧ (b0_f.f_layout = (MakotoPkg.m_coder.sf_declared x0_alias))) ∧ (b0_f.f_start = (MakotoPkg.m_coder.sf_offset b0_f.f_layout (16 : Int)))) | none => (¬(MakotoPkg.m_coder.sf_valid x0_alias (51 : Int) x0_schema (16 : Int)))) →\n  x0_read = (some ({ f_start := (48 : Int), f_layout := MakotoPkg.m_coder.T_Layout.v_Fixed } : MakotoPkg.m_coder.T_View))'
view_check present 's/f_start := (48/f_start := (40/'
claim='∀ (x0_prior : List Int) (x0_post : List Int) (x0_alias : List Int) (x0_data : List Int) (x0_mode : MakotoPkg.m_coder.T_Layout) (x0_schema : List Int) (x0_other : List Int) (x0_write : Option Int) (x0_finish : Option Int) (x0_read : Option MakotoPkg.m_coder.T_View),\n  (h1 : x0_alias = x0_post) →\n  (h2 : x0_mode = MakotoPkg.m_coder.T_Layout.v_Dense) →\n  (h3 : x0_finish = x0_write) →\n  (h4 : x0_finish = (some (43 : Int))) →\n  (h5 : match x0_write with | some b0_n => ((((((((((((((40 : Int) + (3 : Int)) ≤ b0_n) ∧ (b0_n ≤ (Makoto.Seq.len x0_post))) ∧ ((Makoto.Seq.len x0_schema) = (16 : Int))) ∧ ((3 : Int) ≤ (Makoto.Seq.len x0_data))) ∧ ((3 : Int) ≤ (67108864 : Int))) ∧ (b0_n = ((MakotoPkg.m_coder.sf_offset x0_mode (16 : Int)) + (3 : Int)))) ∧ (MakotoPkg.m_coder.sf_valid x0_post b0_n x0_schema (16 : Int))) ∧ ((MakotoPkg.m_coder.sf_declared x0_post) = x0_mode)) ∧ (MakotoPkg.m_coder.sf_wrote x0_prior x0_post (0 : Int) b0_n)) ∧ (∀ b4_j : Int, (((0 : Int) ≤ b4_j) ∧ (b4_j < (3 : Int))) → ((Makoto.Seq.get x0_post ((MakotoPkg.m_coder.sf_offset x0_mode (16 : Int)) + b4_j)) = (Makoto.Seq.get x0_data b4_j)))) ∧ (∀ b5_j : Int, (((0 : Int) ≤ b5_j) ∧ (b5_j < (8 : Int))) → ((Makoto.Seq.get x0_post ((23 : Int) + b5_j)) = (((3 : Int) / (Makoto.pow2 (b5_j * (8 : Int)))) % (256 : Int))))) ∧ (∀ b6_j : Int, (((0 : Int) ≤ b6_j) ∧ (b6_j < (8 : Int))) → ((Makoto.Seq.get x0_post ((31 : Int) + b6_j)) = (((MakotoPkg.m_coder.sf_checksum x0_data (0 : Int) (3 : Int)) / (Makoto.pow2 (b6_j * (8 : Int)))) % (256 : Int))))) | none => ((x0_post = x0_prior) ∧ (((3 : Int) > (Makoto.Seq.len x0_data)) ∨ (¬(MakotoPkg.m_coder.sf_fits (Makoto.Seq.len x0_post) (Makoto.Seq.len x0_schema) (MakotoPkg.m_coder.sf_offset x0_mode (16 : Int)) ((MakotoPkg.m_coder.sf_offset x0_mode (16 : Int)) + (3 : Int))))))) →\n  (h6 : match x0_read with | some b0_f => (((((((((40 : Int) ≤ b0_f.f_start) ∧ (b0_f.f_start ≤ (43 : Int))) ∧ ((43 : Int) ≤ (Makoto.Seq.len x0_alias))) ∧ ((Makoto.Seq.len x0_schema) = (16 : Int))) ∧ (((43 : Int) - b0_f.f_start) ≤ (67108864 : Int))) ∧ (MakotoPkg.m_coder.sf_valid x0_alias (43 : Int) x0_schema (16 : Int))) ∧ (b0_f.f_layout = (MakotoPkg.m_coder.sf_declared x0_alias))) ∧ (b0_f.f_start = (MakotoPkg.m_coder.sf_offset b0_f.f_layout (16 : Int)))) | none => (¬(MakotoPkg.m_coder.sf_valid x0_alias (43 : Int) x0_schema (16 : Int)))) →\n  match x0_read with | some b0_f => ((b0_f.f_start = (40 : Int)) ∧ (b0_f.f_layout = MakotoPkg.m_coder.T_Layout.v_Dense)) | none => False'
view_check concrete_encodings 's/none => False/none => True/'
claim='∀ (x0_prior : List Int) (x0_post : List Int) (x0_alias : List Int) (x0_data : List Int) (x0_mode : MakotoPkg.m_coder.T_Layout) (x0_schema : List Int) (x0_other : List Int) (x0_write : Option Int) (x0_finish : Option Int) (x0_read : Option MakotoPkg.m_coder.T_View),\n  (h1 : x0_alias = x0_post) →\n  (h2 : x0_mode = MakotoPkg.m_coder.T_Layout.v_Fixed) →\n  (h3 : x0_finish = x0_write) →\n  (h4 : x0_finish = (some (51 : Int))) →\n  (h5 : x0_schema = (List.replicate (16 : Nat) (5 : Int))) →\n  (h6 : x0_other = (List.replicate (16 : Nat) (8 : Int))) →\n  (h7 : match x0_write with | some b0_n => ((((((((((((((40 : Int) + (3 : Int)) ≤ b0_n) ∧ (b0_n ≤ (Makoto.Seq.len x0_post))) ∧ ((Makoto.Seq.len x0_schema) = (16 : Int))) ∧ ((3 : Int) ≤ (Makoto.Seq.len x0_data))) ∧ ((3 : Int) ≤ (67108864 : Int))) ∧ (b0_n = ((MakotoPkg.m_coder.sf_offset x0_mode (16 : Int)) + (3 : Int)))) ∧ (MakotoPkg.m_coder.sf_valid x0_post b0_n x0_schema (16 : Int))) ∧ ((MakotoPkg.m_coder.sf_declared x0_post) = x0_mode)) ∧ (MakotoPkg.m_coder.sf_wrote x0_prior x0_post (0 : Int) b0_n)) ∧ (∀ b4_j : Int, (((0 : Int) ≤ b4_j) ∧ (b4_j < (3 : Int))) → ((Makoto.Seq.get x0_post ((MakotoPkg.m_coder.sf_offset x0_mode (16 : Int)) + b4_j)) = (Makoto.Seq.get x0_data b4_j)))) ∧ (∀ b5_j : Int, (((0 : Int) ≤ b5_j) ∧ (b5_j < (8 : Int))) → ((Makoto.Seq.get x0_post ((23 : Int) + b5_j)) = (((3 : Int) / (Makoto.pow2 (b5_j * (8 : Int)))) % (256 : Int))))) ∧ (∀ b6_j : Int, (((0 : Int) ≤ b6_j) ∧ (b6_j < (8 : Int))) → ((Makoto.Seq.get x0_post ((31 : Int) + b6_j)) = (((MakotoPkg.m_coder.sf_checksum x0_data (0 : Int) (3 : Int)) / (Makoto.pow2 (b6_j * (8 : Int)))) % (256 : Int))))) | none => ((x0_post = x0_prior) ∧ (((3 : Int) > (Makoto.Seq.len x0_data)) ∨ (¬(MakotoPkg.m_coder.sf_fits (Makoto.Seq.len x0_post) (Makoto.Seq.len x0_schema) (MakotoPkg.m_coder.sf_offset x0_mode (16 : Int)) ((MakotoPkg.m_coder.sf_offset x0_mode (16 : Int)) + (3 : Int))))))) →\n  (h8 : match x0_read with | some b0_f => (((((((((40 : Int) ≤ b0_f.f_start) ∧ (b0_f.f_start ≤ (51 : Int))) ∧ ((51 : Int) ≤ (Makoto.Seq.len x0_alias))) ∧ ((Makoto.Seq.len x0_schema) = (16 : Int))) ∧ (((51 : Int) - b0_f.f_start) ≤ (67108864 : Int))) ∧ (MakotoPkg.m_coder.sf_valid x0_alias (51 : Int) x0_schema (8 : Int))) ∧ (b0_f.f_layout = (MakotoPkg.m_coder.sf_declared x0_alias))) ∧ (b0_f.f_start = (MakotoPkg.m_coder.sf_offset b0_f.f_layout (8 : Int)))) | none => (¬(MakotoPkg.m_coder.sf_valid x0_alias (51 : Int) x0_schema (8 : Int)))) →\n  x0_read = (none : Option MakotoPkg.m_coder.T_View)'
view_check missing '/(h8 /s/(8 :/(16 :/g'
claim='∀ (x0_prior : List Int) (x0_post : List Int) (x0_alias : List Int) (x0_data : List Int) (x0_mode : MakotoPkg.m_coder.T_Layout) (x0_schema : List Int) (x0_other : List Int) (x0_write : Option Int) (x0_finish : Option Int) (x0_read : Option MakotoPkg.m_coder.T_View),\n  (h1 : x0_alias = x0_post) →\n  (h2 : x0_mode = MakotoPkg.m_coder.T_Layout.v_Compact) →\n  (h3 : x0_finish = x0_write) →\n  (h4 : x0_finish = (some (51 : Int))) →\n  (h5 : x0_schema = (List.replicate (16 : Nat) (5 : Int))) →\n  (h6 : x0_other = (List.replicate (16 : Nat) (8 : Int))) →\n  (h7 : match x0_write with | some b0_n => ((((((((((((((40 : Int) + (3 : Int)) ≤ b0_n) ∧ (b0_n ≤ (Makoto.Seq.len x0_post))) ∧ ((Makoto.Seq.len x0_schema) = (16 : Int))) ∧ ((3 : Int) ≤ (Makoto.Seq.len x0_data))) ∧ ((3 : Int) ≤ (67108864 : Int))) ∧ (b0_n = ((MakotoPkg.m_coder.sf_offset x0_mode (16 : Int)) + (3 : Int)))) ∧ (MakotoPkg.m_coder.sf_valid x0_post b0_n x0_schema (16 : Int))) ∧ ((MakotoPkg.m_coder.sf_declared x0_post) = x0_mode)) ∧ (MakotoPkg.m_coder.sf_wrote x0_prior x0_post (0 : Int) b0_n)) ∧ (∀ b4_j : Int, (((0 : Int) ≤ b4_j) ∧ (b4_j < (3 : Int))) → ((Makoto.Seq.get x0_post ((MakotoPkg.m_coder.sf_offset x0_mode (16 : Int)) + b4_j)) = (Makoto.Seq.get x0_data b4_j)))) ∧ (∀ b5_j : Int, (((0 : Int) ≤ b5_j) ∧ (b5_j < (8 : Int))) → ((Makoto.Seq.get x0_post ((23 : Int) + b5_j)) = (((3 : Int) / (Makoto.pow2 (b5_j * (8 : Int)))) % (256 : Int))))) ∧ (∀ b6_j : Int, (((0 : Int) ≤ b6_j) ∧ (b6_j < (8 : Int))) → ((Makoto.Seq.get x0_post ((31 : Int) + b6_j)) = (((MakotoPkg.m_coder.sf_checksum x0_data (0 : Int) (3 : Int)) / (Makoto.pow2 (b6_j * (8 : Int)))) % (256 : Int))))) | none => ((x0_post = x0_prior) ∧ (((3 : Int) > (Makoto.Seq.len x0_data)) ∨ (¬(MakotoPkg.m_coder.sf_fits (Makoto.Seq.len x0_post) (Makoto.Seq.len x0_schema) (MakotoPkg.m_coder.sf_offset x0_mode (16 : Int)) ((MakotoPkg.m_coder.sf_offset x0_mode (16 : Int)) + (3 : Int))))))) →\n  (h8 : match x0_read with | some b0_f => (((((((((40 : Int) ≤ b0_f.f_start) ∧ (b0_f.f_start ≤ (51 : Int))) ∧ ((51 : Int) ≤ (Makoto.Seq.len x0_alias))) ∧ ((Makoto.Seq.len x0_other) = (16 : Int))) ∧ (((51 : Int) - b0_f.f_start) ≤ (67108864 : Int))) ∧ (MakotoPkg.m_coder.sf_valid x0_alias (51 : Int) x0_other (16 : Int))) ∧ (b0_f.f_layout = (MakotoPkg.m_coder.sf_declared x0_alias))) ∧ (b0_f.f_start = (MakotoPkg.m_coder.sf_offset b0_f.f_layout (16 : Int)))) | none => (¬(MakotoPkg.m_coder.sf_valid x0_alias (51 : Int) x0_other (16 : Int)))) →\n  x0_read = (none : Option MakotoPkg.m_coder.T_View)'
view_check concrete_encodings '/(h6 /s/8 :/5 :/'
claim='∀ (x0_prior : List Int) (x0_post : List Int) (x0_alias : List Int) (x0_data : List Int) (x0_mode : MakotoPkg.m_coder.T_Layout) (x0_schema : List Int) (x0_other : List Int) (x0_write : Option Int) (x0_finish : Option Int) (x0_read : Option MakotoPkg.m_coder.T_View),\n  (h1 : x0_alias = x0_post) →\n  (h2 : x0_mode = MakotoPkg.m_coder.T_Layout.v_Compact) →\n  (h3 : x0_finish = x0_write) →\n  (h4 : x0_finish = (some (51 : Int))) →\n  (h5 : x0_schema = (List.replicate (16 : Nat) (5 : Int))) →\n  (h6 : x0_other = (List.replicate (16 : Nat) (8 : Int))) →\n  (h7 : match x0_write with | some b0_n => ((((((((((((((40 : Int) + (3 : Int)) ≤ b0_n) ∧ (b0_n ≤ (Makoto.Seq.len x0_post))) ∧ ((Makoto.Seq.len x0_schema) = (16 : Int))) ∧ ((3 : Int) ≤ (Makoto.Seq.len x0_data))) ∧ ((3 : Int) ≤ (67108864 : Int))) ∧ (b0_n = ((MakotoPkg.m_coder.sf_offset x0_mode (16 : Int)) + (3 : Int)))) ∧ (MakotoPkg.m_coder.sf_valid x0_post b0_n x0_schema (16 : Int))) ∧ ((MakotoPkg.m_coder.sf_declared x0_post) = x0_mode)) ∧ (MakotoPkg.m_coder.sf_wrote x0_prior x0_post (0 : Int) b0_n)) ∧ (∀ b4_j : Int, (((0 : Int) ≤ b4_j) ∧ (b4_j < (3 : Int))) → ((Makoto.Seq.get x0_post ((MakotoPkg.m_coder.sf_offset x0_mode (16 : Int)) + b4_j)) = (Makoto.Seq.get x0_data b4_j)))) ∧ (∀ b5_j : Int, (((0 : Int) ≤ b5_j) ∧ (b5_j < (8 : Int))) → ((Makoto.Seq.get x0_post ((23 : Int) + b5_j)) = (((3 : Int) / (Makoto.pow2 (b5_j * (8 : Int)))) % (256 : Int))))) ∧ (∀ b6_j : Int, (((0 : Int) ≤ b6_j) ∧ (b6_j < (8 : Int))) → ((Makoto.Seq.get x0_post ((31 : Int) + b6_j)) = (((MakotoPkg.m_coder.sf_checksum x0_data (0 : Int) (3 : Int)) / (Makoto.pow2 (b6_j * (8 : Int)))) % (256 : Int))))) | none => ((x0_post = x0_prior) ∧ (((3 : Int) > (Makoto.Seq.len x0_data)) ∨ (¬(MakotoPkg.m_coder.sf_fits (Makoto.Seq.len x0_post) (Makoto.Seq.len x0_schema) (MakotoPkg.m_coder.sf_offset x0_mode (16 : Int)) ((MakotoPkg.m_coder.sf_offset x0_mode (16 : Int)) + (3 : Int))))))) →\n  (h8 : match x0_read with | some b0_f => (((((((((40 : Int) ≤ b0_f.f_start) ∧ (b0_f.f_start ≤ (50 : Int))) ∧ ((50 : Int) ≤ (Makoto.Seq.len x0_alias))) ∧ ((Makoto.Seq.len x0_schema) = (16 : Int))) ∧ (((50 : Int) - b0_f.f_start) ≤ (67108864 : Int))) ∧ (MakotoPkg.m_coder.sf_valid x0_alias (50 : Int) x0_schema (16 : Int))) ∧ (b0_f.f_layout = (MakotoPkg.m_coder.sf_declared x0_alias))) ∧ (b0_f.f_start = (MakotoPkg.m_coder.sf_offset b0_f.f_layout (16 : Int)))) | none => (¬(MakotoPkg.m_coder.sf_valid x0_alias (50 : Int) x0_schema (16 : Int)))) →\n  x0_read = (none : Option MakotoPkg.m_coder.T_View)'
view_check concrete_encodings '/(h8 /s/50 :/51 :/g'
claim='∀ (x0_prior : List Int) (x0_post : List Int) (x0_alias : List Int) (x0_data : List Int) (x0_mode : MakotoPkg.m_coder.T_Layout) (x0_schema : List Int) (x0_other : List Int) (x0_write : Option Int) (x0_finish : Option Int) (x0_read : Option MakotoPkg.m_coder.T_View),\n  (h1 : x0_alias = x0_post) →\n  (h2 : x0_mode = MakotoPkg.m_coder.T_Layout.v_Compact) →\n  (h3 : x0_finish = x0_write) →\n  (h4 : x0_finish = (some (51 : Int))) →\n  (h5 : x0_schema = (List.replicate (16 : Nat) (5 : Int))) →\n  (h6 : x0_other = (List.replicate (16 : Nat) (8 : Int))) →\n  (h7 : match x0_write with | some b0_n => ((((((((((((((40 : Int) + (3 : Int)) ≤ b0_n) ∧ (b0_n ≤ (Makoto.Seq.len x0_post))) ∧ ((Makoto.Seq.len x0_schema) = (16 : Int))) ∧ ((3 : Int) ≤ (Makoto.Seq.len x0_data))) ∧ ((3 : Int) ≤ (67108864 : Int))) ∧ (b0_n = ((MakotoPkg.m_coder.sf_offset x0_mode (16 : Int)) + (3 : Int)))) ∧ (MakotoPkg.m_coder.sf_valid x0_post b0_n x0_schema (16 : Int))) ∧ ((MakotoPkg.m_coder.sf_declared x0_post) = x0_mode)) ∧ (MakotoPkg.m_coder.sf_wrote x0_prior x0_post (0 : Int) b0_n)) ∧ (∀ b4_j : Int, (((0 : Int) ≤ b4_j) ∧ (b4_j < (3 : Int))) → ((Makoto.Seq.get x0_post ((MakotoPkg.m_coder.sf_offset x0_mode (16 : Int)) + b4_j)) = (Makoto.Seq.get x0_data b4_j)))) ∧ (∀ b5_j : Int, (((0 : Int) ≤ b5_j) ∧ (b5_j < (8 : Int))) → ((Makoto.Seq.get x0_post ((23 : Int) + b5_j)) = (((3 : Int) / (Makoto.pow2 (b5_j * (8 : Int)))) % (256 : Int))))) ∧ (∀ b6_j : Int, (((0 : Int) ≤ b6_j) ∧ (b6_j < (8 : Int))) → ((Makoto.Seq.get x0_post ((31 : Int) + b6_j)) = (((MakotoPkg.m_coder.sf_checksum x0_data (0 : Int) (3 : Int)) / (Makoto.pow2 (b6_j * (8 : Int)))) % (256 : Int))))) | none => ((x0_post = x0_prior) ∧ (((3 : Int) > (Makoto.Seq.len x0_data)) ∨ (¬(MakotoPkg.m_coder.sf_fits (Makoto.Seq.len x0_post) (Makoto.Seq.len x0_schema) (MakotoPkg.m_coder.sf_offset x0_mode (16 : Int)) ((MakotoPkg.m_coder.sf_offset x0_mode (16 : Int)) + (3 : Int))))))) →\n  (h8 : match x0_read with | some b0_f => (((((((((40 : Int) ≤ b0_f.f_start) ∧ (b0_f.f_start ≤ (52 : Int))) ∧ ((52 : Int) ≤ (Makoto.Seq.len x0_alias))) ∧ ((Makoto.Seq.len x0_schema) = (16 : Int))) ∧ (((52 : Int) - b0_f.f_start) ≤ (67108864 : Int))) ∧ (MakotoPkg.m_coder.sf_valid x0_alias (52 : Int) x0_schema (16 : Int))) ∧ (b0_f.f_layout = (MakotoPkg.m_coder.sf_declared x0_alias))) ∧ (b0_f.f_start = (MakotoPkg.m_coder.sf_offset b0_f.f_layout (16 : Int)))) | none => (¬(MakotoPkg.m_coder.sf_valid x0_alias (52 : Int) x0_schema (16 : Int)))) →\n  x0_read = (none : Option MakotoPkg.m_coder.T_View)'
view_check concrete_encodings '/(h8 /s/52 :/51 :/g'
claim='∀ (x0_prior : List Int) (x0_post : List Int) (x0_alias : List Int) (x0_data : List Int) (x0_mode : MakotoPkg.m_coder.T_Layout) (x0_schema : List Int) (x0_other : List Int) (x0_write : Option Int) (x0_finish : Option Int) (x0_read : Option MakotoPkg.m_coder.T_View),\n  (h1 : x0_alias = x0_post) →\n  (h2 : x0_mode = MakotoPkg.m_coder.T_Layout.v_Fixed) →\n  (h3 : x0_finish = x0_write) →\n  (h4 : x0_finish = (some (51 : Int))) →\n  (h5 : x0_schema = (List.replicate (16 : Nat) (5 : Int))) →\n  (h6 : x0_other = (List.replicate (16 : Nat) (8 : Int))) →\n  (h7 : match x0_write with | some b0_n => ((((((((((((((40 : Int) + (3 : Int)) ≤ b0_n) ∧ (b0_n ≤ (Makoto.Seq.len x0_post))) ∧ ((Makoto.Seq.len x0_schema) = (16 : Int))) ∧ ((3 : Int) ≤ (Makoto.Seq.len x0_data))) ∧ ((3 : Int) ≤ (67108864 : Int))) ∧ (b0_n = ((MakotoPkg.m_coder.sf_offset x0_mode (16 : Int)) + (3 : Int)))) ∧ (MakotoPkg.m_coder.sf_valid x0_post b0_n x0_schema (16 : Int))) ∧ ((MakotoPkg.m_coder.sf_declared x0_post) = x0_mode)) ∧ (MakotoPkg.m_coder.sf_wrote x0_prior x0_post (0 : Int) b0_n)) ∧ (∀ b4_j : Int, (((0 : Int) ≤ b4_j) ∧ (b4_j < (3 : Int))) → ((Makoto.Seq.get x0_post ((MakotoPkg.m_coder.sf_offset x0_mode (16 : Int)) + b4_j)) = (Makoto.Seq.get x0_data b4_j)))) ∧ (∀ b5_j : Int, (((0 : Int) ≤ b5_j) ∧ (b5_j < (8 : Int))) → ((Makoto.Seq.get x0_post ((23 : Int) + b5_j)) = (((3 : Int) / (Makoto.pow2 (b5_j * (8 : Int)))) % (256 : Int))))) ∧ (∀ b6_j : Int, (((0 : Int) ≤ b6_j) ∧ (b6_j < (8 : Int))) → ((Makoto.Seq.get x0_post ((31 : Int) + b6_j)) = (((MakotoPkg.m_coder.sf_checksum x0_data (0 : Int) (3 : Int)) / (Makoto.pow2 (b6_j * (8 : Int)))) % (256 : Int))))) | none => ((x0_post = x0_prior) ∧ (((3 : Int) > (Makoto.Seq.len x0_data)) ∨ (¬(MakotoPkg.m_coder.sf_fits (Makoto.Seq.len x0_post) (Makoto.Seq.len x0_schema) (MakotoPkg.m_coder.sf_offset x0_mode (16 : Int)) ((MakotoPkg.m_coder.sf_offset x0_mode (16 : Int)) + (3 : Int))))))) →\n  (h8 : x0_data = ([(99 : Int), (45 : Int), (21 : Int)] : List Int)) →\n  (h9 : x0_prior = (List.replicate (52 : Nat) (71 : Int))) →\n  ((((Makoto.Seq.get x0_alias (40 : Int)) = (0 : Int)) ∧ ((Makoto.Seq.get x0_alias (47 : Int)) = (0 : Int))) ∧ ((Makoto.Seq.get x0_alias (48 : Int)) = (99 : Int))) ∧ ((Makoto.Seq.get x0_alias (50 : Int)) = (21 : Int))'
view_check inverted 's/get x0_alias (48 : Int)) = (99/get x0_alias (48 : Int)) = (98/'
claim='∀ (x0_prior : List Int) (x0_post : List Int) (x0_alias : List Int) (x0_data : List Int) (x0_mode : MakotoPkg.m_coder.T_Layout) (x0_schema : List Int) (x0_other : List Int) (x0_write : Option Int) (x0_finish : Option Int) (x0_read : Option MakotoPkg.m_coder.T_View),\n  (h1 : x0_alias = x0_post) →\n  (h2 : x0_mode = MakotoPkg.m_coder.T_Layout.v_Fixed) →\n  (h3 : x0_finish = x0_write) →\n  (h4 : x0_finish = (some (51 : Int))) →\n  (h5 : x0_schema = (List.replicate (16 : Nat) (5 : Int))) →\n  (h6 : x0_other = (List.replicate (16 : Nat) (8 : Int))) →\n  (h7 : match x0_write with | some b0_n => ((((((((((((((40 : Int) + (3 : Int)) ≤ b0_n) ∧ (b0_n ≤ (Makoto.Seq.len x0_post))) ∧ ((Makoto.Seq.len x0_schema) = (16 : Int))) ∧ ((3 : Int) ≤ (Makoto.Seq.len x0_data))) ∧ ((3 : Int) ≤ (67108864 : Int))) ∧ (b0_n = ((MakotoPkg.m_coder.sf_offset x0_mode (16 : Int)) + (3 : Int)))) ∧ (MakotoPkg.m_coder.sf_valid x0_post b0_n x0_schema (16 : Int))) ∧ ((MakotoPkg.m_coder.sf_declared x0_post) = x0_mode)) ∧ (MakotoPkg.m_coder.sf_wrote x0_prior x0_post (0 : Int) b0_n)) ∧ (∀ b4_j : Int, (((0 : Int) ≤ b4_j) ∧ (b4_j < (3 : Int))) → ((Makoto.Seq.get x0_post ((MakotoPkg.m_coder.sf_offset x0_mode (16 : Int)) + b4_j)) = (Makoto.Seq.get x0_data b4_j)))) ∧ (∀ b5_j : Int, (((0 : Int) ≤ b5_j) ∧ (b5_j < (8 : Int))) → ((Makoto.Seq.get x0_post ((23 : Int) + b5_j)) = (((3 : Int) / (Makoto.pow2 (b5_j * (8 : Int)))) % (256 : Int))))) ∧ (∀ b6_j : Int, (((0 : Int) ≤ b6_j) ∧ (b6_j < (8 : Int))) → ((Makoto.Seq.get x0_post ((31 : Int) + b6_j)) = (((MakotoPkg.m_coder.sf_checksum x0_data (0 : Int) (3 : Int)) / (Makoto.pow2 (b6_j * (8 : Int)))) % (256 : Int))))) | none => ((x0_post = x0_prior) ∧ (((3 : Int) > (Makoto.Seq.len x0_data)) ∨ (¬(MakotoPkg.m_coder.sf_fits (Makoto.Seq.len x0_post) (Makoto.Seq.len x0_schema) (MakotoPkg.m_coder.sf_offset x0_mode (16 : Int)) ((MakotoPkg.m_coder.sf_offset x0_mode (16 : Int)) + (3 : Int))))))) →\n  (h8 : x0_data = ([(99 : Int), (45 : Int), (21 : Int)] : List Int)) →\n  (h9 : x0_prior = (List.replicate (52 : Nat) (71 : Int))) →\n  (Makoto.Seq.get x0_alias (51 : Int)) = (71 : Int)'
view_check grounded '/(h9 /s/71 :/74 :/'
claim='∀ (x0_prior : List Int) (x0_post : List Int) (x0_alias : List Int) (x0_data : List Int) (x0_mode : MakotoPkg.m_coder.T_Layout) (x0_schema : List Int) (x0_other : List Int) (x0_write : Option Int) (x0_finish : Option Int) (x0_read : Option MakotoPkg.m_coder.T_View),\n  (h1 : x0_alias = x0_post) →\n  (h2 : x0_mode = MakotoPkg.m_coder.T_Layout.v_Fixed) →\n  (h3 : x0_finish = x0_write) →\n  (h4 : x0_finish = (some (51 : Int))) →\n  (h5 : x0_schema = (List.replicate (16 : Nat) (5 : Int))) →\n  (h6 : x0_other = (List.replicate (16 : Nat) (8 : Int))) →\n  (h7 : match x0_write with | some b0_n => ((((((((((((((40 : Int) + (3 : Int)) ≤ b0_n) ∧ (b0_n ≤ (Makoto.Seq.len x0_post))) ∧ ((Makoto.Seq.len x0_schema) = (16 : Int))) ∧ ((3 : Int) ≤ (Makoto.Seq.len x0_data))) ∧ ((3 : Int) ≤ (67108864 : Int))) ∧ (b0_n = ((MakotoPkg.m_coder.sf_offset x0_mode (16 : Int)) + (3 : Int)))) ∧ (MakotoPkg.m_coder.sf_valid x0_post b0_n x0_schema (16 : Int))) ∧ ((MakotoPkg.m_coder.sf_declared x0_post) = x0_mode)) ∧ (MakotoPkg.m_coder.sf_wrote x0_prior x0_post (0 : Int) b0_n)) ∧ (∀ b4_j : Int, (((0 : Int) ≤ b4_j) ∧ (b4_j < (3 : Int))) → ((Makoto.Seq.get x0_post ((MakotoPkg.m_coder.sf_offset x0_mode (16 : Int)) + b4_j)) = (Makoto.Seq.get x0_data b4_j)))) ∧ (∀ b5_j : Int, (((0 : Int) ≤ b5_j) ∧ (b5_j < (8 : Int))) → ((Makoto.Seq.get x0_post ((23 : Int) + b5_j)) = (((3 : Int) / (Makoto.pow2 (b5_j * (8 : Int)))) % (256 : Int))))) ∧ (∀ b6_j : Int, (((0 : Int) ≤ b6_j) ∧ (b6_j < (8 : Int))) → ((Makoto.Seq.get x0_post ((31 : Int) + b6_j)) = (((MakotoPkg.m_coder.sf_checksum x0_data (0 : Int) (3 : Int)) / (Makoto.pow2 (b6_j * (8 : Int)))) % (256 : Int))))) | none => ((x0_post = x0_prior) ∧ (((3 : Int) > (Makoto.Seq.len x0_data)) ∨ (¬(MakotoPkg.m_coder.sf_fits (Makoto.Seq.len x0_post) (Makoto.Seq.len x0_schema) (MakotoPkg.m_coder.sf_offset x0_mode (16 : Int)) ((MakotoPkg.m_coder.sf_offset x0_mode (16 : Int)) + (3 : Int))))))) →\n  (h8 : x0_data = ([(99 : Int), (45 : Int), (21 : Int)] : List Int)) →\n  (h9 : x0_prior = (List.replicate (52 : Nat) (71 : Int))) →\n  ((Makoto.Seq.get x0_alias (5 : Int)) = (0 : Int)) ∧ ((Makoto.Seq.get x0_alias (39 : Int)) = (2 : Int))'
view_slot "$claim" inverted '[[1]]'
test_archive shortened-flag-pair 1
view_slot "$claim" grounded '[[1]]'
test_archive grounded-flag-pair 1
claim='∀ (x0_prior : List Int) (x0_post : List Int) (x0_alias : List Int) (x0_data : List Int) (x0_mode : MakotoPkg.m_coder.T_Layout) (x0_schema : List Int) (x0_edit : List Int) (x0_final : List Int) (x0_pos : Int) (x0_second : Int) (x0_other : List Int) (x0_write : Option Int) (x0_finish : Option Int) (x0_read : Option MakotoPkg.m_coder.T_View),\n  (h1 : x0_alias = x0_post) →\n  (h2 : x0_mode = MakotoPkg.m_coder.T_Layout.v_Compact) →\n  (h3 : x0_finish = x0_write) →\n  (h4 : x0_finish = (some (51 : Int))) →\n  (h5 : x0_schema = (List.replicate (16 : Nat) (5 : Int))) →\n  (h6 : x0_other = (List.replicate (16 : Nat) (8 : Int))) →\n  (h7 : match x0_write with | some b0_n => ((((((((((((((40 : Int) + (3 : Int)) ≤ b0_n) ∧ (b0_n ≤ (Makoto.Seq.len x0_post))) ∧ ((Makoto.Seq.len x0_schema) = (16 : Int))) ∧ ((3 : Int) ≤ (Makoto.Seq.len x0_data))) ∧ ((3 : Int) ≤ (67108864 : Int))) ∧ (b0_n = ((MakotoPkg.m_coder.sf_offset x0_mode (16 : Int)) + (3 : Int)))) ∧ (MakotoPkg.m_coder.sf_valid x0_post b0_n x0_schema (16 : Int))) ∧ ((MakotoPkg.m_coder.sf_declared x0_post) = x0_mode)) ∧ (MakotoPkg.m_coder.sf_wrote x0_prior x0_post (0 : Int) b0_n)) ∧ (∀ b4_j : Int, (((0 : Int) ≤ b4_j) ∧ (b4_j < (3 : Int))) → ((Makoto.Seq.get x0_post ((MakotoPkg.m_coder.sf_offset x0_mode (16 : Int)) + b4_j)) = (Makoto.Seq.get x0_data b4_j)))) ∧ (∀ b5_j : Int, (((0 : Int) ≤ b5_j) ∧ (b5_j < (8 : Int))) → ((Makoto.Seq.get x0_post ((23 : Int) + b5_j)) = (((3 : Int) / (Makoto.pow2 (b5_j * (8 : Int)))) % (256 : Int))))) ∧ (∀ b6_j : Int, (((0 : Int) ≤ b6_j) ∧ (b6_j < (8 : Int))) → ((Makoto.Seq.get x0_post ((31 : Int) + b6_j)) = (((MakotoPkg.m_coder.sf_checksum x0_data (0 : Int) (3 : Int)) / (Makoto.pow2 (b6_j * (8 : Int)))) % (256 : Int))))) | none => ((x0_post = x0_prior) ∧ (((3 : Int) > (Makoto.Seq.len x0_data)) ∨ (¬(MakotoPkg.m_coder.sf_fits (Makoto.Seq.len x0_post) (Makoto.Seq.len x0_schema) (MakotoPkg.m_coder.sf_offset x0_mode (16 : Int)) ((MakotoPkg.m_coder.sf_offset x0_mode (16 : Int)) + (3 : Int))))))) →\n  (h8 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_post)) → (((0 : Int) ≤ (Makoto.Seq.get x0_post w0)) ∧ ((Makoto.Seq.get x0_post w0) ≤ (255 : Int))))) →\n  (h9 : x0_pos = (40 : Int)) →\n  (h10 : x0_edit = (Makoto.Seq.update x0_alias x0_pos (1 : Int))) →\n  (h11 : x0_second = (47 : Int)) →\n  (h12 : x0_final = (Makoto.Seq.update x0_edit x0_second (0 : Int))) →\n  (h13 : match x0_read with | some b0_f => (((((((((40 : Int) ≤ b0_f.f_start) ∧ (b0_f.f_start ≤ (51 : Int))) ∧ ((51 : Int) ≤ (Makoto.Seq.len x0_final))) ∧ ((Makoto.Seq.len x0_schema) = (16 : Int))) ∧ (((51 : Int) - b0_f.f_start) ≤ (67108864 : Int))) ∧ (MakotoPkg.m_coder.sf_valid x0_final (51 : Int) x0_schema (16 : Int))) ∧ (b0_f.f_layout = (MakotoPkg.m_coder.sf_declared x0_final))) ∧ (b0_f.f_start = (MakotoPkg.m_coder.sf_offset b0_f.f_layout (16 : Int)))) | none => (¬(MakotoPkg.m_coder.sf_valid x0_final (51 : Int) x0_schema (16 : Int)))) →\n  x0_read = (none : Option MakotoPkg.m_coder.T_View)'
view_check concrete_encodings '/(h10 /s/(1 :/(0 :/'
claim='∀ (x0_prior : List Int) (x0_post : List Int) (x0_alias : List Int) (x0_data : List Int) (x0_mode : MakotoPkg.m_coder.T_Layout) (x0_schema : List Int) (x0_edit : List Int) (x0_final : List Int) (x0_pos : Int) (x0_second : Int) (x0_other : List Int) (x0_write : Option Int) (x0_finish : Option Int) (x0_read : Option MakotoPkg.m_coder.T_View),\n  (h1 : x0_alias = x0_post) →\n  (h2 : x0_mode = MakotoPkg.m_coder.T_Layout.v_Compact) →\n  (h3 : x0_finish = x0_write) →\n  (h4 : x0_finish = (some (51 : Int))) →\n  (h5 : x0_schema = (List.replicate (16 : Nat) (5 : Int))) →\n  (h6 : x0_other = (List.replicate (16 : Nat) (8 : Int))) →\n  (h7 : match x0_write with | some b0_n => ((((((((((((((40 : Int) + (3 : Int)) ≤ b0_n) ∧ (b0_n ≤ (Makoto.Seq.len x0_post))) ∧ ((Makoto.Seq.len x0_schema) = (16 : Int))) ∧ ((3 : Int) ≤ (Makoto.Seq.len x0_data))) ∧ ((3 : Int) ≤ (67108864 : Int))) ∧ (b0_n = ((MakotoPkg.m_coder.sf_offset x0_mode (16 : Int)) + (3 : Int)))) ∧ (MakotoPkg.m_coder.sf_valid x0_post b0_n x0_schema (16 : Int))) ∧ ((MakotoPkg.m_coder.sf_declared x0_post) = x0_mode)) ∧ (MakotoPkg.m_coder.sf_wrote x0_prior x0_post (0 : Int) b0_n)) ∧ (∀ b4_j : Int, (((0 : Int) ≤ b4_j) ∧ (b4_j < (3 : Int))) → ((Makoto.Seq.get x0_post ((MakotoPkg.m_coder.sf_offset x0_mode (16 : Int)) + b4_j)) = (Makoto.Seq.get x0_data b4_j)))) ∧ (∀ b5_j : Int, (((0 : Int) ≤ b5_j) ∧ (b5_j < (8 : Int))) → ((Makoto.Seq.get x0_post ((23 : Int) + b5_j)) = (((3 : Int) / (Makoto.pow2 (b5_j * (8 : Int)))) % (256 : Int))))) ∧ (∀ b6_j : Int, (((0 : Int) ≤ b6_j) ∧ (b6_j < (8 : Int))) → ((Makoto.Seq.get x0_post ((31 : Int) + b6_j)) = (((MakotoPkg.m_coder.sf_checksum x0_data (0 : Int) (3 : Int)) / (Makoto.pow2 (b6_j * (8 : Int)))) % (256 : Int))))) | none => ((x0_post = x0_prior) ∧ (((3 : Int) > (Makoto.Seq.len x0_data)) ∨ (¬(MakotoPkg.m_coder.sf_fits (Makoto.Seq.len x0_post) (Makoto.Seq.len x0_schema) (MakotoPkg.m_coder.sf_offset x0_mode (16 : Int)) ((MakotoPkg.m_coder.sf_offset x0_mode (16 : Int)) + (3 : Int))))))) →\n  (h8 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_post)) → (((0 : Int) ≤ (Makoto.Seq.get x0_post w0)) ∧ ((Makoto.Seq.get x0_post w0) ≤ (255 : Int))))) →\n  (h9 : x0_pos = (5 : Int)) →\n  (h10 : x0_edit = (Makoto.Seq.update x0_alias x0_pos (1 : Int))) →\n  (h11 : x0_second = (40 : Int)) →\n  (h12 : x0_final = (Makoto.Seq.update x0_edit x0_second (0 : Int))) →\n  (h13 : match x0_read with | some b0_f => (((((((((40 : Int) ≤ b0_f.f_start) ∧ (b0_f.f_start ≤ (51 : Int))) ∧ ((51 : Int) ≤ (Makoto.Seq.len x0_final))) ∧ ((Makoto.Seq.len x0_schema) = (16 : Int))) ∧ (((51 : Int) - b0_f.f_start) ≤ (67108864 : Int))) ∧ (MakotoPkg.m_coder.sf_valid x0_final (51 : Int) x0_schema (16 : Int))) ∧ (b0_f.f_layout = (MakotoPkg.m_coder.sf_declared x0_final))) ∧ (b0_f.f_start = (MakotoPkg.m_coder.sf_offset b0_f.f_layout (16 : Int)))) | none => (¬(MakotoPkg.m_coder.sf_valid x0_final (51 : Int) x0_schema (16 : Int)))) →\n  x0_read = (none : Option MakotoPkg.m_coder.T_View)'
view_check concrete_encodings '/(h11 /s/(40 :/(5 :/'
claim='∀ (x0_prior : List Int) (x0_post : List Int) (x0_alias : List Int) (x0_data : List Int) (x0_mode : MakotoPkg.m_coder.T_Layout) (x0_schema : List Int) (x0_edit : List Int) (x0_final : List Int) (x0_pos : Int) (x0_second : Int) (x0_other : List Int) (x0_write : Option Int) (x0_finish : Option Int) (x0_read : Option MakotoPkg.m_coder.T_View),\n  (h1 : x0_alias = x0_post) →\n  (h2 : x0_mode = MakotoPkg.m_coder.T_Layout.v_Compact) →\n  (h3 : x0_finish = x0_write) →\n  (h4 : x0_finish = (some (51 : Int))) →\n  (h5 : x0_schema = (List.replicate (16 : Nat) (5 : Int))) →\n  (h6 : x0_other = (List.replicate (16 : Nat) (8 : Int))) →\n  (h7 : match x0_write with | some b0_n => ((((((((((((((40 : Int) + (3 : Int)) ≤ b0_n) ∧ (b0_n ≤ (Makoto.Seq.len x0_post))) ∧ ((Makoto.Seq.len x0_schema) = (16 : Int))) ∧ ((3 : Int) ≤ (Makoto.Seq.len x0_data))) ∧ ((3 : Int) ≤ (67108864 : Int))) ∧ (b0_n = ((MakotoPkg.m_coder.sf_offset x0_mode (16 : Int)) + (3 : Int)))) ∧ (MakotoPkg.m_coder.sf_valid x0_post b0_n x0_schema (16 : Int))) ∧ ((MakotoPkg.m_coder.sf_declared x0_post) = x0_mode)) ∧ (MakotoPkg.m_coder.sf_wrote x0_prior x0_post (0 : Int) b0_n)) ∧ (∀ b4_j : Int, (((0 : Int) ≤ b4_j) ∧ (b4_j < (3 : Int))) → ((Makoto.Seq.get x0_post ((MakotoPkg.m_coder.sf_offset x0_mode (16 : Int)) + b4_j)) = (Makoto.Seq.get x0_data b4_j)))) ∧ (∀ b5_j : Int, (((0 : Int) ≤ b5_j) ∧ (b5_j < (8 : Int))) → ((Makoto.Seq.get x0_post ((23 : Int) + b5_j)) = (((3 : Int) / (Makoto.pow2 (b5_j * (8 : Int)))) % (256 : Int))))) ∧ (∀ b6_j : Int, (((0 : Int) ≤ b6_j) ∧ (b6_j < (8 : Int))) → ((Makoto.Seq.get x0_post ((31 : Int) + b6_j)) = (((MakotoPkg.m_coder.sf_checksum x0_data (0 : Int) (3 : Int)) / (Makoto.pow2 (b6_j * (8 : Int)))) % (256 : Int))))) | none => ((x0_post = x0_prior) ∧ (((3 : Int) > (Makoto.Seq.len x0_data)) ∨ (¬(MakotoPkg.m_coder.sf_fits (Makoto.Seq.len x0_post) (Makoto.Seq.len x0_schema) (MakotoPkg.m_coder.sf_offset x0_mode (16 : Int)) ((MakotoPkg.m_coder.sf_offset x0_mode (16 : Int)) + (3 : Int))))))) →\n  (h8 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_post)) → (((0 : Int) ≤ (Makoto.Seq.get x0_post w0)) ∧ ((Makoto.Seq.get x0_post w0) ≤ (255 : Int))))) →\n  (h9 : x0_pos = (40 : Int)) →\n  (h10 : x0_edit = (Makoto.Seq.update x0_alias x0_pos (0 : Int))) →\n  (h11 : x0_second = (30 : Int)) →\n  (h12 : x0_final = (Makoto.Seq.update x0_edit x0_second (255 : Int))) →\n  (h13 : match x0_read with | some b0_f => (((((((((40 : Int) ≤ b0_f.f_start) ∧ (b0_f.f_start ≤ (51 : Int))) ∧ ((51 : Int) ≤ (Makoto.Seq.len x0_final))) ∧ ((Makoto.Seq.len x0_schema) = (16 : Int))) ∧ (((51 : Int) - b0_f.f_start) ≤ (67108864 : Int))) ∧ (MakotoPkg.m_coder.sf_valid x0_final (51 : Int) x0_schema (16 : Int))) ∧ (b0_f.f_layout = (MakotoPkg.m_coder.sf_declared x0_final))) ∧ (b0_f.f_start = (MakotoPkg.m_coder.sf_offset b0_f.f_layout (16 : Int)))) | none => (¬(MakotoPkg.m_coder.sf_valid x0_final (51 : Int) x0_schema (16 : Int)))) →\n  x0_read = (none : Option MakotoPkg.m_coder.T_View)'
view_check concrete_encodings '/(h12 /s/(255 :/(0 :/'
echo 'Frame constructor, byte observation, changed length and padding controls passed.'

# Require every retained premise and column, including zero entries.
definitions='demo
'
defs=$(printf '%s' "$definitions" | tagged definitions)
claim='∀ (x0_head : List Int) (x0_tail : List Int),\n  (h1 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_head)) → (((0 : Int) ≤ (Makoto.Seq.get x0_head w0)) ∧ ((Makoto.Seq.get x0_head w0) ≤ (255 : Int))))) →\n  (h2 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_tail)) → (((0 : Int) ≤ (Makoto.Seq.get x0_tail w0)) ∧ ((Makoto.Seq.get x0_tail w0) ≤ (255 : Int))))) →\n  (h3 : (((Makoto.Seq.len x0_head) + (1 : Int)) < ((Makoto.Seq.len x0_tail) - (5 : Int))) ∧ ((Makoto.Seq.get x0_tail (Makoto.Seq.len x0_head)) = (58 : Int))) →\n  ((0 : Int) ≤ ((Makoto.Seq.len x0_tail) - (5 : Int))) ∧ (((Makoto.Seq.len x0_tail) - (5 : Int)) < (Makoto.Seq.len x0_tail))'
relation "$claim" contextual '[[1,1,0,1,0,0]]'
test_archive v59-refuses-reading 1
mode="archive-replay-v60"
test_archive reading-offset 0
relation "$claim" contextual '[[1,1,0,1,0]]'
test_archive reading-offset-short 1
relation "$claim" contextual '[[1,1,0,1,0,0,0]]'
test_archive reading-offset-extra 1
relation "$claim" contextual '[[1,0,1,0,0,1]]'
test_archive reading-offset-reordered 1
relation "$claim" contextual '[[0,0,0,0,0,0]]'
test_archive reading-offset-zero 1
relation "$claim" contextual '[[1]]'
test_archive reading-offset-singleton 1
relation "$claim" focused '[[1,1,0,1,0,0]]'
test_archive reading-offset-selector 1
relation "$(printf '%s' "$claim" | sed 's/5 : Int)) < (Makoto.Se/5 : Int)) > (Makoto.Se/')" contextual '[[1,1,0,1,0,0]]'
test_archive reading-offset-false 1
relation "$(printf '%s' "$claim" | sed 's/ w0) ≤ (255 : Int)))))/ w0) ≤ (256 : Int)))))/')" contextual '[[1,1,0,1,0,0]]'
test_archive reading-offset-element 1
relation "$(printf '%s' "$claim" | sed 's/  (h2 : ∀ w0 : I/  (h1 : ∀ w0 : I/')" contextual '[[1,1,0,1,0,0]]'
test_archive reading-offset-number 1
claim='∀ (x0_head : List Int) (x0_tail : List Int),\n  (h1 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_head)) → (((0 : Int) ≤ (Makoto.Seq.get x0_head w0)) ∧ ((Makoto.Seq.get x0_head w0) ≤ (255 : Int))))) →\n  (h2 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_tail)) → (((0 : Int) ≤ (Makoto.Seq.get x0_tail w0)) ∧ ((Makoto.Seq.get x0_tail w0) ≤ (255 : Int))))) →\n  (h3 : ((((Makoto.Seq.len x0_head) + (1 : Int)) < ((Makoto.Seq.len x0_tail) - (5 : Int))) ∧ ((Makoto.Seq.get x0_tail (Makoto.Seq.len x0_head)) = (58 : Int))) ∧ ((Makoto.Seq.get x0_tail ((Makoto.Seq.len x0_tail) - (5 : Int))) = (35 : Int))) →\n  ((0 : Int) ≤ (0 : Int)) ∧ (((0 : Int) ≤ (Makoto.Seq.len x0_head)) ∧ ((Makoto.Seq.len x0_head) ≤ (Makoto.Seq.len x0_tail)))'
relation "$claim" contextual '[[1,0,0,1]]'
test_archive reading-length 0
relation "$claim" contextual '[[1,0,0]]'
test_archive reading-length-short 1
relation "$claim" contextual '[[1,0,0,1,0]]'
test_archive reading-length-extra 1
relation "$claim" contextual '[[0,0,1,1]]'
test_archive reading-length-reordered 1
relation "$claim" contextual '[[0,0,0,0]]'
test_archive reading-length-zero 1
relation "$claim" contextual '[[1]]'
test_archive reading-length-singleton 1
relation "$claim" focused '[[1,0,0,1]]'
test_archive reading-length-selector 1
relation "$(printf '%s' "$claim" | sed 's/ x0_head) ≤ (Makoto.Se/ x0_head) > (Makoto.Se/')" contextual '[[1,0,0,1]]'
test_archive reading-length-false 1
relation "$(printf '%s' "$claim" | sed 's/ w0) ≤ (255 : Int)))))/ w0) ≤ (256 : Int)))))/')" contextual '[[1,0,0,1]]'
test_archive reading-length-element 1
relation "$(printf '%s' "$claim" | sed 's/  (h2 : ∀ w0 : I/  (h1 : ∀ w0 : I/')" contextual '[[1,0,0,1]]'
test_archive reading-length-number 1
claim='∀ (x0_buffer : List Int) (x0_at : Int) (x0_end : Int) (t0_0 : Int) (t1_0 : Bool) (t2_0 : Bool) (t3_0 : Bool) (t2_1 : Bool) (t2_2 : Bool),\n  (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_buffer)) ∧ (((Makoto.Seq.len x0_buffer) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_buffer)) → (((0 : Int) ≤ (Makoto.Seq.get x0_buffer w0)) ∧ ((Makoto.Seq.get x0_buffer w0) ≤ (255 : Int))))))) →\n  (h2 : ((0 : Int) ≤ x0_at) ∧ (x0_at ≤ (18446744073709551615 : Int))) →\n  (h3 : ((0 : Int) ≤ x0_end) ∧ (x0_end ≤ (18446744073709551615 : Int))) →\n  (h4 : t0_0 = (Makoto.Seq.len x0_buffer)) →\n  (h5 : ((0 : Int) ≤ t0_0) ∧ (t0_0 ≤ (18446744073709551615 : Int))) →\n  (h6 : t1_0 = (decide (x0_end > t0_0))) →\n  (h7 : (t1_0 = true) ∨ (t1_0 = false)) →\n  (h8 : (t1_0 = true) → (t2_0 = true)) →\n  (h9 : (t1_0 = false) → (t3_0 = (decide (x0_at > x0_end)))) →\n  (h10 : (t1_0 = false) → (t2_1 = t3_0)) →\n  (h11 : (t1_0 = true) → (t2_2 = t2_0)) →\n  (h12 : (t1_0 = false) → (t2_2 = t2_1)) →\n  (h13 : t2_2 = true) →\n  (((x0_at < x0_end) ∧ (x0_end ≤ (Makoto.Seq.len x0_buffer))) ∧ (x0_end = (x0_at + (1 : Int)))) → ((false = true) ↔ ((Makoto.Seq.get x0_buffer x0_at) < (128 : Int)))'
relation "$claim" contextual '[[0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,1]]'
test_archive reading-guard 0
relation "$claim" contextual '[[0,0,0,0,0,0,0,0,0,0,0,1,0,0,0]]'
test_archive reading-guard-short 1
relation "$claim" contextual '[[0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,1,0]]'
test_archive reading-guard-extra 1
relation "$claim" contextual '[[0,0,0,0,0,0,0,0,0,0,1,0,0,0,1,0]]'
test_archive reading-guard-reordered 1
relation "$claim" contextual '[[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]'
test_archive reading-guard-zero 1
relation "$claim" contextual '[[1]]'
test_archive reading-guard-singleton 1
relation "$claim" focused '[[0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,1]]'
test_archive reading-guard-selector 1
relation "$(printf '%s' "$claim" | sed 's/ : t2_2 = true) →/ : t2_2 = false) →/')" contextual '[[0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,1]]'
test_archive reading-guard-false 1
relation "$(printf '%s' "$claim" | sed 's/ w0) ≤ (255 : Int)))))/ w0) ≤ (256 : Int)))))/')" contextual '[[0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,1]]'
test_archive reading-guard-element 1
relation "$(printf '%s' "$claim" | sed 's/  (h2 : ((0 : In/  (h1 : ((0 : In/')" contextual '[[0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,1]]'
test_archive reading-guard-number 1
echo 'Contextual byte range, false read, moved weight and padded column controls passed.'

frame_delta() {
    relation "$claim" concrete_encodings '[[1]]'
    mode="archive-replay-v60"
    test_archive prior-frame-delta 1
    mode="archive-replay-v61"
    test_archive exact-frame-delta 0
    bad=$(printf '%b' "$claim" | sed "$1")
    [ "$bad" != "$(printf '%b' "$claim")" ]
    bad=$(printf '%s\n' "$bad" | awk 'NR>1 {printf "\\n"} {printf "%s", $0}')
    relation "$bad" concrete_encodings '[[1]]'
    test_archive changed-byte-or-limit 1
    relation "$claim" concrete_encodings '[[0]]'
    test_archive null-frame-delta 1
    relation "$claim" concrete_encodings '[[1],[1]]'
    test_archive duplicate-frame-delta 1
    relation "$claim" grounded '[[1]]'
    test_archive wrong-frame-delta 1
}

definitions='namespace MakotoPkg

inductive m_coder.T_Layout where
  | v_Fixed | v_Compact | v_Dense
deriving DecidableEq

structure m_coder.T_View where
  f_start : Int
  f_layout : MakotoPkg.m_coder.T_Layout
deriving DecidableEq

def m_coder.sf_nibble (x0_word : Int) : Int :=
  Makoto.bxor (64 : Nat) false (x0_word / (16 : Int)) (Makoto.Seq.get ([(0 : Int), (9051005139383707209 : Int), (18102010278767414418 : Int), (9704381199536204507 : Int), (7257036000092981153 : Int), (1814259000023245288 : Int), (11493583972846619443 : Int), (16292555063049989498 : Int), (14514072000185962306 : Int), (13040162471224305931 : Int), (3628518000046490576 : Int), (5746791986423309721 : Int), (12527462061959317731 : Int), (15006518869663149738 : Int), (6263731030979658865 : Int), (3131865515489829432 : Int)] : List Int) (Makoto.band (64 : Nat) false x0_word (15 : Int)))

def m_coder.sf_step (x0_previous : Int) (x0_byte : Int) : Int :=
  (18446744073709551615 : Int) - (MakotoPkg.m_coder.sf_nibble (MakotoPkg.m_coder.sf_nibble (Makoto.bxor (64 : Nat) false ((18446744073709551615 : Int) - x0_previous) x0_byte)))

def m_coder.sf_checksum (x0_data : List Int) (x0_start : Int) (x0_end : Int) : Int :=
  @dite Int ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ (((0 : Int) ≤ x0_start) ∧ ((x0_start ≤ x0_end) ∧ (x0_end ≤ (Makoto.Seq.len x0_data))))) (Classical.propDecidable _) (fun g0 => if c1 : x0_end = x0_start then (0 : Int) else (MakotoPkg.m_coder.sf_step (MakotoPkg.m_coder.sf_checksum x0_data x0_start (x0_end - (1 : Int))) (Makoto.Seq.get x0_data (x0_end - (1 : Int))))) (fun g0 => (0 : Int))
termination_by ((x0_end - x0_start) + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_coder.sf_offset (x0_layout : MakotoPkg.m_coder.T_Layout) (x0_alignment : Int) : Int :=
  if (x0_alignment = (0 : Int)) ∨ ((Makoto.band (64 : Nat) false x0_alignment ((x0_alignment - (1 : Int)) % (18446744073709551616 : Int))) ≠ (0 : Int)) then (0 : Int) else (if (x0_layout = MakotoPkg.m_coder.T_Layout.v_Dense) ∨ (x0_alignment ≤ (8 : Int)) then (40 : Int) else (if x0_alignment = (16 : Int) then (48 : Int) else (if x0_alignment = (32 : Int) then (64 : Int) else x0_alignment)))

def m_coder.sf_word (x0_data : List Int) (x0_at : Int) (x0_count : Int) : Int :=
  @dite Int ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ ((((0 : Int) ≤ x0_at) ∧ (((0 : Int) ≤ x0_count) ∧ (x0_count ≤ (8 : Int)))) ∧ ((x0_at + x0_count) ≤ (Makoto.Seq.len x0_data)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_count = (0 : Int) then (0 : Int) else (let b3_last : Int := x0_count - (1 : Int); Makoto.bor (64 : Nat) false (MakotoPkg.m_coder.sf_word x0_data x0_at b3_last) (((Makoto.Seq.get x0_data (x0_at + b3_last)) * (Makoto.pow2 (b3_last * (8 : Int)))) % (18446744073709551616 : Int)))) (fun g0 => (0 : Int))
termination_by (x0_count + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_coder.sf_magic (x0_data : List Int) : Prop :=
  ((((((Makoto.Seq.len x0_data) ≥ (40 : Int)) ∧ ((Makoto.Seq.get x0_data (0 : Int)) = (78 : Int))) ∧ ((Makoto.Seq.get x0_data (1 : Int)) = (82 : Int))) ∧ ((Makoto.Seq.get x0_data (2 : Int)) = (84 : Int))) ∧ ((Makoto.Seq.get x0_data (3 : Int)) = (48 : Int))) ∧ ((Makoto.Seq.get x0_data (4 : Int)) = (0 : Int))

def m_coder.sf_declared (x0_data : List Int) : MakotoPkg.m_coder.T_Layout :=
  if (Makoto.Seq.get x0_data (5 : Int)) = (1 : Int) then MakotoPkg.m_coder.T_Layout.v_Dense else (if (Makoto.Seq.get x0_data (39 : Int)) = (2 : Int) then MakotoPkg.m_coder.T_Layout.v_Compact else MakotoPkg.m_coder.T_Layout.v_Fixed)

def m_coder.sf_bounded_metadata (x0_data : List Int) (x0_schema : List Int) (x0_maximum : Int) : Prop :=
  (((((((Makoto.Seq.len x0_data) ≥ (40 : Int)) ∧ ((Makoto.Seq.len x0_schema) = (16 : Int))) ∧ (MakotoPkg.m_coder.sf_magic x0_data)) ∧ ((Makoto.Seq.get x0_data (22 : Int)) = (0 : Int))) ∧ ((((Makoto.Seq.get x0_data (5 : Int)) = (0 : Int)) ∧ (((Makoto.Seq.get x0_data (39 : Int)) = (0 : Int)) ∨ ((Makoto.Seq.get x0_data (39 : Int)) = (2 : Int)))) ∨ (((Makoto.Seq.get x0_data (5 : Int)) = (1 : Int)) ∧ ((Makoto.Seq.get x0_data (39 : Int)) = (0 : Int))))) ∧ (∀ b0_i : Int, (((0 : Int) ≤ b0_i) ∧ (b0_i < (16 : Int))) → ((Makoto.Seq.get x0_data ((6 : Int) + b0_i)) = (Makoto.Seq.get x0_schema b0_i)))) ∧ ((MakotoPkg.m_coder.sf_word x0_data (23 : Int) (8 : Int)) ≤ x0_maximum)

def m_coder.sf_metadata (x0_data : List Int) (x0_schema : List Int) : Prop :=
  MakotoPkg.m_coder.sf_bounded_metadata x0_data x0_schema (67108864 : Int)

def m_coder.sf_fits (x0_cap : Int) (x0_schema_len : Int) (x0_start : Int) (x0_used : Int) : Prop :=
  ((x0_schema_len = (16 : Int)) ∧ (((40 : Int) ≤ x0_start) ∧ ((x0_start ≤ x0_used) ∧ (x0_used ≤ x0_cap)))) ∧ ((x0_used - x0_start) ≤ (67108864 : Int))

def m_coder.sf_padded (x0_data : List Int) (x0_start : Int) : Prop :=
  (((40 : Int) ≤ x0_start) ∧ (x0_start ≤ (Makoto.Seq.len x0_data))) ∧ (∀ b3_i : Int, (((40 : Int) ≤ b3_i) ∧ (b3_i < x0_start)) → ((Makoto.Seq.get x0_data b3_i) = (0 : Int)))

def m_coder.sf_valid (x0_data : List Int) (x0_used : Int) (x0_schema : List Int) (x0_alignment : Int) : Prop :=
  ((((x0_used < (40 : Int)) ∨ (x0_used > (Makoto.Seq.len x0_data))) ∨ (¬(MakotoPkg.m_coder.sf_metadata x0_data x0_schema))) → False) ∧ ((¬(((x0_used < (40 : Int)) ∨ (x0_used > (Makoto.Seq.len x0_data))) ∨ (¬(MakotoPkg.m_coder.sf_metadata x0_data x0_schema)))) → ((((((40 : Int) ≤ (MakotoPkg.m_coder.sf_offset (MakotoPkg.m_coder.sf_declared x0_data) x0_alignment)) ∧ ((MakotoPkg.m_coder.sf_offset (MakotoPkg.m_coder.sf_declared x0_data) x0_alignment) ≤ x0_used)) ∧ ((MakotoPkg.m_coder.sf_word x0_data (23 : Int) (8 : Int)) = (x0_used - (MakotoPkg.m_coder.sf_offset (MakotoPkg.m_coder.sf_declared x0_data) x0_alignment)))) ∧ (MakotoPkg.m_coder.sf_padded x0_data (MakotoPkg.m_coder.sf_offset (MakotoPkg.m_coder.sf_declared x0_data) x0_alignment))) ∧ ((MakotoPkg.m_coder.sf_word x0_data (31 : Int) (8 : Int)) = (MakotoPkg.m_coder.sf_checksum x0_data (MakotoPkg.m_coder.sf_offset (MakotoPkg.m_coder.sf_declared x0_data) x0_alignment) x0_used))))

def m_coder.sf_wrote (x0_before : List Int) (x0_after : List Int) (x0_at : Int) (x0_next : Int) : Prop :=
  ((((0 : Int) ≤ x0_at) ∧ ((x0_at ≤ x0_next) ∧ (x0_next ≤ (Makoto.Seq.len x0_after)))) ∧ ((Makoto.Seq.len x0_before) = (Makoto.Seq.len x0_after))) ∧ (∀ b4_i : Int, (((0 : Int) ≤ b4_i) ∧ (b4_i < (Makoto.Seq.len x0_before))) → (((b4_i < x0_at) ∨ (b4_i ≥ x0_next)) → ((Makoto.Seq.get x0_after b4_i) = (Makoto.Seq.get x0_before b4_i))))

end MakotoPkg
'
defs=$(printf '%s' "$definitions" | tagged definitions)
claim='∀ (x0_prior : List Int) (x0_post : List Int) (x0_alias : List Int) (x0_data : List Int) (x0_mode : MakotoPkg.m_coder.T_Layout) (x0_schema : List Int) (x0_edit : List Int) (x0_final : List Int) (x0_pos : Int) (x0_second : Int) (x0_old : Int) (x0_new : Int) (x0_other : List Int) (x0_write : Option Int) (x0_finish : Option Int) (x0_read : Option MakotoPkg.m_coder.T_View),\n  (h1 : x0_alias = x0_post) →\n  (h2 : x0_mode = MakotoPkg.m_coder.T_Layout.v_Compact) →\n  (h3 : x0_finish = x0_write) →\n  (h4 : x0_finish = (some (51 : Int))) →\n  (h5 : x0_schema = (List.replicate (16 : Nat) (5 : Int))) →\n  (h6 : x0_other = (List.replicate (16 : Nat) (8 : Int))) →\n  (h7 : match x0_write with | some b0_n => ((((((((((((((40 : Int) + (3 : Int)) ≤ b0_n) ∧ (b0_n ≤ (Makoto.Seq.len x0_post))) ∧ ((Makoto.Seq.len x0_schema) = (16 : Int))) ∧ ((3 : Int) ≤ (Makoto.Seq.len x0_data))) ∧ ((3 : Int) ≤ (67108864 : Int))) ∧ (b0_n = ((MakotoPkg.m_coder.sf_offset x0_mode (16 : Int)) + (3 : Int)))) ∧ (MakotoPkg.m_coder.sf_valid x0_post b0_n x0_schema (16 : Int))) ∧ ((MakotoPkg.m_coder.sf_declared x0_post) = x0_mode)) ∧ (MakotoPkg.m_coder.sf_wrote x0_prior x0_post (0 : Int) b0_n)) ∧ (∀ b4_j : Int, (((0 : Int) ≤ b4_j) ∧ (b4_j < (3 : Int))) → ((Makoto.Seq.get x0_post ((MakotoPkg.m_coder.sf_offset x0_mode (16 : Int)) + b4_j)) = (Makoto.Seq.get x0_data b4_j)))) ∧ (∀ b5_j : Int, (((0 : Int) ≤ b5_j) ∧ (b5_j < (8 : Int))) → ((Makoto.Seq.get x0_post ((23 : Int) + b5_j)) = (((3 : Int) / (Makoto.pow2 (b5_j * (8 : Int)))) % (256 : Int))))) ∧ (∀ b6_j : Int, (((0 : Int) ≤ b6_j) ∧ (b6_j < (8 : Int))) → ((Makoto.Seq.get x0_post ((31 : Int) + b6_j)) = (((MakotoPkg.m_coder.sf_checksum x0_data (0 : Int) (3 : Int)) / (Makoto.pow2 (b6_j * (8 : Int)))) % (256 : Int))))) | none => ((x0_post = x0_prior) ∧ (((3 : Int) > (Makoto.Seq.len x0_data)) ∨ (¬(MakotoPkg.m_coder.sf_fits (Makoto.Seq.len x0_post) (Makoto.Seq.len x0_schema) (MakotoPkg.m_coder.sf_offset x0_mode (16 : Int)) ((MakotoPkg.m_coder.sf_offset x0_mode (16 : Int)) + (3 : Int))))))) →\n  (h8 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_post)) → (((0 : Int) ≤ (Makoto.Seq.get x0_post w0)) ∧ ((Makoto.Seq.get x0_post w0) ≤ (255 : Int))))) →\n  (h9 : x0_data = ([(8 : Int), (10 : Int), (11 : Int)] : List Int)) →\n  (h10 : x0_pos = (49 : Int)) →\n  (h11 : x0_edit = (Makoto.Seq.update x0_alias x0_pos (10 : Int))) →\n  (h12 : match x0_read with | some b0_f => (((((((((40 : Int) ≤ b0_f.f_start) ∧ (b0_f.f_start ≤ (51 : Int))) ∧ ((51 : Int) ≤ (Makoto.Seq.len x0_final))) ∧ ((Makoto.Seq.len x0_schema) = (16 : Int))) ∧ (((51 : Int) - b0_f.f_start) ≤ (67108864 : Int))) ∧ (MakotoPkg.m_coder.sf_valid x0_final (51 : Int) x0_schema (16 : Int))) ∧ (b0_f.f_layout = (MakotoPkg.m_coder.sf_declared x0_final))) ∧ (b0_f.f_start = (MakotoPkg.m_coder.sf_offset b0_f.f_layout (16 : Int)))) | none => (¬(MakotoPkg.m_coder.sf_valid x0_final (51 : Int) x0_schema (16 : Int)))) →\n  (h13 : x0_second = (50 : Int)) →\n  (h14 : x0_final = (Makoto.Seq.update x0_edit x0_second (10 : Int))) →\n  x0_read = (none : Option MakotoPkg.m_coder.T_View)'
frame_delta '/(h14 /s/(10 :/(11 :/'
claim='∀ (x0_prior : List Int) (x0_post : List Int) (x0_alias : List Int) (x0_data : List Int) (x0_mode : MakotoPkg.m_coder.T_Layout) (x0_schema : List Int) (x0_edit : List Int) (x0_final : List Int) (x0_pos : Int) (x0_second : Int) (x0_old : Int) (x0_new : Int) (x0_other : List Int) (x0_write : Option Int) (x0_finish : Option Int) (x0_read : Option MakotoPkg.m_coder.T_View),\n  (h1 : x0_alias = x0_post) →\n  (h2 : x0_mode = MakotoPkg.m_coder.T_Layout.v_Compact) →\n  (h3 : x0_finish = x0_write) →\n  (h4 : x0_finish = (some (51 : Int))) →\n  (h5 : x0_schema = (List.replicate (16 : Nat) (5 : Int))) →\n  (h6 : x0_other = (List.replicate (16 : Nat) (8 : Int))) →\n  (h7 : match x0_write with | some b0_n => ((((((((((((((40 : Int) + (3 : Int)) ≤ b0_n) ∧ (b0_n ≤ (Makoto.Seq.len x0_post))) ∧ ((Makoto.Seq.len x0_schema) = (16 : Int))) ∧ ((3 : Int) ≤ (Makoto.Seq.len x0_data))) ∧ ((3 : Int) ≤ (67108864 : Int))) ∧ (b0_n = ((MakotoPkg.m_coder.sf_offset x0_mode (16 : Int)) + (3 : Int)))) ∧ (MakotoPkg.m_coder.sf_valid x0_post b0_n x0_schema (16 : Int))) ∧ ((MakotoPkg.m_coder.sf_declared x0_post) = x0_mode)) ∧ (MakotoPkg.m_coder.sf_wrote x0_prior x0_post (0 : Int) b0_n)) ∧ (∀ b4_j : Int, (((0 : Int) ≤ b4_j) ∧ (b4_j < (3 : Int))) → ((Makoto.Seq.get x0_post ((MakotoPkg.m_coder.sf_offset x0_mode (16 : Int)) + b4_j)) = (Makoto.Seq.get x0_data b4_j)))) ∧ (∀ b5_j : Int, (((0 : Int) ≤ b5_j) ∧ (b5_j < (8 : Int))) → ((Makoto.Seq.get x0_post ((23 : Int) + b5_j)) = (((3 : Int) / (Makoto.pow2 (b5_j * (8 : Int)))) % (256 : Int))))) ∧ (∀ b6_j : Int, (((0 : Int) ≤ b6_j) ∧ (b6_j < (8 : Int))) → ((Makoto.Seq.get x0_post ((31 : Int) + b6_j)) = (((MakotoPkg.m_coder.sf_checksum x0_data (0 : Int) (3 : Int)) / (Makoto.pow2 (b6_j * (8 : Int)))) % (256 : Int))))) | none => ((x0_post = x0_prior) ∧ (((3 : Int) > (Makoto.Seq.len x0_data)) ∨ (¬(MakotoPkg.m_coder.sf_fits (Makoto.Seq.len x0_post) (Makoto.Seq.len x0_schema) (MakotoPkg.m_coder.sf_offset x0_mode (16 : Int)) ((MakotoPkg.m_coder.sf_offset x0_mode (16 : Int)) + (3 : Int))))))) →\n  (h8 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_post)) → (((0 : Int) ≤ (Makoto.Seq.get x0_post w0)) ∧ ((Makoto.Seq.get x0_post w0) ≤ (255 : Int))))) →\n  (h9 : x0_data = ([(8 : Int), (10 : Int), (11 : Int)] : List Int)) →\n  (h10 : x0_pos = (49 : Int)) →\n  (h11 : x0_edit = (Makoto.Seq.update x0_alias x0_pos (10 : Int))) →\n  (h12 : match x0_read with | some b0_f => (((((((((40 : Int) ≤ b0_f.f_start) ∧ (b0_f.f_start ≤ (51 : Int))) ∧ ((51 : Int) ≤ (Makoto.Seq.len x0_final))) ∧ ((Makoto.Seq.len x0_schema) = (16 : Int))) ∧ (((51 : Int) - b0_f.f_start) ≤ (67108864 : Int))) ∧ (MakotoPkg.m_coder.sf_valid x0_final (51 : Int) x0_schema (16 : Int))) ∧ (b0_f.f_layout = (MakotoPkg.m_coder.sf_declared x0_final))) ∧ (b0_f.f_start = (MakotoPkg.m_coder.sf_offset b0_f.f_layout (16 : Int)))) | none => (¬(MakotoPkg.m_coder.sf_valid x0_final (51 : Int) x0_schema (16 : Int)))) →\n  (h13 : x0_second = (38 : Int)) →\n  (h14 : x0_old = (Makoto.Seq.get x0_edit x0_second)) →\n  (h15 : x0_new = (Makoto.bxor (8 : Nat) false x0_old (8 : Int))) →\n  (h16 : x0_final = (Makoto.Seq.update x0_edit x0_second x0_new)) →\n  x0_read = (none : Option MakotoPkg.m_coder.T_View)'
frame_delta '/(h15 /s/(8 : Int)/(0 : Int)/'

definitions='namespace MakotoPkg

inductive m_coder.T_Layout where
  | v_Fixed | v_Compact | v_Dense
deriving DecidableEq

structure m_coder.T_View where
  f_layout : MakotoPkg.m_coder.T_Layout
  f_size : Int
  f_checksum : Int
deriving DecidableEq

def m_coder.sf_nibble (x0_word : Int) : Int :=
  Makoto.bxor (64 : Nat) false (x0_word / (16 : Int)) (Makoto.Seq.get ([(0 : Int), (9051005139383707209 : Int), (18102010278767414418 : Int), (9704381199536204507 : Int), (7257036000092981153 : Int), (1814259000023245288 : Int), (11493583972846619443 : Int), (16292555063049989498 : Int), (14514072000185962306 : Int), (13040162471224305931 : Int), (3628518000046490576 : Int), (5746791986423309721 : Int), (12527462061959317731 : Int), (15006518869663149738 : Int), (6263731030979658865 : Int), (3131865515489829432 : Int)] : List Int) (Makoto.band (64 : Nat) false x0_word (15 : Int)))

def m_coder.sf_step (x0_previous : Int) (x0_byte : Int) : Int :=
  (18446744073709551615 : Int) - (MakotoPkg.m_coder.sf_nibble (MakotoPkg.m_coder.sf_nibble (Makoto.bxor (64 : Nat) false ((18446744073709551615 : Int) - x0_previous) x0_byte)))

def m_coder.sf_checksum (x0_data : List Int) (x0_start : Int) (x0_end : Int) : Int :=
  @dite Int ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ (((0 : Int) ≤ x0_start) ∧ ((x0_start ≤ x0_end) ∧ (x0_end ≤ (Makoto.Seq.len x0_data))))) (Classical.propDecidable _) (fun g0 => if c1 : x0_end = x0_start then (0 : Int) else (MakotoPkg.m_coder.sf_step (MakotoPkg.m_coder.sf_checksum x0_data x0_start (x0_end - (1 : Int))) (Makoto.Seq.get x0_data (x0_end - (1 : Int))))) (fun g0 => (0 : Int))
termination_by ((x0_end - x0_start) + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_coder.sf_offset (x0_layout : MakotoPkg.m_coder.T_Layout) (x0_alignment : Int) : Int :=
  if (x0_alignment = (0 : Int)) ∨ ((Makoto.band (64 : Nat) false x0_alignment ((x0_alignment - (1 : Int)) % (18446744073709551616 : Int))) ≠ (0 : Int)) then (0 : Int) else (if (x0_layout = MakotoPkg.m_coder.T_Layout.v_Dense) ∨ (x0_alignment ≤ (8 : Int)) then (40 : Int) else (if x0_alignment = (16 : Int) then (48 : Int) else (if x0_alignment = (32 : Int) then (64 : Int) else x0_alignment)))

def m_coder.sf_word (x0_data : List Int) (x0_at : Int) (x0_count : Int) : Int :=
  @dite Int ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ ((((0 : Int) ≤ x0_at) ∧ (((0 : Int) ≤ x0_count) ∧ (x0_count ≤ (8 : Int)))) ∧ ((x0_at + x0_count) ≤ (Makoto.Seq.len x0_data)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_count = (0 : Int) then (0 : Int) else (let b3_last : Int := x0_count - (1 : Int); Makoto.bor (64 : Nat) false (MakotoPkg.m_coder.sf_word x0_data x0_at b3_last) (((Makoto.Seq.get x0_data (x0_at + b3_last)) * (Makoto.pow2 (b3_last * (8 : Int)))) % (18446744073709551616 : Int)))) (fun g0 => (0 : Int))
termination_by (x0_count + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_coder.sf_magic (x0_data : List Int) : Prop :=
  ((((((Makoto.Seq.len x0_data) ≥ (40 : Int)) ∧ ((Makoto.Seq.get x0_data (0 : Int)) = (78 : Int))) ∧ ((Makoto.Seq.get x0_data (1 : Int)) = (82 : Int))) ∧ ((Makoto.Seq.get x0_data (2 : Int)) = (84 : Int))) ∧ ((Makoto.Seq.get x0_data (3 : Int)) = (48 : Int))) ∧ ((Makoto.Seq.get x0_data (4 : Int)) = (0 : Int))

def m_coder.sf_declared (x0_data : List Int) : MakotoPkg.m_coder.T_Layout :=
  if (Makoto.Seq.get x0_data (5 : Int)) = (1 : Int) then MakotoPkg.m_coder.T_Layout.v_Dense else (if (Makoto.Seq.get x0_data (39 : Int)) = (2 : Int) then MakotoPkg.m_coder.T_Layout.v_Compact else MakotoPkg.m_coder.T_Layout.v_Fixed)

def m_coder.sf_bounded_metadata (x0_data : List Int) (x0_schema : List Int) (x0_maximum : Int) : Prop :=
  (((((((Makoto.Seq.len x0_data) ≥ (40 : Int)) ∧ ((Makoto.Seq.len x0_schema) = (16 : Int))) ∧ (MakotoPkg.m_coder.sf_magic x0_data)) ∧ ((Makoto.Seq.get x0_data (22 : Int)) = (0 : Int))) ∧ ((((Makoto.Seq.get x0_data (5 : Int)) = (0 : Int)) ∧ (((Makoto.Seq.get x0_data (39 : Int)) = (0 : Int)) ∨ ((Makoto.Seq.get x0_data (39 : Int)) = (2 : Int)))) ∨ (((Makoto.Seq.get x0_data (5 : Int)) = (1 : Int)) ∧ ((Makoto.Seq.get x0_data (39 : Int)) = (0 : Int))))) ∧ (∀ b0_i : Int, (((0 : Int) ≤ b0_i) ∧ (b0_i < (16 : Int))) → ((Makoto.Seq.get x0_data ((6 : Int) + b0_i)) = (Makoto.Seq.get x0_schema b0_i)))) ∧ ((MakotoPkg.m_coder.sf_word x0_data (23 : Int) (8 : Int)) ≤ x0_maximum)

def m_coder.sf_metadata (x0_data : List Int) (x0_schema : List Int) : Prop :=
  MakotoPkg.m_coder.sf_bounded_metadata x0_data x0_schema (67108864 : Int)

def m_coder.sf_fits (x0_cap : Int) (x0_schema_len : Int) (x0_start : Int) (x0_used : Int) : Prop :=
  ((x0_schema_len = (16 : Int)) ∧ (((40 : Int) ≤ x0_start) ∧ ((x0_start ≤ x0_used) ∧ (x0_used ≤ x0_cap)))) ∧ ((x0_used - x0_start) ≤ (67108864 : Int))

def m_coder.sf_padded (x0_data : List Int) (x0_start : Int) : Prop :=
  (((40 : Int) ≤ x0_start) ∧ (x0_start ≤ (Makoto.Seq.len x0_data))) ∧ (∀ b3_i : Int, (((40 : Int) ≤ b3_i) ∧ (b3_i < x0_start)) → ((Makoto.Seq.get x0_data b3_i) = (0 : Int)))

def m_coder.sf_valid (x0_data : List Int) (x0_used : Int) (x0_schema : List Int) (x0_alignment : Int) : Prop :=
  ((((x0_used < (40 : Int)) ∨ (x0_used > (Makoto.Seq.len x0_data))) ∨ (¬(MakotoPkg.m_coder.sf_metadata x0_data x0_schema))) → False) ∧ ((¬(((x0_used < (40 : Int)) ∨ (x0_used > (Makoto.Seq.len x0_data))) ∨ (¬(MakotoPkg.m_coder.sf_metadata x0_data x0_schema)))) → ((((((40 : Int) ≤ (MakotoPkg.m_coder.sf_offset (MakotoPkg.m_coder.sf_declared x0_data) x0_alignment)) ∧ ((MakotoPkg.m_coder.sf_offset (MakotoPkg.m_coder.sf_declared x0_data) x0_alignment) ≤ x0_used)) ∧ ((MakotoPkg.m_coder.sf_word x0_data (23 : Int) (8 : Int)) = (x0_used - (MakotoPkg.m_coder.sf_offset (MakotoPkg.m_coder.sf_declared x0_data) x0_alignment)))) ∧ (MakotoPkg.m_coder.sf_padded x0_data (MakotoPkg.m_coder.sf_offset (MakotoPkg.m_coder.sf_declared x0_data) x0_alignment))) ∧ ((MakotoPkg.m_coder.sf_word x0_data (31 : Int) (8 : Int)) = (MakotoPkg.m_coder.sf_checksum x0_data (MakotoPkg.m_coder.sf_offset (MakotoPkg.m_coder.sf_declared x0_data) x0_alignment) x0_used))))

def m_coder.sf_wrote (x0_before : List Int) (x0_after : List Int) (x0_at : Int) (x0_next : Int) : Prop :=
  ((((0 : Int) ≤ x0_at) ∧ ((x0_at ≤ x0_next) ∧ (x0_next ≤ (Makoto.Seq.len x0_after)))) ∧ ((Makoto.Seq.len x0_before) = (Makoto.Seq.len x0_after))) ∧ (∀ b4_i : Int, (((0 : Int) ≤ b4_i) ∧ (b4_i < (Makoto.Seq.len x0_before))) → (((b4_i < x0_at) ∨ (b4_i ≥ x0_next)) → ((Makoto.Seq.get x0_after b4_i) = (Makoto.Seq.get x0_before b4_i))))

end MakotoPkg
'
defs=$(printf '%s' "$definitions" | tagged definitions)
claim='∀ (x0_type : List Int) (x0_prior : List Int) (x0_mode : MakotoPkg.m_coder.T_Layout) (x0_write : Option Int) (x0_post : List Int) (x0_sealed_bytes : List Int) (t1_0 : Option Int) (x0_sealed : Option Int) (x0_buffer : List Int) (x0_edited : List Int) (x0_read : Option MakotoPkg.m_coder.T_View) (x0_handle : Option MakotoPkg.m_coder.T_View) (x0_v : MakotoPkg.m_coder.T_View) (t3_0 : MakotoPkg.m_coder.T_View) (x0_parsed : MakotoPkg.m_coder.T_View) (x0_lower : Option MakotoPkg.m_coder.T_View) (t4_0 : Option MakotoPkg.m_coder.T_View) (x0_too_large : Option MakotoPkg.m_coder.T_View) (x0_common : Option MakotoPkg.m_coder.T_View) (t5_0 : Option MakotoPkg.m_coder.T_View) (x0_default_bound : Option MakotoPkg.m_coder.T_View) (t6_0 : Int) (x0_flags : List Int) (x0_changed : Option MakotoPkg.m_coder.T_View) (t7_0 : Option MakotoPkg.m_coder.T_View) (x0_bad_flags : Option MakotoPkg.m_coder.T_View),\n  (h1 : x0_mode = MakotoPkg.m_coder.T_Layout.v_Compact) →\n  (h2 : match x0_write with | some b0_n => ((((((b0_n = (40 : Int)) ∧ (((40 : Int) ≤ b0_n) ∧ (b0_n ≤ (Makoto.Seq.len x0_post)))) ∧ ((Makoto.Seq.len x0_type) = (16 : Int))) ∧ (MakotoPkg.m_coder.sf_valid x0_post b0_n x0_type (8 : Int))) ∧ ((MakotoPkg.m_coder.sf_declared x0_post) = x0_mode)) ∧ (MakotoPkg.m_coder.sf_wrote x0_prior x0_post (0 : Int) (MakotoPkg.m_coder.sf_offset x0_mode (8 : Int)))) | none => ((x0_post = x0_prior) ∧ (¬(MakotoPkg.m_coder.sf_fits (Makoto.Seq.len x0_post) (Makoto.Seq.len x0_type) (MakotoPkg.m_coder.sf_offset x0_mode (8 : Int)) (40 : Int))))) →\n  (h3 : x0_sealed_bytes = x0_post) →\n  (h4 : t1_0 = x0_write) →\n  (h5 : x0_sealed = t1_0) →\n  (h6 : x0_sealed = (some (40 : Int))) →\n  (h7 : MakotoPkg.m_coder.sf_wrote x0_sealed_bytes x0_buffer (23 : Int) ((23 : Int) + (8 : Int))) →\n  (h8 : (MakotoPkg.m_coder.sf_word x0_buffer (23 : Int) (8 : Int)) = (67109001 : Int)) →\n  (h9 : x0_edited = x0_buffer) →\n  (h10 : match x0_read with | some b0_h => (((((MakotoPkg.m_coder.sf_bounded_metadata x0_edited x0_type (67109001 : Int)) ∧ (b0_h.f_size ≤ (67109001 : Int))) ∧ (b0_h.f_layout = (MakotoPkg.m_coder.sf_declared x0_edited))) ∧ (b0_h.f_size = (MakotoPkg.m_coder.sf_word x0_edited (23 : Int) (8 : Int)))) ∧ (b0_h.f_checksum = (MakotoPkg.m_coder.sf_word x0_edited (31 : Int) (8 : Int)))) | none => (¬(MakotoPkg.m_coder.sf_bounded_metadata x0_edited x0_type (67109001 : Int)))) →\n  (h11 : x0_handle = x0_read) →\n  (h12 : (Option.isSome x0_handle) = false) →\n  False'
frame_delta '/(h12 /s/= false/= true/'
claim='∀ (x0_type : List Int) (x0_prior : List Int) (x0_mode : MakotoPkg.m_coder.T_Layout) (x0_write : Option Int) (x0_post : List Int) (x0_sealed_bytes : List Int) (t1_0 : Option Int) (x0_sealed : Option Int) (x0_buffer : List Int) (x0_edited : List Int) (x0_read : Option MakotoPkg.m_coder.T_View) (x0_handle : Option MakotoPkg.m_coder.T_View) (x0_v : MakotoPkg.m_coder.T_View) (t3_0 : MakotoPkg.m_coder.T_View) (x0_parsed : MakotoPkg.m_coder.T_View) (x0_lower : Option MakotoPkg.m_coder.T_View) (t4_0 : Option MakotoPkg.m_coder.T_View) (x0_too_large : Option MakotoPkg.m_coder.T_View) (x0_common : Option MakotoPkg.m_coder.T_View) (t5_0 : Option MakotoPkg.m_coder.T_View) (x0_default_bound : Option MakotoPkg.m_coder.T_View) (t6_0 : Int) (x0_flags : List Int) (x0_changed : Option MakotoPkg.m_coder.T_View) (t7_0 : Option MakotoPkg.m_coder.T_View) (x0_bad_flags : Option MakotoPkg.m_coder.T_View),\n  (h1 : x0_mode = MakotoPkg.m_coder.T_Layout.v_Compact) →\n  (h2 : match x0_write with | some b0_n => ((((((b0_n = (40 : Int)) ∧ (((40 : Int) ≤ b0_n) ∧ (b0_n ≤ (Makoto.Seq.len x0_post)))) ∧ ((Makoto.Seq.len x0_type) = (16 : Int))) ∧ (MakotoPkg.m_coder.sf_valid x0_post b0_n x0_type (8 : Int))) ∧ ((MakotoPkg.m_coder.sf_declared x0_post) = x0_mode)) ∧ (MakotoPkg.m_coder.sf_wrote x0_prior x0_post (0 : Int) (MakotoPkg.m_coder.sf_offset x0_mode (8 : Int)))) | none => ((x0_post = x0_prior) ∧ (¬(MakotoPkg.m_coder.sf_fits (Makoto.Seq.len x0_post) (Makoto.Seq.len x0_type) (MakotoPkg.m_coder.sf_offset x0_mode (8 : Int)) (40 : Int))))) →\n  (h3 : x0_sealed_bytes = x0_post) →\n  (h4 : t1_0 = x0_write) →\n  (h5 : x0_sealed = t1_0) →\n  (h6 : x0_sealed = (some (40 : Int))) →\n  (h7 : MakotoPkg.m_coder.sf_wrote x0_sealed_bytes x0_buffer (23 : Int) ((23 : Int) + (8 : Int))) →\n  (h8 : (MakotoPkg.m_coder.sf_word x0_buffer (23 : Int) (8 : Int)) = (67109001 : Int)) →\n  (h9 : x0_edited = x0_buffer) →\n  (h10 : match x0_read with | some b0_h => (((((MakotoPkg.m_coder.sf_bounded_metadata x0_edited x0_type (67109001 : Int)) ∧ (b0_h.f_size ≤ (67109001 : Int))) ∧ (b0_h.f_layout = (MakotoPkg.m_coder.sf_declared x0_edited))) ∧ (b0_h.f_size = (MakotoPkg.m_coder.sf_word x0_edited (23 : Int) (8 : Int)))) ∧ (b0_h.f_checksum = (MakotoPkg.m_coder.sf_word x0_edited (31 : Int) (8 : Int)))) | none => (¬(MakotoPkg.m_coder.sf_bounded_metadata x0_edited x0_type (67109001 : Int)))) →\n  (h11 : x0_handle = x0_read) →\n  (h12 : (Option.isSome x0_handle) = true) →\n  (h13 : ((Option.isSome x0_handle) = true) → (x0_handle = (some x0_v))) →\n  (h14 : ((Option.isSome x0_handle) = true) → (t3_0 = x0_v)) →\n  (h15 : x0_parsed = t3_0) →\n  (h16 : match x0_lower with | some b0_h => (((((MakotoPkg.m_coder.sf_bounded_metadata x0_edited x0_type (67109000 : Int)) ∧ (b0_h.f_size ≤ (67109000 : Int))) ∧ (b0_h.f_layout = (MakotoPkg.m_coder.sf_declared x0_edited))) ∧ (b0_h.f_size = (MakotoPkg.m_coder.sf_word x0_edited (23 : Int) (8 : Int)))) ∧ (b0_h.f_checksum = (MakotoPkg.m_coder.sf_word x0_edited (31 : Int) (8 : Int)))) | none => (¬(MakotoPkg.m_coder.sf_bounded_metadata x0_edited x0_type (67109000 : Int)))) →\n  (h17 : t4_0 = x0_lower) →\n  (h18 : x0_too_large = t4_0) →\n  (h19 : match x0_common with | some b0_h => (((((((((((((((Makoto.Seq.len x0_edited) ≥ (40 : Int)) ∧ ((Makoto.Seq.len x0_type) = (16 : Int))) ∧ (b0_h.f_size ≤ (67108864 : Int))) ∧ ((Makoto.Seq.get x0_edited (0 : Int)) = (78 : Int))) ∧ ((Makoto.Seq.get x0_edited (1 : Int)) = (82 : Int))) ∧ ((Makoto.Seq.get x0_edited (2 : Int)) = (84 : Int))) ∧ ((Makoto.Seq.get x0_edited (3 : Int)) = (48 : Int))) ∧ ((Makoto.Seq.get x0_edited (4 : Int)) = (0 : Int))) ∧ ((Makoto.Seq.get x0_edited (22 : Int)) = (0 : Int))) ∧ (∀ b1_i : Int, (((0 : Int) ≤ b1_i) ∧ (b1_i < (16 : Int))) → ((Makoto.Seq.get x0_edited ((6 : Int) + b1_i)) = (Makoto.Seq.get x0_type b1_i)))) ∧ (MakotoPkg.m_coder.sf_metadata x0_edited x0_type)) ∧ (b0_h.f_layout = (MakotoPkg.m_coder.sf_declared x0_edited))) ∧ (b0_h.f_size = (MakotoPkg.m_coder.sf_word x0_edited (23 : Int) (8 : Int)))) ∧ (b0_h.f_checksum = (MakotoPkg.m_coder.sf_word x0_edited (31 : Int) (8 : Int)))) | none => (¬(MakotoPkg.m_coder.sf_metadata x0_edited x0_type))) →\n  (h20 : t5_0 = x0_common) →\n  (h21 : x0_default_bound = t5_0) →\n  (h22 : t6_0 = (39 : Int)) →\n  (h23 : x0_flags = (Makoto.Seq.update x0_edited t6_0 (255 : Int))) →\n  (h24 : match x0_changed with | some b0_h => (((((MakotoPkg.m_coder.sf_bounded_metadata x0_flags x0_type (67109001 : Int)) ∧ (b0_h.f_size ≤ (67109001 : Int))) ∧ (b0_h.f_layout = (MakotoPkg.m_coder.sf_declared x0_flags))) ∧ (b0_h.f_size = (MakotoPkg.m_coder.sf_word x0_flags (23 : Int) (8 : Int)))) ∧ (b0_h.f_checksum = (MakotoPkg.m_coder.sf_word x0_flags (31 : Int) (8 : Int)))) | none => (¬(MakotoPkg.m_coder.sf_bounded_metadata x0_flags x0_type (67109001 : Int)))) →\n  (h25 : t7_0 = x0_changed) →\n  (h26 : x0_bad_flags = t7_0) →\n  (((x0_parsed.f_size = (67109001 : Int)) ∧ (x0_too_large = (none : Option MakotoPkg.m_coder.T_View))) ∧ (x0_default_bound = (none : Option MakotoPkg.m_coder.T_View))) ∧ (x0_bad_flags = (none : Option MakotoPkg.m_coder.T_View))'
frame_delta '/x0_parsed.f_size/s/67109001 :/67109000 :/'
echo 'Checksum comparison and streamed payload limit controls passed.'

frame_seal() {
    relation "$claim" "$1" '[[1]]'
    mode="archive-replay-v61"
    test_archive prior-frame-seal 1
    mode="archive-replay-v62"
    test_archive exact-frame-seal 0
    bad=$(printf '%b' "$claim" | sed "$2")
    [ "$bad" != "$(printf '%b' "$claim")" ]
    bad=$(printf '%s\n' "$bad" | awk 'NR>1 {printf "\\n"} {printf "%s", $0}')
    relation "$bad" "$1" '[[1]]'
    test_archive changed-frame-bytes 1
    relation "$claim" "$1" '[[0]]'
    test_archive null-frame-seal 1
    relation "$claim" "$1" '[[1],[1]]'
    test_archive duplicate-frame-seal 1
    case "$1" in
        relational) relation "$claim" concrete_encodings '[[1]]' ;;
        *) relation "$claim" relational '[[1]]' ;;
    esac
    test_archive wrong-frame-seal 1
}

definitions='namespace MakotoPkg

inductive m_coder.T_Layout where
  | v_Fixed | v_Compact | v_Dense
deriving DecidableEq

structure m_coder.T_View where
  f_layout : MakotoPkg.m_coder.T_Layout
  f_size : Int
  f_checksum : Int
deriving DecidableEq

def m_coder.sf_nibble (x0_word : Int) : Int :=
  Makoto.bxor (64 : Nat) false (x0_word / (16 : Int)) (Makoto.Seq.get ([(0 : Int), (9051005139383707209 : Int), (18102010278767414418 : Int), (9704381199536204507 : Int), (7257036000092981153 : Int), (1814259000023245288 : Int), (11493583972846619443 : Int), (16292555063049989498 : Int), (14514072000185962306 : Int), (13040162471224305931 : Int), (3628518000046490576 : Int), (5746791986423309721 : Int), (12527462061959317731 : Int), (15006518869663149738 : Int), (6263731030979658865 : Int), (3131865515489829432 : Int)] : List Int) (Makoto.band (64 : Nat) false x0_word (15 : Int)))

def m_coder.sf_step (x0_previous : Int) (x0_byte : Int) : Int :=
  (18446744073709551615 : Int) - (MakotoPkg.m_coder.sf_nibble (MakotoPkg.m_coder.sf_nibble (Makoto.bxor (64 : Nat) false ((18446744073709551615 : Int) - x0_previous) x0_byte)))

def m_coder.sf_checksum (x0_data : List Int) (x0_start : Int) (x0_end : Int) : Int :=
  @dite Int ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ (((0 : Int) ≤ x0_start) ∧ ((x0_start ≤ x0_end) ∧ (x0_end ≤ (Makoto.Seq.len x0_data))))) (Classical.propDecidable _) (fun g0 => if c1 : x0_end = x0_start then (0 : Int) else (MakotoPkg.m_coder.sf_step (MakotoPkg.m_coder.sf_checksum x0_data x0_start (x0_end - (1 : Int))) (Makoto.Seq.get x0_data (x0_end - (1 : Int))))) (fun g0 => (0 : Int))
termination_by ((x0_end - x0_start) + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_coder.sf_offset (x0_layout : MakotoPkg.m_coder.T_Layout) (x0_alignment : Int) : Int :=
  if (x0_alignment = (0 : Int)) ∨ ((Makoto.band (64 : Nat) false x0_alignment ((x0_alignment - (1 : Int)) % (18446744073709551616 : Int))) ≠ (0 : Int)) then (0 : Int) else (if (x0_layout = MakotoPkg.m_coder.T_Layout.v_Dense) ∨ (x0_alignment ≤ (8 : Int)) then (40 : Int) else (if x0_alignment = (16 : Int) then (48 : Int) else (if x0_alignment = (32 : Int) then (64 : Int) else x0_alignment)))

def m_coder.sf_word (x0_data : List Int) (x0_at : Int) (x0_count : Int) : Int :=
  @dite Int ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ ((((0 : Int) ≤ x0_at) ∧ (((0 : Int) ≤ x0_count) ∧ (x0_count ≤ (8 : Int)))) ∧ ((x0_at + x0_count) ≤ (Makoto.Seq.len x0_data)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_count = (0 : Int) then (0 : Int) else (let b3_last : Int := x0_count - (1 : Int); Makoto.bor (64 : Nat) false (MakotoPkg.m_coder.sf_word x0_data x0_at b3_last) (((Makoto.Seq.get x0_data (x0_at + b3_last)) * (Makoto.pow2 (b3_last * (8 : Int)))) % (18446744073709551616 : Int)))) (fun g0 => (0 : Int))
termination_by (x0_count + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_coder.sf_magic (x0_data : List Int) : Prop :=
  ((((((Makoto.Seq.len x0_data) ≥ (40 : Int)) ∧ ((Makoto.Seq.get x0_data (0 : Int)) = (78 : Int))) ∧ ((Makoto.Seq.get x0_data (1 : Int)) = (82 : Int))) ∧ ((Makoto.Seq.get x0_data (2 : Int)) = (84 : Int))) ∧ ((Makoto.Seq.get x0_data (3 : Int)) = (48 : Int))) ∧ ((Makoto.Seq.get x0_data (4 : Int)) = (0 : Int))

def m_coder.sf_declared (x0_data : List Int) : MakotoPkg.m_coder.T_Layout :=
  if (Makoto.Seq.get x0_data (5 : Int)) = (1 : Int) then MakotoPkg.m_coder.T_Layout.v_Dense else (if (Makoto.Seq.get x0_data (39 : Int)) = (2 : Int) then MakotoPkg.m_coder.T_Layout.v_Compact else MakotoPkg.m_coder.T_Layout.v_Fixed)

def m_coder.sf_bounded_metadata (x0_data : List Int) (x0_schema : List Int) (x0_maximum : Int) : Prop :=
  (((((((Makoto.Seq.len x0_data) ≥ (40 : Int)) ∧ ((Makoto.Seq.len x0_schema) = (16 : Int))) ∧ (MakotoPkg.m_coder.sf_magic x0_data)) ∧ ((Makoto.Seq.get x0_data (22 : Int)) = (0 : Int))) ∧ ((((Makoto.Seq.get x0_data (5 : Int)) = (0 : Int)) ∧ (((Makoto.Seq.get x0_data (39 : Int)) = (0 : Int)) ∨ ((Makoto.Seq.get x0_data (39 : Int)) = (2 : Int)))) ∨ (((Makoto.Seq.get x0_data (5 : Int)) = (1 : Int)) ∧ ((Makoto.Seq.get x0_data (39 : Int)) = (0 : Int))))) ∧ (∀ b0_i : Int, (((0 : Int) ≤ b0_i) ∧ (b0_i < (16 : Int))) → ((Makoto.Seq.get x0_data ((6 : Int) + b0_i)) = (Makoto.Seq.get x0_schema b0_i)))) ∧ ((MakotoPkg.m_coder.sf_word x0_data (23 : Int) (8 : Int)) ≤ x0_maximum)

def m_coder.sf_metadata (x0_data : List Int) (x0_schema : List Int) : Prop :=
  MakotoPkg.m_coder.sf_bounded_metadata x0_data x0_schema (67108864 : Int)

def m_coder.sf_fits (x0_cap : Int) (x0_schema_len : Int) (x0_start : Int) (x0_used : Int) : Prop :=
  ((x0_schema_len = (16 : Int)) ∧ (((40 : Int) ≤ x0_start) ∧ ((x0_start ≤ x0_used) ∧ (x0_used ≤ x0_cap)))) ∧ ((x0_used - x0_start) ≤ (67108864 : Int))

def m_coder.sf_padded (x0_data : List Int) (x0_start : Int) : Prop :=
  (((40 : Int) ≤ x0_start) ∧ (x0_start ≤ (Makoto.Seq.len x0_data))) ∧ (∀ b3_i : Int, (((40 : Int) ≤ b3_i) ∧ (b3_i < x0_start)) → ((Makoto.Seq.get x0_data b3_i) = (0 : Int)))

def m_coder.sf_valid (x0_data : List Int) (x0_used : Int) (x0_schema : List Int) (x0_alignment : Int) : Prop :=
  ((((x0_used < (40 : Int)) ∨ (x0_used > (Makoto.Seq.len x0_data))) ∨ (¬(MakotoPkg.m_coder.sf_metadata x0_data x0_schema))) → False) ∧ ((¬(((x0_used < (40 : Int)) ∨ (x0_used > (Makoto.Seq.len x0_data))) ∨ (¬(MakotoPkg.m_coder.sf_metadata x0_data x0_schema)))) → ((((((40 : Int) ≤ (MakotoPkg.m_coder.sf_offset (MakotoPkg.m_coder.sf_declared x0_data) x0_alignment)) ∧ ((MakotoPkg.m_coder.sf_offset (MakotoPkg.m_coder.sf_declared x0_data) x0_alignment) ≤ x0_used)) ∧ ((MakotoPkg.m_coder.sf_word x0_data (23 : Int) (8 : Int)) = (x0_used - (MakotoPkg.m_coder.sf_offset (MakotoPkg.m_coder.sf_declared x0_data) x0_alignment)))) ∧ (MakotoPkg.m_coder.sf_padded x0_data (MakotoPkg.m_coder.sf_offset (MakotoPkg.m_coder.sf_declared x0_data) x0_alignment))) ∧ ((MakotoPkg.m_coder.sf_word x0_data (31 : Int) (8 : Int)) = (MakotoPkg.m_coder.sf_checksum x0_data (MakotoPkg.m_coder.sf_offset (MakotoPkg.m_coder.sf_declared x0_data) x0_alignment) x0_used))))

def m_coder.sf_wrote (x0_before : List Int) (x0_after : List Int) (x0_at : Int) (x0_next : Int) : Prop :=
  ((((0 : Int) ≤ x0_at) ∧ ((x0_at ≤ x0_next) ∧ (x0_next ≤ (Makoto.Seq.len x0_after)))) ∧ ((Makoto.Seq.len x0_before) = (Makoto.Seq.len x0_after))) ∧ (∀ b4_i : Int, (((0 : Int) ≤ b4_i) ∧ (b4_i < (Makoto.Seq.len x0_before))) → (((b4_i < x0_at) ∨ (b4_i ≥ x0_next)) → ((Makoto.Seq.get x0_after b4_i) = (Makoto.Seq.get x0_before b4_i))))

end MakotoPkg
'
defs=$(printf '%s' "$definitions" | tagged definitions)
claim='∀ (x0_type : List Int) (x0_input : List Int) (x0_mode : MakotoPkg.m_coder.T_Layout) (cr3 : Option Int) (x0_post : List Int) (x0_archive : List Int) (t1_0 : Option Int) (x0_sealed : Option Int) (cr5 : Int) (t2_0 : Int) (x0_first : Int) (cr7 : Int) (t3_0 : Int) (x0_second : Int) (cr9 : Int) (t4_0 : Int) (x0_crc : Int) (cr11 : Option MakotoPkg.m_coder.T_View) (t5_0 : Option MakotoPkg.m_coder.T_View) (x0_header : Option MakotoPkg.m_coder.T_View) (t6_0 : Int) (x0_edited : List Int) (cr17 : Option MakotoPkg.m_coder.T_View) (t7_0 : Option MakotoPkg.m_coder.T_View) (x0_huge : Option MakotoPkg.m_coder.T_View),\n  (h1 : x0_type = (List.replicate (16 : Nat) (7 : Int))) →\n  (h2 : x0_input = (List.replicate (42 : Nat) (29 : Int))) →\n  (h3 : x0_mode = MakotoPkg.m_coder.T_Layout.v_Compact) →\n  (h4 : ((0 : Int) ≤ (Makoto.Seq.len x0_post)) ∧ (((Makoto.Seq.len x0_post) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_post)) → (((0 : Int) ≤ (Makoto.Seq.get x0_post w0)) ∧ ((Makoto.Seq.get x0_post w0) ≤ (255 : Int))))))) →\n  (h5 : (Makoto.Seq.len x0_post) = (Makoto.Seq.len x0_input)) →\n  (h6 : match cr3 with | some b0_n => ((((((b0_n = (42 : Int)) ∧ (((40 : Int) ≤ b0_n) ∧ (b0_n ≤ (Makoto.Seq.len x0_post)))) ∧ ((Makoto.Seq.len x0_type) = (16 : Int))) ∧ (MakotoPkg.m_coder.sf_valid x0_post b0_n x0_type (8 : Int))) ∧ ((MakotoPkg.m_coder.sf_declared x0_post) = x0_mode)) ∧ (MakotoPkg.m_coder.sf_wrote x0_input x0_post (0 : Int) (MakotoPkg.m_coder.sf_offset x0_mode (8 : Int)))) | none => ((x0_post = x0_input) ∧ (¬(MakotoPkg.m_coder.sf_fits (Makoto.Seq.len x0_post) (Makoto.Seq.len x0_type) (MakotoPkg.m_coder.sf_offset x0_mode (8 : Int)) (42 : Int))))) →\n  (h7 : x0_archive = x0_post) →\n  (h8 : t1_0 = cr3) →\n  (h9 : x0_sealed = t1_0) →\n  (h10 : cr5 = (MakotoPkg.m_coder.sf_step (0 : Int) (29 : Int))) →\n  (h11 : t2_0 = cr5) →\n  (h12 : x0_first = t2_0) →\n  (h13 : cr7 = (MakotoPkg.m_coder.sf_step x0_first (29 : Int))) →\n  (h14 : t3_0 = cr7) →\n  (h15 : x0_second = t3_0) →\n  (h16 : match cr11 with | some b0_h => (((((((((((((((Makoto.Seq.len x0_archive) ≥ (40 : Int)) ∧ ((Makoto.Seq.len x0_type) = (16 : Int))) ∧ (b0_h.f_size ≤ (67108864 : Int))) ∧ ((Makoto.Seq.get x0_archive (0 : Int)) = (78 : Int))) ∧ ((Makoto.Seq.get x0_archive (1 : Int)) = (82 : Int))) ∧ ((Makoto.Seq.get x0_archive (2 : Int)) = (84 : Int))) ∧ ((Makoto.Seq.get x0_archive (3 : Int)) = (48 : Int))) ∧ ((Makoto.Seq.get x0_archive (4 : Int)) = (0 : Int))) ∧ ((Makoto.Seq.get x0_archive (22 : Int)) = (0 : Int))) ∧ (∀ b1_i : Int, (((0 : Int) ≤ b1_i) ∧ (b1_i < (16 : Int))) → ((Makoto.Seq.get x0_archive ((6 : Int) + b1_i)) = (Makoto.Seq.get x0_type b1_i)))) ∧ (MakotoPkg.m_coder.sf_metadata x0_archive x0_type)) ∧ (b0_h.f_layout = (MakotoPkg.m_coder.sf_declared x0_archive))) ∧ (b0_h.f_size = (MakotoPkg.m_coder.sf_word x0_archive (23 : Int) (8 : Int)))) ∧ (b0_h.f_checksum = (MakotoPkg.m_coder.sf_word x0_archive (31 : Int) (8 : Int)))) | none => (¬(MakotoPkg.m_coder.sf_metadata x0_archive x0_type))) →\n  (h17 : t5_0 = cr11) →\n  (h18 : x0_header = t5_0) →\n  (h19 : x0_sealed = (some (42 : Int))) →\n  x0_header = (some ({ f_layout := MakotoPkg.m_coder.T_Layout.v_Compact, f_size := (2 : Int), f_checksum := x0_second } : MakotoPkg.m_coder.T_View))'
frame_seal concrete_encodings '/(h13 /s/29 :/28 :/'
claim='∀ (x0_type : List Int) (x0_input : List Int) (x0_mode : MakotoPkg.m_coder.T_Layout) (cr3 : Option Int) (x0_post : List Int) (x0_archive : List Int) (t1_0 : Option Int) (x0_sealed : Option Int) (cr5 : Int) (t2_0 : Int) (x0_first : Int) (cr7 : Int) (t3_0 : Int) (x0_second : Int) (cr9 : Int) (t4_0 : Int) (x0_crc : Int) (cr11 : Option MakotoPkg.m_coder.T_View) (t5_0 : Option MakotoPkg.m_coder.T_View) (x0_header : Option MakotoPkg.m_coder.T_View) (t6_0 : Int) (x0_edited : List Int) (cr17 : Option MakotoPkg.m_coder.T_View) (t7_0 : Option MakotoPkg.m_coder.T_View) (x0_huge : Option MakotoPkg.m_coder.T_View),\n  (h1 : x0_type = (List.replicate (16 : Nat) (7 : Int))) →\n  (h2 : x0_input = (List.replicate (42 : Nat) (29 : Int))) →\n  (h3 : x0_mode = MakotoPkg.m_coder.T_Layout.v_Compact) →\n  (h4 : ((0 : Int) ≤ (Makoto.Seq.len x0_post)) ∧ (((Makoto.Seq.len x0_post) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_post)) → (((0 : Int) ≤ (Makoto.Seq.get x0_post w0)) ∧ ((Makoto.Seq.get x0_post w0) ≤ (255 : Int))))))) →\n  (h5 : (Makoto.Seq.len x0_post) = (Makoto.Seq.len x0_input)) →\n  (h6 : match cr3 with | some b0_n => ((((((b0_n = (42 : Int)) ∧ (((40 : Int) ≤ b0_n) ∧ (b0_n ≤ (Makoto.Seq.len x0_post)))) ∧ ((Makoto.Seq.len x0_type) = (16 : Int))) ∧ (MakotoPkg.m_coder.sf_valid x0_post b0_n x0_type (8 : Int))) ∧ ((MakotoPkg.m_coder.sf_declared x0_post) = x0_mode)) ∧ (MakotoPkg.m_coder.sf_wrote x0_input x0_post (0 : Int) (MakotoPkg.m_coder.sf_offset x0_mode (8 : Int)))) | none => ((x0_post = x0_input) ∧ (¬(MakotoPkg.m_coder.sf_fits (Makoto.Seq.len x0_post) (Makoto.Seq.len x0_type) (MakotoPkg.m_coder.sf_offset x0_mode (8 : Int)) (42 : Int))))) →\n  (h7 : x0_archive = x0_post) →\n  (h8 : t1_0 = cr3) →\n  (h9 : x0_sealed = t1_0) →\n  (h10 : t6_0 = (30 : Int)) →\n  (h11 : x0_edited = (Makoto.Seq.update x0_archive t6_0 (1 : Int))) →\n  (h12 : match cr17 with | some b0_h => (((((((((((((((Makoto.Seq.len x0_edited) ≥ (40 : Int)) ∧ ((Makoto.Seq.len x0_type) = (16 : Int))) ∧ (b0_h.f_size ≤ (67108864 : Int))) ∧ ((Makoto.Seq.get x0_edited (0 : Int)) = (78 : Int))) ∧ ((Makoto.Seq.get x0_edited (1 : Int)) = (82 : Int))) ∧ ((Makoto.Seq.get x0_edited (2 : Int)) = (84 : Int))) ∧ ((Makoto.Seq.get x0_edited (3 : Int)) = (48 : Int))) ∧ ((Makoto.Seq.get x0_edited (4 : Int)) = (0 : Int))) ∧ ((Makoto.Seq.get x0_edited (22 : Int)) = (0 : Int))) ∧ (∀ b1_i : Int, (((0 : Int) ≤ b1_i) ∧ (b1_i < (16 : Int))) → ((Makoto.Seq.get x0_edited ((6 : Int) + b1_i)) = (Makoto.Seq.get x0_type b1_i)))) ∧ (MakotoPkg.m_coder.sf_metadata x0_edited x0_type)) ∧ (b0_h.f_layout = (MakotoPkg.m_coder.sf_declared x0_edited))) ∧ (b0_h.f_size = (MakotoPkg.m_coder.sf_word x0_edited (23 : Int) (8 : Int)))) ∧ (b0_h.f_checksum = (MakotoPkg.m_coder.sf_word x0_edited (31 : Int) (8 : Int)))) | none => (¬(MakotoPkg.m_coder.sf_metadata x0_edited x0_type))) →\n  (h13 : t7_0 = cr17) →\n  (h14 : x0_huge = t7_0) →\n  x0_huge = (none : Option MakotoPkg.m_coder.T_View)'
frame_seal concrete_encodings '/(h11 /s/(1 :/(0 :/'

definitions='namespace MakotoPkg

inductive m_coder.T_Layout where
  | v_Fixed | v_Compact | v_Dense
deriving DecidableEq

structure m_coder.T_View where
  f_start : Int
  f_layout : MakotoPkg.m_coder.T_Layout
deriving DecidableEq

def m_coder.sf_nibble (x0_word : Int) : Int :=
  Makoto.bxor (64 : Nat) false (x0_word / (16 : Int)) (Makoto.Seq.get ([(0 : Int), (9051005139383707209 : Int), (18102010278767414418 : Int), (9704381199536204507 : Int), (7257036000092981153 : Int), (1814259000023245288 : Int), (11493583972846619443 : Int), (16292555063049989498 : Int), (14514072000185962306 : Int), (13040162471224305931 : Int), (3628518000046490576 : Int), (5746791986423309721 : Int), (12527462061959317731 : Int), (15006518869663149738 : Int), (6263731030979658865 : Int), (3131865515489829432 : Int)] : List Int) (Makoto.band (64 : Nat) false x0_word (15 : Int)))

def m_coder.sf_step (x0_previous : Int) (x0_byte : Int) : Int :=
  (18446744073709551615 : Int) - (MakotoPkg.m_coder.sf_nibble (MakotoPkg.m_coder.sf_nibble (Makoto.bxor (64 : Nat) false ((18446744073709551615 : Int) - x0_previous) x0_byte)))

def m_coder.sf_checksum (x0_data : List Int) (x0_start : Int) (x0_end : Int) : Int :=
  @dite Int ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ (((0 : Int) ≤ x0_start) ∧ ((x0_start ≤ x0_end) ∧ (x0_end ≤ (Makoto.Seq.len x0_data))))) (Classical.propDecidable _) (fun g0 => if c1 : x0_end = x0_start then (0 : Int) else (MakotoPkg.m_coder.sf_step (MakotoPkg.m_coder.sf_checksum x0_data x0_start (x0_end - (1 : Int))) (Makoto.Seq.get x0_data (x0_end - (1 : Int))))) (fun g0 => (0 : Int))
termination_by ((x0_end - x0_start) + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_coder.sf_offset (x0_layout : MakotoPkg.m_coder.T_Layout) (x0_alignment : Int) : Int :=
  if (x0_alignment = (0 : Int)) ∨ ((Makoto.band (64 : Nat) false x0_alignment ((x0_alignment - (1 : Int)) % (18446744073709551616 : Int))) ≠ (0 : Int)) then (0 : Int) else (if (x0_layout = MakotoPkg.m_coder.T_Layout.v_Dense) ∨ (x0_alignment ≤ (8 : Int)) then (40 : Int) else (if x0_alignment = (16 : Int) then (48 : Int) else (if x0_alignment = (32 : Int) then (64 : Int) else x0_alignment)))

def m_coder.sf_word (x0_data : List Int) (x0_at : Int) (x0_count : Int) : Int :=
  @dite Int ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ ((((0 : Int) ≤ x0_at) ∧ (((0 : Int) ≤ x0_count) ∧ (x0_count ≤ (8 : Int)))) ∧ ((x0_at + x0_count) ≤ (Makoto.Seq.len x0_data)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_count = (0 : Int) then (0 : Int) else (let b3_last : Int := x0_count - (1 : Int); Makoto.bor (64 : Nat) false (MakotoPkg.m_coder.sf_word x0_data x0_at b3_last) (((Makoto.Seq.get x0_data (x0_at + b3_last)) * (Makoto.pow2 (b3_last * (8 : Int)))) % (18446744073709551616 : Int)))) (fun g0 => (0 : Int))
termination_by (x0_count + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_coder.sf_magic (x0_data : List Int) : Prop :=
  ((((((Makoto.Seq.len x0_data) ≥ (40 : Int)) ∧ ((Makoto.Seq.get x0_data (0 : Int)) = (78 : Int))) ∧ ((Makoto.Seq.get x0_data (1 : Int)) = (82 : Int))) ∧ ((Makoto.Seq.get x0_data (2 : Int)) = (84 : Int))) ∧ ((Makoto.Seq.get x0_data (3 : Int)) = (48 : Int))) ∧ ((Makoto.Seq.get x0_data (4 : Int)) = (0 : Int))

def m_coder.sf_declared (x0_data : List Int) : MakotoPkg.m_coder.T_Layout :=
  if (Makoto.Seq.get x0_data (5 : Int)) = (1 : Int) then MakotoPkg.m_coder.T_Layout.v_Dense else (if (Makoto.Seq.get x0_data (39 : Int)) = (2 : Int) then MakotoPkg.m_coder.T_Layout.v_Compact else MakotoPkg.m_coder.T_Layout.v_Fixed)

def m_coder.sf_bounded_metadata (x0_data : List Int) (x0_schema : List Int) (x0_maximum : Int) : Prop :=
  (((((((Makoto.Seq.len x0_data) ≥ (40 : Int)) ∧ ((Makoto.Seq.len x0_schema) = (16 : Int))) ∧ (MakotoPkg.m_coder.sf_magic x0_data)) ∧ ((Makoto.Seq.get x0_data (22 : Int)) = (0 : Int))) ∧ ((((Makoto.Seq.get x0_data (5 : Int)) = (0 : Int)) ∧ (((Makoto.Seq.get x0_data (39 : Int)) = (0 : Int)) ∨ ((Makoto.Seq.get x0_data (39 : Int)) = (2 : Int)))) ∨ (((Makoto.Seq.get x0_data (5 : Int)) = (1 : Int)) ∧ ((Makoto.Seq.get x0_data (39 : Int)) = (0 : Int))))) ∧ (∀ b0_i : Int, (((0 : Int) ≤ b0_i) ∧ (b0_i < (16 : Int))) → ((Makoto.Seq.get x0_data ((6 : Int) + b0_i)) = (Makoto.Seq.get x0_schema b0_i)))) ∧ ((MakotoPkg.m_coder.sf_word x0_data (23 : Int) (8 : Int)) ≤ x0_maximum)

def m_coder.sf_metadata (x0_data : List Int) (x0_schema : List Int) : Prop :=
  MakotoPkg.m_coder.sf_bounded_metadata x0_data x0_schema (67108864 : Int)

def m_coder.sf_fits (x0_cap : Int) (x0_schema_len : Int) (x0_start : Int) (x0_used : Int) : Prop :=
  ((x0_schema_len = (16 : Int)) ∧ (((40 : Int) ≤ x0_start) ∧ ((x0_start ≤ x0_used) ∧ (x0_used ≤ x0_cap)))) ∧ ((x0_used - x0_start) ≤ (67108864 : Int))

def m_coder.sf_padded (x0_data : List Int) (x0_start : Int) : Prop :=
  (((40 : Int) ≤ x0_start) ∧ (x0_start ≤ (Makoto.Seq.len x0_data))) ∧ (∀ b3_i : Int, (((40 : Int) ≤ b3_i) ∧ (b3_i < x0_start)) → ((Makoto.Seq.get x0_data b3_i) = (0 : Int)))

def m_coder.sf_valid (x0_data : List Int) (x0_used : Int) (x0_schema : List Int) (x0_alignment : Int) : Prop :=
  ((((x0_used < (40 : Int)) ∨ (x0_used > (Makoto.Seq.len x0_data))) ∨ (¬(MakotoPkg.m_coder.sf_metadata x0_data x0_schema))) → False) ∧ ((¬(((x0_used < (40 : Int)) ∨ (x0_used > (Makoto.Seq.len x0_data))) ∨ (¬(MakotoPkg.m_coder.sf_metadata x0_data x0_schema)))) → ((((((40 : Int) ≤ (MakotoPkg.m_coder.sf_offset (MakotoPkg.m_coder.sf_declared x0_data) x0_alignment)) ∧ ((MakotoPkg.m_coder.sf_offset (MakotoPkg.m_coder.sf_declared x0_data) x0_alignment) ≤ x0_used)) ∧ ((MakotoPkg.m_coder.sf_word x0_data (23 : Int) (8 : Int)) = (x0_used - (MakotoPkg.m_coder.sf_offset (MakotoPkg.m_coder.sf_declared x0_data) x0_alignment)))) ∧ (MakotoPkg.m_coder.sf_padded x0_data (MakotoPkg.m_coder.sf_offset (MakotoPkg.m_coder.sf_declared x0_data) x0_alignment))) ∧ ((MakotoPkg.m_coder.sf_word x0_data (31 : Int) (8 : Int)) = (MakotoPkg.m_coder.sf_checksum x0_data (MakotoPkg.m_coder.sf_offset (MakotoPkg.m_coder.sf_declared x0_data) x0_alignment) x0_used))))

def m_coder.sf_wrote (x0_before : List Int) (x0_after : List Int) (x0_at : Int) (x0_next : Int) : Prop :=
  ((((0 : Int) ≤ x0_at) ∧ ((x0_at ≤ x0_next) ∧ (x0_next ≤ (Makoto.Seq.len x0_after)))) ∧ ((Makoto.Seq.len x0_before) = (Makoto.Seq.len x0_after))) ∧ (∀ b4_i : Int, (((0 : Int) ≤ b4_i) ∧ (b4_i < (Makoto.Seq.len x0_before))) → (((b4_i < x0_at) ∨ (b4_i ≥ x0_next)) → ((Makoto.Seq.get x0_after b4_i) = (Makoto.Seq.get x0_before b4_i))))

end MakotoPkg
'
defs=$(printf '%s' "$definitions" | tagged definitions)
claim='∀ (x0_prior : List Int) (x0_a : List Int) (x0_b : List Int) (x0_c : List Int) (x0_mode : MakotoPkg.m_coder.T_Layout) (x0_schema : List Int) (x0_absent : List Int) (x0_first : Option Int) (x0_second : Option Int) (x0_third : Option Int) (x0_reader : Option MakotoPkg.m_coder.T_View),\n  (h1 : x0_mode = MakotoPkg.m_coder.T_Layout.v_Dense) →\n  (h2 : x0_schema = (List.replicate (16 : Nat) (2 : Int))) →\n  (h3 : x0_absent = ([] : List Int)) →\n  (h4 : (Makoto.Seq.len x0_prior) = (48 : Int)) →\n  (h5 : (Makoto.Seq.len x0_a) = (Makoto.Seq.len x0_prior)) →\n  (h6 : (Makoto.Seq.len x0_b) = (Makoto.Seq.len x0_a)) →\n  (h7 : (Makoto.Seq.len x0_c) = (Makoto.Seq.len x0_b)) →\n  (h8 : match x0_first with | some b0_n => ((((((b0_n = (39 : Int)) ∧ (((40 : Int) ≤ b0_n) ∧ (b0_n ≤ (Makoto.Seq.len x0_a)))) ∧ ((Makoto.Seq.len x0_schema) = (16 : Int))) ∧ (MakotoPkg.m_coder.sf_valid x0_a b0_n x0_schema (8 : Int))) ∧ ((MakotoPkg.m_coder.sf_declared x0_a) = x0_mode)) ∧ (MakotoPkg.m_coder.sf_wrote x0_prior x0_a (0 : Int) (MakotoPkg.m_coder.sf_offset x0_mode (8 : Int)))) | none => ((x0_a = x0_prior) ∧ (¬(MakotoPkg.m_coder.sf_fits (Makoto.Seq.len x0_a) (Makoto.Seq.len x0_schema) (MakotoPkg.m_coder.sf_offset x0_mode (8 : Int)) (39 : Int))))) →\n  (h9 : match x0_second with | some b0_n => ((((((b0_n = (49 : Int)) ∧ (((40 : Int) ≤ b0_n) ∧ (b0_n ≤ (Makoto.Seq.len x0_b)))) ∧ ((Makoto.Seq.len x0_schema) = (16 : Int))) ∧ (MakotoPkg.m_coder.sf_valid x0_b b0_n x0_schema (8 : Int))) ∧ ((MakotoPkg.m_coder.sf_declared x0_b) = x0_mode)) ∧ (MakotoPkg.m_coder.sf_wrote x0_a x0_b (0 : Int) (MakotoPkg.m_coder.sf_offset x0_mode (8 : Int)))) | none => ((x0_b = x0_a) ∧ (¬(MakotoPkg.m_coder.sf_fits (Makoto.Seq.len x0_b) (Makoto.Seq.len x0_schema) (MakotoPkg.m_coder.sf_offset x0_mode (8 : Int)) (49 : Int))))) →\n  (h10 : match x0_third with | some b0_n => ((((((b0_n = (40 : Int)) ∧ (((40 : Int) ≤ b0_n) ∧ (b0_n ≤ (Makoto.Seq.len x0_c)))) ∧ ((Makoto.Seq.len x0_absent) = (16 : Int))) ∧ (MakotoPkg.m_coder.sf_valid x0_c b0_n x0_absent (8 : Int))) ∧ ((MakotoPkg.m_coder.sf_declared x0_c) = x0_mode)) ∧ (MakotoPkg.m_coder.sf_wrote x0_b x0_c (0 : Int) (MakotoPkg.m_coder.sf_offset x0_mode (8 : Int)))) | none => ((x0_c = x0_b) ∧ (¬(MakotoPkg.m_coder.sf_fits (Makoto.Seq.len x0_c) (Makoto.Seq.len x0_absent) (MakotoPkg.m_coder.sf_offset x0_mode (8 : Int)) (40 : Int))))) →\n  (((x0_first = (none : Option Int)) ∧ (x0_second = (none : Option Int))) ∧ (x0_third = (none : Option Int))) ∧ (x0_c = x0_prior)'
frame_seal relational '/(h8 /s/39 :/40 :/g'
claim='∀ (x0_type : List Int) (x0_buffer : List Int) (x0_start : List Int) (x0_source : List Int) (x0_one : List Int) (x0_edited : List Int) (x0_direct : List Int) (x0_built : List Int) (x0_left : MakotoPkg.m_coder.T_Layout) (x0_right : MakotoPkg.m_coder.T_Layout) (x0_written : Option Int) (x0_sealed : Option Int) (x0_pos : Int) (x0_next : Int),\n  (h1 : x0_type = (List.replicate (16 : Nat) (9 : Int))) →\n  (h2 : x0_buffer = (List.replicate (52 : Nat) (99 : Int))) →\n  (h3 : x0_start = (List.replicate (52 : Nat) (99 : Int))) →\n  (h4 : x0_source = ([(3 : Int), (4 : Int)] : List Int)) →\n  (h5 : x0_pos = (48 : Int)) →\n  (h6 : x0_next = (49 : Int)) →\n  (h7 : x0_one = (Makoto.Seq.update x0_start x0_pos (3 : Int))) →\n  (h8 : x0_edited = (Makoto.Seq.update x0_one x0_next (4 : Int))) →\n  (h9 : x0_left = MakotoPkg.m_coder.T_Layout.v_Compact) →\n  (h10 : x0_right = MakotoPkg.m_coder.T_Layout.v_Compact) →\n  (h11 : ((0 : Int) ≤ (Makoto.Seq.len x0_direct)) ∧ (((Makoto.Seq.len x0_direct) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_direct)) → (((0 : Int) ≤ (Makoto.Seq.get x0_direct w0)) ∧ ((Makoto.Seq.get x0_direct w0) ≤ (255 : Int))))))) →\n  (h12 : (Makoto.Seq.len x0_direct) = (Makoto.Seq.len x0_buffer)) →\n  (h13 : match x0_written with | some b0_n => ((((((((((((((40 : Int) + (2 : Int)) ≤ b0_n) ∧ (b0_n ≤ (Makoto.Seq.len x0_direct))) ∧ ((Makoto.Seq.len x0_type) = (16 : Int))) ∧ ((2 : Int) ≤ (Makoto.Seq.len x0_source))) ∧ ((2 : Int) ≤ (67108864 : Int))) ∧ (b0_n = ((MakotoPkg.m_coder.sf_offset x0_left (16 : Int)) + (2 : Int)))) ∧ (MakotoPkg.m_coder.sf_valid x0_direct b0_n x0_type (16 : Int))) ∧ ((MakotoPkg.m_coder.sf_declared x0_direct) = x0_left)) ∧ (MakotoPkg.m_coder.sf_wrote x0_buffer x0_direct (0 : Int) b0_n)) ∧ (∀ b4_j : Int, (((0 : Int) ≤ b4_j) ∧ (b4_j < (2 : Int))) → ((Makoto.Seq.get x0_direct ((MakotoPkg.m_coder.sf_offset x0_left (16 : Int)) + b4_j)) = (Makoto.Seq.get x0_source b4_j)))) ∧ (∀ b5_j : Int, (((0 : Int) ≤ b5_j) ∧ (b5_j < (8 : Int))) → ((Makoto.Seq.get x0_direct ((23 : Int) + b5_j)) = (((2 : Int) / (Makoto.pow2 (b5_j * (8 : Int)))) % (256 : Int))))) ∧ (∀ b6_j : Int, (((0 : Int) ≤ b6_j) ∧ (b6_j < (8 : Int))) → ((Makoto.Seq.get x0_direct ((31 : Int) + b6_j)) = (((MakotoPkg.m_coder.sf_checksum x0_source (0 : Int) (2 : Int)) / (Makoto.pow2 (b6_j * (8 : Int)))) % (256 : Int))))) | none => ((x0_direct = x0_buffer) ∧ (((2 : Int) > (Makoto.Seq.len x0_source)) ∨ (¬(MakotoPkg.m_coder.sf_fits (Makoto.Seq.len x0_direct) (Makoto.Seq.len x0_type) (MakotoPkg.m_coder.sf_offset x0_left (16 : Int)) ((MakotoPkg.m_coder.sf_offset x0_left (16 : Int)) + (2 : Int))))))) →\n  (h14 : ((0 : Int) ≤ (Makoto.Seq.len x0_built)) ∧ (((Makoto.Seq.len x0_built) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_built)) → (((0 : Int) ≤ (Makoto.Seq.get x0_built w0)) ∧ ((Makoto.Seq.get x0_built w0) ≤ (255 : Int))))))) →\n  (h15 : (Makoto.Seq.len x0_built) = (Makoto.Seq.len x0_edited)) →\n  (h16 : match x0_sealed with | some b0_n => ((((((b0_n = (50 : Int)) ∧ (((40 : Int) ≤ b0_n) ∧ (b0_n ≤ (Makoto.Seq.len x0_built)))) ∧ ((Makoto.Seq.len x0_type) = (16 : Int))) ∧ (MakotoPkg.m_coder.sf_valid x0_built b0_n x0_type (16 : Int))) ∧ ((MakotoPkg.m_coder.sf_declared x0_built) = x0_right)) ∧ (MakotoPkg.m_coder.sf_wrote x0_edited x0_built (0 : Int) (MakotoPkg.m_coder.sf_offset x0_right (16 : Int)))) | none => ((x0_built = x0_edited) ∧ (¬(MakotoPkg.m_coder.sf_fits (Makoto.Seq.len x0_built) (Makoto.Seq.len x0_type) (MakotoPkg.m_coder.sf_offset x0_right (16 : Int)) (50 : Int))))) →\n  ((x0_written = (some (50 : Int))) ∧ (x0_sealed = x0_written)) ∧ (x0_built = x0_direct)'
frame_seal concrete_encodings '/(h4 /s/(4 :/(9 :/'
claim='∀ (x0_type : List Int) (x0_buffer : List Int) (x0_start : List Int) (x0_source : List Int) (x0_one : List Int) (x0_edited : List Int) (x0_direct : List Int) (x0_built : List Int) (x0_left : MakotoPkg.m_coder.T_Layout) (x0_right : MakotoPkg.m_coder.T_Layout) (x0_written : Option Int) (x0_sealed : Option Int) (x0_pos : Int) (x0_next : Int),\n  (h1 : x0_type = (List.replicate (16 : Nat) (9 : Int))) →\n  (h2 : x0_buffer = (List.replicate (52 : Nat) (99 : Int))) →\n  (h3 : x0_start = (List.replicate (52 : Nat) (99 : Int))) →\n  (h4 : x0_source = ([(3 : Int), (4 : Int)] : List Int)) →\n  (h5 : x0_pos = (40 : Int)) →\n  (h6 : x0_next = (41 : Int)) →\n  (h7 : x0_one = (Makoto.Seq.update x0_start x0_pos (3 : Int))) →\n  (h8 : x0_edited = (Makoto.Seq.update x0_one x0_next (4 : Int))) →\n  (h9 : x0_left = MakotoPkg.m_coder.T_Layout.v_Dense) →\n  (h10 : x0_right = MakotoPkg.m_coder.T_Layout.v_Dense) →\n  (h11 : ((0 : Int) ≤ (Makoto.Seq.len x0_direct)) ∧ (((Makoto.Seq.len x0_direct) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_direct)) → (((0 : Int) ≤ (Makoto.Seq.get x0_direct w0)) ∧ ((Makoto.Seq.get x0_direct w0) ≤ (255 : Int))))))) →\n  (h12 : (Makoto.Seq.len x0_direct) = (Makoto.Seq.len x0_buffer)) →\n  (h13 : match x0_written with | some b0_n => ((((((((((((((40 : Int) + (2 : Int)) ≤ b0_n) ∧ (b0_n ≤ (Makoto.Seq.len x0_direct))) ∧ ((Makoto.Seq.len x0_type) = (16 : Int))) ∧ ((2 : Int) ≤ (Makoto.Seq.len x0_source))) ∧ ((2 : Int) ≤ (67108864 : Int))) ∧ (b0_n = ((MakotoPkg.m_coder.sf_offset x0_left (16 : Int)) + (2 : Int)))) ∧ (MakotoPkg.m_coder.sf_valid x0_direct b0_n x0_type (16 : Int))) ∧ ((MakotoPkg.m_coder.sf_declared x0_direct) = x0_left)) ∧ (MakotoPkg.m_coder.sf_wrote x0_buffer x0_direct (0 : Int) b0_n)) ∧ (∀ b4_j : Int, (((0 : Int) ≤ b4_j) ∧ (b4_j < (2 : Int))) → ((Makoto.Seq.get x0_direct ((MakotoPkg.m_coder.sf_offset x0_left (16 : Int)) + b4_j)) = (Makoto.Seq.get x0_source b4_j)))) ∧ (∀ b5_j : Int, (((0 : Int) ≤ b5_j) ∧ (b5_j < (8 : Int))) → ((Makoto.Seq.get x0_direct ((23 : Int) + b5_j)) = (((2 : Int) / (Makoto.pow2 (b5_j * (8 : Int)))) % (256 : Int))))) ∧ (∀ b6_j : Int, (((0 : Int) ≤ b6_j) ∧ (b6_j < (8 : Int))) → ((Makoto.Seq.get x0_direct ((31 : Int) + b6_j)) = (((MakotoPkg.m_coder.sf_checksum x0_source (0 : Int) (2 : Int)) / (Makoto.pow2 (b6_j * (8 : Int)))) % (256 : Int))))) | none => ((x0_direct = x0_buffer) ∧ (((2 : Int) > (Makoto.Seq.len x0_source)) ∨ (¬(MakotoPkg.m_coder.sf_fits (Makoto.Seq.len x0_direct) (Makoto.Seq.len x0_type) (MakotoPkg.m_coder.sf_offset x0_left (16 : Int)) ((MakotoPkg.m_coder.sf_offset x0_left (16 : Int)) + (2 : Int))))))) →\n  (h14 : ((0 : Int) ≤ (Makoto.Seq.len x0_built)) ∧ (((Makoto.Seq.len x0_built) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_built)) → (((0 : Int) ≤ (Makoto.Seq.get x0_built w0)) ∧ ((Makoto.Seq.get x0_built w0) ≤ (255 : Int))))))) →\n  (h15 : (Makoto.Seq.len x0_built) = (Makoto.Seq.len x0_edited)) →\n  (h16 : match x0_sealed with | some b0_n => ((((((b0_n = (42 : Int)) ∧ (((40 : Int) ≤ b0_n) ∧ (b0_n ≤ (Makoto.Seq.len x0_built)))) ∧ ((Makoto.Seq.len x0_type) = (16 : Int))) ∧ (MakotoPkg.m_coder.sf_valid x0_built b0_n x0_type (16 : Int))) ∧ ((MakotoPkg.m_coder.sf_declared x0_built) = x0_right)) ∧ (MakotoPkg.m_coder.sf_wrote x0_edited x0_built (0 : Int) (MakotoPkg.m_coder.sf_offset x0_right (16 : Int)))) | none => ((x0_built = x0_edited) ∧ (¬(MakotoPkg.m_coder.sf_fits (Makoto.Seq.len x0_built) (Makoto.Seq.len x0_type) (MakotoPkg.m_coder.sf_offset x0_right (16 : Int)) (42 : Int))))) →\n  ((x0_written = (some (42 : Int))) ∧ (x0_sealed = x0_written)) ∧ (x0_built = x0_direct)'
frame_seal concrete_encodings '/(h2 /s/99 :/98 :/'
echo 'Checksum, streamed header, unchanged buffer and paired write controls passed.'

definitions='namespace MakotoPkg

inductive m_coder.T_Layout where
  | v_Fixed | v_Compact | v_Dense
deriving DecidableEq

structure m_coder.T_View where
  f_start : Int
  f_layout : MakotoPkg.m_coder.T_Layout
deriving DecidableEq

def m_coder.sf_nibble (x0_word : Int) : Int :=
  Makoto.bxor (64 : Nat) false (x0_word / (16 : Int)) (Makoto.Seq.get ([(0 : Int), (9051005139383707209 : Int), (18102010278767414418 : Int), (9704381199536204507 : Int), (7257036000092981153 : Int), (1814259000023245288 : Int), (11493583972846619443 : Int), (16292555063049989498 : Int), (14514072000185962306 : Int), (13040162471224305931 : Int), (3628518000046490576 : Int), (5746791986423309721 : Int), (12527462061959317731 : Int), (15006518869663149738 : Int), (6263731030979658865 : Int), (3131865515489829432 : Int)] : List Int) (Makoto.band (64 : Nat) false x0_word (15 : Int)))

def m_coder.sf_step (x0_previous : Int) (x0_byte : Int) : Int :=
  (18446744073709551615 : Int) - (MakotoPkg.m_coder.sf_nibble (MakotoPkg.m_coder.sf_nibble (Makoto.bxor (64 : Nat) false ((18446744073709551615 : Int) - x0_previous) x0_byte)))

def m_coder.sf_checksum (x0_data : List Int) (x0_start : Int) (x0_end : Int) : Int :=
  @dite Int ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ (((0 : Int) ≤ x0_start) ∧ ((x0_start ≤ x0_end) ∧ (x0_end ≤ (Makoto.Seq.len x0_data))))) (Classical.propDecidable _) (fun g0 => if c1 : x0_end = x0_start then (0 : Int) else (MakotoPkg.m_coder.sf_step (MakotoPkg.m_coder.sf_checksum x0_data x0_start (x0_end - (1 : Int))) (Makoto.Seq.get x0_data (x0_end - (1 : Int))))) (fun g0 => (0 : Int))
termination_by ((x0_end - x0_start) + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_coder.sf_offset (x0_layout : MakotoPkg.m_coder.T_Layout) (x0_alignment : Int) : Int :=
  if (x0_alignment = (0 : Int)) ∨ ((Makoto.band (64 : Nat) false x0_alignment ((x0_alignment - (1 : Int)) % (18446744073709551616 : Int))) ≠ (0 : Int)) then (0 : Int) else (if (x0_layout = MakotoPkg.m_coder.T_Layout.v_Dense) ∨ (x0_alignment ≤ (8 : Int)) then (40 : Int) else (if x0_alignment = (16 : Int) then (48 : Int) else (if x0_alignment = (32 : Int) then (64 : Int) else x0_alignment)))

def m_coder.sf_word (x0_data : List Int) (x0_at : Int) (x0_count : Int) : Int :=
  @dite Int ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ ((((0 : Int) ≤ x0_at) ∧ (((0 : Int) ≤ x0_count) ∧ (x0_count ≤ (8 : Int)))) ∧ ((x0_at + x0_count) ≤ (Makoto.Seq.len x0_data)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_count = (0 : Int) then (0 : Int) else (let b3_last : Int := x0_count - (1 : Int); Makoto.bor (64 : Nat) false (MakotoPkg.m_coder.sf_word x0_data x0_at b3_last) (((Makoto.Seq.get x0_data (x0_at + b3_last)) * (Makoto.pow2 (b3_last * (8 : Int)))) % (18446744073709551616 : Int)))) (fun g0 => (0 : Int))
termination_by (x0_count + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_coder.sf_magic (x0_data : List Int) : Prop :=
  ((((((Makoto.Seq.len x0_data) ≥ (40 : Int)) ∧ ((Makoto.Seq.get x0_data (0 : Int)) = (78 : Int))) ∧ ((Makoto.Seq.get x0_data (1 : Int)) = (82 : Int))) ∧ ((Makoto.Seq.get x0_data (2 : Int)) = (84 : Int))) ∧ ((Makoto.Seq.get x0_data (3 : Int)) = (48 : Int))) ∧ ((Makoto.Seq.get x0_data (4 : Int)) = (0 : Int))

def m_coder.sf_declared (x0_data : List Int) : MakotoPkg.m_coder.T_Layout :=
  if (Makoto.Seq.get x0_data (5 : Int)) = (1 : Int) then MakotoPkg.m_coder.T_Layout.v_Dense else (if (Makoto.Seq.get x0_data (39 : Int)) = (2 : Int) then MakotoPkg.m_coder.T_Layout.v_Compact else MakotoPkg.m_coder.T_Layout.v_Fixed)

def m_coder.sf_bounded_metadata (x0_data : List Int) (x0_schema : List Int) (x0_maximum : Int) : Prop :=
  (((((((Makoto.Seq.len x0_data) ≥ (40 : Int)) ∧ ((Makoto.Seq.len x0_schema) = (16 : Int))) ∧ (MakotoPkg.m_coder.sf_magic x0_data)) ∧ ((Makoto.Seq.get x0_data (22 : Int)) = (0 : Int))) ∧ ((((Makoto.Seq.get x0_data (5 : Int)) = (0 : Int)) ∧ (((Makoto.Seq.get x0_data (39 : Int)) = (0 : Int)) ∨ ((Makoto.Seq.get x0_data (39 : Int)) = (2 : Int)))) ∨ (((Makoto.Seq.get x0_data (5 : Int)) = (1 : Int)) ∧ ((Makoto.Seq.get x0_data (39 : Int)) = (0 : Int))))) ∧ (∀ b0_i : Int, (((0 : Int) ≤ b0_i) ∧ (b0_i < (16 : Int))) → ((Makoto.Seq.get x0_data ((6 : Int) + b0_i)) = (Makoto.Seq.get x0_schema b0_i)))) ∧ ((MakotoPkg.m_coder.sf_word x0_data (23 : Int) (8 : Int)) ≤ x0_maximum)

def m_coder.sf_metadata (x0_data : List Int) (x0_schema : List Int) : Prop :=
  MakotoPkg.m_coder.sf_bounded_metadata x0_data x0_schema (67108864 : Int)

def m_coder.sf_fits (x0_cap : Int) (x0_schema_len : Int) (x0_start : Int) (x0_used : Int) : Prop :=
  ((x0_schema_len = (16 : Int)) ∧ (((40 : Int) ≤ x0_start) ∧ ((x0_start ≤ x0_used) ∧ (x0_used ≤ x0_cap)))) ∧ ((x0_used - x0_start) ≤ (67108864 : Int))

def m_coder.sf_padded (x0_data : List Int) (x0_start : Int) : Prop :=
  (((40 : Int) ≤ x0_start) ∧ (x0_start ≤ (Makoto.Seq.len x0_data))) ∧ (∀ b3_i : Int, (((40 : Int) ≤ b3_i) ∧ (b3_i < x0_start)) → ((Makoto.Seq.get x0_data b3_i) = (0 : Int)))

def m_coder.sf_valid (x0_data : List Int) (x0_used : Int) (x0_schema : List Int) (x0_alignment : Int) : Prop :=
  ((((x0_used < (40 : Int)) ∨ (x0_used > (Makoto.Seq.len x0_data))) ∨ (¬(MakotoPkg.m_coder.sf_metadata x0_data x0_schema))) → False) ∧ ((¬(((x0_used < (40 : Int)) ∨ (x0_used > (Makoto.Seq.len x0_data))) ∨ (¬(MakotoPkg.m_coder.sf_metadata x0_data x0_schema)))) → ((((((40 : Int) ≤ (MakotoPkg.m_coder.sf_offset (MakotoPkg.m_coder.sf_declared x0_data) x0_alignment)) ∧ ((MakotoPkg.m_coder.sf_offset (MakotoPkg.m_coder.sf_declared x0_data) x0_alignment) ≤ x0_used)) ∧ ((MakotoPkg.m_coder.sf_word x0_data (23 : Int) (8 : Int)) = (x0_used - (MakotoPkg.m_coder.sf_offset (MakotoPkg.m_coder.sf_declared x0_data) x0_alignment)))) ∧ (MakotoPkg.m_coder.sf_padded x0_data (MakotoPkg.m_coder.sf_offset (MakotoPkg.m_coder.sf_declared x0_data) x0_alignment))) ∧ ((MakotoPkg.m_coder.sf_word x0_data (31 : Int) (8 : Int)) = (MakotoPkg.m_coder.sf_checksum x0_data (MakotoPkg.m_coder.sf_offset (MakotoPkg.m_coder.sf_declared x0_data) x0_alignment) x0_used))))

def m_coder.sf_wrote (x0_before : List Int) (x0_after : List Int) (x0_at : Int) (x0_next : Int) : Prop :=
  ((((0 : Int) ≤ x0_at) ∧ ((x0_at ≤ x0_next) ∧ (x0_next ≤ (Makoto.Seq.len x0_after)))) ∧ ((Makoto.Seq.len x0_before) = (Makoto.Seq.len x0_after))) ∧ (∀ b4_i : Int, (((0 : Int) ≤ b4_i) ∧ (b4_i < (Makoto.Seq.len x0_before))) → (((b4_i < x0_at) ∨ (b4_i ≥ x0_next)) → ((Makoto.Seq.get x0_after b4_i) = (Makoto.Seq.get x0_before b4_i))))

end MakotoPkg
'
defs=$(printf '%s' "$definitions" | tagged definitions)
claim='∀ (cr7 : Int) (x0_prior : List Int) (x0_a : List Int) (x0_b : List Int) (x0_c : List Int) (x0_mode : MakotoPkg.m_coder.T_Layout) (x0_schema : List Int) (x0_absent : List Int) (x0_first : Option Int) (x0_second : Option Int) (x0_third : Option Int) (x0_reader : Option MakotoPkg.m_coder.T_View),\n  (h1 : x0_mode = MakotoPkg.m_coder.T_Layout.v_Dense) →\n  (h2 : x0_schema = (List.replicate (16 : Nat) (2 : Int))) →\n  (h3 : x0_absent = ([] : List Int)) →\n  (h4 : (Makoto.Seq.len x0_prior) = (48 : Int)) →\n  (h5 : (Makoto.Seq.len x0_a) = (Makoto.Seq.len x0_prior)) →\n  (h6 : (Makoto.Seq.len x0_b) = (Makoto.Seq.len x0_a)) →\n  (h7 : (Makoto.Seq.len x0_c) = (Makoto.Seq.len x0_b)) →\n  (h8 : cr7 = (MakotoPkg.m_coder.sf_offset x0_mode (16 : Int))) →\n  (h9 : match x0_first with | some b0_n => ((((((b0_n = (47 : Int)) ∧ (((40 : Int) ≤ b0_n) ∧ (b0_n ≤ (Makoto.Seq.len x0_a)))) ∧ ((Makoto.Seq.len x0_schema) = (16 : Int))) ∧ (MakotoPkg.m_coder.sf_valid x0_a b0_n x0_schema (8 : Int))) ∧ ((MakotoPkg.m_coder.sf_declared x0_a) = x0_mode)) ∧ (MakotoPkg.m_coder.sf_wrote x0_prior x0_a (0 : Int) (MakotoPkg.m_coder.sf_offset x0_mode (8 : Int)))) | none => ((x0_a = x0_prior) ∧ (¬(MakotoPkg.m_coder.sf_fits (Makoto.Seq.len x0_a) (Makoto.Seq.len x0_schema) (MakotoPkg.m_coder.sf_offset x0_mode (8 : Int)) (47 : Int))))) →\n  (h10 : match x0_reader with | some b0_f => (((((((((40 : Int) ≤ b0_f.f_start) ∧ (b0_f.f_start ≤ (47 : Int))) ∧ ((47 : Int) ≤ (Makoto.Seq.len x0_a))) ∧ ((Makoto.Seq.len x0_schema) = (16 : Int))) ∧ (((47 : Int) - b0_f.f_start) ≤ (67108864 : Int))) ∧ (MakotoPkg.m_coder.sf_valid x0_a (47 : Int) x0_schema (8 : Int))) ∧ (b0_f.f_layout = (MakotoPkg.m_coder.sf_declared x0_a))) ∧ (b0_f.f_start = (MakotoPkg.m_coder.sf_offset b0_f.f_layout (8 : Int)))) | none => (¬(MakotoPkg.m_coder.sf_valid x0_a (47 : Int) x0_schema (8 : Int)))) →\n  (x0_first = (some (47 : Int))) ∧ (x0_reader = (some ({ f_start := (40 : Int), f_layout := MakotoPkg.m_coder.T_Layout.v_Dense } : MakotoPkg.m_coder.T_View)))'
alignment_receipt() {
    component_slot "$1" '["relational"]' '[[1]]' 3 word_cases
}
alignment_receipt "$claim"
test_archive v62-refuses-alignment 1
mode="archive-replay-v63"
test_archive guarded-remainder 0
grep -q ' word_cases 1 omitted 0$' "$d/out"
for n in 8 32; do
    alignment_receipt "$(printf '%s' "$claim" | sed "s/sf_offset x0_mode (16 :/sf_offset x0_mode ($n :/")"
    test_archive changed-in-range-alignment 0
done
for n in 0 17 016 18446744073709551616; do
    alignment_receipt "$(printf '%s' "$claim" | sed "s/sf_offset x0_mode (16 :/sf_offset x0_mode ($n :/")"
    test_archive unsupported-alignment 1
done
alignment_receipt "$(printf '%s' "$claim" | sed 's/cr7 = (MakotoPkg.m_coder.sf_offset x0_mode (16 : Int))/cr7 = (0 : Int)/')"
test_archive missing-remainder 1
alignment_receipt "$(printf '%s' "$claim" | sed 's/(48 : Int)/(46 : Int)/g')"
test_archive false-alignment-conclusion 1
alignment_receipt "$(printf '%s' "$claim" | sed 's/sf_offset x0_mode (16 :/sf_offset x0_type (16 :/')"
test_archive undeclared-alignment-operand 1
component_slot "$claim" '["bounds"]' '[[1]]' 3 word_cases
test_archive wrong-word-leaf 1
component_slot "$claim" '["relational","relational"]' '[[1],[1]]' 3 word_cases
test_archive extra-word-case 1
component_slot "$claim" '["relational"]' '[[0]]' 3 word_cases
test_archive zero-word-weight 1
component_slot "$claim" '["relational"]' '[[1,0]]' 3 word_cases
test_archive padded-word-weight 1
component_slot "$claim" '["relational"]' '[[1]]' 3 case_components
test_archive changed-word-selector 1
relation "$claim" relational '[[1]]'
test_archive missing-word-selector 1
changed=$(printf '%s.' "$definitions" | sed 's/x0_alignment - (1 : Int)/x0_alignment - (2 : Int)/')
[ "$changed" != "$definitions." ]
definitions=${changed%.}
defs=$(printf '%s' "$definitions" | tagged definitions)
alignment_receipt "$claim"
test_archive changed-remainder-body 1
echo 'Guarded remainder, alignment declaration and relational leaf controls passed.'

definitions='namespace MakotoPkg

inductive m_coder.T_Layout where
  | v_Fixed | v_Compact | v_Dense
deriving DecidableEq

structure m_coder.T_Node where
  f_at : Int
  f_parent : Int
deriving DecidableEq

structure m_coder.T_Output where
  f_layout : MakotoPkg.m_coder.T_Layout
  f_alignment : Int
  f_pos : Int
  f_failed : Bool
  f_compact_length : Bool
  f_open : Int
deriving DecidableEq

def m_coder.sf_offset (x0_layout : MakotoPkg.m_coder.T_Layout) (x0_alignment : Int) : Int :=
  if (x0_alignment = (0 : Int)) ∨ ((Makoto.band (64 : Nat) false x0_alignment ((x0_alignment - (1 : Int)) % (18446744073709551616 : Int))) ≠ (0 : Int)) then (0 : Int) else (if (x0_layout = MakotoPkg.m_coder.T_Layout.v_Dense) ∨ (x0_alignment ≤ (8 : Int)) then (40 : Int) else (if x0_alignment = (16 : Int) then (48 : Int) else (if x0_alignment = (32 : Int) then (64 : Int) else x0_alignment)))

def m_coder.sf_effect (x0_prior : List Int) (x0_after : List Int) (x0_at : Int) (x0_next : Int) : Prop :=
  ((((0 : Int) ≤ x0_at) ∧ ((x0_at ≤ x0_next) ∧ (x0_next ≤ (Makoto.Seq.len x0_after)))) ∧ ((Makoto.Seq.len x0_prior) = (Makoto.Seq.len x0_after))) ∧ (∀ b4_i : Int, (((0 : Int) ≤ b4_i) ∧ (b4_i < (Makoto.Seq.len x0_prior))) → (((b4_i < x0_at) ∨ (b4_i ≥ x0_next)) → ((Makoto.Seq.get x0_after b4_i) = (Makoto.Seq.get x0_prior b4_i))))

def m_coder.sf_apply (x0_prior : MakotoPkg.m_coder.T_Output) (x0_after : MakotoPkg.m_coder.T_Output) (x0_input : List Int) (x0_out : List Int) (x0_length : Bool) : Prop :=
  (((x0_after.f_layout = x0_prior.f_layout) ∧ (x0_after.f_alignment = x0_prior.f_alignment)) ∧ (x0_after.f_open = x0_prior.f_open)) ∧ (((x0_after.f_failed = true) → (((x0_after.f_pos = x0_prior.f_pos) ∧ ((x0_after.f_compact_length = true) ↔ (x0_prior.f_compact_length = true))) ∧ (x0_out = x0_input))) ∧ ((¬(x0_after.f_failed = true)) → (((¬(x0_prior.f_failed = true)) ∧ (MakotoPkg.m_coder.sf_effect x0_input x0_out x0_prior.f_pos x0_after.f_pos)) ∧ ((x0_after.f_compact_length = true) ↔ ((x0_prior.f_compact_length = true) ∨ ((x0_prior.f_layout = MakotoPkg.m_coder.T_Layout.v_Compact) ∧ (x0_length = true)))))))

end MakotoPkg
'
defs=$(printf '%s' "$definitions" | tagged definitions)
claim='∀ (x0_layout : MakotoPkg.m_coder.T_Layout) (x0_initial : MakotoPkg.m_coder.T_Output) (x0_middle : MakotoPkg.m_coder.T_Output) (x0_end : MakotoPkg.m_coder.T_Output) (x0_input : List Int) (x0_after : List Int) (x0_saved : List Int) (x0_out : List Int) (x0_previous : Option Int) (x0_result : Option Int),\n  (h1 : x0_layout = MakotoPkg.m_coder.T_Layout.v_Compact) →\n  (h2 : (x0_initial.f_failed = true) ↔ (x0_initial.f_pos = (0 : Int))) →\n  (h3 : ((x0_end.f_failed = true) ∨ (x0_end.f_open ≠ (18446744073709551615 : Int))) → (x0_result = (none : Option Int))) →\n  (h4 : match x0_result with | some b0_n => ((b0_n = x0_end.f_pos) ∧ (((40 : Int) ≤ b0_n) ∧ (b0_n ≤ (Makoto.Seq.len x0_after)))) | none => (x0_after = x0_out)) →\n  (h5 : x0_initial.f_pos = (MakotoPkg.m_coder.sf_offset x0_layout (5 : Int))) →\n  (h6 : (x0_end.f_failed = true) ↔ ((x0_initial.f_failed = true) ∨ (x0_initial.f_pos ≥ (Makoto.Seq.len x0_out)))) →\n  (h7 : MakotoPkg.m_coder.sf_apply x0_initial x0_end x0_input x0_out false) →\n  (h8 : (x0_previous = (none : Option Int)) ∧ (x0_input = x0_saved)) →\n  (x0_result = (none : Option Int)) ∧ (x0_after = x0_saved)'
relation "$claim" concrete_encodings '[[1]]'
test_archive v63-refuses-stalled 1
mode="archive-replay-v64"
test_archive stalled-alignment 0
for n in 3 7 13; do
    relation "$(printf '%s' "$claim" | sed "s/x0_layout (5 : Int)/x0_layout ($n : Int)/")" concrete_encodings '[[1]]'
    test_archive non-power-alignment 0
done
for n in 1 2 4 8 67108865; do
    relation "$(printf '%s' "$claim" | sed "s/x0_layout (5 : Int)/x0_layout ($n : Int)/")" concrete_encodings '[[1]]'
    test_archive unproven-alignment 1
done
relation "$(printf '%s' "$claim" | sed 's/x0_input = x0_saved/x0_input = x0_after/')" concrete_encodings '[[1]]'
test_archive lost-input-snapshot 1
relation "$(printf '%s' "$claim" | sed 's/sf_apply x0_initial x0_end/sf_apply x0_initial x0_middle/')" concrete_encodings '[[1]]'
test_archive other-writer-state 1
relation "$claim" computed '[[1]]'
test_archive changed-failed-selector 1
relation "$claim" concrete_encodings '[[0]]'
test_archive zero-failure-weight 1
relation "$claim" concrete_encodings '[[1],[1]]'
test_archive extra-failure-branch 1
# Capacity exhaustion has the same conclusion with a different trace.
# Its arithmetic matrix cannot be replaced by this single signed cell.
claim='∀ (x0_layout : MakotoPkg.m_coder.T_Layout) (x0_initial : MakotoPkg.m_coder.T_Output) (x0_middle : MakotoPkg.m_coder.T_Output) (x0_end : MakotoPkg.m_coder.T_Output) (x0_input : List Int) (x0_after : List Int) (x0_saved : List Int) (x0_out : List Int) (x0_previous : Option Int) (x0_result : Option Int),\n  (h1 : x0_layout = MakotoPkg.m_coder.T_Layout.v_Compact) →\n  (h2 : (x0_initial.f_failed = true) ↔ (x0_initial.f_pos = (0 : Int))) →\n  (h3 : ((x0_end.f_failed = true) ∨ (x0_end.f_open ≠ (18446744073709551615 : Int))) → (x0_result = (none : Option Int))) →\n  (h4 : match x0_result with | some b0_n => ((b0_n = x0_end.f_pos) ∧ (((40 : Int) ≤ b0_n) ∧ (b0_n ≤ (Makoto.Seq.len x0_after)))) | none => (x0_after = x0_out)) →\n  (h5 : x0_initial.f_pos = (MakotoPkg.m_coder.sf_offset x0_layout (8 : Int))) →\n  (h6 : (¬(x0_middle.f_failed = true)) → (x0_middle.f_pos = (x0_initial.f_pos + (6 : Int)))) →\n  (h7 : (x0_end.f_failed = true) ↔ ((x0_middle.f_failed = true) ∨ (x0_middle.f_pos ≥ (Makoto.Seq.len x0_out)))) →\n  (h8 : x0_saved = x0_out) →\n  (h9 : (Makoto.Seq.len x0_out) = (46 : Int)) →\n  (x0_result = (none : Option Int)) ∧ (x0_after = x0_saved)'
relation "$claim" concrete_encodings '[[1]]'
test_archive capacity-is-not-invalid-alignment 1
echo 'Failed writer, invalid alignment and distinct capacity controls passed.'

# One observed record call, equal prefixes through the loop index
# and the three facts needed to copy a whole result list.
tree_slot() {
    statement "$1" '(1 : Int) < (2 : Int)'
    printf '{"base":"sha256:%s","goal":"sha256:%s","id":"%s","profile":"makoto-linear/3","steps":%s,"translation":"tree","weights":%s}\000' \
        "$base" "$a" "$one" "$2" "$3" > "$d/slots"
    slot "$b" "$two" bounds '[[1]]' >> "$d/slots"
}
definitions='namespace MakotoPkg

structure m_pipe.T_Buffer where
  f_data : List Int
deriving DecidableEq
instance : Inhabited MakotoPkg.m_pipe.T_Buffer :=
  ⟨({ f_data := ([] : List Int) } : MakotoPkg.m_pipe.T_Buffer)⟩

def m_pipe.sf_collect (x0_list : List Int) : MakotoPkg.m_pipe.T_Buffer :=
  ({ f_data := x0_list } : MakotoPkg.m_pipe.T_Buffer)

def m_pipe.sf_elements (x0_state : MakotoPkg.m_pipe.T_Buffer) : List Int :=
  x0_state.f_data

def m_pipe.sf_take (x0_raw : List Int) (x0_limit : Int) : List Int :=
  Makoto.Seq.subrange x0_raw (0 : Int) x0_limit

def m_pipe.sf_emit (x0_store : MakotoPkg.m_pipe.T_Buffer) : List Int :=
  MakotoPkg.m_pipe.sf_take (MakotoPkg.m_pipe.sf_elements x0_store) (8 : Int)

end MakotoPkg
'
claim='∀ (x0_list : List Int) (x0_other : List Int) (x0_state : MakotoPkg.m_pipe.T_Buffer) (x0_bytes : List Int) (x0_copy : List Int) (x0_i : Int),\n  (h1 : x0_state = (MakotoPkg.m_pipe.sf_collect x0_list)) →\n  (h2 : x0_bytes = (MakotoPkg.m_pipe.sf_emit x0_state)) →\n  (h3 : (Makoto.Seq.len x0_copy) = (2 : Int)) →\n  (h4 : x0_i = (2 : Int)) →\n  (h5 : (Makoto.Seq.subrange x0_copy (0 : Int) x0_i) = (Makoto.Seq.subrange x0_bytes (0 : Int) x0_i)) →\n  x0_copy = (Makoto.Seq.subrange (MakotoPkg.m_pipe.sf_emit (MakotoPkg.m_pipe.sf_collect x0_list)) (0 : Int) (2 : Int))'
defs=$(printf '%s' "$definitions" | tagged definitions)
steps='[{"call":0},"records",{"by":"recursive"}]'
leaves='[[1],[1],[1]]'
tree_slot "$claim" "$steps" "$leaves"
test_archive v64-refuses-prefix-tree 1
mode="archive-replay-v65"
test_archive prefix-tree 0
grep -q ' tree 1 omitted 0$' "$d/out"
for other in '[{"call":1},"records",{"by":"recursive"}]' \
    '["records",{"call":0},{"by":"recursive"}]' \
    '[{"call":0},"records",{"by":"bounds"}]' \
    '[{"call":0},{"by":"recursive"}]' \
    '[{"call":00},"records",{"by":"recursive"}]'; do
    tree_slot "$claim" "$other" "$leaves"
    test_archive wrong-prefix-tree-steps 1
done
for other in '[[1],[1]]' '[[1],[1],[1],[1]]' '[[1,0],[1],[1]]' '[[0],[1],[1]]' '[[1],[0],[1]]' '[[1],[1],[0]]'; do
    tree_slot "$claim" "$steps" "$other"
    test_archive wrong-prefix-tree-weights 1
done
for change in 's/sf_collect x0_list/sf_collect x0_other/' 's/x0_i = (2/x0_i = (1/' 's/len x0_copy) = (2/len x0_copy) = (3/' 's/subrange x0_bytes/subrange x0_other/'; do
    tree_slot "$(printf '%s' "$claim" | sed "$change")" "$steps" "$leaves"
    test_archive wrong-prefix-tree-claim 1
done
original=$definitions
for change in 's/sf_elements x0_store/sf_elements x0_missing/' 's/sf_take (x0_raw : List Int)/sf_take (x0_raw : Bool)/' 's/structure m_pipe.T_Buffer/structure m_pipe.T_Other/'; do
    changed=$(printf '%s.' "$original" | sed "$change")
    [ "$changed" != "$original." ]
    definitions=${changed%.}
    defs=$(printf '%s' "$definitions" | tagged definitions)
    tree_slot "$claim" "$steps" "$leaves"
    test_archive wrong-prefix-tree-declaration 1
done
echo 'Observed call, prefix equality and recursive tree controls passed.'

# Slice away an unused bound without dropping a byte assignment.
# For a subsequent write check the full byte sequence and capacity.
owned_delta() {
    selector=$1
    relation "$claim" "$1" '[[1]]'
    mode="archive-replay-v65"
    test_archive prior-owned 1
    mode="archive-replay-v66"
    test_archive exact-owned 0
    shift
    for edit do
        bad=$(printf '%b' "$claim" | sed "$edit")
        [ "$bad" != "$(printf '%b' "$claim")" ]
        bad=$(printf '%s\n' "$bad" | awk 'NR>1 {printf "\\n"} {printf "%s", $0}')
        relation "$bad" "$selector" '[[1]]'
        test_archive wrong-owned-claim 1
    done
    relation "$claim" "$selector" '[[0]]'
    test_archive zero-owned 1
    relation "$claim" "$selector" '[[1,0]]'
    test_archive wider-owned 1
    relation "$claim" "$selector" '[[1],[1]]'
    test_archive duplicate-owned 1
    relation "$claim" grounded '[[1]]'
    test_archive wrong-owned-selector 1
}

definitions='namespace MakotoPkg

structure m_string.T_Store where
  f_bytes : List Int
  f_used : Int
deriving DecidableEq

def m_string.sf_clear : MakotoPkg.m_string.T_Store :=
  ({ f_bytes := List.replicate (65535 : Nat) (0 : Int), f_used := (0 : Int) } : MakotoPkg.m_string.T_Store)

end MakotoPkg
'
defs=$(printf '%s' "$definitions" | tagged definitions)
claim='∀ (x0_initial : MakotoPkg.m_string.T_Store) (x0_first : MakotoPkg.m_string.T_Store) (x0_final : MakotoPkg.m_string.T_Store) (x0_old : Int) (x0_new : Int) (x0_good : List Int) (x0_bad : List Int) (x0_yes : Bool) (x0_no : Bool) (x0_spare : Int),\n  (h1 : x0_initial = MakotoPkg.m_string.sf_clear) →\n  (h2 : x0_old = x0_initial.f_used) →\n  (h3 : x0_new = x0_final.f_used) →\n  (h4 : x0_bad = ([(192 : Int), (130 : Int)] : List Int)) →\n  (h5 : ((Makoto.Seq.len x0_good) = (2 : Int)) → ((x0_yes = true) ↔ ((((Makoto.Seq.get x0_good (0 : Int)) < (128 : Int)) ∧ ((Makoto.Seq.get x0_good (1 : Int)) < (128 : Int))) ∨ ((((194 : Int) ≤ (Makoto.Seq.get x0_good (0 : Int))) ∧ ((Makoto.Seq.get x0_good (0 : Int)) ≤ (223 : Int))) ∧ (((128 : Int) ≤ (Makoto.Seq.get x0_good (1 : Int))) ∧ ((Makoto.Seq.get x0_good (1 : Int)) ≤ (191 : Int))))))) →\n  (h6 : ((x0_yes = true) → (((x0_first.f_used = (Makoto.Seq.len x0_good)) ∧ (x0_first.f_used ≤ (Makoto.Seq.len x0_first.f_bytes))) ∧ ((Makoto.Seq.subrange x0_first.f_bytes (0 : Int) x0_first.f_used) = x0_good))) ∧ ((¬(x0_yes = true)) → (x0_first = x0_initial))) →\n  (h7 : ((Makoto.Seq.len x0_bad) = (2 : Int)) → ((x0_no = true) ↔ ((((Makoto.Seq.get x0_bad (0 : Int)) < (128 : Int)) ∧ ((Makoto.Seq.get x0_bad (1 : Int)) < (128 : Int))) ∨ ((((194 : Int) ≤ (Makoto.Seq.get x0_bad (0 : Int))) ∧ ((Makoto.Seq.get x0_bad (0 : Int)) ≤ (223 : Int))) ∧ (((128 : Int) ≤ (Makoto.Seq.get x0_bad (1 : Int))) ∧ ((Makoto.Seq.get x0_bad (1 : Int)) ≤ (191 : Int))))))) →\n  (h8 : ((x0_no = true) → (((x0_final.f_used = (Makoto.Seq.len x0_bad)) ∧ (x0_final.f_used ≤ (Makoto.Seq.len x0_final.f_bytes))) ∧ ((Makoto.Seq.subrange x0_final.f_bytes (0 : Int) x0_final.f_used) = x0_bad))) ∧ ((¬(x0_no = true)) → (x0_final = x0_first))) →\n  (h9 : x0_good = ([(223 : Int), (191 : Int)] : List Int)) →\n  (h10 : x0_spare < (128 : Int)) →\n  (((x0_old = (0 : Int)) ∧ (x0_yes = true)) ∧ (¬(x0_no = true))) ∧ (x0_new = (2 : Int))'
owned_delta sliced '/(h9 /s/223 :/224 :/' '/(h8 /s/x0_final = x0_first/x0_final = x0_initial/' '/x0_spare </d'
claim='∀ (x0_initial : MakotoPkg.m_string.T_Store) (x0_first : MakotoPkg.m_string.T_Store) (x0_final : MakotoPkg.m_string.T_Store) (x0_old : Int) (x0_new : Int) (x0_good : List Int) (x0_bad : List Int) (x0_yes : Bool) (x0_no : Bool) (x0_spare : Int),\n  (h1 : x0_initial = MakotoPkg.m_string.sf_clear) →\n  (h2 : x0_old = x0_initial.f_used) →\n  (h3 : x0_new = x0_final.f_used) →\n  (h4 : x0_bad = ([(192 : Int), (130 : Int)] : List Int)) →\n  (h5 : ((Makoto.Seq.len x0_good) = (2 : Int)) → ((x0_yes = true) ↔ ((((Makoto.Seq.get x0_good (0 : Int)) < (128 : Int)) ∧ ((Makoto.Seq.get x0_good (1 : Int)) < (128 : Int))) ∨ ((((194 : Int) ≤ (Makoto.Seq.get x0_good (0 : Int))) ∧ ((Makoto.Seq.get x0_good (0 : Int)) ≤ (223 : Int))) ∧ (((128 : Int) ≤ (Makoto.Seq.get x0_good (1 : Int))) ∧ ((Makoto.Seq.get x0_good (1 : Int)) ≤ (191 : Int))))))) →\n  (h6 : ((x0_yes = true) → (((x0_first.f_used = (Makoto.Seq.len x0_good)) ∧ (x0_first.f_used ≤ (Makoto.Seq.len x0_first.f_bytes))) ∧ ((Makoto.Seq.subrange x0_first.f_bytes (0 : Int) x0_first.f_used) = x0_good))) ∧ ((¬(x0_yes = true)) → (x0_first = x0_initial))) →\n  (h7 : ((Makoto.Seq.len x0_bad) = (2 : Int)) → ((x0_no = true) ↔ ((((Makoto.Seq.get x0_bad (0 : Int)) < (128 : Int)) ∧ ((Makoto.Seq.get x0_bad (1 : Int)) < (128 : Int))) ∨ ((((194 : Int) ≤ (Makoto.Seq.get x0_bad (0 : Int))) ∧ ((Makoto.Seq.get x0_bad (0 : Int)) ≤ (223 : Int))) ∧ (((128 : Int) ≤ (Makoto.Seq.get x0_bad (1 : Int))) ∧ ((Makoto.Seq.get x0_bad (1 : Int)) ≤ (191 : Int))))))) →\n  (h8 : ((x0_no = true) → (((x0_final.f_used = (Makoto.Seq.len x0_bad)) ∧ (x0_final.f_used ≤ (Makoto.Seq.len x0_final.f_bytes))) ∧ ((Makoto.Seq.subrange x0_final.f_bytes (0 : Int) x0_final.f_used) = x0_bad))) ∧ ((¬(x0_no = true)) → (x0_final = x0_first))) →\n  (h9 : x0_good = ([(65 : Int), (127 : Int)] : List Int)) →\n  (h10 : x0_spare < (128 : Int)) →\n  (((x0_old = (0 : Int)) ∧ (x0_yes = true)) ∧ (¬(x0_no = true))) ∧ (x0_new = (2 : Int))'
owned_delta sliced '/(h9 /s/127 :/128 :/' '/(h1 /s/sf_clear/sf_missing/'

definitions='namespace MakotoPkg

structure m_string.T_Store where
  f_bytes : List Int
  f_used : Int
deriving DecidableEq

def m_string.sf_clear : MakotoPkg.m_string.T_Store :=
  ({ f_bytes := List.replicate (65535 : Nat) (0 : Int), f_used := (0 : Int) } : MakotoPkg.m_string.T_Store)

inductive m_coder.T_Layout where
  | v_Fixed | v_Compact | v_Dense
deriving DecidableEq

def m_coder.sf_groups (x0_value : Int) : Int :=
  if g0 : x0_value ≥ (0 : Int) then (if c1 : x0_value < (128 : Int) then (1 : Int) else ((1 : Int) + (MakotoPkg.m_coder.sf_groups (x0_value / (128 : Int))))) else (0 : Int)
termination_by (x0_value + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_coder.sf_var_bytes (x0_data : List Int) (x0_at : Int) (x0_value : Int) : Prop :=
  @dite Prop ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ (x0_value ≥ (0 : Int))) (Classical.propDecidable _) (fun g0 => @dite Prop (let b0_chain : Int := (0 : Int); let b1_chain : Int := x0_at; let b2_chain : Int := Makoto.Seq.len x0_data; if c2 : b0_chain ≤ b1_chain then (b1_chain < b2_chain) else False) (Classical.propDecidable _) (fun c1 => if c3 : x0_value < (128 : Int) then ((Makoto.Seq.get x0_data x0_at) = x0_value) else (if c4 : (Makoto.Seq.get x0_data x0_at) = ((128 : Int) + (x0_value % (128 : Int))) then (MakotoPkg.m_coder.sf_var_bytes x0_data (x0_at + (1 : Int)) (x0_value / (128 : Int))) else False)) (fun c1 => False)) (fun g0 => False)
termination_by (x0_value + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_coder.sf_le_value (x0_data : List Int) (x0_at : Int) (x0_width : Int) : Int :=
  @dite Int ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ ((((0 : Int) ≤ x0_at) ∧ ((0 : Int) ≤ x0_width)) ∧ ((x0_at + x0_width) ≤ (Makoto.Seq.len x0_data)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_width = (0 : Int) then (0 : Int) else ((Makoto.Seq.get x0_data x0_at) + ((256 : Int) * (MakotoPkg.m_coder.sf_le_value x0_data (x0_at + (1 : Int)) (x0_width - (1 : Int)))))) (fun g0 => (0 : Int))
termination_by (x0_width + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_coder.sf_prefix (x0_data : List Int) (x0_at : Int) (x0_next : Int) (x0_compact : Bool) (x0_value : Int) : Prop :=
  ((((0 : Int) ≤ x0_at) ∧ ((x0_at < x0_next) ∧ (x0_next ≤ (Makoto.Seq.len x0_data)))) ∧ (x0_value ≥ (0 : Int))) ∧ (((x0_compact = true) → ((x0_next = (x0_at + (MakotoPkg.m_coder.sf_groups x0_value))) ∧ (MakotoPkg.m_coder.sf_var_bytes x0_data x0_at x0_value))) ∧ ((¬(x0_compact = true)) → ((x0_next = (x0_at + (8 : Int))) ∧ ((MakotoPkg.m_coder.sf_le_value x0_data x0_at (8 : Int)) = x0_value))))

def m_coder.sf_wrote (x0_before : List Int) (x0_after : List Int) (x0_at : Int) (x0_next : Int) : Prop :=
  ((((0 : Int) ≤ x0_at) ∧ ((x0_at ≤ x0_next) ∧ (x0_next ≤ (Makoto.Seq.len x0_after)))) ∧ ((Makoto.Seq.len x0_before) = (Makoto.Seq.len x0_after))) ∧ (∀ b4_i : Int, (((0 : Int) ≤ b4_i) ∧ (b4_i < (Makoto.Seq.len x0_before))) → (((b4_i < x0_at) ∨ (b4_i ≥ x0_next)) → ((Makoto.Seq.get x0_after b4_i) = (Makoto.Seq.get x0_before b4_i))))

end MakotoPkg
'
defs=$(printf '%s' "$definitions" | tagged definitions)
claim='∀ (x0_initial : MakotoPkg.m_string.T_Store) (x0_first : MakotoPkg.m_string.T_Store) (x0_final : MakotoPkg.m_string.T_Store) (x0_old : Int) (x0_new : Int) (x0_good : List Int) (x0_bad : List Int) (x0_yes : Bool) (x0_no : Bool) (x0_layout : MakotoPkg.m_coder.T_Layout) (x0_in : List Int) (x0_dest : List Int) (x0_n : Option Int),\n  (h1 : x0_initial = MakotoPkg.m_string.sf_clear) →\n  (h2 : x0_old = x0_initial.f_used) →\n  (h3 : x0_new = x0_final.f_used) →\n  (h4 : x0_bad = ([(192 : Int), (130 : Int)] : List Int)) →\n  (h5 : ((Makoto.Seq.len x0_good) = (2 : Int)) → ((x0_yes = true) ↔ ((((Makoto.Seq.get x0_good (0 : Int)) < (128 : Int)) ∧ ((Makoto.Seq.get x0_good (1 : Int)) < (128 : Int))) ∨ ((((194 : Int) ≤ (Makoto.Seq.get x0_good (0 : Int))) ∧ ((Makoto.Seq.get x0_good (0 : Int)) ≤ (223 : Int))) ∧ (((128 : Int) ≤ (Makoto.Seq.get x0_good (1 : Int))) ∧ ((Makoto.Seq.get x0_good (1 : Int)) ≤ (191 : Int))))))) →\n  (h6 : ((x0_yes = true) → (((x0_first.f_used = (Makoto.Seq.len x0_good)) ∧ (x0_first.f_used ≤ (Makoto.Seq.len x0_first.f_bytes))) ∧ ((Makoto.Seq.subrange x0_first.f_bytes (0 : Int) x0_first.f_used) = x0_good))) ∧ ((¬(x0_yes = true)) → (x0_first = x0_initial))) →\n  (h7 : ((Makoto.Seq.len x0_bad) = (2 : Int)) → ((x0_no = true) ↔ ((((Makoto.Seq.get x0_bad (0 : Int)) < (128 : Int)) ∧ ((Makoto.Seq.get x0_bad (1 : Int)) < (128 : Int))) ∨ ((((194 : Int) ≤ (Makoto.Seq.get x0_bad (0 : Int))) ∧ ((Makoto.Seq.get x0_bad (0 : Int)) ≤ (223 : Int))) ∧ (((128 : Int) ≤ (Makoto.Seq.get x0_bad (1 : Int))) ∧ ((Makoto.Seq.get x0_bad (1 : Int)) ≤ (191 : Int))))))) →\n  (h8 : ((x0_no = true) → (((x0_final.f_used = (Makoto.Seq.len x0_bad)) ∧ (x0_final.f_used ≤ (Makoto.Seq.len x0_final.f_bytes))) ∧ ((Makoto.Seq.subrange x0_final.f_bytes (0 : Int) x0_final.f_used) = x0_bad))) ∧ ((¬(x0_no = true)) → (x0_final = x0_first))) →\n  (h9 : x0_good = ([(206 : Int), (169 : Int)] : List Int)) →\n  (h10 : x0_layout = MakotoPkg.m_coder.T_Layout.v_Dense) →\n  (h11 : x0_in = (List.replicate (6 : Nat) (11 : Int))) →\n  (h12 : (Makoto.Seq.len x0_dest) = (Makoto.Seq.len x0_in)) →\n  (h13 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_dest)) → (((0 : Int) ≤ (Makoto.Seq.get x0_dest w0)) ∧ ((Makoto.Seq.get x0_dest w0) ≤ (255 : Int))))) →\n  (h14 : match x0_n with | some b0_end => ((((((((2 : Int) < b0_end) ∧ (b0_end ≤ (Makoto.Seq.len x0_dest))) ∧ (x0_final.f_used < (b0_end - (2 : Int)))) ∧ (x0_final.f_used ≤ (Makoto.Seq.len x0_final.f_bytes))) ∧ (MakotoPkg.m_coder.sf_wrote x0_in x0_dest (2 : Int) b0_end)) ∧ (MakotoPkg.m_coder.sf_prefix x0_dest (2 : Int) (b0_end - x0_final.f_used) (Makoto.toBool (x0_layout ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) x0_final.f_used)) ∧ ((Makoto.Seq.subrange x0_dest (b0_end - x0_final.f_used) b0_end) = (Makoto.Seq.subrange x0_final.f_bytes (0 : Int) x0_final.f_used))) | none => ((x0_dest = x0_in) ∧ ((x0_final.f_used > (Makoto.Seq.len x0_final.f_bytes)) ∨ ((((2 : Int) + (if x0_layout = MakotoPkg.m_coder.T_Layout.v_Fixed then (8 : Int) else (MakotoPkg.m_coder.sf_groups x0_final.f_used))) + x0_final.f_used) > (Makoto.Seq.len x0_dest))))) →\n  (x0_n = (some (5 : Int))) ∧ (x0_dest = ([(11 : Int), (11 : Int), (2 : Int), (206 : Int), (169 : Int), (11 : Int)] : List Int))'
owned_delta concrete_encodings '/^  (x0_n /s/206 : Int/205 : Int/' '/(h14 /s/x0_final.f_bytes/x0_initial.f_bytes/g'
claim='∀ (x0_initial : MakotoPkg.m_string.T_Store) (x0_first : MakotoPkg.m_string.T_Store) (x0_final : MakotoPkg.m_string.T_Store) (x0_old : Int) (x0_new : Int) (x0_good : List Int) (x0_bad : List Int) (x0_yes : Bool) (x0_no : Bool) (x0_layout : MakotoPkg.m_coder.T_Layout) (x0_in : List Int) (x0_dest : List Int) (x0_n : Option Int),\n  (h1 : x0_initial = MakotoPkg.m_string.sf_clear) →\n  (h2 : x0_old = x0_initial.f_used) →\n  (h3 : x0_new = x0_final.f_used) →\n  (h4 : x0_bad = ([(192 : Int), (130 : Int)] : List Int)) →\n  (h5 : ((Makoto.Seq.len x0_good) = (2 : Int)) → ((x0_yes = true) ↔ ((((Makoto.Seq.get x0_good (0 : Int)) < (128 : Int)) ∧ ((Makoto.Seq.get x0_good (1 : Int)) < (128 : Int))) ∨ ((((194 : Int) ≤ (Makoto.Seq.get x0_good (0 : Int))) ∧ ((Makoto.Seq.get x0_good (0 : Int)) ≤ (223 : Int))) ∧ (((128 : Int) ≤ (Makoto.Seq.get x0_good (1 : Int))) ∧ ((Makoto.Seq.get x0_good (1 : Int)) ≤ (191 : Int))))))) →\n  (h6 : ((x0_yes = true) → (((x0_first.f_used = (Makoto.Seq.len x0_good)) ∧ (x0_first.f_used ≤ (Makoto.Seq.len x0_first.f_bytes))) ∧ ((Makoto.Seq.subrange x0_first.f_bytes (0 : Int) x0_first.f_used) = x0_good))) ∧ ((¬(x0_yes = true)) → (x0_first = x0_initial))) →\n  (h7 : ((Makoto.Seq.len x0_bad) = (2 : Int)) → ((x0_no = true) ↔ ((((Makoto.Seq.get x0_bad (0 : Int)) < (128 : Int)) ∧ ((Makoto.Seq.get x0_bad (1 : Int)) < (128 : Int))) ∨ ((((194 : Int) ≤ (Makoto.Seq.get x0_bad (0 : Int))) ∧ ((Makoto.Seq.get x0_bad (0 : Int)) ≤ (223 : Int))) ∧ (((128 : Int) ≤ (Makoto.Seq.get x0_bad (1 : Int))) ∧ ((Makoto.Seq.get x0_bad (1 : Int)) ≤ (191 : Int))))))) →\n  (h8 : ((x0_no = true) → (((x0_final.f_used = (Makoto.Seq.len x0_bad)) ∧ (x0_final.f_used ≤ (Makoto.Seq.len x0_final.f_bytes))) ∧ ((Makoto.Seq.subrange x0_final.f_bytes (0 : Int) x0_final.f_used) = x0_bad))) ∧ ((¬(x0_no = true)) → (x0_final = x0_first))) →\n  (h9 : x0_good = ([(206 : Int), (169 : Int)] : List Int)) →\n  (h10 : x0_layout = MakotoPkg.m_coder.T_Layout.v_Dense) →\n  (h11 : x0_in = (List.replicate (6 : Nat) (11 : Int))) →\n  (h12 : (Makoto.Seq.len x0_dest) = (Makoto.Seq.len x0_in)) →\n  (h13 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_dest)) → (((0 : Int) ≤ (Makoto.Seq.get x0_dest w0)) ∧ ((Makoto.Seq.get x0_dest w0) ≤ (255 : Int))))) →\n  (h14 : match x0_n with | some b0_end => ((((((((4 : Int) < b0_end) ∧ (b0_end ≤ (Makoto.Seq.len x0_dest))) ∧ (x0_final.f_used < (b0_end - (4 : Int)))) ∧ (x0_final.f_used ≤ (Makoto.Seq.len x0_final.f_bytes))) ∧ (MakotoPkg.m_coder.sf_wrote x0_in x0_dest (4 : Int) b0_end)) ∧ (MakotoPkg.m_coder.sf_prefix x0_dest (4 : Int) (b0_end - x0_final.f_used) (Makoto.toBool (x0_layout ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) x0_final.f_used)) ∧ ((Makoto.Seq.subrange x0_dest (b0_end - x0_final.f_used) b0_end) = (Makoto.Seq.subrange x0_final.f_bytes (0 : Int) x0_final.f_used))) | none => ((x0_dest = x0_in) ∧ ((x0_final.f_used > (Makoto.Seq.len x0_final.f_bytes)) ∨ ((((4 : Int) + (if x0_layout = MakotoPkg.m_coder.T_Layout.v_Fixed then (8 : Int) else (MakotoPkg.m_coder.sf_groups x0_final.f_used))) + x0_final.f_used) > (Makoto.Seq.len x0_dest))))) →\n  (x0_n = (none : Option Int)) ∧ (x0_dest = (List.replicate (6 : Nat) (11 : Int)))'
owned_delta concrete_encodings '/(h14 /s/4 : Int/3 : Int/g' '/^  (x0_n /s/6 : Nat/5 : Nat/'
echo 'Owned text, sliced validation and checked writes controls passed.'

# Distinct binder names, a fresh range index and the same byte
# guard appear in both a rejected and an admitted span.
span_check() {
    mode="archive-replay-v66"
    relation "$claim" contextual '[[1]]'
    test_archive prior-span 1
    mode="archive-replay-v67"
    test_archive exact-span 0
    for edit do
        bad=$(printf '%b' "$claim" | sed "$edit")
        [ "$bad" != "$(printf '%b' "$claim")" ]
        bad=$(printf '%s\n' "$bad" | awk 'NR>1 {printf "\\n"} {printf "%s", $0}')
        relation "$bad" contextual '[[1]]'
        test_archive wrong-span 1
    done
    for weight in '[[0]]' '[[1,0]]' '[[1],[1]]'; do
        relation "$claim" contextual "$weight"
        test_archive bad-span-weight 1
    done
    relation "$claim" focused '[[1]]'
    test_archive wrong-span-selector 1
}
claim='∀ (x0_source : List Int) (x0_start : Int) (x0_limit : Int) (t9_0 : Int) (t1_0 : Bool) (t2_0 : Bool) (t3_0 : Bool) (t2_1 : Bool) (t2_2 : Bool),\n  (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_source)) ∧ (((Makoto.Seq.len x0_source) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_source)) → (((0 : Int) ≤ (Makoto.Seq.get x0_source w0)) ∧ ((Makoto.Seq.get x0_source w0) ≤ (255 : Int))))))) →\n  (h2 : ((0 : Int) ≤ x0_start) ∧ (x0_start ≤ (18446744073709551615 : Int))) →\n  (h3 : ((0 : Int) ≤ x0_limit) ∧ (x0_limit ≤ (18446744073709551615 : Int))) →\n  (h4 : t9_0 = (Makoto.Seq.len x0_source)) →\n  (h5 : ((0 : Int) ≤ t9_0) ∧ (t9_0 ≤ (18446744073709551615 : Int))) →\n  (h6 : t1_0 = (decide (x0_limit > t9_0))) →\n  (h7 : (t1_0 = true) ∨ (t1_0 = false)) →\n  (h8 : (t1_0 = true) → (t2_0 = true)) →\n  (h9 : (t1_0 = false) → (t3_0 = (decide (x0_start > x0_limit)))) →\n  (h10 : (t1_0 = false) → (t2_1 = t3_0)) →\n  (h11 : (t1_0 = true) → (t2_2 = t2_0)) →\n  (h12 : (t1_0 = false) → (t2_2 = t2_1)) →\n  (h13 : t2_2 = true) →\n  (((x0_start ≤ x0_limit) ∧ (x0_limit ≤ (Makoto.Seq.len x0_source))) ∧ (∀ b4_k : Int, ((x0_start ≤ b4_k) ∧ (b4_k < x0_limit)) → ((Makoto.Seq.get x0_source b4_k) < (128 : Int)))) → (false = true)'
span_check '/(h6 /s/>/</' '/(h8 /s/t2_0 = true/t2_0 = false/' '/(h13 /s/true/false/' 's/b4_k < x0_limit/b4_k < x0_start/' 's/b4_k/x0_limit/g'
claim='∀ (x0_source : List Int) (x0_start : Int) (x0_limit : Int) (t9_0 : Int) (t1_0 : Bool) (t2_0 : Bool) (t3_0 : Bool) (t2_1 : Bool) (t2_2 : Bool) (x0_cursor : Int),\n  (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_source)) ∧ (((Makoto.Seq.len x0_source) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_source)) → (((0 : Int) ≤ (Makoto.Seq.get x0_source w0)) ∧ ((Makoto.Seq.get x0_source w0) ≤ (255 : Int))))))) →\n  (h2 : ((0 : Int) ≤ x0_start) ∧ (x0_start ≤ (18446744073709551615 : Int))) →\n  (h3 : ((0 : Int) ≤ x0_limit) ∧ (x0_limit ≤ (18446744073709551615 : Int))) →\n  (h4 : t9_0 = (Makoto.Seq.len x0_source)) →\n  (h5 : ((0 : Int) ≤ t9_0) ∧ (t9_0 ≤ (18446744073709551615 : Int))) →\n  (h6 : t1_0 = (decide (x0_limit > t9_0))) →\n  (h7 : (t1_0 = true) ∨ (t1_0 = false)) →\n  (h8 : (t1_0 = true) → (t2_0 = true)) →\n  (h9 : (t1_0 = false) → (t3_0 = (decide (x0_start > x0_limit)))) →\n  (h10 : (t1_0 = false) → (t2_1 = t3_0)) →\n  (h11 : (t1_0 = true) → (t2_2 = t2_0)) →\n  (h12 : (t1_0 = false) → (t2_2 = t2_1)) →\n  (h13 : t2_2 = false) →\n  (h14 : x0_cursor = x0_start) →\n  (h15 : ((0 : Int) ≤ x0_cursor) ∧ (x0_cursor ≤ (18446744073709551615 : Int))) →\n  (h16 : (x0_start ≤ x0_cursor) ∧ ((x0_cursor ≤ x0_limit) ∧ (x0_limit ≤ (Makoto.Seq.len x0_source)))) →\n  (h17 : (x0_cursor > x0_start) → (((Makoto.Seq.get x0_source x0_start) < (128 : Int)) ∨ (x0_limit < (x0_start + (16 : Int))))) →\n  (h18 : (x0_cursor > x0_start) → (((Makoto.Seq.get x0_source x0_start) < (128 : Int)) ∨ (((194 : Int) ≤ (Makoto.Seq.get x0_source x0_start)) ∧ ((Makoto.Seq.get x0_source x0_start) ≤ (244 : Int))))) →\n  (x0_cursor = (x0_start + (3 : Int))) → ((Makoto.Seq.get x0_source x0_start) < (128 : Int))'
span_check '/(h6 /s/>/</' '/(h8 /s/t2_0 = true/t2_0 = false/' '/(h14 /s/= x0_start/= x0_limit/' 's/x0_start + (3 :/x0_start + (0 :/' '/(h17 /s/x0_source x0_start/x0_source x0_cursor/'
echo 'Range introduction and ordered byte read controls passed.'

# A closed record refinement yields length, index domain and
# used-count checks. The indexed row keeps its own scalar column.
definitions='namespace MakotoPkg

structure m_test.T_Block where
  f_bytes : List Int
  f_used : Int
deriving DecidableEq

end MakotoPkg
'
defs=$(printf '%s' "$definitions" | tagged definitions)
filled='(((Makoto.Seq.len (({ f_bytes := List.replicate (8 : Nat) (0 : Int), f_used := (0 : Int) } : MakotoPkg.m_test.T_Block).f_bytes)) = (8 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (8 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get (({ f_bytes := List.replicate (8 : Nat) (0 : Int), f_used := (0 : Int) } : MakotoPkg.m_test.T_Block).f_bytes) w0)) ∧ ((Makoto.Seq.get (({ f_bytes := List.replicate (8 : Nat) (0 : Int), f_used := (0 : Int) } : MakotoPkg.m_test.T_Block).f_bytes) w0) ≤ (255 : Int)))))) ∧ (((0 : Int) ≤ (({ f_bytes := List.replicate (8 : Nat) (0 : Int), f_used := (0 : Int) } : MakotoPkg.m_test.T_Block).f_used)) ∧ ((({ f_bytes := List.replicate (8 : Nat) (0 : Int), f_used := (0 : Int) } : MakotoPkg.m_test.T_Block).f_used) ≤ (18446744073709551615 : Int)))'
relation "$filled" frames '[[1],[1],[1]]'
mode="archive-replay-v67"
test_archive prior-zero-block 1
mode="archive-replay-v68"
test_archive zero-block 0
for edit in 's/f_used := (0/f_used := (1/g' 's/(8 :/(31 :/g'; do
    claim=$(printf '%s' "$filled" | sed "$edit")
    relation "$claim" frames '[[1],[1],[1]]'
    test_archive changed-zero-block 0
done
for edit in 's/(8 : Int)/(7 : Int)/' 's/replicate (8 : Nat) (0/replicate (8 : Nat) (256/g' \
    's/f_used := (0/f_used := (18446744073709551616/g' \
    's/f_used := (0/f_used := (2/' 's/w0 < (8/w0 < (9/' 's/m_test.T_Block/m_test.T_Missing/g'; do
    bad=$(printf '%s' "$filled" | sed "$edit")
    [ "$bad" != "$filled" ]
    relation "$bad" frames '[[1],[1],[1]]'
    test_archive invalid-zero-block 1
done
for weight in '[[1],[1]]' '[[1],[1,0],[1]]' '[[1],[1],[1],[1]]' '[[1],[0],[1]]' '[[1],[1],[0]]'; do
    relation "$filled" frames "$weight"
    test_archive wrong-zero-block-weight 1
done
relation "$filled" frame_return '[[1],[1],[1]]'
test_archive wrong-zero-block-translation 1
definitions=$(printf '%s' "$definitions" | sed 's/f_bytes : List Int/f_bytes : Int/')
defs=$(printf '%s' "$definitions" | tagged definitions)
relation "$filled" frames '[[1],[1],[1]]'
test_archive wrong-zero-block-field 1
echo 'Replicated bytes and ordered field-domain controls passed.'

# Match the two option branches and all declared layout constructors.
definitions='namespace MakotoPkg

inductive m_coder.T_Layout where
  | v_Fixed | v_Compact | v_Dense
deriving DecidableEq

structure m_coder.T_Number where
  f_value : Int
  f_next : Int
deriving DecidableEq

def m_coder.sf_groups (x0_value : Int) : Int :=
  if g0 : x0_value ≥ (0 : Int) then (if c1 : x0_value < (128 : Int) then (1 : Int) else ((1 : Int) + (MakotoPkg.m_coder.sf_groups (x0_value / (128 : Int))))) else (0 : Int)
termination_by (x0_value + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_coder.sf_var_bytes (x0_data : List Int) (x0_at : Int) (x0_value : Int) : Prop :=
  @dite Prop ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ (x0_value ≥ (0 : Int))) (Classical.propDecidable _) (fun g0 => @dite Prop (let b0_chain : Int := (0 : Int); let b1_chain : Int := x0_at; let b2_chain : Int := Makoto.Seq.len x0_data; if c2 : b0_chain ≤ b1_chain then (b1_chain < b2_chain) else False) (Classical.propDecidable _) (fun c1 => if c3 : x0_value < (128 : Int) then ((Makoto.Seq.get x0_data x0_at) = x0_value) else (if c4 : (Makoto.Seq.get x0_data x0_at) = ((128 : Int) + (x0_value % (128 : Int))) then (MakotoPkg.m_coder.sf_var_bytes x0_data (x0_at + (1 : Int)) (x0_value / (128 : Int))) else False)) (fun c1 => False)) (fun g0 => False)
termination_by (x0_value + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_coder.sf_le_value (x0_data : List Int) (x0_at : Int) (x0_width : Int) : Int :=
  @dite Int ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ ((((0 : Int) ≤ x0_at) ∧ ((0 : Int) ≤ x0_width)) ∧ ((x0_at + x0_width) ≤ (Makoto.Seq.len x0_data)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_width = (0 : Int) then (0 : Int) else ((Makoto.Seq.get x0_data x0_at) + ((256 : Int) * (MakotoPkg.m_coder.sf_le_value x0_data (x0_at + (1 : Int)) (x0_width - (1 : Int)))))) (fun g0 => (0 : Int))
termination_by (x0_width + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_coder.sf_prefix (x0_data : List Int) (x0_at : Int) (x0_next : Int) (x0_compact : Bool) (x0_value : Int) : Prop :=
  ((((0 : Int) ≤ x0_at) ∧ ((x0_at < x0_next) ∧ (x0_next ≤ (Makoto.Seq.len x0_data)))) ∧ (x0_value ≥ (0 : Int))) ∧ (((x0_compact = true) → ((x0_next = (x0_at + (MakotoPkg.m_coder.sf_groups x0_value))) ∧ (MakotoPkg.m_coder.sf_var_bytes x0_data x0_at x0_value))) ∧ ((¬(x0_compact = true)) → ((x0_next = (x0_at + (8 : Int))) ∧ ((MakotoPkg.m_coder.sf_le_value x0_data x0_at (8 : Int)) = x0_value))))

def m_coder.sf_low_groups (x0_data : List Int) (x0_at : Int) (x0_n : Int) : Int :=
  @dite Int ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ ((((0 : Int) ≤ x0_at) ∧ ((0 : Int) ≤ x0_n)) ∧ ((x0_at + x0_n) ≤ (Makoto.Seq.len x0_data)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_n = (0 : Int) then (0 : Int) else (((Makoto.Seq.get x0_data x0_at) % (128 : Int)) + ((128 : Int) * (MakotoPkg.m_coder.sf_low_groups x0_data (x0_at + (1 : Int)) (x0_n - (1 : Int)))))) (fun g0 => (0 : Int))
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_coder.sf_accepts_prefix (x0_data : List Int) (x0_at : Int) (x0_end : Int) (x0_n : Int) (x0_compact : Bool) (x0_limit : Int) (x0_include_child : Bool) : Prop :=
  (((if x0_compact = true then (MakotoPkg.m_coder.sf_low_groups x0_data x0_at x0_n) else (MakotoPkg.m_coder.sf_le_value x0_data x0_at x0_n)) ≤ x0_limit) ∧ ((¬(x0_include_child = true)) ∨ (((x0_at + x0_n) + (if x0_compact = true then (MakotoPkg.m_coder.sf_low_groups x0_data x0_at x0_n) else (MakotoPkg.m_coder.sf_le_value x0_data x0_at x0_n))) ≤ x0_end))) ∧ (MakotoPkg.m_coder.sf_prefix x0_data x0_at (x0_at + x0_n) x0_compact (if x0_compact = true then (MakotoPkg.m_coder.sf_low_groups x0_data x0_at x0_n) else (MakotoPkg.m_coder.sf_le_value x0_data x0_at x0_n)))

def m_coder.sf_has_prefix (x0_data : List Int) (x0_at : Int) (x0_end : Int) (x0_compact : Bool) (x0_limit : Int) (x0_include_child : Bool) : Prop :=
  (((0 : Int) ≤ x0_at) ∧ ((x0_at ≤ x0_end) ∧ (x0_end ≤ (Makoto.Seq.len x0_data)))) ∧ (∃ b4_n : Int, (((1 : Int) ≤ b4_n) ∧ (b4_n < (11 : Int))) ∧ (((x0_at + b4_n) ≤ x0_end) ∧ (MakotoPkg.m_coder.sf_accepts_prefix x0_data x0_at x0_end b4_n x0_compact x0_limit x0_include_child)))

def m_coder.sf_wrote (x0_before : List Int) (x0_after : List Int) (x0_at : Int) (x0_next : Int) : Prop :=
  ((((0 : Int) ≤ x0_at) ∧ ((x0_at ≤ x0_next) ∧ (x0_next ≤ (Makoto.Seq.len x0_after)))) ∧ ((Makoto.Seq.len x0_before) = (Makoto.Seq.len x0_after))) ∧ (∀ b4_i : Int, (((0 : Int) ≤ b4_i) ∧ (b4_i < (Makoto.Seq.len x0_before))) → (((b4_i < x0_at) ∨ (b4_i ≥ x0_next)) → ((Makoto.Seq.get x0_after b4_i) = (Makoto.Seq.get x0_before b4_i))))

def m_coder.sf_word_width (x0_width : Int) : Prop :=
  (((x0_width = (1 : Int)) ∨ (x0_width = (2 : Int))) ∨ (x0_width = (4 : Int))) ∨ (x0_width = (8 : Int))

def m_coder.sf_capacity (x0_radix : Int) (x0_n : Int) : Int :=
  if g0 : (x0_radix > (0 : Int)) ∧ (x0_n ≥ (0 : Int)) then (if c1 : x0_n = (0 : Int) then (1 : Int) else (x0_radix * (MakotoPkg.m_coder.sf_capacity x0_radix (x0_n - (1 : Int))))) else (0 : Int)
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

end MakotoPkg
'
defs=$(printf '%s' "$definitions" | tagged definitions)
typed_tag='∀ (x0_data : List Int) (x0_start : Int) (x0_limit : Int) (x0_mode : MakotoPkg.m_coder.T_Layout) (x0_layout : MakotoPkg.m_coder.T_Layout) (x0_test : Bool) (x0_raw : Option MakotoPkg.m_coder.T_Number) (x0_answer : Option MakotoPkg.m_coder.T_Number),\n  (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_data)) ∧ (((Makoto.Seq.len x0_data) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))))) →\n  (h2 : ((0 : Int) ≤ x0_start) ∧ (x0_start ≤ (18446744073709551615 : Int))) →\n  (h3 : ((0 : Int) ≤ x0_limit) ∧ (x0_limit ≤ (18446744073709551615 : Int))) →\n  (h4 : x0_layout = MakotoPkg.m_coder.T_Layout.v_Dense) →\n  (h5 : x0_test = (decide (x0_mode ≠ x0_layout))) →\n  (h6 : x0_test = true) →\n  (h7 : ∀ w0 : MakotoPkg.m_coder.T_Number, (x0_raw = (some w0)) → ((((0 : Int) ≤ w0.f_value) ∧ (w0.f_value ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ w0.f_next) ∧ (w0.f_next ≤ (18446744073709551615 : Int))))) →\n  (h8 : match x0_raw with | some b0_tag => (((((((x0_start ≤ b0_tag.f_next) ∧ (b0_tag.f_next ≤ x0_limit)) ∧ (x0_limit ≤ (Makoto.Seq.len x0_data))) ∧ (MakotoPkg.m_coder.sf_word_width (4 : Int))) ∧ (b0_tag.f_next = (x0_start + (4 : Int)))) ∧ (b0_tag.f_value = (MakotoPkg.m_coder.sf_le_value x0_data x0_start (4 : Int)))) ∧ (b0_tag.f_value < (MakotoPkg.m_coder.sf_capacity (256 : Int) (4 : Int)))) | none => (((¬(MakotoPkg.m_coder.sf_word_width (4 : Int))) ∨ (x0_limit > (Makoto.Seq.len x0_data))) ∨ ((x0_start + (4 : Int)) > x0_limit))) →\n  (h9 : x0_answer = x0_raw) →\n  match x0_answer with | some b0_tag => (((((x0_start ≤ b0_tag.f_next) ∧ (b0_tag.f_next ≤ x0_limit)) ∧ (x0_limit ≤ (Makoto.Seq.len x0_data))) ∧ (b0_tag.f_value ≤ (4294967295 : Int))) ∧ (((x0_mode = MakotoPkg.m_coder.T_Layout.v_Dense) → (MakotoPkg.m_coder.sf_prefix x0_data x0_start b0_tag.f_next true b0_tag.f_value)) ∧ ((¬(x0_mode = MakotoPkg.m_coder.T_Layout.v_Dense)) → ((b0_tag.f_next = (x0_start + (4 : Int))) ∧ (b0_tag.f_value = (MakotoPkg.m_coder.sf_le_value x0_data x0_start (4 : Int))))))) | none => (((x0_mode = MakotoPkg.m_coder.T_Layout.v_Dense) → (¬(MakotoPkg.m_coder.sf_has_prefix x0_data x0_start x0_limit true (4294967295 : Int) false))) ∧ ((¬(x0_mode = MakotoPkg.m_coder.T_Layout.v_Dense)) → ((x0_limit > (Makoto.Seq.len x0_data)) ∨ ((x0_start + (4 : Int)) > x0_limit))))'
tag_choices='["bounds","bounds","bounds","bounds","bounds","bounds"]'
tag_rows='[[1],[1],[1],[1],[1],[1]]'
component_slot "$typed_tag" "$tag_choices" "$tag_rows" 3 cases
mode="archive-replay-v68"
test_archive prior-tag-cases 1
mode="archive-replay-v69"
test_archive fixed-tag-cases 0
for edit in '/(h4 /s/v_Dense/v_Compact/' '/(h5 /s/≠/=/' '/(h6 /s/true/false/' \
    '/(h7 /s/f_next/f_value/g' '/(h8 /s/4 : Int/8 : Int/g' '/(h9 /d' \
    '/^  match /s/4294967295/4294967294/g'; do
    bad=$(printf '%b' "$typed_tag" | sed "$edit")
    [ "$bad" != "$(printf '%b' "$typed_tag")" ]
    bad=$(printf '%s\n' "$bad" | awk 'NR>1 {printf "\\n"} {printf "%s", $0}')
    component_slot "$bad" "$tag_choices" "$tag_rows" 3 cases
    test_archive wrong-tag-contract 1
done
for invalid in '["bounds","bounds","bounds"]' '["bounds","bounds","bounds","integer_relations","bounds","bounds"]'; do
    component_slot "$typed_tag" "$invalid" "$tag_rows" 3 cases
    test_archive wrong-tag-layout-components 1
done
for invalid in '[[1],[1],[1]]' '[[1],[1],[1],[1],[1],[1],[1]]' '[[1],[1],[0],[1],[1],[1]]' '[[1],[1],[1],[1,0],[1],[1]]'; do
    component_slot "$typed_tag" "$tag_choices" "$invalid" 3 cases
    test_archive invalid-tag-rows 1
done
component_slot "$typed_tag" "$tag_choices" "$tag_rows" 3 components
test_archive wrong-tag-selector 1
definitions=$(printf '%s' "$definitions" | sed 's/v_Compact | v_Dense/v_Fixed | v_Dense/')
defs=$(printf '%s' "$definitions" | tagged definitions)
component_slot "$typed_tag" "$tag_choices" "$tag_rows" 3 cases
test_archive repeated-tag-constructor 1
echo 'Tag reader option, layout and capacity controls passed.'

# Dense open, one prefix per child and paired reads with rollback.
entries_defs='namespace MakotoPkg

inductive m_words.T_Layout where
  | v_Fixed | v_Compact | v_Dense
deriving DecidableEq
instance : Inhabited MakotoPkg.m_words.T_Layout := ⟨MakotoPkg.m_words.T_Layout.v_Fixed⟩

structure m_series.T_Loop where
  f_layout : MakotoPkg.m_words.T_Layout
  f_pos : Int
  f_end : Int
  f_left : Int
  f_map : Bool
deriving DecidableEq
instance : Inhabited MakotoPkg.m_series.T_Loop :=
  ⟨({ f_layout := MakotoPkg.m_words.T_Layout.v_Fixed, f_pos := (0 : Int), f_end := (0 : Int), f_left := (0 : Int), f_map := false } : MakotoPkg.m_series.T_Loop)⟩

structure m_words.T_Span where
  f_start : Int
  f_end : Int
deriving DecidableEq
instance : Inhabited MakotoPkg.m_words.T_Span :=
  ⟨({ f_start := (0 : Int), f_end := (0 : Int) } : MakotoPkg.m_words.T_Span)⟩

structure m_series.T_Pair where
  f_key : MakotoPkg.m_words.T_Span
  f_value : MakotoPkg.m_words.T_Span
deriving DecidableEq
instance : Inhabited MakotoPkg.m_series.T_Pair :=
  ⟨({ f_key := ({ f_start := (0 : Int), f_end := (0 : Int) } : MakotoPkg.m_words.T_Span), f_value := ({ f_start := (0 : Int), f_end := (0 : Int) } : MakotoPkg.m_words.T_Span) } : MakotoPkg.m_series.T_Pair)⟩

def m_series.sf_room (x0_layout : MakotoPkg.m_words.T_Layout) (x0_map : Bool) (x0_left : Int) (x0_pos : Int) (x0_end : Int) : Prop :=
  (((0 : Int) ≤ x0_left) ∧ ((x0_pos + (x0_left * (if x0_map = true then ((2 : Int) * (if x0_layout = MakotoPkg.m_words.T_Layout.v_Fixed then (8 : Int) else (1 : Int))) else (if x0_layout = MakotoPkg.m_words.T_Layout.v_Fixed then (8 : Int) else (1 : Int))))) ≤ x0_end)) ∧ ((x0_left ≠ (0 : Int)) ∨ (x0_pos = x0_end))

def m_series.sf_final_position (x0_it : MakotoPkg.m_series.T_Loop) (x0_next : Int) : Prop :=
  ((0 : Int) ≤ x0_next) ∧ (((x0_it.f_left = (1 : Int)) → (x0_next = x0_it.f_end)) ∧ ((¬(x0_it.f_left = (1 : Int))) → (x0_next < x0_it.f_end)))

def m_series.sf_advanced (x0_before : MakotoPkg.m_series.T_Loop) (x0_after : MakotoPkg.m_series.T_Loop) (x0_next : Int) : Prop :=
  (((((x0_after.f_pos = x0_next) ∧ ((x0_after.f_left + (1 : Int)) = x0_before.f_left)) ∧ (x0_after.f_layout = x0_before.f_layout)) ∧ ((x0_after.f_map = true) ↔ (x0_before.f_map = true))) ∧ (x0_after.f_end = x0_before.f_end)) ∧ (MakotoPkg.m_series.sf_final_position x0_before x0_next)

def m_words.sf_le_value (x0_data : List Int) (x0_at : Int) (x0_width : Int) : Int :=
  @dite Int ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ ((((0 : Int) ≤ x0_at) ∧ ((0 : Int) ≤ x0_width)) ∧ ((x0_at + x0_width) ≤ (Makoto.Seq.len x0_data)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_width = (0 : Int) then (0 : Int) else ((Makoto.Seq.get x0_data x0_at) + ((256 : Int) * (MakotoPkg.m_words.sf_le_value x0_data (x0_at + (1 : Int)) (x0_width - (1 : Int)))))) (fun g0 => (0 : Int))
termination_by (x0_width + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_words.sf_groups (x0_value : Int) : Int :=
  if g0 : x0_value ≥ (0 : Int) then (if c1 : x0_value < (128 : Int) then (1 : Int) else ((1 : Int) + (MakotoPkg.m_words.sf_groups (x0_value / (128 : Int))))) else (0 : Int)
termination_by (x0_value + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_words.sf_var_bytes (x0_data : List Int) (x0_at : Int) (x0_value : Int) : Prop :=
  @dite Prop ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ (x0_value ≥ (0 : Int))) (Classical.propDecidable _) (fun g0 => @dite Prop (let b0_chain : Int := (0 : Int); let b1_chain : Int := x0_at; let b2_chain : Int := Makoto.Seq.len x0_data; if c2 : b0_chain ≤ b1_chain then (b1_chain < b2_chain) else False) (Classical.propDecidable _) (fun c1 => if c3 : x0_value < (128 : Int) then ((Makoto.Seq.get x0_data x0_at) = x0_value) else (if c4 : (Makoto.Seq.get x0_data x0_at) = ((128 : Int) + (x0_value % (128 : Int))) then (MakotoPkg.m_words.sf_var_bytes x0_data (x0_at + (1 : Int)) (x0_value / (128 : Int))) else False)) (fun c1 => False)) (fun g0 => False)
termination_by (x0_value + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_words.sf_prefix (x0_data : List Int) (x0_at : Int) (x0_next : Int) (x0_compact : Bool) (x0_value : Int) : Prop :=
  ((((0 : Int) ≤ x0_at) ∧ ((x0_at < x0_next) ∧ (x0_next ≤ (Makoto.Seq.len x0_data)))) ∧ (x0_value ≥ (0 : Int))) ∧ (((x0_compact = true) → ((x0_next = (x0_at + (MakotoPkg.m_words.sf_groups x0_value))) ∧ (MakotoPkg.m_words.sf_var_bytes x0_data x0_at x0_value))) ∧ ((¬(x0_compact = true)) → ((x0_next = (x0_at + (8 : Int))) ∧ ((MakotoPkg.m_words.sf_le_value x0_data x0_at (8 : Int)) = x0_value))))

def m_series.sf_child (x0_data : List Int) (x0_it : MakotoPkg.m_series.T_Loop) (x0_at : Int) (x0_span : MakotoPkg.m_words.T_Span) : Prop :=
  ((x0_at < x0_span.f_start) ∧ ((x0_span.f_start ≤ x0_span.f_end) ∧ ((x0_span.f_end ≤ x0_it.f_end) ∧ (x0_it.f_end ≤ (Makoto.Seq.len x0_data))))) ∧ (MakotoPkg.m_words.sf_prefix x0_data x0_at x0_span.f_start (Makoto.toBool (x0_it.f_layout ≠ MakotoPkg.m_words.T_Layout.v_Fixed)) (x0_span.f_end - x0_span.f_start))

def m_words.sf_low_groups (x0_data : List Int) (x0_at : Int) (x0_n : Int) : Int :=
  @dite Int ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ ((((0 : Int) ≤ x0_at) ∧ ((0 : Int) ≤ x0_n)) ∧ ((x0_at + x0_n) ≤ (Makoto.Seq.len x0_data)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_n = (0 : Int) then (0 : Int) else (((Makoto.Seq.get x0_data x0_at) % (128 : Int)) + ((128 : Int) * (MakotoPkg.m_words.sf_low_groups x0_data (x0_at + (1 : Int)) (x0_n - (1 : Int)))))) (fun g0 => (0 : Int))
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_words.sf_accepts_prefix (x0_data : List Int) (x0_at : Int) (x0_end : Int) (x0_n : Int) (x0_compact : Bool) (x0_limit : Int) (x0_include_child : Bool) : Prop :=
  (((if x0_compact = true then (MakotoPkg.m_words.sf_low_groups x0_data x0_at x0_n) else (MakotoPkg.m_words.sf_le_value x0_data x0_at x0_n)) ≤ x0_limit) ∧ ((¬(x0_include_child = true)) ∨ (((x0_at + x0_n) + (if x0_compact = true then (MakotoPkg.m_words.sf_low_groups x0_data x0_at x0_n) else (MakotoPkg.m_words.sf_le_value x0_data x0_at x0_n))) ≤ x0_end))) ∧ (MakotoPkg.m_words.sf_prefix x0_data x0_at (x0_at + x0_n) x0_compact (if x0_compact = true then (MakotoPkg.m_words.sf_low_groups x0_data x0_at x0_n) else (MakotoPkg.m_words.sf_le_value x0_data x0_at x0_n)))

def m_words.sf_candidate (x0_data : List Int) (x0_at : Int) (x0_end : Int) (x0_n : Int) (x0_compact : Bool) (x0_child : Bool) : Int :=
  @ite Int (((((0 : Int) ≤ x0_at) ∧ (((1 : Int) ≤ x0_n) ∧ (x0_n ≤ (10 : Int)))) ∧ (((x0_at + x0_n) ≤ x0_end) ∧ (x0_end ≤ (Makoto.Seq.len x0_data)))) ∧ (MakotoPkg.m_words.sf_accepts_prefix x0_data x0_at x0_end x0_n x0_compact (18446744073709551615 : Int) x0_child)) (Classical.propDecidable _) (if x0_compact = true then (MakotoPkg.m_words.sf_low_groups x0_data x0_at x0_n) else (MakotoPkg.m_words.sf_le_value x0_data x0_at x0_n)) (-1 : Int)

def m_series.sf_opened (x0_data : List Int) (x0_at : Int) (x0_end : Int) (x0_layout : MakotoPkg.m_words.T_Layout) (x0_map : Bool) (x0_result_it : Option MakotoPkg.m_series.T_Loop) : Prop :=
  match x0_result_it with | some b0_it => (((((((x0_at < b0_it.f_pos) ∧ ((b0_it.f_pos ≤ x0_end) ∧ (x0_end ≤ (Makoto.Seq.len x0_data)))) ∧ (b0_it.f_end = x0_end)) ∧ ((b0_it.f_map = true) ↔ (x0_map = true))) ∧ (b0_it.f_layout = x0_layout)) ∧ (MakotoPkg.m_words.sf_prefix x0_data x0_at b0_it.f_pos (Makoto.toBool (x0_layout = MakotoPkg.m_words.T_Layout.v_Dense)) b0_it.f_left)) ∧ (MakotoPkg.m_series.sf_room x0_layout x0_map b0_it.f_left b0_it.f_pos x0_end)) | none => (¬(∃ b5_n : Int, (((1 : Int) ≤ b5_n) ∧ (b5_n < (11 : Int))) ∧ (MakotoPkg.m_series.sf_room x0_layout x0_map (MakotoPkg.m_words.sf_candidate x0_data x0_at x0_end b5_n (Makoto.toBool (x0_layout = MakotoPkg.m_words.T_Layout.v_Dense)) false) (x0_at + b5_n) x0_end)))

def m_series.sf_child_end (x0_data : List Int) (x0_it : MakotoPkg.m_series.T_Loop) (x0_at : Int) (x0_n : Int) : Int :=
  if (MakotoPkg.m_words.sf_candidate x0_data x0_at x0_it.f_end x0_n (Makoto.toBool (x0_it.f_layout ≠ MakotoPkg.m_words.T_Layout.v_Fixed)) true) < (0 : Int) then (-1 : Int) else ((x0_at + x0_n) + (MakotoPkg.m_words.sf_candidate x0_data x0_at x0_it.f_end x0_n (Makoto.toBool (x0_it.f_layout ≠ MakotoPkg.m_words.T_Layout.v_Fixed)) true))

end MakotoPkg
'
definitions=$entries_defs
defs=$(printf '%s' "$definitions" | tagged definitions)
entries_read='∀ (x0_bytes : List Int) (t0_0 : MakotoPkg.m_words.T_Layout) (cr2 : Option MakotoPkg.m_series.T_Loop) (t1_0 : Option MakotoPkg.m_series.T_Loop) (x0_value : MakotoPkg.m_series.T_Loop) (t2_0 : MakotoPkg.m_series.T_Loop) (x0_it : MakotoPkg.m_series.T_Loop) (cr7 : Option MakotoPkg.m_words.T_Span) (cw7_0 : MakotoPkg.m_series.T_Loop) (x1_it : MakotoPkg.m_series.T_Loop) (t3_0 : Option MakotoPkg.m_words.T_Span) (x0_a : Option MakotoPkg.m_words.T_Span) (cr9 : Option MakotoPkg.m_words.T_Span) (cw9_0 : MakotoPkg.m_series.T_Loop) (x2_it : MakotoPkg.m_series.T_Loop) (t4_0 : Option MakotoPkg.m_words.T_Span) (x0_b : Option MakotoPkg.m_words.T_Span) (cr11 : Option MakotoPkg.m_words.T_Span) (cw11_0 : MakotoPkg.m_series.T_Loop) (x3_it : MakotoPkg.m_series.T_Loop) (t5_0 : Option MakotoPkg.m_words.T_Span) (x0_done : Option MakotoPkg.m_words.T_Span),\n  (h1 : x0_bytes = ([(2 : Int), (0 : Int), (1 : Int), (120 : Int)] : List Int)) →\n  (h2 : t0_0 = MakotoPkg.m_words.T_Layout.v_Dense) →\n  (h3 : MakotoPkg.m_series.sf_opened x0_bytes (0 : Int) (4 : Int) t0_0 false cr2) →\n  (h4 : t1_0 = cr2) →\n  (h5 : (Option.isSome t1_0) = true) →\n  (h6 : ((Option.isSome t1_0) = true) → (t1_0 = (some x0_value))) →\n  (h7 : ((Option.isSome t1_0) = true) → (t2_0 = x0_value)) →\n  (h8 : x0_it = t2_0) →\n  (h9 : match cr7 with | some b0_s => (((¬(x0_it.f_map = true)) ∧ (MakotoPkg.m_series.sf_child x0_bytes x0_it x0_it.f_pos b0_s)) ∧ (MakotoPkg.m_series.sf_advanced x0_it cw7_0 b0_s.f_end)) | none => ((cw7_0 = x0_it) ∧ (((cw7_0.f_map = true) ∨ (cw7_0.f_left = (0 : Int))) ∨ (¬(∃ b1_n : Int, (((1 : Int) ≤ b1_n) ∧ (b1_n < (11 : Int))) ∧ (MakotoPkg.m_series.sf_final_position cw7_0 (MakotoPkg.m_series.sf_child_end x0_bytes cw7_0 cw7_0.f_pos b1_n))))))) →\n  (h10 : x1_it = cw7_0) →\n  (h11 : t3_0 = cr7) →\n  (h12 : x0_a = t3_0) →\n  (h13 : match cr9 with | some b0_s => (((¬(x1_it.f_map = true)) ∧ (MakotoPkg.m_series.sf_child x0_bytes x1_it x1_it.f_pos b0_s)) ∧ (MakotoPkg.m_series.sf_advanced x1_it cw9_0 b0_s.f_end)) | none => ((cw9_0 = x1_it) ∧ (((cw9_0.f_map = true) ∨ (cw9_0.f_left = (0 : Int))) ∨ (¬(∃ b1_n : Int, (((1 : Int) ≤ b1_n) ∧ (b1_n < (11 : Int))) ∧ (MakotoPkg.m_series.sf_final_position cw9_0 (MakotoPkg.m_series.sf_child_end x0_bytes cw9_0 cw9_0.f_pos b1_n))))))) →\n  (h14 : x2_it = cw9_0) →\n  (h15 : t4_0 = cr9) →\n  (h16 : x0_b = t4_0) →\n  (h17 : match cr11 with | some b0_s => (((¬(x2_it.f_map = true)) ∧ (MakotoPkg.m_series.sf_child x0_bytes x2_it x2_it.f_pos b0_s)) ∧ (MakotoPkg.m_series.sf_advanced x2_it cw11_0 b0_s.f_end)) | none => ((cw11_0 = x2_it) ∧ (((cw11_0.f_map = true) ∨ (cw11_0.f_left = (0 : Int))) ∨ (¬(∃ b1_n : Int, (((1 : Int) ≤ b1_n) ∧ (b1_n < (11 : Int))) ∧ (MakotoPkg.m_series.sf_final_position cw11_0 (MakotoPkg.m_series.sf_child_end x0_bytes cw11_0 cw11_0.f_pos b1_n))))))) →\n  (h18 : x3_it = cw11_0) →\n  (h19 : t5_0 = cr11) →\n  (h20 : x0_done = t5_0) →'
entries_one="$entries_read\n  (x0_a = (some ({ f_start := (2 : Int), f_end := (2 : Int) } : MakotoPkg.m_words.T_Span))) ∧ (x0_b = (some ({ f_start := (3 : Int), f_end := (4 : Int) } : MakotoPkg.m_words.T_Span)))"
entries_done="$entries_read\n  (x0_done = (none : Option MakotoPkg.m_words.T_Span)) ∧ (x3_it.f_left = (0 : Int))"
entries_empty='∀ (x0_empty : List Int) (t6_0 : MakotoPkg.m_words.T_Layout) (cr17 : Option MakotoPkg.m_series.T_Loop) (t7_0 : Option MakotoPkg.m_series.T_Loop) (x0_exact : Option MakotoPkg.m_series.T_Loop) (t8_0 : MakotoPkg.m_words.T_Layout) (cr20 : Option MakotoPkg.m_series.T_Loop) (t9_0 : Option MakotoPkg.m_series.T_Loop) (x0_trailing : Option MakotoPkg.m_series.T_Loop),\n  (h1 : x0_empty = ([(0 : Int), (115 : Int)] : List Int)) →\n  (h2 : t6_0 = MakotoPkg.m_words.T_Layout.v_Dense) →\n  (h3 : MakotoPkg.m_series.sf_opened x0_empty (0 : Int) (1 : Int) t6_0 false cr17) →\n  (h4 : t7_0 = cr17) →\n  (h5 : x0_exact = t7_0) →\n  (h6 : t8_0 = MakotoPkg.m_words.T_Layout.v_Dense) →\n  (h7 : MakotoPkg.m_series.sf_opened x0_empty (0 : Int) (2 : Int) t8_0 false cr20) →\n  (h8 : t9_0 = cr20) →\n  (h9 : x0_trailing = t9_0) →\n  (x0_exact ≠ (none : Option MakotoPkg.m_series.T_Loop)) ∧ (x0_trailing = (none : Option MakotoPkg.m_series.T_Loop))'
entries_pair='∀ (x0_bytes : List Int) (t0_0 : MakotoPkg.m_words.T_Layout) (cr2 : Option MakotoPkg.m_series.T_Loop) (t1_0 : Option MakotoPkg.m_series.T_Loop) (x0_it : MakotoPkg.m_series.T_Loop) (t2_0 : MakotoPkg.m_series.T_Loop) (x0_good : MakotoPkg.m_series.T_Loop) (cr7 : Option MakotoPkg.m_series.T_Pair) (cw7_0 : MakotoPkg.m_series.T_Loop) (x1_good : MakotoPkg.m_series.T_Loop) (t3_0 : Option MakotoPkg.m_series.T_Pair) (x0_entry : Option MakotoPkg.m_series.T_Pair),\n  (h1 : x0_bytes = ([(1 : Int), (1 : Int), (97 : Int), (1 : Int), (98 : Int), (33 : Int)] : List Int)) →\n  (h2 : t0_0 = MakotoPkg.m_words.T_Layout.v_Dense) →\n  (h3 : MakotoPkg.m_series.sf_opened x0_bytes (0 : Int) (!END! : Int) t0_0 true cr2) →\n  (h4 : t1_0 = cr2) →\n  (h5 : (Option.isSome t1_0) = true) →\n  (h6 : ((Option.isSome t1_0) = true) → (t1_0 = (some x0_it))) →\n  (h7 : ((Option.isSome t1_0) = true) → (t2_0 = x0_it)) →\n  (h8 : x0_good = t2_0) →\n  (h9 : match cr7 with | some b0_e => ((((x0_good.f_map = true) ∧ (MakotoPkg.m_series.sf_child x0_bytes x0_good x0_good.f_pos b0_e.f_key)) ∧ (MakotoPkg.m_series.sf_child x0_bytes x0_good b0_e.f_key.f_end b0_e.f_value)) ∧ (MakotoPkg.m_series.sf_advanced x0_good cw7_0 b0_e.f_value.f_end)) | none => ((cw7_0 = x0_good) ∧ (((¬(cw7_0.f_map = true)) ∨ (cw7_0.f_left = (0 : Int))) ∨ (¬(∃ b1_n : Int, (((1 : Int) ≤ b1_n) ∧ (b1_n < (11 : Int))) ∧ (∃ b2_m : Int, (((1 : Int) ≤ b2_m) ∧ (b2_m < (11 : Int))) ∧ (MakotoPkg.m_series.sf_final_position cw7_0 (MakotoPkg.m_series.sf_child_end x0_bytes cw7_0 (MakotoPkg.m_series.sf_child_end x0_bytes cw7_0 cw7_0.f_pos b1_n) b2_m)))))))) →\n  (h10 : x1_good = cw7_0) →\n  (h11 : t3_0 = cr7) →\n  (h12 : x0_entry = t3_0) →'
entries_ok="$(printf '%s' "$entries_pair" | sed 's/!END!/5/')\n  x0_entry = (some ({ f_key := ({ f_start := (2 : Int), f_end := (3 : Int) } : MakotoPkg.m_words.T_Span), f_value := ({ f_start := (4 : Int), f_end := (5 : Int) } : MakotoPkg.m_words.T_Span) } : MakotoPkg.m_series.T_Pair))"
entries_bad="$(printf '%s' "$entries_pair" | sed 's/!END!/6/')\n  ((x0_entry = (none : Option MakotoPkg.m_series.T_Pair)) ∧ (x1_good.f_pos = (1 : Int))) ∧ (x1_good.f_left = (1 : Int))"

mode="archive-replay-v69"
relation "$entries_one" concrete_encodings
test_archive prior-entries 1
mode="archive-replay-v70"
for formula in "$entries_one" "$entries_done" "$entries_empty" "$entries_ok" "$entries_bad"; do
    relation "$formula" concrete_encodings
    test_archive dense-iterators 0
done
# Different body octets preserve the same delimiters.
alternate=$(printf '%s' "$entries_ok" | sed -e 's/(97 : Int)/(255 : Int)/' -e 's/(98 : Int)/(0 : Int)/')
relation "$alternate" concrete_encodings
test_archive dense-content 0
entries_change() {
    modified=$(printf '%s' "$1" | sed "$2")
    [ "$modified" != "$1" ]
    relation "$modified" concrete_encodings
    test_archive changed-collection 1
}
entries_change "$entries_one" 's/(120 : Int)/(121 : Int)/;s/f_start := (2/f_start := (3/'
entries_change "$entries_one" 's/(0 : Int), (1 : Int)/(128 : Int), (1 : Int)/'
entries_change "$entries_one" 's/v_Dense/v_Compact/'
entries_change "$entries_one" 's/(Option.isSome t1_0) = true/(Option.isSome t1_0) = false/'
entries_change "$entries_one" 's/x1_it = cw7_0/x1_it = cw9_0/'
entries_change "$entries_done" 's/x3_it.f_left = (0/x3_it.f_left = (1/'
entries_change "$entries_done" 's/x0_done = t5_0/x0_done = t4_0/'
entries_change "$entries_empty" 's/≠/=/'
entries_change "$entries_empty" 's/(2 : Int) t8_0/(1 : Int) t8_0/'
entries_change "$entries_ok" 's/f_end := (5/f_end := (6/'
entries_change "$entries_ok" 's/(5 : Int) t0_0/(6 : Int) t0_0/'
entries_change "$entries_ok" 's/b2_m/b1_n/g'
entries_change "$entries_bad" 's/(6 : Int) t0_0/(5 : Int) t0_0/'
entries_change "$entries_bad" 's/x1_good.f_pos = (1/x1_good.f_pos = (4/'
entries_change "$entries_bad" 's/x1_good.f_left = (1/x1_good.f_left = (0/'
entries_change "$entries_bad" 's/((cw7_0 = x0_good)/((cw7_0 ≠ x0_good)/'
for edit in 's/f_left : Int/f_left : Bool/' 's/f_key :/f_val :/' 's/≤ x0_left/≤ x0_pos/' 's/x0_next < x0_it/x0_next ≤ x0_it/' 's/(128 : Int)/(127 : Int)/g'; do
    definitions=$(printf '%s' "$entries_defs" | sed "$edit")
    definitions="$definitions
"
    [ "$definitions" != "$entries_defs" ]
    defs=$(printf '%s' "$definitions" | tagged definitions)
    relation "$entries_ok" concrete_encodings
    test_archive changed-iterator-equations 1
done
definitions=$entries_defs
defs=$(printf '%s' "$definitions" | tagged definitions)
for invalid in '[[1,0]]' '[[0]]' '[[1],[1]]' '[[01]]'; do
    relation "$entries_ok" concrete_encodings "$invalid"
    test_archive changed-iterator-row 1
done
relation "$entries_ok" bounds
test_archive changed-iterator-selector 1
echo 'Dense collection, final position and rollback controls passed.'

# The same two singleton branches arise from two distinct case lists.
prefix_defs='namespace MakotoPkg

structure m_width.T_Number where
  f_value : Int
  f_next : Int
deriving DecidableEq
instance : Inhabited MakotoPkg.m_width.T_Number :=
  ⟨({ f_value := (0 : Int), f_next := (0 : Int) } : MakotoPkg.m_width.T_Number)⟩

def m_width.sf_word_width (x0_width : Int) : Prop :=
  (((x0_width = (1 : Int)) ∨ (x0_width = (2 : Int))) ∨ (x0_width = (4 : Int))) ∨ (x0_width = (8 : Int))

def m_width.sf_capacity (x0_radix : Int) (x0_n : Int) : Int :=
  if g0 : (x0_radix > (0 : Int)) ∧ (x0_n ≥ (0 : Int)) then (if c1 : x0_n = (0 : Int) then (1 : Int) else (x0_radix * (MakotoPkg.m_width.sf_capacity x0_radix (x0_n - (1 : Int))))) else (0 : Int)
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_width.sf_digits (x0_data : List Int) (x0_start : Int) (x0_n : Int) (x0_radix : Int) (x0_marker : Int) (x0_value : Int) : Prop :=
  @dite Prop ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ ((((x0_radix > (0 : Int)) ∧ (x0_n ≥ (0 : Int))) ∧ ((0 : Int) ≤ x0_start)) ∧ ((x0_start + x0_n) ≤ (Makoto.Seq.len x0_data)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_n = (0 : Int) then True else (if c2 : (Makoto.Seq.get x0_data x0_start) = (x0_marker + (x0_value % x0_radix)) then (MakotoPkg.m_width.sf_digits x0_data (x0_start + (1 : Int)) (x0_n - (1 : Int)) x0_radix x0_marker (x0_value / x0_radix)) else False)) (fun g0 => False)
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_width.sf_le_value (x0_data : List Int) (x0_start : Int) (x0_width : Int) : Int :=
  @dite Int ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ ((((0 : Int) ≤ x0_start) ∧ ((0 : Int) ≤ x0_width)) ∧ ((x0_start + x0_width) ≤ (Makoto.Seq.len x0_data)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_width = (0 : Int) then (0 : Int) else ((Makoto.Seq.get x0_data x0_start) + ((256 : Int) * (MakotoPkg.m_width.sf_le_value x0_data (x0_start + (1 : Int)) (x0_width - (1 : Int)))))) (fun g0 => (0 : Int))
termination_by (x0_width + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_width.sf_groups (x0_value : Int) : Int :=
  if g0 : x0_value ≥ (0 : Int) then (if c1 : x0_value < (128 : Int) then (1 : Int) else ((1 : Int) + (MakotoPkg.m_width.sf_groups (x0_value / (128 : Int))))) else (0 : Int)
termination_by (x0_value + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_width.sf_var_bytes (x0_data : List Int) (x0_start : Int) (x0_value : Int) : Prop :=
  @dite Prop ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ (x0_value ≥ (0 : Int))) (Classical.propDecidable _) (fun g0 => @dite Prop (let b0_chain : Int := (0 : Int); let b1_chain : Int := x0_start; let b2_chain : Int := Makoto.Seq.len x0_data; if c2 : b0_chain ≤ b1_chain then (b1_chain < b2_chain) else False) (Classical.propDecidable _) (fun c1 => if c3 : x0_value < (128 : Int) then ((Makoto.Seq.get x0_data x0_start) = x0_value) else (if c4 : (Makoto.Seq.get x0_data x0_start) = ((128 : Int) + (x0_value % (128 : Int))) then (MakotoPkg.m_width.sf_var_bytes x0_data (x0_start + (1 : Int)) (x0_value / (128 : Int))) else False)) (fun c1 => False)) (fun g0 => False)
termination_by (x0_value + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_width.sf_prefix (x0_data : List Int) (x0_start : Int) (x0_next : Int) (x0_compact : Bool) (x0_value : Int) : Prop :=
  ((((0 : Int) ≤ x0_start) ∧ ((x0_start < x0_next) ∧ (x0_next ≤ (Makoto.Seq.len x0_data)))) ∧ (x0_value ≥ (0 : Int))) ∧ (((x0_compact = true) → ((x0_next = (x0_start + (MakotoPkg.m_width.sf_groups x0_value))) ∧ (MakotoPkg.m_width.sf_var_bytes x0_data x0_start x0_value))) ∧ ((¬(x0_compact = true)) → ((x0_next = (x0_start + (8 : Int))) ∧ ((MakotoPkg.m_width.sf_le_value x0_data x0_start (8 : Int)) = x0_value))))

def m_width.sf_low_groups (x0_data : List Int) (x0_start : Int) (x0_n : Int) : Int :=
  @dite Int ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ ((((0 : Int) ≤ x0_start) ∧ ((0 : Int) ≤ x0_n)) ∧ ((x0_start + x0_n) ≤ (Makoto.Seq.len x0_data)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_n = (0 : Int) then (0 : Int) else (((Makoto.Seq.get x0_data x0_start) % (128 : Int)) + ((128 : Int) * (MakotoPkg.m_width.sf_low_groups x0_data (x0_start + (1 : Int)) (x0_n - (1 : Int)))))) (fun g0 => (0 : Int))
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_width.sf_accepts_prefix (x0_data : List Int) (x0_start : Int) (x0_end : Int) (x0_n : Int) (x0_compact : Bool) (x0_limit : Int) (x0_include_child : Bool) : Prop :=
  (((if x0_compact = true then (MakotoPkg.m_width.sf_low_groups x0_data x0_start x0_n) else (MakotoPkg.m_width.sf_le_value x0_data x0_start x0_n)) ≤ x0_limit) ∧ ((¬(x0_include_child = true)) ∨ (((x0_start + x0_n) + (if x0_compact = true then (MakotoPkg.m_width.sf_low_groups x0_data x0_start x0_n) else (MakotoPkg.m_width.sf_le_value x0_data x0_start x0_n))) ≤ x0_end))) ∧ (MakotoPkg.m_width.sf_prefix x0_data x0_start (x0_start + x0_n) x0_compact (if x0_compact = true then (MakotoPkg.m_width.sf_low_groups x0_data x0_start x0_n) else (MakotoPkg.m_width.sf_le_value x0_data x0_start x0_n)))

def m_width.sf_has_prefix (x0_data : List Int) (x0_start : Int) (x0_end : Int) (x0_compact : Bool) (x0_limit : Int) (x0_include_child : Bool) : Prop :=
  (((0 : Int) ≤ x0_start) ∧ ((x0_start ≤ x0_end) ∧ (x0_end ≤ (Makoto.Seq.len x0_data)))) ∧ (∃ b4_n : Int, (((1 : Int) ≤ b4_n) ∧ (b4_n < (11 : Int))) ∧ (((x0_start + b4_n) ≤ x0_end) ∧ (MakotoPkg.m_width.sf_accepts_prefix x0_data x0_start x0_end b4_n x0_compact x0_limit x0_include_child)))

end MakotoPkg
'
prefix_fixed='∀ (x0_data : List Int) (x0_start : Int) (x0_end : Int) (x0_compact : Bool) (t0_0 : Bool) (cr2 : Option MakotoPkg.m_width.T_Number) (t1_0 : Option MakotoPkg.m_width.T_Number),\n  (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_data)) ∧ (((Makoto.Seq.len x0_data) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))))) →\n  (h2 : ((0 : Int) ≤ x0_start) ∧ (x0_start ≤ (18446744073709551615 : Int))) →\n  (h3 : ((0 : Int) ≤ x0_end) ∧ (x0_end ≤ (18446744073709551615 : Int))) →\n  (h4 : t0_0 = (!x0_compact)) →\n  (h5 : t0_0 = true) →\n  (h6 : ∀ w0 : MakotoPkg.m_width.T_Number, (cr2 = (some w0)) → ((((0 : Int) ≤ w0.f_value) ∧ (w0.f_value ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ w0.f_next) ∧ (w0.f_next ≤ (18446744073709551615 : Int))))) →\n  (h7 : match cr2 with | some b0_w => (((((((x0_start ≤ b0_w.f_next) ∧ (b0_w.f_next ≤ x0_end)) ∧ (x0_end ≤ (Makoto.Seq.len x0_data))) ∧ (MakotoPkg.m_width.sf_word_width (8 : Int))) ∧ (b0_w.f_next = (x0_start + (8 : Int)))) ∧ (b0_w.f_value = (MakotoPkg.m_width.sf_le_value x0_data x0_start (8 : Int)))) ∧ (b0_w.f_value < (MakotoPkg.m_width.sf_capacity (256 : Int) (8 : Int)))) | none => (((¬(MakotoPkg.m_width.sf_word_width (8 : Int))) ∨ (x0_end > (Makoto.Seq.len x0_data))) ∨ ((x0_start + (8 : Int)) > x0_end))) →\n  (h8 : t1_0 = cr2) →\n  match t1_0 with | some b0_w => (((x0_start < b0_w.f_next) ∧ ((b0_w.f_next ≤ x0_end) ∧ (x0_end ≤ (Makoto.Seq.len x0_data)))) ∧ (MakotoPkg.m_width.sf_prefix x0_data x0_start b0_w.f_next x0_compact b0_w.f_value)) | none => (¬(MakotoPkg.m_width.sf_has_prefix x0_data x0_start x0_end x0_compact (18446744073709551615 : Int) false))'
prefix_compact='∀ (x0_data : List Int) (x0_start : Int) (x0_end : Int) (x0_compact : Bool) (t0_0 : Bool) (t2_0 : Int) (t3_0 : Bool) (t4_0 : Bool) (t5_0 : Bool) (t4_1 : Bool) (t4_2 : Bool) (x0_pos : Int) (x0_shift : Int) (x0_value : Int) (x1_pos : Int) (x1_shift : Int) (x1_value : Int) (t7_0 : Bool) (t8_0 : Int) (x0_byte : Int) (t9_0 : Int) (x0_group : Int) (t10_0 : Bool) (t12_0 : Bool) (t11_0 : Bool) (t11_1 : Bool) (t11_2 : Bool) (t14_0 : Int) (t15_0 : Int) (t16_0 : Int) (x2_value : Int) (t17_0 : Int) (t18_0 : Int) (x2_pos : Int) (t19_0 : Bool) (t20_0 : Bool) (t22_0 : Bool) (t21_0 : Bool) (t21_1 : Bool) (t21_2 : Bool) (t24_0 : MakotoPkg.m_width.T_Number) (t25_0 : Option MakotoPkg.m_width.T_Number),\n  (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_data)) ∧ (((Makoto.Seq.len x0_data) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))))) →\n  (h2 : ((0 : Int) ≤ x0_start) ∧ (x0_start ≤ (18446744073709551615 : Int))) →\n  (h3 : ((0 : Int) ≤ x0_end) ∧ (x0_end ≤ (18446744073709551615 : Int))) →\n  (h4 : t0_0 = (!x0_compact)) →\n  (h5 : t0_0 = false) →\n  (h6 : t2_0 = (Makoto.Seq.len x0_data)) →\n  (h7 : ((0 : Int) ≤ t2_0) ∧ (t2_0 ≤ (18446744073709551615 : Int))) →\n  (h8 : t3_0 = (decide (x0_end > t2_0))) →\n  (h9 : (t3_0 = true) ∨ (t3_0 = false)) →\n  (h10 : (t3_0 = true) → (t4_0 = true)) →\n  (h11 : (t3_0 = false) → (t5_0 = (decide (x0_start > x0_end)))) →\n  (h12 : (t3_0 = false) → (t4_1 = t5_0)) →\n  (h13 : (t3_0 = true) → (t4_2 = t4_0)) →\n  (h14 : (t3_0 = false) → (t4_2 = t4_1)) →\n  (h15 : t4_2 = false) →\n  (h16 : x0_pos = x0_start) →\n  (h17 : ((0 : Int) ≤ x0_pos) ∧ (x0_pos ≤ (18446744073709551615 : Int))) →\n  (h18 : x0_shift = (0 : Int)) →\n  (h19 : ((0 : Int) ≤ x0_shift) ∧ (x0_shift ≤ (4294967295 : Int))) →\n  (h20 : x0_value = (0 : Int)) →\n  (h21 : ((0 : Int) ≤ x0_value) ∧ (x0_value ≤ (18446744073709551615 : Int))) →\n  (h22 : ((0 : Int) ≤ x1_pos) ∧ (x1_pos ≤ (18446744073709551615 : Int))) →\n  (h23 : ((0 : Int) ≤ x1_shift) ∧ (x1_shift ≤ (4294967295 : Int))) →\n  (h24 : ((0 : Int) ≤ x1_value) ∧ (x1_value ≤ (18446744073709551615 : Int))) →\n  (h25 : (x0_start ≤ x1_pos) ∧ (x1_pos ≤ x0_end)) →\n  (h26 : x1_shift = ((x1_pos - x0_start) * (7 : Int))) →\n  (h27 : x1_shift ≤ (63 : Int)) →\n  (h28 : MakotoPkg.m_width.sf_digits x0_data x0_start (x1_pos - x0_start) (128 : Int) (128 : Int) x1_value) →\n  (h29 : x1_value < (MakotoPkg.m_width.sf_capacity (128 : Int) (x1_pos - x0_start))) →\n  (h30 : t7_0 = (decide (x1_pos < x0_end))) →\n  (h31 : t7_0 = true) →\n  (h32 : t8_0 = x1_pos) →\n  (h33 : ((0 : Int) ≤ t8_0) ∧ (t8_0 ≤ (18446744073709551615 : Int))) →\n  (h34 : t8_0 < (Makoto.Seq.len x0_data)) →\n  (h35 : x0_byte = (Makoto.Seq.get x0_data t8_0)) →\n  (h36 : ((0 : Int) ≤ x0_byte) ∧ (x0_byte ≤ (255 : Int))) →\n  (h37 : t9_0 = (Makoto.band (8 : Nat) false x0_byte (127 : Int))) →\n  (h38 : ((0 : Int) ≤ t9_0) ∧ (t9_0 ≤ (255 : Int))) →\n  (h39 : x0_group = t9_0) →\n  (h40 : ((0 : Int) ≤ x0_group) ∧ (x0_group ≤ (18446744073709551615 : Int))) →\n  (h41 : t10_0 = (decide (x1_shift = (63 : Int)))) →\n  (h42 : (t10_0 = true) ∨ (t10_0 = false)) →\n  (h43 : (t10_0 = true) → (t12_0 = (decide (x0_byte ≠ (1 : Int))))) →\n  (h44 : (t10_0 = true) → (t11_0 = t12_0)) →\n  (h45 : (t10_0 = false) → (t11_1 = false)) →\n  (h46 : (t10_0 = true) → (t11_2 = t11_0)) →\n  (h47 : (t10_0 = false) → (t11_2 = t11_1)) →\n  (h48 : t11_2 = false) →\n  (h49 : t14_0 = x1_value) →\n  (h50 : ((0 : Int) ≤ t14_0) ∧ (t14_0 ≤ (18446744073709551615 : Int))) →\n  (h51 : t15_0 = (x0_group * (Makoto.pow2 x1_shift))) →\n  (h52 : ((0 : Int) ≤ t15_0) ∧ (t15_0 ≤ (18446744073709551615 : Int))) →\n  (h53 : t16_0 = (Makoto.bor (64 : Nat) false t14_0 t15_0)) →\n  (h54 : ((0 : Int) ≤ t16_0) ∧ (t16_0 ≤ (18446744073709551615 : Int))) →\n  (h55 : x2_value = t16_0) →\n  (h56 : ((0 : Int) ≤ x2_value) ∧ (x2_value ≤ (18446744073709551615 : Int))) →\n  (h57 : t17_0 = x1_pos) →\n  (h58 : ((0 : Int) ≤ t17_0) ∧ (t17_0 ≤ (18446744073709551615 : Int))) →\n  (h59 : t18_0 = (t17_0 + (1 : Int))) →\n  (h60 : ((0 : Int) ≤ t18_0) ∧ (t18_0 ≤ (18446744073709551615 : Int))) →\n  (h61 : x2_pos = t18_0) →\n  (h62 : ((0 : Int) ≤ x2_pos) ∧ (x2_pos ≤ (18446744073709551615 : Int))) →\n  (h63 : t19_0 = (decide (x0_byte < (128 : Int)))) →\n  (h64 : t19_0 = true) →\n  (h65 : t20_0 = (decide (x1_shift ≠ (0 : Int)))) →\n  (h66 : (t20_0 = true) ∨ (t20_0 = false)) →\n  (h67 : (t20_0 = true) → (t22_0 = (decide (x0_group = (0 : Int))))) →\n  (h68 : (t20_0 = true) → (t21_0 = t22_0)) →\n  (h69 : (t20_0 = false) → (t21_1 = false)) →\n  (h70 : (t20_0 = true) → (t21_2 = t21_0)) →\n  (h71 : (t20_0 = false) → (t21_2 = t21_1)) →\n  (h72 : t21_2 = false) →\n  (h73 : t24_0 = ({ f_value := x2_value, f_next := x2_pos } : MakotoPkg.m_width.T_Number)) →\n  (h74 : (((0 : Int) ≤ t24_0.f_value) ∧ (t24_0.f_value ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ t24_0.f_next) ∧ (t24_0.f_next ≤ (18446744073709551615 : Int)))) →\n  (h75 : t25_0 = (some t24_0)) →\n  (h76 : ∀ w0 : MakotoPkg.m_width.T_Number, (t25_0 = (some w0)) → ((((0 : Int) ≤ w0.f_value) ∧ (w0.f_value ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ w0.f_next) ∧ (w0.f_next ≤ (18446744073709551615 : Int))))) →\n  match t25_0 with | some b0_w => (((x0_start < b0_w.f_next) ∧ ((b0_w.f_next ≤ x0_end) ∧ (x0_end ≤ (Makoto.Seq.len x0_data)))) ∧ (MakotoPkg.m_width.sf_prefix x0_data x0_start b0_w.f_next x0_compact b0_w.f_value)) | none => (¬(MakotoPkg.m_width.sf_has_prefix x0_data x0_start x0_end x0_compact (18446744073709551615 : Int) false))'

definitions=$prefix_defs
defs=$(printf '%s' "$definitions" | tagged definitions)
prefix_rows='[[1],[1]]'
prefix_split='["recursive","recursive"]'
prefix_known='["recursive"]'
component_slot "$prefix_fixed" "$prefix_split" "$prefix_rows" 3 cases
mode="archive-replay-v70"
test_archive prior-fixed-prefix 1
mode="archive-replay-v71"
test_archive fixed-prefix 0
component_slot "$prefix_compact" "$prefix_known" "$prefix_rows" 3 cases
test_archive compact-prefix 0
component_slot "$prefix_fixed" "$prefix_known" "$prefix_rows" 3 cases
test_archive missing-prefix-branch 1
component_slot "$prefix_compact" "$prefix_split" "$prefix_rows" 3 cases
test_archive extra-prefix-branch 1
component_slot "$prefix_fixed" "$prefix_split" "$prefix_rows" 3 components
test_archive wrong-prefix-translation 1
component_slot "$prefix_fixed" '["recursive","bounds"]' "$prefix_rows" 3 cases
test_archive prefix-altered-arm 1
for invalid in '[[1],[0]]' '[[1,1],[1]]' '[[1]]' '[[1],[1],[1]]'; do
    component_slot "$prefix_compact" "$prefix_known" "$invalid" 3 cases
    test_archive compact-prefix-weights 1
done
prefix_change() {
    modified=$(printf '%s' "$1" | sed "$3")
    [ "$modified" != "$1" ]
    component_slot "$modified" "$2" "$prefix_rows" 3 cases
    test_archive altered-prefix-contract 1
}
prefix_change "$prefix_fixed" "$prefix_split" 's/t0_0 = true/t0_0 = false/'
prefix_change "$prefix_fixed" "$prefix_split" 's/t1_0 = cr2/t1_0 = (none : Option MakotoPkg.m_width.T_Number)/'
prefix_change "$prefix_fixed" "$prefix_split" 's/x0_start + (8 : Int)/x0_start + (7 : Int)/'
prefix_change "$prefix_fixed" "$prefix_split" 's/x0_start < b0_w.f_next/x0_start > b0_w.f_next/'
prefix_change "$prefix_compact" "$prefix_known" 's/t0_0 = false/t0_0 = true/'
prefix_change "$prefix_compact" "$prefix_known" 's/t25_0 = (some t24_0)/t25_0 = (none : Option MakotoPkg.m_width.T_Number)/'
prefix_change "$prefix_compact" "$prefix_known" 's/(127 : Int)/(126 : Int)/'
prefix_change "$prefix_compact" "$prefix_known" 's/x0_byte < (128 : Int)/x0_byte < (129 : Int)/'
prefix_change "$prefix_compact" "$prefix_known" 's/x0_start < b0_w.f_next/x0_start > b0_w.f_next/'
for edit in 's/(128 : Int)/(129 : Int)/g' 's/f_next : Int/f_next : Bool/' 's/(8 : Int)/(7 : Int)/g'; do
    definitions=$(printf '%s' "$prefix_defs" | sed "$edit")
    definitions="$definitions
"
    [ "$definitions" != "$prefix_defs" ]
    defs=$(printf '%s' "$definitions" | tagged definitions)
    component_slot "$prefix_fixed" "$prefix_split" "$prefix_rows" 3 cases
    test_archive changed-prefix-definition 1
done
echo 'Prefix reader option specialization and recursive weight controls passed.'

# Two option constructors, each crossed with the actual three layouts
# and both Boolean assignments. Read each row in the emitted order.
joined_defs='namespace MakotoPkg

inductive m_tagged.T_Layout where
  | v_Fixed | v_Compact | v_Dense
deriving DecidableEq
instance : Inhabited MakotoPkg.m_tagged.T_Layout := ⟨MakotoPkg.m_tagged.T_Layout.v_Fixed⟩

structure m_tagged.T_Window where
  f_start : Int
  f_end : Int
deriving DecidableEq
instance : Inhabited MakotoPkg.m_tagged.T_Window :=
  ⟨({ f_start := (0 : Int), f_end := (0 : Int) } : MakotoPkg.m_tagged.T_Window)⟩

structure m_tagged.T_Result where
  f_tag : Int
  f_start : Int
  f_end : Int
deriving DecidableEq
instance : Inhabited MakotoPkg.m_tagged.T_Result :=
  ⟨({ f_tag := (0 : Int), f_start := (0 : Int), f_end := (0 : Int) } : MakotoPkg.m_tagged.T_Result)⟩

def m_tagged.sf_le_value (x0_data : List Int) (x0_start : Int) (x0_width : Int) : Int :=
  @dite Int ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ ((((0 : Int) ≤ x0_start) ∧ ((0 : Int) ≤ x0_width)) ∧ ((x0_start + x0_width) ≤ (Makoto.Seq.len x0_data)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_width = (0 : Int) then (0 : Int) else ((Makoto.Seq.get x0_data x0_start) + ((256 : Int) * (MakotoPkg.m_tagged.sf_le_value x0_data (x0_start + (1 : Int)) (x0_width - (1 : Int)))))) (fun g0 => (0 : Int))
termination_by (x0_width + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_tagged.sf_groups (x0_value : Int) : Int :=
  if g0 : x0_value ≥ (0 : Int) then (if c1 : x0_value < (128 : Int) then (1 : Int) else ((1 : Int) + (MakotoPkg.m_tagged.sf_groups (x0_value / (128 : Int))))) else (0 : Int)
termination_by (x0_value + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_tagged.sf_var_bytes (x0_data : List Int) (x0_start : Int) (x0_value : Int) : Prop :=
  @dite Prop ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ (x0_value ≥ (0 : Int))) (Classical.propDecidable _) (fun g0 => @dite Prop (let b0_chain : Int := (0 : Int); let b1_chain : Int := x0_start; let b2_chain : Int := Makoto.Seq.len x0_data; if c2 : b0_chain ≤ b1_chain then (b1_chain < b2_chain) else False) (Classical.propDecidable _) (fun c1 => if c3 : x0_value < (128 : Int) then ((Makoto.Seq.get x0_data x0_start) = x0_value) else (if c4 : (Makoto.Seq.get x0_data x0_start) = ((128 : Int) + (x0_value % (128 : Int))) then (MakotoPkg.m_tagged.sf_var_bytes x0_data (x0_start + (1 : Int)) (x0_value / (128 : Int))) else False)) (fun c1 => False)) (fun g0 => False)
termination_by (x0_value + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_tagged.sf_prefix (x0_data : List Int) (x0_start : Int) (x0_next : Int) (x0_compact : Bool) (x0_value : Int) : Prop :=
  ((((0 : Int) ≤ x0_start) ∧ ((x0_start < x0_next) ∧ (x0_next ≤ (Makoto.Seq.len x0_data)))) ∧ (x0_value ≥ (0 : Int))) ∧ (((x0_compact = true) → ((x0_next = (x0_start + (MakotoPkg.m_tagged.sf_groups x0_value))) ∧ (MakotoPkg.m_tagged.sf_var_bytes x0_data x0_start x0_value))) ∧ ((¬(x0_compact = true)) → ((x0_next = (x0_start + (8 : Int))) ∧ ((MakotoPkg.m_tagged.sf_le_value x0_data x0_start (8 : Int)) = x0_value))))

def m_tagged.sf_low_groups (x0_data : List Int) (x0_start : Int) (x0_n : Int) : Int :=
  @dite Int ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ ((((0 : Int) ≤ x0_start) ∧ ((0 : Int) ≤ x0_n)) ∧ ((x0_start + x0_n) ≤ (Makoto.Seq.len x0_data)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_n = (0 : Int) then (0 : Int) else (((Makoto.Seq.get x0_data x0_start) % (128 : Int)) + ((128 : Int) * (MakotoPkg.m_tagged.sf_low_groups x0_data (x0_start + (1 : Int)) (x0_n - (1 : Int)))))) (fun g0 => (0 : Int))
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_tagged.sf_accepts_prefix (x0_data : List Int) (x0_start : Int) (x0_end : Int) (x0_n : Int) (x0_compact : Bool) (x0_limit : Int) (x0_include_child : Bool) : Prop :=
  (((if x0_compact = true then (MakotoPkg.m_tagged.sf_low_groups x0_data x0_start x0_n) else (MakotoPkg.m_tagged.sf_le_value x0_data x0_start x0_n)) ≤ x0_limit) ∧ ((¬(x0_include_child = true)) ∨ (((x0_start + x0_n) + (if x0_compact = true then (MakotoPkg.m_tagged.sf_low_groups x0_data x0_start x0_n) else (MakotoPkg.m_tagged.sf_le_value x0_data x0_start x0_n))) ≤ x0_end))) ∧ (MakotoPkg.m_tagged.sf_prefix x0_data x0_start (x0_start + x0_n) x0_compact (if x0_compact = true then (MakotoPkg.m_tagged.sf_low_groups x0_data x0_start x0_n) else (MakotoPkg.m_tagged.sf_le_value x0_data x0_start x0_n)))

def m_tagged.sf_has_prefix (x0_data : List Int) (x0_start : Int) (x0_end : Int) (x0_compact : Bool) (x0_limit : Int) (x0_include_child : Bool) : Prop :=
  (((0 : Int) ≤ x0_start) ∧ ((x0_start ≤ x0_end) ∧ (x0_end ≤ (Makoto.Seq.len x0_data)))) ∧ (∃ b4_n : Int, (((1 : Int) ≤ b4_n) ∧ (b4_n < (11 : Int))) ∧ (((x0_start + b4_n) ≤ x0_end) ∧ (MakotoPkg.m_tagged.sf_accepts_prefix x0_data x0_start x0_end b4_n x0_compact x0_limit x0_include_child)))

end MakotoPkg
'
joined_tag='∀ (x0_data : List Int) (x0_start : Int) (x0_end : Int) (x0_layout : MakotoPkg.m_tagged.T_Layout) (x0_optional_tag : Bool) (t0_0 : Int) (t1_0 : Bool) (t2_0 : Bool) (t3_0 : Bool) (t2_1 : Bool) (t2_2 : Bool) (t4_0 : Bool) (t5_0 : Int) (t6_0 : Int) (t7_0 : Bool) (t4_1 : Bool) (t4_2 : Bool) (t9_0 : Int) (x0_tag : Int) (t11_0 : Bool) (t10_0 : Bool) (t10_1 : Bool) (t10_2 : Bool) (t16_0 : Int) (cr28 : Option MakotoPkg.m_tagged.T_Window) (t17_0 : Option MakotoPkg.m_tagged.T_Window) (x0_span : MakotoPkg.m_tagged.T_Window) (t19_0 : Int) (t20_0 : Int) (t21_0 : MakotoPkg.m_tagged.T_Result) (t18_0 : Option MakotoPkg.m_tagged.T_Result) (t18_1 : Option MakotoPkg.m_tagged.T_Result) (t18_2 : Option MakotoPkg.m_tagged.T_Result),\n  (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_data)) ∧ (((Makoto.Seq.len x0_data) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))))) →\n  (h2 : ((0 : Int) ≤ x0_start) ∧ (x0_start ≤ (18446744073709551615 : Int))) →\n  (h3 : ((0 : Int) ≤ x0_end) ∧ (x0_end ≤ (18446744073709551615 : Int))) →\n  (h4 : t0_0 = (Makoto.Seq.len x0_data)) →\n  (h5 : ((0 : Int) ≤ t0_0) ∧ (t0_0 ≤ (18446744073709551615 : Int))) →\n  (h6 : t1_0 = (decide (x0_end > t0_0))) →\n  (h7 : (t1_0 = true) ∨ (t1_0 = false)) →\n  (h8 : (t1_0 = true) → (t2_0 = true)) →\n  (h9 : (t1_0 = false) → (t3_0 = (decide (x0_start ≥ x0_end)))) →\n  (h10 : (t1_0 = false) → (t2_1 = t3_0)) →\n  (h11 : (t1_0 = true) → (t2_2 = t2_0)) →\n  (h12 : (t1_0 = false) → (t2_2 = t2_1)) →\n  (h13 : (t2_2 = true) ∨ (t2_2 = false)) →\n  (h14 : (t2_2 = true) → (t4_0 = true)) →\n  (h15 : (t2_2 = false) → (t5_0 = x0_start)) →\n  (h16 : (t2_2 = false) → (((0 : Int) ≤ t5_0) ∧ (t5_0 ≤ (18446744073709551615 : Int)))) →\n  (h17 : (t2_2 = false) → (t5_0 < (Makoto.Seq.len x0_data))) →\n  (h18 : (t2_2 = false) → (t6_0 = (Makoto.Seq.get x0_data t5_0))) →\n  (h19 : (t2_2 = false) → (((0 : Int) ≤ t6_0) ∧ (t6_0 ≤ (255 : Int)))) →\n  (h20 : (t2_2 = false) → (t7_0 = (decide (t6_0 > (1 : Int))))) →\n  (h21 : (t2_2 = false) → (t4_1 = t7_0)) →\n  (h22 : (t2_2 = true) → (t4_2 = t4_0)) →\n  (h23 : (t2_2 = false) → (t4_2 = t4_1)) →\n  (h24 : t4_2 = false) →\n  (h25 : t9_0 = x0_start) →\n  (h26 : ((0 : Int) ≤ t9_0) ∧ (t9_0 ≤ (18446744073709551615 : Int))) →\n  (h27 : t9_0 < (Makoto.Seq.len x0_data)) →\n  (h28 : x0_tag = (Makoto.Seq.get x0_data t9_0)) →\n  (h29 : ((0 : Int) ≤ x0_tag) ∧ (x0_tag ≤ (255 : Int))) →\n  (h30 : (x0_optional_tag = true) ∨ (x0_optional_tag = false)) →\n  (h31 : (x0_optional_tag = true) → (t11_0 = (decide (x0_tag = (0 : Int))))) →\n  (h32 : (x0_optional_tag = true) → (t10_0 = t11_0)) →\n  (h33 : (x0_optional_tag = false) → (t10_1 = false)) →\n  (h34 : (x0_optional_tag = true) → (t10_2 = t10_0)) →\n  (h35 : (x0_optional_tag = false) → (t10_2 = t10_1)) →\n  (h36 : t10_2 = false) →\n  (h37 : t16_0 = (x0_start + (1 : Int))) →\n  (h38 : ((0 : Int) ≤ t16_0) ∧ (t16_0 ≤ (18446744073709551615 : Int))) →\n  (h39 : ∀ w0 : MakotoPkg.m_tagged.T_Window, (cr28 = (some w0)) → ((((0 : Int) ≤ w0.f_start) ∧ (w0.f_start ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ w0.f_end) ∧ (w0.f_end ≤ (18446744073709551615 : Int))))) →\n  (h40 : match cr28 with | some b0_s => ((((t16_0 < b0_s.f_start) ∧ ((b0_s.f_start ≤ b0_s.f_end) ∧ (b0_s.f_end ≤ x0_end))) ∧ (x0_end ≤ (Makoto.Seq.len x0_data))) ∧ (MakotoPkg.m_tagged.sf_prefix x0_data t16_0 b0_s.f_start (Makoto.toBool (x0_layout ≠ MakotoPkg.m_tagged.T_Layout.v_Fixed)) (b0_s.f_end - b0_s.f_start))) | none => (¬(MakotoPkg.m_tagged.sf_has_prefix x0_data t16_0 x0_end (Makoto.toBool (x0_layout ≠ MakotoPkg.m_tagged.T_Layout.v_Fixed)) (18446744073709551615 : Int) true))) →\n  (h41 : t17_0 = cr28) →\n  (h42 : ((Option.isSome t17_0) = true) ∨ ((Option.isSome t17_0) = false)) →\n  (h43 : ((Option.isSome t17_0) = true) → (t17_0 = (some x0_span))) →\n  (h44 : ((Option.isSome t17_0) = true) → ((((0 : Int) ≤ x0_span.f_start) ∧ (x0_span.f_start ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ x0_span.f_end) ∧ (x0_span.f_end ≤ (18446744073709551615 : Int))))) →\n  (h45 : ((Option.isSome t17_0) = true) → (t19_0 = x0_span.f_start)) →\n  (h46 : ((Option.isSome t17_0) = true) → (((0 : Int) ≤ t19_0) ∧ (t19_0 ≤ (18446744073709551615 : Int)))) →\n  (h47 : ((Option.isSome t17_0) = true) → (t20_0 = x0_span.f_end)) →\n  (h48 : ((Option.isSome t17_0) = true) → (((0 : Int) ≤ t20_0) ∧ (t20_0 ≤ (18446744073709551615 : Int)))) →\n  (h49 : ((Option.isSome t17_0) = true) → (t21_0 = ({ f_tag := x0_tag, f_start := t19_0, f_end := t20_0 } : MakotoPkg.m_tagged.T_Result))) →\n  (h50 : ((Option.isSome t17_0) = true) → ((((0 : Int) ≤ t21_0.f_tag) ∧ (t21_0.f_tag ≤ (255 : Int))) ∧ ((((0 : Int) ≤ t21_0.f_start) ∧ (t21_0.f_start ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ t21_0.f_end) ∧ (t21_0.f_end ≤ (18446744073709551615 : Int)))))) →\n  (h51 : ((Option.isSome t17_0) = true) → (t18_0 = (some t21_0))) →\n  (h52 : ((Option.isSome t17_0) = true) → (∀ w0 : MakotoPkg.m_tagged.T_Result, (t18_0 = (some w0)) → ((((0 : Int) ≤ w0.f_tag) ∧ (w0.f_tag ≤ (255 : Int))) ∧ ((((0 : Int) ≤ w0.f_start) ∧ (w0.f_start ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ w0.f_end) ∧ (w0.f_end ≤ (18446744073709551615 : Int))))))) →\n  (h53 : ((Option.isSome t17_0) = false) → (t18_1 = (none : Option MakotoPkg.m_tagged.T_Result))) →\n  (h54 : ((Option.isSome t17_0) = false) → (∀ w0 : MakotoPkg.m_tagged.T_Result, (t18_1 = (some w0)) → ((((0 : Int) ≤ w0.f_tag) ∧ (w0.f_tag ≤ (255 : Int))) ∧ ((((0 : Int) ≤ w0.f_start) ∧ (w0.f_start ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ w0.f_end) ∧ (w0.f_end ≤ (18446744073709551615 : Int))))))) →\n  (h55 : ((Option.isSome t17_0) = true) → (t18_2 = t18_0)) →\n  (h56 : ((Option.isSome t17_0) = false) → (t18_2 = t18_1)) →\n  match t18_2 with | some b0_s => (((((x0_start < b0_s.f_start) ∧ ((b0_s.f_start ≤ b0_s.f_end) ∧ ((b0_s.f_end ≤ x0_end) ∧ (x0_end ≤ (Makoto.Seq.len x0_data))))) ∧ (b0_s.f_tag ≤ (1 : Int))) ∧ (b0_s.f_tag = (Makoto.Seq.get x0_data x0_start))) ∧ ((((x0_optional_tag = true) ∧ (b0_s.f_tag = (0 : Int))) → ((b0_s.f_start = (x0_start + (1 : Int))) ∧ (b0_s.f_end = b0_s.f_start))) ∧ ((¬((x0_optional_tag = true) ∧ (b0_s.f_tag = (0 : Int)))) → (MakotoPkg.m_tagged.sf_prefix x0_data (x0_start + (1 : Int)) b0_s.f_start (Makoto.toBool (x0_layout ≠ MakotoPkg.m_tagged.T_Layout.v_Fixed)) (b0_s.f_end - b0_s.f_start))))) | none => ((((x0_end > (Makoto.Seq.len x0_data)) ∨ (x0_start ≥ x0_end)) ∨ ((Makoto.Seq.get x0_data x0_start) > (1 : Int))) ∨ (((¬(x0_optional_tag = true)) ∨ ((Makoto.Seq.get x0_data x0_start) ≠ (0 : Int))) ∧ (¬(MakotoPkg.m_tagged.sf_has_prefix x0_data (x0_start + (1 : Int)) x0_end (Makoto.toBool (x0_layout ≠ MakotoPkg.m_tagged.T_Layout.v_Fixed)) (18446744073709551615 : Int) true))))'

definitions=$joined_defs
defs=$(printf '%s' "$definitions" | tagged definitions)
joined_rows() {
    awk -v n="$1" -v bad="$2" 'BEGIN {
        printf "["
        for (i = 1; i <= n; i++) {
            if (i > 1) printf ","
            printf "[%d]", (i != bad)
        }
        printf "]"
    }'
}
tag_rows=$(joined_rows 36 0)
mode="archive-replay-v71"
relation "$joined_tag" frame_return "$tag_rows"
test_archive prior-tag-join 1
mode="archive-replay-v72"
test_archive joined-tag 0
relation "$joined_tag" frames "$tag_rows"
test_archive wrong-tag-join-selector 1
for n in 1 6 12 18 24 30 35 36; do
    relation "$joined_tag" frame_return "$(joined_rows 36 "$n")"
    test_archive changed-tag-join-weight 1
done
for n in 6 12 18 35 37; do
    relation "$joined_tag" frame_return "$(joined_rows "$n" 0)"
    test_archive wrong-tag-join-count 1
done
for edit in 's/t3_0 = (decide (x0_start ≥ x0_end))/t3_0 = false/' 's/t10_1 = false/t10_1 = true/' 's/t17_0 = cr28/t17_0 = t17_0/' 's/t18_2 = t18_0/t18_2 = t18_1/' \
    's/t18_2 = t18_1/t18_2 = t18_0/' 's/t20_0 = x0_span.f_end/t20_0 = x0_span.f_start/' \
    's/f_tag := x0_tag/f_tag := t6_0/' 's/x0_start < b0_s.f_start/x0_start > b0_s.f_start/' \
    's/(x0_optional_tag = true) ∧/(x0_optional_tag = false) ∧/' 's/x0_tag = (Makoto.Seq.get x0_data t9_0)/x0_tag = (1 : Int)/' \
    's/t18_0 = (some t21_0)/t18_0 = (none : Option MakotoPkg.m_tagged.T_Result)/'; do
    changed=$(printf '%s' "$joined_tag" | sed "$edit")
    [ "$changed" != "$joined_tag" ]
    relation "$changed" frame_return "$tag_rows"
    test_archive wrong-joined-equation 1
done
for edit in 's/ | v_Dense//' 's/v_Compact | v_Dense/v_Dense | v_Compact/' 's/f_tag : Int/f_tag : Bool/'; do
    definitions=$(printf '%s' "$joined_defs" | sed "$edit")
    definitions="$definitions
"
    [ "$definitions" != "$joined_defs" ]
    defs=$(printf '%s' "$definitions" | tagged definitions)
    relation "$joined_tag" frame_return "$tag_rows"
    test_archive wrong-joined-datatype 1
done
echo 'Joined tagged return and constructor combination controls passed.'

# Recover the constructor, number of reads and ordered obligations
# without referring to the original binder or module names.
read_defs='namespace MakotoPkg

inductive m_prefix.T_Layout where
  | v_Fixed | v_Compact | v_Dense
deriving DecidableEq
instance : Inhabited MakotoPkg.m_prefix.T_Layout := ⟨MakotoPkg.m_prefix.T_Layout.v_Fixed⟩

structure m_reads.T_State where
  f_layout : MakotoPkg.m_prefix.T_Layout
  f_pos : Int
  f_end : Int
  f_left : Int
  f_map : Bool
deriving DecidableEq
instance : Inhabited MakotoPkg.m_reads.T_State :=
  ⟨({ f_layout := MakotoPkg.m_prefix.T_Layout.v_Fixed, f_pos := (0 : Int), f_end := (0 : Int), f_left := (0 : Int), f_map := false } : MakotoPkg.m_reads.T_State)⟩

structure m_prefix.T_Span where
  f_start : Int
  f_end : Int
deriving DecidableEq
instance : Inhabited MakotoPkg.m_prefix.T_Span :=
  ⟨({ f_start := (0 : Int), f_end := (0 : Int) } : MakotoPkg.m_prefix.T_Span)⟩

structure m_reads.T_Pair where
  f_key : MakotoPkg.m_prefix.T_Span
  f_value : MakotoPkg.m_prefix.T_Span
deriving DecidableEq
instance : Inhabited MakotoPkg.m_reads.T_Pair :=
  ⟨({ f_key := ({ f_start := (0 : Int), f_end := (0 : Int) } : MakotoPkg.m_prefix.T_Span), f_value := ({ f_start := (0 : Int), f_end := (0 : Int) } : MakotoPkg.m_prefix.T_Span) } : MakotoPkg.m_reads.T_Pair)⟩

def m_reads.sf_final_position (x0_current : MakotoPkg.m_reads.T_State) (x0_next : Int) : Prop :=
  ((0 : Int) ≤ x0_next) ∧ (((x0_current.f_left = (1 : Int)) → (x0_next = x0_current.f_end)) ∧ ((¬(x0_current.f_left = (1 : Int))) → (x0_next < x0_current.f_end)))

def m_reads.sf_advanced (x0_before : MakotoPkg.m_reads.T_State) (x0_after : MakotoPkg.m_reads.T_State) (x0_next : Int) : Prop :=
  (((((x0_after.f_pos = x0_next) ∧ ((x0_after.f_left + (1 : Int)) = x0_before.f_left)) ∧ (x0_after.f_layout = x0_before.f_layout)) ∧ ((x0_after.f_map = true) ↔ (x0_before.f_map = true))) ∧ (x0_after.f_end = x0_before.f_end)) ∧ (MakotoPkg.m_reads.sf_final_position x0_before x0_next)

def m_prefix.sf_le_value (x0_data : List Int) (x0_at : Int) (x0_width : Int) : Int :=
  @dite Int ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ ((((0 : Int) ≤ x0_at) ∧ ((0 : Int) ≤ x0_width)) ∧ ((x0_at + x0_width) ≤ (Makoto.Seq.len x0_data)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_width = (0 : Int) then (0 : Int) else ((Makoto.Seq.get x0_data x0_at) + ((256 : Int) * (MakotoPkg.m_prefix.sf_le_value x0_data (x0_at + (1 : Int)) (x0_width - (1 : Int)))))) (fun g0 => (0 : Int))
termination_by (x0_width + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_prefix.sf_groups (x0_value : Int) : Int :=
  if g0 : x0_value ≥ (0 : Int) then (if c1 : x0_value < (128 : Int) then (1 : Int) else ((1 : Int) + (MakotoPkg.m_prefix.sf_groups (x0_value / (128 : Int))))) else (0 : Int)
termination_by (x0_value + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_prefix.sf_var_bytes (x0_data : List Int) (x0_at : Int) (x0_value : Int) : Prop :=
  @dite Prop ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ (x0_value ≥ (0 : Int))) (Classical.propDecidable _) (fun g0 => @dite Prop (let b0_chain : Int := (0 : Int); let b1_chain : Int := x0_at; let b2_chain : Int := Makoto.Seq.len x0_data; if c2 : b0_chain ≤ b1_chain then (b1_chain < b2_chain) else False) (Classical.propDecidable _) (fun c1 => if c3 : x0_value < (128 : Int) then ((Makoto.Seq.get x0_data x0_at) = x0_value) else (if c4 : (Makoto.Seq.get x0_data x0_at) = ((128 : Int) + (x0_value % (128 : Int))) then (MakotoPkg.m_prefix.sf_var_bytes x0_data (x0_at + (1 : Int)) (x0_value / (128 : Int))) else False)) (fun c1 => False)) (fun g0 => False)
termination_by (x0_value + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_prefix.sf_prefix (x0_data : List Int) (x0_at : Int) (x0_next : Int) (x0_compact : Bool) (x0_value : Int) : Prop :=
  ((((0 : Int) ≤ x0_at) ∧ ((x0_at < x0_next) ∧ (x0_next ≤ (Makoto.Seq.len x0_data)))) ∧ (x0_value ≥ (0 : Int))) ∧ (((x0_compact = true) → ((x0_next = (x0_at + (MakotoPkg.m_prefix.sf_groups x0_value))) ∧ (MakotoPkg.m_prefix.sf_var_bytes x0_data x0_at x0_value))) ∧ ((¬(x0_compact = true)) → ((x0_next = (x0_at + (8 : Int))) ∧ ((MakotoPkg.m_prefix.sf_le_value x0_data x0_at (8 : Int)) = x0_value))))

def m_reads.sf_child (x0_data : List Int) (x0_current : MakotoPkg.m_reads.T_State) (x0_at : Int) (x0_span : MakotoPkg.m_prefix.T_Span) : Prop :=
  ((x0_at < x0_span.f_start) ∧ ((x0_span.f_start ≤ x0_span.f_end) ∧ ((x0_span.f_end ≤ x0_current.f_end) ∧ (x0_current.f_end ≤ (Makoto.Seq.len x0_data))))) ∧ (MakotoPkg.m_prefix.sf_prefix x0_data x0_at x0_span.f_start (Makoto.toBool (x0_current.f_layout ≠ MakotoPkg.m_prefix.T_Layout.v_Fixed)) (x0_span.f_end - x0_span.f_start))

def m_prefix.sf_low_groups (x0_data : List Int) (x0_at : Int) (x0_n : Int) : Int :=
  @dite Int ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ ((((0 : Int) ≤ x0_at) ∧ ((0 : Int) ≤ x0_n)) ∧ ((x0_at + x0_n) ≤ (Makoto.Seq.len x0_data)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_n = (0 : Int) then (0 : Int) else (((Makoto.Seq.get x0_data x0_at) % (128 : Int)) + ((128 : Int) * (MakotoPkg.m_prefix.sf_low_groups x0_data (x0_at + (1 : Int)) (x0_n - (1 : Int)))))) (fun g0 => (0 : Int))
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_prefix.sf_accepts_prefix (x0_data : List Int) (x0_at : Int) (x0_end : Int) (x0_n : Int) (x0_compact : Bool) (x0_limit : Int) (x0_include_child : Bool) : Prop :=
  (((if x0_compact = true then (MakotoPkg.m_prefix.sf_low_groups x0_data x0_at x0_n) else (MakotoPkg.m_prefix.sf_le_value x0_data x0_at x0_n)) ≤ x0_limit) ∧ ((¬(x0_include_child = true)) ∨ (((x0_at + x0_n) + (if x0_compact = true then (MakotoPkg.m_prefix.sf_low_groups x0_data x0_at x0_n) else (MakotoPkg.m_prefix.sf_le_value x0_data x0_at x0_n))) ≤ x0_end))) ∧ (MakotoPkg.m_prefix.sf_prefix x0_data x0_at (x0_at + x0_n) x0_compact (if x0_compact = true then (MakotoPkg.m_prefix.sf_low_groups x0_data x0_at x0_n) else (MakotoPkg.m_prefix.sf_le_value x0_data x0_at x0_n)))

def m_prefix.sf_has_prefix (x0_data : List Int) (x0_at : Int) (x0_end : Int) (x0_compact : Bool) (x0_limit : Int) (x0_include_child : Bool) : Prop :=
  (((0 : Int) ≤ x0_at) ∧ ((x0_at ≤ x0_end) ∧ (x0_end ≤ (Makoto.Seq.len x0_data)))) ∧ (∃ b4_n : Int, (((1 : Int) ≤ b4_n) ∧ (b4_n < (11 : Int))) ∧ (((x0_at + b4_n) ≤ x0_end) ∧ (MakotoPkg.m_prefix.sf_accepts_prefix x0_data x0_at x0_end b4_n x0_compact x0_limit x0_include_child)))

def m_prefix.sf_candidate (x0_data : List Int) (x0_at : Int) (x0_end : Int) (x0_n : Int) (x0_compact : Bool) (x0_child : Bool) : Int :=
  @ite Int (((((0 : Int) ≤ x0_at) ∧ (((1 : Int) ≤ x0_n) ∧ (x0_n ≤ (10 : Int)))) ∧ (((x0_at + x0_n) ≤ x0_end) ∧ (x0_end ≤ (Makoto.Seq.len x0_data)))) ∧ (MakotoPkg.m_prefix.sf_accepts_prefix x0_data x0_at x0_end x0_n x0_compact (18446744073709551615 : Int) x0_child)) (Classical.propDecidable _) (if x0_compact = true then (MakotoPkg.m_prefix.sf_low_groups x0_data x0_at x0_n) else (MakotoPkg.m_prefix.sf_le_value x0_data x0_at x0_n)) (-1 : Int)

def m_reads.sf_child_end (x0_data : List Int) (x0_current : MakotoPkg.m_reads.T_State) (x0_at : Int) (x0_n : Int) : Int :=
  if (MakotoPkg.m_prefix.sf_candidate x0_data x0_at x0_current.f_end x0_n (Makoto.toBool (x0_current.f_layout ≠ MakotoPkg.m_prefix.T_Layout.v_Fixed)) true) < (0 : Int) then (-1 : Int) else ((x0_at + x0_n) + (MakotoPkg.m_prefix.sf_candidate x0_data x0_at x0_current.f_end x0_n (Makoto.toBool (x0_current.f_layout ≠ MakotoPkg.m_prefix.T_Layout.v_Fixed)) true))

end MakotoPkg
'
read_item='∀ (x0_data : List Int) (x0_current : MakotoPkg.m_reads.T_State) (t0_0 : Bool) (t1_0 : Bool) (t2_0 : Int) (t3_0 : Bool) (t1_1 : Bool) (t1_2 : Bool) (t5_0 : Int) (t6_0 : Int) (t7_0 : MakotoPkg.m_prefix.T_Layout) (cr12 : Option MakotoPkg.m_prefix.T_Span) (t8_0 : Option MakotoPkg.m_prefix.T_Span) (x0_field : MakotoPkg.m_prefix.T_Span) (t10_0 : Int) (cr15 : Bool) (t11_0 : Bool) (t12_0 : Bool) (t14_0 : Int) (x1_it : MakotoPkg.m_reads.T_State) (t15_0 : Int) (t16_0 : Int) (x2_it : MakotoPkg.m_reads.T_State) (t9_0 : Option MakotoPkg.m_prefix.T_Span) (t9_1 : Option MakotoPkg.m_prefix.T_Span) (x3_it : MakotoPkg.m_reads.T_State) (t9_2 : Option MakotoPkg.m_prefix.T_Span),\n  (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_data)) ∧ (((Makoto.Seq.len x0_data) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))))) →\n  (h2 : (((0 : Int) ≤ x0_current.f_pos) ∧ (x0_current.f_pos ≤ (18446744073709551615 : Int))) ∧ ((((0 : Int) ≤ x0_current.f_end) ∧ (x0_current.f_end ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ x0_current.f_left) ∧ (x0_current.f_left ≤ (18446744073709551615 : Int))))) →\n  (h3 : t0_0 = x0_current.f_map) →\n  (h4 : (t0_0 = true) ∨ (t0_0 = false)) →\n  (h5 : (t0_0 = true) → (t1_0 = true)) →\n  (h6 : (t0_0 = false) → (t2_0 = x0_current.f_left)) →\n  (h7 : (t0_0 = false) → (((0 : Int) ≤ t2_0) ∧ (t2_0 ≤ (18446744073709551615 : Int)))) →\n  (h8 : (t0_0 = false) → (t3_0 = (decide (t2_0 = (0 : Int))))) →\n  (h9 : (t0_0 = false) → (t1_1 = t3_0)) →\n  (h10 : (t0_0 = true) → (t1_2 = t1_0)) →\n  (h11 : (t0_0 = false) → (t1_2 = t1_1)) →\n  (h12 : t1_2 = false) →\n  (h13 : t5_0 = x0_current.f_pos) →\n  (h14 : ((0 : Int) ≤ t5_0) ∧ (t5_0 ≤ (18446744073709551615 : Int))) →\n  (h15 : t6_0 = x0_current.f_end) →\n  (h16 : ((0 : Int) ≤ t6_0) ∧ (t6_0 ≤ (18446744073709551615 : Int))) →\n  (h17 : t7_0 = x0_current.f_layout) →\n  (h18 : ∀ w0 : MakotoPkg.m_prefix.T_Span, (cr12 = (some w0)) → ((((0 : Int) ≤ w0.f_start) ∧ (w0.f_start ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ w0.f_end) ∧ (w0.f_end ≤ (18446744073709551615 : Int))))) →\n  (h19 : match cr12 with | some b0_s => ((((t5_0 < b0_s.f_start) ∧ ((b0_s.f_start ≤ b0_s.f_end) ∧ (b0_s.f_end ≤ t6_0))) ∧ (t6_0 ≤ (Makoto.Seq.len x0_data))) ∧ (MakotoPkg.m_prefix.sf_prefix x0_data t5_0 b0_s.f_start (Makoto.toBool (t7_0 ≠ MakotoPkg.m_prefix.T_Layout.v_Fixed)) (b0_s.f_end - b0_s.f_start))) | none => (¬(MakotoPkg.m_prefix.sf_has_prefix x0_data t5_0 t6_0 (Makoto.toBool (t7_0 ≠ MakotoPkg.m_prefix.T_Layout.v_Fixed)) (18446744073709551615 : Int) true))) →\n  (h20 : t8_0 = cr12) →\n  (h21 : ((Option.isSome t8_0) = true) ∨ ((Option.isSome t8_0) = false)) →\n  (h22 : ((Option.isSome t8_0) = true) → (t8_0 = (some x0_field))) →\n  (h23 : ((Option.isSome t8_0) = true) → ((((0 : Int) ≤ x0_field.f_start) ∧ (x0_field.f_start ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ x0_field.f_end) ∧ (x0_field.f_end ≤ (18446744073709551615 : Int))))) →\n  (h24 : ((Option.isSome t8_0) = true) → (t10_0 = x0_field.f_end)) →\n  (h25 : ((Option.isSome t8_0) = true) → (((0 : Int) ≤ t10_0) ∧ (t10_0 ≤ (18446744073709551615 : Int)))) →\n  (h26 : ((Option.isSome t8_0) = true) → ((cr15 = true) ↔ (MakotoPkg.m_reads.sf_final_position x0_current t10_0))) →\n  (h27 : ((Option.isSome t8_0) = true) → (t11_0 = cr15)) →\n  (h28 : ((Option.isSome t8_0) = true) → (t12_0 = (!t11_0))) →\n  (h29 : ((Option.isSome t8_0) = true) → (t12_0 = false)) →\n  (h30 : ((Option.isSome t8_0) = true) → (t14_0 = x0_field.f_end)) →\n  (h31 : ((Option.isSome t8_0) = true) → (((0 : Int) ≤ t14_0) ∧ (t14_0 ≤ (18446744073709551615 : Int)))) →\n  (h32 : ((Option.isSome t8_0) = true) → (x1_it = ({ x0_current with f_pos := t14_0 }))) →\n  (h33 : ((Option.isSome t8_0) = true) → ((((0 : Int) ≤ x1_it.f_pos) ∧ (x1_it.f_pos ≤ (18446744073709551615 : Int))) ∧ ((((0 : Int) ≤ x1_it.f_end) ∧ (x1_it.f_end ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ x1_it.f_left) ∧ (x1_it.f_left ≤ (18446744073709551615 : Int)))))) →\n  (h34 : ((Option.isSome t8_0) = true) → (t15_0 = x1_it.f_left)) →\n  (h35 : ((Option.isSome t8_0) = true) → (((0 : Int) ≤ t15_0) ∧ (t15_0 ≤ (18446744073709551615 : Int)))) →\n  (h36 : ((Option.isSome t8_0) = true) → (t16_0 = (t15_0 - (1 : Int)))) →\n  (h37 : ((Option.isSome t8_0) = true) → (((0 : Int) ≤ t16_0) ∧ (t16_0 ≤ (18446744073709551615 : Int)))) →\n  (h38 : ((Option.isSome t8_0) = true) → (x2_it = ({ x1_it with f_left := t16_0 }))) →\n  (h39 : ((Option.isSome t8_0) = true) → ((((0 : Int) ≤ x2_it.f_pos) ∧ (x2_it.f_pos ≤ (18446744073709551615 : Int))) ∧ ((((0 : Int) ≤ x2_it.f_end) ∧ (x2_it.f_end ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ x2_it.f_left) ∧ (x2_it.f_left ≤ (18446744073709551615 : Int)))))) →\n  (h40 : ((Option.isSome t8_0) = true) → (t9_0 = (some x0_field))) →\n  (h41 : ((Option.isSome t8_0) = true) → (∀ w0 : MakotoPkg.m_prefix.T_Span, (t9_0 = (some w0)) → ((((0 : Int) ≤ w0.f_start) ∧ (w0.f_start ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ w0.f_end) ∧ (w0.f_end ≤ (18446744073709551615 : Int)))))) →\n  (h42 : ((Option.isSome t8_0) = false) → (t9_1 = (none : Option MakotoPkg.m_prefix.T_Span))) →\n  (h43 : ((Option.isSome t8_0) = false) → (∀ w0 : MakotoPkg.m_prefix.T_Span, (t9_1 = (some w0)) → ((((0 : Int) ≤ w0.f_start) ∧ (w0.f_start ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ w0.f_end) ∧ (w0.f_end ≤ (18446744073709551615 : Int)))))) →\n  (h44 : ((Option.isSome t8_0) = true) → (x3_it = x2_it)) →\n  (h45 : ((Option.isSome t8_0) = false) → (x3_it = x0_current)) →\n  (h46 : ((Option.isSome t8_0) = true) → (t9_2 = t9_0)) →\n  (h47 : ((Option.isSome t8_0) = false) → (t9_2 = t9_1)) →\n  match t9_2 with | some b0_s => (((¬(x0_current.f_map = true)) ∧ (MakotoPkg.m_reads.sf_child x0_data x0_current x0_current.f_pos b0_s)) ∧ (MakotoPkg.m_reads.sf_advanced x0_current x3_it b0_s.f_end)) | none => ((x3_it = x0_current) ∧ (((x3_it.f_map = true) ∨ (x3_it.f_left = (0 : Int))) ∨ (¬(∃ b1_n : Int, (((1 : Int) ≤ b1_n) ∧ (b1_n < (11 : Int))) ∧ (MakotoPkg.m_reads.sf_final_position x3_it (MakotoPkg.m_reads.sf_child_end x0_data x3_it x3_it.f_pos b1_n))))))'
read_item_components='["congruence","bounds","congruence","congruence","bounds","bounds","bounds","bounds","bounds","bounds","bounds","bounds","integer_relations","bounds","bounds","bounds","bounds","bounds","bounds","integer_relations"]'
read_item_weights='[[1],[1],[1],[1],[1],[1],[1],[1],[1],[1],[1],[1],[1],[1],[1],[1],[1],[1],[1],[1]]'
read_empty='∀ (x0_data : List Int) (x0_current : MakotoPkg.m_reads.T_State) (t0_0 : Bool) (t1_0 : Bool) (t2_0 : Bool) (t3_0 : Int) (t4_0 : Bool) (t2_1 : Bool) (t2_2 : Bool) (t6_0 : Int) (t7_0 : Int) (t8_0 : MakotoPkg.m_prefix.T_Layout) (cr13 : Option MakotoPkg.m_prefix.T_Span) (t9_0 : Option MakotoPkg.m_prefix.T_Span) (t11_0 : Option MakotoPkg.m_reads.T_Pair),\n  (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_data)) ∧ (((Makoto.Seq.len x0_data) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))))) →\n  (h2 : (((0 : Int) ≤ x0_current.f_pos) ∧ (x0_current.f_pos ≤ (18446744073709551615 : Int))) ∧ ((((0 : Int) ≤ x0_current.f_end) ∧ (x0_current.f_end ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ x0_current.f_left) ∧ (x0_current.f_left ≤ (18446744073709551615 : Int))))) →\n  (h3 : t0_0 = x0_current.f_map) →\n  (h4 : t1_0 = (!t0_0)) →\n  (h5 : (t1_0 = true) ∨ (t1_0 = false)) →\n  (h6 : (t1_0 = true) → (t2_0 = true)) →\n  (h7 : (t1_0 = false) → (t3_0 = x0_current.f_left)) →\n  (h8 : (t1_0 = false) → (((0 : Int) ≤ t3_0) ∧ (t3_0 ≤ (18446744073709551615 : Int)))) →\n  (h9 : (t1_0 = false) → (t4_0 = (decide (t3_0 = (0 : Int))))) →\n  (h10 : (t1_0 = false) → (t2_1 = t4_0)) →\n  (h11 : (t1_0 = true) → (t2_2 = t2_0)) →\n  (h12 : (t1_0 = false) → (t2_2 = t2_1)) →\n  (h13 : t2_2 = false) →\n  (h14 : t6_0 = x0_current.f_pos) →\n  (h15 : ((0 : Int) ≤ t6_0) ∧ (t6_0 ≤ (18446744073709551615 : Int))) →\n  (h16 : t7_0 = x0_current.f_end) →\n  (h17 : ((0 : Int) ≤ t7_0) ∧ (t7_0 ≤ (18446744073709551615 : Int))) →\n  (h18 : t8_0 = x0_current.f_layout) →\n  (h19 : ∀ w0 : MakotoPkg.m_prefix.T_Span, (cr13 = (some w0)) → ((((0 : Int) ≤ w0.f_start) ∧ (w0.f_start ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ w0.f_end) ∧ (w0.f_end ≤ (18446744073709551615 : Int))))) →\n  (h20 : match cr13 with | some b0_s => ((((t6_0 < b0_s.f_start) ∧ ((b0_s.f_start ≤ b0_s.f_end) ∧ (b0_s.f_end ≤ t7_0))) ∧ (t7_0 ≤ (Makoto.Seq.len x0_data))) ∧ (MakotoPkg.m_prefix.sf_prefix x0_data t6_0 b0_s.f_start (Makoto.toBool (t8_0 ≠ MakotoPkg.m_prefix.T_Layout.v_Fixed)) (b0_s.f_end - b0_s.f_start))) | none => (¬(MakotoPkg.m_prefix.sf_has_prefix x0_data t6_0 t7_0 (Makoto.toBool (t8_0 ≠ MakotoPkg.m_prefix.T_Layout.v_Fixed)) (18446744073709551615 : Int) true))) →\n  (h21 : t9_0 = cr13) →\n  (h22 : (Option.isSome t9_0) = false) →\n  (h23 : t11_0 = (none : Option MakotoPkg.m_reads.T_Pair)) →\n  (h24 : ∀ w0 : MakotoPkg.m_reads.T_Pair, (t11_0 = (some w0)) → (((((0 : Int) ≤ w0.f_key.f_start) ∧ (w0.f_key.f_start ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ w0.f_key.f_end) ∧ (w0.f_key.f_end ≤ (18446744073709551615 : Int)))) ∧ ((((0 : Int) ≤ w0.f_value.f_start) ∧ (w0.f_value.f_start ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ w0.f_value.f_end) ∧ (w0.f_value.f_end ≤ (18446744073709551615 : Int)))))) →\n  match t11_0 with | some b0_e => ((((x0_current.f_map = true) ∧ (MakotoPkg.m_reads.sf_child x0_data x0_current x0_current.f_pos b0_e.f_key)) ∧ (MakotoPkg.m_reads.sf_child x0_data x0_current b0_e.f_key.f_end b0_e.f_value)) ∧ (MakotoPkg.m_reads.sf_advanced x0_current x0_current b0_e.f_value.f_end)) | none => ((x0_current = x0_current) ∧ (((¬(x0_current.f_map = true)) ∨ (x0_current.f_left = (0 : Int))) ∨ (¬(∃ b1_n : Int, (((1 : Int) ≤ b1_n) ∧ (b1_n < (11 : Int))) ∧ (∃ b2_m : Int, (((1 : Int) ≤ b2_m) ∧ (b2_m < (11 : Int))) ∧ (MakotoPkg.m_reads.sf_final_position x0_current (MakotoPkg.m_reads.sf_child_end x0_data x0_current (MakotoPkg.m_reads.sf_child_end x0_data x0_current x0_current.f_pos b1_n) b2_m)))))))'
read_empty_components='["integer_relations"]'
read_empty_weights='[[1]]'
read_inverse='∀ (x0_data : List Int) (x0_current : MakotoPkg.m_reads.T_State) (t0_0 : Bool) (t1_0 : Bool) (t2_0 : Bool) (t3_0 : Int) (t4_0 : Bool) (t2_1 : Bool) (t2_2 : Bool) (t6_0 : Int) (t7_0 : Int) (t8_0 : MakotoPkg.m_prefix.T_Layout) (cr13 : Option MakotoPkg.m_prefix.T_Span) (t9_0 : Option MakotoPkg.m_prefix.T_Span) (x0_field : MakotoPkg.m_prefix.T_Span) (t10_0 : MakotoPkg.m_prefix.T_Span) (x0_key : MakotoPkg.m_prefix.T_Span) (t12_0 : Int) (t13_0 : Int) (t14_0 : MakotoPkg.m_prefix.T_Layout) (cr22 : Option MakotoPkg.m_prefix.T_Span) (t15_0 : Option MakotoPkg.m_prefix.T_Span) (x0_value : MakotoPkg.m_prefix.T_Span) (t17_0 : Int) (cr25 : Bool) (t18_0 : Bool) (t19_0 : Bool) (t20_0 : Option MakotoPkg.m_reads.T_Pair),\n  (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_data)) ∧ (((Makoto.Seq.len x0_data) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))))) →\n  (h2 : (((0 : Int) ≤ x0_current.f_pos) ∧ (x0_current.f_pos ≤ (18446744073709551615 : Int))) ∧ ((((0 : Int) ≤ x0_current.f_end) ∧ (x0_current.f_end ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ x0_current.f_left) ∧ (x0_current.f_left ≤ (18446744073709551615 : Int))))) →\n  (h3 : t0_0 = x0_current.f_map) →\n  (h4 : t1_0 = (!t0_0)) →\n  (h5 : (t1_0 = true) ∨ (t1_0 = false)) →\n  (h6 : (t1_0 = true) → (t2_0 = true)) →\n  (h7 : (t1_0 = false) → (t3_0 = x0_current.f_left)) →\n  (h8 : (t1_0 = false) → (((0 : Int) ≤ t3_0) ∧ (t3_0 ≤ (18446744073709551615 : Int)))) →\n  (h9 : (t1_0 = false) → (t4_0 = (decide (t3_0 = (0 : Int))))) →\n  (h10 : (t1_0 = false) → (t2_1 = t4_0)) →\n  (h11 : (t1_0 = true) → (t2_2 = t2_0)) →\n  (h12 : (t1_0 = false) → (t2_2 = t2_1)) →\n  (h13 : t2_2 = false) →\n  (h14 : t6_0 = x0_current.f_pos) →\n  (h15 : ((0 : Int) ≤ t6_0) ∧ (t6_0 ≤ (18446744073709551615 : Int))) →\n  (h16 : t7_0 = x0_current.f_end) →\n  (h17 : ((0 : Int) ≤ t7_0) ∧ (t7_0 ≤ (18446744073709551615 : Int))) →\n  (h18 : t8_0 = x0_current.f_layout) →\n  (h19 : ∀ w0 : MakotoPkg.m_prefix.T_Span, (cr13 = (some w0)) → ((((0 : Int) ≤ w0.f_start) ∧ (w0.f_start ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ w0.f_end) ∧ (w0.f_end ≤ (18446744073709551615 : Int))))) →\n  (h20 : match cr13 with | some b0_s => ((((t6_0 < b0_s.f_start) ∧ ((b0_s.f_start ≤ b0_s.f_end) ∧ (b0_s.f_end ≤ t7_0))) ∧ (t7_0 ≤ (Makoto.Seq.len x0_data))) ∧ (MakotoPkg.m_prefix.sf_prefix x0_data t6_0 b0_s.f_start (Makoto.toBool (t8_0 ≠ MakotoPkg.m_prefix.T_Layout.v_Fixed)) (b0_s.f_end - b0_s.f_start))) | none => (¬(MakotoPkg.m_prefix.sf_has_prefix x0_data t6_0 t7_0 (Makoto.toBool (t8_0 ≠ MakotoPkg.m_prefix.T_Layout.v_Fixed)) (18446744073709551615 : Int) true))) →\n  (h21 : t9_0 = cr13) →\n  (h22 : (Option.isSome t9_0) = true) →\n  (h23 : ((Option.isSome t9_0) = true) → (t9_0 = (some x0_field))) →\n  (h24 : ((Option.isSome t9_0) = true) → ((((0 : Int) ≤ x0_field.f_start) ∧ (x0_field.f_start ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ x0_field.f_end) ∧ (x0_field.f_end ≤ (18446744073709551615 : Int))))) →\n  (h25 : ((Option.isSome t9_0) = true) → (t10_0 = x0_field)) →\n  (h26 : ((Option.isSome t9_0) = true) → ((((0 : Int) ≤ t10_0.f_start) ∧ (t10_0.f_start ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ t10_0.f_end) ∧ (t10_0.f_end ≤ (18446744073709551615 : Int))))) →\n  (h27 : x0_key = t10_0) →\n  (h28 : (((0 : Int) ≤ x0_key.f_start) ∧ (x0_key.f_start ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ x0_key.f_end) ∧ (x0_key.f_end ≤ (18446744073709551615 : Int)))) →\n  (h29 : t12_0 = x0_key.f_end) →\n  (h30 : ((0 : Int) ≤ t12_0) ∧ (t12_0 ≤ (18446744073709551615 : Int))) →\n  (h31 : t13_0 = x0_current.f_end) →\n  (h32 : ((0 : Int) ≤ t13_0) ∧ (t13_0 ≤ (18446744073709551615 : Int))) →\n  (h33 : t14_0 = x0_current.f_layout) →\n  (h34 : ∀ w0 : MakotoPkg.m_prefix.T_Span, (cr22 = (some w0)) → ((((0 : Int) ≤ w0.f_start) ∧ (w0.f_start ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ w0.f_end) ∧ (w0.f_end ≤ (18446744073709551615 : Int))))) →\n  (h35 : match cr22 with | some b0_s => ((((t12_0 < b0_s.f_start) ∧ ((b0_s.f_start ≤ b0_s.f_end) ∧ (b0_s.f_end ≤ t13_0))) ∧ (t13_0 ≤ (Makoto.Seq.len x0_data))) ∧ (MakotoPkg.m_prefix.sf_prefix x0_data t12_0 b0_s.f_start (Makoto.toBool (t14_0 ≠ MakotoPkg.m_prefix.T_Layout.v_Fixed)) (b0_s.f_end - b0_s.f_start))) | none => (¬(MakotoPkg.m_prefix.sf_has_prefix x0_data t12_0 t13_0 (Makoto.toBool (t14_0 ≠ MakotoPkg.m_prefix.T_Layout.v_Fixed)) (18446744073709551615 : Int) true))) →\n  (h36 : t15_0 = cr22) →\n  (h37 : (Option.isSome t15_0) = true) →\n  (h38 : t15_0 = (some x0_value)) →\n  (h39 : (((0 : Int) ≤ x0_value.f_start) ∧ (x0_value.f_start ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ x0_value.f_end) ∧ (x0_value.f_end ≤ (18446744073709551615 : Int)))) →\n  (h40 : t17_0 = x0_value.f_end) →\n  (h41 : ((0 : Int) ≤ t17_0) ∧ (t17_0 ≤ (18446744073709551615 : Int))) →\n  (h42 : (cr25 = true) ↔ (MakotoPkg.m_reads.sf_final_position x0_current t17_0)) →\n  (h43 : t18_0 = cr25) →\n  (h44 : t19_0 = (!t18_0)) →\n  (h45 : t19_0 = true) →\n  (h46 : t20_0 = (none : Option MakotoPkg.m_reads.T_Pair)) →\n  (h47 : ∀ w0 : MakotoPkg.m_reads.T_Pair, (t20_0 = (some w0)) → (((((0 : Int) ≤ w0.f_key.f_start) ∧ (w0.f_key.f_start ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ w0.f_key.f_end) ∧ (w0.f_key.f_end ≤ (18446744073709551615 : Int)))) ∧ ((((0 : Int) ≤ w0.f_value.f_start) ∧ (w0.f_value.f_start ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ w0.f_value.f_end) ∧ (w0.f_value.f_end ≤ (18446744073709551615 : Int)))))) →\n  match t20_0 with | some b0_e => ((((x0_current.f_map = true) ∧ (MakotoPkg.m_reads.sf_child x0_data x0_current x0_current.f_pos b0_e.f_key)) ∧ (MakotoPkg.m_reads.sf_child x0_data x0_current b0_e.f_key.f_end b0_e.f_value)) ∧ (MakotoPkg.m_reads.sf_advanced x0_current x0_current b0_e.f_value.f_end)) | none => ((x0_current = x0_current) ∧ (((¬(x0_current.f_map = true)) ∨ (x0_current.f_left = (0 : Int))) ∨ (¬(∃ b1_n : Int, (((1 : Int) ≤ b1_n) ∧ (b1_n < (11 : Int))) ∧ (∃ b2_m : Int, (((1 : Int) ≤ b2_m) ∧ (b2_m < (11 : Int))) ∧ (MakotoPkg.m_reads.sf_final_position x0_current (MakotoPkg.m_reads.sf_child_end x0_data x0_current (MakotoPkg.m_reads.sf_child_end x0_data x0_current x0_current.f_pos b1_n) b2_m)))))))'
read_inverse_components='["affine_classes"]'
read_inverse_weights='[[1]]'
read_pair='∀ (x0_data : List Int) (x0_current : MakotoPkg.m_reads.T_State) (t0_0 : Bool) (t1_0 : Bool) (t2_0 : Bool) (t3_0 : Int) (t4_0 : Bool) (t2_1 : Bool) (t2_2 : Bool) (t6_0 : Int) (t7_0 : Int) (t8_0 : MakotoPkg.m_prefix.T_Layout) (cr13 : Option MakotoPkg.m_prefix.T_Span) (t9_0 : Option MakotoPkg.m_prefix.T_Span) (x0_field : MakotoPkg.m_prefix.T_Span) (t10_0 : MakotoPkg.m_prefix.T_Span) (x0_key : MakotoPkg.m_prefix.T_Span) (t12_0 : Int) (t13_0 : Int) (t14_0 : MakotoPkg.m_prefix.T_Layout) (cr22 : Option MakotoPkg.m_prefix.T_Span) (t15_0 : Option MakotoPkg.m_prefix.T_Span) (x0_value : MakotoPkg.m_prefix.T_Span) (t17_0 : Int) (cr25 : Bool) (t18_0 : Bool) (t19_0 : Bool) (t21_0 : Int) (x1_it : MakotoPkg.m_reads.T_State) (t22_0 : Int) (t23_0 : Int) (x2_it : MakotoPkg.m_reads.T_State) (t24_0 : MakotoPkg.m_reads.T_Pair) (t16_0 : Option MakotoPkg.m_reads.T_Pair) (t16_1 : Option MakotoPkg.m_reads.T_Pair) (x3_it : MakotoPkg.m_reads.T_State) (t16_2 : Option MakotoPkg.m_reads.T_Pair),\n  (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_data)) ∧ (((Makoto.Seq.len x0_data) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))))) →\n  (h2 : (((0 : Int) ≤ x0_current.f_pos) ∧ (x0_current.f_pos ≤ (18446744073709551615 : Int))) ∧ ((((0 : Int) ≤ x0_current.f_end) ∧ (x0_current.f_end ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ x0_current.f_left) ∧ (x0_current.f_left ≤ (18446744073709551615 : Int))))) →\n  (h3 : t0_0 = x0_current.f_map) →\n  (h4 : t1_0 = (!t0_0)) →\n  (h5 : (t1_0 = true) ∨ (t1_0 = false)) →\n  (h6 : (t1_0 = true) → (t2_0 = true)) →\n  (h7 : (t1_0 = false) → (t3_0 = x0_current.f_left)) →\n  (h8 : (t1_0 = false) → (((0 : Int) ≤ t3_0) ∧ (t3_0 ≤ (18446744073709551615 : Int)))) →\n  (h9 : (t1_0 = false) → (t4_0 = (decide (t3_0 = (0 : Int))))) →\n  (h10 : (t1_0 = false) → (t2_1 = t4_0)) →\n  (h11 : (t1_0 = true) → (t2_2 = t2_0)) →\n  (h12 : (t1_0 = false) → (t2_2 = t2_1)) →\n  (h13 : t2_2 = false) →\n  (h14 : t6_0 = x0_current.f_pos) →\n  (h15 : ((0 : Int) ≤ t6_0) ∧ (t6_0 ≤ (18446744073709551615 : Int))) →\n  (h16 : t7_0 = x0_current.f_end) →\n  (h17 : ((0 : Int) ≤ t7_0) ∧ (t7_0 ≤ (18446744073709551615 : Int))) →\n  (h18 : t8_0 = x0_current.f_layout) →\n  (h19 : ∀ w0 : MakotoPkg.m_prefix.T_Span, (cr13 = (some w0)) → ((((0 : Int) ≤ w0.f_start) ∧ (w0.f_start ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ w0.f_end) ∧ (w0.f_end ≤ (18446744073709551615 : Int))))) →\n  (h20 : match cr13 with | some b0_s => ((((t6_0 < b0_s.f_start) ∧ ((b0_s.f_start ≤ b0_s.f_end) ∧ (b0_s.f_end ≤ t7_0))) ∧ (t7_0 ≤ (Makoto.Seq.len x0_data))) ∧ (MakotoPkg.m_prefix.sf_prefix x0_data t6_0 b0_s.f_start (Makoto.toBool (t8_0 ≠ MakotoPkg.m_prefix.T_Layout.v_Fixed)) (b0_s.f_end - b0_s.f_start))) | none => (¬(MakotoPkg.m_prefix.sf_has_prefix x0_data t6_0 t7_0 (Makoto.toBool (t8_0 ≠ MakotoPkg.m_prefix.T_Layout.v_Fixed)) (18446744073709551615 : Int) true))) →\n  (h21 : t9_0 = cr13) →\n  (h22 : (Option.isSome t9_0) = true) →\n  (h23 : ((Option.isSome t9_0) = true) → (t9_0 = (some x0_field))) →\n  (h24 : ((Option.isSome t9_0) = true) → ((((0 : Int) ≤ x0_field.f_start) ∧ (x0_field.f_start ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ x0_field.f_end) ∧ (x0_field.f_end ≤ (18446744073709551615 : Int))))) →\n  (h25 : ((Option.isSome t9_0) = true) → (t10_0 = x0_field)) →\n  (h26 : ((Option.isSome t9_0) = true) → ((((0 : Int) ≤ t10_0.f_start) ∧ (t10_0.f_start ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ t10_0.f_end) ∧ (t10_0.f_end ≤ (18446744073709551615 : Int))))) →\n  (h27 : x0_key = t10_0) →\n  (h28 : (((0 : Int) ≤ x0_key.f_start) ∧ (x0_key.f_start ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ x0_key.f_end) ∧ (x0_key.f_end ≤ (18446744073709551615 : Int)))) →\n  (h29 : t12_0 = x0_key.f_end) →\n  (h30 : ((0 : Int) ≤ t12_0) ∧ (t12_0 ≤ (18446744073709551615 : Int))) →\n  (h31 : t13_0 = x0_current.f_end) →\n  (h32 : ((0 : Int) ≤ t13_0) ∧ (t13_0 ≤ (18446744073709551615 : Int))) →\n  (h33 : t14_0 = x0_current.f_layout) →\n  (h34 : ∀ w0 : MakotoPkg.m_prefix.T_Span, (cr22 = (some w0)) → ((((0 : Int) ≤ w0.f_start) ∧ (w0.f_start ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ w0.f_end) ∧ (w0.f_end ≤ (18446744073709551615 : Int))))) →\n  (h35 : match cr22 with | some b0_s => ((((t12_0 < b0_s.f_start) ∧ ((b0_s.f_start ≤ b0_s.f_end) ∧ (b0_s.f_end ≤ t13_0))) ∧ (t13_0 ≤ (Makoto.Seq.len x0_data))) ∧ (MakotoPkg.m_prefix.sf_prefix x0_data t12_0 b0_s.f_start (Makoto.toBool (t14_0 ≠ MakotoPkg.m_prefix.T_Layout.v_Fixed)) (b0_s.f_end - b0_s.f_start))) | none => (¬(MakotoPkg.m_prefix.sf_has_prefix x0_data t12_0 t13_0 (Makoto.toBool (t14_0 ≠ MakotoPkg.m_prefix.T_Layout.v_Fixed)) (18446744073709551615 : Int) true))) →\n  (h36 : t15_0 = cr22) →\n  (h37 : ((Option.isSome t15_0) = true) ∨ ((Option.isSome t15_0) = false)) →\n  (h38 : ((Option.isSome t15_0) = true) → (t15_0 = (some x0_value))) →\n  (h39 : ((Option.isSome t15_0) = true) → ((((0 : Int) ≤ x0_value.f_start) ∧ (x0_value.f_start ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ x0_value.f_end) ∧ (x0_value.f_end ≤ (18446744073709551615 : Int))))) →\n  (h40 : ((Option.isSome t15_0) = true) → (t17_0 = x0_value.f_end)) →\n  (h41 : ((Option.isSome t15_0) = true) → (((0 : Int) ≤ t17_0) ∧ (t17_0 ≤ (18446744073709551615 : Int)))) →\n  (h42 : ((Option.isSome t15_0) = true) → ((cr25 = true) ↔ (MakotoPkg.m_reads.sf_final_position x0_current t17_0))) →\n  (h43 : ((Option.isSome t15_0) = true) → (t18_0 = cr25)) →\n  (h44 : ((Option.isSome t15_0) = true) → (t19_0 = (!t18_0))) →\n  (h45 : ((Option.isSome t15_0) = true) → (t19_0 = false)) →\n  (h46 : ((Option.isSome t15_0) = true) → (t21_0 = x0_value.f_end)) →\n  (h47 : ((Option.isSome t15_0) = true) → (((0 : Int) ≤ t21_0) ∧ (t21_0 ≤ (18446744073709551615 : Int)))) →\n  (h48 : ((Option.isSome t15_0) = true) → (x1_it = ({ x0_current with f_pos := t21_0 }))) →\n  (h49 : ((Option.isSome t15_0) = true) → ((((0 : Int) ≤ x1_it.f_pos) ∧ (x1_it.f_pos ≤ (18446744073709551615 : Int))) ∧ ((((0 : Int) ≤ x1_it.f_end) ∧ (x1_it.f_end ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ x1_it.f_left) ∧ (x1_it.f_left ≤ (18446744073709551615 : Int)))))) →\n  (h50 : ((Option.isSome t15_0) = true) → (t22_0 = x1_it.f_left)) →\n  (h51 : ((Option.isSome t15_0) = true) → (((0 : Int) ≤ t22_0) ∧ (t22_0 ≤ (18446744073709551615 : Int)))) →\n  (h52 : ((Option.isSome t15_0) = true) → (t23_0 = (t22_0 - (1 : Int)))) →\n  (h53 : ((Option.isSome t15_0) = true) → (((0 : Int) ≤ t23_0) ∧ (t23_0 ≤ (18446744073709551615 : Int)))) →\n  (h54 : ((Option.isSome t15_0) = true) → (x2_it = ({ x1_it with f_left := t23_0 }))) →\n  (h55 : ((Option.isSome t15_0) = true) → ((((0 : Int) ≤ x2_it.f_pos) ∧ (x2_it.f_pos ≤ (18446744073709551615 : Int))) ∧ ((((0 : Int) ≤ x2_it.f_end) ∧ (x2_it.f_end ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ x2_it.f_left) ∧ (x2_it.f_left ≤ (18446744073709551615 : Int)))))) →\n  (h56 : ((Option.isSome t15_0) = true) → (t24_0 = ({ f_key := x0_key, f_value := x0_value } : MakotoPkg.m_reads.T_Pair))) →\n  (h57 : ((Option.isSome t15_0) = true) → (((((0 : Int) ≤ t24_0.f_key.f_start) ∧ (t24_0.f_key.f_start ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ t24_0.f_key.f_end) ∧ (t24_0.f_key.f_end ≤ (18446744073709551615 : Int)))) ∧ ((((0 : Int) ≤ t24_0.f_value.f_start) ∧ (t24_0.f_value.f_start ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ t24_0.f_value.f_end) ∧ (t24_0.f_value.f_end ≤ (18446744073709551615 : Int)))))) →\n  (h58 : ((Option.isSome t15_0) = true) → (t16_0 = (some t24_0))) →\n  (h59 : ((Option.isSome t15_0) = true) → (∀ w0 : MakotoPkg.m_reads.T_Pair, (t16_0 = (some w0)) → (((((0 : Int) ≤ w0.f_key.f_start) ∧ (w0.f_key.f_start ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ w0.f_key.f_end) ∧ (w0.f_key.f_end ≤ (18446744073709551615 : Int)))) ∧ ((((0 : Int) ≤ w0.f_value.f_start) ∧ (w0.f_value.f_start ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ w0.f_value.f_end) ∧ (w0.f_value.f_end ≤ (18446744073709551615 : Int))))))) →\n  (h60 : ((Option.isSome t15_0) = false) → (t16_1 = (none : Option MakotoPkg.m_reads.T_Pair))) →\n  (h61 : ((Option.isSome t15_0) = false) → (∀ w0 : MakotoPkg.m_reads.T_Pair, (t16_1 = (some w0)) → (((((0 : Int) ≤ w0.f_key.f_start) ∧ (w0.f_key.f_start ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ w0.f_key.f_end) ∧ (w0.f_key.f_end ≤ (18446744073709551615 : Int)))) ∧ ((((0 : Int) ≤ w0.f_value.f_start) ∧ (w0.f_value.f_start ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ w0.f_value.f_end) ∧ (w0.f_value.f_end ≤ (18446744073709551615 : Int))))))) →\n  (h62 : ((Option.isSome t15_0) = true) → (x3_it = x2_it)) →\n  (h63 : ((Option.isSome t15_0) = false) → (x3_it = x0_current)) →\n  (h64 : ((Option.isSome t15_0) = true) → (t16_2 = t16_0)) →\n  (h65 : ((Option.isSome t15_0) = false) → (t16_2 = t16_1)) →\n  match t16_2 with | some b0_e => ((((x0_current.f_map = true) ∧ (MakotoPkg.m_reads.sf_child x0_data x0_current x0_current.f_pos b0_e.f_key)) ∧ (MakotoPkg.m_reads.sf_child x0_data x0_current b0_e.f_key.f_end b0_e.f_value)) ∧ (MakotoPkg.m_reads.sf_advanced x0_current x3_it b0_e.f_value.f_end)) | none => ((x3_it = x0_current) ∧ (((¬(x3_it.f_map = true)) ∨ (x3_it.f_left = (0 : Int))) ∨ (¬(∃ b1_n : Int, (((1 : Int) ≤ b1_n) ∧ (b1_n < (11 : Int))) ∧ (∃ b2_m : Int, (((1 : Int) ≤ b2_m) ∧ (b2_m < (11 : Int))) ∧ (MakotoPkg.m_reads.sf_final_position x3_it (MakotoPkg.m_reads.sf_child_end x0_data x3_it (MakotoPkg.m_reads.sf_child_end x0_data x3_it x3_it.f_pos b1_n) b2_m)))))))'
read_pair_components='["congruence","bounds","bounds","bounds","bounds","bounds","bounds","bounds","bounds","bounds","bounds","bounds","congruence","congruence","bounds","bounds","bounds","bounds","bounds","bounds","bounds","integer_relations","bounds","bounds","bounds","affine_classes"]'
read_pair_weights='[[1],[1],[1],[1],[1],[1],[1],[1],[1],[1],[1],[1],[1],[1],[1],[1],[1],[1],[1],[1],[1],[1],[1],[1],[1],[1]]'

definitions=$read_defs
defs=$(printf '%s' "$definitions" | tagged definitions)
read_contract() {
    component_slot "$1" "$2" "$3" 3 contract_cases
}
mode="archive-replay-v72"
read_contract "$read_item" "$read_item_components" "$read_item_weights"
test_archive prior-read-sequence 1
mode="archive-replay-v73"
test_archive read-sequence 0
read_contract "$read_empty" "$read_empty_components" "$read_empty_weights"
test_archive absent-key 0
read_contract "$read_pair" "$read_pair_components" "$read_pair_weights"
test_archive read-pair 0
component_slot "$read_inverse" "$read_inverse_components" "$read_inverse_weights" 3 inverted_cases
test_archive failed-read-position 0
read_contract "$read_inverse" "$read_inverse_components" "$read_inverse_weights"
test_archive wrong-inverted-selector 1
component_slot "$read_inverse" '["integer_relations"]' "$read_inverse_weights" 3 inverted_cases
test_archive wrong-inverted-component 1
component_slot "$read_inverse" "$read_inverse_components" '[[0]]' 3 inverted_cases
test_archive wrong-inverted-weight 1
for edit in 's/t19_0 = true/t19_0 = false/' 's/t19_0 = (!t18_0)/t19_0 = t18_0/' \
    's/t17_0 = x0_value.f_end/t17_0 = x0_value.f_start/' 's/t18_0 = cr25/t18_0 = true/'; do
    modified=$(printf '%s' "$read_inverse" | sed "$edit")
    [ "$modified" != "$read_inverse" ]
    component_slot "$modified" "$read_inverse_components" "$read_inverse_weights" 3 inverted_cases
    test_archive wrong-inverted-premise 1
done
component_slot "$read_item" "$read_item_components" "$read_item_weights" 3 cases
test_archive wrong-read-envelope 1
read_contract "$read_item" "$read_pair_components" "$read_pair_weights"
test_archive swapped-read-shape 1
read_contract "$read_empty" '["bounds"]' "$read_empty_weights"
test_archive wrong-absent-component 1
read_contract "$read_pair" "$(printf '%s' "$read_pair_components" | sed 's/affine_classes/integer_relations/')" "$read_pair_weights"
test_archive wrong-read-tail 1
read_contract "$read_item" "$(printf '%s' "$read_item_components" | sed 's/"bounds","congruence"/"congruence","bounds"/')" "$read_item_weights"
test_archive wrong-read-order 1
for invalid in '[[1],[1]]' '[[1,0]]' '[[0]]' '[[-1]]'; do
    read_contract "$read_empty" "$read_empty_components" "$invalid"
    test_archive bad-absent-weights 1
done
read_contract "$read_pair" "$read_pair_components" "$(printf '%s' "$read_pair_weights" | sed 's/1\]\]$/0]]/')"
test_archive wrong-read-weight 1
read_contract "$read_item" "$read_item_components" "$(printf '%s' "$read_item_weights" | sed 's/^\[\[1\],/[/')"
test_archive missing-read-weight 1
read_contract "$read_pair" "$read_pair_components" "$(printf '%s' "$read_pair_weights" | sed 's/^\[\[1\],/[[1,0],/')"
test_archive wide-read-weight 1
read_change() {
    modified=$(printf '%s' "$1" | sed "$4")
    [ "$modified" != "$1" ]
    read_contract "$modified" "$2" "$3"
    test_archive wrong-read-equation 1
}
for edit in 's/t9_2 = t9_1/t9_2 = t9_0/' 's/t14_0 = x0_field.f_end/t14_0 = x0_field.f_start/' \
    's/x3_it = x0_current/x3_it = x2_it/g' 's/t16_0 = (t15_0 - (1 : Int))/t16_0 = (t15_0 - (2 : Int))/' \
    's/(11 : Int)/(12 : Int)/g'; do
    read_change "$read_item" "$read_item_components" "$read_item_weights" "$edit"
done
read_change "$read_empty" "$read_empty_components" "$read_empty_weights" 's/(Option.isSome t9_0) = false/(Option.isSome t9_0) = true/'
read_change "$read_pair" "$read_pair_components" "$read_pair_weights" 's/f_key := x0_key/f_key := x0_value/'
read_change "$read_pair" "$read_pair_components" "$read_pair_weights" 's/b0_e.f_key.f_end/b0_e.f_key.f_start/g'
read_change "$read_pair" "$read_pair_components" "$read_pair_weights" 's/t16_2 = t16_0/t16_2 = t16_1/'
for edit in 's/f_left : Int/f_left : Bool/' 's/(10 : Int)/(11 : Int)/g' 's/f_pos = x0_next/f_end = x0_next/g'; do
    definitions=$(printf '%s' "$read_defs" | sed "$edit")
    definitions="$definitions
"
    [ "$definitions" != "$read_defs" ]
    defs=$(printf '%s' "$definitions" | tagged definitions)
    read_contract "$read_item" "$read_item_components" "$read_item_weights"
    test_archive wrong-read-definitions 1
done
echo 'Ordered collection return, count and alias controls passed.'

# Exercise a ring counter with a prime modulus, a different record
# layout and an unconstrained integer offset.
ring_defs='namespace MakotoPkg

structure m_ring.T_Window where
  f_offset : Int
  f_capacity : Int
deriving DecidableEq

end MakotoPkg
'
ring_step='∀ (x0_ring : MakotoPkg.m_ring.T_Window) (x0_slot : Int) (x0_index : Int) (t1_0 : Int) (t2_0 : Int) (x1_slot : Int) (t3_0 : Bool) (x2_slot : Int) (x3_slot : Int) (t4_0 : Int) (t5_0 : Int) (x1_index : Int),\n  (h1 : x0_slot = ((x0_ring.f_offset + x0_index) % (23 : Int))) →\n  (h2 : t1_0 = x0_slot) →\n  (h3 : t2_0 = (t1_0 + (1 : Int))) →\n  (h4 : x1_slot = t2_0) →\n  (h5 : t3_0 = (decide (x1_slot = (23 : Int)))) →\n  (h6 : (t3_0 = true) ∨ (t3_0 = false)) →\n  (h7 : (t3_0 = true) → (x2_slot = (0 : Int))) →\n  (h8 : (t3_0 = true) → (x3_slot = x2_slot)) →\n  (h9 : (t3_0 = false) → (x3_slot = x1_slot)) →\n  (h10 : t4_0 = x0_index) →\n  (h11 : t5_0 = (t4_0 + (1 : Int))) →\n  (h12 : x1_index = t5_0) →\n  x3_slot = ((x0_ring.f_offset + x1_index) % (23 : Int))'

definitions=$ring_defs
defs=$(printf '%s' "$definitions" | tagged definitions)
mode="archive-replay-v73"
relation "$ring_step" recursive '[[1]]'
test_archive prior-ring 1
mode="archive-replay-v74"
test_archive ring 0
ring_alternate=$(printf '%s' "$ring_step" | sed 's/(23 : Int)/(1 : Int)/g')
relation "$ring_alternate" recursive '[[1]]'
test_archive single-slot-ring 0
for edit in 's/(23 : Int)/(0 : Int)/g' 's/(23 : Int)/(67108865 : Int)/g' \
    's/(23 : Int)/(22 : Int)/' 's/(x1_slot = (23 : Int))/(x1_slot = (22 : Int))/' \
    's/t4_0 + (1 : Int)/t4_0 + (2 : Int)/' 's/t1_0 + (1 : Int)/t1_0 + (0 : Int)/' \
    's/x3_slot = x1_slot/x3_slot = x2_slot/' 's/x2_slot = (0 : Int)/x2_slot = (1 : Int)/' \
    's/x0_ring.f_offset + x1_index/x0_ring.f_capacity + x1_index/' \
    's/x0_ring.f_offset + x1_index/x0_ring.f_offset + x0_index/' \
    's/t3_0 = false) →/t3_0 = true) →/' 's/t3_0 : Bool/t3_0 : Int/'; do
    ring_bad=$(printf '%s' "$ring_step" | sed "$edit")
    [ "$ring_bad" != "$ring_step" ]
    relation "$ring_bad" recursive '[[1]]'
    test_archive wrong-ring-transition 1
done
for w in '[[0]]' '[[1,0]]' '[[1],[1]]' '[[-1]]'; do
    relation "$ring_step" recursive "$w"
    test_archive bad-ring-proof 1
done
definitions="$(printf '%s' "$ring_defs" | sed 's/f_offset : Int/f_offset : Bool/')
"
defs=$(printf '%s' "$definitions" | tagged definitions)
relation "$ring_step" recursive '[[1]]'
test_archive wrong-ring-offset 1
echo 'Counter rollover and witness controls passed.'

# At loop entry the empty digit interval still has an arbitrary offset.
# The two focused arithmetic rows keep their common zero column.
empty_defs='namespace MakotoPkg

def m_chunk.sf_wrote (x0_before : List Int) (x0_after : List Int) (x0_base : Int) (x0_next : Int) : Prop :=
  ((((0 : Int) ≤ x0_base) ∧ ((x0_base ≤ x0_next) ∧ (x0_next ≤ (Makoto.Seq.len x0_after)))) ∧ ((Makoto.Seq.len x0_before) = (Makoto.Seq.len x0_after))) ∧ (∀ b4_i : Int, (((0 : Int) ≤ b4_i) ∧ (b4_i < (Makoto.Seq.len x0_before))) → (((b4_i < x0_base) ∨ (b4_i ≥ x0_next)) → ((Makoto.Seq.get x0_after b4_i) = (Makoto.Seq.get x0_before b4_i))))

def m_chunk.sf_valid (x0_bytes : List Int) (x0_base : Int) (x0_n : Int) (x0_radix : Int) (x0_marker : Int) (x0_value : Int) : Prop :=
  @dite Prop ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_bytes)) → (((0 : Int) ≤ (Makoto.Seq.get x0_bytes w0)) ∧ ((Makoto.Seq.get x0_bytes w0) ≤ (255 : Int))))) ∧ ((((x0_radix > (0 : Int)) ∧ (x0_n ≥ (0 : Int))) ∧ ((0 : Int) ≤ x0_base)) ∧ ((x0_base + x0_n) ≤ (Makoto.Seq.len x0_bytes)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_n = (0 : Int) then True else (if c2 : (Makoto.Seq.get x0_bytes x0_base) = (x0_marker + (x0_value % x0_radix)) then (MakotoPkg.m_chunk.sf_valid x0_bytes (x0_base + (1 : Int)) (x0_n - (1 : Int)) x0_radix x0_marker (x0_value / x0_radix)) else False)) (fun g0 => False)
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_chunk.sf_groups (x0_value : Int) : Int :=
  if g0 : x0_value ≥ (0 : Int) then (if c1 : x0_value < (128 : Int) then (1 : Int) else ((1 : Int) + (MakotoPkg.m_chunk.sf_groups (x0_value / (128 : Int))))) else (0 : Int)
termination_by (x0_value + (1 : Int)).toNat
decreasing_by makoto_decreasing

end MakotoPkg
'
empty_put='∀ (x0_buffer : List Int) (x0_base : Int) (x0_varint : Bool) (x0_value : Int) (cr0 : Int) (t0_0 : Int) (x0_n : Int) (t1_0 : Int) (cr3 : Bool) (t2_0 : Bool) (t3_0 : Bool) (t5_0 : Bool) (x0_pos : Int) (x0_rest : Int),\n  (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_buffer)) ∧ (((Makoto.Seq.len x0_buffer) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_buffer)) → (((0 : Int) ≤ (Makoto.Seq.get x0_buffer w0)) ∧ ((Makoto.Seq.get x0_buffer w0) ≤ (255 : Int))))))) →\n  (h2 : ((0 : Int) ≤ x0_base) ∧ (x0_base ≤ (18446744073709551615 : Int))) →\n  (h3 : ((0 : Int) ≤ x0_value) ∧ (x0_value ≤ (18446744073709551615 : Int))) →\n  (h4 : ((0 : Int) ≤ cr0) ∧ (cr0 ≤ (18446744073709551615 : Int))) →\n  (h5 : ((1 : Int) ≤ cr0) ∧ (cr0 ≤ (10 : Int))) →\n  (h6 : cr0 = (if x0_varint = true then (MakotoPkg.m_chunk.sf_groups x0_value) else (8 : Int))) →\n  (h7 : t0_0 = cr0) →\n  (h8 : x0_n = t0_0) →\n  (h9 : ((0 : Int) ≤ x0_n) ∧ (x0_n ≤ (18446744073709551615 : Int))) →\n  (h10 : t1_0 = (Makoto.Seq.len x0_buffer)) →\n  (h11 : ((0 : Int) ≤ t1_0) ∧ (t1_0 ≤ (18446744073709551615 : Int))) →\n  (h12 : (cr3 = true) ↔ ((x0_base + x0_n) ≤ t1_0)) →\n  (h13 : t2_0 = cr3) →\n  (h14 : t3_0 = (!t2_0)) →\n  (h15 : t3_0 = false) →\n  (h16 : t5_0 = (!x0_varint)) →\n  (h17 : t5_0 = false) →\n  (h18 : x0_pos = x0_base) →\n  (h19 : ((0 : Int) ≤ x0_pos) ∧ (x0_pos ≤ (18446744073709551615 : Int))) →\n  (h20 : x0_rest = x0_value) →\n  (h21 : ((0 : Int) ≤ x0_rest) ∧ (x0_rest ≤ (18446744073709551615 : Int))) →\n  (h22 : (x0_base ≤ x0_pos) ∧ (x0_pos < (x0_base + x0_n))) →\n  (h23 : (x0_pos + (MakotoPkg.m_chunk.sf_groups x0_rest)) = (x0_base + x0_n)) →\n  (h24 : MakotoPkg.m_chunk.sf_wrote x0_buffer x0_buffer x0_base x0_pos) →\n  MakotoPkg.m_chunk.sf_valid x0_buffer x0_base (x0_pos - x0_base) (128 : Int) (128 : Int) x0_value'
empty_get='∀ (x0_bytes : List Int) (x0_base : Int) (x0_end : Int) (x0_varint : Bool) (t0_0 : Bool) (t2_0 : Int) (t3_0 : Bool) (t4_0 : Bool) (t5_0 : Bool) (t4_1 : Bool) (t4_2 : Bool) (x0_pos : Int) (x0_shift : Int) (x0_value : Int),\n  (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_bytes)) ∧ (((Makoto.Seq.len x0_bytes) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_bytes)) → (((0 : Int) ≤ (Makoto.Seq.get x0_bytes w0)) ∧ ((Makoto.Seq.get x0_bytes w0) ≤ (255 : Int))))))) →\n  (h2 : ((0 : Int) ≤ x0_base) ∧ (x0_base ≤ (18446744073709551615 : Int))) →\n  (h3 : ((0 : Int) ≤ x0_end) ∧ (x0_end ≤ (18446744073709551615 : Int))) →\n  (h4 : t0_0 = (!x0_varint)) →\n  (h5 : t0_0 = false) →\n  (h6 : t2_0 = (Makoto.Seq.len x0_bytes)) →\n  (h7 : ((0 : Int) ≤ t2_0) ∧ (t2_0 ≤ (18446744073709551615 : Int))) →\n  (h8 : t3_0 = (decide (x0_end > t2_0))) →\n  (h9 : (t3_0 = true) ∨ (t3_0 = false)) →\n  (h10 : (t3_0 = true) → (t4_0 = true)) →\n  (h11 : (t3_0 = false) → (t5_0 = (decide (x0_base > x0_end)))) →\n  (h12 : (t3_0 = false) → (t4_1 = t5_0)) →\n  (h13 : (t3_0 = true) → (t4_2 = t4_0)) →\n  (h14 : (t3_0 = false) → (t4_2 = t4_1)) →\n  (h15 : t4_2 = false) →\n  (h16 : x0_pos = x0_base) →\n  (h17 : ((0 : Int) ≤ x0_pos) ∧ (x0_pos ≤ (18446744073709551615 : Int))) →\n  (h18 : x0_shift = (0 : Int)) →\n  (h19 : ((0 : Int) ≤ x0_shift) ∧ (x0_shift ≤ (4294967295 : Int))) →\n  (h20 : x0_value = (0 : Int)) →\n  (h21 : ((0 : Int) ≤ x0_value) ∧ (x0_value ≤ (18446744073709551615 : Int))) →\n  (h22 : (x0_base ≤ x0_pos) ∧ (x0_pos ≤ x0_end)) →\n  (h23 : x0_shift = ((x0_pos - x0_base) * (7 : Int))) →\n  (h24 : x0_shift ≤ (63 : Int)) →\n  MakotoPkg.m_chunk.sf_valid x0_bytes x0_base (x0_pos - x0_base) (128 : Int) (128 : Int) x0_value'

definitions=$empty_defs
defs=$(printf '%s' "$definitions" | tagged definitions)
empty_rows='[[1],[1],[1]]'
mode="archive-replay-v74"
relation "$empty_put" recursive "$empty_rows"
test_archive prior-empty-digits 1
mode="archive-replay-v75"
test_archive initial-writer 0
relation "$empty_get" recursive "$empty_rows"
test_archive initial-reader 0
relation "$empty_get" recursive_core "$empty_rows"
test_archive wrong-empty-rule 1
for w in '[[1]]' '[[1],[1]]' '[[1],[1],[1],[1]]' '[[0],[1],[1]]' '[[1],[0],[1]]' '[[1],[1],[0]]' '[[1],[1,0],[1]]'; do
    relation "$empty_put" recursive "$w"
    test_archive invalid-digit-weights 1
done
empty_change() {
    modified=$(printf '%s' "$1" | sed "$2")
    [ "$modified" != "$1" ]
    relation "$modified" recursive "$empty_rows"
    test_archive invalid-digit-interval 1
}
for edit in 's/x0_pos = x0_base/x0_pos = (x0_base + (1 : Int))/' 's/x0_pos - x0_base/x0_base - x0_pos/g' \
    's/(128 : Int)/(0 : Int)/g' 's/(x0_pos - x0_base)/(1 : Int)/g'; do
    empty_change "$empty_put" "$edit"
    empty_change "$empty_get" "$edit"
done
empty_change "$empty_get" 's/x0_shift = (0 : Int)/x0_shift = (1 : Int)/'
empty_change "$empty_get" 's/x0_end > t2_0/x0_end < t2_0/'
empty_change "$empty_put" 's/x0_base + x0_n/x0_base - x0_n/g'
empty_change "$empty_put" 's/t3_0 = false/t3_0 = true/'
for edit in 's/then True else/then False else/' 's/x0_radix > (0 : Int)/x0_radix > (128 : Int)/' \
    's/x0_n - (1 : Int)/x0_n - (2 : Int)/' 's/x0_base + x0_n/x0_base + x0_marker/'; do
    definitions=$(printf '%s' "$empty_defs" | sed "$edit")
    definitions="$definitions
"
    [ "$definitions" != "$empty_defs" ]
    defs=$(printf '%s' "$definitions" | tagged definitions)
    relation "$empty_get" recursive "$empty_rows"
    test_archive wrong-digit-recurrence 1
done
echo 'Entry recurrence, nonnegative difference and residual column controls passed.'

# The opaque callback in this demonstration is an identity operation.
# Check both batch widths at initialization and after a guarded update.
batch_defs='namespace MakotoPkg

structure m_ring.T_Queue where
  f_state : List Int
  f_block : List Int
  f_bytes : Int
deriving DecidableEq

inductive m_batching.T_Mode where
  | v_Default | v_Other | v_Other_224 | v_Other_256
deriving DecidableEq

structure m_batching.T_Staged where
  f_algorithm : MakotoPkg.m_batching.T_Mode
  f_state : List Int
  f_block : List Int
  f_low : Int
  f_high : Int
deriving DecidableEq

def m_ring.sf_apply (x0_seed : List Int) (x0_block : List Int) : List Int :=
  x0_seed

def m_ring.sf_feed (x0_origin : MakotoPkg.m_ring.T_Queue) (x0_input : List Int) (x0_n : Int) : MakotoPkg.m_ring.T_Queue :=
  @dite MakotoPkg.m_ring.T_Queue ((((((Makoto.Seq.len x0_origin.f_state) = (8 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (8 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_origin.f_state w0)) ∧ ((Makoto.Seq.get x0_origin.f_state w0) ≤ (4294967295 : Int)))))) ∧ ((((Makoto.Seq.len x0_origin.f_block) = (64 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (64 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_origin.f_block w0)) ∧ ((Makoto.Seq.get x0_origin.f_block w0) ≤ (255 : Int)))))) ∧ (((0 : Int) ≤ x0_origin.f_bytes) ∧ (x0_origin.f_bytes ≤ (18446744073709551615 : Int))))) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_input)) → (((0 : Int) ≤ (Makoto.Seq.get x0_input w0)) ∧ ((Makoto.Seq.get x0_input w0) ≤ (255 : Int)))))) ∧ (((0 : Int) ≤ x0_n) ∧ (x0_n ≤ (Makoto.Seq.len x0_input)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_n = (0 : Int) then x0_origin else (let b3_prev : MakotoPkg.m_ring.T_Queue := MakotoPkg.m_ring.sf_feed x0_origin x0_input (x0_n - (1 : Int)); let b4_used : Int := ((x0_origin.f_bytes + x0_n) - (1 : Int)) % (64 : Int); let b5_block : List Int := Makoto.Seq.update b3_prev.f_block b4_used (Makoto.Seq.get x0_input (x0_n - (1 : Int))); let b6_state : List Int := if c2 : b4_used = (63 : Int) then (MakotoPkg.m_ring.sf_apply b3_prev.f_state b5_block) else b3_prev.f_state; ({ f_state := b6_state, f_block := b5_block, f_bytes := x0_origin.f_bytes } : MakotoPkg.m_ring.T_Queue))) (fun g0 => ({ f_state := ([] : List Int), f_block := ([] : List Int), f_bytes := (0 : Int) } : MakotoPkg.m_ring.T_Queue))
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_batching.sf_apply (x0_seed : List Int) (x0_block : List Int) : List Int :=
  x0_seed

def m_batching.sf_feed (x0_origin : MakotoPkg.m_batching.T_Staged) (x0_input : List Int) (x0_n : Int) : MakotoPkg.m_batching.T_Staged :=
  @dite MakotoPkg.m_batching.T_Staged ((((((Makoto.Seq.len x0_origin.f_state) = (8 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (8 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_origin.f_state w0)) ∧ ((Makoto.Seq.get x0_origin.f_state w0) ≤ (18446744073709551615 : Int)))))) ∧ ((((Makoto.Seq.len x0_origin.f_block) = (128 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (128 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_origin.f_block w0)) ∧ ((Makoto.Seq.get x0_origin.f_block w0) ≤ (255 : Int)))))) ∧ ((((0 : Int) ≤ x0_origin.f_low) ∧ (x0_origin.f_low ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ x0_origin.f_high) ∧ (x0_origin.f_high ≤ (18446744073709551615 : Int)))))) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_input)) → (((0 : Int) ≤ (Makoto.Seq.get x0_input w0)) ∧ ((Makoto.Seq.get x0_input w0) ≤ (255 : Int)))))) ∧ (((0 : Int) ≤ x0_n) ∧ (x0_n ≤ (Makoto.Seq.len x0_input)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_n = (0 : Int) then x0_origin else (let b3_prev : MakotoPkg.m_batching.T_Staged := MakotoPkg.m_batching.sf_feed x0_origin x0_input (x0_n - (1 : Int)); let b4_used : Int := ((x0_origin.f_low + x0_n) - (1 : Int)) % (128 : Int); let b5_block : List Int := Makoto.Seq.update b3_prev.f_block b4_used (Makoto.Seq.get x0_input (x0_n - (1 : Int))); let b6_state : List Int := if c2 : b4_used = (127 : Int) then (MakotoPkg.m_batching.sf_apply b3_prev.f_state b5_block) else b3_prev.f_state; ({ f_algorithm := x0_origin.f_algorithm, f_state := b6_state, f_block := b5_block, f_low := x0_origin.f_low, f_high := x0_origin.f_high } : MakotoPkg.m_batching.T_Staged))) (fun g0 => ({ f_algorithm := MakotoPkg.m_batching.T_Mode.v_Default, f_state := ([] : List Int), f_block := ([] : List Int), f_low := (0 : Int), f_high := (0 : Int) } : MakotoPkg.m_batching.T_Staged))
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

end MakotoPkg
'
batch_start='∀ (x0_initial : MakotoPkg.m_ring.T_Queue) (x0_items : List Int) (x0_state : List Int) (x0_block : List Int) (t0_0 : Int) (t1_0 : Int) (x0_used : Int) (x0_i : Int),\n  (h1 : (((Makoto.Seq.len x0_initial.f_state) = (8 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (8 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_initial.f_state w0)) ∧ ((Makoto.Seq.get x0_initial.f_state w0) ≤ (4294967295 : Int)))))) ∧ ((((Makoto.Seq.len x0_initial.f_block) = (64 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (64 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_initial.f_block w0)) ∧ ((Makoto.Seq.get x0_initial.f_block w0) ≤ (255 : Int)))))) ∧ (((0 : Int) ≤ x0_initial.f_bytes) ∧ (x0_initial.f_bytes ≤ (18446744073709551615 : Int))))) →\n  (h2 : ((0 : Int) ≤ (Makoto.Seq.len x0_items)) ∧ (((Makoto.Seq.len x0_items) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_items)) → (((0 : Int) ≤ (Makoto.Seq.get x0_items w0)) ∧ ((Makoto.Seq.get x0_items w0) ≤ (255 : Int))))))) →\n  (h3 : x0_state = x0_initial.f_state) →\n  (h4 : ((Makoto.Seq.len x0_state) = (8 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (8 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_state w0)) ∧ ((Makoto.Seq.get x0_state w0) ≤ (4294967295 : Int)))))) →\n  (h5 : x0_block = x0_initial.f_block) →\n  (h6 : ((Makoto.Seq.len x0_block) = (64 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (64 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_block w0)) ∧ ((Makoto.Seq.get x0_block w0) ≤ (255 : Int)))))) →\n  (h7 : t0_0 = x0_initial.f_bytes) →\n  (h8 : ((0 : Int) ≤ t0_0) ∧ (t0_0 ≤ (18446744073709551615 : Int))) →\n  (h9 : t1_0 = (t0_0 % (64 : Int))) →\n  (h10 : ((0 : Int) ≤ t1_0) ∧ (t1_0 ≤ (18446744073709551615 : Int))) →\n  (h11 : x0_used = t1_0) →\n  (h12 : ((0 : Int) ≤ x0_used) ∧ (x0_used ≤ (18446744073709551615 : Int))) →\n  (h13 : x0_i = (0 : Int)) →\n  (h14 : ((0 : Int) ≤ x0_i) ∧ (x0_i ≤ (18446744073709551615 : Int))) →\n  (h15 : (x0_i ≤ (Makoto.Seq.len x0_items)) ∧ (x0_used < (64 : Int))) →\n  (h16 : x0_used = ((x0_initial.f_bytes + x0_i) % (64 : Int))) →\n  ({ f_state := x0_state, f_block := x0_block, f_bytes := x0_initial.f_bytes } : MakotoPkg.m_ring.T_Queue) = (MakotoPkg.m_ring.sf_feed x0_initial x0_items x0_i)'
batch_wide='∀ (x0_initial : MakotoPkg.m_batching.T_Staged) (x0_items : List Int) (x0_length : Int) (t0_0 : Int) (t1_0 : Bool) (x0_state : List Int) (x0_block : List Int) (t2_0 : Int) (t3_0 : Int) (x0_used : Int) (x0_i : Int),\n  (h1 : (((Makoto.Seq.len x0_initial.f_state) = (8 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (8 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_initial.f_state w0)) ∧ ((Makoto.Seq.get x0_initial.f_state w0) ≤ (18446744073709551615 : Int)))))) ∧ ((((Makoto.Seq.len x0_initial.f_block) = (128 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (128 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_initial.f_block w0)) ∧ ((Makoto.Seq.get x0_initial.f_block w0) ≤ (255 : Int)))))) ∧ ((((0 : Int) ≤ x0_initial.f_low) ∧ (x0_initial.f_low ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ x0_initial.f_high) ∧ (x0_initial.f_high ≤ (18446744073709551615 : Int)))))) →\n  (h2 : ((0 : Int) ≤ (Makoto.Seq.len x0_items)) ∧ (((Makoto.Seq.len x0_items) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_items)) → (((0 : Int) ≤ (Makoto.Seq.get x0_items w0)) ∧ ((Makoto.Seq.get x0_items w0) ≤ (255 : Int))))))) →\n  (h3 : ((0 : Int) ≤ x0_length) ∧ (x0_length ≤ (18446744073709551615 : Int))) →\n  (h4 : t0_0 = (Makoto.Seq.len x0_items)) →\n  (h5 : ((0 : Int) ≤ t0_0) ∧ (t0_0 ≤ (18446744073709551615 : Int))) →\n  (h6 : t1_0 = (decide (x0_length > t0_0))) →\n  (h7 : t1_0 = false) →\n  (h8 : x0_state = x0_initial.f_state) →\n  (h9 : ((Makoto.Seq.len x0_state) = (8 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (8 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_state w0)) ∧ ((Makoto.Seq.get x0_state w0) ≤ (18446744073709551615 : Int)))))) →\n  (h10 : x0_block = x0_initial.f_block) →\n  (h11 : ((Makoto.Seq.len x0_block) = (128 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (128 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_block w0)) ∧ ((Makoto.Seq.get x0_block w0) ≤ (255 : Int)))))) →\n  (h12 : t2_0 = x0_initial.f_low) →\n  (h13 : ((0 : Int) ≤ t2_0) ∧ (t2_0 ≤ (18446744073709551615 : Int))) →\n  (h14 : t3_0 = (t2_0 % (128 : Int))) →\n  (h15 : ((0 : Int) ≤ t3_0) ∧ (t3_0 ≤ (18446744073709551615 : Int))) →\n  (h16 : x0_used = t3_0) →\n  (h17 : ((0 : Int) ≤ x0_used) ∧ (x0_used ≤ (18446744073709551615 : Int))) →\n  (h18 : x0_i = (0 : Int)) →\n  (h19 : ((0 : Int) ≤ x0_i) ∧ (x0_i ≤ (18446744073709551615 : Int))) →\n  (h20 : (x0_i ≤ x0_length) ∧ (x0_used < (128 : Int))) →\n  (h21 : x0_used = ((x0_initial.f_low + x0_i) % (128 : Int))) →\n  ({ f_algorithm := x0_initial.f_algorithm, f_state := x0_state, f_block := x0_block, f_low := x0_initial.f_low, f_high := x0_initial.f_high } : MakotoPkg.m_batching.T_Staged) = (MakotoPkg.m_batching.sf_feed x0_initial x0_items x0_i)'
batch_next='∀ (x0_initial : MakotoPkg.m_ring.T_Queue) (x0_items : List Int) (x0_state : List Int) (x0_block : List Int) (t0_0 : Int) (t1_0 : Int) (x0_used : Int) (x0_i : Int) (x1_state : List Int) (x1_block : List Int) (x1_used : Int) (x1_i : Int) (t2_0 : Int) (t3_0 : Bool) (t4_0 : Int) (t5_0 : Int) (t6_0 : Int) (x2_block : List Int) (t7_0 : Int) (t8_0 : Int) (x2_used : Int) (t9_0 : Bool) (cw18_0 : List Int) (x2_state : List Int) (x3_used : Int) (x3_state : List Int) (x4_used : Int) (t10_0 : Int) (t11_0 : Int) (x2_i : Int),\n  (h1 : (((Makoto.Seq.len x0_initial.f_state) = (8 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (8 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_initial.f_state w0)) ∧ ((Makoto.Seq.get x0_initial.f_state w0) ≤ (4294967295 : Int)))))) ∧ ((((Makoto.Seq.len x0_initial.f_block) = (64 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (64 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_initial.f_block w0)) ∧ ((Makoto.Seq.get x0_initial.f_block w0) ≤ (255 : Int)))))) ∧ (((0 : Int) ≤ x0_initial.f_bytes) ∧ (x0_initial.f_bytes ≤ (18446744073709551615 : Int))))) →\n  (h2 : ((0 : Int) ≤ (Makoto.Seq.len x0_items)) ∧ (((Makoto.Seq.len x0_items) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_items)) → (((0 : Int) ≤ (Makoto.Seq.get x0_items w0)) ∧ ((Makoto.Seq.get x0_items w0) ≤ (255 : Int))))))) →\n  (h3 : x0_state = x0_initial.f_state) →\n  (h4 : ((Makoto.Seq.len x0_state) = (8 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (8 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_state w0)) ∧ ((Makoto.Seq.get x0_state w0) ≤ (4294967295 : Int)))))) →\n  (h5 : x0_block = x0_initial.f_block) →\n  (h6 : ((Makoto.Seq.len x0_block) = (64 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (64 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_block w0)) ∧ ((Makoto.Seq.get x0_block w0) ≤ (255 : Int)))))) →\n  (h7 : t0_0 = x0_initial.f_bytes) →\n  (h8 : ((0 : Int) ≤ t0_0) ∧ (t0_0 ≤ (18446744073709551615 : Int))) →\n  (h9 : t1_0 = (t0_0 % (64 : Int))) →\n  (h10 : ((0 : Int) ≤ t1_0) ∧ (t1_0 ≤ (18446744073709551615 : Int))) →\n  (h11 : x0_used = t1_0) →\n  (h12 : ((0 : Int) ≤ x0_used) ∧ (x0_used ≤ (18446744073709551615 : Int))) →\n  (h13 : x0_i = (0 : Int)) →\n  (h14 : ((0 : Int) ≤ x0_i) ∧ (x0_i ≤ (18446744073709551615 : Int))) →\n  (h15 : ((Makoto.Seq.len x1_state) = (8 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (8 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x1_state w0)) ∧ ((Makoto.Seq.get x1_state w0) ≤ (4294967295 : Int)))))) →\n  (h16 : ((Makoto.Seq.len x1_block) = (64 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (64 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x1_block w0)) ∧ ((Makoto.Seq.get x1_block w0) ≤ (255 : Int)))))) →\n  (h17 : ((0 : Int) ≤ x1_used) ∧ (x1_used ≤ (18446744073709551615 : Int))) →\n  (h18 : ((0 : Int) ≤ x1_i) ∧ (x1_i ≤ (18446744073709551615 : Int))) →\n  (h19 : (x1_i ≤ (Makoto.Seq.len x0_items)) ∧ (x1_used < (64 : Int))) →\n  (h20 : x1_used = ((x0_initial.f_bytes + x1_i) % (64 : Int))) →\n  (h21 : ({ f_state := x1_state, f_block := x1_block, f_bytes := x0_initial.f_bytes } : MakotoPkg.m_ring.T_Queue) = (MakotoPkg.m_ring.sf_feed x0_initial x0_items x1_i)) →\n  (h22 : t2_0 = (Makoto.Seq.len x0_items)) →\n  (h23 : ((0 : Int) ≤ t2_0) ∧ (t2_0 ≤ (18446744073709551615 : Int))) →\n  (h24 : t3_0 = (decide (x1_i < t2_0))) →\n  (h25 : t3_0 = true) →\n  (h26 : t4_0 = x1_used) →\n  (h27 : ((0 : Int) ≤ t4_0) ∧ (t4_0 ≤ (18446744073709551615 : Int))) →\n  (h28 : t4_0 < (Makoto.Seq.len x1_block)) →\n  (h29 : t5_0 = x1_i) →\n  (h30 : ((0 : Int) ≤ t5_0) ∧ (t5_0 ≤ (18446744073709551615 : Int))) →\n  (h31 : t5_0 < (Makoto.Seq.len x0_items)) →\n  (h32 : t6_0 = (Makoto.Seq.get x0_items t5_0)) →\n  (h33 : ((0 : Int) ≤ t6_0) ∧ (t6_0 ≤ (255 : Int))) →\n  (h34 : x2_block = (Makoto.Seq.update x1_block t4_0 t6_0)) →\n  (h35 : ((Makoto.Seq.len x2_block) = (64 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (64 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x2_block w0)) ∧ ((Makoto.Seq.get x2_block w0) ≤ (255 : Int)))))) →\n  (h36 : t7_0 = x1_used) →\n  (h37 : ((0 : Int) ≤ t7_0) ∧ (t7_0 ≤ (18446744073709551615 : Int))) →\n  (h38 : t8_0 = (t7_0 + (1 : Int))) →\n  (h39 : ((0 : Int) ≤ t8_0) ∧ (t8_0 ≤ (18446744073709551615 : Int))) →\n  (h40 : x2_used = t8_0) →\n  (h41 : ((0 : Int) ≤ x2_used) ∧ (x2_used ≤ (18446744073709551615 : Int))) →\n  (h42 : t9_0 = (decide (x2_used = (64 : Int)))) →\n  (h43 : (t9_0 = true) ∨ (t9_0 = false)) →\n  (h44 : (t9_0 = true) → (((Makoto.Seq.len cw18_0) = (8 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (8 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get cw18_0 w0)) ∧ ((Makoto.Seq.get cw18_0 w0) ≤ (4294967295 : Int))))))) →\n  (h45 : (t9_0 = true) → ((Makoto.Seq.len cw18_0) = (Makoto.Seq.len x1_state))) →\n  (h46 : (t9_0 = true) → (cw18_0 = (MakotoPkg.m_ring.sf_apply x1_state x2_block))) →\n  (h47 : (t9_0 = true) → (x2_state = cw18_0)) →\n  (h48 : (t9_0 = true) → (x3_used = (0 : Int))) →\n  (h49 : (t9_0 = true) → (((0 : Int) ≤ x3_used) ∧ (x3_used ≤ (18446744073709551615 : Int)))) →\n  (h50 : (t9_0 = true) → (x3_state = x2_state)) →\n  (h51 : (t9_0 = false) → (x3_state = x1_state)) →\n  (h52 : (t9_0 = true) → (x4_used = x3_used)) →\n  (h53 : (t9_0 = false) → (x4_used = x2_used)) →\n  (h54 : t10_0 = x1_i) →\n  (h55 : ((0 : Int) ≤ t10_0) ∧ (t10_0 ≤ (18446744073709551615 : Int))) →\n  (h56 : t11_0 = (t10_0 + (1 : Int))) →\n  (h57 : ((0 : Int) ≤ t11_0) ∧ (t11_0 ≤ (18446744073709551615 : Int))) →\n  (h58 : x2_i = t11_0) →\n  (h59 : ((0 : Int) ≤ x2_i) ∧ (x2_i ≤ (18446744073709551615 : Int))) →\n  (h60 : (x2_i ≤ (Makoto.Seq.len x0_items)) ∧ (x4_used < (64 : Int))) →\n  (h61 : x4_used = ((x0_initial.f_bytes + x2_i) % (64 : Int))) →\n  ({ f_state := x3_state, f_block := x2_block, f_bytes := x0_initial.f_bytes } : MakotoPkg.m_ring.T_Queue) = (MakotoPkg.m_ring.sf_feed x0_initial x0_items x2_i)'
batch_more='∀ (x0_initial : MakotoPkg.m_batching.T_Staged) (x0_items : List Int) (x0_length : Int) (t0_0 : Int) (t1_0 : Bool) (x0_state : List Int) (x0_block : List Int) (t2_0 : Int) (t3_0 : Int) (x0_used : Int) (x0_i : Int) (x1_state : List Int) (x1_block : List Int) (x1_used : Int) (x1_i : Int) (t4_0 : Bool) (t5_0 : Int) (t6_0 : Int) (t7_0 : Int) (x2_block : List Int) (t8_0 : Int) (t9_0 : Int) (x2_used : Int) (t10_0 : Bool) (cw21_0 : List Int) (x2_state : List Int) (x3_used : Int) (x3_state : List Int) (x4_used : Int) (t11_0 : Int) (t12_0 : Int) (x2_i : Int),\n  (h1 : (((Makoto.Seq.len x0_initial.f_state) = (8 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (8 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_initial.f_state w0)) ∧ ((Makoto.Seq.get x0_initial.f_state w0) ≤ (18446744073709551615 : Int)))))) ∧ ((((Makoto.Seq.len x0_initial.f_block) = (128 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (128 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_initial.f_block w0)) ∧ ((Makoto.Seq.get x0_initial.f_block w0) ≤ (255 : Int)))))) ∧ ((((0 : Int) ≤ x0_initial.f_low) ∧ (x0_initial.f_low ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ x0_initial.f_high) ∧ (x0_initial.f_high ≤ (18446744073709551615 : Int)))))) →\n  (h2 : ((0 : Int) ≤ (Makoto.Seq.len x0_items)) ∧ (((Makoto.Seq.len x0_items) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_items)) → (((0 : Int) ≤ (Makoto.Seq.get x0_items w0)) ∧ ((Makoto.Seq.get x0_items w0) ≤ (255 : Int))))))) →\n  (h3 : ((0 : Int) ≤ x0_length) ∧ (x0_length ≤ (18446744073709551615 : Int))) →\n  (h4 : t0_0 = (Makoto.Seq.len x0_items)) →\n  (h5 : ((0 : Int) ≤ t0_0) ∧ (t0_0 ≤ (18446744073709551615 : Int))) →\n  (h6 : t1_0 = (decide (x0_length > t0_0))) →\n  (h7 : t1_0 = false) →\n  (h8 : x0_state = x0_initial.f_state) →\n  (h9 : ((Makoto.Seq.len x0_state) = (8 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (8 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_state w0)) ∧ ((Makoto.Seq.get x0_state w0) ≤ (18446744073709551615 : Int)))))) →\n  (h10 : x0_block = x0_initial.f_block) →\n  (h11 : ((Makoto.Seq.len x0_block) = (128 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (128 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_block w0)) ∧ ((Makoto.Seq.get x0_block w0) ≤ (255 : Int)))))) →\n  (h12 : t2_0 = x0_initial.f_low) →\n  (h13 : ((0 : Int) ≤ t2_0) ∧ (t2_0 ≤ (18446744073709551615 : Int))) →\n  (h14 : t3_0 = (t2_0 % (128 : Int))) →\n  (h15 : ((0 : Int) ≤ t3_0) ∧ (t3_0 ≤ (18446744073709551615 : Int))) →\n  (h16 : x0_used = t3_0) →\n  (h17 : ((0 : Int) ≤ x0_used) ∧ (x0_used ≤ (18446744073709551615 : Int))) →\n  (h18 : x0_i = (0 : Int)) →\n  (h19 : ((0 : Int) ≤ x0_i) ∧ (x0_i ≤ (18446744073709551615 : Int))) →\n  (h20 : ((Makoto.Seq.len x1_state) = (8 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (8 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x1_state w0)) ∧ ((Makoto.Seq.get x1_state w0) ≤ (18446744073709551615 : Int)))))) →\n  (h21 : ((Makoto.Seq.len x1_block) = (128 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (128 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x1_block w0)) ∧ ((Makoto.Seq.get x1_block w0) ≤ (255 : Int)))))) →\n  (h22 : ((0 : Int) ≤ x1_used) ∧ (x1_used ≤ (18446744073709551615 : Int))) →\n  (h23 : ((0 : Int) ≤ x1_i) ∧ (x1_i ≤ (18446744073709551615 : Int))) →\n  (h24 : (x1_i ≤ x0_length) ∧ (x1_used < (128 : Int))) →\n  (h25 : x1_used = ((x0_initial.f_low + x1_i) % (128 : Int))) →\n  (h26 : ({ f_algorithm := x0_initial.f_algorithm, f_state := x1_state, f_block := x1_block, f_low := x0_initial.f_low, f_high := x0_initial.f_high } : MakotoPkg.m_batching.T_Staged) = (MakotoPkg.m_batching.sf_feed x0_initial x0_items x1_i)) →\n  (h27 : t4_0 = (decide (x1_i < x0_length))) →\n  (h28 : t4_0 = true) →\n  (h29 : t5_0 = x1_used) →\n  (h30 : ((0 : Int) ≤ t5_0) ∧ (t5_0 ≤ (18446744073709551615 : Int))) →\n  (h31 : t5_0 < (Makoto.Seq.len x1_block)) →\n  (h32 : t6_0 = x1_i) →\n  (h33 : ((0 : Int) ≤ t6_0) ∧ (t6_0 ≤ (18446744073709551615 : Int))) →\n  (h34 : t6_0 < (Makoto.Seq.len x0_items)) →\n  (h35 : t7_0 = (Makoto.Seq.get x0_items t6_0)) →\n  (h36 : ((0 : Int) ≤ t7_0) ∧ (t7_0 ≤ (255 : Int))) →\n  (h37 : x2_block = (Makoto.Seq.update x1_block t5_0 t7_0)) →\n  (h38 : ((Makoto.Seq.len x2_block) = (128 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (128 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x2_block w0)) ∧ ((Makoto.Seq.get x2_block w0) ≤ (255 : Int)))))) →\n  (h39 : t8_0 = x1_used) →\n  (h40 : ((0 : Int) ≤ t8_0) ∧ (t8_0 ≤ (18446744073709551615 : Int))) →\n  (h41 : t9_0 = (t8_0 + (1 : Int))) →\n  (h42 : ((0 : Int) ≤ t9_0) ∧ (t9_0 ≤ (18446744073709551615 : Int))) →\n  (h43 : x2_used = t9_0) →\n  (h44 : ((0 : Int) ≤ x2_used) ∧ (x2_used ≤ (18446744073709551615 : Int))) →\n  (h45 : t10_0 = (decide (x2_used = (128 : Int)))) →\n  (h46 : (t10_0 = true) ∨ (t10_0 = false)) →\n  (h47 : (t10_0 = true) → (((Makoto.Seq.len cw21_0) = (8 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (8 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get cw21_0 w0)) ∧ ((Makoto.Seq.get cw21_0 w0) ≤ (18446744073709551615 : Int))))))) →\n  (h48 : (t10_0 = true) → ((Makoto.Seq.len cw21_0) = (Makoto.Seq.len x1_state))) →\n  (h49 : (t10_0 = true) → (cw21_0 = (MakotoPkg.m_batching.sf_apply x1_state x2_block))) →\n  (h50 : (t10_0 = true) → (x2_state = cw21_0)) →\n  (h51 : (t10_0 = true) → (x3_used = (0 : Int))) →\n  (h52 : (t10_0 = true) → (((0 : Int) ≤ x3_used) ∧ (x3_used ≤ (18446744073709551615 : Int)))) →\n  (h53 : (t10_0 = true) → (x3_state = x2_state)) →\n  (h54 : (t10_0 = false) → (x3_state = x1_state)) →\n  (h55 : (t10_0 = true) → (x4_used = x3_used)) →\n  (h56 : (t10_0 = false) → (x4_used = x2_used)) →\n  (h57 : t11_0 = x1_i) →\n  (h58 : ((0 : Int) ≤ t11_0) ∧ (t11_0 ≤ (18446744073709551615 : Int))) →\n  (h59 : t12_0 = (t11_0 + (1 : Int))) →\n  (h60 : ((0 : Int) ≤ t12_0) ∧ (t12_0 ≤ (18446744073709551615 : Int))) →\n  (h61 : x2_i = t12_0) →\n  (h62 : ((0 : Int) ≤ x2_i) ∧ (x2_i ≤ (18446744073709551615 : Int))) →\n  (h63 : (x2_i ≤ x0_length) ∧ (x4_used < (128 : Int))) →\n  (h64 : x4_used = ((x0_initial.f_low + x2_i) % (128 : Int))) →\n  ({ f_algorithm := x0_initial.f_algorithm, f_state := x3_state, f_block := x2_block, f_low := x0_initial.f_low, f_high := x0_initial.f_high } : MakotoPkg.m_batching.T_Staged) = (MakotoPkg.m_batching.sf_feed x0_initial x0_items x2_i)'

definitions=$batch_defs
defs=$(printf '%s' "$definitions" | tagged definitions)
mode="archive-replay-v75"
relation "$batch_start" recursive '[[1]]'
test_archive prior-batch-state 1
mode="archive-replay-v76"
test_archive batch-state 0
for source in "$batch_wide" "$batch_next" "$batch_more"; do
    relation "$source" recursive '[[1]]'
    test_archive batch-transition 0
done
for w in '[[0]]' '[[1,0]]' '[[1],[1]]' '[[-1]]'; do
    relation "$batch_more" recursive "$w"
    test_archive invalid-transition-weight 1
done
batch_change() {
    modified=$(printf '%s' "$1" | sed "$2")
    [ "$modified" != "$1" ]
    relation "$modified" recursive '[[1]]'
    test_archive changed-state-fold 1
}
for edit in 's/x0_i = (0 : Int)/x0_i = (1 : Int)/' 's/x0_state = x0_initial.f_state/x0_state = x0_initial.f_block/' \
    's/f_block := x0_block/f_block := x0_state/'; do
    batch_change "$batch_start" "$edit"
    batch_change "$batch_wide" "$edit"
done
for edit in 's/sf_apply x1_state x2_block/sf_apply x1_state x1_block/' \
    's/sf_apply x1_state x2_block/sf_feed x0_initial x0_items x1_i/' \
    's/x0_items x2_i/x0_items x1_i/'; do
    batch_change "$batch_next" "$edit"
    batch_change "$batch_more" "$edit"
done
# The decision is redundant. The separate index check is the premise
# that establishes room for the read, even if the decision is weaker.
for source in "$batch_next" "$batch_more"; do
    modified=$(printf '%s' "$source" | sed 's/x1_i < /x1_i ≤ /g')
    [ "$modified" != "$source" ]
    relation "$modified" recursive '[[1]]'
    test_archive explicit-index-bound 0
    batch_change "$modified" 's/_0 < (Makoto.Seq.len x0_items)/_0 ≤ (Makoto.Seq.len x0_items)/g'
done
batch_change "$batch_next" 's/x1_block t4_0 t6_0/x1_block t4_0 t4_0/'
batch_change "$batch_more" 's/f_high := x0_initial.f_high/f_high := x0_initial.f_low/'
for edit in 's/64 : Int/65 : Int/g' 's/128 : Int/129 : Int/g' 's/f_block : List Int/f_block : Int/g'; do
    definitions=$(printf '%s' "$batch_defs" | sed "$edit")
    definitions="$definitions
"
    [ "$definitions" != "$batch_defs" ]
    defs=$(printf '%s' "$definitions" | tagged definitions)
    case "$edit" in
        *128*) relation "$batch_more" recursive '[[1]]' ;;
        *) relation "$batch_next" recursive '[[1]]' ;;
    esac
    test_archive wrong-batch-structure 1
done
echo 'Opaque callback, initial state, bounds and next-state controls passed.'

# End-of-input state with either three or five projected fields.
fold_defs='namespace MakotoPkg

structure m_ring.T_Queue where
  f_state : List Int
  f_block : List Int
  f_bytes : Int
deriving DecidableEq

inductive m_batching.T_Mode where
  | v_Default | v_Other | v_Other_224 | v_Other_256
deriving DecidableEq

structure m_batching.T_Staged where
  f_algorithm : MakotoPkg.m_batching.T_Mode
  f_state : List Int
  f_block : List Int
  f_low : Int
  f_high : Int
deriving DecidableEq

def m_ring.sf_apply (x0_seed : List Int) (x0_block : List Int) : List Int :=
  x0_seed

def m_ring.sf_feed (x0_origin : MakotoPkg.m_ring.T_Queue) (x0_input : List Int) (x0_n : Int) : MakotoPkg.m_ring.T_Queue :=
  @dite MakotoPkg.m_ring.T_Queue ((((((Makoto.Seq.len x0_origin.f_state) = (8 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (8 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_origin.f_state w0)) ∧ ((Makoto.Seq.get x0_origin.f_state w0) ≤ (4294967295 : Int)))))) ∧ ((((Makoto.Seq.len x0_origin.f_block) = (64 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (64 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_origin.f_block w0)) ∧ ((Makoto.Seq.get x0_origin.f_block w0) ≤ (255 : Int)))))) ∧ (((0 : Int) ≤ x0_origin.f_bytes) ∧ (x0_origin.f_bytes ≤ (18446744073709551615 : Int))))) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_input)) → (((0 : Int) ≤ (Makoto.Seq.get x0_input w0)) ∧ ((Makoto.Seq.get x0_input w0) ≤ (255 : Int)))))) ∧ (((0 : Int) ≤ x0_n) ∧ (x0_n ≤ (Makoto.Seq.len x0_input)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_n = (0 : Int) then x0_origin else (let b3_prev : MakotoPkg.m_ring.T_Queue := MakotoPkg.m_ring.sf_feed x0_origin x0_input (x0_n - (1 : Int)); let b4_used : Int := ((x0_origin.f_bytes + x0_n) - (1 : Int)) % (64 : Int); let b5_block : List Int := Makoto.Seq.update b3_prev.f_block b4_used (Makoto.Seq.get x0_input (x0_n - (1 : Int))); let b6_state : List Int := if c2 : b4_used = (63 : Int) then (MakotoPkg.m_ring.sf_apply b3_prev.f_state b5_block) else b3_prev.f_state; ({ f_state := b6_state, f_block := b5_block, f_bytes := x0_origin.f_bytes } : MakotoPkg.m_ring.T_Queue))) (fun g0 => ({ f_state := ([] : List Int), f_block := ([] : List Int), f_bytes := (0 : Int) } : MakotoPkg.m_ring.T_Queue))
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_batching.sf_apply (x0_seed : List Int) (x0_block : List Int) : List Int :=
  x0_seed

def m_batching.sf_feed (x0_origin : MakotoPkg.m_batching.T_Staged) (x0_input : List Int) (x0_n : Int) : MakotoPkg.m_batching.T_Staged :=
  @dite MakotoPkg.m_batching.T_Staged ((((((Makoto.Seq.len x0_origin.f_state) = (8 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (8 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_origin.f_state w0)) ∧ ((Makoto.Seq.get x0_origin.f_state w0) ≤ (18446744073709551615 : Int)))))) ∧ ((((Makoto.Seq.len x0_origin.f_block) = (128 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (128 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_origin.f_block w0)) ∧ ((Makoto.Seq.get x0_origin.f_block w0) ≤ (255 : Int)))))) ∧ ((((0 : Int) ≤ x0_origin.f_low) ∧ (x0_origin.f_low ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ x0_origin.f_high) ∧ (x0_origin.f_high ≤ (18446744073709551615 : Int)))))) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_input)) → (((0 : Int) ≤ (Makoto.Seq.get x0_input w0)) ∧ ((Makoto.Seq.get x0_input w0) ≤ (255 : Int)))))) ∧ (((0 : Int) ≤ x0_n) ∧ (x0_n ≤ (Makoto.Seq.len x0_input)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_n = (0 : Int) then x0_origin else (let b3_prev : MakotoPkg.m_batching.T_Staged := MakotoPkg.m_batching.sf_feed x0_origin x0_input (x0_n - (1 : Int)); let b4_used : Int := ((x0_origin.f_low + x0_n) - (1 : Int)) % (128 : Int); let b5_block : List Int := Makoto.Seq.update b3_prev.f_block b4_used (Makoto.Seq.get x0_input (x0_n - (1 : Int))); let b6_state : List Int := if c2 : b4_used = (127 : Int) then (MakotoPkg.m_batching.sf_apply b3_prev.f_state b5_block) else b3_prev.f_state; ({ f_algorithm := x0_origin.f_algorithm, f_state := b6_state, f_block := b5_block, f_low := x0_origin.f_low, f_high := x0_origin.f_high } : MakotoPkg.m_batching.T_Staged))) (fun g0 => ({ f_algorithm := MakotoPkg.m_batching.T_Mode.v_Default, f_state := ([] : List Int), f_block := ([] : List Int), f_low := (0 : Int), f_high := (0 : Int) } : MakotoPkg.m_batching.T_Staged))
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_batching.sf_take (x0_origin : MakotoPkg.m_batching.T_Staged) (x0_input : List Int) (x0_n : Int) : MakotoPkg.m_batching.T_Staged :=
  ({ f_algorithm := x0_origin.f_algorithm, f_state := (MakotoPkg.m_batching.sf_feed x0_origin x0_input x0_n).f_state, f_block := (MakotoPkg.m_batching.sf_feed x0_origin x0_input x0_n).f_block, f_low := (x0_origin.f_low + (x0_n % (18446744073709551616 : Int))) % (18446744073709551616 : Int), f_high := if ((x0_origin.f_low + (x0_n % (18446744073709551616 : Int))) % (18446744073709551616 : Int)) < x0_origin.f_low then ((x0_origin.f_high + (1 : Int)) % (18446744073709551616 : Int)) else x0_origin.f_high } : MakotoPkg.m_batching.T_Staged)

def m_ring.sf_add (x0_origin : MakotoPkg.m_ring.T_Queue) (x0_input : List Int) : MakotoPkg.m_ring.T_Queue :=
  ({ f_state := (MakotoPkg.m_ring.sf_feed x0_origin x0_input (Makoto.Seq.len x0_input)).f_state, f_block := (MakotoPkg.m_ring.sf_feed x0_origin x0_input (Makoto.Seq.len x0_input)).f_block, f_bytes := (x0_origin.f_bytes + ((Makoto.Seq.len x0_input) % (18446744073709551616 : Int))) % (18446744073709551616 : Int) } : MakotoPkg.m_ring.T_Queue)

end MakotoPkg
'
fold_full='∀ (x0_initial : MakotoPkg.m_ring.T_Queue) (x0_items : List Int) (x0_state : List Int) (x0_block : List Int) (t0_0 : Int) (t1_0 : Int) (x0_used : Int) (x0_i : Int) (x1_state : List Int) (x1_block : List Int) (x1_used : Int) (x1_i : Int) (t2_0 : Int) (t3_0 : Bool) (x1_ctx : MakotoPkg.m_ring.T_Queue) (x2_ctx : MakotoPkg.m_ring.T_Queue) (t12_0 : Int) (t13_0 : Int) (t14_0 : Int) (t15_0 : Int) (x3_ctx : MakotoPkg.m_ring.T_Queue),\n  (h1 : (((Makoto.Seq.len x0_initial.f_state) = (8 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (8 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_initial.f_state w0)) ∧ ((Makoto.Seq.get x0_initial.f_state w0) ≤ (4294967295 : Int)))))) ∧ ((((Makoto.Seq.len x0_initial.f_block) = (64 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (64 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_initial.f_block w0)) ∧ ((Makoto.Seq.get x0_initial.f_block w0) ≤ (255 : Int)))))) ∧ (((0 : Int) ≤ x0_initial.f_bytes) ∧ (x0_initial.f_bytes ≤ (18446744073709551615 : Int))))) →\n  (h2 : ((0 : Int) ≤ (Makoto.Seq.len x0_items)) ∧ (((Makoto.Seq.len x0_items) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_items)) → (((0 : Int) ≤ (Makoto.Seq.get x0_items w0)) ∧ ((Makoto.Seq.get x0_items w0) ≤ (255 : Int))))))) →\n  (h3 : x0_state = x0_initial.f_state) →\n  (h4 : ((Makoto.Seq.len x0_state) = (8 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (8 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_state w0)) ∧ ((Makoto.Seq.get x0_state w0) ≤ (4294967295 : Int)))))) →\n  (h5 : x0_block = x0_initial.f_block) →\n  (h6 : ((Makoto.Seq.len x0_block) = (64 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (64 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_block w0)) ∧ ((Makoto.Seq.get x0_block w0) ≤ (255 : Int)))))) →\n  (h7 : t0_0 = x0_initial.f_bytes) →\n  (h8 : ((0 : Int) ≤ t0_0) ∧ (t0_0 ≤ (18446744073709551615 : Int))) →\n  (h9 : t1_0 = (t0_0 % (64 : Int))) →\n  (h10 : ((0 : Int) ≤ t1_0) ∧ (t1_0 ≤ (18446744073709551615 : Int))) →\n  (h11 : x0_used = t1_0) →\n  (h12 : ((0 : Int) ≤ x0_used) ∧ (x0_used ≤ (18446744073709551615 : Int))) →\n  (h13 : x0_i = (0 : Int)) →\n  (h14 : ((0 : Int) ≤ x0_i) ∧ (x0_i ≤ (18446744073709551615 : Int))) →\n  (h15 : ((Makoto.Seq.len x1_state) = (8 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (8 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x1_state w0)) ∧ ((Makoto.Seq.get x1_state w0) ≤ (4294967295 : Int)))))) →\n  (h16 : ((Makoto.Seq.len x1_block) = (64 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (64 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x1_block w0)) ∧ ((Makoto.Seq.get x1_block w0) ≤ (255 : Int)))))) →\n  (h17 : ((0 : Int) ≤ x1_used) ∧ (x1_used ≤ (18446744073709551615 : Int))) →\n  (h18 : ((0 : Int) ≤ x1_i) ∧ (x1_i ≤ (18446744073709551615 : Int))) →\n  (h19 : (x1_i ≤ (Makoto.Seq.len x0_items)) ∧ (x1_used < (64 : Int))) →\n  (h20 : x1_used = ((x0_initial.f_bytes + x1_i) % (64 : Int))) →\n  (h21 : ({ f_state := x1_state, f_block := x1_block, f_bytes := x0_initial.f_bytes } : MakotoPkg.m_ring.T_Queue) = (MakotoPkg.m_ring.sf_feed x0_initial x0_items x1_i)) →\n  (h22 : t2_0 = (Makoto.Seq.len x0_items)) →\n  (h23 : ((0 : Int) ≤ t2_0) ∧ (t2_0 ≤ (18446744073709551615 : Int))) →\n  (h24 : t3_0 = (decide (x1_i < t2_0))) →\n  (h25 : t3_0 = false) →\n  (h26 : x1_ctx = ({ x0_initial with f_state := x1_state })) →\n  (h27 : (((Makoto.Seq.len x1_ctx.f_state) = (8 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (8 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x1_ctx.f_state w0)) ∧ ((Makoto.Seq.get x1_ctx.f_state w0) ≤ (4294967295 : Int)))))) ∧ ((((Makoto.Seq.len x1_ctx.f_block) = (64 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (64 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x1_ctx.f_block w0)) ∧ ((Makoto.Seq.get x1_ctx.f_block w0) ≤ (255 : Int)))))) ∧ (((0 : Int) ≤ x1_ctx.f_bytes) ∧ (x1_ctx.f_bytes ≤ (18446744073709551615 : Int))))) →\n  (h28 : x2_ctx = ({ x1_ctx with f_block := x1_block })) →\n  (h29 : (((Makoto.Seq.len x2_ctx.f_state) = (8 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (8 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x2_ctx.f_state w0)) ∧ ((Makoto.Seq.get x2_ctx.f_state w0) ≤ (4294967295 : Int)))))) ∧ ((((Makoto.Seq.len x2_ctx.f_block) = (64 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (64 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x2_ctx.f_block w0)) ∧ ((Makoto.Seq.get x2_ctx.f_block w0) ≤ (255 : Int)))))) ∧ (((0 : Int) ≤ x2_ctx.f_bytes) ∧ (x2_ctx.f_bytes ≤ (18446744073709551615 : Int))))) →\n  (h30 : t12_0 = x2_ctx.f_bytes) →\n  (h31 : ((0 : Int) ≤ t12_0) ∧ (t12_0 ≤ (18446744073709551615 : Int))) →\n  (h32 : t13_0 = (Makoto.Seq.len x0_items)) →\n  (h33 : ((0 : Int) ≤ t13_0) ∧ (t13_0 ≤ (18446744073709551615 : Int))) →\n  (h34 : t14_0 = t13_0) →\n  (h35 : ((0 : Int) ≤ t14_0) ∧ (t14_0 ≤ (18446744073709551615 : Int))) →\n  (h36 : t15_0 = ((t12_0 + t14_0) % (18446744073709551616 : Int))) →\n  (h37 : ((0 : Int) ≤ t15_0) ∧ (t15_0 ≤ (18446744073709551615 : Int))) →\n  (h38 : x3_ctx = ({ x2_ctx with f_bytes := t15_0 })) →\n  (h39 : (((Makoto.Seq.len x3_ctx.f_state) = (8 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (8 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x3_ctx.f_state w0)) ∧ ((Makoto.Seq.get x3_ctx.f_state w0) ≤ (4294967295 : Int)))))) ∧ ((((Makoto.Seq.len x3_ctx.f_block) = (64 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (64 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x3_ctx.f_block w0)) ∧ ((Makoto.Seq.get x3_ctx.f_block w0) ≤ (255 : Int)))))) ∧ (((0 : Int) ≤ x3_ctx.f_bytes) ∧ (x3_ctx.f_bytes ≤ (18446744073709551615 : Int))))) →\n  x3_ctx = (MakotoPkg.m_ring.sf_add x0_initial x0_items)'
fold_part='∀ (x0_initial : MakotoPkg.m_batching.T_Staged) (x0_items : List Int) (x0_length : Int) (t0_0 : Int) (t1_0 : Bool) (x0_state : List Int) (x0_block : List Int) (t2_0 : Int) (t3_0 : Int) (x0_used : Int) (x0_i : Int) (x1_state : List Int) (x1_block : List Int) (x1_used : Int) (x1_i : Int) (t4_0 : Bool) (x1_ctx : MakotoPkg.m_batching.T_Staged) (x2_ctx : MakotoPkg.m_batching.T_Staged) (t13_0 : Int) (t14_0 : Int) (x0_next : Int) (t15_0 : Int) (t16_0 : Bool) (t17_0 : Int) (t18_0 : Int) (x3_ctx : MakotoPkg.m_batching.T_Staged) (x4_ctx : MakotoPkg.m_batching.T_Staged) (x5_ctx : MakotoPkg.m_batching.T_Staged),\n  (h1 : (((Makoto.Seq.len x0_initial.f_state) = (8 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (8 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_initial.f_state w0)) ∧ ((Makoto.Seq.get x0_initial.f_state w0) ≤ (18446744073709551615 : Int)))))) ∧ ((((Makoto.Seq.len x0_initial.f_block) = (128 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (128 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_initial.f_block w0)) ∧ ((Makoto.Seq.get x0_initial.f_block w0) ≤ (255 : Int)))))) ∧ ((((0 : Int) ≤ x0_initial.f_low) ∧ (x0_initial.f_low ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ x0_initial.f_high) ∧ (x0_initial.f_high ≤ (18446744073709551615 : Int)))))) →\n  (h2 : ((0 : Int) ≤ (Makoto.Seq.len x0_items)) ∧ (((Makoto.Seq.len x0_items) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_items)) → (((0 : Int) ≤ (Makoto.Seq.get x0_items w0)) ∧ ((Makoto.Seq.get x0_items w0) ≤ (255 : Int))))))) →\n  (h3 : ((0 : Int) ≤ x0_length) ∧ (x0_length ≤ (18446744073709551615 : Int))) →\n  (h4 : t0_0 = (Makoto.Seq.len x0_items)) →\n  (h5 : ((0 : Int) ≤ t0_0) ∧ (t0_0 ≤ (18446744073709551615 : Int))) →\n  (h6 : t1_0 = (decide (x0_length > t0_0))) →\n  (h7 : t1_0 = false) →\n  (h8 : x0_state = x0_initial.f_state) →\n  (h9 : ((Makoto.Seq.len x0_state) = (8 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (8 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_state w0)) ∧ ((Makoto.Seq.get x0_state w0) ≤ (18446744073709551615 : Int)))))) →\n  (h10 : x0_block = x0_initial.f_block) →\n  (h11 : ((Makoto.Seq.len x0_block) = (128 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (128 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_block w0)) ∧ ((Makoto.Seq.get x0_block w0) ≤ (255 : Int)))))) →\n  (h12 : t2_0 = x0_initial.f_low) →\n  (h13 : ((0 : Int) ≤ t2_0) ∧ (t2_0 ≤ (18446744073709551615 : Int))) →\n  (h14 : t3_0 = (t2_0 % (128 : Int))) →\n  (h15 : ((0 : Int) ≤ t3_0) ∧ (t3_0 ≤ (18446744073709551615 : Int))) →\n  (h16 : x0_used = t3_0) →\n  (h17 : ((0 : Int) ≤ x0_used) ∧ (x0_used ≤ (18446744073709551615 : Int))) →\n  (h18 : x0_i = (0 : Int)) →\n  (h19 : ((0 : Int) ≤ x0_i) ∧ (x0_i ≤ (18446744073709551615 : Int))) →\n  (h20 : ((Makoto.Seq.len x1_state) = (8 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (8 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x1_state w0)) ∧ ((Makoto.Seq.get x1_state w0) ≤ (18446744073709551615 : Int)))))) →\n  (h21 : ((Makoto.Seq.len x1_block) = (128 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (128 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x1_block w0)) ∧ ((Makoto.Seq.get x1_block w0) ≤ (255 : Int)))))) →\n  (h22 : ((0 : Int) ≤ x1_used) ∧ (x1_used ≤ (18446744073709551615 : Int))) →\n  (h23 : ((0 : Int) ≤ x1_i) ∧ (x1_i ≤ (18446744073709551615 : Int))) →\n  (h24 : (x1_i ≤ x0_length) ∧ (x1_used < (128 : Int))) →\n  (h25 : x1_used = ((x0_initial.f_low + x1_i) % (128 : Int))) →\n  (h26 : ({ f_algorithm := x0_initial.f_algorithm, f_state := x1_state, f_block := x1_block, f_low := x0_initial.f_low, f_high := x0_initial.f_high } : MakotoPkg.m_batching.T_Staged) = (MakotoPkg.m_batching.sf_feed x0_initial x0_items x1_i)) →\n  (h27 : t4_0 = (decide (x1_i < x0_length))) →\n  (h28 : t4_0 = false) →\n  (h29 : x1_ctx = ({ x0_initial with f_state := x1_state })) →\n  (h30 : (((Makoto.Seq.len x1_ctx.f_state) = (8 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (8 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x1_ctx.f_state w0)) ∧ ((Makoto.Seq.get x1_ctx.f_state w0) ≤ (18446744073709551615 : Int)))))) ∧ ((((Makoto.Seq.len x1_ctx.f_block) = (128 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (128 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x1_ctx.f_block w0)) ∧ ((Makoto.Seq.get x1_ctx.f_block w0) ≤ (255 : Int)))))) ∧ ((((0 : Int) ≤ x1_ctx.f_low) ∧ (x1_ctx.f_low ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ x1_ctx.f_high) ∧ (x1_ctx.f_high ≤ (18446744073709551615 : Int)))))) →\n  (h31 : x2_ctx = ({ x1_ctx with f_block := x1_block })) →\n  (h32 : (((Makoto.Seq.len x2_ctx.f_state) = (8 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (8 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x2_ctx.f_state w0)) ∧ ((Makoto.Seq.get x2_ctx.f_state w0) ≤ (18446744073709551615 : Int)))))) ∧ ((((Makoto.Seq.len x2_ctx.f_block) = (128 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (128 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x2_ctx.f_block w0)) ∧ ((Makoto.Seq.get x2_ctx.f_block w0) ≤ (255 : Int)))))) ∧ ((((0 : Int) ≤ x2_ctx.f_low) ∧ (x2_ctx.f_low ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ x2_ctx.f_high) ∧ (x2_ctx.f_high ≤ (18446744073709551615 : Int)))))) →\n  (h33 : t13_0 = x2_ctx.f_low) →\n  (h34 : ((0 : Int) ≤ t13_0) ∧ (t13_0 ≤ (18446744073709551615 : Int))) →\n  (h35 : t14_0 = x0_length) →\n  (h36 : ((0 : Int) ≤ t14_0) ∧ (t14_0 ≤ (18446744073709551615 : Int))) →\n  (h37 : x0_next = ((t13_0 + t14_0) % (18446744073709551616 : Int))) →\n  (h38 : ((0 : Int) ≤ x0_next) ∧ (x0_next ≤ (18446744073709551615 : Int))) →\n  (h39 : t15_0 = x2_ctx.f_low) →\n  (h40 : ((0 : Int) ≤ t15_0) ∧ (t15_0 ≤ (18446744073709551615 : Int))) →\n  (h41 : t16_0 = (decide (x0_next < t15_0))) →\n  (h42 : (t16_0 = true) ∨ (t16_0 = false)) →\n  (h43 : (t16_0 = true) → (t17_0 = x2_ctx.f_high)) →\n  (h44 : (t16_0 = true) → (((0 : Int) ≤ t17_0) ∧ (t17_0 ≤ (18446744073709551615 : Int)))) →\n  (h45 : (t16_0 = true) → (t18_0 = ((t17_0 + (1 : Int)) % (18446744073709551616 : Int)))) →\n  (h46 : (t16_0 = true) → (((0 : Int) ≤ t18_0) ∧ (t18_0 ≤ (18446744073709551615 : Int)))) →\n  (h47 : (t16_0 = true) → (x3_ctx = ({ x2_ctx with f_high := t18_0 }))) →\n  (h48 : (t16_0 = true) → ((((Makoto.Seq.len x3_ctx.f_state) = (8 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (8 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x3_ctx.f_state w0)) ∧ ((Makoto.Seq.get x3_ctx.f_state w0) ≤ (18446744073709551615 : Int)))))) ∧ ((((Makoto.Seq.len x3_ctx.f_block) = (128 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (128 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x3_ctx.f_block w0)) ∧ ((Makoto.Seq.get x3_ctx.f_block w0) ≤ (255 : Int)))))) ∧ ((((0 : Int) ≤ x3_ctx.f_low) ∧ (x3_ctx.f_low ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ x3_ctx.f_high) ∧ (x3_ctx.f_high ≤ (18446744073709551615 : Int))))))) →\n  (h49 : (t16_0 = true) → (x4_ctx = x3_ctx)) →\n  (h50 : (t16_0 = false) → (x4_ctx = x2_ctx)) →\n  (h51 : x5_ctx = ({ x4_ctx with f_low := x0_next })) →\n  (h52 : (((Makoto.Seq.len x5_ctx.f_state) = (8 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (8 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x5_ctx.f_state w0)) ∧ ((Makoto.Seq.get x5_ctx.f_state w0) ≤ (18446744073709551615 : Int)))))) ∧ ((((Makoto.Seq.len x5_ctx.f_block) = (128 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (128 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x5_ctx.f_block w0)) ∧ ((Makoto.Seq.get x5_ctx.f_block w0) ≤ (255 : Int)))))) ∧ ((((0 : Int) ≤ x5_ctx.f_low) ∧ (x5_ctx.f_low ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ x5_ctx.f_high) ∧ (x5_ctx.f_high ≤ (18446744073709551615 : Int)))))) →\n  (true = true) → (x5_ctx = (MakotoPkg.m_batching.sf_take x0_initial x0_items x0_length))'

definitions=$fold_defs
defs=$(printf '%s' "$definitions" | tagged definitions)
fold_three='[[1],[1],[1]]'
fold_five='[[1],[1],[1],[1],[1]]'
mode="archive-replay-v76"
relation "$fold_full" recursive "$fold_three"
test_archive prior-fold-fields 1
mode="archive-replay-v77"
test_archive fold-three 0
relation "$fold_part" recursive "$fold_five"
test_archive fold-five 0
relation "$fold_full" recursive "$fold_five"
test_archive extra-fold-field 1
relation "$fold_part" recursive "$fold_three"
test_archive missing-fold-field 1
for w in '[[0],[1],[1],[1],[1]]' '[[1],[0],[1],[1],[1]]' '[[1],[1],[0],[1],[1]]' \
    '[[1],[1],[1],[0],[1]]' '[[1],[1],[1],[1],[0]]' '[[1],[1,0],[1],[1],[1]]'; do
    relation "$fold_part" recursive "$w"
    test_archive invalid-fold-field 1
done
fold_change() {
    modified=$(printf '%s' "$1" | sed "$3")
    [ "$modified" != "$1" ]
    relation "$modified" recursive "$2"
    test_archive changed-final-fold 1
}
for edit in 's/with f_block := x1_block/with f_block := x1_state/' 's/with f_state := x1_state/with f_state := x1_block/' \
    's/sf_feed x0_initial x0_items x1_i/sf_feed x0_initial x1_state x1_i/'; do
    fold_change "$fold_full" "$fold_three" "$edit"
    fold_change "$fold_part" "$fold_five" "$edit"
done
fold_change "$fold_part" "$fold_five" 's/f_high := t18_0/f_low := t18_0/'
fold_change "$fold_part" "$fold_five" 's/f_low := x0_next/f_low := x0_length/'
fold_change "$fold_full" "$fold_three" 's/f_bytes := t15_0/f_bytes := x1_i/'
fold_change "$fold_full" "$fold_three" 's/sf_add x0_initial x0_items/sf_add x0_initial x1_block/'
definitions="$(printf '%s' "$fold_defs" | sed 's/f_high : Int/f_extra : Int/')
"
defs=$(printf '%s' "$definitions" | tagged definitions)
relation "$fold_part" recursive "$fold_five"
test_archive wrong-fold-record 1
echo 'Record fold fields, transfer and carry controls passed.'

# Original child formula with a single store and a guarded cursor.
pack_defs='namespace MakotoPkg

def m_store.sf_take (x0_items : List Int) (x0_pos : Int) : Int :=
  ((Makoto.Seq.get x0_items (x0_pos / (4 : Int))) / (Makoto.pow2 (((3 : Int) - (x0_pos % (4 : Int))) * (8 : Int)))) % (256 : Int)

def m_store.sf_put (x0_items : List Int) (x0_n : Int) : List Int :=
  @dite (List Int) ((((Makoto.Seq.len x0_items) = (8 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (8 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_items w0)) ∧ ((Makoto.Seq.get x0_items w0) ≤ (4294967295 : Int)))))) ∧ (((0 : Int) ≤ x0_n) ∧ (x0_n ≤ (32 : Int)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_n = (0 : Int) then (List.replicate (32 : Nat) (0 : Int)) else (Makoto.Seq.update (MakotoPkg.m_store.sf_put x0_items (x0_n - (1 : Int))) (x0_n - (1 : Int)) (MakotoPkg.m_store.sf_take x0_items (x0_n - (1 : Int))))) (fun g0 => ([] : List Int))
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

end MakotoPkg
'
pack_next='∀ (cw17_0 : List Int) (x3_input : List Int) (x1_buffer : List Int) (x1_i : Int) (t8_0 : Bool) (t9_0 : Int) (t10_0 : Int) (t11_0 : Int) (x0_shift : Int) (t12_0 : Int) (t13_0 : Int) (t14_0 : Int) (t15_0 : Int) (t16_0 : Int) (t17_0 : Int) (x2_result : List Int) (t18_0 : Int) (t19_0 : Int) (x2_i : Int),\n  (h1 : ((Makoto.Seq.len cw17_0) = (8 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (8 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get cw17_0 w0)) ∧ ((Makoto.Seq.get cw17_0 w0) ≤ (4294967295 : Int)))))) →\n  (h2 : x3_input = cw17_0) →\n  (h3 : ((0 : Int) ≤ x1_i) ∧ (x1_i ≤ (18446744073709551615 : Int))) →\n  (h4 : x1_buffer = (MakotoPkg.m_store.sf_put x3_input x1_i)) →\n  (h5 : t8_0 = (decide (x1_i < (32 : Int)))) →\n  (h6 : t8_0 = true) →\n  (h7 : t9_0 = (x1_i % (4 : Int))) →\n  (h8 : t10_0 = t9_0) →\n  (h9 : t11_0 = ((3 : Int) - t10_0)) →\n  (h10 : x0_shift = (t11_0 * (8 : Int))) →\n  (h11 : t12_0 = x1_i) →\n  (h12 : t13_0 = (x1_i / (4 : Int))) →\n  (h13 : t14_0 = t13_0) →\n  (h14 : t15_0 = (Makoto.Seq.get x3_input t14_0)) →\n  (h15 : t16_0 = (t15_0 / (Makoto.pow2 x0_shift))) →\n  (h16 : t17_0 = (t16_0 % (256 : Int))) →\n  (h17 : x2_result = (Makoto.Seq.update x1_buffer t12_0 t17_0)) →\n  (h18 : t18_0 = x1_i) →\n  (h19 : t19_0 = (t18_0 + (1 : Int))) →\n  (h20 : x2_i = t19_0) →\n  x2_result = (MakotoPkg.m_store.sf_put x3_input x2_i)'

definitions=$pack_defs
defs=$(printf '%s' "$definitions" | tagged definitions)
mode="archive-replay-v77"
relation "$pack_next" recursive '[[1],[1]]'
test_archive prior-pack-step 1
mode="archive-replay-v78"
test_archive pack-step 0
for w in '[[1]]' '[[1],[1],[1]]' '[[0],[1]]' '[[1],[0]]' '[[1,0],[1]]'; do
    relation "$pack_next" recursive "$w"
    test_archive bad-pack-arm 1
done
for edit in 's/x1_i < (32 : Int)/x1_i ≤ (32 : Int)/' 's/x1_i % (4 : Int)/x1_i % (3 : Int)/' \
    's/t9_0 = (x1_i/t9_0 = (x2_i/' 's/t12_0 = x1_i/t12_0 = x2_i/' \
    's/x3_input t14_0/x1_buffer t14_0/' 's/t16_0 % (256 : Int)/t16_0 % (128 : Int)/' \
    's/x1_buffer t12_0 t17_0/x1_buffer t14_0 t17_0/' 's/t18_0 + (1 : Int)/t18_0 + (2 : Int)/' \
    's/sf_put x3_input x2_i/sf_put x1_buffer x2_i/'; do
    modified=$(printf '%s' "$pack_next" | sed "$edit")
    [ "$modified" != "$pack_next" ]
    relation "$modified" recursive '[[1],[1]]'
    test_archive wrong-packing-step 1
done
for edit in 's/(3 : Int) - (x0_pos/(2 : Int) - (x0_pos/' 's/(256 : Int)/(257 : Int)/g' 's/(32 : Int)/(33 : Int)/g'; do
    definitions=$(printf '%s' "$pack_defs" | sed "$edit")
    definitions="$definitions
"
    [ "$definitions" != "$pack_defs" ]
    defs=$(printf '%s' "$definitions" | tagged definitions)
    relation "$pack_next" recursive '[[1],[1]]'
    test_archive modified-pack-operation 1
done
echo 'Packing step, cursor, byte and declaration controls passed.'

# A recursive row transition with one changed and seven copied slots.
eight_defs='namespace MakotoPkg

def m_row.sf_change (x0_start : List Int) (x0_extra : List Int) (x0_n : Int) : List Int :=
  @dite (List Int) (((((Makoto.Seq.len x0_start) = (8 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (8 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_start w0)) ∧ ((Makoto.Seq.get x0_start w0) ≤ (255 : Int)))))) ∧ (((Makoto.Seq.len x0_extra) = (2 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (2 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_extra w0)) ∧ ((Makoto.Seq.get x0_extra w0) ≤ (255 : Int))))))) ∧ (((0 : Int) ≤ x0_n) ∧ (x0_n ≤ (2 : Int)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_n = (0 : Int) then x0_start else (let b3_v : List Int := MakotoPkg.m_row.sf_change x0_start x0_extra (x0_n - (1 : Int)); let b4_a : Int := Makoto.Seq.get b3_v (0 : Int); let b5_b : Int := Makoto.Seq.get b3_v (1 : Int); let b6_c : Int := Makoto.Seq.get b3_v (2 : Int); let b7_d : Int := Makoto.Seq.get b3_v (3 : Int); let b8_e : Int := Makoto.Seq.get b3_v (4 : Int); let b9_f : Int := Makoto.Seq.get b3_v (5 : Int); let b10_g : Int := Makoto.Seq.get b3_v (6 : Int); let b11_h : Int := Makoto.Seq.get b3_v (7 : Int); let b12_delta : Int := Makoto.Seq.get x0_extra (x0_n - (1 : Int)); let b13_offset : Int := Makoto.Seq.get ([(2 : Int), (1 : Int)] : List Int) (x0_n - (1 : Int)); let b14_amount : Int := b12_delta + b13_offset; ([(b4_a + b14_amount) % (256 : Int), b5_b, b6_c, b7_d, b8_e, b9_f, b10_g, b11_h] : List Int))) (fun g0 => ([] : List Int))
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

end MakotoPkg
'
eight_next='∀ (x0_source : List Int) (x0_values : List Int) (x0_list : List Int) (t0_0 : Bool) (x1_a : Int) (x1_b : Int) (x1_c : Int) (x1_d : Int) (x1_e : Int) (x1_f : Int) (x1_g : Int) (x1_h : Int) (x1_pos : Int) (x2_a : Int) (x2_pos : Int) (t1_0 : Int) (t2_0 : Int) (t3_0 : Int) (t4_0 : Int) (t5_0 : Int) (t6_0 : Int),\n  (h1 : ((Makoto.Seq.len x0_source) = (8 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (8 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_source w0)) ∧ ((Makoto.Seq.get x0_source w0) ≤ (255 : Int)))))) →\n  (h2 : ((Makoto.Seq.len x0_values) = (2 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (2 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_values w0)) ∧ ((Makoto.Seq.get x0_values w0) ≤ (255 : Int)))))) →\n  (h3 : ((0 : Int) ≤ x1_pos) ∧ (x1_pos ≤ (18446744073709551615 : Int))) →\n  (h4 : ([x1_a, x1_b, x1_c, x1_d, x1_e, x1_f, x1_g, x1_h] : List Int) = (MakotoPkg.m_row.sf_change x0_source x0_values x1_pos)) →\n  (h5 : t0_0 = (decide (x1_pos < (2 : Int)))) →\n  (h6 : t0_0 = true) →\n  (h7 : t1_0 = x1_pos) →\n  (h8 : t2_0 = (Makoto.Seq.get x0_values t1_0)) →\n  (h9 : x0_list = ([(2 : Int), (1 : Int)] : List Int)) →\n  (h10 : t3_0 = (Makoto.Seq.get x0_list x1_pos)) →\n  (h11 : t4_0 = (t2_0 + t3_0)) →\n  (h12 : x2_a = ((x1_a + t4_0) % (256 : Int))) →\n  (h13 : t5_0 = x1_pos) →\n  (h14 : t6_0 = (t5_0 + (1 : Int))) →\n  (h15 : x2_pos = t6_0) →\n  ([x2_a, x1_b, x1_c, x1_d, x1_e, x1_f, x1_g, x1_h] : List Int) = (MakotoPkg.m_row.sf_change x0_source x0_values x2_pos)'

definitions=$eight_defs
defs=$(printf '%s' "$definitions" | tagged definitions)
mode="archive-replay-v78"
relation "$eight_next" recursive '[[1]]'
test_archive prior-row-transition 1
mode="archive-replay-v79"
test_archive row-transition 0
for w in '[[0]]' '[[1,0]]' '[[1],[1]]'; do
    relation "$eight_next" recursive "$w"
    test_archive bad-row-weight 1
done
for edit in 's/x1_c, x1_d/x1_c, x1_b/' 's/sf_change x0_source x0_values x1_pos/sf_change x0_source x0_source x1_pos/' \
    's/x1_pos < (2 : Int)/x1_pos ≤ (2 : Int)/' 's/t0_0 = true/t0_0 = false/' \
    's/get x0_values t1_0/get x0_values x2_pos/' 's/t2_0 + t3_0/t3_0 + t2_0/' \
    's/256/255/' 's/t5_0 + (1 : Int)/t5_0 + (2 : Int)/' 's/x2_a, x1_b/x1_a, x1_b/' \
    's/sf_change x0_source x0_values x2_pos/sf_change x0_source x0_values x1_pos/'; do
    modified=$(printf '%s' "$eight_next" | sed "$edit")
    [ "$modified" != "$eight_next" ]
    relation "$modified" recursive '[[1]]'
    test_archive incorrect-row-step 1
done
for edit in 's/sf_change x0_start/sf_change x0_extra/' 's/x0_n - (1/x0_n - (2/' \
    's/get b3_v (0 : Int)/get b3_v (1 : Int)/' 's/b10_g, b11_h/b11_h, b10_g/'; do
    definitions=$(printf '%s' "$eight_defs" | sed "$edit")
    definitions="$definitions
"
    [ "$definitions" != "$eight_defs" ]
    defs=$(printf '%s' "$definitions" | tagged definitions)
    relation "$eight_next" recursive '[[1]]'
    test_archive modified-row-definition 1
done
echo 'List transition, guarded predecessor and alias controls passed.'

# Pointwise result with a length leaf and all eight element leaves.
cells_defs='namespace MakotoPkg

def m_small.sf_input (x0_data : List Int) (x0_count : Int) : List Int :=
  x0_data

def m_small.sf_side (x0_data : List Int) (x0_values : List Int) (x0_count : Int) : List Int :=
  x0_values

def m_small.sf_merge (x0_left : List Int) (x0_src : List Int) : List Int :=
  ([((Makoto.Seq.get x0_left (0 : Int)) + (Makoto.Seq.get (MakotoPkg.m_small.sf_side x0_left (MakotoPkg.m_small.sf_input x0_src (64 : Int)) (64 : Int)) (0 : Int))) % (4294967296 : Int), ((Makoto.Seq.get x0_left (1 : Int)) + (Makoto.Seq.get (MakotoPkg.m_small.sf_side x0_left (MakotoPkg.m_small.sf_input x0_src (64 : Int)) (64 : Int)) (1 : Int))) % (4294967296 : Int), ((Makoto.Seq.get x0_left (2 : Int)) + (Makoto.Seq.get (MakotoPkg.m_small.sf_side x0_left (MakotoPkg.m_small.sf_input x0_src (64 : Int)) (64 : Int)) (2 : Int))) % (4294967296 : Int), ((Makoto.Seq.get x0_left (3 : Int)) + (Makoto.Seq.get (MakotoPkg.m_small.sf_side x0_left (MakotoPkg.m_small.sf_input x0_src (64 : Int)) (64 : Int)) (3 : Int))) % (4294967296 : Int), ((Makoto.Seq.get x0_left (4 : Int)) + (Makoto.Seq.get (MakotoPkg.m_small.sf_side x0_left (MakotoPkg.m_small.sf_input x0_src (64 : Int)) (64 : Int)) (4 : Int))) % (4294967296 : Int), ((Makoto.Seq.get x0_left (5 : Int)) + (Makoto.Seq.get (MakotoPkg.m_small.sf_side x0_left (MakotoPkg.m_small.sf_input x0_src (64 : Int)) (64 : Int)) (5 : Int))) % (4294967296 : Int), ((Makoto.Seq.get x0_left (6 : Int)) + (Makoto.Seq.get (MakotoPkg.m_small.sf_side x0_left (MakotoPkg.m_small.sf_input x0_src (64 : Int)) (64 : Int)) (6 : Int))) % (4294967296 : Int), ((Makoto.Seq.get x0_left (7 : Int)) + (Makoto.Seq.get (MakotoPkg.m_small.sf_side x0_left (MakotoPkg.m_small.sf_input x0_src (64 : Int)) (64 : Int)) (7 : Int))) % (4294967296 : Int)] : List Int)

def m_large.sf_input (x0_data : List Int) (x0_count : Int) : List Int :=
  x0_data

def m_large.sf_side (x0_data : List Int) (x0_values : List Int) (x0_count : Int) : List Int :=
  x0_values

def m_large.sf_merge (x0_left : List Int) (x0_src : List Int) : List Int :=
  ([((Makoto.Seq.get x0_left (0 : Int)) + (Makoto.Seq.get (MakotoPkg.m_large.sf_side x0_left (MakotoPkg.m_large.sf_input x0_src (80 : Int)) (80 : Int)) (0 : Int))) % (18446744073709551616 : Int), ((Makoto.Seq.get x0_left (1 : Int)) + (Makoto.Seq.get (MakotoPkg.m_large.sf_side x0_left (MakotoPkg.m_large.sf_input x0_src (80 : Int)) (80 : Int)) (1 : Int))) % (18446744073709551616 : Int), ((Makoto.Seq.get x0_left (2 : Int)) + (Makoto.Seq.get (MakotoPkg.m_large.sf_side x0_left (MakotoPkg.m_large.sf_input x0_src (80 : Int)) (80 : Int)) (2 : Int))) % (18446744073709551616 : Int), ((Makoto.Seq.get x0_left (3 : Int)) + (Makoto.Seq.get (MakotoPkg.m_large.sf_side x0_left (MakotoPkg.m_large.sf_input x0_src (80 : Int)) (80 : Int)) (3 : Int))) % (18446744073709551616 : Int), ((Makoto.Seq.get x0_left (4 : Int)) + (Makoto.Seq.get (MakotoPkg.m_large.sf_side x0_left (MakotoPkg.m_large.sf_input x0_src (80 : Int)) (80 : Int)) (4 : Int))) % (18446744073709551616 : Int), ((Makoto.Seq.get x0_left (5 : Int)) + (Makoto.Seq.get (MakotoPkg.m_large.sf_side x0_left (MakotoPkg.m_large.sf_input x0_src (80 : Int)) (80 : Int)) (5 : Int))) % (18446744073709551616 : Int), ((Makoto.Seq.get x0_left (6 : Int)) + (Makoto.Seq.get (MakotoPkg.m_large.sf_side x0_left (MakotoPkg.m_large.sf_input x0_src (80 : Int)) (80 : Int)) (6 : Int))) % (18446744073709551616 : Int), ((Makoto.Seq.get x0_left (7 : Int)) + (Makoto.Seq.get (MakotoPkg.m_large.sf_side x0_left (MakotoPkg.m_large.sf_input x0_src (80 : Int)) (80 : Int)) (7 : Int))) % (18446744073709551616 : Int)] : List Int)

end MakotoPkg
'
cells_small='∀ (x0_seed : List Int) (x0_src : List Int) (x3_schedule : List Int) (x3_i : Int) (t25_0 : Bool) (x6_i : Int) (x1_a : Int) (x1_b : Int) (x1_c : Int) (x1_d : Int) (x1_e : Int) (x1_f : Int) (x1_g : Int) (x1_h : Int) (t58_0 : Bool) (t85_0 : Int) (t86_0 : Int) (t87_0 : Int) (t88_0 : Int) (x1_state : List Int) (t89_0 : Int) (t90_0 : Int) (t91_0 : Int) (t92_0 : Int) (x2_state : List Int) (t93_0 : Int) (t94_0 : Int) (t95_0 : Int) (t96_0 : Int) (x3_state : List Int) (t97_0 : Int) (t98_0 : Int) (t99_0 : Int) (t100_0 : Int) (x4_state : List Int) (t101_0 : Int) (t102_0 : Int) (t103_0 : Int) (t104_0 : Int) (x5_state : List Int) (t105_0 : Int) (t106_0 : Int) (t107_0 : Int) (t108_0 : Int) (x6_state : List Int) (t109_0 : Int) (t110_0 : Int) (t111_0 : Int) (t112_0 : Int) (x7_state : List Int) (t113_0 : Int) (t114_0 : Int) (t115_0 : Int) (t116_0 : Int) (x8_state : List Int),\n  (h1 : ((Makoto.Seq.len x0_seed) = (8 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (8 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_seed w0)) ∧ ((Makoto.Seq.get x0_seed w0) ≤ (4294967295 : Int)))))) →\n  (h2 : ((16 : Int) ≤ x3_i) ∧ (x3_i ≤ (64 : Int))) →\n  (h3 : x3_schedule = (MakotoPkg.m_small.sf_input x0_src x3_i)) →\n  (h4 : t25_0 = (decide (x3_i < (64 : Int)))) →\n  (h5 : t25_0 = false) →\n  (h6 : x6_i ≤ (64 : Int)) →\n  (h7 : ([x1_a, x1_b, x1_c, x1_d, x1_e, x1_f, x1_g, x1_h] : List Int) = (MakotoPkg.m_small.sf_side x0_seed x3_schedule x6_i)) →\n  (h8 : t58_0 = (decide (x6_i < (64 : Int)))) →\n  (h9 : t58_0 = false) →\n  (h10 : t85_0 = (0 : Int)) →\n  (h11 : t86_0 = (0 : Int)) →\n  (h12 : t87_0 = (Makoto.Seq.get x0_seed t86_0)) →\n  (h13 : t88_0 = ((t87_0 + x1_a) % (4294967296 : Int))) →\n  (h14 : x1_state = (Makoto.Seq.update x0_seed t85_0 t88_0)) →\n  (h15 : t89_0 = (1 : Int)) →\n  (h16 : t90_0 = (1 : Int)) →\n  (h17 : t91_0 = (Makoto.Seq.get x1_state t90_0)) →\n  (h18 : t92_0 = ((t91_0 + x1_b) % (4294967296 : Int))) →\n  (h19 : x2_state = (Makoto.Seq.update x1_state t89_0 t92_0)) →\n  (h20 : t93_0 = (2 : Int)) →\n  (h21 : t94_0 = (2 : Int)) →\n  (h22 : t95_0 = (Makoto.Seq.get x2_state t94_0)) →\n  (h23 : t96_0 = ((t95_0 + x1_c) % (4294967296 : Int))) →\n  (h24 : x3_state = (Makoto.Seq.update x2_state t93_0 t96_0)) →\n  (h25 : t97_0 = (3 : Int)) →\n  (h26 : t98_0 = (3 : Int)) →\n  (h27 : t99_0 = (Makoto.Seq.get x3_state t98_0)) →\n  (h28 : t100_0 = ((t99_0 + x1_d) % (4294967296 : Int))) →\n  (h29 : x4_state = (Makoto.Seq.update x3_state t97_0 t100_0)) →\n  (h30 : t101_0 = (4 : Int)) →\n  (h31 : t102_0 = (4 : Int)) →\n  (h32 : t103_0 = (Makoto.Seq.get x4_state t102_0)) →\n  (h33 : t104_0 = ((t103_0 + x1_e) % (4294967296 : Int))) →\n  (h34 : x5_state = (Makoto.Seq.update x4_state t101_0 t104_0)) →\n  (h35 : t105_0 = (5 : Int)) →\n  (h36 : t106_0 = (5 : Int)) →\n  (h37 : t107_0 = (Makoto.Seq.get x5_state t106_0)) →\n  (h38 : t108_0 = ((t107_0 + x1_f) % (4294967296 : Int))) →\n  (h39 : x6_state = (Makoto.Seq.update x5_state t105_0 t108_0)) →\n  (h40 : t109_0 = (6 : Int)) →\n  (h41 : t110_0 = (6 : Int)) →\n  (h42 : t111_0 = (Makoto.Seq.get x6_state t110_0)) →\n  (h43 : t112_0 = ((t111_0 + x1_g) % (4294967296 : Int))) →\n  (h44 : x7_state = (Makoto.Seq.update x6_state t109_0 t112_0)) →\n  (h45 : t113_0 = (7 : Int)) →\n  (h46 : t114_0 = (7 : Int)) →\n  (h47 : t115_0 = (Makoto.Seq.get x7_state t114_0)) →\n  (h48 : t116_0 = ((t115_0 + x1_h) % (4294967296 : Int))) →\n  (h49 : x8_state = (Makoto.Seq.update x7_state t113_0 t116_0)) →\n  x8_state = (MakotoPkg.m_small.sf_merge x0_seed x0_src)'
cells_large='∀ (x0_seed : List Int) (x0_src : List Int) (x3_schedule : List Int) (x4_i : Int) (t13_0 : Bool) (x7_i : Int) (x1_a : Int) (x1_b : Int) (x1_c : Int) (x1_d : Int) (x1_e : Int) (x1_f : Int) (x1_g : Int) (x1_h : Int) (t46_0 : Bool) (t73_0 : Int) (t74_0 : Int) (t75_0 : Int) (t76_0 : Int) (x1_state : List Int) (t77_0 : Int) (t78_0 : Int) (t79_0 : Int) (t80_0 : Int) (x2_state : List Int) (t81_0 : Int) (t82_0 : Int) (t83_0 : Int) (t84_0 : Int) (x3_state : List Int) (t85_0 : Int) (t86_0 : Int) (t87_0 : Int) (t88_0 : Int) (x4_state : List Int) (t89_0 : Int) (t90_0 : Int) (t91_0 : Int) (t92_0 : Int) (x5_state : List Int) (t93_0 : Int) (t94_0 : Int) (t95_0 : Int) (t96_0 : Int) (x6_state : List Int) (t97_0 : Int) (t98_0 : Int) (t99_0 : Int) (t100_0 : Int) (x7_state : List Int) (t101_0 : Int) (t102_0 : Int) (t103_0 : Int) (t104_0 : Int) (x8_state : List Int),\n  (h1 : ((Makoto.Seq.len x0_seed) = (8 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (8 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_seed w0)) ∧ ((Makoto.Seq.get x0_seed w0) ≤ (18446744073709551615 : Int)))))) →\n  (h2 : ((16 : Int) ≤ x4_i) ∧ (x4_i ≤ (80 : Int))) →\n  (h3 : x3_schedule = (MakotoPkg.m_large.sf_input x0_src x4_i)) →\n  (h4 : t13_0 = (decide (x4_i < (80 : Int)))) →\n  (h5 : t13_0 = false) →\n  (h6 : x7_i ≤ (80 : Int)) →\n  (h7 : ([x1_a, x1_b, x1_c, x1_d, x1_e, x1_f, x1_g, x1_h] : List Int) = (MakotoPkg.m_large.sf_side x0_seed x3_schedule x7_i)) →\n  (h8 : t46_0 = (decide (x7_i < (80 : Int)))) →\n  (h9 : t46_0 = false) →\n  (h10 : t73_0 = (0 : Int)) →\n  (h11 : t74_0 = (0 : Int)) →\n  (h12 : t75_0 = (Makoto.Seq.get x0_seed t74_0)) →\n  (h13 : t76_0 = ((t75_0 + x1_a) % (18446744073709551616 : Int))) →\n  (h14 : x1_state = (Makoto.Seq.update x0_seed t73_0 t76_0)) →\n  (h15 : t77_0 = (1 : Int)) →\n  (h16 : t78_0 = (1 : Int)) →\n  (h17 : t79_0 = (Makoto.Seq.get x1_state t78_0)) →\n  (h18 : t80_0 = ((t79_0 + x1_b) % (18446744073709551616 : Int))) →\n  (h19 : x2_state = (Makoto.Seq.update x1_state t77_0 t80_0)) →\n  (h20 : t81_0 = (2 : Int)) →\n  (h21 : t82_0 = (2 : Int)) →\n  (h22 : t83_0 = (Makoto.Seq.get x2_state t82_0)) →\n  (h23 : t84_0 = ((t83_0 + x1_c) % (18446744073709551616 : Int))) →\n  (h24 : x3_state = (Makoto.Seq.update x2_state t81_0 t84_0)) →\n  (h25 : t85_0 = (3 : Int)) →\n  (h26 : t86_0 = (3 : Int)) →\n  (h27 : t87_0 = (Makoto.Seq.get x3_state t86_0)) →\n  (h28 : t88_0 = ((t87_0 + x1_d) % (18446744073709551616 : Int))) →\n  (h29 : x4_state = (Makoto.Seq.update x3_state t85_0 t88_0)) →\n  (h30 : t89_0 = (4 : Int)) →\n  (h31 : t90_0 = (4 : Int)) →\n  (h32 : t91_0 = (Makoto.Seq.get x4_state t90_0)) →\n  (h33 : t92_0 = ((t91_0 + x1_e) % (18446744073709551616 : Int))) →\n  (h34 : x5_state = (Makoto.Seq.update x4_state t89_0 t92_0)) →\n  (h35 : t93_0 = (5 : Int)) →\n  (h36 : t94_0 = (5 : Int)) →\n  (h37 : t95_0 = (Makoto.Seq.get x5_state t94_0)) →\n  (h38 : t96_0 = ((t95_0 + x1_f) % (18446744073709551616 : Int))) →\n  (h39 : x6_state = (Makoto.Seq.update x5_state t93_0 t96_0)) →\n  (h40 : t97_0 = (6 : Int)) →\n  (h41 : t98_0 = (6 : Int)) →\n  (h42 : t99_0 = (Makoto.Seq.get x6_state t98_0)) →\n  (h43 : t100_0 = ((t99_0 + x1_g) % (18446744073709551616 : Int))) →\n  (h44 : x7_state = (Makoto.Seq.update x6_state t97_0 t100_0)) →\n  (h45 : t101_0 = (7 : Int)) →\n  (h46 : t102_0 = (7 : Int)) →\n  (h47 : t103_0 = (Makoto.Seq.get x7_state t102_0)) →\n  (h48 : t104_0 = ((t103_0 + x1_h) % (18446744073709551616 : Int))) →\n  (h49 : x8_state = (Makoto.Seq.update x7_state t101_0 t104_0)) →\n  x8_state = (MakotoPkg.m_large.sf_merge x0_seed x0_src)'

definitions=$cells_defs
defs=$(printf '%s' "$definitions" | tagged definitions)
cells_all='[[1],[1],[1],[1],[1],[1],[1],[1],[1]]'
mode="archive-replay-v79"
relation "$cells_small" recursive "$cells_all"
test_archive prior-pointwise 1
mode="archive-replay-v80"
test_archive pointwise-small 0
relation "$cells_large" recursive "$cells_all"
test_archive pointwise-large 0
for w in '[[1],[1],[1],[1],[1],[1],[1],[1]]' '[[1],[1],[1],[1],[1],[1],[1],[1],[1],[1]]' \
    '[[1],[1],[1],[1],[1],[1],[1],[1],[1,0]]'; do
    relation "$cells_small" recursive "$w"
    test_archive bad-pointwise-count 1
done
for n in 1 2 3 4 5 6 7 8 9; do
    w=$(printf '%s' "$cells_all" | sed "s/1/0/$n")
    relation "$cells_large" recursive "$w"
    test_archive missing-pointwise-weight 1
done
for edit in 's/x1_b, x1_c/x1_c, x1_b/' 's/sf_side/sf_other/' \
    's/Makoto.Seq.update x0_seed/Makoto.Seq.update x0_src/' \
    's/Makoto.Seq.update x4_state/Makoto.Seq.update x3_state/' \
    's/Makoto.Seq.update x7_state/Makoto.Seq.update x2_state/' \
    's/x8_state = (MakotoPkg/x5_state = (MakotoPkg/' 's/sf_merge x0_seed x0_src/sf_merge x0_seed x0_seed/'; do
    modified=$(printf '%s' "$cells_small" | sed "$edit")
    [ "$modified" != "$cells_small" ]
    relation "$modified" recursive "$cells_all"
    test_archive changed-pointwise-operand 1
done
for edit in 's/sf_input x0_src/sf_input x0_left/' 's/) + (Makoto.Seq.get/) - (Makoto.Seq.get/' \
    's/x0_left (5 : Int)/x0_left (6 : Int)/' 's/4294967296/4294967297/'; do
    definitions=$(printf '%s' "$cells_defs" | sed "$edit")
    definitions="$definitions
"
    [ "$definitions" != "$cells_defs" ]
    defs=$(printf '%s' "$definitions" | tagged definitions)
    relation "$cells_small" recursive "$cells_all"
    test_archive changed-pointwise-declaration 1
done
echo 'Length and eight pointwise list update controls passed.'

# At termination both subranges span the requested output length.
head_defs='namespace MakotoPkg

structure m_head.T_Buffer where
  f_state : List Int
  f_block : List Int
  f_bytes : Int
deriving DecidableEq

def m_head.sf_prior : MakotoPkg.m_head.T_Buffer :=
  ({ f_state := ([(3 : Int), (4 : Int)] : List Int), f_block := ([(0 : Int), (0 : Int), (0 : Int)] : List Int), f_bytes := (0 : Int) } : MakotoPkg.m_head.T_Buffer)

def m_head.sf_initial : MakotoPkg.m_head.T_Buffer :=
  ({ f_state := ([(17 : Int), (27 : Int)] : List Int), f_block := List.replicate (3 : Nat) (0 : Int), f_bytes := (0 : Int) } : MakotoPkg.m_head.T_Buffer)

def m_head.sf_absorb (x0_b : MakotoPkg.m_head.T_Buffer) (x0_s : List Int) : MakotoPkg.m_head.T_Buffer :=
  x0_b

def m_head.sf_out (x0_b : MakotoPkg.m_head.T_Buffer) : List Int :=
  x0_b.f_state

end MakotoPkg
'
head_done='∀ (x0_data : List Int) (cr0 : MakotoPkg.m_head.T_Buffer) (t0_0 : MakotoPkg.m_head.T_Buffer) (x0_ctx : MakotoPkg.m_head.T_Buffer) (t1_0 : List Int) (x1_ctx : MakotoPkg.m_head.T_Buffer) (cw4_0 : MakotoPkg.m_head.T_Buffer) (x2_ctx : MakotoPkg.m_head.T_Buffer) (cr5 : List Int) (t2_0 : List Int) (x0_full : List Int) (x1_out : List Int) (x1_i : Int) (t3_0 : Bool),\n  (h1 : cr0 = MakotoPkg.m_head.sf_prior) →\n  (h2 : t0_0 = cr0) →\n  (h3 : x0_ctx = t0_0) →\n  (h4 : t1_0 = ([(17 : Int), (27 : Int)] : List Int)) →\n  (h5 : x1_ctx = ({ x0_ctx with f_state := t1_0 })) →\n  (h6 : cw4_0 = (MakotoPkg.m_head.sf_absorb x1_ctx x0_data)) →\n  (h7 : x2_ctx = cw4_0) →\n  (h8 : cr5 = (MakotoPkg.m_head.sf_out x2_ctx)) →\n  (h9 : t2_0 = cr5) →\n  (h10 : x0_full = t2_0) →\n  (h11 : ((Makoto.Seq.len x1_out) = (2 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (2 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x1_out w0)) ∧ ((Makoto.Seq.get x1_out w0) ≤ (255 : Int)))))) →\n  (h12 : x1_i ≤ (2 : Int)) →\n  (h13 : (Makoto.Seq.subrange x1_out (0 : Int) x1_i) = (Makoto.Seq.subrange x0_full (0 : Int) x1_i)) →\n  (h14 : t3_0 = (decide (x1_i < (2 : Int)))) →\n  (h15 : t3_0 = false) →\n  x1_out = (Makoto.Seq.subrange (MakotoPkg.m_head.sf_out (MakotoPkg.m_head.sf_absorb MakotoPkg.m_head.sf_initial x0_data)) (0 : Int) (2 : Int))'

definitions=$head_defs
defs=$(printf '%s' "$definitions" | tagged definitions)
mode="archive-replay-v80"
relation "$head_done" recursive '[[1],[1],[1]]'
test_archive prior-prefix-copy 1
mode="archive-replay-v81"
test_archive prefix-copy 0
for w in '[[1],[1]]' '[[1],[1],[1],[1]]' '[[1],[1,0],[1]]' '[[0],[1],[1]]' '[[1],[0],[1]]' '[[1],[1],[0]]'; do
    relation "$head_done" recursive "$w"
    test_archive wrong-copy-weight 1
done
for edit in 's/sf_absorb x1_ctx/sf_absorb x0_ctx/' 's/f_state := t1_0/f_block := t1_0/' \
    's/get x1_out/get x0_full/' 's/x1_i ≤ (2/x1_i ≤ (3/' \
    's/subrange x0_full/subrange x1_out/' 's/x1_i < (2/x1_i ≤ (2/' 's/t3_0 = false/t3_0 = true/' \
    's/sf_initial x0_data/sf_prior x0_data/' 's/ (2 : Int))$/ (1 : Int))/'; do
    modified=$(printf '%s' "$head_done" | sed "$edit")
    [ "$modified" != "$head_done" ]
    relation "$modified" recursive '[[1],[1],[1]]'
    test_archive bad-prefix-copy 1
done
for edit in 's/(3 : Nat)/(4 : Nat)/' 's/(27 : Int)/(26 : Int)/' 's/f_bytes : Int/f_bytes : Bool/'; do
    definitions=$(printf '%s' "$head_defs" | sed "$edit")
    definitions="$definitions
"
    [ "$definitions" != "$head_defs" ]
    defs=$(printf '%s' "$definitions" | tagged definitions)
    relation "$head_done" recursive '[[1],[1],[1]]'
    test_archive modified-copy-source 1
done
echo 'Terminated prefix, original inputs and declaration controls passed.'

# Width selected by the input mode, with one indexed output invariant.
select_defs='namespace MakotoPkg

inductive m_select.T_Mode where
  | v_First | v_Second | v_Second_224 | v_Second_256
deriving DecidableEq

structure m_select.T_Record where
  f_algorithm : MakotoPkg.m_select.T_Mode
  f_state : List Int
  f_block : List Int
  f_low : Int
  f_high : Int
deriving DecidableEq

def m_select.sf_combine (x0_initial : List Int) (x0_block : List Int) : List Int :=
  ([] : List Int)

def m_select.sf_pad (x0_block : List Int) (x0_start : Int) (x0_end : Int) : List Int :=
  ([] : List Int)

def m_select.sf_mark (x0_block : List Int) (x0_high : Int) (x0_low : Int) (x0_n : Int) : List Int :=
  ([] : List Int)

def m_select.sf_item (x0_words : List Int) (x0_i : Int) : Int :=
  (0 : Int)

def m_select.sf_finish (x0_source : MakotoPkg.m_select.T_Record) : List Int :=
  MakotoPkg.m_select.sf_combine (if (x0_source.f_low % (128 : Int)) ≥ (112 : Int) then (MakotoPkg.m_select.sf_combine x0_source.f_state (MakotoPkg.m_select.sf_pad (Makoto.Seq.update x0_source.f_block (x0_source.f_low % (128 : Int)) (128 : Int)) ((x0_source.f_low % (128 : Int)) + (1 : Int)) (128 : Int))) else x0_source.f_state) (MakotoPkg.m_select.sf_mark (if (x0_source.f_low % (128 : Int)) ≥ (112 : Int) then (List.replicate (128 : Nat) (0 : Int)) else (MakotoPkg.m_select.sf_pad (Makoto.Seq.update x0_source.f_block (x0_source.f_low % (128 : Int)) (128 : Int)) ((x0_source.f_low % (128 : Int)) + (1 : Int)) (128 : Int))) (Makoto.bor (64 : Nat) false ((x0_source.f_high * (8 : Int)) % (18446744073709551616 : Int)) (x0_source.f_low / (2305843009213693952 : Int))) ((x0_source.f_low * (8 : Int)) % (18446744073709551616 : Int)) (8 : Int))

def m_select.sf_selected (x0_source : MakotoPkg.m_select.T_Record) (x0_out : List Int) : Prop :=
  ((Makoto.Seq.len x0_out) ≤ (64 : Int)) ∧ (∀ b1_i : Int, (((0 : Int) ≤ b1_i) ∧ (b1_i < (Makoto.Seq.len x0_out))) → ((Makoto.Seq.get x0_out b1_i) = (MakotoPkg.m_select.sf_item (MakotoPkg.m_select.sf_finish x0_source) b1_i)))

end MakotoPkg
'
select_done='∀ (x0_source : MakotoPkg.m_select.T_Record) (x0_out : List Int) (t0_0 : MakotoPkg.m_select.T_Mode) (t1_0 : Int) (t1_1 : Int) (t1_2 : Int) (t1_3 : Int) (t1_4 : Int) (x0_width : Int) (t2_0 : Int) (t3_0 : Bool) (x0_state : List Int) (x0_block : List Int) (t4_0 : Int) (t5_0 : Int) (x0_used : Int) (t6_0 : Int) (x1_block : List Int) (t7_0 : Int) (cw19_0 : List Int) (x2_block : List Int) (t8_0 : Bool) (cw22_0 : List Int) (x1_state : List Int) (t9_0 : List Int) (x3_block : List Int) (x2_state : List Int) (x4_block : List Int) (t10_0 : Int) (t11_0 : Int) (t12_0 : Int) (t13_0 : Int) (x0_high_bits : Int) (t14_0 : Int) (t15_0 : Int) (cw32_0 : List Int) (x5_block : List Int) (cw33_0 : List Int) (x3_state : List Int) (x1_out : List Int) (x1_i : Int) (t16_0 : Bool),\n  (h1 : t0_0 = x0_source.f_algorithm) →\n  (h2 : (t0_0 = MakotoPkg.m_select.T_Mode.v_First) → (t1_0 = (48 : Int))) →\n  (h3 : (t0_0 = MakotoPkg.m_select.T_Mode.v_Second) → (t1_1 = (64 : Int))) →\n  (h4 : (t0_0 = MakotoPkg.m_select.T_Mode.v_Second_224) → (t1_2 = (28 : Int))) →\n  (h5 : (t0_0 = MakotoPkg.m_select.T_Mode.v_Second_256) → (t1_3 = (32 : Int))) →\n  (h6 : (t0_0 = MakotoPkg.m_select.T_Mode.v_First) → (t1_4 = t1_0)) →\n  (h7 : (t0_0 = MakotoPkg.m_select.T_Mode.v_Second) → (t1_4 = t1_1)) →\n  (h8 : (t0_0 = MakotoPkg.m_select.T_Mode.v_Second_224) → (t1_4 = t1_2)) →\n  (h9 : (t0_0 = MakotoPkg.m_select.T_Mode.v_Second_256) → (t1_4 = t1_3)) →\n  (h10 : x0_width = t1_4) →\n  (h11 : t2_0 = (Makoto.Seq.len x0_out)) →\n  (h12 : t3_0 = (decide (t2_0 ≠ x0_width))) →\n  (h13 : t3_0 = false) →\n  (h14 : x0_state = x0_source.f_state) →\n  (h15 : x0_block = x0_source.f_block) →\n  (h16 : t4_0 = x0_source.f_low) →\n  (h17 : t5_0 = (t4_0 % (128 : Int))) →\n  (h18 : x0_used = t5_0) →\n  (h19 : t6_0 = x0_used) →\n  (h20 : x1_block = (Makoto.Seq.update x0_block t6_0 (128 : Int))) →\n  (h21 : t7_0 = (x0_used + (1 : Int))) →\n  (h22 : cw19_0 = (MakotoPkg.m_select.sf_pad x1_block t7_0 (128 : Int))) →\n  (h23 : x2_block = cw19_0) →\n  (h24 : t8_0 = (decide (x0_used ≥ (112 : Int)))) →\n  (h25 : (t8_0 = true) → (cw22_0 = (MakotoPkg.m_select.sf_combine x0_state x2_block))) →\n  (h26 : (t8_0 = true) → (x1_state = cw22_0)) →\n  (h27 : (t8_0 = true) → (t9_0 = (List.replicate (128 : Nat) (0 : Int)))) →\n  (h28 : (t8_0 = true) → (x3_block = t9_0)) →\n  (h29 : (t8_0 = true) → (x2_state = x1_state)) →\n  (h30 : (t8_0 = false) → (x2_state = x0_state)) →\n  (h31 : (t8_0 = true) → (x4_block = x3_block)) →\n  (h32 : (t8_0 = false) → (x4_block = x2_block)) →\n  (h33 : t10_0 = x0_source.f_high) →\n  (h34 : t11_0 = ((t10_0 * (8 : Int)) % (18446744073709551616 : Int))) →\n  (h35 : t12_0 = x0_source.f_low) →\n  (h36 : t13_0 = (t12_0 / (2305843009213693952 : Int))) →\n  (h37 : x0_high_bits = (Makoto.bor (64 : Nat) false t11_0 t13_0)) →\n  (h38 : t14_0 = x0_source.f_low) →\n  (h39 : t15_0 = ((t14_0 * (8 : Int)) % (18446744073709551616 : Int))) →\n  (h40 : cw32_0 = (MakotoPkg.m_select.sf_mark x4_block x0_high_bits t15_0 (8 : Int))) →\n  (h41 : x5_block = cw32_0) →\n  (h42 : cw33_0 = (MakotoPkg.m_select.sf_combine x2_state x5_block)) →\n  (h43 : x3_state = cw33_0) →\n  (h44 : (Makoto.Seq.len x1_out) = (Makoto.Seq.len x0_out)) →\n  (h45 : x1_i ≤ x0_width) →\n  (h46 : ∀ b0_j : Int, (((0 : Int) ≤ b0_j) ∧ (b0_j < x1_i)) → ((Makoto.Seq.get x1_out b0_j) = (MakotoPkg.m_select.sf_item x3_state b0_j))) →\n  (h47 : t16_0 = (decide (x1_i < x0_width))) →\n  (h48 : t16_0 = false) →\n  (true = true) → (MakotoPkg.m_select.sf_selected x0_source x1_out)'

definitions=$select_defs
defs=$(printf '%s' "$definitions" | tagged definitions)
mode="archive-replay-v81"
relation "$select_done" recursive '[[1],[1],[1]]'
test_archive prior-selected-output 1
mode="archive-replay-v82"
test_archive selected-output 0
for w in '[[1],[1]]' '[[1],[1],[1],[1]]' '[[1,0],[1],[1]]' '[[0],[1],[1]]' '[[1],[0],[1]]' '[[1],[1],[0]]'; do
    relation "$select_done" recursive "$w"
    test_archive invalid-selected-arm 1
done
# The mode width can change within the checked upper bound of 64.
modified=$(printf '%s' "$select_done" | sed 's/t1_0 = (48 : Int)/t1_0 = (49 : Int)/')
[ "$modified" != "$select_done" ]
relation "$modified" recursive '[[1],[1],[1]]'
test_archive alternate-selected-width 0
for edit in 's/t1_0 = (48 : Int)/t1_0 = (65 : Int)/' 's/v_First/v_Second/' \
    's/sf_combine x2_state x5_block/sf_combine x2_state x4_block/' \
    's/x1_i ≤ x0_width/x1_i ≤ x1_i/' 's/get x1_out b0_j/get x0_out b0_j/' \
    's/sf_item x3_state/sf_item x2_state/' 's/x1_i < x0_width/x1_i ≤ x0_width/' \
    's/t16_0 = false/t16_0 = true/' 's/sf_selected x0_source x1_out/sf_selected x0_source x0_out/'; do
    modified=$(printf '%s' "$select_done" | sed "$edit")
    [ "$modified" != "$select_done" ]
    relation "$modified" recursive '[[1],[1],[1]]'
    test_archive invalid-selected-output 1
done
for edit in 's/sf_item (MakotoPkg/sf_other (MakotoPkg/' 's/b1_i/x0_out/g'; do
    definitions=$(printf '%s' "$select_defs" | sed "$edit")
    definitions="$definitions
"
    [ "$definitions" != "$select_defs" ]
    defs=$(printf '%s' "$definitions" | tagged definitions)
    relation "$select_done" recursive '[[1],[1],[1]]'
    test_archive modified-selection 1
done
echo 'Mode, width, output predicate and false leaf controls passed.'

# Modes choose distinct lists, with a typed zero-filled buffer.
pick_defs='namespace MakotoPkg

inductive m_pick.T_Mode where
  | v_One | v_Two
deriving DecidableEq

structure m_pick.T_Config where
  f_algorithm : MakotoPkg.m_pick.T_Mode
  f_state : List Int
  f_block : List Int
  f_low : Int
  f_high : Int
deriving DecidableEq

def m_pick.sf_initial (x0_kind : MakotoPkg.m_pick.T_Mode) : MakotoPkg.m_pick.T_Config :=
  ({ f_algorithm := x0_kind, f_state := match x0_kind with | MakotoPkg.m_pick.T_Mode.v_One => ([(0 : Int), (18446744073709551615 : Int)] : List Int) | MakotoPkg.m_pick.T_Mode.v_Two => ([(15 : Int), (7 : Int)] : List Int), f_block := List.replicate (3 : Nat) (0 : Int), f_low := (0 : Int), f_high := (0 : Int) } : MakotoPkg.m_pick.T_Config)

end MakotoPkg
'
pick_source='∀ (x0_tag : MakotoPkg.m_pick.T_Mode) (x0_a : List Int) (x0_b : List Int) (x0_chosen : List Int) (x0_state : List Int) (x0_empty : List Int) (x0_out : MakotoPkg.m_pick.T_Config),\n  (h1 : (x0_tag = MakotoPkg.m_pick.T_Mode.v_One) → (x0_a = ([(0 : Int), (18446744073709551615 : Int)] : List Int))) →\n  (h2 : (x0_tag = MakotoPkg.m_pick.T_Mode.v_Two) → (x0_b = ([(15 : Int), (7 : Int)] : List Int))) →\n  (h3 : (x0_tag = MakotoPkg.m_pick.T_Mode.v_One) → (x0_chosen = x0_a)) →\n  (h4 : (x0_tag = MakotoPkg.m_pick.T_Mode.v_Two) → (x0_chosen = x0_b)) →\n  (h5 : x0_state = x0_chosen) →\n  (h6 : x0_empty = (List.replicate (3 : Nat) (0 : Int))) →\n  (h7 : x0_out = ({ f_algorithm := x0_tag, f_state := x0_state, f_block := x0_empty, f_low := (0 : Int), f_high := (0 : Int) } : MakotoPkg.m_pick.T_Config)) →\n  x0_out = (MakotoPkg.m_pick.sf_initial x0_tag)'

definitions=$pick_defs
defs=$(printf '%s' "$definitions" | tagged definitions)
pick_five='[[1],[1],[1],[1],[1]]'
mode="archive-replay-v82"
relation "$pick_source" recursive "$pick_five"
test_archive prior-mode-record 1
mode="archive-replay-v83"
test_archive mode-record 0
for w in '[[1],[1],[1],[1]]' '[[1],[1],[1],[1],[1],[1]]' '[[1,0],[1],[1],[1],[1]]'; do
    relation "$pick_source" recursive "$w"
    test_archive wrong-mode-fields 1
done
for n in 1 2 3 4 5; do
    w=$(printf '%s' "$pick_five" | sed "s/1/0/$n")
    relation "$pick_source" recursive "$w"
    test_archive missing-mode-proof 1
done
for edit in 's/18446744073709551615/0/' 's/(7 : Int)/(2 : Int)/' \
    's/v_Two/v_One/' 's/x0_chosen = x0_b/x0_chosen = x0_a/' 's/x0_state = x0_chosen/x0_state = x0_b/' \
    's/3 : Nat/4 : Nat/' 's/f_state := x0_state/f_state := x0_b/' 's/f_high := (0/f_high := (1/'; do
    modified=$(printf '%s' "$pick_source" | sed "$edit")
    [ "$modified" != "$pick_source" ]
    relation "$modified" recursive "$pick_five"
    test_archive wrong-mode-arm 1
done
for edit in 's/v_Two/v_Two | v_Three/' 's/v_Two/v_One/' 's/f_high : Int/f_high : Bool/' \
    's/(7 : Int)/(9 : Int)/' 's/(3 : Nat)/(1 : Nat)/' 's/match x0_kind/match x0_other/'; do
    definitions=$(printf '%s' "$pick_defs" | sed "$edit")
    definitions="$definitions
"
    [ "$definitions" != "$pick_defs" ]
    defs=$(printf '%s' "$definitions" | tagged definitions)
    relation "$pick_source" recursive "$pick_five"
    test_archive changed-mode-fields 1
done
echo 'Mode table, literal assignment and all projected fields checked.'

# The caller keeps the success equivalence only under mode preservation.
width_defs='namespace MakotoPkg

inductive m_width.T_Mode where
  | v_One | v_Two
deriving DecidableEq

structure m_width.T_Config where
  f_algorithm : MakotoPkg.m_width.T_Mode
  f_state : List Int
  f_block : List Int
  f_low : Int
  f_high : Int
deriving DecidableEq

def m_width.sf_start (x0_kind : MakotoPkg.m_width.T_Mode) : MakotoPkg.m_width.T_Config :=
  ({ f_algorithm := x0_kind, f_state := match x0_kind with | MakotoPkg.m_width.T_Mode.v_One => ([(0 : Int), (18446744073709551615 : Int)] : List Int) | MakotoPkg.m_width.T_Mode.v_Two => ([(15 : Int), (7 : Int)] : List Int), f_block := List.replicate (3 : Nat) (0 : Int), f_low := (0 : Int), f_high := (0 : Int) } : MakotoPkg.m_width.T_Config)

def m_width.sf_copy (x0_buf : MakotoPkg.m_width.T_Config) (x0_src : List Int) (x0_n : Int) : MakotoPkg.m_width.T_Config :=
  x0_buf

def m_width.sf_advanced (x0_prev : MakotoPkg.m_width.T_Config) (x0_data : List Int) (x0_n : Int) : MakotoPkg.m_width.T_Config :=
  ({ f_algorithm := x0_prev.f_algorithm, f_state := (MakotoPkg.m_width.sf_copy x0_prev x0_data x0_n).f_state, f_block := (MakotoPkg.m_width.sf_copy x0_prev x0_data x0_n).f_block, f_low := (x0_prev.f_low + (x0_n % (18446744073709551616 : Int))) % (18446744073709551616 : Int), f_high := if ((x0_prev.f_low + (x0_n % (18446744073709551616 : Int))) % (18446744073709551616 : Int)) < x0_prev.f_low then ((x0_prev.f_high + (1 : Int)) % (18446744073709551616 : Int)) else x0_prev.f_high } : MakotoPkg.m_width.T_Config)

def m_width.sf_push (x0_before : MakotoPkg.m_width.T_Config) (x0_data : List Int) : MakotoPkg.m_width.T_Config :=
  MakotoPkg.m_width.sf_advanced x0_before x0_data (Makoto.Seq.len x0_data)

def m_width.sf_count (x0_kind : MakotoPkg.m_width.T_Mode) : Int :=
  match x0_kind with | MakotoPkg.m_width.T_Mode.v_One => (2 : Int) | MakotoPkg.m_width.T_Mode.v_Two => (3 : Int)

end MakotoPkg
'
width_source='∀ (x0_kind : MakotoPkg.m_width.T_Mode) (x0_bytes : List Int) (x0_start : MakotoPkg.m_width.T_Config) (x0_alias : MakotoPkg.m_width.T_Config) (x0_input : MakotoPkg.m_width.T_Config) (x0_next : MakotoPkg.m_width.T_Config) (x0_final : MakotoPkg.m_width.T_Config) (x0_ok : Bool) (x0_written : List Int) (x0_answer : Bool) (x0_output : List Int),\n  (h1 : x0_start = (MakotoPkg.m_width.sf_start x0_kind)) →\n  (h2 : x0_alias = x0_start) →\n  (h3 : x0_input = x0_alias) →\n  (h4 : x0_next = (MakotoPkg.m_width.sf_push x0_input x0_bytes)) →\n  (h5 : x0_final = x0_next) →\n  (h6 : (x0_ok = true) ↔ ((Makoto.Seq.len x0_written) = (MakotoPkg.m_width.sf_count x0_final.f_algorithm))) →\n  (h7 : x0_output = x0_written) →\n  (h8 : x0_answer = x0_ok) →\n  (x0_answer = true) ↔ ((Makoto.Seq.len x0_output) = (MakotoPkg.m_width.sf_count x0_kind))'

definitions=$width_defs
defs=$(printf '%s' "$definitions" | tagged definitions)
mode="archive-replay-v83"
relation "$width_source" contextual '[[1]]'
test_archive prior-mode-width 1
mode="archive-replay-v84"
test_archive preserved-mode-width 0
for w in '[[1],[1]]' '[[1,0]]' '[[0]]'; do
    relation "$width_source" contextual "$w"
    test_archive invalid-width-weight 1
done
for edit in 's/sf_start x0_kind/sf_start x0_alias/' 's/x0_alias = x0_start/x0_alias = x0_final/' \
    's/sf_push x0_input/sf_push x0_final/' 's/x0_final = x0_next/x0_final = x0_input/' \
    's/x0_ok = true/x0_ok = false/' 's/↔/→/' 's/x0_output = x0_written/x0_output = x0_bytes/' \
    's/x0_answer = x0_ok/x0_answer = x0_answer/' 's/sf_count x0_kind/sf_count x0_alias.f_algorithm/'; do
    modified=$(printf '%s' "$width_source" | sed "$edit")
    [ "$modified" != "$width_source" ]
    relation "$modified" contextual '[[1]]'
    test_archive wrong-mode-width 1
done
for edit in 's/f_algorithm := x0_kind/f_algorithm := MakotoPkg.m_width.T_Mode.v_One/' \
    's/f_algorithm := x0_prev.f_algorithm/f_algorithm := MakotoPkg.m_width.T_Mode.v_One/' \
    's/sf_copy x0_prev/sf_other x0_prev/g' 's/Makoto.Seq.len x0_data/(0 : Int)/'; do
    definitions=$(printf '%s' "$width_defs" | sed "$edit")
    definitions="$definitions
"
    [ "$definitions" != "$width_defs" ]
    defs=$(printf '%s' "$definitions" | tagged definitions)
    relation "$width_source" contextual '[[1]]'
    test_archive modified-width-field 1
done
echo 'Result equivalence, preserved field and stale alias controls passed.'

# A surrogate cannot be a valid scalar for any callback result.
held_pair='namespace MakotoPkg

structure m_read.T_Pair where
  f_value : Int
  f_next : Int
deriving DecidableEq

def m_read.sf_amount (x0_bytes : List Int) (x0_at : Int) (x0_extent : Int) : Int :=
  @dite Int ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_bytes)) → (((0 : Int) ≤ (Makoto.Seq.get x0_bytes w0)) ∧ ((Makoto.Seq.get x0_bytes w0) ≤ (255 : Int))))) ∧ ((((0 : Int) ≤ x0_at) ∧ ((0 : Int) ≤ x0_extent)) ∧ ((x0_at + x0_extent) ≤ (Makoto.Seq.len x0_bytes)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_extent = (0 : Int) then (0 : Int) else ((Makoto.Seq.get x0_bytes x0_at) + ((256 : Int) * (MakotoPkg.m_read.sf_amount x0_bytes (x0_at + (1 : Int)) (x0_extent - (1 : Int)))))) (fun g0 => (0 : Int))
termination_by (x0_extent + (1 : Int)).toNat
decreasing_by makoto_decreasing

end MakotoPkg
'
held_test='¬(match (some ({ f_value := (55552 : Int), f_next := (4 : Int) } : MakotoPkg.m_read.T_Pair)) with | some b3_pair => ((((((((0 : Int) ≤ b3_pair.f_next) ∧ (b3_pair.f_next ≤ (4 : Int))) ∧ ((4 : Int) ≤ (Makoto.Seq.len ([(0 : Int), (217 : Int), (0 : Int), (0 : Int)] : List Int)))) ∧ (b3_pair.f_next = ((0 : Int) + (4 : Int)))) ∧ (b3_pair.f_value = (MakotoPkg.m_read.sf_amount ([(0 : Int), (217 : Int), (0 : Int), (0 : Int)] : List Int) (0 : Int) (4 : Int)))) ∧ (b3_pair.f_value ≤ (1114111 : Int))) ∧ ((b3_pair.f_value < (55296 : Int)) ∨ (b3_pair.f_value > (57343 : Int)))) | none => (((((4 : Int) > (Makoto.Seq.len ([(0 : Int), (217 : Int), (0 : Int), (0 : Int)] : List Int))) ∨ (((0 : Int) + (4 : Int)) > (4 : Int))) ∨ ((MakotoPkg.m_read.sf_amount ([(0 : Int), (217 : Int), (0 : Int), (0 : Int)] : List Int) (0 : Int) (4 : Int)) > (1114111 : Int))) ∨ (((55296 : Int) ≤ (MakotoPkg.m_read.sf_amount ([(0 : Int), (217 : Int), (0 : Int), (0 : Int)] : List Int) (0 : Int) (4 : Int))) ∧ ((MakotoPkg.m_read.sf_amount ([(0 : Int), (217 : Int), (0 : Int), (0 : Int)] : List Int) (0 : Int) (4 : Int)) ≤ (57343 : Int)))))'

definitions=$held_pair
defs=$(printf '%s' "$definitions" | tagged definitions)
mode="archive-replay-v84"
relation "$held_test" contextual '[[1]]'
test_archive prior-held-result 1
mode="archive-replay-v85"
test_archive ruled-out-surrogate 0
# A contradiction in the cursor guard can be checked even before
# the recursive call. Preserve both prior acceptance and bad-weight refusal.
modified=$(printf '%s' "$held_test" | sed 's/f_next := (4/f_next := (5/')
[ "$modified" != "$held_test" ]
mode="archive-replay-v84"
relation "$modified" contextual '[[1]]'
test_archive earlier-cursor-contradiction 0
mode="archive-replay-v85"
test_archive retained-cursor-contradiction 0
relation "$modified" contextual '[[0]]'
test_archive retained-cursor-bad-weight 1
for w in '[[0]]' '[[1,0]]' '[[1],[1]]' '[[-1]]'; do
    relation "$held_test" contextual "$w"
    test_archive bad-surrogate-matrix 1
done
# An ordinary literal encoded by the supplied four bytes passes all
# positive conditions. Denying that property must fail.
modified=$(printf '%s' "$held_test" | sed 's/(55552 : Int)/(65 : Int)/;s/(0 : Int), (217 : Int)/(65 : Int), (0 : Int)/g')
relation "$modified" contextual '[[1]]'
test_archive false-surrogate-rejection 1
for edit in 's/(55552 : Int)/(57344 : Int)/' 's/(55552 : Int)/(55295 : Int)/' \
    's/(217 : Int)/(256 : Int)/g' \
    's/b3_pair.f_value </b3_pair.f_value >/' 's/b3_pair.f_value =/b3_pair.f_next =/' \
    's/(57343 : Int)/(55297 : Int)/' 's/sf_amount/sf_missing/' 's/b3_pair.f_next/b4_old.f_next/'; do
    modified=$(printf '%s' "$held_test" | sed "$edit")
    [ "$modified" != "$held_test" ]
    relation "$modified" contextual '[[1]]'
    test_archive changed-scalar-guards 1
done
for edit in 's/f_next : Int/f_next : Bool/' 's/x0_extent - (1/x0_extent - (2/' \
    's/(256 : Int)/(128 : Int)/' 's/x0_extent/x0_bytes/g' 's/decreasing_by makoto_decreasing/decreasing_by other/'; do
    definitions=$(printf '%s' "$held_pair" | sed "$edit")
    definitions="$definitions
"
    [ "$definitions" != "$held_pair" ]
    defs=$(printf '%s' "$definitions" | tagged definitions)
    relation "$held_test" contextual '[[1]]'
    test_archive wrong-held-definition 1
done
echo 'Held integer result, surrogate exclusion and nonzero width controls passed.'

# A successful one-byte assignment cannot return an empty result.
held_empty='namespace MakotoPkg

def m_view.sf_scan (x0_src : List Int) (x0_i : Int) (x0_n : Int) (x0_acc : Int) : Prop :=
  False

def m_view.sf_trailing (x0_byte : Int) : Int :=
  (0 : Int)

def m_view.sf_second_ok (x0_a : Int) (x0_b : Int) : Prop :=
  False

def m_view.sf_check (x0_bytes : List Int) (x0_at : Int) (x0_stop : Int) : Prop :=
  @dite Prop ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_bytes)) → (((0 : Int) ≤ (Makoto.Seq.get x0_bytes w0)) ∧ ((Makoto.Seq.get x0_bytes w0) ≤ (255 : Int))))) ∧ (((0 : Int) ≤ x0_at) ∧ ((x0_at ≤ x0_stop) ∧ (x0_stop ≤ (Makoto.Seq.len x0_bytes))))) (Classical.propDecidable _) (fun g0 => if c1 : x0_at = x0_stop then True else (let b4_lead : Int := Makoto.Seq.get x0_bytes x0_at; if c2 : b4_lead < (128 : Int) then (MakotoPkg.m_view.sf_check x0_bytes (x0_at + (1 : Int)) x0_stop) else (if c3 : (x0_stop - x0_at) ≥ (16 : Int) then (MakotoPkg.m_view.sf_scan x0_bytes x0_at x0_stop (0 : Int)) else (@dite Prop (if c5 : b4_lead < (194 : Int) then True else (b4_lead > (244 : Int))) (Classical.propDecidable _) (fun c4 => False) (fun c4 => if c6 : (MakotoPkg.m_view.sf_trailing (Makoto.Seq.get x0_bytes x0_at)) ≤ (0 : Int) then False else (let b5_stop : Int := (x0_at + (1 : Int)) + (MakotoPkg.m_view.sf_trailing b4_lead); @dite Prop (@dite Prop (if c9 : b5_stop ≤ x0_stop then (MakotoPkg.m_view.sf_second_ok b4_lead (Makoto.Seq.get x0_bytes (x0_at + (1 : Int)))) else False) (Classical.propDecidable _) (fun c8 => let m0 : Int := x0_at + (1 : Int); let m1 : Int := b5_stop; ∀ b6_i : Int, if c10 : (m0 ≤ b6_i) ∧ (b6_i < m1) then (let b7_chain : Int := (128 : Int); let b8_chain : Int := Makoto.Seq.get x0_bytes b6_i; let b9_chain : Int := (191 : Int); if c11 : b7_chain ≤ b8_chain then (b8_chain ≤ b9_chain) else False) else True) (fun c8 => False)) (Classical.propDecidable _) (fun c7 => MakotoPkg.m_view.sf_check x0_bytes b5_stop x0_stop) (fun c7 => False))))))) (fun g0 => False)
termination_by ((x0_stop - x0_at) + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_view.sf_all (x0_bytes : List Int) (x0_at : Int) (x0_stop : Int) : Prop :=
  (((0 : Int) ≤ x0_at) ∧ ((x0_at ≤ x0_stop) ∧ (x0_stop ≤ (Makoto.Seq.len x0_bytes)))) ∧ (MakotoPkg.m_view.sf_check x0_bytes x0_at x0_stop)

structure m_store.T_Output where
  f_bytes : List Int
  f_used : Int
deriving DecidableEq

def m_store.sf_empty_value : MakotoPkg.m_store.T_Output :=
  ({ f_bytes := List.replicate (65535 : Nat) (0 : Int), f_used := (0 : Int) } : MakotoPkg.m_store.T_Output)

end MakotoPkg
'
held_transfer='¬(((true = true) ↔ (((Makoto.Seq.len ([(0 : Int)] : List Int)) ≤ (65535 : Int)) ∧ (MakotoPkg.m_view.sf_all ([(0 : Int)] : List Int) (0 : Int) (Makoto.Seq.len ([(0 : Int)] : List Int))))) ∧ (((((Makoto.Seq.len ([(0 : Int)] : List Int)) ≤ (65535 : Int)) ∧ (∀ b3_index : Int, (((0 : Int) ≤ b3_index) ∧ (b3_index < (Makoto.Seq.len ([(0 : Int)] : List Int)))) → ((Makoto.Seq.get ([(0 : Int)] : List Int) b3_index) < (128 : Int)))) → (true = true)) ∧ ((((Makoto.Seq.len ([(0 : Int)] : List Int)) = (2 : Int)) → ((true = true) ↔ ((((Makoto.Seq.get ([(0 : Int)] : List Int) (0 : Int)) < (128 : Int)) ∧ ((Makoto.Seq.get ([(0 : Int)] : List Int) (1 : Int)) < (128 : Int))) ∨ ((((194 : Int) ≤ (Makoto.Seq.get ([(0 : Int)] : List Int) (0 : Int))) ∧ ((Makoto.Seq.get ([(0 : Int)] : List Int) (0 : Int)) ≤ (223 : Int))) ∧ (((128 : Int) ≤ (Makoto.Seq.get ([(0 : Int)] : List Int) (1 : Int))) ∧ ((Makoto.Seq.get ([(0 : Int)] : List Int) (1 : Int)) ≤ (191 : Int))))))) ∧ (((true = true) → ((((MakotoPkg.m_store.sf_empty_value.f_used) = (Makoto.Seq.len ([(0 : Int)] : List Int))) ∧ ((MakotoPkg.m_store.sf_empty_value.f_used) ≤ (Makoto.Seq.len (MakotoPkg.m_store.sf_empty_value.f_bytes)))) ∧ ((Makoto.Seq.subrange (MakotoPkg.m_store.sf_empty_value.f_bytes) (0 : Int) (MakotoPkg.m_store.sf_empty_value.f_used)) = ([(0 : Int)] : List Int)))) ∧ ((¬(true = true)) → (MakotoPkg.m_store.sf_empty_value = MakotoPkg.m_store.sf_empty_value))))))'

definitions=$held_empty
defs=$(printf '%s' "$definitions" | tagged definitions)
mode="archive-replay-v85"
relation "$held_transfer" contextual '[[1]]'
test_archive prior-held-proposition 1
mode="archive-replay-v86"
test_archive mismatched-length 0
# A contradiction in the capacity guard can be checked even before
# the recursive call. Preserve both prior acceptance and bad-weight refusal.
modified=$(printf '%s' "$held_transfer" | sed 's/(65535 : Int)/(0 : Int)/g')
[ "$modified" != "$held_transfer" ]
mode="archive-replay-v85"
relation "$modified" contextual '[[1]]'
test_archive earlier-capacity-contradiction 0
mode="archive-replay-v86"
test_archive retained-capacity-contradiction 0
relation "$modified" contextual '[[0]]'
test_archive retained-capacity-bad-weight 1
for w in '[[0]]' '[[1,0]]' '[[1],[1]]' '[[-1]]'; do
    relation "$held_transfer" contextual "$w"
    test_archive bad-held-proposition-matrix 1
done
for edit in 's/\[(0 : Int)\]/[(256 : Int)]/g' 's/\[(0 : Int)\]/[(0 : Int), (1 : Int)]/g' \
    's/true = true/true = false/g' 's/sf_empty_value.f_used/sf_empty_value.f_bytes/' \
    's/sf_all/sf_check/' 's/b3_index : Int/b4_local : Int/'; do
    modified=$(printf '%s' "$held_transfer" | sed "$edit")
    [ "$modified" != "$held_transfer" ]
    relation "$modified" contextual '[[1]]'
    test_archive changed-output-transfer 1
done
# A single zero in one occupied byte satisfies the output equation.
# Flipping the occupancy alone therefore falsifies the rejection.
for edit in 's/f_used := (0/f_used := (1/' 's/f_bytes : List Int/f_bytes : Int/' \
    's/x0_at + (1/x0_at + (2/' 's/x0_stop/x0_at/g' 's/65535 : Nat/0 : Nat/' \
    's/decreasing_by makoto_decreasing/decreasing_by other/'; do
    definitions=$(printf '%s' "$held_empty" | sed "$edit")
    definitions="$definitions
"
    [ "$definitions" != "$held_empty" ]
    defs=$(printf '%s' "$definitions" | tagged definitions)
    relation "$held_transfer" contextual '[[1]]'
    test_archive wrong-held-output 1
done
echo 'Opaque proposition, output occupancy and binder controls passed.'

# Presence and unpacked fields are separate columns. A four-byte read
# needs at least four bytes of progress even after all type bounds.

read_decls='namespace MakotoPkg

structure m_input.T_Step where
  f_value : Int
  f_next : Int
deriving DecidableEq

end MakotoPkg
'
definitions=$read_decls
defs=$(printf '%s' "$definitions" | tagged definitions)
read_progress='∀ (x0_src : List Int) (x2_offset : Int) (x0_limit : Int) (r7 : Option MakotoPkg.m_input.T_Step) (b4_event : MakotoPkg.m_input.T_Step),\n  (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_src)) ∧ (((Makoto.Seq.len x0_src) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_src)) → (((0 : Int) ≤ (Makoto.Seq.get x0_src w0)) ∧ ((Makoto.Seq.get x0_src w0) ≤ (255 : Int))))))) →\n  (h2 : ((0 : Int) ≤ x2_offset) ∧ (x2_offset ≤ (18446744073709551615 : Int))) →\n  (h3 : ((0 : Int) ≤ x0_limit) ∧ (x0_limit ≤ (18446744073709551615 : Int))) →\n  (h4 : ∀ w0 : MakotoPkg.m_input.T_Step, (r7 = (some w0)) → ((((0 : Int) ≤ w0.f_value) ∧ (w0.f_value ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ w0.f_next) ∧ (w0.f_next ≤ (18446744073709551615 : Int))))) →\n  (h5 : (Option.isSome r7) = true) →\n  (h6 : r7 = (some b4_event)) →\n  (h7 : (((0 : Int) ≤ b4_event.f_value) ∧ (b4_event.f_value ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ b4_event.f_next) ∧ (b4_event.f_next ≤ (18446744073709551615 : Int)))) →\n  (h8 : (((x2_offset ≤ b4_event.f_next) ∧ (b4_event.f_next ≤ x0_limit)) ∧ (x0_limit ≤ (Makoto.Seq.len x0_src))) ∧ (b4_event.f_next = (x2_offset + (4 : Int)))) →\n  (((0 : Int) ≤ x2_offset) ∧ ((0 : Int) ≤ (4 : Int))) ∧ ((x2_offset + (4 : Int)) ≤ (Makoto.Seq.len x0_src))'
read_weights='[[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,1]]'
mode="archive-replay-v86"
relation "$read_progress" contextual "$read_weights"
test_archive earlier-progress 1
mode="archive-replay-v87"
test_archive projected-progress 0
for w in '[[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]' \
    '[[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0]]' \
    '[[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,1,0]]' \
    '[[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,1]]' \
    '[[-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,1]]'; do
    relation "$read_progress" contextual "$w"
    test_archive bad-progress-rows 1
done
relation "$read_progress" contextual "[[1],$read_weights]"
test_archive malformed-progress-weights 1
relation "$read_progress" direct "$read_weights"
test_archive wrong-progress-selector 1

modified=$(printf '%s' "$read_progress" | sed 's/(4 : Int)/(6 : Int)/g')
relation "$modified" contextual "$read_weights"
test_archive changed-consistent-width 0
for edit in 's/+ (4 : Int)/+ (3 : Int)/' \
    's/(4 : Int)/(5 : Int)/2;s/(4 : Int)/(5 : Int)/2' \
    's/(some b4_event)/(some r7)/' \
    's/Option.isSome r7) = true/Option.isSome r7) = false/' \
    's/f_next ≤ x0_limit/f_next ≤ x2_offset/' \
    's/b4_event\.f_next/b4_event.f_other/' \
    's/x2_offset/x8_seen/g' \
    's/x2_offset/x0_limit/g' \
    's/≤ x0_limit/≤ x0_src/' \
    's/r7 : Option/r7 : List/' \
    's/w0\.f_next/b4_event.f_next/'; do
    modified=$(printf '%s' "$read_progress" | sed "$edit")
    [ "$modified" != "$read_progress" ]
    relation "$modified" contextual "$read_weights"
    test_archive changed-progress-statement 1
done
for edit in 's/f_next : Int/f_next : Bool/' \
    's/f_next : Int/f_start : Int/' \
    's/f_value : Int/f_next : Int/' \
    's/deriving DecidableEq/f_extra : Int/' \
    's/structure/inductive/'; do
    modified=$(printf '%s' "$read_decls" | sed "$edit")
    modified="$modified
"
    [ "$modified" != "$read_decls" ]
    definitions=$modified
    defs=$(printf '%s' "$definitions" | tagged definitions)
    relation "$read_progress" contextual "$read_weights"
    test_archive changed-progress-declaration 1
done

read_decls='namespace MakotoPkg

structure m_input.T_Pair where
  f_low : Int
  f_high : Int
  f_next : Int
deriving DecidableEq

end MakotoPkg
'
definitions=$read_decls
defs=$(printf '%s' "$definitions" | tagged definitions)
read_paired='∀ (x0_src : List Int) (x2_offset : Int) (x0_limit : Int) (r7 : Option MakotoPkg.m_input.T_Pair) (b4_event : MakotoPkg.m_input.T_Pair),\n  (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_src)) ∧ (((Makoto.Seq.len x0_src) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_src)) → (((0 : Int) ≤ (Makoto.Seq.get x0_src w0)) ∧ ((Makoto.Seq.get x0_src w0) ≤ (255 : Int))))))) →\n  (h2 : ((0 : Int) ≤ x2_offset) ∧ (x2_offset ≤ (18446744073709551615 : Int))) →\n  (h3 : ((0 : Int) ≤ x0_limit) ∧ (x0_limit ≤ (18446744073709551615 : Int))) →\n  (h4 : ∀ w0 : MakotoPkg.m_input.T_Pair, (r7 = (some w0)) → ((((0 : Int) ≤ w0.f_low) ∧ (w0.f_low ≤ (18446744073709551615 : Int))) ∧ ((((0 : Int) ≤ w0.f_high) ∧ (w0.f_high ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ w0.f_next) ∧ (w0.f_next ≤ (18446744073709551615 : Int)))))) →\n  (h5 : (Option.isSome r7) = true) →\n  (h6 : r7 = (some b4_event)) →\n  (h7 : (((0 : Int) ≤ b4_event.f_low) ∧ (b4_event.f_low ≤ (18446744073709551615 : Int))) ∧ ((((0 : Int) ≤ b4_event.f_high) ∧ (b4_event.f_high ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ b4_event.f_next) ∧ (b4_event.f_next ≤ (18446744073709551615 : Int))))) →\n  (h8 : (((x2_offset ≤ b4_event.f_next) ∧ (b4_event.f_next ≤ x0_limit)) ∧ (x0_limit ≤ (Makoto.Seq.len x0_src))) ∧ (b4_event.f_next = (x2_offset + (16 : Int)))) →\n  (((0 : Int) ≤ x2_offset) ∧ ((0 : Int) ≤ (8 : Int))) ∧ ((x2_offset + (8 : Int)) ≤ (Makoto.Seq.len x0_src))'
read_weights='[[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,1]]'
mode="archive-replay-v86"
relation "$read_paired" contextual "$read_weights"
test_archive earlier-paired 1
mode="archive-replay-v87"
test_archive projected-paired 0
for edit in 's/f_high/f_low/g' \
    's/(16 : Int)/(7 : Int)/'; do
    modified=$(printf '%s' "$read_paired" | sed "$edit")
    [ "$modified" != "$read_paired" ]
    relation "$modified" contextual "$read_weights"
    test_archive changed-paired-statement 1
done

read_decls='namespace MakotoPkg

inductive m_input.T_Mode where
  | v_Fixed | v_Compact | v_Dense
deriving DecidableEq

structure m_input.T_Block where
  f_tag : Int
  f_start : Int
  f_end : Int
deriving DecidableEq

end MakotoPkg
'
definitions=$read_decls
defs=$(printf '%s' "$definitions" | tagged definitions)
read_span='∀ (x0_src : List Int) (x2_offset : Int) (x0_limit : Int) (x1_scheme : MakotoPkg.m_input.T_Mode) (x1_mode : Bool) (r7 : Option MakotoPkg.m_input.T_Block) (b6_span : MakotoPkg.m_input.T_Block),\n  (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_src)) ∧ (((Makoto.Seq.len x0_src) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_src)) → (((0 : Int) ≤ (Makoto.Seq.get x0_src w0)) ∧ ((Makoto.Seq.get x0_src w0) ≤ (255 : Int))))))) →\n  (h2 : ((0 : Int) ≤ x2_offset) ∧ (x2_offset ≤ (18446744073709551615 : Int))) →\n  (h3 : ((0 : Int) ≤ x0_limit) ∧ (x0_limit ≤ (18446744073709551615 : Int))) →\n  (h4 : ∀ w0 : MakotoPkg.m_input.T_Block, (r7 = (some w0)) → ((((0 : Int) ≤ w0.f_tag) ∧ (w0.f_tag ≤ (255 : Int))) ∧ ((((0 : Int) ≤ w0.f_start) ∧ (w0.f_start ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ w0.f_end) ∧ (w0.f_end ≤ (18446744073709551615 : Int)))))) →\n  (h5 : (Option.isSome r7) = true) →\n  (h6 : r7 = (some b6_span)) →\n  (h7 : (((0 : Int) ≤ b6_span.f_tag) ∧ (b6_span.f_tag ≤ (255 : Int))) ∧ ((((0 : Int) ≤ b6_span.f_start) ∧ (b6_span.f_start ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ b6_span.f_end) ∧ (b6_span.f_end ≤ (18446744073709551615 : Int))))) →\n  (h8 : ((x2_offset < b6_span.f_start) ∧ ((b6_span.f_start ≤ b6_span.f_end) ∧ ((b6_span.f_end ≤ x0_limit) ∧ (x0_limit ≤ (Makoto.Seq.len x0_src))))) ∧ (b6_span.f_tag ≤ (1 : Int))) →\n  ((0 : Int) ≤ x2_offset) ∧ (x2_offset < (Makoto.Seq.len x0_src))'
read_weights='[[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,0]]'
mode="archive-replay-v86"
relation "$read_span" contextual "$read_weights"
test_archive earlier-span 1
mode="archive-replay-v87"
test_archive projected-span 0
for edit in 's/x2_offset < b6_span/x2_offset ≤ b6_span/' \
    's/f_start/f_end/g' \
    's/f_tag ≤ (255/f_tag ≤ (256/' \
    's/f_end ≤ x0_limit/f_end ≤ x2_offset/'; do
    modified=$(printf '%s' "$read_span" | sed "$edit")
    [ "$modified" != "$read_span" ]
    relation "$modified" contextual "$read_weights"
    test_archive changed-span-statement 1
done
echo 'Presence binder, scalar widths and ordered fields checked.'

# Negative option guard with a total indexed read. Changing either
# disjunct can leave the index beyond the list.

read_decls='namespace MakotoPkg

inductive m_input.T_Mode where
  | v_Fixed | v_Compact | v_Dense
deriving DecidableEq

structure m_input.T_Block where
  f_tag : Int
  f_start : Int
  f_end : Int
deriving DecidableEq

end MakotoPkg
'
definitions=$read_decls
defs=$(printf '%s' "$definitions" | tagged definitions)
read_fallback='∀ (x0_src : List Int) (x2_offset : Int) (x0_limit : Int) (x1_scheme : MakotoPkg.m_input.T_Mode) (r7 : Option MakotoPkg.m_input.T_Block),\n  (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_src)) ∧ (((Makoto.Seq.len x0_src) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_src)) → (((0 : Int) ≤ (Makoto.Seq.get x0_src w0)) ∧ ((Makoto.Seq.get x0_src w0) ≤ (255 : Int))))))) →\n  (h2 : ((0 : Int) ≤ x2_offset) ∧ (x2_offset ≤ (18446744073709551615 : Int))) →\n  (h3 : ((0 : Int) ≤ x0_limit) ∧ (x0_limit ≤ (18446744073709551615 : Int))) →\n  (h4 : ∀ w0 : MakotoPkg.m_input.T_Block, (r7 = (some w0)) → ((((0 : Int) ≤ w0.f_tag) ∧ (w0.f_tag ≤ (255 : Int))) ∧ ((((0 : Int) ≤ w0.f_start) ∧ (w0.f_start ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ w0.f_end) ∧ (w0.f_end ≤ (18446744073709551615 : Int)))))) →\n  (h5 : (Option.isSome r7) = false) →\n  (h6 : ¬(((x0_limit > (Makoto.Seq.len x0_src)) ∨ (x2_offset ≥ x0_limit)) ∨ ((Makoto.Seq.get x0_src x2_offset) > (1 : Int)))) →\n  ((0 : Int) ≤ x2_offset) ∧ (x2_offset < (Makoto.Seq.len x0_src))'
read_weights='[[0,0,1,0,0,0,0,0,0,0,0,1,1]]'
mode="archive-replay-v87"
relation "$read_fallback" contextual "$read_weights"
test_archive earlier-fallback 1
mode="archive-replay-v88"
test_archive projected-fallback 0
for w in '[[0,0,0,0,0,0,0,0,0,0,0,0,0]]' \
    '[[0,0,1,0,0,0,0,0,0,0,0,1]]' \
    '[[0,0,1,0,0,0,0,0,0,0,0,1,1,0]]' \
    '[[0,0,0,0,0,0,0,0,0,0,0,1,1]]' \
    '[[0,0,-1,0,0,0,0,0,0,0,0,1,1]]'; do
    relation "$read_fallback" contextual "$w"
    test_archive bad-fallback-rows 1
done
relation "$read_fallback" contextual "[[1],$read_weights]"
test_archive malformed-fallback-weights 1
relation "$read_fallback" direct "$read_weights"
test_archive wrong-fallback-selector 1
for edit in 's/x2_offset ≥ x0_limit/x2_offset > x0_limit/' \
    's/x0_limit > (Makoto.Seq.len/x0_limit < (Makoto.Seq.len/' \
    's/Option.isSome r7) = false/Option.isSome r7) = true/' \
    's/Seq.get x0_src x2_offset/Seq.get x0_src x0_limit/' \
    's/x2_offset/x8_element/g' \
    's/w0\.f_start/w0.f_end/' \
    's/¬(((/(((/' \
    's/(1 : Int)/(0 : Int)/' \
    's/x2_offset : Int/x2_offset : Bool/'; do
    modified=$(printf '%s' "$read_fallback" | sed "$edit")
    [ "$modified" != "$read_fallback" ]
    relation "$modified" contextual "$read_weights"
    test_archive changed-fallback-statement 1
done
for edit in 's/f_start : Int/f_end : Int/' \
    's/v_Dense/v_Other/' \
    's/f_tag : Int/f_tag : Bool/' \
    's/inductive/structure/'; do
    modified=$(printf '%s' "$read_decls" | sed "$edit")
    modified="$modified
"
    [ "$modified" != "$read_decls" ]
    definitions=$modified
    defs=$(printf '%s' "$definitions" | tagged definitions)
    relation "$read_fallback" contextual "$read_weights"
    test_archive changed-fallback-declaration 1
done

read_decls='namespace MakotoPkg

inductive m_input.T_Mode where
  | v_Fixed | v_Compact | v_Dense
deriving DecidableEq

structure m_input.T_Block where
  f_tag : Int
  f_start : Int
  f_end : Int
deriving DecidableEq

end MakotoPkg
'
definitions=$read_decls
defs=$(printf '%s' "$definitions" | tagged definitions)
read_conditional='∀ (x0_src : List Int) (x2_offset : Int) (x0_limit : Int) (x1_scheme : MakotoPkg.m_input.T_Mode) (x1_mode : Bool) (r7 : Option MakotoPkg.m_input.T_Block),\n  (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_src)) ∧ (((Makoto.Seq.len x0_src) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_src)) → (((0 : Int) ≤ (Makoto.Seq.get x0_src w0)) ∧ ((Makoto.Seq.get x0_src w0) ≤ (255 : Int))))))) →\n  (h2 : ((0 : Int) ≤ x2_offset) ∧ (x2_offset ≤ (18446744073709551615 : Int))) →\n  (h3 : ((0 : Int) ≤ x0_limit) ∧ (x0_limit ≤ (18446744073709551615 : Int))) →\n  (h4 : ∀ w0 : MakotoPkg.m_input.T_Block, (r7 = (some w0)) → ((((0 : Int) ≤ w0.f_tag) ∧ (w0.f_tag ≤ (255 : Int))) ∧ ((((0 : Int) ≤ w0.f_start) ∧ (w0.f_start ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ w0.f_end) ∧ (w0.f_end ≤ (18446744073709551615 : Int)))))) →\n  (h5 : (Option.isSome r7) = false) →\n  (h6 : ¬(((x0_limit > (Makoto.Seq.len x0_src)) ∨ (x2_offset ≥ x0_limit)) ∨ ((Makoto.Seq.get x0_src x2_offset) > (1 : Int)))) →\n  (h7 : ¬(¬(x1_mode = true))) →\n  ((0 : Int) ≤ x2_offset) ∧ (x2_offset < (Makoto.Seq.len x0_src))'
read_weights='[[0,0,1,0,0,0,0,0,0,0,0,1,1,0]]'
mode="archive-replay-v87"
relation "$read_conditional" contextual "$read_weights"
test_archive earlier-conditional 1
mode="archive-replay-v88"
test_archive projected-conditional 0
for edit in 's/¬(¬(x1_mode = true))/¬(x1_mode = true)/' \
    's/x1_mode : Bool/x1_mode : Int/' \
    's/x1_mode/x8_seen/g'; do
    modified=$(printf '%s' "$read_conditional" | sed "$edit")
    [ "$modified" != "$read_conditional" ]
    relation "$modified" contextual "$read_weights"
    test_archive changed-conditional-statement 1
done
echo 'Absent option, total read and guard controls passed.'

# Recover each original return domain twice, for declaration and caller.

induction_decls='namespace MakotoPkg

def m_demo.sf_fill (x0_source : List Int) (x0_count : Int) : List Int :=
  @dite (List Int) ((((Makoto.Seq.len x0_source) = (2 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (2 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_source w0)) ∧ ((Makoto.Seq.get x0_source w0) ≤ (255 : Int)))))) ∧ (((0 : Int) ≤ x0_count) ∧ (x0_count ≤ (2 : Int)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_count = (0 : Int) then (List.replicate (2 : Nat) (0 : Int)) else (Makoto.Seq.update (MakotoPkg.m_demo.sf_fill x0_source (x0_count - (1 : Int))) (x0_count - (1 : Int)) (1 : Int))) (fun g0 => ([] : List Int))
termination_by (x0_count + (1 : Int)).toNat
decreasing_by makoto_decreasing

end MakotoPkg
'
definitions=$induction_decls
defs=$(printf '%s' "$definitions" | tagged definitions)
induction_input='∀ (x0_source : List Int) (x0_count : Int),\n  (h1 : ((Makoto.Seq.len x0_source) = (2 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (2 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_source w0)) ∧ ((Makoto.Seq.get x0_source w0) ≤ (255 : Int)))))) →\n  (h2 : ((0 : Int) ≤ x0_count) ∧ (x0_count ≤ (2 : Int))) →\n  ((Makoto.Seq.len (if x0_count = (0 : Int) then (List.replicate (2 : Nat) (0 : Int)) else (Makoto.Seq.update (MakotoPkg.m_demo.sf_fill x0_source (x0_count - (1 : Int))) (x0_count - (1 : Int)) (1 : Int)))) = (2 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (2 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get (if x0_count = (0 : Int) then (List.replicate (2 : Nat) (0 : Int)) else (Makoto.Seq.update (MakotoPkg.m_demo.sf_fill x0_source (x0_count - (1 : Int))) (x0_count - (1 : Int)) (1 : Int))) w0)) ∧ ((Makoto.Seq.get (if x0_count = (0 : Int) then (List.replicate (2 : Nat) (0 : Int)) else (Makoto.Seq.update (MakotoPkg.m_demo.sf_fill x0_source (x0_count - (1 : Int))) (x0_count - (1 : Int)) (1 : Int))) w0) ≤ (255 : Int)))))'
induction_kinds='["bounds","direct","bounds","bounds","bounds","bounds","bounds","direct","bounds","bounds","bounds","bounds"]'
induction_rows='[[1],[1,0,0,0,0,0,1],[1],[1],[1],[1],[1],[1,0,0,0,0,0,1],[1],[1],[1],[1]]'
mode="archive-replay-v88"
component_slot "$induction_input" "$induction_kinds" "$induction_rows" 3 induction
test_archive prior-replicate-induction 1
mode="archive-replay-v89"
test_archive accepted-replicate-induction 0

component_slot "$induction_input" "$induction_kinds" "$induction_rows" 3 components
test_archive mismatched-induction-selector 1
component_slot "$induction_input" "$induction_kinds" "$induction_rows" 4 induction
test_archive mismatched-induction-version 1
for bad_step in '["direct","bounds","bounds","bounds","bounds","bounds","bounds","direct","bounds","bounds","bounds","bounds"]' \
    '["bounds","direct","bounds","bounds","bounds","bounds","bounds","direct","bounds","bounds","bounds"]' \
    '["bounds","direct","bounds","bounds","bounds","bounds","bounds","direct","bounds","bounds","bounds","bounds","bounds"]' \
    '["bounds","bounds","bounds","bounds","bounds","bounds","bounds","direct","bounds","bounds","bounds","bounds"]'; do
    component_slot "$induction_input" "$bad_step" "$induction_rows" 3 induction
    test_archive changed-replicate-selectors 1
done
for bad_step in '[[1,0,0,0,0,0,1],[1],[1],[1],[1],[1],[1],[1,0,0,0,0,0,1],[1],[1],[1],[1]]' \
    '[[1],[1,0,0,0,0,0,1],[1],[1],[1],[1],[1],[1,0,0,0,0,0,1],[1],[1],[1]]' \
    '[[1],[1,0,0,0,0,0,1],[1],[1],[1],[1],[1],[1,0,0,0,0,0,1],[1],[1],[1],[1],[1]]' \
    '[[1],[0,0,0,0,0,0,0],[1],[1],[1],[1],[1],[1,0,0,0,0,0,1],[1],[1],[1],[1]]' \
    '[[1],[1],[1],[1],[1],[1],[1],[1,0,0,0,0,0,1],[1],[1],[1],[1]]' \
    '[[1],[-1,-1,-1,-1,-1,-1,-1],[1],[1],[1],[1],[1],[1,0,0,0,0,0,1],[1],[1],[1],[1]]' \
    '[[1],[1,0,0,0,0,0,1,0],[1],[1],[1],[1],[1],[1,0,0,0,0,0,1],[1],[1],[1],[1]]' \
    '[[1],[1,0,0,0,0,0,1],[1],[1],[1],[1],[1],[1,0,0,0,0,0,0],[1],[1],[1],[1]]' \
    '[[0],[1,0,0,0,0,0,1],[1],[1],[1],[1],[1],[1,0,0,0,0,0,1],[1],[1],[1],[1]]' \
    '[[1],[1,0,0,0,0,0,1],[1],[1],[1],[1],[1],[1,0,0,0,0,0,1],[1],[1],[1],[0]]' \
    '[[1],[1,0],[1],[1],[1],[1],[1],[1,0,0,0,0,0,1],[1],[1],[1],[1]]'; do
    component_slot "$induction_input" "$induction_kinds" "$bad_step" 3 induction
    test_archive changed-replicate-weights 1
done
for edit in 's/x0_count - (1/x0_count - (2/g' \
    's/x0_count = (0/x0_count = (1/g' \
    's/x0_count ≤ (2/x0_count ≤ (3/' \
    's/x0_count/x0_source/g' \
    's/w0 < (2/w0 < (3/' \
    's/(2 : Nat)/(3 : Nat)/g' \
    's/(2 : Nat) (0 : Int)/(2 : Nat) (256 : Int)/g' \
    's/) (1 : Int))))/) (256 : Int))))/g'; do
    modified=$(printf '%s' "$induction_input" | sed "$edit")
    [ "$modified" != "$induction_input" ]
    component_slot "$modified" "$induction_kinds" "$induction_rows" 3 induction
    test_archive changed-replicate-input 1
done
for edit in 's/termination_by/decreasing/' \
    's/x0_count - (1/x0_count - (0/g' \
    's/x0_count ≤ (2/x0_count ≤ (1/' \
    's/x0_source : List Int/x0_source : Int/' \
    's/(2 : Nat) (0/(2 : Nat) (256/' \
    's/) (1 : Int))/) (256 : Int))/'; do
    modified=$(printf '%s' "$induction_decls" | sed "$edit")
    modified="$modified
"
    [ "$modified" != "$induction_decls" ]
    definitions=$modified
    defs=$(printf '%s' "$definitions" | tagged definitions)
    component_slot "$induction_input" "$induction_kinds" "$induction_rows" 3 induction
    test_archive changed-replicate-decls 1
done

induction_decls='namespace MakotoPkg

def m_demo.sf_fill (x0_source : List Int) (x0_start : Int) (x0_count : Int) : List Int :=
  @dite (List Int) ((((Makoto.Seq.len x0_source) = (2 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (2 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_source w0)) ∧ ((Makoto.Seq.get x0_source w0) ≤ (255 : Int)))))) ∧ (((0 : Int) ≤ x0_start) ∧ ((x0_start ≤ x0_count) ∧ (x0_count ≤ (2 : Int))))) (Classical.propDecidable _) (fun g0 => if c1 : x0_count = x0_start then x0_source else (Makoto.Seq.update (MakotoPkg.m_demo.sf_fill x0_source x0_start (x0_count - (1 : Int))) (x0_count - (1 : Int)) (0 : Int))) (fun g0 => ([] : List Int))
termination_by ((x0_count - x0_start) + (1 : Int)).toNat
decreasing_by makoto_decreasing

end MakotoPkg
'
definitions=$induction_decls
defs=$(printf '%s' "$definitions" | tagged definitions)
induction_input='∀ (x0_source : List Int) (x0_start : Int) (x0_count : Int),\n  (h1 : ((Makoto.Seq.len x0_source) = (2 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (2 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_source w0)) ∧ ((Makoto.Seq.get x0_source w0) ≤ (255 : Int)))))) →\n  (h2 : ((0 : Int) ≤ x0_start) ∧ ((x0_start ≤ x0_count) ∧ (x0_count ≤ (2 : Int)))) →\n  ((Makoto.Seq.len (if x0_count = x0_start then x0_source else (Makoto.Seq.update (MakotoPkg.m_demo.sf_fill x0_source x0_start (x0_count - (1 : Int))) (x0_count - (1 : Int)) (0 : Int)))) = (2 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (2 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get (if x0_count = x0_start then x0_source else (Makoto.Seq.update (MakotoPkg.m_demo.sf_fill x0_source x0_start (x0_count - (1 : Int))) (x0_count - (1 : Int)) (0 : Int))) w0)) ∧ ((Makoto.Seq.get (if x0_count = x0_start then x0_source else (Makoto.Seq.update (MakotoPkg.m_demo.sf_fill x0_source x0_start (x0_count - (1 : Int))) (x0_count - (1 : Int)) (0 : Int))) w0) ≤ (255 : Int)))))'
induction_kinds='["bounds","bounds","bounds","direct","bounds","bounds","bounds","bounds","bounds","bounds","bounds","direct","bounds","bounds","bounds","bounds"]'
induction_rows='[[1],[1],[1],[1,0,0,0,0,0,0,1],[1],[1],[1],[1],[1],[1],[1],[1,0,0,0,0,0,0,1],[1],[1],[1],[1]]'
mode="archive-replay-v88"
component_slot "$induction_input" "$induction_kinds" "$induction_rows" 3 induction
test_archive prior-subrange-induction 1
mode="archive-replay-v89"
test_archive accepted-subrange-induction 0
for edit in 's/x0_count - (1/x0_count - (2/g' \
    's/x0_count = x0_start/x0_count = x0_count/g' \
    's/x0_start ≤ x0_count/x0_count ≤ x0_start/' \
    's/x0_count/x0_source/g' \
    's/w0 < (2/w0 < (3/' \
    's/x0_count = x0_start/x0_count = (0 : Int)/g' \
    's/x0_source x0_start/x0_source x0_count/g'; do
    modified=$(printf '%s' "$induction_input" | sed "$edit")
    [ "$modified" != "$induction_input" ]
    component_slot "$modified" "$induction_kinds" "$induction_rows" 3 induction
    test_archive changed-subrange-input 1
done
for edit in 's/termination_by/decreasing/' \
    's/x0_count - (1/x0_count - (0/g' \
    's/x0_count ≤ (2/x0_count ≤ (1/' \
    's/x0_source : List Int/x0_source : Int/'; do
    modified=$(printf '%s' "$induction_decls" | sed "$edit")
    modified="$modified
"
    [ "$modified" != "$induction_decls" ]
    definitions=$modified
    defs=$(printf '%s' "$definitions" | tagged definitions)
    component_slot "$induction_input" "$induction_kinds" "$induction_rows" 3 induction
    test_archive changed-subrange-decls 1
done
echo 'Array induction, zero and variable lower bounds checked.'

# The second list is a separate length column. The arithmetic
# callback has no authority over either list domain.

induction_decls='namespace MakotoPkg

def m_demo.sf_sum (x0_a : Int) (x0_b : Int) : Int :=
  x0_a + x0_b

def m_demo.sf_fill (x0_source : List Int) (x0_feed : List Int) (x0_count : Int) : List Int :=
  @dite (List Int) (((((Makoto.Seq.len x0_source) = (2 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (2 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_source w0)) ∧ ((Makoto.Seq.get x0_source w0) ≤ (255 : Int)))))) ∧ (((Makoto.Seq.len x0_feed) = (2 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (2 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_feed w0)) ∧ ((Makoto.Seq.get x0_feed w0) ≤ (255 : Int))))))) ∧ (((0 : Int) ≤ x0_count) ∧ (x0_count ≤ (2 : Int)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_count = (0 : Int) then x0_source else (let b1_prev : List Int := MakotoPkg.m_demo.sf_fill x0_source x0_feed (x0_count - (1 : Int)); let b2_keep : Int := Makoto.Seq.get b1_prev (0 : Int); ([b2_keep, ((MakotoPkg.m_demo.sf_sum (1 : Int) (2 : Int)) % (256 : Int))] : List Int))) (fun g0 => ([] : List Int))
termination_by (x0_count + (1 : Int)).toNat
decreasing_by makoto_decreasing

end MakotoPkg
'
definitions=$induction_decls
defs=$(printf '%s' "$definitions" | tagged definitions)
induction_input='∀ (x0_source : List Int) (x0_feed : List Int) (x0_count : Int),\n  (h1 : ((Makoto.Seq.len x0_source) = (2 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (2 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_source w0)) ∧ ((Makoto.Seq.get x0_source w0) ≤ (255 : Int)))))) →\n  (h2 : ((Makoto.Seq.len x0_feed) = (2 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (2 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_feed w0)) ∧ ((Makoto.Seq.get x0_feed w0) ≤ (255 : Int)))))) →\n  (h3 : ((0 : Int) ≤ x0_count) ∧ (x0_count ≤ (2 : Int))) →\n  ((Makoto.Seq.len (if x0_count = (0 : Int) then x0_source else ([Makoto.Seq.get (MakotoPkg.m_demo.sf_fill x0_source x0_feed (x0_count - (1 : Int))) (0 : Int), ((MakotoPkg.m_demo.sf_sum (1 : Int) (2 : Int)) % (256 : Int))] : List Int))) = (2 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (2 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get (if x0_count = (0 : Int) then x0_source else ([Makoto.Seq.get (MakotoPkg.m_demo.sf_fill x0_source x0_feed (x0_count - (1 : Int))) (0 : Int), ((MakotoPkg.m_demo.sf_sum (1 : Int) (2 : Int)) % (256 : Int))] : List Int)) w0)) ∧ ((Makoto.Seq.get (if x0_count = (0 : Int) then x0_source else ([Makoto.Seq.get (MakotoPkg.m_demo.sf_fill x0_source x0_feed (x0_count - (1 : Int))) (0 : Int), ((MakotoPkg.m_demo.sf_sum (1 : Int) (2 : Int)) % (256 : Int))] : List Int)) w0) ≤ (255 : Int)))))'
induction_kinds='["bounds","bounds","bounds","direct","bounds","bounds","bounds","bounds","bounds","bounds","bounds","direct","bounds","bounds","bounds","bounds"]'
induction_rows='[[1],[1],[1],[1,0,0,0,0,0,0,0,0,1],[1],[1],[1],[1],[1],[1],[1],[1,0,0,0,0,0,0,0,0,1],[1],[1],[1],[1]]'
mode="archive-replay-v89"
component_slot "$induction_input" "$induction_kinds" "$induction_rows" 3 induction
test_archive prior-copied-induction 1
mode="archive-replay-v90"
test_archive accepted-copied-induction 0

component_slot "$induction_input" "$induction_kinds" "$induction_rows" 3 components
test_archive mismatched-induction-selector 1
component_slot "$induction_input" "$induction_kinds" "$induction_rows" 4 induction
test_archive mismatched-induction-version 1
for bad_step in '["direct","bounds","bounds","bounds","bounds","bounds","bounds","bounds","bounds","bounds","bounds","direct","bounds","bounds","bounds","bounds"]' \
    '["bounds","bounds","bounds","direct","bounds","bounds","bounds","bounds","bounds","bounds","bounds","direct","bounds","bounds","bounds"]' \
    '["bounds","bounds","bounds","direct","bounds","bounds","bounds","bounds","bounds","bounds","bounds","direct","bounds","bounds","bounds","bounds","bounds"]' \
    '["bounds","bounds","bounds","bounds","bounds","bounds","bounds","bounds","bounds","bounds","bounds","direct","bounds","bounds","bounds","bounds"]'; do
    component_slot "$induction_input" "$bad_step" "$induction_rows" 3 induction
    test_archive changed-copied-selectors 1
done
for bad_step in '[[1,0,0,0,0,0,0,0,0,1],[1],[1],[1],[1],[1],[1],[1],[1],[1],[1],[1,0,0,0,0,0,0,0,0,1],[1],[1],[1],[1]]' \
    '[[1],[1],[1],[1,0,0,0,0,0,0,0,0,1],[1],[1],[1],[1],[1],[1],[1],[1,0,0,0,0,0,0,0,0,1],[1],[1],[1]]' \
    '[[1],[1],[1],[1,0,0,0,0,0,0,0,0,1],[1],[1],[1],[1],[1],[1],[1],[1,0,0,0,0,0,0,0,0,1],[1],[1],[1],[1],[1]]' \
    '[[1],[1],[1],[0,0,0,0,0,0,0,0,0,0],[1],[1],[1],[1],[1],[1],[1],[1,0,0,0,0,0,0,0,0,1],[1],[1],[1],[1]]' \
    '[[1],[1],[1],[1],[1],[1],[1],[1],[1],[1],[1],[1,0,0,0,0,0,0,0,0,1],[1],[1],[1],[1]]' \
    '[[1],[1],[1],[-1,-1,-1,-1,-1,-1,-1,-1,-1,-1],[1],[1],[1],[1],[1],[1],[1],[1,0,0,0,0,0,0,0,0,1],[1],[1],[1],[1]]' \
    '[[1],[1],[1],[1,0,0,0,0,0,0,0,0,1,0],[1],[1],[1],[1],[1],[1],[1],[1,0,0,0,0,0,0,0,0,1],[1],[1],[1],[1]]' \
    '[[1],[1],[1],[1,0,0,0,0,0,0,0,0,1],[1],[1],[1],[1],[1],[1],[1],[1,0,0,0,0,0,0,0,0,0],[1],[1],[1],[1]]' \
    '[[0],[1],[1],[1,0,0,0,0,0,0,0,0,1],[1],[1],[1],[1],[1],[1],[1],[1,0,0,0,0,0,0,0,0,1],[1],[1],[1],[1]]' \
    '[[1],[1],[1],[1,0,0,0,0,0,0,0,0,1],[1],[1],[1],[1],[1],[1],[1],[1,0,0,0,0,0,0,0,0,1],[1],[1],[1],[0]]' \
    '[[1],[1,0],[1],[1,0,0,0,0,0,0,0,0,1],[1],[1],[1],[1],[1],[1],[1],[1,0,0,0,0,0,0,0,0,1],[1],[1],[1],[1]]'; do
    component_slot "$induction_input" "$induction_kinds" "$bad_step" 3 induction
    test_archive changed-copied-weights 1
done
for edit in 's/x0_count - (1/x0_count - (2/g' \
    's/x0_count = (0/x0_count = (1/g' \
    's/x0_count ≤ (2/x0_count ≤ (3/' \
    's/x0_count/x0_source/g' \
    's/w0 < (2/w0 < (3/' \
    's/) (0 : Int),/) (3 : Int),/g' \
    's/% (256/% (257/g' \
    's/x0_source x0_feed/x0_feed x0_source/g' \
    's/MakotoPkg.m_demo.sf_sum/MakotoPkg.m_demo.sf_missing/g'; do
    modified=$(printf '%s' "$induction_input" | sed "$edit")
    [ "$modified" != "$induction_input" ]
    component_slot "$modified" "$induction_kinds" "$induction_rows" 3 induction
    test_archive changed-copied-input 1
done
for edit in 's/termination_by/decreasing/' \
    's/x0_count - (1/x0_count - (0/g' \
    's/x0_count ≤ (2/x0_count ≤ (1/' \
    's/x0_source : List Int/x0_source : Int/' \
    's/x0_b : Int/x0_b : List Int/' \
    's/x0_a + x0_b/MakotoPkg.m_demo.sf_sum x0_a x0_b/' \
    's/get b1_prev (0/get b1_prev (2/' \
    's/let b2_keep : Int/let b1_prev : Int/'; do
    modified=$(printf '%s' "$induction_decls" | sed "$edit")
    modified="$modified
"
    [ "$modified" != "$induction_decls" ]
    definitions=$modified
    defs=$(printf '%s' "$definitions" | tagged definitions)
    component_slot "$induction_input" "$induction_kinds" "$induction_rows" 3 induction
    test_archive changed-copied-decls 1
done
echo 'Copied member and opaque scalar callback controls passed.'

# A successful write gives a cursor bound on the actual destination.
# Keep the cursor step and the requested width separate.

store_decls='namespace MakotoPkg

def m_output.sf_saved (x0_before : List Int) (x0_after : List Int) (x0_begin : Int) (x0_next : Int) : Prop :=
  ((((0 : Int) ≤ x0_begin) ∧ ((x0_begin ≤ x0_next) ∧ (x0_next ≤ (Makoto.Seq.len x0_after)))) ∧ ((Makoto.Seq.len x0_before) = (Makoto.Seq.len x0_after))) ∧ (∀ b4_i : Int, (((0 : Int) ≤ b4_i) ∧ (b4_i < (Makoto.Seq.len x0_before))) → (((b4_i < x0_begin) ∨ (b4_i ≥ x0_next)) → ((Makoto.Seq.get x0_after b4_i) = (Makoto.Seq.get x0_before b4_i))))

end MakotoPkg
'
definitions=$store_decls
defs=$(printf '%s' "$definitions" | tagged definitions)
store_advance='∀ (x0_source : List Int) (x2_start : Int) (x0_low : Int) (x0_high : Int) (r9 : Option Int) (x1_dest : List Int) (b2_cursor : Int),\n  (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_source)) ∧ (((Makoto.Seq.len x0_source) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_source)) → (((0 : Int) ≤ (Makoto.Seq.get x0_source w0)) ∧ ((Makoto.Seq.get x0_source w0) ≤ (255 : Int))))))) →\n  (h2 : ((0 : Int) ≤ x2_start) ∧ (x2_start ≤ (18446744073709551615 : Int))) →\n  (h3 : ((0 : Int) ≤ x0_low) ∧ (x0_low ≤ (18446744073709551615 : Int))) →\n  (h4 : ((0 : Int) ≤ x0_high) ∧ (x0_high ≤ (18446744073709551615 : Int))) →\n  (h5 : ∀ w0 : Int, (r9 = (some w0)) → (((0 : Int) ≤ w0) ∧ (w0 ≤ (18446744073709551615 : Int)))) →\n  (h6 : ((0 : Int) ≤ (Makoto.Seq.len x1_dest)) ∧ (((Makoto.Seq.len x1_dest) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x1_dest)) → (((0 : Int) ≤ (Makoto.Seq.get x1_dest w0)) ∧ ((Makoto.Seq.get x1_dest w0) ≤ (255 : Int))))))) →\n  (h7 : (Makoto.Seq.len x1_dest) = (Makoto.Seq.len x0_source)) →\n  (h8 : (Option.isSome r9) = true) →\n  (h9 : r9 = (some b2_cursor)) →\n  (h10 : ((0 : Int) ≤ b2_cursor) ∧ (b2_cursor ≤ (18446744073709551615 : Int))) →\n  (h11 : (MakotoPkg.m_output.sf_saved x0_source x1_dest x2_start b2_cursor) ∧ (b2_cursor = (x2_start + (16 : Int)))) →\n  (((0 : Int) ≤ x2_start) ∧ ((0 : Int) ≤ (8 : Int))) ∧ ((x2_start + (8 : Int)) ≤ (Makoto.Seq.len x1_dest))'
store_weights='[[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0]]'
mode="archive-replay-v90"
relation "$store_advance" contextual "$store_weights"
test_archive earlier-advance 1
mode="archive-replay-v91"
test_archive cursor-advance 0
for w in '[[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]' \
    '[[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0]]' \
    '[[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0]]' \
    '[[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0]]' \
    '[[-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0]]' \
    '[[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0],[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0]]'; do
    relation "$store_advance" contextual "$w"
    test_archive bad-advance-rows 1
done
relation "$store_advance" contextual "[[1],$store_weights]"
test_archive malformed-advance-weights 1
relation "$store_advance" direct "$store_weights"
test_archive wrong-advance-selector 1

modified=$(printf '%s' "$store_advance" | sed 's/(16 : Int)/(18 : Int)/;s/(8 : Int)/(9 : Int)/g')
relation "$modified" contextual "$store_weights"
test_archive independent-valid-step 0
for edit in 's/(16 : Int)/(7 : Int)/' \
    's/(8 : Int)/(17 : Int)/g' \
    's/(16 : Int)/(0 : Int)/' \
    's/Option.isSome r9) = true/Option.isSome r9) = false/' \
    's/(some b2_cursor)/(some x2_start)/' \
    's/x1_dest/x0_source/g' \
    's/x2_start/x8_seen/g' \
    's/r9 : Option Int/r9 : Option Bool/' \
    's/Seq.len x1_dest/Seq.len x0_source/' \
    's/sf_saved x0_source x1_dest/sf_saved x1_dest x0_source/'; do
    modified=$(printf '%s' "$store_advance" | sed "$edit")
    [ "$modified" != "$store_advance" ]
    relation "$modified" contextual "$store_weights"
    test_archive changed-advance-statement 1
done
for edit in 's/x0_next ≤/x0_next </' \
    's/x0_next : Int/x0_next : Bool/' \
    's/x0_after/x0_before/g' \
    's/Seq.get x0_after/Seq.get x0_before/' \
    's/def m_output/def m_other/'; do
    modified=$(printf '%s' "$store_decls" | sed "$edit")
    modified="$modified
"
    [ "$modified" != "$store_decls" ]
    definitions=$modified
    defs=$(printf '%s' "$definitions" | tagged definitions)
    relation "$store_advance" contextual "$store_weights"
    test_archive changed-advance-declaration 1
done

store_decls='namespace MakotoPkg

def m_output.sf_saved (x0_before : List Int) (x0_after : List Int) (x0_begin : Int) (x0_next : Int) : Prop :=
  ((((0 : Int) ≤ x0_begin) ∧ ((x0_begin ≤ x0_next) ∧ (x0_next ≤ (Makoto.Seq.len x0_after)))) ∧ ((Makoto.Seq.len x0_before) = (Makoto.Seq.len x0_after))) ∧ (∀ b4_i : Int, (((0 : Int) ≤ b4_i) ∧ (b4_i < (Makoto.Seq.len x0_before))) → (((b4_i < x0_begin) ∨ (b4_i ≥ x0_next)) → ((Makoto.Seq.get x0_after b4_i) = (Makoto.Seq.get x0_before b4_i))))

end MakotoPkg
'
definitions=$store_decls
defs=$(printf '%s' "$definitions" | tagged definitions)
store_one='∀ (x0_source : List Int) (x2_start : Int) (x0_value : Bool) (r9 : Option Int) (x1_dest : List Int) (b2_cursor : Int),\n  (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_source)) ∧ (((Makoto.Seq.len x0_source) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_source)) → (((0 : Int) ≤ (Makoto.Seq.get x0_source w0)) ∧ ((Makoto.Seq.get x0_source w0) ≤ (255 : Int))))))) →\n  (h2 : ((0 : Int) ≤ x2_start) ∧ (x2_start ≤ (18446744073709551615 : Int))) →\n  (h3 : ∀ w0 : Int, (r9 = (some w0)) → (((0 : Int) ≤ w0) ∧ (w0 ≤ (18446744073709551615 : Int)))) →\n  (h4 : ((0 : Int) ≤ (Makoto.Seq.len x1_dest)) ∧ (((Makoto.Seq.len x1_dest) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x1_dest)) → (((0 : Int) ≤ (Makoto.Seq.get x1_dest w0)) ∧ ((Makoto.Seq.get x1_dest w0) ≤ (255 : Int))))))) →\n  (h5 : (Makoto.Seq.len x1_dest) = (Makoto.Seq.len x0_source)) →\n  (h6 : (Option.isSome r9) = true) →\n  (h7 : r9 = (some b2_cursor)) →\n  (h8 : ((0 : Int) ≤ b2_cursor) ∧ (b2_cursor ≤ (18446744073709551615 : Int))) →\n  (h9 : (MakotoPkg.m_output.sf_saved x0_source x1_dest x2_start b2_cursor) ∧ (b2_cursor = (x2_start + (1 : Int)))) →\n  ((0 : Int) ≤ x2_start) ∧ (x2_start < (Makoto.Seq.len x1_dest))'
store_weights='[[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0]]'
mode="archive-replay-v90"
relation "$store_one" contextual "$store_weights"
test_archive earlier-one 1
mode="archive-replay-v91"
test_archive cursor-one 0
for edit in 's/(1 : Int)/(0 : Int)/' \
    's/x0_value : Bool/x0_value : Int/'; do
    modified=$(printf '%s' "$store_one" | sed "$edit")
    [ "$modified" != "$store_one" ]
    relation "$modified" contextual "$store_weights"
    test_archive changed-one-statement 1
done

store_decls='namespace MakotoPkg

def m_output.sf_saved (x0_before : List Int) (x0_after : List Int) (x0_begin : Int) (x0_next : Int) : Prop :=
  ((((0 : Int) ≤ x0_begin) ∧ ((x0_begin ≤ x0_next) ∧ (x0_next ≤ (Makoto.Seq.len x0_after)))) ∧ ((Makoto.Seq.len x0_before) = (Makoto.Seq.len x0_after))) ∧ (∀ b4_i : Int, (((0 : Int) ≤ b4_i) ∧ (b4_i < (Makoto.Seq.len x0_before))) → (((b4_i < x0_begin) ∨ (b4_i ≥ x0_next)) → ((Makoto.Seq.get x0_after b4_i) = (Makoto.Seq.get x0_before b4_i))))

inductive m_output.T_Mode where
  | v_Fixed | v_Compact | v_Dense
deriving DecidableEq
instance : Inhabited MakotoPkg.m_output.T_Mode := ⟨MakotoPkg.m_output.T_Mode.v_Fixed⟩

end MakotoPkg
'
definitions=$store_decls
defs=$(printf '%s' "$definitions" | tagged definitions)
store_additional='∀ (x0_source : List Int) (x2_start : Int) (x0_choice : MakotoPkg.m_output.T_Mode) (x0_present : Bool) (x0_bytes : List Int) (r9 : Option Int) (x1_dest : List Int) (b2_cursor : Int),\n  (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_source)) ∧ (((Makoto.Seq.len x0_source) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_source)) → (((0 : Int) ≤ (Makoto.Seq.get x0_source w0)) ∧ ((Makoto.Seq.get x0_source w0) ≤ (255 : Int))))))) →\n  (h2 : ((0 : Int) ≤ x2_start) ∧ (x2_start ≤ (18446744073709551615 : Int))) →\n  (h3 : ((0 : Int) ≤ (Makoto.Seq.len x0_bytes)) ∧ (((Makoto.Seq.len x0_bytes) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_bytes)) → (((0 : Int) ≤ (Makoto.Seq.get x0_bytes w0)) ∧ ((Makoto.Seq.get x0_bytes w0) ≤ (255 : Int))))))) →\n  (h4 : ∀ w0 : Int, (r9 = (some w0)) → (((0 : Int) ≤ w0) ∧ (w0 ≤ (18446744073709551615 : Int)))) →\n  (h5 : ((0 : Int) ≤ (Makoto.Seq.len x1_dest)) ∧ (((Makoto.Seq.len x1_dest) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x1_dest)) → (((0 : Int) ≤ (Makoto.Seq.get x1_dest w0)) ∧ ((Makoto.Seq.get x1_dest w0) ≤ (255 : Int))))))) →\n  (h6 : (Makoto.Seq.len x1_dest) = (Makoto.Seq.len x0_source)) →\n  (h7 : (Option.isSome r9) = true) →\n  (h8 : r9 = (some b2_cursor)) →\n  (h9 : ((0 : Int) ≤ b2_cursor) ∧ (b2_cursor ≤ (18446744073709551615 : Int))) →\n  (h10 : (MakotoPkg.m_output.sf_saved x0_source x1_dest x2_start b2_cursor) ∧ (x2_start < b2_cursor)) →\n  ((0 : Int) ≤ x2_start) ∧ (x2_start < (Makoto.Seq.len x1_dest))'
store_weights='[[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0]]'
mode="archive-replay-v90"
relation "$store_additional" contextual "$store_weights"
test_archive earlier-additional 1
mode="archive-replay-v91"
test_archive cursor-additional 0
for edit in 's/x2_start < b2_cursor/x2_start ≤ b2_cursor/' \
    's/x0_bytes : List Int/x0_bytes : Int/'; do
    modified=$(printf '%s' "$store_additional" | sed "$edit")
    [ "$modified" != "$store_additional" ]
    relation "$modified" contextual "$store_weights"
    test_archive changed-additional-statement 1
done

store_decls='namespace MakotoPkg

def m_output.sf_saved (x0_before : List Int) (x0_after : List Int) (x0_begin : Int) (x0_next : Int) : Prop :=
  ((((0 : Int) ≤ x0_begin) ∧ ((x0_begin ≤ x0_next) ∧ (x0_next ≤ (Makoto.Seq.len x0_after)))) ∧ ((Makoto.Seq.len x0_before) = (Makoto.Seq.len x0_after))) ∧ (∀ b4_i : Int, (((0 : Int) ≤ b4_i) ∧ (b4_i < (Makoto.Seq.len x0_before))) → (((b4_i < x0_begin) ∨ (b4_i ≥ x0_next)) → ((Makoto.Seq.get x0_after b4_i) = (Makoto.Seq.get x0_before b4_i))))

end MakotoPkg
'
definitions=$store_decls
defs=$(printf '%s' "$definitions" | tagged definitions)
store_unicode='∀ (x0_source : List Int) (x2_start : Int) (x0_value : Int) (r9 : Option Int) (x1_dest : List Int) (b2_cursor : Int),\n  (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_source)) ∧ (((Makoto.Seq.len x0_source) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_source)) → (((0 : Int) ≤ (Makoto.Seq.get x0_source w0)) ∧ ((Makoto.Seq.get x0_source w0) ≤ (255 : Int))))))) →\n  (h2 : ((0 : Int) ≤ x2_start) ∧ (x2_start ≤ (18446744073709551615 : Int))) →\n  (h3 : ((0 : Int) ≤ x0_value) ∧ (x0_value ≤ (4294967295 : Int))) →\n  (h4 : ∀ w0 : Int, (r9 = (some w0)) → (((0 : Int) ≤ w0) ∧ (w0 ≤ (18446744073709551615 : Int)))) →\n  (h5 : ((0 : Int) ≤ (Makoto.Seq.len x1_dest)) ∧ (((Makoto.Seq.len x1_dest) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x1_dest)) → (((0 : Int) ≤ (Makoto.Seq.get x1_dest w0)) ∧ ((Makoto.Seq.get x1_dest w0) ≤ (255 : Int))))))) →\n  (h6 : (Makoto.Seq.len x1_dest) = (Makoto.Seq.len x0_source)) →\n  (h7 : (Option.isSome r9) = true) →\n  (h8 : r9 = (some b2_cursor)) →\n  (h9 : ((0 : Int) ≤ b2_cursor) ∧ (b2_cursor ≤ (18446744073709551615 : Int))) →\n  (h10 : (((MakotoPkg.m_output.sf_saved x0_source x1_dest x2_start b2_cursor) ∧ (b2_cursor = (x2_start + (4 : Int)))) ∧ (x0_value ≤ (1114111 : Int))) ∧ ((x0_value < (55296 : Int)) ∨ (x0_value > (57343 : Int)))) →\n  (((0 : Int) ≤ x2_start) ∧ ((0 : Int) ≤ (4 : Int))) ∧ ((x2_start + (4 : Int)) ≤ (Makoto.Seq.len x1_dest))'
store_weights='[[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0]]'
mode="archive-replay-v90"
relation "$store_unicode" contextual "$store_weights"
test_archive earlier-unicode 1
mode="archive-replay-v91"
test_archive cursor-unicode 0
for edit in 's/(4 : Int)/(2 : Int)/' \
    's/(55296 : Int)/(55295 : Int)/'; do
    modified=$(printf '%s' "$store_unicode" | sed "$edit")
    [ "$modified" != "$store_unicode" ]
    relation "$modified" contextual "$store_weights"
    test_archive changed-unicode-statement 1
done

store_decls='namespace MakotoPkg

def m_output.sf_saved (x0_before : List Int) (x0_after : List Int) (x0_begin : Int) (x0_next : Int) : Prop :=
  ((((0 : Int) ≤ x0_begin) ∧ ((x0_begin ≤ x0_next) ∧ (x0_next ≤ (Makoto.Seq.len x0_after)))) ∧ ((Makoto.Seq.len x0_before) = (Makoto.Seq.len x0_after))) ∧ (∀ b4_i : Int, (((0 : Int) ≤ b4_i) ∧ (b4_i < (Makoto.Seq.len x0_before))) → (((b4_i < x0_begin) ∨ (b4_i ≥ x0_next)) → ((Makoto.Seq.get x0_after b4_i) = (Makoto.Seq.get x0_before b4_i))))

inductive m_output.T_Mode where
  | v_Fixed | v_Compact | v_Dense
deriving DecidableEq
instance : Inhabited MakotoPkg.m_output.T_Mode := ⟨MakotoPkg.m_output.T_Mode.v_Fixed⟩

end MakotoPkg
'
definitions=$store_decls
defs=$(printf '%s' "$definitions" | tagged definitions)
store_variant='∀ (x0_source : List Int) (x2_start : Int) (x0_choice : MakotoPkg.m_output.T_Mode) (x0_value : Int) (r9 : Option Int) (x1_dest : List Int) (b2_cursor : Int),\n  (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_source)) ∧ (((Makoto.Seq.len x0_source) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_source)) → (((0 : Int) ≤ (Makoto.Seq.get x0_source w0)) ∧ ((Makoto.Seq.get x0_source w0) ≤ (255 : Int))))))) →\n  (h2 : ((0 : Int) ≤ x2_start) ∧ (x2_start ≤ (18446744073709551615 : Int))) →\n  (h3 : ((0 : Int) ≤ x0_value) ∧ (x0_value ≤ (4294967295 : Int))) →\n  (h4 : ∀ w0 : Int, (r9 = (some w0)) → (((0 : Int) ≤ w0) ∧ (w0 ≤ (18446744073709551615 : Int)))) →\n  (h5 : ((0 : Int) ≤ (Makoto.Seq.len x1_dest)) ∧ (((Makoto.Seq.len x1_dest) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x1_dest)) → (((0 : Int) ≤ (Makoto.Seq.get x1_dest w0)) ∧ ((Makoto.Seq.get x1_dest w0) ≤ (255 : Int))))))) →\n  (h6 : (Makoto.Seq.len x1_dest) = (Makoto.Seq.len x0_source)) →\n  (h7 : (Option.isSome r9) = true) →\n  (h8 : r9 = (some b2_cursor)) →\n  (h9 : ((0 : Int) ≤ b2_cursor) ∧ (b2_cursor ≤ (18446744073709551615 : Int))) →\n  (h10 : MakotoPkg.m_output.sf_saved x0_source x1_dest x2_start b2_cursor) →\n  (h11 : ¬(x0_choice = MakotoPkg.m_output.T_Mode.v_Dense)) →\n  (h12 : b2_cursor = (x2_start + (4 : Int))) →\n  (((0 : Int) ≤ x2_start) ∧ ((0 : Int) ≤ (4 : Int))) ∧ ((x2_start + (4 : Int)) ≤ (Makoto.Seq.len x1_dest))'
store_weights='[[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0]]'
mode="archive-replay-v90"
relation "$store_variant" contextual "$store_weights"
test_archive earlier-variant 1
mode="archive-replay-v91"
test_archive cursor-variant 0
for edit in 's/v_Dense/v_Compact/' \
    's/¬(x0_choice/(x0_choice/'; do
    modified=$(printf '%s' "$store_variant" | sed "$edit")
    [ "$modified" != "$store_variant" ]
    relation "$modified" contextual "$store_weights"
    test_archive changed-variant-statement 1
done
for edit in 's/v_Dense/v_Unused/' \
    's/v_Fixed | v_Compact/v_Compact | v_Fixed/'; do
    modified=$(printf '%s' "$store_decls" | sed "$edit")
    modified="$modified
"
    [ "$modified" != "$store_decls" ]
    definitions=$modified
    defs=$(printf '%s' "$definitions" | tagged definitions)
    relation "$store_variant" contextual "$store_weights"
    test_archive changed-variant-declaration 1
done
echo 'Successful cursor, width and output frame controls passed.'

# Every finite alternative contributes its own signed branches.
# Keep earlier scalar bounds even if another branch makes them unused.

store_decls='namespace MakotoPkg

def m_output.sf_saved (x0_before : List Int) (x0_after : List Int) (x0_begin : Int) (x0_next : Int) : Prop :=
  ((((0 : Int) ≤ x0_begin) ∧ ((x0_begin ≤ x0_next) ∧ (x0_next ≤ (Makoto.Seq.len x0_after)))) ∧ ((Makoto.Seq.len x0_before) = (Makoto.Seq.len x0_after))) ∧ (∀ b4_i : Int, (((0 : Int) ≤ b4_i) ∧ (b4_i < (Makoto.Seq.len x0_before))) → (((b4_i < x0_begin) ∨ (b4_i ≥ x0_next)) → ((Makoto.Seq.get x0_after b4_i) = (Makoto.Seq.get x0_before b4_i))))

def m_output.sf_allowed (x0_span : Int) : Prop :=
  (((x0_span = (1 : Int)) ∨ (x0_span = (2 : Int))) ∨ (x0_span = (4 : Int))) ∨ (x0_span = (8 : Int))

end MakotoPkg
'
definitions=$store_decls
defs=$(printf '%s' "$definitions" | tagged definitions)
store_variable='∀ (x0_source : List Int) (x2_start : Int) (x0_span : Int) (x0_value : Int) (r9 : Option Int) (x1_dest : List Int) (b2_cursor : Int),\n  (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_source)) ∧ (((Makoto.Seq.len x0_source) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_source)) → (((0 : Int) ≤ (Makoto.Seq.get x0_source w0)) ∧ ((Makoto.Seq.get x0_source w0) ≤ (255 : Int))))))) →\n  (h2 : ((0 : Int) ≤ x2_start) ∧ (x2_start ≤ (18446744073709551615 : Int))) →\n  (h3 : ((0 : Int) ≤ x0_span) ∧ (x0_span ≤ (18446744073709551615 : Int))) →\n  (h4 : ((0 : Int) ≤ x0_value) ∧ (x0_value ≤ (18446744073709551615 : Int))) →\n  (h5 : ∀ w0 : Int, (r9 = (some w0)) → (((0 : Int) ≤ w0) ∧ (w0 ≤ (18446744073709551615 : Int)))) →\n  (h6 : ((0 : Int) ≤ (Makoto.Seq.len x1_dest)) ∧ (((Makoto.Seq.len x1_dest) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x1_dest)) → (((0 : Int) ≤ (Makoto.Seq.get x1_dest w0)) ∧ ((Makoto.Seq.get x1_dest w0) ≤ (255 : Int))))))) →\n  (h7 : (Makoto.Seq.len x1_dest) = (Makoto.Seq.len x0_source)) →\n  (h8 : (Option.isSome r9) = true) →\n  (h9 : r9 = (some b2_cursor)) →\n  (h10 : ((0 : Int) ≤ b2_cursor) ∧ (b2_cursor ≤ (18446744073709551615 : Int))) →\n  (h11 : ((MakotoPkg.m_output.sf_saved x0_source x1_dest x2_start b2_cursor) ∧ (MakotoPkg.m_output.sf_allowed x0_span)) ∧ (b2_cursor = (x2_start + x0_span))) →\n  (((0 : Int) ≤ x2_start) ∧ ((0 : Int) ≤ x0_span)) ∧ ((x2_start + x0_span) ≤ (Makoto.Seq.len x1_dest))'
store_weights='[[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1],[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,1],[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,1],[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0]]'
mode="archive-replay-v91"
relation "$store_variable" contextual "$store_weights"
test_archive earlier-variable 1
mode="archive-replay-v92"
test_archive cursor-variable 0
for w in '[[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1],[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,1],[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,1],[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0]]' \
    '[[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1],[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,1],[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,1],[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0]]' \
    '[[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1],[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,1],[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,1],[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0]]' \
    '[[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1],[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,1],[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,1],[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0]]' \
    '[[0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1],[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,1],[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,1],[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0]]' \
    '[[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1],[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,1],[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,1],[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0]]' \
    '[[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1],[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,1],[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,1]]' \
    '[[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1],[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1],[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1],[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0]]' \
    '[[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1],[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,1],[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]'; do
    relation "$store_variable" contextual "$w"
    test_archive bad-variable-rows 1
done
relation "$store_variable" contextual "[[1],$store_weights]"
test_archive malformed-variable-weights 1
relation "$store_variable" direct "$store_weights"
test_archive wrong-variable-selector 1
for edit in 's/sf_allowed x0_span/sf_allowed x0_value/' \
    's/sf_allowed/sf_missing/' \
    's/x2_start + x0_span/x2_start + x0_value/' \
    's/x2_start + x0_span/x2_start + x0_value/2' \
    's/≤ x0_span/≤ x0_value/' \
    's/x0_value : Int/x0_value : Bool/' \
    's/x0_span/x8_seen/g' \
    's/Option.isSome r9) = true/Option.isSome r9) = false/' \
    's/x0_value/x0_span/g'; do
    modified=$(printf '%s' "$store_variable" | sed "$edit")
    [ "$modified" != "$store_variable" ]
    relation "$modified" contextual "$store_weights"
    test_archive changed-variable-statement 1
done
for edit in 's/(8 : Int)/(9 : Int)/' \
    's/(4 : Int)/(2 : Int)/' \
    's/x0_span : Int/x0_span : Bool/' \
    's/x0_span = (1/x0_next = (1/' \
    's/sf_allowed/sf_other/' \
    's/x0_next ≤/x0_next >/'; do
    modified=$(printf '%s' "$store_decls" | sed "$edit")
    modified="$modified
"
    [ "$modified" != "$store_decls" ]
    definitions=$modified
    defs=$(printf '%s' "$definitions" | tagged definitions)
    relation "$store_variable" contextual "$store_weights"
    test_archive changed-variable-declaration 1
done

store_decls='namespace MakotoPkg

def m_output.sf_saved (x0_before : List Int) (x0_after : List Int) (x0_begin : Int) (x0_next : Int) : Prop :=
  ((((0 : Int) ≤ x0_begin) ∧ ((x0_begin ≤ x0_next) ∧ (x0_next ≤ (Makoto.Seq.len x0_after)))) ∧ ((Makoto.Seq.len x0_before) = (Makoto.Seq.len x0_after))) ∧ (∀ b4_i : Int, (((0 : Int) ≤ b4_i) ∧ (b4_i < (Makoto.Seq.len x0_before))) → (((b4_i < x0_begin) ∨ (b4_i ≥ x0_next)) → ((Makoto.Seq.get x0_after b4_i) = (Makoto.Seq.get x0_before b4_i))))

def m_output.sf_allowed (x0_span : Int) : Prop :=
  (((x0_span = (1 : Int)) ∨ (x0_span = (2 : Int))) ∨ (x0_span = (4 : Int))) ∨ (x0_span = (8 : Int))

end MakotoPkg
'
definitions=$store_decls
defs=$(printf '%s' "$definitions" | tagged definitions)
store_signed='∀ (x0_source : List Int) (x2_start : Int) (x0_span : Int) (x0_value : Int) (r9 : Option Int) (x1_dest : List Int) (b2_cursor : Int),\n  (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_source)) ∧ (((Makoto.Seq.len x0_source) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_source)) → (((0 : Int) ≤ (Makoto.Seq.get x0_source w0)) ∧ ((Makoto.Seq.get x0_source w0) ≤ (255 : Int))))))) →\n  (h2 : ((0 : Int) ≤ x2_start) ∧ (x2_start ≤ (18446744073709551615 : Int))) →\n  (h3 : ((0 : Int) ≤ x0_span) ∧ (x0_span ≤ (18446744073709551615 : Int))) →\n  (h4 : ((-9223372036854775808 : Int) ≤ x0_value) ∧ (x0_value ≤ (9223372036854775807 : Int))) →\n  (h5 : ∀ w0 : Int, (r9 = (some w0)) → (((0 : Int) ≤ w0) ∧ (w0 ≤ (18446744073709551615 : Int)))) →\n  (h6 : ((0 : Int) ≤ (Makoto.Seq.len x1_dest)) ∧ (((Makoto.Seq.len x1_dest) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x1_dest)) → (((0 : Int) ≤ (Makoto.Seq.get x1_dest w0)) ∧ ((Makoto.Seq.get x1_dest w0) ≤ (255 : Int))))))) →\n  (h7 : (Makoto.Seq.len x1_dest) = (Makoto.Seq.len x0_source)) →\n  (h8 : (Option.isSome r9) = true) →\n  (h9 : r9 = (some b2_cursor)) →\n  (h10 : ((0 : Int) ≤ b2_cursor) ∧ (b2_cursor ≤ (18446744073709551615 : Int))) →\n  (h11 : ((MakotoPkg.m_output.sf_saved x0_source x1_dest x2_start b2_cursor) ∧ (MakotoPkg.m_output.sf_allowed x0_span)) ∧ (b2_cursor = (x2_start + x0_span))) →\n  (((0 : Int) ≤ x2_start) ∧ ((0 : Int) ≤ x0_span)) ∧ ((x2_start + x0_span) ≤ (Makoto.Seq.len x1_dest))'
store_weights='[[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1],[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,1],[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,1],[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0]]'
mode="archive-replay-v91"
relation "$store_signed" contextual "$store_weights"
test_archive earlier-signed 1
mode="archive-replay-v92"
test_archive cursor-signed 0
for edit in 's/-9223372036854775808/-9223372036854775807/' \
    's/9223372036854775807/9223372036854775806/'; do
    modified=$(printf '%s' "$store_signed" | sed "$edit")
    [ "$modified" != "$store_signed" ]
    relation "$modified" contextual "$store_weights"
    test_archive changed-signed-statement 1
done

store_decls='namespace MakotoPkg

def m_output.sf_saved (x0_before : List Int) (x0_after : List Int) (x0_begin : Int) (x0_next : Int) : Prop :=
  ((((0 : Int) ≤ x0_begin) ∧ ((x0_begin ≤ x0_next) ∧ (x0_next ≤ (Makoto.Seq.len x0_after)))) ∧ ((Makoto.Seq.len x0_before) = (Makoto.Seq.len x0_after))) ∧ (∀ b4_i : Int, (((0 : Int) ≤ b4_i) ∧ (b4_i < (Makoto.Seq.len x0_before))) → (((b4_i < x0_begin) ∨ (b4_i ≥ x0_next)) → ((Makoto.Seq.get x0_after b4_i) = (Makoto.Seq.get x0_before b4_i))))

def m_output.sf_allowed (x0_span : Int) : Prop :=
  (((x0_span = (1 : Int)) ∨ (x0_span = (2 : Int))) ∨ (x0_span = (4 : Int))) ∨ (x0_span = (8 : Int))

end MakotoPkg
'
definitions=$store_decls
defs=$(printf '%s' "$definitions" | tagged definitions)
store_nonzero='∀ (x0_source : List Int) (x2_start : Int) (x0_span : Int) (x0_value : Int) (r9 : Option Int) (x1_dest : List Int) (b2_cursor : Int),\n  (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_source)) ∧ (((Makoto.Seq.len x0_source) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_source)) → (((0 : Int) ≤ (Makoto.Seq.get x0_source w0)) ∧ ((Makoto.Seq.get x0_source w0) ≤ (255 : Int))))))) →\n  (h2 : ((0 : Int) ≤ x2_start) ∧ (x2_start ≤ (18446744073709551615 : Int))) →\n  (h3 : ((0 : Int) ≤ x0_span) ∧ (x0_span ≤ (18446744073709551615 : Int))) →\n  (h4 : ((0 : Int) ≤ x0_value) ∧ (x0_value ≤ (18446744073709551615 : Int))) →\n  (h5 : ∀ w0 : Int, (r9 = (some w0)) → (((0 : Int) ≤ w0) ∧ (w0 ≤ (18446744073709551615 : Int)))) →\n  (h6 : ((0 : Int) ≤ (Makoto.Seq.len x1_dest)) ∧ (((Makoto.Seq.len x1_dest) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x1_dest)) → (((0 : Int) ≤ (Makoto.Seq.get x1_dest w0)) ∧ ((Makoto.Seq.get x1_dest w0) ≤ (255 : Int))))))) →\n  (h7 : (Makoto.Seq.len x1_dest) = (Makoto.Seq.len x0_source)) →\n  (h8 : (Option.isSome r9) = true) →\n  (h9 : r9 = (some b2_cursor)) →\n  (h10 : ((0 : Int) ≤ b2_cursor) ∧ (b2_cursor ≤ (18446744073709551615 : Int))) →\n  (h11 : ((((MakotoPkg.m_output.sf_saved x0_source x1_dest x2_start b2_cursor) ∧ (MakotoPkg.m_output.sf_allowed x0_span)) ∧ (x0_span > (1 : Int))) ∧ (b2_cursor = (x2_start + x0_span))) ∧ (x0_value > (0 : Int))) →\n  (((0 : Int) ≤ x2_start) ∧ ((0 : Int) ≤ x0_span)) ∧ ((x2_start + x0_span) ≤ (Makoto.Seq.len x1_dest))'
store_weights='[[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,1,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1],[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,1,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,1],[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,1,0,0,0,0,0,0,0,0,0]]'
mode="archive-replay-v91"
relation "$store_nonzero" contextual "$store_weights"
test_archive earlier-nonzero 1
mode="archive-replay-v92"
test_archive cursor-nonzero 0
for edit in 's/x0_value > (0/x0_value ≥ (0/' \
    's/x0_span > (1/x0_span > (0/' \
    's/x2_start + x0_span/x2_start + x0_value/'; do
    modified=$(printf '%s' "$store_nonzero" | sed "$edit")
    [ "$modified" != "$store_nonzero" ]
    relation "$modified" contextual "$store_weights"
    test_archive changed-nonzero-statement 1
done
echo 'Finite width, signed value and nonzero controls passed.'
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

sort -n "$d/layouts-contexts" "$here/norito.joins" > "$d/joins-contexts"
pack_slots "$d/joins-contexts" > "$d/slots"
test_archive v43-refuses-joins-pack 1 1cb8c10f78c2f36ff5ce7d2b9716c0cce0ad3a7151b90d65153d160ed191756d
mode="archive-replay-v44"
test_archive norito-joins 3 1cb8c10f78c2f36ff5ce7d2b9716c0cce0ad3a7151b90d65153d160ed191756d
grep -q '^makoto-archive-replay/44 total 2804 replayed 2228 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 263 computed 121 encodings 22 recursive 42 functions 10 grounded 26 list_context 12 cuts 2 relational 19 recursive_core 2 affine 1 pointwise 2 sliced 10 focused 1 components 16 cases 4 exits 8 inverted_cases 1 frame_return 1 omitted 576$' "$d/out"
cat "$d/out"
for n in 1579 1582; do
    sed "/^$n /s/\\[\\[1\\]\\]/[[0]]/" "$here/norito.joins" > "$d/changed"
    grep -q "^$n .*\\[\\[0\\]\\]}" "$d/changed"
    pack_slots "$d/changed" > "$d/slots"
    test_archive norito-joins-weight 1
done

sort -n "$d/joins-contexts" "$here/norito.prefixes" > "$d/prefixes-contexts"
pack_slots "$d/prefixes-contexts" > "$d/slots"
test_archive v44-refuses-prefixes-pack 1 9fa3e4fa4b7b8dfc7f6e2db9fa0b176a1492d7fc2e706e9d5b6be4bc325f4a12
mode="archive-replay-v45"
test_archive norito-prefixes 3 9fa3e4fa4b7b8dfc7f6e2db9fa0b176a1492d7fc2e706e9d5b6be4bc325f4a12
grep -q '^makoto-archive-replay/45 total 2804 replayed 2230 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 263 computed 121 encodings 22 recursive 42 functions 10 grounded 26 list_context 12 cuts 2 relational 19 recursive_core 2 affine 1 pointwise 2 sliced 10 focused 1 components 16 cases 4 exits 10 inverted_cases 1 frame_return 1 omitted 574$' "$d/out"
cat "$d/out"
for n in 2231 2431; do
    sed "/^$n /s/\\[\\[1\\]\\]/[[0]]/" "$here/norito.prefixes" > "$d/changed"
    grep -q "^$n .*\\[\\[0\\]\\]}" "$d/changed"
    pack_slots "$d/changed" > "$d/slots"
    test_archive norito-prefixes-weight 1
done

sort -n "$d/prefixes-contexts" "$here/norito.failed" > "$d/failed-contexts"
pack_slots "$d/failed-contexts" > "$d/slots"
test_archive v45-refuses-failed-pack 1 2bf96a4bca4ac43f4162511a719b3b474f0a35f65e9441693d19845b85ac79b5
mode="archive-replay-v46"
test_archive norito-failed 3 2bf96a4bca4ac43f4162511a719b3b474f0a35f65e9441693d19845b85ac79b5
grep -q '^makoto-archive-replay/46 total 2804 replayed 2233 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 263 computed 121 encodings 22 recursive 42 functions 10 grounded 26 list_context 12 cuts 2 relational 19 recursive_core 2 affine 1 pointwise 2 sliced 10 focused 1 components 16 cases 4 exits 13 inverted_cases 1 frame_return 1 omitted 571$' "$d/out"
cat "$d/out"
for n in 1865 1882 1896; do
    sed "/^$n /s/\\[\\[1\\]\\]/[[0]]/" "$here/norito.failed" > "$d/changed"
    grep -q "^$n .*\\[\\[0\\]\\]}" "$d/changed"
    pack_slots "$d/changed" > "$d/slots"
    test_archive norito-failed-weight 1
done

sort -n "$d/failed-contexts" "$here/norito.arrays" > "$d/arrays-contexts"
pack_slots "$d/arrays-contexts" > "$d/slots"
test_archive v46-refuses-arrays-pack 1 0493e0187433e443fc1096f1159e6978209c74be4a5aae6e895cc9acd31c870f
mode="archive-replay-v47"
test_archive norito-arrays 3 0493e0187433e443fc1096f1159e6978209c74be4a5aae6e895cc9acd31c870f
grep -q '^makoto-archive-replay/47 total 2804 replayed 2236 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 263 computed 121 encodings 25 recursive 42 functions 10 grounded 26 list_context 12 cuts 2 relational 19 recursive_core 2 affine 1 pointwise 2 sliced 10 focused 1 components 16 cases 4 exits 13 inverted_cases 1 frame_return 1 omitted 568$' "$d/out"
cat "$d/out"
for n in 2330 2336 2341; do
    sed "/^$n /s/\\[\\[1\\]\\]/[[0]]/" "$here/norito.arrays" > "$d/changed"
    grep -q "^$n .*\\[\\[0\\]\\]}" "$d/changed"
    pack_slots "$d/changed" > "$d/slots"
    test_archive norito-arrays-weight 1
done

sort -n "$d/arrays-contexts" "$here/norito.reads" > "$d/reads-contexts"
pack_slots "$d/reads-contexts" > "$d/slots"
test_archive v47-refuses-reads-pack 1 b152d8d747d88f28a203ba36961e24e4897a70674e778ad9ea5198b51d07d235
mode="archive-replay-v48"
test_archive norito-reads 3 b152d8d747d88f28a203ba36961e24e4897a70674e778ad9ea5198b51d07d235
grep -q '^makoto-archive-replay/48 total 2804 replayed 2239 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 263 computed 121 encodings 28 recursive 42 functions 10 grounded 26 list_context 12 cuts 2 relational 19 recursive_core 2 affine 1 pointwise 2 sliced 10 focused 1 components 16 cases 4 exits 13 inverted_cases 1 frame_return 1 omitted 565$' "$d/out"
cat "$d/out"
for n in 2331 2338 2342; do
    sed "/^$n /s/\\[\\[1\\]\\]/[[0]]/" "$here/norito.reads" > "$d/changed"
    grep -q "^$n .*\\[\\[0\\]\\]}" "$d/changed"
    pack_slots "$d/changed" > "$d/slots"
    test_archive norito-reads-weight 1
done

sort -n "$d/reads-contexts" "$here/norito.samples" > "$d/samples-contexts"
pack_slots "$d/samples-contexts" > "$d/slots"
test_archive v48-refuses-samples-pack 1 5e19c382afe22b36d3220c45ff8f1deb0624158cbc1dea5a147dfb295dd12aff
mode="archive-replay-v49"
test_archive norito-samples 3 5e19c382afe22b36d3220c45ff8f1deb0624158cbc1dea5a147dfb295dd12aff
grep -q '^makoto-archive-replay/49 total 2804 replayed 2243 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 263 computed 121 encodings 28 recursive 42 functions 10 grounded 28 list_context 12 cuts 2 relational 19 recursive_core 2 affine 1 pointwise 2 sliced 10 focused 1 components 18 cases 4 exits 13 inverted_cases 1 frame_return 1 omitted 561$' "$d/out"
cat "$d/out"
for n in 2283 2291 2365 2369; do
    sed "/^$n /s/\\[1\\]\\]}/[0]]}/" "$here/norito.samples" > "$d/changed"
    grep -q "^$n .*\\[0\\]\\]}" "$d/changed"
    pack_slots "$d/changed" > "$d/slots"
    test_archive norito-samples-weight 1
done
sed '/^2369 /s/"concrete_encodings"/"bounds"/' "$here/norito.samples" > "$d/changed"
grep -q '^2369 .*"bounds"' "$d/changed"
pack_slots "$d/changed" > "$d/slots"
test_archive norito-samples-selector 1

sort -n "$d/samples-contexts" "$here/norito.folds" > "$d/folds-contexts"
pack_slots "$d/folds-contexts" > "$d/slots"
test_archive v49-refuses-folds-pack 1 92b90d352e8ba160c6bf4feff677b6989d4df542d58f72b457db2461a4b873fc
mode="archive-replay-v50"
test_archive norito-folds 3 92b90d352e8ba160c6bf4feff677b6989d4df542d58f72b457db2461a4b873fc
grep -q '^makoto-archive-replay/50 total 2804 replayed 2247 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 263 computed 121 encodings 28 recursive 46 functions 10 grounded 28 list_context 12 cuts 2 relational 19 recursive_core 2 affine 1 pointwise 2 sliced 10 focused 1 components 18 cases 4 exits 13 inverted_cases 1 frame_return 1 omitted 557$' "$d/out"
cat "$d/out"
for n in 74 177 1333 1338; do
    sed "/^$n /s/\\[1\\]\\]}/[0]]}/" "$here/norito.folds" > "$d/changed"
    grep -q "^$n .*\\[0\\]\\]}" "$d/changed"
    pack_slots "$d/changed" > "$d/slots"
    test_archive norito-folds-weight 1
done

sort -n "$d/folds-contexts" "$here/norito.joint" > "$d/joint-contexts"
pack_slots "$d/joint-contexts" > "$d/slots"
test_archive v50-refuses-joint-pack 1 0675118325d999c40aab90a64c01058ad8543432b686e3955abe3bcf5d16d762
mode="archive-replay-v51"
test_archive norito-joint 3 0675118325d999c40aab90a64c01058ad8543432b686e3955abe3bcf5d16d762
grep -q '^makoto-archive-replay/51 total 2804 replayed 2253 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 263 computed 121 encodings 28 recursive 46 functions 10 grounded 28 list_context 12 cuts 2 relational 21 recursive_core 2 affine 1 pointwise 2 sliced 10 focused 1 components 22 cases 4 exits 13 inverted_cases 1 frame_return 1 omitted 551$' "$d/out"
cat "$d/out"
for n in 1104 1117 1264 1276 1289 2133; do
    sed "/^$n /s/\\[1\\]\\]}/[0]]}/" "$here/norito.joint" > "$d/changed"
    grep -q "^$n .*\\[0\\]\\]}" "$d/changed"
    pack_slots "$d/changed" > "$d/slots"
    test_archive norito-joint-weight 1
done

sort -n "$d/joint-contexts" "$here/norito.frames" > "$d/frames-contexts"
pack_slots "$d/frames-contexts" > "$d/slots"
test_archive v51-refuses-frames-pack 1 8b15f33c50daf8aedfc2c5710a869e0910a644989a0e8eb49a05a125440e1745
mode="archive-replay-v52"
test_archive norito-frames 3 8b15f33c50daf8aedfc2c5710a869e0910a644989a0e8eb49a05a125440e1745
grep -q '^makoto-archive-replay/52 total 2804 replayed 2257 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 263 computed 121 encodings 28 recursive 46 functions 10 grounded 28 list_context 12 cuts 2 relational 21 recursive_core 2 affine 1 pointwise 2 sliced 10 focused 1 components 22 cases 4 exits 13 inverted_cases 1 frame_return 1 frames 4 omitted 547$' "$d/out"
cat "$d/out"
for n in 1160 1502 2063 2228; do
    sed "/^$n /s/\\[1\\]\\]}/[0]]}/" "$here/norito.frames" > "$d/changed"
    grep -q "^$n .*\\[0\\]\\]}" "$d/changed"
    pack_slots "$d/changed" > "$d/slots"
    test_archive norito-frames-weight 1
done

sort -n "$d/frames-contexts" "$here/norito.successful" > "$d/successful-contexts"
pack_slots "$d/successful-contexts" > "$d/slots"
test_archive v52-refuses-successful-pack 1 5616382fbb20d6219157d267a504ad7321df5e6c592510a75c7f804a5e206eb8
mode="archive-replay-v53"
test_archive norito-successful 3 5616382fbb20d6219157d267a504ad7321df5e6c592510a75c7f804a5e206eb8
grep -q '^makoto-archive-replay/53 total 2804 replayed 2260 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 263 computed 121 encodings 28 recursive 46 functions 10 grounded 28 list_context 12 cuts 2 relational 21 recursive_core 2 affine 1 pointwise 2 sliced 10 focused 1 components 22 cases 4 exits 13 inverted_cases 1 frame_return 4 frames 4 omitted 544$' "$d/out"
cat "$d/out"
for n in 1193 1277 1325; do
    sed "/^$n /s/\\[1\\]\\]}/[0]]}/" "$here/norito.successful" > "$d/changed"
    grep -q "^$n .*\\[0\\]\\]}" "$d/changed"
    pack_slots "$d/changed" > "$d/slots"
    test_archive norito-successful-weight 1
done

sort -n "$d/successful-contexts" "$here/norito.writers" > "$d/writers-contexts"
pack_slots "$d/writers-contexts" > "$d/slots"
test_archive v53-refuses-writers-pack 1 0055bd1c286fd6a65217d8f6a21fec76be75e0a2e9ac48e1679ab04b10a16318
mode="archive-replay-v54"
test_archive norito-writers 3 0055bd1c286fd6a65217d8f6a21fec76be75e0a2e9ac48e1679ab04b10a16318
grep -q '^makoto-archive-replay/54 total 2804 replayed 2263 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 263 computed 121 encodings 28 recursive 46 functions 10 grounded 28 list_context 12 cuts 2 relational 21 recursive_core 2 affine 1 pointwise 2 sliced 11 focused 1 components 22 cases 5 exits 13 inverted_cases 2 frame_return 4 frames 4 omitted 541$' "$d/out"
cat "$d/out"
for n in 1500 1965 2180; do
    sed "/^$n /s/\\[1\\]\\]}/[0]]}/" "$here/norito.writers" > "$d/changed"
    grep -q "^$n .*\\[0\\]\\]}" "$d/changed"
    pack_slots "$d/changed" > "$d/slots"
    test_archive norito-writers-weight 1
done

sort -n "$d/writers-contexts" "$here/norito.rejected" > "$d/rejected-contexts"
pack_slots "$d/rejected-contexts" > "$d/slots"
test_archive v54-refuses-rejected-pack 1 aedee4f337713196720b9e1402b0b3f7d425090d02775b31b6188dec26e3431f
mode="archive-replay-v55"
test_archive norito-rejected 3 aedee4f337713196720b9e1402b0b3f7d425090d02775b31b6188dec26e3431f
grep -q '^makoto-archive-replay/55 total 2804 replayed 2267 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 263 computed 121 encodings 28 recursive 46 functions 10 grounded 28 list_context 12 cuts 2 relational 21 recursive_core 2 affine 1 pointwise 2 sliced 11 focused 1 components 22 cases 5 exits 13 inverted_cases 2 frame_return 4 frames 4 rejected_cell 2 case_components 1 control 1 omitted 537$' "$d/out"
cat "$d/out"
for n in 1266 1273 1318 1322; do
    sed "/^$n /s/\\[1\\]\\]}/[0]]}/" "$here/norito.rejected" > "$d/changed"
    grep -q "^$n .*\\[0\\]\\]}" "$d/changed"
    pack_slots "$d/changed" > "$d/slots"
    test_archive norito-rejected-weight 1
done

sort -n "$d/rejected-contexts" "$here/norito.serialized" > "$d/serialized-contexts"
pack_slots "$d/serialized-contexts" > "$d/slots"
test_archive v55-refuses-serialized-pack 1 d3a3c30067a77fb266e6ff6f62f013b73316ad0d68315175d67492b815536f8b
mode="archive-replay-v56"
test_archive norito-serialized 3 d3a3c30067a77fb266e6ff6f62f013b73316ad0d68315175d67492b815536f8b
grep -q '^makoto-archive-replay/56 total 2804 replayed 2280 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 263 computed 121 encodings 35 recursive 48 functions 13 grounded 29 list_context 12 cuts 2 relational 21 recursive_core 2 affine 1 pointwise 2 sliced 11 focused 1 components 22 cases 5 exits 13 inverted_cases 2 frame_return 4 frames 4 rejected_cell 2 case_components 1 control 1 omitted 524$' "$d/out"
cat "$d/out"
for n in 330 1762 1766 1779 1793 1809 1811 1812 2292 2311 2314 2317 2374; do
    sed "/^$n /s/\\[1\\]\\]}/[0]]}/" "$here/norito.serialized" > "$d/changed"
    grep -q "^$n .*\\[0\\]\\]}" "$d/changed"
    pack_slots "$d/changed" > "$d/slots"
    test_archive norito-serialized-weight 1
done

sort -n "$d/serialized-contexts" "$here/norito.payloads" > "$d/payloads-contexts"
pack_slots "$d/payloads-contexts" > "$d/slots"
test_archive v56-refuses-payloads-pack 1 1df42a480835561f438373acb71b4295db20e27bd1e46ef371714ec4f55362d3
mode="archive-replay-v57"
test_archive norito-payloads 3 1df42a480835561f438373acb71b4295db20e27bd1e46ef371714ec4f55362d3
grep -q '^makoto-archive-replay/57 total 2804 replayed 2298 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 263 computed 121 encodings 50 recursive 48 functions 13 grounded 30 list_context 12 cuts 2 relational 21 recursive_core 2 affine 1 pointwise 2 sliced 11 focused 1 components 22 cases 7 exits 13 inverted_cases 2 frame_return 4 frames 4 rejected_cell 2 case_components 1 control 1 omitted 506$' "$d/out"
cat "$d/out"
for n in 2297 2299 2301 2302 2303 2306 2307 2318 2319 2320 2321 2322 2323 2324 2345 2347 2348 2352; do
    sed "/^$n /s/\\[1\\]\\]}/[0]]}/" "$here/norito.payloads" > "$d/changed"
    grep -q "^$n .*\\[0\\]\\]}" "$d/changed"
    pack_slots "$d/changed" > "$d/slots"
    test_archive norito-payloads-weight 1
done
# The retained columns in these cases require a different matrix.
while IFS= read -r record; do
    printf '%s\n' "$record" > "$d/short-payloads"
    pack_slots "$d/short-payloads" > "$d/slots"
    test_archive norito-payloads-shortened 1
done <<'PAYLOADS_WIDTH'
2295 {"base":"sha256:510e0bcb7b81611208f3e57b083f3b4d258ca9b7ab315bfd84dd962c5e42e143","goal":"sha256:3fdf3fc2b81bb46dd57727f9e8ea64b66c87302445238f7d3d0a34c6de138b36","id":"payload::boolean_and_character_payloads#s10.assert.1","profile":"makoto-linear/3","translation":"grounded","weights":[[1]]}
2296 {"base":"sha256:510e0bcb7b81611208f3e57b083f3b4d258ca9b7ab315bfd84dd962c5e42e143","goal":"sha256:ae49b844c4efa4ce7cd50140179393d40594b16b44a4dd7ba410201a29c38263","id":"payload::boolean_and_character_payloads#s11.assert.1","profile":"makoto-linear/3","translation":"grounded","weights":[[1]]}
2346 {"base":"sha256:510e0bcb7b81611208f3e57b083f3b4d258ca9b7ab315bfd84dd962c5e42e143","goal":"sha256:ddd2021468c92083338b41ee185ba948cae49e87f7eecffe99fa50c464444c9d","id":"payload::option_result_and_field_boundaries#s10.assert.1","profile":"makoto-linear/3","translation":"grounded","weights":[[1]]}
PAYLOADS_WIDTH

sort -n "$d/payloads-contexts" "$here/norito.nested" > "$d/nested-contexts"
pack_slots "$d/nested-contexts" > "$d/slots"
test_archive v57-refuses-nested-pack 1 fe4797bcef089abb51ceae7e2488b696d215d3ed51a152d8b153edfd5e6c1657
mode="archive-replay-v58"
test_archive norito-nested 3 fe4797bcef089abb51ceae7e2488b696d215d3ed51a152d8b153edfd5e6c1657
grep -q '^makoto-archive-replay/58 total 2804 replayed 2305 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 263 computed 121 encodings 55 recursive 48 functions 13 grounded 30 list_context 12 cuts 2 relational 21 recursive_core 2 affine 1 pointwise 2 sliced 11 focused 1 components 22 cases 8 exits 13 inverted_cases 2 frame_return 4 frames 4 rejected_cell 2 case_components 1 control 1 finite_range 1 omitted 499$' "$d/out"
cat "$d/out"
for n in 2220 2353 2355 2356 2361 2362 2363; do
    sed "/^$n /s/\\[1\\]\\]}/[0]]}/" "$here/norito.nested" > "$d/changed"
    grep -q "^$n .*\\[0\\]\\]}" "$d/changed"
    pack_slots "$d/changed" > "$d/slots"
    test_archive norito-nested-weight 1
done

sort -n "$d/nested-contexts" "$here/norito.views" > "$d/views-contexts"
pack_slots "$d/views-contexts" > "$d/slots"
test_archive v58-refuses-views-pack 1 ae923a9784eeb073ffac4cdac2adc75c0f364e0c098ada186d29284a0deac984
mode="archive-replay-v59"
test_archive norito-views 3 ae923a9784eeb073ffac4cdac2adc75c0f364e0c098ada186d29284a0deac984
grep -q '^makoto-archive-replay/59 total 2804 replayed 2317 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 263 computed 121 encodings 63 recursive 48 functions 13 grounded 31 list_context 12 cuts 2 relational 21 recursive_core 2 affine 1 pointwise 2 sliced 11 focused 1 components 22 cases 8 exits 13 inverted_cases 3 frame_return 4 frames 4 rejected_cell 2 case_components 3 control 1 finite_range 1 omitted 487$' "$d/out"
cat "$d/out"
for n in 1515 1520 1522 1523 1528 1536 1537 1538 1539 1550 1559 1562; do
    sed "/^$n /s/\\[1\\]\\]}/[0]]}/" "$here/norito.views" > "$d/changed"
    grep -q "^$n .*\\[0\\]\\]}" "$d/changed"
    pack_slots "$d/changed" > "$d/slots"
    test_archive norito-views-weight 1
done

sort -n "$d/views-contexts" "$here/norito.reading" > "$d/reading-contexts"
pack_slots "$d/reading-contexts" > "$d/slots"
test_archive v59-refuses-reading-pack 1 3bc69847da9f60f9bc967022ed28a146bf6af0e8d3dafd2d9549bf5c4bc543cc
mode="archive-replay-v60"
test_archive norito-reading 3 3bc69847da9f60f9bc967022ed28a146bf6af0e8d3dafd2d9549bf5c4bc543cc
grep -q '^makoto-archive-replay/60 total 2804 replayed 2320 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 266 computed 121 encodings 63 recursive 48 functions 13 grounded 31 list_context 12 cuts 2 relational 21 recursive_core 2 affine 1 pointwise 2 sliced 11 focused 1 components 22 cases 8 exits 13 inverted_cases 3 frame_return 4 frames 4 rejected_cell 2 case_components 3 control 1 finite_range 1 omitted 484$' "$d/out"
cat "$d/out"
for n in 334 335 840; do
    sed "/^$n /s/\"weights\":.*/\"weights\":[[0]]}/" "$here/norito.reading" > "$d/changed"
    grep -q "^$n .*\\[\\[0\\]\\]}" "$d/changed"
    pack_slots "$d/changed" > "$d/slots"
    test_archive norito-reading-weight 1
done

sort -n "$d/reading-contexts" "$here/norito.headers" > "$d/headers-contexts"
pack_slots "$d/headers-contexts" > "$d/slots"
test_archive v60-refuses-headers-pack 1 dbe68ff82d959512c0352ab0e474d9159afd312dd453bdeec6776f715708c8e9
mode="archive-replay-v61"
test_archive norito-headers 3 dbe68ff82d959512c0352ab0e474d9159afd312dd453bdeec6776f715708c8e9
grep -q '^makoto-archive-replay/61 total 2804 replayed 2324 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 266 computed 121 encodings 67 recursive 48 functions 13 grounded 31 list_context 12 cuts 2 relational 21 recursive_core 2 affine 1 pointwise 2 sliced 11 focused 1 components 22 cases 8 exits 13 inverted_cases 3 frame_return 4 frames 4 rejected_cell 2 case_components 3 control 1 finite_range 1 omitted 480$' "$d/out"
cat "$d/out"
for n in 1565 1568 1575 1577; do
    sed "/^$n /s/\\[1\\]\\]}/[0]]}/" "$here/norito.headers" > "$d/changed"
    grep -q "^$n .*\\[0\\]\\]}" "$d/changed"
    pack_slots "$d/changed" > "$d/slots"
    test_archive norito-headers-weight 1
done

sort -n "$d/headers-contexts" "$here/norito.sealed" > "$d/sealed-contexts"
pack_slots "$d/sealed-contexts" > "$d/slots"
test_archive v61-refuses-sealed-pack 1 84394427b5cfe8b38a920102a6f685c3e49aad0a745151c0f656a20469103ee5
mode="archive-replay-v62"
test_archive norito-sealed 3 84394427b5cfe8b38a920102a6f685c3e49aad0a745151c0f656a20469103ee5
grep -q '^makoto-archive-replay/62 total 2804 replayed 2328 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 266 computed 121 encodings 70 recursive 48 functions 13 grounded 31 list_context 12 cuts 2 relational 22 recursive_core 2 affine 1 pointwise 2 sliced 11 focused 1 components 22 cases 8 exits 13 inverted_cases 3 frame_return 4 frames 4 rejected_cell 2 case_components 3 control 1 finite_range 1 omitted 476$' "$d/out"
cat "$d/out"
for n in 1507 1509 1570 1572; do
    sed "/^$n /s/\\[1\\]\\]}/[0]]}/" "$here/norito.sealed" > "$d/changed"
    grep -q "^$n .*\\[0\\]\\]}" "$d/changed"
    pack_slots "$d/changed" > "$d/slots"
    test_archive norito-sealed-weight 1
done

sort -n "$d/sealed-contexts" "$here/norito.alignment" > "$d/alignment-contexts"
pack_slots "$d/alignment-contexts" > "$d/slots"
test_archive v62-refuses-alignment-pack 1 b08692f0594bc17bd3befd09026865c409d6b39015576c5f8cab5a0c38607592
mode="archive-replay-v63"
test_archive norito-alignment 3 b08692f0594bc17bd3befd09026865c409d6b39015576c5f8cab5a0c38607592
grep -q '^makoto-archive-replay/63 total 2804 replayed 2329 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 266 computed 121 encodings 70 recursive 48 functions 13 grounded 31 list_context 12 cuts 2 relational 22 recursive_core 2 affine 1 pointwise 2 sliced 11 focused 1 components 22 cases 8 exits 13 inverted_cases 3 frame_return 4 frames 4 rejected_cell 2 case_components 3 control 1 finite_range 1 word_cases 1 omitted 475$' "$d/out"
cat "$d/out"
sed "/^1508 /s/\\[1\\]\\]}/[0]]}/" "$here/norito.alignment" > "$d/changed"
grep -q "^1508 .*\\[0\\]\\]}" "$d/changed"
pack_slots "$d/changed" > "$d/slots"
test_archive norito-alignment-weight 1

sort -n "$d/alignment-contexts" "$here/norito.stalled" > "$d/stalled-contexts"
pack_slots "$d/stalled-contexts" > "$d/slots"
test_archive v63-refuses-stalled-pack 1 9aa49002e00ffde69bc3deaebc3d9d7df08de160ec84dfdd2740211fc536c4f8
mode="archive-replay-v64"
test_archive norito-stalled 3 9aa49002e00ffde69bc3deaebc3d9d7df08de160ec84dfdd2740211fc536c4f8
grep -q '^makoto-archive-replay/64 total 2804 replayed 2330 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 266 computed 121 encodings 71 recursive 48 functions 13 grounded 31 list_context 12 cuts 2 relational 22 recursive_core 2 affine 1 pointwise 2 sliced 11 focused 1 components 22 cases 8 exits 13 inverted_cases 3 frame_return 4 frames 4 rejected_cell 2 case_components 3 control 1 finite_range 1 word_cases 1 omitted 474$' "$d/out"
cat "$d/out"
sed "/^1165 /s/\\[1\\]\\]}/[0]]}/" "$here/norito.stalled" > "$d/changed"
grep -q "^1165 .*\\[0\\]\\]}" "$d/changed"
pack_slots "$d/changed" > "$d/slots"
test_archive norito-stalled-weight 1

sort -n "$d/stalled-contexts" "$here/norito.prefix-tree" > "$d/prefix-tree-contexts"
pack_slots "$d/prefix-tree-contexts" > "$d/slots"
test_archive v64-refuses-prefix-tree-pack 1 65684a2ae0b6ada3c98c7b160c07fff478a4d0e6898fe0ce8b26079e52334efa
mode="archive-replay-v65"
test_archive norito-prefix-tree 3 65684a2ae0b6ada3c98c7b160c07fff478a4d0e6898fe0ce8b26079e52334efa
grep -q '^makoto-archive-replay/65 total 2804 replayed 2331 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 266 computed 121 encodings 71 recursive 48 functions 13 grounded 31 list_context 12 cuts 2 relational 22 recursive_core 2 affine 1 pointwise 2 sliced 11 focused 1 components 22 cases 8 exits 13 inverted_cases 3 frame_return 4 frames 4 rejected_cell 2 case_components 3 control 1 finite_range 1 word_cases 1 tree 1 omitted 473$' "$d/out"
cat "$d/out"
sed "/^2391 /s/\\[1\\]\\]}/[0]]}/" "$here/norito.prefix-tree" > "$d/changed"
grep -q "^2391 .*\\[0\\]\\]}" "$d/changed"
pack_slots "$d/changed" > "$d/slots"
test_archive norito-prefix-tree-weight 1

sort -n "$d/prefix-tree-contexts" "$here/norito.text-owned" > "$d/text-owned-contexts"
pack_slots "$d/text-owned-contexts" > "$d/slots"
test_archive v65-refuses-text-owned-pack 1 ac08681e7e3ad35b70ff84f41341962281424daaae3cbe62ce617f08658f120c
mode="archive-replay-v66"
test_archive norito-text-owned 3 ac08681e7e3ad35b70ff84f41341962281424daaae3cbe62ce617f08658f120c
grep -q '^makoto-archive-replay/66 total 2804 replayed 2334 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 266 computed 121 encodings 73 recursive 48 functions 13 grounded 31 list_context 12 cuts 2 relational 22 recursive_core 2 affine 1 pointwise 2 sliced 12 focused 1 components 22 cases 8 exits 13 inverted_cases 3 frame_return 4 frames 4 rejected_cell 2 case_components 3 control 1 finite_range 1 word_cases 1 tree 1 omitted 470$' "$d/out"
cat "$d/out"
for n in 2454 2455 2456; do
    sed "/^$n /s/\\[1\\]\\]}/[0]]}/" "$here/norito.text-owned" > "$d/changed"
    grep -q "^$n .*\\[0\\]\\]}" "$d/changed"
    pack_slots "$d/changed" > "$d/slots"
    test_archive norito-text-owned-weight 1
done

sort -n "$d/text-owned-contexts" "$here/norito.span-controls" > "$d/span-controls-contexts"
pack_slots "$d/span-controls-contexts" > "$d/slots"
test_archive v66-refuses-span-controls-pack 1 2f5a825288a1dfaafcfdca7d3ecc2b6b640f5a32171e30905fc4849c87be3661
mode="archive-replay-v67"
test_archive norito-span-controls 3 2f5a825288a1dfaafcfdca7d3ecc2b6b640f5a32171e30905fc4849c87be3661
grep -q '^makoto-archive-replay/67 total 2804 replayed 2336 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 268 computed 121 encodings 73 recursive 48 functions 13 grounded 31 list_context 12 cuts 2 relational 22 recursive_core 2 affine 1 pointwise 2 sliced 12 focused 1 components 22 cases 8 exits 13 inverted_cases 3 frame_return 4 frames 4 rejected_cell 2 case_components 3 control 1 finite_range 1 word_cases 1 tree 1 omitted 468$' "$d/out"
cat "$d/out"
for n in 838 851; do
    sed "/^$n /s/\\[1\\]\\]}/[0]]}/" "$here/norito.span-controls" > "$d/changed"
    grep -q "^$n .*\\[0\\]\\]}" "$d/changed"
    pack_slots "$d/changed" > "$d/slots"
    test_archive norito-span-controls-weight 1
done

sort -n "$d/span-controls-contexts" "$here/norito.filled" > "$d/filled-contexts"
pack_slots "$d/filled-contexts" > "$d/slots"
test_archive v67-refuses-filled-pack 1 c7c95d4518e06a6bfaa1e6252000fc150d97560c1188774ec8f4774b2fa6fc98
mode="archive-replay-v68"
test_archive norito-filled 3 c7c95d4518e06a6bfaa1e6252000fc150d97560c1188774ec8f4774b2fa6fc98
grep -q '^makoto-archive-replay/68 total 2804 replayed 2338 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 268 computed 121 encodings 73 recursive 48 functions 13 grounded 31 list_context 12 cuts 2 relational 22 recursive_core 2 affine 1 pointwise 2 sliced 12 focused 1 components 22 cases 8 exits 13 inverted_cases 3 frame_return 4 frames 6 rejected_cell 2 case_components 3 control 1 finite_range 1 word_cases 1 tree 1 omitted 466$' "$d/out"
cat "$d/out"
for n in 379 2791; do
    sed "/^$n /s/\\[1\\]\\]}/[0]]}/" "$here/norito.filled" > "$d/changed"
    grep -q "^$n .*\\[0\\]\\]}" "$d/changed"
    pack_slots "$d/changed" > "$d/slots"
    test_archive norito-filled-weight 1
done

sort -n "$d/filled-contexts" "$here/norito.typed-tag" > "$d/typed-tag-contexts"
pack_slots "$d/typed-tag-contexts" > "$d/slots"
test_archive v68-refuses-typed-tag-pack 1 b70f0013838962a33a9ebd3f56c184699e3e5b01d8760885be5040812b9367af
mode="archive-replay-v69"
test_archive norito-typed-tag 3 b70f0013838962a33a9ebd3f56c184699e3e5b01d8760885be5040812b9367af
grep -q '^makoto-archive-replay/69 total 2804 replayed 2339 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 268 computed 121 encodings 73 recursive 48 functions 13 grounded 31 list_context 12 cuts 2 relational 22 recursive_core 2 affine 1 pointwise 2 sliced 12 focused 1 components 22 cases 9 exits 13 inverted_cases 3 frame_return 4 frames 6 rejected_cell 2 case_components 3 control 1 finite_range 1 word_cases 1 tree 1 omitted 465$' "$d/out"
cat "$d/out"
sed "/^1919 /s/\\[1\\]\\]}/[0]]}/" "$here/norito.typed-tag" > "$d/changed"
grep -q "^1919 .*\\[0\\]\\]}" "$d/changed"
pack_slots "$d/changed" > "$d/slots"
test_archive norito-typed-tag-weight 1

sort -n "$d/typed-tag-contexts" "$here/norito.entries" > "$d/entries-contexts"
pack_slots "$d/entries-contexts" > "$d/slots"
test_archive v69-refuses-entries-pack 1 c29c5c68cce191d46df540afa3182415ccdbae7ec761934d021cce7106c24992
mode="archive-replay-v70"
test_archive norito-entries 3 c29c5c68cce191d46df540afa3182415ccdbae7ec761934d021cce7106c24992
grep -q '^makoto-archive-replay/70 total 2804 replayed 2344 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 268 computed 121 encodings 78 recursive 48 functions 13 grounded 31 list_context 12 cuts 2 relational 22 recursive_core 2 affine 1 pointwise 2 sliced 12 focused 1 components 22 cases 9 exits 13 inverted_cases 3 frame_return 4 frames 6 rejected_cell 2 case_components 3 control 1 finite_range 1 word_cases 1 tree 1 omitted 460$' "$d/out"
cat "$d/out"
for n in 1087 1088 1089 1091 1093; do
    sed "/^$n /s/\\[1\\]\\]}/[0]]}/" "$here/norito.entries" > "$d/changed"
    grep -q "^$n .*\\[0\\]\\]}" "$d/changed"
    pack_slots "$d/changed" > "$d/slots"
    test_archive norito-entries-weight 1
done

sort -n "$d/entries-contexts" "$here/norito.prefix-cases" > "$d/prefix-cases-contexts"
pack_slots "$d/prefix-cases-contexts" > "$d/slots"
test_archive v70-refuses-prefix-cases-pack 1 525886c2d499b6c2a977dedbe82c7a90619896a5aef82abc04449505e72e9d0f
mode="archive-replay-v71"
test_archive norito-prefix-cases 3 525886c2d499b6c2a977dedbe82c7a90619896a5aef82abc04449505e72e9d0f
grep -q '^makoto-archive-replay/71 total 2804 replayed 2346 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 268 computed 121 encodings 78 recursive 48 functions 13 grounded 31 list_context 12 cuts 2 relational 22 recursive_core 2 affine 1 pointwise 2 sliced 12 focused 1 components 22 cases 11 exits 13 inverted_cases 3 frame_return 4 frames 6 rejected_cell 2 case_components 3 control 1 finite_range 1 word_cases 1 tree 1 omitted 458$' "$d/out"
cat "$d/out"
for n in 2197 2223; do
    sed "/^$n /s/\\[1\\]\\]}/[0]]}/" "$here/norito.prefix-cases" > "$d/changed"
    grep -q "^$n .*\\[0\\]\\]}" "$d/changed"
    pack_slots "$d/changed" > "$d/slots"
    test_archive norito-prefix-cases-weight 1
done

sort -n "$d/prefix-cases-contexts" "$here/norito.joined-tag" > "$d/joined-tag-contexts"
pack_slots "$d/joined-tag-contexts" > "$d/slots"
test_archive v71-refuses-joined-tag-pack 1 3abf712f9940c305f3082f64423a5da723ce955251e9365b017eb52b225ff968
mode="archive-replay-v72"
test_archive norito-joined-tag 3 3abf712f9940c305f3082f64423a5da723ce955251e9365b017eb52b225ff968
grep -q '^makoto-archive-replay/72 total 2804 replayed 2347 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 268 computed 121 encodings 78 recursive 48 functions 13 grounded 31 list_context 12 cuts 2 relational 22 recursive_core 2 affine 1 pointwise 2 sliced 12 focused 1 components 22 cases 11 exits 13 inverted_cases 3 frame_return 5 frames 6 rejected_cell 2 case_components 3 control 1 finite_range 1 word_cases 1 tree 1 omitted 457$' "$d/out"
cat "$d/out"
sed "/^2277 /s/\\[1\\]\\]}/[0]]}/" "$here/norito.joined-tag" > "$d/changed"
grep -q "^2277 .*\\[0\\]\\]}" "$d/changed"
pack_slots "$d/changed" > "$d/slots"
test_archive norito-joined-tag-weight 1

sort -n "$d/joined-tag-contexts" "$here/norito.contract-reads" > "$d/contract-reads-contexts"
pack_slots "$d/contract-reads-contexts" > "$d/slots"
test_archive v72-refuses-contract-reads-pack 1 69e7438d70332568c5b2ef0c8409da7f4bab50f3c5837d461d1425fc49f385dd
mode="archive-replay-v73"
test_archive norito-contract-reads 3 69e7438d70332568c5b2ef0c8409da7f4bab50f3c5837d461d1425fc49f385dd
grep -q '^makoto-archive-replay/73 total 2804 replayed 2351 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 268 computed 121 encodings 78 recursive 48 functions 13 grounded 31 list_context 12 cuts 2 relational 22 recursive_core 2 affine 1 pointwise 2 sliced 12 focused 1 components 22 cases 11 exits 13 inverted_cases 4 frame_return 5 frames 6 rejected_cell 2 case_components 3 control 1 finite_range 1 word_cases 1 tree 1 contract_cases 3 omitted 453$' "$d/out"
cat "$d/out"
for n in 1073 1075 1076 1078; do
    sed "/^$n /s/\\[1\\]\\]}/[0]]}/" "$here/norito.contract-reads" > "$d/changed"
    grep -q "^$n .*\\[0\\]\\]}" "$d/changed"
    pack_slots "$d/changed" > "$d/slots"
    test_archive norito-contract-reads-weight 1
done

sort -n "$d/contract-reads-contexts" "$here/norito.ring" > "$d/ring-contexts"
pack_slots "$d/ring-contexts" > "$d/slots"
test_archive v73-refuses-ring-pack 1 860e965117485f2a55f413e78f97a50292f9ccdd639aeaee5bf25dc33c32f146
mode="archive-replay-v74"
test_archive norito-ring 3 860e965117485f2a55f413e78f97a50292f9ccdd639aeaee5bf25dc33c32f146
grep -q '^makoto-archive-replay/74 total 2804 replayed 2353 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 268 computed 121 encodings 78 recursive 50 functions 13 grounded 31 list_context 12 cuts 2 relational 22 recursive_core 2 affine 1 pointwise 2 sliced 12 focused 1 components 22 cases 11 exits 13 inverted_cases 4 frame_return 5 frames 6 rejected_cell 2 case_components 3 control 1 finite_range 1 word_cases 1 tree 1 contract_cases 3 omitted 451$' "$d/out"
cat "$d/out"
for n in 540 650; do
    sed "/^$n /s/\\[1\\]\\]}/[0]]}/" "$here/norito.ring" > "$d/changed"
    grep -q "^$n .*\\[0\\]\\]}" "$d/changed"
    pack_slots "$d/changed" > "$d/slots"
    test_archive norito-ring-weight 1
done

sort -n "$d/ring-contexts" "$here/norito.empty-digits" > "$d/empty-digits-contexts"
pack_slots "$d/empty-digits-contexts" > "$d/slots"
test_archive v74-refuses-empty-digits-pack 1 3884c39062c72d10c37b56c6f816ae1a7b1fc0e1fc64540282bc7da5c9f7a266
mode="archive-replay-v75"
test_archive norito-empty-digits 3 3884c39062c72d10c37b56c6f816ae1a7b1fc0e1fc64540282bc7da5c9f7a266
grep -q '^makoto-archive-replay/75 total 2804 replayed 2355 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 268 computed 121 encodings 78 recursive 52 functions 13 grounded 31 list_context 12 cuts 2 relational 22 recursive_core 2 affine 1 pointwise 2 sliced 12 focused 1 components 22 cases 11 exits 13 inverted_cases 4 frame_return 5 frames 6 rejected_cell 2 case_components 3 control 1 finite_range 1 word_cases 1 tree 1 contract_cases 3 omitted 449$' "$d/out"
cat "$d/out"
for n in 2158 2203; do
    sed "/^$n /s/\\[1\\]\\]}/[0]]}/" "$here/norito.empty-digits" > "$d/changed"
    grep -q "^$n .*\\[0\\]\\]}" "$d/changed"
    pack_slots "$d/changed" > "$d/slots"
    test_archive norito-empty-digits-weight 1
done

sort -n "$d/empty-digits-contexts" "$here/norito.batch" > "$d/batch-contexts"
pack_slots "$d/batch-contexts" > "$d/slots"
test_archive v75-refuses-batch-pack 1 9577bbdcd9cef0665ebd984c3e4e94bf7859631ebac252e37b30330284a5b68e
mode="archive-replay-v76"
test_archive norito-batch 3 9577bbdcd9cef0665ebd984c3e4e94bf7859631ebac252e37b30330284a5b68e
grep -q '^makoto-archive-replay/76 total 2804 replayed 2359 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 268 computed 121 encodings 78 recursive 56 functions 13 grounded 31 list_context 12 cuts 2 relational 22 recursive_core 2 affine 1 pointwise 2 sliced 12 focused 1 components 22 cases 11 exits 13 inverted_cases 4 frame_return 5 frames 6 rejected_cell 2 case_components 3 control 1 finite_range 1 word_cases 1 tree 1 contract_cases 3 omitted 445$' "$d/out"
cat "$d/out"
for n in 535 542 645 652; do
    sed "/^$n /s/\\[1\\]\\]}/[0]]}/" "$here/norito.batch" > "$d/changed"
    grep -q "^$n .*\\[0\\]\\]}" "$d/changed"
    pack_slots "$d/changed" > "$d/slots"
    test_archive norito-batch-weight 1
done

sort -n "$d/batch-contexts" "$here/norito.fold-fields" > "$d/fold-fields-contexts"
pack_slots "$d/fold-fields-contexts" > "$d/slots"
test_archive v76-refuses-fold-fields-pack 1 540de132556d2e5745d82c925241d90b0cadf50df82af00bf8b7bce696ff811a
mode="archive-replay-v77"
test_archive norito-fold-fields 3 540de132556d2e5745d82c925241d90b0cadf50df82af00bf8b7bce696ff811a
grep -q '^makoto-archive-replay/77 total 2804 replayed 2361 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 268 computed 121 encodings 78 recursive 58 functions 13 grounded 31 list_context 12 cuts 2 relational 22 recursive_core 2 affine 1 pointwise 2 sliced 12 focused 1 components 22 cases 11 exits 13 inverted_cases 4 frame_return 5 frames 6 rejected_cell 2 case_components 3 control 1 finite_range 1 word_cases 1 tree 1 contract_cases 3 omitted 443$' "$d/out"
cat "$d/out"
for n in 549 661; do
    sed "/^$n /s/\\[1\\]\\]}/[0]]}/" "$here/norito.fold-fields" > "$d/changed"
    grep -q "^$n .*\\[0\\]\\]}" "$d/changed"
    pack_slots "$d/changed" > "$d/slots"
    test_archive norito-fold-fields-weight 1
done

sort -n "$d/fold-fields-contexts" "$here/norito.packed-step" > "$d/packed-step-contexts"
pack_slots "$d/packed-step-contexts" > "$d/slots"
test_archive v77-refuses-packed-step-pack 1 4bcd1fe4b70b7fd546db6c46a2c695bce087dcaeff0736df762fda7448bf0c85
mode="archive-replay-v78"
test_archive norito-packed-step 3 4bcd1fe4b70b7fd546db6c46a2c695bce087dcaeff0736df762fda7448bf0c85
grep -q '^makoto-archive-replay/78 total 2804 replayed 2362 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 268 computed 121 encodings 78 recursive 59 functions 13 grounded 31 list_context 12 cuts 2 relational 22 recursive_core 2 affine 1 pointwise 2 sliced 12 focused 1 components 22 cases 11 exits 13 inverted_cases 4 frame_return 5 frames 6 rejected_cell 2 case_components 3 control 1 finite_range 1 word_cases 1 tree 1 contract_cases 3 omitted 442$' "$d/out"
cat "$d/out"
sed "/^561 /s/\\[1\\]\\]}/[0]]}/" "$here/norito.packed-step" > "$d/changed"
grep -q "^561 .*\\[0\\]\\]}" "$d/changed"
pack_slots "$d/changed" > "$d/slots"
test_archive norito-packed-step-weight 1

sort -n "$d/packed-step-contexts" "$here/norito.row-transition" > "$d/row-transition-contexts"
pack_slots "$d/row-transition-contexts" > "$d/slots"
test_archive v78-refuses-row-transition-pack 1 08d2c793337a710596ac96aefd22f33abcec4ee1d390456676a6ed69b3156d75
mode="archive-replay-v79"
test_archive norito-row-transition 3 08d2c793337a710596ac96aefd22f33abcec4ee1d390456676a6ed69b3156d75
grep -q '^makoto-archive-replay/79 total 2804 replayed 2364 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 268 computed 121 encodings 78 recursive 61 functions 13 grounded 31 list_context 12 cuts 2 relational 22 recursive_core 2 affine 1 pointwise 2 sliced 12 focused 1 components 22 cases 11 exits 13 inverted_cases 4 frame_return 5 frames 6 rejected_cell 2 case_components 3 control 1 finite_range 1 word_cases 1 tree 1 contract_cases 3 omitted 440$' "$d/out"
cat "$d/out"
for n in 501 760; do
    sed "/^$n /s/\\[1\\]\\]}/[0]]}/" "$here/norito.row-transition" > "$d/changed"
    grep -q "^$n .*\\[0\\]\\]}" "$d/changed"
    pack_slots "$d/changed" > "$d/slots"
    test_archive norito-row-transition-weight 1
done

sort -n "$d/row-transition-contexts" "$here/norito.pointwise" > "$d/pointwise-contexts"
pack_slots "$d/pointwise-contexts" > "$d/slots"
test_archive v79-refuses-pointwise-pack 1 de6ddf811e69fe888debc1916ba72b68fa7a0bce5d24a1715b5c7804274f8310
mode="archive-replay-v80"
test_archive norito-pointwise 3 de6ddf811e69fe888debc1916ba72b68fa7a0bce5d24a1715b5c7804274f8310
grep -q '^makoto-archive-replay/80 total 2804 replayed 2366 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 268 computed 121 encodings 78 recursive 63 functions 13 grounded 31 list_context 12 cuts 2 relational 22 recursive_core 2 affine 1 pointwise 2 sliced 12 focused 1 components 22 cases 11 exits 13 inverted_cases 4 frame_return 5 frames 6 rejected_cell 2 case_components 3 control 1 finite_range 1 word_cases 1 tree 1 contract_cases 3 omitted 438$' "$d/out"
cat "$d/out"
for n in 528 787; do
    sed "/^$n /s/\\[1\\]\\]}/[0]]}/" "$here/norito.pointwise" > "$d/changed"
    grep -q "^$n .*\\[0\\]\\]}" "$d/changed"
    pack_slots "$d/changed" > "$d/slots"
    test_archive norito-pointwise-weight 1
done

sort -n "$d/pointwise-contexts" "$here/norito.prefix-copy" > "$d/prefix-copy-contexts"
pack_slots "$d/prefix-copy-contexts" > "$d/slots"
test_archive v80-refuses-prefix-copy-pack 1 ab414c6de32a6edc648f447e95cb6922f272c7cea5a594f2353c2d209de43f51
mode="archive-replay-v81"
test_archive norito-prefix-copy 3 ab414c6de32a6edc648f447e95cb6922f272c7cea5a594f2353c2d209de43f51
grep -q '^makoto-archive-replay/81 total 2804 replayed 2367 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 268 computed 121 encodings 78 recursive 64 functions 13 grounded 31 list_context 12 cuts 2 relational 22 recursive_core 2 affine 1 pointwise 2 sliced 12 focused 1 components 22 cases 11 exits 13 inverted_cases 4 frame_return 5 frames 6 rejected_cell 2 case_components 3 control 1 finite_range 1 word_cases 1 tree 1 contract_cases 3 omitted 437$' "$d/out"
cat "$d/out"
sed "/^589 /s/\\[1\\]\\]}/[0]]}/" "$here/norito.prefix-copy" > "$d/changed"
grep -q "^589 .*\\[0\\]\\]}" "$d/changed"
pack_slots "$d/changed" > "$d/slots"
test_archive norito-prefix-copy-weight 1

sort -n "$d/prefix-copy-contexts" "$here/norito.selector-output" > "$d/selector-output-contexts"
pack_slots "$d/selector-output-contexts" > "$d/slots"
test_archive v81-refuses-selector-output-pack 1 49622a54a6ca96582700ef3ce1e02960a4c6246c76304be1f52a51866f1c60e1
mode="archive-replay-v82"
test_archive norito-selector-output 3 49622a54a6ca96582700ef3ce1e02960a4c6246c76304be1f52a51866f1c60e1
grep -q '^makoto-archive-replay/82 total 2804 replayed 2368 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 268 computed 121 encodings 78 recursive 65 functions 13 grounded 31 list_context 12 cuts 2 relational 22 recursive_core 2 affine 1 pointwise 2 sliced 12 focused 1 components 22 cases 11 exits 13 inverted_cases 4 frame_return 5 frames 6 rejected_cell 2 case_components 3 control 1 finite_range 1 word_cases 1 tree 1 contract_cases 3 omitted 436$' "$d/out"
cat "$d/out"
sed "/^697 /s/\\[1\\]\\]}/[0]]}/" "$here/norito.selector-output" > "$d/changed"
grep -q "^697 .*\\[0\\]\\]}" "$d/changed"
pack_slots "$d/changed" > "$d/slots"
test_archive norito-selector-output-weight 1

sort -n "$d/selector-output-contexts" "$here/norito.presets-map" > "$d/presets-map-contexts"
pack_slots "$d/presets-map-contexts" > "$d/slots"
test_archive v82-refuses-presets-map-pack 1 2a821a1209ef3b85f28223fd84f6f1f109ec3a60f11618254c252377f3d21991
mode="archive-replay-v83"
test_archive norito-presets-map 3 2a821a1209ef3b85f28223fd84f6f1f109ec3a60f11618254c252377f3d21991
grep -q '^makoto-archive-replay/83 total 2804 replayed 2369 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 268 computed 121 encodings 78 recursive 66 functions 13 grounded 31 list_context 12 cuts 2 relational 22 recursive_core 2 affine 1 pointwise 2 sliced 12 focused 1 components 22 cases 11 exits 13 inverted_cases 4 frame_return 5 frames 6 rejected_cell 2 case_components 3 control 1 finite_range 1 word_cases 1 tree 1 contract_cases 3 omitted 435$' "$d/out"
cat "$d/out"
sed "/^634 /s/\\[1\\]\\]}/[0]]}/" "$here/norito.presets-map" > "$d/changed"
grep -q "^634 .*\\[0\\]\\]}" "$d/changed"
pack_slots "$d/changed" > "$d/slots"
test_archive norito-presets-map-weight 1

sort -n "$d/presets-map-contexts" "$here/norito.observed-width" > "$d/observed-width-contexts"
pack_slots "$d/observed-width-contexts" > "$d/slots"
test_archive v83-refuses-observed-width-pack 1 01504f5f140f2d917e80cc27c676b01dcd55310488501560d1fd4e705dc58ae6
mode="archive-replay-v84"
test_archive norito-observed-width 3 01504f5f140f2d917e80cc27c676b01dcd55310488501560d1fd4e705dc58ae6
grep -q '^makoto-archive-replay/84 total 2804 replayed 2370 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 269 computed 121 encodings 78 recursive 66 functions 13 grounded 31 list_context 12 cuts 2 relational 22 recursive_core 2 affine 1 pointwise 2 sliced 12 focused 1 components 22 cases 11 exits 13 inverted_cases 4 frame_return 5 frames 6 rejected_cell 2 case_components 3 control 1 finite_range 1 word_cases 1 tree 1 contract_cases 3 omitted 434$' "$d/out"
cat "$d/out"
sed "/^698 /s/\\[1\\]\\]}/[0]]}/" "$here/norito.observed-width" > "$d/changed"
grep -q "^698 .*\\[0\\]\\]}" "$d/changed"
pack_slots "$d/changed" > "$d/slots"
test_archive norito-observed-width-weight 1

sort -n "$d/observed-width-contexts" "$here/norito.held-scalar" > "$d/held-scalar-contexts"
pack_slots "$d/held-scalar-contexts" > "$d/slots"
test_archive v84-refuses-held-scalar-pack 1 f967745050be5b1c3e00590cbceea9338f9a029e94188ece2f1842c88a600d72
mode="archive-replay-v85"
test_archive norito-held-scalar 3 f967745050be5b1c3e00590cbceea9338f9a029e94188ece2f1842c88a600d72
grep -q '^makoto-archive-replay/85 total 2804 replayed 2371 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 270 computed 121 encodings 78 recursive 66 functions 13 grounded 31 list_context 12 cuts 2 relational 22 recursive_core 2 affine 1 pointwise 2 sliced 12 focused 1 components 22 cases 11 exits 13 inverted_cases 4 frame_return 5 frames 6 rejected_cell 2 case_components 3 control 1 finite_range 1 word_cases 1 tree 1 contract_cases 3 omitted 433$' "$d/out"
cat "$d/out"
sed "/^2696 /s/\\[1\\]\\]}/[0]]}/" "$here/norito.held-scalar" > "$d/changed"
grep -q "^2696 .*\\[0\\]\\]}" "$d/changed"
pack_slots "$d/changed" > "$d/slots"
test_archive norito-held-scalar-weight 1

sort -n "$d/held-scalar-contexts" "$here/norito.held-output" > "$d/held-output-contexts"
pack_slots "$d/held-output-contexts" > "$d/slots"
test_archive v85-refuses-held-output-pack 1 8dba010a99e4e29a2369cb9cb059550f62cd61cb7ee60a146e2c540b074a8d18
mode="archive-replay-v86"
test_archive norito-held-output 3 8dba010a99e4e29a2369cb9cb059550f62cd61cb7ee60a146e2c540b074a8d18
grep -q '^makoto-archive-replay/86 total 2804 replayed 2372 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 271 computed 121 encodings 78 recursive 66 functions 13 grounded 31 list_context 12 cuts 2 relational 22 recursive_core 2 affine 1 pointwise 2 sliced 12 focused 1 components 22 cases 11 exits 13 inverted_cases 4 frame_return 5 frames 6 rejected_cell 2 case_components 3 control 1 finite_range 1 word_cases 1 tree 1 contract_cases 3 omitted 432$' "$d/out"
cat "$d/out"
sed "/^2800 /s/\\[1\\]\\]}/[0]]}/" "$here/norito.held-output" > "$d/changed"
grep -q "^2800 .*\\[0\\]\\]}" "$d/changed"
pack_slots "$d/changed" > "$d/slots"
test_archive norito-held-output-weight 1

sort -n "$d/held-output-contexts" "$here/norito.present-read" > "$d/present-read-contexts"
pack_slots "$d/present-read-contexts" > "$d/slots"
test_archive v86-refuses-present-read-pack 1 e0a55d2f3293502939ea789589a3182465e846143340b31aaddc70f23ef7c9ba
mode="archive-replay-v87"
test_archive norito-present-read 3 e0a55d2f3293502939ea789589a3182465e846143340b31aaddc70f23ef7c9ba
grep -q '^makoto-archive-replay/87 total 2804 replayed 2378 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 277 computed 121 encodings 78 recursive 66 functions 13 grounded 31 list_context 12 cuts 2 relational 22 recursive_core 2 affine 1 pointwise 2 sliced 12 focused 1 components 22 cases 11 exits 13 inverted_cases 4 frame_return 5 frames 6 rejected_cell 2 case_components 3 control 1 finite_range 1 word_cases 1 tree 1 contract_cases 3 omitted 426$' "$d/out"
cat "$d/out"
for n in 1873 1886 1899 2017 2021 2267; do
    awk -v n="$n" '{
        if ($1 == n) {
            if (sub(/"weights":.*/, "\"weights\":[[0]]}") != 1) exit 1
        }
        print
    }' "$here/norito.present-read" > "$d/changed"
    grep -q "^$n .*\\[\\[0\\]\\]}" "$d/changed"
    pack_slots "$d/changed" > "$d/slots"
    test_archive norito-present-read-weight 1
done

sort -n "$d/present-read-contexts" "$here/norito.absent-read" > "$d/absent-read-contexts"
pack_slots "$d/absent-read-contexts" > "$d/slots"
test_archive v87-refuses-absent-read-pack 1 567c86e80d84ce19c51fd31de28863d43cefb6e96eb245ac99a072157844615c
mode="archive-replay-v88"
test_archive norito-absent-read 3 567c86e80d84ce19c51fd31de28863d43cefb6e96eb245ac99a072157844615c
grep -q '^makoto-archive-replay/88 total 2804 replayed 2380 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 279 computed 121 encodings 78 recursive 66 functions 13 grounded 31 list_context 12 cuts 2 relational 22 recursive_core 2 affine 1 pointwise 2 sliced 12 focused 1 components 22 cases 11 exits 13 inverted_cases 4 frame_return 5 frames 6 rejected_cell 2 case_components 3 control 1 finite_range 1 word_cases 1 tree 1 contract_cases 3 omitted 424$' "$d/out"
cat "$d/out"
for n in 2019 2269; do
    awk -v n="$n" '{
        if ($1 == n) {
            if (sub(/"weights":.*/, "\"weights\":[[0]]}") != 1) exit 1
        }
        print
    }' "$here/norito.absent-read" > "$d/changed"
    grep -q "^$n .*\\[\\[0\\]\\]}" "$d/changed"
    pack_slots "$d/changed" > "$d/slots"
    test_archive norito-absent-read-weight 1
done

sort -n "$d/absent-read-contexts" "$here/norito.induced-update" > "$d/induced-update-contexts"
pack_slots "$d/induced-update-contexts" > "$d/slots"
test_archive v88-refuses-induced-update-pack 1 07d2f8a5c9d57be5d3661c8a647a99496f6fd22e4660dd70ab4feb2618a55bf4
mode="archive-replay-v89"
test_archive norito-induced-update 3 07d2f8a5c9d57be5d3661c8a647a99496f6fd22e4660dd70ab4feb2618a55bf4
grep -q '^makoto-archive-replay/89 total 2804 replayed 2386 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 279 computed 121 encodings 78 recursive 66 functions 13 grounded 31 list_context 12 cuts 2 relational 22 recursive_core 2 affine 1 pointwise 2 sliced 12 focused 1 components 22 cases 11 exits 13 inverted_cases 4 frame_return 5 frames 6 rejected_cell 2 case_components 3 control 1 finite_range 1 word_cases 1 tree 1 contract_cases 3 induction 6 omitted 418$' "$d/out"
cat "$d/out"
for n in 21 88 94 124 192 200; do
    awk -v n="$n" '{
        if ($1 == n) {
            if (sub(/"weights":.*/, "\"weights\":[[0]]}") != 1) exit 1
        }
        print
    }' "$here/norito.induced-update" > "$d/changed"
    grep -q "^$n .*\\[\\[0\\]\\]}" "$d/changed"
    pack_slots "$d/changed" > "$d/slots"
    test_archive norito-induced-update-weight 1
done

sort -n "$d/induced-update-contexts" "$here/norito.induced-copy" > "$d/induced-copy-contexts"
pack_slots "$d/induced-copy-contexts" > "$d/slots"
test_archive v89-refuses-induced-copy-pack 1 34639029fd77fe15ff7dab84bbf089ed1af75b45abcd5f477d75a8848295b1cd
mode="archive-replay-v90"
test_archive norito-induced-copy 3 34639029fd77fe15ff7dab84bbf089ed1af75b45abcd5f477d75a8848295b1cd
grep -q '^makoto-archive-replay/90 total 2804 replayed 2388 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 279 computed 121 encodings 78 recursive 66 functions 13 grounded 31 list_context 12 cuts 2 relational 22 recursive_core 2 affine 1 pointwise 2 sliced 12 focused 1 components 22 cases 11 exits 13 inverted_cases 4 frame_return 5 frames 6 rejected_cell 2 case_components 3 control 1 finite_range 1 word_cases 1 tree 1 contract_cases 3 induction 8 omitted 416$' "$d/out"
cat "$d/out"
for n in 55 158; do
    awk -v n="$n" '{
        if ($1 == n) {
            if (sub(/"weights":.*/, "\"weights\":[[0]]}") != 1) exit 1
        }
        print
    }' "$here/norito.induced-copy" > "$d/changed"
    grep -q "^$n .*\\[\\[0\\]\\]}" "$d/changed"
    pack_slots "$d/changed" > "$d/slots"
    test_archive norito-induced-copy-weight 1
done

sort -n "$d/induced-copy-contexts" "$here/norito.wrote-byte" > "$d/wrote-byte-contexts"
pack_slots "$d/wrote-byte-contexts" > "$d/slots"
test_archive v90-refuses-wrote-byte-pack 1 6b363b370d194656c0fd5a31e5e47c7ecf40bcf835da578da05368d3e30052a5
mode="archive-replay-v91"
test_archive norito-wrote-byte 3 6b363b370d194656c0fd5a31e5e47c7ecf40bcf835da578da05368d3e30052a5
grep -q '^makoto-archive-replay/91 total 2804 replayed 2395 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 286 computed 121 encodings 78 recursive 66 functions 13 grounded 31 list_context 12 cuts 2 relational 22 recursive_core 2 affine 1 pointwise 2 sliced 12 focused 1 components 22 cases 11 exits 13 inverted_cases 4 frame_return 5 frames 6 rejected_cell 2 case_components 3 control 1 finite_range 1 word_cases 1 tree 1 contract_cases 3 induction 8 omitted 409$' "$d/out"
cat "$d/out"
for n in 1863 1881 1894 1913 2009 2014 2261; do
    awk -v n="$n" '{
        if ($1 == n) {
            if (sub(/"weights":.*/, "\"weights\":[[0]]}") != 1) exit 1
        }
        print
    }' "$here/norito.wrote-byte" > "$d/changed"
    grep -q "^$n .*\\[\\[0\\]\\]}" "$d/changed"
    pack_slots "$d/changed" > "$d/slots"
    test_archive norito-wrote-byte-weight 1
done

sort -n "$d/wrote-byte-contexts" "$here/norito.wrote-word" > "$d/wrote-word-contexts"
pack_slots "$d/wrote-word-contexts" > "$d/slots"
test_archive v91-refuses-wrote-word-pack 1 d9281e01174a3f852fe0d170c984b771e952248532824d0ad26d74791cde31af
mode="archive-replay-v92"
test_archive norito-wrote-word 3 d9281e01174a3f852fe0d170c984b771e952248532824d0ad26d74791cde31af
grep -q '^makoto-archive-replay/92 total 2804 replayed 2398 direct 250 bounds 368 congruence 78 integer 34 projected 611 normalized 324 contextual 289 computed 121 encodings 78 recursive 66 functions 13 grounded 31 list_context 12 cuts 2 relational 22 recursive_core 2 affine 1 pointwise 2 sliced 12 focused 1 components 22 cases 11 exits 13 inverted_cases 4 frame_return 5 frames 6 rejected_cell 2 case_components 3 control 1 finite_range 1 word_cases 1 tree 1 contract_cases 3 induction 8 omitted 406$' "$d/out"
cat "$d/out"
for n in 1815 1833 1855; do
    awk -v n="$n" '{
        if ($1 == n) {
            if (sub(/"weights":.*/, "\"weights\":[[0]]}") != 1) exit 1
        }
        print
    }' "$here/norito.wrote-word" > "$d/changed"
    grep -q "^$n .*\\[\\[0\\]\\]}" "$d/changed"
    pack_slots "$d/changed" > "$d/slots"
    test_archive norito-wrote-word-weight 1
done
