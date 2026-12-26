#!/bin/sh
# Independently specify small examples and their exact claims. Every mutation
# rebuilds the source tree and outer digests so it reaches the inner checks.
set -eu
program=${1:?path to makoto-derive}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-derive.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
export LC_ALL=C
pkg=$tmp/pkg
mkdir -p "$pkg/src" "$tmp/objects"
printf 'mod z;\nfn main() {}\n' > "$pkg/src/main.mkt"
# Keep this test of partial declaration checking independent of the body.
# Wrapping left shift is outside the statement generator's supported expressions.
printf 'pub fn tiny(s: &[u8], p: usize) -> bool { let scratch: u8 = 21u8 <<%% 1; return p < s.len() && s[p] == scratch; }\n' > "$pkg/src/z.mkt"
printf '[package]\nname = "fixture"\n' > "$pkg/Kamotsu.toml"
printf 'ABC' > "$tmp/artifact"
hash() {
    { printf 'makoto.%s.v1\000' "$1"; cat; } > "$tmp/input"
    if command -v sha256sum >/dev/null 2>&1; then
        sum=$(sha256sum < "$tmp/input")
    else
        sum=$(shasum -a 256 < "$tmp/input")
    fi
    printf '%s' "${sum%% *}"
}
artifact=$(hash artifact < "$tmp/artifact")
defs=sha256:6ad32853a39239ba8faed87316232c3af2752e61b3981298d8bea8812167148f
prelude=sha256:e34334bf6cb7d4c13ab776306208f1026b99f853817a715413b9595721a603cf
build=sha256:aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
goal() {
    printf '{"definitions":"%s","prelude":"%s","rules":2,"statement":"%s"}' "$defs" "$prelude" "$1" | hash goal
}
record() {
    printf '{"digest":"sha256:%s","path":"%s","role":"%s"}' "$(hash source < "$pkg/$1")" "$1" "$2"
}
profile='"profile":"makoto-linear/4","translation":"contextual"'
weights='[[1]]'
item() {
    printf '{"base":"sha256:%s","goal":"sha256:%s","id":"%s",%s,"weights":%s}' "$base" "$2" "$1" "${4:-$profile}" "${5:-$weights}" > "$tmp/obj"
    key=$(hash evidence < "$tmp/obj")
    cp "$tmp/obj" "$tmp/objects/$key"
    printf '{"axioms":[],"class":"%s","depends_on":[],"evidence":"sha256:%s","goal":"sha256:%s","id":"%s","span":"src/z.spec.mkt:1:1","status":"proved"}' "$3" "$key" "$2" "$1"
}
signature='pub fn tiny(s: &[u8], p: usize) -> bool ensures result == (p < s.len() && s[p] == 42);'
header='∀ (x0_s : List Int) (x0_p : Int) (r0 : Bool),\n  (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_s)) ∧ (((Makoto.Seq.len x0_s) ≤ (18446744073709551615 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_s)) → (((0 : Int) ≤ (Makoto.Seq.get x0_s w0)) ∧ ((Makoto.Seq.get x0_s w0) ≤ (255 : Int))))))) →\n  (h2 : ((0 : Int) ≤ x0_p) ∧ (x0_p ≤ (18446744073709551615 : Int))) →\n  (h3 : x0_p '
tail=' (Makoto.Seq.len x0_s)) →\n  ((0 : Int) ≤ x0_p) ∧ (x0_p < (Makoto.Seq.len x0_s))'
yes="$header<$tail"
strict=0
declared=1
second=
second_class=postcondition
third=
domain_profile=
domain_weights=
second_id=z::tiny#s1.postcondition.1
fixture() {
    label=$1
    want=$2
    printf '%s\n' "$signature" > "$pkg/src/z.spec.mkt"
    files="[$(record Kamotsu.toml manifest),$(record src/main.mkt module),$(record src/z.mkt module),$(record src/z.spec.mkt spec)]"
    tree=$(printf '%s' "$files" | hash source-tree)
    a=${4:-'z::tiny#d.spec_wf.1'}
    x=$(goal "$3")
    total=1
    suffix=
    if [ -n "$second" ]; then
        b=$second_id
        y=$(goal "$second")
        suffix=$(printf ',["%s","sha256:%s"]' "$b" "$y")
        total=2
        if [ -n "$third" ]; then
            z=$(goal "$third")
            suffix=$suffix$(printf ',["z::@example1#d.example.2","sha256:%s"]' "$z")
            total=3
        fi
    fi
    base=$(printf '{"definitions":"%s","goals":[["%s","sha256:%s"]%s],"kernel":"%s","prelude":"%s","support":[]}' "$defs" "$a" "$x" "$suffix" "$build" "$prelude" | hash base)
    {
        printf '{"artifact":{"digest":"sha256:%s","name":"fixture","size":3},"assumptions":[],"base":"sha256:%s","definitions":"%s","obligations":[' "$artifact" "$base" "$defs"
        item "$a" "$x" "${5:-spec_wf}"
        if [ -n "$second" ]; then
            printf ','
            if [ -n "$third" ]; then
                item "$b" "$y" example "$domain_profile" "$domain_weights"
                printf ','
                item 'z::@example1#d.example.2' "$z" example
            else
                item "$b" "$y" "$second_class"
            fi
        fi
        printf '],"ofuda":1,"package_policy":{"verdict":"pass"},"sources":{"files":%s,"tree":"sha256:%s"},' "$files" "$tree"
        printf '"summary":{"assumed":0,"open":0,"proved":%s,"total":%s},"toolchain":{"build":"%s","kernel":{"build":"%s","name":"makoto-linear","version":"4"},"makoto":"0.2.0","portfolio":"linear-elimination/4","prelude":"%s","saniwa_profile":"makoto-linear/4","ukehi_rules":2}}' "$total" "$total" "$build" "$build" "$prelude"
    } > "$tmp/ofuda"
    pin=$(hash ofuda < "$tmp/ofuda")
    rc=0
    set -- "$tmp/ofuda" "$pin" "$tmp/artifact" "$tmp/objects" "$pkg"
    if [ "$strict" = 1 ]; then set -- strict "$@"; fi
    if [ "$strict" = 2 ]; then set -- replay "$@"; fi
    "$program" "$@" > "$tmp/out" 2>"$tmp/diag" || rc=$?
    if [ "$rc" != "$want" ]; then
        echo "Unexpected source check result for $label" >&2
        cat "$tmp/diag" >&2
        exit 1
    fi
    if [ "$want" = 0 ] && [ "$strict" = 2 ]; then
        if [ "$profile" = "$direct" ]; then
            grep -q "^$total direct witnesses replayed against graphs regenerated from source. 0 congruence witnesses replayed. 0 bounds witnesses replayed. 0 integer relations witnesses replayed. 0 closed contextual witnesses replayed. 0 sliced witnesses replayed. 0 focused countdown witnesses replayed. 0 other envelopes decoded only." "$tmp/out"
        elif [ "$profile" = "$integer" ]; then
            grep -q "^0 direct witnesses replayed against graphs regenerated from source. 0 congruence witnesses replayed. 0 bounds witnesses replayed. $total integer relations witnesses replayed. 0 closed contextual witnesses replayed. 0 sliced witnesses replayed. 0 focused countdown witnesses replayed. 0 other envelopes decoded only." "$tmp/out"
        elif [ "$profile" = "$normal" ]; then
            grep -q "^0 direct witnesses replayed against graphs regenerated from source. 0 congruence witnesses replayed. 0 bounds witnesses replayed. 0 integer relations witnesses replayed. 2 closed contextual witnesses replayed. 0 sliced witnesses replayed. 0 focused countdown witnesses replayed. 1 other envelopes decoded only." "$tmp/out"
        elif [ "$profile" = "$sliced" ]; then
            grep -q "^0 direct witnesses replayed against graphs regenerated from source. 0 congruence witnesses replayed. 0 bounds witnesses replayed. 0 integer relations witnesses replayed. 0 closed contextual witnesses replayed. $total sliced witnesses replayed. 0 focused countdown witnesses replayed. 0 other envelopes decoded only." "$tmp/out"
        elif [ "$profile" = "$focused" ]; then
            grep -q "^0 direct witnesses replayed against graphs regenerated from source. 0 congruence witnesses replayed. 0 bounds witnesses replayed. 0 integer relations witnesses replayed. 0 closed contextual witnesses replayed. 0 sliced witnesses replayed. 1 focused countdown witnesses replayed. 1 other envelopes decoded only." "$tmp/out"
        elif [ "$profile" = "$bounds" ]; then
            grep -q "^0 direct witnesses replayed against graphs regenerated from source. 0 congruence witnesses replayed. $total bounds witnesses replayed. 0 integer relations witnesses replayed. 0 closed contextual witnesses replayed. 0 sliced witnesses replayed. 0 focused countdown witnesses replayed. 0 other envelopes decoded only." "$tmp/out"
        else
            grep -q "^0 direct witnesses replayed against graphs regenerated from source. $total congruence witnesses replayed. 0 bounds witnesses replayed. 0 integer relations witnesses replayed. 0 closed contextual witnesses replayed. 0 sliced witnesses replayed. 0 focused countdown witnesses replayed. 0 other envelopes decoded only." "$tmp/out"
        fi
        grep -q "^$total pinned statements regenerated from source" "$tmp/out"
    elif [ "$want" = 0 ] && [ "$strict" = 1 ]; then
        grep -q "^$total pinned statements regenerated from source" "$tmp/out"
    elif [ "$want" = 0 ]; then
        grep -q "^$declared declaration well-formedness statements and $((total - declared)) supported body statements" "$tmp/out"
    else
        [ ! -s "$tmp/out" ]
    fi
}
fixture guarded 0 "$yes"
fixture wrong-id 1 "$yes" 'z::tiny#d.spec_wf.2'
fixture wrong-class 1 "$yes" 'z::tiny#d.spec_wf.1' bounds
fixture other-formula 1 'True'
signature='pub fn tiny(s: &[u8], p: usize) -> bool ensures result == (p <= s.len() && s[p] == 42);'
fixture altered-source 1 "$yes"
fixture rebound-unsafe-index 1 "$header≤$tail"
signature='pub fn tiny(s: &[u8], p: usize) -> bool ensures result == (p < s.len() && s[p] == s[p]);'
fixture missing-second-index 1 "$yes"

# Match a scalar return, then authenticate a changed body independently
# of the expected claim. Even with matching hashes the false claim fails.
declared=0
signature='pub fn tiny(x: u8) -> u8 ensures result == x;'
printf 'pub fn tiny(x: u8) -> u8 { return x; }\n' > "$pkg/src/z.mkt"
domain='(h1 : ((0 : Int) ≤ x0_x) ∧ (x0_x ≤ (255 : Int))) →\n  '
prefix="∀ (x0_x : Int),\\n  $domain"
post='z::tiny#s0.postcondition.1'
fixture body 0 "$prefix"'x0_x = x0_x' "$post" postcondition
fixture wrong-body-class 1 "$prefix"'x0_x = x0_x' "$post" bounds
fixture wrong-body-id 1 "$prefix"'x0_x = x0_x' z::tiny#s1.postcondition.1 postcondition
printf 'pub fn tiny(x: u8) -> u8 { return 1; }\n' > "$pkg/src/z.mkt"
fixture stale-body 1 "$prefix"'x0_x = x0_x' "$post" postcondition
fixture false-return 1 "$prefix"'(1 : Int) = x0_x' "$post" postcondition

# Bind both the checked addition and return site. An extra claim for a
# supported function invalidates the entire check.
overflow='z::tiny#s0.overflow.1'
sum='(x0_x + (0 : Int))'
safe="$prefix((0 : Int) ≤ $sum) ∧ ($sum ≤ (255 : Int))"
printf 'pub fn tiny(x: u8) -> u8 { return x + 0; }\n' > "$pkg/src/z.mkt"
fixture missing-return 1 "$safe" "$overflow" overflow
temps="∀ (x0_x : Int) (t0_0 : Int),\\n  $domain"
last='\n  (h3 : ((0 : Int) ≤ t0_0) ∧ (t0_0 ≤ (255 : Int))) →\n  t0_0 = x0_x'
second="$temps(h2 : t0_0 = $sum) →$last"
fixture checked-add 0 "$safe" "$overflow" overflow
printf 'pub fn tiny(x: u8) -> u8 { return x; }\n' > "$pkg/src/z.mkt"
fixture extra-return 1 "$prefix"'x0_x = x0_x' "$post" postcondition
printf 'pub fn tiny(x: u8) -> u8 { return x + 1; }\n' > "$pkg/src/z.mkt"
sum='(x0_x + (1 : Int))'
second="$temps(h2 : t0_0 = $sum) →$last"
fixture rebound-overflow 1 "$prefix((0 : Int) ≤ $sum) ∧ ($sum ≤ (255 : Int))" "$overflow" overflow
# Check complementary paths of a conditional. Accepting just the first
# reachable return would leave the second obligation unaccounted for.
printf 'pub fn tiny(x: u8) -> u8 { if x == 0 { return 0; } else { return x; } }\n' > "$pkg/src/z.mkt"
guard="∀ (x0_x : Int) (t0_0 : Bool),\\n  $domain"'(h2 : t0_0 = (decide (x0_x = (0 : Int)))) →\n  (h3 : t0_0 = '
path="$guard"'true) →\n  (0 : Int) = x0_x'
second_id=z::tiny#s3.postcondition.1
second="$guard"'false) →\n  x0_x = x0_x'
fixture guarded-returns 0 "$path" z::tiny#s2.postcondition.1 postcondition
second="$guard"'true) →\n  x0_x = x0_x'
fixture incorrect-path 1 "$path" z::tiny#s2.postcondition.1 postcondition
# Strict mode demands the complete ordered obligation list. It must
# reject a valid extra claim even when that claim has an unrelated id.
strict=1
second=
printf 'pub fn tiny(x: u8) -> u8 { return x; }\n' > "$pkg/src/z.mkt"
fixture strict-body 0 "$prefix"'x0_x = x0_x' "$post" postcondition
# Recompute the object digest and Ofuda pin on every attempt. The
# malformed controls check the wire reader before arithmetic replay.
strict=2
fixture missing-direct 1 "$prefix"'x0_x = x0_x' "$post" postcondition
integer='"profile":"makoto-linear/4","translation":"integer_relations"'
sliced='"profile":"makoto-linear/4","translation":"sliced"'
focused='"profile":"makoto-linear/4","translation":"focused"'
normal=$profile
direct='"profile":"makoto-linear/4","translation":"direct"'
profile=$direct
fixture direct-identity 0 "$prefix"'x0_x = x0_x' "$post" postcondition
weights='[[0]]'
fixture zero-weight 1 "$prefix"'x0_x = x0_x' "$post" postcondition
strict=1
fixture zero-weight-claims-only 0 "$prefix"'x0_x = x0_x' "$post" postcondition
strict=2
weights='[[01]]'
fixture decimal-padding 1 "$prefix"'x0_x = x0_x' "$post" postcondition
weights='[[1,0]]'
fixture wrong-dimension 1 "$prefix"'x0_x = x0_x' "$post" postcondition
weights='[[1],[1]]'
fixture surplus-branch 1 "$prefix"'x0_x = x0_x' "$post" postcondition
weights='[[1]]'
profile='"prepared":true,'"$direct"
fixture unsupported-preparation 1 "$prefix"'x0_x = x0_x' "$post" postcondition
profile='"prepared":false,'"$direct"
fixture spurious-preparation 1 "$prefix"'x0_x = x0_x' "$post" postcondition
profile=$direct
# Two nonzero coefficients must exactly cancel the variable. The
# statement checker still accepts the claim with uncancelled weights.
signature='pub fn tiny(x: u8) -> u8 ensures result < (255 + 1);'
limit="$prefix"'x0_x < ((255 : Int) + (1 : Int))'
weights='[[1,1]]'
fixture nonzero-balanced 0 "$limit" "$post" postcondition
weights='[[1,2]]'
fixture nonzero-unbalanced 1 "$limit" "$post" postcondition
strict=1
fixture unbalanced-claims-only 0 "$limit" "$post" postcondition
# Congruence alone cannot use the folded sum or interval bounds. Even
# a correctly shaped singleton witness for this true claim must fail.
strict=2
congruence='"profile":"makoto-linear/4","translation":"congruence"'
profile=$congruence
weights='[[1]]'
fixture congruence-needs-arithmetic 1 "$limit" "$post" postcondition
bounds='"profile":"makoto-linear/4","translation":"bounds"'
profile=$bounds
fixture range-arithmetic 0 "$limit" "$post" postcondition
weights='[[1,1]]'
fixture bounds-extra-row 1 "$limit" "$post" postcondition
weights='[[1]]'
profile='"prepared":true,'"$bounds"
fixture unsupported-bounds-preparation 1 "$limit" "$post" postcondition
# Correlated operands make this a true claim, but their individual
# intervals overlap. Cancellation would use a different proof rule.
signature='pub fn tiny(x: u8) -> u8 ensures result < (x + 1);'
relative="$prefix"'x0_x < (x0_x + (1 : Int))'
profile=$bounds
fixture no-cancellation-in-intervals 1 "$relative" "$post" postcondition
strict=1
fixture relative-claims-only 0 "$relative" "$post" postcondition
# Ordered congruence retains the one-step shift between these terms.
strict=2
profile=$integer
fixture ordered-success 0 "$relative" "$post" postcondition
weights='[[0]]'
fixture ordered-zero 1 "$relative" "$post" postcondition
weights='[[1],[1]]'
fixture ordered-extra-branch 1 "$relative" "$post" postcondition
weights='[[1]]'
profile='"prepared":true,'"$integer"
fixture ordered-prepared 1 "$relative" "$post" postcondition
# With x alone no premise can be removed. A fresh, unrelated domain
# for y permits slicing. Keep x's domain and the original conclusion
# and replay the ordered proof, including its actual serialized row.
profile=$sliced
weights='[[1]]'
fixture sliced-unchanged 1 "$relative" "$post" postcondition
signature='pub fn tiny(x: u8, y: u8) -> u8 ensures result < (x + 1);'
printf 'pub fn tiny(x: u8, y: u8) -> u8 { return x; }\n' > "$pkg/src/z.mkt"
pair="∀ (x0_x : Int) (x0_y : Int),\\n  $domain"'(h2 : ((0 : Int) ≤ x0_y) ∧ (x0_y ≤ (255 : Int))) →\n  '
smaller="$pair"'x0_x < (x0_x + (1 : Int))'
fixture sliced-ordered 0 "$smaller" "$post" postcondition
weights='[[0]]'
fixture sliced-zero 1 "$smaller" "$post" postcondition
strict=1
fixture sliced-claims-only 0 "$smaller" "$post" postcondition
strict=2
weights='[[1,0]]'
fixture sliced-extra-row 1 "$smaller" "$post" postcondition
weights='[[1],[1]]'
fixture sliced-extra-branch 1 "$smaller" "$post" postcondition
weights='[[1]]'
profile='"prepared":true,'"$sliced"
fixture sliced-prepared 1 "$smaller" "$post" postcondition
profile=$sliced
printf 'pub fn tiny(x: u8, y: u8) -> u8 { return y; }\n' > "$pkg/src/z.mkt"
fixture sliced-swapped-return 1 "$smaller" "$post" postcondition
fixture sliced-rebound-false 1 "$pair"'x0_y < (x0_x + (1 : Int))' "$post" postcondition
printf 'pub fn tiny(x: u8) -> u8 { return x; }\n' > "$pkg/src/z.mkt"
echo 'Sliced ordered congruence replay controls passed.'
profile=$congruence
signature='pub fn tiny(x: u8) -> u8 ensures result == x;'
weights='[[1]]'
strict=2
fixture congruence-identity 0 "$prefix"'x0_x = x0_x' "$post" postcondition
weights='[[0]]'
fixture congruence-zero 1 "$prefix"'x0_x = x0_x' "$post" postcondition
weights='[[1,1]]'
fixture congruence-extra-row 1 "$prefix"'x0_x = x0_x' "$post" postcondition
weights='[[1],[1]]'
fixture congruence-extra-branch 1 "$prefix"'x0_x = x0_x' "$post" postcondition
weights='[[1]]'
profile='"prepared":true,'"$congruence"
fixture congruence-prepared 1 "$prefix"'x0_x = x0_x' "$post" postcondition
profile=$direct
printf 'pub fn tiny(x: u8) -> u8 { return 1; }\n' > "$pkg/src/z.mkt"
fixture direct-false 1 "$prefix"'(1 : Int) = x0_x' "$post" postcondition
profile=$congruence
fixture congruence-false 1 "$prefix"'(1 : Int) = x0_x' "$post" postcondition
profile=$bounds
fixture bounds-false 1 "$prefix"'(1 : Int) = x0_x' "$post" postcondition
profile=$integer
fixture ordered-false 1 "$prefix"'(1 : Int) = x0_x' "$post" postcondition
printf 'pub fn tiny(x: u8) -> u8 { return x; }\n' > "$pkg/src/z.mkt"
strict=1
profile=$normal
echo 'Direct, congruence, bounds and integer relations replay controls passed.'
second_id=z::other#s0.postcondition.1
second=True
fixture strict-unrelated 1 "$prefix"'x0_x = x0_x' "$post" postcondition
second=
printf 'pub fn tiny(x: u8) -> u8 { return 1; }\n' > "$pkg/src/z.mkt"
fixture strict-false 1 "$prefix"'(1 : Int) = x0_x' "$post" postcondition
printf 'pub fn tiny(x: u8) -> u8 { return x; }\n' > "$pkg/src/z.mkt"
signature='pub fn tiny(x: u8) -> u8 ensures result == x;
example tiny(0) admits 0;'
fixture omitted-example 1 "$prefix"'x0_x = x0_x' "$post" postcondition
# os_close may produce an error or zero. Rebind the entire fixture to
# a changed errno range, an altered source, then an exact but false claim.
signature='pub fn tiny(h: i64) -> bool uses fs ensures result;'
os_id=z::tiny#s3.postcondition.1
os_head='∀ (x0_h : Int) (cr0 : Int) (t0_0 : Int) (x0_status : Int) (t1_0 : Bool),\n  (h1 : ((-9223372036854775808 : Int) ≤ x0_h) ∧ (x0_h ≤ (9223372036854775807 : Int))) →\n  (h2 : ((-9223372036854775808 : Int) ≤ cr0) ∧ (cr0 ≤ (9223372036854775807 : Int))) →\n  (h3 : (((-'
os_tail=' : Int) ≤ cr0) ∧ (cr0 ≤ (-1 : Int))) ∨ (cr0 = (0 : Int))) →\n  (h4 : t0_0 = cr0) →\n  (h5 : x0_status = t0_0) →\n  (h6 : ((-9223372036854775808 : Int) ≤ x0_status) ∧ (x0_status ≤ (9223372036854775807 : Int))) →\n  (h7 : t1_0 = (decide (x0_status '
os_goal=' (0 : Int)))) →\n  t1_0 = true'
printf 'pub fn tiny(h: i64) -> bool { let status: i64 = os_close(h); return status <= 0; }\n' > "$pkg/src/z.mkt"
fixture close-result 0 "${os_head}4095$os_tail≤$os_goal" "$os_id" postcondition
fixture close-wrong-domain 1 "${os_head}4094$os_tail≤$os_goal" "$os_id" postcondition
printf 'pub fn tiny(h: i64) -> bool { let status: i64 = os_close(h); return status == 0; }\n' > "$pkg/src/z.mkt"
fixture close-stronger-claim 1 "${os_head}4095$os_tail≤$os_goal" "$os_id" postcondition
fixture close-rebound-false 1 "${os_head}4095$os_tail=$os_goal" "$os_id" postcondition
# Synchronizing may fail. A successful write may be short.
printf 'pub fn tiny(h: i64) -> bool { let status: i64 = os_sync(h); return status <= 0; }\n' > "$pkg/src/z.mkt"
fixture sync-result 0 "${os_head}4095$os_tail≤$os_goal" "$os_id" postcondition
printf 'pub fn tiny(h: i64) -> bool { let status: i64 = os_sync(h); return status == 0; }\n' > "$pkg/src/z.mkt"
fixture sync-rebound-false 1 "${os_head}4095$os_tail=$os_goal" "$os_id" postcondition
signature='pub fn tiny(h: i64, data: &[u8]) -> bool uses fs ensures result;'
write_head='∀ (x0_h : Int) (x0_data : List Int) (cr0 : Int) (t0_0 : Int) (x0_status : Int) (t1_0 : Bool),\n  (h1 : ((-9223372036854775808 : Int) ≤ x0_h) ∧ (x0_h ≤ (9223372036854775807 : Int))) →\n  (h2 : ((0 : Int) ≤ (Makoto.Seq.len x0_data)) ∧ (((Makoto.Seq.len x0_data) ≤ (18446744073709551615 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))))) →\n  (h3 : ((-9223372036854775808 : Int) ≤ cr0) ∧ (cr0 ≤ (9223372036854775807 : Int))) →\n  (h4 : (((-4095 : Int) ≤ cr0) ∧ (cr0 ≤ (-1 : Int))) ∨ (((0 : Int) ≤ cr0) ∧ (cr0 ≤ (3 : Int))))'
write_tail=' →\n  (h5 : t0_0 = cr0) →\n  (h6 : x0_status = t0_0) →\n  (h7 : ((-9223372036854775808 : Int) ≤ x0_status) ∧ (x0_status ≤ (9223372036854775807 : Int))) →\n  (h8 : t1_0 = (decide (x0_status '
write_end=' (3 : Int)))) →\n  t1_0 = true'
printf 'pub fn tiny(h: i64, data: &[u8]) -> bool { let status: i64 = os_write(h, &data, 0, 3); return status <= 3; }\n' > "$pkg/src/z.mkt"
fixture write-bound 0 "$write_head$write_tail≤$write_end" "$os_id" postcondition
printf 'pub fn tiny(h: i64, data: &[u8]) -> bool { let status: i64 = os_write(h, &data, 0, 4); return status <= 3; }\n' > "$pkg/src/z.mkt"
fixture write-changed-count 1 "$write_head$write_tail≤$write_end" "$os_id" postcondition
printf 'pub fn tiny(h: i64, data: &[u8]) -> bool { let status: i64 = os_write(h, &data, 0, 3); return status == 3; }\n' > "$pkg/src/z.mkt"
fixture write-rebound-false 1 "$write_head$write_tail=$write_end" "$os_id" postcondition

echo 'Declaration and body generation controls passed.'


# The arithmetic and termination obligations are distinct. Only the
# second has the supported focused shape. Its four matrix columns are
# the constant, input, Boolean guard and decremented argument.
countdown_fixture() {
    printf 'pub fn tiny(x: usize) -> usize { if x == 0 { return 0; } return tiny(x - %s); }\n' "$1" > "$pkg/src/z.mkt"
    signature='pub fn tiny(x: usize) -> usize decreases x;'
    dom='(h1 : ((0 : Int) ≤ x0_x) ∧ (x0_x ≤ (18446744073709551615 : Int))) →\n  (h2 : t0_0 = (decide (x0_x = (0 : Int)))) →\n  (h3 : t0_0 = false) →\n  '
    dec="(x0_x - ($2 : Int))"
    count_first='∀ (x0_x : Int) (t0_0 : Bool),\n  '"$dom((0 : Int) ≤ $dec) ∧ ($dec ≤ (18446744073709551615 : Int))"
    second='∀ (x0_x : Int) (t0_0 : Bool) (t1_0 : Int),\n  '"$dom(h4 : t1_0 = $dec) →"'\n  (h5 : ((0 : Int) ≤ t1_0) ∧ (t1_0 ≤ (18446744073709551615 : Int))) →\n  ((0 : Int) ≤ x0_x) ∧ (t1_0 < x0_x)'
    second_id='z::tiny#s4.termination.1'
    second_class=termination
    fixture "$3" "$4" "$count_first" 'z::tiny#s3.overflow.1' overflow
}
strict=2
profile=$focused
weights='[[1]]'
countdown_fixture 1 1 countdown 0
weights='[[0]]'
countdown_fixture 1 1 countdown-zero 1
strict=1
countdown_fixture 1 1 countdown-claims-only 0
strict=2
weights='[[1,0]]'
countdown_fixture 1 1 countdown-extra-row 1
weights='[[1],[1]]'
countdown_fixture 1 1 countdown-extra-branch 1
weights='[[1]]'
profile='"prepared":true,'"$focused"
countdown_fixture 1 1 countdown-prepared 1
profile=$focused
countdown_fixture 0 1 countdown-wrong-source 1
countdown_fixture 0 0 countdown-rebound-false 1
second_class=postcondition
second=
echo 'Focused scalar countdown replay controls passed.'

# The offline check binds the actual framed source and every regenerated
# statement. Even an independently computed pair of matching hashes must
# leave a false postcondition open.
plain_digest() {
    if command -v sha256sum >/dev/null 2>&1; then
        sum=$(sha256sum < "$1")
    else
        sum=$(shasum -a 256 < "$1")
    fi
    printf '%s' "${sum%% *}"
}
frame() {
    {
        printf 'mod z;\nfn main() {}\n\n#file z\n'
        printf 'pub fn tiny(x: u8) -> u8 { return %s; }\n' "$1"
        printf '\n#spec z\npub fn tiny(x: u8) -> u8 ensures result == x;\n'
    } > "$tmp/frame"
    {
        printf 'import Makoto.Prelude\nimport Makoto.Proof.Termination\n\nnamespace MakotoPkg\nnoncomputable section\n\nend\nend MakotoPkg\n\000'
        printf '%s\000%b\000' "$post" "$prefix$2 = x0_x"
    } > "$tmp/stream"
    printf 'makoto-qualified-statements/1\ninput %s\nstatements %s\ncount 1\n' \
        "$(plain_digest "$tmp/frame")" "$(plain_digest "$tmp/stream")" > "$tmp/qualification"
}
refuse_frame() {
    code=0
    "$program" qualified "$tmp/frame" "$tmp/qualification" > "$tmp/out" 2> "$tmp/error" || code=$?
    if [ "$code" != 1 ] || [ -s "$tmp/out" ]; then echo "Expected rejection for $1" >&2; exit 1; fi
}
frame x x0_x
"$program" qualified "$tmp/frame" "$tmp/qualification"
printf '\n' >> "$tmp/frame"
refuse_frame changed-input
frame x x0_x
printf '\n' >> "$tmp/qualification"
refuse_frame trailing-field
frame x '(1 : Int)'
refuse_frame wrong-statements
frame 1 '(1 : Int)'
refuse_frame rebound-false
echo 'Pinned input, statement digest and rebound false claim controls passed.'
# The incoming and outgoing array are separate binders. Authenticate both
# index obligations and the exact before/after example including its shape.
array_bound() {
    printf '((Makoto.Seq.len %s) = (1 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (1 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get %s w0)) ∧ ((Makoto.Seq.get %s w0) ≤ (18446744073709551615 : Int)))))' "$1" "$1" "$1"
}

# Rehash every object, the Ofuda and the full source tree on every run.
# The body is open in x and gets no contextual replay credit. The two
# closed examples have an evaluated domain and a literal result. Their
# counterexample matrix is then [-1], needing one positive coefficient.
printf 'pub fn tiny(x: &[u8]) -> bool { return true; }\n' > "$pkg/src/z.mkt"
signature='pub fn tiny(x: &[u8]) -> bool ensures result;
example tiny([1]) admits true;'
slice_domain() {
    printf '((0 : Int) ≤ (Makoto.Seq.len %s)) ∧ (((Makoto.Seq.len %s) ≤ (18446744073709551615 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len %s)) → (((0 : Int) ≤ (Makoto.Seq.get %s w0)) ∧ ((Makoto.Seq.get %s w0) ≤ (255 : Int))))))' "$1" "$1" "$1" "$1" "$1"
}
open='∀ (x0_x : List Int),\n  (h1 : '"$(slice_domain x0_x)"') →\n  true = true'
second_id='z::@example1#d.example.1'
second=$(slice_domain '([(1 : Int)] : List Int)')
third='true = true'
strict=2
profile=$normal
weights='[[1]]'
fixture contextual-example 0 "$open" "$post" postcondition
weights='[[0]]'
fixture contextual-zero 1 "$open" "$post" postcondition
strict=1
fixture contextual-claims-only 0 "$open" "$post" postcondition
strict=2
weights='[[01]]'
fixture contextual-padding 1 "$open" "$post" postcondition
weights='[[1,0]]'
fixture contextual-extra-row 1 "$open" "$post" postcondition
weights='[[1],[1]]'
fixture contextual-extra-branch 1 "$open" "$post" postcondition
weights='[[1]]'
signature='pub fn tiny(x: &[u8]) -> bool ensures result;
example tiny([1]) admits false;'
fixture contextual-swapped-literal 1 "$open" "$post" postcondition
third='false = true'
fixture contextual-rebound-false 1 "$open" "$post" postcondition
echo 'Closed contextual replay controls passed.'

# The prepared closed-constructor profile observes both literal vector
# projections. The ordinary body and return example keep their original
# profiles. Count both closed examples and never the open body.
vector_domain() {
    printf '((Makoto.Seq.len %s) ≤ (Makoto.V2.cap %s)) ∧ (((Makoto.V2.cap %s) ≤ (18446744073709551615 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len %s)) → (((0 : Int) ≤ (Makoto.Seq.get %s w0)) ∧ ((Makoto.Seq.get %s w0) ≤ (255 : Int))))))' "$2" "$1" "$1" "$2" "$2" "$2"
}
printf 'pub fn tiny(out: &mut Vec<u8>) -> bool { return true; }\n' > "$pkg/src/z.mkt"
signature='pub fn tiny(out: &mut Vec<u8>) -> bool ensures result;
example tiny([1] => [1]) admits true;'
open='∀ (x0_out : Makoto.V2.Vec Int),\n  (h1 : '"$(vector_domain x0_out x0_out.elems)"') →\n  true = true'
value='({ elems := ([(1 : Int)] : List Int), cap := (1 : Int) } : Makoto.V2.Vec Int)'
shape=$(vector_domain "$value" "($value.elems)")
second="($shape) ∧ ($shape)"
third='true = true'
constructor='"prepared":true,"profile":"makoto-linear/4-closed-constructor/1","translation":"contextual"'
domain_profile=$constructor
fixture constructor 0 "$open" "$post" postcondition
domain_weights='[[2]]'
fixture constructor-weight 1 "$open" "$post" postcondition
domain_weights='[[1],[1]]'
fixture constructor-extra-branch 1 "$open" "$post" postcondition
domain_weights='[[1]]'
domain_profile=${constructor#*,}
fixture constructor-unprepared 1 "$open" "$post" postcondition
domain_profile=$constructor
bad='({ elems := ([(1 : Int)] : List Int), cap := (2 : Int) } : Makoto.V2.Vec Int)'
other=$(vector_domain "$bad" "($bad.elems)")
second="($shape) ∧ ($other)"
fixture constructor-rebound-cap 1 "$open" "$post" postcondition
second="($shape) ∧ ($shape)"
signature='pub fn tiny(out: &mut Vec<u8>) -> bool ensures result;
example tiny([1] => [1]) admits false;'
third='false = true'
fixture constructor-rebound-result 1 "$open" "$post" postcondition
echo 'Prepared closed-constructor replay controls passed.'

array_frame() {
    {
        printf 'mod z;\nfn main() {}\n\n#file z\npub fn tiny(out: &mut [u64; 1]) {}\n'
        printf '\n#spec z\npub fn tiny(out: &mut [u64; 1]) ensures out[0] == old(out)[0];\n'
        printf 'example tiny([7] => [%s]);\n' "$1"
    } > "$tmp/frame"
    before='([(7 : Int)] : List Int)'
    after="([($2 : Int)] : List Int)"
    {
        printf 'import Makoto.Prelude\nimport Makoto.Proof.Termination\n\nnamespace MakotoPkg\nnoncomputable section\n\nend\nend MakotoPkg\n\000'
        for which in 1 2; do
            printf 'z::tiny#d.spec_wf.%s\000∀ (x0_out : List Int) (x1_out : List Int),\n' "$which"
            printf '  (h1 : %s) →\n  (h2 : %s) →\n' "$(array_bound x0_out)" "$(array_bound x1_out)"
            printf '  ((0 : Int) ≤ (0 : Int)) ∧ ((0 : Int) < (Makoto.Seq.len x%s_out))\000' "$((2-which))"
        done
        printf 'z::tiny#s0.postcondition.1\000∀ (x0_out : List Int),\n  (h1 : %s) →\n' "$(array_bound x0_out)"
        printf '  (Makoto.Seq.get x0_out (0 : Int)) = (Makoto.Seq.get x0_out (0 : Int))\000'
        printf 'z::@example1#d.example.1\000(%s) ∧ ((%s) ∧ ((Makoto.Seq.len %s) = (Makoto.Seq.len %s)))\000' \
            "$(array_bound "$before")" "$(array_bound "$after")" "$after" "$before"
        printf 'z::@example1#d.example.2\000(Makoto.Seq.get %s (0 : Int)) = (Makoto.Seq.get %s (0 : Int))\000' "$after" "$before"
    } > "$tmp/stream"
    printf 'makoto-qualified-statements/1\ninput %s\nstatements %s\ncount 5\n' \
        "$(plain_digest "$tmp/frame")" "$(plain_digest "$tmp/stream")" > "$tmp/qualification"
}
array_frame 7 7
"$program" inventory "$tmp/frame" > "$tmp/candidate"
cmp "$tmp/stream" "$tmp/candidate"
"$program" qualified "$tmp/frame" "$tmp/qualification"
array_frame 6 7
refuse_frame changed-array-example
array_frame '7, 8' 7
refuse_frame wrong-array-length
array_frame 6 6
refuse_frame rebound-false-array
echo 'Qualified mutable array examples and mutation controls passed.'

# Reconstruct each precondition in order, then check the arithmetic
# assertion before adding it to the local hypotheses.
square_frame() {
    {
        printf 'mod z;\nfn main() {}\n\n#file z\n'
        printf 'pub fn tiny(x: u8) { assert x * x <= %s; }\n' "$1"
        printf '\n#spec z\npub fn tiny(x: u8) requires x >= 1 requires x <= 9;\n'
    } > "$tmp/frame"
    {
        printf 'import Makoto.Prelude\nimport Makoto.Proof.Termination\n\nnamespace MakotoPkg\nnoncomputable section\n\nend\nend MakotoPkg\n\000'
        printf 'z::tiny#s0.assert.1\000∀ (x0_x : Int),\n  (h1 : ((0 : Int) ≤ x0_x) ∧ (x0_x ≤ (255 : Int))) →\n'
        printf '  (h2 : x0_x ≥ (1 : Int)) →\n  (h3 : x0_x ≤ (9 : Int)) →\n  (x0_x * x0_x) ≤ (%s : Int)\000' "$2"
    } > "$tmp/stream"
    printf 'makoto-qualified-statements/1\ninput %s\nstatements %s\ncount 1\n' \
        "$(plain_digest "$tmp/frame")" "$(plain_digest "$tmp/stream")" > "$tmp/qualification"
}
square_frame 81 81
"$program" inventory "$tmp/frame" > "$tmp/candidate"
cmp "$tmp/stream" "$tmp/candidate"
"$program" qualified "$tmp/frame" "$tmp/qualification"
square_frame 80 81
refuse_frame changed-square-bound
square_frame 80 80
refuse_frame rebound-false-square
code=0
"$program" inventory "$tmp/frame" > "$tmp/candidate" 2> "$tmp/log" || code=$?
[ "$code" = 1 ] && [ ! -s "$tmp/candidate" ] || exit 1
code=0
"$program" inventory "$tmp/frame" "$tmp/qualification" > "$tmp/candidate" 2> "$tmp/log" || code=$?
[ "$code" = 2 ] && [ ! -s "$tmp/candidate" ] || exit 1
echo 'Qualified arithmetic assertions and mutation controls passed.'

# Compare against exact statement digests independently exported by
# Ukehi. Both calls can fail. A stat needs all 64 bytes, while a directory
# read can also return zero and can fill the entire caller buffer.
host_buffer() {
    {
        printf 'mod z;\nfn main() {}\n\n#file z\n'
        printf 'pub fn tiny(h: i64) { let mut buf: [u8; %s] = [0; %s]; let n: i64 = %s(h, &mut buf); assert %s; }\n' "$2" "$2" "$1" "$3"
        printf '\n#spec z\npub fn tiny(h: i64) uses fs;\n'
    } > "$tmp/frame"
    printf 'makoto-qualified-statements/1\ninput %s\nstatements %s\ncount %s\n' \
        "$(plain_digest "$tmp/frame")" "$5" "$4" > "$tmp/qualification"
    if [ "$6" = pass ]; then
        "$program" qualified "$tmp/frame" "$tmp/qualification"
    else
        refuse_frame "$6"
    fi
}
host_buffer os_file_stat 64 'n < 0 || n == 64' 1 \
    b68920324a4191b001da38b2084247b38af047a4b9d22a598a4c87df3d6e3143 pass
host_buffer os_file_stat 63 'n < 0' 1 \
    25e190cde08079f4c237fa442ff8b1460c7bb1f09eec2fb17a68a27e65b847a5 pass
host_buffer os_file_stat 64 'n < 0' 1 \
    ffe9f5c69a8ee8f84481376eb7f71a1ef0745108238e8195f5b639ade0722aa1 stat-can-succeed
host_buffer os_file_stat 64 'n == 64' 1 \
    cd21f2af16cd799f05e50a702ac3810093d657f2a359e9ef2dbb874edbcc0877 stat-can-fail
host_buffer os_dir_next 5 'n <= 5' 1 \
    70a40bb7171e4061534d051ef6c51f8d6952b002e19ddef3ec6f638df2fd0187 pass
host_buffer os_dir_next 6 'n <= 5' 1 \
    d777e82370d8cc18628b7ab0c51639dc988f2207efc4acb616b47273f3e91139 directory-count
host_buffer os_dir_next 5 'n > 0' 1 \
    985f133cdb29069aa687219c2e4e7a863d8098f4eeeccc4baeebf23f17f0bc71 directory-can-be-empty
host_buffer os_file_stat 64 'buf[0] == 0' 2 \
    a70dcde5455bb44d8eaf271182513a28414cf5824878560444719951b5d752fe stat-fresh-buffer
echo 'File status and directory buffer proof controls passed.'
