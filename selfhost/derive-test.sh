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
control_selectors=
profile='"profile":"makoto-linear/4","translation":"contextual"'
weights='[[1]]'
item() {
    if [ -n "${prefix_cuts:-}" ]; then
        printf '{"base":"sha256:%s","cuts":%s,"goal":"sha256:%s","id":"%s",%s,"weights":%s}' "$base" "$prefix_cuts" "$2" "$1" "$profile" "$weights" > "$tmp/obj"
    elif [ -n "${control_selectors:-}" ]; then
        printf '{"base":"sha256:%s","components":%s,"goal":"sha256:%s","id":"%s",%s,"weights":%s}' "$base" "$control_selectors" "$2" "$1" "$profile" "$weights" > "$tmp/obj"
    elif [ "$strict" = 14 ]; then
        printf '{"base":"sha256:%s","components":["arithmetic_classes","arithmetic_classes"],"goal":"sha256:%s","id":"%s",%s,"weights":%s}' "$base" "$2" "$1" "$profile" "$weights" > "$tmp/obj"
    elif [ "$strict" = 9 ]; then
        printf '{"base":"sha256:%s","components":["congruence","congruence","bounds","bounds","bounds","bounds","bounds","bounds"],"goal":"sha256:%s","id":"%s",%s,"weights":%s}' "$base" "$2" "$1" "$profile" "$weights" > "$tmp/obj"
    else
        printf '{"base":"sha256:%s","goal":"sha256:%s","id":"%s",%s,"weights":%s}' "$base" "$2" "$1" "${4:-$profile}" "${5:-$weights}" > "$tmp/obj"
    fi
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
secondary_weights=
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
        item "$a" "$x" "${5:-spec_wf}" "${first_profile:-$profile}"
        if [ -n "$second" ]; then
            printf ','
            if [ -n "$third" ]; then
                item "$b" "$y" example "$domain_profile" "$domain_weights"
                printf ','
                item 'z::@example1#d.example.2' "$z" example
            else
                item "$b" "$y" "$second_class" "$profile" "${secondary_weights:-$weights}"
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
    if [ "$strict" = 3 ]; then set -- replay-countdown "$@"; fi
    if [ "$strict" = 4 ]; then set -- replay-tree "$@"; fi
    if [ "$strict" = 5 ]; then set -- replay-abstract "$@"; fi
    if [ "$strict" = 6 ]; then set -- replay-focused "$@"; fi
    if [ "$strict" = 7 ]; then set -- replay-context "$@"; fi
    if [ "$strict" = 8 ]; then set -- replay-grounded "$@"; fi
    if [ "$strict" = 9 ]; then set -- replay-cases "$@"; fi
    if [ "$strict" = 35 ]; then set -- replay-pruned "$@"; fi
    if [ "$strict" = complete ]; then set -- replay-complete-v1 "$@"; fi
    if [ "$strict" = 33 ]; then set -- replay-prepared-classes "$@"; fi
    if [ "$strict" = bounded ]; then set -- replay-bounded-components "$@"; fi
    if [ "$strict" = 28 ]; then set -- replay-mixed-components "$@"; fi
    if [ "$strict" = 26 ]; then set -- replay-premise-splits "$@"; fi
    if [ "$strict" = 30 ]; then set -- replay-observed-masks "$@"; fi
    if [ "$strict" = 25 ]; then set -- replay-intro-classes "$@"; fi
    if [ "$strict" = leaves ]; then set -- replay-direct-cases "$@"; fi
    if [ "$strict" = grounded ]; then set -- replay-grounded-cases "$@"; fi
    if [ "$strict" = 24 ]; then set -- replay-mixed-cases "$@"; fi
    if [ "$strict" = 22 ]; then set -- replay-intro-leaves "$@"; fi
    if [ "$strict" = 21 ]; then set -- replay-implication-frames "$@"; fi
    if [ "$strict" = 20 ]; then set -- replay-observed-bytes "$@"; fi
    if [ "$strict" = 19 ]; then set -- replay-infix "$@"; fi
    if [ "$strict" = 18 ]; then set -- replay-cuts "$@"; fi
    if [ "$strict" = 17 ]; then set -- replay-quotient "$@"; fi
    if [ "$strict" = sums ]; then set -- replay-sliced-sums "$@"; fi
    if [ "$strict" = 16 ]; then set -- replay-infix "$@"; fi
    if [ "$strict" = 15 ]; then set -- replay-control "$@"; fi
    if [ "$strict" = 14 ]; then set -- replay-class-components "$@"; fi
    if [ "$strict" = 13 ]; then set -- replay-range-frames "$@"; fi
    if [ "$strict" = 12 ]; then set -- replay-splits "$@"; fi
    if [ "$strict" = 11 ]; then set -- replay-classes "$@"; fi
    if [ "$strict" = 10 ]; then set -- replay-frames "$@"; fi
    "$program" "$@" > "$tmp/out" 2>"$tmp/diag" || rc=$?
    if [ "$rc" != "$want" ]; then
        echo "Unexpected source check result for $label" >&2
        cat "$tmp/diag" >&2
        exit 1
    fi
    if [ "$want" = 0 ] && [ "$strict" = complete ]; then
        grep -Fq '0 other envelopes decoded only.' "$tmp/out"
        grep -q "^$total pinned statements regenerated from source" "$tmp/out"
    elif [ "$want" = 0 ] && [ "$strict" = 33 ]; then
        grep -Fq '1 split class witnesses replayed with makoto-class-splits/2.' "$tmp/out"
        grep -Fq '0 other envelopes decoded only.' "$tmp/out"
        grep -q "^1 pinned statements regenerated from source" "$tmp/out"
    elif [ "$want" = 0 ] && [ "$strict" = 35 ]; then
        grep -Fq '1 pruned witnesses replayed with makoto-pruned-prefixes/1. 0 other envelopes decoded only.' "$tmp/out"
        grep -q "^1 pinned statements regenerated from source" "$tmp/out"
    elif [ "$want" = 0 ] && [ "$strict" = bounded ]; then
        grep -Fq '1 component witnesses replayed with makoto-class-components/3.' "$tmp/out"
        grep -Fq '0 other envelopes decoded only.' "$tmp/out"
        grep -q "^1 pinned statements regenerated from source" "$tmp/out"
    elif [ "$want" = 0 ] && [ "$strict" = 28 ]; then
        grep -Fq '1 component witnesses replayed with makoto-class-components/2.' "$tmp/out"
        grep -Fq '0 other envelopes decoded only.' "$tmp/out"
        grep -q "^1 pinned statements regenerated from source" "$tmp/out"
    elif [ "$want" = 0 ] && [ "$strict" = 26 ]; then
        grep -Fq '1 tree witnesses replayed with makoto-tree-intro/4.' "$tmp/out"
        grep -Fq '0 other envelopes decoded only.' "$tmp/out"
        grep -q "^1 pinned statements regenerated from source" "$tmp/out"
    elif [ "$want" = 0 ] && [ "$strict" = 30 ]; then
        grep -Fq '2 abstract witnesses replayed with makoto-observed-data/2.' "$tmp/out"
        grep -Fq '0 other envelopes decoded only.' "$tmp/out"
        grep -q "^2 pinned statements regenerated from source" "$tmp/out"
    elif [ "$want" = 0 ] && [ "$strict" = 25 ]; then
        grep -Fq '1 tree witnesses replayed with makoto-tree-intro/3.' "$tmp/out"
        grep -Fq '0 other envelopes decoded only.' "$tmp/out"
        grep -q "^1 pinned statements regenerated from source" "$tmp/out"
    elif [ "$want" = 0 ] && [ "$strict" = leaves ]; then
        grep -Fq '1 cases witnesses replayed with makoto-boolean-cases/4.' "$tmp/out"
        grep -Fq '0 other envelopes decoded only.' "$tmp/out"
        grep -q "^1 pinned statements regenerated from source" "$tmp/out"
    elif [ "$want" = 0 ] && [ "$strict" = grounded ]; then
        grep -Fq '1 cases witnesses replayed with makoto-boolean-cases/3.' "$tmp/out"
        grep -Fq '0 other envelopes decoded only.' "$tmp/out"
        grep -q "^1 pinned statements regenerated from source" "$tmp/out"
    elif [ "$want" = 0 ] && [ "$strict" = 24 ]; then
        grep -Fq '1 cases witnesses replayed with makoto-boolean-cases/2.' "$tmp/out"
        grep -Fq '0 other envelopes decoded only.' "$tmp/out"
        grep -q "^1 pinned statements regenerated from source" "$tmp/out"
    elif [ "$want" = 0 ] && [ "$strict" = 22 ]; then
        grep -Fq '1 tree witnesses replayed with makoto-tree-intro/2.' "$tmp/out"
        grep -Fq '0 other envelopes decoded only.' "$tmp/out"
        grep -q "^1 pinned statements regenerated from source" "$tmp/out"
    elif [ "$want" = 0 ] && [ "$strict" = 21 ]; then
        grep -Fq '1 frame witnesses replayed with makoto-scalar-frames/3.' "$tmp/out"
        grep -Fq '0 other envelopes decoded only.' "$tmp/out"
        grep -q "^1 pinned statements regenerated from source" "$tmp/out"
    elif [ "$want" = 0 ] && [ "$strict" = 20 ]; then
        grep -Fq '1 guarded byte witnesses replayed with makoto-observed-bytes/1. 0 other envelopes decoded only.' "$tmp/out"
        grep -q "^1 pinned statements regenerated from source" "$tmp/out"
    elif [ "$want" = 0 ] && [ "$strict" = 19 ]; then
        grep -Fq '1 bounds witnesses replayed.' "$tmp/out"
        grep -Fq '1 other envelopes decoded only.' "$tmp/out"
        grep -q "^2 pinned statements regenerated from source" "$tmp/out"
    elif [ "$want" = 0 ] && [ "$strict" = 18 ]; then
        grep -Fq '1 cut witnesses replayed with makoto-quotient-cuts/1. 0 other envelopes decoded only.' "$tmp/out"
        grep -q "^2 pinned statements regenerated from source" "$tmp/out"
    elif [ "$want" = 0 ] && [ "$strict" = 17 ]; then
        grep -Fq '1 quotient witnesses replayed with makoto-observed-division/1. 0 other envelopes decoded only.' "$tmp/out"
        grep -q "^2 pinned statements regenerated from source" "$tmp/out"
    elif [ "$want" = 0 ] && [ "$strict" = sums ]; then
        grep -Fq '1 additional sliced witnesses replayed with makoto-sliced-infix/3.' "$tmp/out"
        grep -Fq '0 other envelopes decoded only.' "$tmp/out"
        grep -q "^1 pinned statements regenerated from source" "$tmp/out"
    elif [ "$want" = 0 ] && [ "$strict" = 16 ]; then
        grep -Fq '1 additional sliced witnesses replayed with makoto-sliced-infix/1. 0 other envelopes decoded only.' "$tmp/out"
        grep -q "^1 pinned statements regenerated from source" "$tmp/out"
    elif [ "$want" = 0 ] && [ "$strict" = 15 ]; then
        grep -Fq '1 control witnesses replayed with makoto-control-congruence/1. 0 other envelopes decoded only.' "$tmp/out"
        grep -q "^1 pinned statements regenerated from source" "$tmp/out"
    elif [ "$want" = 0 ] && [ "$strict" = 14 ]; then
        grep -Fq '1 paired class witnesses replayed with makoto-class-components/1. 0 other envelopes decoded only.' "$tmp/out"
        grep -q "^1 pinned statements regenerated from source" "$tmp/out"
    elif [ "$want" = 0 ] && [ "$strict" = 13 ]; then
        grep -Fq '1 frame witnesses replayed with makoto-scalar-frames/2.' "$tmp/out"
        grep -Fq '0 other envelopes decoded only.' "$tmp/out"
        grep -q "^1 pinned statements regenerated from source" "$tmp/out"
    elif [ "$want" = 0 ] && [ "$strict" = 12 ]; then
        grep -Fq '1 split class witnesses replayed with makoto-class-splits/1. 0 other envelopes decoded only.' "$tmp/out"
        grep -q "^1 pinned statements regenerated from source" "$tmp/out"
    elif [ "$want" = 0 ] && [ "$strict" = 11 ]; then
        grep -Fq '1 arithmetic class witnesses replayed with makoto-class-matrices/1. 0 other envelopes decoded only.' "$tmp/out"
        grep -q "^1 pinned statements regenerated from source" "$tmp/out"
    elif [ "$want" = 0 ] && [ "$strict" = 10 ]; then
        grep -Fq '1 frame witnesses replayed with makoto-scalar-frames/1. 0 other envelopes decoded only.' "$tmp/out"
        grep -q "^1 pinned statements regenerated from source" "$tmp/out"
    elif [ "$want" = 0 ] && [ "$strict" = 9 ]; then
        grep -Fq '1 cases witnesses replayed with makoto-boolean-cases/1. 0 other envelopes decoded only.' "$tmp/out"
        grep -q "^1 pinned statements regenerated from source" "$tmp/out"
    elif [ "$want" = 0 ] && [ "$strict" = 8 ]; then
        grep -Fq '2 grounded witnesses replayed with makoto-grounded-data/1. 0 other envelopes decoded only.' "$tmp/out"
        grep -q "^2 pinned statements regenerated from source" "$tmp/out"
    elif [ "$want" = 0 ] && [ "$strict" = 7 ]; then
        if [ "$profile" = "$focused" ]; then
            grep -Fq '0 contextual and 1 focused singleton witnesses replayed with makoto-context-data/1. 0 other envelopes decoded only.' "$tmp/out"
        else
            grep -Fq '2 contextual and 0 focused singleton witnesses replayed with makoto-context-data/1. 0 other envelopes decoded only.' "$tmp/out"
        fi
        grep -q "^$total pinned statements regenerated from source" "$tmp/out"
    elif [ "$want" = 0 ] && [ "$strict" = 6 ]; then
        grep -Fq '1 focused matrix witnesses replayed with makoto-focused-data/1. 0 other envelopes decoded only.' "$tmp/out"
        grep -q "^2 pinned statements regenerated from source" "$tmp/out"
    elif [ "$want" = 0 ] && [ "$strict" = 5 ]; then
        grep -Fq '2 abstract witnesses replayed with makoto-observed-data/1. 0 other envelopes decoded only.' "$tmp/out"
        grep -q "^2 pinned statements regenerated from source" "$tmp/out"
    elif [ "$want" = 0 ] && [ "$strict" = 4 ]; then
        grep -Fq '1 tree witnesses replayed with makoto-tree-intro/1. 0 other envelopes decoded only.' "$tmp/out"
        grep -q "^1 pinned statements regenerated from source" "$tmp/out"
    elif [ "$want" = 0 ] && [ "$strict" = 3 ]; then
        grep -Fq '0 focused countdown witnesses replayed.' "$tmp/out"
        grep -Fq '1 additional witnesses replayed with makoto-focused-countdown/1. 1 other envelopes decoded only.' "$tmp/out"
        grep -q "^$total pinned statements regenerated from source" "$tmp/out"
    elif [ "$want" = 0 ] && [ "$strict" = 2 ]; then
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
    # The optional wider profile must preserve the singleton fixture
    # and still reject a false return after rebinding every outer hash.
    case "$label" in
        sliced-*)
            if [ "$strict" = 2 ]; then
                rc=0
                "$program" replay-sliced "$tmp/ofuda" "$pin" "$tmp/artifact" "$tmp/objects" "$pkg" \
                    > "$tmp/expanded" 2> "$tmp/diag" || rc=$?
                [ "$rc" = "$want" ] || { echo "Unexpected replay-sliced result for $label" >&2; exit 1; }
                if [ "$want" = 0 ]; then
                    grep -Fq '1 sliced witnesses replayed.' "$tmp/expanded"
                    grep -Fq '0 additional matrix witnesses replayed with makoto-sliced-focus/1.' "$tmp/expanded"
                else
                    [ ! -s "$tmp/expanded" ]
                fi
            fi ;;
    esac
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

# Pass the large-context threshold with independent Boolean guards.
# An extra alias of x makes the original small-component rule inapplicable.
# Reconstruct all binder and premise spellings independently of the tool.
batch_fixture() {
    names='∀ (x0_x : Int)'
    facts='\n  (h1 : ((0 : Int) ≤ x0_x) ∧ (x0_x ≤ (18446744073709551615 : Int))) →'
    {
        printf 'pub fn tiny(x: usize) -> usize { '
        j=0
        while [ "$j" -lt 64 ]; do
            printf 'if 0usize == 1 { return 0; } '
            names="$names (t${j}_0 : Bool)"
            facts="$facts"'\n  '"(h$((2*j+2)) : t${j}_0 = (decide ((0 : Int) = (1 : Int)))) →"
            facts="$facts"'\n  '"(h$((2*j+3)) : t${j}_0 = false) →"
            j=$((j+1))
        done
        printf 'if x == 0 { return 0; } let y: usize = x; return tiny(x - %s); }\n' "$1"
    } > "$pkg/src/z.mkt"
    names="$names (t64_0 : Bool) (x0_y : Int)"
    facts="$facts"'\n  (h130 : t64_0 = (decide (x0_x = (0 : Int)))) →\n  (h131 : t64_0 = false) →\n  (h132 : x0_y = x0_x) →\n  (h133 : ((0 : Int) ≤ x0_y) ∧ (x0_y ≤ (18446744073709551615 : Int))) →\n  '
    dec="(x0_x - ($2 : Int))"
    count_first="$names,$facts((0 : Int) ≤ $dec) ∧ ($dec ≤ (18446744073709551615 : Int))"
    second="$names (t65_0 : Int),$facts(h134 : t65_0 = $dec) →"'\n  (h135 : ((0 : Int) ≤ t65_0) ∧ (t65_0 ≤ (18446744073709551615 : Int))) →\n  ((0 : Int) ≤ x0_x) ∧ (t65_0 < x0_x)'
    second_id='z::tiny#s197.termination.1'
    fixture "$3" "$4" "$count_first" 'z::tiny#s196.overflow.1' overflow
}
batch_fixture 1 1 batch-original-unsupported 1
strict=3
batch_fixture 1 1 batch-accepted 0
weights='[[0]]'
batch_fixture 1 1 batch-zero 1
weights='[[1,0]]'
batch_fixture 1 1 batch-extra-row 1
weights='[[1],[1]]'
batch_fixture 1 1 batch-extra-branch 1
weights='[[1]]'
profile='"prepared":true,'"$focused"
batch_fixture 1 1 batch-prepared 1
profile=$focused
batch_fixture 0 1 batch-wrong-source 1
batch_fixture 0 0 batch-rebound-false 1

# The same ordinary source determines two abstract overflow branches
# and a one-row proof of strict decrease. The first branch combines
# x - 1 and -x. The second combines MAX - x and x - (MAX + 2).
profile='"profile":"makoto-linear/4","translation":"abstract"'
weights='[[0,0,0,0,0,0,1,0,0,1],[0,1,0,0,0,0,0,0,0,0,1]]'
secondary_weights='[[1]]'
strict=4
batch_fixture 1 1 observed-disabled 1
strict=5
batch_fixture 1 1 observed-accepted 0
secondary_weights='[[0]]'
batch_fixture 1 1 observed-bad-decrease 1
secondary_weights='[[1]]'
valid_weights=$weights
weights='[[0,0,0,0,0,0,1,0,0,1],[0,1,0,0,0,0,0,0,0,0,2]]'
batch_fixture 1 1 observed-later-branch 1
weights='[[0,0,0,0,0,0,1,0,0,1]]'
batch_fixture 1 1 observed-truncated 1
weights=$valid_weights
batch_fixture 0 1 observed-wrong-body 1
batch_fixture 0 0 observed-false-decrease 1
profile='"prepared":true,'"$profile"
batch_fixture 1 1 observed-prepared 1

# A focused graph has two overflow branches. The separate countdown
# selector retains the singleton termination receipt for the same source.
strict=6
profile=$focused
valid_weights='[[0,1,0,0,0,0,1],[0,0,0,0,0,1,0,1]]'
weights=$valid_weights
batch_fixture 1 1 focused-full 0
weights='[[1]]'
batch_fixture 1 1 focused-singleton 1
weights='[[0,1,0,0,0,0,1]]'
batch_fixture 1 1 focused-truncated 1
weights='[[0,1,0,0,0,0,1],[0,0,0,0,0,1,0,2]]'
batch_fixture 1 1 focused-later-branch 1
weights=$valid_weights
secondary_weights='[[0]]'
batch_fixture 1 1 focused-invalid-countdown 1
secondary_weights='[[1]]'
batch_fixture 0 1 focused-wrong-body 1
batch_fixture 0 0 focused-false-decrease 1
profile='"prepared":true,'"$focused"
batch_fixture 1 1 focused-prepared 1
profile=$focused
weights='[[1]]'
secondary_weights=
echo 'Observed data matrix replay controls passed.'
strict=2
second_class=postcondition
second=
echo 'Focused scalar countdown replay controls passed.'

# The same countdown fixes a Boolean comparison. Eliminating that
# concrete value leaves four and five arithmetic rows, and one row
# for strict decrease. Recompute every digest after each mutation.
profile='"profile":"makoto-linear/4","translation":"grounded"'
valid_weights='[[0,0,1,1],[0,1,0,0,1]]'
weights=$valid_weights
secondary_weights='[[1]]'
strict=7
countdown_fixture 1 1 grounded-disabled 1
strict=8
countdown_fixture 1 1 grounded-accepted 0
weights='[[0,0,1,1],[0,1,0,0,2]]'
countdown_fixture 1 1 grounded-later-branch 1
weights='[[0,0,1,1]]'
countdown_fixture 1 1 grounded-truncated 1
weights=$valid_weights
secondary_weights='[[0]]'
countdown_fixture 1 1 grounded-zero-termination 1
secondary_weights='[[1]]'
countdown_fixture 0 1 grounded-wrong-body 1
countdown_fixture 0 0 grounded-false-decrease 1
profile='"prepared":true,'"$profile"
countdown_fixture 1 1 grounded-prepared 1
echo 'Grounded matrix replay from source passed.'

# Unprepared contextual translation retains the original domain guards.
# The two arithmetic branches have five and six rows. A later singleton
# proves termination. Rebuild both claims and hashes for each mutation.
profile=$normal
valid_weights='[[0,0,0,1,1],[0,1,0,0,0,1]]'
weights=$valid_weights
secondary_weights='[[1]]'
strict=6
countdown_fixture 1 1 context-disabled 1
strict=7
countdown_fixture 1 1 context-accepted 0
weights='[[0,0,0,1,1],[0,1,0,0,0,0]]'
countdown_fixture 1 1 context-invalid-second 1
weights='[[0,0,0,1,1]]'
countdown_fixture 1 1 context-truncated 1
weights=$valid_weights
secondary_weights='[[0]]'
countdown_fixture 1 1 context-zero-termination 1
secondary_weights='[[1]]'
countdown_fixture 0 1 context-wrong-body 1
countdown_fixture 0 0 context-false-decrease 1
profile='"prepared":true,'"$normal"
countdown_fixture 1 1 context-prepared 1
secondary_weights=
second=
second_class=postcondition

# A reflexive postcondition has one constant contradiction row. Only
# the expanded profile replays this additional focused singleton.
printf 'pub fn tiny(x: u8) -> u8 { return x; }\n' > "$pkg/src/z.mkt"
signature='pub fn tiny(x: u8) -> u8 ensures result == x;'
profile=$focused
weights='[[1]]'
strict=6
fixture focused-reflexive-disabled 1 "$prefix"'x0_x = x0_x' "$post" postcondition
strict=7
fixture focused-reflexive 0 "$prefix"'x0_x = x0_x' "$post" postcondition
weights='[[0]]'
fixture focused-reflexive-zero 1 "$prefix"'x0_x = x0_x' "$post" postcondition
weights='[[1,0]]'
fixture focused-reflexive-padding 1 "$prefix"'x0_x = x0_x' "$post" postcondition
weights='[[1]]'
profile='"prepared":true,'"$focused"
fixture focused-reflexive-prepared 1 "$prefix"'x0_x = x0_x' "$post" postcondition
profile=$focused
printf 'pub fn tiny(x: u8) -> u8 { return 0; }\n' > "$pkg/src/z.mkt"
fixture focused-reflexive-wrong-body 1 "$prefix"'x0_x = x0_x' "$post" postcondition
fixture focused-reflexive-rebound 1 "$prefix"'(0 : Int) = x0_x' "$post" postcondition
echo 'Contextual matrix and focused singleton replay controls passed.'

# A single implication introduces a disjunction as a complete premise.
# The resulting equality follows in both cases. The changed specification
# has a counterexample at x = 1, including after rebuilding every digest.
printf 'pub fn tiny(x: usize) -> usize { return x; }\n' > "$pkg/src/z.mkt"
signature='pub fn tiny(x: usize) -> usize ensures (x == 0 || 0 == x) ==> result == 0;'
header='∀ (x0_x : Int),\n  (h1 : ((0 : Int) ≤ x0_x) ∧ (x0_x ≤ (18446744073709551615 : Int))) →\n  '
branch="$header"'((x0_x = (0 : Int)) ∨ ((0 : Int) = x0_x)) → (x0_x = (0 : Int))'
steps='"profile":"makoto-linear/4","steps":["intro",{"by":"congruence"}],"translation":"tree"'
profile="$steps"
weights='[[1]]'
strict=3
fixture tree-unsupported 1 "$branch" "$post" postcondition
strict=4
fixture tree-accepted 0 "$branch" "$post" postcondition
strict=22
fixture tree-one-leaf 0 "$branch" "$post" postcondition
strict=4
weights='[[0]]'
fixture tree-zero 1 "$branch" "$post" postcondition
weights='[[1,0]]'
fixture tree-extra-row 1 "$branch" "$post" postcondition
weights='[[1],[1]]'
fixture tree-extra-branch 1 "$branch" "$post" postcondition
profile='"profile":"makoto-linear/4","steps":["intro",{"by":"congruence"},{"by":"congruence"}],"translation":"tree"'
fixture tree-extra-step 1 "$branch" "$post" postcondition
weights='[[1]]'
profile='"profile":"makoto-linear/4","steps":["intro",{"by":"bounds"}],"translation":"tree"'
fixture tree-other-leaf 1 "$branch" "$post" postcondition
strict=complete
fixture complete-unhandled 1 "$branch" "$post" postcondition
test ! -s "$tmp/out"
grep -F "No replay rule for $post" "$tmp/diag" > /dev/null
strict=4
profile='"prepared":true,'"$steps"
fixture tree-prepared 1 "$branch" "$post" postcondition
profile=$steps
signature='pub fn tiny(x: usize) -> usize ensures (x == 1 || 0 == x) ==> result == 0;'
fixture tree-changed 1 "$branch" "$post" postcondition
fixture tree-rebound-false 1 "$header"'((x0_x = (1 : Int)) ∨ ((0 : Int) = x0_x)) → (x0_x = (0 : Int))' "$post" postcondition
signature='pub fn tiny(x: usize) -> usize ensures result == x;'
fixture tree-no-intro 1 "$header"'x0_x = x0_x' "$post" postcondition
# Each child of a conjunction needs its own congruence proof and weight.
pair="$header"'((x0_x = (0 : Int)) ∨ ((0 : Int) = x0_x)) → ((x0_x = (0 : Int)) ∧ ((0 : Int) = x0_x))'
signature='pub fn tiny(x: usize) -> usize ensures (x == 0 || 0 == x) ==> (result == 0 && 0 == x);'
profile='"profile":"makoto-linear/4","steps":["intro",{"by":"congruence"},{"by":"congruence"}],"translation":"tree"'
weights='[[1],[1]]'
fixture tree-two-legacy 1 "$pair" "$post" postcondition
strict=22
fixture tree-two-leaves 0 "$pair" "$post" postcondition
strict=complete
fixture complete-two-leaves 0 "$pair" "$post" postcondition
weights='[[1],[0]]'
fixture complete-invalid-second 1 "$pair" "$post" postcondition
test ! -s "$tmp/out"
strict=22
for weights in '[[0],[1]]' '[[1],[0]]' '[[1]]' '[[1,1]]' '[[1],[1],[1]]'; do
    fixture tree-two-weights 1 "$pair" "$post" postcondition
done
weights='[[1],[1]]'
signature='pub fn tiny(x: usize) -> usize ensures (x == 0 || 0 == x) ==> (result == 0 && 1 == x);'
fixture tree-two-false-right 1 "$header"'((x0_x = (0 : Int)) ∨ ((0 : Int) = x0_x)) → ((x0_x = (0 : Int)) ∧ ((1 : Int) = x0_x))' "$post" postcondition
signature='pub fn tiny(x: usize) -> usize ensures (x == 0 || 0 == x) ==> (result == 1 && 0 == x);'
fixture tree-two-false-left 1 "$header"'((x0_x = (0 : Int)) ∨ ((0 : Int) = x0_x)) → ((x0_x = (1 : Int)) ∧ ((0 : Int) = x0_x))' "$post" postcondition
signature='pub fn tiny(x: usize) -> usize ensures (x == 0 || 0 == x) ==> (result == 0 && 0 == x);'
profile=$steps
weights='[[1]]'
fixture tree-two-missing-step 1 "$pair" "$post" postcondition
# Introduction with two arithmetic leaves, or a congruence proof of
# the first child and an arithmetic proof of the second.
for first_leaf in arithmetic_classes congruence; do
    profile='"profile":"makoto-linear/4","steps":["intro",{"by":"'"$first_leaf"'"},{"by":"arithmetic_classes"}],"translation":"tree"'
    signature='pub fn tiny(x: usize) -> usize ensures (x == 0 || 0 == x) ==> (result == 0 && 0 == x);'
    weights='[[1],[1]]'
    strict=22
    fixture tree-classes-legacy 1 "$pair" "$post" postcondition
    strict=25
    fixture tree-classes-accepted 0 "$pair" "$post" postcondition
    for weights in '[[0],[1]]' '[[1],[0]]' '[[1]]' '[[1,1]]' '[[1],[1],[1]]'; do
        fixture tree-classes-weights 1 "$pair" "$post" postcondition
    done
    weights='[[1],[1]]'
    signature='pub fn tiny(x: usize) -> usize ensures (x == 0 || 0 == x) ==> (result == 0 && 1 == x);'
    fixture tree-classes-false-right 1 "$header"'((x0_x = (0 : Int)) ∨ ((0 : Int) = x0_x)) → ((x0_x = (0 : Int)) ∧ ((1 : Int) = x0_x))' "$post" postcondition
    signature='pub fn tiny(x: usize) -> usize ensures (x == 0 || 0 == x) ==> (result == 1 && 0 == x);'
    fixture tree-classes-false-left 1 "$header"'((x0_x = (0 : Int)) ∨ ((0 : Int) = x0_x)) → ((x0_x = (1 : Int)) ∧ ((0 : Int) = x0_x))' "$post" postcondition
done
echo 'Arithmetic introduction tree controls passed.'
# One split on a disjunction. The selected slot is either the newly
# introduced guard or a pre-existing hypothesis of the first child.
for branch_site in introduced existing; do
    if [ "$branch_site" = introduced ]; then
        profile='"profile":"makoto-linear/4","steps":["intro",{"by":"arithmetic_classes"},{"premise":1},{"by":"arithmetic_classes"},{"by":"arithmetic_classes"}],"translation":"tree"'
        signature='pub fn tiny(x: usize) -> usize ensures (x == 0 || 0 == x) ==> (result == 0 && 0 == x);'
        split_goal=$pair
    else
        profile='"profile":"makoto-linear/4","steps":["intro",{"premise":1},{"by":"bounds"},{"by":"arithmetic_classes"},{"by":"arithmetic_classes"}],"translation":"tree"'
        signature='pub fn tiny(x: usize) -> usize requires x == 0 || 0 == x ensures result == 0 && 0 == x;'
        split_goal="$header"'(h2 : (x0_x = (0 : Int)) ∨ ((0 : Int) = x0_x)) →\n  (x0_x = (0 : Int)) ∧ ((0 : Int) = x0_x)'
    fi
    weights='[[1],[1],[1]]'
    strict=25
    fixture premise-split-legacy 1 "$split_goal" "$post" postcondition
    strict=26
    fixture premise-split-accepted 0 "$split_goal" "$post" postcondition
    for weights in '[[0],[1],[1]]' '[[1],[0],[1]]' '[[1],[1],[0]]' '[[1],[1]]' '[[1],[1],[1],[1]]'; do
        fixture premise-split-weight 1 "$split_goal" "$post" postcondition
    done
    weights='[[1],[1],[1]]'
    selected=$profile
    profile=$(printf '%s' "$selected" | sed 's/"premise":1/"premise":0/')
    fixture premise-split-unrelated 1 "$split_goal" "$post" postcondition
    profile=$selected
    # At x = 1 only the second arm of the changed guard holds.
    signature=$(printf '%s' "$signature" | sed 's/|| 0 == x/|| 1 == x/')
    split_goal=$(printf '%s' "$split_goal" | sed 's/∨ ((0/∨ ((1/')
    fixture premise-split-false 1 "$split_goal" "$post" postcondition
done
echo 'Premise introduction and branch coverage controls passed.'
signature='pub fn tiny(x: usize) -> usize ensures result == x;'
echo 'Ordered tree leaves and weight controls passed.'
profile=$focused
strict=2
echo 'Single implication and congruence tree controls passed.'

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

# Visibility affects the source pin. The same local example has exactly
# the same five statements inside its declaring companion.
private_frame() {
    array_frame "$1" "$1"
    sed 's/^pub fn tiny/fn tiny/' "$tmp/frame" > "$tmp/local"
    mv "$tmp/local" "$tmp/frame"
    refuse_frame old-visibility-pin
    printf 'makoto-qualified-statements/1\ninput %s\nstatements %s\ncount 5\n' \
        "$(plain_digest "$tmp/frame")" "$(plain_digest "$tmp/stream")" > "$tmp/qualification"
}
private_frame 7
"$program" inventory "$tmp/frame" > "$tmp/candidate"
cmp "$tmp/stream" "$tmp/candidate"
"$program" qualified "$tmp/frame" "$tmp/qualification"
private_frame 6
refuse_frame private-false-example
private_frame 7
for edit in 's/example tiny(/example absent(/' 's/^fn tiny(.*;$/& &/' ; do
    sed "$edit" "$tmp/frame" > "$tmp/other"
    if cmp -s "$tmp/frame" "$tmp/other"; then exit 1; fi
    code=0
    "$program" inventory "$tmp/other" > "$tmp/candidate" 2> "$tmp/log" || code=$?
    [ "$code" = 1 ] && [ ! -s "$tmp/candidate" ] || exit 1
done
echo 'Private example statements, changed visibility and binding refusals passed.'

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

# Resolve the initializer in the parent scope, then use the new name only
# inside the branch. The other postcondition must refer to the outer y.
shadow_frame() {
    {
        printf 'mod z;\nfn main() {}\n\n#file z\n'
        printf 'pub fn tiny(x: u8) -> u8 {\n    let y: u8 = x;\n'
        printf '    if x == 0 {\n        let y: u8 = %s;\n        return y;\n    }\n    return y;\n}\n' "$1"
        printf '\n#spec z\npub fn tiny(x: u8) -> u8 ensures result == x;\n'
    } > "$tmp/frame"
    {
        printf 'import Makoto.Prelude\nimport Makoto.Proof.Termination\n\nnamespace MakotoPkg\nnoncomputable section\n\nend\nend MakotoPkg\n\000'
        for branch in 4 5; do
            printf 'z::tiny#s%s.postcondition.1\000∀ (x0_x : Int) (x0_y : Int) (t0_0 : Bool)' "$branch"
            if [ "$branch" = 4 ]; then printf ' (x0s1_y : Int)'; fi
            printf ',\n  (h1 : ((0 : Int) ≤ x0_x) ∧ (x0_x ≤ (255 : Int))) →\n'
            printf '  (h2 : x0_y = x0_x) →\n  (h3 : ((0 : Int) ≤ x0_y) ∧ (x0_y ≤ (255 : Int))) →\n'
            printf '  (h4 : t0_0 = (decide (x0_x = (0 : Int)))) →\n'
            if [ "$branch" = 4 ]; then
                printf '  (h5 : t0_0 = true) →\n  (h6 : x0s1_y = %s) →\n' "$2"
                printf '  (h7 : ((0 : Int) ≤ x0s1_y) ∧ (x0s1_y ≤ (255 : Int))) →\n  x0s1_y = x0_x\000'
            else
                printf '  (h5 : t0_0 = false) →\n  x0_y = x0_x\000'
            fi
        done
    } > "$tmp/stream"
    printf 'makoto-qualified-statements/1\ninput %s\nstatements %s\ncount 2\n' \
        "$(plain_digest "$tmp/frame")" "$(plain_digest "$tmp/stream")" > "$tmp/qualification"
}
shadow_frame y x0_y
"$program" inventory "$tmp/frame" > "$tmp/candidate"
cmp "$tmp/stream" "$tmp/candidate"
"$program" inventory-full "$tmp/frame" > "$tmp/candidate"
cmp "$tmp/stream" "$tmp/candidate"
# An inferred shadow local is unsupported by this translation. A sibling
# with a valid proof must not let a partial inventory pass the full check.
cat > "$tmp/partial" <<'END'
mod z;
fn main() {}

#file z
pub fn sibling(x: u8) -> u8 { return x; }
pub fn tiny(x: u8) -> u8 {
    let y: u8 = x;
    if x == 0 {
        let y = x;
        return y;
    }
    return y;
}

#spec z
pub fn sibling(x: u8) -> u8 ensures result == x;
pub fn tiny(x: u8) -> u8 ensures result == x;
END
"$program" inventory "$tmp/partial" > "$tmp/older"
tr '\000' '\n' < "$tmp/older" | grep -q '^z::sibling#s0.postcondition.1$'
if tr '\000' '\n' < "$tmp/older" | grep -q '^z::tiny#'; then exit 1; fi
rc=0
"$program" inventory-full "$tmp/partial" > "$tmp/candidate" 2> "$tmp/error" || rc=$?
[ "$rc" = 1 ] && [ ! -s "$tmp/candidate" ] || exit 1
grep -qx 'Cannot translate body z::tiny' "$tmp/error"
echo 'Full inventory rejected an omitted body alongside a valid claim.'
"$program" qualified "$tmp/frame" "$tmp/qualification"
shadow_frame 1 x0_y
refuse_frame stale-inner-name
shadow_frame 1 '(1 : Int)'
rc=0
"$program" inventory "$tmp/frame" > "$tmp/candidate" 2> "$tmp/error" || rc=$?
[ "$rc" = 1 ] && [ ! -s "$tmp/candidate" ] || exit 1
refuse_frame false-inner-postcondition
rc=0
"$program" inventory-full "$tmp/frame" > "$tmp/candidate" 2> "$tmp/error" || rc=$?
[ "$rc" = 1 ] && [ ! -s "$tmp/candidate" ] || exit 1
grep -Fqx 'Cannot establish z::tiny#s4.postcondition.1' "$tmp/error"
echo 'Nested local names, restored scopes and false inner postconditions checked.'

# Each statement includes the parameter domain and all prior assertions.
# The 800 complete statements occupy 23,448,494 bytes, which exceeds the
# per-statement scratch limit. At 960 the 33,743,614-byte function exceeds
# its 32 MiB limit. A refused module must publish no partial archive.
large_frame() {
    {
        printf 'mod z;\nfn main() {}\n\n#file z\npub fn tiny(source_value_for_testing: usize) {\n'
        awk -v n="$1" 'BEGIN{for (i=0;i<n;i++) print "    assert source_value_for_testing == source_value_for_testing;"}'
        printf '}\n\n#spec z\npub fn tiny(source_value_for_testing: usize);\n'
    } > "$tmp/frame"
}
large_frame 800
"$program" inventory "$tmp/frame" > "$tmp/candidate"
[ "$(wc -c < "$tmp/candidate")" -eq 23448494 ]
[ "$(plain_digest "$tmp/candidate")" = 26c7532c5bbd10d66d6b2d51a224e48c8a00e53c1faee320037974d9c366971f ]
large_frame 960
rc=0
"$program" inventory "$tmp/frame" > "$tmp/candidate" 2> "$tmp/error" || rc=$?
[ "$rc" = 1 ] && [ ! -s "$tmp/candidate" ] || exit 1
# A supported sibling must not turn an exhausted function into a
# successful partial inventory, even under a legacy profile.
sed '/^#file z$/a\
pub fn good() { assert true; }
' "$tmp/frame" > "$tmp/mixed"
rc=0
"$program" inventory "$tmp/mixed" > "$tmp/candidate" 2> "$tmp/error" || rc=$?
[ "$rc" = 1 ] && [ ! -s "$tmp/candidate" ] || exit 1
# Two complete functions fit the module budget, three do not. Ensure
# both complete ordered groups survive and no rejected prefix escapes.
large_module() {
    {
        printf 'mod z;\nfn main() {}\n\n#file z\n'
        for name do
            printf 'pub fn %s(source_value_for_testing: usize) {\n' "$name"
            awk 'BEGIN{for (i=0;i<800;i++) print "    assert source_value_for_testing == source_value_for_testing;"}'
            printf '}\n'
        done
        printf '\n#spec z\n'
        for name do
            printf 'pub fn %s(source_value_for_testing: usize);\n' "$name"
        done
    } > "$tmp/frame"
}
large_module tiny twin
"$program" inventory "$tmp/frame" > "$tmp/candidate"
tr '\000' '\n' < "$tmp/candidate" | awk '
    /^z::tiny#/ { if (second) exit 1; first++ }
    /^z::twin#/ { second++ }
    END { if (first != 800 || second != 800) exit 1 }'
large_module tiny twin last
rc=0
"$program" inventory "$tmp/frame" > "$tmp/candidate" 2> "$tmp/error" || rc=$?
[ "$rc" = 1 ] && [ ! -s "$tmp/candidate" ] || exit 1
echo 'Large function and module statement assembly limits checked.'

# These independent short-circuit operations introduce three Boolean
# splits. Recompute the outer bindings for each change of code or weights.
strict=9
declared=0
second=
third=
signature='pub fn tiny(a: bool, b: bool, c: bool) -> bool ensures result;'
cases_body='pub fn tiny(a: bool, b: bool, c: bool) -> bool { let u: bool = a || false; let v: bool = b || false; let w: bool = c || false;'
printf '%s return true; }\n' "$cases_body" > "$pkg/src/z.mkt"
cases_names='∀ (x0_a : Bool) (x0_b : Bool) (x0_c : Bool)'
cases_hyp=
cases_add() {
    cases_hyp="$cases_hyp\\n  (h$n : $1) →"
    n=$((n+1))
}
cases_split() {
    x=x0_$1
    t=t$2
    cases_names="$cases_names (${t}_0 : Bool) (${t}_1 : Bool) (${t}_2 : Bool) (x0_$3 : Bool)"
    cases_add "($x = true) ∨ ($x = false)"
    cases_add "($x = true) → (${t}_0 = true)"
    cases_add "($x = false) → (${t}_1 = false)"
    cases_add "($x = true) → (${t}_2 = ${t}_0)"
    cases_add "($x = false) → (${t}_2 = ${t}_1)"
    cases_add "x0_$3 = ${t}_2"
}
n=1
cases_split a 0 u
cases_split b 1 v
cases_split c 2 w
cases_claim="$cases_names,$cases_hyp\\n  "
weights='[[1],[1],[1],[1],[1],[1],[1],[1]]'
profile='"profile":"makoto-linear/4","translation":"cases"'
fixture boolean-cases 0 "$cases_claim"'true = true' 'z::tiny#s12.postcondition.1' postcondition
weights='[[1],[1],[1],[1],[1],[1],[1],[0]]'
fixture boolean-cases-zero 1 "$cases_claim"'true = true' 'z::tiny#s12.postcondition.1' postcondition
weights='[[1],[1],[1],[1],[1],[1],[1],[1]]'
printf '%s return c; }\n' "$cases_body" > "$pkg/src/z.mkt"
fixture boolean-cases-false 1 "$cases_claim"'x0_c = true' 'z::tiny#s12.postcondition.1' postcondition
echo 'Source-derived Boolean case replay and refusal controls passed.'

# A mixed selector stream cannot use the fixed eight-component rule.
# Every leaf must be checked, including the last, after outer rebinding.
strict=24
printf '%s return true; }\n' "$cases_body" > "$pkg/src/z.mkt"
mixed_selectors='["integer_relations","congruence","bounds","bounds","bounds","bounds","bounds","bounds"]'
control_selectors=$mixed_selectors
fixture mixed-cases 0 "$cases_claim"'true = true' 'z::tiny#s12.postcondition.1' postcondition
weights='[[1],[1],[1],[1],[1],[1],[1],[0]]'
fixture mixed-cases-zero 1 "$cases_claim"'true = true' 'z::tiny#s12.postcondition.1' postcondition
weights='[[1],[1],[1],[1],[1],[1],[1]]'
control_selectors='["integer_relations","congruence","bounds","bounds","bounds","bounds","bounds"]'
fixture mixed-cases-omitted 1 "$cases_claim"'true = true' 'z::tiny#s12.postcondition.1' postcondition
weights='[[1],[1],[1],[1],[1],[1],[1],[1]]'
control_selectors='["abstract","congruence","bounds","bounds","bounds","bounds","bounds","bounds"]'
fixture mixed-cases-selector 1 "$cases_claim"'true = true' 'z::tiny#s12.postcondition.1' postcondition
control_selectors=$mixed_selectors
printf '%s return c; }\n' "$cases_body" > "$pkg/src/z.mkt"
fixture mixed-cases-false 1 "$cases_claim"'x0_c = true' 'z::tiny#s12.postcondition.1' postcondition
control_selectors=
echo 'Source-derived mixed Boolean cases and refusal controls passed.'

# The grounded leaves are separated by a bounds leaf. Keep both matrix
# boundaries exact and reject the same selector sequence under version 2.
printf '%s return true; }\n' "$cases_body" > "$pkg/src/z.mkt"
matrix_selectors='["grounded","bounds","grounded","bounds","bounds","bounds","bounds","bounds"]'
control_selectors=$matrix_selectors
fixture grounded-cases-legacy 1 "$cases_claim"'true = true' 'z::tiny#s12.postcondition.1' postcondition
strict=grounded
fixture grounded-cases 0 "$cases_claim"'true = true' 'z::tiny#s12.postcondition.1' postcondition
weights='[[1],[1],[0],[1],[1],[1],[1],[1]]'
fixture grounded-cases-zero 1 "$cases_claim"'true = true' 'z::tiny#s12.postcondition.1' postcondition
weights='[[1],[1],[1],[1],[1],[1],[1]]'
fixture grounded-cases-row 1 "$cases_claim"'true = true' 'z::tiny#s12.postcondition.1' postcondition
weights='[[1],[1],[1],[1],[1],[1],[1],[1]]'
control_selectors='["grounded","grounded","bounds","bounds","bounds","bounds","bounds"]'
fixture grounded-cases-omitted 1 "$cases_claim"'true = true' 'z::tiny#s12.postcondition.1' postcondition
control_selectors='["focused","bounds","grounded","bounds","bounds","bounds","bounds","bounds"]'
fixture grounded-cases-selector 1 "$cases_claim"'true = true' 'z::tiny#s12.postcondition.1' postcondition
control_selectors=$matrix_selectors
printf '%s return c; }\n' "$cases_body" > "$pkg/src/z.mkt"
fixture grounded-cases-false 1 "$cases_claim"'x0_c = true' 'z::tiny#s12.postcondition.1' postcondition
control_selectors=
echo 'Source-derived grounded Boolean cases and refusal controls passed.'

# Repeat the two separated leaves under the direct rule. The old
# grounded profile cannot accept a direct selector at either position.
printf '%s return true; }\n' "$cases_body" > "$pkg/src/z.mkt"
control_selectors='["direct","bounds","direct","bounds","bounds","bounds","bounds","bounds"]'
fixture direct-cases-legacy 1 "$cases_claim"'true = true' 'z::tiny#s12.postcondition.1' postcondition
strict=leaves
fixture direct-cases 0 "$cases_claim"'true = true' 'z::tiny#s12.postcondition.1' postcondition
weights='[[1],[1],[0],[1],[1],[1],[1],[1]]'
fixture direct-cases-zero 1 "$cases_claim"'true = true' 'z::tiny#s12.postcondition.1' postcondition
weights='[[1],[1],[1],[1],[1],[1],[1]]'
fixture direct-cases-omitted 1 "$cases_claim"'true = true' 'z::tiny#s12.postcondition.1' postcondition
weights='[[1],[1],[1],[1],[1],[1],[1],[1]]'
printf '%s return c; }\n' "$cases_body" > "$pkg/src/z.mkt"
fixture direct-cases-false 1 "$cases_claim"'x0_c = true' 'z::tiny#s12.postcondition.1' postcondition
control_selectors=
echo 'Source-derived direct Boolean cases and refusal controls passed.'


# The Boolean clauses force the guard false. Only then can the final
# precondition supply the bound required by this postcondition.
strict=10
declared=0
second=
third=
profile='"profile":"makoto-linear/4","translation":"frames"'
printf 'pub fn tiny(n: u8, g: bool, t: bool) -> u8 { return n; }\n' > "$pkg/src/z.mkt"
signature='pub fn tiny(n: u8, g: bool, t: bool) -> u8 requires g ==> t requires g ==> !t requires !g ==> n <= 3 ensures result < 4;'
frame_goal='∀ (x0_n : Int) (x0_g : Bool) (x0_t : Bool),\n  (h1 : ((0 : Int) ≤ x0_n) ∧ (x0_n ≤ (255 : Int))) →\n  (h2 : (x0_g = true) → (x0_t = true)) →\n  (h3 : (x0_g = true) → (¬(x0_t = true))) →\n  (h4 : (¬(x0_g = true)) → (x0_n ≤ (3 : Int))) →\n  x0_n < (4 : Int)'
weights='[[1,0,0,1]]'
fixture frame-guard 0 "$frame_goal" 'z::tiny#s0.postcondition.1' postcondition
strict=13
fixture range-frame-guard 0 "$frame_goal" 'z::tiny#s0.postcondition.1' postcondition
strict=10
weights='[[1,0,1,0]]'
fixture frame-weights 1 "$frame_goal" 'z::tiny#s0.postcondition.1' postcondition
strict=13
fixture range-frame-weights 1 "$frame_goal" 'z::tiny#s0.postcondition.1' postcondition
strict=10
weights='[[1,0,0,1]]'
signature=$(printf '%s' "$signature" | sed 's/n <= 3/n <= 4/')
frame_goal=$(printf '%s' "$frame_goal" | sed 's/3 : Int/4 : Int/')
fixture frame-uncertain 1 "$frame_goal" 'z::tiny#s0.postcondition.1' postcondition
strict=13
fixture range-frame-uncertain 1 "$frame_goal" 'z::tiny#s0.postcondition.1' postcondition
strict=10
echo 'Source-derived scalar frame replay and refusal controls passed.'

# The last hypothesis equates the return value to a sum. Four rows
# suffice, but replay must consume all eleven, including both directions
# of the equality and the six domain bounds.
strict=11
declared=0
second=
third=
profile='"profile":"makoto-linear/4","translation":"arithmetic_classes"'
printf 'pub fn tiny(u: u8, v: u8, w: u8) -> u8 { return w; }\n' > "$pkg/src/z.mkt"
signature='pub fn tiny(u: u8, v: u8, w: u8) -> u8 requires u <= 2 requires v <= 3 requires w == u + v ensures result < 6;'
class_goal='∀ (x0_u : Int) (x0_v : Int) (x0_w : Int),\n  (h1 : ((0 : Int) ≤ x0_u) ∧ (x0_u ≤ (255 : Int))) →\n  (h2 : ((0 : Int) ≤ x0_v) ∧ (x0_v ≤ (255 : Int))) →\n  (h3 : ((0 : Int) ≤ x0_w) ∧ (x0_w ≤ (255 : Int))) →\n  (h4 : x0_u ≤ (2 : Int)) →\n  (h5 : x0_v ≤ (3 : Int)) →\n  (h6 : x0_w = (x0_u + x0_v)) →\n  x0_w < (6 : Int)'
weights='[[1,0,0,0,0,0,0,1,1,1,0]]'
fixture class-sum 0 "$class_goal" 'z::tiny#s0.postcondition.1' postcondition
weights='[[1,0,0,0,0,0,0,1,1,0,1]]'
fixture class-weights 1 "$class_goal" 'z::tiny#s0.postcondition.1' postcondition
weights='[[1,0,0,0,0,0,0,1,1,1,0]]'
signature=$(printf '%s' "$signature" | sed 's/result < 6/result < 5/')
class_goal=$(printf '%s' "$class_goal" | sed 's/6 : Int/5 : Int/')
fixture class-false 1 "$class_goal" 'z::tiny#s0.postcondition.1' postcondition
echo 'Source-derived arithmetic class replay and refusal controls passed.'

# Both arms imply the sum bound. One uses u <= 1, the other u <= 2.
strict=12
declared=0
second=
third=
profile='"profile":"makoto-linear/4","translation":"arithmetic_classes"'
printf 'pub fn tiny(u: u8, v: u8, w: u8, g: bool) -> u8 { return w; }\n' > "$pkg/src/z.mkt"
signature='pub fn tiny(u: u8, v: u8, w: u8, g: bool) -> u8 requires g ==> u <= 2 requires !g ==> u <= 1 requires v <= 3 requires w == u + v ensures result < 6;'
split_goal='∀ (x0_u : Int) (x0_v : Int) (x0_w : Int) (x0_g : Bool),\n  (h1 : ((0 : Int) ≤ x0_u) ∧ (x0_u ≤ (255 : Int))) →\n  (h2 : ((0 : Int) ≤ x0_v) ∧ (x0_v ≤ (255 : Int))) →\n  (h3 : ((0 : Int) ≤ x0_w) ∧ (x0_w ≤ (255 : Int))) →\n  (h4 : (x0_g = true) → (x0_u ≤ (2 : Int))) →\n  (h5 : (¬(x0_g = true)) → (x0_u ≤ (1 : Int))) →\n  (h6 : x0_v ≤ (3 : Int)) →\n  (h7 : x0_w = (x0_u + x0_v)) →\n  x0_w < (6 : Int)'
left='[1,0,0,0,0,0,0,0,1,1,1,0]'
right='[1,0,0,0,0,0,0,1,1,1,0]'
weights="[$left,$right]"
fixture split-sum 0 "$split_goal" 'z::tiny#s0.postcondition.1' postcondition
strict=33
fixture split-compatible 0 "$split_goal" 'z::tiny#s0.postcondition.1' postcondition
unprepared=$profile
profile='"prepared":true,'"$unprepared"
fixture split-unjustified-preparation 1 "$split_goal" 'z::tiny#s0.postcondition.1' postcondition
profile=$unprepared
strict=12
weights="[$right,$left]"
fixture split-reversed 1 "$split_goal" 'z::tiny#s0.postcondition.1' postcondition
weights="[$left]"
fixture split-missing 1 "$split_goal" 'z::tiny#s0.postcondition.1' postcondition
weights="[$left,$right]"
signature=$(printf '%s' "$signature" | sed 's/result < 6/result < 5/')
split_goal=$(printf '%s' "$split_goal" | sed 's/6 : Int/5 : Int/')
fixture split-false-arm 1 "$split_goal" 'z::tiny#s0.postcondition.1' postcondition
echo 'Source-derived class split replay and refusal controls passed.'

# Both components must replay under the same original assumptions.
strict=14
declared=0
second=
third=
profile='"profile":"makoto-linear/4","translation":"components"'
printf 'pub fn tiny(n: u8) -> u8 { return n; }\n' > "$pkg/src/z.mkt"
signature='pub fn tiny(n: u8) -> u8 requires n <= 3 ensures result < 5 && result < 6;'
pair_goal='∀ (x0_n : Int),\n  (h1 : ((0 : Int) ≤ x0_n) ∧ (x0_n ≤ (255 : Int))) →\n  (h2 : x0_n ≤ (3 : Int)) →\n  (x0_n < (5 : Int)) ∧ (x0_n < (6 : Int))'
weights='[[1],[1]]'
fixture pair 0 "$pair_goal" 'z::tiny#s0.postcondition.1' postcondition
weights='[[1]]'
fixture pair-missing 1 "$pair_goal" 'z::tiny#s0.postcondition.1' postcondition
weights='[[1],[1,1]]'
fixture pair-extra-weight 1 "$pair_goal" 'z::tiny#s0.postcondition.1' postcondition
weights='[[1],[1]]'
signature=$(printf '%s' "$signature" | sed 's/result < 6/result < 3/')
pair_goal=$(printf '%s' "$pair_goal" | sed 's/6 : Int/3 : Int/')
fixture pair-false-right 1 "$pair_goal" 'z::tiny#s0.postcondition.1' postcondition
echo 'Source-derived class component replay and refusal controls passed.'

# Each comparison has its own selector and its own partition.
# Rebind the same source with a missing or changed weight, then
# change the source so that the second comparison is false at n=3.
strict=28
profile='"profile":"makoto-linear/4","translation":"components"'
control_selectors='["arithmetic_classes","integer_relations"]'
signature='pub fn tiny(n: u8) -> u8 requires n <= 3 ensures result < 5 && result < 6;'
pair_goal='∀ (x0_n : Int),\n  (h1 : ((0 : Int) ≤ x0_n) ∧ (x0_n ≤ (255 : Int))) →\n  (h2 : x0_n ≤ (3 : Int)) →\n  (x0_n < (5 : Int)) ∧ (x0_n < (6 : Int))'
weights='[[1],[1]]'
fixture mixed-components 0 "$pair_goal" 'z::tiny#s0.postcondition.1' postcondition
weights='[[1],[0]]'
fixture mixed-components-zero 1 "$pair_goal" 'z::tiny#s0.postcondition.1' postcondition
weights='[[1]]'
fixture mixed-components-missing 1 "$pair_goal" 'z::tiny#s0.postcondition.1' postcondition
weights='[[1],[1]]'
signature=$(printf '%s' "$signature" | sed 's/result < 6/result < 3/')
pair_goal=$(printf '%s' "$pair_goal" | sed 's/6 : Int/3 : Int/')
fixture mixed-components-false 1 "$pair_goal" 'z::tiny#s0.postcondition.1' postcondition

# One short-circuit operation introduces the exhaustive split. Both
# comparisons must hold in both arms and all four rows must be checked.
profile='"profile":"makoto-linear/4","translation":"case_components"'
signature='pub fn tiny(n: u8, a: bool) -> u8 requires n <= 3 ensures result < 5 && result < 6;'
printf 'pub fn tiny(n: u8, a: bool) -> u8 { let u: bool = a || false; return n; }\n' > "$pkg/src/z.mkt"
cases_names='∀ (x0_n : Int) (x0_a : Bool)'
cases_hyp='\n  (h1 : ((0 : Int) ≤ x0_n) ∧ (x0_n ≤ (255 : Int))) →\n  (h2 : x0_n ≤ (3 : Int)) →'
n=3
cases_split a 0 u
pair_goal="$cases_names,$cases_hyp\n  (x0_n < (5 : Int)) ∧ (x0_n < (6 : Int))"
control_selectors='["arithmetic_classes","integer_relations","integer_relations","arithmetic_classes"]'
weights='[[1],[1],[1],[1]]'
fixture case-components 0 "$pair_goal" 'z::tiny#s4.postcondition.1' postcondition
weights='[[1],[1],[1],[0]]'
fixture case-components-zero 1 "$pair_goal" 'z::tiny#s4.postcondition.1' postcondition
weights='[[1],[1]]'
control_selectors='["arithmetic_classes","integer_relations"]'
fixture case-components-omitted-arm 1 "$pair_goal" 'z::tiny#s4.postcondition.1' postcondition
control_selectors=
echo 'Source-derived mixed components and refusal controls passed.'

# Keep each offset bound tied to the exact endpoints in the original
# context. The Boolean split repeats both checks independently per arm.
signature='pub fn tiny(n: u8, a: bool) -> u8 requires n <= 3;'
printf 'pub fn tiny(n: u8, a: bool) -> u8 { let u: bool = a || false; return n + 1; }\n' > "$pkg/src/z.mkt"
plus_goal="$cases_names,$cases_hyp"'\n  ((0 : Int) ≤ (x0_n + (1 : Int))) ∧ ((x0_n + (1 : Int)) ≤ (255 : Int))'
control_selectors='["bounds","integer_relations","bounds","integer_relations"]'
weights='[[1],[1],[1],[1]]'
fixture bounded-cases-legacy 1 "$plus_goal" 'z::tiny#s4.overflow.1' overflow
strict=bounded
fixture bounded-cases 0 "$plus_goal" 'z::tiny#s4.overflow.1' overflow
weights='[[1],[1],[0],[1]]'
fixture bounded-cases-zero 1 "$plus_goal" 'z::tiny#s4.overflow.1' overflow
weights='[[1],[1],[1],[1]]'
control_selectors='["bounds","integer_relations","bounds","bounds"]'
fixture bounded-cases-selector 1 "$plus_goal" 'z::tiny#s4.overflow.1' overflow
control_selectors='["bounds","integer_relations","bounds","integer_relations"]'
signature='pub fn tiny(n: u8, a: bool) -> u8 requires n <= 255;'
plus_goal=$(printf '%s' "$plus_goal" | sed 's/3 : Int/255 : Int/')
fixture bounded-cases-false 1 "$plus_goal" 'z::tiny#s4.overflow.1' overflow

signature='pub fn tiny(n: u8) -> u8 requires n >= 1;'
printf 'pub fn tiny(n: u8) -> u8 { return n - 1; }\n' > "$pkg/src/z.mkt"
minus_goal='∀ (x0_n : Int),\n  (h1 : ((0 : Int) ≤ x0_n) ∧ (x0_n ≤ (255 : Int))) →\n  (h2 : x0_n ≥ (1 : Int)) →\n  ((0 : Int) ≤ (x0_n - (1 : Int))) ∧ ((x0_n - (1 : Int)) ≤ (255 : Int))'
profile='"profile":"makoto-linear/4","translation":"components"'
control_selectors='["integer_relations","bounds"]'
weights='[[1],[1]]'
strict=28
fixture bounded-components-legacy 1 "$minus_goal" 'z::tiny#s0.overflow.1' overflow
strict=bounded
fixture bounded-components 0 "$minus_goal" 'z::tiny#s0.overflow.1' overflow
weights='[[1]]'
fixture bounded-components-omitted 1 "$minus_goal" 'z::tiny#s0.overflow.1' overflow
weights='[[1],[1]]'
signature='pub fn tiny(n: u8) -> u8 requires n >= 0;'
minus_goal=$(printf '%s' "$minus_goal" | sed 's/≥ (1 : Int)/≥ (0 : Int)/')
fixture bounded-components-false 1 "$minus_goal" 'z::tiny#s0.overflow.1' overflow
control_selectors=
echo 'Source-derived offset bounds in components and refusal controls passed.'


# A single control leaf. The only way a result of 7 can equal 0 is
# for the disjunctive guard to be impossible for all accepted inputs.
declared=0
second=
third=
plain='"profile":"makoto-linear/4","translation":"control"'
profile=$plain
control_selectors='["congruence"]'
printf 'pub fn tiny(n: u8) -> u8 { return 7; }\n' > "$pkg/src/z.mkt"
signature='pub fn tiny(n: u8) -> u8 requires n != 3 requires n != 4 ensures (n == 3 || n == 4) ==> result == 0;'
control_goal='∀ (x0_n : Int),\n  (h1 : ((0 : Int) ≤ x0_n) ∧ (x0_n ≤ (255 : Int))) →\n  (h2 : x0_n ≠ (3 : Int)) →\n  (h3 : x0_n ≠ (4 : Int)) →\n  ((x0_n = (3 : Int)) ∨ (x0_n = (4 : Int))) → ((7 : Int) = (0 : Int))'
weights='[[1]]'
post='z::tiny#s0.postcondition.1'
strict=1
fixture control-strict 0 "$control_goal" "$post" postcondition
strict=2
fixture control-default 1 "$control_goal" "$post" postcondition
strict=14
fixture control-disabled 1 "$control_goal" "$post" postcondition
strict=15
fixture control-simple 0 "$control_goal" "$post" postcondition
for weights in '[[0]]' '[[1],[1]]' '[[1,1]]' '[[-1]]'; do
    fixture control-bad-weight 1 "$control_goal" "$post" postcondition
done
weights='[[1]]'
control_selectors='["bounds"]'
fixture control-different-leaf 1 "$control_goal" "$post" postcondition
control_selectors='["congruence","congruence"]'
weights='[[1],[1]]'
fixture control-extra-leaf 1 "$control_goal" "$post" postcondition
weights='[[1]]'
control_selectors='["congruence"]'
profile='"prepared":true,'"$plain"
fixture control-prepared 1 "$control_goal" "$post" postcondition
profile=$plain
signature=$(printf '%s' "$signature" | sed 's/requires n != 3/requires n <= 3/')
control_goal=$(printf '%s' "$control_goal" | sed 's/x0_n ≠ (3 : Int)/x0_n ≤ (3 : Int)/')
fixture control-false 1 "$control_goal" "$post" postcondition
control_selectors=
echo 'Source-derived control congruence replay and refusal controls passed.'

# The claim depends on x alone. Its domain and the whole third
# hypothesis survive slicing. The domain of y must be removed.
declared=0
second=
third=
profile='"profile":"makoto-linear/4","translation":"sliced"'
weights='[[1]]'
post='z::tiny#s0.postcondition.1'
printf 'pub fn tiny(x: u8, y: u8) -> u8 { return x; }\n' > "$pkg/src/z.mkt"
infix_header='∀ (x0_x : Int) (x0_y : Int),\n  (h1 : ((0 : Int) ≤ x0_x) ∧ (x0_x ≤ (255 : Int))) →\n  (h2 : ((0 : Int) ≤ x0_y) ∧ (x0_y ≤ (255 : Int))) →\n  '
infix_case() {
    count=1
    source='x == 1'
    term='(x0_x = (1 : Int))'
    while [ "$count" -lt 32 ]; do
        source="($source && $source)"
        term="($term ∧ $term)"
        count=$((count+count))
    done
    while [ "$count" -lt "$1" ]; do
        source="($source && x == 1)"
        term="($term ∧ (x0_x = (1 : Int)))"
        count=$((count+1))
    done
    term=${term#?}
    term=${term%?}
    signature="pub fn tiny(x: u8, y: u8) -> u8 requires $source ensures result == $2;"
    infix_goal="$infix_header(h3 : $term) →\\n  x0_x = ($2 : Int)"
}
# 42 literal comparisons and 41 conjunctions have a conservative
# estimate of 501 nodes. The 43rd comparison raises it to 513.
infix_case 42 1
strict=1
fixture infix-claims 0 "$infix_goal" "$post" postcondition
strict=2
fixture infix-default 1 "$infix_goal" "$post" postcondition
strict=15
fixture infix-disabled 1 "$infix_goal" "$post" postcondition
strict=16
fixture infix-accepted 0 "$infix_goal" "$post" postcondition
for weights in '[[0]]' '[[1],[1]]' '[[1,1]]'; do
    fixture infix-bad-weight 1 "$infix_goal" "$post" postcondition
done
weights='[[1]]'
profile='"prepared":true,"profile":"makoto-linear/4","translation":"sliced"'
fixture infix-prepared 1 "$infix_goal" "$post" postcondition
profile='"profile":"makoto-linear/4","translation":"sliced"'
infix_case 42 2
fixture infix-false 1 "$infix_goal" "$post" postcondition
infix_case 43 1
strict=1
fixture infix-large-claims 0 "$infix_goal" "$post" postcondition
strict=16
fixture infix-over-budget 1 "$infix_goal" "$post" postcondition
echo 'Sliced infix replay and term budget controls passed.'

# Slice out the long y conjunction and keep the literal y equality.
# The two contradictory row pairs sum to -2 and 255 - usize::MAX.
infix_case 32 1
sum_condition=$(printf '%s' "$source" | sed 's/x == 1/y == 1/g')
sum_term=$(printf '%s' "$term" | sed 's/x0_x/x0_y/g')
signature="pub fn tiny(x: usize, y: usize) -> usize requires $sum_condition requires y == 1 requires x < 256;"
printf 'pub fn tiny(x: usize, y: usize) -> usize { return x + 1; }\n' > "$pkg/src/z.mkt"
sum_header=$(printf '%s' "$infix_header" | sed 's/255 : Int/18446744073709551615 : Int/g')
sum_goal="$sum_header(h3 : $sum_term)"' →\n  (h4 : x0_y = (1 : Int)) →\n  (h5 : x0_x < (256 : Int)) →\n  ((0 : Int) ≤ (x0_x + (1 : Int))) ∧ ((x0_x + (1 : Int)) ≤ (18446744073709551615 : Int))'
sum_weights='[[1,0,0,1],[0,0,1,0,1]]'
weights=$sum_weights
strict=bounded
fixture sum-slice-legacy 1 "$sum_goal" 'z::tiny#s0.overflow.1' overflow
strict=sums
fixture sum-slice 0 "$sum_goal" 'z::tiny#s0.overflow.1' overflow
for weights in '[[1]]' '[[1,0,0,1]]' '[[1,0,0,1],[0,0,0,0,0]]' '[[0,0,1,0,1],[1,0,0,1]]'; do
    fixture sum-slice-bad-row 1 "$sum_goal" 'z::tiny#s0.overflow.1' overflow
done
weights=$sum_weights
signature=$(printf '%s' "$signature" | sed 's/x < 256/x <= 18446744073709551615/')
sum_goal=$(printf '%s' "$sum_goal" | sed 's/x0_x < (256 : Int)/x0_x ≤ (18446744073709551615 : Int)/')
fixture sum-slice-false 1 "$sum_goal" 'z::tiny#s0.overflow.1' overflow
echo 'Sliced sum matrix replay and refusal controls passed.'

# Repeated complete premises cross the observed-data threshold. With
# q = x / 2 and 0 <= x <= 255, the two quotient rows and the negated
# postcondition include x-2*q, 255-x and q-128. A cut adds 127-q.
declared=0
second_id=z::tiny#s1.postcondition.1
second_class=postcondition
third=
control_selectors=
weights='[[1]]'
quotient_case() {
    printf 'pub fn tiny(x: u8) -> u8 { return x %s %s; }\n' "$1" "$2" > "$pkg/src/z.mkt"
    signature='pub fn tiny(x: u8) -> u8'
    facts='\n  (h1 : ((0 : Int) ≤ x0_x) ∧ (x0_x ≤ (255 : Int))) →'
    j=2
    while [ "$j" -le 101 ]; do
        signature="$signature requires x <= 255"
        facts="$facts"'\n  '"(h$j : x0_x ≤ (255 : Int)) →"
        j=$((j+1))
    done
    signature="$signature ensures result <= $3;"
    nz="∀ (x0_x : Int),$facts\\n  ($2 : Int) ≠ (0 : Int)"
    second="∀ (x0_x : Int) (t0_0 : Int),$facts\\n  (h102 : t0_0 = (x0_x $1 ($2 : Int))) →"
    second="$second"'\n  (h103 : ((0 : Int) ≤ t0_0) ∧ (t0_0 ≤ (255 : Int))) →\n  '"t0_0 ≤ ($3 : Int)"
}
quotient_run() {
    fixture "$1" "$2" "$nz" z::tiny#s0.div_zero.1 div_zero
}
plain_division='"profile":"makoto-linear/4","translation":"abstract"'
integer_cuts='"profile":"makoto-linear/4","translation":"integer_cuts"'
first_profile='"profile":"makoto-linear/4","translation":"bounds"'
profile=$plain_division
quotient_case / 2 127
secondary_weights='[[2,0,1,0,0,0,0,0,1]]'
strict=1
quotient_run quotient-claims 0
strict=19
quotient_run quotient-disabled 0
strict=17
quotient_run quotient-positive 0
profile='"prepared":true,'"$plain_division"
first_profile=$profile
quotient_run quotient-prepared 1
first_profile='"profile":"makoto-linear/4","translation":"bounds"'
profile=$plain_division
for secondary_weights in '[[2,0,1,0,0,0,0,0,2]]' '[[2,0,1,0,0,0,0,0]]' '[[2,0,1,0,0,0,0,0,1],[1]]'; do
    quotient_run quotient-changed-weights 1
done
quotient_case % 2 1
secondary_weights='[[1,0,0,0,0,0,1]]'
quotient_run remainder-positive 0
quotient_case % 2 0
quotient_run remainder-false 1
quotient_case / 2 127
profile=$integer_cuts
secondary_weights='[[1,0,0,0,0,0,0,0,0,1]]'
strict=19
quotient_run cuts-disabled 0
strict=18
quotient_run cuts-accepted 0
profile='"prepared":true,'"$integer_cuts"
first_profile=$profile
quotient_run cuts-prepared 1
first_profile='"profile":"makoto-linear/4","translation":"bounds"'
profile=$integer_cuts
for secondary_weights in '[[1,0,0,0,0,0,0,0,0,0]]' '[[1,0,0,0,0,0,0,0,0]]' '[[1,0,0,0,0,0,0,0,0,1,0]]' '[[1,0,0,0,0,0,0,0,0,1],[1]]'; do
    quotient_run cuts-changed-weights 1
done
secondary_weights='[[1,0,0,0,0,0,0,0,0,1]]'
quotient_case / 2 126
quotient_run cuts-false 1
quotient_case / 3 85
secondary_weights='[[3,0,1,0,0,0,0,0,1]]'
quotient_run cuts-no-tightening 1
echo 'Source-derived Euclidean quotient, remainder and integer-cut controls passed.'

# One full positive byte-range premise. For the observed x, retain both
# 0 <= x and x < len(s) guards around the two instantiated byte bounds.
# The first and last of the six rows are x-len(s)-1 and len(s)-x-1.
first_profile=
second=
third=
secondary_weights=
profile='"profile":"makoto-linear/4","translation":"abstract"'
post='z::tiny#s0.postcondition.1'
printf 'pub fn tiny(s: &[u8], x: usize) -> usize { return x; }\n' > "$pkg/src/z.mkt"
byte_claim() {
    signature='pub fn tiny(s: &[u8], x: usize) -> usize'
    observed='∀ (x0_s : List Int) (x0_x : Int),\n  (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_s)) ∧ (((Makoto.Seq.len x0_s) ≤ (18446744073709551615 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_s)) → (((0 : Int) ≤ (Makoto.Seq.get x0_s w0)) ∧ ((Makoto.Seq.get x0_s w0) ≤ (255 : Int))))))) →'
    observed="$observed"'\n  (h2 : ((0 : Int) ≤ x0_x) ∧ (x0_x ≤ (18446744073709551615 : Int))) →'
    j=3
    while [ "$j" -le 102 ]; do
        signature="$signature requires 1usize == 1"
        observed="$observed"'\n  '"(h$j : (1 : Int) = (1 : Int)) →"
        j=$((j+1))
    done
    signature="$signature requires x $1 s.len() ensures result <= s.len();"
    observed="$observed"'\n  '"(h103 : x0_x $1 (Makoto.Seq.len x0_s)) →"'\n  x0_x ≤ (Makoto.Seq.len x0_s)'
}
byte_claim '<'
weights='[[1,0,0,0,0,1]]'
strict=1
fixture bytes-claim 0 "$observed" "$post" postcondition
strict=18
fixture bytes-disabled 1 "$observed" "$post" postcondition
strict=20
fixture bytes-valid 0 "$observed" "$post" postcondition
for weights in '[[1,0,0,0,0,2]]' '[[1,0,0,0,1]]' '[[1,0,0,0,0,1],[1]]'; do
    fixture bytes-weights 1 "$observed" "$post" postcondition
done
weights='[[1,0,0,0,0,1]]'
profile='"prepared":true,'"$profile"
fixture bytes-prepared 1 "$observed" "$post" postcondition
profile=${profile#*,}
byte_claim '>'
fixture bytes-reversed-guard 1 "$observed" "$post" postcondition
echo 'Source-derived guarded byte-range replay controls passed.'

# The antecedent of the conclusion follows both original bounds.
# Earlier profiles keep their original ordering and reject these weights.
declared=0
second=
third=
profile='"profile":"makoto-linear/4","translation":"frames"'
printf 'pub fn tiny(n: u8) -> u8 { return n; }\n' > "$pkg/src/z.mkt"
signature='pub fn tiny(n: u8) -> u8 ensures result < 3 ==> result < 4;'
frame_goal='∀ (x0_n : Int),\n  (h1 : ((0 : Int) ≤ x0_n) ∧ (x0_n ≤ (255 : Int))) →\n  (x0_n < (3 : Int)) → (x0_n < (4 : Int))'
weights='[[1,0,0,1]]'
strict=20
fixture implication-frame-disabled 1 "$frame_goal" 'z::tiny#s0.postcondition.1' postcondition
strict=21
fixture implication-frame-valid 0 "$frame_goal" 'z::tiny#s0.postcondition.1' postcondition
weights='[[1,0,1,0]]'
fixture implication-frame-weights 1 "$frame_goal" 'z::tiny#s0.postcondition.1' postcondition
weights='[[1,0,0,1]]'
signature='pub fn tiny(n: u8) -> u8 ensures result < 5 ==> result < 4;'
frame_goal=$(printf '%s' "$frame_goal" | sed 's/3 : Int/5 : Int/')
fixture implication-frame-false 1 "$frame_goal" 'z::tiny#s0.postcondition.1' postcondition
echo 'Source-derived implication frame replay and rejection controls passed.'

# The guard supplies mask <= 3 on the second return path. Both
# counterexamples use that premise and one of the two negated bounds.
strict=30
declared=0
second=
third=
control_selectors=
first_profile=
profile='"profile":"makoto-linear/4","translation":"abstract"'
signature='pub fn tiny(x: u64) -> u64 ensures result < 5 && result < 6;'
mask_body='pub fn tiny(x: u64) -> u64 { let mask: u64 = x & 7u64; if mask > 3 { return 0; } return mask; }'
printf '%s\n' "$mask_body" > "$pkg/src/z.mkt"
mask_context='∀ (x0_x : Int) (x0_mask : Int) (t0_0 : Bool),\n  (h1 : ((0 : Int) ≤ x0_x) ∧ (x0_x ≤ (18446744073709551615 : Int))) →\n  (h2 : x0_mask = (Makoto.band (64 : Nat) false x0_x (7 : Int))) →\n  (h3 : ((0 : Int) ≤ x0_mask) ∧ (x0_mask ≤ (18446744073709551615 : Int))) →\n  (h4 : t0_0 = (decide (x0_mask > (3 : Int)))) →\n  '
mask_zero="$mask_context"'(h5 : t0_0 = true) →\n  ((0 : Int) < (5 : Int)) ∧ ((0 : Int) < (6 : Int))'
second="$mask_context"'(h5 : t0_0 = false) →\n  (x0_mask < (5 : Int)) ∧ (x0_mask < (6 : Int))'
second_id='z::tiny#s4.postcondition.1'
second_class=postcondition
weights='[[1]]'
mask_rows='[[0,0,0,0,0,0,0,0,1,0,0,1],[0,0,0,0,0,0,0,0,1,0,0,1]]'
secondary_weights=$mask_rows
fixture observed-mask 0 "$mask_zero" 'z::tiny#s3.postcondition.1' postcondition
secondary_weights='[[0,0,0,0,0,0,0,0,1,0,0,1],[0,0,0,0,0,0,0,0,1,0,0,0]]'
fixture observed-mask-second-weight 1 "$mask_zero" 'z::tiny#s3.postcondition.1' postcondition
secondary_weights='[[0,0,0,0,0,0,0,0,1,0,0,1]]'
fixture observed-mask-missing 1 "$mask_zero" 'z::tiny#s3.postcondition.1' postcondition
secondary_weights=$mask_rows
printf '%s\n' "$mask_body" | sed 's/> 3/> 5/' > "$pkg/src/z.mkt"
mask_zero=$(printf '%s' "$mask_zero" | sed 's/> (3 : Int)/> (5 : Int)/')
second=$(printf '%s' "$second" | sed 's/> (3 : Int)/> (5 : Int)/')
fixture observed-mask-rebound 1 "$mask_zero" 'z::tiny#s3.postcondition.1' postcondition
second=
secondary_weights=
echo 'Source-derived mask observation and refusal controls passed.'
# The sum violates the negated claim before the disjunction must be
# split. Cutting ordinal 1 still requires the complete prefix matrix.
strict=35
declared=0
second=
third=
control_selectors=
first_profile=
profile='"profile":"makoto-linear/4","translation":"pruned"'
printf 'pub fn tiny(u: u8, v: u8, w: u8) -> u8 { return w; }\n' > "$pkg/src/z.mkt"
signature='pub fn tiny(u: u8, v: u8, w: u8) -> u8 requires u <= 2 requires v <= 3 requires w == u + v requires u == 1 || v == 3 ensures result < 6;'
prefix_base='∀ (x0_u : Int) (x0_v : Int) (x0_w : Int),\n  (h1 : ((0 : Int) ≤ x0_u) ∧ (x0_u ≤ (255 : Int))) →\n  (h2 : ((0 : Int) ≤ x0_v) ∧ (x0_v ≤ (255 : Int))) →\n  (h3 : ((0 : Int) ≤ x0_w) ∧ (x0_w ≤ (255 : Int))) →\n  (h4 : x0_u ≤ (2 : Int)) →\n  (h5 : x0_v ≤ (3 : Int)) →\n  (h6 : x0_w = (x0_u + x0_v)) →\n  '
prefix_claim="$prefix_base"'(h7 : (x0_u = (1 : Int)) ∨ (x0_v = (3 : Int))) →\n  x0_w < (6 : Int)'
prefix_cuts='[1]'
prefix_rows='[[1,0,0,0,0,0,0,1,1,0,0]]'
weights=$prefix_rows
fixture pruned-sum 0 "$prefix_claim" 'z::tiny#s0.postcondition.1' postcondition
weights='[[1,0,0,0,0,0,0,1,0,0,0]]'
fixture pruned-weight 1 "$prefix_claim" 'z::tiny#s0.postcondition.1' postcondition
weights=$prefix_rows
prefix_cuts='[1,1]'
fixture pruned-repeated 1 "$prefix_claim" 'z::tiny#s0.postcondition.1' postcondition
prefix_cuts='[1]'
profile='"prepared":true,"profile":"makoto-linear/4","translation":"pruned"'
fixture pruned-prepared 1 "$prefix_claim" 'z::tiny#s0.postcondition.1' postcondition
profile='"profile":"makoto-linear/4","translation":"pruned"'
pruned_signature=$signature
signature=$(printf '%s' "$signature" | sed 's/u <= 2/u <= 3/')
prefix_false=$(printf '%s' "$prefix_claim" | sed 's/x0_u ≤ (2 : Int)/x0_u ≤ (3 : Int)/')
fixture pruned-rebound 1 "$prefix_false" 'z::tiny#s0.postcondition.1' postcondition
# Removing the disjunction leaves the same sufficient rows, but no
# reachable split. The unused ordinal must invalidate this receipt.
signature=$(printf '%s' "$pruned_signature" | sed 's/ requires u == 1 || v == 3//')
fixture pruned-unreachable 1 "$prefix_base"'x0_w < (6 : Int)' 'z::tiny#s0.postcondition.1' postcondition
prefix_cuts=
echo 'Source-derived pruned split replay and refusal controls passed.'
