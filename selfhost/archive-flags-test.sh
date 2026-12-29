#!/bin/sh
# Check tests of zero, guarded alternatives and merged Boolean results.
set -eu
export LC_ALL=C
derive=$1
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
pin() {
    if command -v sha256sum >/dev/null 2>&1; then
        hash=$(sha256sum < "$1")
    else
        hash=$(shasum -a 256 < "$1")
    fi
    echo "$hash" | cut -d' ' -f1
}
run() {
    code=0
    "$derive" archive-coverage-v66 "$1" "$2" >"$tmp/out" || code=$?
    if [ "$code" != "$3" ]; then
        echo "Unexpected status $code for $4" >&2
        cat "$tmp/out" >&2
        exit 1
    fi
}
claim() {
    printf '%s\000sample::goal#s1.assert.1\000%s\000' "$defs" "$3" > "$tmp/input"
    run "$tmp/input" "$(pin "$tmp/input")" "$1" "$2"
    if [ "$1" = 3 ]; then
        grep -qx 'open sample::goal#s1.assert.1' "$tmp/out"
    elif [ "$2" = joined ]; then
        # The arithmetic profile also handles these shorter expressions.
        grep -q '^total 1 .* open 0$' "$tmp/out"
    else
        # Shorter instances may also close using earlier arithmetic rules.
        grep -q '^total 1 .* open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

def m_bits.sf_zero (x0_a : Int) (x0_b : Int) : Prop :=
  (((Makoto.band (64 : Nat) false x0_a (8 : Int)) = (0 : Int)) → True) ∧ ((¬((Makoto.band (64 : Nat) false x0_a (8 : Int)) = (0 : Int))) → ((Makoto.bxor (64 : Nat) false x0_b (if (Makoto.band (64 : Nat) false x0_a (1 : Int)) = (0 : Int) then (0 : Int) else (Makoto.bor (64 : Nat) false x0_a (32 : Int)))) = (0 : Int)))

end MakotoPkg
'
defs=$base
vars='∀ (x0_x : Int) (x0_y : Int) (t0_0 : Int) (t1_0 : Bool) (t2_0 : Int) (t3_0 : Bool) (t4_0 : Int) (t4_1 : Int) (t4_2 : Int) (t5_0 : Int) (t6_0 : Bool),'
prefix="$vars
  (h1 : t0_0 = (Makoto.band (64 : Nat) false x0_x (8 : Int))) →
  (h2 : t1_0 = (decide (t0_0 = (0 : Int)))) →"
predicate='(MakotoPkg.m_bits.sf_zero x0_x x0_y)'
fast="$prefix
  (h3 : t1_0 = true) →
  (true = true) ↔ $predicate"
claim 0 fast "$fast"
claim 3 mismatched_mask "$(printf '%s' "$fast" | sed '/(h1 :/s/8 : Int/16 : Int/')"
claim 3 different_operand "$(printf '%s' "$fast" | sed '/(h1 :/s/x0_x/x0_y/')"
claim 3 missing_outcome "$(printf '%s' "$fast" | sed '/(h3 :/d')"
claim 3 changed_test "$(printf '%s' "$fast" | sed '/(h2 :/s/0 : Int/8 : Int/')"
claim 3 opposite "$(printf '%s' "$fast" | sed '/(h3 :/s/true/false/')"
full="$prefix
  (h3 : t1_0 = false) →
  (h4 : t2_0 = (Makoto.band (64 : Nat) false x0_x (1 : Int))) →
  (h5 : t3_0 = (decide (t2_0 = (0 : Int)))) →
  (h6 : (t3_0 = true) → (t4_0 = (0 : Int))) →
  (h7 : (t3_0 = false) → (t4_1 = (Makoto.bor (64 : Nat) false x0_x (32 : Int)))) →
  (h8 : (t3_0 = true) → (t4_2 = t4_0)) →
  (h9 : (t3_0 = false) → (t4_2 = t4_1)) →
  (h10 : t5_0 = (Makoto.bxor (64 : Nat) false x0_y t4_2)) →
  (h11 : t6_0 = (decide (t5_0 = (0 : Int)))) →
  (t6_0 = true) ↔ $predicate"
claim 0 both "$full"
claim 3 missing_gate "$(printf '%s' "$full" | sed '/(h3 :/d')"
claim 3 missing_split "$(printf '%s' "$full" | sed '/(h5 :/d')"
claim 3 missing_first "$(printf '%s' "$full" | sed '/(h6 :/d')"
claim 3 missing_second "$(printf '%s' "$full" | sed '/(h7 :/d')"
claim 3 changed_first "$(printf '%s' "$full" | sed '/(h6 :/s/0 : Int/2 : Int/')"
claim 3 changed_second "$(printf '%s' "$full" | sed '/(h7 :/s/32 : Int/16 : Int/')"
claim 3 switched_guard "$(printf '%s' "$full" | sed '/(h8 :/s/true/false/')"
claim 3 unrelated_guard "$(printf '%s' "$full" | sed '/(h9 :/s/t3_0 = false/t1_0 = true/')"
claim 3 changed_result "$(printf '%s' "$full" | sed '/(h10 :/s/bxor/bor/')"
claim 3 different_call "$(printf '%s' "$full" | sed 's/sf_zero x0_x x0_y/sf_zero x0_y x0_x/')"
claim 3 cyclic "$(printf '%s' "$full" | sed '/(h7 :/s/x0_x/t4_2/')"
defs=$(printf '%s' "$base" | sed 's/→ True/→ False/')
defs="$defs
"
claim 3 changed_fast "$fast"
defs=$(printf '%s' "$base" | sed 's/then (0 : Int)/then (1 : Int)/')
defs="$defs
"
claim 3 changed_branch "$full"
defs=$(printf '%s' "$base" | sed 's/¬//')
defs="$defs
"
claim 3 wrong_polarity "$full"
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Guarded decision controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 441b23790fa5bcae601c8aa73f43be95ea60e4f47f67821fae0556171167e7b2 ]
    grep -q '^total 2804 .* flags 2 open 217$' "$tmp/out"
    echo 'Matched the ordered list of 217 open Norito statements.'
fi
