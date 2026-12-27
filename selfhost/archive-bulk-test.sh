#!/bin/sh
# Check full blocks, short tails and guarded block transfers.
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
    "$derive" archive-coverage-v65 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* bulk 1 open 0$' "$tmp/out"
    else
        # Shorter instances may also close using earlier arithmetic rules.
        grep -q '^total 1 .* open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

def m_bytes.sf_check (x0_word : Int) (x0_carry : Int) : Prop :=
  x0_word = x0_carry

def m_bytes.sf_chunk (x0_list : List Int) (x0_index : Int) : Int :=
  Makoto.bor (64 : Nat) false (Makoto.bor (64 : Nat) false (Makoto.bor (64 : Nat) false (Makoto.bor (64 : Nat) false (Makoto.bor (64 : Nat) false (Makoto.bor (64 : Nat) false (Makoto.bor (64 : Nat) false (Makoto.Seq.get x0_list x0_index) (((Makoto.Seq.get x0_list (x0_index + (1 : Int))) * (256 : Int)) % (18446744073709551616 : Int))) (((Makoto.Seq.get x0_list (x0_index + (2 : Int))) * (65536 : Int)) % (18446744073709551616 : Int))) (((Makoto.Seq.get x0_list (x0_index + (3 : Int))) * (16777216 : Int)) % (18446744073709551616 : Int))) (((Makoto.Seq.get x0_list (x0_index + (4 : Int))) * (4294967296 : Int)) % (18446744073709551616 : Int))) (((Makoto.Seq.get x0_list (x0_index + (5 : Int))) * (1099511627776 : Int)) % (18446744073709551616 : Int))) (((Makoto.Seq.get x0_list (x0_index + (6 : Int))) * (281474976710656 : Int)) % (18446744073709551616 : Int))) (((Makoto.Seq.get x0_list (x0_index + (7 : Int))) * (72057594037927936 : Int)) % (18446744073709551616 : Int))

def m_bytes.sf_suffix (x0_list : List Int) (x0_index : Int) (x0_end : Int) : Int :=
  @dite Int ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_list)) → (((0 : Int) ≤ (Makoto.Seq.get x0_list w0)) ∧ ((Makoto.Seq.get x0_list w0) ≤ (255 : Int))))) ∧ (((0 : Int) ≤ x0_index) ∧ ((x0_index ≤ x0_end) ∧ (x0_end ≤ (Makoto.Seq.len x0_list))))) (Classical.propDecidable _) (fun g0 => if c1 : x0_index = x0_end then (0 : Int) else (Makoto.bor (64 : Nat) false (((MakotoPkg.m_bytes.sf_suffix x0_list (x0_index + (1 : Int)) x0_end) * (256 : Int)) % (18446744073709551616 : Int)) (Makoto.Seq.get x0_list x0_index))) (fun g0 => (0 : Int))
termination_by ((x0_end - x0_index) + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_bytes.sf_chunks (x0_list : List Int) (x0_index : Int) (x0_end : Int) (x0_previous : Int) : Prop :=
  @dite Prop (((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_list)) → (((0 : Int) ≤ (Makoto.Seq.get x0_list w0)) ∧ ((Makoto.Seq.get x0_list w0) ≤ (255 : Int))))) ∧ (((0 : Int) ≤ x0_previous) ∧ (x0_previous ≤ (18446744073709551615 : Int)))) ∧ (((0 : Int) ≤ x0_index) ∧ ((x0_index ≤ x0_end) ∧ (x0_end ≤ (Makoto.Seq.len x0_list))))) (Classical.propDecidable _) (fun g0 => if c1 : (x0_end - x0_index) < (8 : Int) then (MakotoPkg.m_bytes.sf_check (MakotoPkg.m_bytes.sf_suffix x0_list x0_index x0_end) x0_previous) else (let b4_word : Int := MakotoPkg.m_bytes.sf_chunk x0_list x0_index; @dite Prop (MakotoPkg.m_bytes.sf_check b4_word x0_previous) (Classical.propDecidable _) (fun c2 => MakotoPkg.m_bytes.sf_chunks x0_list (x0_index + (8 : Int)) x0_end b4_word) (fun c2 => False))) (fun g0 => False)
termination_by ((x0_end - x0_index) + (1 : Int)).toNat
decreasing_by makoto_decreasing

end MakotoPkg
'
defs=$base
word='(Makoto.bor (64 : Nat) false (Makoto.bor (64 : Nat) false (Makoto.bor (64 : Nat) false (Makoto.bor (64 : Nat) false (Makoto.bor (64 : Nat) false (Makoto.bor (64 : Nat) false (Makoto.bor (64 : Nat) false (Makoto.Seq.get x0_s x0_p) (((Makoto.Seq.get x0_s (x0_p + (1 : Int))) * (256 : Int)) % (18446744073709551616 : Int))) (((Makoto.Seq.get x0_s (x0_p + (2 : Int))) * (65536 : Int)) % (18446744073709551616 : Int))) (((Makoto.Seq.get x0_s (x0_p + (3 : Int))) * (16777216 : Int)) % (18446744073709551616 : Int))) (((Makoto.Seq.get x0_s (x0_p + (4 : Int))) * (4294967296 : Int)) % (18446744073709551616 : Int))) (((Makoto.Seq.get x0_s (x0_p + (5 : Int))) * (1099511627776 : Int)) % (18446744073709551616 : Int))) (((Makoto.Seq.get x0_s (x0_p + (6 : Int))) * (281474976710656 : Int)) % (18446744073709551616 : Int))) (((Makoto.Seq.get x0_s (x0_p + (7 : Int))) * (72057594037927936 : Int)) % (18446744073709551616 : Int)))'
vars='∀ (x0_s : List Int) (x0_a : Int) (x0_n : Int) (x0_p : Int) (x0_v : Int) (x0_w : Int) (x0_i : Int) (x0_j : Int) (x0_next : Int) (x0_c : Int) (x0_last : Int) (cr3 : Bool) (x0_ans : Bool) (x0_bad : Bool),'
first='(MakotoPkg.m_bytes.sf_chunks x0_s x0_a x0_n (0 : Int))'
prefix="$vars
  (h1 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_s)) → (((0 : Int) ≤ (Makoto.Seq.get x0_s w0)) ∧ ((Makoto.Seq.get x0_s w0) ≤ (255 : Int))))) →
  (h2 : $first ↔ (MakotoPkg.m_bytes.sf_chunks x0_s x0_p x0_n x0_c)) →
  (h3 : (((0 : Int) ≤ x0_p) ∧ (x0_p ≤ x0_n)) ∧ (x0_n ≤ (Makoto.Seq.len x0_s))) →
  (h4 : ((0 : Int) ≤ x0_c) ∧ (x0_c ≤ (18446744073709551615 : Int))) →"
full="$prefix
  (h5 : x0_v = $word) →
  (h6 : x0_w = x0_v) →
  (h7 : (cr3 = true) ↔ (MakotoPkg.m_bytes.sf_check x0_w x0_c)) →
  (h8 : x0_ans = cr3) →
  (h9 : x0_bad = (!x0_ans)) →
  (h10 : (x0_n - x0_p) ≥ (8 : Int)) →"
move="$full
  (h11 : x0_bad = false) →
  (h12 : x0_last = x0_w) →
  (h13 : x0_next = (x0_p + (8 : Int))) →
  $first ↔ (MakotoPkg.m_bytes.sf_chunks x0_s x0_next x0_n x0_last)"
claim 0 consume "$move"
claim 3 lost_domain "$(printf '%s' "$move" | sed '/(h1 :/d')"
claim 3 previous_missing "$(printf '%s' "$move" | sed '/(h2 :/d')"
claim 3 wrong_weight "$(printf '%s' "$move" | sed '/(h5 :/s/65536 : Int/65535 : Int/')"
claim 3 wrong_argument "$(printf '%s' "$move" | sed '/(h7 :/s/x0_c/x0_i/')"
claim 3 wrong_carry "$(printf '%s' "$move" | sed '/(h12 :/s/x0_w/x0_c/')"
claim 3 wrong_step "$(printf '%s' "$move" | sed '/(h13 :/s/8 : Int/7 : Int/')"
claim 3 short "$(printf '%s' "$move" | sed '/(h10 :/s/8 : Int/7 : Int/')"
premise='((x0_a ≤ x0_n) ∧ (x0_n ≤ (Makoto.Seq.len x0_s)))'
stop="$full
  (h11 : x0_bad = true) →
  $premise → ((false = true) ↔ $first)"
claim 0 stop "$stop"
claim 3 accepted "$(printf '%s' "$stop" | sed '/(h11 :/s/true/false/')"
claim 3 sign "$(printf '%s' "$stop" | sed '/(h9 :/s/(!x0_ans)/x0_ans/')"
tail="$prefix
  (h5 : x0_w = (MakotoPkg.m_bytes.sf_suffix x0_s (x0_p + x0_i) x0_n)) →"
last="$tail
  (h6 : (x0_n - x0_p) < (8 : Int)) →
  (h7 : (cr3 = true) ↔ (MakotoPkg.m_bytes.sf_check x0_w x0_c)) →
  (h8 : x0_ans = cr3) →
  (h9 : x0_i = (0 : Int)) →
  $premise → ((x0_ans = true) ↔ $first)"
claim 0 tail "$last"
claim 3 index "$(printf '%s' "$last" | sed '/(h9 :/s/0 : Int/1 : Int/')"
claim 3 result "$(printf '%s' "$last" | sed '/(h8 :/d')"
claim 3 full_block "$(printf '%s' "$last" | sed '/(h6 :/s/8 : Int/9 : Int/')"
step="$tail
  (h6 : x0_i = (x0_j + (1 : Int))) →
  (h7 : ((0 : Int) ≤ x0_j) ∧ ((x0_p + x0_j) < x0_n)) →
  (h8 : x0_v = (Makoto.bor (64 : Nat) false ((x0_w * (256 : Int)) % (18446744073709551616 : Int)) (Makoto.Seq.get x0_s (x0_p + x0_j)))) →
  x0_v = (MakotoPkg.m_bytes.sf_suffix x0_s (x0_p + x0_j) x0_n)"
claim 0 previous "$step"
claim 3 low_mask "$(printf '%s' "$step" | sed '/(h8 :/s/256 : Int/128 : Int/')"
claim 3 missing_entry "$(printf '%s' "$step" | sed '/(h5 :/d')"
claim 3 extra_index "$(printf '%s' "$step" | sed '/(h6 :/s/1 : Int/2 : Int/')"
claim 3 out_of_bounds "$(printf '%s' "$step" | sed '/(h7 :/s/</≤/')"
defs=$(printf '%s' "$base" | sed 's/if c1 : (x0_end - x0_index) < (8 : Int)/if c1 : (x0_end - x0_index) < (7 : Int)/')
defs="$defs
"
claim 3 changed_scan "$last"
defs=$(printf '%s' "$base" | sed 's/(65536 : Int)/(255 : Int)/')
defs="$defs
"
claim 3 changed_word "$move"
defs=$(printf '%s' "$base" | sed 's/(x0_index + (1 : Int)) x0_end/(x0_index + (2 : Int)) x0_end/')
defs="$defs
"
claim 3 changed_padding "$step"
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Block transfer controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 4a716625617f5f9ecbdfdf2a0a8995eba3517ccc87098ecbf986d24c9ddcc5a7 ]
    grep -q '^total 2804 .* bulk 4 open 219$' "$tmp/out"
    echo 'Matched the ordered list of 219 open Norito statements.'
fi
