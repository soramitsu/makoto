#!/bin/sh
# Link the exit comparison to the exact prefix, updated lists and both carry arms of the returned record.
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
    "$derive" archive-coverage-v148 "$1" "$2" >"$tmp/out" || code=$?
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
    else
        grep -q '^total 1 .* consumed 1 open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

structure m_core.T_Queue where
  f_state : List Int
  f_block : List Int
  f_bytes : Int
deriving DecidableEq

inductive m_batch.T_Mode where
  | v_Default | v_Other | v_Other_224 | v_Other_256
deriving DecidableEq

structure m_batch.T_Staged where
  f_algorithm : MakotoPkg.m_batch.T_Mode
  f_state : List Int
  f_block : List Int
  f_low : Int
  f_high : Int
deriving DecidableEq

def m_core.sf_callback (x0_seed : List Int) (x0_block : List Int) : List Int :=
  x0_seed

def m_core.sf_fold (x0_origin : MakotoPkg.m_core.T_Queue) (x0_input : List Int) (x0_n : Int) : MakotoPkg.m_core.T_Queue :=
  @dite MakotoPkg.m_core.T_Queue ((((((Makoto.Seq.len x0_origin.f_state) = (8 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (8 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_origin.f_state w0)) ∧ ((Makoto.Seq.get x0_origin.f_state w0) ≤ (4294967295 : Int)))))) ∧ ((((Makoto.Seq.len x0_origin.f_block) = (64 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (64 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_origin.f_block w0)) ∧ ((Makoto.Seq.get x0_origin.f_block w0) ≤ (255 : Int)))))) ∧ (((0 : Int) ≤ x0_origin.f_bytes) ∧ (x0_origin.f_bytes ≤ (18446744073709551615 : Int))))) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_input)) → (((0 : Int) ≤ (Makoto.Seq.get x0_input w0)) ∧ ((Makoto.Seq.get x0_input w0) ≤ (255 : Int)))))) ∧ (((0 : Int) ≤ x0_n) ∧ (x0_n ≤ (Makoto.Seq.len x0_input)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_n = (0 : Int) then x0_origin else (let b3_prev : MakotoPkg.m_core.T_Queue := MakotoPkg.m_core.sf_fold x0_origin x0_input (x0_n - (1 : Int)); let b4_used : Int := ((x0_origin.f_bytes + x0_n) - (1 : Int)) % (64 : Int); let b5_block : List Int := Makoto.Seq.update b3_prev.f_block b4_used (Makoto.Seq.get x0_input (x0_n - (1 : Int))); let b6_state : List Int := if c2 : b4_used = (63 : Int) then (MakotoPkg.m_core.sf_callback b3_prev.f_state b5_block) else b3_prev.f_state; ({ f_state := b6_state, f_block := b5_block, f_bytes := x0_origin.f_bytes } : MakotoPkg.m_core.T_Queue))) (fun g0 => ({ f_state := ([] : List Int), f_block := ([] : List Int), f_bytes := (0 : Int) } : MakotoPkg.m_core.T_Queue))
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_batch.sf_callback (x0_seed : List Int) (x0_block : List Int) : List Int :=
  x0_seed

def m_batch.sf_fold (x0_origin : MakotoPkg.m_batch.T_Staged) (x0_input : List Int) (x0_n : Int) : MakotoPkg.m_batch.T_Staged :=
  @dite MakotoPkg.m_batch.T_Staged ((((((Makoto.Seq.len x0_origin.f_state) = (8 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (8 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_origin.f_state w0)) ∧ ((Makoto.Seq.get x0_origin.f_state w0) ≤ (18446744073709551615 : Int)))))) ∧ ((((Makoto.Seq.len x0_origin.f_block) = (128 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (128 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_origin.f_block w0)) ∧ ((Makoto.Seq.get x0_origin.f_block w0) ≤ (255 : Int)))))) ∧ ((((0 : Int) ≤ x0_origin.f_low) ∧ (x0_origin.f_low ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ x0_origin.f_high) ∧ (x0_origin.f_high ≤ (18446744073709551615 : Int)))))) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_input)) → (((0 : Int) ≤ (Makoto.Seq.get x0_input w0)) ∧ ((Makoto.Seq.get x0_input w0) ≤ (255 : Int)))))) ∧ (((0 : Int) ≤ x0_n) ∧ (x0_n ≤ (Makoto.Seq.len x0_input)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_n = (0 : Int) then x0_origin else (let b3_prev : MakotoPkg.m_batch.T_Staged := MakotoPkg.m_batch.sf_fold x0_origin x0_input (x0_n - (1 : Int)); let b4_used : Int := ((x0_origin.f_low + x0_n) - (1 : Int)) % (128 : Int); let b5_block : List Int := Makoto.Seq.update b3_prev.f_block b4_used (Makoto.Seq.get x0_input (x0_n - (1 : Int))); let b6_state : List Int := if c2 : b4_used = (127 : Int) then (MakotoPkg.m_batch.sf_callback b3_prev.f_state b5_block) else b3_prev.f_state; ({ f_algorithm := x0_origin.f_algorithm, f_state := b6_state, f_block := b5_block, f_low := x0_origin.f_low, f_high := x0_origin.f_high } : MakotoPkg.m_batch.T_Staged))) (fun g0 => ({ f_algorithm := MakotoPkg.m_batch.T_Mode.v_Default, f_state := ([] : List Int), f_block := ([] : List Int), f_low := (0 : Int), f_high := (0 : Int) } : MakotoPkg.m_batch.T_Staged))
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_batch.sf_take (x0_origin : MakotoPkg.m_batch.T_Staged) (x0_input : List Int) (x0_n : Int) : MakotoPkg.m_batch.T_Staged :=
  ({ f_algorithm := x0_origin.f_algorithm, f_state := (MakotoPkg.m_batch.sf_fold x0_origin x0_input x0_n).f_state, f_block := (MakotoPkg.m_batch.sf_fold x0_origin x0_input x0_n).f_block, f_low := (x0_origin.f_low + (x0_n % (18446744073709551616 : Int))) % (18446744073709551616 : Int), f_high := if ((x0_origin.f_low + (x0_n % (18446744073709551616 : Int))) % (18446744073709551616 : Int)) < x0_origin.f_low then ((x0_origin.f_high + (1 : Int)) % (18446744073709551616 : Int)) else x0_origin.f_high } : MakotoPkg.m_batch.T_Staged)

def m_core.sf_add (x0_origin : MakotoPkg.m_core.T_Queue) (x0_input : List Int) : MakotoPkg.m_core.T_Queue :=
  ({ f_state := (MakotoPkg.m_core.sf_fold x0_origin x0_input (Makoto.Seq.len x0_input)).f_state, f_block := (MakotoPkg.m_core.sf_fold x0_origin x0_input (Makoto.Seq.len x0_input)).f_block, f_bytes := (x0_origin.f_bytes + ((Makoto.Seq.len x0_input) % (18446744073709551616 : Int))) % (18446744073709551616 : Int) } : MakotoPkg.m_core.T_Queue)

end MakotoPkg
'
defs=$base
single="∀ (x0_origin : MakotoPkg.m_core.T_Queue) (x0_input : List Int) (x1_state : List Int) (x1_block : List Int) (x1_used : Int) (x1_i : Int) (t2_0 : Int) (t3_0 : Bool) (x1_ctx : MakotoPkg.m_core.T_Queue) (x2_ctx : MakotoPkg.m_core.T_Queue) (t12_0 : Int) (t13_0 : Int) (t14_0 : Int) (t15_0 : Int) (x3_ctx : MakotoPkg.m_core.T_Queue),
  (h19 : (x1_i ≤ (Makoto.Seq.len x0_input)) ∧ (x1_used < (64 : Int))) →
  (h21 : ({ f_state := x1_state, f_block := x1_block, f_bytes := x0_origin.f_bytes } : MakotoPkg.m_core.T_Queue) = (MakotoPkg.m_core.sf_fold x0_origin x0_input x1_i)) →
  (h22 : t2_0 = (Makoto.Seq.len x0_input)) →
  (h24 : t3_0 = (decide (x1_i < t2_0))) →
  (h25 : t3_0 = false) →
  (h26 : x1_ctx = ({ x0_origin with f_state := x1_state })) →
  (h28 : x2_ctx = ({ x1_ctx with f_block := x1_block })) →
  (h30 : t12_0 = x2_ctx.f_bytes) →
  (h32 : t13_0 = (Makoto.Seq.len x0_input)) →
  (h34 : t14_0 = t13_0) →
  (h36 : t15_0 = ((t12_0 + t14_0) % (18446744073709551616 : Int))) →
  (h38 : x3_ctx = ({ x2_ctx with f_bytes := t15_0 })) →
  x3_ctx = (MakotoPkg.m_core.sf_add x0_origin x0_input)"
wide="∀ (x0_origin : MakotoPkg.m_batch.T_Staged) (x0_input : List Int) (x0_length : Int) (x1_state : List Int) (x1_block : List Int) (x1_used : Int) (x1_i : Int) (t4_0 : Bool) (x1_ctx : MakotoPkg.m_batch.T_Staged) (x2_ctx : MakotoPkg.m_batch.T_Staged) (t13_0 : Int) (t14_0 : Int) (x0_next : Int) (t15_0 : Int) (t16_0 : Bool) (t17_0 : Int) (t18_0 : Int) (x3_ctx : MakotoPkg.m_batch.T_Staged) (x4_ctx : MakotoPkg.m_batch.T_Staged) (x5_ctx : MakotoPkg.m_batch.T_Staged),
  (h24 : (x1_i ≤ x0_length) ∧ (x1_used < (128 : Int))) →
  (h26 : ({ f_algorithm := x0_origin.f_algorithm, f_state := x1_state, f_block := x1_block, f_low := x0_origin.f_low, f_high := x0_origin.f_high } : MakotoPkg.m_batch.T_Staged) = (MakotoPkg.m_batch.sf_fold x0_origin x0_input x1_i)) →
  (h27 : t4_0 = (decide (x1_i < x0_length))) →
  (h28 : t4_0 = false) →
  (h29 : x1_ctx = ({ x0_origin with f_state := x1_state })) →
  (h31 : x2_ctx = ({ x1_ctx with f_block := x1_block })) →
  (h33 : t13_0 = x2_ctx.f_low) →
  (h35 : t14_0 = x0_length) →
  (h37 : x0_next = ((t13_0 + t14_0) % (18446744073709551616 : Int))) →
  (h39 : t15_0 = x2_ctx.f_low) →
  (h41 : t16_0 = (decide (x0_next < t15_0))) →
  (h43 : (t16_0 = true) → (t17_0 = x2_ctx.f_high)) →
  (h45 : (t16_0 = true) → (t18_0 = ((t17_0 + (1 : Int)) % (18446744073709551616 : Int)))) →
  (h47 : (t16_0 = true) → (x3_ctx = ({ x2_ctx with f_high := t18_0 }))) →
  (h49 : (t16_0 = true) → (x4_ctx = x3_ctx)) →
  (h50 : (t16_0 = false) → (x4_ctx = x2_ctx)) →
  (h51 : x5_ctx = ({ x4_ctx with f_low := x0_next })) →
  (true = true) → (x5_ctx = (MakotoPkg.m_batch.sf_take x0_origin x0_input x0_length))"
claim 0 single "$single"
claim 0 wide "$wide"
mutate() {
    changed=$(printf '%s\n' "$2" | sed "$3")
    [ "$changed" != "$2" ] || exit 1
    claim 3 "$1" "$changed"
}
mutate limit "$single" '/(h19 /d'
mutate pointer "$wide" '/(h24 /s/≤/≥/'
mutate equal "$wide" '/(h26 /s/sf_fold/sf_other/'
mutate length "$single" '/(h22 /s/x0_input/x1_state/'
mutate comparison "$single" '/(h24 /s/</>/'
mutate exit "$wide" '/(h28 /s/false/true/'
mutate state "$single" '/(h26 /s/x1_state/x1_block/'
mutate previous "$wide" '/(h31 /s/x1_ctx/x0_origin/'
mutate counter "$single" '/(h30 /d'
mutate step "$single" '/(h32 /s/x0_input/x1_block/'
mutate copy "$single" '/(h34 /d'
mutate wrap "$wide" '/(h37 /s/18446744073709551616/18446744073709551615/'
mutate stale "$wide" '/(h39 /s/f_low/f_high/'
mutate gate "$wide" '/(h41 /s/</≤/'
mutate old "$wide" '/(h43 /s/f_high/f_low/'
mutate carry "$wide" '/(h45 /s/(1 : Int)/(0 : Int)/'
mutate set "$wide" '/(h47 /s/f_high/f_low/'
mutate saved "$wide" '/(h49 /s/x3_ctx/x2_ctx/'
mutate unchanged "$wide" '/(h50 /d'
mutate update "$wide" '/(h51 /s/x4_ctx/x2_ctx/'
mutate final "$single" '/(h38 /s/x2_ctx/x1_ctx/'
mutate prefix "$wide" "\$s/x0_length/x1_used/"
mutate result "$single" "\$s/x3_ctx/x2_ctx/"
mutate typed "$single" 's/x1_state : List Int/x1_state : Int/'
mutate guard "$wide" 's/t16_0 : Bool/t16_0 : Int/'
bad_schema() {
    defs=$(printf '%s\n' "$base" | sed "$3")
    defs="$defs
"
    [ "$defs" != "$base" ] || exit 1
    claim 3 "$1" "$2"
    defs=$base
}
bad_schema operands "$single" 's/Seq.len x0_input) %/Seq.len x0_origin.f_block) %/'
bad_schema short "$single" 's/fold x0_origin x0_input (Makoto.Seq.len x0_input)/fold x0_origin x0_input (0 : Int)/'
bad_schema value "$wide" 's/f_high + (1/f_high + (2/'
bad_schema operator "$wide" 's/< x0_origin.f_low/≤ x0_origin.f_low/'
bad_schema projection "$wide" 's/).f_state, f_block/).f_block, f_block/'
bad_schema type "$wide" 's/f_low : Int/f_low : Bool/'
bad_schema alias "$single" 's/x0_origin/x0_input/g'
bad_schema absent "$wide" 's/sf_take/sf_other/'
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Loop completion controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 8559155aa40cacd3fa4d3ebce876cbd50defcd76e01b8c445491cb5ec172e7ca ]
    grep -q '^total 2804 .* consumed 2 open 11$' "$tmp/out"
    echo 'Matched the ordered list of 11 open Norito statements.'
fi
