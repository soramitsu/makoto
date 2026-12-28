#!/bin/sh
# Match the guarded predecessor, the copied byte and both callback branches to the same checked recursive equation.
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
    "$derive" archive-coverage-v144 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* advancing 1 open 0$' "$tmp/out"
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

end MakotoPkg
'
defs=$base
single="∀ (x0_origin : MakotoPkg.m_core.T_Queue) (x0_input : List Int) (x1_state : List Int) (x1_block : List Int) (x1_used : Int) (x1_i : Int) (t4_0 : Int) (t5_0 : Int) (t6_0 : Int) (x2_block : List Int) (t7_0 : Int) (t8_0 : Int) (x2_used : Int) (t9_0 : Bool) (cw18_0 : List Int) (x2_state : List Int) (x3_state : List Int) (t10_0 : Int) (t11_0 : Int) (x2_i : Int),
  (h1 : (((Makoto.Seq.len x0_origin.f_state) = (8 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (8 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_origin.f_state w0)) ∧ ((Makoto.Seq.get x0_origin.f_state w0) ≤ (4294967295 : Int)))))) ∧ ((((Makoto.Seq.len x0_origin.f_block) = (64 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (64 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_origin.f_block w0)) ∧ ((Makoto.Seq.get x0_origin.f_block w0) ≤ (255 : Int)))))) ∧ (((0 : Int) ≤ x0_origin.f_bytes) ∧ (x0_origin.f_bytes ≤ (18446744073709551615 : Int))))) →
  (h2 : ((0 : Int) ≤ (Makoto.Seq.len x0_input)) ∧ (((Makoto.Seq.len x0_input) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_input)) → (((0 : Int) ≤ (Makoto.Seq.get x0_input w0)) ∧ ((Makoto.Seq.get x0_input w0) ≤ (255 : Int))))))) →
  (h20 : x1_used = ((x0_origin.f_bytes + x1_i) % (64 : Int))) →
  (h21 : ({ f_state := x1_state, f_block := x1_block, f_bytes := x0_origin.f_bytes } : MakotoPkg.m_core.T_Queue) = (MakotoPkg.m_core.sf_fold x0_origin x0_input x1_i)) →
  (h26 : t4_0 = x1_used) →
  (h29 : t5_0 = x1_i) →
  (h30 : ((0 : Int) ≤ t5_0) ∧ (t5_0 ≤ (18446744073709551615 : Int))) →
  (h31 : t5_0 < (Makoto.Seq.len x0_input)) →
  (h32 : t6_0 = (Makoto.Seq.get x0_input t5_0)) →
  (h34 : x2_block = (Makoto.Seq.update x1_block t4_0 t6_0)) →
  (h36 : t7_0 = x1_used) →
  (h38 : t8_0 = (t7_0 + (1 : Int))) →
  (h40 : x2_used = t8_0) →
  (h42 : t9_0 = (decide (x2_used = (64 : Int)))) →
  (h46 : (t9_0 = true) → (cw18_0 = (MakotoPkg.m_core.sf_callback x1_state x2_block))) →
  (h47 : (t9_0 = true) → (x2_state = cw18_0)) →
  (h50 : (t9_0 = true) → (x3_state = x2_state)) →
  (h51 : (t9_0 = false) → (x3_state = x1_state)) →
  (h54 : t10_0 = x1_i) →
  (h56 : t11_0 = (t10_0 + (1 : Int))) →
  (h58 : x2_i = t11_0) →
  ({ f_state := x3_state, f_block := x2_block, f_bytes := x0_origin.f_bytes } : MakotoPkg.m_core.T_Queue) = (MakotoPkg.m_core.sf_fold x0_origin x0_input x2_i)"
wide="∀ (x0_origin : MakotoPkg.m_batch.T_Staged) (x0_input : List Int) (x1_state : List Int) (x1_block : List Int) (x1_used : Int) (x1_i : Int) (t5_0 : Int) (t6_0 : Int) (t7_0 : Int) (x2_block : List Int) (t8_0 : Int) (t9_0 : Int) (x2_used : Int) (t10_0 : Bool) (cw21_0 : List Int) (x2_state : List Int) (x3_state : List Int) (t11_0 : Int) (t12_0 : Int) (x2_i : Int),
  (h1 : (((Makoto.Seq.len x0_origin.f_state) = (8 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (8 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_origin.f_state w0)) ∧ ((Makoto.Seq.get x0_origin.f_state w0) ≤ (18446744073709551615 : Int)))))) ∧ ((((Makoto.Seq.len x0_origin.f_block) = (128 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (128 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_origin.f_block w0)) ∧ ((Makoto.Seq.get x0_origin.f_block w0) ≤ (255 : Int)))))) ∧ ((((0 : Int) ≤ x0_origin.f_low) ∧ (x0_origin.f_low ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ x0_origin.f_high) ∧ (x0_origin.f_high ≤ (18446744073709551615 : Int)))))) →
  (h2 : ((0 : Int) ≤ (Makoto.Seq.len x0_input)) ∧ (((Makoto.Seq.len x0_input) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_input)) → (((0 : Int) ≤ (Makoto.Seq.get x0_input w0)) ∧ ((Makoto.Seq.get x0_input w0) ≤ (255 : Int))))))) →
  (h25 : x1_used = ((x0_origin.f_low + x1_i) % (128 : Int))) →
  (h26 : ({ f_algorithm := x0_origin.f_algorithm, f_state := x1_state, f_block := x1_block, f_low := x0_origin.f_low, f_high := x0_origin.f_high } : MakotoPkg.m_batch.T_Staged) = (MakotoPkg.m_batch.sf_fold x0_origin x0_input x1_i)) →
  (h29 : t5_0 = x1_used) →
  (h32 : t6_0 = x1_i) →
  (h33 : ((0 : Int) ≤ t6_0) ∧ (t6_0 ≤ (18446744073709551615 : Int))) →
  (h34 : t6_0 < (Makoto.Seq.len x0_input)) →
  (h35 : t7_0 = (Makoto.Seq.get x0_input t6_0)) →
  (h37 : x2_block = (Makoto.Seq.update x1_block t5_0 t7_0)) →
  (h39 : t8_0 = x1_used) →
  (h41 : t9_0 = (t8_0 + (1 : Int))) →
  (h43 : x2_used = t9_0) →
  (h45 : t10_0 = (decide (x2_used = (128 : Int)))) →
  (h49 : (t10_0 = true) → (cw21_0 = (MakotoPkg.m_batch.sf_callback x1_state x2_block))) →
  (h50 : (t10_0 = true) → (x2_state = cw21_0)) →
  (h53 : (t10_0 = true) → (x3_state = x2_state)) →
  (h54 : (t10_0 = false) → (x3_state = x1_state)) →
  (h57 : t11_0 = x1_i) →
  (h59 : t12_0 = (t11_0 + (1 : Int))) →
  (h61 : x2_i = t12_0) →
  ({ f_algorithm := x0_origin.f_algorithm, f_state := x3_state, f_block := x2_block, f_low := x0_origin.f_low, f_high := x0_origin.f_high } : MakotoPkg.m_batch.T_Staged) = (MakotoPkg.m_batch.sf_fold x0_origin x0_input x2_i)"
claim 0 single "$single"
claim 0 wide "$wide"
mutate() {
    changed=$(printf '%s\n' "$2" | sed "$3")
    [ "$changed" != "$2" ] || exit 1
    claim 3 "$1" "$changed"
}
mutate domain "$single" '/(h1 /d'
mutate bytes "$wide" '/(h2 /d'
mutate cursor "$single" '/(h20 /s/64/65/'
mutate count "$wide" '/(h25 /s/f_low/f_high/'
mutate unfold "$wide" '/(h26 /s/sf_fold/sf_other/'
mutate previous "$single" '/(h21 /d'
mutate target "$wide" '/(h29 /s/x1_used/x1_i/'
mutate pointer "$single" '/(h29 /s/x1_i/x1_used/'
mutate negative "$wide" '/(h33 /d'
mutate overrun "$single" '/(h31 /s/</≤/'
mutate omitted "$single" '/(h31 /d'
mutate input "$wide" '/(h35 /s/x0_input/x1_block/'
mutate index "$single" '/(h34 /s/t4_0/t5_0/'
mutate offset "$wide" '/(h39 /d'
mutate increment "$single" '/(h38 /s/(1 : Int)/(2 : Int)/'
mutate stale "$wide" '/(h43 /d'
mutate condition "$single" '/(h42 /s/64/63/'
mutate callback "$single" '/(h46 /s/sf_callback/sf_other/'
mutate data "$wide" '/(h49 /s/x2_block/x1_block/'
mutate propagated "$single" '/(h47 /d'
mutate branch "$wide" '/(h53 /s/true/false/'
mutate fallback "$single" '/(h51 /d'
mutate compute "$wide" '/(h57 /d'
mutate shifted "$single" '/(h56 /s/(1 : Int)/(0 : Int)/'
mutate next "$wide" '/(h61 /d'
mutate mode "$wide" "\$s/f_high := x0_origin.f_high/f_high := x0_origin.f_low/"
mutate result "$single" "\$s/x3_state/x1_state/"
mutate typed "$wide" 's/cw21_0 : List Int/cw21_0 : Int/'
mutate boolean "$single" 's/t9_0 : Bool/t9_0 : Int/'
bad_schema() {
    defs=$(printf '%s\n' "$base" | sed "$3")
    defs="$defs
"
    [ "$defs" != "$base" ] || exit 1
    claim 3 "$1" "$2"
    defs=$base
}
bad_schema stride "$single" 's/x0_n - (1/x0_n - (2/'
bad_schema align "$wide" 's/f_low + x0_n/f_high + x0_n/'
bad_schema select "$single" 's/(63 : Int)/(64 : Int)/'
bad_schema args "$wide" 's/callback b3_prev.f_state b5_block/callback b3_prev.f_state b3_prev.f_block/'
bad_schema unchanged "$single" 's/else b3_prev.f_state/else b3_prev.f_block/'
bad_schema alias "$wide" 's/b6_state/b5_block/g'
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Successor state controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = b20e3ed7ffdfbc78fafb3d6cd919d9b665e49a278a9a55e4758f37ad55c66ec8 ]
    grep -q '^total 2804 .* advancing 2 open 20$' "$tmp/out"
    echo 'Matched the ordered list of 20 open Norito statements.'
fi
