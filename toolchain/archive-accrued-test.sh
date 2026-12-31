#!/bin/sh
# Verify the returned list bounds and both counter alternatives after an indexed prefix or the full input list.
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
    "$derive" archive-coverage-v147 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* accrued 1 open 0$' "$tmp/out"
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
  ([(Makoto.Seq.get x0_seed (0 : Int)) % (4294967296 : Int), (Makoto.Seq.get x0_seed (1 : Int)) % (4294967296 : Int), (Makoto.Seq.get x0_seed (2 : Int)) % (4294967296 : Int), (Makoto.Seq.get x0_seed (3 : Int)) % (4294967296 : Int), (Makoto.Seq.get x0_seed (4 : Int)) % (4294967296 : Int), (Makoto.Seq.get x0_seed (5 : Int)) % (4294967296 : Int), (Makoto.Seq.get x0_seed (6 : Int)) % (4294967296 : Int), (Makoto.Seq.get x0_seed (7 : Int)) % (4294967296 : Int)] : List Int)

def m_core.sf_fold (x0_origin : MakotoPkg.m_core.T_Queue) (x0_input : List Int) (x0_n : Int) : MakotoPkg.m_core.T_Queue :=
  @dite MakotoPkg.m_core.T_Queue ((((((Makoto.Seq.len x0_origin.f_state) = (8 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (8 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_origin.f_state w0)) ∧ ((Makoto.Seq.get x0_origin.f_state w0) ≤ (4294967295 : Int)))))) ∧ ((((Makoto.Seq.len x0_origin.f_block) = (64 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (64 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_origin.f_block w0)) ∧ ((Makoto.Seq.get x0_origin.f_block w0) ≤ (255 : Int)))))) ∧ (((0 : Int) ≤ x0_origin.f_bytes) ∧ (x0_origin.f_bytes ≤ (18446744073709551615 : Int))))) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_input)) → (((0 : Int) ≤ (Makoto.Seq.get x0_input w0)) ∧ ((Makoto.Seq.get x0_input w0) ≤ (255 : Int)))))) ∧ (((0 : Int) ≤ x0_n) ∧ (x0_n ≤ (Makoto.Seq.len x0_input)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_n = (0 : Int) then x0_origin else (let b3_prev : MakotoPkg.m_core.T_Queue := MakotoPkg.m_core.sf_fold x0_origin x0_input (x0_n - (1 : Int)); let b4_used : Int := ((x0_origin.f_bytes + x0_n) - (1 : Int)) % (64 : Int); let b5_block : List Int := Makoto.Seq.update b3_prev.f_block b4_used (Makoto.Seq.get x0_input (x0_n - (1 : Int))); let b6_state : List Int := if c2 : b4_used = (63 : Int) then (MakotoPkg.m_core.sf_callback b3_prev.f_state b5_block) else b3_prev.f_state; ({ f_state := b6_state, f_block := b5_block, f_bytes := x0_origin.f_bytes } : MakotoPkg.m_core.T_Queue))) (fun g0 => ({ f_state := ([] : List Int), f_block := ([] : List Int), f_bytes := (0 : Int) } : MakotoPkg.m_core.T_Queue))
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_batch.sf_callback (x0_seed : List Int) (x0_block : List Int) : List Int :=
  ([(Makoto.Seq.get x0_seed (0 : Int)) % (18446744073709551616 : Int), (Makoto.Seq.get x0_seed (1 : Int)) % (18446744073709551616 : Int), (Makoto.Seq.get x0_seed (2 : Int)) % (18446744073709551616 : Int), (Makoto.Seq.get x0_seed (3 : Int)) % (18446744073709551616 : Int), (Makoto.Seq.get x0_seed (4 : Int)) % (18446744073709551616 : Int), (Makoto.Seq.get x0_seed (5 : Int)) % (18446744073709551616 : Int), (Makoto.Seq.get x0_seed (6 : Int)) % (18446744073709551616 : Int), (Makoto.Seq.get x0_seed (7 : Int)) % (18446744073709551616 : Int)] : List Int)

def m_batch.sf_fold (x0_origin : MakotoPkg.m_batch.T_Staged) (x0_input : List Int) (x0_n : Int) : MakotoPkg.m_batch.T_Staged :=
  @dite MakotoPkg.m_batch.T_Staged ((((((Makoto.Seq.len x0_origin.f_state) = (8 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (8 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_origin.f_state w0)) ∧ ((Makoto.Seq.get x0_origin.f_state w0) ≤ (18446744073709551615 : Int)))))) ∧ ((((Makoto.Seq.len x0_origin.f_block) = (128 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (128 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_origin.f_block w0)) ∧ ((Makoto.Seq.get x0_origin.f_block w0) ≤ (255 : Int)))))) ∧ ((((0 : Int) ≤ x0_origin.f_low) ∧ (x0_origin.f_low ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ x0_origin.f_high) ∧ (x0_origin.f_high ≤ (18446744073709551615 : Int)))))) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_input)) → (((0 : Int) ≤ (Makoto.Seq.get x0_input w0)) ∧ ((Makoto.Seq.get x0_input w0) ≤ (255 : Int)))))) ∧ (((0 : Int) ≤ x0_n) ∧ (x0_n ≤ (Makoto.Seq.len x0_input)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_n = (0 : Int) then x0_origin else (let b3_prev : MakotoPkg.m_batch.T_Staged := MakotoPkg.m_batch.sf_fold x0_origin x0_input (x0_n - (1 : Int)); let b4_used : Int := ((x0_origin.f_low + x0_n) - (1 : Int)) % (128 : Int); let b5_block : List Int := Makoto.Seq.update b3_prev.f_block b4_used (Makoto.Seq.get x0_input (x0_n - (1 : Int))); let b6_state : List Int := if c2 : b4_used = (127 : Int) then (MakotoPkg.m_batch.sf_callback b3_prev.f_state b5_block) else b3_prev.f_state; ({ f_algorithm := x0_origin.f_algorithm, f_state := b6_state, f_block := b5_block, f_low := x0_origin.f_low, f_high := x0_origin.f_high } : MakotoPkg.m_batch.T_Staged))) (fun g0 => ({ f_algorithm := MakotoPkg.m_batch.T_Mode.v_Default, f_state := ([] : List Int), f_block := ([] : List Int), f_low := (0 : Int), f_high := (0 : Int) } : MakotoPkg.m_batch.T_Staged))
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_batch.sf_take (x0_origin : MakotoPkg.m_batch.T_Staged) (x0_input : List Int) (x0_n : Int) : MakotoPkg.m_batch.T_Staged :=
  ({ f_algorithm := x0_origin.f_algorithm, f_state := (MakotoPkg.m_batch.sf_fold x0_origin x0_input x0_n).f_state, f_block := (MakotoPkg.m_batch.sf_fold x0_origin x0_input x0_n).f_block, f_low := (x0_origin.f_low + (x0_n % (18446744073709551616 : Int))) % (18446744073709551616 : Int), f_high := if ((x0_origin.f_low + (x0_n % (18446744073709551616 : Int))) % (18446744073709551616 : Int)) < x0_origin.f_low then ((x0_origin.f_high + (1 : Int)) % (18446744073709551616 : Int)) else x0_origin.f_high } : MakotoPkg.m_batch.T_Staged)

end MakotoPkg
'
defs=$base
single="∀ (x0_origin : MakotoPkg.m_core.T_Queue) (x0_input : List Int),
  (h1 : (((Makoto.Seq.len x0_origin.f_state) = (8 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (8 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_origin.f_state w0)) ∧ ((Makoto.Seq.get x0_origin.f_state w0) ≤ (4294967295 : Int)))))) ∧ ((((Makoto.Seq.len x0_origin.f_block) = (64 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (64 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_origin.f_block w0)) ∧ ((Makoto.Seq.get x0_origin.f_block w0) ≤ (255 : Int)))))) ∧ (((0 : Int) ≤ x0_origin.f_bytes) ∧ (x0_origin.f_bytes ≤ (18446744073709551615 : Int))))) →
  (h2 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_input)) → (((0 : Int) ≤ (Makoto.Seq.get x0_input w0)) ∧ ((Makoto.Seq.get x0_input w0) ≤ (255 : Int))))) →
  (((Makoto.Seq.len (({ f_state := (MakotoPkg.m_core.sf_fold x0_origin x0_input (Makoto.Seq.len x0_input)).f_state, f_block := (MakotoPkg.m_core.sf_fold x0_origin x0_input (Makoto.Seq.len x0_input)).f_block, f_bytes := (x0_origin.f_bytes + ((Makoto.Seq.len x0_input) % (18446744073709551616 : Int))) % (18446744073709551616 : Int) } : MakotoPkg.m_core.T_Queue).f_state)) = (8 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (8 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get (({ f_state := (MakotoPkg.m_core.sf_fold x0_origin x0_input (Makoto.Seq.len x0_input)).f_state, f_block := (MakotoPkg.m_core.sf_fold x0_origin x0_input (Makoto.Seq.len x0_input)).f_block, f_bytes := (x0_origin.f_bytes + ((Makoto.Seq.len x0_input) % (18446744073709551616 : Int))) % (18446744073709551616 : Int) } : MakotoPkg.m_core.T_Queue).f_state) w0)) ∧ ((Makoto.Seq.get (({ f_state := (MakotoPkg.m_core.sf_fold x0_origin x0_input (Makoto.Seq.len x0_input)).f_state, f_block := (MakotoPkg.m_core.sf_fold x0_origin x0_input (Makoto.Seq.len x0_input)).f_block, f_bytes := (x0_origin.f_bytes + ((Makoto.Seq.len x0_input) % (18446744073709551616 : Int))) % (18446744073709551616 : Int) } : MakotoPkg.m_core.T_Queue).f_state) w0) ≤ (4294967295 : Int)))))) ∧ ((((Makoto.Seq.len (({ f_state := (MakotoPkg.m_core.sf_fold x0_origin x0_input (Makoto.Seq.len x0_input)).f_state, f_block := (MakotoPkg.m_core.sf_fold x0_origin x0_input (Makoto.Seq.len x0_input)).f_block, f_bytes := (x0_origin.f_bytes + ((Makoto.Seq.len x0_input) % (18446744073709551616 : Int))) % (18446744073709551616 : Int) } : MakotoPkg.m_core.T_Queue).f_block)) = (64 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (64 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get (({ f_state := (MakotoPkg.m_core.sf_fold x0_origin x0_input (Makoto.Seq.len x0_input)).f_state, f_block := (MakotoPkg.m_core.sf_fold x0_origin x0_input (Makoto.Seq.len x0_input)).f_block, f_bytes := (x0_origin.f_bytes + ((Makoto.Seq.len x0_input) % (18446744073709551616 : Int))) % (18446744073709551616 : Int) } : MakotoPkg.m_core.T_Queue).f_block) w0)) ∧ ((Makoto.Seq.get (({ f_state := (MakotoPkg.m_core.sf_fold x0_origin x0_input (Makoto.Seq.len x0_input)).f_state, f_block := (MakotoPkg.m_core.sf_fold x0_origin x0_input (Makoto.Seq.len x0_input)).f_block, f_bytes := (x0_origin.f_bytes + ((Makoto.Seq.len x0_input) % (18446744073709551616 : Int))) % (18446744073709551616 : Int) } : MakotoPkg.m_core.T_Queue).f_block) w0) ≤ (255 : Int)))))) ∧ (((0 : Int) ≤ (({ f_state := (MakotoPkg.m_core.sf_fold x0_origin x0_input (Makoto.Seq.len x0_input)).f_state, f_block := (MakotoPkg.m_core.sf_fold x0_origin x0_input (Makoto.Seq.len x0_input)).f_block, f_bytes := (x0_origin.f_bytes + ((Makoto.Seq.len x0_input) % (18446744073709551616 : Int))) % (18446744073709551616 : Int) } : MakotoPkg.m_core.T_Queue).f_bytes)) ∧ ((({ f_state := (MakotoPkg.m_core.sf_fold x0_origin x0_input (Makoto.Seq.len x0_input)).f_state, f_block := (MakotoPkg.m_core.sf_fold x0_origin x0_input (Makoto.Seq.len x0_input)).f_block, f_bytes := (x0_origin.f_bytes + ((Makoto.Seq.len x0_input) % (18446744073709551616 : Int))) % (18446744073709551616 : Int) } : MakotoPkg.m_core.T_Queue).f_bytes) ≤ (18446744073709551615 : Int))))"
wide="∀ (x0_origin : MakotoPkg.m_batch.T_Staged) (x0_input : List Int) (x0_n : Int),
  (h1 : (((Makoto.Seq.len x0_origin.f_state) = (8 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (8 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_origin.f_state w0)) ∧ ((Makoto.Seq.get x0_origin.f_state w0) ≤ (18446744073709551615 : Int)))))) ∧ ((((Makoto.Seq.len x0_origin.f_block) = (128 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (128 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_origin.f_block w0)) ∧ ((Makoto.Seq.get x0_origin.f_block w0) ≤ (255 : Int)))))) ∧ ((((0 : Int) ≤ x0_origin.f_low) ∧ (x0_origin.f_low ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ x0_origin.f_high) ∧ (x0_origin.f_high ≤ (18446744073709551615 : Int)))))) →
  (h2 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_input)) → (((0 : Int) ≤ (Makoto.Seq.get x0_input w0)) ∧ ((Makoto.Seq.get x0_input w0) ≤ (255 : Int))))) →
  (h3 : ((0 : Int) ≤ x0_n) ∧ (x0_n ≤ (Makoto.Seq.len x0_input))) →
  (((Makoto.Seq.len (({ f_algorithm := x0_origin.f_algorithm, f_state := (MakotoPkg.m_batch.sf_fold x0_origin x0_input x0_n).f_state, f_block := (MakotoPkg.m_batch.sf_fold x0_origin x0_input x0_n).f_block, f_low := (x0_origin.f_low + (x0_n % (18446744073709551616 : Int))) % (18446744073709551616 : Int), f_high := if ((x0_origin.f_low + (x0_n % (18446744073709551616 : Int))) % (18446744073709551616 : Int)) < x0_origin.f_low then ((x0_origin.f_high + (1 : Int)) % (18446744073709551616 : Int)) else x0_origin.f_high } : MakotoPkg.m_batch.T_Staged).f_state)) = (8 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (8 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get (({ f_algorithm := x0_origin.f_algorithm, f_state := (MakotoPkg.m_batch.sf_fold x0_origin x0_input x0_n).f_state, f_block := (MakotoPkg.m_batch.sf_fold x0_origin x0_input x0_n).f_block, f_low := (x0_origin.f_low + (x0_n % (18446744073709551616 : Int))) % (18446744073709551616 : Int), f_high := if ((x0_origin.f_low + (x0_n % (18446744073709551616 : Int))) % (18446744073709551616 : Int)) < x0_origin.f_low then ((x0_origin.f_high + (1 : Int)) % (18446744073709551616 : Int)) else x0_origin.f_high } : MakotoPkg.m_batch.T_Staged).f_state) w0)) ∧ ((Makoto.Seq.get (({ f_algorithm := x0_origin.f_algorithm, f_state := (MakotoPkg.m_batch.sf_fold x0_origin x0_input x0_n).f_state, f_block := (MakotoPkg.m_batch.sf_fold x0_origin x0_input x0_n).f_block, f_low := (x0_origin.f_low + (x0_n % (18446744073709551616 : Int))) % (18446744073709551616 : Int), f_high := if ((x0_origin.f_low + (x0_n % (18446744073709551616 : Int))) % (18446744073709551616 : Int)) < x0_origin.f_low then ((x0_origin.f_high + (1 : Int)) % (18446744073709551616 : Int)) else x0_origin.f_high } : MakotoPkg.m_batch.T_Staged).f_state) w0) ≤ (18446744073709551615 : Int)))))) ∧ ((((Makoto.Seq.len (({ f_algorithm := x0_origin.f_algorithm, f_state := (MakotoPkg.m_batch.sf_fold x0_origin x0_input x0_n).f_state, f_block := (MakotoPkg.m_batch.sf_fold x0_origin x0_input x0_n).f_block, f_low := (x0_origin.f_low + (x0_n % (18446744073709551616 : Int))) % (18446744073709551616 : Int), f_high := if ((x0_origin.f_low + (x0_n % (18446744073709551616 : Int))) % (18446744073709551616 : Int)) < x0_origin.f_low then ((x0_origin.f_high + (1 : Int)) % (18446744073709551616 : Int)) else x0_origin.f_high } : MakotoPkg.m_batch.T_Staged).f_block)) = (128 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (128 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get (({ f_algorithm := x0_origin.f_algorithm, f_state := (MakotoPkg.m_batch.sf_fold x0_origin x0_input x0_n).f_state, f_block := (MakotoPkg.m_batch.sf_fold x0_origin x0_input x0_n).f_block, f_low := (x0_origin.f_low + (x0_n % (18446744073709551616 : Int))) % (18446744073709551616 : Int), f_high := if ((x0_origin.f_low + (x0_n % (18446744073709551616 : Int))) % (18446744073709551616 : Int)) < x0_origin.f_low then ((x0_origin.f_high + (1 : Int)) % (18446744073709551616 : Int)) else x0_origin.f_high } : MakotoPkg.m_batch.T_Staged).f_block) w0)) ∧ ((Makoto.Seq.get (({ f_algorithm := x0_origin.f_algorithm, f_state := (MakotoPkg.m_batch.sf_fold x0_origin x0_input x0_n).f_state, f_block := (MakotoPkg.m_batch.sf_fold x0_origin x0_input x0_n).f_block, f_low := (x0_origin.f_low + (x0_n % (18446744073709551616 : Int))) % (18446744073709551616 : Int), f_high := if ((x0_origin.f_low + (x0_n % (18446744073709551616 : Int))) % (18446744073709551616 : Int)) < x0_origin.f_low then ((x0_origin.f_high + (1 : Int)) % (18446744073709551616 : Int)) else x0_origin.f_high } : MakotoPkg.m_batch.T_Staged).f_block) w0) ≤ (255 : Int)))))) ∧ ((((0 : Int) ≤ (({ f_algorithm := x0_origin.f_algorithm, f_state := (MakotoPkg.m_batch.sf_fold x0_origin x0_input x0_n).f_state, f_block := (MakotoPkg.m_batch.sf_fold x0_origin x0_input x0_n).f_block, f_low := (x0_origin.f_low + (x0_n % (18446744073709551616 : Int))) % (18446744073709551616 : Int), f_high := if ((x0_origin.f_low + (x0_n % (18446744073709551616 : Int))) % (18446744073709551616 : Int)) < x0_origin.f_low then ((x0_origin.f_high + (1 : Int)) % (18446744073709551616 : Int)) else x0_origin.f_high } : MakotoPkg.m_batch.T_Staged).f_low)) ∧ ((({ f_algorithm := x0_origin.f_algorithm, f_state := (MakotoPkg.m_batch.sf_fold x0_origin x0_input x0_n).f_state, f_block := (MakotoPkg.m_batch.sf_fold x0_origin x0_input x0_n).f_block, f_low := (x0_origin.f_low + (x0_n % (18446744073709551616 : Int))) % (18446744073709551616 : Int), f_high := if ((x0_origin.f_low + (x0_n % (18446744073709551616 : Int))) % (18446744073709551616 : Int)) < x0_origin.f_low then ((x0_origin.f_high + (1 : Int)) % (18446744073709551616 : Int)) else x0_origin.f_high } : MakotoPkg.m_batch.T_Staged).f_low) ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ (({ f_algorithm := x0_origin.f_algorithm, f_state := (MakotoPkg.m_batch.sf_fold x0_origin x0_input x0_n).f_state, f_block := (MakotoPkg.m_batch.sf_fold x0_origin x0_input x0_n).f_block, f_low := (x0_origin.f_low + (x0_n % (18446744073709551616 : Int))) % (18446744073709551616 : Int), f_high := if ((x0_origin.f_low + (x0_n % (18446744073709551616 : Int))) % (18446744073709551616 : Int)) < x0_origin.f_low then ((x0_origin.f_high + (1 : Int)) % (18446744073709551616 : Int)) else x0_origin.f_high } : MakotoPkg.m_batch.T_Staged).f_high)) ∧ ((({ f_algorithm := x0_origin.f_algorithm, f_state := (MakotoPkg.m_batch.sf_fold x0_origin x0_input x0_n).f_state, f_block := (MakotoPkg.m_batch.sf_fold x0_origin x0_input x0_n).f_block, f_low := (x0_origin.f_low + (x0_n % (18446744073709551616 : Int))) % (18446744073709551616 : Int), f_high := if ((x0_origin.f_low + (x0_n % (18446744073709551616 : Int))) % (18446744073709551616 : Int)) < x0_origin.f_low then ((x0_origin.f_high + (1 : Int)) % (18446744073709551616 : Int)) else x0_origin.f_high } : MakotoPkg.m_batch.T_Staged).f_high) ≤ (18446744073709551615 : Int)))))"
full="∀ (x0_origin : MakotoPkg.m_batch.T_Staged) (x0_input : List Int),
  (h1 : (((Makoto.Seq.len x0_origin.f_state) = (8 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (8 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_origin.f_state w0)) ∧ ((Makoto.Seq.get x0_origin.f_state w0) ≤ (18446744073709551615 : Int)))))) ∧ ((((Makoto.Seq.len x0_origin.f_block) = (128 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (128 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_origin.f_block w0)) ∧ ((Makoto.Seq.get x0_origin.f_block w0) ≤ (255 : Int)))))) ∧ ((((0 : Int) ≤ x0_origin.f_low) ∧ (x0_origin.f_low ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ x0_origin.f_high) ∧ (x0_origin.f_high ≤ (18446744073709551615 : Int)))))) →
  (h2 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_input)) → (((0 : Int) ≤ (Makoto.Seq.get x0_input w0)) ∧ ((Makoto.Seq.get x0_input w0) ≤ (255 : Int))))) →
  (((Makoto.Seq.len ((MakotoPkg.m_batch.sf_take x0_origin x0_input (Makoto.Seq.len x0_input)).f_state)) = (8 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (8 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get ((MakotoPkg.m_batch.sf_take x0_origin x0_input (Makoto.Seq.len x0_input)).f_state) w0)) ∧ ((Makoto.Seq.get ((MakotoPkg.m_batch.sf_take x0_origin x0_input (Makoto.Seq.len x0_input)).f_state) w0) ≤ (18446744073709551615 : Int)))))) ∧ ((((Makoto.Seq.len ((MakotoPkg.m_batch.sf_take x0_origin x0_input (Makoto.Seq.len x0_input)).f_block)) = (128 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (128 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get ((MakotoPkg.m_batch.sf_take x0_origin x0_input (Makoto.Seq.len x0_input)).f_block) w0)) ∧ ((Makoto.Seq.get ((MakotoPkg.m_batch.sf_take x0_origin x0_input (Makoto.Seq.len x0_input)).f_block) w0) ≤ (255 : Int)))))) ∧ ((((0 : Int) ≤ ((MakotoPkg.m_batch.sf_take x0_origin x0_input (Makoto.Seq.len x0_input)).f_low)) ∧ (((MakotoPkg.m_batch.sf_take x0_origin x0_input (Makoto.Seq.len x0_input)).f_low) ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ ((MakotoPkg.m_batch.sf_take x0_origin x0_input (Makoto.Seq.len x0_input)).f_high)) ∧ (((MakotoPkg.m_batch.sf_take x0_origin x0_input (Makoto.Seq.len x0_input)).f_high) ≤ (18446744073709551615 : Int)))))"
claim 0 single "$single"
claim 0 wide "$wide"
claim 0 full "$full"
mutate() {
    changed=$(printf '%s\n' "$2" | sed "$3")
    [ "$changed" != "$2" ] || exit 1
    claim 3 "$1" "$changed"
}
mutate domain "$single" '/(h1 /d'
mutate overrun "$wide" '/(h3 /d'
mutate lower "$wide" '/(h3 /s/(0 : Int)/(-1 : Int)/'
mutate bytes "$full" '/(h2 /s/255/256/'
mutate data "$single" '/(h2 /d'
mutate state "$full" '/(h1 /s/(8 : Int)/(7 : Int)/'
mutate length "$single" "\$s/Makoto.Seq.len x0_input/Makoto.Seq.len x0_origin.f_state/g"
mutate lists "$wide" "\$s/).f_state, f_block/).f_block, f_block/g"
mutate modulus "$single" "\$s/18446744073709551616/18446744073709551617/g"
mutate wrong "$single" "\$s/18446744073709551615/0/"
mutate high "$wide" "\$s/else x0_origin.f_high/else (18446744073709551616 : Int)/g"
mutate lost "$full" "\$s/sf_take/sf_other/g"
mutate shifted "$full" "\$s/(Makoto.Seq.len x0_input)/((Makoto.Seq.len x0_input) + (1 : Int))/g"
mutate guard "$wide" "\$s/≤ (255 : Int)/≤ (254 : Int)/"
mutate mismatch "$wide" "\$s/sf_fold/sf_other/"
mutate type "$full" 's/x0_input : List Int/x0_input : Int/'
mutate captured "$single" 's/x0_input/w0/g'
bad_schema() {
    defs=$(printf '%s\n' "$base" | sed "$3")
    defs="$defs
"
    [ "$defs" != "$base" ] || exit 1
    claim 3 "$1" "$2"
    defs=$base
}
bad_schema unknown "$full" 's/sf_take/sf_bad/'
bad_schema step "$full" 's/sf_fold x0_origin x0_input x0_n/sf_fold x0_origin x0_input (0 : Int)/g'
bad_schema carry "$full" 's/else x0_origin.f_high/else (18446744073709551616 : Int)/'
bad_schema unchecked "$single" 's/ % (4294967296 : Int)//'
bad_schema length "$wide" 's/, (Makoto.Seq.get x0_seed (7 : Int)) % (18446744073709551616 : Int)//'
bad_schema guard "$wide" 's/≤ x0_n/< x0_n/'
bad_schema missing "$full" 's/if c1 : x0_n = (0/if c1 : x0_n = (1/'
bad_schema swapped "$single" 's/f_block := b5_block/f_block := b6_state/'
bad_schema alias "$full" 's/x0_n/x0_input/g'
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Counter domains controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 52bfbf2bfc8553b1067960c9f02883cf9353650f6dbaaea2fcc313e2dde1557f ]
    grep -q '^total 2804 .* accrued 3 open 13$' "$tmp/out"
    echo 'Matched the ordered list of 13 open Norito statements.'
fi
