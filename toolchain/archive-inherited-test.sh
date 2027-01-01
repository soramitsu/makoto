#!/bin/sh
# Require the exact input domains, predecessor and guarded update, the unchanged counter fields and every returned element bound.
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
    "$derive" archive-coverage-v146 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* inherited 1 open 0$' "$tmp/out"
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

end MakotoPkg
'
defs=$base
single="∀ (x0_origin : MakotoPkg.m_core.T_Queue) (x0_input : List Int) (x0_n : Int),
  (h1 : (((Makoto.Seq.len x0_origin.f_state) = (8 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (8 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_origin.f_state w0)) ∧ ((Makoto.Seq.get x0_origin.f_state w0) ≤ (4294967295 : Int)))))) ∧ ((((Makoto.Seq.len x0_origin.f_block) = (64 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (64 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_origin.f_block w0)) ∧ ((Makoto.Seq.get x0_origin.f_block w0) ≤ (255 : Int)))))) ∧ (((0 : Int) ≤ x0_origin.f_bytes) ∧ (x0_origin.f_bytes ≤ (18446744073709551615 : Int))))) →
  (h2 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_input)) → (((0 : Int) ≤ (Makoto.Seq.get x0_input w0)) ∧ ((Makoto.Seq.get x0_input w0) ≤ (255 : Int))))) →
  (h3 : ((0 : Int) ≤ x0_n) ∧ (x0_n ≤ (Makoto.Seq.len x0_input))) →
  (((Makoto.Seq.len ((if x0_n = (0 : Int) then x0_origin else ({ f_state := if (((x0_origin.f_bytes + x0_n) - (1 : Int)) % (64 : Int)) = (63 : Int) then (MakotoPkg.m_core.sf_callback ((MakotoPkg.m_core.sf_fold x0_origin x0_input (x0_n - (1 : Int))).f_state) (Makoto.Seq.update ((MakotoPkg.m_core.sf_fold x0_origin x0_input (x0_n - (1 : Int))).f_block) (((x0_origin.f_bytes + x0_n) - (1 : Int)) % (64 : Int)) (Makoto.Seq.get x0_input (x0_n - (1 : Int))))) else ((MakotoPkg.m_core.sf_fold x0_origin x0_input (x0_n - (1 : Int))).f_state), f_block := Makoto.Seq.update ((MakotoPkg.m_core.sf_fold x0_origin x0_input (x0_n - (1 : Int))).f_block) (((x0_origin.f_bytes + x0_n) - (1 : Int)) % (64 : Int)) (Makoto.Seq.get x0_input (x0_n - (1 : Int))), f_bytes := x0_origin.f_bytes } : MakotoPkg.m_core.T_Queue)).f_state)) = (8 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (8 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get ((if x0_n = (0 : Int) then x0_origin else ({ f_state := if (((x0_origin.f_bytes + x0_n) - (1 : Int)) % (64 : Int)) = (63 : Int) then (MakotoPkg.m_core.sf_callback ((MakotoPkg.m_core.sf_fold x0_origin x0_input (x0_n - (1 : Int))).f_state) (Makoto.Seq.update ((MakotoPkg.m_core.sf_fold x0_origin x0_input (x0_n - (1 : Int))).f_block) (((x0_origin.f_bytes + x0_n) - (1 : Int)) % (64 : Int)) (Makoto.Seq.get x0_input (x0_n - (1 : Int))))) else ((MakotoPkg.m_core.sf_fold x0_origin x0_input (x0_n - (1 : Int))).f_state), f_block := Makoto.Seq.update ((MakotoPkg.m_core.sf_fold x0_origin x0_input (x0_n - (1 : Int))).f_block) (((x0_origin.f_bytes + x0_n) - (1 : Int)) % (64 : Int)) (Makoto.Seq.get x0_input (x0_n - (1 : Int))), f_bytes := x0_origin.f_bytes } : MakotoPkg.m_core.T_Queue)).f_state) w0)) ∧ ((Makoto.Seq.get ((if x0_n = (0 : Int) then x0_origin else ({ f_state := if (((x0_origin.f_bytes + x0_n) - (1 : Int)) % (64 : Int)) = (63 : Int) then (MakotoPkg.m_core.sf_callback ((MakotoPkg.m_core.sf_fold x0_origin x0_input (x0_n - (1 : Int))).f_state) (Makoto.Seq.update ((MakotoPkg.m_core.sf_fold x0_origin x0_input (x0_n - (1 : Int))).f_block) (((x0_origin.f_bytes + x0_n) - (1 : Int)) % (64 : Int)) (Makoto.Seq.get x0_input (x0_n - (1 : Int))))) else ((MakotoPkg.m_core.sf_fold x0_origin x0_input (x0_n - (1 : Int))).f_state), f_block := Makoto.Seq.update ((MakotoPkg.m_core.sf_fold x0_origin x0_input (x0_n - (1 : Int))).f_block) (((x0_origin.f_bytes + x0_n) - (1 : Int)) % (64 : Int)) (Makoto.Seq.get x0_input (x0_n - (1 : Int))), f_bytes := x0_origin.f_bytes } : MakotoPkg.m_core.T_Queue)).f_state) w0) ≤ (4294967295 : Int)))))) ∧ ((((Makoto.Seq.len ((if x0_n = (0 : Int) then x0_origin else ({ f_state := if (((x0_origin.f_bytes + x0_n) - (1 : Int)) % (64 : Int)) = (63 : Int) then (MakotoPkg.m_core.sf_callback ((MakotoPkg.m_core.sf_fold x0_origin x0_input (x0_n - (1 : Int))).f_state) (Makoto.Seq.update ((MakotoPkg.m_core.sf_fold x0_origin x0_input (x0_n - (1 : Int))).f_block) (((x0_origin.f_bytes + x0_n) - (1 : Int)) % (64 : Int)) (Makoto.Seq.get x0_input (x0_n - (1 : Int))))) else ((MakotoPkg.m_core.sf_fold x0_origin x0_input (x0_n - (1 : Int))).f_state), f_block := Makoto.Seq.update ((MakotoPkg.m_core.sf_fold x0_origin x0_input (x0_n - (1 : Int))).f_block) (((x0_origin.f_bytes + x0_n) - (1 : Int)) % (64 : Int)) (Makoto.Seq.get x0_input (x0_n - (1 : Int))), f_bytes := x0_origin.f_bytes } : MakotoPkg.m_core.T_Queue)).f_block)) = (64 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (64 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get ((if x0_n = (0 : Int) then x0_origin else ({ f_state := if (((x0_origin.f_bytes + x0_n) - (1 : Int)) % (64 : Int)) = (63 : Int) then (MakotoPkg.m_core.sf_callback ((MakotoPkg.m_core.sf_fold x0_origin x0_input (x0_n - (1 : Int))).f_state) (Makoto.Seq.update ((MakotoPkg.m_core.sf_fold x0_origin x0_input (x0_n - (1 : Int))).f_block) (((x0_origin.f_bytes + x0_n) - (1 : Int)) % (64 : Int)) (Makoto.Seq.get x0_input (x0_n - (1 : Int))))) else ((MakotoPkg.m_core.sf_fold x0_origin x0_input (x0_n - (1 : Int))).f_state), f_block := Makoto.Seq.update ((MakotoPkg.m_core.sf_fold x0_origin x0_input (x0_n - (1 : Int))).f_block) (((x0_origin.f_bytes + x0_n) - (1 : Int)) % (64 : Int)) (Makoto.Seq.get x0_input (x0_n - (1 : Int))), f_bytes := x0_origin.f_bytes } : MakotoPkg.m_core.T_Queue)).f_block) w0)) ∧ ((Makoto.Seq.get ((if x0_n = (0 : Int) then x0_origin else ({ f_state := if (((x0_origin.f_bytes + x0_n) - (1 : Int)) % (64 : Int)) = (63 : Int) then (MakotoPkg.m_core.sf_callback ((MakotoPkg.m_core.sf_fold x0_origin x0_input (x0_n - (1 : Int))).f_state) (Makoto.Seq.update ((MakotoPkg.m_core.sf_fold x0_origin x0_input (x0_n - (1 : Int))).f_block) (((x0_origin.f_bytes + x0_n) - (1 : Int)) % (64 : Int)) (Makoto.Seq.get x0_input (x0_n - (1 : Int))))) else ((MakotoPkg.m_core.sf_fold x0_origin x0_input (x0_n - (1 : Int))).f_state), f_block := Makoto.Seq.update ((MakotoPkg.m_core.sf_fold x0_origin x0_input (x0_n - (1 : Int))).f_block) (((x0_origin.f_bytes + x0_n) - (1 : Int)) % (64 : Int)) (Makoto.Seq.get x0_input (x0_n - (1 : Int))), f_bytes := x0_origin.f_bytes } : MakotoPkg.m_core.T_Queue)).f_block) w0) ≤ (255 : Int)))))) ∧ (((0 : Int) ≤ ((if x0_n = (0 : Int) then x0_origin else ({ f_state := if (((x0_origin.f_bytes + x0_n) - (1 : Int)) % (64 : Int)) = (63 : Int) then (MakotoPkg.m_core.sf_callback ((MakotoPkg.m_core.sf_fold x0_origin x0_input (x0_n - (1 : Int))).f_state) (Makoto.Seq.update ((MakotoPkg.m_core.sf_fold x0_origin x0_input (x0_n - (1 : Int))).f_block) (((x0_origin.f_bytes + x0_n) - (1 : Int)) % (64 : Int)) (Makoto.Seq.get x0_input (x0_n - (1 : Int))))) else ((MakotoPkg.m_core.sf_fold x0_origin x0_input (x0_n - (1 : Int))).f_state), f_block := Makoto.Seq.update ((MakotoPkg.m_core.sf_fold x0_origin x0_input (x0_n - (1 : Int))).f_block) (((x0_origin.f_bytes + x0_n) - (1 : Int)) % (64 : Int)) (Makoto.Seq.get x0_input (x0_n - (1 : Int))), f_bytes := x0_origin.f_bytes } : MakotoPkg.m_core.T_Queue)).f_bytes)) ∧ (((if x0_n = (0 : Int) then x0_origin else ({ f_state := if (((x0_origin.f_bytes + x0_n) - (1 : Int)) % (64 : Int)) = (63 : Int) then (MakotoPkg.m_core.sf_callback ((MakotoPkg.m_core.sf_fold x0_origin x0_input (x0_n - (1 : Int))).f_state) (Makoto.Seq.update ((MakotoPkg.m_core.sf_fold x0_origin x0_input (x0_n - (1 : Int))).f_block) (((x0_origin.f_bytes + x0_n) - (1 : Int)) % (64 : Int)) (Makoto.Seq.get x0_input (x0_n - (1 : Int))))) else ((MakotoPkg.m_core.sf_fold x0_origin x0_input (x0_n - (1 : Int))).f_state), f_block := Makoto.Seq.update ((MakotoPkg.m_core.sf_fold x0_origin x0_input (x0_n - (1 : Int))).f_block) (((x0_origin.f_bytes + x0_n) - (1 : Int)) % (64 : Int)) (Makoto.Seq.get x0_input (x0_n - (1 : Int))), f_bytes := x0_origin.f_bytes } : MakotoPkg.m_core.T_Queue)).f_bytes) ≤ (18446744073709551615 : Int))))"
wide="∀ (x0_origin : MakotoPkg.m_batch.T_Staged) (x0_input : List Int) (x0_n : Int),
  (h1 : (((Makoto.Seq.len x0_origin.f_state) = (8 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (8 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_origin.f_state w0)) ∧ ((Makoto.Seq.get x0_origin.f_state w0) ≤ (18446744073709551615 : Int)))))) ∧ ((((Makoto.Seq.len x0_origin.f_block) = (128 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (128 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_origin.f_block w0)) ∧ ((Makoto.Seq.get x0_origin.f_block w0) ≤ (255 : Int)))))) ∧ ((((0 : Int) ≤ x0_origin.f_low) ∧ (x0_origin.f_low ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ x0_origin.f_high) ∧ (x0_origin.f_high ≤ (18446744073709551615 : Int)))))) →
  (h2 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_input)) → (((0 : Int) ≤ (Makoto.Seq.get x0_input w0)) ∧ ((Makoto.Seq.get x0_input w0) ≤ (255 : Int))))) →
  (h3 : ((0 : Int) ≤ x0_n) ∧ (x0_n ≤ (Makoto.Seq.len x0_input))) →
  (((Makoto.Seq.len ((if x0_n = (0 : Int) then x0_origin else ({ f_algorithm := x0_origin.f_algorithm, f_state := if (((x0_origin.f_low + x0_n) - (1 : Int)) % (128 : Int)) = (127 : Int) then (MakotoPkg.m_batch.sf_callback ((MakotoPkg.m_batch.sf_fold x0_origin x0_input (x0_n - (1 : Int))).f_state) (Makoto.Seq.update ((MakotoPkg.m_batch.sf_fold x0_origin x0_input (x0_n - (1 : Int))).f_block) (((x0_origin.f_low + x0_n) - (1 : Int)) % (128 : Int)) (Makoto.Seq.get x0_input (x0_n - (1 : Int))))) else ((MakotoPkg.m_batch.sf_fold x0_origin x0_input (x0_n - (1 : Int))).f_state), f_block := Makoto.Seq.update ((MakotoPkg.m_batch.sf_fold x0_origin x0_input (x0_n - (1 : Int))).f_block) (((x0_origin.f_low + x0_n) - (1 : Int)) % (128 : Int)) (Makoto.Seq.get x0_input (x0_n - (1 : Int))), f_low := x0_origin.f_low, f_high := x0_origin.f_high } : MakotoPkg.m_batch.T_Staged)).f_state)) = (8 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (8 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get ((if x0_n = (0 : Int) then x0_origin else ({ f_algorithm := x0_origin.f_algorithm, f_state := if (((x0_origin.f_low + x0_n) - (1 : Int)) % (128 : Int)) = (127 : Int) then (MakotoPkg.m_batch.sf_callback ((MakotoPkg.m_batch.sf_fold x0_origin x0_input (x0_n - (1 : Int))).f_state) (Makoto.Seq.update ((MakotoPkg.m_batch.sf_fold x0_origin x0_input (x0_n - (1 : Int))).f_block) (((x0_origin.f_low + x0_n) - (1 : Int)) % (128 : Int)) (Makoto.Seq.get x0_input (x0_n - (1 : Int))))) else ((MakotoPkg.m_batch.sf_fold x0_origin x0_input (x0_n - (1 : Int))).f_state), f_block := Makoto.Seq.update ((MakotoPkg.m_batch.sf_fold x0_origin x0_input (x0_n - (1 : Int))).f_block) (((x0_origin.f_low + x0_n) - (1 : Int)) % (128 : Int)) (Makoto.Seq.get x0_input (x0_n - (1 : Int))), f_low := x0_origin.f_low, f_high := x0_origin.f_high } : MakotoPkg.m_batch.T_Staged)).f_state) w0)) ∧ ((Makoto.Seq.get ((if x0_n = (0 : Int) then x0_origin else ({ f_algorithm := x0_origin.f_algorithm, f_state := if (((x0_origin.f_low + x0_n) - (1 : Int)) % (128 : Int)) = (127 : Int) then (MakotoPkg.m_batch.sf_callback ((MakotoPkg.m_batch.sf_fold x0_origin x0_input (x0_n - (1 : Int))).f_state) (Makoto.Seq.update ((MakotoPkg.m_batch.sf_fold x0_origin x0_input (x0_n - (1 : Int))).f_block) (((x0_origin.f_low + x0_n) - (1 : Int)) % (128 : Int)) (Makoto.Seq.get x0_input (x0_n - (1 : Int))))) else ((MakotoPkg.m_batch.sf_fold x0_origin x0_input (x0_n - (1 : Int))).f_state), f_block := Makoto.Seq.update ((MakotoPkg.m_batch.sf_fold x0_origin x0_input (x0_n - (1 : Int))).f_block) (((x0_origin.f_low + x0_n) - (1 : Int)) % (128 : Int)) (Makoto.Seq.get x0_input (x0_n - (1 : Int))), f_low := x0_origin.f_low, f_high := x0_origin.f_high } : MakotoPkg.m_batch.T_Staged)).f_state) w0) ≤ (18446744073709551615 : Int)))))) ∧ ((((Makoto.Seq.len ((if x0_n = (0 : Int) then x0_origin else ({ f_algorithm := x0_origin.f_algorithm, f_state := if (((x0_origin.f_low + x0_n) - (1 : Int)) % (128 : Int)) = (127 : Int) then (MakotoPkg.m_batch.sf_callback ((MakotoPkg.m_batch.sf_fold x0_origin x0_input (x0_n - (1 : Int))).f_state) (Makoto.Seq.update ((MakotoPkg.m_batch.sf_fold x0_origin x0_input (x0_n - (1 : Int))).f_block) (((x0_origin.f_low + x0_n) - (1 : Int)) % (128 : Int)) (Makoto.Seq.get x0_input (x0_n - (1 : Int))))) else ((MakotoPkg.m_batch.sf_fold x0_origin x0_input (x0_n - (1 : Int))).f_state), f_block := Makoto.Seq.update ((MakotoPkg.m_batch.sf_fold x0_origin x0_input (x0_n - (1 : Int))).f_block) (((x0_origin.f_low + x0_n) - (1 : Int)) % (128 : Int)) (Makoto.Seq.get x0_input (x0_n - (1 : Int))), f_low := x0_origin.f_low, f_high := x0_origin.f_high } : MakotoPkg.m_batch.T_Staged)).f_block)) = (128 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (128 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get ((if x0_n = (0 : Int) then x0_origin else ({ f_algorithm := x0_origin.f_algorithm, f_state := if (((x0_origin.f_low + x0_n) - (1 : Int)) % (128 : Int)) = (127 : Int) then (MakotoPkg.m_batch.sf_callback ((MakotoPkg.m_batch.sf_fold x0_origin x0_input (x0_n - (1 : Int))).f_state) (Makoto.Seq.update ((MakotoPkg.m_batch.sf_fold x0_origin x0_input (x0_n - (1 : Int))).f_block) (((x0_origin.f_low + x0_n) - (1 : Int)) % (128 : Int)) (Makoto.Seq.get x0_input (x0_n - (1 : Int))))) else ((MakotoPkg.m_batch.sf_fold x0_origin x0_input (x0_n - (1 : Int))).f_state), f_block := Makoto.Seq.update ((MakotoPkg.m_batch.sf_fold x0_origin x0_input (x0_n - (1 : Int))).f_block) (((x0_origin.f_low + x0_n) - (1 : Int)) % (128 : Int)) (Makoto.Seq.get x0_input (x0_n - (1 : Int))), f_low := x0_origin.f_low, f_high := x0_origin.f_high } : MakotoPkg.m_batch.T_Staged)).f_block) w0)) ∧ ((Makoto.Seq.get ((if x0_n = (0 : Int) then x0_origin else ({ f_algorithm := x0_origin.f_algorithm, f_state := if (((x0_origin.f_low + x0_n) - (1 : Int)) % (128 : Int)) = (127 : Int) then (MakotoPkg.m_batch.sf_callback ((MakotoPkg.m_batch.sf_fold x0_origin x0_input (x0_n - (1 : Int))).f_state) (Makoto.Seq.update ((MakotoPkg.m_batch.sf_fold x0_origin x0_input (x0_n - (1 : Int))).f_block) (((x0_origin.f_low + x0_n) - (1 : Int)) % (128 : Int)) (Makoto.Seq.get x0_input (x0_n - (1 : Int))))) else ((MakotoPkg.m_batch.sf_fold x0_origin x0_input (x0_n - (1 : Int))).f_state), f_block := Makoto.Seq.update ((MakotoPkg.m_batch.sf_fold x0_origin x0_input (x0_n - (1 : Int))).f_block) (((x0_origin.f_low + x0_n) - (1 : Int)) % (128 : Int)) (Makoto.Seq.get x0_input (x0_n - (1 : Int))), f_low := x0_origin.f_low, f_high := x0_origin.f_high } : MakotoPkg.m_batch.T_Staged)).f_block) w0) ≤ (255 : Int)))))) ∧ ((((0 : Int) ≤ ((if x0_n = (0 : Int) then x0_origin else ({ f_algorithm := x0_origin.f_algorithm, f_state := if (((x0_origin.f_low + x0_n) - (1 : Int)) % (128 : Int)) = (127 : Int) then (MakotoPkg.m_batch.sf_callback ((MakotoPkg.m_batch.sf_fold x0_origin x0_input (x0_n - (1 : Int))).f_state) (Makoto.Seq.update ((MakotoPkg.m_batch.sf_fold x0_origin x0_input (x0_n - (1 : Int))).f_block) (((x0_origin.f_low + x0_n) - (1 : Int)) % (128 : Int)) (Makoto.Seq.get x0_input (x0_n - (1 : Int))))) else ((MakotoPkg.m_batch.sf_fold x0_origin x0_input (x0_n - (1 : Int))).f_state), f_block := Makoto.Seq.update ((MakotoPkg.m_batch.sf_fold x0_origin x0_input (x0_n - (1 : Int))).f_block) (((x0_origin.f_low + x0_n) - (1 : Int)) % (128 : Int)) (Makoto.Seq.get x0_input (x0_n - (1 : Int))), f_low := x0_origin.f_low, f_high := x0_origin.f_high } : MakotoPkg.m_batch.T_Staged)).f_low)) ∧ (((if x0_n = (0 : Int) then x0_origin else ({ f_algorithm := x0_origin.f_algorithm, f_state := if (((x0_origin.f_low + x0_n) - (1 : Int)) % (128 : Int)) = (127 : Int) then (MakotoPkg.m_batch.sf_callback ((MakotoPkg.m_batch.sf_fold x0_origin x0_input (x0_n - (1 : Int))).f_state) (Makoto.Seq.update ((MakotoPkg.m_batch.sf_fold x0_origin x0_input (x0_n - (1 : Int))).f_block) (((x0_origin.f_low + x0_n) - (1 : Int)) % (128 : Int)) (Makoto.Seq.get x0_input (x0_n - (1 : Int))))) else ((MakotoPkg.m_batch.sf_fold x0_origin x0_input (x0_n - (1 : Int))).f_state), f_block := Makoto.Seq.update ((MakotoPkg.m_batch.sf_fold x0_origin x0_input (x0_n - (1 : Int))).f_block) (((x0_origin.f_low + x0_n) - (1 : Int)) % (128 : Int)) (Makoto.Seq.get x0_input (x0_n - (1 : Int))), f_low := x0_origin.f_low, f_high := x0_origin.f_high } : MakotoPkg.m_batch.T_Staged)).f_low) ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ ((if x0_n = (0 : Int) then x0_origin else ({ f_algorithm := x0_origin.f_algorithm, f_state := if (((x0_origin.f_low + x0_n) - (1 : Int)) % (128 : Int)) = (127 : Int) then (MakotoPkg.m_batch.sf_callback ((MakotoPkg.m_batch.sf_fold x0_origin x0_input (x0_n - (1 : Int))).f_state) (Makoto.Seq.update ((MakotoPkg.m_batch.sf_fold x0_origin x0_input (x0_n - (1 : Int))).f_block) (((x0_origin.f_low + x0_n) - (1 : Int)) % (128 : Int)) (Makoto.Seq.get x0_input (x0_n - (1 : Int))))) else ((MakotoPkg.m_batch.sf_fold x0_origin x0_input (x0_n - (1 : Int))).f_state), f_block := Makoto.Seq.update ((MakotoPkg.m_batch.sf_fold x0_origin x0_input (x0_n - (1 : Int))).f_block) (((x0_origin.f_low + x0_n) - (1 : Int)) % (128 : Int)) (Makoto.Seq.get x0_input (x0_n - (1 : Int))), f_low := x0_origin.f_low, f_high := x0_origin.f_high } : MakotoPkg.m_batch.T_Staged)).f_high)) ∧ (((if x0_n = (0 : Int) then x0_origin else ({ f_algorithm := x0_origin.f_algorithm, f_state := if (((x0_origin.f_low + x0_n) - (1 : Int)) % (128 : Int)) = (127 : Int) then (MakotoPkg.m_batch.sf_callback ((MakotoPkg.m_batch.sf_fold x0_origin x0_input (x0_n - (1 : Int))).f_state) (Makoto.Seq.update ((MakotoPkg.m_batch.sf_fold x0_origin x0_input (x0_n - (1 : Int))).f_block) (((x0_origin.f_low + x0_n) - (1 : Int)) % (128 : Int)) (Makoto.Seq.get x0_input (x0_n - (1 : Int))))) else ((MakotoPkg.m_batch.sf_fold x0_origin x0_input (x0_n - (1 : Int))).f_state), f_block := Makoto.Seq.update ((MakotoPkg.m_batch.sf_fold x0_origin x0_input (x0_n - (1 : Int))).f_block) (((x0_origin.f_low + x0_n) - (1 : Int)) % (128 : Int)) (Makoto.Seq.get x0_input (x0_n - (1 : Int))), f_low := x0_origin.f_low, f_high := x0_origin.f_high } : MakotoPkg.m_batch.T_Staged)).f_high) ≤ (18446744073709551615 : Int)))))"
claim 0 single "$single"
claim 0 wide "$wide"
mutate() {
    changed=$(printf '%s\n' "$2" | sed "$3")
    [ "$changed" != "$2" ] || exit 1
    claim 3 "$1" "$changed"
}
mutate source "$single" '/(h1 /d'
mutate bytes "$wide" '/(h2 /s/255/256/'
mutate input "$single" '/(h2 /d'
mutate index "$wide" '/(h3 /d'
mutate lower "$single" '/(h3 /s/(0 : Int)/(-1 : Int)/'
mutate start "$wide" "\$s/if x0_n = (0/if x0_n = (1/g"
mutate prior "$single" "\$s/sf_fold/sf_other/g"
mutate base "$wide" "\$s/then x0_origin/then x0_other/g"
mutate step "$single" "\$s/x0_n - (1/x0_n - (2/g"
mutate opaque "$wide" "\$s/sf_callback/sf_other/g"
mutate weaker "$single" "\$s/(255 : Int)/(254 : Int)/g"
mutate narrow "$wide" "\$s/(18446744073709551615 : Int)/(4294967295 : Int)/"
mutate stale "$single" "\$s/f_state := if/f_state := if (1 : Int) = (1 : Int) then x0_input else if/"
mutate output "$wide" "\$s/\.f_low)/.f_high)/"
mutate alias "$single" 's/x0_n : Int/x0_n : Bool/'
mutate capture "$wide" 's/x0_n/w0/g'
bad_schema() {
    defs=$(printf '%s\n' "$base" | sed "$3")
    defs="$defs
"
    [ "$defs" != "$base" ] || exit 1
    claim 3 "$1" "$2"
    defs=$base
}
bad_schema range "$single" 's/(4294967296 : Int)/(4294967297 : Int)/'
bad_schema uncovered "$wide" 's/ % (18446744073709551616 : Int)//'
bad_schema length "$single" 's/, (Makoto.Seq.get x0_seed (7 : Int)) % (4294967296 : Int)//'
bad_schema typed "$wide" 's/x0_seed : List Int/x0_seed : Int/'
bad_schema domain "$single" 's/≤ x0_n/< x0_n/'
bad_schema predecessor "$wide" 's/x0_n - (1/x0_n - (2/g'
bad_schema copied "$single" 's/then x0_origin/then x0_other/'
bad_schema last "$wide" 's/(127 : Int)/(128 : Int)/'
bad_schema cursor "$single" 's/b4_used (Makoto.Seq.get/b4_used (0 : Int) (Makoto.Seq.get/'
bad_schema subscript "$wide" 's/Seq.get x0_input (x0_n -/Seq.get x0_input (x0_n +/'
bad_schema state "$single" 's/f_state := b6_state/f_state := b5_block/'
bad_schema cast "$wide" 's/f_high : Int/f_high : Bool/'
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Prefix induction controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = e716c6876bff875f38fccb8a3f4526bad716912e73d1c988f051c97c41b61dc5 ]
    grep -q '^total 2804 .* inherited 2 open 16$' "$tmp/out"
    echo 'Matched the ordered list of 16 open Norito statements.'
fi
