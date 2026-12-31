#!/bin/sh
# Check the final layout and recursive list equations against their original guarded declarations and temporary definitions.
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
    "$derive" archive-coverage-v151 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* layoutcheck 1 open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

structure m_copy.T_Buffer where
  f_state : List Int
  f_block : List Int
  f_bytes : Int
deriving DecidableEq

def m_copy.sf_prior : MakotoPkg.m_copy.T_Buffer :=
  ({ f_state := ([(3 : Int), (4 : Int)] : List Int), f_block := ([(0 : Int), (0 : Int), (0 : Int)] : List Int), f_bytes := (0 : Int) } : MakotoPkg.m_copy.T_Buffer)

def m_copy.sf_target : MakotoPkg.m_copy.T_Buffer :=
  ({ f_state := ([(17 : Int), (27 : Int)] : List Int), f_block := List.replicate (3 : Nat) (0 : Int), f_bytes := (0 : Int) } : MakotoPkg.m_copy.T_Buffer)

def m_copy.sf_absorb (x0_b : MakotoPkg.m_copy.T_Buffer) (x0_s : List Int) : MakotoPkg.m_copy.T_Buffer :=
  x0_b

def m_copy.sf_send (x0_b : MakotoPkg.m_copy.T_Buffer) : List Int :=
  x0_b.f_state

def m_short.sf_base (x0_input : List Int) (x0_limit : Int) : List Int :=
  @dite (List Int) ((((Makoto.Seq.len x0_input) = (64 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (64 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_input w0)) ∧ ((Makoto.Seq.get x0_input w0) ≤ (255 : Int)))))) ∧ (((0 : Int) ≤ x0_limit) ∧ (x0_limit ≤ (16 : Int)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_limit = (0 : Int) then (List.replicate (64 : Nat) (0 : Int)) else (let b3_prev : List Int := MakotoPkg.m_short.sf_base x0_input (x0_limit - (1 : Int)); let b4_pos : Int := x0_limit - (1 : Int); Makoto.Seq.update b3_prev (x0_limit - (1 : Int)) (Makoto.bor (32 : Nat) false (x0_limit + (2 : Int)) (7 : Int)))) (fun g0 => ([] : List Int))
termination_by (x0_limit + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_short.sf_extend (x0_input : List Int) (x0_limit : Int) : List Int :=
  @dite (List Int) ((((Makoto.Seq.len x0_input) = (64 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (64 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_input w0)) ∧ ((Makoto.Seq.get x0_input w0) ≤ (255 : Int)))))) ∧ (((16 : Int) ≤ x0_limit) ∧ (x0_limit ≤ (64 : Int)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_limit = (16 : Int) then (MakotoPkg.m_short.sf_base x0_input (16 : Int)) else (let b3_prev : List Int := MakotoPkg.m_short.sf_extend x0_input (x0_limit - (1 : Int)); let b4_pos : Int := x0_limit - (1 : Int); let b5_val : Int := (2 : Int); let b6_val : Int := (3 : Int); let b7_val : Int := b5_val + b6_val; let b8_val : Int := b7_val + x0_limit; Makoto.Seq.update b3_prev b4_pos ((b8_val + (1 : Int)) % (4294967296 : Int)))) (fun g0 => ([] : List Int))
termination_by (x0_limit + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_long.sf_base (x0_input : List Int) (x0_limit : Int) : List Int :=
  @dite (List Int) ((((Makoto.Seq.len x0_input) = (128 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (128 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_input w0)) ∧ ((Makoto.Seq.get x0_input w0) ≤ (255 : Int)))))) ∧ (((0 : Int) ≤ x0_limit) ∧ (x0_limit ≤ (128 : Int)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_limit = (0 : Int) then (List.replicate (80 : Nat) (0 : Int)) else (let b3_prev : List Int := MakotoPkg.m_long.sf_base x0_input (x0_limit - (1 : Int)); let b4_pos : Int := x0_limit - (1 : Int); Makoto.Seq.update b3_prev b4_pos (Makoto.bor (64 : Nat) false (x0_limit + (2 : Int)) (7 : Int)))) (fun g0 => ([] : List Int))
termination_by (x0_limit + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_long.sf_extend (x0_input : List Int) (x0_limit : Int) : List Int :=
  @dite (List Int) ((((Makoto.Seq.len x0_input) = (128 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (128 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_input w0)) ∧ ((Makoto.Seq.get x0_input w0) ≤ (255 : Int)))))) ∧ (((16 : Int) ≤ x0_limit) ∧ (x0_limit ≤ (80 : Int)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_limit = (16 : Int) then (MakotoPkg.m_long.sf_base x0_input (128 : Int)) else (let b3_prev : List Int := MakotoPkg.m_long.sf_extend x0_input (x0_limit - (1 : Int)); let b4_pos : Int := x0_limit - (1 : Int); let b5_val : Int := (2 : Int); let b6_val : Int := (3 : Int); let b7_val : Int := b5_val + b6_val; let b8_val : Int := b7_val + x0_limit; Makoto.Seq.update b3_prev b4_pos ((b8_val + (1 : Int)) % (18446744073709551616 : Int)))) (fun g0 => ([] : List Int))
termination_by (x0_limit + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_lanes.sf_input (x0_data : List Int) (x0_count : Int) : List Int :=
  x0_data

def m_lanes.sf_right (x0_data : List Int) (x0_values : List Int) (x0_count : Int) : List Int :=
  x0_values

def m_lanes.sf_zip (x0_left : List Int) (x0_src : List Int) : List Int :=
  ([((Makoto.Seq.get x0_left (0 : Int)) + (Makoto.Seq.get (MakotoPkg.m_lanes.sf_right x0_left (MakotoPkg.m_lanes.sf_input x0_src (64 : Int)) (64 : Int)) (0 : Int))) % (4294967296 : Int), ((Makoto.Seq.get x0_left (1 : Int)) + (Makoto.Seq.get (MakotoPkg.m_lanes.sf_right x0_left (MakotoPkg.m_lanes.sf_input x0_src (64 : Int)) (64 : Int)) (1 : Int))) % (4294967296 : Int), ((Makoto.Seq.get x0_left (2 : Int)) + (Makoto.Seq.get (MakotoPkg.m_lanes.sf_right x0_left (MakotoPkg.m_lanes.sf_input x0_src (64 : Int)) (64 : Int)) (2 : Int))) % (4294967296 : Int), ((Makoto.Seq.get x0_left (3 : Int)) + (Makoto.Seq.get (MakotoPkg.m_lanes.sf_right x0_left (MakotoPkg.m_lanes.sf_input x0_src (64 : Int)) (64 : Int)) (3 : Int))) % (4294967296 : Int), ((Makoto.Seq.get x0_left (4 : Int)) + (Makoto.Seq.get (MakotoPkg.m_lanes.sf_right x0_left (MakotoPkg.m_lanes.sf_input x0_src (64 : Int)) (64 : Int)) (4 : Int))) % (4294967296 : Int), ((Makoto.Seq.get x0_left (5 : Int)) + (Makoto.Seq.get (MakotoPkg.m_lanes.sf_right x0_left (MakotoPkg.m_lanes.sf_input x0_src (64 : Int)) (64 : Int)) (5 : Int))) % (4294967296 : Int), ((Makoto.Seq.get x0_left (6 : Int)) + (Makoto.Seq.get (MakotoPkg.m_lanes.sf_right x0_left (MakotoPkg.m_lanes.sf_input x0_src (64 : Int)) (64 : Int)) (6 : Int))) % (4294967296 : Int), ((Makoto.Seq.get x0_left (7 : Int)) + (Makoto.Seq.get (MakotoPkg.m_lanes.sf_right x0_left (MakotoPkg.m_lanes.sf_input x0_src (64 : Int)) (64 : Int)) (7 : Int))) % (4294967296 : Int)] : List Int)

def m_longer.sf_input (x0_data : List Int) (x0_count : Int) : List Int :=
  x0_data

def m_longer.sf_right (x0_data : List Int) (x0_values : List Int) (x0_count : Int) : List Int :=
  x0_values

def m_longer.sf_zip (x0_left : List Int) (x0_src : List Int) : List Int :=
  ([((Makoto.Seq.get x0_left (0 : Int)) + (Makoto.Seq.get (MakotoPkg.m_longer.sf_right x0_left (MakotoPkg.m_longer.sf_input x0_src (80 : Int)) (80 : Int)) (0 : Int))) % (18446744073709551616 : Int), ((Makoto.Seq.get x0_left (1 : Int)) + (Makoto.Seq.get (MakotoPkg.m_longer.sf_right x0_left (MakotoPkg.m_longer.sf_input x0_src (80 : Int)) (80 : Int)) (1 : Int))) % (18446744073709551616 : Int), ((Makoto.Seq.get x0_left (2 : Int)) + (Makoto.Seq.get (MakotoPkg.m_longer.sf_right x0_left (MakotoPkg.m_longer.sf_input x0_src (80 : Int)) (80 : Int)) (2 : Int))) % (18446744073709551616 : Int), ((Makoto.Seq.get x0_left (3 : Int)) + (Makoto.Seq.get (MakotoPkg.m_longer.sf_right x0_left (MakotoPkg.m_longer.sf_input x0_src (80 : Int)) (80 : Int)) (3 : Int))) % (18446744073709551616 : Int), ((Makoto.Seq.get x0_left (4 : Int)) + (Makoto.Seq.get (MakotoPkg.m_longer.sf_right x0_left (MakotoPkg.m_longer.sf_input x0_src (80 : Int)) (80 : Int)) (4 : Int))) % (18446744073709551616 : Int), ((Makoto.Seq.get x0_left (5 : Int)) + (Makoto.Seq.get (MakotoPkg.m_longer.sf_right x0_left (MakotoPkg.m_longer.sf_input x0_src (80 : Int)) (80 : Int)) (5 : Int))) % (18446744073709551616 : Int), ((Makoto.Seq.get x0_left (6 : Int)) + (Makoto.Seq.get (MakotoPkg.m_longer.sf_right x0_left (MakotoPkg.m_longer.sf_input x0_src (80 : Int)) (80 : Int)) (6 : Int))) % (18446744073709551616 : Int), ((Makoto.Seq.get x0_left (7 : Int)) + (Makoto.Seq.get (MakotoPkg.m_longer.sf_right x0_left (MakotoPkg.m_longer.sf_input x0_src (80 : Int)) (80 : Int)) (7 : Int))) % (18446744073709551616 : Int)] : List Int)

structure m_one.T_Record where
  f_state : List Int
  f_block : List Int
  f_bytes : Int
deriving DecidableEq

def m_one.sf_combine (x0_initial : List Int) (x0_block : List Int) : List Int :=
  ([] : List Int)

def m_one.sf_pad (x0_block : List Int) (x0_start : Int) (x0_end : Int) : List Int :=
  ([] : List Int)

def m_one.sf_mark (x0_block : List Int) (x0_low : Int) (x0_n : Int) : List Int :=
  ([] : List Int)

def m_one.sf_write (x0_words : List Int) (x0_n : Int) : List Int :=
  ([] : List Int)

def m_one.sf_finish (x0_source : MakotoPkg.m_one.T_Record) : List Int :=
  MakotoPkg.m_one.sf_combine (if (x0_source.f_bytes % (64 : Int)) ≥ (56 : Int) then (MakotoPkg.m_one.sf_combine x0_source.f_state (MakotoPkg.m_one.sf_pad (Makoto.Seq.update x0_source.f_block (x0_source.f_bytes % (64 : Int)) (128 : Int)) ((x0_source.f_bytes % (64 : Int)) + (1 : Int)) (64 : Int))) else x0_source.f_state) (MakotoPkg.m_one.sf_mark (if (x0_source.f_bytes % (64 : Int)) ≥ (56 : Int) then (List.replicate (64 : Nat) (0 : Int)) else (MakotoPkg.m_one.sf_pad (Makoto.Seq.update x0_source.f_block (x0_source.f_bytes % (64 : Int)) (128 : Int)) ((x0_source.f_bytes % (64 : Int)) + (1 : Int)) (64 : Int))) ((x0_source.f_bytes * (8 : Int)) % (18446744073709551616 : Int)) (8 : Int))

def m_one.sf_done (x0_source : MakotoPkg.m_one.T_Record) : List Int :=
  MakotoPkg.m_one.sf_write (MakotoPkg.m_one.sf_finish x0_source) (32 : Int)

inductive m_two.T_Mode where
  | v_First | v_Second | v_Second_224 | v_Second_256
deriving DecidableEq

structure m_two.T_Record where
  f_algorithm : MakotoPkg.m_two.T_Mode
  f_state : List Int
  f_block : List Int
  f_low : Int
  f_high : Int
deriving DecidableEq

def m_two.sf_combine (x0_initial : List Int) (x0_block : List Int) : List Int :=
  ([] : List Int)

def m_two.sf_pad (x0_block : List Int) (x0_start : Int) (x0_end : Int) : List Int :=
  ([] : List Int)

def m_two.sf_mark (x0_block : List Int) (x0_high : Int) (x0_low : Int) (x0_n : Int) : List Int :=
  ([] : List Int)

def m_two.sf_at (x0_words : List Int) (x0_i : Int) : Int :=
  (0 : Int)

def m_two.sf_finish (x0_source : MakotoPkg.m_two.T_Record) : List Int :=
  MakotoPkg.m_two.sf_combine (if (x0_source.f_low % (128 : Int)) ≥ (112 : Int) then (MakotoPkg.m_two.sf_combine x0_source.f_state (MakotoPkg.m_two.sf_pad (Makoto.Seq.update x0_source.f_block (x0_source.f_low % (128 : Int)) (128 : Int)) ((x0_source.f_low % (128 : Int)) + (1 : Int)) (128 : Int))) else x0_source.f_state) (MakotoPkg.m_two.sf_mark (if (x0_source.f_low % (128 : Int)) ≥ (112 : Int) then (List.replicate (128 : Nat) (0 : Int)) else (MakotoPkg.m_two.sf_pad (Makoto.Seq.update x0_source.f_block (x0_source.f_low % (128 : Int)) (128 : Int)) ((x0_source.f_low % (128 : Int)) + (1 : Int)) (128 : Int))) (Makoto.bor (64 : Nat) false ((x0_source.f_high * (8 : Int)) % (18446744073709551616 : Int)) (x0_source.f_low / (2305843009213693952 : Int))) ((x0_source.f_low * (8 : Int)) % (18446744073709551616 : Int)) (8 : Int))

def m_two.sf_ready (x0_source : MakotoPkg.m_two.T_Record) (x0_out : List Int) : Prop :=
  ((Makoto.Seq.len x0_out) ≤ (64 : Int)) ∧ (∀ b1_i : Int, (((0 : Int) ≤ b1_i) ∧ (b1_i < (Makoto.Seq.len x0_out))) → ((Makoto.Seq.get x0_out b1_i) = (MakotoPkg.m_two.sf_at (MakotoPkg.m_two.sf_finish x0_source) b1_i)))

def m_slots.sf_step (x0_start : List Int) (x0_extra : List Int) (x0_n : Int) : List Int :=
  @dite (List Int) (((((Makoto.Seq.len x0_start) = (8 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (8 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_start w0)) ∧ ((Makoto.Seq.get x0_start w0) ≤ (255 : Int)))))) ∧ (((Makoto.Seq.len x0_extra) = (2 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (2 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_extra w0)) ∧ ((Makoto.Seq.get x0_extra w0) ≤ (255 : Int))))))) ∧ (((0 : Int) ≤ x0_n) ∧ (x0_n ≤ (2 : Int)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_n = (0 : Int) then x0_start else (let b3_v : List Int := MakotoPkg.m_slots.sf_step x0_start x0_extra (x0_n - (1 : Int)); let b4_a : Int := Makoto.Seq.get b3_v (0 : Int); let b5_b : Int := Makoto.Seq.get b3_v (1 : Int); let b6_c : Int := Makoto.Seq.get b3_v (2 : Int); let b7_d : Int := Makoto.Seq.get b3_v (3 : Int); let b8_e : Int := Makoto.Seq.get b3_v (4 : Int); let b9_f : Int := Makoto.Seq.get b3_v (5 : Int); let b10_g : Int := Makoto.Seq.get b3_v (6 : Int); let b11_h : Int := Makoto.Seq.get b3_v (7 : Int); let b12_delta : Int := Makoto.Seq.get x0_extra (x0_n - (1 : Int)); let b13_offset : Int := Makoto.Seq.get ([(2 : Int), (1 : Int)] : List Int) (x0_n - (1 : Int)); let b14_amount : Int := b12_delta + b13_offset; ([(b4_a + b14_amount) % (256 : Int), b5_b, b6_c, b7_d, b8_e, b9_f, b10_g, b11_h] : List Int))) (fun g0 => ([] : List Int))
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

end MakotoPkg
'
defs=$base
prefix="∀ (x0_data : List Int) (cr0 : MakotoPkg.m_copy.T_Buffer) (t0_0 : MakotoPkg.m_copy.T_Buffer) (x0_ctx : MakotoPkg.m_copy.T_Buffer) (t1_0 : List Int) (x1_ctx : MakotoPkg.m_copy.T_Buffer) (cw4_0 : MakotoPkg.m_copy.T_Buffer) (x2_ctx : MakotoPkg.m_copy.T_Buffer) (cr5 : List Int) (t2_0 : List Int) (x0_full : List Int) (x1_out : List Int) (x1_i : Int) (t3_0 : Bool),
  (h1 : cr0 = MakotoPkg.m_copy.sf_prior) →
  (h2 : t0_0 = cr0) →
  (h3 : x0_ctx = t0_0) →
  (h4 : t1_0 = ([(17 : Int), (27 : Int)] : List Int)) →
  (h5 : x1_ctx = ({ x0_ctx with f_state := t1_0 })) →
  (h6 : cw4_0 = (MakotoPkg.m_copy.sf_absorb x1_ctx x0_data)) →
  (h7 : x2_ctx = cw4_0) →
  (h8 : cr5 = (MakotoPkg.m_copy.sf_send x2_ctx)) →
  (h9 : t2_0 = cr5) →
  (h10 : x0_full = t2_0) →
  (h11 : ((Makoto.Seq.len x1_out) = (2 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (2 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x1_out w0)) ∧ ((Makoto.Seq.get x1_out w0) ≤ (255 : Int)))))) →
  (h12 : x1_i ≤ (2 : Int)) →
  (h13 : (Makoto.Seq.subrange x1_out (0 : Int) x1_i) = (Makoto.Seq.subrange x0_full (0 : Int) x1_i)) →
  (h14 : t3_0 = (decide (x1_i < (2 : Int)))) →
  (h15 : t3_0 = false) →
  x1_out = (Makoto.Seq.subrange (MakotoPkg.m_copy.sf_send (MakotoPkg.m_copy.sf_absorb MakotoPkg.m_copy.sf_target x0_data)) (0 : Int) (2 : Int))"
claim 0 prefix "$prefix"
mutate() {
    changed=$(printf '%s\n' "$2" | sed "$3")
    [ "$changed" != "$2" ] || exit 1
    claim 3 "$1" "$changed"
}
bad_schema() {
    defs=$(printf '%s\n' "$base" | sed "$3")
    defs="$defs
"
    [ "$defs" != "$base" ] || exit 1
    claim 3 "$1" "$2"
    defs=$base
}
mutate absent "$prefix" '/(h1 /d'
mutate literal "$prefix" '/(h4 /s/17/18/'
mutate field "$prefix" '/(h5 /s/f_state/f_block/'
mutate intake "$prefix" '/(h6 /s/x1_ctx/x0_ctx/'
mutate application "$prefix" '/(h8 /s/x2_ctx/x1_ctx/'
mutate complete "$prefix" '/(h10 /d'
mutate size "$prefix" '/(h11 /s/(2 : Int)/(3 : Int)/g'
mutate gate "$prefix" '/(h12 /d'
mutate offset "$prefix" '/(h13 /s/(0 : Int)/(1 : Int)/'
mutate comparison "$prefix" '/(h14 /s/</>/'
mutate decision "$prefix" '/(h15 /s/false/true/'
mutate origin "$prefix" "\$s/sf_target/sf_prior/"
mutate count "$prefix" "\$s/(2 : Int)/(1 : Int)/"
bad_schema width "$prefix" 's/(3 : Nat)/(4 : Nat)/'
bad_schema nonzero "$prefix" 's/f_block := (\[(0/f_block := ([(1/'
bad_schema stale "$prefix" 's/(27 : Int)/(26 : Int)/'
bad_schema counter "$prefix" 's/f_bytes := (0/f_bytes := (1/'
bad_schema type "$prefix" 's/f_bytes : Int/f_bytes : Bool/'
bad_schema receiver "$prefix" 's/x0_b : MakotoPkg.m_copy.T_Buffer/x0_b : Int/'
short="∀ (x0_input : List Int) (x0_limit : Int),
  (h1 : ((Makoto.Seq.len x0_input) = (64 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (64 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_input w0)) ∧ ((Makoto.Seq.get x0_input w0) ≤ (255 : Int)))))) →
  (h2 : ((16 : Int) ≤ x0_limit) ∧ (x0_limit ≤ (64 : Int))) →
  ((Makoto.Seq.len (if x0_limit = (16 : Int) then (MakotoPkg.m_short.sf_base x0_input (16 : Int)) else (Makoto.Seq.update (MakotoPkg.m_short.sf_extend x0_input (x0_limit - (1 : Int))) (x0_limit - (1 : Int)) ((((2 : Int) + (3 : Int)) + x0_limit + (1 : Int)) % (4294967296 : Int))))) = (64 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (64 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get (if x0_limit = (16 : Int) then (MakotoPkg.m_short.sf_base x0_input (16 : Int)) else (Makoto.Seq.update (MakotoPkg.m_short.sf_extend x0_input (x0_limit - (1 : Int))) (x0_limit - (1 : Int)) ((((2 : Int) + (3 : Int)) + x0_limit + (1 : Int)) % (4294967296 : Int)))) w0)) ∧ ((Makoto.Seq.get (if x0_limit = (16 : Int) then (MakotoPkg.m_short.sf_base x0_input (16 : Int)) else (Makoto.Seq.update (MakotoPkg.m_short.sf_extend x0_input (x0_limit - (1 : Int))) (x0_limit - (1 : Int)) ((((2 : Int) + (3 : Int)) + x0_limit + (1 : Int)) % (4294967296 : Int)))) w0) ≤ (4294967295 : Int)))))"
long="∀ (x0_input : List Int) (x0_limit : Int),
  (h1 : ((Makoto.Seq.len x0_input) = (128 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (128 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_input w0)) ∧ ((Makoto.Seq.get x0_input w0) ≤ (255 : Int)))))) →
  (h2 : ((16 : Int) ≤ x0_limit) ∧ (x0_limit ≤ (80 : Int))) →
  ((Makoto.Seq.len (if x0_limit = (16 : Int) then (MakotoPkg.m_long.sf_base x0_input (128 : Int)) else (Makoto.Seq.update (MakotoPkg.m_long.sf_extend x0_input (x0_limit - (1 : Int))) (x0_limit - (1 : Int)) ((((2 : Int) + (3 : Int)) + x0_limit + (1 : Int)) % (18446744073709551616 : Int))))) = (80 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (80 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get (if x0_limit = (16 : Int) then (MakotoPkg.m_long.sf_base x0_input (128 : Int)) else (Makoto.Seq.update (MakotoPkg.m_long.sf_extend x0_input (x0_limit - (1 : Int))) (x0_limit - (1 : Int)) ((((2 : Int) + (3 : Int)) + x0_limit + (1 : Int)) % (18446744073709551616 : Int)))) w0)) ∧ ((Makoto.Seq.get (if x0_limit = (16 : Int) then (MakotoPkg.m_long.sf_base x0_input (128 : Int)) else (Makoto.Seq.update (MakotoPkg.m_long.sf_extend x0_input (x0_limit - (1 : Int))) (x0_limit - (1 : Int)) ((((2 : Int) + (3 : Int)) + x0_limit + (1 : Int)) % (18446744073709551616 : Int)))) w0) ≤ (18446744073709551615 : Int)))))"
claim 0 short "$short"
claim 0 long "$long"
mutate array_domain "$short" '/(h1 /d'
mutate array_width "$long" '/(h1 /s/(128 : Int)/(127 : Int)/g'
mutate array_lower "$long" '/(h2 /s/(16 : Int)/(15 : Int)/'
mutate array_count "$short" '/(h2 /s/(64 : Int)/(65 : Int)/'
mutate array_root "$long" "\$s/sf_base/sf_other/g"
mutate array_prior "$short" "\$s/sf_extend/sf_other/g"
mutate array_shifted "$long" "\$s/x0_limit - (1/x0_limit - (2/g"
mutate array_bounded "$short" "\$s/4294967296/4294967297/g"
mutate array_word "$long" "\$s/18446744073709551615/255/"
mutate array_alias "$short" 's/x0_limit/w0/g'
bad_schema array_basis "$long" 's/(80 : Nat)/(79 : Nat)/'
bad_schema array_fresh "$short" 's/(64 : Nat) (0 : Int)/(64 : Nat) (4294967296 : Int)/'
bad_schema array_signed "$short" 's/(32 : Nat) false/(32 : Nat) true/'
bad_schema array_output "$long" 's/(64 : Nat) false/(65 : Nat) false/'
bad_schema array_countdown "$short" 's/x0_limit - (1/x0_limit - (2/g'
bad_schema array_unbounded "$long" 's/ % (18446744073709551616 : Int)//'
bad_schema array_modulus "$short" 's/4294967296/4294967297/'
bad_schema array_copied "$long" 's/update b3_prev/update x0_input/g'
bad_schema array_shadow "$short" 's/b8_val/b3_prev/g'
bad_schema array_offdomain "$long" 's/≤ x0_limit/< x0_limit/g'
bad_schema array_stop "$short" 's/if c1 : x0_limit = (16/if c1 : x0_limit = (17/'
lanes="∀ (x0_seed : List Int) (x0_src : List Int) (x3_schedule : List Int) (x3_i : Int) (t25_0 : Bool) (x6_i : Int) (x1_a : Int) (x1_b : Int) (x1_c : Int) (x1_d : Int) (x1_e : Int) (x1_f : Int) (x1_g : Int) (x1_h : Int) (t58_0 : Bool) (t85_0 : Int) (t86_0 : Int) (t87_0 : Int) (t88_0 : Int) (x1_state : List Int) (t89_0 : Int) (t90_0 : Int) (t91_0 : Int) (t92_0 : Int) (x2_state : List Int) (t93_0 : Int) (t94_0 : Int) (t95_0 : Int) (t96_0 : Int) (x3_state : List Int) (t97_0 : Int) (t98_0 : Int) (t99_0 : Int) (t100_0 : Int) (x4_state : List Int) (t101_0 : Int) (t102_0 : Int) (t103_0 : Int) (t104_0 : Int) (x5_state : List Int) (t105_0 : Int) (t106_0 : Int) (t107_0 : Int) (t108_0 : Int) (x6_state : List Int) (t109_0 : Int) (t110_0 : Int) (t111_0 : Int) (t112_0 : Int) (x7_state : List Int) (t113_0 : Int) (t114_0 : Int) (t115_0 : Int) (t116_0 : Int) (x8_state : List Int),
  (h1 : ((Makoto.Seq.len x0_seed) = (8 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (8 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_seed w0)) ∧ ((Makoto.Seq.get x0_seed w0) ≤ (4294967295 : Int)))))) →
  (h15 : ((16 : Int) ≤ x3_i) ∧ (x3_i ≤ (64 : Int))) →
  (h16 : x3_schedule = (MakotoPkg.m_lanes.sf_input x0_src x3_i)) →
  (h17 : t25_0 = (decide (x3_i < (64 : Int)))) →
  (h18 : t25_0 = false) →
  (h72 : x6_i ≤ (64 : Int)) →
  (h73 : ([x1_a, x1_b, x1_c, x1_d, x1_e, x1_f, x1_g, x1_h] : List Int) = (MakotoPkg.m_lanes.sf_right x0_seed x3_schedule x6_i)) →
  (h74 : t58_0 = (decide (x6_i < (64 : Int)))) →
  (h75 : t58_0 = false) →
  (h76 : t85_0 = (0 : Int)) →
  (h79 : t86_0 = (0 : Int)) →
  (h82 : t87_0 = (Makoto.Seq.get x0_seed t86_0)) →
  (h84 : t88_0 = ((t87_0 + x1_a) % (4294967296 : Int))) →
  (h86 : x1_state = (Makoto.Seq.update x0_seed t85_0 t88_0)) →
  (h88 : t89_0 = (1 : Int)) →
  (h91 : t90_0 = (1 : Int)) →
  (h94 : t91_0 = (Makoto.Seq.get x1_state t90_0)) →
  (h96 : t92_0 = ((t91_0 + x1_b) % (4294967296 : Int))) →
  (h98 : x2_state = (Makoto.Seq.update x1_state t89_0 t92_0)) →
  (h100 : t93_0 = (2 : Int)) →
  (h103 : t94_0 = (2 : Int)) →
  (h106 : t95_0 = (Makoto.Seq.get x2_state t94_0)) →
  (h108 : t96_0 = ((t95_0 + x1_c) % (4294967296 : Int))) →
  (h110 : x3_state = (Makoto.Seq.update x2_state t93_0 t96_0)) →
  (h112 : t97_0 = (3 : Int)) →
  (h115 : t98_0 = (3 : Int)) →
  (h118 : t99_0 = (Makoto.Seq.get x3_state t98_0)) →
  (h120 : t100_0 = ((t99_0 + x1_d) % (4294967296 : Int))) →
  (h122 : x4_state = (Makoto.Seq.update x3_state t97_0 t100_0)) →
  (h124 : t101_0 = (4 : Int)) →
  (h127 : t102_0 = (4 : Int)) →
  (h130 : t103_0 = (Makoto.Seq.get x4_state t102_0)) →
  (h132 : t104_0 = ((t103_0 + x1_e) % (4294967296 : Int))) →
  (h134 : x5_state = (Makoto.Seq.update x4_state t101_0 t104_0)) →
  (h136 : t105_0 = (5 : Int)) →
  (h139 : t106_0 = (5 : Int)) →
  (h142 : t107_0 = (Makoto.Seq.get x5_state t106_0)) →
  (h144 : t108_0 = ((t107_0 + x1_f) % (4294967296 : Int))) →
  (h146 : x6_state = (Makoto.Seq.update x5_state t105_0 t108_0)) →
  (h148 : t109_0 = (6 : Int)) →
  (h151 : t110_0 = (6 : Int)) →
  (h154 : t111_0 = (Makoto.Seq.get x6_state t110_0)) →
  (h156 : t112_0 = ((t111_0 + x1_g) % (4294967296 : Int))) →
  (h158 : x7_state = (Makoto.Seq.update x6_state t109_0 t112_0)) →
  (h160 : t113_0 = (7 : Int)) →
  (h163 : t114_0 = (7 : Int)) →
  (h166 : t115_0 = (Makoto.Seq.get x7_state t114_0)) →
  (h168 : t116_0 = ((t115_0 + x1_h) % (4294967296 : Int))) →
  (h170 : x8_state = (Makoto.Seq.update x7_state t113_0 t116_0)) →
  x8_state = (MakotoPkg.m_lanes.sf_zip x0_seed x0_src)"
longer="∀ (x0_seed : List Int) (x0_src : List Int) (x3_schedule : List Int) (x4_i : Int) (t13_0 : Bool) (x7_i : Int) (x1_a : Int) (x1_b : Int) (x1_c : Int) (x1_d : Int) (x1_e : Int) (x1_f : Int) (x1_g : Int) (x1_h : Int) (t46_0 : Bool) (t73_0 : Int) (t74_0 : Int) (t75_0 : Int) (t76_0 : Int) (x1_state : List Int) (t77_0 : Int) (t78_0 : Int) (t79_0 : Int) (t80_0 : Int) (x2_state : List Int) (t81_0 : Int) (t82_0 : Int) (t83_0 : Int) (t84_0 : Int) (x3_state : List Int) (t85_0 : Int) (t86_0 : Int) (t87_0 : Int) (t88_0 : Int) (x4_state : List Int) (t89_0 : Int) (t90_0 : Int) (t91_0 : Int) (t92_0 : Int) (x5_state : List Int) (t93_0 : Int) (t94_0 : Int) (t95_0 : Int) (t96_0 : Int) (x6_state : List Int) (t97_0 : Int) (t98_0 : Int) (t99_0 : Int) (t100_0 : Int) (x7_state : List Int) (t101_0 : Int) (t102_0 : Int) (t103_0 : Int) (t104_0 : Int) (x8_state : List Int),
  (h1 : ((Makoto.Seq.len x0_seed) = (8 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (8 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_seed w0)) ∧ ((Makoto.Seq.get x0_seed w0) ≤ (18446744073709551615 : Int)))))) →
  (h17 : ((16 : Int) ≤ x4_i) ∧ (x4_i ≤ (80 : Int))) →
  (h18 : x3_schedule = (MakotoPkg.m_longer.sf_input x0_src x4_i)) →
  (h19 : t13_0 = (decide (x4_i < (80 : Int)))) →
  (h20 : t13_0 = false) →
  (h74 : x7_i ≤ (80 : Int)) →
  (h75 : ([x1_a, x1_b, x1_c, x1_d, x1_e, x1_f, x1_g, x1_h] : List Int) = (MakotoPkg.m_longer.sf_right x0_seed x3_schedule x7_i)) →
  (h76 : t46_0 = (decide (x7_i < (80 : Int)))) →
  (h77 : t46_0 = false) →
  (h78 : t73_0 = (0 : Int)) →
  (h81 : t74_0 = (0 : Int)) →
  (h84 : t75_0 = (Makoto.Seq.get x0_seed t74_0)) →
  (h86 : t76_0 = ((t75_0 + x1_a) % (18446744073709551616 : Int))) →
  (h88 : x1_state = (Makoto.Seq.update x0_seed t73_0 t76_0)) →
  (h90 : t77_0 = (1 : Int)) →
  (h93 : t78_0 = (1 : Int)) →
  (h96 : t79_0 = (Makoto.Seq.get x1_state t78_0)) →
  (h98 : t80_0 = ((t79_0 + x1_b) % (18446744073709551616 : Int))) →
  (h100 : x2_state = (Makoto.Seq.update x1_state t77_0 t80_0)) →
  (h102 : t81_0 = (2 : Int)) →
  (h105 : t82_0 = (2 : Int)) →
  (h108 : t83_0 = (Makoto.Seq.get x2_state t82_0)) →
  (h110 : t84_0 = ((t83_0 + x1_c) % (18446744073709551616 : Int))) →
  (h112 : x3_state = (Makoto.Seq.update x2_state t81_0 t84_0)) →
  (h114 : t85_0 = (3 : Int)) →
  (h117 : t86_0 = (3 : Int)) →
  (h120 : t87_0 = (Makoto.Seq.get x3_state t86_0)) →
  (h122 : t88_0 = ((t87_0 + x1_d) % (18446744073709551616 : Int))) →
  (h124 : x4_state = (Makoto.Seq.update x3_state t85_0 t88_0)) →
  (h126 : t89_0 = (4 : Int)) →
  (h129 : t90_0 = (4 : Int)) →
  (h132 : t91_0 = (Makoto.Seq.get x4_state t90_0)) →
  (h134 : t92_0 = ((t91_0 + x1_e) % (18446744073709551616 : Int))) →
  (h136 : x5_state = (Makoto.Seq.update x4_state t89_0 t92_0)) →
  (h138 : t93_0 = (5 : Int)) →
  (h141 : t94_0 = (5 : Int)) →
  (h144 : t95_0 = (Makoto.Seq.get x5_state t94_0)) →
  (h146 : t96_0 = ((t95_0 + x1_f) % (18446744073709551616 : Int))) →
  (h148 : x6_state = (Makoto.Seq.update x5_state t93_0 t96_0)) →
  (h150 : t97_0 = (6 : Int)) →
  (h153 : t98_0 = (6 : Int)) →
  (h156 : t99_0 = (Makoto.Seq.get x6_state t98_0)) →
  (h158 : t100_0 = ((t99_0 + x1_g) % (18446744073709551616 : Int))) →
  (h160 : x7_state = (Makoto.Seq.update x6_state t97_0 t100_0)) →
  (h162 : t101_0 = (7 : Int)) →
  (h165 : t102_0 = (7 : Int)) →
  (h168 : t103_0 = (Makoto.Seq.get x7_state t102_0)) →
  (h170 : t104_0 = ((t103_0 + x1_h) % (18446744073709551616 : Int))) →
  (h172 : x8_state = (Makoto.Seq.update x7_state t101_0 t104_0)) →
  x8_state = (MakotoPkg.m_longer.sf_zip x0_seed x0_src)"
claim 0 lanes "$lanes"
claim 0 longer "$longer"
mutate pair_arity "$lanes" '/(h1 /s/(8 : Int)/(9 : Int)/g'
mutate pair_prepare "$longer" '/(h18 /s/sf_input/sf_other/'
mutate pair_range "$lanes" '/(h15 /d'
mutate pair_comparison "$longer" '/(h19 /s/</>/'
mutate pair_exit "$lanes" '/(h18 /s/false/true/'
mutate pair_bound "$longer" '/(h74 /d'
mutate pair_output "$lanes" '/(h73 /s/x1_b, x1_c/x1_c, x1_b/'
mutate pair_callback "$longer" '/(h75 /s/sf_right/sf_other/'
mutate pair_final "$lanes" '/(h75 /d'
mutate pair_write "$lanes" '/(h76 /s/(0 : Int)/(1 : Int)/'
mutate pair_read "$longer" '/(h81 /s/(0 : Int)/(1 : Int)/'
mutate pair_source "$lanes" '/(h94 /s/x1_state/x0_seed/'
mutate pair_modulus "$longer" '/(h86 /s/18446744073709551616/17/'
mutate pair_operand "$lanes" '/(h84 /s/x1_a/x1_b/'
mutate pair_assignment "$longer" '/(h88 /d'
mutate pair_missing "$lanes" '/(h170 /d'
mutate pair_result "$longer" "\$s/x8_state/x7_state/"
bad_schema pair_def_data "$lanes" 's/sf_input x0_src/sf_input x0_left/'
bad_schema pair_def_arity "$longer" 's/(80 : Int)/(79 : Int)/'
bad_schema pair_def_operator "$lanes" 's/) + (Makoto.Seq.get/) - (Makoto.Seq.get/'
bad_schema pair_def_index "$longer" 's/x0_left (5 : Int)/x0_left (6 : Int)/'
bad_schema pair_def_final "$lanes" 's/4294967296/4294967297/'
bad_schema pair_def_type "$longer" 's/x0_count : Int/x0_count : Bool/'
one="∀ (x0_source : MakotoPkg.m_one.T_Record) (x0_state : List Int) (x0_block : List Int) (t0_0 : Int) (t1_0 : Int) (x0_used : Int) (t2_0 : Int) (x1_block : List Int) (t3_0 : Int) (cw8_0 : List Int) (x2_block : List Int) (t4_0 : Bool) (cw11_0 : List Int) (x1_state : List Int) (t5_0 : List Int) (x3_block : List Int) (x2_state : List Int) (x4_block : List Int) (t6_0 : Int) (t7_0 : Int) (cw16_0 : List Int) (x5_block : List Int) (cw17_0 : List Int) (x3_state : List Int) (x1_digest : List Int) (x1_i : Int) (t8_0 : Bool),
  (h2 : x0_state = x0_source.f_state) →
  (h4 : x0_block = x0_source.f_block) →
  (h6 : t0_0 = x0_source.f_bytes) →
  (h8 : t1_0 = (t0_0 % (64 : Int))) →
  (h10 : x0_used = t1_0) →
  (h12 : t2_0 = x0_used) →
  (h15 : x1_block = (Makoto.Seq.update x0_block t2_0 (128 : Int))) →
  (h17 : t3_0 = (x0_used + (1 : Int))) →
  (h21 : cw8_0 = (MakotoPkg.m_one.sf_pad x1_block t3_0 (64 : Int))) →
  (h22 : x2_block = cw8_0) →
  (h23 : t4_0 = (decide (x0_used ≥ (56 : Int)))) →
  (h27 : (t4_0 = true) → (cw11_0 = (MakotoPkg.m_one.sf_combine x0_state x2_block))) →
  (h28 : (t4_0 = true) → (x1_state = cw11_0)) →
  (h29 : (t4_0 = true) → (t5_0 = (List.replicate (64 : Nat) (0 : Int)))) →
  (h31 : (t4_0 = true) → (x3_block = t5_0)) →
  (h33 : (t4_0 = true) → (x2_state = x1_state)) →
  (h34 : (t4_0 = false) → (x2_state = x0_state)) →
  (h35 : (t4_0 = true) → (x4_block = x3_block)) →
  (h36 : (t4_0 = false) → (x4_block = x2_block)) →
  (h37 : t6_0 = x0_source.f_bytes) →
  (h39 : t7_0 = ((t6_0 * (8 : Int)) % (18446744073709551616 : Int))) →
  (h43 : cw16_0 = (MakotoPkg.m_one.sf_mark x4_block t7_0 (8 : Int))) →
  (h44 : x5_block = cw16_0) →
  (h47 : cw17_0 = (MakotoPkg.m_one.sf_combine x2_state x5_block)) →
  (h48 : x3_state = cw17_0) →
  (h55 : x1_i ≤ (32 : Int)) →
  (h56 : x1_digest = (MakotoPkg.m_one.sf_write x3_state x1_i)) →
  (h57 : t8_0 = (decide (x1_i < (32 : Int)))) →
  (h58 : t8_0 = false) →
  x1_digest = (MakotoPkg.m_one.sf_done x0_source)"
two="∀ (x0_source : MakotoPkg.m_two.T_Record) (x0_out : List Int) (t0_0 : MakotoPkg.m_two.T_Mode) (t1_0 : Int) (t1_1 : Int) (t1_2 : Int) (t1_3 : Int) (t1_4 : Int) (x0_width : Int) (t2_0 : Int) (t3_0 : Bool) (x0_state : List Int) (x0_block : List Int) (t4_0 : Int) (t5_0 : Int) (x0_used : Int) (t6_0 : Int) (x1_block : List Int) (t7_0 : Int) (cw19_0 : List Int) (x2_block : List Int) (t8_0 : Bool) (cw22_0 : List Int) (x1_state : List Int) (t9_0 : List Int) (x3_block : List Int) (x2_state : List Int) (x4_block : List Int) (t10_0 : Int) (t11_0 : Int) (t12_0 : Int) (t13_0 : Int) (x0_high_bits : Int) (t14_0 : Int) (t15_0 : Int) (cw32_0 : List Int) (x5_block : List Int) (cw33_0 : List Int) (x3_state : List Int) (x1_out : List Int) (x1_i : Int) (t16_0 : Bool),
  (h3 : t0_0 = x0_source.f_algorithm) →
  (h5 : (t0_0 = MakotoPkg.m_two.T_Mode.v_First) → (t1_0 = (48 : Int))) →
  (h7 : (t0_0 = MakotoPkg.m_two.T_Mode.v_Second) → (t1_1 = (64 : Int))) →
  (h9 : (t0_0 = MakotoPkg.m_two.T_Mode.v_Second_224) → (t1_2 = (28 : Int))) →
  (h11 : (t0_0 = MakotoPkg.m_two.T_Mode.v_Second_256) → (t1_3 = (32 : Int))) →
  (h13 : (t0_0 = MakotoPkg.m_two.T_Mode.v_First) → (t1_4 = t1_0)) →
  (h14 : (t0_0 = MakotoPkg.m_two.T_Mode.v_Second) → (t1_4 = t1_1)) →
  (h15 : (t0_0 = MakotoPkg.m_two.T_Mode.v_Second_224) → (t1_4 = t1_2)) →
  (h16 : (t0_0 = MakotoPkg.m_two.T_Mode.v_Second_256) → (t1_4 = t1_3)) →
  (h17 : x0_width = t1_4) →
  (h19 : t2_0 = (Makoto.Seq.len x0_out)) →
  (h21 : t3_0 = (decide (t2_0 ≠ x0_width))) →
  (h22 : t3_0 = false) →
  (h23 : x0_state = x0_source.f_state) →
  (h25 : x0_block = x0_source.f_block) →
  (h27 : t4_0 = x0_source.f_low) →
  (h29 : t5_0 = (t4_0 % (128 : Int))) →
  (h31 : x0_used = t5_0) →
  (h33 : t6_0 = x0_used) →
  (h36 : x1_block = (Makoto.Seq.update x0_block t6_0 (128 : Int))) →
  (h38 : t7_0 = (x0_used + (1 : Int))) →
  (h42 : cw19_0 = (MakotoPkg.m_two.sf_pad x1_block t7_0 (128 : Int))) →
  (h43 : x2_block = cw19_0) →
  (h44 : t8_0 = (decide (x0_used ≥ (112 : Int)))) →
  (h48 : (t8_0 = true) → (cw22_0 = (MakotoPkg.m_two.sf_combine x0_state x2_block))) →
  (h49 : (t8_0 = true) → (x1_state = cw22_0)) →
  (h50 : (t8_0 = true) → (t9_0 = (List.replicate (128 : Nat) (0 : Int)))) →
  (h52 : (t8_0 = true) → (x3_block = t9_0)) →
  (h54 : (t8_0 = true) → (x2_state = x1_state)) →
  (h55 : (t8_0 = false) → (x2_state = x0_state)) →
  (h56 : (t8_0 = true) → (x4_block = x3_block)) →
  (h57 : (t8_0 = false) → (x4_block = x2_block)) →
  (h58 : t10_0 = x0_source.f_high) →
  (h60 : t11_0 = ((t10_0 * (8 : Int)) % (18446744073709551616 : Int))) →
  (h62 : t12_0 = x0_source.f_low) →
  (h64 : t13_0 = (t12_0 / (2305843009213693952 : Int))) →
  (h66 : x0_high_bits = (Makoto.bor (64 : Nat) false t11_0 t13_0)) →
  (h68 : t14_0 = x0_source.f_low) →
  (h70 : t15_0 = ((t14_0 * (8 : Int)) % (18446744073709551616 : Int))) →
  (h74 : cw32_0 = (MakotoPkg.m_two.sf_mark x4_block x0_high_bits t15_0 (8 : Int))) →
  (h75 : x5_block = cw32_0) →
  (h78 : cw33_0 = (MakotoPkg.m_two.sf_combine x2_state x5_block)) →
  (h79 : x3_state = cw33_0) →
  (h84 : (Makoto.Seq.len x1_out) = (Makoto.Seq.len x0_out)) →
  (h85 : x1_i ≤ x0_width) →
  (h86 : ∀ b0_j : Int, (((0 : Int) ≤ b0_j) ∧ (b0_j < x1_i)) → ((Makoto.Seq.get x1_out b0_j) = (MakotoPkg.m_two.sf_at x3_state b0_j))) →
  (h87 : t16_0 = (decide (x1_i < x0_width))) →
  (h88 : t16_0 = false) →
  (true = true) → (MakotoPkg.m_two.sf_ready x0_source x1_out)"
claim 0 one "$one"
claim 0 two "$two"
mutate out_initial "$one" '/(h2 /d'
mutate out_type "$two" '/(h3 /d'
mutate out_select "$two" '/(h7 /s/64/65/'
mutate out_arms "$two" '/(h16 /d'
mutate out_size "$two" '/(h21 /s/≠/=/'
mutate out_count "$two" '/(h22 /s/false/true/'
mutate out_position "$one" '/(h8 /s/64/63/'
mutate out_byte "$two" '/(h36 /s/128/129/'
mutate out_next "$one" '/(h17 /s/(1 : Int)/(2 : Int)/'
mutate out_padding "$two" '/(h42 /s/sf_pad/sf_other/'
mutate out_boundary "$one" '/(h23 /s/56/57/'
mutate out_source "$two" '/(h48 /s/x2_block/x0_block/'
mutate out_reset "$two" '/(h50 /s/(0 : Int)/(1 : Int)/'
mutate out_keep "$one" '/(h34 /d'
mutate out_prior "$two" '/(h57 /s/x2_block/x1_block/'
mutate out_bits "$one" '/(h39 /s/(8 : Int)/(7 : Int)/'
mutate out_high "$two" '/(h58 /s/f_high/f_low/'
mutate out_low "$two" '/(h64 /s/2305843009213693952/1/'
mutate out_write "$one" '/(h43 /s/sf_mark/sf_other/'
mutate out_finish "$two" '/(h78 /s/x5_block/x4_block/'
mutate out_exit "$one" '/(h58 /s/false/true/'
mutate out_len "$two" '/(h84 /d'
mutate out_missing "$two" '/(h85 /d'
mutate out_body "$two" '/(h86 /s/b0_j < x1_i/b0_j < x0_i/'
mutate out_bind "$two" '/(h86 /s/b0_j/x1_i/g'
mutate out_short "$two" '/(h87 /s/</>/'
mutate out_result "$one" "\$s/x1_digest/x2_digest/"
bad_schema wrapper_selector "$two" 's/v_Second_256/v_Alternate/g'
bad_schema wrapper_actual "$one" 's/sf_pad (Makoto.Seq.update/sf_other (Makoto.Seq.update/'
bad_schema wrapper_reset "$two" 's/replicate (128/replicate (127/'
bad_schema wrapper_low "$one" 's/f_bytes \* (8/f_bytes * (4/'
bad_schema wrapper_alias "$two" 's/sf_combine (if/sf_other (if/'
bad_schema wrapper_length "$one" 's/sf_finish x0_source) (32/sf_finish x0_source) (31/'
bad_schema wrapper_arity "$two" 's/sf_at (MakotoPkg/sf_other (MakotoPkg/'
bad_schema wrapper_scope "$two" 's/b1_i/x0_out/g'
bad_schema wrapper_range "$two" 's/≤ (64 : Int)/≤ (63 : Int)/'
slots="∀ (x0_source : List Int) (x0_values : List Int) (x0_list : List Int) (t0_0 : Bool) (x1_a : Int) (x1_b : Int) (x1_c : Int) (x1_d : Int) (x1_e : Int) (x1_f : Int) (x1_g : Int) (x1_h : Int) (x1_pos : Int) (x2_a : Int) (x2_pos : Int) (t1_0 : Int) (t2_0 : Int) (t3_0 : Int) (t4_0 : Int) (t5_0 : Int) (t6_0 : Int),
  (h1 : ((Makoto.Seq.len x0_source) = (8 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (8 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_source w0)) ∧ ((Makoto.Seq.get x0_source w0) ≤ (255 : Int)))))) →
  (h2 : ((Makoto.Seq.len x0_values) = (2 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (2 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_values w0)) ∧ ((Makoto.Seq.get x0_values w0) ≤ (255 : Int)))))) →
  (h3 : ((0 : Int) ≤ x1_pos) ∧ (x1_pos ≤ (18446744073709551615 : Int))) →
  (h4 : ([x1_a, x1_b, x1_c, x1_d, x1_e, x1_f, x1_g, x1_h] : List Int) = (MakotoPkg.m_slots.sf_step x0_source x0_values x1_pos)) →
  (h5 : t0_0 = (decide (x1_pos < (2 : Int)))) →
  (h6 : t0_0 = true) →
  (h7 : t1_0 = x1_pos) →
  (h8 : t2_0 = (Makoto.Seq.get x0_values t1_0)) →
  (h9 : x0_list = ([(2 : Int), (1 : Int)] : List Int)) →
  (h10 : t3_0 = (Makoto.Seq.get x0_list x1_pos)) →
  (h11 : t4_0 = (t2_0 + t3_0)) →
  (h12 : x2_a = ((x1_a + t4_0) % (256 : Int))) →
  (h13 : t5_0 = x1_pos) →
  (h14 : t6_0 = (t5_0 + (1 : Int))) →
  (h15 : x2_pos = t6_0) →
  ([x2_a, x1_b, x1_c, x1_d, x1_e, x1_f, x1_g, x1_h] : List Int) = (MakotoPkg.m_slots.sf_step x0_source x0_values x2_pos)"
claim 0 slots "$slots"
mutate slots_input "$slots" '/(h1 /d'
mutate slots_count "$slots" '/(h2 /s/(2 : Int)/(3 : Int)/g'
mutate slots_negative "$slots" '/(h3 /d'
mutate slots_initial "$slots" '/(h4 /s/x1_c, x1_d/x1_d, x1_c/'
mutate slots_function "$slots" '/(h4 /s/sf_step/sf_other/'
mutate slots_test "$slots" '/(h5 /s/</≤/'
mutate slots_exit "$slots" '/(h6 /s/true/false/'
mutate slots_cursor "$slots" '/(h7 /s/x1_pos/x2_pos/'
mutate slots_read "$slots" '/(h8 /s/x0_values/x0_source/'
mutate slots_values "$slots" '/(h9 /s/(2 : Int)/(3 : Int)/'
mutate slots_missing "$slots" '/(h10 /d'
mutate slots_order "$slots" '/(h11 /s/t2_0 + t3_0/t3_0 + t2_0/'
mutate slots_alias "$slots" '/(h11 /s/t2_0/t4_0/'
mutate slots_modulus "$slots" '/(h12 /s/256/255/'
mutate slots_increment "$slots" '/(h14 /s/(1 : Int)/(2 : Int)/'
mutate slots_next "$slots" '/(h15 /d'
mutate slots_result "$slots" "\$s/x1_h/x1_g/"
mutate slots_type "$slots" 's/t4_0 : Int/t4_0 : Bool/'
bad_schema slots_guard "$slots" '/@dite .*x0_extra/s/≤ (255 : Int)/≤ (254 : Int)/'
bad_schema slots_link "$slots" 's/sf_step x0_start/sf_step x0_extra/'
bad_schema slots_case "$slots" '/@dite .*x0_extra/s/n = (0 : Int)/n = (1 : Int)/'
bad_schema slots_previous "$slots" '/@dite .*x0_extra/s/x0_n - (1/x0_n - (2/'
bad_schema slots_field "$slots" 's/get b3_v (0 : Int)/get b3_v (1 : Int)/'
bad_schema slots_duplicate "$slots" 's/b13_offset/b12_delta/g'
bad_schema slots_table "$slots" 's/get (\[(2 : Int), (1 : Int)\]/get ([(2 : Int), (0 : Int)]/'
bad_schema slots_amount "$slots" 's/b12_delta + b13_offset/b13_offset + b12_delta/'
bad_schema slots_capture "$slots" 's/b14_amount/x0_n/g'
bad_schema slots_tail "$slots" 's/b10_g, b11_h/b11_h, b10_g/'
bad_schema slots_measure "$slots" 's/termination_by (x0_n + (1/termination_by (x0_n + (2/'
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Source layout controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 0 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 ]
    grep -q '^total 2804 .* layoutcheck 9 open 0$' "$tmp/out"
    echo 'Established all 2804 pinned Norito statements.'
fi
