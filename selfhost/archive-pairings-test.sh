#!/bin/sh
# Check array writes, reads and a malformed compact header without evidence.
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
    "$derive" archive-coverage-v81 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* pairings 1 open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

inductive m_pair.T_Packing where
  | v_Wide | v_Thin | v_Byte
deriving DecidableEq
instance : Inhabited MakotoPkg.m_pair.T_Packing := ⟨MakotoPkg.m_pair.T_Packing.v_Wide⟩

def m_pair.sf_width (x0_layout : MakotoPkg.m_pair.T_Packing) : Int :=
  match x0_layout with | MakotoPkg.m_pair.T_Packing.v_Wide => (9 : Int) | MakotoPkg.m_pair.T_Packing.v_Thin => (2 : Int) | MakotoPkg.m_pair.T_Packing.v_Byte => (1 : Int)

def m_pair.sf_written (x0_before : List Int) (x0_after : List Int) (x0_at : Int) (x0_next : Int) : Prop :=
  ((((0 : Int) ≤ x0_at) ∧ ((x0_at ≤ x0_next) ∧ (x0_next ≤ (Makoto.Seq.len x0_after)))) ∧ ((Makoto.Seq.len x0_before) = (Makoto.Seq.len x0_after))) ∧ (∀ b4_i : Int, (((0 : Int) ≤ b4_i) ∧ (b4_i < (Makoto.Seq.len x0_before))) → (((b4_i < x0_at) ∨ (b4_i ≥ x0_next)) → ((Makoto.Seq.get x0_after b4_i) = (Makoto.Seq.get x0_before b4_i))))

def m_pair.sf_word (x0_data : List Int) (x0_at : Int) (x0_width : Int) : Int :=
  @dite Int ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ ((((0 : Int) ≤ x0_at) ∧ ((0 : Int) ≤ x0_width)) ∧ ((x0_at + x0_width) ≤ (Makoto.Seq.len x0_data)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_width = (0 : Int) then (0 : Int) else ((Makoto.Seq.get x0_data x0_at) + ((256 : Int) * (MakotoPkg.m_pair.sf_word x0_data (x0_at + (1 : Int)) (x0_width - (1 : Int)))))) (fun g0 => (0 : Int))
termination_by (x0_width + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_pair.sf_headers (x0_data : List Int) (x0_at : Int) (x0_count : Int) (x0_stride : Int) : Prop :=
  (((((0 : Int) ≤ x0_at) ∧ ((0 : Int) ≤ x0_count)) ∧ (x0_stride ≥ (1 : Int))) ∧ ((x0_at + (x0_count * x0_stride)) ≤ (Makoto.Seq.len x0_data))) ∧ ((x0_stride = (1 : Int)) ∨ (∀ b0_i : Int, (((0 : Int) ≤ b0_i) ∧ (b0_i < x0_count)) → ((MakotoPkg.m_pair.sf_word x0_data (x0_at + (b0_i * x0_stride)) (x0_stride - (1 : Int))) = (1 : Int))))

end MakotoPkg
'
defs=$base
fixed='∀ (x0_src : List Int) (x0_dst : List Int) (t0_0 : MakotoPkg.m_pair.T_Packing) (cr3 : Option Int) (cw3_0 : List Int) (x1_dst : List Int) (t1_0 : Option Int) (x0_selected : Option Int),
  (h1 : x0_src = ([(31 : Int), (94 : Int)] : List Int)) →
  (h2 : ((Makoto.Seq.len x0_src) = (2 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (2 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_src w0)) ∧ ((Makoto.Seq.get x0_src w0) ≤ (255 : Int)))))) →
  (h3 : x0_dst = (List.replicate (20 : Nat) (0 : Int))) →
  (h4 : ((Makoto.Seq.len x0_dst) = (20 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (20 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_dst w0)) ∧ ((Makoto.Seq.get x0_dst w0) ≤ (255 : Int)))))) →
  (h5 : t0_0 = MakotoPkg.m_pair.T_Packing.v_Wide) →
  (h6 : ∀ w0 : Int, (cr3 = (some w0)) → (((0 : Int) ≤ w0) ∧ (w0 ≤ (18446744073709551615 : Int)))) →
  (h7 : ((0 : Int) ≤ (Makoto.Seq.len cw3_0)) ∧ (((Makoto.Seq.len cw3_0) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len cw3_0)) → (((0 : Int) ≤ (Makoto.Seq.get cw3_0 w0)) ∧ ((Makoto.Seq.get cw3_0 w0) ≤ (255 : Int))))))) →
  (h8 : (Makoto.Seq.len cw3_0) = (Makoto.Seq.len x0_dst)) →
  (h9 : match cr3 with | some b0_n => ((((MakotoPkg.m_pair.sf_written x0_dst cw3_0 (0 : Int) b0_n) ∧ (b0_n = ((0 : Int) + ((Makoto.Seq.len x0_src) * (MakotoPkg.m_pair.sf_width t0_0))))) ∧ (MakotoPkg.m_pair.sf_headers cw3_0 (0 : Int) (Makoto.Seq.len x0_src) (MakotoPkg.m_pair.sf_width t0_0))) ∧ (∀ b1_i : Int, (((0 : Int) ≤ b1_i) ∧ (b1_i < (Makoto.Seq.len x0_src))) → ((Makoto.Seq.get cw3_0 (((0 : Int) + ((b1_i + (1 : Int)) * (MakotoPkg.m_pair.sf_width t0_0))) - (1 : Int))) = (Makoto.Seq.get x0_src b1_i)))) | none => ((cw3_0 = x0_dst) ∧ (((0 : Int) + ((Makoto.Seq.len x0_src) * (MakotoPkg.m_pair.sf_width t0_0))) > (Makoto.Seq.len cw3_0)))) →
  (h10 : x1_dst = cw3_0) →
  (h11 : t1_0 = cr3) →
  (h12 : x0_selected = t1_0) →
  (h13 : ∀ w0 : Int, (x0_selected = (some w0)) → (((0 : Int) ≤ w0) ∧ (w0 ≤ (18446744073709551615 : Int)))) →
  ((((x0_selected = (some (18 : Int))) ∧ ((Makoto.Seq.get x1_dst (0 : Int)) = (1 : Int))) ∧ ((Makoto.Seq.get x1_dst (8 : Int)) = (31 : Int))) ∧ ((Makoto.Seq.get x1_dst (9 : Int)) = (1 : Int))) ∧ ((Makoto.Seq.get x1_dst (17 : Int)) = (94 : Int))'
claim 0 fixed "$fixed"
read='∀ (x0_src : List Int) (x0_dst : List Int) (t0_0 : MakotoPkg.m_pair.T_Packing) (cr3 : Option Int) (cw3_0 : List Int) (x1_dst : List Int) (t1_0 : Option Int) (x0_selected : Option Int) (x0_raw : List Int) (t2_0 : MakotoPkg.m_pair.T_Packing) (cr8 : Option Int) (cw8_0 : List Int) (x1_raw : List Int) (t3_0 : Option Int) (x0_copied : Option Int),
  (h1 : x0_src = ([(31 : Int), (94 : Int)] : List Int)) →
  (h2 : ((Makoto.Seq.len x0_src) = (2 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (2 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_src w0)) ∧ ((Makoto.Seq.get x0_src w0) ≤ (255 : Int)))))) →
  (h3 : x0_dst = (List.replicate (20 : Nat) (0 : Int))) →
  (h4 : ((Makoto.Seq.len x0_dst) = (20 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (20 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_dst w0)) ∧ ((Makoto.Seq.get x0_dst w0) ≤ (255 : Int)))))) →
  (h5 : t0_0 = MakotoPkg.m_pair.T_Packing.v_Wide) →
  (h6 : ∀ w0 : Int, (cr3 = (some w0)) → (((0 : Int) ≤ w0) ∧ (w0 ≤ (18446744073709551615 : Int)))) →
  (h7 : ((0 : Int) ≤ (Makoto.Seq.len cw3_0)) ∧ (((Makoto.Seq.len cw3_0) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len cw3_0)) → (((0 : Int) ≤ (Makoto.Seq.get cw3_0 w0)) ∧ ((Makoto.Seq.get cw3_0 w0) ≤ (255 : Int))))))) →
  (h8 : (Makoto.Seq.len cw3_0) = (Makoto.Seq.len x0_dst)) →
  (h9 : match cr3 with | some b0_n => ((((MakotoPkg.m_pair.sf_written x0_dst cw3_0 (0 : Int) b0_n) ∧ (b0_n = ((0 : Int) + ((Makoto.Seq.len x0_src) * (MakotoPkg.m_pair.sf_width t0_0))))) ∧ (MakotoPkg.m_pair.sf_headers cw3_0 (0 : Int) (Makoto.Seq.len x0_src) (MakotoPkg.m_pair.sf_width t0_0))) ∧ (∀ b1_i : Int, (((0 : Int) ≤ b1_i) ∧ (b1_i < (Makoto.Seq.len x0_src))) → ((Makoto.Seq.get cw3_0 (((0 : Int) + ((b1_i + (1 : Int)) * (MakotoPkg.m_pair.sf_width t0_0))) - (1 : Int))) = (Makoto.Seq.get x0_src b1_i)))) | none => ((cw3_0 = x0_dst) ∧ (((0 : Int) + ((Makoto.Seq.len x0_src) * (MakotoPkg.m_pair.sf_width t0_0))) > (Makoto.Seq.len cw3_0)))) →
  (h10 : x1_dst = cw3_0) →
  (h11 : t1_0 = cr3) →
  (h12 : x0_selected = t1_0) →
  (h13 : ∀ w0 : Int, (x0_selected = (some w0)) → (((0 : Int) ≤ w0) ∧ (w0 ≤ (18446744073709551615 : Int)))) →
  (h14 : ((((x0_selected = (some (18 : Int))) ∧ ((Makoto.Seq.get x1_dst (0 : Int)) = (1 : Int))) ∧ ((Makoto.Seq.get x1_dst (8 : Int)) = (31 : Int))) ∧ ((Makoto.Seq.get x1_dst (9 : Int)) = (1 : Int))) ∧ ((Makoto.Seq.get x1_dst (17 : Int)) = (94 : Int))) →
  (h15 : x0_raw = (List.replicate (2 : Nat) (0 : Int))) →
  (h16 : ((Makoto.Seq.len x0_raw) = (2 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (2 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_raw w0)) ∧ ((Makoto.Seq.get x0_raw w0) ≤ (255 : Int)))))) →
  (h17 : t2_0 = MakotoPkg.m_pair.T_Packing.v_Wide) →
  (h18 : ∀ w0 : Int, (cr8 = (some w0)) → (((0 : Int) ≤ w0) ∧ (w0 ≤ (18446744073709551615 : Int)))) →
  (h19 : ((0 : Int) ≤ (Makoto.Seq.len cw8_0)) ∧ (((Makoto.Seq.len cw8_0) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len cw8_0)) → (((0 : Int) ≤ (Makoto.Seq.get cw8_0 w0)) ∧ ((Makoto.Seq.get cw8_0 w0) ≤ (255 : Int))))))) →
  (h20 : (Makoto.Seq.len cw8_0) = (Makoto.Seq.len x0_raw)) →
  (h21 : match cr8 with | some b0_n => ((((((0 : Int) ≤ b0_n) ∧ ((b0_n ≤ (18 : Int)) ∧ ((18 : Int) ≤ (Makoto.Seq.len x1_dst)))) ∧ (b0_n = ((0 : Int) + ((Makoto.Seq.len cw8_0) * (MakotoPkg.m_pair.sf_width t2_0))))) ∧ (MakotoPkg.m_pair.sf_headers x1_dst (0 : Int) (Makoto.Seq.len cw8_0) (MakotoPkg.m_pair.sf_width t2_0))) ∧ (∀ b5_i : Int, (((0 : Int) ≤ b5_i) ∧ (b5_i < (Makoto.Seq.len cw8_0))) → ((Makoto.Seq.get cw8_0 b5_i) = (Makoto.Seq.get x1_dst (((0 : Int) + ((b5_i + (1 : Int)) * (MakotoPkg.m_pair.sf_width t2_0))) - (1 : Int)))))) | none => ((cw8_0 = x0_raw) ∧ ((((18 : Int) > (Makoto.Seq.len x1_dst)) ∨ (((0 : Int) + ((Makoto.Seq.len cw8_0) * (MakotoPkg.m_pair.sf_width t2_0))) > (18 : Int))) ∨ (¬(MakotoPkg.m_pair.sf_headers x1_dst (0 : Int) (Makoto.Seq.len cw8_0) (MakotoPkg.m_pair.sf_width t2_0)))))) →
  (h22 : x1_raw = cw8_0) →
  (h23 : t3_0 = cr8) →
  (h24 : x0_copied = t3_0) →
  (h25 : ∀ w0 : Int, (x0_copied = (some w0)) → (((0 : Int) ≤ w0) ∧ (w0 ≤ (18446744073709551615 : Int)))) →
  (x0_copied = (some (18 : Int))) ∧ (x1_raw = x0_src)'
claim 0 read "$read"
damaged='∀ (x0_src : List Int) (x0_dst : List Int) (t0_0 : MakotoPkg.m_pair.T_Packing) (cr3 : Option Int) (cw3_0 : List Int) (x1_dst : List Int) (t1_0 : Option Int) (x0_selected : Option Int) (t6_0 : Int) (x3_out : List Int) (t7_0 : List Int) (x2_raw : List Int) (t8_0 : MakotoPkg.m_pair.T_Packing) (cr20 : Option Int) (cw20_0 : List Int) (x3_raw : List Int) (t9_0 : Option Int) (x0_bad : Option Int),
  (h1 : x0_src = ([(31 : Int), (94 : Int)] : List Int)) →
  (h2 : ((Makoto.Seq.len x0_src) = (2 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (2 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_src w0)) ∧ ((Makoto.Seq.get x0_src w0) ≤ (255 : Int)))))) →
  (h3 : x0_dst = (List.replicate (20 : Nat) (0 : Int))) →
  (h4 : ((Makoto.Seq.len x0_dst) = (20 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (20 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_dst w0)) ∧ ((Makoto.Seq.get x0_dst w0) ≤ (255 : Int)))))) →
  (h5 : t0_0 = MakotoPkg.m_pair.T_Packing.v_Thin) →
  (h6 : ∀ w0 : Int, (cr3 = (some w0)) → (((0 : Int) ≤ w0) ∧ (w0 ≤ (18446744073709551615 : Int)))) →
  (h7 : ((0 : Int) ≤ (Makoto.Seq.len cw3_0)) ∧ (((Makoto.Seq.len cw3_0) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len cw3_0)) → (((0 : Int) ≤ (Makoto.Seq.get cw3_0 w0)) ∧ ((Makoto.Seq.get cw3_0 w0) ≤ (255 : Int))))))) →
  (h8 : (Makoto.Seq.len cw3_0) = (Makoto.Seq.len x0_dst)) →
  (h9 : match cr3 with | some b0_n => ((((MakotoPkg.m_pair.sf_written x0_dst cw3_0 (0 : Int) b0_n) ∧ (b0_n = ((0 : Int) + ((Makoto.Seq.len x0_src) * (MakotoPkg.m_pair.sf_width t0_0))))) ∧ (MakotoPkg.m_pair.sf_headers cw3_0 (0 : Int) (Makoto.Seq.len x0_src) (MakotoPkg.m_pair.sf_width t0_0))) ∧ (∀ b1_i : Int, (((0 : Int) ≤ b1_i) ∧ (b1_i < (Makoto.Seq.len x0_src))) → ((Makoto.Seq.get cw3_0 (((0 : Int) + ((b1_i + (1 : Int)) * (MakotoPkg.m_pair.sf_width t0_0))) - (1 : Int))) = (Makoto.Seq.get x0_src b1_i)))) | none => ((cw3_0 = x0_dst) ∧ (((0 : Int) + ((Makoto.Seq.len x0_src) * (MakotoPkg.m_pair.sf_width t0_0))) > (Makoto.Seq.len cw3_0)))) →
  (h10 : x1_dst = cw3_0) →
  (h11 : t1_0 = cr3) →
  (h12 : x0_selected = t1_0) →
  (h13 : ∀ w0 : Int, (x0_selected = (some w0)) → (((0 : Int) ≤ w0) ∧ (w0 ≤ (18446744073709551615 : Int)))) →
  (h14 : ((((x0_selected = (some (4 : Int))) ∧ ((Makoto.Seq.get x1_dst (0 : Int)) = (1 : Int))) ∧ ((Makoto.Seq.get x1_dst (1 : Int)) = (31 : Int))) ∧ ((Makoto.Seq.get x1_dst (2 : Int)) = (1 : Int))) ∧ ((Makoto.Seq.get x1_dst (3 : Int)) = (94 : Int))) →
  (h15 : t6_0 = (2 : Int)) →
  (h16 : ((0 : Int) ≤ t6_0) ∧ (t6_0 ≤ (18446744073709551615 : Int))) →
  (h17 : t6_0 < (Makoto.Seq.len x1_dst)) →
  (h18 : x3_out = (Makoto.Seq.update x1_dst t6_0 (2 : Int))) →
  (h19 : ((Makoto.Seq.len x3_out) = (20 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (20 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x3_out w0)) ∧ ((Makoto.Seq.get x3_out w0) ≤ (255 : Int)))))) →
  (h20 : t7_0 = ([(23 : Int), (58 : Int)] : List Int)) →
  (h21 : ((Makoto.Seq.len t7_0) = (2 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (2 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get t7_0 w0)) ∧ ((Makoto.Seq.get t7_0 w0) ≤ (255 : Int)))))) →
  (h22 : x2_raw = t7_0) →
  (h23 : ((Makoto.Seq.len x2_raw) = (2 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (2 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x2_raw w0)) ∧ ((Makoto.Seq.get x2_raw w0) ≤ (255 : Int)))))) →
  (h24 : t8_0 = MakotoPkg.m_pair.T_Packing.v_Thin) →
  (h25 : ∀ w0 : Int, (cr20 = (some w0)) → (((0 : Int) ≤ w0) ∧ (w0 ≤ (18446744073709551615 : Int)))) →
  (h26 : ((0 : Int) ≤ (Makoto.Seq.len cw20_0)) ∧ (((Makoto.Seq.len cw20_0) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len cw20_0)) → (((0 : Int) ≤ (Makoto.Seq.get cw20_0 w0)) ∧ ((Makoto.Seq.get cw20_0 w0) ≤ (255 : Int))))))) →
  (h27 : (Makoto.Seq.len cw20_0) = (Makoto.Seq.len x2_raw)) →
  (h28 : match cr20 with | some b0_n => ((((((0 : Int) ≤ b0_n) ∧ ((b0_n ≤ (4 : Int)) ∧ ((4 : Int) ≤ (Makoto.Seq.len x3_out)))) ∧ (b0_n = ((0 : Int) + ((Makoto.Seq.len cw20_0) * (MakotoPkg.m_pair.sf_width t8_0))))) ∧ (MakotoPkg.m_pair.sf_headers x3_out (0 : Int) (Makoto.Seq.len cw20_0) (MakotoPkg.m_pair.sf_width t8_0))) ∧ (∀ b5_i : Int, (((0 : Int) ≤ b5_i) ∧ (b5_i < (Makoto.Seq.len cw20_0))) → ((Makoto.Seq.get cw20_0 b5_i) = (Makoto.Seq.get x3_out (((0 : Int) + ((b5_i + (1 : Int)) * (MakotoPkg.m_pair.sf_width t8_0))) - (1 : Int)))))) | none => ((cw20_0 = x2_raw) ∧ ((((4 : Int) > (Makoto.Seq.len x3_out)) ∨ (((0 : Int) + ((Makoto.Seq.len cw20_0) * (MakotoPkg.m_pair.sf_width t8_0))) > (4 : Int))) ∨ (¬(MakotoPkg.m_pair.sf_headers x3_out (0 : Int) (Makoto.Seq.len cw20_0) (MakotoPkg.m_pair.sf_width t8_0)))))) →
  (h29 : x3_raw = cw20_0) →
  (h30 : t9_0 = cr20) →
  (h31 : x0_bad = t9_0) →
  (h32 : ∀ w0 : Int, (x0_bad = (some w0)) → (((0 : Int) ≤ w0) ∧ (w0 ≤ (18446744073709551615 : Int)))) →
  (x0_bad = (none : Option Int)) ∧ (x3_raw = ([(23 : Int), (58 : Int)] : List Int))'
claim 0 damaged "$damaged"
reject() {
    mutated=$(printf '%s' "$2" | sed "$3")
    [ "$mutated" != "$2" ] || exit 1
    claim 3 "$1" "$mutated"
}
reject input_byte "$fixed" '/(h1 :/s/31 : Int/32 : Int/'
reject output_byte "$fixed" '/x0_selected = (some /s/94 : Int/95 : Int/'
reject width "$fixed" '/(h5 :/s/v_Wide/v_Thin/'
reject short_buffer "$fixed" 's/20 : Nat/17 : Nat/; s/20 : Int/17 : Int/g'
reject wrong_count "$fixed" '/x0_selected = (some /s/18 : Int/17 : Int/'
reject backwards "$fixed" '/(h10 :/s/x1_dst/x0_dst/'
reject missing_alias "$fixed" '/(h12 :/d'
reject no_read "$read" 's/x1_raw = x0_src/x1_raw = x0_dst/'
reject wrong_layout "$read" 's/t2_0 = MakotoPkg.m_pair.T_Packing.v_Wide/t2_0 = MakotoPkg.m_pair.T_Packing.v_Thin/'
reject wrong_guard "$read" 's/b5_i < (/b5_i ≤ (/'
reject wrong_offset "$read" 's/b5_i + (1/b5_i + (2/'
reject wrong_index "$damaged" '/(h15 :/s/(2 : Int)/(1 : Int)/'
reject good_header "$damaged" '/(h18 :/s/(2 : Int)/(1 : Int)/'
reject changed_after "$damaged" '/x0_bad = (none /s/58 : Int/59 : Int/'
reject changed_before "$damaged" '/(h20 :/s/23 : Int/22 : Int/'
for edit in 's/v_Wide => (9/v_Wide => (8/' 's/256 : Int/128 : Int/' 's/v_Wide | v_Thin/v_Thin | v_Wide/'; do
    defs=$(printf '%s' "$base" | sed "$edit")
    defs="$defs
"
    [ "$defs" != "$base" ]
    claim 3 changed_declaration "$fixed"
done
defs=$base
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Array pairing controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = bffdbc11147075a2fc66d294d7b3ae98a65d606bf29dc6d8978457eb44e56e4d ]
    grep -q '^total 2804 .* pairings 6 open 158$' "$tmp/out"
    echo 'Matched the ordered list of 158 open Norito statements.'
fi
