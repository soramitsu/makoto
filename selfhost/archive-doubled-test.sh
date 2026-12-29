#!/bin/sh
# Verify two equal-width observations under adjacent guarded frames.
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
    "$derive" archive-coverage-v121 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* doubled 1 open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

def m_words.sf_le_value (x0_data : List Int) (x0_at : Int) (x0_width : Int) : Int :=
  @dite Int ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ ((((0 : Int) ≤ x0_at) ∧ ((0 : Int) ≤ x0_width)) ∧ ((x0_at + x0_width) ≤ (Makoto.Seq.len x0_data)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_width = (0 : Int) then (0 : Int) else ((Makoto.Seq.get x0_data x0_at) + ((256 : Int) * (MakotoPkg.m_words.sf_le_value x0_data (x0_at + (1 : Int)) (x0_width - (1 : Int)))))) (fun g0 => (0 : Int))
termination_by (x0_width + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_words.sf_wrote (x0_before : List Int) (x0_after : List Int) (x0_at : Int) (x0_next : Int) : Prop :=
  ((((0 : Int) ≤ x0_at) ∧ ((x0_at ≤ x0_next) ∧ (x0_next ≤ (Makoto.Seq.len x0_after)))) ∧ ((Makoto.Seq.len x0_before) = (Makoto.Seq.len x0_after))) ∧ (∀ b4_i : Int, (((0 : Int) ≤ b4_i) ∧ (b4_i < (Makoto.Seq.len x0_before))) → (((b4_i < x0_at) ∨ (b4_i ≥ x0_next)) → ((Makoto.Seq.get x0_after b4_i) = (Makoto.Seq.get x0_before b4_i))))

end MakotoPkg
'
defs=$base
three="∀ (x0_source : List Int) (x0_offset : Int) (x0_a : Int) (x0_b : Int) (x0_written : List Int) (x0_next : List Int) (x0_middle : Int) (x0_last : List Int) (x0_output : List Int) (x0_end : Int) (x0_answer : Option Int),
  (h11 : ((0 : Int) ≤ (Makoto.Seq.len x0_written)) ∧ (((Makoto.Seq.len x0_written) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_written)) → (((0 : Int) ≤ (Makoto.Seq.get x0_written w0)) ∧ ((Makoto.Seq.get x0_written w0) ≤ (255 : Int))))))) →
  (h13 : MakotoPkg.m_words.sf_wrote x0_source x0_written x0_offset (x0_offset + (3 : Int))) →
  (h14 : (MakotoPkg.m_words.sf_le_value x0_written x0_offset (3 : Int)) = x0_a) →
  (h15 : x0_next = x0_written) →
  (h16 : x0_middle = (x0_offset + (3 : Int))) →
  (h18 : ((0 : Int) ≤ (Makoto.Seq.len x0_last)) ∧ (((Makoto.Seq.len x0_last) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_last)) → (((0 : Int) ≤ (Makoto.Seq.get x0_last w0)) ∧ ((Makoto.Seq.get x0_last w0) ≤ (255 : Int))))))) →
  (h20 : MakotoPkg.m_words.sf_wrote x0_next x0_last x0_middle (x0_middle + (3 : Int))) →
  (h21 : (MakotoPkg.m_words.sf_le_value x0_last x0_middle (3 : Int)) = x0_b) →
  (h22 : x0_output = x0_last) →
  (h23 : x0_end = (x0_offset + (6 : Int))) →
  (h25 : x0_answer = (some x0_end)) →
  match x0_answer with | some b0_end => ((((MakotoPkg.m_words.sf_wrote x0_source x0_output x0_offset b0_end) ∧ (b0_end = (x0_offset + (6 : Int)))) ∧ ((MakotoPkg.m_words.sf_le_value x0_output x0_offset (3 : Int)) = x0_a)) ∧ ((MakotoPkg.m_words.sf_le_value x0_output (x0_offset + (3 : Int)) (3 : Int)) = x0_b)) | none => ((x0_output = x0_source) ∧ ((x0_offset + (6 : Int)) > (Makoto.Seq.len x0_output)))"
one=$(printf '%s\n' "$three" | sed 's/3 : Int/1 : Int/g; s/6 : Int/2 : Int/g')
claim 0 three "$three"
claim 0 one "$one"
mutate() {
    changed=$(printf '%s\n' "$three" | sed "$2")
    [ "$changed" != "$three" ] || exit 1
    claim 3 "$1" "$changed"
}
mutate total 's/6 : Int/7 : Int/g'
mutate oversized 's/3 : Int/65 : Int/g; s/6 : Int/130 : Int/g'
mutate first_bytes '/(h11 /d'
mutate unknown_frame '/(h13 /d'
mutate wrong_read '/(h14 /s/x0_a/x0_b/'
mutate missing_link '/(h15 /d'
mutate overlap '/(h16 /s/3 : Int/2 : Int/'
mutate gap '/(h16 /s/3 : Int/4 : Int/'
mutate last_bytes '/(h18 /d'
mutate moved '/(h20 /s/x0_middle/x0_offset/g'
mutate swapped '/(h21 /s/x0_b/x0_a/'
mutate output '/(h22 /s/x0_last/x0_written/'
mutate short '/(h23 /s/6 : Int/5 : Int/'
mutate missing_option '/(h25 /d'
mutate unexpected '/^  match /s/x0_a)/x0_b)/'
mutate captured 's/b0_end/x0_offset/g'
bad_model() {
    defs=$(printf '%s\n' "$base" | sed "$2")
    defs="$defs
"
    [ "$defs" != "$base" ] || exit 1
    claim 3 "$1" "$three"
    defs=$base
}
bad_model width 's/256 : Int/128 : Int/'
bad_model frame 's/b4_i ≥/b4_i </'
bad_model domain 's/255 : Int/127 : Int/'
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Adjacent words controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = eaef64ec631b24207903454cfb60e14f8a99deffaa5927798ba946bffe39fb3a ]
    grep -q '^total 2804 .* doubled 1 open 64$' "$tmp/out"
    echo 'Matched the ordered list of 64 open Norito statements.'
fi
