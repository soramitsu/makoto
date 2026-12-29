#!/bin/sh
# Check the accumulator split, empty ranges, typed table digits and bound guards.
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
    "$derive" archive-coverage-v106 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* segmented 1 open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

def m_range.sf_nibble (x0_word : Int) : Int :=
  Makoto.bxor (64 : Nat) false (x0_word / (16 : Int)) (Makoto.Seq.get ([(3 : Int), (22 : Int), (41 : Int), (60 : Int), (79 : Int), (98 : Int), (117 : Int), (136 : Int), (155 : Int), (174 : Int), (193 : Int), (212 : Int), (231 : Int), (250 : Int), (269 : Int), (288 : Int)] : List Int) (Makoto.band (64 : Nat) false x0_word (15 : Int)))

def m_range.sf_step (x0_previous : Int) (x0_byte : Int) : Int :=
  (18446744073709551615 : Int) - (MakotoPkg.m_range.sf_nibble (MakotoPkg.m_range.sf_nibble (Makoto.bxor (64 : Nat) false ((18446744073709551615 : Int) - x0_previous) x0_byte)))

def m_range.sf_continued (x0_previous : Int) (x0_data : List Int) (x0_start : Int) (x0_end : Int) : Int :=
  @dite Int (((((0 : Int) ≤ x0_previous) ∧ (x0_previous ≤ (18446744073709551615 : Int))) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int)))))) ∧ (((0 : Int) ≤ x0_start) ∧ ((x0_start ≤ x0_end) ∧ (x0_end ≤ (Makoto.Seq.len x0_data))))) (Classical.propDecidable _) (fun g0 => if c1 : x0_end = x0_start then x0_previous else (MakotoPkg.m_range.sf_step (MakotoPkg.m_range.sf_continued x0_previous x0_data x0_start (x0_end - (1 : Int))) (Makoto.Seq.get x0_data (x0_end - (1 : Int))))) (fun g0 => (0 : Int))
termination_by ((x0_end - x0_start) + (1 : Int)).toNat
decreasing_by makoto_decreasing

end MakotoPkg
'
defs=$base
span='∀ (x0_wire : List Int) (x1_join : Int) (cr4 : Option Int) (t1_0 : Option Int) (x0_v : Int) (t2_0 : Int) (x0_first : Int) (cr10 : Option Int) (t3_0 : Option Int) (x0_rest : Option Int),
  (h1 : x0_wire = ([(1 : Int), (2 : Int), (255 : Int)] : List Int)) →
  (h9 : match cr4 with | some b0_value => ((((1 : Int) ≤ x1_join) ∧ (x1_join ≤ (Makoto.Seq.len x0_wire))) ∧ (b0_value = (MakotoPkg.m_range.sf_continued (17 : Int) x0_wire (1 : Int) x1_join))) | none => ((x1_join < (1 : Int)) ∨ (x1_join > (Makoto.Seq.len x0_wire)))) →
  (h10 : t1_0 = cr4) →
  (h11 : (Option.isSome t1_0) = true) →
  (h12 : ((Option.isSome t1_0) = true) → (t1_0 = (some x0_v))) →
  (h14 : ((Option.isSome t1_0) = true) → (t2_0 = x0_v)) →
  (h16 : x0_first = t2_0) →
  (h19 : match cr10 with | some b0_value => (((x1_join ≤ (3 : Int)) ∧ ((3 : Int) ≤ (Makoto.Seq.len x0_wire))) ∧ (b0_value = (MakotoPkg.m_range.sf_continued x0_first x0_wire x1_join (3 : Int)))) | none => (((3 : Int) < x1_join) ∨ ((3 : Int) > (Makoto.Seq.len x0_wire)))) →
  (h20 : t3_0 = cr10) →
  (h21 : x0_rest = t3_0) →
  x0_rest = (some (18446462598732841134 : Int))'
empty='∀ (x0_wire : List Int) (x1_join : Int) (cr4 : Option Int) (t1_0 : Option Int) (x0_v : Int) (t2_0 : Int) (x0_first : Int) (cr10 : Option Int) (t3_0 : Option Int) (x0_rest : Option Int),
  (h1 : x0_wire = ([(1 : Int), (2 : Int), (255 : Int)] : List Int)) →
  (h9 : match cr4 with | some b0_value => ((((3 : Int) ≤ x1_join) ∧ (x1_join ≤ (Makoto.Seq.len x0_wire))) ∧ (b0_value = (MakotoPkg.m_range.sf_continued (0 : Int) x0_wire (3 : Int) x1_join))) | none => ((x1_join < (3 : Int)) ∨ (x1_join > (Makoto.Seq.len x0_wire)))) →
  (h10 : t1_0 = cr4) →
  (h11 : (Option.isSome t1_0) = true) →
  (h12 : ((Option.isSome t1_0) = true) → (t1_0 = (some x0_v))) →
  (h14 : ((Option.isSome t1_0) = true) → (t2_0 = x0_v)) →
  (h16 : x0_first = t2_0) →
  (h19 : match cr10 with | some b0_value => (((x1_join ≤ (3 : Int)) ∧ ((3 : Int) ≤ (Makoto.Seq.len x0_wire))) ∧ (b0_value = (MakotoPkg.m_range.sf_continued x0_first x0_wire x1_join (3 : Int)))) | none => (((3 : Int) < x1_join) ∨ ((3 : Int) > (Makoto.Seq.len x0_wire)))) →
  (h20 : t3_0 = cr10) →
  (h21 : x0_rest = t3_0) →
  x0_rest = (some (0 : Int))'
claim 0 split "$span"
claim 0 empty "$empty"
mutate() {
    changed=$(printf '%s\n' "$3" | sed "$2")
    [ "$changed" != "$3" ] || exit 1
    claim 3 "$1" "$changed"
}
mutate changed_initial 's/(17 : Int)/(18 : Int)/' "$span"
mutate changed_data '/(h1 /s/255 :/254 :/' "$span"
mutate invalid_byte '/(h1 /s/255 :/256 :/' "$span"
mutate nonempty 's/x0_rest = (some (0/x0_rest = (some (1/' "$empty"
mutate too_short '/(h19 /s/(3 :/(2 :/g' "$span"
mutate out_of_bounds '/(h19 /s/(3 :/(4 :/g' "$span"
mutate other_step '/(h19 /s/sf_continued/sf_other/' "$span"
mutate unguarded '/(h11 /d' "$span"
mutate no_join '/(h12 /d' "$span"
mutate stale_accumulator '/(h14 /s/t2_0 = x0_v/t2_0 = x1_join/' "$span"
mutate guarded_differently '/(h14 /s/= true/= false/' "$span"
mutate captured '/(h19 /s/b0_value/x0_first/g' "$span"
mutate wrong_list '/(h9 /s/x0_wire/x0_list/g' "$span"
mutate other_split '/(h19 /s/x1_join/x0_v/g' "$span"
mutate swapped '/(h19 /s/x0_first x0_wire x1_join/x1_join x0_wire x0_first/' "$span"
bad_model() {
    defs=$(printf '%s\n' "$base" | sed "$2")
    defs="$defs
"
    [ "$defs" != "$base" ] || exit 1
    claim 3 "$1" "$3"
    defs=$base
}
bad_model oversize 's/\[(3 : Int)/[(18446744073709551616 : Int)/' "$span"
bad_model wrong_step 's/x0_word \/ (16/x0_word \/ (8/' "$span"
bad_model wrong_mask 's/x0_word (15/x0_word (7/' "$span"
bad_model bad_accumulator 's/then x0_previous else/then (0 : Int) else/' "$span"
bad_model reversed 's/x0_end - (1 : Int)/x0_start + (1 : Int)/g' "$span"
bad_model invalid_width 's/bxor (64/bxor (32/g' "$empty"
bad_model wrong_table 's/(3 : Int), (22 : Int)/\(4 : Int), (23 : Int)/' "$span"
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Segmented checksums controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 8386ab1cc970ca116be2b6417ea764eac6ab1a1a4004f4a291085e1ecb708f34 ]
    grep -q '^total 2804 .* segmented 1 open 88$' "$tmp/out"
    echo 'Matched the ordered list of 88 open Norito statements.'
fi
