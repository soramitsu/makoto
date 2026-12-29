#!/bin/sh
# Check the fold equation, two exact table updates and the terminal observation.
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
    "$derive" archive-coverage-v78 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* folded 1 open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

def m_stream.sf_nibble (x0_word : Int) : Int :=
  Makoto.bxor (64 : Nat) false (x0_word / (16 : Int)) (Makoto.Seq.get ([(3 : Int), (10 : Int), (17 : Int), (24 : Int), (31 : Int), (38 : Int), (45 : Int), (52 : Int), (59 : Int), (66 : Int), (73 : Int), (80 : Int), (87 : Int), (94 : Int), (101 : Int), (108 : Int)] : List Int) (Makoto.band (64 : Nat) false x0_word (15 : Int)))

def m_stream.sf_step (x0_previous : Int) (x0_byte : Int) : Int :=
  (18446744073709551615 : Int) - (MakotoPkg.m_stream.sf_nibble (MakotoPkg.m_stream.sf_nibble (Makoto.bxor (64 : Nat) false ((18446744073709551615 : Int) - x0_previous) x0_byte)))

def m_stream.sf_checksum (x0_data : List Int) (x0_start : Int) (x0_end : Int) : Int :=
  @dite Int ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ (((0 : Int) ≤ x0_start) ∧ ((x0_start ≤ x0_end) ∧ (x0_end ≤ (Makoto.Seq.len x0_data))))) (Classical.propDecidable _) (fun g0 => if c1 : x0_end = x0_start then (0 : Int) else (MakotoPkg.m_stream.sf_step (MakotoPkg.m_stream.sf_checksum x0_data x0_start (x0_end - (1 : Int))) (Makoto.Seq.get x0_data (x0_end - (1 : Int))))) (fun g0 => (0 : Int))
termination_by ((x0_end - x0_start) + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_stream.sf_continued (x0_previous : Int) (x0_data : List Int) (x0_start : Int) (x0_end : Int) : Int :=
  @dite Int (((((0 : Int) ≤ x0_previous) ∧ (x0_previous ≤ (18446744073709551615 : Int))) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int)))))) ∧ (((0 : Int) ≤ x0_start) ∧ ((x0_start ≤ x0_end) ∧ (x0_end ≤ (Makoto.Seq.len x0_data))))) (Classical.propDecidable _) (fun g0 => if c1 : x0_end = x0_start then x0_previous else (MakotoPkg.m_stream.sf_step (MakotoPkg.m_stream.sf_continued x0_previous x0_data x0_start (x0_end - (1 : Int))) (Makoto.Seq.get x0_data (x0_end - (1 : Int))))) (fun g0 => (0 : Int))
termination_by ((x0_end - x0_start) + (1 : Int)).toNat
decreasing_by makoto_decreasing

end MakotoPkg
'
defs=$base
table='([(3 : Int), (10 : Int), (17 : Int), (24 : Int), (31 : Int), (38 : Int), (45 : Int), (52 : Int), (59 : Int), (66 : Int), (73 : Int), (80 : Int), (87 : Int), (94 : Int), (101 : Int), (108 : Int)] : List Int)'
v='MakotoPkg.m_stream'
max='(18446744073709551615 : Int)'
limits="((0 : Int) ≤ x0_seed) ∧ (x0_seed ≤ $max)"
vars='∀ (x0_state : Int) (x0_byte : Int) (x0_final : Int) (x0_bytes : List Int) (x0_i : Int) (x0_at : Int) (x0_n : Int) (x0_seed : Int) (x0_answer : Option Int) (x0_table : List Int) (x0_input : Int) (x0_mask : Int) (x0_top : Int) (x0_entry : Int) (x0_word : Int) (x1_mask : Int) (x1_top : Int) (x1_entry : Int) (x1_word : Int) (x0_result : Int),'
step="  (h1 : x0_table = $table) →
  (h2 : x0_input = (Makoto.bxor (64 : Nat) false x0_state x0_byte)) →
  (h3 : x0_mask = (Makoto.band (64 : Nat) false x0_input (15 : Int))) →
  (h4 : x0_top = (x0_input / (16 : Int))) →
  (h5 : x0_entry = (Makoto.Seq.get x0_table x0_mask)) →
  (h6 : x0_word = (Makoto.bxor (64 : Nat) false x0_top x0_entry)) →
  (h7 : x1_mask = (Makoto.band (64 : Nat) false x0_word (15 : Int))) →
  (h8 : x1_top = (x0_word / (16 : Int))) →
  (h9 : x1_entry = (Makoto.Seq.get x0_table x1_mask)) →
  (h10 : x1_word = (Makoto.bxor (64 : Nat) false x1_top x1_entry)) →"
data='  (h11 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_bytes)) → (((0 : Int) ≤ (Makoto.Seq.get x0_bytes w0)) ∧ ((Makoto.Seq.get x0_bytes w0) ≤ (255 : Int))))) →
  (h12 : (0 : Int) ≤ x0_at) →
  (h13 : x0_at ≤ x0_i) →
  (h14 : x0_n ≤ (Makoto.Seq.len x0_bytes)) →
  (h15 : x0_n = (x0_i + (1 : Int))) →
  (h16 : x0_byte = (Makoto.Seq.get x0_bytes x0_i)) →'
round="$vars
$step
  (h11 : x0_state = ($max - x0_seed)) →
  (h12 : x0_final = ($max - x1_word)) →
  x0_final = ($v.sf_step x0_seed x0_byte)"
loop="$vars
$step
$data
  (h17 : ($max - x0_state) = ($v.sf_checksum x0_bytes x0_at x0_i)) →
  ($max - x1_word) = ($v.sf_checksum x0_bytes x0_at x0_n)"
cont="$vars
$data
  (h17 : x0_state = ($v.sf_continued x0_seed x0_bytes x0_at x0_i)) →
  (h18 : $limits) →
  (h19 : x0_result = ($v.sf_step x0_state x0_byte)) →
  x0_result = ($v.sf_continued x0_seed x0_bytes x0_at x0_n)"
done_case="$vars
  (h1 : x0_answer = (some x0_result)) →
  (h2 : x0_result = ($v.sf_continued x0_seed x0_bytes x0_at x0_i)) →
  (h3 : x0_at ≤ x0_i) →
  (h4 : x0_i = x0_n) →
  (h5 : x0_n ≤ (Makoto.Seq.len x0_bytes)) →
  match x0_answer with | some b0_sum => (((x0_at ≤ x0_n) ∧ (x0_n ≤ (Makoto.Seq.len x0_bytes))) ∧ (b0_sum = ($v.sf_continued x0_seed x0_bytes x0_at x0_n))) | none => ((x0_n < x0_at) ∨ (x0_n > (Makoto.Seq.len x0_bytes)))"
claim 0 round "$round"
claim 0 loop "$loop"
claim 0 continued "$cont"
claim 0 exit "$done_case"
reject() {
    mutated=$(printf '%s' "$2" | sed "$3")
    [ "$mutated" != "$2" ] || exit 1
    claim 3 "$1" "$mutated"
}
reject table_data "$round" '/(h1 :/s/(3 : Int)/(4 : Int)/'
reject unknown_table "$round" '/(h1 :/d'
reject byte_alias "$round" '/(h2 :/s/x0_byte/x0_state/'
reject wrong_mask "$round" '/(h3 :/s/(15 : Int)/(14 : Int)/'
reject wrong_divisor "$round" '/(h8 :/s/(16 : Int)/(15 : Int)/'
reject reused_mask "$round" '/(h9 :/s/x1_mask/x0_mask/'
reject skipped_round "$round" '/(h12 :/s/x1_word/x0_word/'
reject initial_subtraction "$round" '/(h11 :/s/ - / + /'
reject wrong_final "$round" '/(h12 :/s/615 : Int/614 : Int/'
reject missing_relation "$loop" '/(h17 :/d'
reject changed_interval "$loop" '/(h17 :/s/x0_at/x0_n/'
reject wrong_input "$loop" '/(h17 :/s/x0_state/x0_byte/'
reject wrong_index "$loop" '/(h16 :/s/x0_i/x0_n/'
reject missing_byte_domain "$loop" '/(h11 :/d'
reject too_low "$loop" '/(h12 :/d'
reject before_start "$loop" '/(h13 :/d'
reject after_end "$loop" '/(h14 :/d'
reject wrong_successor "$loop" '/(h15 :/s/(1 : Int)/(2 : Int)/'
reject changed_seed "$cont" '/(h17 :/s/x0_seed/x0_byte/'
reject unbounded_seed "$cont" '/(h18 :/d'
reject negative_seed "$cont" '/(h18 :/s/(0 : Int)/(-1 : Int)/'
reject excessive_seed "$cont" '/(h18 :/s/615 : Int/616 : Int/'
reject swapped "$cont" '/(h19 :/s/x0_state x0_byte/x0_byte x0_state/'
reject result_alias "$done_case" '/(h1 :/s/x0_result/x0_state/'
reject missing_end "$done_case" '/(h4 :/d'
reject end_is_past "$done_case" '/(h5 :/d'
reject captured "$done_case" '/match /s/b0_sum/x0_state/g'
bad_model() {
    defs=$(printf '%s' "$base" | sed "$2")
    defs="$defs
"
    [ "$defs" != "$base" ] || exit 1
    claim 3 "$1" "$3"
    defs=$base
}
bad_model changed_table 's/(3 : Int)/(4 : Int)/' "$round"
bad_model wrong_round 's/(15 : Int)/(12 : Int)/' "$loop"
bad_model changed_step '/sf_nibble (MakotoPkg/s/64 : Nat/32 : Nat/' "$loop"
bad_model short_interval '/@dite/s/x0_end - (1 : Int)/x0_end - (2 : Int)/' "$cont"
bad_model changed_read '/@dite/s/x0_data (x0_end/x0_data (x0_start/' "$cont"
bad_model missing_guard '/@dite/s/255 : Int/254 : Int/' "$loop"
bad_model changed_base '/@dite/s/then x0_previous/then x0_start/' "$cont"
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Interval fold controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = aed19a5a6f43a2b377e5c7fd87016c667242dd1c6a7b5c15186393663bd69150 ]
    grep -q '^total 2804 .* folded 4 open 174$' "$tmp/out"
    echo 'Matched the ordered list of 174 open Norito statements.'
fi
