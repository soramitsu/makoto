#!/bin/sh
# Check writer partition, preservation and guarded failure paths.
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
    "$derive" archive-coverage-v88 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* covered 1 open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

def m_word.sf_accepts (x0_d : List Int) (x0_i : Int) (x0_j : Int) : Prop :=
  x0_i < x0_j

def m_word.sf_crc (x0_data : List Int) : Int :=
  Makoto.Seq.len x0_data

def m_word.sf_hex_digit (x0_value : Int) (x0_index : Int) : Int :=
  x0_value + x0_index

def m_word.sf_can_format (x0_cap : Int) (x0_tag : List Int) (x0_body : List Int) : Prop :=
  (((((Makoto.Seq.len x0_tag) + (Makoto.Seq.len x0_body)) + (6 : Int)) ≤ x0_cap) ∧ (MakotoPkg.m_word.sf_accepts x0_tag (0 : Int) (Makoto.Seq.len x0_tag))) ∧ (MakotoPkg.m_word.sf_accepts x0_body (0 : Int) (Makoto.Seq.len x0_body))

end MakotoPkg
'
defs=$base
mod=MakotoPkg.m_word
goal="match x0_out with | some b0_n => ((((((((($mod.sf_can_format (Makoto.Seq.len x0_new) x0_tag x0_body) ∧ (b0_n = (((Makoto.Seq.len x0_tag) + (Makoto.Seq.len x0_body)) + (6 : Int)))) ∧ (b0_n ≤ (Makoto.Seq.len x0_new))) ∧ ((Makoto.Seq.subrange x0_new (0 : Int) (Makoto.Seq.len x0_tag)) = x0_tag)) ∧ ((Makoto.Seq.get x0_new (Makoto.Seq.len x0_tag)) = (58 : Int))) ∧ ((Makoto.Seq.subrange x0_new ((Makoto.Seq.len x0_tag) + (1 : Int)) (b0_n - (5 : Int))) = x0_body)) ∧ ((Makoto.Seq.get x0_new (b0_n - (5 : Int))) = (35 : Int))) ∧ (∀ b1_i : Int, (((0 : Int) ≤ b1_i) ∧ (b1_i < (4 : Int))) → ((Makoto.Seq.get x0_new ((b0_n - (4 : Int)) + b1_i)) = ($mod.sf_hex_digit ($mod.sf_crc (Makoto.Seq.subrange x0_new (0 : Int) (b0_n - (5 : Int)))) b1_i)))) ∧ ((Makoto.Seq.subrange x0_new b0_n (Makoto.Seq.len x0_new)) = (Makoto.Seq.subrange x0_old b0_n (Makoto.Seq.len x0_new)))) | none => ((x0_new = x0_old) ∧ (¬($mod.sf_can_format (Makoto.Seq.len x0_new) x0_tag x0_body)))"
vars='∀ (x0_tag : List Int) (x0_body : List Int) (x0_old : List Int) (x0_new : List Int) (x0_out : Option Int) (x0_a : Int) (x0_b : Int) (x0_u : Bool) (x0_v : Bool) (x0_guard : Bool) (x0_start : Int) (x0_end : Int) (x0_size : Int) (x0_acc : Int) (x0_i : Int),'
prefix="$vars
  (h1 : (x0_u = true) ↔ ($mod.sf_accepts x0_tag (0 : Int) x0_a)) →
  (h2 : (x0_guard = false) → ((x0_v = true) ↔ ($mod.sf_accepts x0_body (0 : Int) x0_b))) →
  (h3 : x0_a = (Makoto.Seq.len x0_tag)) →
  (h4 : (x0_guard = false) → (x0_b = (Makoto.Seq.len x0_body))) →"
same=$(printf '%s\n' "$goal" | sed 's/x0_new/x0_old/g')
failed="$prefix
  (h5 : x0_out = (none : Option Int)) →
  (h6 : x0_u = false) →
  $same"
rejected="$prefix
  (h5 : x0_out = (none : Option Int)) →
  (h6 : x0_u = true) →
  (h7 : x0_guard = false) →
  (h8 : x0_v = false) →
  $same"
success="$prefix
  (h5 : x0_out = (some x0_size)) →
  (h6 : x0_u = true) →
  (h7 : x0_guard = false) →
  (h8 : x0_v = true) →
  (h9 : x0_start = ((Makoto.Seq.len x0_tag) + (1 : Int))) →
  (h10 : x0_end = (x0_start + (Makoto.Seq.len x0_body))) →
  (h11 : x0_size = (x0_end + (5 : Int))) →
  (h12 : x0_i = (4 : Int)) →
  (h13 : (((Makoto.Seq.len x0_tag) + (Makoto.Seq.len x0_body)) + (6 : Int)) ≤ (Makoto.Seq.len x0_old)) →
  (h14 : (Makoto.Seq.len x0_new) = (Makoto.Seq.len x0_old)) →
  (h15 : ∀ b2_u : Int, (((0 : Int) ≤ b2_u) ∧ (b2_u < (Makoto.Seq.len x0_tag))) → ((Makoto.Seq.get x0_new b2_u) = (Makoto.Seq.get x0_tag b2_u))) →
  (h16 : ((Makoto.Seq.get x0_new (Makoto.Seq.len x0_tag)) = (58 : Int)) ∧ ((Makoto.Seq.get x0_new x0_end) = (35 : Int))) →
  (h17 : ∀ b3_v : Int, (((0 : Int) ≤ b3_v) ∧ (b3_v < (Makoto.Seq.len x0_body))) → ((Makoto.Seq.get x0_new (x0_start + b3_v)) = (Makoto.Seq.get x0_body b3_v))) →
  (h18 : ∀ b4_w : Int, (((x0_end + (5 : Int)) ≤ b4_w) ∧ (b4_w < (Makoto.Seq.len x0_new))) → ((Makoto.Seq.get x0_new b4_w) = (Makoto.Seq.get x0_old b4_w))) →
  (h19 : x0_acc = ($mod.sf_crc (Makoto.Seq.subrange x0_new (0 : Int) x0_end))) →
  (h20 : ∀ b5_n : Int, (((0 : Int) ≤ b5_n) ∧ (b5_n < x0_i)) → ((Makoto.Seq.get x0_new ((x0_end + (1 : Int)) + b5_n)) = ($mod.sf_hex_digit x0_acc b5_n))) →
  $goal"
claim 0 invalid_tag "$failed"
claim 0 invalid_body "$rejected"
claim 0 serialization "$success"
mutate() {
    changed=$(printf '%s\n' "$3" | sed "$2")
    [ "$changed" != "$3" ] || exit 1
    claim 3 "$1" "$changed"
}
mutate missed_guard '/(h7 /d' "$rejected"
mutate reversed '/(h2 /s/false/true/' "$rejected"
mutate skipped '/(h7 /s/false/true/' "$rejected"
mutate different_length '/(h4 /s/x0_body/x0_tag/' "$rejected"
mutate incomplete '/(h1 /d' "$failed"
mutate predicate '/(h1 /s/sf_accepts/sf_other/' "$failed"
mutate lost_output 's/(x0_old = x0_old)/(x0_new = x0_old)/' "$failed"
mutate unproved '/(h6 /s/false/true/' "$failed"
mutate bound '/(h13 /d' "$success"
mutate wrong_start '/(h9 /s/(1 :/(2 :/' "$success"
mutate wrong_end '/(h10 /s/x0_body/x0_tag/' "$success"
mutate wrong_size '/(h11 /s/(5 :/(6 :/' "$success"
mutate changed_length '/(h14 /d' "$success"
mutate absent_tag '/(h15 /d' "$success"
mutate marker '/(h16 /s/58 :/59 :/' "$success"
mutate wrong_body '/(h17 /s/x0_body/x0_tag/g' "$success"
mutate tail '/(h18 /s/(5 :/(6 :/' "$success"
mutate other_range '/(h19 /s/x0_new/x0_old/' "$success"
mutate missed_digit '/(h12 /s/(4 :/(3 :/' "$success"
mutate different_digit '/(h20 /s/sf_hex_digit/sf_other/' "$success"
mutate capture 's/b1_i/b0_n/g' "$success"
mutate outer_name 's/b5_n/x0_i/g' "$success"
defs=$(printf '%s\n' "$base" | sed 's/6 : Int/7 : Int/')
defs="$defs
"
[ "$defs" != "$base" ] || exit 1
claim 3 other_capacity "$success"
defs=$base
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Writer partition controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = cc8f2e317fd852999bd93ea67938aa086005c4d9221034e4fa0551681fc1460b ]
    grep -q '^total 2804 .* covered 2 open 135$' "$tmp/out"
    echo 'Matched the ordered list of 135 open Norito statements.'
fi
