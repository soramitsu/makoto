#!/bin/sh
# Check both contracts observing the same optional return through aliases.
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
    "$derive" archive-coverage-v72 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* joint 1 open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

structure m_writer.T_State where
  f_pos : Int
  f_bad : Bool
deriving DecidableEq

def m_writer.sf_span (x0_before : List Int) (x0_after : List Int) (x0_at : Int) (x0_next : Int) : Prop :=
  ((((0 : Int) ≤ x0_at) ∧ ((x0_at ≤ x0_next) ∧ (x0_next ≤ (Makoto.Seq.len x0_after)))) ∧ ((Makoto.Seq.len x0_before) = (Makoto.Seq.len x0_after))) ∧ (∀ b4_i : Int, (((0 : Int) ≤ b4_i) ∧ (b4_i < (Makoto.Seq.len x0_before))) → (((b4_i < x0_at) ∨ (b4_i ≥ x0_next)) → ((Makoto.Seq.get x0_after b4_i) = (Makoto.Seq.get x0_before b4_i))))

end MakotoPkg
'
defs=$base
state='MakotoPkg.m_writer.T_State'
vars="∀ (x0_a : $state) (x0_b : $state) (x1_b : $state) (x0_s : List Int) (x0_t : List Int) (x1_t : List Int) (x0_ok : Bool) (x0_at : Int) (x0_other : Int) (x0_read : Option Int) (x0_dup : Option Int) (x0_res : Option Int),"
span='MakotoPkg.m_writer.sf_span'
same='(h1 : x0_at = x0_a.f_pos) →
  (h2 : x1_t = x0_t) →
  (h3 : x1_b = x0_b) →
  (h4 : x0_dup = x0_read) →
  (h5 : x0_res = x0_dup) →'
facts="$vars
  $same
  (h6 : match x0_read with | some b1_n => ((($span x0_s x0_t x0_at b1_n) ∧ (b1_n = (x0_at + (1 : Int)))) ∧ ((Makoto.Seq.get x0_t x0_at) = (if x0_ok = true then (1 : Int) else (0 : Int)))) | none => ((x0_t = x0_s) ∧ (x0_at ≥ (Makoto.Seq.len x0_t)))) →
  (h7 : match x0_res with | some b2_i => ((x0_b.f_pos = b2_i) ∧ ((x0_b.f_bad = true) ↔ (x0_a.f_bad = true))) | none => ((x0_b.f_bad = true) ∧ (x0_b.f_pos = x0_at))) →"
size="$facts
  (x1_b.f_bad = true) ↔ ((x0_a.f_bad = true) ∨ (x0_a.f_pos ≥ (Makoto.Seq.len x1_t)))"
claim 0 size "$size"
claim 3 wrong_boundary "$(printf '%s' "$size" | sed '/(h6 :/s/≥/</')"
claim 3 unused_success "$(printf '%s' "$size" | sed '/(h6 :/s/b1_n = (x0_at/b1_n ≤ (x0_at/')"
claim 3 different_span "$(printf '%s' "$size" | sed '/(h6 :/s/x0_at b1_n/x0_at x0_other/')"
claim 3 hidden_span "$(printf '%s' "$size" | sed '/(h6 :/s/∧/∨/')"
claim 3 guarded_alias "$(printf '%s' "$size" | sed '/(h4 :/s/x0_dup = x0_read/(x0_ok = true) → (x0_dup = x0_read)/')"
claim 3 different_output "$(printf '%s' "$size" | sed '/(h2 :/d')"
claim 3 wrong_flag "$(printf '%s' "$size" | sed '/(h7 :/s/x0_a.f_bad = true/x0_a.f_bad = false/')"
claim 3 wrong_failure "$(printf '%s' "$size" | sed '/(h7 :/s/none => ((x0_b.f_bad = true/none => ((x0_b.f_bad = false/')"
claim 3 unmatched_input "$(printf '%s' "$size" | sed '/(h5 :/d')"
byte="$facts
  (¬(x1_b.f_bad = true)) → ((x1_b.f_pos = (x0_a.f_pos + (1 : Int))) ∧ ((Makoto.Seq.get x1_t x0_a.f_pos) = (if x0_ok = true then (1 : Int) else (0 : Int))))"
claim 0 byte "$byte"
claim 3 missing_guard "$(printf '%s' "$byte" | sed '/^  (¬/s/(¬(x1_b.f_bad = true)) → //')"
claim 3 changed_conditional "$(printf '%s' "$byte" | sed '/^  (¬/s/else (0/else (1/')"
claim 3 wrong_position "$(printf '%s' "$byte" | sed '/(h7 :/s/x0_b.f_pos = b2_i/x0_b.f_pos = x0_other/')"
claim 3 unrelated_state "$(printf '%s' "$byte" | sed '/(h3 :/d')"
claim 3 unrelated_index "$(printf '%s' "$byte" | sed '/(h1 :/d')"
claim 3 unrelated_field "$(printf '%s' "$byte" | sed '/^  (¬/s/x1_t x0_a.f_pos/x1_t x1_b.f_pos/')"
claim 3 capture "$(printf '%s' "$byte" | sed 's/b2_i/x0_other/g')"
defs=$(printf '%s' "$base" | sed 's/x0_next ≤/x0_next ≥/')
defs="$defs
"
[ "$base" != "$defs" ]
claim 3 changed_frame "$size"
defs=$base
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Joint option controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 0d7ab51aab9d7f79370444488f1a9f230d580817123c0202a211f0289dda2250 ]
    grep -q '^total 2804 .* joint 4 open 194$' "$tmp/out"
    echo 'Matched the ordered list of 194 open Norito statements.'
fi
