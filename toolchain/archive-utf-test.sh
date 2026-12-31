#!/bin/sh
# Check guarded validators, pair definitions and a length-carrying record copy.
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
    "$derive" archive-coverage-v67 "$1" "$2" >"$tmp/out" || code=$?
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
    elif [ "$2" = joined ]; then
        # The arithmetic profile also handles these shorter expressions.
        grep -q '^total 1 .* open 0$' "$tmp/out"
    else
        # Shorter instances may also close using earlier arithmetic rules.
        grep -q '^total 1 .* open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

structure m_test.T_Text where
  f_data : List Int
  f_n : Int
deriving DecidableEq

def m_test.sf_ok (x0_s : List Int) (x0_at : Int) (x0_n : Int) : Prop :=
  x0_at = x0_n

def m_test.sf_pair (x0_a : Int) (x0_b : Int) : Prop :=
  ((x0_a < (128 : Int)) ∧ (x0_b < (128 : Int))) ∨ ((((194 : Int) ≤ x0_a) ∧ (x0_a ≤ (223 : Int))) ∧ (((128 : Int) ≤ x0_b) ∧ (x0_b ≤ (191 : Int))))

end MakotoPkg
'
defs=$base
vars='∀ (x0_src : List Int) (x0_other : List Int) (x0_skip : Bool) (x0_n : Int) (cr2 : Bool) (x0_fail : Bool),'
facts="$vars
  (h1 : x0_skip = (decide ((Makoto.Seq.len x0_src) > (32 : Int)))) →
  (h2 : (x0_skip = false) → (x0_n = (Makoto.Seq.len x0_src))) →
  (h3 : (x0_skip = false) → ((cr2 = true) ↔ (MakotoPkg.m_test.sf_ok x0_src (0 : Int) x0_n))) →
  (h4 : (x0_skip = false) → (((((0 : Int) ≤ x0_n) ∧ (x0_n ≤ (Makoto.Seq.len x0_src))) ∧ (∀ b5_i : Int, (((0 : Int) ≤ b5_i) ∧ (b5_i < x0_n)) → ((Makoto.Seq.get x0_src b5_i) < (128 : Int)))) → (cr2 = true))) →
  (h5 : (x0_skip = false) → (((((0 : Int) < x0_n) ∧ (x0_n ≤ (Makoto.Seq.len x0_src))) ∧ (x0_n = ((0 : Int) + (2 : Int)))) → ((cr2 = true) ↔ (MakotoPkg.m_test.sf_pair (Makoto.Seq.get x0_src (0 : Int)) (Makoto.Seq.get x0_src ((0 : Int) + (1 : Int))))))) →
  (h6 : (x0_skip = false) → (x0_fail = (!cr2))) →"
failed="$facts
  (h7 : x0_fail = true) →"
no="$failed
  (false = true) ↔ (((Makoto.Seq.len x0_src) ≤ (32 : Int)) ∧ (MakotoPkg.m_test.sf_ok x0_src (0 : Int) (Makoto.Seq.len x0_src)))"
claim 0 rejected "$no"
claim 3 wrong_cap "$(printf '%s' "$no" | sed '/(h1 :/s/32/31/')"
claim 3 bad_flag "$(printf '%s' "$no" | sed '/(h7 :/s/true/false/')"
claim 3 wrong_input "$(printf '%s' "$no" | sed '/(h3 :/s/x0_src/x0_other/')"
ascii="$failed
  (((Makoto.Seq.len x0_src) ≤ (32 : Int)) ∧ (∀ b1_k : Int, (((0 : Int) ≤ b1_k) ∧ (b1_k < (Makoto.Seq.len x0_src))) → ((Makoto.Seq.get x0_src b1_k) < (128 : Int)))) → (false = true)"
claim 0 ascii "$ascii"
claim 3 weak_bound "$(printf '%s' "$ascii" | sed '/(h4 :/s/128/127/')"
claim 3 omitted_length "$(printf '%s' "$ascii" | sed '/(h2 :/d')"
claim 3 changed_ascii_flag "$(printf '%s' "$ascii" | sed '/(h4 :/s/false/true/')"
two="$failed
  ((Makoto.Seq.len x0_src) = (2 : Int)) → ((false = true) ↔ ((((Makoto.Seq.get x0_src (0 : Int)) < (128 : Int)) ∧ ((Makoto.Seq.get x0_src (1 : Int)) < (128 : Int))) ∨ ((((194 : Int) ≤ (Makoto.Seq.get x0_src (0 : Int))) ∧ ((Makoto.Seq.get x0_src (0 : Int)) ≤ (223 : Int))) ∧ (((128 : Int) ≤ (Makoto.Seq.get x0_src (1 : Int))) ∧ ((Makoto.Seq.get x0_src (1 : Int)) ≤ (191 : Int))))))"
claim 0 failed_pair "$two"
claim 0 success_pair "$(printf '%s' "$two" | sed '/(h7 :/s/true/false/;s/((false = true) ↔/((true = true) ↔/')"
claim 3 wrong_pair "$(printf '%s' "$two" | sed '/(h5 :/s/1 : Int/0 : Int/')"
claim 3 reversed "$(printf '%s' "$two" | sed '/(h7 :/s/true/false/')"
claim 3 missing_equivalence "$(printf '%s' "$two" | sed '/(h5 :/d')"
claim 3 mismatched_second "$(printf '%s' "$two" | sed 's/191 : Int/190 : Int/')"
copy='∀ (x0_r : MakotoPkg.m_test.T_Text) (x1_r : MakotoPkg.m_test.T_Text) (x2_r : MakotoPkg.m_test.T_Text) (x0_src : List Int) (cw4_0 : List Int) (t0_0 : Int) (t1_0 : Int),
  (h1 : t0_0 = (Makoto.Seq.len x0_src)) →
  (h2 : t0_0 ≤ (Makoto.Seq.len cw4_0)) →
  (h3 : (Makoto.Seq.subrange cw4_0 (0 : Int) ((0 : Int) + t0_0)) = (Makoto.Seq.subrange x0_src (0 : Int) t0_0)) →
  (h4 : x1_r = ({ x0_r with f_data := cw4_0 })) →
  (h5 : t1_0 = t0_0) →
  (h6 : x2_r = ({ x1_r with f_n := t1_0 })) →
  ((true = true) → (((x2_r.f_n = (Makoto.Seq.len x0_src)) ∧ (x2_r.f_n ≤ (Makoto.Seq.len x2_r.f_data))) ∧ ((Makoto.Seq.subrange x2_r.f_data (0 : Int) x2_r.f_n) = x0_src))) ∧ ((¬(true = true)) → (x2_r = x0_r))'
claim 0 copy "$copy"
claim 3 missing_content "$(printf '%s' "$copy" | sed '/(h3 :/d')"
claim 3 missing_update "$(printf '%s' "$copy" | sed '/(h4 :/d')"
claim 3 stale_length "$(printf '%s' "$copy" | sed '/(h5 :/s/t0_0/(0 : Int)/')"
claim 3 wrong_base "$(printf '%s' "$copy" | sed '/(h6 :/s/x1_r/x0_r/')"
defs=$(printf '%s' "$base" | sed 's/191 : Int/190 : Int/')
defs="$defs
"
claim 3 wrong_definition "$two"
defs=$(printf '%s' "$base" | sed 's/f_data : List Int/f_other : List Int/')
defs="$defs
"
claim 3 missing_field "$copy"
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Validation transfer controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 3a984a4e5634b2b7201becee2b2fbfd937aac162e81a433734e9b07911f1db48 ]
    grep -q '^total 2804 .* utf 5 open 212$' "$tmp/out"
    echo 'Matched the ordered list of 212 open Norito statements.'
fi
