#!/bin/sh
# Check exact little-endian recurrence, byte range and width guards.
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
    "$derive" archive-coverage-v89 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* descending 1 open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

def m_code.sf_read (x0_data : List Int) (x0_at : Int) (x0_width : Int) : Int :=
  @dite Int ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ ((((0 : Int) ≤ x0_at) ∧ ((0 : Int) ≤ x0_width)) ∧ ((x0_at + x0_width) ≤ (Makoto.Seq.len x0_data)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_width = (0 : Int) then (0 : Int) else ((Makoto.Seq.get x0_data x0_at) + ((256 : Int) * (MakotoPkg.m_code.sf_read x0_data (x0_at + (1 : Int)) (x0_width - (1 : Int)))))) (fun g0 => (0 : Int))
termination_by (x0_width + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_code.sf_power (x0_radix : Int) (x0_n : Int) : Int :=
  if g0 : (x0_radix > (0 : Int)) ∧ (x0_n ≥ (0 : Int)) then (if c1 : x0_n = (0 : Int) then (1 : Int) else (x0_radix * (MakotoPkg.m_code.sf_power x0_radix (x0_n - (1 : Int))))) else (0 : Int)
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

end MakotoPkg
'
defs=$base
mod=MakotoPkg.m_code
vars='∀ (x0_data : List Int) (x0_pos : Int) (x0_index : Int) (x0_prev : Int) (x0_size : Int) (x0_at : Int) (x0_old : Int) (x0_new : Int) (x0_byte : Int) (x0_shift : Int),'
prefix="$vars
  (h1 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) →
  (h2 : ((0 : Int) ≤ x0_at) ∧ ((x0_at + x0_size) ≤ (Makoto.Seq.len x0_data))) →
  (h3 : x0_size ≤ (8 : Int)) →
  (h4 : ((0 : Int) ≤ x0_index) ∧ (x0_index < x0_size)) →"
goal="x0_new = ($mod.sf_read x0_data (x0_at + x0_index) (x0_size - x0_index))"
read="$prefix
  (h5 : x0_prev = (x0_index + (1 : Int))) →
  (h6 : x0_old = ($mod.sf_read x0_data (x0_at + x0_prev) (x0_size - x0_prev))) →
  (h7 : x0_shift = ((x0_old * (256 : Int)) % (18446744073709551616 : Int))) →
  (h8 : x0_pos = (x0_at + x0_index)) →
  (h9 : x0_byte = (Makoto.Seq.get x0_data x0_pos)) →
  (h10 : x0_new = (Makoto.bor (64 : Nat) false x0_shift x0_byte)) →
  $goal"
bound="$prefix
  (h5 : $goal) →
  x0_new < ($mod.sf_power (256 : Int) (x0_size - x0_index))"
claim 0 step "$read"
claim 0 capacity "$bound"
mutate() {
    changed=$(printf '%s\n' "$3" | sed "$2")
    [ "$changed" != "$3" ] || exit 1
    claim 3 "$1" "$changed"
}
mutate no_bytes '/(h1 /d' "$read"
mutate byte_range '/(h1 /s/255 :/256 :/' "$read"
mutate end_guard '/(h2 /d' "$read"
mutate ninth '/(h3 /s/8 :/9 :/' "$read"
mutate no_direction '/(h4 /s/ < / ≤ /' "$read"
mutate moved '/(h5 /s/(1 :/(2 :/' "$read"
mutate shifted '/(h7 /s/256 :/512 :/' "$read"
mutate wrapped '/(h7 /s/18446744073709551616/18446744073709551615/' "$read"
mutate location '/(h8 /s/x0_index/x0_prev/' "$read"
mutate unknown_byte '/(h9 /d' "$read"
mutate narrow '/(h10 /s/64 :/32 :/' "$read"
mutate wrong_arm '/(h10 /s/false/true/' "$read"
mutate bad_count '/(h6 /s/ - x0_prev/ - x0_index/' "$read"
mutate wrong_kind '/(h6 /s/sf_read/sf_other/' "$read"
mutate wrong_base '/sf_power/s/256 :/128 :/' "$bound"
mutate wrong_power '/sf_power/s/x0_index/x0_prev/' "$bound"
mutate missing_input '/(h5 /d' "$bound"
mutate no_domain '/(h1 /d' "$bound"
bad_model() {
    defs=$(printf '%s\n' "$base" | sed "$2")
    defs="$defs
"
    [ "$defs" != "$base" ] || exit 1
    claim 3 "$1" "$3"
    defs=$base
}
bad_model changed_radix 's/256 : Int/257 : Int/' "$read"
bad_model changed_index 's/x0_at + (1 :/x0_at + (2 :/' "$bound"
bad_model bad_power 's/x0_radix \*/x0_radix +/' "$bound"
bad_model bad_empty 's/then (1 : Int)/then (0 : Int)/' "$bound"
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Descending reads controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 10e9e0dc791118075f1d408cb9b5d943d9427a09c3485ac2b9aa857106c2c68c ]
    grep -q '^total 2804 .* descending 2 open 133$' "$tmp/out"
    echo 'Matched the ordered list of 133 open Norito statements.'
fi
