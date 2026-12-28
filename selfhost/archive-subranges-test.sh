#!/bin/sh
# Check bounded countdowns and exact prefix observations before and after updates.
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
    "$derive" archive-coverage-v83 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* subranges 1 open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

def m_part.sf_step (x0_initial : Int) (x0_count : Int) : Int :=
  if g0 : (((0 : Int) ≤ x0_initial) ∧ (x0_initial ≤ (65535 : Int))) ∧ ((0 : Int) ≤ x0_count) then (if c1 : x0_count = (0 : Int) then x0_initial else (let b0_previous : Int := MakotoPkg.m_part.sf_step x0_initial (x0_count - (1 : Int)); let b1_shifted : Int := (b0_previous * (2 : Int)) % (65536 : Int); if c2 : (Makoto.band (16 : Nat) false b0_previous (32768 : Int)) ≠ (0 : Int) then (Makoto.bxor (16 : Nat) false b1_shifted (4129 : Int)) else b1_shifted)) else (0 : Int)
termination_by (x0_count + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_part.sf_observe (x0_data : List Int) : Int :=
  Makoto.Seq.len x0_data

def m_part.sf_other (x0_data : List Int) : Int :=
  (0 : Int)

end MakotoPkg
'
defs=$base
range='∀ (x0_data : List Int),
  (h1 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) →
  ((0 : Int) ≤ (if (Makoto.Seq.len x0_data) = (0 : Int) then (65535 : Int) else (MakotoPkg.m_part.sf_step (Makoto.bxor (16 : Nat) false (MakotoPkg.m_part.sf_observe (Makoto.Seq.subrange x0_data (0 : Int) ((Makoto.Seq.len x0_data) - (1 : Int)))) ((Makoto.Seq.get x0_data ((Makoto.Seq.len x0_data) - (1 : Int))) * (256 : Int))) (8 : Int)))) ∧ ((if (Makoto.Seq.len x0_data) = (0 : Int) then (65535 : Int) else (MakotoPkg.m_part.sf_step (Makoto.bxor (16 : Nat) false (MakotoPkg.m_part.sf_observe (Makoto.Seq.subrange x0_data (0 : Int) ((Makoto.Seq.len x0_data) - (1 : Int)))) ((Makoto.Seq.get x0_data ((Makoto.Seq.len x0_data) - (1 : Int))) * (256 : Int))) (8 : Int))) ≤ (65535 : Int))'
claim 0 bound "$range"
m='MakotoPkg.m_part'
vars='∀ (x0_data : List Int) (x1_data : List Int) (x0_used : Int) (x0_at : Int) (cr2 : Int) (x0_count : Int),'
bounds='  (h1 : (0 : Int) ≤ x0_used) →
  (h2 : x0_used ≤ x0_at) →
  (h3 : x0_at < (Makoto.Seq.len x0_data)) →'
write='  (h6 : x1_data = (Makoto.Seq.update x0_data x0_at (41 : Int))) →'
goal="x0_count = ($m.sf_observe (Makoto.Seq.subrange x1_data (0 : Int) x0_used))"
prefix="$vars
$bounds
  (h4 : cr2 = ($m.sf_observe (Makoto.Seq.subrange x0_data (0 : Int) x0_used))) →
  (h5 : x0_count = cr2) →
$write
  $goal"
later="$vars
$bounds
  (h4 : x0_count = ($m.sf_other (Makoto.Seq.subrange x0_data (0 : Int) x0_at))) →
  (h5 : x0_count = ($m.sf_observe (Makoto.Seq.subrange x0_data (0 : Int) x0_used))) →
$write
  $goal"
claim 0 prefix "$prefix"
claim 0 later "$later"
reject() {
    mutated=$(printf '%s' "$2" | sed "$3")
    [ "$mutated" != "$2" ] || exit 1
    claim 3 "$1" "$mutated"
}
reject larger_default "$range" 's/then (65535/then (65536/g'
reject smaller_max "$range" 's/≤ (65535 : Int))$/≤ (65534 : Int))/'
reject larger_min "$range" '/sf_step/s/((0 : Int) ≤/((1 : Int) ≤/'
reject changed_return "$range" 's/sf_step/sf_missing/g'
reject missing_alias "$prefix" '/(h5 :/d'
reject wrong_list "$prefix" '/(h6 :/s/update x0_data/update x1_data/'
reject first_byte "$prefix" '/(h4 :/s/(0 : Int)/(1 : Int)/'
reject shorter_range "$prefix" '/(h4 :/s/x0_used/x0_at/'
reject preceding_index "$later" '/(h2 :/s/≤/>/'
reject no_limit "$later" '/(h3 :/d'
reject missing_min "$later" '/(h1 :/d'
reject unknown_update "$later" '/(h6 :/d'
reject changed_after "$later" '/(h5 :/s/sf_observe/sf_other/'
reject changed_end "$later" '/(h5 :/s/x0_used/x0_at/'
for edit in 's/65536 : Int/65537 : Int/' 's/4129 : Int/65536 : Int/' 's/65535 : Int/65536 : Int/' 's/else (0 : Int)/else (-1 : Int)/' 's/16 : Nat/32 : Nat/' 's/then x0_initial/then x0_count/'; do
    defs=$(printf '%s' "$base" | sed "$edit")
    defs="$defs
"
    [ "$defs" != "$base" ]
    claim 3 changed_declaration "$range"
done
defs=$base
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Prefix observation controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 7c4226ba44ee8eef0d32febdf5fa3a068d0e866d58b769376f05d1a60a4dd636 ]
    grep -q '^total 2804 .* subranges 3 open 151$' "$tmp/out"
    echo 'Matched the ordered list of 151 open Norito statements.'
fi
