#!/bin/sh
# Require an in-range list source, zero-filled base, exact recursive update and byte-valued callback at every position.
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
    "$derive" archive-coverage-v149 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* packing 1 open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

structure m_layout.T_Input where
  f_left : List Int
  f_right : List Int
deriving DecidableEq

def m_layout.sf_pair (x0_values : List Int) (x0_other : List Int) : List Int :=
  ([(Makoto.Seq.get x0_values (0 : Int)) % (4294967296 : Int), (Makoto.Seq.get x0_values (1 : Int)) % (4294967296 : Int), (Makoto.Seq.get x0_values (2 : Int)) % (4294967296 : Int), (Makoto.Seq.get x0_values (3 : Int)) % (4294967296 : Int), (Makoto.Seq.get x0_values (4 : Int)) % (4294967296 : Int), (Makoto.Seq.get x0_values (5 : Int)) % (4294967296 : Int), (Makoto.Seq.get x0_values (6 : Int)) % (4294967296 : Int), (Makoto.Seq.get x0_values (7 : Int)) % (4294967296 : Int)] : List Int)

def m_layout.sf_values (x0_arg : MakotoPkg.m_layout.T_Input) : List Int :=
  MakotoPkg.m_layout.sf_pair (Makoto.Seq.update x0_arg.f_left (0 : Int) (1 : Int)) (Makoto.Seq.update x0_arg.f_right (0 : Int) (2 : Int))

def m_layout.sf_element (x0_items : List Int) (x0_pos : Int) : Int :=
  (x0_pos + (7 : Int)) % (256 : Int)

def m_layout.sf_render (x0_items : List Int) (x0_n : Int) : List Int :=
  @dite (List Int) ((((Makoto.Seq.len x0_items) = (8 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (8 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_items w0)) ∧ ((Makoto.Seq.get x0_items w0) ≤ (4294967295 : Int)))))) ∧ (((0 : Int) ≤ x0_n) ∧ (x0_n ≤ (32 : Int)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_n = (0 : Int) then (List.replicate (32 : Nat) (0 : Int)) else (Makoto.Seq.update (MakotoPkg.m_layout.sf_render x0_items (x0_n - (1 : Int))) (x0_n - (1 : Int)) (MakotoPkg.m_layout.sf_element x0_items (x0_n - (1 : Int))))) (fun g0 => ([] : List Int))
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

end MakotoPkg
'
defs=$base
render="∀ (x0_arg : MakotoPkg.m_layout.T_Input),
  ((Makoto.Seq.len (MakotoPkg.m_layout.sf_render (MakotoPkg.m_layout.sf_values x0_arg) (32 : Int))) = (32 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (32 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get (MakotoPkg.m_layout.sf_render (MakotoPkg.m_layout.sf_values x0_arg) (32 : Int)) w0)) ∧ ((Makoto.Seq.get (MakotoPkg.m_layout.sf_render (MakotoPkg.m_layout.sf_values x0_arg) (32 : Int)) w0) ≤ (255 : Int)))))"
claim 0 render "$render"
mutate() {
    changed=$(printf '%s\n' "$render" | sed "$2")
    [ "$changed" != "$render" ] || exit 1
    claim 3 "$1" "$changed"
}
mutate bytes 's/(255 : Int)/(254 : Int)/'
mutate length 's/) = (32 : Int)/) = (31 : Int)/'
mutate longer 's/(32 : Int)/(33 : Int)/g'
mutate interval 's/w0 < (32/w0 < (33/'
mutate source 's/sf_values/sf_other/g'
mutate function 's/sf_render/sf_change/'
mutate capture 's/x0_arg/w0/g'
mutate type 's/T_Input/T_Missing/'
bad_schema() {
    defs=$(printf '%s\n' "$base" | sed "$2")
    defs="$defs
"
    [ "$defs" != "$base" ] || exit 1
    claim 3 "$1" "$render"
    defs=$base
}
bad_schema shorter 's/(32 : Nat)/(31 : Nat)/'
bad_schema initial 's/(32 : Nat) (0 : Int)/(32 : Nat) (256 : Int)/'
bad_schema byte 's/(256 : Int)/(257 : Int)/'
bad_schema unbounded 's/ % (256 : Int)//'
bad_schema shape 's/(8 : Int)/(7 : Int)/'
bad_schema input 's/(4294967296 : Int)/(4294967297 : Int)/'
bad_schema count 's/, (Makoto.Seq.get x0_values (7 : Int)) % (4294967296 : Int)//'
bad_schema loop 's/sf_render x0_items/sf_other x0_items/'
bad_schema index 's/x0_n - (1/x0_n - (2/g'
bad_schema predecessor 's/sf_element x0_items/sf_element x0_extra/'
bad_schema arguments 's/ x0_arg.f_left/ x0_arg.f_left) (x0_arg.f_right/'
bad_schema signature 's/x0_pos : Int/x0_pos : Bool/'
bad_schema fallback 's/if c1 : x0_n = (0/if c1 : x0_n = (1/'
bad_schema domain 's/≤ (32 : Int)/≤ (31 : Int)/'
bad_schema termination 's/x0_n + (1/x0_n + (2/'
base=$(printf '%s\n' "$base" | sed 's#(x0_pos + (7 : Int)) % (256 : Int)#((Makoto.Seq.get x0_items (x0_pos / (4 : Int))) / (Makoto.pow2 (((3 : Int) - (x0_pos % (4 : Int))) * (8 : Int)))) % (256 : Int)#')
base="$base
"
defs=$base
claim 0 exact "$render"
bad_schema digit 's/(3 : Int) - (x0_pos/(2 : Int) - (x0_pos/'
bad_schema residue 's/(x0_pos % (4 : Int))/(x0_pos % (3 : Int))/'
bad_schema shifted 's/(8 : Int)))) % (256 : Int)/(7 : Int)))) % (256 : Int)/'
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Array packing controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = e0c206cdaa82ba421ad7e275434272a7432fe448c9b98d4e6ab7b025c7331ee0 ]
    grep -q '^total 2804 .* packing 1 open 10$' "$tmp/out"
    echo 'Matched the ordered list of 10 open Norito statements.'
fi
