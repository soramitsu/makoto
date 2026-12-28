#!/bin/sh
# Validate a two-byte load and a rejected replacement that retains the prior length.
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
    "$derive" archive-coverage-v114 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* owned 1 open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

structure m_string.T_Store where
  f_bytes : List Int
  f_used : Int
deriving DecidableEq

def m_string.sf_clear : MakotoPkg.m_string.T_Store :=
  ({ f_bytes := List.replicate (65535 : Nat) (0 : Int), f_used := (0 : Int) } : MakotoPkg.m_string.T_Store)

end MakotoPkg
'
defs=$base
mod=MakotoPkg.m_string
ty="$mod.T_Store"
vars="∀ (x0_initial : $ty) (x0_first : $ty) (x0_final : $ty) (x0_old : Int) (x0_new : Int) (x0_good : List Int) (x0_bad : List Int) (x0_yes : Bool) (x0_no : Bool),
  (h1 : x0_initial = $mod.sf_clear) →
  (h2 : x0_old = x0_initial.f_used) →
  (h3 : x0_new = x0_final.f_used) →
  (h4 : x0_bad = ([(192 : Int), (130 : Int)] : List Int)) →"
steps="  (h5 : ((Makoto.Seq.len x0_good) = (2 : Int)) → ((x0_yes = true) ↔ ((((Makoto.Seq.get x0_good (0 : Int)) < (128 : Int)) ∧ ((Makoto.Seq.get x0_good (1 : Int)) < (128 : Int))) ∨ ((((194 : Int) ≤ (Makoto.Seq.get x0_good (0 : Int))) ∧ ((Makoto.Seq.get x0_good (0 : Int)) ≤ (223 : Int))) ∧ (((128 : Int) ≤ (Makoto.Seq.get x0_good (1 : Int))) ∧ ((Makoto.Seq.get x0_good (1 : Int)) ≤ (191 : Int))))))) →
  (h6 : ((x0_yes = true) → (((x0_first.f_used = (Makoto.Seq.len x0_good)) ∧ (x0_first.f_used ≤ (Makoto.Seq.len x0_first.f_bytes))) ∧ ((Makoto.Seq.subrange x0_first.f_bytes (0 : Int) x0_first.f_used) = x0_good))) ∧ ((¬(x0_yes = true)) → (x0_first = x0_initial))) →
  (h7 : ((Makoto.Seq.len x0_bad) = (2 : Int)) → ((x0_no = true) ↔ ((((Makoto.Seq.get x0_bad (0 : Int)) < (128 : Int)) ∧ ((Makoto.Seq.get x0_bad (1 : Int)) < (128 : Int))) ∨ ((((194 : Int) ≤ (Makoto.Seq.get x0_bad (0 : Int))) ∧ ((Makoto.Seq.get x0_bad (0 : Int)) ≤ (223 : Int))) ∧ (((128 : Int) ≤ (Makoto.Seq.get x0_bad (1 : Int))) ∧ ((Makoto.Seq.get x0_bad (1 : Int)) ≤ (191 : Int))))))) →
  (h8 : ((x0_no = true) → (((x0_final.f_used = (Makoto.Seq.len x0_bad)) ∧ (x0_final.f_used ≤ (Makoto.Seq.len x0_final.f_bytes))) ∧ ((Makoto.Seq.subrange x0_final.f_bytes (0 : Int) x0_final.f_used) = x0_bad))) ∧ ((¬(x0_no = true)) → (x0_final = x0_first))) →
  (h9 : x0_good ="
goal="(((x0_old = (0 : Int)) ∧ (x0_yes = true)) ∧ (¬(x0_no = true))) ∧ (x0_new = (2 : Int))"
pair="$vars
$steps ([(223 : Int), (191 : Int)] : List Int)) →
  $goal"
ascii="$vars
$steps ([(65 : Int), (127 : Int)] : List Int)) →
  $goal"
claim 0 pair "$pair"
claim 0 ascii "$ascii"
mutate() {
    changed=$(printf '%s\n' "$3" | sed "$2")
    [ "$changed" != "$3" ] || exit 1
    claim 3 "$1" "$changed"
}
mutate lead '/(h9 /s/223 :/224 :/' "$pair"
mutate low '/(h9 /s/191 :/127 :/' "$pair"
mutate high '/(h9 /s/191 :/192 :/' "$pair"
mutate text '/(h9 /s/127 :/128 :/' "$ascii"
mutate longer '/(h9 /s/127 : Int)/127 : Int), (0 : Int)/' "$ascii"
mutate good_replacement '/(h4 /s/192 :/194 :/' "$pair"
mutate missing '/(h6 /d' "$pair"
mutate unchanged '/(h8 /s/x0_final = x0_first/x0_final = x0_initial/' "$pair"
mutate wrong_size '/(h3 /s/x0_final/x0_initial/' "$pair"
mutate wrong_initial '/(h2 /s/x0_initial/x0_first/' "$ascii"
mutate wrong_bool '/(h7 /s/x0_no/x0_yes/' "$ascii"
mutate missing_guard '/(h5 /s/194 :/195 :/' "$ascii"
mutate unrelated '/(h6 /s/x0_good/x0_bad/g' "$ascii"
mutate branch '/(h8 /s/¬//' "$pair"
mutate wrong_result '/^  (((x0_old/s/2 :/3 :/' "$pair"
bad_model() {
    defs=$(printf '%s\n' "$base" | sed "$2")
    defs="$defs
"
    [ "$defs" != "$base" ] || exit 1
    claim 3 "$1" "$3"
    defs=$base
}
bad_model changed_used 's/f_used := (0/f_used := (1/' "$pair"
bad_model changed_width 's/65535 :/65534 :/' "$pair"
bad_model missing_field '/f_bytes : List Int/d' "$ascii"
bad_model wrong_type 's/f_used : Int/f_used : Bool/' "$pair"
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Owned text transitions controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = cf1d19cff141d9d169072fdc4f9185f5569a30bf69302bc4f8a0406b193c48a0 ]
    grep -q '^total 2804 .* owned 1 open 74$' "$tmp/out"
    echo 'Matched the ordered list of 74 open Norito statements.'
fi
