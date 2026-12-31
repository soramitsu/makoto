#!/bin/sh
# Check preservation of the metadata, layout and stored word across writes.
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
    "$derive" archive-coverage-v74 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* visible 1 open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

inductive m_codec.T_Tag where
  | v_Fixed | v_Compact | v_Dense
deriving DecidableEq
instance : Inhabited MakotoPkg.m_codec.T_Tag := ⟨MakotoPkg.m_codec.T_Tag.v_Fixed⟩

def m_codec.sf_word (x0_data : List Int) (x0_at : Int) (x0_count : Int) : Int :=
  @dite Int ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ ((((0 : Int) ≤ x0_at) ∧ (((0 : Int) ≤ x0_count) ∧ (x0_count ≤ (8 : Int)))) ∧ ((x0_at + x0_count) ≤ (Makoto.Seq.len x0_data)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_count = (0 : Int) then (0 : Int) else (let b3_last : Int := x0_count - (1 : Int); Makoto.bor (64 : Nat) false (MakotoPkg.m_codec.sf_word x0_data x0_at b3_last) (((Makoto.Seq.get x0_data (x0_at + b3_last)) * (Makoto.pow2 (b3_last * (8 : Int)))) % (18446744073709551616 : Int)))) (fun g0 => (0 : Int))
termination_by (x0_count + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_codec.sf_magic (x0_data : List Int) : Prop :=
  ((((((Makoto.Seq.len x0_data) ≥ (40 : Int)) ∧ ((Makoto.Seq.get x0_data (0 : Int)) = (78 : Int))) ∧ ((Makoto.Seq.get x0_data (1 : Int)) = (82 : Int))) ∧ ((Makoto.Seq.get x0_data (2 : Int)) = (84 : Int))) ∧ ((Makoto.Seq.get x0_data (3 : Int)) = (48 : Int))) ∧ ((Makoto.Seq.get x0_data (4 : Int)) = (0 : Int))

def m_codec.sf_bounded_metadata (x0_data : List Int) (x0_schema : List Int) (x0_maximum : Int) : Prop :=
  (((((((Makoto.Seq.len x0_data) ≥ (40 : Int)) ∧ ((Makoto.Seq.len x0_schema) = (16 : Int))) ∧ (MakotoPkg.m_codec.sf_magic x0_data)) ∧ ((Makoto.Seq.get x0_data (22 : Int)) = (0 : Int))) ∧ ((((Makoto.Seq.get x0_data (5 : Int)) = (0 : Int)) ∧ (((Makoto.Seq.get x0_data (39 : Int)) = (0 : Int)) ∨ ((Makoto.Seq.get x0_data (39 : Int)) = (2 : Int)))) ∨ (((Makoto.Seq.get x0_data (5 : Int)) = (1 : Int)) ∧ ((Makoto.Seq.get x0_data (39 : Int)) = (0 : Int))))) ∧ (∀ b0_i : Int, (((0 : Int) ≤ b0_i) ∧ (b0_i < (16 : Int))) → ((Makoto.Seq.get x0_data ((6 : Int) + b0_i)) = (Makoto.Seq.get x0_schema b0_i)))) ∧ ((MakotoPkg.m_codec.sf_word x0_data (23 : Int) (8 : Int)) ≤ x0_maximum)

def m_codec.sf_metadata (x0_data : List Int) (x0_schema : List Int) : Prop :=
  MakotoPkg.m_codec.sf_bounded_metadata x0_data x0_schema (67108864 : Int)

def m_codec.sf_declared (x0_data : List Int) : MakotoPkg.m_codec.T_Tag :=
  if (Makoto.Seq.get x0_data (5 : Int)) = (1 : Int) then MakotoPkg.m_codec.T_Tag.v_Dense else (if (Makoto.Seq.get x0_data (39 : Int)) = (2 : Int) then MakotoPkg.m_codec.T_Tag.v_Compact else MakotoPkg.m_codec.T_Tag.v_Fixed)

end MakotoPkg
'
defs=$base
mod='MakotoPkg.m_codec'
vars="∀ (x0_src : List Int) (x0_dst : List Int) (x0_key : List Int) (x0_tag : $mod.T_Tag) (x0_n : Int) (x0_pos : Int),"
left="($mod.sf_metadata x0_src x0_key) ∧ (($mod.sf_declared x0_src) = x0_tag)"
right="($mod.sf_word x0_src (23 : Int) (8 : Int)) = x0_n"
target="(($mod.sf_metadata x0_dst x0_key) ∧ (($mod.sf_declared x0_dst) = x0_tag)) ∧ (($mod.sf_word x0_dst (23 : Int) (8 : Int)) = x0_n)"
entry="$vars
  (h1 : $left) →
  (h2 : ($right) ∧ ((0 : Int) ≤ x0_pos)) →
  (h3 : x0_dst = x0_src) →
  $target"
claim 0 entry "$entry"
claim 3 disjoined "$(printf '%s' "$entry"|sed '/(h2 :/s/∧/∨/')"
claim 3 no_link "$(printf '%s' "$entry"|sed '/(h3 :/d')"
claim 3 guarded "$(printf '%s' "$entry"|sed '/(h3 :/s/x0_dst = x0_src/(x0_pos = (0 : Int)) → (x0_dst = x0_src)/')"
claim 3 different_value "$(printf '%s' "$entry"|sed '/(h2 :/s/x0_n/x0_pos/')"
claim 3 different_key "$(printf '%s' "$entry"|sed '/(h1 :/s/x0_key/x0_dst/')"
store="$vars
  (h1 : ($left) ∧ ($right)) →
  (h2 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_src)) → (((0 : Int) ≤ (Makoto.Seq.get x0_src w0)) ∧ ((Makoto.Seq.get x0_src w0) ≤ (255 : Int))))) →
  (h3 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_dst)) → (((0 : Int) ≤ (Makoto.Seq.get x0_dst w0)) ∧ ((Makoto.Seq.get x0_dst w0) ≤ (255 : Int))))) →
  (h4 : (40 : Int) ≤ x0_pos) →
  (h5 : x0_pos < (Makoto.Seq.len x0_src)) →
  (h6 : x0_dst = (Makoto.Seq.update x0_src x0_pos (7 : Int))) →
  $target"
claim 0 store "$store"
claim 3 last_observed "$(printf '%s' "$store"|sed '/(h4 :/s/40/39/')"
claim 3 changed_slot "$(printf '%s' "$store"|sed '/(h6 :/s/x0_pos/x0_n/')"
claim 3 other_word "$(printf '%s' "$store"|sed '/(h1 :/s/23 : Int/24 : Int/')"
claim 3 changed_list "$(printf '%s' "$store"|sed '/(h6 :/s/x0_src/x0_key/')"
claim 3 no_extent "$(printf '%s' "$store"|sed '/(h5 :/d')"
claim 3 no_domain "$(printf '%s' "$store"|sed '/(h3 :/d')"
claim 3 weakened "$(printf '%s' "$store"|sed '/(h1 :/s/∧/∨/')"
for rule in magic layout schema word; do
    case $rule in
        magic) edit='/78 : Int/s/x0_data (0 : Int)/x0_data (40 : Int)/' ;;
        layout) edit='/v_Dense else/s/39 : Int/40 : Int/' ;;
        schema) edit='/b0_i : Int/s/6 : Int) +/40 : Int) +/' ;;
        word) edit='/b3_last/s/x0_at + b3_last/x0_at + (40 : Int)/' ;;
    esac
    defs=$(printf '%s' "$base" | sed "$edit")
    defs="$defs
"
    [ "$defs" != "$base" ]
    claim 3 "changed_$rule" "$store"
done
defs=$base
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Header visibility controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = dbcebace2277b6a6561fc4328f3f715ca2df0ecd52e5d0837eff238e7d0c62bc ]
    grep -q '^total 2804 .* visible 3 open 189$' "$tmp/out"
    echo 'Matched the ordered list of 189 open Norito statements.'
fi
