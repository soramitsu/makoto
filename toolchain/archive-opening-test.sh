#!/bin/sh
# Check both zero-index branches of a guarded state update, including its original domain and each copied field.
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
    "$derive" archive-coverage-v143 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* opening 1 open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

structure m_core.T_Queue where
  f_state : List Int
  f_block : List Int
  f_bytes : Int
deriving DecidableEq

inductive m_batch.T_Mode where
  | v_Default | v_Other | v_Other_224 | v_Other_256
deriving DecidableEq

structure m_batch.T_Staged where
  f_algorithm : MakotoPkg.m_batch.T_Mode
  f_state : List Int
  f_block : List Int
  f_low : Int
  f_high : Int
deriving DecidableEq

def m_core.sf_callback (x0_seed : List Int) (x0_block : List Int) : List Int :=
  x0_seed

def m_core.sf_fold (x0_origin : MakotoPkg.m_core.T_Queue) (x0_input : List Int) (x0_n : Int) : MakotoPkg.m_core.T_Queue :=
  @dite MakotoPkg.m_core.T_Queue ((((((Makoto.Seq.len x0_origin.f_state) = (8 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (8 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_origin.f_state w0)) ∧ ((Makoto.Seq.get x0_origin.f_state w0) ≤ (4294967295 : Int)))))) ∧ ((((Makoto.Seq.len x0_origin.f_block) = (64 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (64 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_origin.f_block w0)) ∧ ((Makoto.Seq.get x0_origin.f_block w0) ≤ (255 : Int)))))) ∧ (((0 : Int) ≤ x0_origin.f_bytes) ∧ (x0_origin.f_bytes ≤ (18446744073709551615 : Int))))) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_input)) → (((0 : Int) ≤ (Makoto.Seq.get x0_input w0)) ∧ ((Makoto.Seq.get x0_input w0) ≤ (255 : Int)))))) ∧ (((0 : Int) ≤ x0_n) ∧ (x0_n ≤ (Makoto.Seq.len x0_input)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_n = (0 : Int) then x0_origin else (let b3_prev : MakotoPkg.m_core.T_Queue := MakotoPkg.m_core.sf_fold x0_origin x0_input (x0_n - (1 : Int)); let b4_used : Int := ((x0_origin.f_bytes + x0_n) - (1 : Int)) % (64 : Int); let b5_block : List Int := Makoto.Seq.update b3_prev.f_block b4_used (Makoto.Seq.get x0_input (x0_n - (1 : Int))); let b6_state : List Int := if c2 : b4_used = (63 : Int) then (MakotoPkg.m_core.sf_callback b3_prev.f_state b5_block) else b3_prev.f_state; ({ f_state := b6_state, f_block := b5_block, f_bytes := x0_origin.f_bytes } : MakotoPkg.m_core.T_Queue))) (fun g0 => ({ f_state := ([] : List Int), f_block := ([] : List Int), f_bytes := (0 : Int) } : MakotoPkg.m_core.T_Queue))
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_batch.sf_callback (x0_seed : List Int) (x0_block : List Int) : List Int :=
  x0_seed

def m_batch.sf_fold (x0_origin : MakotoPkg.m_batch.T_Staged) (x0_input : List Int) (x0_n : Int) : MakotoPkg.m_batch.T_Staged :=
  @dite MakotoPkg.m_batch.T_Staged ((((((Makoto.Seq.len x0_origin.f_state) = (8 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (8 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_origin.f_state w0)) ∧ ((Makoto.Seq.get x0_origin.f_state w0) ≤ (18446744073709551615 : Int)))))) ∧ ((((Makoto.Seq.len x0_origin.f_block) = (128 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (128 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_origin.f_block w0)) ∧ ((Makoto.Seq.get x0_origin.f_block w0) ≤ (255 : Int)))))) ∧ ((((0 : Int) ≤ x0_origin.f_low) ∧ (x0_origin.f_low ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ x0_origin.f_high) ∧ (x0_origin.f_high ≤ (18446744073709551615 : Int)))))) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_input)) → (((0 : Int) ≤ (Makoto.Seq.get x0_input w0)) ∧ ((Makoto.Seq.get x0_input w0) ≤ (255 : Int)))))) ∧ (((0 : Int) ≤ x0_n) ∧ (x0_n ≤ (Makoto.Seq.len x0_input)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_n = (0 : Int) then x0_origin else (let b3_prev : MakotoPkg.m_batch.T_Staged := MakotoPkg.m_batch.sf_fold x0_origin x0_input (x0_n - (1 : Int)); let b4_used : Int := ((x0_origin.f_low + x0_n) - (1 : Int)) % (128 : Int); let b5_block : List Int := Makoto.Seq.update b3_prev.f_block b4_used (Makoto.Seq.get x0_input (x0_n - (1 : Int))); let b6_state : List Int := if c2 : b4_used = (127 : Int) then (MakotoPkg.m_batch.sf_callback b3_prev.f_state b5_block) else b3_prev.f_state; ({ f_algorithm := x0_origin.f_algorithm, f_state := b6_state, f_block := b5_block, f_low := x0_origin.f_low, f_high := x0_origin.f_high } : MakotoPkg.m_batch.T_Staged))) (fun g0 => ({ f_algorithm := MakotoPkg.m_batch.T_Mode.v_Default, f_state := ([] : List Int), f_block := ([] : List Int), f_low := (0 : Int), f_high := (0 : Int) } : MakotoPkg.m_batch.T_Staged))
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

end MakotoPkg
'
defs=$base
single="∀ (x0_origin : MakotoPkg.m_core.T_Queue) (x0_input : List Int) (x0_snapshot : List Int) (x0_block : List Int) (x0_index : Int),
  (h1 : (((Makoto.Seq.len x0_origin.f_state) = (8 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (8 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_origin.f_state w0)) ∧ ((Makoto.Seq.get x0_origin.f_state w0) ≤ (4294967295 : Int)))))) ∧ ((((Makoto.Seq.len x0_origin.f_block) = (64 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (64 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_origin.f_block w0)) ∧ ((Makoto.Seq.get x0_origin.f_block w0) ≤ (255 : Int)))))) ∧ (((0 : Int) ≤ x0_origin.f_bytes) ∧ (x0_origin.f_bytes ≤ (18446744073709551615 : Int))))) →
  (h2 : ((0 : Int) ≤ (Makoto.Seq.len x0_input)) ∧ (((Makoto.Seq.len x0_input) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_input)) → (((0 : Int) ≤ (Makoto.Seq.get x0_input w0)) ∧ ((Makoto.Seq.get x0_input w0) ≤ (255 : Int))))))) →
  (h3 : x0_snapshot = x0_origin.f_state) →
  (h5 : x0_block = x0_origin.f_block) →
  (h13 : x0_index = (0 : Int)) →
  ({ f_state := x0_snapshot, f_block := x0_block, f_bytes := x0_origin.f_bytes } : MakotoPkg.m_core.T_Queue) = (MakotoPkg.m_core.sf_fold x0_origin x0_input x0_index)"
wide="∀ (x0_origin : MakotoPkg.m_batch.T_Staged) (x0_input : List Int) (x0_snapshot : List Int) (x0_block : List Int) (x0_index : Int),
  (h1 : (((Makoto.Seq.len x0_origin.f_state) = (8 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (8 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_origin.f_state w0)) ∧ ((Makoto.Seq.get x0_origin.f_state w0) ≤ (18446744073709551615 : Int)))))) ∧ ((((Makoto.Seq.len x0_origin.f_block) = (128 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (128 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_origin.f_block w0)) ∧ ((Makoto.Seq.get x0_origin.f_block w0) ≤ (255 : Int)))))) ∧ ((((0 : Int) ≤ x0_origin.f_low) ∧ (x0_origin.f_low ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ x0_origin.f_high) ∧ (x0_origin.f_high ≤ (18446744073709551615 : Int)))))) →
  (h2 : ((0 : Int) ≤ (Makoto.Seq.len x0_input)) ∧ (((Makoto.Seq.len x0_input) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_input)) → (((0 : Int) ≤ (Makoto.Seq.get x0_input w0)) ∧ ((Makoto.Seq.get x0_input w0) ≤ (255 : Int))))))) →
  (h8 : x0_snapshot = x0_origin.f_state) →
  (h10 : x0_block = x0_origin.f_block) →
  (h18 : x0_index = (0 : Int)) →
  ({ f_algorithm := x0_origin.f_algorithm, f_state := x0_snapshot, f_block := x0_block, f_low := x0_origin.f_low, f_high := x0_origin.f_high } : MakotoPkg.m_batch.T_Staged) = (MakotoPkg.m_batch.sf_fold x0_origin x0_input x0_index)"
claim 0 single "$single"
claim 0 wide "$wide"
mutate() {
    changed=$(printf '%s\n' "$2" | sed "$3")
    [ "$changed" != "$2" ] || exit 1
    claim 3 "$1" "$changed"
}
mutate bytes "$single" '/(h2 /d'
mutate domain "$wide" '/(h1 /s/128/127/'
mutate unchecked "$wide" '/(h2 /s/255/256/'
mutate origin "$single" '/(h3 /s/f_state/f_block/'
mutate missing "$wide" '/(h10 /d'
mutate shifted "$single" '/(h13 /s/(0 : Int)/(1 : Int)/'
mutate stale "$wide" '/(h18 /d'
mutate counter "$wide" "\$s/f_high := x0_origin.f_high/f_high := x0_origin.f_low/"
mutate swapped "$single" "\$s/f_state := x0_snapshot/f_state := x0_block/"
mutate initial "$single" 's/x0_snapshot : List Int/x0_snapshot : Int/'
mutate other "$single" "\$s/sf_fold/sf_other/"
mutate wrong "$wide" "\$s/T_Staged/T_Queue/"
bad_schema() {
    defs=$(printf '%s\n' "$base" | sed "$3")
    defs="$defs
"
    [ "$defs" != "$base" ] || exit 1
    claim 3 "$1" "$2"
    defs=$base
}
bad_schema typed "$single" 's/f_bytes : Int/f_bytes : Bool/'
bad_schema tagged "$wide" 's/f_algorithm : MakotoPkg.m_batch.T_Mode/f_algorithm : Int/'
bad_schema range "$single" 's/(64 : Int))/(63 : Int))/'
bad_schema zero "$wide" 's/if c1 : x0_n = (0/if c1 : x0_n = (1/'
bad_schema predicate "$single" 's/≤ x0_n/< x0_n/'
bad_schema recurse "$wide" 's/sf_fold x0_origin/sf_alt x0_origin/'
bad_schema predecessor "$single" 's/x0_n - (1/x0_n - (2/'
bad_schema copy "$wide" 's/update b3_prev.f_block/update b3_prev.f_state/'
bad_schema alias "$single" 's/b6_state/b5_block/g'
bad_schema actuals "$wide" 's/callback b3_prev.f_state b5_block/callback b5_block b3_prev.f_state/'
bad_schema fallback "$wide" 's/T_Mode.v_Default/T_Mode.v_Other/'
bad_schema target "$single" 's/f_block := b5_block/f_block := b3_prev.f_block/'
bad_schema signature "$single" 's/x0_seed : List Int/x0_seed : Int/'
bad_schema measure "$wide" 's/termination_by (x0_n + (1/termination_by (x0_n + (2/'
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Initial state controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 7c2f7181b6db9941b2ddcd7f726a2ebcbd50f692d57cbc66a79a82ec9a6b56de ]
    grep -q '^total 2804 .* opening 2 open 22$' "$tmp/out"
    echo 'Matched the ordered list of 22 open Norito statements.'
fi
