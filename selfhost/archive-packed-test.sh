#!/bin/sh
# Establish empty and extended field arrays under explicit alignment facts.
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
    "$derive" archive-coverage-v50 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* arrays 1 open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

def m_test.sf_read (x0_data : List Int) (x0_at : Int) (x0_width : Int) : Int :=
  (Makoto.Seq.get x0_data x0_at) + x0_width

def m_test.sf_array (x0_data : List Int) (x0_at : Int) (x0_n : Int) (x0_span : Int) : Prop :=
  (((((0 : Int) ≤ x0_at) ∧ ((0 : Int) ≤ x0_n)) ∧ (x0_span ≥ (1 : Int))) ∧ ((x0_at + (x0_n * x0_span)) ≤ (Makoto.Seq.len x0_data))) ∧ ((x0_span = (1 : Int)) ∨ (∀ b2_j : Int, (((0 : Int) ≤ b2_j) ∧ (b2_j < x0_n)) → ((MakotoPkg.m_test.sf_read x0_data (x0_at + (b2_j * x0_span)) (x0_span - (1 : Int))) = (13 : Int))))

end MakotoPkg
'
defs=$base
facts='∀ (x0_data : List Int) (x0_other : List Int) (x0_at : Int) (x0_stride : Int) (x0_count : Int) (x0_end : Int) (x0_i : Int) (x1_i : Int) (x2_i : Int) (t0_0 : Int) (t1_0 : Int) (cr3 : Int) (x0_tag : Option Int),
  (h0 : x0_tag = (none : Option Int)) →
  (h1 : ((0 : Int) ≤ x0_at) ∧ (x0_at ≤ (Makoto.Seq.len x0_data))) →
  (h2 : x0_stride ≥ (1 : Int)) →
  '
empty="$facts(h3 : x0_count = (0 : Int)) →
  MakotoPkg.m_test.sf_array x0_data x0_at x0_count x0_stride"
begin="$facts(h3 : x0_i = x0_at) →
  MakotoPkg.m_test.sf_array x0_data x0_at ((x0_i - x0_at) / x0_stride) x0_stride"
step="$facts(h3 : t0_0 = (x0_count * x0_stride)) →
  (h4 : x0_end = (x0_at + t0_0)) →
  (h5 : ((x0_end - x1_i) % x0_stride) = (0 : Int)) →
  (h6 : MakotoPkg.m_test.sf_array x0_data x0_at ((x1_i - x0_at) / x0_stride) x0_stride) →
  (h7 : x0_at ≤ x1_i) →
  (h8 : t1_0 = (x0_stride - (1 : Int))) →
  (h9 : cr3 = (MakotoPkg.m_test.sf_read x0_data x1_i t1_0)) →
  (h10 : cr3 = (13 : Int)) →
  (h11 : x2_i = (x1_i + x0_stride)) →
  (h12 : x2_i ≤ (Makoto.Seq.len x0_data)) →
  MakotoPkg.m_test.sf_array x0_data x0_at ((x2_i - x0_at) / x0_stride) x0_stride"
claim 0 empty "$empty"
claim 0 quotient "$begin"
claim 0 extend "$step"
claim 3 nonempty "$(printf '%s' "$empty" | sed '/h3 :/s/(0 : Int)/(1 : Int)/')"
claim 3 possible-zero-stride "$(printf '%s' "$begin" | sed '/h2 :/s/(1 : Int)/(0 : Int)/')"
claim 3 no-bound "$(printf '%s' "$step" | sed '/(h12 :/d')"
claim 3 no-prior "$(printf '%s' "$step" | sed '/(h6 :/d')"
claim 3 other-list "$(printf '%s' "$step" | sed '/(h6 :/s/x0_data/x0_other/')"
claim 3 guarded-prior "$(printf '%s' "$step" | sed 's/h6 : /h6 : (false = true) → /')"
claim 3 no-alignment "$(printf '%s' "$step" | sed '/(h5 :/d')"
claim 3 no-product "$(printf '%s' "$step" | sed '/(h3 :/d')"
claim 3 other-factor "$(printf '%s' "$step" | sed '/(h3 :/s/\* x0_stride/* x0_count/')"
claim 3 reading-other-list "$(printf '%s' "$step" | sed '/(h9 :/s/x0_data/x0_other/')"
claim 3 wrong-width "$(printf '%s' "$step" | sed '/(h8 :/s/(1 : Int)/(0 : Int)/')"
claim 3 wrong-value "$(printf '%s' "$step" | sed '/(h10 :/s/(13 : Int)/(14 : Int)/')"
claim 3 wrong-step "$(printf '%s' "$step" | sed '/(h11 :/s/+ x0_stride/+ x0_count/')"
defs=$(printf '%s' "$base" | sed 's/b2_j < x0_n/b2_j ≤ x0_n/')
defs="$defs
"
claim 3 inclusive "$empty"
defs=$(printf '%s' "$base" | sed 's/b2_j \* x0_span/b2_j * x0_at/')
defs="$defs
"
claim 3 changed-index "$step"
defs=$base
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Field array controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 2febaf1c86f2fe8517f078eb1b38a943e5e3e89a85295580e737da8b095000b3 ]
    grep -q '^total 2804 .* open 274$' "$tmp/out"
    echo 'Matched the ordered list of 274 open Norito statements.'
fi
