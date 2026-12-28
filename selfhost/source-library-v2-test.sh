#!/bin/sh
# All source checks use the original 0.1 inventory algorithm. Profile
# two adds proof rules and cannot silently upgrade an earlier pin.
set -eu
export LC_ALL=C
derive=$1
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
pinned=$here/source-pinned
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
run_check() {
    expected=$1
    shift
    code=0
    "$derive" "$@" >"$tmp/result" || code=$?
    if [ "$code" != "$expected" ]; then
        echo "Unexpected status $code for $*" >&2
        cat "$tmp/result" >&2
        exit 1
    fi
    if [ "$code" = 1 ]; then test ! -s "$tmp/result"; fi
}
check_source() {
    root=$pinned/$1
    pin=$root.pin
    run_check 0 source-archive-v2 "$root" "$pin"
    grep -q "^total $2 .* library $3 open 0$" "$tmp/result"
    sed 's@archive/2 archive-coverage-v152@archive/1 archive-coverage-v151@' "$pin" >"$tmp/old"
    run_check 3 source-archive-v1 "$root" "$tmp/old"
    grep -q "^total $2 .* layoutcheck [0-9]* open $3$" "$tmp/result"
    run_check 1 source-archive-v2 "$root" "$tmp/old"
    run_check 1 source-archive-v1 "$root" "$pin"
    sed 's@archive/2@archive/02@' "$pin" >"$tmp/version"
    run_check 1 source-archive-v2 "$root" "$tmp/version"
    sed 's/v152 /v151 /' "$pin" >"$tmp/profile"
    run_check 1 source-archive-v2 "$root" "$tmp/profile"
    echo "$1 established all $2 statements with $3 new proofs."
}

check_source adler2 69 1
check_source ctr-current 71 4
run_check 1 source-archive-v2 "$pinned/ctr-current" "$pinned/adler2.pin"
cp -Rp "$pinned/adler2" "$tmp/bad"
sed 's/==> result == 1;/==> result == 2;/' "$pinned/adler2/src/adler2.spec.mkt" >"$tmp/bad/src/adler2.spec.mkt"
run_check 1 source-archive-v2 "$tmp/bad" "$pinned/adler2.pin"
# Supply the genuine digests of each false revision. Its obligation must
# reach proof search and remain open, even with correct identity checks.
refuse_false() {
    echo "makoto-source-archive/2 archive-coverage-v152 sha256:$1 sha256:$2 69" >"$tmp/false"
    run_check 3 source-archive-v2 "$tmp/bad" "$tmp/false"
    grep -Fxq "open adler2::adler32#$3.postcondition.1" "$tmp/result"
}
refuse_false 71ef5639903b457cb1b92d034b71172bea1348f27d6f6ad1f8d704baf2dcc8a1 \
    2c722eaaef59058d83c15ca799d5974112b6b33564fd4a5682a73c7c2a9d442e s2
cp "$pinned/adler2/src/adler2.spec.mkt" "$tmp/bad/src/"
sed 's/update(initial(), &input)/update(0, \&input)/' "$pinned/adler2/src/adler2.mkt" >"$tmp/bad/src/adler2.mkt"
run_check 1 source-archive-v2 "$tmp/bad" "$pinned/adler2.pin"
refuse_false e7e4ca7c2f8f84ce2d9b18ab281b9db35b2a92a58f22dedd55c6c560cc33d163 \
    b64c92fe4f758565fd868426aea1f583da4d1694ac5b61fa031104fdf791e155 s1
# Matching source hash for a 0.2 manifest and unchanged file contents
# cannot license a 0.1 translation.
cp "$pinned/adler2/src/adler2.mkt" "$tmp/bad/src/"
sed 's/makoto = "0.1.0"/makoto = "0.2.0"/' "$pinned/adler2/Kamotsu.toml" >"$tmp/bad/Kamotsu.toml"
sed 's/sha256:[0-9a-f]* /sha256:8fe7ed10c109abdccedd16b562f3899c19ab6303db834c8d7c323ade809b5ea2 /' "$pinned/adler2.pin" >"$tmp/modern"
run_check 1 source-archive-v2 "$tmp/bad" "$tmp/modern"

# Exercise the new reasoning without depending on a particular package.
# Each change gets its own archive digest and the same invented ID.
digest() {
    if command -v sha256sum >/dev/null 2>&1; then
        hash=$(sha256sum < "$1")
    else
        hash=$(shasum -a 256 < "$1")
    fi
    echo "$hash" | cut -d' ' -f1
}
case_number=0
claim() {
    case_number=$((case_number+1))
    printf '%s\000sample::goal#s1.assert.1\000%s\000' "$defs" "$3" >"$tmp/example"
    run_check "$1" archive-coverage-v152 "$tmp/example" "$(digest "$tmp/example")"
    if [ "$1" = 0 ]; then
        grep -q '^total 1 .* library 1 open 0$' "$tmp/result"
    else
        grep -qx 'open sample::goal#s1.assert.1' "$tmp/result"
    fi || { echo "Unexpected result for $2" >&2; exit 1; }
}
replace() {
    printf '%s\n' "$1" | sed "$2"
}
defs='namespace MakotoPkg

end MakotoPkg
'
guard='∀ (x0_src : List Int) (cr0 : Int) (t0_0 : Int) (cr1 : Int) (t1_0 : Int),
  (h1 : cr0 = (17 : Int)) →
  (h2 : t0_0 = cr0) →
  (h3 : ((Makoto.Seq.len x0_src) = (0 : Int)) → (cr1 = (((((t0_0 % (7 : Int)) % (5 : Int)) % (8 : Int)) * (4 : Int)) + ((t0_0 / (3 : Int)) % (6 : Int))))) →
  (h4 : t1_0 = cr1) →
  ((Makoto.Seq.len x0_src) = (0 : Int)) → (t1_0 = (17 : Int))'
claim 0 guarded "$guard"
claim 3 wrong-answer "$(replace "$guard" "\$s/17 :/18 :/")"
claim 3 different-guard "$(replace "$guard" '/h3/s/0 : Int/1 : Int/')"
claim 3 missing-alias "$(replace "$guard" '/h2/d')"
claim 3 wrong-input "$(replace "$guard" '/h1/s/17 :/18 :/')"
claim 3 divide-zero "$(replace "$guard" 's@/ (3 :@/ (0 :@')"
claim 3 overflow "$(replace "$guard" 's/4 : Int/18446744073709551615 : Int/')"
claim 3 cycle "$(replace "$guard" '/h1/s/(17 : Int)/t0_0/')"
base='namespace MakotoPkg

def m_demo.sf_sum (x0_data : List Int) (x0_step : Int) : Int :=
  (Makoto.Seq.get x0_data (1 : Int)) + x0_step

end MakotoPkg
'
defs=$base
readback='∀ (x0_src : List Int) (x0_delta : Int) (x0_dst : List Int) (x1_dst : List Int) (x2_dst : List Int) (t0_0 : Int) (t1_0 : Int),
  (h1 : t0_0 = (1 : Int)) →
  (h2 : t0_0 < (Makoto.Seq.len x0_dst)) →
  (h3 : t1_0 = ((Makoto.Seq.get x0_src t0_0) + x0_delta)) →
  (h4 : x1_dst = (Makoto.Seq.update x0_dst t0_0 t1_0)) →
  (h5 : x2_dst = (Makoto.Seq.update x1_dst (3 : Int) (0 : Int))) →
  (Makoto.Seq.get x2_dst (1 : Int)) = (MakotoPkg.m_demo.sf_sum x0_src x0_delta)'
claim 0 observed "$readback"
claim 3 wrong-index "$(replace "$readback" "\$s/1 : Int/2 : Int/")"
claim 3 missing-bound "$(replace "$readback" '/h2/d')"
claim 3 wrong-bound "$(replace "$readback" '/h2/s/x0_dst/x0_src/')"
claim 3 negative-index "$(replace "$readback" '/h1/s/(1 : Int)/(-1 : Int)/')"
claim 3 overwrite "$(replace "$readback" '/h5/s/3 : Int/1 : Int/')"
claim 3 wrong-source "$(replace "$readback" '/h3/s/x0_src/x0_dst/')"
claim 3 missing-update "$(replace "$readback" '/h4/d')"
claim 3 guarded-update "$(replace "$readback" '/h4/s/h4 : /h4 : (x0_delta = (0 : Int)) → /')"
claim 3 self-reference "$(replace "$readback" '/h3/s/x0_delta/t1_0/')"
claim 3 negated "$(replace "$readback" "\$s/ = / ≠ /")"
claim 3 wrong-operation "$(replace "$readback" '/h3/s/ + / * /')"
claim 3 changed-call "$(replace "$readback" "\$s/x0_src/x0_dst/")"
defs=$(replace "$base" '/Seq.get/s/ + / * /')
claim 3 different-equation "$readback"
defs=$(replace "$base" '/Seq.get/s/x0_data/x0_src/')
claim 3 undeclared-argument "$readback"
defs=$(replace "$base" '/^def /s/step : Int/step : Bool/')
claim 3 wrong-type "$readback"
defs=$(replace "$base" 's/x0_step/x0_data/g')
claim 3 duplicate-argument "$readback"
defs=$base$base
claim 3 duplicate-definition "$readback"
defs='namespace MakotoPkg

end MakotoPkg
'
claim 3 missing-definition "$readback"
echo "Library profile passed $case_number proof controls."
