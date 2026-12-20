#!/bin/sh
# Machine-code check of the pem private-key path (REVIEW/crypto F3), after the review's
# REVIEW/crypto/asm/check_branches.sh. Usage (from libraries/pem): sh conformance/check_branches.sh
#
# 1. release C from the frozen makotoc (`emit-c --release --library`), into target/asm/
# 2. the functions under test made noinline (their callees still inline into them)
# 3. compiled with the makoto-cgen release flags (-std=c11 -O3 -fwrapv -fno-strict-aliasing
#    -fno-builtin -fno-stack-protector) by the system clang, for arm64 and x86_64
# 4. conditional branches listed per function
#
# Mapping of the anonymous C names (by signature, source order and constants; re-check
# after any change to src/): mk_fn27 b64_value, mk_fn28 b64_char, mk_fn30 body,
# mk_fn31 write_body (sextet and b64_value inlined), mk_fn40 scalar_in_range,
# mk_fn45 zero_prefix, mk_fn46 copy_into, mk_fn25 copy, mk_fn47 ec_output.
# The script stops if a name no longer has the expected signature.
set -eu
PKG=$(cd "$(dirname "$0")/.." && pwd)
OUT="$PKG/target/asm"
mkdir -p "$OUT"
export XDG_CACHE_HOME="$PKG/target/xdg-cache"
FLAGS="-std=c11 -O3 -fwrapv -fno-strict-aliasing -fno-builtin -fno-stack-protector -g0"
cd "$OUT"
/Users/takemiyamakoto/soramitsudev/makoto/target/head-d5d61bd/makotoc emit-c --release --library "$PKG" > pem_release.c 2> emit.log
for sig in "uint64_t mk_fn27(uint8_t v0)" "uint8_t mk_fn28(uint64_t v0)" \
           "mk_s2 mk_fn30(mk_slice_uint8_t \*v0, uint64_t v1, uint64_t v2)" \
           "mk_unit mk_fn31(mk_slice_uint8_t \*v0, uint64_t v1, uint64_t v2, uint64_t v3, mk_slice_uint8_t \*v4, uint64_t v5)" \
           "uint8_t mk_fn40(mk_slice_uint8_t \*v0, uint64_t v1, uint64_t v2)" \
           "mk_e6 mk_fn47(mk_slice_uint8_t \*v0, mk_s3 v1, mk_slice_uint8_t \*v2, mk_slice_uint8_t \*v3)"; do
  grep -q "^static $sig {" pem_release.c || { echo "mapping changed: no '$sig'"; exit 2; }
done
grep -A30 "^static uint64_t mk_fn27(uint8_t v0) {" pem_release.c | grep -q "UINT64_C(65), UINT64_C(90)" || { echo "mk_fn27 is not b64_value"; exit 2; }
grep -A30 "^static uint8_t mk_fn40(" pem_release.c | grep -q "UINT64_C(188), UINT64_C(230)" || { echo "mk_fn40 is not scalar_in_range"; exit 2; }
branches() {  # file symbol
  awk -v fn="_$2:" 'BEGIN{p=0} $1==fn {p=1; n=0; br=0}
       p {n++; if ($1 ~ /^(b\.[a-z]+|cbn?z|tbn?z|j[a-z]+)$/ && $1 != "jmp") {br++; print "    " $0}}
       p && /\.cfi_endproc/ {printf "  %s: %d lines, %d conditional branches\n", fn, n, br; p=0}' "$1"
}
noinline() {  # out fn...
  out=$1; shift
  cp pem_release.c "$out"
  for f in "$@"; do
    sed -i '' -e "s/^static \(.* $f(.*)\) {/__attribute__((noinline,used)) \1 {/" -e "s/^static \(.* $f(.*)\);/\1;/" "$out"
  done
}
noinline pem_a.c mk_fn27 mk_fn28 mk_fn40 mk_fn45 mk_fn46 mk_fn25
noinline pem_b.c mk_fn30 mk_fn31 mk_fn47
for t in arm64-apple-macos14.0 x86_64-apple-macos14.0; do
  cc $FLAGS -target $t -S -o pem_a_$t.s pem_a.c
  cc $FLAGS -target $t -S -o pem_b_$t.s pem_b.c
  echo "== $t, out of line. Expected: b64_value and b64_char none; the others only on lengths, loop counters, index clamps and pointer overlap"
  for f in mk_fn27 mk_fn28 mk_fn40 mk_fn45 mk_fn46 mk_fn25; do branches pem_a_$t.s $f; done
  echo "== $t, callees inlined. Expected: body compares each character only with 10, 61 and 13 and tests one validity bit; write_body and ec_output only positions"
  for f in mk_fn30 mk_fn31 mk_fn47; do branches pem_b_$t.s $f; done
done
