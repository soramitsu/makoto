#!/bin/sh
# Machine-code check of secret-dependent branches in the release C of p256, hmac and pem.
#
# 1. makotoc emit-c --release --library <lib> (the C the release build compiles)
# 2. make the function under test externally visible and noinline (its callees still
#    inline into it), compile with the release recipe's optimisation flags
#    (crates/makoto-cgen/src/recipe.rs CC_ARGS: -std=c11 -O3 -fwrapv
#    -fno-strict-aliasing -fno-builtin -fno-stack-protector) for arm64 and x86_64
# 3. list conditional branches in the function body
#
# Function names in the emitted C are anonymous (mk_fnN); the mapping below was made by
# signature and body (see REPORT.md). Re-check it if the library source changes.
#   p256: mk_fn110 = select (Point), mk_fn113 = lookup, mk_fn114 = mul_ct,
#         mk_fn108 = pt_add, mk_fn109 = pt_double, mk_fn92 = fe_mul, mk_fn96 = fe_sqr
#   hmac: makoto_4hmac_4hmac_tags_equal (exported)
#   pem:  scalar_in_range and b64_value, found by the P256_ORDER constant and the
#         65..90 / 97..122 ranges (printed by this script)
set -eu
HERE=$(cd "$(dirname "$0")" && pwd)
LIBS=$(cd "$HERE/../../.." && pwd)
K_DIR=/Users/takemiyamakoto/soramitsudev/makoto/target/head-d5d61bd
export XDG_CACHE_HOME="$HERE/../.xdg-cache"
FLAGS="-std=c11 -O3 -fwrapv -fno-strict-aliasing -fno-builtin -fno-stack-protector -g0"
cd "$HERE"

emit() { [ -s "$1_release.c" ] || "$K_DIR/makotoc" emit-c --release --library "$LIBS/$1" > "$1_release.c"; }

branches() {  # file symbol
  awk -v fn="_$2:" 'BEGIN{p=0} $1==fn {p=1; n=0; br=0}
       p {n++; if ($1 ~ /^(b\.[a-z]+|cbn?z|tbn?z|j[a-z]+)$/ && $1 != "jmp") {br++; print "    " $0}}
       p && /\.cfi_endproc/ {printf "  %s: %d lines, %d conditional branches\n", fn, n, br; p=0}' "$1"
}

emit p256
# variant A: lookup and select out of line; variant B: mul_ct out of line with lookup
# and select inlined into it (the shape the release build has)
sed -e 's/^static \(mk_s7 mk_fn11[03](.*)\) {/__attribute__((noinline,used)) \1 {/' \
    -e 's/^static \(mk_s7 mk_fn11[03](.*)\);/\1;/' p256_release.c > p256_probe_a.c
sed -e 's/^static \(mk_s7 mk_fn114(.*)\) {/__attribute__((noinline,used)) \1 {/' \
    -e 's/^static \(mk_s7 mk_fn114(.*)\);/\1;/' p256_release.c > p256_probe_b.c
for t in arm64-apple-macos14.0 x86_64-apple-macos14.0; do
  cc $FLAGS -target $t -S -o p256_a_$t.s p256_probe_a.c
  cc $FLAGS -target $t -S -o p256_b_$t.s p256_probe_b.c
  echo "== p256 $t (only the 64-round loop branch expected in mk_fn114)"
  for f in mk_fn110 mk_fn113; do branches p256_a_$t.s $f; done
  for f in mk_fn114 mk_fn108 mk_fn109 mk_fn92 mk_fn96; do branches p256_b_$t.s $f; done
done

emit hmac
for t in arm64-apple-macos14.0 x86_64-apple-macos14.0; do
  cc $FLAGS -target $t -S -o hmac_$t.s hmac_release.c
  echo "== hmac $t (branches on lengths only expected)"
  branches hmac_$t.s makoto_4hmac_4hmac_tags_equal
done

emit pem
# pem: mk_fn25 = b64_value (compares with 65/90, 97/122, 48/57, 43, 47),
#      mk_fn38 = scalar_in_range (P256_ORDER constant ff ff ff ff 00 00 00 00 ...)
echo "== pem candidates (check the mapping):"
grep -n "^static uint8_t mk_fn[0-9]*(mk_slice_uint8_t \*v0, uint64_t v1) {\|^static uint64_t mk_fn[0-9]*(uint8_t v0) {" pem_release.c || true
sed -e 's/^static \(uint8_t mk_fn38(mk_slice_uint8_t \*v0, uint64_t v1)\) {/__attribute__((noinline,used)) \1 {/' \
    -e 's/^static \(uint8_t mk_fn38(mk_slice_uint8_t \*v0, uint64_t v1)\);/\1;/' \
    -e 's/^static \(uint64_t mk_fn25(uint8_t v0)\) {/__attribute__((noinline,used)) \1 {/' \
    -e 's/^static \(uint64_t mk_fn25(uint8_t v0)\);/\1;/' pem_release.c > pem_probe.c
for t in arm64-apple-macos14.0 x86_64-apple-macos14.0; do
  cc $FLAGS -target $t -S -o pem_$t.s pem_probe.c
  echo "== pem $t (any branch here other than the loop counter and the index check is on secret data)"
  branches pem_$t.s mk_fn25
  branches pem_$t.s mk_fn38
done
