#!/bin/sh
# This compatibility fixture is distinct from the export closure. The
# original 88 modules lack three definitions supplied by repository ports.
# Apply only the additions for those complete modules into an empty sibling
# package. The original iroha_json tree stays unchanged in both runs.
set -eu
regular=$1
package=$2
catalog=$3
patches=$(CDPATH='' cd "$4" && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-iroha-literals.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "Iroha JSON compatibility failed ($1)" >&2; exit 1; }
for name in iroha_json serde_json norito sha2 simdutf8 iroha_data_model sm2 sm3 blake3 bech32 \
    iroha_version iroha_primitives num_bigint blake2 hex iroha_crypto ed25519_dalek \
    curve25519_dalek ed25519 subtle ctr ghash polyval sm4 k256 blst iroha_model_base \
    sha3 keccak iroha_sumeragi arrayvec; do
    cp -R "$catalog/$name" "$tmp/"
done
printf 'makoto-seed/1 sha256:%s\n' cf84c445ede05c6708cd7ba4c61e418b5123123e7857197536dd1560b1521464 > "$tmp/original.pin"
"$package" locked "$tmp/iroha_json" "$tmp/original.pin" > "$tmp/original"
[ "$(grep -c '^#file ' "$tmp/original")" -eq 88 ] || fail original
status=0
"$regular" < "$tmp/original" > "$tmp/original.c" 2> "$tmp/err" || status=$?
[ "$status" -eq 1 ] || fail "expected missing ledger_literal"
grep -q '^#error Makoto translation failed' "$tmp/original.c" || fail "original translation"
root=$tmp/iroha_literals
mkdir "$root"
cat > "$root/Kamotsu.toml" <<'MANIFEST'
[package]
name = "iroha_literals"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"
[library]
modules = ["account_address", "ledger_literal", "public_key_text"]
[capabilities]
alloc = true
[dependencies]
iroha_json = { path = "../iroha_json" }
MANIFEST
(
    cd "$root"
    git apply --include=src/account_address.mkt --include=src/account_address.spec.mkt \
        --include=src/ledger_literal.mkt --include=src/ledger_literal.spec.mkt \
        "$patches/iroha_data_model-c8fe78a3-port.patch"
    git apply --include=src/public_key_text.mkt --include=src/public_key_text.spec.mkt \
        "$patches/iroha_crypto-eef050f5-port.patch"
)
"$package" verify-tree "$root" 93649bf5af172fc84e8315795224ad4831dee20e2a80dada15a1a8690208d2e9 > /dev/null
printf 'makoto-seed/1 sha256:%s\n' 7c577e9bf01952dd11e193d4efb497ad3b62b2dca51c3b150ba19b6ca239e426 > "$tmp/combined.pin"
"$package" locked "$root" "$tmp/combined.pin" > "$tmp/combined"
[ "$(grep -c '^#file ' "$tmp/combined")" -eq 91 ] || fail sources
[ "$(grep -c '^#spec ' "$tmp/combined")" -eq 91 ] || fail companions
[ "$(grep -c '^#proof ' "$tmp/combined")" -eq 1 ] || fail proofs
[ "$(grep -c '^#\[test\]' "$tmp/combined")" -eq 188 ] || fail tests
"$regular" < "$tmp/combined" > "$tmp/program.c" || fail compilation
[ "$(grep -c '^f_[0-9]*_[[:alnum:]_]*();' "$tmp/program.c")" -eq 188 ] || fail emitted
"${CC:-cc}" -std=c11 -pthread -DMAKOTO_TEST -Werror=return-type "$tmp/program.c" -o "$tmp/program"
"$tmp/program" > "$tmp/out" || fail execution
[ ! -s "$tmp/out" ] || fail output
echo 'Iroha JSON original refusal confirmed. Compatibility build passed 188 tests across 91 modules.'

