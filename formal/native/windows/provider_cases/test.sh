#!/bin/sh
# Exercise the native generators against independent C and Lean implementations.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
models=$(dirname "$here")
root=$(CDPATH='' cd -- "$here/../../../.." && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    bin=$work/target/debug/provider_cases
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
host=$root/crates/makoto-cgen/src/host_crypto.c
vectors=$root/scripts/windows-crypto/vectors.json
cd "$work"
refuse() {
    rc=0
    "$bin" "$@" >partial 2>error || rc=$?
    test "$rc" = 1
    test ! -s partial
    test -s error
}
# Minimal PE section tables and independently assembled direct call sites.
# .text starts at 192, the caller at 320 and the 32-byte order at 400.
for arch in x86_64 aarch64; do
    xxd -r -p "$here/fixtures/$arch.fixture" >image
    test "$("$bin" release "$arch" image)" = '[4096,8208]'
    "$bin" order >modulus
    tail -c 32 image | cmp - modulus
    for offset in 64 68 96 124 164 192 320 331 431; do
        cp image changed
        dd if=/dev/zero of=changed bs=1 count=4 seek="$offset" conv=notrunc 2>/dev/null
        refuse release "$arch" changed
    done
    dd if=image of=short bs=1 count=431 2>/dev/null
    refuse release "$arch" short
    # Enlarge .text from 140 to 368 bytes and duplicate the routine.
    cp image changed
    for offset in 96 104; do
        printf '\160\001\000\000' | dd of=changed bs=1 seek="$offset" conv=notrunc 2>/dev/null
    done
    dd if=image of=changed bs=1 skip=192 seek=432 count=128 conv=notrunc 2>/dev/null
    refuse release "$arch" changed
    # Move the order one byte within the constants section.
    cp image changed
    dd if=modulus of=changed bs=1 seek=399 conv=notrunc 2>/dev/null
    refuse release "$arch" changed
done
refuse release unknown image

# Change each authenticated adapter. Check the permutation comparison
# independently of the outer provider pin.
"$bin" host "$host" >guard
grep -Fq 'memory < 8 * lanes' guard
sed 's/memory < 8 \* lanes/memory < 4 * lanes/' "$host" >edited
refuse host edited
sed 's/INT_MAX - 16/INT_MAX/' "$host" >edited
refuse guard edited
for _ in 1 2 3 4 5 6 7 8; do
    echo 'G(v0, v4, v8, v12);' >>calls
    echo 'let ⟨v0,v4,v8,v12⟩ := f ⟨v0,v4,v8,v12⟩' >>updates
done
test "$("$bin" schedule calls updates)" = ok
sed '1s/v12/v13/' calls >edited
refuse schedule edited updates
cat calls calls >edited
refuse schedule edited updates
: >empty
refuse schedule empty updates
sed '1s/v4/v7/' updates >edited
refuse schedule calls edited
sed '1s/:= f ⟨v0/:= f ⟨v2/' updates >edited
refuse schedule calls edited
refuse scalar "$models/BlsScalar.lean" empty

"$bin" guard "$host" >limits.c
cc -std=c11 -O2 -Wall -Werror limits.c -o limits
./limits >observed
test "$(wc -l <observed)" -eq 233
for value in 1 -21 bad; do
    sed "1s/.*/$value/" observed >edited
    refuse chacha "$models/ChaCha.lean" "$vectors" edited
done
sed '1d' observed >edited
refuse chacha "$models/ChaCha.lean" "$vectors" edited
cat observed observed >edited
refuse chacha "$models/ChaCha.lean" "$vectors" edited
"$bin" chacha "$models/ChaCha.lean" "$vectors" observed >ChaCha.lean
"$bin" scalar "$models/BlsScalar.lean" "$vectors" >BlsScalar.lean
"$bin" argon "$models/Argon2.lean" >Argon2.lean
test "$(grep -c '^#guard Spec.block ' ChaCha.lean)" = 24
test "$(grep -c '^#guard decide ' ChaCha.lean)" = 233
test "$(grep -c '^#guard Spec.permutation ' Argon2.lean)" = 36
test "$(grep -c '^#guard decide ' Argon2.lean)" = 144
test "$(grep -c '^#guard ' BlsScalar.lean)" = 18

cp "$root/formal/lean/lean-toolchain" .
version=$(sed 's|^leanprover/lean4:v||' lean-toolchain)
case $(lean --version) in "Lean (version $version,"*) ;; *) echo 'wrong Lean version' >&2; exit 1 ;; esac
export LEAN_PATH="$work"
for name in BlsScalar Argon2 ChaCha; do
    lean -s 131072 -j 2 -o "$name.olean" "$name.lean" >log 2>&1 || { cat log >&2; exit 1; }
    cmp "$here/fixtures/$name.expected" log
    leanchecker "$name"
done
echo 'Both scalar images, 18 scalar evaluations, 36 permutations, 144 costs, 24 blocks, 233 lengths and 19 axiom reports passed.'

# Optional local source comparison. Never unpack before authenticating.
if [ -n "${MAKOTO_OPENSSL:-}" ]; then
    pin=$root/crates/makoto-cgen/src/recipe/windows/providers.json
    version=$(jq -er '.openssl.version' "$pin")
    cp "$MAKOTO_OPENSSL" provider.tar.gz
    test "$(shasum -a 256 provider.tar.gz | cut -d' ' -f1)" = "$(jq -er '.openssl.sha256' "$pin")"
    tar -xzOf provider.tar.gz "openssl-$version/crypto/chacha/chacha_enc.c" >chacha.c
    tar -xzOf provider.tar.gz "openssl-$version/providers/implementations/kdfs/argon2.c" >argon.c
    "$bin" rounds chacha.c "$models/ChaCha.lean" "$host"
    "$bin" probe argon.c "$models/Argon2.lean" "$host" "$models/argon2_probe.c" >probe.c
    sed 's/loop 20 m/loop 18 m/' "$models/ChaCha.lean" >edited
    refuse rounds chacha.c edited "$host"
    sed 's/:= f ⟨v0/:= f ⟨v1/' "$models/Argon2.lean" >edited
    refuse probe argon.c edited "$host" "$models/argon2_probe.c"
    # Adapt only the Windows process entry and final exit to this host.
    sed 's/__declspec(dllimport) _Noreturn void ExitProcess(unsigned long status);/_Noreturn void ExitProcess(unsigned long status) { exit(status ? 1 : 0); }/' probe.c >local.c
    echo 'int main(void) { probe(); }' >>local.c
    cc -include stdlib.h -O3 -std=c11 -Wall -Wextra -Werror local.c -o local
    ./local
    echo 'Pinned OpenSSL source checks and C probe passed on the audit host.'
fi
