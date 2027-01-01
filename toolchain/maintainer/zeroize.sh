#!/bin/sh
# Offline compatibility experiment. Use a fresh output directory and
# immutable exports. Never replace the legacy package or a production lock.
set -eu
export LC_ALL=C
if [ "$#" -lt 2 ] || [ "$#" -gt 3 ] || { [ "$#" = 3 ] && [ "$3" != --consumers ]; }; then
    echo "usage: $0 EXPORTED_LIBRARIES NEW_DIRECTORY [--consumers]" >&2
    exit 2
fi
pkg=${BIN:-target/toolchain}/makoto-package
root=$(CDPATH='' cd "$1" && pwd -P)
parent=$(CDPATH='' cd "$(dirname "$2")" && pwd -P)
out=$parent/$(basename "$2")
case "$out/" in
    "$root/"*) echo 'Choose an output directory outside the exports.' >&2; exit 2 ;;
esac

# makoto-zeroize a8cae4a44c625d1e9425f2f00ea26f516b1e0630.
# Check both the full Git export and the original compiler inputs before
# copying any files. A local edit to the manifest, spec or body is fatal.
old_tree=4eaf2d92b2dc28a7f7164f8ebdc0739ebbc6f036b4771f3ecb8e058515ba3e47
old_lock=f48daf1f05363c7c417205bad2659d2dcff6336880f5b9784b3efa00d1f72ec3
new_lock=104b15c422c5b3ac0a94a43e00192752ccdab31e306c2aace0f8d5de34503ab2
check_tree() {
    [ ! -L "$root/$1" ] && [ -d "$root/$1" ] || exit 1
    "$pkg" verify-tree "$root/$1" "$2" > /dev/null
}
check_tree zeroize "$old_tree"
[ "$("$pkg" lock "$root/zeroize")" = "makoto-seed/1 sha256:$old_lock" ]

# Optional snapshot of the five 0.2 clients and their transitive inputs.
# Keep the local pins separate from the production export catalog.
clients() {
    cat <<'PINS'
aes 7aebe196a3fba67f17c59c1d17b1953dee2613284ca331821ad9a27bb4b1b0f4
aes_gcm f44b3afffbb50ac7f766fac0cb82793e9ce234b9fd6175d675e7405ce59120a8
base64 2e4302a09f716be20c90610119b223253ea48a97de86ba598852203c4ace02b8
ctr 1a7427322abf3307d3e42ad12e714b4e568d074f2c9af470bf08c742f1b726de
curve25519_dalek 881d23dfd532838bd25f2ad7e7aa4de682f27887450da483201309f580eaa1a2
ed25519 25fd88f832c110b9a8c564738095a0b5ed24d7010f5afc15bed5b720d74dcf94
ed25519_dalek 4830820911a54768f29d3ba152329b17630743a3d1d5f40dc61cafd3b73d991f
ghash 8350567bd068ed86fcf90b984e9179d592257308a4f689ac39178b0c91448a16
hmac dbb9b81e4387147911ec0c85428affa35262367629fd5715f6637d5a9cdddd2a
iroha_pasta 5f2e8f57a10cc3c82beef138af0937ca8f4228390b16384c32eed1e8f2f3cef6
jsonwebtoken 5c9c580e4ec96bf3998bb44ca257bb0170274f176b854ec1cbb3c5ee51768b07
kagemusha 92d876399571e097cfea9d11f16eb2e2738d5624c57d440a8732a5a906c8320d
p256 60ea7bfb3e7a2ebf3a4bf01e1ef063962e4c55b9add6a5b1d3abfd68b4a5de39
pem b4e56d67318981c76a2d729d451ea34cc899fea12e974dec87501fcc853fa64a
polyval 5683d2184e544f323461c7be1f9ec6c36842f503ded46c94ada928fa011a2f66
rsa f5e81738f7aa34e1ca5135cd6393023da14095f986c4bec1b626941c844f1a39
serde_json e016327910eb4f0dfd6ece0032b58f6a18dc447302da6b456082e127634a6c66
sha2 b4153ac4bc63ea96350cb928f7e7995b7d7ea1d9438fb9adbf838050c026564a
subtle f346a0f5fe1d2df884a7b6302a85d13bc0061273a81e75ef5c7bca3d86dade3e
PINS
}
if [ "$#" = 3 ]; then
    clients | while read -r name tree; do check_tree "$name" "$tree"; done
fi

mkdir "$out"
mkdir "$out/zeroize" "$out/zeroize02" "$out/zeroize02/src" "$out/demo" "$out/demo/src"
cp "$root/zeroize/Kamotsu.toml" "$out/zeroize/"
cp -R "$root/zeroize/src" "$out/zeroize/"
[ "$("$pkg" lock "$out/zeroize")" = "makoto-seed/1 sha256:$old_lock" ]
cp "$out/zeroize/src/zeroize.mkt" "$out/zeroize02/src/"
cat > "$out/zeroize02/Kamotsu.toml" <<'TOML'
[package]
name = "zeroize"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"

[library]
modules = ["zeroize"]

TOML
cat > "$out/zeroize02/src/zeroize.spec.mkt" <<'MKT'
/// Clear every byte in the supplied exclusive slice, including embedded
/// zeroes. The Makoto 0.2 wipe primitive is pure apart from the buffer.
pub fn bytes(data: &mut [u8]) -> i64
    ensures result == 0
    ensures forall |k in 0..data.len()| data[k] == 0;

example bytes([97, 0, 255] => [0, 0, 0]) admits 0;
example bytes([97, 0, 255] => [97, 0, 255]) forbids 0;
example bytes([] => []) admits 0;
MKT
[ "$("$pkg" lock "$out/zeroize02")" = "makoto-seed/1 sha256:$new_lock" ]
cmp "$root/zeroize/src/zeroize.mkt" "$out/zeroize02/src/zeroize.mkt"
cat > "$out/demo/Kamotsu.toml" <<'TOML'
[package]
name = "demo"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.2.0"
[dependencies]
zeroize = { path = "../zeroize" }
TOML
cat > "$out/demo/src/main.mkt" <<'MKT'
fn main() {
    let mut data: [u8; 3] = [99; 3];
    let status: i64 = zeroize::bytes(&mut data);
    assert status == 0;
    assert data[0] == 0 && data[1] == 0 && data[2] == 0;
}
MKT
status=0
"$pkg" lock "$out/demo" > "$out/denied.lock" 2> "$out/denied.log" || status=$?
if [ "$status" != 1 ] || [ -s "$out/denied.lock" ]; then
    echo 'Expected a refusal for a legacy dependency without io.' >&2
    exit 1
fi
redirect_fixture() {
    sed 's|^zeroize = { path = "\.\./zeroize" }$|zeroize = { path = "../zeroize02" }|' "$out/$1/Kamotsu.toml" > "$out/updated"
    mv "$out/updated" "$out/$1/Kamotsu.toml"
}
redirect_fixture demo
"$pkg" freeze "$out/demo" "$out/demo.lock"
"$pkg" build-locked "$out/demo" "$out/demo.lock" > "$out/demo.c"
"${CC:-cc}" -std=c11 -Werror=return-type "$out/demo.c" -o "$out/test-wipe"
"$out/test-wipe"
echo 'The unchanged wipe ran under 0.2. The legacy edge without io was refused.'

if [ "$#" = 3 ]; then
    clients | while read -r name tree; do
        mkdir "$out/$name"
        cp "$root/$name/Kamotsu.toml" "$out/$name/"
        cp -R "$root/$name/src" "$out/$name/"
    done
    mkdir "$out/iroha_pasta/tools"
    cp "$root/iroha_pasta/tools/vesta.wasm" "$out/iroha_pasta/tools/"
    for client in aes_gcm jsonwebtoken p256 pem; do redirect_fixture "$client"; done
    while read -r client lock; do
        "$pkg" freeze "$out/$client" "$out/$client.lock"
        [ "$(cat "$out/$client.lock")" = "makoto-seed/1 sha256:$lock" ]
        "$pkg" locked "$out/$client" "$out/$client.lock" > /dev/null
    done <<'LOCKS'
aes_gcm 63f251a525d0e66ad0a8e45d9c3bedb08309382dcd82368c9585ddb0d096e19b
jsonwebtoken 4d61713a7200baaa4e7f3ac42e437d374d6688424fbf07ab8ff70aabd5bc54b3
kagemusha a4a249ac82b71fcf69dbb8d0e7a8df9875613989a71b8e6e501b809719f1129e
p256 bb5f7996f1ae714727170dfdacdce6cfc4c4f19677149ad7bcb85fb14d005682
pem 882b10c2dfb6e50ed833b2ab20eeff5c6fac7c8749d4bbbd39c0f74ae745cb21
LOCKS
    echo 'Five copied 0.2 client closures matched their separate source locks.'
fi
