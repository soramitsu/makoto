#!/bin/sh
# Test the pinned enrollment package, including the constants-only module
# and the by-value certificate lengths in request_json_android.
set -eu
regular=$1
checked=$2
package=$3
catalog=$4
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-enrollment-package.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "Enrollment package failed ($1)" >&2; exit 1; }
link() {
    set -- -std=c11 -pthread -Werror=return-type "$@"
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$tmp/client.c" -o "$tmp/program"
}
for sub in iroha_core_zk/enrollment kagemusha sha2 itoa p256 iroha_pasta hmac sha1 zeroize; do
    mkdir -p "$tmp/$sub"
    cp -R "$catalog/$sub/Kamotsu.toml" "$catalog/$sub/src" "$tmp/$sub/"
done
cp -R "$catalog/iroha_pasta/tools" "$tmp/iroha_pasta/"
mkdir -p "$tmp/enroll/src"
cat > "$tmp/enroll/Kamotsu.toml" <<'TOML'
[package]
name = "enroll"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"

[dependencies]
iroha_core_zk_enrollment = { path = "../iroha_core_zk/enrollment" }
TOML
cat > "$tmp/enroll/src/main.mkt" <<'MKT'
fn main() {
    let transcript: [u8; 194] = [1; 194];
    let payment_key: [u8; 65] = [4; 65];
    let chain: [u8; 2] = [1, 2];
    let mut lens: [usize; 8] = [1, 1, 0, 0, 0, 0, 0, 0];
    let mut out: [u8; 529] = [99; 529];
    let expired = kwe_originals::request_json_android(transcript, payment_key, 1, 2, 2, &chain, lens, 2, &mut out);
    assert expired.status == kwe_originals::R_DEADLINE && expired.len == 0 && out[0] == 99;
    let short = kwe_originals::request_json_android(transcript, payment_key, 1, 3, 2, &chain, lens, 1, &mut out);
    assert short.status == kwe_originals::R_EVIDENCE_SHAPE && short.len == 0 && out[0] == 99;
    let long = kwe_originals::request_json_android(transcript, payment_key, 1, 3, 2, &chain, lens, 9, &mut out);
    assert long.status == kwe_originals::R_EVIDENCE_SHAPE && long.len == 0 && out[0] == 99;
    lens[1] = 16385;
    let oversized = kwe_originals::request_json_android(transcript, payment_key, 1, 3, 2, &chain, lens, 2, &mut out);
    assert oversized.status == kwe_originals::R_EVIDENCE_SHAPE && oversized.len == 0 && out[0] == 99;
    lens[1] = 1;
    let good = kwe_originals::request_json_android(transcript, payment_key, 1, 3, 2, &chain, lens, 2, &mut out);
    assert good.status == kwe_originals::OK && good.len == 526;
    assert out[0] == 123 && out[525] == 125 && out[526] == 99;
    assert out[323] == 65 && out[324] == 81 && out[325] == 61 && out[326] == 61;
    assert out[327] == 34 && out[328] == 44 && out[329] == 34;
    assert out[330] == 65 && out[331] == 103 && out[332] == 61 && out[333] == 61;
    let original: [u8; 32] = [1; 32];
    let a = kwe_pending::retained_evidence(b"a", b"b", original, 0, b"c");
    let b = kwe_pending::preparation_from_selected(b"a", b"b", 0, original);
    let mut reply: [u8; 2] = [77; 2];
    let c = kwe_pending::configuration_from_selected(b"a", b"b", b"c", b"/no/file", original, b"/no/dir", &mut reply);
    assert a == 41 && b == 41 && c == 41;
    let pending = kwe_transport::pending_host_unix_socket(b"/no/socket", b"x", &mut reply);
    assert pending == 40 && reply[0] == 77 && reply[1] == 77;
}
MKT
"$package" source "$catalog/iroha_core_zk/enrollment" > "$tmp/source"
"$package" lock "$tmp/enroll" > "$tmp/lock"
"$package" locked "$tmp/enroll" "$tmp/lock" > "$tmp/locked"
sed -n '/^#file /,$p' "$tmp/source" > "$tmp/original"
sed -n '/^#file /,$p' "$tmp/locked" > "$tmp/imported"
cmp "$tmp/original" "$tmp/imported" || fail "library sources"
[ "$(grep -c '^#file ' "$tmp/locked")" -eq 35 ] || fail modules
[ "$(grep -c '^#spec ' "$tmp/locked")" -eq 33 ] || fail specifications
[ "$(grep -c '^#proof ' "$tmp/locked")" -eq 2 ] || fail proofs
[ "$(grep -c '^example ' "$tmp/locked")" -eq 643 ] || fail examples
[ "$(grep -c '^#\[test\]' "$tmp/locked")" -eq 14 ] || fail tests
for tool in "$regular" "$checked"; do
    "$tool" < "$tmp/locked" > "$tmp/client.c" || fail "client build $tool"
    if [ "$tool" = "$checked" ]; then
        [ "$(grep -c '^m_bool admitted=1;' "$tmp/client.c")" -eq 643 ] || fail "checked example count"
    fi
    link
    "$tmp/program" || fail "request and refusal checks $tool"
    link -DMAKOTO_TEST
    "$tmp/program" || fail "library tests $tool"
done
echo 'Enrollment passed 35 locked modules, 14 tests, 643 checked examples, Android request generation and refusal checks.'
