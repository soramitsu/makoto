#!/bin/sh
# Only this host operation requires the staged blst archive. See
# Kotowari 01 for the upstream C build and staging instructions.
set -eu
seed=$1
checked=$2
bls=${MAKOTO_BLST_PREFIX:?supply the blst staging prefix}
ssl=${OPENSSL_PREFIX:?supply the OpenSSL 3 prefix}
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-bls-host.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$work/main" <<'MKT'
fn main() uses io {
    let mut key = [0u8; 32];
    let msg = [17u8, 18, 19, 0, 255];
    let dst = [1u8, 2];
    let aug = [5u8, 6, 7, 8];
    let mut buf = [201u8; 99];
    let zero = os_bls_sign(&key, &msg, 3, &dst, &aug, &mut buf);
    assert zero < 0;
    key[0] = 1;
    let bad_len = os_bls_sign(&key, &msg, 6, &dst, &aug, &mut buf);
    assert bad_len == zero;
    let short_key = [1u8; 31];
    let bad_key = os_bls_sign(&short_key, &msg, 3, &dst, &aug, &mut buf);
    assert bad_key == zero;
    let mut short = [202u8; 95];
    let bad_out = os_bls_sign(&key, &msg, 3, &dst, &aug, &mut short);
    assert bad_out == zero;
    for j in 0..short.len() { assert short[j] == 202; }
    for i in 0..buf.len() { assert buf[i] == 201; }
    let a = os_bls_sign(&key, &msg, 3, &dst, &aug, &mut buf);
    assert a == 96;
    print_bytes(&buf[0..96]);
    let b = os_bls_sign(&key, &msg, 5, &dst, &aug, &mut buf);
    assert b == 96;
    print_bytes(&buf[0..96]);
    assert buf[96] == 201 && buf[97] == 201 && buf[98] == 201;
}
MKT
for tool in "$seed" "$checked"; do
    "$tool" < "$work/main" > "$work/host.c"
    set -- -std=c11 -O1 -Werror=return-type -Werror=incompatible-pointer-types
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "-I$bls/include" "-I$ssl/include" "$work/host.c" \
        "$bls/lib/libblst.a" "$ssl/lib/libcrypto.a" -o "$work/host"
    "$work/host" > "$work/signatures"
    # Two successive 96-byte results from the production mk_os_bls_sign
    # on the public fixture above, with used lengths three and five.
    if command -v sha256sum >/dev/null; then
        sum=$(sha256sum < "$work/signatures")
    else
        sum=$(shasum -a 256 < "$work/signatures")
    fi
    test "${sum%% *}" = 3d29ac4dd7b379bd213d13ff4ae4be2a5dfd637b05174eb1afec74d677759b39
    printf '%s\n' 'fn main() { /* os_bls_sign */ let s = b"os_bls_sign"; }' | "$tool" > "$work/plain.c"
    if grep -q blst.h "$work/plain.c"; then exit 1; fi
    for edit in 's/3, &dst/true, \&dst/' 's/&mut buf/\&buf/' 's/&key, &msg/\&key, 1/' 's/, &aug, &mut buf/, \&mut buf/'; do
        sed "$edit" "$work/main" > "$work/bad"
        rc=0
        "$tool" < "$work/bad" > "$work/bad.c" 2> "$work/error" || rc=$?
        test "$rc" = 1
    done
done
echo 'Matched two production BLS signatures and checked four error paths and four type errors in both modes.'
