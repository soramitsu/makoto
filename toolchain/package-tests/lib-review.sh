# Reviews of specifications. The keys are made here from fixed bytes, so that
# a transcript can be compared. They belong to nobody, and no policy outside
# the test directory names them.
. "$here/lib.sh"
openssl=
for candidate in "${OPENSSL:-openssl}" /opt/homebrew/bin/openssl /usr/local/bin/openssl; do
    if "$candidate" genpkey -algorithm ED25519 -out "$log/probe" > /dev/null 2>&1; then openssl=$candidate; break; fi
done
[ -n "$openssl" ] || skip 'because no openssl here makes Ed25519 keys; OPENSSL can name one'
# A private key whose 32 bytes are all BYTE, in octal. `key` is its public key.
make_key() { # FILE BYTE
    {
        printf '\060\056\002\001\000\060\005\006\003\053\145\160\004\042\004\040'
        for _ in 1 2 3 4 5 6 7 8; do printf "\\$2\\$2\\$2\\$2"; done
    } | "$openssl" pkey -inform DER -out "$1"
    key=$("$openssl" pkey -in "$1" -pubout -outform DER | tail -c 32 | od -An -v -tx1 | tr -d ' \n')
}
sign() { # KEY FILE SIGNATURE
    "$openssl" pkeyutl -sign -rawin -inkey "$1" -in "$2" -out "$3"
    must test "$(wc -c < "$3")" -eq 64
}
# Review a package. `pin` is the digest of what a reviewer would sign. It
# depends on the sources and policies only, so it is compared as it is.
review() { # PACKAGE ARGUMENT ...
    review_of=$1
    shift
    json --package "$review_of" review "$@"
    must test "$status" = 0
    grep '"kind":"review"' "$log/$step.out" > "$log/review"
    pin=$(flat "$log/review" | sed -n 's/^\.digest "\(sha256:.*\)"$/\1/p')
    must test "${#pin}" = 71
    brief
    note "the subject is ${pin#sha256:}"
}
# A library with one function, whose policy asks for one review.
library() { # DIRECTORY
    mkdir -p "$1/src"
    cat > "$1/Kamotsu.toml" << 'END'
[package]
name='rates'
version='1.0.0'
edition='2027'
[toolchain]
makoto='0.1.0'
[library]
modules=['api']
END
    echo 'pub fn value() -> u8 { 7 }' > "$1/src/api.mkt"
    printf 'pub fn value() -> u8 ensures result == 7;\nexample value() == 7;\nexample value() != 8;\n' > "$1/src/api.spec.mkt"
    printf '[specification]\nreview_attestations = 1\n' > "$1/Kotowari.toml"
}
