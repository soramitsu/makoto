# The cryptographic operations of a native program: X25519 with RFC 7748
# section 6.1, ChaCha20-Poly1305 with RFC 8439 section 2.8.2 and a BLS
# signature with RFC 9380 section J.10.1, and ML-KEM-768, ML-DSA-65 and
# Argon2id with the program `openssl` as the other party.
. "$here/lib.sh"
. "$here/lib-host.sh"
with_openssl
# The archive of blst. BLST can name the directory that has lib and include.
MAKOTO_BLST_PREFIX=${BLST:-$root/target/host-libs/blst}
export MAKOTO_BLST_PREFIX
if [ ! -f "$MAKOTO_BLST_PREFIX/lib/libblst.a" ] || [ ! -f "$MAKOTO_BLST_PREFIX/include/blst.h" ]; then
    skip "because no static blst is in $MAKOTO_BLST_PREFIX; BLST can name one"
fi
# The program of the fixture is of language 0.1, whose `build` refuses host
# operations. Here its helpers say whether all bytes came, and main ends with
# the number of the first expectation that does not hold.
sed -e 's/uses io/uses fs/' -e 's/^fn main() uses fs {/fn main() -> u8 uses fs {/' -e 's/^    assert /    expect /' \
    -e 's/^\(fn fill(.*)\) uses/\1 -> bool uses/' -e 's/^\(fn emit(.*)\) uses/\1 -> bool uses/' \
    -e 's/^    expect n == data\.len() as i64;/    n >= 0 \&\& n as usize == data.len()/' \
    -e 's/^    \(emit([^;]*)\);/    expect \1;/' "$fixtures/host_crypto.mkt" |
    awk '/^}/ && ++blocks == 3 { print "    0" }
         # A call with a `&mut` argument is a whole right-hand side.
         /^    fill\(/ { sub(/^    /, "    let filled" ++fills " = "); print; print "    expect filled" fills ";"; next }
         { print }' | expectations > crypto.mkt
new_host host fs < crypto.mkt
json --package host build
brief
mkdir vectors
cd vectors
configurations
# The bytes of a text in hexadecimal.
hex() { # DIGITS
    # The bytes are octal escapes.
    # shellcheck disable=SC2059
    printf "$(printf %s "$1" | tr -d ' \n' | sed 's/../&\
/g' | awk 'function digit(c) { return index("0123456789abcdef", c) - 1 } /../ { printf "\\%03o", 16 * digit(substr($0, 1, 1)) + digit(substr($0, 2, 1)) }')"
}
{
    hex '77076d0a7318a57d3c16c17251b26645df4c2f87ebc0992ab177fba51db92c2a'
    hex 'de9edb7d7b7dc1b4d35b61c2ece435373f8343c85b78674dadfc7e146f882b4f'
} > i
{
    hex '8520f0098930a754748b7ddcb43ef75a0dbf3a0d26381af4eba4a98eaa9b4e6a'
    hex '4a5d9d5ba4ce2de1728e3bf480350f25e07e21c947d19e3376f09b3c1e161742'
} > want
openssl rand 64 > seed
openssl genpkey -algorithm ML-KEM-768 -pkeyopt "hexseed:$(od -An -v -tx1 seed | tr -d ' \n')" -out kem.pem
openssl pkey -in kem.pem -pubout -outform DER > kem.der
openssl pkeyutl -encap -inkey kem.der -keyform DER -pubin -out ct -secret ss
cat seed ct >> i
{ tail -c 1184 kem.der; cat ss; } >> want
openssl genpkey -algorithm ML-DSA-65 -out ml.pem
printf abc > msg
openssl pkey -in ml.pem -pubout -outform DER | tail -c 1952 >> i
openssl pkeyutl -sign -rawin -inkey ml.pem -in msg -pkeyopt context-string:c >> i
printf %s "Ladies and Gentlemen of the class of '99: If I could offer you only one tip for the future, sunscreen would be it." > plain
{
    hex '808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9f'
    hex '070000004041424344454647 50515253c0c1c2c3c4c5c6c7'
    cat plain
    printf passwordsomesalt
    printf %s QUUX-V01-CS02-with-BLS12381G2_XMD:SHA-256_SSWU_RO_
} >> i
{
    hex 'd31a8d34648e60db7b86afbc53ef7ec2 a4aded51296e08fea9e2b5a736ee62d6'
    hex '3dbea45e8ca9671282fafb69da92728b 1a71de0a9e060b2905d6a5b67ecd3b36'
    hex '92ddbd7f2d778b8c9803aee328091b58 fab324e4fad675945585808b4831d7bc'
    hex '3ff4def08e4b7a9de576d26586cec64b 6116 1ae10b594f09e26a7e902ecbd0600691'
    cat plain
    # A tag that does not fit clears the text.
    head -c 114 /dev/zero
    openssl kdf -binary -keylen 32 -kdfopt pass:password -kdfopt salt:somesalt -kdfopt memcost:32 -kdfopt iter:2 -kdfopt lanes:1 ARGON2ID
    # H("abc") in G2, which is the signature under the secret scalar 1.
    hex '939cddbccdc5e91b9623efd38c49f81a6f83f175e80b06fc374de9eb4b41dfe4ca3a230ed250fbe3a2acf73a41177fd8'
    hex '02c2d18e033b960562aae3cab37a27ce00d80ccd5ba4b7fe0e7a210245129dbec7780ccc7954725f4168aff2787776e6'
} >> want
note "$(wc -c < i | tr -d ' ') bytes go in, $(wc -c < want | tr -d ' ') bytes are expected"
program ../host/target/debug/host
must cmp o want
note 'All bytes are the expected ones'
rm o
note 'Under a configuration without algorithms'
status=0
hostile null.cnf ../host/target/debug/host > "$log/client" 2>&1 || status=$?
must test ! -s "$log/client"
note "the program ended with $status"
must cmp o want
note 'All bytes are the expected ones'
