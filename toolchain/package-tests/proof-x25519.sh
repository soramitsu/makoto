# Two calls of an operation of the host with equal inputs, of which one is a
# copy, give equal outputs. The evidence is of the kind that knows this, and
# the goal of the input is at the first call.
. "$here/lib-proof.sh"
name=s2_32a_x25519_deterministic
copy "$fixtures/services/$name" x25519
cat > x25519/src/repeated.mkt << 'END'
pub fn derive_twice(sk: [u8; 32]) -> i64 {
    let mut a: [u8; 32] = [0u8; 32];
    let mut b: [u8; 32] = [20u8; 32];
    let alias = sk;
    let r1: i64 = os_x25519_public(&sk, &mut a);
    let r2: i64 = os_x25519_public(&alias, &mut b);
    if r1 >= 0 && r2 >= 0 {
        assert a == b;
    }
    r1
}
END
cat > x25519/src/repeated.spec.mkt << 'END'
pub fn derive_twice(sk: [u8; 32]) -> i64
    ensures (-4095 <= result && result <= -1) || result == 32;

example derive_twice([1u8; 32]) == 32;
example derive_twice([1u8; 32]) != 31;
END
as_library x25519 repeated
native_release x25519 $name
flat "$certificate" > parts
at=$(index_of "$certificate" '__makoto_intrinsics::x25519_public_input#d.refinement.1')
span=$(sed -n "s/^\\.obligations\\[$at\\]\\.span \"\\(.*\\)\"\$/\\1/p" parts)
case $span in src/repeated.mkt:5:*) note "the goal of the input is at $span" ;; *) echo "$0: the goal of the input is at $span" >&2; exit 1 ;; esac
id=$(sed -n 's/^\.obligations\[[0-9]*\]\.id "\(.*\.assert\..*\)"$/\1/p' parts | head -1)
evidence_has "$id" '.profile "makoto-linear/4-host-equality/1"' '.prepared true'
with_evidence 'evidence that does not say that the goal is prepared' "$id" 'drop .prepared'
