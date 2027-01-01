# What the verifier refuses for a release of examples/transfer as a library,
# with Lean hidden: a stricter policy, changed bytes, another target or
# recipe, profiles of the past, and evidence that proves nothing.
. "$here/lib-proof.sh"
copy "$root/examples/transfer" transfer
as_library transfer bank
native_release transfer transfer
flat "$certificate" > parts
if grep '^\.environment' parts | grep -q E-INPUT; then echo "$0: the environment has E-INPUT" >&2; exit 1; fi
json --package transfer verify --unreviewed "$certificate" "$artifact"
grep '"component":"Kotowari"' "$log/$step.out" | record 'what the verifier says about the goals'
brief
printf '[specification]\npositive_examples = 3\n' > stricter.toml
verify_release --policy stricter.toml
presented() { # CERTIFICATE ARTIFACT
    json --package transfer verify --unreviewed "$1" "$2"
    brief
}
{ cat "$artifact"; printf '\000'; } > changed-artifact
note 'One byte more'
presented "$certificate" changed-artifact
must test "$(sed -n 's/^\.core "sha256:\(.*\)"$/\1/p' parts)" = "$(digest_of core "$artifact")"
note 'The certificate names the changed bytes, and the sources do not give them'
cp "$certificate" forged.ofuda
graft forged.ofuda "set .core \"sha256:$(digest_of core changed-artifact)\"
set .artifact.digest \"sha256:$(digest_of artifact changed-artifact)\"
set .artifact.size $(($(wc -c < changed-artifact)))"
presented forged.ofuda changed-artifact

first=$(sed -n 's/^\.obligations\[0\]\.id "\(.*\)"$/\1/p' parts)
for profile in makoto-linear/1 makoto-linear/2; do
    note "a certificate of $profile"
    cp "$certificate" legacy.ofuda
    graft legacy.ofuda "set .toolchain.saniwa_profile \"$profile\""
    presented legacy.ofuda "$artifact"
    evidence_has "$first" '.profile "makoto-linear/3"'
    with_evidence "evidence of $profile" "$first" "set .profile \"$profile\""
done
without_weights "$first"
