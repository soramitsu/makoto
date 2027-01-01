# Seven operations of the host with keys and messages. Each has the goal of
# its input, its status, the bytes behind its output, and a refusal of a
# short buffer. The same with a false claim about each is refused for exactly
# those claims.
. "$here/lib-proof.sh"
copy "$fixtures/h4_contracts" h4
native_release h4 h4_contracts
flat "$certificate" > parts
grep -E '^\.(intrinsics\[[0-9]+\]\.name|capabilities\.used|assumptions)' parts | record 'the operations'
must test "$(grep -c '^\.obligations\[[0-9]*\]\.id ' parts)" = 94
must test "$(find "${certificate%.ofuda}.evidence/" -type f | wc -l)" -eq 94
operations='argon2id:32 bls_sign:96 chacha_open:5 chacha_seal:21 mlkem768_decap:32 mlkem768_public:1184 x25519_shared:32'
for one in $operations; do
    must test -n "$(index_of "$certificate" "__makoto_intrinsics::${one%:*}_input#d.refinement.1")"
done
note 'each has the goal of its input'
id=$(sed -n 's/^\.obligations\[[0-9]*\]\.id "\(windows::repeated_sign#.*\)"$/\1/p' parts | head -1)
evidence_has "$id" '.profile "makoto-linear/4-crypto-equality/1"' '.prepared true'
with_evidence 'evidence that does not say that the goal is prepared' "$id" 'drop .prepared'
without_weights 'windows::bls_sign#s3.assert.1'

note 'Another status, the last byte of the output unchanged, and success with a short buffer'
copy "$fixtures/h4_contracts" false
file=false/src/windows.mkt
every $file 'assert refused < 0;' 'assert refused >= 0;'
for one in $operations; do
    size=${one#*:}
    # Several operations have the same size.
    if grep -qF "status == $size;" $file; then
        every $file "status == $size;" 'status == 0;'
        every $file "assert out[$size]" "assert out[$((size - 1))]"
    fi
    for at in 3 4 8; do echo "windows::${one%:*}#s$at.assert.1"; done
done | LC_ALL=C sort > expected
json --package false build --release --unreviewed --native-proofs
brief
unpublished false
sed -n 's/^error K0201[^`]*`\([^`]*\)`.*/\1/p' "$log/$step.out" | LC_ALL=C sort | must cmp - expected
note 'exactly these 21 are open'
