# A verifier policy that asks for two reviewers. The release and the
# verification each count the signatures themselves, over the bytes that they
# make from the sources.
. "$here/lib-review.sh"
library rates
cd rates
mkdir approvals
make_key ../a.pem 007
a=$key
make_key ../b.pem 010
b=$key
printf "[specification]\nreview_attestations = 2\nreviewers = ['ed25519:%s','ed25519:%s']\n" "$a" "$b" > verifier.toml
review . --write payload.json
must test "sha256:$(digest_of review payload.json)" = "$pin"
show payload.json
note 'A second time it does not overwrite the file'
json review --write payload.json
brief
release() { json build --release --policy verifier.toml --reviews approvals "$@"; brief; }
note 'No review'
json build --release
brief
json build --release --unreviewed
brief
note 'One of two'
sign ../a.pem payload.json approvals/$a.sig
release
note 'One signature twice'
cp approvals/$a.sig approvals/$b.sig
release
must test ! -e Kamotsu.lock
unpublished .
note 'Both'
sign ../b.pem payload.json approvals/$b.sig
release
first=$(released .)
verify() { json verify "$first/rates.ofuda" "$first/rates" "$@"; brief; }
verify --policy verifier.toml --reviews approvals
note 'The policy without the reviews, the policy of the package, and no review'
verify --policy verifier.toml
verify
verify --unreviewed
note 'The same release again from the lock'
cp "$first/rates.ofuda" ../before
release --locked
must cmp ../before "$(released .)/rates.ofuda"
verify --policy verifier.toml --reviews approvals
note 'A signature of 65 bytes'
dd if=/dev/zero of=approvals/$a.sig bs=65 count=1 2> /dev/null
verify --policy verifier.toml --reviews approvals
sign ../a.pem payload.json approvals/$a.sig
note 'Other code under the same signatures'
once src/api.mkt '{ 7 }' '{ 3 + 4 }'
release
note 'Another contract'
once src/api.spec.mkt 'ensures result == 7' 'ensures result <= 7'
release
review .
must test "$pin" != "sha256:$(digest_of review payload.json)"
