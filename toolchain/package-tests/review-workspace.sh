# A release of a workspace needs a signature for each of its packages, in the
# directory of its subject.
. "$here/lib-review.sh"
mkdir workspace
cd workspace
printf "[workspace]\nmembers = ['one', 'two']\n" > Kamotsu.workspace.toml
make_key ../key.pem 025
printf "[specification]\nreviewers = ['ed25519:%s']\n" "$key" > trusted.toml
for member in one two; do
    library $member
    once $member/Kamotsu.toml "'rates'" "'$member'"
    review $member --write $member/payload.json
    mkdir -p "approvals/${pin#sha256:}"
    echo "approvals/${pin#sha256:}/$key.sig" > ../$member
    sign ../key.pem $member/payload.json ../$member.sig
done
one=$(cat ../one) two=$(cat ../two)
json build --release --workspace --unreviewed
brief
release() { json build --release --workspace --policy trusted.toml --reviews approvals "$@"; brief; }
note 'Each has the signature of the other'
cp ../two.sig "$one"
cp ../one.sig "$two"
release
note 'Each has its own'
cp ../one.sig "$one"
cp ../two.sig "$two"
release
must test "$(grep -c '"kind":"review-verified"' "$log/$step.out")" = 2
release --locked
