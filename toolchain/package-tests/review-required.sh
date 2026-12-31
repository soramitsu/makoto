# Without a review there is no ordinary release and no ordinary verification,
# also when the policy asks for none. `--unreviewed` is for this host only,
# says so in its records, and cannot be combined with a review.
. "$here/lib-review.sh"
# The order of the accepted goals is part of the text.
export KAMOTSU_JOBS=1
library rates
cd rates
once Kotowari.toml '= 1' '= 0'
review .
json build --release
brief
json build --release --expect-review "$pin"
brief
must test ! -e Kamotsu.lock
unpublished .
json build --release --unreviewed
brief
first=$(released .)
json verify "$first/rates.ofuda" "$first/rates"
brief
json verify "$first/rates.ofuda" "$first/rates" --unreviewed
brief
note 'One trusted reviewer'
make_key ../key.pem 014
printf "[specification]\nreviewers = ['ed25519:%s']\n" "$key" > trusted.toml
review . --write payload.json
sign ../key.pem payload.json "$key.sig"
json build --release --policy trusted.toml --reviews .
brief
json verify "$first/rates.ofuda" "$first/rates" --policy trusted.toml --reviews .
brief
run build --release --policy trusted.toml --reviews . --unreviewed
run check --unreviewed
note 'Another value, which is proved and was not reviewed'
once src/api.mkt '{ 7 }' '{ 6 }'
once src/api.spec.mkt 'result == 7' 'result == 6'
once src/api.spec.mkt 'value() == 7' 'value() == 6'
json check
brief
json build --release --policy trusted.toml --reviews .
brief
json build --release
brief
