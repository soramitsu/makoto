# A review covers the policy, there has to be a contract to review, and a
# release that no longer asks for the review breaks compatibility.
. "$here/lib-review.sh"
library approved
library proposed
review proposed
once proposed/Kotowari.toml '= 1' '= 0'
json --package proposed review --expect-review "$pin"
brief
cd proposed
json compat --from ../approved --to .
brief
cd ..
rm proposed/src/api.spec.mkt
json --package proposed review
brief
run --package proposed check --reviews bogus

note 'A contract file with a comment only, and a generic function without contract'
library comment
once comment/Kamotsu.toml 0.1.0 0.2.0
cp comment/src/api.spec.mkt sealed
echo '// no contract' > comment/src/api.spec.mkt
echo 'fn value() -> u8 { 7 }' > comment/src/api.mkt
json --package comment review
brief
cp sealed comment/src/api.spec.mkt
echo 'pub fn value() -> u8 { 7 }' > comment/src/api.mkt
review comment
echo 'pub fn spare<T>(x: T) -> T { x }' >> comment/src/api.mkt
json --package comment review
brief
json --package comment check --expect-review "$pin"
brief
