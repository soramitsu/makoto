# A library of language 0.1 whose function has a model. The rule is one of
# makoto-linear/4, so the library alone cannot use it, and a program of 0.2
# that links the library can.
. "$here/lib-model.sh"
mkdir -p legacy/src client/src
printf "[package]\nname='legacy'\nversion='0.1.0'\nedition='2027'\n[toolchain]\nmakoto='0.1.0'\n[library]\nmodules=['window']\n" > legacy/Kamotsu.toml
printf "[package]\nname='client'\nversion='0.1.0'\nedition='2027'\n[toolchain]\nmakoto='0.2.0'\nproof_profile='makoto-linear/4'\n[library]\nmodules=['caller']\n[dependencies]\nlegacy={path='../legacy'}\n" > client/Kamotsu.toml
echo '#[test] fn checks() { let x = window::echo(211); assert x == 211; }' > client/src/caller.mkt
# The digest comes from the client, which reads the model of the library.
echo 'pub fn echo(x: u8) -> u8 { x }' > legacy/src/window.mkt
once legacy/src/window.mkt 'pub fn echo' "#[contract_model(\"sha256:$zero\")]
pub fn echo"
json --package client proof-coverage
pin=$(sed -n 's/.*contract model mismatch.*computed sha256:\([0-9a-f]*\).*/\1/p' "$log/$step.out" | head -1)
brief
must test "${#pin}" = 64
once legacy/src/window.mkt $zero "$pin"
note "the definition is $pin"
coverage legacy
coverage client
must test -z "$(open_rows)"
must grep -q ' makoto-linear/4-contract-models/1 ' rows
once legacy/src/window.mkt '{ x }' '{ 0 }'
coverage client
