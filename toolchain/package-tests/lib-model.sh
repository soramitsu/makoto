# `contract_model` pins the whole definition of a function by a digest, and a
# caller can use the definition as its contract. The tool prints the digest
# only when it refuses another one, so a pin is made from the refusal of zero.
. "$here/lib-proof.sh"
zero=0000000000000000000000000000000000000000000000000000000000000000
# Put the attribute before `fn NAME` (or what it begins with), and set `pin`.
pin_model() { # PACKAGE TEXT
    once "$1/src/window.mkt" "$2" "#[contract_model(\"sha256:$zero\")]
$2"
    "$tool" --message-format json --package "$1" proof-coverage > "$log/pin" 2> /dev/null || :
    pin=$(sed -n 's/.*contract model mismatch.*computed sha256:\([0-9a-f]*\).*/\1/p' "$log/pin" | head -1)
    must test "${#pin}" = 64
    once "$1/src/window.mkt" "sha256:$zero" "sha256:$pin"
    note "the definition is $pin"
}
