# Reviewed releases of programs for Windows, with a quorum that the policy of
# the package asks for and keys that only the policy of the verifier names. No
# reference has run this, so every answer is checked here.
. "$here/lib-review.sh"
case "$(uname -s)" in
    MINGW*|MSYS*|CYGWIN*) ;;
    *) skip 'needs a Windows host with clang-cl, where its programs are linked and run' ;;
esac
make_key a.pem 007
a=$key
make_key b.pem 010
b=$key
printf "[specification]\nreviewers = ['ed25519:%s', 'ed25519:%s']\n" "$a" "$b" > verifier.toml
start=$PWD
# The recipe takes its tools from where they are installed.
without_path ''
# Both reviewers are counted, and what is published says that it was reviewed.
checked() { # KIND
    must test "$status" = 0
    grep '"kind":"review-verified"' "$log/$step.out" > "$log/record"
    flat "$log/record" > "$log/flat"
    must grep -qxF ".digest \"$pin\"" "$log/flat"
    must grep -qxF '.required 2' "$log/flat"
    must test "$(grep -c '^\.reviewers\[' "$log/flat")" = 2
    for one in "$a" "$b"; do must grep -qF "\"ed25519:$one\"" "$log/flat"; done
    grep "\"kind\":\"$1\"" "$log/$step.out" > "$log/record"
    flat "$log/record" > "$start/$1"
    must grep -qxF '.reviewed true' "$start/$1"
    brief
}
# For want of a review, and for no other reason.
refused() {
    must test "$status" = 1
    grep '"kind":"diagnostic"' "$log/$step.out" | grep '"severity":"error"' | must grep -qF '"code":"O0915"'
    brief
}
quorum() { # NAME COUNT
    note "$1"
    case $1 in
        octet|pair|workspace) copy "$root/formal/native/windows/fixtures/$1" "$1" ;;
        *) copy "$root/examples/$1" "$1" ;;
    esac
    if [ "$1" = transfer ]; then once transfer/Kotowari.toml 'review_attestations = 0' 'review_attestations = 2'
    else printf '[specification]\nreview_attestations = 2\n' > "$1/Kotowari.toml"; fi
    cd "$1"
    review . --write ../payload.json
    must test "sha256:$(digest_of review ../payload.json)" = "$pin"
    signed() { json "$@" --policy ../verifier.toml --reviews ../; }
    rm -f ../*.sig
    json build --release --native-proofs --unreviewed
    refused
    sign ../a.pem ../payload.json "../$a.sig"
    signed build --release --native-proofs
    refused
    cp "../$a.sig" "../$b.sig"
    signed build --release --native-proofs
    refused
    unpublished .
    sign ../b.pem ../payload.json "../$b.sig"
    cp "../$b.sig" ../second
    signed build --release --native-proofs
    checked release
    must grep -qxF ".obligations $2" ../release
    cp ../release ../first
    out=$(released .)
    signed verify "$out/$1.ofuda" "$out/$1.exe"
    checked verify
    cp ../verify ../accepted
    must grep -qxF '.outcome "accepted"' ../verify
    for field in ofuda artifact; do must test "$(grep "^\\.$field " ../release)" = "$(grep "^\\.$field " ../verify)"; done
    rm "../$b.sig"
    signed verify "$out/$1.ofuda" "$out/$1.exe"
    refused
    signed build --release --locked
    refused
    json verify "$out/$1.ofuda" "$out/$1.exe" --unreviewed
    refused
    { cat ../payload.json; echo; } > ../longer
    sign ../b.pem ../longer "../$b.sig"
    signed verify "$out/$1.ofuda" "$out/$1.exe"
    refused
    cp ../second "../$b.sig"
    cp Kamotsu.lock ../lock
    mv target first-build
    signed build --release --locked
    checked release
    must cmp ../release ../first
    signed verify "$out/$1.ofuda" "$out/$1.exe"
    checked verify
    must cmp ../verify ../accepted
    must cmp Kamotsu.lock ../lock
    cd "$start"
}
quorum transfer 28
quorum search 53
quorum divrem 42
quorum mask 11
quorum codec 52
quorum fill 54
quorum ledger 77
quorum octet 11
quorum pair 20
quorum workspace 80
