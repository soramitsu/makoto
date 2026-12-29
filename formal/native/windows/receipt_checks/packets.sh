#!/bin/sh
# Independent offline fixture. The review subjects here are test data,
# never inputs to a production approval.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd -- "$here/../../../.." && pwd -P)
bin=$1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
cd "$work"
mkdir -p fixtures
records() {
    # The main receipt test independently checks the source framing.
    # Use the same specifications as the Windows gate.
    for file do
        path=$(basename "$file")
        if [ "$path" = files.spec.mkt ]; then path=main.spec.mkt; fi
        printf 'src/%s\n' "$path"
    done | jq -Rn '{paths:([inputs]|to_entries|map({key:.value,value:.key})|from_entries)}' >paths
    "$bin" records paths "$@" >seals.json
}
set --
for name in codec crypto divrem echo files fill gate ledger mask octet pair search tls transfer workspace; do
    case "$name" in
        echo) records "$root"/examples/0.2/echo/src/*.spec.mkt "$root"/examples/0.2/net/src/*.spec.mkt ;;
        files) records "$root/scripts/windows-reviews/files.spec.mkt" ;;
        gate) records "$root"/crates/kamotsu/tests/fixtures/services_gate/gate/src/*.spec.mkt ;;
        pair|octet|workspace) records "$here"/../fixtures/"$name"/src/*.spec.mkt ;;
        crypto|tls) records "$root"/scripts/windows-crypto/"$name"/src/*.spec.mkt ;;
        *) records "$root"/examples/"$name"/src/*.spec.mkt ;;
    esac
    printf '%s\n' "$name" >>names
    jq -cSj --arg name "$name" '{package:$name,edition:"2027",interfaces}' seals.json >"$name.subject"
    jq -cSj '{edition:"2027",interfaces,sources:{files:.sources}}' seals.json >"$name.ofuda"
    set -- "$@" "$name.subject" "$name.ofuda"
done
jq -Rn --arg root "$root" '{root:$root,action:"export",directory:"fixtures/new/packet",
    archives:([inputs]|to_entries|map({key:.value,value:.key})|from_entries)}' names >create
jq '.action="check"' create >check
refuse() {
    if "$bin" packet "$@" >partial 2>errors || [ -s partial ]; then exit 1; fi
    test -s errors
}
"$bin" packet create "$@" >index
packet=fixtures/new/packet
"$bin" packet check "$@" >compared
cmp index compared
refuse create "$@"
# The original independent packet generator produced this index on all
# fifteen checkout specifications with the synthetic subjects above.
test "$(shasum -a 256 "$packet/index.json" | cut -d' ' -f1)" = b779169b515d6e1edb89a766da29492127bfc1c57cc2795f96631a6afd3cc013
jq -e '(.packages|length)==15 and (.packages.echo.specifications|length)==3 and
    ([.packages[].policy]|unique)==["console","crypto","echo","files","gate","tls"]' index >/dev/null
cmp "$root/examples/0.2/net/src/lines.spec.mkt" "$packet/echo/src/lines.spec.mkt"
grep -Fq 'ensures result == (byte == 37)' "$packet/files/src/main.spec.mkt"
for path in index.json echo/subject.json echo/src/lines.spec.mkt; do
    mv "$packet/$path" saved
    refuse check "$@"
    cat saved >"$packet/$path"
    printf '!' >>"$packet/$path"
    refuse check "$@"
    mv saved "$packet/$path"
done
touch "$packet/echo/policy.toml"
refuse check "$@"
rm "$packet/echo/policy.toml"
mkdir "$packet/extra"
refuse check "$@"
rmdir "$packet/extra"
for edit in '.interfaces=[]' '.package="gate"' '.edition="2026"'; do
    mv echo.subject original
    jq "$edit" original >echo.subject
    refuse check "$@"
    grep -q 'sealed review for echo' errors
    mv original echo.subject
done
mv echo.ofuda original
for edit in '.interfaces=[]' '.sources.files|=.[1:]' '.sources.files[0].digest="changed"'; do
    jq "$edit" original >echo.ofuda
    refuse check "$@"
    grep -q 'sealed review for echo' errors
done
mv original echo.ofuda

# Recompute the source digest after editing echo, while retaining the
# previously reviewed interface. The source alone cannot authorize it.
mkdir -p altered/examples/0.2/echo/src altered/examples/0.2/net/src
cp "$root"/examples/0.2/echo/src/*.spec.mkt altered/examples/0.2/echo/src/
cp "$root"/examples/0.2/net/src/*.spec.mkt altered/examples/0.2/net/src/
for file in examples/codec/src scripts/windows-crypto/crypto/src examples/divrem/src; do
    mkdir -p "altered/$file"
    cp "$root/$file/"*.spec.mkt "altered/$file/"
done
jq '.root="altered"' check >drift
mv echo.ofuda original
for file in altered/examples/0.2/*/src/*.spec.mkt; do
    cp "$file" saved
    printf '\n' >>"$file"
    records altered/examples/0.2/*/src/*.spec.mkt
    jq --slurpfile new seals.json '.sources.files=$new[0].sources' original >echo.ofuda
    refuse drift "$@"
    grep -q 'sealed review for echo' errors
    mv saved "$file"
done
mv original echo.ofuda
jq 'del(.archives.crypto)' check >incomplete
refuse incomplete "$@"
"$bin" packet check "$@" >compared
cmp index compared
echo 'Checked 15 review subjects, sealed specifications, exclusive export and complete packet comparison.'
