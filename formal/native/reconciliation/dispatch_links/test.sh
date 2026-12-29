#!/bin/sh
# Exercise the signature generator, ordered proof logs and archive inputs.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/dispatch_links
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi

expect() {
    hash=$1
    shift
    "$bin" "$@" >out
    if command -v sha256sum >/dev/null; then actual=$(sha256sum out | cut -c1-64)
    else actual=$(shasum -a 256 out | cut -c1-64)
    fi
    test "$actual" = "$hash"
}

reject() {
    if "$bin" "$@" >out 2>err; then exit 1; fi
    test ! -s out
    test "$(cat err)" = 'invalid linked dispatch proof'
}

cd "$dir"

# The independent reader writes one empty chunk for an empty group,
# and joins adjacent signature lists after every 128 rows.
printf 'base' >base
printf 'step' >step
printf '%s' '{"f":[["n","zn",32]]}' >entries
awk 'BEGIN {
    printf "{\"A\":["
    for (i=0;i<129;i++) printf "%s{\"target\":\"f\"}", (i ? "," : "")
    printf "],\"Empty\":[]}"
}' >rows
expect 56df7d4ed2c353420e1aa37f475a8f43cf8bd6af3e06feb1581e74e9886c9181 signatures rows entries base step
for data in '{}' '{"f":[],"extra":[]}' '{"f":[["n","zn"]]}' '{"f":[["n","z n",4]]}'; do
    printf '%s' "$data" >wrong
    reject signatures rows wrong base step
done

# The declaration inventory, namespace, order and exact dependency list
# must all agree with the corresponding source.
printf '%s' '{"A":"#print axioms first\n#print axioms second"}' >files
printf '%s' "{\"A\":\"'NiuePay.X.first' depends on axioms: [propext]\\n'NiuePay.Y.second' does not depend on any axioms\\n\"}" >logs
test "$("$bin" verified files logs)" = 2
for edit in 's/propext/sorryAx/' 's/NiuePay.X/NiuePay.X.Y/' 's/first/second/' 's/"A"/"B"/'; do
    sed "$edit" logs >wrong
    reject verified files wrong
done
reject bindings files logs
reject linked files logs

# A complete signature proof has exactly 52 conclusions.
awk 'BEGIN {
    printf "{\"BindingStep\":\"#print axioms step\",\"Bindings\":\""
    for(i=1;i<=51;i++) printf "#print axioms row%d\\n",i
    print "\"}"
}' >files
awk 'BEGIN {
    printf "{\"BindingStep\":\"\047NiuePay.TopControl.Relation.step\047 does not depend on any axioms\",\"Bindings\":\""
    for(i=1;i<=51;i++) printf "\047NiuePay.Dispatch.Binding.row%d\047 depends on axioms: [Quot.sound]\\n",i
    print "\"}"
}' >logs
test "$("$bin" bindings files logs)" = 52
sed 's/TopControl.Relation/Dispatch.Binding/' logs >wrong
reject bindings files wrong
sed 's/row51/row50/' logs >wrong
reject bindings files wrong

# Control data only. Exercise the archive reader with six shared sources
# across the stock and wrapper reports, then break its individual pins.
mkdir stock wrappers pending
model=296a03192944291f21b8619ef83c49e3a71a9bd6b17910c5a5c58c46a4d08b76
empty=e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855
printf '{"model":"%s","dispatch":{},"modules":{' "$model" >selection
printf '{"dispatch":{},"modules":{' >report
i=1
while [ "$i" -le 67 ]; do
    : >"stock/M$i.lean"
    if [ "$i" -gt 1 ]; then printf ',' >>selection; printf ',' >>report; fi
    printf '"M%s":"%s"' "$i" "$empty" >>selection
    printf '"M%s":"%s"' "$i" "$empty" >>report
    i=$((i+1))
done
printf '}}' >>selection
printf '{"model":"%s","files":{' "$model" >revision
for name in TopControl TopWrappers TopPaths TopRepair TopCorrected TopDepth RuntimeWidth RuntimeClasses RuntimeEmission TopVariant; do
    : >"wrappers/$name.lean"
    if [ "$name" != TopControl ]; then printf ',' >>revision; fi
    printf '"%s.lean":"%s"' "$name" "$empty" >>revision
done
for name in TopControl TopWrappers TopPaths TopRepair TopCorrected TopDepth Extra1 Extra2 Extra3 Extra4 Extra5; do
    : >"stock/$name.lean"
    printf ',"%s":"%s"' "$name" "$empty" >>report
done
printf '}}' >>report
printf '}}' >>revision
: >pending/PendingCases.lean
printf '{"escaped":{"model":"%s"},"proof":"%s"}' "$model" "$empty" >observations
"$bin" sources "$here/.." stock wrappers pending report revision selection observations >out
grep -q '"TopComposition":' out
sed 's/"dispatch":{}/"dispatch":{"changed":true}/' selection >wrong
reject sources "$here/.." stock wrappers pending report revision wrong observations
printf 'changed' >wrappers/TopControl.lean
reject sources "$here/.." stock wrappers pending report revision selection observations
: >wrappers/TopControl.lean
printf 'changed' >pending/PendingCases.lean
reject sources "$here/.." stock wrappers pending report revision selection observations
echo 'Dispatch signatures, ordered proof reports and linked source inputs passed.'
