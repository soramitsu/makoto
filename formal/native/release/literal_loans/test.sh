#!/bin/sh
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/literal-loans.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" -gt 0 ]; then
    exe=$(CDPATH='' cd "$(dirname "$1")" && pwd)/$(basename "$1")
else
    cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    exe=$tmp/target/debug/literal_loans
fi
cd "$tmp"
# Synthetic caller observations exercise wrapper decoding and classification.
echo '010440f913000014' | xxd -r -p > prefix
echo 'ff8300d1fd7b01a9fd430091bfc31fb8a30b00d1a41300d114000094fd7b41a9ff830091c0035fd6' | xxd -r -p > format
echo '18000094180000941700009415000094f5ffff97f4ffff97f2ffff97c0035fd6' | xxd -r -p > helper
jq -cn '{
    prefix:16,public:24,helper:128,crc:96,utf:100,cache_name:"cache",
    imports:[[224,"_memcpy"],[228,"_memmove"]],external:[[128,224],[140,224]],
    parse:[[72,100,80,0],[76,96,80,null]],
    cache:[[144,100,112,16],[148,100,112,0],[152,96,112,32]]
}' > sites
render() {
    "$exe" "$@" "$here/Wrappers.lean.inc"
}
reject() {
    if render "$@" > partial 2> err || [ -s partial ]; then
        echo "unexpected output for invalid literal call observations" >&2
        exit 1
    fi
    grep -qx 'invalid literal wrapper or call observations' err
}
render sites prefix format helper > packet
jq -e '.[1] | ([.sites[].pc] == [20,48,72,76,144,148,152]) and
    (.sites[3].private_descriptor_offset == null) and
    ([.memory_imports[].callee] == ["_memcpy","_memmove","_memmove","_memcpy"])' packet >/dev/null
jq -jr '.[0]' packet > LiteralWrappers.lean
jq -cS '.[1]' packet > domains.json
shasum -a 256 -c <<'END'
8cf2702770c26af35d11c7d59d6019598d52defb43251b74c0f800f9f24ba759  LiteralWrappers.lean
084ee95f6075576b1353f0203aabbd8022b69c9b2093a2ad40582b0732b50dc4  domains.json
END
for change in '.prefix=20' '.public=20' '.helper=132' '.crc=100' '.parse=[]' \
              '.parse[0][0]=144' '.cache[0][1]=200' '.cache[0][3]=104' \
              '.external[1][1]=228' '.external=[[128,224]]' '.external+=[[132,228]]' \
              '.imports[1][1]="_memcpy"' '.imports[1][1]="_other"'; do
    jq "$change" sites > changed
    reject changed prefix format helper
done
head -c 4 prefix > short
reject sites short format helper
head -c 36 format > short
reject sites prefix short helper
head -c 12 helper > short
reject sites prefix format short

# Keep the independently observed SSA claim and the original axiom audit.
printf '%s\n' '{"vars":[["n",8]],"lines":[["v0",8,"n"],["v1",0,"v0 == n"]],"claim":"v1"}' >claim
"$exe" --domain claim "$here/Domain.lean.inc" "$here/../../core_axioms.lean.inc" >source
grep -qxF 'theorem loans (n : BitVec 8) :' source
grep -qxF '  let v1 : Bool := v0 == n' source
grep -qxF '  v1 = true := by' source
grep -qxF 'run_cmd checkCoreAxioms `loans true' source
: >empty
jq '.claim="true"' claim >wrong
jq '.lines[0][0]="v3"' claim >order
jq '.lines[1][1]=16' claim >numeric
for changed in empty missing wrong order numeric; do
    if "$exe" --domain "$changed" "$here/Domain.lean.inc" "$here/../../core_axioms.lean.inc" >partial 2>err; then
        echo 'accepted missing literal caller claim' >&2
        exit 1
    fi
    test ! -s partial
    test -s err
done
