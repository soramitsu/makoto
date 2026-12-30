#!/bin/sh
# The transcript below uses short labels in place of the host's file digests.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/module-identity.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" -gt 0 ]; then
    exe=$(CDPATH='' cd "$(dirname "$1")" && pwd)/$(basename "$1")
else
    cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    exe=$tmp/target/debug/module_identity
fi
cd "$tmp"
jq -cn '{
    roots:["/archive","/prior","/archive/sub","/build"],
    library:"/build", builtins:"/compiler", project:"/project",
    seeds:["/archive/sub/Alpha.olean","/archive/Beta.olean","/archive/sub/Alpha.olean"],
    imports:["/compiler/Init.olean","/prior/Beta.olean"],
    observations:[
        ["/prior/Beta.olean","b","2",["/build/Support/Leaf.olean"]],
        ["/build/Support/Leaf.olean","c","3",["/compiler/Std.olean"]],
        ["/archive/sub/Alpha.olean","a","1",["/archive/Beta.olean"]],
        ["/archive/Beta.olean","b","2",["/build/Support/Leaf.olean"]]
    ]
}' > input
printf 'import Alpha\nimport Beta\n' > probe
"$exe" probe input | cmp probe -
jq -c '.observations |= .[0:1]' input > partial
"$exe" advance partial | jq -e '.read==["/build/Support/Leaf.olean","/project/Support/Leaf.lean","Support.Leaf"]' >/dev/null
"$exe" advance input > result
jq -e '.archive=={
    Alpha:{object_sha256:"1",source_sha256:"a"},
    Beta:{object_sha256:"2",source_sha256:"b"},
    "Support.Leaf":{object_sha256:"3",source_sha256:"c"}
}' result >/dev/null
if "$exe" graph input request > bad 2> err || [ -s bad ] ||
    ! grep -q 'ambiguous module origin Beta' err; then
    echo 'expected ambiguous source paths to fail for graph consumers' >&2
    exit 1
fi
jq -c '.imports[-1]="/archive/Beta.olean" |
    .observations[0][0]="/archive/Beta.olean" | .observations|=.[0:3]' input >unique
"$exe" graph unique request >graph
jq -e --slurpfile result result '
    .objects==$result[0].archive and
    .graph=={Alpha:["Beta"],Beta:["Support.Leaf"],"Support.Leaf":[]} and
    .sources=={Alpha:"/archive/sub/Alpha.lean",Beta:"/archive/Beta.lean","Support.Leaf":"/project/Support/Leaf.lean"}' graph >/dev/null
jq -cS '[.archive,.archive]' result > identical
"$exe" compare identical | grep -qx ok
jq -cS '[.archive,(.archive|.Beta.object_sha256="x"),"Beta"]' result > stale
"$exe" stale stale | grep -qx ok
reject() {
    if "$exe" "$1" "$2" >stdout 2>stderr || [ -s stdout ] || ! grep -q "$3" stderr; then
        echo "expected rejection of $2 with $3" >&2
        exit 1
    fi
}
reject compare stale 'changed Lean source or compiled module Beta'
jq -cS '.[1].Beta.source_sha256="other"' stale > edited
reject stale edited 'stale control did not isolate'
jq -cS 'del(.[1].Alpha)' identical > edited
reject compare edited 'incomplete compiled-module import set'
jq -c '.seeds=[]' input > edited
reject probe edited 'no compiled Lean modules'
jq -c '.seeds=["/archive-sibling/A.olean"]' input > edited
reject probe edited 'unbound compiled import'
jq -c '.imports+=["/compiler-extra/A.olean"]' input > edited
reject advance edited 'unbound compiled import'
jq -c '.observations[0][0]="/prior/Other.olean"' input > edited
reject advance edited 'unexpected Lean import resolution'
for i in 1 2; do
    jq -c ".observations[3][$i]=\"other\"" input > edited
    reject advance edited 'different compiled objects resolve Beta'
done
jq -c '.observations+=.observations' input > edited
reject advance edited 'invalid Lean module observations'
echo 'Checked Lean import order, source roots, collisions, archive equality and stale objects.'

[ "${MODULE_IDENTITY_CHECK_LEAN:-0}" = 1 ] || exit 0
export MAKOTO_MODULE_IDENTITY="$exe"
mkdir 'archive with spaces' deps
printf '%s\n' 'def witness : Nat := 42' >deps/Leaf.lean
printf '%s\n' 'import Leaf' 'example : witness = 42 := rfl' >'archive with spaces/Root.lean'
LEAN_PATH="$PWD/deps" lean -j1 -R deps -o deps/Leaf.olean deps/Leaf.lean
LEAN_PATH="$PWD/deps" lean -j1 -R 'archive with spaces' -o 'archive with spaces/Root.olean' 'archive with spaces/Root.lean'
observe() {
    bash "$here/resolve.sh" -I 'archive with spaces' -I deps -- 'archive with spaces/Root.olean'
}
observe >archive
bash "$here/resolve.sh" --graph -I 'archive with spaces' -I deps -- 'archive with spaces/Root.olean' >linked
jq -e --slurpfile data archive '.objects==$data[0] and .graph=={Leaf:[],Root:["Leaf"]}' linked >/dev/null
jq -e 'keys == ["Leaf","Root"]' archive >/dev/null
for file in deps/Leaf 'archive with spaces/Root'; do
    source_hash=$(shasum -a 256 "$file.lean" | cut -d' ' -f1)
    object_hash=$(shasum -a 256 "$file.olean" | cut -d' ' -f1)
    jq -e --arg name "${file##*/}" --arg src "$source_hash" --arg obj "$object_hash" \
        '.[$name] == {source_sha256: $src, object_sha256: $obj}' archive >/dev/null
done
mv deps/Leaf.lean deps/other
if observe >partial 2>error || [ -s partial ] || ! grep -q 'missing checked Lean text' error; then
    echo "expected an incomplete module archive to fail" >&2
    exit 1
fi
echo 'Verified both source and object digests using Lean, and refused a missing dependency source.'
