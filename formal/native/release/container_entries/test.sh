#!/bin/sh
# Use permuted IDs and file spans to distinguish declaration order, load
# addresses and byte offsets in the signed container observations.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/linked-container-inputs.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    entries=$tmp/target/debug/container_entries
elif [ "$#" = 1 ]; then
    entries=$(CDPATH='' cd -- "$(dirname "$1")" && pwd -P)/$(basename "$1")
else
    exit 2
fi
cd "$tmp"
reject() {
    if "$entries" "$@" >partial 2>err || [ -s partial ]; then
        echo "accepted or emitted partial evidence for $*" >&2
        exit 1
    fi
    grep -q 'invalid linked container evidence' err
}
invalid() {
    if sh "$here/../containers.sh" "$@" >partial 2>err; then
        exit 1
    else
        [ "$?" = 2 ] && [ ! -s partial ] && grep -q '^usage:' err || exit 1
    fi
}
invalid
invalid --image image --core core --out out
invalid --writers --readers --image image --core core --out out
invalid --all
invalid --writers --image image --core core --out out --replay previous
invalid --all available --bulk --image image --core core --out out
invalid --bulk --core core --out out
invalid --unknown

cat >ids <<'JSON'
{"payload::write_length":2,"payload::put_prefix":0,
 "encoder::write_length":3,"payload::write_tag":5,"encoder::write_tag":6,
 "payload::write_count":1,"encoder::write_count":4}
JSON
jq '{fns:(to_entries|sort_by(.value)|map(.key|split("::")|{name:{module:.[0],name:.[1]}}))}' ids >core
echo '[[0,40,12,4],[1,44,16,4],[2,48,20,4],[3,52,24,4],[4,56,0,4],[5,60,4,4],[6,64,8,4]]' >ranges
printf '01000000020000000300000004000000050000000600000007000000' | xxd -r -p >image
"$entries" writers >rows
jq -e --slurpfile f core 'map(.[0]) == [$f[0].fns[].name|.module+"::"+.name] and
    map(.[1]) == [[4],[5],[6],[7],[1],[2],[3]]' rows >/dev/null
echo '[{"payload::put_prefix":4},["first","second"]]' >writers
echo '["width"]' >widths
"$entries" lemmas | jq -e '. == ["width","first","second"]' >/dev/null
"$entries" writer-counts | jq -e '."payload::put_prefix" == 4' >/dev/null
echo '{"digest":"fixture","ids":{"payload::get_prefix":3,"payload::read_length":1,"payload::read_count":6}}' >selection
"$entries" wrappers | jq -e '. == {prefix:52,binding:"fixture",read_length:{pc:44,code:[5]},read_count:{pc:64,code:[3]}}' >/dev/null
"$entries" body >body
printf '07000000' | xxd -r -p | cmp - body
echo '{"payload::read_length":3,"payload::read_count":3}' >wrappers
echo '[[],"claim",[0,4,8,12]]' >decoder
"$entries" reader-counts >counts
printf '{"payload::get_prefix":4,"payload::read_length":3,"payload::read_count":3}' | cmp - counts
echo '[[0,4],[]]' >span.bulk
echo '[[0,8,12],[]]' >text.bulk
"$entries" bulk-counts >counts
printf '{"payload::put_span":2,"text::write":3}' | cmp - counts

changed() {
    cp "$1" original
    jq "$2" original >"$1"
    reject "$3"
    mv original "$1"
}
changed ids '."encoder::write_count"=5' writers
changed core '.fns[3].name.name="other"' writers
changed ranges '.[1][2]+=1' wrappers
changed ranges '.[3][3]=8' body
changed selection 'del(.digest)' wrappers
changed selection '.ids["payload::read_count"]=8' wrappers
changed writers '.[0:1]' lemmas
changed wrappers 'del(."payload::read_length")' reader-counts
changed decoder '.[0:2]' reader-counts
changed text.bulk '.[0:1]' bulk-counts
echo 'Matched ordered writer and reader calls, bulk coverage, changed bindings and malformed observations'
