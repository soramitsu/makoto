#!/bin/sh
# The digests and documents were written by the Python json module, which
# the old driver used for the same files.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
# An early end must not look like success, even where sh reports status 0.
finished=
trap 'status=$?; rm -rf "$dir"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    sh "$here/../../toolchain.sh" --ordinary "${MAKOTO_DRIVER:?set MAKOTO_DRIVER to the self-hosted package driver}" \
        "$here" "$dir/segment_files" >&2
    bin=$dir/segment_files
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$dir"
digest() {
    if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -c1-64
    else shasum -a 256 "$1" | cut -c1-64
    fi
}
# same EXPECTED ARGS... ; compare the whole output with one line of text.
same() {
    printf '%s' "$1" >expected
    shift
    "$bin" "$@" >out
    cmp expected out
}
reject() {
    reason=$1
    shift
    code=0
    "$bin" "$@" >out 2>err || code=$?
    test "$code" = 1
    test ! -s out
    test "$(cat err)" = "$reason"
}
newline='
'

# The prediction of the measured call in each published form.
gzip -dc "$here/../segment_trial/fixtures/plan.gz" >plan
while read -r mode expected; do
    "$bin" "$mode" plan >out
    test "$(digest out)" = "$expected"
done <<'E2'
pretty e96e85f1590714810ecff2d11051dd0ee7f34e352b04082c7c9b5b20bde2d201
shown e6ad015f44ac70887f0d33e50c9140dd477c999f40578f3e800b8ca3d632b6c0
sorted cd5b1ac9a640b51758e4e0182f7fa0d2e2084ef5784f13268f18e85af217cc77
stops ed1294656b23547c5e141af8ff97eda703b790b53f195d8582471d3014aeef52
E2
jq -c 'del(.segments[4].stop)' plan >changed
reject '' stops changed

# Text outside ASCII and the order of the members.
printf '%s' '{"b": {"y": [], "x": {}}, "a": "é\n\"", "A": [1, -2, true, null]}' >doc
same '{"b":{"y":[],"x":{}},"a":"\u00e9\n\"","A":[1,-2,true,null]}' ordered doc
same '{"A":[1,-2,true,null],"a":"\u00e9\n\"","b":{"x":{},"y":[]}}' sorted doc
same '{
  "A": [
    1,
    -2,
    true,
    null
  ],
  "a": "\u00e9\n\"",
  "b": {
    "x": {},
    "y": []
  }
}'"$newline" pretty doc
same "é$newline\"" text a doc
same '{"y":[],"x":{}}' member b doc
reject '' text b doc
reject '' member c doc

# The archive binds the two generated modules of the support separately.
echo '{"names":["r1"],"lean_sha256":"0","graph_sha256":"1","count":1}' >doc
same '{
  "count": 1,
  "names": [
    "r1"
  ]
}'"$newline" support doc
echo '{"names":[],"graph_sha256":"1"}' >doc
reject '' support doc

# Later sources replace or follow the earlier ones. Both inventories must
# have the same names in the same order.
echo '{"One":["a"],"Two":[]}' >first
echo '{"Three":["b","c"],"Two":["d"]}' >second
same '{"One":["a"],"Two":["d"],"Three":["b","c"]}' merge first second
"$bin" merge first second >reports
echo '{"One":"x","Two":"y","Three":"z"}' >sources
same "ok$newline" inventory reports sources
same "ok$newline" proved reports sources
for names in '{"One":"x","Three":"z","Two":"y"}' '{"One":"x","Two":"y"}' \
    '{"One":"x","Two":"y","Three":"z","Four":""}' '{"One":"x","Two":"y","three":"z"}'; do
    echo "$names" >changed
    reject 'incomplete proof inventory' inventory reports changed
    reject 'missing continuous proof' proved reports changed
done

echo 'Lean (version 4.30.0)' >version
echo '{"One":{"theorems":["a","b"],"sha256":"0"},"Two":{"theorems":[]}}' >modules
same '{"version":"Lean (version 4.30.0)","modules":{"One":{"theorems":["a","b"],"sha256":"0"},"Two":{"theorems":[]}},"reports":2}' \
    proof version modules
echo '{"One":{"sha256":"0"}}' >changed
reject '' proof version changed
echo '{"ofuda":"0"}' >source
same '{"mode":"archive","source":{"ofuda":"0"}}' origin archive source

# Three files and a summary, separated by zero bytes.
printf '{"a":1}\n\0{}\n\0[]\n\0{"rows":[1]}' >report
same "{\"a\":1}$newline" part 0 report
same "{}$newline" part 1 report
same "[]$newline" part 2 report
same '{
  "rows": [
    1
  ]
}'"$newline" part 3 report
reject '' part 4 report
printf '{}\0{}\0{}' >report
reject 'wrong segment reports' part 0 report
printf '{}\0{}\0{}\0{}\0{}' >report
reject 'wrong segment reports' part 3 report
reject '' unknown report
echo 'segment files tests passed'
finished=yes
