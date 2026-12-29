#!/bin/sh
# Small synthetic observations exercise the two file interfaces. An optional
# linked test checks all three declaration families with the real decoders.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 1 ]; then
    bin=$(cd "$(dirname "$1")" && pwd -P)/$(basename "$1")
else
    cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    bin=$tmp/target/debug/span_bridge
fi
if [ -n "${SPAN_IMAGE:-}" ] || [ -n "${SPAN_CORE:-}" ]; then
    export MAKOTO_SPAN_BRIDGE=$bin
    for family in spans span-transfer bridge; do
        bash "$here/../span_goals.sh" "$family" "$SPAN_IMAGE" "$SPAN_CORE" >"$tmp/$family"
        test -s "$tmp/$family"
    done
    grep -F 'theorem fieldConcrete' "$tmp/bridge" >/dev/null
    grep -F 'theorem bytesConcrete' "$tmp/bridge" >/dev/null
fi
cd "$tmp"
deny() {
    if "$@" >result 2>error; then
        echo "unexpected success with $*" >&2
        exit 1
    fi
    test ! -s result && test -s error
}
mkdir job
cat >job/core <<'EOF'
{"spec_fns":[{"name":{"name":"write_state","module":"encoder"}}],
 "fns":[{"name":"advance"},{"body":[{"kind":"first"}]},{"body":[{"kind":"second"}]}]}
EOF
cat >job/ids <<'EOF'
{"encoder::advance":0,"payload::write_field":1,"payload::write_bytes":2,
 "encoder::write_field":3,"encoder::write_bytes":4,"payload::put_span":5}
EOF
cat >job/selected <<'EOF'
{"entries":{"encoder::write_field":{"base":32,"code":[67305985]},
 "encoder::write_bytes":{"base":36,"code":[4294967295]},"payload::put_span":{"base":40,"code":[7]}}}
EOF
echo '{"imports":[[80,"_memcpy"],[92,"_bzero"]]}' >job/linkage
echo '{"span":[[24,32,"source length"]]}' >job/edits
cp -R job repeat
cp -R job missing
cp -R job duplicate
cp -R job overflow
cp -R job decision
rm decision/linkage decision/edits
"$bin" prepare spans decision >decision/machine
test ! -e decision/audit
"$bin" prepare bridge job >job/machine
cmp job/machine decision/machine
jq -e '.[0].pc==32 and .[1].pc==36 and (length==2)' job/machine >/dev/null
printf '\001\002\003\004' >little
printf '\377\377\377\377' >all
echo "$(jq -r '.[0].bytes_sha256' job/machine)  little" | shasum -a 256 -c - >/dev/null
echo "$(jq -r '.[1].bytes_sha256' job/machine)  all" | shasum -a 256 -c - >/dev/null
jq -e '.memcpy==80 and .pc==40 and .code==[7] and .tests[0][0]==24' job/audit >/dev/null
jq -e '.target==40 and .base==32 and .name=="write_field"' job/field.trace >/dev/null
jq -e '.advance==0 and .requests==[{"name":"write_bytes","encoder":4,"payload":2}]' job/bytes.request >/dev/null
jq -e '.[1].name.module=="encoder" and .[0].name=="advance"' job/advance >/dev/null
deny "$bin" prepare bridge job
echo '{"imports":[]}' >missing/linkage
deny "$bin" prepare span-transfer missing
echo '{"imports":[[80,"_memcpy"],[92,"_memcpy"]]}' >duplicate/linkage
deny "$bin" prepare bridge duplicate
sed 's/4294967295/4294967296/' repeat/selected >overflow/selected
deny "$bin" prepare bridge overflow
jq '.spec_fns += .spec_fns' job/core >repeat/core
deny "$bin" prepare spans repeat
deny "$bin" assemble bridge job .
printf '%064d' 0 >job/update
printf true >job/field.length
printf false >job/bytes.length
echo '{"rows":[1]}' >job/field.result
echo '{"rows":[2]}' >job/bytes.result
for key in decision claim native source theorem transfer transfer_bridge; do
    printf '  body \n' >"span_$key.lean.inc"
done
for family in bridge span-transfer spans; do
    "$bin" assemble "$family" job . >goals
    jq -e '.target==5 and .entries.field.wrapper==["first"] and .entries.bytes.wrapper==["second"]
        and .entries.field.rows==[1] and .entries.bytes.rows==[2] and .entries.bytes.length=="false"' goals >/dev/null
    case $family in
        bridge) jq -e '.templates.span_transfer=="  body" and .templates.span_theorem=="  body \n"
            and .templates.span_transfer_bridge=="  body \n"' goals >/dev/null ;;
        spans) jq -e '.templates=={"span_decision":"  body"}' goals >/dev/null ;;
        *) jq -e '(.templates|length)==3 and .templates.span_claim=="  body"' goals >/dev/null ;;
    esac
done
printf bad >job/field.length
deny "$bin" assemble bridge job .
deny "$bin" assemble other job .
echo 'Checked Core forwarding, caller and callee words, byte order, stub identity and span templates.'
