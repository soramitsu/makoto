#!/bin/sh
# Retain the original addresses and raw four wrapper bodies. The reduced Core
# fixture uses dense function and enum indices and only callee signatures.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/tail-controls.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
"${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
cd "$tmp"
checker=./target/debug/tail_goals
cp "$here/fixture.json" core
cat > entries <<'JSON'
[[0,20032,0,8],[1,20040,8,0],[2,26812,8,8],[3,27264,16,0],
 [4,31744,16,12],[5,31976,28,12],[6,36448,40,0]]
JSON
{
    printf '\002\200\240\122\001\000\000\024'
    printf '\001\004\100\371\160\000\000\024'
    printf '\177\000\000\161\343\007\237\032\226\004\000\024'
    printf '\177\010\000\161\343\027\237\032\134\004\000\024'
} > code
"$checker" code core entries > goals
test "$(shasum -a 256 < goals | cut -d ' ' -f 1)" = 1e498e688e5ce1dc8abbfffe3b0b9299c7c0534ca422265407f822588a936d06
jq -cS '.fns[5].body[0].kind.Let.rv.Variant.index=1' core > altered
"$checker" code altered entries > changed
jq -e '.["payload::read_count"].proposition | contains("setWidth 32 = 1 then")' changed >/dev/null
reject() {
    if "$checker" "$@" > partial 2>error || [ -s partial ]; then
        echo "invalid tail accepted or partial goals emitted" >&2
        exit 1
    fi
}
for edit in '.types[0].Enum.variants+=["Extra"]' \
    '.fns[5].params += (.fns[5].params + [.fns[5].params[0]])' \
    '.fns[6].params += (.fns[6].params + [.fns[6].params[0]])' \
    '.fns[0].body[-1].kind.Return.value.Copy=0' \
    '.fns[4].body[-1].kind.Return.extra=true' \
    '.fns[0].body[0].kind.Call.args[0].Shared.proj=[0]' \
    '.fns[2].body[0].kind.Let.dst=0'; do
    jq -cS "$edit" core > altered
    reject code altered entries
done
jq '.[:-1]' entries > truncated
reject code core truncated
for at in 3 7 23; do
    cp code bad
    printf '\000' | dd of=bad bs=1 seek="$at" conv=notrunc 2>/dev/null
    reject bad core entries
done
echo 'Checked four tail goals, a changed layout and eleven rejected inputs'
