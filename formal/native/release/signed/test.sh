#!/bin/sh
# Replay the signed Norito Core used for the optimized image. Check each
# statement against its pre-port bytes before exercising malformed bindings.
set -eu
[ "$#" -eq 1 ] || { echo "usage: $0 library.core.json" >&2; exit 2; }
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/signed-clauses.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
[ "$(printf 9007199254740993 | jq -acS .)" = 9007199254740993 ] || exit 1
jq -acS . "$1" > "$tmp/core"
cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
"${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
cd "$tmp"
checker=./target/debug/signed
while read -r name expected; do
    "$checker" "$name" core > out
    [ "$(shasum -a 256 < out | cut -d ' ' -f 1)" = "$expected" ]
done <<'GOLDEN'
strings 900515afb3a0d80f888bb1cee0273fddaf7a1bcdb0ca45dc2799252f7e877b02
spans 1061d6df9d31730c7811667be5874b359ae2e4653b07e45a9376a7f1e052aa67
tagged ff483e0fedf1a4a918d37299ff0d84e8cf74d1cab12b72f5fb7e0fa5a2ec04d1
lengths 2f1563720d4481922f6ce446c174f05403472382d1619f3bcf3d567af9cf6b86
start 6d1a709d2802b2ccaa37f52de1dd5fb2b62eca5fc11d4b231467cf5936dc9238
seal b51d807523238bd8628e0a37cc8e1cd93967361da54ff04cf903b3ec04f29dca
GOLDEN
reject() {
    jq -acS "$2" core > bad
    if "$checker" "$1" bad > out 2> error || [ -s out ]; then
        echo "unexpected acceptance or partial statement for $1" >&2
        exit 1
    fi
    grep -q 'unsupported signed Core contract' error
}
reject strings '(.fns[]|select(.name.name=="read_string").ensures[0].prop.kind.Match[1][0].pattern.Some.id)=3'
reject lengths '(.types[]|select(.Enum.name.name=="Layout").Enum.variants)+=["Other"]'
reject spans '(.fns[]|select(.name.name=="read_bytes").ensures)=[]'
reject tagged '(.types[]|select(.Struct.name.name=="TaggedSpan").Struct.name.module)="other"'
reject seal '(.fns[]|select(.name.name=="seal").ensures[1].prop.kind.Match[1][0].pattern.Some.ty.Int)="U64"'
reject start '(.spec_fns[]|select(.name.name=="offset").name.module)="other"'
jq -acS '(.fns[]|select(.name.name=="start").ensures[3].prop.kind.Binary[2].kind.Binary[2].kind.Int)="41"' core > changed
"$checker" start changed > out
grep -q '41 : Int' out
echo 'Checked six signed declarations, six rejected changes and a changed frame bound'
