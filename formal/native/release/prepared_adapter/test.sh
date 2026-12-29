#!/bin/sh
# Exercise the adapter and receipt checks with a small synthetic Core.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../../.." && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/prepared.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" -eq 1 ]; then
    checker=$1
else
    pkg=$tmp/formal/native/release/prepared_adapter
    mkdir -p "$pkg" "$tmp/libraries/toml_v1"
    cp -R "$here/src" "$here/Kamotsu.toml" "$pkg/"
    cp -R "$root/libraries/toml_v1/src" "$root/libraries/toml_v1/Kamotsu.toml" "$tmp/libraries/toml_v1/"
    "${KAMOTSU:-kamotsu}" --package "$pkg" build >&2
    checker=$pkg/target/debug/prepared_adapter
fi
reject() {
    if "$checker" "$@" >/dev/null 2>&1; then echo "unexpected acceptance: $1" >&2; exit 1; fi
}
printf '[toolchain]\nmakoto="0.1.0"\n' > "$tmp/package"
"$checker" manifest "$tmp/package" '/a/norito 源' /a/work/consumer > "$tmp/probe"
grep -Fxq 'proof_profile = "makoto-linear/3"' "$tmp/probe"
grep -Fxq 'norito = { path = "../../norito 源" }' "$tmp/probe"
printf '[toolchain]\nmakoto="0.2.0"\nproof_profile="makoto-linear/4"\n' > "$tmp/package"
"$checker" manifest "$tmp/package" /x /y > "$tmp/probe"
grep -Fxq 'proof_profile = "makoto-linear/4"' "$tmp/probe"
reject manifest "$tmp/package" relative /y
reject manifest "$tmp/package" /a/../x /y
echo '[toolchain]' > "$tmp/package"
reject manifest "$tmp/package" /x /y

cat > "$tmp/adapter" <<'JSON'
{"types":[{},{"Struct":{"name":{"module":"text","name":"Text"}}}],
 "fns":[{"name":{"module":"main","name":"encode_text"}},
        {"name":{"module":"main","name":"string_schema"}},
        {"name":{"module":"main","name":"prepare"}},
        {"name":{"module":"main","name":"borrow_text"}},
        {"name":{"module":"text","name":"empty"}},
        {"name":{"module":"main","name":"encode_prepared"}}]}
JSON
"$checker" adapter "$tmp/adapter" "$here/bridge.c.in" > "$tmp/bridge.c"
grep -Fq 'mk_s1 *value' "$tmp/bridge.c"
grep -Fq 'mk_fn4()' "$tmp/bridge.c"
grep -Fq 'mk_fn5(&dst, &hash, (mk_s1 *)value' "$tmp/bridge.c"
sed 's/"borrow_text"/"prepare"/' "$tmp/adapter" > "$tmp/duplicate"
reject adapter "$tmp/duplicate" "$here/bridge.c.in"
sed 's/"text"/"other"/' "$tmp/adapter" > "$tmp/missing"
reject adapter "$tmp/missing" "$here/bridge.c.in"

mkdir "$tmp/source"
printf '{}' > "$tmp/source/norito.core"
echo '{}' > "$tmp/library.core.json"
core=sha256:baca26f089e3e2e4f24b550835c8062c7db9cad9aa6d2be7251408267b99c6b4
printf '{"package":{"name":"norito"},"stage":"S0","assumptions":[],"summary":{"total":1,"proved":1,"open":0,"assumed":0},"obligations":[{}],"sources":{"tree":"test"},"core":"%s"}' "$core" > "$tmp/source/norito.ofuda"
echo '{"kind":"verify","outcome":"accepted","ofuda":"sha256:19f90df76dac2747803ab8ac79f4fa9b930c402462ca85ff597405c03923f917","artifact":"sha256:f2ff5c3e109cee76cd68d7e210c191b79f15f334a399b4efc780cbc53e289188"}' > "$tmp/replay"
cp "$tmp/replay" "$tmp/source-replay.jsonl"
"$checker" source "$tmp" > /dev/null
cat "$tmp/replay" "$tmp/replay" > "$tmp/source-replay.jsonl"
reject source "$tmp"
sed 's/accepted/rejected/' "$tmp/replay" > "$tmp/source-replay.jsonl"
reject source "$tmp"
cp "$tmp/replay" "$tmp/source-replay.jsonl"
echo '[]' > "$tmp/library.core.json"
reject source "$tmp"

echo "Core $core)" > "$tmp/identity"
echo 'proof replay accepted all 17 obligations (makoto-linear/3)' > "$tmp/accepted"
cat "$tmp/identity" "$tmp/accepted" "$tmp/accepted" > "$tmp/log"
"$checker" consumer "$tmp/source/norito.core" "$tmp/log" > "$tmp/id"
grep -Fxq "Benchmark Makoto Core $core" "$tmp/id"
reject consumer "$tmp/library.core.json" "$tmp/log"
for change in '2d' '2s/17/18/' 's/17/0/g' 's/linear\/3/linear\/4/g'; do
    sed "$change" "$tmp/log" > "$tmp/altered"
    reject consumer "$tmp/source/norito.core" "$tmp/altered"
done
cat "$tmp/log" "$tmp/accepted" > "$tmp/altered"
reject consumer "$tmp/source/norito.core" "$tmp/altered"
sed 's/baca26/caca26/' "$tmp/identity" >> "$tmp/log"
reject consumer "$tmp/source/norito.core" "$tmp/log"

echo '[[12,"aa"],[4,"bb"],[8,"cc"]]' > "$tmp/code"
printf '12\n4\n8\n' > "$tmp/exports"
"$checker" entries "$tmp/code" "$tmp/exports" > /dev/null
printf '12\n8\n4\n' > "$tmp/exports"
reject entries "$tmp/code" "$tmp/exports"
printf '12\n4\n' > "$tmp/exports"
reject entries "$tmp/code" "$tmp/exports"
echo 'Prepared adapter controls passed'
