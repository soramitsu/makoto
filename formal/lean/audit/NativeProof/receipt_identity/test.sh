#!/usr/bin/env bash
# Check stored observer inventories independently of package export.
set -euo pipefail
here=$(CDPATH='' cd "$(dirname "$0")/.." && pwd -P)
run=$here/statement_term_replay.sh
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-statement-cases.XXXXXXXX")
work=$(CDPATH='' cd "$work" && pwd -P)
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [[ -z ${RECEIPT_IDENTITY:-} ]]; then
    cp -R "$here/receipt_identity"/{Kamotsu.toml,src} "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    export RECEIPT_IDENTITY=$work/target/debug/receipt_identity
fi
# A Unicode line separator inside a string must stay on the same JSON line.
cat > "$work/good" <<'JSON'
{"goals":[["unicode",[],[],["Const","a\u2028b\u2029"],"a\u2028b\u2029",[]]]}
JSON
cat > "$work/wrong" <<'JSON'
{"goals":[["other",[],[],["True"],"False",[]]]}
JSON
bash "$run" "$@" --inventory "$work/good" --inventory "$work/good" > "$work/report"
grep -qx 'Total 2 statements.' "$work/report"
if bash "$run" "$@" --inventory "$work/wrong" > "$work/log" 2>&1; then
    echo 'Accepted a changed statement.' >&2
    exit 1
fi
grep -q 'Original statements, release identity or evidence check failed' "$work/log"
echo 'Replayed two Unicode inventories and rejected a changed statement.'

# The hash fixture pins both source order and UTF-8 spelling. Deliberately
# omit the signed base and statements from the input manifest.
cat > "$work/manifest" <<'JSON'
{"toolchain":{"saniwa_profile":"makoto-linear/4","build":"k","ukehi_rules":2,"kernel":{"name":"makoto-linear","version":"4","build":"k"}}}
JSON
printf '%s' 'prelude' > "$work/prelude"
cat > "$work/ordered" <<'JSON'
{"definitions":"defs","statements":[["z","True"],["a","β"]]}
JSON
"$RECEIPT_IDENTITY" derive "$work/manifest" "$work/prelude" "$work/ordered" > "$work/domain"
cat > "$work/expected" <<'JSON'
{"base":"sha256:70d7101f406a1771b52309c26eea2425eff0ee89950628987f3b7f9bf400c9c3","goals":[["z","sha256:71090a82d6c2573882b77749016437a55836bf8e377f9109bed676cc49db0b06"],["a","sha256:17866ced8b7082c0982bab7357c35ce363e42c44572311f6a3525b938447f212"]]}
JSON
cmp "$work/expected" "$work/domain"
prelude=sha256:d18fb7849582c8bcd632a3e4936be2a433feb4e12122bc68f4b5e17d6fa8b643
defs=sha256:b9ccc779267e563b55b00ce113d07bf2dd8714050110191f4bf4ce1e676e682b
sed "s/}$/,\"prelude\":\"$prelude\",\"definitions\":\"$defs\"}/" "$work/expected" >"$work/full"
"$RECEIPT_IDENTITY" domain "$work/manifest" "$work/prelude" "$work/ordered" >"$work/result"
cmp "$work/full" "$work/result"
[[ $("$RECEIPT_IDENTITY" tag prelude "$work/prelude") = "$prelude" ]] || exit 1
[[ $("$RECEIPT_IDENTITY" key "$prelude") = "d18fb7849582c8bcd632a3e4936be2a433feb4e12122bc68f4b5e17d6fa8b643" ]] || exit 1
[[ $("$RECEIPT_IDENTITY" lean-key "$prelude") = '[209, 143, 183, 132, 149, 130, 200, 188, 214, 50, 163, 228, 147, 107, 226, 164, 51, 254, 180, 225, 33, 34, 188, 104, 244, 181, 225, 125, 111, 168, 182, 67]' ]] || exit 1
for mode in key lean-key; do
    if "$RECEIPT_IDENTITY" "$mode" "$prelude!" >"$work/refused" 2>&1; then exit 1; fi
done
printf '%s' '{ "z": 2, "a": "\u03b2" }' >"$work/text"
[[ $("$RECEIPT_IDENTITY" canonical "$work/text") = '{"a":"β","z":2}' ]] || exit 1
sed 's/"a",/"z",/' "$work/ordered" > "$work/duplicate"
if "$RECEIPT_IDENTITY" derive "$work/manifest" "$work/prelude" "$work/duplicate" > "$work/refused" 2>&1; then
    echo 'Accepted a duplicate source obligation.' >&2
    exit 1
fi
echo 'Matched the ordered candidate goal identities and rejected a duplicate.'
