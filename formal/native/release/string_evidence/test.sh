#!/usr/bin/env bash
# Small synthetic files exercise receipt and byte binding. Real proof
# objects and signed inputs are checked by the documented archive runs.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
if [[ $# = 0 ]]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    bin=$work/target/debug/string_evidence
else
    bin=$(realpath "$1")
fi
cd "$work"
reject() {
    if "$bin" "$@" >rejected 2>error; then
        echo "unexpected acceptance of $1" >&2
        exit 1
    fi
    test ! -s rejected
}
digest() { shasum -a 256 | cut -d ' ' -f 1; }
mkdir -p writer strings/fixed validator/{full-word,block/{Support,words,MakotoPkg}}
printf 'PFX!SPN!' >image
printf 'PFX!' >prefix
printf '{"payload::get_prefix":1,"payload::put_span":2}' >ids
printf '[[1,4096,0,4],[2,8192,4,4]]' >ranges
printf '{"original":"core"}' >source
printf 'definitions' >definitions
cp definitions validator/block/MakotoPkg/Defs.lean
decls=$({ printf 'makoto.definitions.v1\000'; cat definitions; } | digest)
printf '{"definitions":"sha256:%s"}' "$decls" >ofuda
printf 'module' >writer/Writer.lean
cp writer/Writer.lean validator/block/Support/Mod.lean
cp writer/Writer.lean strings/Reader.lean
cp writer/Writer.lean strings/fixed/PrefixImage.lean
module=$(digest <writer/Writer.lean)
for root in validator/full-word validator/block/words strings/fixed; do
    printf 'problem' >"$root/problem.cnf"
    printf 'refutation' >"$root/refutation.lrat"
done
cnf=$(digest <strings/fixed/problem.cnf)
lrat=$(digest <strings/fixed/refutation.lrat)
binary=$(digest <image)
jq -n --slurpfile src source --arg cnf "$cnf" --arg lrat "$lrat" \
    '{source:$src[0],cnf_sha256:$cnf,lrat_sha256:$lrat}' >validator/block/utf8-block-source.json
jq -n --slurpfile src source --arg sha "$binary" --arg mod "$module" --arg cnf "$cnf" --arg lrat "$lrat" \
    '{image_sha256:$sha,signed:$src[0],theorem:"Norito.Release.Utf8Complete.validator",
      modules:{"Support.Mod":$mod},proof_directory:"proofs-example",
      evidence:{eight_byte_assembly:{cnf:$cnf,lrat:$lrat}}}' >public
jq -n --slurpfile src source --arg sha "$binary" --arg mod "$module" \
    --arg body "$(printf 'SPN!'|digest)" --arg receipt "$(digest <public)" \
    '{image_sha256:$sha,signed:$src[0],theorem:"Norito.Release.SpanWriter.verified",
      modules:{Writer:$mod},start:8192,machine_sha256:$body,byte_model_receipt_sha256:$receipt}' >span
jq -n --slurpfile src source --arg sha "$binary" --arg mod "$module" --arg pre "$(digest <prefix)" \
    --arg receipt "$(digest <public)" --arg writer "$(digest <span)" --arg cnf "$cnf" --arg lrat "$lrat" \
    '{image_sha256:$sha,signed:$src[0],modules:{Reader:$mod},entries:{get_prefix:{address:4096,machine_sha256:$pre}},
      validator_receipt_sha256:$receipt,span_writer_receipt_sha256:$writer,
      fixed_width_proof:{source:$mod,cnf:$cnf,lrat:$lrat}}' >reader
test "$("$bin" directory public)" = proofs-example
test "$("$bin" directory span)" = .
jq '.proof_directory="proofs-x/.."' public >bad
reject directory bad
printf ' { "z":18446744073709551615, "a":0 }' >wide
test "$("$bin" canonical wide)" = '{"a":0,"z":18446744073709551615}'
printf '{"key":0,"key":1}' >bad
reject canonical bad
"$bin" check-hash image "$binary" >/dev/null
reject check-hash image "$module"
# Derive the writer packet from the linked range, including LE words.
"$bin" writer-bind . validator >/dev/null
printf '{"imports":[[12288,"_memcpy"]]}' >linkage
printf '{"span":["mutation"]}' >tests
printf 'rows' >span-rows
printf 'path' >path
printf 'length' >length
"$bin" writer-input . span | jq -e '. == {pc:8192, code:[558780499], memcpy:12288,
    tests:["mutation"], rows:"rows", path:"path", length:"length"}' >/dev/null
for imports in '[]' '[[3,"_memcpy"]]' '[[4,"_memcpy"],[8,"_memcpy"]]'; do
    printf '{"imports":%s}' "$imports" >linkage
    reject writer-input . span
done
printf '{"fns":[null,null,{"name":{"name":"put_span"},"ensures":[1]}]}' >program
"$bin" writer-post . put_span | jq -e '. == {name:"put_span",ensures:[1]}' >/dev/null
reject writer-post . write_field
printf '[1]' >changed-post
reject writer-patch . put_span
printf '[2]' >changed-post
"$bin" writer-patch . put_span | jq -e '.fns[2].ensures==[2]' >/dev/null
printf 'SIGNED_POST' >positive
printf 'SIGNED' >negative
printf 'original' >post
printf 'changed' >changed-clause
test "$("$bin" writer-source . span)" = original
test "$("$bin" writer-control . span)" = changed
printf 'SIGNED SIGNED' >negative
reject writer-control . span
# The two interpreters see the same base, callee and changed word.
cp ids saved-ids
printf '{"text::write":1,"encoder::write_text":2}' >ids
printf '{}' >controls
"$bin" encoder-trace . write_text | jq -e '.base==8192 and .target==4096 and .code==[558780499]' >/dev/null
printf '{"controls":[{"pc":8192,"old":558780499,"new":1}]}' >write_text
"$bin" text-reference . original | jq -e '.routines[0].code==[558780499]' >/dev/null
"$bin" text-reference . 0 | jq -e '.routines[0].code==[1]' >/dev/null
reject text-reference . 1
for edit in '8192,2,1' '8192,558780499,558780499' '8194,558780499,1' '8196,558780499,1'; do
    IFS=, read -r pc old new <<<"$edit"
    printf '{"controls":[{"pc":%s,"old":%s,"new":%s}]}' "$pc" "$old" "$new" >write_text
    reject text-reference . 0
done
mv saved-ids ids
# Receipt bytes are consumed by the next verifier. Keys from the two
# encoder reports must interleave with the common archive fields.
printf '{"Writer":{}}' >objects
printf 'Writer' >stale
printf '{"caller_receipt_sha256":"a"}' >base
printf '{"entry":"b"}' >encoder
"$bin" encoder . writer >combined
jq -S . combined >ordered
cmp ordered combined
cp base encoder
reject encoder . writer
set -- bind . validator writer
"$bin" "$@" >observed
cmp prefix observed
# The archived string receipt is a file in the work area. Its proof
# directory is the last argument to bind.
mv strings string-archive
mv reader strings
"$bin" "$@" string-archive >observed
cmp prefix observed
reject "$@" string-archive extra
for f in public span image definitions writer/Writer.lean validator/block/MakotoPkg/Defs.lean; do
    cp "$f" saved
    printf ' ' >>"$f"
    case $f in
        span) ;; # Whitespace is irrelevant until a receipt pins the file hash.
        *) reject "$@" ;;
    esac
    reject "$@" string-archive
    mv saved "$f"
done
for f in validator/full-word/problem.cnf validator/block/words/refutation.lrat validator/block/Support/Mod.lean; do
    cp "$f" saved
    printf x >>"$f"
    reject "$@"
    mv saved "$f"
done
mkdir validator/Support
cp validator/block/Support/Mod.lean validator/Support/
reject "$@"
rm validator/Support/Mod.lean
for f in string-archive/Reader.lean string-archive/fixed/PrefixImage.lean string-archive/fixed/refutation.lrat; do
    cp "$f" saved
    printf x >>"$f"
    reject "$@" string-archive
    mv saved "$f"
done
cp ranges saved
for edit in '.[1][1]+=4' '.[0][2]+=4' '.+.'; do
    jq "$edit" saved >ranges
    reject "$@" string-archive
done
mv saved ranges
cp span saved
for edit in '.theorem="other"' '.signed.original="elsewhere"' '.byte_model_receipt_sha256=""'; do
    jq "$edit" saved >span
    reject "$@"
done
mv saved span
"$bin" "$@" >observed
cmp prefix observed
echo 'Checked signed dependencies, writer packets, controls, encoder receipts and assertion hashes'
