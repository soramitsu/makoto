#!/bin/sh
# The small observation tests the renderer independently of Lean.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    bin=$tmp/target/debug/writer_ranks
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$tmp"
: >empty
printf 'def x := 4' >extra
render() {
    "$bin" "$1" "$2" "$here/Image.lean.inc" "$3"
}
reject() {
    rc=0
    render "$@" >bad 2>errors || rc=$?
    test "$rc" = 1
    test ! -s bad
    grep -q 'invalid writer paths' errors
}
for name in public guard; do
    cp "$here/synthetic/$name.json" "$name"
    xxd -r -p "$here/synthetic/$name.hex" > "$name.bin"
done
render public public.bin empty >public.out
test "$(shasum -a 256 public.out | cut -d' ' -f1)" = 3b078369d9b35aecce4b962b000fa5a80ac9b7813a560b88441baedfad3e457b
jq -e '.[3] == 55 and (.[2]|length)==14 and .[1][0].instruction_budget==70 and
       (.[2]|map(.kind)|index("B") != null)' public.out >/dev/null
render guard guard.bin extra >guard.out
test "$(shasum -a 256 guard.out | cut -d' ' -f1)" = 52fca40545d6adbdf305572ff14702f72a9af8184e9df7201807e569d919b877
jq -e '(.[1]|length)==4 and (.[0]|contains("def x := 4"))' guard.out >/dev/null
for change in '.bulk[0][1]+=4' '.bulk[1][0]-=4' '.probes=[4096]' '.imports=[8192]' \
    '.order[1]=0' '.entries[0][1]-=1' 'del(.entries[1])' '.starts|=reverse' '.utf+=4'
do
    jq "$change" public >changed
    reject changed public.bin empty
done
# Reach a cycle, redirect a branch, drop a required call or take a
# conditional edge into a different body.
for change in '1s/1f2003d5/00000014/' '1s/ff030094/00000094/' \
    '1s/fe030094/1f2003d5/' '3s/40000054/00020054/'
do
    sed "$change" "$here/synthetic/public.hex" | xxd -r -p >edited
    reject public edited empty
done
sed '1s/61000054/60000054/' "$here/synthetic/guard.hex" | xxd -r -p >edited
reject guard edited extra
jq 'del(.guards[1])' guard >changed
reject changed guard.bin extra

# Bind the synthetic image through the same Core ordinal, file extent and
# external report lookups as the linked proof. The three callees are
# present outside the writer region. They do not contribute writer words.
mkdir release
cp public.bin release/image
printf '123456789012' >>release/image
digest=$(shasum -a 256 <release/image|cut -d' ' -f1)
jq '.entries+[[8192,4,"payload::put_span"],[8448,4,"text::write"],[8704,4,"simdutf8::valid_utf8"]]' public >all
jq '{fns:map(.[2]|split("::")|{name:{module:.[0],name:.[1]}})}' all >release/core
jq '. as $all|[range(0;length) as $i|[$i,$all[$i][0],($all[:$i]|map(.[1])|add//0),$all[$i][1]]]' all >release/ranges
jq '{functions:map(.[1:])}' release/ranges >release/index
echo '{"imports":[],"probes":[]}' >release/links
printf '{"image_sha256":"%s","entries":{"payload::put_span":{"pc":8192,"instruction_bound_including_ret":33},"text::write":{"pc":8448,"instruction_bound_including_ret":18446744073709551619}}}' \
    "$digest" >release/bulk-progress.json
printf '{"image_sha256":"%s","name":"simdutf8::valid_utf8","start":8704}' "$digest" >release/utf8-complete.json
printf '{"image_sha256":"%s"}' "$digest" >release/acyclic-progress.json
"$bin" --prepare "$tmp/release" >release/request
cmp public.bin release/code
render release/request release/code release/extra >release/rank
cmp public.out release/rank
jq -jr '.[0]' release/rank >release/WriterImage.lean
cp "$here/../writer_progress.lean.inc" release/WriterComplete.lean
publish() {
    "$bin" --publish "$tmp/release" "$tmp/release" "$here/../writer_progress.lean.inc"
}
publish >receipt
jq -e --arg image "$digest" '.image_sha256==$image and (.entries|length)==12 and
    (.handoffs|length)==14 and .concrete_caller_words==55' receipt >/dev/null
printf ' ' >>release/WriterImage.lean
if publish >bad 2>errors || [ -s bad ]; then exit 1; fi
echo '{"image_sha256":"other"}' >release/acyclic-progress.json
if "$bin" --prepare "$tmp/release" >bad 2>errors || [ -s bad ]; then exit 1; fi
grep -q 'acyclic-progress.json checked a different linked candidate' errors

set -- --options --writers --image image --core core --out 'path with spaces' --control control \
    --bulk bulk --acyclic acyclic --utf8 utf8 --vector vector --scalar scalar
"$bin" "$@" >received
printf '%s\0' image core 'path with spaces' control bulk acyclic utf8 vector scalar >expected
cmp received expected
if "$bin" "$@" --normal guards >bad 2>errors || [ -s bad ]; then exit 1; fi
grep -q 'guarded writers require' errors
"$bin" "$@" --normal guards --reload reload --unit=unit >received
printf '%s\0' guards reload unit >>expected
cmp received expected

printf junk >>public.bin
reject public public.bin empty
echo 'Checked 12 public writers, 4 protected fixtures and 19 refusals.'
