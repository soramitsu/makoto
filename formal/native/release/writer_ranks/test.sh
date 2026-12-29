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
printf junk >>public.bin
reject public public.bin empty
echo 'Checked 12 public writers, 4 protected fixtures and 16 refusals.'
