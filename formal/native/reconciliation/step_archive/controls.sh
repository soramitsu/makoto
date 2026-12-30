#!/bin/sh
# Build the same descriptor observations for the archive and execution tests.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
bin=$1
tmp=$2
cd "$tmp"
src="$tmp/my archive"
mkdir "$src"
for name in opening.bin steps.log heap.bin heap-counts.bin instructions.bin control.bin; do
    printf a >"$src/$name"
done
i=0
while [ "$i" -lt 33 ]; do
    mkdir "$src/$i"
    for name in out pc.bin memory.bin; do
        printf '%b' "\\0$(printf '%03o' "$i")" >"$src/$i/$name"
    done
    i=$((i+1))
done
"$bin" freeze "$src" copy >manifest
diff -r "$src" copy
printf replacement >"$src/instructions.bin"
jq -e --rawfile copy copy/instructions.bin --slurpfile archive "$here/../step_controls/fixtures/archive.json" \
    '[length,$copy,.["32/out"].sha256] == $archive[0][0:3] and all(.[]; .bytes == 1)' manifest >/dev/null

reject() {
    message=$1
    shift
    status=0
    "$bin" "$@" >stdout 2>stderr || status=$?
    test "$status" = 1
    test ! -s stdout
    test "$(cat stderr)" = "$message"
    jq -Rs 'rtrimstr("\n")' stderr >>refusals
}
reject FileExistsError freeze "$src" copy
touch "$src/8/extra"
reject 'unexpected proof data' freeze "$src" extra
rm "$src/8/extra"
mv "$src/heap-counts.bin" counts
reject 'unexpected proof data' freeze "$src" missing
mv counts "$src/heap-counts.bin"
ln -s "$src" link
reject OSError freeze "$tmp/link" bad-root
mv "$src/2" moved
ln -s "$tmp/moved" "$src/2"
reject OSError freeze "$src" bad-part
rm "$src/2"
mv moved "$src/2"
target=$src/instructions.bin
rm "$target"
mkfifo "$target"
reject 'invalid instructions.bin' freeze "$src" pipe
rm "$target"
ln -s "$src/control.bin" "$target"
reject 'invalid instructions.bin' freeze "$src" symbolic
rm "$target"
touch "$target"
reject 'invalid instructions.bin' freeze "$src" empty
dd if=/dev/zero of="$target" bs=1 count=1 seek=2147483648 2>/dev/null
reject 'invalid instructions.bin' freeze "$src" too-big
"$bin" inspect "$src/control.bin" >stamp
printf a >replacement
mv replacement "$src/control.bin"
reject 'changed control.bin' control "$src/control.bin" dest stamp
test ! -e dest
jq -se --slurpfile archive "$here/../step_controls/fixtures/archive.json" \
    '. == $archive[0][3][0:10]' refusals >/dev/null
