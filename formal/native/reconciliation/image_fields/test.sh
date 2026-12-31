#!/bin/sh
# Synthetic data only. Never launch the input images.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/image_fields
else
    bin=$(CDPATH="" cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$dir"
fixtures=$here/fixtures
for file in chain module short-module slice short tail; do
    gzip -dc "$fixtures/$file.gz" >"$file"
done
reject() {
    reason=$1
    shift
    if "$bin" "$@" >out 2>error; then
        echo "accepted invalid image data ($reason)" >&2
        exit 1
    fi
    test ! -s out
    grep -Fxq "$reason" error
}

# The profile and ad hoc signature can pass independently of the outer pin.
"$bin" verify chain >out
cmp "$fixtures/chain.json" out
"$bin" slice slice >out
cmp "$fixtures/slice.json" out
reject 'primary identity' audit "$here/links.sha256" 0 0 module chain chain
reject 'slice identity' slices "$here/links.sha256" slice slice slice slice slice slice slice slice
sed '1s/^b/a/' "$here/links.sha256" >changed
reject 'wrong link pins' audit changed 0 0 module chain chain
"$bin" mutations chain module >out
cmp "$fixtures/mutations.json" out

# Exercise the same driver and untrusted paths used by collectors. A
# complete synthetic link is valid on its own and fails the archive pin.
pins=$here/links.sha256
mkdir 'proof dir'
cp module 'proof dir/LinkedMachImage.lean'
reject 'primary identity' command "$pins" --proof='proof dir' --mutations \
    --image chain --replica chain --repeat=chain
reject 'primary identity' command "$pins" --image chain --repeat missing --proof 'proof dir' \
    --replica missing --replica missing --replica missing --replica missing \
    --replica missing --replica missing --replica missing
reject 'wrong link pins' command changed --proof 'proof dir' --image chain --repeat chain
reject 'wrong Rust baseline' baseline "$pins" chain chain
reject 'wrong Rust baseline' baseline "$pins" slices slice
"$bin" timing chain >snapshot
cmp chain snapshot
ln -s chain symlink
mkfifo fifo
dd if=/dev/zero of=large count=0 bs=1 seek=540673 2>/dev/null
: >empty
for file in symlink fifo 'proof dir' large empty missing; do
    reject 'file size or type' command "$pins" --image "$file" --repeat chain --proof 'proof dir'
done
for flag in --extra --replica --replica= --image-with-typo; do
    status=0
    "$bin" command "$pins" --image chain --repeat chain --proof 'proof dir' "$flag" \
        >out 2>error || status=$?
    test "$status" = 2 && test ! -s out
    grep -q 'usage:' error
done
"$bin" pins "$pins" >pairs
test "$(grep -o '"chain"' pairs | wc -l)" -eq 8
test "$(grep -o '"slices"' pairs | wc -l)" -eq 8
"$bin" signature 533056 301344 chain >expected
"$bin" caller 301344 chain >observed
cmp expected observed
"$bin" grouped 301344 chain >observed
cmp expected observed
reject 'signature extent' caller 301344 module
reject 'unexpected signature range' grouped 301344 module
reject 'CodeDirectory layout' grouped 238536 chain

# Recover every page and all three word lists from the complete grammar.
dd if=chain of=closure bs=4 skip=3104 count=281 2>/dev/null
dd if=chain of=adapter bs=4 skip=16995 count=77 2>/dev/null
dd if=chain of=batch bs=4 skip=70260 count=989 2>/dev/null
"$bin" source module chain closure adapter batch >out
cmp "$fixtures/module.json" out

# A short second page has two bytes. High zeroes are mandatory here,
# whereas instruction literals must be in shortest form.
printf '\001\002' >data
dd if=/dev/zero bs=4094 count=1 >>data 2>/dev/null
printf '\003\000' >>data
printf '\004\003\002\001' >closure
printf '\000\000\000\000' >adapter
printf '\377\377\377\377' >batch
"$bin" source short-module data closure adapter batch >out
cmp "$fixtures/short-module.json" out
edit() {
    sed "$1" short-module >modified
    reject "$2" source modified data closure adapter batch
}
edit 's/index < 1/index < 2/' 'Lean grammar or page index'
edit 's/0201/0102/' 'Lean page bytes'
edit 's/0x0003/0x03/' 'Lean page literal'
edit 's/else 0$/else 1/' 'Lean grammar or page index'
edit 's/0x1020304/0x4030201/' 'Lean instruction bytes'
edit 's/0x0]/0x00]/' 'Lean instruction literal'
edit 's/0xffffffff/0x100000000/' 'Lean instruction literal'
edit 's/4098/4097/' 'Lean grammar or page index'
cp short-module modified
printf '#eval 0\n' >>modified
reject 'Lean suffix' source modified data closure adapter batch

printf '\000\201\001\201\200\001' >stream
test "$("$bin" uleb stream)" = '[0,129,16385]'
: >stream
reject 'truncated stream' uleb stream
printf '\201' >stream
reject 'truncated stream' uleb stream
printf '\200\000' >stream
reject 'nonminimal ULEB' uleb stream
printf '\200\201\000' >stream
reject 'nonminimal ULEB' uleb stream
printf '\200\200\200\001' >stream
reject 'oversized ULEB' uleb stream
printf '\000\001a\000\005\002\000\007\000' >stream
test "$("$bin" exports stream)" = '[["61",7]]'
printf '\000\001a\000\000' >stream
reject 'export trie cycle or alias' exports stream
printf '\000\001a\000\006' >stream
reject 'truncated stream' exports stream
printf '\000\001a\000\005\002\001\007\000' >stream
reject 'unexpected export flags or duplicate' exports stream

"$bin" signature 441328 238536 short >out
cmp "$fixtures/short.json" out
reject 'CodeDirectory layout' signature 441328 301344 short
"$bin" signature 532672 301344 tail >out
cmp "$fixtures/tail.json" out
flip() {
    cp "$1" edited
    printf '%b' "\\0$3" | dd of=edited bs=1 seek="$2" conv=notrunc 2>/dev/null
    if [ "$1" = short ]; then reject "$4" signature 441328 238536 edited
    else reject "$4" signature 532672 301344 edited
    fi
}
flip short 0 001 'code slot 0'
flip short 441327 001 'code slot 107'
flip short 441420 001 'CodeDirectory layout'
flip short 444899 042 'code slot 107'
flip tail 0 001 'code slot 0'
flip tail 4095 001 'code slot 0'
flip tail 4096 001 'code slot 1'
flip tail 532671 276 'code slot 130'
flip tail 532672 373 'signature container'
flip tail 536979 206 'code slot 130'
flip tail 536983 001 'signature container'
echo 'Checked synthetic links, 132 Lean pages, 33 archive edits and short-page controls.'
