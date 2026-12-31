#!/bin/sh
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    reader=$work/target/debug/pending_writes
else
    reader=$(CDPATH='' cd "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$work"

"$reader" controls > controls.out
cmp "$here/controls.json" controls.out
"$reader" inventory "$here/example.ll" > inventory.out
cmp "$here/expected.json" inventory.out

# Equivalent GEP spelling and writes outside the reached suffixes.
sed 's/inbounds nuw/inbounds/;s/@global/@renamed/g' "$here/example.ll" > good.ll
"$reader" inventory good.ll > inventory.out
cmp "$here/expected.json" inventory.out

reject() {
    sed "$1" "$here/example.ll" > bad.ll
    rc=0
    "$reader" inventory bad.ll > output 2> errors || rc=$?
    if [ "$rc" -ne 1 ] || [ -s output ] || [ ! -s errors ]; then
        echo "accepted or crashed on $1" >&2
        exit 1
    fi
}
reject 's/i64, i64 }/i32, i64 }/'
reject 's/@throw_location/@current_exception/'
reject 's/kill_lbits(ptr noundef %5/kill_lbits(ptr noundef %6/'
reject 's/@undefined_sbits()/@undefined_sbits(i32 0)/'
reject 's/@undefined_sbits()/@write_mem()/'
reject 's/i8 0, i64 7/i8 0, i64 8/'
reject 's/getelementptr i8, ptr %0, i64 1/getelementptr i8, ptr %0, i64 2/'
reject 's/nuw %struct.Result, ptr %0/nuw %struct.Result, ptr %7/'
reject 's/store i64 0, ptr %3/store i64 0, ptr @global/'
reject 's/alloca %struct.Result/alloca %struct.Other/'
reject 's/align 8 %1, i32/align 8 %2, i32/'
reject 's/%3 to i1/%2 to i1/'
reject 's/br i1 %4/br i1 %3/'
reject 's/label %5, label %6/label %6, label %5/'
reject 's/label %7, label %8/label %7, label %100/'
reject '/store i8 0, ptr @have_exception/d'
reject 's/@model_main()/@root()/'
reject 's/store i64 9, ptr %2, align 8/fence seq_cst/'
echo 'Checked pending suffixes, result buffers, six issued controls and 18 changed listings.'
