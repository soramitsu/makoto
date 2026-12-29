#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/${here##*/}
else
    bin=$1
fi
reject() {
    rc=0
    "$bin" "$@" >"$dir/got" 2>"$dir/err" || rc=$?
    test "$rc" = 1
    test ! -s "$dir/got"
}

fixtures=$here/../heap_monitor/fixtures
# The pinned digests are over the original observer's edited buffers in
# plan order. Check each file choice as well as the complete byte stream.
for profile in short full; do
    d=$dir/$profile
    mkdir "$d"
    gzip -dc "$fixtures/$profile.wire.gz" >"$d/heap.bin"
    gzip -dc "$fixtures/$profile.counts.gz" >"$d/heap-counts.bin"
    if [ "$profile" = short ]; then
        samples=2
        count=32
        digest=ad16997bca53205248c8823bd16227ccd37d65d2540260d0d7f06bcd670ee075
    else
        samples=20069980
        count=44
        digest=0c44ae3702cb893d556307ef96562786de5cca2686930aa45b2712a15f5a4017
    fi
    "$bin" stage "$d" "$d" "$samples" >/dev/null
    cmp "$d/data" "$d/heap.bin"
    cmp "$d/counts" "$d/heap-counts.bin"
    gzip -dc "$fixtures/$profile.request.gz" >"$d/request"
    dd if="$d/request" bs=8 count=1 2>/dev/null | cmp - "$d/sample"
    "$bin" edits "$d" "$fixtures/$profile.edits" >"$d/list"
    i=0
    while read -r left right; do
        if [ "$left" = data ]; then test "$right" = "$i"
        else test "$left" = "$i"; test "$right" = counts; fi
        cat "$d/$i" >>"$d/joined"
        i=$((i+1))
    done <"$d/list"
    test "$i" = "$count"
    echo "$digest  $d/joined" | shasum -a 256 -c - >/dev/null
    reject stage "$d" "$d" "$samples"
done
ln -s missing "$dir/heap.bin"
reject stage "$dir" "$dir" 2
grep -qx 'invalid heap snapshots' "$dir/err"
reject sample 18446744073709551616
reject sample -1
reject probe '2 2 1'
mkdir "$dir/bad"
cp "$d/data" "$d/counts" "$dir/bad/"
for row in 'data 7 0 1' 'counts 97' 'data 10 1' 'data 8 0 1 0 2 0 3' 'other 8'; do
    printf '%s\n' "$row" >"$dir/plan"
    reject edits "$dir/bad" "$dir/plan"
    test ! -e "$dir/bad/0"
done
printf '{"passed":2,"rejected":13}\n' >"$dir/live"
"$bin" report "$dir" build >"$dir/report"
cat >"$dir/expected" <<'REPORT'
{
  "live": {
    "passed": 2,
    "rejected": 13
  }
}
REPORT
cmp "$dir/expected" "$dir/report"
reject report "$dir" both
echo 'Checked the 32 short and 44 full heap edits, report and failure controls.'
