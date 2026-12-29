#!/bin/sh
# Check the independent receipt model against pinned Rust interpreter output.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/seed_words
else
    bin=$1
fi
digest() {
    if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -c1-64
    else shasum -a 256 "$1" | cut -c1-64
    fi
}

reject() {
    reason=$1
    shift
    if "$bin" "$@" >"$dir/out" 2>"$dir/error"; then
        echo "accepted a change to $reason" >&2
        exit 1
    fi
    grep -Fxq "$reason" "$dir/error"
    test ! -s "$dir/out"
}

# Extracted instructions and literals. Verification against the measured
# executable, including its fixups and identity, runs in the archive host.
base64 -d <"$here/words.b64" >"$dir/words"
base64 -d <"$here/sample.gz.b64" | gzip -dc >"$dir/sample"
test "$(digest "$dir/sample")" = 16257faa6fc6a05b8dbb1212de5f09105a259cbed01a18421c83f429c285d7da
"$bin" inputs "$dir/words" "$here/../seed_probe.rs" >"$dir/copy"
cmp "$dir/copy" "$dir/words"
reject "different local interpreter" inputs "$dir/words" "$dir/sample"
printf '\000' | dd of="$dir/copy" bs=1 seek=0 conv=notrunc 2>/dev/null
reject "wrong generator code" inputs "$dir/copy" "$here/../seed_probe.rs"
cp "$dir/words" "$dir/copy"
printf '\000' | dd of="$dir/copy" bs=1 seek=532 conv=notrunc 2>/dev/null
reject "wrong generator literals" edits "$dir/copy"
"$bin" edits "$dir/words" >"$dir/changes"
test "$(digest "$dir/changes")" = 7d2797f81b5384d09b627ca134fa60dcc8c1a24e33e2730f06c0a1bfdc956c2a
reject "wrong generator image" measure "$dir/words"
i=0
while test "$i" -lt 17; do
    "$bin" edit "$dir/words" "$i" >"$dir/changed"
    jq -r --argjson i "$i" '.[$i][2][]' "$dir/changes" >"$dir/expected"
    od -An -v -tu1 "$dir/changed" | awk '{for(i=1;i<=NF;i++)print $i}' >"$dir/got"
    cmp "$dir/expected" "$dir/got"
    i=$((i+1))
done
printf 'output cursor\n' >"$dir/fault"
test "$("$bin" diagnostic "$dir/words" 13 "$dir/fault" "$dir/sample")" = true
if "$bin" diagnostic "$dir/words" 14 "$dir/fault" "$dir/sample"; then exit 1; fi
if "$bin" mismatch "$dir/words" 0 "$dir/sample" "$dir/sample"; then exit 1; fi

"$bin" sample "$dir/sample" | grep -qx true
test "$("$bin" difference "$dir/sample" "$dir/sample")" = null
cp "$dir/sample" "$dir/bad"
printf '\377' | dd of="$dir/bad" bs=1 seek=10751 conv=notrunc 2>/dev/null
reject "generator state at row 63" sample "$dir/bad"
test "$("$bin" difference "$dir/sample" "$dir/bad")" = 63
printf '\377' | dd of="$dir/bad" bs=1 seek=1162 conv=notrunc 2>/dev/null
reject "receipt bytes at row 6" sample "$dir/bad"
test "$("$bin" difference "$dir/sample" "$dir/bad")" = 6
test "$("$bin" mismatch "$dir/words" 10 "$dir/bad" "$dir/sample")" = true
if "$bin" mismatch "$dir/words" 5 "$dir/bad" "$dir/sample"; then exit 1; fi

"$bin" report >"$dir/report"
cmp "$dir/report" "$here/report.json"
"$bin" check "$dir/report" | grep -qx true
"$bin" summary-controls "$dir/report" >"$dir/summary"
grep -qx 'Checked 1000000 receipts and states, 60340253 instructions, 17 instruction and table edits' "$dir/summary"
grep -qx 'Rejected 19 report changes' "$dir/summary"
cp "$dir/report" "$dir/extra"
printf ' ' >>"$dir/extra"
if "$bin" summary "$dir/extra"; then exit 1; fi
test "$("$bin" controls "$dir/report")" = \
    '["code_sha256","cursor","decisions","draws","execution_edits","exit","final_state","image_sha256","instructions","interpreter_sha256","receipts_sha256","remaining","rows","seed","stack_sha256","states_sha256","sums","visits","words"]'
sed 's/"remaining": 0/"remaining": false/' "$dir/report" >"$dir/bad"
reject "changed generator report" check "$dir/bad"

# Exercise the real source files with one stand-in word at the image
# template substitution point. The archive reader uses all 133 words.
mkdir "$dir/modules"
for src in "$here"/../Seed[[:upper:]]*.lean; do cp "$src" "$dir/modules/"; done
sed 's/@WORDS@/[0xaa0003f6]/' "$here/../SeedImage.lean.in" >"$dir/modules/SeedImage.lean"
for src in "$dir/modules/"*.lean; do
    name=${src##*/}
    jq -n --arg name "${name%.lean}" --rawfile source "$src" '{($name):$source}'
done | jq -s 'add' >"$dir/sources"
printf 'div3 [propext]\ndiv5\ndiv10\n' >"$dir/log"
"$bin" reader "$dir/sources" "$dir/log" >"$dir/changes"
test "$(digest "$dir/changes")" = 2315d805852914e3d80b1e6c4c5ba6565f3019e866b1f448f70aa31cbbad7cda
echo 'seed generator: 1,000,000 receipts and states, 17 execution edits, 19 report edits and 20 reader edits passed'
