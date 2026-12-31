#!/bin/sh
# Exercise the repository's chrono tests, examples and binary harness.
# The deterministic case generator and both library builds run offline.
set -eu
export LC_ALL=C
if [ "$#" != 0 ]; then echo "usage: $0" >&2; exit 2; fi
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
repo=$(CDPATH='' cd "$here/../.." && pwd -P)
bin=${BIN:-"$repo/target/toolchain"}
pkg=$bin/makoto-package
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-chrono.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM

snapshot() {
    src=$repo/libraries/$1
    dest=$work/$1
    for part in "$src" "$src/Kamotsu.toml" "$src/src"; do [ ! -L "$part" ]; done
    mkdir -p "$dest"
    cp -R "$src/Kamotsu.toml" "$src/src" "$dest/"
    "$pkg" freeze "$dest" "$work/$2.lock"
    [ "$(cat "$work/$2.lock")" = "makoto-seed/1 sha256:$3" ]
    "$pkg" locked "$dest" "$work/$2.lock" > "$work/$2.input"
}
snapshot chrono library e7de51ee6f27bb8e5e13776c8f53e835c5593a34a15c1de8018b0aad76815ef3
snapshot chrono/conformance harness 759878af13a797b0e3349f662549efb81e6d46330fe0c3f7ad70a570bce6fc39
[ "$(grep -c '^#\[test\]' "$work/library.input")" -eq 4 ]
for mode in seed checked; do
    dir=$work/$mode
    mkdir "$dir" "$dir/input" "$dir/output"
    compiler=$bin/makoto-$mode
    "$compiler" < "$work/library.input" > "$dir/tests.c"
    if [ "$mode" = checked ]; then
        [ "$(grep -c '^m_bool admitted=1;' "$dir/tests.c")" -eq 163 ]
    fi
    "${CC:-cc}" -std=c11 -O2 -Werror=return-type -DMAKOTO_TEST "$dir/tests.c" -o "$dir/tests"
    "$dir/tests" </dev/null
    "$compiler" < "$here/chrono.mkt" > "$dir/generate.c"
    "${CC:-cc}" -std=c11 -O2 -Werror=return-type "$dir/generate.c" -o "$dir/generate"
    "$dir/generate" > "$dir/input/records"
    "$pkg" verify-tree "$dir/input" 7ef361058f7c5d090179e98b587660238d9556a70ec3fcf8f4e435d115eab3b1 > /dev/null
    "$compiler" < "$work/harness.input" > "$dir/harness.c"
    "${CC:-cc}" -std=c11 -O2 -Werror=return-type "$dir/harness.c" -o "$dir/harness"
    "$dir/harness" < "$dir/input/records" > "$dir/output/lines"
    [ "$(wc -l < "$dir/output/lines")" -eq 146132 ]
    # Expected lines are the repository's compare.py model_day, model_instant,
    # model_text and model_delta for the generator's records, each followed by LF.
    "$pkg" verify-tree "$dir/output" 66d4a6587c5bd7a90e8f8847eba591588eba3e463e40849373cdfa5f419617aa > /dev/null
    echo "$mode passed four chrono tests and matched 146132 conformance records"
done
cmp "$work/seed/output/lines" "$work/checked/output/lines"
echo 'checked also ran all 163 chrono examples'
