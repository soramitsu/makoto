#!/bin/sh
# This test needs the local projection sources and two small, independent
# adapter fixtures. The measured archive and pinned rustc are optional.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/projection_inputs
else
    bin=$1
fi

reject() {
    if "$bin" "$@" >"$dir/out" 2>"$dir/error"; then
        echo "accepted an invalid $1" >&2
        exit 1
    fi
    test ! -s "$dir/out"
}

bench=$here/../../../../crates/makoto-cgen/benchmarks/reconciliation
cp "$bench/projection.rs" "$dir/"
test "$("$bin" reserve "$dir" "$here")" = 8
cmp "$dir/failure.rs" "$here/failure.rs"
test "$(grep -c 'super::FAIL.load' "$dir/reserve.rs")" = 8
reject reserve "$dir" "$here"
rm "$dir/reserve.rs" "$dir/failure.rs"
printf ' ' >>"$dir/projection.rs"
reject reserve "$dir" "$here"
test ! -e "$dir/reserve.rs"
reject reference delta "$dir/projection.rs" "$bench"
printf '%s\n' '212428800 [27, 56, 72, 80, 6, 15, 0, 6]' >"$dir/actual"
test "$("$bin" cases "$dir/actual")" = true
printf '\n' >>"$dir/actual"
reject cases "$dir/actual"

check_call() {
    body=$(tr -d '\n' <"$here/../batch_adapter/fixtures/$1.hex")
    printf '[[%s,"%s"],[%s,""]]\n' "$2" "$body" "$3" >"$dir/code"
    test "$("$bin" code adapter "$dir/code")" = true
    reject code bridge "$dir/code"
    reject code observer "$dir/code"
    reject code lifetime "$dir/code"
    printf '[[%s,"%s"],[%s,""]]\n' "$2" "$body" "$(($3+4))" >"$dir/code"
    reject code adapter "$dir/code"
    printf '[[%s,"00%s"],[%s,""]]\n' "$2" "${body#??}" "$3" >"$dir/code"
    reject code adapter "$dir/code"
}
check_call after 4294968064 4294968372
check_call before 4294968068 4294968064

"$bin" summary allocation "$here/../reservation_words/allocation.json" >"$dir/summary"
printf 'Allocation cases 52\nInjected failures 32\n' | cmp - "$dir/summary"
printf '{"adapter":2464,"kernel":11328}' >"$dir/counts"
printf '["host","rustc"]' >"$dir/fields"
"$bin" labels "$dir/counts" "$dir/fields" >"$dir/labels"
test "$("$bin" summary bridge-controls "$dir/labels")" = "Code changes {'adapter': 2464, 'kernel': 11328} report changes 2"
reject summary lifetime "$dir/labels"
echo 'Checked eight reservation edits, both BL directions, refusal counts and report summaries.'
