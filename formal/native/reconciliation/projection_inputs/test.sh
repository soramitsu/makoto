#!/bin/sh
# This test needs two small, independent adapter fixtures. Set MEASURED_RUN
# to a measured delta-run directory to identify its sources too.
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

# The measured archive is optional. These checks cover its refusals.
mkdir "$dir/run"
for name in main.rs oracles.rs timing.rs kernel.c selfcheck.rs; do printf 'x\n' >"$dir/run/$name"; done
for stage in boundary allocation bridge lifetime; do
    reject sources "$stage" "$dir/run"
    grep -Fxq 'changed projection source selfcheck.rs' "$dir/error"
done
reject sources unknown "$dir/run"
rm "$dir/run/selfcheck.rs"
ln -s main.rs "$dir/run/selfcheck.rs"
reject sources boundary "$dir/run"
grep -Fxq 'missing or indirect projection input selfcheck.rs' "$dir/error"
if [ "${MEASURED_RUN:+set}" ]; then
    "$bin" sources boundary "$MEASURED_RUN" | grep -Fq '"projection_run.rs":"e02198e697f51dce3f18809687f54bd0171724b72156169ba0fd36c77e8fabb7"'
fi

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
echo 'Checked changed and indirect sources, both BL directions, refusal counts and report summaries.'
