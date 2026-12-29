#!/bin/sh
# Replay the small Z3 translator output and CPU observations without a solver.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/adaptive_checks
else
    bin=$(CDPATH="" cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
digest() {
    if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -c1-64
    else shasum -a 256 "$1" | cut -c1-64
    fi
}

cd "$dir"
reject() {
    if "$bin" check "$2" "$3" >out 2>error; then
        echo 'accepted altered adaptive observation' >&2
        exit 1
    fi
    test ! -s out
    grep -Fxq "$1" error
}

"$bin" requests >requests
test "$(digest requests)" = 90ba3590f2c28bd09bb3adcc9c0c5ddf606369c511fe21a67f4899719824bac6
data=$here/circuit.json
events=$here/observed.json
"$bin" check "$events" "$data" >out
test "$(cat out)" = '{"gate_assignments":64,"word_pairs":256,"word_outputs":20,"selector_changes":4,"wsp_masks":31}'

# A bad literal must still fail in a clause whose first term is true.
# Also change a signed gate, an output, and the declared variable count.
bad='incorrect adaptive circuit'
for edit in 's/\[1\],\[2,6,-10\]/[1,111],[2,6,-10]/' 's/\[-2,-4\],\[-3,-4\]/[2,-4],[-3,-4]/' \
            's/\[10,13,18,23\]/[-10,13,18,23]/' 's/"count":110/"count":111/'; do
    sed "$edit" "$data" >altered
    reject "$bad" "$events" altered
done

# Compare exact compact observations. sed can add a newline at EOF.
for edit in 's/\[true,-1\]/[true,0]/' 's/unsupported WSP destination/accepted/' \
            's/\[6,false,true,0\]/[6,true,true,0]/' 's/different vector count/accepted/'; do
    sed "$edit" "$events" | tr -d '\n' >altered
    reject 'unexpected adaptive checker observation' altered "$data"
done
echo 'Checked 64 gate assignments, 256 word pairs and 73 observations.'
