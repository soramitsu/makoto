#!/bin/sh
# Compare the emitted Lean text with the independent scalar renderer.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/scalar_rows
else
    bin=$(CDPATH="" cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
fixtures=$here/fixtures
if test -n "${LEAN_BIN:-}"; then LEAN_BIN=$(CDPATH="" cd -- "$LEAN_BIN" && pwd); fi
cd "$dir"
reject() {
    reason=$1
    shift
    rc=0
    "$bin" "$@" >out 2>err || rc=$?
    test "$rc" = 1
    test ! -s out
    test "$(cat err)" = "$reason"
}

digest() {
    if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -c1-64
    else shasum -a 256 "$1" | cut -c1-64
    fi
}

"$bin" "$fixtures/all.json" >all.lean
"$bin" "$fixtures/live.json" >live.lean
test "$(digest all.lean)" = 996b5e84d57953ebabcdbbc7a33aa2e070cb5d80c6cd1184c8dd8150e99bf75a
test "$(digest live.lean)" = 8baa519b6e69a8ac1e5d16a939e788206abd31a0f57e3b60c0bf50114e03cd47

bad() {
    printf '%s' "$1" >bad.json
    reject 'invalid scalar projection' bad.json
}
bad '[["bad\naxiom false",[],[]]]'
bad '[["f",[["x","zx","bits(4)","sbits"]],[]]]'
bad '[["f",[["x","zx","bits(-4)","uint64_t"]],[]]]'
bad '[["f",[],[["loop",0,1,3,1,[],[],[]]]]]'
bad '[["f",[],[["loop",0,0,3,-1,[],[],[]]]]]'
bad '[["f",[],[["read",0,"zPSTATE.zX"]]]]'
bad '[["f",[],[["read",true,"zPSTATE.zN"]]]]'
bad '[["f",[],[["write","zPSTATE.zN",["arg","1"]]]]]'
bad '[["f",[],[["call",0,"zX_set\naxiom false",[]]]]]'
bad '[["f",[],[["call",0,"assert",[["Min",0]]]]]]'
bad '[["f",[],[["call",0,"assert",[["update",0,1]]]]]]'
bad '[["f",[],[["call",0,"assert",["missing"]]]]]'
bad '[["f",[],[["branch",1,[]]]]]'
bad '[["f",[],[["unmodeled",0]]]]'
bad '[]trailing'
echo 'Checked 21 scalar targets, four execution examples and 15 malformed projections.'

if test -n "${LEAN_BIN:-}"; then
    export PATH="$LEAN_BIN:$PATH" LEAN_PATH="$PWD" LEAN_NUM_THREADS=1
    compile() {
        "$LEAN_BIN/lean" -j1 -s131072 -DwarningAsError=true -o "$1.olean" "$1.lean"
        "$LEAN_BIN/leanchecker" "$1"
    }
    for module in ConcreteScalarWords ConcreteScalarBank ConcreteScalarMachine \
                  ConcreteScalarEval ConcreteScalarFrame; do
        cp "$here/../$module.lean" .
        compile "$module"
    done
    for sample in all live; do
        cp "$sample.lean" ConcreteScalarRows.lean
        compile ConcreteScalarRows
    done
    sed 's/table.size = 4/table.size = 5/' live.lean >Wrong.lean
    if "$LEAN_BIN/lean" -j1 -s131072 Wrong.lean >wrong.log 2>&1; then exit 1; fi
    grep -q 'rfl' wrong.log
fi
