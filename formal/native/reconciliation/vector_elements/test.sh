#!/bin/sh
# Rebuild both conversion packets on small, synthetic model excerpts.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/vector_elements
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi

expect() {
    hash=$1
    shift
    "$bin" "$@" >out
    if command -v sha256sum >/dev/null; then actual=$(sha256sum out | cut -c1-64)
    else actual=$(shasum -a 256 out | cut -c1-64)
    fi
    test "$actual" = "$hash"
}

reject() {
    if "$bin" "$@" >out 2>err; then exit 1; fi
    test ! -s out
    test "$(cat err)" = 'invalid conversion source, binding or inventory'
}

cd "$dir"
f=$here/fixtures
for name in helpers decoders packed-proof decoder-proof; do
    gzip -dc "$f/$name.json.gz" >"$name"
done
gzip -dc "$f/instrs64.sail.gz" >instrs
forms=$here/forms.lean.in
words=$here/words.lean.in
runtime=$f/runtime.c
builtins=$f/builtins.sail
base=$f/v8_base.sail
feature=$f/impdefs.sail
expect ce805f068881ea3b09cddc895065ec46352c2d08ba2b9a03d437f86f227e8228 plan elements
expect 5b71adbb7ce16feb2962f11f2622af0444e8e86ce23861772518bec7dc995be5 plan decoders
reject plan unknown

expect af9f31d748960b3b753d16dea4d41ec1ef2ca2e1090072af16dffa0fa5953c04 \
    packed-proof packed-proof helpers helpers "$runtime" "$forms" "$builtins"
sed 's/zghz31207/zghz31206/g' helpers >wrong
reject packed-proof packed-proof wrong wrong "$runtime" "$forms" "$builtins"
sed 's/zElem_set/zElem_get/' helpers >wrong
reject packed-proof packed-proof helpers wrong "$runtime" "$forms" "$builtins"
sed 's/mpz_clrbit/mpz_setbit/' "$runtime" >wrong
reject packed-proof packed-proof helpers helpers wrong "$forms" "$builtins"
sed 's/size <=/size </' "$builtins" >wrong
reject packed-proof packed-proof helpers helpers "$runtime" "$forms" wrong
sed 's/zghz3100/zghz3199/' packed-proof >wrong
reject packed-proof wrong helpers helpers "$runtime" "$forms" "$builtins"
reject packed-proof packed-proof helpers helpers "$runtime" "$words" "$builtins"

expect 90adbef9d58d6e3073d95bd05e7951e679d293a631a85c7e84bf599d5abdd5c9 \
    decoder-proof decoder-proof decoders decoders "$runtime" "$forms" "$words" instrs "$base" "$feature"
for change in 's/74b5d1e2/00000000/' 's/"positions":7/"positions":6/' \
              's/ConcreteVectorForms.lean/missing.lean/'; do
    sed "$change" decoder-proof >wrong
    reject decoder-proof wrong decoders decoders "$runtime" "$forms" "$words" instrs "$base" "$feature"
done
# Change a high pattern without changing the parent bindings.
sed 's/"word":1585039392/"word":1579272224/' decoder-proof >wrong
reject decoder-proof wrong decoders decoders "$runtime" "$forms" "$words" instrs "$base" "$feature"
sed 's/UInt(Rd)/UInt(Rn)/' instrs >wrong
reject decoder-proof decoder-proof decoders decoders "$runtime" "$forms" "$words" wrong "$base" "$feature"
sed 's/zFPRounding_NE/zFPRounding_Other/' decoders >wrong
reject decoder-proof decoder-proof decoders wrong "$runtime" "$forms" "$words" instrs "$base" "$feature"
sed 's/true/false/' "$feature" >wrong
reject decoder-proof decoder-proof decoders decoders "$runtime" "$forms" "$words" instrs "$base" wrong
sed 's/mpz_fdiv_q/mpz_cdiv_q/' "$runtime" >wrong
reject decoder-proof decoder-proof decoders decoders wrong "$forms" "$words" instrs "$base" "$feature"
reject decoder-proof decoder-proof decoders decoders "$runtime" "$forms" "$forms" instrs "$base" "$feature"
echo 'Verified element helpers, conversion decoder packets and refusal cases.'
