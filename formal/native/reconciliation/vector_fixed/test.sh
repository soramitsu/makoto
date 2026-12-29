#!/bin/sh
# Check FPToFixed arithmetic, instruction controls and all 17 edits.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/vector_fixed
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
    test "$(cat err)" = 'invalid FPToFixed source or binding'
}

cd "$dir"
f=$here/fixtures
gzip -dc "$f/generated.json.gz" >model
rt=$f/runtime.c
base=$f/v8_base.sail
prelude=$f/prelude.sail
stubs=$f/stubs.sail
config=$f/impdefs.sail
expect 506e97746f86aeb3412ece92cbcaa033bf5ad61a462bbb8e5d91d11bda4f510a functions
expect be640fc9ef63b5ca3b33f72d6eaf08e9a8eb0b1625896d22b2c923111bc21235 \
    bind model model "$rt" "$base" "$prelude" "$stubs" "$config"

printf '%s' 'RoundDown(a + 2.0 ^ negate(3) * b)' >operand
"$bin" expression operand >term
test "$(cat term)" = '["floor",["add","a",["mul",["pow","2.0",-3],"b"]]]'
for invalid in 'Real()' 'RoundDown(x' 'x / y' 'x + 1 junk'; do
    printf '%s' "$invalid" >operand
    reject expression operand
done
# A change of formatting is accepted separately but changes the
# evidence, so the two translation variants must not disagree on it.
sed 's/z_get_FPCRType_FIZ(void)/z_get_FPCRType_FIZ( void )/' model >renamed
"$bin" bind renamed renamed "$rt" "$base" "$prelude" "$stubs" "$config" >new
reject bind model renamed "$rt" "$base" "$prelude" "$stubs" "$config"
for change in \
    's/INT64_C(-14)/INT64_C(-13)/' \
    's/64 - 52/64 - 51/' \
    's/INT64_C(1000000)/INT64_C(100)/' \
    's/z_get_FPCRType_FZ16(/z_get_FPCRType_FZ(/' \
    's/gt_real(zerror/lt_real(zerror/' \
    's/zFPRounding_POSINF !=/zFPRounding_NEGINF !=/' \
    's/zFPExc_Inexact/zFPExc_InvalidOp/' \
    's/zFPType_QNaN/zFPType_SNaN/' \
    's/gt(zi,/lt(zi,/' \
    's/zsaturated = true/zsaturated = false/' \
    's/zcumulshadow\([a-z0-9]*\) + INT64_C(8)/zcumulshadow\1 + INT64_C(9)/' \
    's/zaccumulated_exceptions >> INT64_C(7)/zaccumulated_exceptions >> INT64_C(6)/' \
    's/zisbfloat16 = false/zisbfloat16 = true/'; do
    sed "$change" model >wrong
    reject bind wrong wrong "$rt" "$base" "$prelude" "$stubs" "$config"
done
for change in 's/mpz_fdiv_q/mpz_tdiv_q/' 's/pexp >>= 1/pexp >>= 2/' 's/i + start/i/'; do
    sed "$change" "$rt" >wrong
    reject bind model model wrong "$base" "$prelude" "$stubs" "$config"
done
sed 's/value_name \* 2.0/value_name + 2.0/' "$base" >wrong
reject bind model model "$rt" wrong "$prelude" "$stubs" "$config"
sed 's/return(true)/return(false)/' "$config" >wrong
reject bind model model "$rt" "$base" "$prelude" "$stubs" wrong
echo 'Verified conversion source bindings, policy agreement and refusal cases.'
