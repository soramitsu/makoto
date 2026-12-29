#!/bin/sh
# Exercise both independent readers and the 22 post-binding controls.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/dispatch_formals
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
    test "$(cat err)" = 'invalid decoder signature'
}

cd "$dir"

printf '%s' '["src/t.sail"]' >names
printf '%s' '{"G":[{"target":"zdecode_f"}]}' >tables
cat >input.sail <<'EOF'
val decode_f : bits(8) -> unit
function decode_f a = {
}
function clause __DecodeG ((pc, ([_, _] as __opcode)) if SEE < 1) = {
    SEE = 1;
    let a = Slice(__opcode, 4, 8);
    decode_f(a)
}
EOF
cat >model.c <<'EOF'
unit zdecode_f(uint64_t);
unit zdecode_f(uint64_t za)
{
  return UNIT;
}
EOF
cat >region <<'EOF'
  z__opcode = zmergez3var.ztup1;
  uint64_t ztemp;
  ztemp = (safe_rshift(UINT64_MAX, 64 - 8) & (z__opcode >> INT64_C(4)));
  zcbz322 = zdecode_f(ztemp);
EOF

# Reference hashes cover every declaration, operand name and slice.
expect 52c9f558becb8bdddd27b104a8d10223d83c72a1f4810cce6febecb58a03486b source names input.sail
expect 74a8627874592ec55d0b0715d862e4a90a96ef631ed9269d2ef1836f63aa1bdc target model.c tables region
for edit in 's/val decode_f/val decode_g/' 's/function decode_f/function decode_g/' \
            's/SEE </SEE <=/' 's/decode_f(a)/decode_f(a, a)/' 's/let a/let b/'; do
    sed "$edit" input.sail >wrong
    reject source names wrong
done
for edit in 's/ztemp);/zother);/' 's/zmergez3var.ztup1/zmergez3var.ztup2/' \
            's/zcbz3/xzcbz3/' 's/  uint64_t/x uint64_t/' 's/zdecode_f/zdecode_g/'; do
    sed "$edit" region >wrong
    reject target model.c tables wrong
done
sed 's/uint64_t za/unit zgsz30/;s/return UNIT/return zgsz30/' model.c >wrong
reject target wrong tables region

# The vector includes a unit dummy, a singleton, a z escape and a
# pair of disjoint equal-width fields. Check all 22 rejection reasons.
expect edd921970836833809cbd327771113549ebb32915f1078c5a44520ca7d839e4d controls "$here/cases.json"
expect b62aea949364500efe6bce199e231c147df6a4d4c38b0f5c29944948deec0f8a bind "$here/pair.json"
sed 's/zmzz/zmz/' "$here/pair.json" >wrong
reject bind wrong
sed 's/uint64_t/int64_t/' "$here/pair.json" >wrong
reject bind wrong
reject controls "$here/pair.json"
reject documents tables tables tables tables tables
echo 'Decoder signature readers, ordered bit slices and all 22 controls passed.'
