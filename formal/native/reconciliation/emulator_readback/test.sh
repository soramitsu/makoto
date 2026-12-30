#!/bin/sh
# The callback grammar is checked independently by EmulatorCallbacks.lean.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin="$dir/target/debug/emulator_readback"
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$dir"
template=$here/EmulatorReadback.lean.in
model=$here/fixtures/model.c
reject() {
    rc=0
    "$bin" "$@" >out 2>err || rc=$?
    test "$rc" = 1 && test ! -s out && test -s err || exit 1
}
echo "\$target_set emulator c ocaml interpreter systemverilog" >common
cat >outcomes <<'EOF'
outcome sail_translation_start : 'trans_start -> unit
with 'trans_start : Type = {
  impl emulator(_) = ()
}
outcome sail_translation_end : 'trans_end -> unit
with 'trans_end : Type = {
  impl emulator(_) = ()
}
EOF
cat >interface <<'EOF'
instantiation sail_translation_start with
  'trans_start = TranslationStartInfo
function start_translation(tsi) = sail_translation_start(tsi)
instantiation sail_translation_end with
  'trans_end = AddressDescriptor
function end_translation(desc) = sail_translation_end(desc)
EOF
"$bin" project common outcomes interface "$model" >observations
"$bin" witness observations "$template" >generated.lean
test "$(shasum -a 256 observations | cut -d' ' -f1)" = 17cacb3bbbf090de13fb71550c3bf4b7c324c027723f46d35662aa89b24f76da
test "$(shasum -a 256 generated.lean | cut -d' ' -f1)" = 9746f4c02bbadd3d054bb6c0a5a553292e63f67968a26d7c0dbaf462ee92e4ec
for edit in 's/zgsz37/zgsz307/' 's/end_function_9/end_function_x/' 's/UNIT/42/' 's/zend_translation/zother/'; do
    sed "$edit" "$model" >other
    reject project common outcomes interface other
done
cat outcomes outcomes >repeated
reject project common repeated interface "$model"
sed 's/instantiation sail_translation_end with/instantiation sail_translation_end/' interface >other
reject project common outcomes other "$model"
for edit in 's/"UNIT"/"UNIT;"/' 's/"unit"/"1word"/' 's/"tsi"/"$"/' 's/"end":\[41,/"end":[true,/' 's/42,43,44/42,43,10000000000/'; do
    sed "$edit" observations >other
    reject witness other "$template"
done
# A different, syntactically valid name must remain visible to Lean.
sed 's/zgsz37/zgsz39999999999/' "$model" >other
"$bin" project common outcomes interface other >large
"$bin" witness large "$template" >changed.lean
grep -q '⟨9999999999,' changed.lean
grep -q '"zgsz39999999999"' changed.lean
