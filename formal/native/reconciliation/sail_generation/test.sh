#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    mkdir -p "$work/check/src"
    cp "$here/Kamotsu.toml" "$work/check/"
    cp "$here/tree_check.mkt" "$work/check/src/main.mkt"
    "${KAMOTSU:-kamotsu}" --package "$work/check" build >&2
    tree=$work/check/target/debug/sail_generation
    mkdir -p "$work/data/a" "$work/data/b"
    printf 'value' >"$work/data/a/one name"
    printf 'a/one name\000' >"$work/want"
    "$tree" "$work/data" 3 1 >"$work/got"
    cmp "$work/want" "$work/got"
    refuse_tree() {
        rc=0
        "$tree" "$work/data" "$@" >"$work/got" || rc=$?
        test "$rc" = 1 && test ! -s "$work/got"
    }
    refuse_tree 3 0
    refuse_tree 2 1
    ln -s a "$work/data/link"
    refuse_tree 12 10
    rm "$work/data/link"
    mkfifo "$work/data/pipe"
    refuse_tree 12 10
    cp -R "$here/src" "$here/Kamotsu.toml" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    SAIL_GENERATION=$work/target/debug/sail_generation
else
    SAIL_GENERATION=$(CDPATH='' cd -- "$(dirname "$1")" && pwd -P)/$(basename "$1")
fi
export SAIL_GENERATION
refuse() {
    rc=0
    "$SAIL_GENERATION" "$@" >"$work/partial" 2>"$work/log" || rc=$?
    test "$rc" = 1
    test ! -s "$work/partial"
    grep -q 'invalid or changed Sail' "$work/log"
}
# Hash without text conversion. Do not follow links to other inputs.
: >"$work/hash-input"
for variant in empty binary; do
    if [ "$variant" = binary ]; then printf '\000\377a\r\n' >"$work/hash-input"; fi
    expected=$(shasum -a 256 "$work/hash-input" | cut -d' ' -f1)
    test "$("$SAIL_GENERATION" hash "$work/hash-input")" = "$expected"
done
ln -s hash-input "$work/linked"
refuse hash "$work/linked"
refuse hash "$work"

# Numeric keys were sorted before encoding. Preserve their order and escapes.
printf '%s' '{"2":[],"10":["\u03bb",{}]}' >"$work/ordered"
cat >"$work/report.want" <<'EOF'
{
  "2": [],
  "10": [
    "\u03bb",
    {}
  ]
}
EOF
expected=$(shasum -a 256 "$work/report.want" | cut -d' ' -f1)
test "$("$SAIL_GENERATION" report "$work/ordered" "$work/report")" = "$expected"
cmp "$work/report.want" "$work/report"
printf '{}' >"$work/ordered"
refuse report "$work/ordered" "$work/report"
cmp "$work/report.want" "$work/report"
for bad in '{"a":[0,]}' '{"a":0,"a":1}' '{}{}'; do
    printf '%s' "$bad" >"$work/ordered"
    refuse report "$work/ordered" "$work/not-created"
    test ! -e "$work/not-created"
done
printf '\343\200\200Sail 0.19.0  test\r\nnext\t\302\240' >"$work/reply"
printf 'Sail 0.19.0  test\nnext' >"$work/want"
"$SAIL_GENERATION" reply "$work" >"$work/got"
cmp "$work/want" "$work/got"
printf '\377' >"$work/reply"
refuse reply "$work"
# Twelve file names, each individually delimited. A space stays inside
# the file name. Neither a prefix nor an extra path is accepted.
printf 'binary\n' >"$work/tool name"
: >"$work/tools"
for _ in 1 2 3 4 5 6 7 8 9 10 11; do printf '%s\000' "$work/tool name" >>"$work/tools"; done
refuse tools "$work"
printf '%s\000' "$work/tool name" >>"$work/tools"
"$SAIL_GENERATION" tools "$work" >"$work/table"
pin=$(shasum -a 256 "$work/tool name" | cut -d' ' -f1)
test "$(grep -o "$pin" "$work/table" | wc -l)" -eq 12
printf '%s\000' "$work/tool name" >>"$work/tools"
refuse tools "$work"
refuse inputs "$work" "$work"
test ! -e "$work/inputs.json"
refuse generation "$work" "$work"
test ! -e "$work/generation.json"
echo 'Checked tool path boundaries and refused missing report inputs.'
if [ -z "${MAKOTO_ARM94:-}" ] || [ -z "${MAKOTO_SAIL019:-}" ]; then exit 0; fi
mkdir "$work/plugins"
for kind in c coq doc latex lean lem ocaml output smt sv; do
    printf '%s\n' "$kind" >"$work/plugins/sail_plugin_$kind.cmxs"
done
cp "$here/fixtures/compiler.sh" "$work/compiler"
cp "$here/fixtures/solver.sh" "$work/solver"
chmod +x "$work/compiler" "$work/solver"
launch() {
    sh "$here/../regenerate_sail.sh" --sail "$work/compiler" --plugins "$work/plugins" \
        --z3 "$work/solver" --arm "$MAKOTO_ARM94" --release "$MAKOTO_SAIL019" "$@"
}
# These are the original builder's reports for these two fixture programs.
for profile in fixed no-fold; do
    target="$work/run $profile"
    if [ "$profile" = fixed ]; then
        expected=b164299a565d6011c5def79f34e7b89cdc64e8a1a790b096f9d0ce69b914785c
        launch --out "$target"
    else
        expected=6377fc6d0b19d9e4e48a93d6b65fcbd55e748e3335cb67bd366f54c00bf5c623
        launch --out "$target" --no-constant-fold
    fi
    test "$(shasum -a 256 "$target/generation.json" | cut -d' ' -f1)" = "$expected"
done
if launch --out "$target" >"$work/partial" 2>"$work/log"; then exit 1; fi
test ! -s "$work/partial"
cat >>"$work/compiler" <<'EDIT'
echo extra >> "$SAIL_DIR/lib/sail.c"
EDIT
if launch --out "$work/edited" >"$work/partial" 2>"$work/log"; then exit 1; fi
grep -q 'invalid or changed Sail' "$work/log"
test -f "$work/edited/build.log"
test ! -e "$work/edited/generation.json"
echo 'Matched both original fixture reports and refused reuse and a changed library.'
