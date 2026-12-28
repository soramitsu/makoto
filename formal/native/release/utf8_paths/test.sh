#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$temp/"
    "${KAMOTSU:-kamotsu}" --package "$temp" build >&2
    bin=$temp/target/debug/utf8_paths
else
    bin=$1
fi

digest() {
    shasum -a 256 < "$1" | cut -d ' ' -f 1
}
reject() {
    if "$bin" "$@" > "$temp/out" 2> "$temp/error" || [ -s "$temp/out" ]; then
        echo 'Unexpected UTF-8 acceptance' >&2
        exit 1
    fi
    grep -Fxq 'invalid UTF-8 result check' "$temp/error"
}

"$bin" validators "$here/validators.json" > "$temp/check"
jq -e '. == {"simdutf8::valid_utf8":7,"payload::valid_utf8":2}' "$temp/check" > /dev/null
for change in '.functions[0].public=false' '.functions[1].ret="Word"' 'del(.functions[1])' \
              '.specs[39].name="scan"' '.functions[1].ensures[-1].origin="Inline"' \
              '.functions[0].ensures[-1].prop.kind.Binary[2].kind.Call[1][1].kind.Lift.kind.Local=2'; do
    jq "$change" "$here/validators.json" > "$temp/bad"
    reject validators "$temp/bad"
done
xxd -r -p "$here/words.hex" > "$temp/body"
test "$(digest "$temp/body")" = 2ec0fc812763a2d629e05aefe9896ef29d592be1187cfd13b8e7d28466b89b7c
"$bin" words "$here/words.json" "$temp/body" > "$temp/check"
jq -e '. == [["initial history","inclusive start bound"],
    [["empty return",56,1384120320],["rejected return",1308,1384120352],
     ["nonempty skip branch",52,1409291393],["ordered range check",36,1409286530]]]' "$temp/check" > /dev/null
for change in '.requires[0].prop.kind.Binary[1].kind.Binary[0]="Lt"' '.ensures=[]' \
              '.specs[34].name="accepts"' '.requires+=.requires' \
              '.ensures[0].prop.kind.Binary[2].kind.Binary[2].kind.Call[1][3].kind.Int="1"' \
              '.ensures[0].prop.kind.Binary[1].kind.Binary[2].kind.Binary[1].kind.Lift.kind.Local=1'; do
    jq "$change" "$here/words.json" > "$temp/bad"
    reject words "$temp/bad" "$temp/body"
done
head -c 1311 "$temp/body" > "$temp/bad"
reject words "$here/words.json" "$temp/bad"

# Recreate raw observations of the independent instruction evaluator.
# The optional third column increments the final register byte.
awk '{ for(i=0;i<$1;i++) if (NF==2) print $2; else printf "%s%02x\n",$2,$3+i }' \
    "$here/observations.txt" | xxd -r -p > "$temp/rows"
test "$(digest "$temp/rows")" = 7dad02edcf51348fb0273a4a4ede65bb7e9500583e1a5096d4476e0916020eea
"$bin" samples > "$temp/samples"
test "$(digest "$temp/samples")" = 535dbee1974ce89433b4213439d5240bf00490f6d0cf2c26a13db8e79234b148
"$bin" rows "$temp/rows" > "$temp/tables"
test "$(digest "$temp/tables")" = b87e4368c947d92036a4cde58c7dff0a429b550a9d072a7a193a0a51b880c96f

edit() {
    cp "$temp/rows" "$temp/bad"
    printf '%s' "$2" | xxd -r -p | dd of="$temp/bad" bs=1 seek="$1" conv=notrunc 2>/dev/null
}
# Cursor and remaining count, loop exit, count-dependent classification.
for mutation in 50:00 51:01 45874:00 45875:01 45872:f403 46896:1804; do
    edit "${mutation%:*}" "${mutation#*:}"
    reject rows "$temp/bad"
done
# A different second-byte classification must change the emitted Lean table.
edit 19248 1804
"$bin" rows "$temp/bad" > "$temp/altered"
test "$(digest "$temp/altered")" = daa8bb24a324128b7bd9254927275afacbf17032a60b9a322434efce3b94ba9d
echo 'Matched both public contracts, private controls and 17,664 scalar observations'
if [ "${UTF8_CHECK_LEAN:-0}" = 1 ]; then
    cd "$temp"
    # The generated table definitions refer only to Nat, Bool and List.
    sed '1s/^import MakotoPkg.Defs$/import Lean/' tables > Utf8ScalarRows.lean
    lean -j1 -DwarningAsError=true -o Utf8ScalarRows.olean Utf8ScalarRows.lean
    echo 'Lean accepted the standalone table definitions'
fi
