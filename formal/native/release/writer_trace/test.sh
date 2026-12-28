#!/bin/sh
set -eu

here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$temp/"
    "${KAMOTSU:-kamotsu}" --package "$temp" build >&2
    bin=$temp/target/debug/writer_trace
else
    bin=$1
fi

digest() {
    shasum -a 256 | cut -d ' ' -f 1
}

reject() {
    if "$bin" "$@" > "$temp/rejected" 2> "$temp/errors"; then
        echo 'Unexpected acceptance' >&2
        exit 1
    fi
    test ! -s "$temp/rejected"
}

# Compare all observed cases and every changed instruction with the old
# interpreter, excluding its human-readable error messages.
for kind in field bytes string text; do
    jq --arg name "$kind" --slurpfile plans "$here/controls.json" \
        '.[$name] | .tests = ($plans[0][.name] // [])' "$here/image.json" > "$temp/input"
    case "$kind" in
        field) expected=1e1cb3ae2f07936b6b8ad822a4a87d52df1a2802ea34b36070c126b0e63a16a5 ;;
        bytes) expected=597d8609719ebf952e2985315007a6c78a2141028b06379603aec7a1f25dcaa7 ;;
        string) expected=39a0b8c9f5b1bc91a8d43c1d73c5a5258196016ce8425ca77da0c8b4b929d8e1 ;;
        text) expected=bc242e855f397b27ac0441d860a6f9f74e6cacf459e025cd4eabdb0bfbaaaf4f ;;
    esac
    "$bin" "$temp/input" > "$temp/report"
    test "$(jq -cS . "$temp/report" | digest)" = "$expected"
    for change in '.target += 4' '.code += [0]' '.code[0] = 0' '.code = .code[:-1]'; do
        jq "$change | del(.tests)" "$temp/input" > "$temp/change"
        reject "$temp/change"
    done
done

# The portable span oracle needs to observe the *changed* rows when
# comparing CSET NE with CSET EQ, even before Lean refutes the claim.
for kind in field bytes; do
    jq --arg key "$kind" '.[$key] | .code[15] = (if $key=="field" then 446633954 else 446629858 end)' \
        "$here/image.json" > "$temp/change"
    expected=6f1c58e91283026ef13e38c32190e4a98bf64cbd1666c404f58a203de01857f8
    if [ "$kind" = bytes ]; then
        expected=2101ceabb1c6eaaf36bc24be3c84bd4941338f5a0f41f77fc10ae8cd023ffcf8
    fi
    test "$("$bin" "$temp/change" | jq -cj '.rows' | digest)" = "$expected"
done
for change in '.utf += 4' '.tests[0][1] = 0' '.tests[1] = .tests[0]' 'del(.tests[0])'; do
    jq --slurpfile plans "$here/controls.json" '.string | .tests = $plans[0].write_string' "$here/image.json" > "$temp/input"
    jq "$change" "$temp/input" > "$temp/change"
    reject "$temp/change"
done
# Portable transfer replay counts a refusal only for the intended reason.
jq '.field | .code[19]+=1' "$here/image.json" > "$temp/change"
reject "$temp/change"
grep -Fxq 'unexpected span call' "$temp/errors"
jq '.field | .code[18]=2852717537' "$here/image.json" > "$temp/change"
reject "$temp/change"
grep -Fxq 'different span operands' "$temp/errors"
echo 'Matched 120 writer cases, 67 linked instruction controls and both transfer diagnostics'
