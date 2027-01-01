#!/usr/bin/env bash
# Exercise case generation and the proof printer with recorded interpreter
# replies. Run core_witness.sh for fresh replies and proof checking.
set -euo pipefail
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-kernel-cases.XXXXXXXX")
work=$(CDPATH='' cd "$work" && pwd -P)
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [[ -z ${KERNEL_CASES:-} ]]; then
    cp -R "$here"/{Kamotsu.toml,src} "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    KERNEL_CASES=$work/target/debug/kernel_cases
fi
{
    "$KERNEL_CASES" vectors
    for file in "$here"/matrices/*.json; do "$KERNEL_CASES" matrix "$file"; done
} > "$work/cases"
printf 'Test declaration' > "$work/Matched.lean"
printf '{}\n' > "$work/frame"
printf '%s\n' '{"add_at":3,"add_product":7,"greater":9,"contradiction":11}' > "$work/ids.json"
cp "$here/fixture/response.jsonl" "$work/report"
"$KERNEL_CASES" render "$work" "$here" > "$work/count"
[[ $(cat "$work/count") == 47 ]] || exit 1
(cd "$work" && shasum -a 256 -c "$here/fixture/expected.sha256")
refuse() {
    if "$KERNEL_CASES" "$@" > "$work/out" 2> "$work/err"; then
        echo 'Accepted invalid matrix or observation' >&2
        exit 1
    fi
    [[ ! -s $work/out ]] || exit 1
    grep -q 'Invalid kernel invocation' "$work/err"
}
printf '%s' '-123456789012345678901234567890' >"$work/integer"
"$KERNEL_CASES" integer "$work/integer" >"$work/token"
cmp "$work/integer" "$work/token"
for token in '' '+3' '-0' '0x21' '00' ' 1' '3_4'; do
    printf '%s' "$token" >"$work/bad"
    refuse integer "$work/bad"
done
printf '%s' '[".invoke [1, 2]", "α", "3"]' >"$work/terms"
[[ $("$KERNEL_CASES" array "$work/terms") = '[.invoke [1, 2], α, 3]' ]] || exit 1
printf '%s' '["1",2]' >"$work/bad"
refuse array "$work/bad"
for matrix in '{"rows":[],"weights":[]}' '{"rows":[[]],"weights":[0]}' \
    '{"rows":[[1],[2,3]],"weights":[1,1]}' '{"rows":[[1]],"weights":[]}' \
    '{"rows":[[1]],"weights":[-1]}' '{"rows":[[1]],"weights":[true]}' \
    '{"rows":[[1]],"weights":[9223372036854775808]}' \
    '{"rows":[[170141183460469231731687303715884105728]],"weights":[0]}' \
    '{"rows":[[-170141183460469231731687303715884105729]],"weights":[1]}' \
    '{"rows":[[true]],"weights":[0]}'; do
    printf '%s\n' "$matrix" > "$work/bad"
    refuse matrix "$work/bad"
done
# Use new destinations so an existing output cannot explain a refusal.
mkdir "$work/edited"
cp "$work"/{cases,frame,Matched.lean,ids.json} "$work/edited/"
for edit in '$d' '1p' '1s/true/1/' '1s/"steps":9/"steps":-1/' '1s/4294967295/false/'; do
    sed "$edit" "$work/report" > "$work/edited/report"
    refuse render "$work/edited" "$here"
    [[ ! -e $work/edited/captured.json ]] || exit 1
done
echo 'Matched 47 kernel cases and refused ten invalid matrices and five malformed response streams.'
