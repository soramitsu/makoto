#!/bin/sh
# The expected files were written by integrated_build.py on fixtures/model.c.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
finished=
trap 'status=$?; rm -rf "$tmp"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    bin=$tmp/target/debug/joint_build
else
    bin=$(CDPATH='' cd "$(dirname "$1")" && pwd)/$(basename "$1")
fi
plan=$here/../choice_trials/choices.json
f=$here/fixtures
cd "$tmp"
reject() {
    reason=$1
    shift
    if "$bin" "$@" >out 2>err || [ -s out ]; then
        echo "unexpected acceptance of $*" >&2
        exit 1
    fi
    test "$(cat err)" = "$reason" || { cat err >&2; exit 1; }
}

"$bin" model "$f/profile.json" "$plan" "$f/reply" "$f/model.c.spans" "$f/model.c" >joint.c
cmp joint.c "$f/joint.c"
"$bin" compare "$plan" "$f/model.c.spans" "$f/model.c" "$f/joint.c.spans" "$f/joint.c" >compare
cmp compare "$f/compare.json"

model() { reject "$1" model "${2:-$f/profile.json}" "$plan" "${3:-$f/reply}" "$f/model.c.spans" "${4:-$f/model.c}"; }
jq -c '.original="0"' "$f/profile.json" >bad
model 'expected the repaired dispatch translation' bad
jq -c '.model="0"' "$f/profile.json" >bad
model 'choice policy drift' bad
model 'expected the repaired dispatch translation' '' '' "$f/joint.c"
sed '1s/new_zCPY/zCPY/' "$f/reply" >bad
model 'ambiguous replacement' '' bad
sed '1s/new_zSETSizzeChoice/new_zSETSizzeChoice new_zSETSizzeChoice/' "$f/reply" >bad
model 'ambiguous replacement' '' bad
sed '1s/zAlignSizze);/zAlignSizze); /' "$f/reply" >bad
model 'wrong integrated model' '' bad
printf '[]\n' >bad
model 'invalid joint translation' '' bad

# Edits of the same length leave the index of the changed file valid.
compare() {
    sed "$2" "$f/joint.c" >bad
    test "$(wc -c <bad)" = "$(wc -c <"$f/joint.c")"
    sed "${3:-}" "$f/joint.c.spans" >bad.spans
    reject "$1" compare "$plan" "$f/model.c.spans" "$f/model.c" bad.spans bad
}
compare 'unexpected edit before zCPYSizzeChoice' 's/small model/other model/'
compare 'wrong edits' 's/!zb/~zb/'
compare 'wrong edits' 's/end \*/END */'
compare 'changed generated symbol inventory' 's/znot_bool/znot_boot/' 's/znot_bool/znot_boot/'
compare 'wrong edits' 's/  zCPYSizzeChoice(/  zSETSizzeChoice(/'
reject 'wrong edits' compare "$plan" "$f/model.c.spans" "$f/model.c" "$f/model.c.spans" "$f/model.c"
sed 's/znot_bool(true);/zSETSizzeChoice(1);/' "$f/joint.c" >bad
jq -c '.zexecute_aarch64_instrs_memory_mcpymset_cpyf[1]+=4|
    (.zexecute_aarch64_instrs_memory_mcpymset_set,.zexecute_aarch64_instrs_memory_mcpymset_setg)|=map(.+4)' \
    "$f/joint.c.spans" >bad.spans
# The same extra call in both files reaches the check of the callers.
sed 's/znot_bool(true);/zSETSizzeChoice(1);/' "$f/model.c" >left
jq -c '.zexecute_aarch64_instrs_memory_mcpymset_cpyf[1]+=4|
    (.zexecute_aarch64_instrs_memory_mcpymset_set,.zexecute_aarch64_instrs_memory_mcpymset_setg)|=map(.+4)' \
    "$f/model.c.spans" >left.spans
reject 'unexpected choice callers' compare "$plan" left.spans left bad.spans bad

printf '["znot_bool","zCPYSizzeChoice"]' >names
"$bin" bodies names "$f/model.c.spans" "$f/model.c" >bodies
jq -je .znot_bool bodies >body
printf 'bool znot_bool(bool zb)\n{\n  return !zb;\n}' | cmp - body
test "$(jq length bodies)" = 2
printf '["zmissing"]' >names
reject 'missing C definition zmissing' bodies names "$f/model.c.spans" "$f/model.c"
echo 'Matched the joint translation and rejected 15 changed inputs.'
finished=yes
