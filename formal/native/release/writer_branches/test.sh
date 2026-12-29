#!/bin/sh
# The small observation tests the renderer independently of Lean.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    bin=$tmp/target/debug/writer_branches
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$tmp"
# Minimal theorem-shaped inputs exercise parsing, binding and transport.
# The image replay uses the real declarations and checks them with Lean.
printf '%s\n' '-- guard theorems' >model
printf '%s\n' '{"trap":8192,"guards":[],"entries":[]}' >observations
: >code.hex
for n in 3 1 2 0; do
    pc=$((4096 + 64*n))
    text=$(printf 'theorem checkedNormal%s_0 (top : Nat) :\n    observes slide %s (decodeAll %s guard%s) t' "$n" "$pc" "$pc" "$n")
    digest=$(printf %s "$text" | shasum -a 256 | cut -d' ' -f1)
    jq --arg i "$n" --argjson pc "$pc" --arg source "$text" --arg hash "$digest" '
        .entries += [{name:("entry"+$i), start:$pc, instruction_budget:43}] |
        .guards += [{base:$pc, size:32, check:$pc, next_pc:($pc+24), name:("entry"+$i),
                     model:("GuardNormal"+$i), theorems:[("checkedNormal"+$i+"_0")],
                     source:$source, sha256:$hash}]' observations >next
    mv next observations
    printf '1f2003d51f2003d51f2003d51f2003d51f2003d541000054c0035fd6%02x030094\n' "$((249-16*n))" >>code.hex
done
xxd -r -p code.hex >code
render() {
    "$bin" "$1" "$2" "$3" "$here/../writer_progress.lean.inc" "$here/../writer_progress_guards.lean.inc" \
        "$here/Extra.lean.inc" "$here/Joined.lean.inc" "$here/Normal.lean.inc" "$here/Return.lean.inc"
}
reject() {
    rc=0
    render "$@" >bad 2>errors || rc=$?
    test "$rc" = 1
    test ! -s bad
    grep -q 'invalid guarded writers' errors
}
render observations code model >packet
jq -e '(.[0] | contains("cookieChecks : List Nat := [4116, 4180, 4244, 4308]")) and
       (.[1] | contains("theorem reducedReturn")) and
       (.[2] | contains("theorem fixture4096Returns")) and
       (.[3][0] == {branch:4308, failure:4316, normal:4312, prior_theorem:"checkedNormal3_0"}) and
       (.[4][2] == [4224,"Norito.Release.WriterFixtures.fixture4224Returns"])' packet >/dev/null
for change in '.trap+=4' '.guards[0].theorems[0]="changed"' '.guards[1].check+=4' \
    '.guards[2].next_pc-=4' '.guards[3].source+=" "' '.entries[2].start+=4' \
    '.guards[0].sha256="wrong"' 'del(.guards[2])' '.entries[2].instruction_budget=0'
do
    jq "$change" observations >changed
    reject changed code model
done
for change in '1s/41000054/40000054/' '1s/030094/030014/' '1s/030094/020094/'; do
    sed "$change" code.hex | xxd -r -p >changed
    reject observations changed model
done
cat model model >changed
reject observations code changed
echo 'Checked the guard order, four return proofs and 13 refusals.'
