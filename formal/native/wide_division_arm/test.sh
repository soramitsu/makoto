#!/bin/sh
# Replay the two reader observations without executing ARM64, Clang or Lean.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../.." && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/wide-division-test.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" -eq 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    driver=$work/target/debug/wide_division_arm
elif [ "$#" -eq 1 ]; then
    driver=$(realpath "$1")
else
    echo 'usage: test.sh [DRIVER]' >&2
    exit 2
fi
mkdir "$work/job" "$work/job/audit"
cd "$work/job"
refuse() {
    if "$driver" "$@" >out 2>err || [ -s out ]; then
        echo "accepted or printed incomplete data for $1" >&2
        exit 1
    fi
    grep -q 'invalid linked division' err
}
same_digest() {
    if command -v sha256sum >/dev/null; then
        got=$(sha256sum "$1")
    else
        got=$(shasum -a 256 "$1")
    fi
    test "${got%% *}" = "$2"
}
"$driver" options --mutations --lean-bin=/lean >./options
jq -e '.mutations and ."lean-bin" == "/lean"' options >/dev/null
refuse options --mutations
refuse options --lean-bin=/lean --unknown
cp "$here"/*.lean.inc .
cp "$root/crates/makoto-cgen/benchmarks/wide_division_current.c" pair.c
cp pair.c emitter
echo 'Lean (version 4.29.0, fixture)' >version
refuse prepare 1
echo 'Lean (version 4.30.0, fixture)' >version
echo ' ' >>pair.c
refuse prepare 1
cp emitter pair.c
sed 's/mk_w_quotient(/changed(/g' pair.c >emitter
refuse prepare 1
cp pair.c emitter
"$driver" prepare 1
cmp current.c pair.c
same_digest signed_pair.c 835a226716899ed6d27ba4f4195bc0e497fe3a45e52d21db9335f62c862627ea
for name in current signed_pair; do
    data="$here/fixtures/$name.json"
    jq -c .index "$data" >"$name.index"
    jq -c .code "$data" >"$name.code"
    jq -c .export "$data" >"$name.export"
done
echo 0 >current.export
refuse generate 0
jq -c .export "$here/fixtures/current.json" >current.export
jq -c '.index | .patches = [[1]]' "$here/fixtures/current.json" >current.index
refuse generate 0
jq -c .index "$here/fixtures/current.json" >current.index
jq -c '.code | .[0][1] |= "00" + .[2:]' "$here/fixtures/signed_pair.json" >signed_pair.code
refuse generate 0
jq -c .code "$here/fixtures/signed_pair.json" >signed_pair.code
"$driver" generate 1
same_digest Checks.lean 8ed4bdffad3c93b850d132e0f2cd54f83a706bdf263b06c6ec78400f4ab6b5f0
same_digest Bad0.lean 7db7144cfd935c5c5e305cd525fcc03f11f1d2cf04378349276da7ad42c3db13
same_digest Bad1.lean e51fda0135aea3f9223d49044dc644750862ea43b8a7d3cc049fb2fb9f5bf39a
same_digest Bad2.lean e8d71efb5bf7082b76bc157f2b4540b548161a8ce6a45d7ee701c83665d10a58
cmp Bad0.lean Bad3.lean
same_digest Bad4.lean 4221c18b86d4cf98b27b5228d964d0d6ca08bd4640b157a9199e9041edc4ed36
cmp Bad2.lean Bad5.lean

# Only the full Darwin audit runs the kernel. These synthetic observations
# exercise the axiom-list and diagnostic readers on any host.
cp "$root/formal/lean/audit/WideDivision.lean" "$root/formal/lean/audit/WideDivisionArm.lean" audit/
reports() {
    i=0
    while [ "$i" -lt "$1" ]; do
        printf "'test%s' depends on axioms: [propext, Classical.choice,\n Quot.sound]\n" "$i"
        i=$((i+1))
    done
}
reports 21 >audit/WideDivision.log
reports 10 >audit/WideDivisionArm.log
reports 24 >Checks.log
"$driver" report 0 >./report
jq -e '.modules.Checks.dependencies_checked == 24 and .images.current.rejected == null' report >/dev/null
for i in 0 1 2 3 4 5; do echo 'error: Type mismatch in rfl' >"Bad$i.log"; done
"$driver" report 1 >./report
jq -e '[.images[].rejected | length] == [8,8]' report >/dev/null
echo 'error: unknown identifier' >Bad2.log
refuse report 1
reports 23 >Checks.log
refuse report 0
echo "'bad' depends on axioms: [sorryAx]" >>Checks.log
refuse report 0
echo 'Matched two wide division lifts, six changed Lean inputs and the report controls.'
