#!/usr/bin/env bash
# Exercise the original declaration and receipt generators against a
# small frozen input. The release commands check the full inventory.
set -euo pipefail
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
audit=$(CDPATH='' cd "$here/.." && pwd -P)
f=$here/fixture
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-bounds.XXXXXXXX")
work=$(CDPATH='' cd "$work" && pwd -P)
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
build() {
    mkdir "$work/$1"
    cp -R "$audit/$1"/{Kamotsu.toml,src} "$work/$1/"
    "${KAMOTSU:-kamotsu}" --package "$work/$1" build >&2
}
if [[ -z ${KERNEL_MODEL:-} ]]; then
    build kernel_model
    KERNEL_MODEL=$work/kernel_model/target/debug/kernel_model
fi
if [[ -z ${SCALAR_SOURCES:-} ]]; then
    build scalar_sources
    SCALAR_SOURCES=$work/scalar_sources/target/debug/scalar_sources
fi
reject() {
    if "$@" > "$work/out" 2> "$work/error"; then
        echo "Unexpectedly accepted changed inputs for $2" >&2
        exit 1
    fi
    [[ ! -s $work/out && -s $work/error && -z $(ls -A "$work/reject") ]]
}
mkdir "$work/reject" "$work/accepted" "$work/candidate"
out=$work/accepted
root=$(CDPATH='' cd "$audit/../../../.." && pwd -P)
# Use the current production declaration, including its checked digest.
cp "$root/toolchain/nativeproof/np_audited.mkt" "$work/pin"
header=$audit/kernel_model/Header.lean.in
"$KERNEL_MODEL" pinned "$f/core.json" "$work/pin" "$header" "$out"
sed 's/db6860d9/0b6860d9/' "$work/pin" > "$work/stale"
reject "$KERNEL_MODEL" pinned "$f/core.json" "$work/stale" "$header" "$work/reject"
"$KERNEL_MODEL" candidate "$f/core.json" "$work/stale" "$header" "$work/candidate"
cmp "$work/candidate/Matched.lean" "$out/Matched.lean"
cat "$work/pin" "$work/pin" > "$work/duplicate"
reject "$KERNEL_MODEL" candidate "$f/core.json" "$work/duplicate" "$header" "$work/reject"
sed 's/^/\/\/ /' "$work/pin" > "$work/comment"
reject "$KERNEL_MODEL" pinned "$f/core.json" "$work/comment" "$header" "$work/reject"
sed 's/"mode":"RefMut"/"mode":"Ref"/' "$f/core.json" > "$work/mode"
reject "$KERNEL_MODEL" candidate "$work/mode" "$work/pin" "$header" "$work/reject"
sed 's/"op":"BitAnd"/"op":"Mod"/' "$f/core.json" > "$work/op"
reject "$KERNEL_MODEL" candidate "$work/op" "$work/pin" "$header" "$work/reject"
{ cat "$f/core.json"; echo; } > "$work/framing"
reject "$KERNEL_MODEL" candidate "$work/framing" "$work/pin" "$header" "$work/reject"
run() {
    "$SCALAR_SOURCES" "$1" "$f/$2.json" "$f/evidence" "$3" "$out/kernel" "$here" "$4"
}
run --shift sites "$f/Shift32_5.json" sha2::output_byte#d.spec_wf.5 > "$out/Shift32_5.lean"
run --shift sites "$f/Shift64_4.json" sha512::output_byte#d.spec_wf.4 > "$out/Shift64_4.lean"
run --quotient sites "$f/Groups.json" payload::groups#d.spec_wf.2 > "$out/Groups.lean"
run --quotient sites "$f/VarBytes.json" payload::var_bytes#d.spec_wf.5 > "$out/VarBytes.lean"
run --lengths lengths "$f/selections.json" "$out" > "$work/lengths"
grep -q 'Checked 2 exact length receipts among 3 bounds' "$work/lengths"
grep -q 'Checked 1 minimum length receipts among 3 bounds' "$work/lengths"
"$SCALAR_SOURCES" --targets "$f/lengths.json" "$f/evidence" > "$work/actual"
printf '%s' '["simdutf8::utf8_cross_word_and_bounded_tail#s1.bounds.1", "frame::magic#d.spec_wf.2", "sha2::compressed#d.spec_wf.11"]' > "$work/expected"
cmp "$work/actual" "$work/expected"
(cd "$out" && shasum -a 256 -c "$f/expected.sha256")
sed 's/"premises":2/"premises":3/' "$f/Shift32_5.json" > "$work/shift"
reject run --shift sites "$work/shift" sha2::output_byte#d.spec_wf.5
reject run --shift sites "$f/Shift64_4.json" sha2::output_byte#d.spec_wf.5
sed 's/"Int","128"/"Int","127"/' "$f/Groups.json" > "$work/quotient"
reject run --quotient sites "$work/quotient" payload::groups#d.spec_wf.2
sed 's/"rawPremises":\[/"rawPremises":[["Bool",true],/' "$f/VarBytes.json" > "$work/facts"
reject run --quotient sites "$work/facts" payload::var_bytes#d.spec_wf.5
sed 's/"-1"/"0"/' "$f/selections.json" > "$work/matrix"
reject run --lengths lengths "$work/matrix" "$work/reject"
sed 's/"conjuncts":\[\[1,\[0\]/"conjuncts":[[1,[2]/' "$f/selections.json" > "$work/path"
reject run --lengths lengths "$work/path" "$work/reject"
sed 's/"selections":{/"selections":{"unexpected":{},/' "$f/selections.json" > "$work/source"
reject run --lengths lengths "$work/source" "$work/reject"
sed 's/0000000000000000000000000000000000000000000000000000000000000000/56abb59af97608c1c67571acd145f3a6401ba8110ef0b71cacf575899ddd36fa/' "$f/lengths.json" > "$work/modified"
reject "$SCALAR_SOURCES" --lengths "$work/modified" "$f/evidence" "$f/selections.json" "$out/kernel" "$here" "$work/reject"
cp -R "$f/evidence" "$work/changed"
for file in "$work"/changed/*; do printf ' ' >> "$file"; done
reject "$SCALAR_SOURCES" --targets "$f/lengths.json" "$work/changed"
echo 'Matched 11 proof modules, kernel and slot indexes. Rejected 15 changes to framing, pins, declarations, sources and evidence.'

mkdir "$work/context"
context=$work/context
run --writers writers-manifest "$f/writers.json" "$context" > "$work/writes"
grep -q 'Verified 4 failed-writer statements and their matrices among 4 signed contextual receipts.' "$work/writes"
run --closed closed-manifest "$f/closed.json" "$context" > "$work/closed"
grep -qx '3 0' "$work/closed"
(cd "$context" && shasum -a 256 -c "$f/context.sha256")
for mode in writer closed; do
    label=$mode
    if [[ $mode == writer ]]; then label=writers; fi
    "$SCALAR_SOURCES" "--$mode-targets" "$f/$label-manifest.json" "$f/evidence" > "$work/selected"
    grep -q 'encoder::' "$work/selected"
done
sed 's/,"f_failed"\]/,"f_other"]/' "$f/writers.json" > "$work/field"
reject run --writers writers-manifest "$work/field" "$work/reject"
sed 's/"Bool",true/"Bool",false/' "$f/writers.json" > "$work/branch"
reject run --writers writers-manifest "$work/branch" "$work/reject"
sed 's/"Makoto.toBool"/"Other.toBool"/' "$f/writers.json" > "$work/flag"
reject run --writers writers-manifest "$work/flag" "$work/reject"
sed 's/"-1"/"1"/' "$f/closed.json" > "$work/wrong-matrix"
reject run --closed closed-manifest "$work/wrong-matrix" "$work/reject"
sed 's/"premises":0/"premises":1/' "$f/closed.json" > "$work/open"
reject run --closed closed-manifest "$work/open" "$work/reject"
sed 's/def m_encoder.sf_write_state /def m_encoder.sf_write_next /' "$f/closed.json" > "$work/changed-defs"
reject run --closed closed-manifest "$work/changed-defs" "$work/reject"
echo 'Matched 8 contextual proof modules and rejected six changes to terms, branches, matrices and definitions.'

"$SCALAR_SOURCES" --mixed "$f/guarded.json" > "$work/guarded"
cmp "$f/guarded.terms" "$work/guarded"
for edit in '.statement += "\n"' '.mixedSource.binders[0][1] = "Prop"' \
    '.mixedSource.spellings |= reverse' '.mixedSource.hyps |= reverse' \
    '.mixedSource.claim |= [.[0],.[1],.[3],.[2]]' \
    '(.mixedSource.hyps[] | select(.[3][1]? == ["Const","decide"]) | .[3][1][1]) = "Makoto.toBool"'; do
    jq -c "$edit" "$f/guarded.json" > "$work/altered"
    reject "$SCALAR_SOURCES" --mixed "$work/altered"
done
echo 'Matched the guarded mixed statement and rejected six changes to its raw terms and spelling.'

"$SCALAR_SOURCES" --projected "$f/field.json" > "$work/projected"
cmp "$f/field.terms" "$work/projected"
for ((i=0; i<16; i++)); do
    jq -c --argjson i "$i" '.[$i] = ["bad","x","y"]' "$f/field.json" > "$work/altered"
    reject "$SCALAR_SOURCES" --projected "$work/altered"
done
echo 'Matched the field projections and rejected a change at each of the 16 premises.'
