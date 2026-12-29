#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    bin=$work/target/debug/sail_preflight
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
refuse() {
    rc=0
    "$bin" "$@" >"$work/out" 2>"$work/err" || rc=$?
    test "$rc" = 1 && test ! -s "$work/out" && grep -q 'invalid Sail preflight' "$work/err" || exit 1
}
cd "$work"
printf invalid >bad
ln -s bad link
for version in 0.17.1 0.19 invalid; do
    for path in bad link absent; do
        refuse authenticate "$version" "$path" copy
        refuse archive "$version" "$path" bad bad
    done
done
test ! -e copy
refuse save bad bad bad bad bad bad bad output
test ! -e output

# Only the definitions below are compared. Exercise complete names,
# overloaded forms and the ordered translation boundary.
for name in Mem_read Mem_read__1 Mem_read__2 Mem_set Mem_set__1 Mem_set__2 \
    AArch64_MemSingle_read AArch64_MemSingle_set AArch64_MemSingle_read__1 AArch64_MemSingle_set__1 \
    NewAccDesc CreateAccDescASIMD CreateAccDescGPR AlignmentEnforced TranslationRegime \
    AArch64_UnalignedAccessFaults DecodeRegExtend ExtendReg IsAligned__1 AllInAlignedQuantity \
    ConditionHolds AddWithCarry X_read X_set V_read Vpart_read V_set CurrentVL_read IsSVEEnabled; do
    printf 'function %s (x) = {\n  false\n}\n' "$name"
done >common
printf 'function Extend (x) = {\n  ZeroExtend(x)\n}\n' >builtins
cat >prelude <<'EOF'
function Align_bits = Align(x, 0, 2)
function Align_int = 0
function Slice_int = 0
function Zeros = 0
overload Align = {Align_bits, Align_int}
overload Slice = {slice, Slice_int}
overload DIV = {div_int}
EOF
cp common early
cat >>early <<'EOF'
function AArch64_TranslateAddress (va) = {
    AArch64_FullTranslate(va, accdesc, aligned)
}
EOF
cp common later
cat >>later <<'EOF'
function AArch64_TranslateAddress (va) = {
    start_translation(tsi);
    AArch64_FullTranslate(va, accdesc, aligned)
    end_translation(result);
}
EOF
"$bin" helpers early builtins prelude later builtins prelude >actual
jq -e '(.helper_sha256|length)==37 and .translation.added_calls==["start_translation","end_translation"]
  and .translation.old_sha256!=.translation.new_sha256' actual >/dev/null
for edit in 's/start_translation/other/' 's/end_translation/other/' 's/FullTranslate/Different/' \
            's/Mem_read__2/Mem_read/' 's/false/true/'; do
    sed "$edit" later >changed
    refuse helpers early builtins prelude changed builtins prelude
done
sed 's/ZeroExtend/SignExtend/' builtins >changed
refuse helpers early builtins prelude later changed prelude
sed 's/slice, Slice_int/Slice_int, slice/' prelude >changed
refuse helpers early builtins prelude later builtins changed

# Expand 62 decoder and 35 execution hashes from the two pinned Arm
# sources into 971 synthetic sites. This is not the archived trajectory.
jq -cS --slurpfile targets "$here/../decode_programs/targets.json" '
  . as $f | ("0"*64) as $other |
  [range(971) as $i | $f.decoder[$i%62] as $r | [($i/32|floor),$i%32,$r[0],[],$r[1],[]]] as $sites |
  {requests:$sites,
   first_tags:(reduce $sites[] as $s ({}; .[$s[2]|tostring]+=1)),
   execution:($targets[0]|map({key:.,value:[]})|from_entries),
   definitions:{decoder:($f.decoder|map({key:(.[0]|tostring),value:[.[2],$other]})|from_entries),
                execution:($f.execution|to_entries|map({key:((.key+1)|tostring),value:[.value,$other]})|from_entries)}}
' "$here/sites.json" >obs
test "$(shasum -a 256 obs | cut -d' ' -f1)" = 3c330c0155701ba29b9c718a763378419765a61b7034014cb0c2ee419504bdbd
refuse reached bad obs
refuse compare obs bad bad bad bad bad bad
if [ -n "${INSTRS64:-}" ]; then
    "$bin" controls "$INSTRS64" obs >report
    printf '\n' >>report
    test "$(shasum -a 256 report | cut -d' ' -f1)" = 0fdf06ab61d3f04a1c39f10570f840c384a117e6fb89521d4303f00b9cced23d
    for edit in '.requests[0][4]=2' '.requests[1][1]=0' '.requests|=.[1:]' \
        '.definitions.execution["2"][0]="x"' '.definitions.decoder["69"][0]="x"'; do
        jq -c "$edit" obs >changed
        refuse reached "$INSTRS64" changed
    done
    sed 's/SEE = 661;/SEE = 660;/' "$INSTRS64" >changed
    refuse reached changed obs
fi
echo 'Checked Sail input pins, helper spans and translation boundaries.'
