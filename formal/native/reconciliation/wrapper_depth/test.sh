#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ] || [ "$1" = --archive ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    bin=$tmp/target/debug/wrapper_depth
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
    shift
fi
archive=''
if [ "$#" -gt 0 ]; then
    [ "$#" = 2 ] && [ "$1" = --archive ] || exit 1
    archive=$(CDPATH='' cd -- "$2" && pwd)
fi
cd "$tmp"
pins=$here/../top_depth.json
# The committed references are the query, unmodified Lean 4.30 process
# log, and audited report from the original five authenticated inputs.
"$bin" queries "$pins" >actual.lean
cmp "$here/queries.lean" actual.lean
i=0
while [ "$i" -lt 12 ]; do
    : >"$i"
    i=$((i+1))
done
jq -j '.[12].output' "$here/commands.json" >./12
"$bin" log . 12 0 >commands
cmp "$here/commands.json" commands
"$bin" ledger "$pins" 12 >actual.json
jq '.axioms' "$here/report.json" >expected
cmp expected actual.json
# A failed kernel step preserves the actual exit code and diagnostics.
printf 'invalid proof\r\n' >./1
"$bin" log . 1 17 >partial
jq -e 'length==2 and .[1].status==17 and .[1].output=="invalid proof\n"' partial >/dev/null
refuse() {
    reason=$1
    shift
    rc=0
    "$bin" "$@" >output 2>errors || rc=$?
    test "$rc" = 1
    test ! -s output
    grep -Fq "$reason" errors
}
sed '1s/propext/sorryAx/' 12 >changed
refuse 'unexpected axiom' ledger "$pins" changed
sed '1s/source_ranked/generated_ranked/' 12 >changed
refuse 'unexpected proof output' ledger "$pins" changed
sed '$d' 12 >changed
refuse 'missing proof check' ledger "$pins" changed
cat 12 12 >changed
refuse 'unexpected proof output' ledger "$pins" changed
sed 's/seven_sufficient/seven_omitted/' "$pins" >changed
refuse 'changed depth inputs' queries changed
mkdir corrected
cp "$here/../TopControl.lean" corrected/
echo 'altered' >corrected/TopWrappers.lean
refuse 'unexpected module TopWrappers' prepare "$pins" corrected "$here/.."
echo 'Matched the 13 Lean command records and ten-theorem ledger, and refused six altered inputs.'
if [ -n "$archive" ]; then
    mkdir prior current
    cp "$archive/top_control.py" "$archive/top_variant.py" "$archive/top_depth.py" "$archive/top_native.py" prior/
    cp "$here/../top_control.py" "$here/../top_variant.py" current/
    mkdir -p current/top_probes/src
    for file in src/main.mkt Kamotsu.toml abi.json; do
        cp "$here/../top_probes/$file" "current/top_probes/$file"
        cp "$here/../top_probes/$file" "current/top_probes.${file##*.}"
    done
    mkdir -p current/wrapper_repair/src
    for file in src/main.mkt Kamotsu.toml plan.json corrected.lean.in; do
        cp "$here/../wrapper_repair/$file" "current/wrapper_repair/$file"
        ext=${file##*.}
        if [ "$ext" = in ]; then ext=lean.in; fi
        cp "$here/../wrapper_repair/$file" "current/wrapper_repair.$ext"
    done
    for mode in variant-archive control-archive; do
        "$bin" "$mode" "$pins" prior current >result
        grep -qx ok result
    done
    for file in prior/top_control.py prior/top_variant.py prior/top_depth.py prior/top_native.py \
                current/top_probes.mkt current/top_probes.toml current/top_probes.json \
                current/wrapper_repair.mkt current/wrapper_repair.toml \
                current/wrapper_repair.json current/wrapper_repair.lean.in \
                current/top_control.py current/top_variant.py; do
        cp "$file" saved
        echo >>"$file"
        refuse 'invalid depth proof' variant-archive "$pins" prior current
        mv saved "$file"
    done
    for file in current/top_probes/src/main.mkt current/top_probes/Kamotsu.toml current/top_probes/abi.json \
                current/wrapper_repair/src/main.mkt current/wrapper_repair/Kamotsu.toml \
                current/wrapper_repair/plan.json current/wrapper_repair/corrected.lean.in; do
        cp "$file" saved
        echo >>"$file"
        refuse 'invalid depth proof' control-archive "$pins" prior current
        mv saved "$file"
    done
    echo 'Checked both historical readers and refused twenty source changes.'
fi
