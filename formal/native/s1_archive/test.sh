#!/bin/sh
# Exercise scope isolation and the report without a historical Lean bundle.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
s1=$here/../../lean/audit/S1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    bin=$(sh "$s1/service_build.sh" s1_archive "$work")
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
reject() {
    rc=0
    "$bin" "$@" >partial 2>error || rc=$?
    test "$rc" = 1
    test ! -s partial
}
cd "$work"
mkdir -p copy/tree/Demo out/copy out/shared native/audit
: >copy/tree/Demo/Proof.lean
echo 'import Demo.Proof' >copy/tree/Field0.lean
echo 'import Field0' >copy/tree/Field1.lean
echo Field0 >copy/archived
printf 'Field0\nField1\n' >copy/scoped
printf 'Demo.Proof\nField0\nField1\n' >copy/layers
"$bin" prepare copy . out >hashes
cat >expected <<'EOF'
{
  "copy/Field0": "94ed235918b2fb109b1824fbbd93ca7c71d023541c7d26db6ef58e776ac8a202",
  "copy/Field1": "94b1c9c2aea324b69584f3216c0fa5b3613b57bc1f323178d01618f4c977e969",
  "shared/Demo.Proof": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
}
EOF
cmp hashes expected
printf 'shared/Demo.Proof \ncopy/Field0 \ncopy/Field1 \n' >expected
cmp layers expected
cmp out/shared/Demo/Proof.lean copy/tree/Demo/Proof.lean
cmp out/copy/Field0.lean copy/tree/Field0.lean
cmp out/copy/Field1.lean copy/tree/Field1.lean
reject prepare copy . out
: >out/shared/Demo.Proof.log
printf 'ok\n' >out/copy/Field0.log
reject report copy . out
printf 'first\nnext α\n' >out/copy/Field1.log
"$bin" report copy . out >result.json
cat >expected <<'EOF'
{
  "reports": {
    "copy/Field0": [
      "ok"
    ],
    "copy/Field1": [
      "first",
      "next \u03b1"
    ],
    "shared/Demo.Proof": []
  },
  "sources": {
    "copy/Field0": "94ed235918b2fb109b1824fbbd93ca7c71d023541c7d26db6ef58e776ac8a202",
    "copy/Field1": "94b1c9c2aea324b69584f3216c0fa5b3613b57bc1f323178d01618f4c977e969",
    "shared/Demo.Proof": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
  }
}
EOF
cmp result.json expected
"$bin" publish result.json published
reject publish hashes published
cmp published expected
echo Bad >>out/copy/Field1.lean
reject report copy . out
cp copy/tree/Field1.lean out/copy/Field1.lean
echo Lost >>copy/archived
reject report copy . out
echo Field0 >copy/archived
echo '../Escape' >>copy/layers
reject report copy . out
for table in minimum distance loop rec; do
    mkdir -p "$table/tree" "direct/$table"
    echo 'Proof Example' >"$table/layers"
    echo Example >"$table/archived"
    echo Example >"$table/scoped"
    echo '-- common' >"$table/tree/Proof.lean"
    echo "-- $table" >"$table/tree/Example.lean"
done
mkdir direct/shared
mv layers first
"$bin" prepare direct . direct >hashes
test "$(wc -w <layers)" -eq 5
test "$(grep -c shared/Proof layers)" -eq 1
for table in minimum distance loop rec; do
    cmp "$table/tree/Example.lean" "direct/$table/Example.lean"
done
echo changed >distance/tree/Proof.lean
mkdir -p changed/shared changed/minimum
reject prepare direct . changed
printf 'Field0.lean\000' >copy/names
cp copy/tree/Field0.lean native/audit/
reject accept copy copy . native/audit
test ! -e copy/known
printf '../Bad.lean\000' >copy/names
reject accept copy copy . native/audit
printf 'Field0.lean\000Field0.lean\000' >copy/names
reject accept copy copy . native/audit
mkdir Count Branch
test "$("$bin" joined-audit Count Count "$here/audit")" = Strict
test "$(wc -w <Count/modules)" -eq 49
test "$(wc -w <Count/targets)" -eq 25
grep -qx 'CoreVCMixedStep7' Count/modules
grep -qx 'CoreVCMixedCaller' Count/imports
test "$("$bin" joined-audit Branch Branch "$here/audit")" = FalseCall
test "$(wc -w <Branch/modules)" -eq 24
test "$(wc -w <Branch/targets)" -eq 14
grep -qx 'CoreVCStructuredStep3' Branch/modules
grep -qx 'CoreVCStructuredExample' Branch/modules
reject joined-audit Branch Count "$here/audit"
reject joined-audit Copy Count "$here/audit"
reject joined-inputs copy . .
reject attest tools . .
reject validate mixed . expected
reject validate structured . expected
export S1_ARCHIVE="$bin"
refuse_driver() {
    if sh "$s1/corevc_archive.sh" --bundle . --copy --inventory --report unwanted "$@" >partial 2>error; then
        exit 1
    fi
    test ! -s partial && test ! -e unwanted
}
refuse_driver --jobs 0
refuse_driver --jobs 9
refuse_driver
grep -q 'invalid archived sources' error
ln -s Field0.lean native/audit/.hidden.lean
refuse_driver
grep -q 'invalid input' error
echo 'Checked CoreVC table isolation, reachability, source hashes, logs and archive refusals.'

# Bind the actual OpenCore sources to small local parents and receipts.
mkdir ext
echo '{"Rules":"changed"}' >ext/parents
reject open-core stage ext "$s1"
echo '{"OpenCore":"shadowed"}' >ext/parents
reject open-core stage ext "$s1"
printf '%s\n' '{"Parent":"import Init\n"}' >ext/parents
"$bin" open-core stage ext "$s1" >ext/all
cmp ext/vm "$s1/OpenCoreVM.lean"
for suffix in '' Compatibility Count Coverage Direct Generate Inverse Ledger Long Negative Nested \
              Observe Program Release Safety Table Trace Transition Unbounded; do
    echo "OpenCore$suffix"
done >ext/closure
echo Parent >>ext/closure
echo Detached >ext/vm-imports
reject open-core project ext "$work"
echo OpenCore >ext/vm-imports
first=$(printf '%064d' 1)
last=$(printf '%064d' 2)
for name in Count Guarded Nested; do
    mkdir -p "$name/arith.evidence"
    for file in core.json arith.ofuda Prelude.lean "arith.evidence/$last" "arith.evidence/$first"; do
        echo "$name/$file" >"$name/$file"
    done
done
"$bin" open-core project ext "$work" >summary
grep -qx '1 parents and 19 new modules.' summary
printf '%s\n' "$first" "$last" >files
for name in Count Guarded Nested; do cmp "ext/files-$name" files; done
printf '%s' '{"Parent":"import Init\n"}' >expected
cmp ext/prior expected
for file in prior-digests proof-digests; do echo '{}' >"ext/$file"; done
for file in audit walk; do echo "$file" >"ext/$file"; done
"$bin" open-core bind ext "$s1" >ext/inputs
for file in assumptions dependencies vm-Count vm-Guarded vm-Nested; do echo "$file" >"ext/$file"; done
echo '{"OpenCore":["sorryAx"]}' >ext/logs
reject open-core record ext "$s1"
echo '{"OpenCore":["error: proof failed"]}' >ext/logs
reject open-core record ext "$s1"
echo '{"OpenCore":[]}' >ext/logs
"$bin" open-core record ext "$s1" >report
grep -q '"vm-Count"' report
echo 'Checked OpenCore sources, sorted evidence names, script bindings and failure diagnostics.'
