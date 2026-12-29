#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" -eq 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    bin=$work/target/debug/recorder_checks
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$work"
refuse() {
    rc=0
    "$bin" "$@" > partial 2> log || rc=$?
    test "$rc" = 1
    test ! -s partial
    test -s log
}

# Original model's branch enumeration and expected readback. Changing the
# observer requires checking the new witness with the Lean recorder reader.
cat >branch.c <<'MODEL'
enum zBranchType { zBranchType_DIRCALL, zBranchType_INDCALL, zBranchType_ERET, zBranchType_DBGEXIT, zBranchType_RET, zBranchType_DIR, zBranchType_INDIR, zBranchType_EXCEPTION, zBranchType_TMFAIL, zBranchType_RESET, zBranchType_UNKNOWN };
MODEL
cp "$here/../regenerated_run.h" header
template=$here/RecorderReadback.lean.in
"$bin" record header >tokens
"$bin" extract header branch.c branch.c >record
"$bin" witness header record "$template" >module
shasum -a 256 -c - <<'HASHES'
1bad14c82a730c910253b3c445380c43a4252dc8b5ccc32c4642a6fc8f29c8dd  tokens
1275d582c8b1247de884f1b953398d9575e32ed2db05e85f8f8eb01da894b82f  record
e651d74af28951aa3b8a6ed9544c464d4fea27e79cd031d55d1a930c979cfcc5  module
HASHES

for extra in 'observe_cut ();' 'fputc(x, fd);'; do
    { cat header; echo "$extra"; } >extra
    refuse record extra
done
cat branch.c branch.c >two
refuse extract header two branch.c
refuse extract header branch.c header
sed 's/RET/XYZ/' record >changed
refuse witness header changed "$template"
sed 's/<< />> /' header >changed
refuse witness changed record "$template"
sed 's/<< /# /' header >changed
refuse record changed
sed 's/"current"/"other"/' record >changed
refuse witness header changed "$template"
echo '{"RetailBoot":"","HiddenDispatchData":""}' >empty
refuse checked "$here/../step_stream.h" empty
refuse checked header empty
mkdir data
ln -s ../module data/RetailBoot.lean
refuse inputs data
if [ -n "${MAKOTO_TEST_STEP_INPUTS:-}" ]; then
    "$bin" inputs "$MAKOTO_TEST_STEP_INPUTS" >packet
    "$bin" checked "$here/../step_stream.h" packet >verified
    cmp packet verified
    refuse checked header packet
fi
echo "Checked the recorder, both branch types, generated Lean witness and input refusals"
