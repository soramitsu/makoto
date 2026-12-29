#!/bin/sh
# Exercise source selection, observation inputs, pin validation and
# reporting without requiring a Windows archive or a running Lean.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
s1=$here/../../lean/audit/S1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
work=$(CDPATH='' cd -- "$work" && pwd -P)
if [ "$#" = 0 ]; then
    bin=$(sh "$s1/service_build.sh" s1_comparison "$work")
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
export S1_COMPARISON="$bin"
cd "$work"
reject() {
    status=0
    "$bin" "$@" >out 2>err || status=$?
    test "$status" = 1
    test ! -s out
}
bad_args() {
    status=0
    sh "$s1/real_goals.sh" --work unused "$@" >out 2>err || status=$?
    test "$status" = 2
    test ! -e unused
}
bad_args --cores a --makotoc b
bad_args --cores a --suite windows-reader --windows-inputs w
bad_args --cores a --reader-inputs r
bad_args --cores a --jobs 0
bad_args --cores a --suite libraries --print-controls
bad_args --makotoc b --suite archive
bad_args --cores a --reviewed r
bad_args --cores a --suite windows-services --windows-inputs r
bad_args --cores a --libraries tree
bad_args --cores a --suite missing
test "$("$bin" packages windows-release)" = 'mask divrem search transfer codec fill ledger octet pair workspace gate files echo crypto tls'
reject packages unknown
printf '{}\n\n' >raw
"$bin" core raw >one
printf '{}\n' >expected
cmp expected one
printf '{"a":1,"\\u0061":2}' >bad
reject transfer bad
reject lean bad
"$bin" lean-printer "$s1/DataGoalVM.lean" "$here/base/printer.in" >base
"$bin" lean-printer "$s1/DataGoalVM.lean" "$here/host/printer.in" >host
"$bin" rust-printer "$s1/data_goal.rs" >rust.inc
cat "$s1/data_goal.rs" "$s1/data_goal.rs" >twice
reject rust-printer twice
reject lean-printer twice "$here/host/printer.in"
sh "$here/services.sh" "$work/services"
shasum -a 256 -c - <<'DIGESTS'
f7684007c8a9e192a7d290ba9f18c7b4462ae0a9ddeced80853a354b899d7903  base
14009b654a0bb022d2cd0e3a0b768603de7c04b1266a21bdcd9b00209d0e73b6  host
c921290730cc40aa6ff1a9ab1c674f4fab1b936f481dbd2adb1c5cf90eed2d47  rust.inc
736415938afa6f9b177a567f12d70dbd561fd2cca62584cf8dea7283194357c4  services/files/Kamotsu.toml
46bcf4f01ad3fe979f3c38ce7d4c8c0687c121f614f94a538675554da9d978cb  services/files/Kotowari.toml
64677bf704f60faa2b2e24b977433b9dc374b649a1a359459796866f5337eac4  services/files/src/main.mkt
9e2a5e3d2316e5638c88d67700dbb16f79f3c538f4935b0c1567b59a177be267  services/files/src/main.spec.mkt
DIGESTS

# The digests below were taken from checkout.py on the same three files.
mkdir -p pins/patches trees
p=$work/pins t=$work/trees
for name in sha2 norito simdutf8; do
    mkdir "trees/$name"
    printf '%s\n' "$name" >"trees/$name/lib"
    chmod 644 "trees/$name/lib"
    case "$name" in
        sha2) hash=0000000000000000000000000000000000000000000000000000000000000000;;
        norito) hash=a7c6a0905ffc5052cd3a78aaf6dc77108f025c0b4e630aa96f8e0ef495f48f17;;
        simdutf8) hash=82b43dc20e96d6da29eef28e1f6bc6105094f173ee824b00607eb65601ba51d9;;
    esac
    cat >>pins/export-sources.toml <<PIN
[libraries.$name]
url = "https://github.com/org/$name.git"
revision = "0123456789abcdef0123456789abcdef01234567"
sha256 = "$hash"
PIN
done
echo diff >pins/patches/edit.patch
cat >pins/sources.toml <<'PATCH'
[release.sha2]
patch = "edit.patch"
patch_sha256 = "7c4604d03f399eac32a48edbb7be1710838b70c83ad0e94b60137920945d6c40"
sha256 = "cfa3c6d1f500074da52edf89b97c55eda27c145d5ed5ef846ea82063c81e360b"
PATCH
"$bin" libraries "$p" "$t" >pins.json
jq -e 'length == 3 and .sha2 == "cfa3c6d1f500074da52edf89b97c55eda27c145d5ed5ef846ea82063c81e360b"' pins.json >/dev/null
chmod +x trees/sha2/lib
reject libraries "$p" "$t"
chmod 644 trees/sha2/lib
mkdir trees/norito/.git
reject libraries "$p" "$t"
rmdir trees/norito/.git
ln -s lib trees/norito/alias
reject libraries "$p" "$t"
unlink trees/norito/alias
echo extra >trees/norito/lib
reject libraries "$p" "$t"
echo norito >trees/norito/lib
"$bin" libraries "$p" "$t" >again
cmp pins.json again
echo changed >>pins/patches/edit.patch
reject libraries "$p" "$t"
echo diff >pins/patches/edit.patch
echo 'extra = "field"' >>pins/export-sources.toml
reject libraries "$p" "$t"

mkdir job
echo '{}' >job/lean
echo '{}' >job/rust
echo null >job/libraries
for n in gate files echo crypto tls; do
    echo '{"codegen":{"target":"target"},"toolchain":{"build":"build"}}' >"job/$n.ofuda"
    echo '{"equal":3,"bodies":3,"matched":4,"compared":6,"total":6,"additional":1,"recognized":1}' >"job/$n.row"
done
"$bin" report "$work/job" windows-services 'host declarations release cache' >report.json
jq -e '.producer.build == "build" and .producer.target == "target" and .host_questions and .reused_oleans and
    .declarations and .totals.compared == 30 and .totals.matched == 20 and (.packages.gate.ofuda_sha256|length)==64' report.json >/dev/null
"$bin" complete report.json >summary.log
grep -q '^Compared 15/15 bodies, 30/30 goals.' summary.log
sed 's/"equal":3/"equal":2/' job/files.row >job/gate.row
"$bin" report "$work/job" windows-services 'host declarations release cache' >report.json
"$bin" summary report.json >summary.log
grep -q '^Compared 14/15 bodies' summary.log
reject complete report.json
for field in target build; do
    sed "s/\"$field\":\"$field\"/\"$field\":\"changed\"/" job/files.ofuda >job/gate.ofuda
    reject report "$work/job" windows-services 'host release'
done
echo "Checked printer boundaries, service fixtures, source pins, producer agreement and refusal handling."
