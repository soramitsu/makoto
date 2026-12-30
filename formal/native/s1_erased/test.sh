#!/bin/sh
# Exercise the transport without Lean, a Rust toolchain or a proof cache.
set -eu
export LC_ALL=C
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
case $# in
    0) cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
       "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
       bin=$tmp/target/debug/s1_erased ;;
    1) case "$1" in /*) bin=$1 ;; *) bin=$PWD/$1 ;; esac ;;
    *) echo 'usage: test.sh [CHECKER]' >&2; exit 2 ;;
esac
cd "$tmp"
reject() {
    if "$bin" "$@" >out 2>err; then echo "accepted $*" >&2; exit 1; fi
    test ! -s out && test -s err
}
for key in base parents roots fixtures targets slots probes; do
    "$bin" plan "$key" >"$key"
done
test "$(wc -l <fixtures)" -eq 13
test "$(sort -u targets | wc -l)" -eq 273
test "$(wc -l <slots)" -eq 20
test "$(wc -l <probes)" -eq 13
test "$(wc -l <parents)" -eq 5
head -n 4 parents | cmp - base
reject plan foo
reject manifest ../ghostarms
"$bin" manifest ghostarms | grep -Fx 'name = "ghostarms"' >/dev/null
printf 'Parent P2\nP3\nErasedPrinter M1 M2\nM3\n' >order
printf 'Parent Parent.lean\nP2 P2.lean\nP3 P3.lean\n' >all
head -n 2 all >reused
"$bin" layers order reused >actual
printf 'P3\nErasedPrinter M1 M2\nM3\n' | cmp - actual
"$bin" modules order all >actual
printf 'M1\nM2\nM3\n' | cmp - actual
: >empty
"$bin" layers order empty | cmp - order
printf 'fn carrier(a) {}\r\nfn check(' >src
"$bin" rust src >actual
printf 'fn carrier(a) {}\n' | cmp - actual
printf 'fn check(' >>src
reject rust src
reject lean src
printf 'private def spelled a\nprivate def functions b\n' >src
"$bin" lean src >actual
tail -n 2 actual >trailer
printf 'private def spelled a\ndef erasedRows := shown\n' | cmp - trailer
printf 'src\n' >files
"$bin" snapshot files >first
echo change >>src
"$bin" snapshot files >second
if cmp -s first second; then exit 1; fi
printf 'none\n' >files
reject snapshot files
printf '[1,2]\r\n' >raw
"$bin" core raw >actual
printf '[1,2]' | cmp - actual
cat >core <<'JSON'
{"fns":[0,1,2,3,4,{"ensures":[{"prop":true,"a":1}],"requires":[],"body":[{"kind":{"Ghost":{"If":{"cond":false}}}},{"kind":{"Ghost":{"AssertBy":{}}}},{"kind":{"Return":{"value":{"Const":{"Bool":true}}}}}]}]}
JSON
"$bin" invalid core 2 >actual
grep -F '"requires":[{"a":1,"prop":false}]' actual >/dev/null
"$bin" invalid core 0 >actual
grep -F '"Bool":false' actual >/dev/null
reject invalid core 3
reject invalid core 14
reject changed core 0
reject changed core 8

# Keep the expected trailers independent of the checker. The first
# probe contributes two rows and the next the remaining 508.
awk 'BEGIN {for(i=1;i<=510;i++)print "row",i}' >production
head -n 2 production >DataErasedProbe
tail -n +3 production >DataErasedRuntimeProbe
n=1
while read -r name _args; do
    if [ "$n" -gt 1 ]; then sed -n "${n}p" "$here/expected" >>"$name"; fi
    n=$((n+1))
done <probes
"$bin" check . >report
cmp "$here/expected" report
printf 'row 2\nrow 1\n' >DataErasedProbe
reject check .
head -n 2 production >DataErasedProbe
cp production saved
head -n 509 saved >production
reject check .
cp saved production
echo extra >>production
reject check .
cp saved production
echo unexpected >>DataErasedEvidenceProbe
reject check .
sed -n '9p' "$here/expected" >DataErasedEvidenceProbe
"$bin" check . | cmp - report
echo changed >>DataErasedSafetyProbe
reject check .
echo 'Checked parent reuse, printers, Core edits and ordered erasure reports'
