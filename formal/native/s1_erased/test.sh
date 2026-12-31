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
# The transport controls write a file named src beside the other fixtures.
mkdir "$tmp/cases"
cd "$tmp/cases"
reject() {
    if "$bin" "$@" >out 2>err; then echo "accepted $*" >&2; exit 1; fi
    test ! -s out && test -s err
}
for key in base package files parents roots fixtures targets slots probes releases; do
    "$bin" plan "$key" >listing
    mv listing "$key"
done
test "$(wc -l <fixtures)" -eq 23
test "$(sort -u targets | wc -l)" -eq 448
test "$(wc -l <slots)" -eq 31
test "$(wc -l <probes)" -eq 21
grep -Fx 'ghostorder DataErasedOrder' fixtures >/dev/null
grep -Fx 'ghostorder 5' slots >/dev/null
grep -Fx 'DataErasedForallProbe ghostforall prost ghosttree ghostchoice ghostlocals ghostdeep ghostfinite ghostnamed ghostorder' probes >/dev/null
test "$(wc -l <parents)" -eq 7
head -n 4 parents | cmp - base
head -n 5 parents | cmp - files
test "$(tail -1 package)" = DataPackage
test "$(wc -l <roots)" -eq 6
test "$(sort -u releases | wc -l)" -eq 11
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

# Reserve the last function header and 13 goals for the mixed proof.
# Keep the expected trailers independent of the checker.
awk 'BEGIN {for(i=1;i<=687;i++)print "row",i}' >production
head -n 2 production >DataErasedProbe
sed -n '3,673p' production >DataErasedRuntimeProbe
tail -n 14 production >DataErasedForallProbe
# Production printer order and terminal summary order differ.
set -- 0 2 3 4 5 9 10 11 12 13 14 15 16 18 19 20 21 22 6,7 8 17
while read -r name _args; do
    if [ "$1" != 0 ]; then sed -n "${1}p" "$here/expected" >>"$name"; fi
    shift
done <probes
test "$#" -eq 0
"$bin" check . >report
cmp "$here/expected" report
printf 'row 2\nrow 1\n' >DataErasedProbe
reject check .
head -n 2 production >DataErasedProbe
cp production saved
head -n 686 saved >production
reject check .
# Even matching streams must fail if both omit the mixed proof.
head -n 673 saved >production
cp DataErasedForallProbe complete
tail -n 1 complete >DataErasedForallProbe
reject check .
cp complete DataErasedForallProbe
cp saved production
echo extra >>production
reject check .
cp saved production
echo unexpected >>DataErasedEvidenceProbe
reject check .
sed -n '12p' "$here/expected" >DataErasedEvidenceProbe
"$bin" check . | cmp - report
for probe in DataErasedFailureProbe DataErasedSubrangeProbe DataErasedDivideProbe DataErasedLoopProbe; do
    cp "$probe" backup
    sed '1d' backup >"$probe"
    reject check .
    cp backup "$probe"
done
echo changed >>DataErasedSafetyProbe
reject check .
echo 'Checked parent reuse, printers, Core edits and ordered erasure reports'

# Independent domains and bytes. Numbering follows Core declaration order
# even when a lemma appears before the first function in the Ofuda.
"$bin" release ghostorig >bare.toml
"$bin" manifest ghostorig | sed '/^\[capabilities\]/,$d' >trimmed
cmp trimmed bare.toml
reject release ghostrefusal
printf 'assert x == y; assert x == y;\n' >statement
"$bin" refusal statement >edited
printf 'assume x == y; assert x == y;\n' | cmp - edited
reject refusal core
digest() {
    if command -v sha256sum >/dev/null; then sha256sum
    else shasum -a 256
    fi | cut -c1-64
}
mkdir evidence receipt
a='{"name":{"module":"ledger","name":"a"}}'
b='{"name":{"module":"ledger","name":"unused"}}'
law='{"name":{"module":"proof","name":"law"}}'
make_core() {
    printf '{"fns":[%s,%s],"lemmas":[%s]}' "$a" "$1" "$law" >program
    pin=$({ printf 'makoto.core.v1\000'; cat program; } | digest)
}
make_core "$b"
printf 'witness' >proof
key=$({ printf 'makoto.evidence.v1\000'; cat proof; } | digest)
cp proof "evidence/$key"
zero=$(printf '%064d' 0)
goal() {
    printf '{"id":"%s","status":"proved","axioms":[],"evidence":"sha256:%s","goal":"sha256:%s"}' \
        "$1" "$key" "$zero"
}
bundle() {
    printf '{"base":"sha256:%s","core":"sha256:%s","assumptions":[],"obligations":[%s,%s,%s]}' \
        "$zero" "$pin" "$(goal 'proof::law#1')" "$(goal 'ledger::a#1')" "$(goal 'proof::law#2')" >ofuda
}
bundle
"$bin" receipts program ofuda evidence receipt >counts
printf '1\n0\n2\n' | cmp - counts
cmp receipt/counts counts
cmp receipt/core.json program
dd if=/dev/zero bs=32 count=1 2>/dev/null >zeros
cmp zeros receipt/base
for item in 0.0 2.0 2.1; do
    cmp proof "receipt/$item.cert"
    cmp zeros "receipt/$item.goal"
done
reject receipts program ofuda evidence receipt
bad_table() {
    mkdir partial
    reject receipts program "$1" evidence partial
    test ! -e partial/counts
    rm -r partial
}
for edit in 's/"proved"/"open"/' 's/"axioms":\[\]/"axioms":["added"]/' \
            's/"assumptions":\[\]/"assumptions":[1]/' 's/proof::law/missing::law/' \
            's/ledger::a#1/ledger::a/' 's/"goal":"sha256:0/"goal":"sha256:g/' \
            's/"base":"sha256:0/"base":"sha256:/' 's/"evidence":"sha256:/&..\//' ; do
    sed "$edit" ofuda >bad
    bad_table bad
done
printf x >>"evidence/$key"
bad_table ofuda
rm "evidence/$key"
bad_table ofuda
cp proof "evidence/$key"
make_core "$a"
bad_table ofuda
bundle
bad_table ofuda
echo 'Checked declaration order, receipt digests, source refusal and changed evidence.'
