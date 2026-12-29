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
    bin=$tmp/target/debug/reader_ranks
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$tmp"
cp "$here/synthetic/scalar.lean.in" scalar
cp "$here/synthetic/sites.json" sites
xxd -r -p "$here/synthetic/words.hex" > code
render() {
    "$bin" domains "$1" "$2" "$here/Prefix.lean.inc" "$3" \
        "$here/../acyclic_progress_domains.lean.inc" "$here/Domain.lean.inc" "$here/../../core_axioms.lean.inc"
}
reject() {
    rc=0
    render "$@" >bad 2>errors || rc=$?
    test "$rc" = 1
    test ! -s bad
    grep -q 'invalid reader paths' errors
}
render sites scalar code >packet
test "$(shasum -a 256 packet | cut -d' ' -f1)" = d6c39a5fada66874e0599766f02bfac4e4b8750052ac3fef9cd19a27b0e41623
jq -e '.[2:] == [4104,2048,6208] and (.[1]|length)==18 and
       .[1][0].typed_input_registers == [3] and .[1][3].callee_save_crossing' packet >/dev/null
"$bin" prefix sites scalar "$here/Prefix.lean.inc" >paths
grep -q 'Paths.either v5 v6' paths
grep -q 'entryFinishes w.size w.first w.last w.mode 0 w.bytes' paths
for change in '.path_lengths[0]+=1' '.instruction_bound_including_ret-=1' \
    '.functions[2][4]=false' '.functions[3][2]=12' '.starts|=reverse' \
    'del(.sites[0])' 'del(.sites[2])' '.sites[2].address+=4' '.sites[1].target+=4' \
    '.sites[2].caller="payload::get_span"' '.excluded_fixture_sites[0].address+=4'
do
    jq "$change" sites > changed
    reject changed scalar code
done
for change in 's/initialBytes a1/observe a1/' 's/142 : Nat/141 : Nat/' \
    's/v4 || v7/v1 || v7/' 's/v8 = true/v7 = true/'
do
    sed "$change" scalar > altered
    reject sites altered code
done
for change in 's/23008052/43008052/' 's/e30313aa/e30312aa/' 's/00feff97/c0035fd6/'
do
    sed "$change" "$here/synthetic/words.hex" | xxd -r -p > edited
    reject sites scalar edited
done
cp code extra
printf 'junk' >>extra
reject sites scalar extra
echo 'Checked the typed entry, callee-save handoff, 18 prefix calls, UTF call and 19 refusals.'

cp "$here/synthetic/composed.json" graph
xxd -r -p "$here/synthetic/composed.hex" >bodies
compose() {
    "$bin" compose "$1" "$2" "$here/Composed.lean.inc"
}
reject_graph() {
    rc=0
    compose "$@" >bad 2>errors || rc=$?
    test "$rc" = 1
    test ! -s bad
    grep -q 'invalid reader paths' errors
}
compose graph bodies >certificate
test "$(shasum -a 256 certificate | cut -d' ' -f1)" = 3a94f8676280858f73eac14903dbf578b5f9fa783560e5c0f667ba02e7e53533
jq -e '.[3:] == [62,21,4612,4548] and (.[2]|length) == 23 and
       .[1][4] == [4352,288] and .[1][7] == [4544,580]' certificate >/dev/null
for change in '.sites[0].target+=4' '.sites+=[.sites[0]]' 'del(.sites[2])' \
    '.functions[0][1]+=4' '.functions|=reverse' '.probes+=[4096]' '.other+=4' \
    '.starts|=reverse' '.public=0' '.sites[0].caller="wrong"'
do
    jq "$change" graph >changed
    reject_graph changed bodies
done
for change in '1s/1f2003d5/00000014/' '1s/1f2003d5/00000054/' '5s/cfffff97/00000094/' \
    '5s/7f030014/80030014/' '8s/7a030094/7b030094/'
do
    sed "$change" "$here/synthetic/composed.hex" | xxd -r -p >edited
    reject_graph graph edited
done
echo 'Checked 18 composed entries, 23 transfers, nested call costs and 15 refusals.'
