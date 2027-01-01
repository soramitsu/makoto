#!/bin/sh
# Run the audit on the ten entries, then on changed reports and Core, which
# it has to refuse.
#   test.sh [PROGRAM [CORES]]
# Without PROGRAM the audit is built with makoto-seed from MAKOTO_TOOLS
# (target/toolchain). CORES holds NAME.json for each entry. Without it the
# Core comes from `makotoc emit-core`. The outputs and the digest of the
# 65,793 statuses below were recorded from the Rust interpreter. The digest
# is also in docs/native-proof-tasks.md. Needs jq, xxd and shasum.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd -- "$here/../../../.." && pwd -P)
[ "$#" -le 2 ] || { echo "usage: test.sh [PROGRAM [CORES]]" >&2; exit 2; }
absolute() { case $1 in /*) echo "$1" ;; *) echo "$PWD/$1" ;; esac; }
tmp=$(mktemp -d "${TMPDIR:-/tmp}/pair-audit-test.XXXXXXXX")
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "pair_audit/test.sh: $*" >&2; exit 1; }
compiler=${MAKOTO_TOOLS:-$root/target/toolchain}/makoto-seed
if [ "$#" -ge 1 ]; then program=$(absolute "$1"); else
    [ -x "$compiler" ] || fail "missing Makoto compiler $compiler"
    program=$tmp/pair-audit
    sh "$here/build.sh" "$compiler" "$program"
fi
mkdir "$tmp/cores"
if [ "$#" = 2 ]; then
    cp "$2"/*.json "$tmp/cores/"
else
    for name in transfer search divrem mask codec fill ledger octet workspace pair; do
        case $name in
            octet|workspace|pair) package=$root/formal/native/windows/fixtures/$name ;;
            *) package=$root/examples/$name ;;
        esac
        cp -R "$package" "$tmp/$name"
        KAMOTSU_EVIDENCE_CACHE=off "${MAKOTOC:-makotoc}" emit-core "$tmp/$name" > "$tmp/cores/$name.json"
    done
fi
cd "$tmp"

digest() { { printf 'makoto.core.v1\000'; tr -d '\n' < "$1"; } | shasum -a 256 | cut -d' ' -f1; }
entry() {
    printf '%s"%s":{"core":"sha256:%s","stdout_hex":"%s","exit_status":%s}' "$separator" "$1" \
        "$(digest "cores/$1.json")" "$(printf '%b' "$3" | xxd -p | tr -d '\n')" "$2"
    separator=,
}
separator=''
{
    printf '{"entries":{'
    entry transfer 0 'true 70 50\nfalse 70 50\nfalse 70 18446744073709551614\n'
    entry search 0 '3\nnone\n0\n5\nnone\nfound at 4\n'
    entry divrem 0 '-3\n-1\n-3\n1\nundefined\nundefined\nundefined\n'
    entry mask 0 '61455\n61680\n'
    entry codec 0 '48879\n52 18\n'
    entry fill 0 '0 7 7 7 \n0 7 7 7 \n3 3 7 7 \n'
    entry ledger 0 'true\n70\n50\n30\nfalse\n'
    entry octet 77 ''
    entry workspace 36 ''
    entry pair 16 ''
    printf '}}\n'
} > report

statuses=3939c501509adb7c121268d6fa0f5fe954397388d99b139f3fa12c2aa76df35e
pair=$(digest cores/pair.json)
"$program" --suite report cores > suite 2> error || { cat error >&2; fail 'the ten entries'; }
grep -Fqx 'pair-audit: checked 131858 runs' error || fail 'another number of runs'
"$program" "sha256:$pair" cores/pair.json > single 2> error || { cat error >&2; fail 'the pair entry'; }
grep -Fqx 'pair-audit: checked 65793 runs' error || fail 'another number of runs for pair'
for result in suite single; do
    [ "$(shasum -a 256 < "$result" | cut -d' ' -f1)" = "$statuses" ] || fail "$result: other exit statuses than the recorded ones"
done
echo 'PASS 131,858 runs of the ten entries and the recorded statuses'

refused=0
refuse() {
    message=$1
    shift
    status=0
    "$program" "$@" > partial 2> error || status=$?
    [ "$status" = 1 ] && [ ! -s partial ] || fail "accepted: $message"
    grep -Fq -- "$message" error || { cat error >&2; fail "expected: $message"; }
    refused=$((refused+1))
}
reported() { jq -c "$2" report > changed; refuse "$1" --suite changed cores; }
reported 'transfer: the Core digest is not the one of the report' '.entries.transfer.core="sha256:"+("0"*64)'
reported 'transfer: the Core digest is not the one of the report' '.entries.transfer.core=.entries.search.core'
reported 'transfer: no Core digest in the report' '.entries.transfer.core=1'
reported 'transfer: another exit status in the report' '.entries.transfer.exit_status=1'
reported 'transfer: another exit status in the report' '.entries.transfer.exit_status="0"'
reported 'transfer: input : another output' '.entries.transfer.stdout_hex|=sub("^74";"75")'
reported 'transfer: input : another output' '.entries.transfer.stdout_hex|=.[2:]'
reported 'search: input : another output' '.entries.search.stdout_hex=.entries.transfer.stdout_hex'
reported 'octet: output in the report of an entry without any' '.entries.octet.stdout_hex="00"'
reported 'octet: another exit status in the report' '.entries.octet.exit_status=78'
reported 'expected ten entries' 'del(.entries.pair)'
reported 'expected ten entries' '.entries.other=.entries.pair'
reported 'transfer: not an entry of the report' '.entries.other=.entries.transfer|del(.entries.transfer)'
reported 'expected ten entries' '{}'
reported 'report: not an object' '[]'
printf '{' > changed
refuse 'pair-audit: report: ' --suite changed cores
refuse 'report: cannot read a file' --suite absent cores
refuse 'transfer: cannot read a file' --suite report absent
refuse 'pair: the Core digest is not the one of the report' "$pair" cores/pair.json
refuse 'usage: pair-audit' "sha256:$pair"
refuse 'usage: pair-audit' "sha256:$pair" cores/pair.json more
refuse 'usage: pair-audit' --suite report
refuse 'usage: pair-audit' --suite report cores more

# Core with other behavior, under its own digest.
other() {
    jq -cS "$2" cores/pair.json > changed
    refuse "$1" "sha256:$(digest changed)" changed
}
body='(.fns[]|select(.name.name=="main").body)'
# The arguments of the subtraction change places, the program reads once
# only, and it reads a third time without a use of the byte.
other 'pair: input 0001: another exit status' \
    "$body|=map(if .site==10 then .kind.Call.args|=[.[0],.[1],.[3],.[2]] else . end)"
other 'pair: input 0000: another exit status' \
    "$body|=map(if .site==5 then .kind={Let:{dst:4,rv:\"None\"}} else . end)"
other 'pair: input 0000: another number of reads' '(.fns[]|select(.name.name=="main"))|=(
    (.locals|length) as $local | (.body|length-1) as $last |
    .locals+=[.locals[4]|.origin={Temp:([$last,$local]|max)}] |
    .body=.body[:$last]+[(.body[3]|.site=11|.kind.Call.dst=$local),(.body[$last]|.site=12)])'
jq -S . cores/pair.json > changed
refuse 'pair: ' "sha256:$(digest changed)" changed
head -c 2000 cores/pair.json > changed
refuse 'pair: no canonical Core' "sha256:$(digest changed)" changed
echo "PASS $refused refused reports, programs and calls"

# An interpreter in another form is not patched.
tree=$tmp/tree
mkdir -p "$tree/formal/native/windows" "$tree/toolchain"
cp -R "$here" "$tree/formal/native/windows/"
cp -R "$root/toolchain/interp" "$tree/toolchain/"
awk '{ gsub(/if x\.live \{/, "if x.live  {"); print }' "$root/toolchain/interp/int_exec.mkt" > "$tree/toolchain/interp/int_exec.mkt"
if sh "$tree/formal/native/windows/pair_audit/build.sh" "$compiler" "$tmp/unbuilt" 2> error; then fail 'patched another interpreter'; fi
grep -Fq 'int_exec.mkt is not in the form that the audit knows' error || { cat error >&2; fail 'another refusal'; }
echo 'PASS changed interpreter refused'
