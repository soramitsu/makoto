#!/bin/sh
# Compare packet, state and partition checks on short records. The
# expected values come from the earlier Python reader.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
work=$(mktemp -d)
# macOS sh can end early with status 0. Only a finished run may succeed.
finished=
trap 'status=$?; rm -rf "$work"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" -gt 0 ]; then bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
elif [ -n "${MAKOTO_DRIVER:-}" ]; then
    sh "$here/../../toolchain.sh" --ordinary "$MAKOTO_DRIVER" "$here" "$work/run_records" >&2
    bin=$work/run_records
else
    cp -R "$here/src" "$here/Kamotsu.toml" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    bin=$work/target/debug/run_records
fi
cd "$work"
count=0
accept() {
    expected=$1
    shift
    test "$("$bin" "$@")" = "$expected" || { echo "different answer: $*" >&2; exit 1; }
    count=$((count+1))
}
reject() {
    reason=$1
    shift
    rc=0
    "$bin" "$@" >out 2>err || rc=$?
    test "$rc" = 1
    test ! -s out
    test "$(cat err)" = "$reason" || { echo "different refusal: $(cat err)" >&2; exit 1; }
    count=$((count+1))
}
digest() {
    if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -c1-64
    else shasum -a 256 "$1" | cut -c1-64
    fi
}
pins() { printf '{"bytes":%s,"segments":%s,"sha256":"%s","steps":%s}' "$(wc -c <"$1" | tr -d ' ')" "$2" "$(digest "$1")" "$3"; }

# Three packets: one tag and three values, an empty one and one tag with
# two values. The last two form the second segment.
{ printf '\004\000\000\000\000\000\000\000\101\000\000\124\001\001\001\002'; head -c 28 /dev/zero; } >0.bin
{ head -c 16 /dev/zero
    printf '\010\000\000\000\000\000\000\000\000\000\000\000\001\001\000\001\200'; head -c 18 /dev/zero; } >1.bin
mkdir -p run seg/0 seg/1
cat 0.bin 1.bin >run/instructions.bin
cp 0.bin seg/0/instructions.bin
cp 1.bin seg/1/instructions.bin
cp run/instructions.bin seg/instructions.bin
pins run/instructions.bin 2 3 >pins
printf '[1,2]' >counts
printf '[0,1]' >all
printf '[1]' >last
printf '[0]' >first
printf '[1,0]' >reversed
printf '[0,0]' >twice
printf '[]' >empty
row0='{"index":0,"offset":0,"sha256":"cce472af28a416fba2eb388a7779f33427fff1899e4c3364afe24c294cd4f61b","size":44,"steps":1}'
row1='{"index":1,"offset":44,"sha256":"99e787e2ee0bb53c1ae0410594d08e97b08ab4fe854912c58baadb0cce5f1225","size":51,"steps":2}'
accept '[44,51]' spans pins counts run/instructions.bin
accept "[$row0,$row1]" packets pins counts . seg all segments
accept "[$row0,$row1]" packets pins counts . seg all continuous
accept "[$row1]" packets pins counts . seg last segments
accept '[]' packets pins counts . seg empty segments
reject 'wrong checked packet coverage' packets pins counts . seg reversed segments
reject 'wrong checked packet coverage' packets pins counts . seg twice segments
reject 'incomplete continuous run' packets pins counts . seg last continuous
sed 's/"steps":3/"steps":4/' pins >changed
reject 'schedule size' packets changed counts . seg all segments
sed 's/"segments":2/"segments":3/' pins >changed
reject 'schedule size' packets changed counts . seg all segments

# The recorded files may not be longer, shorter, linked or reordered.
{ cat 1.bin; printf x; } >seg/1/instructions.bin
reject 'wrong packet size' packets pins counts . seg last segments
accept "[$row0]" packets pins counts . seg first segments
head -c 50 1.bin >seg/1/instructions.bin
reject 'ordered event or bank mismatch in segment 1' packets pins counts . seg last segments
printf x >>seg/1/instructions.bin
reject 'ordered event or bank mismatch in segment 1' packets pins counts . seg last segments
rm seg/1/instructions.bin
reject 'wrong packet size' packets pins counts . seg last segments
ln -s ../../1.bin seg/1/instructions.bin
reject 'wrong packet size' packets pins counts . seg last segments
cat 1.bin 0.bin >seg/instructions.bin
reject 'ordered event or bank mismatch in segment 0' packets pins counts . seg all continuous
printf x >>seg/instructions.bin
reject 'wrong instruction stream size' packets pins counts . seg all continuous
cp 1.bin run/instructions.bin
reject 'wrong instruction stream size' packets pins counts . seg all segments

cat 0.bin 1.bin >stream
head -c 59 stream >changed
reject 'short packet header' spans pins counts changed
head -c 43 stream >changed
reject 'short packet body' spans pins counts changed
{ cat stream; printf '\000'; } >changed
reject 'trailing packet data' spans pins counts changed
{ printf '\005'; tail -c +2 stream; } >changed
reject 'different instruction archive' spans pins counts changed
{ head -c 13 stream; printf A; tail -c +15 stream; } >changed
reject 'bad packet extent' spans pins counts changed
{ head -c 14 stream; printf '\002'; tail -c +16 stream; } >changed
reject 'bad packet extent' spans pins counts changed
printf '[1,1]' >changed
reject 'trailing packet data' spans pins changed stream

# One call, a fallthrough, a direct branch and a return in both models.
mkdir obs
"$bin" controls 5 >obs/control.bin
test "$(digest obs/control.bin)" = a8d3bc9abc01a7a89adfdcb06bc4af995dcad8cbb60655edea7f34323ccaaf3a
count=$((count+1))
{ printf '{"DIR":1,"DIRCALL":1,"RET":1}\n'
    printf '\010\010\000\010\010\013\010\000\011\012'; } >states
head -c 816 /dev/zero >request
head -c 784 /dev/zero >obs/bank.bin
printf '\013\010\000\011\012' >obs/branches.bin
accept '{"bank_sha256":"0c37ddc45244523ca3b841e3ea85e147a1d35c6ae1cd767e8c30dabf057516fd","boot":"RESET","branch_sha256":"563bcf878efdf4c1634a2127530cea5c9b119979f2d1b275e9e2bb3798a2fee4","control_sha256":"a8d3bc9abc01a7a89adfdcb06bc4af995dcad8cbb60655edea7f34323ccaaf3a","differences_from_snapshot":3,"final":"RET","segments":[0],"steps":4,"taken":{"DIR":1,"DIRCALL":1,"RET":1}}' \
    observed regenerated obs states request first
reject 'unexpected raw branch states' observed snapshot obs states request first
printf '\010\010\000\010\010' >obs/branches.bin
accept '{"bank_sha256":"0c37ddc45244523ca3b841e3ea85e147a1d35c6ae1cd767e8c30dabf057516fd","boot":"DIRCALL","branch_sha256":"ff295b0723c4ae489e0ffbc3e8b5a51490bbcf1d1734f55131f94ca4877259d9","control_sha256":"a8d3bc9abc01a7a89adfdcb06bc4af995dcad8cbb60655edea7f34323ccaaf3a","differences_from_snapshot":0,"final":"DIRCALL","segments":[0],"steps":4,"taken":{"DIR":1,"DIRCALL":1,"RET":1}}' \
    observed snapshot obs states request first
"$bin" controls 4 >obs/control.bin
reject 'different controls' observed snapshot obs states request first
printf x >>obs/control.bin
reject 'invalid controls' observed snapshot obs states request first
"$bin" controls 5 >obs/control.bin
head -c 783 /dev/zero >obs/bank.bin
reject 'wrong initial register bank' observed snapshot obs states request first
head -c 785 /dev/zero >obs/bank.bin
reject 'missing initial bank' observed snapshot obs states request first
printf '\010' >>obs/branches.bin
reject 'invalid branch record' observed snapshot obs states request first

# The list of segment lengths comes from a Lean definition.
printf 'namespace X\ndef cuts : List Nat :=\n  [4, 20,\n   4]\n' >module
printf '{"segments":[{"start":0,"steps":4,"stop":8},{"start":8,"steps":20,"stop":2},{"start":2,"steps":4,"stop":9}]}' >plan
printf '[{"segments":[0],"steps":4},{"segments":[1],"steps":20},{"segments":[2],"steps":4}]' >rows
accept '[4,20,4]' cuts module plan rows
sed 's/[,:]/& /g' plan >changed
accept '[4,20,4]' cuts module changed rows
sed 's/20/2 0/' module >changed
reject 'missing projected partition' cuts changed plan rows
sed 's/20/21/' module >changed
reject 'wrong projected partition' cuts changed plan rows
sed 's/def cuts/ def cuts/' module >changed
reject 'missing projected partition' cuts changed plan rows
{ cat module; echo 'def cuts : List Nat := [4]'; } >changed
reject 'missing projected partition' cuts changed plan rows
sed 's/"start":2/"start":3/' plan >changed
reject 'inconsistent PC at segment cut' cuts module changed rows
sed 's/"steps":20/"steps":19/' rows >changed
reject 'wrong projected partition' cuts module plan changed
sed 's/\[2\]/[1]/' rows >changed
reject 'segments out of order' cuts module plan changed

# A published run of 33 segments, and what a second check found.
i=0
: >known
while [ "$i" -lt 33 ]; do
    [ "$i" = 0 ] || printf ',' >>known
    printf '{"index":%s,"memory":{"sha256":"m%s"},"response_sha256":"r%s","trace":{"sha256":"p%s"}}' "$i" "$i" "$i" "$i" >>known
    i=$((i+1))
done
printf '{"request_sha256":"boot","result":"00ff","segments":[%s]}' "$(cat known)" >again
printf '{"registers":{"total":5},"request_sha256":"boot","result":"00ff","segments":[%s]}' "$(cat known)" >checked
accept "$(cat again)" reference checked again
sed 's/"m7"/"m8"/' again >changed
reject 'different native reference' reference checked changed
reject 'different native reference' reference checked checked

# Every segment needs the published state, the last one also the result.
printf '{"index":3,"memory":{"sha256":"m3"},"request_sha256":"q3","response_sha256":"r3","trace":{"sha256":"p3"}}' >third
printf '{"index":32,"memory":{"sha256":"m32"},"request_sha256":"q32","response_sha256":"r32","trace":{"sha256":"p32"}}' >final
printf '[[1,13958643712,0],"00","00ff"]' >fields
accept '{"index":3,"memory":"m3","pc":"p3","request":"q3","response":"r3"}' visible segments 3 again third fields
accept '{"index":3,"memory":"m3","pc":"p3","request":null,"response":"r3"}' visible continuous 3 again third fields
accept '{"index":32,"memory":"m32","pc":"p32","request":"q32","response":"r32"}' visible segments 32 again final fields
reject 'changed native observation 4' visible segments 4 again third fields
sed 's/"p3"/"p4"/' third >changed
reject 'changed native observation 3' visible continuous 3 again changed fields
printf '[[1,13958643716,0],"00","00ff"]' >changed
reject 'different publication' visible segments 32 again final changed
accept '{"index":3,"memory":"m3","pc":"p3","request":"q3","response":"r3"}' visible segments 3 again third changed
printf '[[1,13958643712,0],"00","00fe"]' >changed
reject 'different publication' visible continuous 32 again final changed

# The report of a run counts the packets and the branch samples.
printf '{"profile":"regenerated"}' >versions
printf '[%s]' "$("$bin" visible segments 32 again final fields)" >shown
printf '[{"index":32,"offset":0,"sha256":"s","size":51,"steps":2}]' >matched
printf '[{"final":"RET","steps":2}]' >sampled
pin=$(digest stream)
reference=$(digest checked)
accept "{\"boot_sha256\":null,\"final_pc\":13958643712,\"full_schedule\":false,\"matched_packets\":$(cat matched),\"mode\":\"tail\",\"observations\":$(cat sampled),\"packet_bytes\":51,\"packet_reference_sha256\":\"$pin\",\"profile\":\"regenerated\",\"reference_sha256\":\"$reference\",\"result\":\"00ff\",\"samples\":3,\"steps\":2,\"uninterrupted\":false,\"visible\":$(cat shown)}" \
    report regenerated tail pins versions checked shown matched sampled
i=0
: >shown
while [ "$i" -lt 33 ]; do
    [ "$i" = 0 ] || printf ',' >>shown
    printf '{"index":%s}' "$i" >>shown
    i=$((i+1))
done
printf '[%s]' "$(cat shown)" >complete
printf '[{"final":"DIRCALL","steps":2}]' >snapshot
accept "{\"boot_sha256\":\"boot\",\"final_pc\":13958643712,\"full_schedule\":true,\"matched_packets\":$(cat matched),\"mode\":\"continuous\",\"observations\":$(cat snapshot),\"packet_bytes\":51,\"packet_reference_sha256\":\"$pin\",\"profile\":\"regenerated\",\"reference_sha256\":\"$reference\",\"result\":\"00ff\",\"samples\":3,\"steps\":2,\"uninterrupted\":true,\"visible\":$(cat complete)}" \
    report snapshot continuous pins versions checked complete matched snapshot
reject 'wrong return kind' report snapshot tail pins versions checked complete matched sampled
reject 'wrong return kind' report regenerated tail pins versions checked complete matched snapshot
printf '[{"final":"RET","steps":1}]' >changed
reject 'wrong number of branch samples' report regenerated tail pins versions checked complete matched changed

# The joined branch bytes of all processes have one opening byte.
printf '{"mode":"segments"}' >stats
printf '[1,2]' >cut
printf '{"sha256":"plan"}' >schedule
{ printf '1\n'; printf '\013\004\011\012'; } >spliced
{ printf '{"DIR":1}\n'; printf '\010\000\010\010'; printf '\013\004\011\012'; } >predicted
accept "{\"derived_splice\":{\"branch_sha256\":\"$(tail -c 4 spliced >wire; digest wire)\",\"changed_fallthroughs\":1,\"omitted_resets\":1,\"proof_sha256\":\"$(digest module)\",\"samples\":4,\"schedule_sha256\":\"plan\",\"steps\":[1,2],\"taken\":{\"DIR\":1}},\"mode\":\"segments\"}" \
    splice pins stats module schedule cut spliced predicted
{ printf '1\n'; printf '\010\000\010\010'; } >changed
reject 'wrong spliced wire' splice pins stats module schedule cut changed predicted
{ printf '1\n'; printf '\013\004\011'; } >changed
reject 'wrong spliced wire' splice pins stats module schedule cut changed predicted
sed 's/"steps":3/"steps":4/' pins >changed
reject 'wrong spliced wire' splice changed stats module schedule cut spliced predicted
printf '[1,258]' >list
"$bin" words list >out
test "$(od -An -v -tu1 out | tr -s ' \n' ' ')" = ' 1 0 0 0 0 0 0 0 2 1 0 0 0 0 0 0 '
count=$((count+1))
printf '[1,-1]' >list
reject 'invalid run records' words list
reject 'invalid run records' other
echo "Checked $count packet, state and partition cases."
finished=yes
