#!/bin/sh
# Independent dependency, readiness and report checks for the batch proofs.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if test "$#" = 0; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    bin="$work/target/debug/lean_schedule"
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$work"
deny() {
    reason=$1
    shift
    if "$bin" "$@" >out 2>diagnostic || test -s out; then
        echo "accepted invalid input $*" >&2
        exit 1
    fi
    if [ -n "$reason" ]; then grep -Fq "$reason" diagnostic; fi
}
select_jobs() {
    printf '%b' "$1" >status
    "$bin" select plan status >observed
    printf '%s\n' "$2" | cmp - observed
}

# The leaves become available in submission order after Start finishes.
printf 'End\nB\nA\nStart\n' >names
printf 'import A\nimport B\n' >End.lean
printf 'import Start\n' >B.lean
printf '  import\tStart -- direct dependency\r\n' >A.lean
printf 'import Std\n' >Start.lean
"$bin" graph names End.lean B.lean A.lean Start.lean >plan
printf '4\n2 0\n1 0\n3 1\n3 2\n' | cmp - plan
select_jobs '\000\000\000\000' '[3]'
# Failure of Start never marks it done. No dependent may be submitted.
select_jobs '\000\000\000\001' '[]'
select_jobs '\000\000\000\002' '[1,2]'
"$bin" ready plan status >job-ids
printf '1\n2\n' | cmp - job-ids
select_jobs '\000\001\002\002' '[]'
select_jobs '\000\002\002\002' '[0]'
select_jobs '\002\002\002\002' '[]'
printf '\001\000\000\002' >status
deny '' select plan status
printf '5\n' >plan
select_jobs '\000\000\000\000\000' '[0,1,2]'
select_jobs '\001\001\000\000\000' '[2]'
printf '\001\001\001\001\000' >status
deny '' select plan status
: >empty
deny empty graph empty
printf 'A\nA\n' >bad
deny duplicate graph bad A.lean A.lean
printf 'A\n' >bad
deny 'missing Lean import in A' graph bad A.lean
printf 'import B C\n' >changed
deny 'unexpected import in A' graph bad changed
printf 'A\nB\n' >bad
printf 'import B\n' >first
printf 'import A\n' >second
"$bin" graph bad first second >plan
printf '\000\000' >status
deny 'cyclic Lean imports' select plan status
printf '["Lean","Lean"]' >versions
"$bin" versions versions | grep -qx ok
printf '["Lean","other"]' >versions
deny 'different Lean versions' versions versions

printf '{"A.lean":"abc"}' >old
printf '{"A.lean":"abc","B.lean":"def"}' >new
printf 'A\nB\nA\nBridge\n' >names
"$bin" join old new names >joined
printf 'A\nB\nBridge\n' | cmp - joined
deny 'common modules differ' join new old names
printf '{"A.lean":"def"}' >edited
deny 'common modules differ' join old edited names
printf '0x30' >start
printf '0x34' >shifted
printf 'def guard := @GUARD@\n' >template
printf true >guard
printf 'def guard := true\n' >wrapper
printf 'import Wrapper\n' >timed
"$bin" driver start start template guard timed wrapper timed | grep -qx ok
deny disconnected driver start shifted template guard timed wrapper timed
deny 'driver expressions differ' driver start start template guard timed template timed
deny 'driver expressions differ' driver start start template guard timed wrapper empty

plan=$here/dependencies.json
printf Linked >label
echo "'NiuePay.Batch.linkedBatch' depends on axioms: [propext, Classical.choice, Quot.sound]" >log
cat log log >twice
"$bin" proof "$plan" label twice >actual
printf '["%s"]' "$(cat log)" | cmp - actual
echo "'NiuePay.Batch.linkedBatch' depends on axioms: [propext, Quot.sound]" >edited
deny 'unexpected proof' proof "$plan" label edited
printf GroupedReturns >label
last="'NiuePay.A64.Grouped.lastEdge' depends on axioms: [propext]"
every="'NiuePay.A64.Grouped.everyCall' does not depend on any axioms"
printf 'warning: unused\r\n%s\r\n%s\n' "$every" "$last" >log
"$bin" grouped "$plan" label log >actual
"$bin" project "$plan" label log | cmp - actual
printf '["%s","%s"]' "$last" "$every" | cmp - actual
cat log log >twice
deny 'unexpected proof' grouped "$plan" label twice
for suffix in "'NiuePay.A64.Grouped.everyCall' ?" 'sorry' 'error:'; do
    { cat log; echo "$suffix"; } >edited
    deny 'proof' grouped "$plan" label edited
done
printf FrameBytes >label
"$bin" grouped "$plan" label empty >actual
printf '[]' | cmp - actual
printf FrameByte >label
deny '' grouped "$plan" label empty
# Exercise actual worker completion and failure signalling with the same
# diamond. No archived tool is involved.
mkdir worker compiler build
cp Start.lean End.lean A.lean B.lean build/
printf 'End\nB\nA\nStart\n' >worker/order
cat >compiler/lean <<'TOOL'
#!/bin/sh
set -eu
if [ "$1" = --version ]; then echo test; exit; fi
case $5 in
    Start.lean) if [ -e reject ]; then exit 47; fi ;;
    A.lean|B.lean) test -f Start.olean ;;
    End.lean) test -f A.olean && test -f B.olean || exit 48 ;;
esac
echo done >"$4"
TOOL
cat >compiler/leanchecker <<'TOOL'
#!/bin/sh
test -s "$1.olean"
TOOL
chmod +x compiler/lean compiler/leanchecker
workers() {
    bash "$here/compile.sh" "$PWD/worker" "$PWD/build" "$PWD/compiler" "$bin" /missing /missing
}
workers
test -s build/End.olean
mv worker worker1
mv build build1
mkdir worker build
cp worker1/order worker/
cp build1/*.lean build/
touch build/reject
rc=0
workers || rc=$?
test "$rc" = 47
test ! -e build/A.olean
test ! -e build/B.olean
test ! -e build/End.olean
echo 'Checked the diamond schedule, worker failures, invalid graphs, versions, shared files, drivers and dependency reports.'
