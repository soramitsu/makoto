#!/bin/sh
# Archive-independent host controls. The full jobs additionally require
# trusted proof trees, package evidence, Lean and leanchecker.
set -eu
set -f
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
audit=$here/../../lean/audit/S1
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    bin=$(sh "$audit/service_build.sh" s1_host "$tmp")
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$tmp"
reject() {
    rc=0
    "$bin" "$@" >partial 2>err || rc=$?
    test "$rc" = 1
    test ! -s partial
}
export S1_HOST="$bin"
cp "$here/jobs" jobs.list
count=0
while read -r task kind args; do
    printf 'work' >flags
    for key in $args; do
        case "$key" in \?*) ;; *) printf ' %s' "$key" >>flags;; esac
    done
    test "$("$bin" options "$here/jobs" "$task" flags)" = "$kind"
    if [ "$kind" != wake ]; then printf ' jobs' >>flags; fi
    for key in $args; do
        case "$key" in \?*) printf ' %s' "${key#?}" >>flags;; esac
    done
    test "$("$bin" options "$here/jobs" "$task" flags)" = "$kind"
    echo ' unrelated' >>flags
    reject options "$here/jobs" "$task" flags
    echo work >flags
    reject options "$here/jobs" "$task" flags
    count=$((count+1))
done <jobs.list
test "$count" -eq 45
for task in dummy subset echo-wake echo-program reserve-files shared-heap task-levels; do
    if sh "$audit/host_call_audit.sh" "$task" --work unexpected --jobs 2 >out 2>err; then exit 1; fi
    test ! -e unexpected
done

printf '%s\n' '{"Z":"x\n","A.B":"y"}' >obj
"$bin" wire obj >observed
printf 'Z\000x\n\000A.B\000y\000' >expected
cmp expected observed
"$bin" keys obj >members
printf 'Z\nA.B\n' >expected
cmp expected members
echo Z >removed
test "$("$bin" without obj removed)" = '{"A.B":"y"}'
printf '%s\n' '{"Z":"x","\u005a":"y"}' >bad
reject wire bad
printf '%s\n' '{"A":"\u0000"}' >bad
reject wire bad
printf '%s\n' '{"bad":["../A"]}' >bad
reject names bad bad
printf '%s\n' '{"probes":["P","Q"]}' >plan
printf '%s\n' '{"samples":["","a b"]}' >stage
"$bin" probes plan stage >observed
printf 'P\nQ a b\n' >expected
cmp expected observed
printf '%s\n' '{"samples":[""]}' >stage
reject probes plan stage

printf '%s\n' '{"proof":{"base":["A","B"],"roots":["B"],"targets":["B.good"]},"tables":[{"name":"Parse","slot":17,"module":"B","rows":[1,2],"suffix":""}]}' >request
test "$("$bin" tables request .)" = 'Parse 17 B'
test "$(cat Parse.rows)" = '[1,2]'
test "$(cat Parse.request)" = '{"package":"echo","rows":[1,2],"suffix":""}'
reject tables request .
printf '%s\n' '{"source":"import A\n"}' >Parse.claims
echo 'import Lean' >A.lean
"$bin" base request . . >base.json
test "$(cat base.json)" = '{"generated":{"A":"import Lean\n","B":"import A\n"},"targets":["B.good"],"roots":["B"],"support":[],"extra":[]}'
printf '%s\n' '{"P":["one","two"]}' >expected
printf 'one\ntwo\n' >observation
"$bin" probe expected P observation >actual
cmp actual observation
echo extra >>observation
reject probe expected P observation

printf '%s\n' '{"core":"id","bodies":[{"id":5},{"id":7},{"id":10},{"id":14},{"id":20}]}' >transcript
echo 'echo host [5, 20]' >row
test "$("$bin" entry transcript echo row)" = '{"core":"id","excluded":[7,10,14],"route":"host","slots":[5,20]}'
for bad in 'echo guarded [5,20]' 'echo host [5,7,20]' 'echo host [20,5]' 'files host [5,20]'; do
    echo "$bad" >row
    reject entry transcript echo row
done
echo 'mask guarded [5,7,10,14,20]' >row
test "$("$bin" entry transcript mask row)" = '{"core":"id","excluded":[],"route":"guarded","slots":[5,7,10,14,20]}'

cat >rows <<'EOF'
z {"slots":[1],"bodies":1,"released_ids":["id"],"additional":0,"scalar_certified":true,"mutations":5}
a {"slots":[0],"bodies":2,"released_ids":[],"additional":1,"scalar_certified":false,"mutations":0}
m {"slots":[],"bodies":3,"released_ids":[],"additional":0,"scalar_certified":false,"mutations":0}
EOF
"$bin" subsets rows >ordered
"$bin" summary ordered >summary.txt
cat >expected <<'EOF'
z: 1/1 bodies, 1 release goals, 0 additional laws. Scalar certificate accepted, 5 mutations refused.
a: 1/2 bodies, 0 release goals, 1 additional laws. Validity remains a premise.
m: 0/3 bodies, 0 release goals, 0 additional laws. No selected bodies.
EOF
cmp expected summary.txt
"$bin" canonical ordered >report
test "$(sed -n '2p' report)" = '  "a": {'
cat rows rows >duplicate
reject subsets duplicate
echo 'a {}' >incomplete
reject subsets incomplete
sh "$here/test-scheduler.sh"
echo "Checked $count host jobs, ordered proof inputs, Echo tables, probe refusals and scalar report controls."
