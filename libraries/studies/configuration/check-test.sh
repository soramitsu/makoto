#!/bin/sh
# Check the comparison of check.sh with small coverage reports.
#   check-test.sh PROOFS
# PROOFS is the program of ../proofs.sh. proofs-test.sh checks that program.
# The report here has three goals, and a copy of check.sh gets an inventory of
# them. More proofs must not hide a changed or reopened goal.
set -eu
export LC_ALL=C
[ "$#" = 1 ] || { echo "usage: check-test.sh PROOFS" >&2; exit 2; }
case $1 in /*) proofs=$1 ;; *) proofs=$PWD/$1 ;; esac
[ -x "$proofs" ] || { echo "check-test.sh: no program $1" >&2; exit 1; }
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-check-test.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cd "$tmp"
cp "$here/check.sh" check.sh
count=0
fail() { echo "check-test.sh: $1" >&2; [ ! -f err ] || cat err >&2; exit 1; }
# want STATUS TEXT NAME ARGUMENT...
want() {
    wanted=$1
    text=$2
    name=$3
    shift 3
    code=0
    sh check.sh "$@" > out 2> err || code=$?
    [ "$code" = "$wanted" ] || fail "$name: status $code"
    if [ "$wanted" = 0 ]; then grep -qF "$text" out || fail "$name: another result"
    elif [ -s out ] || ! grep -qF "$text" err; then fail "$name: another refusal"; fi
    count=$((count + 1))
}
goal() {
    printf '{"class":"%s","evidence_profile":"makoto-linear/4","goal_digest":"%s","id":"%s","open_reason":null,"replayed":true,"translation":"direct"}' "$2" "$3" "$1"
}
# report GOALS  A report in which every one of the three goals is replayed
report() {
    printf '{"base":"b","definition_admission_error":null,"obligations":[%s],"open":0,"open_reasons":{},"package":"iroha_config_base","profile":"makoto-linear/4","replayed":3,"source_tree":"tree","total":3,"translation_counts":{"direct":3},"unadmitted_definitions":[]}\n' "$1"
}
a=$(goal 'read#s0' assert 0)
b=$(goal 'read#s1' bounds 1)
c=$(goal 'read#s2' assert 2)
report "$a,$b,$c" > report
ordered=$(printf '[["read#s0","assert","0"],["read#s1","bounds","1"],["read#s2","assert","2"]]' | shasum -a 256)
printf '{\n  "source_tree": "tree",\n  "total": 3,\n  "ordered_goals_sha256": "%s",\n  "open": []\n}\n' "${ordered%% *}" > expected.json

want 0 'All 3 goals of iroha_config_base are replayed' 'the inventory' compare "$proofs" report
# ---- Another inventory, although every goal is replayed
other='other sources or goals'
report "$c,$b,$a" > bad; want 1 "$other" 'another order' compare "$proofs" bad
# changed SED-COMMAND TEXT
changed() {
    sed "$1" report > bad
    ! cmp -s report bad || fail "no change: $1"
    want 1 "$2" "$1" compare "$proofs" bad
}
changed 's/read#s0/read#s3/' "$other"
changed 's/"goal_digest":"0"/"goal_digest":"3"/' "$other"
changed 's/"class":"bounds"/"class":"assert"/' "$other"
changed 's/"source_tree":"tree"/"source_tree":"new"/' "$other"
report "$a,$b" | sed 's/"replayed":3/"replayed":2/; s/"total":3/"total":2/; s/"direct":3/"direct":2/' > bad
want 1 "$other" 'a missing goal' compare "$proofs" bad
# ---- An open goal
open='s/"class":"bounds","evidence_profile":"makoto-linear\/4"\(.*"id":"read#s1"\),"open_reason":null,"replayed":true,"translation":"direct"/"class":"bounds","evidence_profile":null\1,"open_reason":"unsupported","replayed":false,"translation":null/'
counts='s/"open":0/"open":1/; s/"open_reasons":{}/"open_reasons":{"unsupported":1}/; s/"replayed":3/"replayed":2/; s/"direct":3/"direct":2/'
changed "$open; $counts" 'open goals'
grep -qx '  read#s1' err || fail 'the open goal is not named'
# ---- Reports that contradict themselves
changed "$open" 'proofs:'
changed "$counts" 'proofs:'
for change in 's/"profile":"makoto-linear\/4","replayed"/"profile":"saniwa\/0.1","replayed"/' 's/"package":"iroha_config_base"/"package":"toml"/' \
    's/"total":3/"total":4/' 's/"total":3/"total":true/' 's/"replayed":3/"replayed":2/' 's/"replayed":3/"replayed":true/' 's/"open":0/"open":false/' 's/"open":0/"open":1/' \
    's/"definition_admission_error":null/"definition_admission_error":"failed"/' 's/"unadmitted_definitions":\[\]/"unadmitted_definitions":["read"]/' \
    's/read#s0/read#s1/' 's/"replayed":true/"replayed":1/' 's/"replayed":true/"replayed":false/' 's/"open_reason":null/"open_reason":"unsupported"/' \
    's/"obligations":\[.*\],"open"/"obligations":[],"open"/' 's/"obligations"/"goals"/' 's/}$//'
do
    changed "$change" 'proofs:'
done
want 1 'proofs:' 'a missing report' compare "$proofs" nothing
want 2 usage 'no command'
want 2 usage 'an unknown command' compares "$proofs" report
want 2 usage 'a comparison without a report' compare "$proofs"
want 2 usage 'a comparison of two reports' compare "$proofs" report report
echo "$count cases of the configuration comparison passed."
