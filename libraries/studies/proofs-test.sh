#!/bin/sh
# Check the program of proofs.sh with small reports, answers and edits.
#   proofs-test.sh PROOFS
set -eu
export LC_ALL=C
[ "$#" = 1 ] || { echo "usage: proofs-test.sh PROOFS" >&2; exit 2; }
case $1 in /*) proofs=$1 ;; *) proofs=$PWD/$1 ;; esac
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-proofs.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cd "$tmp"
count=0
fail() { echo "proofs-test.sh: $1" >&2; [ ! -f err ] || cat err >&2; exit 1; }
# want STATUS NAME COMMAND...
want() {
    wanted=$1
    name=$2
    shift 2
    code=0
    "$proofs" "$@" > out 2> err || code=$?
    [ "$code" = "$wanted" ] || fail "$name: status $code"
    [ "$wanted" = 0 ] || { [ ! -s out ] && [ -s err ]; } || fail "$name: a refusal must only explain itself"
    count=$((count + 1))
}

# ---- Edits
printf 'fn first(a: u8) -> u8 {\n    a + 1\n}\n\nfn second(a: u8) -> u8 {\n    let b = a + 1;\n    b + 1\n}\n' > source
want 0 'one edit' edit source first 'a + 1' 'a + 2'
sed '2s/1/2/' source | cmp - out || fail 'one edit: wrong text'
want 0 'an edit with a line end' edit source second ';\n    b' ';\n    a'
sed '7s/b/a/' source | cmp - out || fail 'an edit with a line end: wrong text'
want 1 'text that occurs twice' edit source second ' + 1' ' + 2'
want 1 'text of another function' edit source first 'let b' 'let c'
want 1 'text after the last function' edit source second 'b + 1\n}' 'b + 2\n}'
printf 'pub fn first(a: u8) -> u8\n    ensures result == a + 1;\n\nexample first(1) == 1 + 1;\n' > m.spec.mkt
want 0 'a declaration in a companion' edit m.spec.mkt first ' + 1' ' + 2'
sed '2s/ + 1/ + 2/' m.spec.mkt | cmp - out || fail 'a declaration in a companion: wrong text'
want 1 'text after the declaration' edit m.spec.mkt first 'example' 'examples'
want 1 'a missing function' edit source third 'a + 1' 'a + 2'
want 1 'a missing file' edit nothing first 'a + 1' 'a + 2'
want 2 'an empty text' edit source first '' 'a + 2'
want 2 'an edit without a change' edit source first 'a + 1' 'a + 1'
want 2 'an unknown escape' edit source first 'a + 1' 'a\t+ 2'
want 2 'a missing argument' edit source first 'a + 1'
want 2 'an extra argument' edit source first 'a + 1' 'a + 2' 'a + 3'

# ---- Answers
goal() { printf '{"id": "m::f#%s", "class": "%s", "replayed": %s, "open_reason": %s}' "$1" "$2" "$3" "$4"; }
{
    printf '{"package": "p", "profile": "makoto-linear/4", "total": 3, "replayed": 3, "open": 0,\n'
    printf ' "definition_admission_error": null, "unadmitted_definitions": [], "obligations": [\n'
    goal s1.assert.1 assert true null; echo ,
    goal s2.bounds.1 bounds true null; echo ,
    goal s3.postcondition.1 postcondition true null; echo ']}'
} > report
answer() { printf '{"kind":"obligation","id":"m::f#%s","class":"%s","status":"%s"}\n' "$1" "$2" "$3"; }
code() { printf '{"kind":"diagnostic","code":"%s","message":"open"}\n' "$1"; }
{
    echo '{"kind":"status","message":"started"}'
    answer s1.assert.1 assert open
    answer s2.bounds.1 bounds proved
    answer s3.postcondition.1 postcondition open
    code K0201; code K0201
} > rows
new='s1.assert.1 s3.postcondition.1'
want 0 'the expected answer' outcome --report report m::f 1 rows - "$new" "a's"
[ "$(cat out)" = "Changing \"a's\" reopened m::f#s1.assert.1, m::f#s3.postcondition.1" ] || fail 'wrong summary'
want 0 'an answer without a summary' outcome --report report m::f 1 rows - "$new"
[ ! -s out ] || fail 'unexpected summary'
sed 's/"open"}$/"proved"}/; /K0201/d' rows > proved
want 0 'an answer without open goals' outcome --report report m::f 0 proved - -
want 0 'an earlier answer as the original' outcome --rows proved m::f 1 rows - "$new"
sed 's/"replayed": true, "open_reason": null}]/"replayed": false, "open_reason": "x"}]/' report > partial
want 0 'a goal that was already open' outcome --report partial m::f 1 rows s3.postcondition.1 "$new" 's1'
[ "$(cat out)" = "Changing 's1' reopened m::f#s1.assert.1" ] || fail 'wrong summary of a goal that was already open'
{ sed '4s/"open"}$/"proved"}/; $d' rows; } > cut
want 0 'an open goal that the change makes unreachable' outcome --report partial m::f 1 cut s3.postcondition.1 s1.assert.1

refuse() { name=$1; shift; want 1 "$name" outcome "$@"; }
refuse 'an unnamed open goal' --report report m::f 1 rows - s1.assert.1
refuse 'a goal that stays proved' --report report m::f 1 rows - 's1.assert.1 s2.bounds.1'
refuse 'goals in another order' --report report m::f 1 rows - 's3.postcondition.1 s1.assert.1'
refuse 'a repeated goal name' --report report m::f 1 rows - "s1.assert.1 $new"
refuse 'an unknown goal' --report report m::f 1 rows - "$new s9.assert.1"
refuse 'another item' --report report m::g 1 rows - "$new"
refuse 'a prefix of the item' --report report m:: 1 rows - "$new"
refuse 'status 0 with open goals' --report report m::f 0 rows - "$new"
refuse 'a signal' --report report m::f 139 rows - "$new"
refuse 'a missing prover' --report report m::f 127 rows - "$new"
refuse 'status 1 without open goals' --report report m::f 1 proved - -
refuse 'an already open goal that no one named' --report partial m::f 1 rows - "$new"
refuse 'a named open goal that was proved' --report report m::f 1 rows s3.postcondition.1 "$new"
refuse 'a change that reopens nothing' --report report m::f 0 proved - - x
refuse 'an open goal that becomes proved' --report partial m::f 1 cut s3.postcondition.1 "$new"
sed '$d' rows > bad; refuse 'a missing diagnostic' --report report m::f 1 bad - "$new"
{ cat rows; code K0201; } > bad; refuse 'an extra diagnostic' --report report m::f 1 bad - "$new"
{ sed '$d' rows; code U0009; } > bad; refuse 'another diagnostic' --report report m::f 1 bad - "$new"
sed '/s2.bounds.1/d' rows > bad; refuse 'a missing goal' --report report m::f 1 bad - "$new"
{ cat rows; answer s4.assert.1 assert proved; } > bad; refuse 'an extra goal' --report report m::f 1 bad - "$new"
{ cat rows; answer s2.bounds.1 bounds proved; } > bad; refuse 'a repeated goal' --report report m::f 1 bad - "$new"
sed 's/"class":"bounds"/"class":"assert"/' rows > bad; refuse 'a changed class' --report report m::f 1 bad - "$new"
sed 's/"proved"/"failed"/' rows > bad; refuse 'an unknown status' --report report m::f 1 bad - "$new"
sed 's/"id":"m::f#s2/"name":"m::f#s2/' rows > bad; refuse 'a goal without an identity' --report report m::f 1 bad - "$new"
sed '1s/"kind"/"sort"/' rows > bad; refuse 'a line without a kind' --report report m::f 1 bad - "$new"
sed '2s/}$//' rows > bad; refuse 'a cut line' --report report m::f 1 bad - "$new"
: > bad; refuse 'an empty answer' --report report m::f 1 bad - "$new"
refuse 'an answer as the report' --report rows m::f 1 rows - "$new"
refuse 'a missing report' --report nothing m::f 1 rows - "$new"
want 2 'an unknown form' outcome --reports report m::f 1 rows - "$new"
want 2 'a missing list' outcome --report report m::f 1 rows -

# ---- Refusals
error() { printf '{"kind":"diagnostic","severity":"error","code":"%s","message":"%s","location":{"file":"src/m.mkt","line":%s,"column":1}}\n' "$1" "$2" "$3"; }
{ echo '{"kind":"status","message":"started"}'; error E0600 'a call to vacant' 7; } > one
want 0 'the expected error' refused 1 one E0600 src/m.mkt:7 vacant
want 0 'an error at any place' refused 1 one E0600 - vacant
{ error O0916 'needs `net`' 1; error O0916 'needs `rand`' 1; echo '{"kind":"diagnostic","severity":"note","code":"X","message":"x"}'; } > two
want 0 'two errors in another order' refused 1 two O0916 - '`rand`' '`net`'
refuse() { name=$1; shift; want 1 "$name" refused "$@"; }
refuse 'status 0' 0 one E0600 - vacant
refuse 'a signal' 134 one E0600 - vacant
refuse 'another code' 1 one E0601 - vacant
refuse 'another line' 1 one E0600 src/m.mkt:8 vacant
refuse 'another file' 1 one E0600 src/n.mkt:7 vacant
refuse 'another text' 1 one E0600 - occupied
refuse 'one error of two' 1 two O0916 - '`net`'
refuse 'a missing error' 1 two O0916 - '`net`' '`rand`' '`time`'
refuse 'one error for two texts' 1 one E0600 - vacant call
refuse 'a repeated error' 1 two O0916 - needs
{ cat one; answer s1.assert.1 assert open; } > bad; refuse 'a refused program with goals' 1 bad E0600 - vacant
: > bad; refuse 'no answer' 1 bad E0600 - vacant
sed 's/"location":{[^}]*}/"location":null/' one > bad; refuse 'an error without a place' 1 bad E0600 src/m.mkt:7 vacant
want 0 'an error without a place, at any place' refused 1 bad E0600 - vacant
want 2 'a refusal without a text' refused 1 one E0600 -

# ---- Coverage
want 0 'a complete report' coverage report p 3 makoto-linear/4
want 0 'a report like itself' coverage report p 3 makoto-linear/4 report
refuse() { name=$1; shift; want 1 "$name" coverage "$@"; }
refuse 'another package' report q 3 makoto-linear/4
refuse 'another number of goals' report p 4 makoto-linear/4
refuse 'another profile' report p 3 makoto-linear/3
refuse 'an open goal' partial p 3 makoto-linear/4
for change in 's/"total": 3/"total": 4/' 's/"total": 3/"total": 3.0/' 's/"replayed": 3/"replayed": 2/' 's/"open": 0/"open": 1/' \
    's/"definition_admission_error": null/"definition_admission_error": "x"/' 's/"unadmitted_definitions": \[\]/"unadmitted_definitions": ["x"]/' \
    '/unadmitted_definitions/s/"unadmitted_definitions": \[\], //' 's/#s2.bounds.1/#s1.assert.1/' 's/"open_reason": null},/"open_reason": "x"},/' \
    's/"obligations"/"goals"/' 's/"open": 0,/"open": 0, "open": 0,/' '$d'
do
    sed "$change" report > bad
    ! cmp -s report bad || fail "no change: $change"
    refuse "$change" bad p 3 makoto-linear/4
done
sed 's/"class": "bounds"/"class": "assert"/' report > bad; refuse 'classes of another report' report p 3 makoto-linear/4 bad
sed 's/#s2.bounds.1/#s2.bounds.2/' report > bad; refuse 'goals of another report' report p 3 makoto-linear/4 bad
want 2 'a missing profile' coverage report p 3

# ---- Releases: a package with three goals, two certificates by one rule
digest() { found=$({ printf 'makoto.%s.v1\000' "$1"; cat "$2"; } | shasum -a 256); echo "${found%% *}"; }
mkdir evidence
: > goals.txt
certificate() {
    printf '{"base":"b0","goal":"g%s","id":"%s","profile":"makoto-linear/4","translation":"%s","weights":[[0,%s,-1],[1]]}' "$1" "$2" "$3" "$1" > cert
    stored=$(digest evidence cert)
    cp cert "evidence/$stored"
    printf '%s %s %s %s %s\n' "$1" "$2" "$3" "$4" "$stored" >> goals.txt
}
certificate 1 'm::f#s1.assert.1' direct assert
certificate 2 'm::f#s2.bounds.1' bounds bounds
certificate 3 'm::g#d.example.1' direct example
join() { paste -s -d , -; }
rows=$(awk '{ printf "{\"class\":\"%s\",\"evidence_profile\":\"makoto-linear/4\",\"goal_digest\":\"g%s\",\"id\":\"%s\",\"open_reason\":null,\"replayed\":true,\"translation\":\"%s\"}\n", $4, $1, $2, $3 }' goals.txt | join)
proved=$(awk '{ printf "{\"axioms\":[],\"class\":\"%s\",\"evidence\":\"sha256:%s\",\"goal\":\"g%s\",\"id\":\"%s\",\"status\":\"proved\"}\n", $4, $5, $1, $2 }' goals.txt | join)
echo "{\"base\":\"b0\",\"definition_admission_error\":null,\"obligations\":[$rows],\"open\":0,\"open_reasons\":{},\"package\":\"p\",\"profile\":\"makoto-linear/4\",\"replayed\":3,\"source_tree\":\"t0\",\"total\":3,\"translation_counts\":{\"bounds\":1,\"direct\":2},\"unadmitted_definitions\":[]}" > cover
kernel='{"build":"k0","name":"k","version":"4"}'
printf '%s' "{\"assumptions\":[],\"base\":\"b0\",\"capabilities\":{\"granted\":[\"fs\"],\"reachable\":[],\"used\":[\"fs\"]},\"core\":\"c0\",\"edition\":\"2027\",\"interfaces\":[{\"digest\":\"d0\",\"module\":\"m\"},{\"digest\":\"d1\",\"module\":\"n\"}],\"obligations\":[$proved],\"package\":{\"kind\":\"lib\",\"name\":\"p\"},\"package_policy\":{\"digest\":\"o0\"},\"sources\":{\"tree\":\"t0\"},\"toolchain\":{\"build\":\"u0\",\"kernel\":$kernel,\"portfolio\":\"f0\",\"prelude\":\"l0\",\"proof_library\":\"q0\",\"saniwa_profile\":\"makoto-linear/4\",\"ukehi_rules\":2}}" > ofuda
want 0 'the goals of a report' goals cover p makoto-linear/4
{ echo t0; awk -F ' ' '{ printf "%s\t%s\tg%s\treplayed\tmakoto-linear/4\t%s\t-\n", $2, $4, $1, $3 }' goals.txt; } | cmp - out || fail 'wrong goals'
want 1 'a goal without a digest' goals report p makoto-linear/4
sed 's/"replayed":3/"replayed":2/' cover > bad; want 1 'counts of other goals' goals bad p makoto-linear/4
for change in 's/"bounds":1/"bounds":2/' 's/"bounds":1/"bound":1/' 's/"bounds":1,//' 's/"bounds":1/"bounds":1,"other":0/' 's/"bounds":1/"bounds":true/' 's/"open_reasons":{}/"open_reasons":{"x":1}/' \
    's/"open_reasons":{}/"open_reasons":[]/' 's/"translation":"bounds"/"translation":"direct"/' 's/"translation":"bounds"/"translation":" "/' \
    's/"translation":"bounds"/"translation":null/' 's/"translation":"bounds"/"translation":"closed_test"/; s/"bounds":1/"closed_test":1/' \
    's/"evidence_profile":"makoto-linear\/4"/"evidence_profile":"makoto-linear\/5"/' 's/"evidence_profile":"makoto-linear\/4"/"evidence_profile":""/'
do
    sed "$change" cover > bad
    ! cmp -s cover bad || fail "no change: $change"
    want 1 "a report with $change" goals bad p makoto-linear/4
done
sed 's/"replayed":3/"replayed":2/; s/"open":0/"open":1/; s/"open_reasons":{}/"open_reasons":{"x":1}/; s/"direct":2/"direct":1/
    s/"evidence_profile":"makoto-linear\/4"\(,"goal_digest":"g1","id":"[^"]*"\),"open_reason":null,"replayed":true,"translation":"direct"/"evidence_profile":null\1,"open_reason":"x","replayed":false,"translation":null/' cover > left
want 0 'an open goal' goals left p makoto-linear/4
[ "$(cut -f 4 out | grep -c open)" = 1 ] || fail 'an open goal is not shown'
for change in 's/{"x":1}/{"x":2}/' 's/{"x":1}/{"y":1}/' 's/{"x":1}/{}/' 's/"open_reason":"x"/"open_reason":" "/' 's/"translation":null/"translation":"direct"/' \
    's/"evidence_profile":null/"evidence_profile":"makoto-linear\/4"/'
do
    sed "$change" left > bad
    ! cmp -s left bad || fail "no change: $change"
    want 1 "an open goal with $change" goals bad p makoto-linear/4
done
echo '{"kind":"check","package":"p","sources":"t0","core":"c0","review_digest":"r0"}' > checked
want 0 'a release' receipt cover p 3 makoto-linear/4 fs ofuda evidence checked
[ ! -s out ] || fail 'a release prints nothing'
refuse() { name=$1; shift; want 1 "$name" receipt "$@"; }
refuse 'other grants' cover p 3 makoto-linear/4 - ofuda evidence checked
refuse 'more grants' cover p 3 makoto-linear/4 'fs net' ofuda evidence checked
for change in 's/"used":\["fs"\]/"used":[]/' 's/"assumptions":\[\]/"assumptions":["x"]/' 's/"tree":"t0"/"tree":"t1"/' 's/"base":"b0"/"base":"b1"/' \
    's/"axioms":\[\]/"axioms":["x"]/' 's/"status":"proved"/"status":"open"/' 's/"class":"bounds"/"class":"assert"/' 's/"goal":"g2"/"goal":"g1"/' \
    's/"name":"p"/"name":"q"/' 's/"saniwa_profile":"makoto-linear\/4"/"saniwa_profile":"makoto-linear\/3"/' 's/"core":"c0"/"core":"c1"/' 's/},{"axioms".*}\],"package"/}],"package"/'
do
    sed "$change" ofuda > bad
    ! cmp -s ofuda bad || fail "no change: $change"
    refuse "$change" cover p 3 makoto-linear/4 fs bad evidence checked
done
for change in 's/"bounds":1/"bounds":2/' 's/"bounds":1/"bounds":1,"other":0/' 's/"bounds":1/"bounds":true/' 's/"base":"b0"/"base":"b1"/' 's/"open_reasons":{}/"open_reasons":{"x":1}/' 's/"open_reasons":{}/"open_reasons":[]/' 's/"translation":"bounds"/"translation":"direct"/' \
    's/"evidence_profile":"makoto-linear\/4"/"evidence_profile":"x"/' 's/"open_reason":null/"open_reason":[]/'
do
    sed "$change" cover > bad
    ! cmp -s cover bad || fail "no change: $change"
    refuse "$change" bad p 3 makoto-linear/4 fs ofuda evidence checked
done
second=$(awk 'NR == 2 { print $5 }' goals.txt)
cp "evidence/$second" kept
echo x > evidence/x; refuse 'a file without a goal' cover p 3 makoto-linear/4 fs ofuda evidence checked; unlink evidence/x
unlink "evidence/$second"; refuse 'a missing certificate' cover p 3 makoto-linear/4 fs ofuda evidence checked
echo >> "evidence/$second"; refuse 'a changed certificate' cover p 3 makoto-linear/4 fs ofuda evidence checked
cp kept "evidence/$second"
sed 's/"g2"/"g3"/' kept > cert; stored=$(digest evidence cert); cp cert "evidence/$stored"; mv "evidence/$second" gone
sed "s/$second/$stored/" ofuda > bad; refuse 'the certificate of another goal' cover p 3 makoto-linear/4 fs bad evidence checked
unlink "evidence/$stored"; mv gone "evidence/$second"
for change in 's/t0/t1/' 's/c0/c1/' 's/"p"/"q"/' 's/"check"/"status"/' 'p'; do
    sed "$change" checked > bad
    refuse "a check answer after $change" cover p 3 makoto-linear/4 fs ofuda evidence bad
done
want 2 'a receipt without a check answer' receipt cover p 3 makoto-linear/4 fs ofuda evidence

# ---- Locks and review subjects
{ printf 'lock = 1\n[toolchain]\nbuild = "u0"\nprelude = "l0"\nproof_library = "q0"\nportfolio = "f0"\nukehi_rules = 2\nsaniwa_profile = "makoto-linear/4"\n'
  printf '[toolchain.kernel]\nname = "k"\nversion = "4"\nbuild = "k0"\n[dependencies]\nr = "x"\n'
  sort -r goals.txt | awk '{ printf "[[obligation]]\nid = \"%s\"\ngoal = \"g%s\"\n", $2, $1 }'; } > lock
want 0 'a lock' lock ofuda lock 2 4
want 1 'a lock with other rules' lock ofuda lock 1 4
want 1 'a lock with another checker' lock ofuda lock 2 3
for change in 's/"u0"/"u1"/' 's/"k0"/"k1"/' 's/g2/g1/' 's/s2.bounds/s3.bounds/' 's/= "4"/= "5"/' '/^portfolio/d' '$d' 's/^lock/lock lock/'; do
    sed "$change" lock > bad
    want 1 "a lock after $change" lock ofuda bad 2 4
done
mkdir -p export/p export/r
printf '[toolchain]\nmakoto = "0.2.0"\n[library]\nmodules = ["m"]\n[dependencies]\nr = { path = "../r" }\n[capabilities]\nfs = true\n' > export/p/Kamotsu.toml
printf '[library]\nmodules = ["n"]\n[capabilities]\nfs = true\nnet = false\n' > export/r/Kamotsu.toml
printf '%s' '{"dependencies":[{"grants":["fs"],"modules":["n"],"package":"r"}],"edition":"2027","grants":["fs"],"interfaces":[{"digest":"d0","module":"m"},{"digest":"d1","module":"n"}],"kind":"lib","language":"0.2.0","package":"p","policy":"o0","schema":"makoto.specification-review.v1"}' > review
want 0 'a review subject' subject review ofuda lock export
for change in 's/"d1"/"d2"/' 's/"grants":\["fs"\]/"grants":[]/' 's/"grants":\["fs"\],"interfaces"/"grants":[],"interfaces"/' 's/"modules":\["n"\]/"modules":["m"]/' 's/"package":"r"/"package":"s"/' \
    's/"dependencies":\[.*\],"edition"/"dependencies":[],"edition"/' 's/2027/2028/' 's/"lib"/"bin"/' 's/0.2.0/0.1.0/' 's/o0/o1/' 's/review.v1/review.v2/' 's/,"edition"/, "edition"/'
do
    sed "$change" review > bad
    ! cmp -s review bad || fail "no change: $change"
    want 1 "a review subject after $change" subject bad ofuda lock export
done
sed 's/^r = "x"/s = "x"/' lock > bad; want 1 'a lock of other packages' subject review ofuda bad export
sed 's/fs = true/fs = "true"/' export/r/Kamotsu.toml > bad; mkdir other; cp -R export/p other/p; mkdir other/r; cp bad other/r/Kamotsu.toml
sed 's/\["fs"\],"modules"/[],"modules"/' review > bad; want 1 'a capability that is no boolean' subject bad ofuda lock other
mkdir other/s; cp export/r/Kamotsu.toml other/s/; want 1 'another package in the export' subject review ofuda lock other
stored=sha256:$(digest review review)
printf '{"digest":"%s","kind":"review","subject":%s}\n' "$stored" "$(cat review)" > shown
sed "s/r0/$stored/" checked > named
want 0 'a written review file' review shown named review
want 1 'the digest of another file' review shown checked review
sed 's/"lib"/"bin"/' shown > bad; want 1 'another subject' review bad named review
cat shown shown > bad; want 1 'two subjects' review bad named review
want 0 'a member' member ofuda toolchain kernel version; [ "$(cat out)" = 4 ] || fail 'wrong member'
want 0 'a number' member ofuda toolchain ukehi_rules; [ "$(cat out)" = 2 ] || fail 'wrong number'
want 1 'a missing member' member ofuda toolchain kernels
want 1 'a table' member ofuda toolchain

# ---- Test results
case_row() { printf '{"kind":"%s","mode":"%s","name":"%s","passed":%s}\n' "$1" "$2" "$3" "${4:-true}"; }
for mode in interpreter native; do case_row test $mode p::a; case_row example $mode p::a; case_row example $mode p::b; done > results
want 0 'the same cases twice' cases results 3 1 interpreter native
want 0 'any number of tests' cases results 3 - interpreter
want 1 'more cases' cases results 4 1 interpreter native
want 1 'more tests' cases results 3 2 interpreter native
want 1 'a missing mode' cases results 3 1 interpreter asan
{ cat results; case_row test native p::a; } > bad; want 1 'a repeated case' cases bad 3 1 interpreter native
sed '$s/p::b/p::c/' results > bad; want 1 'another case' cases bad 3 1 interpreter native
sed '$s/true/false/' results > bad; want 1 'a failed case' cases bad 3 1 interpreter native
sed '$s/true/true,"skipped":true/' results > bad; want 1 'a skipped case' cases bad 3 1 interpreter native
want 2 'no mode' cases results 3 1

# ---- A false certificate
want 0 'zero weights' zero ofuda evidence 'm::f#s2.bounds.1' new
sed 's/\[0,2,-1\]/[0,0,0]/' kept | cmp - out || fail 'wrong weights'
stored=$(digest evidence out)
[ "$(cat err)" = "$second $stored" ] || fail 'wrong digests'
sed "s/$second/$stored/" ofuda | cmp - new || fail 'wrong receipt'
want 1 'a receipt that exists' zero ofuda evidence 'm::f#s2.bounds.1' new
want 1 'an unknown goal' zero ofuda evidence 'm::f#s4.bounds.1' new2
sed "s/$(awk 'NR == 1 { print $5 }' goals.txt)/$second/" ofuda > bad; want 1 'a shared certificate' zero bad evidence 'm::f#s2.bounds.1' new2
cp out "evidence/$stored"; want 1 'weights that are zero already' zero new evidence 'm::f#s2.bounds.1' new2
[ ! -e new2 ] || fail 'a refusal wrote a receipt'
{ echo '{"kind":"status"}'; echo '{"code":"K0402","kind":"diagnostic","message":"no `m::f#s2.bounds.1`: rejected","notes":["Makoto rejected it [K0207]"]}'
  echo '{"code":"O0701","kind":"diagnostic","message":"open","notes":[]}'; } > answer
want 0 'an arithmetic refusal' rejected 1 answer 'm::f#s2.bounds.1'
want 1 'an accepted release' rejected 0 answer 'm::f#s2.bounds.1'
want 1 'the refusal of another goal' rejected 1 answer 'm::f#s2.bounds.2'
for change in 's/K0207/K0208/' 's/K0402/K0403/' 's/O0701/K0402/' '2d' '2,3d' 's/"kind":"status"/"kinds":"status"/'; do
    sed "$change" answer > bad
    want 1 "a refusal after $change" rejected 1 bad 'm::f#s2.bounds.1'
done

# ---- Bytes that are not UTF-8, in texts that no comparison looks at
byte=$(printf '\377')
unlink "evidence/$stored"
# dirty NAME COMMAND... ON THE FILE bad
dirty() {
    want 1 "$@"
    grep -q 'invalid utf-8 sequence of 1 bytes' err || fail "$1: another refusal"
}
sed "s/started/sta${byte}rted/" rows > bad; dirty 'a byte in an answer' outcome --report report m::f 1 bad - "$new"
sed "s/\"x\"/\"x$byte\"/g" left > bad; dirty 'a byte in a report' goals bad p makoto-linear/4
sed "s/vacant/vacant $byte/" one > bad; dirty 'a byte in an error' refused 1 bad E0600 - vacant
sed "s/\"2027\"/\"2027$byte\"/" ofuda > bad; dirty 'a byte in a receipt' receipt cover p 3 makoto-linear/4 fs bad evidence checked
dirty 'a byte in the receipt of a false certificate' zero bad evidence 'm::f#s2.bounds.1' new2
dirty 'a byte in the receipt of a member' member bad toolchain kernel version
sed "s/\"check\"/\"check\",\"x\":\"$byte\"/" checked > bad; dirty 'a byte in a check answer' receipt cover p 3 makoto-linear/4 fs ofuda evidence bad
sed "s/\"b0\"/\"b$byte\"/" kept > cert; stored=$(digest evidence cert); cp cert "evidence/$stored"
sed "s/$second/$stored/" ofuda > bad; dirty 'a byte in a certificate' zero bad evidence 'm::f#s2.bounds.1' new2
unlink "evidence/$stored"
sed "s/^r = \"x\"/r = \"x$byte\"/" lock > bad; dirty 'a byte in a lock' lock ofuda bad 2 4
sed "s/2027/2027$byte/" review > bad; dirty 'a byte in a review subject' subject bad ofuda lock export
{ echo "{\"kind\":\"status\",\"message\":\"$byte\"}"; cat shown; } > bad; dirty 'a byte in a review answer' review bad named review
sed "s/p::b/p::b$byte/" results > bad; dirty 'a byte in a test result' cases bad 3 1 interpreter native
sed "s/\"open\",\"notes\"/\"open$byte\",\"notes\"/" answer > bad; dirty 'a byte in a refusal' rejected 1 bad 'm::f#s2.bounds.1'

want 2 'no command'
want 2 'an unknown command' covers report
echo "$count cases of the proof comparison passed."
