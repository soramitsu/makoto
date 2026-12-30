#!/bin/sh
# Compare the documents between the scratch checkers with those of the
# retired Python driver, on a synthetic inventory of full size. Needs jq.
set -eu
# bash clears set -e in command substitutions unless it runs in POSIX mode.
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
# sh can end with status 0 at an unset variable. Only a complete run
# sets the marker.
finished=
trap 'status=$?; rm -rf "$tmp"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    bin=$tmp/target/debug/scratch_audit
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
names=$here/../decode_programs
expected=$here/fixtures/expected.json
cd "$tmp"
digest() {
    if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -c1-64
    else shasum -a 256 "$1" | cut -c1-64
    fi
}
jq -c -f "$here/fixtures/inputs.jq" "$names/targets.json" >inputs
for name in pairs spans found collected layout histories answers traces; do
    jq -c ".$name" inputs | sed 's/"A\([0-9]*\)"/17014118346046923173168730371588410\1/g' >"$name"
done
targets=$names/targets.json
step() {
    want=$1
    shift
    "$bin" "$@" >"$want"
    test "$(digest "$want")" = "$(jq -r ".digests.$want" "$expected")" || {
        echo "different $want" >&2
        exit 1
    }
}
step rows rows pairs
step functions functions rows spans
step headers headers pairs
# One list of cell actions for every statement, and seven managed formals.
jq -c 'to_entries | map([.value[0], (if .key % 5 == 0 then {zd: "I"} else {} end), {}, {}, [.value[3][] | []]])' \
    rows >typed
"$bin" matched rows typed >programs
cmp typed programs
step decodes decodes "$names/enums.json" pairs found collected
step sites sites "$targets" pairs rows collected answers
step requests requests pairs collected
"$bin" stopped "$targets" requests traces >stopped
test "$(cat stopped)" = '[]'
step calls calls "$targets" requests traces
# The execution report has the path count of every request.
jq -c --slurpfile names "$targets" --slurpfile ran traces '{execution: (to_entries
    | map(["\($names[0][.value[0] - 1])", "\(.key)", ($ran[0][.key][0] | length)]) | group_by(.[0])
    | map({key: .[0][0], value: map(["R\(.[1])", .[2], {}])}) | from_entries)}' requests >report
sed -e 's/^\[\[/[/' -e 's/\],\[/]\n[/g' requests | sed -n 's/^\[[0-9]*,\(\[[^]]*\]\),.*/\1/p' >lists
awk 'NR == FNR { list[NR-1] = $0; next }
     { while (match($0, /"R[0-9]*"/)) {
           n = substr($0, RSTART+2, RLENGTH-3)
           $0 = substr($0, 1, RSTART-1) list[n] substr($0, RSTART+RLENGTH)
       } print }' lists report >evidence
"$bin" covered "$targets" requests traces evidence >out
printf '' >none
"$bin" controls pairs found collected requests >plan
jq -c '.[] | [.[0], .[4]]' plan >got
jq -c '.controls[]' "$expected" >want
diff want got >&2
jq -c 'map(.[0])' plan >labels
digest none >empty
"$bin" report "$(cat empty)" layout programs requests histories 1194 489 labels checked >got
jq -cS .report "$expected" >want
diff want got >&2
"$bin" report "$(cat empty)" layout programs requests histories 1194 489 none unchecked >got
jq -cS '.report | .checked_branch_counts = false | del(.controls)' "$expected" >want
diff want got >&2
"$bin" report "$(cat empty)" layout programs requests histories 1194 489 none abc >got
jq -cS '.report | .observations_sha256 = "abc" | del(.controls)' "$expected" >want
diff want got >&2

# Each changed definition is read again. The third has a decoder request, and
# the fourth an execution request.
"$bin" edited plan 0 >row
jq -e --slurpfile plan plan '.[0][1] == $plan[0][0][4] and .[0][0] == "zdecode_18"' row >/dev/null
"$bin" probe plan 2 "$names/enums.json" >out
jq -e --slurpfile old decodes '.[2][0] | .[0] == "probe" and .[2:] == $old[0][2][0][2:]' out >/dev/null
"$bin" probe-nofold plan 2 "$names/enums.json" | jq -e '.[1] == 1' >/dev/null
echo '[["execute_zz",[1],[0,3]]]' >out
test "$("$bin" history plan 2 out)" = '[["zdecode_18",[],"zexecute_zzzz",[0,3]]]'
test "$("$bin" complete out)" = '[1]'
echo '[[null,[],[0,3]]]' >out
test "$("$bin" history plan 2 out)" = '[["zdecode_18",[],null,[0,3]]]'
"$bin" job plan 3 >job
head -c 50 job | grep -Eq '^\[\[8,\[-?[0-9]+,17014118346046923173168730371588410' || { cat job >&2; exit 1; }
# A stopped execution keeps the prefix that it had fetched.
echo '[[[[[],[0,1]],[null,[0]]],"uninitialized zx"]]' >stop
c=$(jq -r '"z" + (.[7] | gsub("z"; "zz"))' "$targets")
test "$("$bin" stopped "$targets" job stop)" = "[[\"$c\",[],null,[0]]]"
test "$("$bin" followed "$targets" job stop)" = "[[\"$c\",[],null,[0,1]],[\"$c\",[],null,[0]]]"

cases=0
refuse() {
    reason=$1
    shift
    code=0
    "$bin" "$@" >out 2>err || code=$?
    test "$code" = 1 && test ! -s out && grep -Fqx -- "$reason" err ||
        { echo "expected $reason" >&2; cat err >&2; exit 1; }
    cases=$((cases+1))
}
change() { jq -c "$1" "$2" >bad; }
change '.[0] |= .[1:]' pairs
refuse 'incomplete C modules' rows bad
change '.[1][1][1][1] = .[1][0][1][1]' pairs
refuse 'repeated function' rows bad
change '.[0][1][1][1] |= sub("return UNIT;"; "return UNIT")' pairs
refuse "expected ;, found ['}', '<end>']" rows bad
change '.[1:]' spans
refuse 'missing function zdecode_18' functions rows bad
change '. + [.[0]]' spans
refuse 'repeated function zdecode_18' functions rows bad
change '.[1:]' typed
refuse 'different scratch program' matched rows bad
change '.[4][4] += [[]]' typed
refuse 'different scratch program' matched rows bad
change '.[4][0] = "zother"' typed
refuse 'different scratch program' matched rows bad
# The word gives the decoder and the arguments a second time.
decode() {
    refuse 'different decoder inputs' decodes "$names/enums.json" pairs "$1" "$2"
}
for edit in '[1] = 4294967295' '[1] += 1' '[2] = 107' '[2] = 999' '[3][1] += 1' '[3] |= .[1:]' '[3] += [3]'; do
    change ".[1][5]$edit" collected
    decode found bad
done
for edit in '.First |= .[:6] + .[7:]' '.First[6][3][0][0] += 1' '.First[6][3][0][1] = 6' '.First[6][2] += 1024' \
    '{Second, First}' '{First}'; do
    change ".[1][0] |= ($edit)" found
    decode bad collected
done
change '.[1][0][1] = 4294967295' collected
refuse 'different decoder inputs' controls pairs found bad requests
# A tag is a place in one of two lists.
for edit in '.[1:]' '.[1] = .[0]' '. + ["other"]'; do
    change "$edit" "$names/enums.json"
    refuse 'invalid decoder enumeration' decodes bad pairs found collected
    change "$edit" "$targets"
    refuse 'invalid decoder target list' sites bad pairs rows collected answers
    refuse 'invalid decoder target list' calls bad requests traces
done
sed 's/^\[\["[a-z0-9_]*",\[[^]]*\]/[[null,[]/' answers >bad
refuse 'incomplete decoder trace' sites "$targets" pairs rows collected bad
sed 's/^\[\["[a-z0-9_]*"/[["execute_other"/' answers >bad
refuse 'different execution inputs' sites "$targets" pairs rows collected bad
sed 's/170141183460469231731687303715884105001/170141183460469231731687303715884105002/' answers >bad
refuse 'different execution inputs' sites "$targets" pairs rows collected bad
sed 's/^\[\[\],\[\[4294967296,/[[],[[4294967300,/' collected >bad
refuse 'incomplete C decoder inventory' sites "$targets" pairs rows bad answers
echo '[[[[null,[0]]],"uninitialized zx"]]' >stop
refuse 'uninitialized zx' calls "$targets" job stop
sed 's/170141183460469231731687303715884105001/170141183460469231731687303715884105002/' evidence >bad
refuse 'different execution branch coverage' covered "$targets" requests traces bad
change '.[0][0] |= .[1:]' traces
refuse 'different execution branch coverage' covered "$targets" requests bad evidence
change '.[1:]' traces
refuse 'different execution branch coverage' covered "$targets" requests bad evidence
echo '[[null,[],[0,3]]]' >out.answers
refuse 'incomplete decoder trace' complete out.answers
refuse 'different managed cell counts' report "$(cat empty)" layout programs requests histories 1194 488 none unchecked
change '.[0][0][1][1] |= sub("RECREATE.sail_int..&zghz32.;"; "")' pairs
refuse 'ambiguous scratch control missingReset' controls bad found collected requests
change '.[0][0][1][1] |= sub("zRd, UINT64_C.5."; "zRd, UINT64_C(4)")' pairs
refuse 'missing or ambiguous mutation site in zdecode_18' controls bad found collected requests
change '.[1][23][1][1] |= sub("zghz355, zghz355"; "zghz355, zghz356")' pairs
refuse 'missing vector control locations' controls bad found collected requests

# The driver takes the cell counts of the unfolded emulator only for the
# model that reader_checks recognizes.
mkdir scope
echo model >scope/armv9.c
echo '{"B":509,"I":1214}' >scope/nofold
cat >recognize <<'STUB'
#!/bin/sh
[ "$1" = nofold ] && [ "$(cat "$2")" = model ] || { echo 'different control emission' >&2; exit 1; }
echo '{"helpers":["zZeros","zHaveFP16Ext"],"cells":{"I":1214,"B":509}}'
STUB
chmod +x recognize
for tool in DECODE_PROGRAMS BODY_EXECUTION SCRATCH_AUDIT SCRATCH_LAYOUT SCRATCH_PROGRAMS SCRATCH_PATHS; do
    export "$tool=/usr/bin/false"
done
driver() {
    for shell in sh bash; do
        code=0
        READER_CHECKS=$tmp/recognize "$shell" "$here/../body_scratch.sh" --inputs scope --out report.new >out 2>err || code=$?
        test "$code" = 1 && test ! -e report.new && test "$(tail -n 1 err)" = "$1" ||
            { echo "expected $1" >&2; cat err >&2; exit 1; }
        cases=$((cases+1))
    done
}
driver 'invalid input of false rows'
echo '{"B":508,"I":1214}' >scope/nofold
driver 'wrong scratch control'
echo '{"B":509}' >scope/nofold
driver 'wrong scratch control'
echo '{"B":509,"I":1214}' >scope/nofold
echo other >scope/armv9.c
driver 'wrong scratch control'
echo "Matched seven documents, eleven changes and three reports and refused $cases altered inputs."
finished=yes
