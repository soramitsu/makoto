#!/bin/sh
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    checker=$tmp/target/debug/enable_decisions
else
    checker=$(CDPATH='' cd "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$tmp"

reject() {
    if "$checker" "$@" > out 2> err || [ -s out ]; then
        echo "accepted $*" >&2
        exit 1
    fi
    grep -qx "invalid SVE access decisions" err
}

fields=$here/../enable_matrix/fields.json
echo '[{"EDSCR_SDD":0,"FEAT_SVE":0},{"EDSCR_SDD":1,"FEAT_SVE":1}]' > cases

# Demand a one-bit field through a Sail slice and through a generated getter.
# Branch into an exception using nested source code and a forward C test.
for lang in sail c; do
    jq -cn --arg lang "$lang" '
      def compiled: $lang == "c";
      def spelling($x): if compiled then "z"+$x else $x end;
      def variable($x): ["var",spelling($x)];
      def lit($x): ["lit",$x];
      def invoke($k;$a): ["call",spelling($k),$a];
      def body($k;$b): [$k,[(if compiled then ["zgsz31"] else [] end),$b]];
      def control($k;$v): body($k;[["return",$v]]);
      def bit: if compiled then
        invoke("_get_EDSCR_Type_SDD";[invoke("EDSCR_read";[["var","UNIT"]])])
      else ["slice",variable("EDSCR"),variable("SDD"),variable("SDD")] end;
      def test: invoke("IsFeatureImplemented";[variable("FEAT_SVE")]);
      def trap: ["eval",invoke("AArch64_TakeException";[variable("EL3"),
        invoke("ExceptionSyndrome";[variable("Exception_SVEAccessTrap")]),
        invoke("ThisInstrAddr";[lit("64")]),lit("0")])];
      [control("EL2Enabled";lit("1")),
       control("IsInHost";lit("0")),
       control("EL3SDDUndef";["==",bit,lit(if compiled then "1" else "0b1" end)]),
       control("EL3SDDUndefPriority";lit("0")),
       body("CheckSVEEnabled"; if compiled then
          [["test",test,2],trap,["return",["var","UNIT"]]]
        else [["if",test,[trap],[]]] end)]
    ' > "$lang"
done
"$checker" "$fields" cases sail c > out
jq -e '
    .[0]==.[1] and .[0]==[
      [["value",true],["value",false],["EDSCR_SDD",[1,0]],
       ["value",["normal",0]],["value",["sve",3]],["FEAT_SVE",[3,4]]],
      {"EL2Enabled":[0,1],"IsInHost":[1,1],"EL3SDDUndef":[2,2],
       "EL3SDDUndefPriority":[1,1],"CheckSVEEnabled":[5,2]},
      [["normal",0],["sve",3]]]
' out > /dev/null

sed 's/zEL3/zEL2/' c > changed
reject "$fields" cases sail changed
sed 's/EDSCR_Type_SDD/EDSCR_Type_STATUS/' c > changed
reject "$fields" cases sail changed
sed 's/FEAT_SVE/FEAT_SME/' sail > changed
reject "$fields" cases changed c
jq -c '. + [["unused", [[],[]]]]' sail > changed
reject "$fields" cases changed c
jq -c '.[0].EDSCR_SDD = 2' cases > changed
reject "$fields" changed sail c
jq -c 'del(.[0].FEAT_SVE)' cases > changed
reject "$fields" changed sail c
jq -c '.EDSCR.SDD[1] = 7' "$fields" > changed
reject changed cases sail c
echo '{' > changed
reject "$fields" cases sail changed

# Bind each call to its label and the ordered, unique target inventory.
jq -cn '[range(176)|["decoder",.,"target\(.%64)"]]' > labels
jq -c 'to_entries | map([.key]+.value+[99])' labels > calls
jq -c 'map(.[2])|unique' labels > targets
test "$("$checker" --sites labels calls targets)" = ok
jq -c '.[0][0] = 1' calls > changed
reject --sites labels changed targets
jq -c '.[1:]' calls > changed
reject --sites labels changed targets
jq -c 'reverse' targets > changed
reject --sites labels calls changed
echo "Checked paired SVE access graphs, EL3 outcomes, call sites and 11 rejects."
