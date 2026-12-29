#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    bin=$tmp/target/debug/scratch_paths
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$tmp"
refuse() {
    reason=$1
    shift
    rc=0
    "$bin" "$@" >output 2>errors || rc=$?
    test "$rc" = 1
    test ! -s output
    grep -Fq "$reason" errors
}
# Expected counters and digest recorded with the original path reader.
"$bin" trace "$here/methods.json" "$here/paths.json" >output
jq -Sc . output >compact
cmp "$here/report.json" compact
edit() {
    jq -c "$1" "$here/paths.json" >changed
    refuse "$2" trace "$here/methods.json" changed
}
edit '.[0][3] |= .[1:]' 'read before definition'
edit '.[0][3] |= .[0:-1]' 'live local tuple'
edit '.[0][3] += [5]' 'unmatched tuple KILL'
edit '.[0][3] += [6]' 'exceptional scratch use'
edit '.[0][3] += [7]' 'invalid scratch history'
edit '.[1][2] = "other"' 'incorrect nested execution call'
edit '.[1][3] += [1]' 'incorrect nested execution call'
edit '.[1][3] = [0]' 'incorrect nested execution call'
edit '.[1][3] = [1]' 'read before definition'
edit '.[2][3] = [1]' 'read before definition'
jq -c '.[0][4][2] += [["create","tmp"]]' "$here/methods.json" >changed
refuse 'duplicate CREATE' trace changed "$here/paths.json"
jq -c '.[0][4][2] = [["declare","tmp"]]' "$here/methods.json" >changed
refuse 'no preceding reset' trace changed "$here/paths.json"
jq -c '.[0][4][0] += [["write","in"]]' "$here/methods.json" >changed
refuse 'write to borrowed cell' trace changed "$here/paths.json"

# Synthetic traces exercise the joint coverage thresholds. The real
# inventory comes from the separate source and execution path readers.
jq -nc '
  [["decode",{},{},{"d":"I"},[
      [["reset","d"],["write","d"],["enter","run0"]]]]]
    + [range(35) | ["run\(.)",{},{},{},[[]]]]
' >shape
jq -c '
  .[0][2]={"t":"A"} |
  .[0][4]+=[[["declare","t"],["create","t"],["write","t"],["kill","t"]]] |
  .[1][2]={"u":"M"} |
  .[1][4]+=[[["declare","u"],["create","u"],["write","u"],["kill","u"]],
    [["in_place","zElem_set"]],[["in_place","add_int"]],
    [["in_place","max_int"]],[["in_place","not_bits"]]]
' shape >all
jq -nc '[range(971) | ["decode",[.,123],"run0",([0] + (if . < 30 then [1] else [] end))]]' >dec
jq -nc '
  [["run0",[[],[]],null,
    ([range(152)|1]+[range(2360)|2]+[range(7)|3]+[range(22)|4]+[range(8)|5])]]
  + [range(1;1455) | ["run\(.%35)",[[.],[]],null,[0]]]
' >exe
"$bin" coverage all dec exe >output
jq -e '.[0].counts.paths==971 and .[1].counts.paths==1455 and
       .[1].functions==35 and .[1].counts.create==152 and .[1].in_place.zElem_set==2360' output >/dev/null
jq -c '.[0][3]+=[1]' exe >changed
refuse 'tuple coverage' coverage all dec changed
jq -c '.[0][3]+=[2]' exe >changed
refuse 'different in-place helpers' coverage all dec changed
jq -c '.[1][3]={"d":"I"} | .[1][4][0]=[["reset","d"],["write","d"]]' all >changed
refuse 'scratch shared with callee' coverage changed dec exe
jq -c '.[1:]' dec >changed
refuse 'incomplete C branch inventory' coverage all changed exe
echo 'Matched the original lifetime report and checked 17 altered histories and inventories.'
