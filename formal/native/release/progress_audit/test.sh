#!/bin/sh
# Exercise progress_audit and the separate progress_goals implementation
# on the same little-endian BL, RET, RET routine pair.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/progress-audit.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
for pkg in progress_audit progress_goals; do
    mkdir "$tmp/$pkg"
    cp -R "$here/../$pkg/src" "$here/../$pkg/Kamotsu.toml" "$tmp/$pkg/"
    "${KAMOTSU:-kamotsu}" --package "$tmp/$pkg" build >&2
done
cd "$tmp"
audit=./progress_audit/target/debug/progress_audit
goals=./progress_goals/target/debug/progress_goals
refuse() {
    if "$audit" "$@" >partial 2>error || [ -s partial ]; then
        echo "unexpected acceptance or partial output for $*" >&2
        exit 1
    fi
    grep -q 'invalid native progress evidence' error
}
printf '\002\000\000\224\300\003\137\326\300\003\137\326' >image
cat >view <<'JSON'
{"functions":[[4096,0,8],[4104,8,4]],"text":[4096,0,12],
 "fns":[{"module":"payload","name":"put_span"},{"module":"text","name":"write"}],
 "entries":[[0,4096,0,8],[1,4104,8,4]],"symbols":[["_a",0,8],["_b",8,4]],
 "imports":[[4112,"_memmove"],[4124,"_memcpy"]],"probes":[]}
JSON
"$audit" bounds view image >plan
head -n1 plan | jq -ec .data >layout
tail -n+2 plan >code
cmp code image
jq '.starts=.entries | del(.entries) | .start=4096' layout >links.json
"$audit" edges links.json code >edges.json
jq -e '.==[["call",[4104,4100]],["return",[]],["return",[]]]' edges.json >/dev/null
for mode in transitive local; do
    "$goals" "$mode" layout code "$here/../progress_goals/Bounds.lean.inc" image >claim
    head -n1 claim >"$mode.json"
    tail -n+2 claim >"$mode.lean"
    "$audit" "$mode" links.json code >observed
    grep -E '^def (env|entryBounds|imageTable) :' "$mode.lean" >declared
    cmp observed declared
done
# A BL directly into its continuation pays for both invocations.
printf '\001\000\000\224\300\003\137\326' >overlap
jq '.starts=[4096,4100]' links.json >two
"$audit" transitive two overlap >table
grep -Fq '[(4096,3),(4100,1)]' table
# A finite tail follows a self-cycle which must stay open.
printf '\000\000\000\024\300\003\137\326' >cycle
"$audit" transitive two cycle >table
grep -Fq ':= [(4100,1)]' table
echo 'Independent fixed-point tables agree with the local and transitive generators'
echo '{"test":"source"}' >sources
echo '{"test":"changed"}' >changed
set -- transitive.json transitive.lean local.json local.lean
"$audit" report view image view sources sources "$@" >receipt.json
jq -e '.local.entry_bounds=={"payload::put_span":2,"text::write":1} and
       .transitive.entry_bounds=={"payload::put_span":3,"text::write":1} and
       .darwin_imports==["_memcpy","_memmove"] and .local.core_entries==2' receipt.json >/dev/null
jq . receipt.json >pretty
"$audit" replay view image view sources sources "$@" pretty >again
cmp receipt.json again
jq '.local.core_entries=1' receipt.json >stale
refuse replay view image view sources sources "$@" stale
refuse report view image view sources changed "$@"
refuse report view image view sources sources local.json local.lean transitive.json transitive.lean
refuse report view image view sources sources transitive.json local.lean local.json local.lean
refuse proof overlap transitive.json transitive.lean
for edit in '.costs[0][1]+=1' '.costs[0][0]=9999' '.instructions_in_proof+=1'; do
    jq "$edit" transitive.json >bad
    refuse report view image view sources sources bad transitive.lean local.json local.lean
done
jq '.symbols += [["_substitute",0,8]]' view >ambiguous
refuse report ambiguous image view sources sources "$@"
"$audit" widths view image >packed
head -n1 packed | jq -e '.data==[["payload::put_span",0,4096,8],["text::write",1,4104,12]]' >/dev/null
tail -n+2 packed >code
cmp code image
"$audit" bulk view image >packed
head -n1 packed | jq -e '.cut==8 and .data.span==4096 and .data.text==4104 and .data.libc==[4112,4124]' >/dev/null
tail -n+2 packed >code
cmp code image
jq '.fns[1].name="empty" | .times=1023' view >constructor
"$audit" empty constructor image >packed
head -n1 packed | jq -e '.data[:2]==[4104,1023]' >/dev/null
tail -n+2 packed >code
tail -c4 image >routine
cmp routine code
for edit in '.text[2]=8' '.functions[1][1]=7' '.functions[0][2]=12'; do
    jq "$edit" view >bad
    refuse bounds bad image
done
jq '.entries[0][0]=1' view >bad
refuse widths bad image
jq '.imports[0][1]="_bzero"' view >bad
refuse bulk bad image
refuse empty view image
echo 'Checked four projections, finite costs, replay and fifteen altered inputs'
