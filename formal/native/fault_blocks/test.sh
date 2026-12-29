#!/bin/sh
# Portable controls for the certificate, transfer table and coverage report.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/fault-blocks.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    tool=$tmp/target/debug/fault_blocks
else
    tool=$(realpath "$1")
fi
cd "$tmp"
reject() {
    if "$tool" "$@" >output 2>error || [ -s output ]; then
        echo "unexpected result for $*" >&2
        exit 1
    fi
    grep -q 'invalid linked diagnostic evidence' error
}
cat >core <<'JSON'
{"files":["src/x.mkt"],"fns":[{"name":{"module":"m","name":"x"},"body":[
    {"site":3,"kind":{"Call":{"callee":{"Fn":0}}},"span":{"file":0,"lo":7,"hi":11}}]}]}
JSON
digest() {
    # One optional final newline is outside the Core digest.
    { printf 'makoto.core.v1\000'; printf '%s' "$(cat "$1")"; } | shasum -a 256 | cut -d' ' -f1
}
jq -n --arg id "sha256:$(digest core)" '{
  core:$id, assumptions:[], capabilities:{used:[]}, summary:{proved:1,total:1},
  obligations:[{id:"m::x#s3.bounds.1",class:"bounds",status:"proved"}]
}' >ofuda
[ "$("$tool" catalog core ofuda)" = 1 ]
for change in '.assumptions = [1]' '.capabilities.used = ["io"]' '.summary.proved = 0' \
              '.obligations[0].status = "open"' '.obligations[0].class = "shift"' \
              '.obligations += .obligations' '.core = "another"'; do
    jq "$change" ofuda >bad
    reject catalog core bad
done
for change in '.fns[0].body += .fns[0].body' '.fns[0].body[0].kind.Call.callee.Fn = 2'; do
    jq "$change" core >edited
    jq --arg id "sha256:$(digest edited)" '.core=$id' ofuda >bad
    reject catalog edited bad
done

# One ten-instruction block. The write and exit calls are two words apart.
printf '%028s' '' | tr ' ' '\000' >code
printf '\131\000\000\224\000\000\000\000\130\000\000\224' >>code
echo '{"functions":[[128,0,40]]}' >layout
echo '{"imports":[[512,"_fwrite"],[516,"_exit"],[520,"_memcpy"]]}' >imports
[ "$("$tool" scan code layout imports)" = 1 ]
jq '.imports += [[524,"_memcpy"]]' imports >bad
reject scan code layout bad
for word in 0 9; do
    cp code edited
    printf '\001\000\000\024' | dd of=edited bs=4 seek="$word" conv=notrunc 2>/dev/null
    reject scan edited layout imports
done
jq '.functions[0][2]=36' layout >bad
reject scan code bad imports

# Entry proofs can subsume a loop or a local state. Count each PC once
# in its strongest scope, and still include every theorem in the audit.
echo '{"blocks":[{"address":4,"site":"a"},{"address":8,"site":"b"},
                   {"address":12,"site":"b"},{"address":16,"site":"c"}]}' >data
jq -n '
  def entry($label;$addr): {caller:$label,diagnostic_pcs:[$addr],theorem:$label,lean:($label+"\n")};
  def guard($label): [{caller:"f",diagnostic_pcs:[4,16],guards:[{theorem:$label}],lean:($label+"\n")}];
  [[entry("r";4),entry("s";8)],[entry("a";4)],[entry("b";8)],
   [entry("c";12) + {caller:"simdutf8::utf8_words"}],
   [guard("d"),guard("e"),guard("f")],guard("g")]' >groups
printf 'first\n' >first
printf 'last @0@\n' >last
"$tool" assemble data groups first last candidate >coverage
jq -e '.write_exit_pairs == 4 and .distinct_faults == 3 and
  .guard_correspondence_scope == {from_entry_or_entry_prefix:2,at_UTF_loop_head:1,at_other_typed_operand_states_only:1}
  and .diagnostics_without_guard_correspondence == []' coverage >/dev/null
cat >expected <<'LEAN'
first
r
s
a
b
c
d
e
f
g
last ``a,``b,``c,``d,``e,``f,``g,``r,``s
LEAN
cmp expected candidate
for change in '.[5][0].diagnostic_pcs += [20]' '.[3][0].diagnostic_pcs=[]' '.[2]=[]' \
              '.[4][1][0].guards=[]' '.[0][1].caller="r"'; do
    jq "$change" groups >bad
    reject assemble data bad first last absent
    [ ! -e absent ]
done
printf '%s\n' first last >files
"$tool" rules files >hashes
"$tool" receipt coverage code ofuda hashes proofs-test >report
jq -e --arg id "sha256:$(digest core)" '.core==$id and .proof_directory=="proofs-test"
    and (.guard_rule_sha256|length)==2 and (.source_certificate|length)==71' report >/dev/null
echo 'Checked source records, paired transfers, complete coverage and overlapping guard scopes'
