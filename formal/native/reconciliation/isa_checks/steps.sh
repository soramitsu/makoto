#!/bin/sh
# usage: steps.sh Z3 TOOLS UNICORN IMAGE [--mutations]
# Execute each instruction of the closure, the adapter and the batch in
# the linked image 16 times with Unicorn and compare registers, flags,
# memory and accesses with the native effects. Then compare the effects
# with the symbolic batch machine in every typed context. UNICORN is the
# Unicorn package directory with include and lib. --mutations executes 13
# edited words, each of which must differ in the recorded place, and
# compares the eight edits of the batch symbolically. The report goes to
# standard output.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
if [ "$#" -lt 4 ] || [ "$#" -gt 5 ] || [ "${5:---mutations}" != --mutations ]; then
    echo 'usage: steps.sh Z3 TOOLS UNICORN IMAGE [--mutations]' >&2
    exit 2
fi
z3=$(command -v "$1")
tools=$(CDPATH='' cd -- "$2" && pwd)
sdk=$(CDPATH='' cd -- "$3" && pwd)
. "$here/observe.sh"
dir=$(mktemp -d "${TMPDIR:-/tmp}/isa-steps.XXXXXXXX")
finished=
trap 'status=$?; rm -rf "$dir"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
cat "$4" >"$dir/image"
cd "$dir"
emulator "$sdk"
bodies image
"$tools/relocation" plan >plan.json
session runtime_observer decoded decoded.json image plan.json
accepted decoded.json

# [LABEL, OFFSET, WORD, EXECUTED WORD]
jq -c '[("closure", "adapter", "batch") as $name | .[$name] | to_entries[] |
    ["\($name)[\(.key)] \(.value[2])", .value[0], .value[1], .value[1]]]' decoded.json >cases.json
steps cases.json verdicts.json
jq -r '.[][0] | strings' verdicts.json >different
if [ -s different ]; then cat different >&2; exit 1; fi
if [ "$#" = 5 ]; then
    "$tools/isa_checks" changes >changes.json
    jq -c --slurpfile code decoded.json 'map(. as [$name, $i, $old, $new] |
        if $code[0][$name][$i][1] == $old then ["\($name)[\($i)]", $code[0][$name][$i][0], $old, $new]
        else error("wrong mutation target") end)' changes.json >cases.edited
    steps cases.edited verdicts.edited
    jq -c --slurpfile cases cases.edited --slurpfile seen verdicts.edited '
        [range(length) as $i | $cases[0][$i][0] as $label | ($seen[0][$i][0] // "") |
            if . == "" then error("undetected change to " + $label)
            elif startswith("Difference: ") and endswith(": \($at[0][$i][4]) mismatch") then {($label): .[12:]}
            else error(.) end] | add' --slurpfile at changes.json changes.json >failures.json
    jq -c 'map(select(.[0] == "batch") | [.[1], .[3]])' changes.json >batch.edited
else
    echo null >failures.json
    echo '[]' >batch.edited
fi
session symbolic_batch audit symbolic.json batch batch.edited
jq -c '.selectors[]' symbolic.json >selectors
test -s selectors
while read -r row; do
    printf '%s\n' "$row" >selector.json
    "$tools/symbolic_circuit" selector base selector.json >/dev/null
done <selectors
solver_version
unicorn=$(./step --version)
closure=$(digest closure) adapter=$(digest adapter) batch=$(digest batch)
jq --arg image "$(digest image)" --arg z3 "$version" --arg unicorn "$unicorn" \
    --arg closure "$closure" --arg adapter "$adapter" --arg batch "$batch" \
    --slurpfile cases cases.json --slurpfile failures failures.json --slurpfile symbolic symbolic.json '
    . as $rows | $cases[0] as $cases |
    def region($name; $sha): [range($rows | length) | select($cases[.][0] | startswith($name + "[")) | $rows[.]] |
        {sha256: $sha, words: length, steps: (length * 16),
         conditional_branches: (map(select(.[1])) | length),
         memory_instructions: (map(select(.[2])) | length)};
    {image_sha256: $image, versions: {decoder: "instruction_operands", unicorn: $unicorn, z3: $z3},
     single_step: {seed: 8923061, trials: 16, regions: {closure: region("closure"; $closure),
         adapter: region("adapter"; $adapter), batch: region("batch"; $batch)}},
     symbolic_batch: $symbolic[0].symbolic_batch,
     scope: ["Finite Unicorn single steps cover integer and vector registers, SP, PC, NZCV and data accesses.",
             "Z3 compares the native effects with batch_machine at each batch word in typed contexts.",
             "This projection checks C and Z only. It assumes the ABI objects and cut invariants.",
             "No proof of the decoders, hardware, exceptions, concurrency or a whole-run access trace."]} +
    if $failures[0] == null then {} 
    else {controls: {unicorn: $failures[0], symbolic_counterexamples: $symbolic[0].symbolic_counterexamples}} end' verdicts.json
finished=yes
