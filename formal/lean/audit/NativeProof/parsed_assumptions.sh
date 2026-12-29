#!/usr/bin/env bash
# Run under lake env with the NativeProof modules built.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
root=$(cd "$here/../../../.." && pwd -P)
usage() { echo "usage: $0 [--kamotsu PATH] [--lean-output FILE]"; }
compiler=
output=
while (( $# )); do
    case "$1" in
        --kamotsu|--lean-output)
            [[ $# -ge 2 && -n $2 ]] || { usage >&2; exit 2; }
            if [[ $1 == --kamotsu ]]; then compiler=$2; else output=$2; fi
            shift 2 ;;
        -h|--help) usage; exit 0 ;;
        *) usage >&2; exit 2 ;;
    esac
done
: "${LEAN_PATH:?run under lake env after building audit.NativeProof.ParsedAssumptions}"
. "$here/assumption_cases/build.sh"
if [[ -z ${PARSED_ASSUMPTIONS:-} ]]; then
    build_reader parsed_assumptions
    PARSED_ASSUMPTIONS=$work/parsed_assumptions/target/debug/parsed_assumptions
elif [[ $PARSED_ASSUMPTIONS != /* ]]; then PARSED_ASSUMPTIONS=$PWD/$PARSED_ASSUMPTIONS; fi
(cd "$root" && cargo build --locked --offline --message-format=json -p makoto-front -p ukehi) \
    > "$work/cargo.jsonl"
bash "$here/interpreter_driver.sh" --parsed "$work/cargo.jsonl" \
    "$here/parsed_assumptions.rs" "$work/observer"

templates=$here/parsed_assumptions
source_file=$work/ObservedSources.lean
cat "$templates/header.lean.in" > "$source_file"
packages=0
total=0
clean=0
for i in {0..60}; do
    start_case "$i"
    (cd "$pkg" && "$ASSUMPTION_CASES" linked "$data" "$i") > "$folder/files"
    "$work/observer" < "$folder/files" > "$folder/trace"
    pending=$("$PARSED_ASSUMPTIONS" pending "$folder/files")
    invoke "$pending" audit
    "$ASSUMPTION_CASES" ledger "$root/crates" "$folder/audit.log" > "$folder/cli"
    if (( i == 0 )); then
        "$PARSED_ASSUMPTIONS" controls "$folder/files" "$folder/trace" "$folder/cli"
    fi
    n=$(cd "$folder" && "$PARSED_ASSUMPTIONS" theorem files trace cli "$templates/theorem.lean.in" "$i") ||
        { echo "parsed assumption fixture $i failed" >&2; exit 1; }
    (( (n > 0) == pending ))
    packages=$((packages+1))
    total=$((total+n))
    clean=$((clean+1-pending))
    cat "$folder/result.lean" >> "$source_file"
done
cat "$templates/controls.lean.in" >> "$source_file"
(
    cd "$work"
    export LEAN_PATH="$work:$LEAN_PATH"
    lean -DautoImplicit=false -DwarningAsError=true -Dlinter.unusedVariables=false \
        -DmaxRecDepth=4096 -o ObservedSources.olean ObservedSources.lean
    leanchecker ObservedSources
)
if [[ -n $output ]]; then cp "$source_file" "$output"; fi
echo "Replayed $packages parsed packages with $total ordered entries and $clean empty ledgers."
echo "Lean distinguished a reordered pair, a missing declaration and changed site numbering."
