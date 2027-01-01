#!/bin/sh
# Exercise lref_fit and lref_measure without running the native search.
# Usage: sh transitions-check.sh SEED MAKOTOC
set -eu
[ "$#" = 2 ] || { echo 'usage: transitions-check.sh SEED MAKOTOC' >&2; exit 2; }
absolute() { case "$1" in /*) printf '%s\n' "$1" ;; *) printf '%s\n' "$PWD/$1" ;; esac; }
seed=$(absolute "$1")
front=$(absolute "$2")
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/learn-transitions.XXXXXXXX")
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
trap 'rm -r "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
mkdir "$tmp/home" "$tmp/cache" "$tmp/build" "$tmp/std" "$tmp/record"
export LC_ALL=C HOME="$tmp/home" XDG_CACHE_HOME="$tmp/cache" TMPDIR="$tmp/build"
export OPTIMIZE=${OPTIMIZE:--O0} ELAN_HOME="$tmp/no-elan" KAMOTSU_EVIDENCE_CACHE=off
cd "$here/../../../.."

# Use the original package, observations, complete fitted source and report
# from the same independent recording. This fixture needs no std modules.
awk '/^; / { take = ($0 == "; words") } take' toolchain/learn/refine_command/recorded/search.txt > "$tmp/case"
awk -v dir="$tmp/record" -f toolchain/learn/compare_command/recorded.awk "$tmp/case"
while read -r key file path; do
    case $key in
        put|keep)
            mkdir -p "$tmp/$(dirname "$path")"
            case $file in
                =*) cp "$tmp/${file#=}" "$tmp/$path" ;;
                *) cp "$tmp/record/$file" "$tmp/$path" ;;
            esac ;;
        run|clear) ;;
        *) echo "unexpected fixture operation $key" >&2; exit 1 ;;
    esac
done < "$tmp/record/plan"

standard="binary64 byte_index byte_writer bytes decimal directory file_args file_buffer file_snapshot float_shortest fs hex json json_object json_order json_string json_text json_value little_endian path sha256 unicode utf8"
modules=
add() {
    folder=toolchain/$1
    prefix=$2
    shift 2
    for name do modules="$modules $folder/$prefix$name"; done
}
add base '' diag
add certify cert_ text number value json digest
add learn/minimize_command lmin_ json
add prove pv_ pretty
add learn '' real bit_tree/forest
add core '' wire declarations execution specs
add image '' image core_ids core_types
add validate val_ print diag types spec flow profile body records graph items
add interp int_ big heap types code eval sched body world state builtin exec run report show admit
add cgen cg_ core files text types memo unit layout own abi int walk big expr identity sha known fold profile crc range plan route suite \
    call const sym cursor group mask skip emit exact hints reuse program
add recipe rc_ target
add learn/evaluate_command leval_ json pure
add learn/benchmark_command lbench_ json times bands typed types symbols cases values fixture runner native report library state measure
add syntax syn_ ast codes unicode lex check parse format
add learn/refine_command lref_ text rules harness measure fit
add learn/equivalence '' bdd word
add learn/compare_command lcmp_ model code control loops reserve fusion words align sym order contract path induct predicate witness symbolic prove
# shellcheck disable=SC2086
sh toolchain/build-tool.sh "$seed" "$here/transitions.mkt" "$tmp/check" --host --std "$standard" -- $modules
cd "$tmp"
./check resources
echo 'Simultaneous per-call resource limits and four refusals passed'
emit() {
    "$front" emit-core --std "$tmp/std" "$tmp/$1" > "$1.core" 2>diagnostics || { cat diagnostics >&2; exit 1; }
}
emit in
./check fit in.core in/src/m.mkt rows.json >proposed
cmp proposed out/src/m.mkt
cp -R in candidate
mv proposed candidate/src/m.mkt
emit candidate
./check prove candidate.core out/learn.json
echo 'Four-row transition, missing post-state refusal and proof of both mutable parameters passed'
