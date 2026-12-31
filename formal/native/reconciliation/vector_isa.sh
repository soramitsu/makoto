#!/bin/sh
# Cross-check the grouped batch and its scalar fallback, one A64 word at a
# time. The effects that Makoto derives from the words are compared with
# the pinned SLEIGH model through Z3 and checked refutations, with the
# clause masks of the Sail source, and with single steps on Unicorn. This
# does not execute Sail or model hardware faults.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
usage() {
    echo 'usage: vector_isa.sh --image FILE --kind chain|slices --sail FILE --proof DIR'
    echo '           --engine DIR --unicorn-sdk DIR [--cadical FILE]'
    echo '       vector_isa.sh --controls --engine DIR'
}
invalid() { usage >&2; exit 2; }
fail() { echo "$1" >&2; exit 1; }
image='' kind='' sail='' proof='' cadical='' controls=0 engine=${SLEIGH_ENGINE:-} sdk=${UNICORN_SDK:-}
while [ "$#" -gt 0 ]; do
    case $1 in
        --help|-h) usage; exit 0 ;;
        --controls) controls=1; shift; continue ;;
        --*=*) flag=${1%%=*} value=${1#*=}; shift ;;
        --*) [ "$#" -ge 2 ] || invalid
            case $2 in -*) invalid ;; esac
            flag=$1 value=$2; shift 2 ;;
        *) invalid ;;
    esac
    [ -n "$value" ] || invalid
    if [ "$flag" = --kind ]; then kind=$value; continue; fi
    case $value in /*) ;; *) value=$PWD/$value ;; esac
    case $flag in
        --image) image=$value ;;
        --sail) sail=$value ;;
        --proof) proof=$value ;;
        --cadical) cadical=$value ;;
        --engine) engine=$value ;;
        --unicorn-sdk) sdk=$value ;;
        *) invalid ;;
    esac
done
[ -n "$engine" ] || invalid
case $engine in /*) ;; *) engine=$PWD/$engine ;; esac
if [ "$controls" = 1 ]; then
    [ -z "$image$kind$sail$proof$cadical" ] || invalid
else
    [ -n "$image" ] && [ -n "$sail" ] && [ -n "$proof" ] && [ -n "$sdk" ] || invalid
    case $kind in chain|slices) ;; *) invalid ;; esac
fi
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
z3=$(command -v "${Z3:-z3}") || fail 'Z3 is not installed'
dir=$(mktemp -d "${TMPDIR:-/tmp}/vector-isa.XXXXXXXX")
finished=
trap 'status=$?; rm -rf "$dir"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
ask_dir=$dir
. "$here/ask_checker.sh"
# The checked call of the SLEIGH engine, and digest. session is replaced below.
. "$here/isa_checks/observe.sh"
mkdir "$dir/tools"
tool() {
    sh "$here/../toolchain.sh" --ordinary "${MAKOTO_DRIVER:?set MAKOTO_DRIVER to the self-hosted package driver}" "$here/$1" "$dir/tools/$1" >&2 || return 1
    echo "$dir/tools/$1"
}
# The self-hosted driver cannot read every package yet. Kamotsu builds the others.
compiled() {
    src=$here/$1
    if [ "$1" = image ]; then src=$here/../image; fi
    mkdir "$dir/tools/$1.build"
    cp -R "$src/src" "$src/Kamotsu.toml" "$dir/tools/$1.build/"
    "${KAMOTSU:-kamotsu}" --package "$dir/tools/$1.build" build >&2 || return 1
    echo "$dir/tools/$1.build/target/debug/$1"
}
isa=${GROUPED_ISA:-$(tool grouped_isa)}
evidence=${VECTOR_EVIDENCE:-$(tool vector_evidence)}
trials=${VECTOR_TRIALS:-$(tool vector_trials)}
circuits=${SYMBOLIC_CIRCUIT:-$(tool symbolic_circuit)}
export VECTOR_TRIALS="$trials" SYMBOLIC_CIRCUIT="$circuits"
session() { sh "$here/solver_terms/run.sh" "$z3" "$isa" "$@"; }
# A program that asks Z3 leaves its report or one reason in a new file.
answered() {
    refusal=0
    jq -e 'type == "string"' "$1" >/dev/null 2>&1 || refusal=$?
    case $refusal in
        0) fail "$(jq -r . "$1")" ;;
        1) ;;
        *) fail 'unreadable solver report' ;;
    esac
}
# translate WORDS PCODE ; both are names in the private directory.
translate() { (cd "$dir" && sleigh "$1" "$2"); }
ask_checker "$evidence" plan >"$dir/plan"

if [ "$controls" = 1 ]; then
    (cd "$dir" && model)
    ask_checker "$trials" requests >"$dir/requests"
    ask_checker "$isa" edited "$dir/requests" >"$dir/questions"
    translate questions rows
    session controls "$dir/answers" "$dir/requests" "$dir/plan" "$dir/rows"
    answered "$dir/answers"
    ask_checker "$isa" graphs "$dir/requests" >"$dir/graphs"
    count=$(jq length "$dir/requests")
    i=0
    while [ "$i" -lt "$count" ]; do
        case $(jq -r ".[$i][0]" "$dir/requests") in
            product|divide)
                sed -n "$((i+1))p" "$dir/graphs" >"$dir/graph"
                ask_checker "$circuits" words vector "$dir/graph" >"$dir/bits"
                # A product of constants has 64 constant bits. jq has no
                # integers of that size, so vector_trials reads them. The
                # quotients share their gates only for equal operands.
                ask_checker "$isa" bits "$dir/bits" ;;
            swap)
                sh "$here/vector_proof/run.sh" commit --swap "$(jq ".[$i][1]" "$dir/requests")" \
                    "$(jq ".[$i][2]" "$dir/requests")" >"$dir/swapped"
                jq -c '.[0]' "$dir/swapped" ;;
            *) jq -c ".[$i]" "$dir/answers" ;;
        esac
        i=$((i+1))
    done >"$dir/rows"
    { printf '['; paste -s -d , "$dir/rows" | tr -d '\n'; printf ']'; } >"$dir/observed"
    ask_checker "$trials" check "$dir/observed"
    echo
    finished=yes
    exit 0
fi

files=${PATH_CONTROLS:-$(tool path_controls)}
reader=${MACHO_IMAGE:-$(compiled image)}
stack=${TIMED_CLOSURE:-$(compiled timed_closure)}
export PATH_CONTROLS="$files"
MACHO_IMAGE=$reader TIMED_CLOSURE=$stack sh "$here/grouped_image.sh" "$image" "$kind" "$dir/grouped"
code=$dir/grouped/code

# The clauses of the Sail decoder that match each word.
masks=${SAIL_MASKS:-$(tool sail_masks)}
ask_checker "$evidence" model "$sail" "$(dirname "$sail")/v8_base.sail" >"$dir/instrs64.sail"
ask_checker "$isa" names "$code" >"$dir/words"
jq -c --slurpfile words "$dir/words" '
    {scope:"vector",words:$words[0],spellings:(. + {"9":"sbcs","13":"sub","45":"bic","47":"orr mov",
     "55":"orr mov","69":"b.eq b.hi b.hs b.lo b.ne b.ls","88":"bsl","89":"eor","130":"cmeq","140":"cmtst",
     "146":"cmhi","665":"ldr","691":"msub","763":"uaddlv","766":"uaddw uaddw2","782":"udiv","844":"umaxv",
     "1010":"tbz","1022":"mov umov"})}' "$here/sail_masks/spellings.json" >"$dir/request"
ask_checker "$masks" decode "$dir/instrs64.sail" "$dir/request" >"$dir/decoded"
jq -c --slurpfile decoded "$dir/decoded" '[[.[][1]],$decoded[0]]' "$dir/words" >"$dir/clauses"
ask_checker "$evidence" masks "$dir/clauses" >"$dir/matched"
jq -r '.[0][]' "$dir/matched" >"$dir/positions"
while read -r index; do
    jq -c ".[$index][1]" "$dir/decoded" >"$dir/fields"
    ask_checker "$masks" ext "$dir/fields" >"$dir/lanes"
    jq -c --argjson index "$index" '[$index,.]' "$dir/lanes"
done <"$dir/positions" >"$dir/rows"
jq -cs . "$dir/rows" >"$dir/shapes"
session extracts "$dir/orders" "$code" "$dir/shapes"
answered "$dir/orders"
[ "$(cat "$dir/orders")" = "$(jq '.[0] | length' "$dir/matched")" ] || fail 'incomplete Sail checks'

# The p-code of each word, with a refutation of every difference.
ask_checker "$isa" questions "$code" >"$dir/questions"
translate questions rows
session effects "$dir/effects" "$code" "$dir/plan" "$dir/rows"
answered "$dir/effects"
sed '1d' "$dir/effects" >"$dir/graphs"
jq -r '.jobs[][3]' "$dir/plan" >"$dir/labels"
set -- vector "$dir/graphs" "$dir/labels" "$proof" "$dir/receipts"
sh "$here/circuit_proofs.sh" "$@" ${cadical:+"$cadical"}
sed -n 1p "$dir/effects" | jq -c --slurpfile model "$dir/model.json" --slurpfile receipts "$dir/receipts" \
    '[["AARCH64:LE:64:v8A",$model[0].sla,$model[0].pspec],
      .,[$receipts[0] | to_entries[] | [.key,.value]]]' >"$dir/costs"
ask_checker "$evidence" report "$dir/costs" >"$dir/sleigh"

# Sixteen register states for each word, one instruction at a time.
states=${INSTRUCTION_TRIALS:-$(compiled instruction_trials)}
expected=${SAIL_TRIALS:-$(tool sail_trials)}
steps=${GROUPED_STEPS:-$(tool grouped_steps)}
"${CC:-cc}" -std=c11 -D_POSIX_C_SOURCE=200809L -Wall -Wextra -Werror -O2 -I "$sdk/include" \
    "$here/grouped_steps/step.c" "$sdk/lib/libunicorn.a" -lm -lpthread -o "$dir/tools/step"
ask_checker "$expected" program 1 grouped "$code" >"$dir/program"
ask_checker "$states" plan "$dir/program" >"$dir/states"
ask_checker "$expected" effects 1 "$dir/states" grouped "$code" >"$dir/changes"
ask_checker "$steps" requests "$dir/program" "$dir/states" >"$dir/steps"
"$dir/tools/step" <"$dir/steps" >"$dir/replies"
ask_checker "$steps" verdict "$dir/program" "$dir/states" "$dir/changes" "$dir/replies" >"$dir/emulation"

version=$("$z3" --version | sed 's/^Z3 version \([0-9.]*\).*/\1/')
unicorn=$("$dir/tools/step" --version)
[ -n "$version" ] && [ -n "$unicorn" ] || fail 'no version of Z3 or Unicorn'
jq -n --indent 2 --arg kind "$kind" --arg image "$(digest "$dir/grouped/image")" \
    --arg batch "$(digest "$dir/grouped/batch")" --arg scalar "$(digest "$dir/grouped/scalar")" \
    --arg z3 "$version" --arg unicorn "$unicorn" \
    --slurpfile sail "$dir/matched" --slurpfile sleigh "$dir/sleigh" --slurpfile emulation "$dir/emulation" \
    --slurpfile model "$dir/model.json" \
    '{kind:$kind,image_sha256:$image,sail:$sail[0][1],sleigh:$sleigh[0],emulation:$emulation[0],
      hashes:{batch:$batch,scalar:$scalar},versions:{pypcode:$model[0].pypcode,z3:$z3,unicorn:$unicorn}}'
finished=yes
