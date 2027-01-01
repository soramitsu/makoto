#!/bin/bash
# Prove defined-input equivalence of selected Core functions and their
# linked ARM64 entries. core_equivalence states each theorem from both
# symbolic evaluators. Lean, leanchecker and the RUP reader check it.
set -euo pipefail
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)
usage() {
    echo 'usage: core_verify.sh --core CORE --object IMAGE --output DIR [--only NAME]... [--replay REPORT]'
    echo '       core_verify.sh --mutations --core CORE --object IMAGE [--proof-only]'
    echo '       core_verify.sh --signed-abi [--compiler MAKOTOC]'
    echo '       core_verify.sh --effect-catalog'
}
bad() { printf 'core_verify.sh: %s\n' "$1" >&2; usage >&2; exit 2; }
fail() { printf '%s\n' "$1" >&2; exit 1; }
hash() { shasum -a 256 <"$1" | cut -d' ' -f1; }

# check_one ID: state, prove and recheck one entry inside a private
# directory. Print its report row last.
check_one() {
    local id=$1 row name address kernel large start allow tactic heartbeats module proof goal cnf=null lrat=null
    row=$(jq -c --argjson id "$id" '.[]|select(.id==$id)' "$work/selected")
    name=$(jq -r .name <<<"$row")
    address=$(jq -r .address <<<"$row")
    allow=true
    tactic='bv_decide (config := { binaryProofs := false, trimProofs := false, timeout := 120 })'
    kernel=$(jq -r .kernel <<<"$row")
    if [ "$kernel" = true ]; then
        allow=false
        tactic='first | rfl | (simp +zetaDelta <;> grind)'
    fi
    # Optimized tags and signed encoders expand their nested loops into a
    # single theorem.
    heartbeats=400000
    large=$(jq -r .large <<<"$row")
    if [ "$large" = true ]; then heartbeats=2000000; fi
    module=CoreNative$id
    "$equivalence" "$work/core" "$work/ranges" "$work/image" "$id" "entry$id" "$tactic" >"$work/$id.goal"
    [ -s "$work/$id.goal" ] || fail "empty Core goal for $name"
    start=$(head -c 13 "$work/$id.goal")
    if [ "$start" = 'Unsupported: ' ]; then
        cat "$work/$id.goal" >&2
        exit 1
    fi
    tail -n 1 "$work/$id.goal" >"$work/$id.excluded"
    {
        printf 'import Std.Tactic.BVDecide\nimport Lean\nset_option maxRecDepth 65536\n'
        printf 'set_option maxHeartbeats %s\nset_option linter.unusedVariables false\n' "$heartbeats"
        sed '$d' "$work/$id.goal"
        cat "$here/core_axioms.lean.inc"
        printf '\nrun_cmd checkCoreAxioms `entry%s %s\n' "$id" "$allow"
    } >"$dest/$module.lean"
    proof=$dest/$module
    mkdir "$proof"
    printf 'Checking %s at 0x%x\n' "$name" "$address"
    (
        export LEAN_PATH=$dest MAKOTO_CORE_LRAT_DIR=$proof MAKOTO_CORE_CADICAL=$cadical
        unset MAKOTO_CORE_REPLAY_DIR
        if [ -n "$archive" ]; then
            # Never run a SAT search in replay. The checked wrapper returns
            # only a refutation matching Lean's freshly bit-blasted goal.
            export MAKOTO_CORE_REPLAY_DIR=$archive/$module
            unset MAKOTO_CORE_CADICAL
        fi
        # The || below turns errexit off in here, so each step has to stop.
        cd "$formal" || exit 1
        lean -j1 "-Dsat.solver=$here/core_lrat.sh" -DwarningAsError=true -R "$dest" \
            -o "$dest/$module.olean" "$dest/$module.lean" || exit 1
        leanchecker "$module" || exit 1
    ) || exit 1
    if [ "$allow" = true ]; then
        literal_rup "$proof" || exit 1
        cnf=$(hash "$proof/problem.cnf")
        lrat=$(hash "$proof/refutation.lrat")
        cnf=\"$cnf\" lrat=\"$lrat\"
    fi
    goal=$(hash "$dest/$module.lean")
    jq -c --slurpfile excluded "$work/$id.excluded" --arg goal "$goal" \
        --argjson cnf "$cnf" --argjson lrat "$lrat" '
        {id,name,address,bytes,machine_sha256,excluded_paths:$excluded[0],
         proof:(if .kernel then "lean-kernel" else "lean-and-lrat" end),obligation_sha256:$goal} +
        (if .scoped then {domain:"all ABI-valid inputs satisfying the Core preconditions"} else {} end) +
        (if .callees==[] then {} else {requires_entries:(.callees|map("payload::"+.))} end) +
        (if $cnf==null then {} else {cnf_sha256:$cnf,lrat_sha256:$lrat} end)' <<<"$row" >"$work/$id.row"
    if [ -n "$archive" ]; then
        jq -en --arg name "$name" --slurpfile old "$work/report" --slurpfile new "$work/$id.row" \
            'first($old[0].entries[]|select(.name==$name))==$new[0]' >/dev/null ||
            fail "regenerated evidence metadata mismatch for $name"
    fi
}

if [ "${1:-}" = --check-one ]; then
    # A worker of the run below shares its private directory.
    work=$2 dest=$3 archive=$4 formal=$here/../lean native=$here
    # shellcheck source=formal/native/release/literal_tools.sh
    . "$native/release/literal_tools.sh"
    check_one "$5"
    exit 0
fi
case "${1:-}" in
    -h|--help) usage; exit 0 ;;
    --effect-catalog) [ "$#" = 1 ] || bad 'unexpected argument'; cat "$here/core_entries.json"; exit 0 ;;
    --mutations) shift; exec bash "$here/core_mutations.sh" "$@" ;;
    --signed-abi) shift; exec bash "$here/core_signed_abi.sh" "$@" ;;
esac
core='' image='' out='' previous='' only=() probes=''
while [ "$#" -gt 0 ]; do
    case "$1" in
        --core=*|--object=*|--output=*|--replay=*|--only=*|--probes=*) set -- "${1%%=*}" "${1#*=}" "${@:2}" ;;
        --core|--object|--output|--replay|--only|--probes) [ "$#" -ge 2 ] || bad "argument $1: expected one argument" ;;
        *) bad "unrecognized argument: $1" ;;
    esac
    case "$1" in
        --core) core=$2 ;;
        --object) image=$2 ;;
        --output) out=$2 ;;
        --replay) previous=$2 ;;
        # core_signed_abi.sh names compiled entries outside the catalog.
        # Their theorems need ordinary Lean proof terms.
        --probes) probes=$2 ;;
        --only)
            jq -e --arg name "$2" 'any(.core+.encoder|.[];.==$name)' "$here/core_entries.json" >/dev/null ||
                bad "argument --only: invalid choice: $2"
            only+=("$2") ;;
    esac
    shift 2
done
if [ -z "$core" ] || [ -z "$image" ] || [ -z "$out" ]; then
    bad 'the following arguments are required: --core, --object, --output'
fi
mkdir -p -- "$out"
out=$(cd "$out" && pwd -P)
# Publish only completed evidence. Independent simultaneous runs have
# separate directories.
stage=$(mktemp -d "$out/.staging-XXXXXXXX")
finished=
trap 'rm -rf "$stage"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
work=$stage/work
dest=$stage/proofs
mkdir "$work" "$dest"
native=$here
# shellcheck source=formal/native/release/literal_tools.sh
. "$native/release/literal_tools.sh"
cp -- "$core" "$work/core"
cp -- "$image" "$work/image"
if [ -n "$previous" ]; then cp -- "$previous" "$work/report"; fi
reader=${MAKOTO_IMAGE_READER:-$(literal_build image)}
observer=${MAKOTO_CORE_OBSERVER:-$(literal_build core_observer)}
equivalence=${MAKOTO_CORE_EQUIVALENCE:-$(literal_build core_equivalence)}
MAKOTO_RUP_CHECK=${MAKOTO_RUP_CHECK:-$(literal_build rup_check)}
export MAKOTO_RUP_CHECK equivalence
export MAKOTO_IMAGE_READER=$reader
"$reader" ranges "$work/image" "$work/core" >"$work/ranges"
"$observer" entries "$work/core" "$work/image" "$work/ranges" >"$work/entries"

# Name the wanted entries, and the entries their linked calls rely on.
echo '[]' >"$work/probes"
if [ -n "$probes" ]; then
    cp -- "$probes" "$work/probes"
    cp "$work/probes" "$work/names"
elif [ "${#only[@]}" -gt 0 ]; then
    printf '%s\n' "${only[@]}" | jq -Rn '[inputs]' >"$work/names"
else
    jq .core "$here/core_entries.json" >"$work/names"
fi
jq -n --slurpfile names "$work/names" --slurpfile entries "$work/entries" --slurpfile ranges "$work/ranges" \
    --slurpfile saniwa "$here/saniwa/entries.json" --slurpfile probes "$work/probes" '
    $names[0] as $first |
    ($entries[0]|map(select(.[1] as $n|$first|index($n)))|map(.[3][])|unique) as $callees |
    ($first + (if $callees|index("write_wide") then ["payload::write_wide"] else [] end)
            + (if $callees|(index("read_word") or index("get_prefix")) then ["payload::read_word"] else [] end)
        |unique) as $wanted |
    ($entries[0]|map(select(.[1] as $n|$wanted|index($n)))) as $rows |
    {callees:$callees, missing:($wanted-($rows|map(.[1]))),
     duplicate:($rows|group_by(.[1])|map(select(length>1)|.[0][1])),
     selected:($rows|map(. as $row|{id:.[0],name:.[1],address:.[2],callees:.[3],
        bytes:first($ranges[0][]|select(.[0]==$row[0])|.[3]),
        start:first($ranges[0][]|select(.[0]==$row[0])|.[2]),
        kernel:any($saniwa[0].kernel[],$probes[0][];.==$row[1]),
        scoped:($row[1]=="payload::put_le" or $row[1]=="payload::get_le"),
        large:($row[1]=="encoder::write_signed" or
            ($row[3]==[] and ($row[1]=="payload::read_tag" or $row[1]=="encoder::write_tag")))}))}' >"$work/plan"
jq -r '.selected[]|[.id,.start,.bytes]|@tsv' "$work/plan" >"$work/rows"
: >"$work/hashes"
while read -r id start size; do
    head -c "$((start+size))" "$work/image" | tail -c "$size" >"$work/$id.code"
    code_hash=$(hash "$work/$id.code")
    printf '["%s"]\n' "$code_hash" >>"$work/hashes"
done <"$work/rows"
jq -c --slurpfile hashes "$work/hashes" '[.selected|to_entries[]|.value+{machine_sha256:$hashes[.key][0]}]' \
    "$work/plan" >"$work/selected"

image_hash=$(hash "$work/image")
core_hash=$(hash "$work/core")
archive=
if [ -n "$previous" ]; then
    jq -e --arg image "$image_hash" --arg core "$core_hash" '.image_sha256==$image and .core_sha256==$core' \
        "$work/report" >/dev/null || fail 'replay artifact identity mismatch'
    jq -e --slurpfile plan "$work/plan" '(.entries|map(.name)) as $names |
        ($names|length)==($names|unique|length) and
        (($plan[0].missing+($plan[0].selected|map(.name)))-$names)==[]' "$work/report" >/dev/null ||
        fail 'missing or duplicate replay entries'
    folder=$(jq -er '.proof_directory|select(type=="string" and startswith("proofs-") and
        (contains("/") or contains("\n")|not))' "$work/report") || fail 'invalid proof directory'
    previous=$(realpath "$previous")
    archive=$(dirname "$previous")/$folder
fi
jq -r '.duplicate[0:1][]|"duplicate Core function "+.' "$work/plan" >"$work/fault"
[ ! -s "$work/fault" ] || fail "$(cat "$work/fault")"
jq -r '.missing|select(.!=[])|"missing functions: "+join(", ")' "$work/plan" >"$work/fault"
[ ! -s "$work/fault" ] || fail "$(cat "$work/fault")"
prefix=$(cd "$formal" && lean --print-prefix)
export cadical=$prefix/bin/cadical

# These external lemmas share this exact image and Core.
for family in write read; do
    key=put_prefix
    if [ "$family" = read ]; then key=get_prefix; fi
    needed=$(jq --arg key "$key" 'any(.callees[];.==$key)' "$work/plan")
    if [ "$needed" = true ]; then
        sh "$here/checked_workers/replay.sh" "${family}_prefixes" "$work/image" "$work/core" \
            "$dest/$family-prefix-dependency" >"$work/external"
        jq -e --arg key "payload::$key" 'has($key)' "$work/external" >/dev/null || fail "missing $key proof"
    fi
done
# The dependencies above have their own proofs, so the entries can be
# checked concurrently. The report keeps their Core order.
jq -r '.[].id' "$work/selected" >"$work/jobs"
xargs -P 3 -n 1 bash "$here/core_verify.sh" --check-one "$work" "$dest" "$archive" <"$work/jobs" || exit 1
while read -r id; do cat "$work/$id.row"; done <"$work/jobs" >"$work/results"
# Readers of the report accept only lower case in this name.
final=proofs-$(printf '%s' "${stage##*.staging-}" | tr '[:upper:]' '[:lower:]')
jq -s --arg image "$image_hash" --arg core "$core_hash" --arg folder "$final" '{image_sha256:$image,core_sha256:$core,
    domain:"all ABI-valid inputs satisfying the Core preconditions, plus every other normal Core return unless an entry specifies its domain",
    proof_directory:$folder,entries:.}' "$work/results" >"$work/core-results.json"
[ ! -e "$out/$final" ] || fail "$final exists"
# The rows above commit to the raw proof bytes that a replay restores.
sh "$here/proof_store.sh" pack "$dest"
mv "$dest" "$out/$final"
mv -f "$work/core-results.json" "$out/core-results.json"
echo "Accepted $(wc -l <"$work/jobs" | tr -d ' ') complete ABI entries"
finished=yes
