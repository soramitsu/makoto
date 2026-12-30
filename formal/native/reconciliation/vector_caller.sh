#!/bin/sh
# Check the actual callers of the grouped chain and both exits of its panic
# counter. The linked words are executed symbolically in Makoto, with Z3 for
# the remaining questions. Calls out of the batch are covered separately.
# Here a valid batch may return any ledger, count and status while it keeps
# its calling convention. The paths stop before the TLV resolver and the
# diagnostic routine. The host supplies readable columns, disjoint writable
# memory and the loaded image.
set -eu
usage() {
    echo 'usage: vector_caller.sh --image FILE [--kind chain] [--mutations]'
    echo '       vector_caller.sh --isa --image FILE --engine DIR --sail FILE --proof DIR [--cadical FILE]'
    echo '       vector_caller.sh --controls --engine DIR'
}
invalid() { usage >&2; exit 2; }
fail() { echo "$1" >&2; exit 1; }
image='' kind=chain engine=${SLEIGH_ENGINE:-} sail='' proof='' cadical='' mutations=0 controls=0 isa=0
while [ "$#" -gt 0 ]; do
    case $1 in
        --help|-h) usage; exit 0 ;;
        --mutations) mutations=1; shift; continue ;;
        --controls) controls=1; shift; continue ;;
        --isa) isa=1; shift; continue ;;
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
        --engine) engine=$value ;;
        --sail) sail=$value ;;
        --proof) proof=$value ;;
        --cadical) cadical=$value ;;
        *) invalid ;;
    esac
done
case $controls$isa$mutations in
    100) [ -z "$image$sail$proof$cadical" ] && [ -n "$engine" ] || invalid ;;
    010) [ -n "$image" ] && [ -n "$engine" ] && [ -n "$sail" ] && [ -n "$proof" ] || invalid ;;
    00?) [ -n "$image" ] && [ -z "$sail$proof$cadical" ] || invalid ;;
    *) invalid ;;
esac
[ "$kind" = chain ] || fail 'expected chain driver'
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
z3=$(command -v "${Z3:-z3}") || fail 'Z3 is not installed'
dir=$(mktemp -d "${TMPDIR:-/tmp}/vector-caller.XXXXXXXX")
finished=
trap 'status=$?; rm -rf "$dir"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
digest() {
    if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -c1-64
    else shasum -a 256 "$1" | cut -c1-64
    fi
}
mkdir "$dir/tools"
tool() {
    sh "$here/../selfhost.sh" --ordinary "${MAKOTO_DRIVER:?set MAKOTO_DRIVER to the self-hosted package driver}" "$here/$1" "$dir/tools/$1" >&2 || return 1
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
caller=${LINKED_CALLER:-$(tool linked_caller)}
checks=${VECTOR_CHECKS:-$(compiled vector_checks)}
link=${RELOCATION:-$(compiled relocation)}
steps=${HANDLER_CHECKS:-$(tool handler_checks)}
stack=${TIMED_CLOSURE:-$(compiled timed_closure)}
"$steps" steps >"$dir/steps.json"
"$steps" expected >"$dir/expected.json"
"$link" plan >"$dir/counter.json"

session() { sh "$here/solver_terms/run.sh" "$z3" "$caller" "$@"; }
# A program that asks Z3 leaves its report or one reason in a new file.
answered() {
    if jq -e 'type == "string"' "$1" >/dev/null 2>&1; then fail "$(jq -r . "$1")"; fi
}
# paths IMAGE REQUESTS OUTPUT ; the assertion, the counter and the thunk.
paths() {
    session follow "$3" "$1" "$dir/steps.json" "$dir/expected.json" "$dir/counter.json" "$2"
}
# callers IMAGE OUTPUT ; the closure, the adapter and their 146 accesses.
callers() {
    tail -c +12417 "$1" | head -c 1124 >"$dir/closure"
    "$stack" read "$dir/closure" 12416 67980 289400 >"$dir/calls.json"
    session callers "$2" "$1"
    answered "$2"
    jq -e --slurpfile calls "$dir/calls.json" '[$calls[0][] | .[1:3]] == .calls and
        .calls == [range(0; 1000000; 65535) | [., ([. + 65535, 1000000] | min)]]' "$2" >/dev/null ||
        fail 'coverage gap'
}
# layout ACCESSES DEPTH ; print the stack extents after Z3 has separated them.
# The controls call this in a condition, where set -e has no effect.
layout() {
    "$checks" layout "$1" "$2" >"$dir/extents" || return 1
    outer=$(jq '.[0]' "$dir/extents") || return 1
    panic=$(jq '.[1]' "$dir/extents") || return 1
    "$caller" layout "$outer" "$panic" >"$dir/layout.smt2" || return 1
    "$z3" -in <"$dir/layout.smt2" >"$dir/layout.txt" || true
    [ "$(sed -n 1p "$dir/layout.txt")" = sat ] || fail 'impossible caller layout'
    [ "$(sed -n '2,$p' "$dir/layout.txt")" = unsat ] || fail 'aliased or wrapping caller layout'
    jq -c '{stack_bytes:.[0],panic_bytes:.[1],batch_bytes:.[2],separated_pairs:33}' "$dir/extents"
}

if [ "$controls" = 1 ]; then
    gzip -dc "$here/vector_checks/fixtures/caller.gz" >"$dir/image"
    "$checks" requests caller >"$dir/requests"
    paths "$dir/image" "$dir/requests" "$dir/answers"
    answered "$dir/answers"
    callers "$dir/image" "$dir/driver"
    jq -c .accesses "$dir/driver" >"$dir/accesses"
    "$caller" edited "$dir/image" "$dir/requests" >"$dir/words"
    "$engine/translate" "$engine/AARCH64.sla" <"$dir/words" >"$dir/pcode"
    session compare "$dir/compared" "$dir/image" "$dir/requests" "$dir/pcode"
    answered "$dir/compared"
    said() { if "$@" >"$dir/said" 2>"$dir/reason"; then cat "$dir/said"; else jq -Rsc 'rtrimstr("\n")' "$dir/reason"; fi; }
    lay() { (layout "$1" "$2"); }
    count=$(jq length "$dir/requests")
    i=0
    while [ "$i" -lt "$count" ]; do
        jq -c ".[$i]" "$dir/requests" >"$dir/row"
        case $(jq -r '.[0]' "$dir/row") in
            callers)
                lay "$dir/accesses" 1088 >"$dir/extent"
                jq -c --slurpfile extent "$dir/extent" \
                    '[.words, .guard_paths, .failure_edges, .success, (.calls | length), .calls[-1],
                      (.accesses | length)] + [$extent[0][]]' "$dir/driver" ;;
            depth) said lay "$dir/accesses" "$(jq '.[1]' "$dir/row")" ;;
            outer)
                jq -c --slurpfile row "$dir/row" '. + [["adapter", $row[0][1], "stack", $row[0][2], 8, true]]' \
                    "$dir/accesses" >"$dir/more"
                said lay "$dir/more" 1088 ;;
            input)
                head -c "$(jq '.[1]' "$dir/row")" /dev/zero >"$dir/zeros"
                said env LINKED_CALLER="$caller" VECTOR_CHECKS="$checks" RELOCATION="$link" HANDLER_CHECKS="$steps" \
                    TIMED_CLOSURE="$stack" sh "$0" --image "$dir/zeros" --kind "$(jq -r '.[2]' "$dir/row")" ;;
            sleigh) jq -c ".[$i]" "$dir/compared" ;;
            *) jq -c ".[$i]" "$dir/answers" ;;
        esac
        i=$((i+1))
    done >"$dir/rows"
    jq -cj -s . "$dir/rows" >"$dir/observed"
    "$checks" check caller "$dir/observed"
    echo
    finished=yes
    exit 0
fi

# Bind the link before the analysis: its layout, the moved words, the batch.
files=${PATH_CONTROLS:-$(tool path_controls)}
reader=${MACHO_IMAGE:-$(compiled image)}
pins=${IMAGE_FIELDS:-$(tool image_fields)}
trials=${VECTOR_TRIALS:-$(tool vector_trials)}
"$files" file "$image" 1048576 >"$dir/image" 2>/dev/null || fail 'invalid grouped chain image'
"$reader" index "$dir/image" >"$dir/index"
PATH_CONTROLS=$files MACHO_IMAGE=$reader VECTOR_TRIALS=$trials TIMED_CLOSURE=$stack \
    sh "$here/grouped_image.sh" "$dir/image" chain "$dir/grouped"
"$checks" link-layout "$dir/image" "$dir/index" >/dev/null
"$checks" canonical "$dir/image" >"$dir/changed"
"$caller" constants "$dir/image" "$dir/index" >/dev/null
size=$(jq '.sections[.text][3]' "$dir/index")
"$pins" caller "$size" "$dir/image" >/dev/null
"$pins" pins "$here/image_fields/links.sha256" >"$dir/pins"
"$checks" caller-plan "$dir/image" >"$dir/plan"
version=$("$z3" --version | sed 's/^Z3 version \([0-9.]*\).*/\1/')

if [ "$isa" = 1 ]; then
    masks=${SAIL_MASKS:-$(tool sail_masks)}
    circuits=${SYMBOLIC_CIRCUIT:-$(tool symbolic_circuit)}
    "$files" file "$sail" 3145728 >"$dir/instrs64.sail" 2>/dev/null || fail 'invalid Sail file'
    "$caller" fetches "$dir/image" "$dir/plan" >"$dir/fetches"
    "$checks" caller-fetch "$dir/image" "$dir/fetches" "$here/sail_masks/spellings.json" >"$dir/request"
    "$masks" decode "$dir/instrs64.sail" "$dir/request" >"$dir/decoded"
    "$checks" caller-masks "$dir/decoded" >/dev/null
    if [ -n "$cadical" ]; then mkdir "$proof"; fi
    if [ ! -d "$proof" ] || [ -h "$proof" ]; then fail 'invalid proof directory'; fi
    "$caller" words "$dir/image" "$dir/plan" >"$dir/words"
    "$engine/translate" "$engine/AARCH64.sla" <"$dir/words" >"$dir/pcode"
    session effects "$dir/effects" "$dir/image" "$dir/plan" "$dir/pcode"
    answered "$dir/effects"
    # Regenerate each formula and check a refutation of exactly its bytes.
    export PATH_CONTROLS="$files"
    PATH_ENTER=${PATH_ENTER:-$dir/tools/enter}
    [ -x "$PATH_ENTER" ] ||
        "${CC:-cc}" -std=c11 -O2 -Wall -Wextra -Werror "$here/path_controls/enter.c" -o "$PATH_ENTER"
    if [ -z "${MAKOTO_RUP_CHECK:-}" ]; then
        MAKOTO_RUP_CHECK=$dir/tools/rup_check
        sh "$here/../selfhost.sh" --ordinary "${MAKOTO_DRIVER:?set MAKOTO_DRIVER to the self-hosted package driver}" \
            "$here/../rup_check" "$MAKOTO_RUP_CHECK" >&2
    fi
    export PATH_ENTER MAKOTO_RUP_CHECK
    count=$(jq '.jobs | length' "$dir/plan")
    set --
    : >"$dir/receipts"
    i=0
    while [ "$i" -lt "$count" ]; do
        label=$(jq -r ".jobs[$i][0]" "$dir/plan")
        sed -n "$((i+2))p" "$dir/effects" >"$dir/graph"
        "$circuits" expression sleigh "$dir/graph" >"$dir/problem"
        if [ -n "$cadical" ]; then
            sh "$here/path_evidence.sh" --problem "$dir/problem" --timeout 600 --produce "$proof/$label" \
                --cadical "$cadical" >"$dir/receipt"
        else
            sh "$here/path_evidence.sh" --problem "$dir/problem" --timeout 600 --replay "$proof/$label" >"$dir/receipt"
        fi
        jq -c --arg label "$label" '{($label): .}' "$dir/receipt" >>"$dir/receipts"
        set -- "$@" "$label"
        i=$((i+1))
    done
    "$files" inventory "$proof" $(printf '%s\n' "$@" | LC_ALL=C sort) >/dev/null ||
        fail 'unexpected proof data'
    sed -n 1p "$dir/effects" >"$dir/costs"
    # engine.sh compiles the sources of this release after checking the
    # processor description that has no copy in its output.
    jq -cn --slurpfile decoded "$dir/decoded" --slurpfile costs "$dir/costs" --slurpfile receipts "$dir/receipts" \
        --arg sla "$(digest "$engine/AARCH64.sla")" --arg z3 "$version" \
        '{model:{language:"AARCH64:LE:64:v8A",sla:$sla,
            pspec:"45784c3d7374bc84aacba3707c5e21fc9b5ac36cce485167a22d72d96dde82c9"},
          decoded:$decoded[0],costs:$costs[0],certificates:($receipts | add),
          versions:{pypcode:"4.1.0",z3:$z3}}' >"$dir/observed"
    "$checks" caller-report "$dir/image" "$dir/grouped/batch" "$dir/observed" >"$dir/report"
    jq --indent 2 . "$dir/report"
    finished=yes
    exit 0
fi

if [ "$mutations" = 1 ]; then echo '[["counter",136392,65536],["counter",137520,1]]' >"$dir/edits"
else echo '[]' >"$dir/edits"
fi
paths "$dir/image" "$dir/edits" "$dir/answers"
answered "$dir/answers"
callers "$dir/image" "$dir/driver"
jq -c .accesses "$dir/driver" >"$dir/accesses"
layout "$dir/accesses" 1088 >"$dir/extent"
: >"$dir/rejected"
# rejects LABEL REASON PROGRAM... ; the reason must be exactly this one.
rejects() {
    label=$1 reason=$2
    shift 2
    if "$@" >"$dir/said" 2>"$dir/why"; then fail "accepted $label edit"; fi
    [ "$(cat "$dir/why")" = "$reason" ] || fail "unexpected $label rejection: $(cat "$dir/why")"
    jq -cn --arg label "$label" --arg reason "$reason" '{($label): $reason}' >>"$dir/rejected"
}
if [ "$mutations" = 1 ]; then
    # Offset and target edits must fail before the signature of the whole
    # file is looked at. That includes the pair that crosses a page.
    jq -c . >"$dir/masks.json" <<'MASKS'
[[13888,0,"thunk","different thunk"],[12448,0,"ledger","different closure"],
[13536,0,"assertion-call","branch 0x34e0"],[68264,0,"batch-call","different adapter"],
[290720,0,"panic-call","branch 0x460a0"],[290592,29,"moved-page","address pair 0x46020"],
[137516,10,"counter-message","address pair 0x21928"],[377784,0,"closure-vtable","constant slot 0x5c3b8"],
[377384,0,"location","constant slot 0x5c228"],[338045,0,"diagnostic","moved constant 0x5197d"]]
MASKS
    i=0
    while [ "$i" -lt 10 ]; do
        "$checks" mutate "$dir/image" "$dir/masks.json" "$i" >"$dir/other"
        name=$(jq -r ".[$i][2]" "$dir/masks.json")
        why=$(jq -r ".[$i][3]" "$dir/masks.json")
        if [ "$i" -lt 7 ]; then rejects "$name" "$why" "$checks" canonical "$dir/other"
        else rejects "$name" "$why" "$caller" constants "$dir/other" "$dir/index"
        fi
        i=$((i+1))
    done
    jq -c 'del(.patches[] | select(. == [4295344680]))' "$dir/index" >"$dir/other"
    rejects location-rebase 'constant slot 0x5c228' "$caller" constants "$dir/image" "$dir/other"
    # The import of the resolver under a shorter name.
    jq -c '(.patches[] | select(.[0] == 4295363584) | .[2]) -= 1' "$dir/index" >"$dir/other"
    rejects resolver 'resolver slot' "$caller" constants "$dir/image" "$dir/other"
    recorded() { why=$(jq -r ".[$1] // empty" "$dir/answers"); [ -z "$why" ] || { echo "$why" >&2; return 1; }; }
    rejects atomic 'unknown atomic operation' recorded 0
    rejects diagnostic-call 'diagnostic target' recorded 1
    rejects short-stack 'wrong batch depth' "$checks" layout "$dir/accesses" 1072
    jq -c '. + [["adapter",40,"stack",160,8,true]]' "$dir/accesses" >"$dir/more"
    rejects outer-write 'caller frame escape' "$checks" layout "$dir/more" 1088
fi
jq -n --indent 2 --arg image "$(digest "$dir/image")" --arg batch "$(digest "$dir/grouped/batch")" --arg z3 "$version" \
    --slurpfile pins "$dir/pins" --slurpfile changed "$dir/changed" --slurpfile driver "$dir/driver" \
    --slurpfile plan "$dir/plan" --slurpfile layout "$dir/extent" --slurpfile counter "$dir/counter.json" \
    --slurpfile rejected "$dir/rejected" \
    '{kind:"chain",image_sha256:$image,batch_sha256:$batch,reference_sha256:$pins[0][0].chain,changed:$changed[0],
      driver:$driver[0],words:([$plan[0].regions[] | length] | add),
      regions:($plan[0].regions | map_values(length)),layout:$layout[0],solver:$z3,
      boundaries:$counter[0].boundaries,rejected:($rejected | add // {})}'
finished=yes
