#!/bin/sh
# Prove the linked String encoder: its preflight guards and every path
# through its frame. encoder_frames and encoder_preflight state each claim.
# Lean, leanchecker and the separate RUP reader then check it.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
umask 077
usage() {
    echo 'usage: encoder_frame.sh IMAGE OUT'
    echo '       encoder_frame.sh --mutations [--release] IMAGE'
    echo '       encoder_frame.sh --guards [--release] --image IMAGE --core CORE (--output DIR | --mutations)'
    echo '       encoder_frame.sh --observe-checked IMAGE OUT RECORD CORE GUARDS PREFLIGHT [ARCHIVE]'
    echo '       encoder_frame.sh --release-obligation IMAGE CORE GOAL INFO'
    echo '       encoder_frame.sh --release-frame IMAGE STAGE REPORT TRACE [ARCHIVE]'
    echo '       encoder_frame.sh --public-preflight IMAGE CORE OUT'
    echo '       encoder_frame.sh --public-replay WORK STAGE [ARCHIVE]'
    echo '       encoder_frame.sh --state timed|release|public IMAGE [CASES]'
}
bad() { usage >&2; exit 2; }
fail() { echo "$1" >&2; exit 1; }
native=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
prepared=_makoto_encode_prepared
public=_makoto_13norito_string_7strings_encode

# Bash 3.2 ends a script with status 0 when a fatal shell error runs an EXIT
# trap. Only a run that reaches its end may report success.
finished=
# A worker of --public-replay shares the parent's private directory.
if [ "${1:-}" = --public-case ]; then
    work=$2
else
    work=$(mktemp -d "${TMPDIR:-/tmp}/encoder-frame.XXXXXXXX")
    # MAKOTO_KEEP_WORK=1 leaves the goals, proofs and logs for inspection.
    if [ -z "${MAKOTO_KEEP_WORK:-}" ]; then
        trap 'status=$?; rm -rf "$work"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
    fi
    trap 'exit 1' HUP INT TERM
    work=$(CDPATH='' cd "$work" && pwd -P)
fi
# shellcheck source=formal/native/release/literal_tools.sh
. "$native/release/literal_tools.sh"

# Status 1 is an ordinary refusal by a checker. A crash, a missing program
# or an input which could not be written must never count as a rejected
# control. Only this function records a refusal. Every program below prints
# its result, so success without output is an error as well.
denied=
tool() {
    true >"$work/output" || fail "could not write $work/output"
    status=0
    "$@" >"$work/output" || status=$?
    case $status in
        0)  [ -s "$work/output" ] || fail "$1 printed no result"
            cat "$work/output" || fail "could not copy the result of $1" ;;
        1) denied=yes; return 1 ;;
        *) fail "$1 ended with status $status" ;;
    esac
}

# written FILE: the shell ignores a failed command inside a condition, so
# check each file which was put together from several commands.
written() { jq -e . "$1" >/dev/null || fail "could not write $1"; }

build_tools() {
    reader=${MAKOTO_IMAGE_READER:-$(literal_build image)}
    if [ "$1" != frames ]; then
        lifter=${MAKOTO_PUBLIC_PREFLIGHT:-$(literal_build release/public_preflight)}
        if [ -z "${MAKOTO_ENCODER_PREFLIGHT:-}" ]; then
            literal_copy word_terms
            literal_copy core_model
        fi
        guards=${MAKOTO_ENCODER_PREFLIGHT:-$(literal_build encoder_preflight)}
    fi
    if [ "$1" != guards ]; then
        effects=${MAKOTO_FRAME_EFFECTS:-$(literal_build release/frame_effects)}
        if [ -z "${MAKOTO_ENCODER_FRAMES:-}" ]; then
            literal_copy word_terms
            literal_copy frame_machine
        fi
        frames=${MAKOTO_ENCODER_FRAMES:-$(literal_build encoder_frames)}
    fi
    MAKOTO_RUP_CHECK=${MAKOTO_RUP_CHECK:-$(literal_build rup_check)}
    export MAKOTO_RUP_CHECK
}

# freeze IMAGE NAME: keep one copy of the image and its index.
freeze() {
    mkdir -p "$work/$2" && cp "$1" "$work/$2/image" || fail "could not copy $1"
    tool "$reader" index "$work/$2/image" >"$work/$2/index"
}

# The Python observers printed their receipts with these separators.
spaced() {
    jq -r 'def text: if type=="object" then "{"+([to_entries[]|"\(.key|tojson): \(.value|text)"]|join(", "))+"}"
        elif type=="array" then "["+(map(text)|join(", "))+"]" else tojson end; text'
}

# guard_claim NAME CORE SYMBOL MODE: regenerate the preflight claim.
guard_claim() {
    guard=$work/$1
    jq -cn --arg symbol "$3" '[$symbol]' >"$guard/symbol" || fail 'could not write the symbol'
    tool "$reader" code "$guard/image" "$guard/symbol" >"$guard/code" || return 1
    printf 'null\n' >"$guard/export" || fail 'could not write the export'
    if [ "$4" = plan ]; then
        tool "$reader" export "$guard/image" "$3" >"$guard/export" || return 1
    fi
    jq -cj --arg symbol "$3" --slurpfile code "$guard/code" --slurpfile export "$guard/export" '
        $code[0][0] as [$at,$body] |
        ([.segments[] | select(.[1]<=$at and $at<.[1]+.[2])] | if length==1 then .[0] else error("segment") end) as $row |
        [$symbol,$at] + (if $export[0]==null then [] else $export end) + [$row[3]+$at-$row[1],($body|length)/2]
        ' "$guard/index" >"$guard/entry" || fail "could not locate $3"
    tool "$lifter" "$4" "$2" "$guard/image" "$guard/entry" >"$guard/plan" || return 1
    tool "$guards" "$2" "$guard/plan" >"$guard/claim" || return 1
    jq -j '.[0]' "$guard/claim" >"$guard/binders" || fail 'could not write the binders'
    jq -j '.[1]' "$guard/claim" >"$guard/proposition" || fail 'could not write the proposition'
}

guard_module() {
    tool "$lifter" render "$guard/binders" "$guard/proposition" "$native/core_axioms.lean.inc" \
        >"$1/Prepared.lean" || fail 'could not write the preflight theorem'
}

# guard_proof NAME CORE SYMBOL MODE OUT: prove the claim. A caller can
# supply retained refutations through MAKOTO_CORE_REPLAY_DIR.
guard_proof() {
    guard_claim "$1" "$2" "$3" "$4" || return 1
    mkdir -p "$5"
    folder=$(CDPATH='' cd "$5" && pwd -P) || return 1
    guard_module "$folder"
    literal_lean "$folder" Prepared "${MAKOTO_CORE_REPLAY_DIR:-}" >&2
}

guard_receipt() { jq -c '.[2]' "$work/$1/plan"; }

# frame_packet NAME KIND: state the goal of every row in NAME/cases.
# Release and public goals need two passes. The first pass reports the
# effects of each path. A separate checker turns them into equations.
frame_packet() {
    frame=$work/$1
    printf '[]\n' >"$frame/functions"
    printf '[]\n' >"$frame/partitions"
    printf '{}\n' >"$frame/refusals"
    if [ "$2" != timed ]; then
        entry=$prepared
        if [ "$2" = public ]; then entry=$public; fi
        tool "$frames" reachable "$frame/image" "$frame/index" "$entry" >"$frame/bodies" || return 1
        rows=$(jq length "$frame/bodies")
        {
            printf '['
            row=0
            while [ "$row" -lt "$rows" ]; do
                if [ "$row" -gt 0 ]; then printf ','; fi
                jq -j ".[$row][1]" "$frame/bodies" | xxd -r -p >"$frame/body"
                [ "$(($(wc -c <"$frame/body")*2))" = "$(jq ".[$row][1]|length" "$frame/bodies")" ] ||
                    fail "could not write $frame/body"
                jq -cj "\"[\",(.[$row][0]|tojson),\",\"" "$frame/bodies"
                tool "$effects" decode "$frame/body" || return 1
                if [ "$2" = public ]; then
                    printf ','
                    tool "$partitions" decode "$frame/body" || return 1
                fi
                printf ']'
                row=$((row+1))
            done
            printf ']'
        } >"$frame/functions"
        written "$frame/functions"
    fi
    if [ "$2" = release ]; then
        {
            printf '{"short":'
            tool "$effects" short || fail 'no plan for a short output'
            printf ',"bad-alignment":'
            tool "$effects" bad-alignment || fail 'no plan for a bad alignment'
            printf '}'
        } >"$frame/refusals"
        written "$frame/refusals"
    fi
    if [ "$2" = public ]; then
        rows=$(jq length "$frame/cases")
        {
            printf '['
            row=0
            while [ "$row" -lt "$rows" ]; do
                if [ "$row" -gt 0 ]; then printf ','; fi
                jq -c ".[$row]|[.[1],.[2],.[3],(.[3]!=8),.[4]]" "$frame/cases" >"$frame/partition" ||
                    fail "could not write $frame/partition"
                tool "$partitions" partition "$frame/partition" || return 1
                row=$((row+1))
            done
            printf ']'
        } >"$frame/partitions"
        written "$frame/partitions"
    fi
    frame_request >"$frame/request"
    written "$frame/request"
    if [ "$2" != timed ]; then
        tool "$frames" "$2" "$frame/image" "$frame/index" "$frame/request" >"$frame/shapes" || return 1
        rows=$(jq '.cases|length' "$frame/shapes")
        {
            printf '['
            row=0
            while [ "$row" -lt "$rows" ]; do
                if [ "$row" -gt 0 ]; then printf ','; fi
                jq -c ".cases[$row].request|if .==null then null else .[1] end" "$frame/shapes" >"$frame/shape" ||
                    fail "could not write $frame/shape"
                case $(jq -r ".cases[$row].request|if .==null then \"none\" else .[0] end" "$frame/shapes") in
                    none) printf '[]' ;;
                    project) tool "$effects" project "$frame/shape" || return 1 ;;
                    refusal) tool "$partitions" refusal "$frame/shape" || return 1 ;;
                    *) return 1 ;;
                esac
                row=$((row+1))
            done
            printf ']'
        } >"$frame/effects"
        written "$frame/effects"
        frame_request "$frame/effects" >"$frame/request"
        written "$frame/request"
    fi
    tool "$frames" "$2" "$frame/image" "$frame/index" "$frame/request" >"$frame/packet"
}

frame_request() {
    printf '{"cases":'
    cat "$frame/cases"
    printf ',"functions":'
    cat "$frame/functions"
    printf ',"refusals":'
    cat "$frame/refusals"
    printf ',"partitions":'
    cat "$frame/partitions"
    if [ "$#" = 1 ]; then printf ',"effects":'; cat "$1"; fi
    printf '}\n'
}

# frame_module PACKET INDEX OUT ARCHIVE: write the theorem of one goal. The
# two early returns are closed by reflexivity and must not use the solver.
frame_module() {
    name=$(jq -r ".cases[$2].name" "$1")
    folder=$3/$name
    mkdir -p "$folder"
    folder=$(CDPATH='' cd "$folder" && pwd -P)
    refused=$(jq -r ".cases[$2].refused" "$1")
    if [ "$refused" = true ]; then solved=false replay=plain
    else solved=true replay=${4:+$4/$name}; fi
    goal=$work/goal-$name
    jq -ej ".cases[$2].goal" "$1" >"$goal" || fail "no goal for $name"
    {
        printf 'import Lean\nimport Std.Tactic.BVDecide\nset_option maxRecDepth 65536\n'
        printf 'set_option linter.unusedVariables false\nset_option maxHeartbeats 2000000\n'
        cat "$goal" "$native/core_axioms.lean.inc"
        # shellcheck disable=SC2016
        printf '\nrun_cmd checkCoreAxioms `frame %s\n' "$solved"
    } >"$folder/FrameCandidate.lean" || fail "could not write the theorem for $name"
}

frame_proof() {
    frame_module "$@"
    literal_lean "$folder" FrameCandidate "$replay"
}

encoder_cases() {
    jq -cn '[["empty",0,1],["small",23,1],["medium",300,2],["large",20000,3]] as $sizes |
        [$sizes[]|.+[false,null]] + [$sizes[]|[.[0]+"-padded",.[1],.[2],true,null]] +
        [["bad-alignment",0,1,false,true],["short-or-oversize",0,1,false,false]]'
}

# frame_run IMAGE KIND OUT ARCHIVE: prove ten paths and print the report.
frame_run() {
    freeze "$1" frame || exit 1
    encoder_cases >"$work/frame/cases"
    frame_packet frame "$2" || exit 1
    mkdir -p "$3"
    archive=''
    if [ -n "$4" ]; then archive=$(CDPATH='' cd "$4" && pwd -P); fi
    row=0
    while [ "$row" -lt 10 ]; do
        frame_proof "$work/frame/packet" "$row" "$3" "$archive" >&2
        row=$((row+1))
    done
    digest=$(shasum -a 256 <"$work/frame/image")
    [ -n "$digest" ] || fail 'shasum printed no result'
    jq -c --arg kind "$2" --arg digest "${digest%% *}" '{image_sha256:$digest,
        partitions:(reduce .cases[] as $x ({};.[$x.name]=$x.visited)),instructions,
        requires:((if $kind=="release" then [] else ["the timed compact prefix writer"] end) +
            ["the timed read/copy CRC64 helper"]),
        domain:"valid disjoint output, schema and Text loans, all u64 alignments, capacities and stored lengths, defined nonwrapping loans",
        property:"returns the exact compact String frame including padding and CRC64-XZ on success; returns zero with unchanged caller memory on rejection"}' \
        "$work/frame/packet"
}

# Without the solver Lean would refuse every control.
need_solver() {
    solver=$(cd "$formal" && lake env which cadical) || solver=''
    [ -x "$solver" ] || fail 'cadical is missing'
}

# control FAMILY INDEX: write one changed image and its description.
control() {
    mkdir -p "$work/changed"
    tool "$controls" "$1" "$work/metadata" "$work/base/image" "$2" >"$work/control" ||
        fail "no control $2 for this encoder"
    head -n 1 "$work/control" >"$work/changed/header"
    tail -n +2 "$work/control" >"$work/changed/image"
    [ "$(wc -c <"$work/changed/image")" = "$(wc -c <"$work/base/image")" ] || fail 'invalid control image length'
    label=$(jq -r .label "$work/changed/header")
}

# disproved FOLDER MODULE TEXT: a changed theorem counts as rejected only when
# Lean itself refuses it with a counterexample. An accepted module leaves
# its olean file, so a later failure in leanchecker or the RUP reader, a
# missing solver and a time limit are errors.
disproved() {
    status=0
    literal_lean "$1" "$2" '' >"$work/log" 2>&1 || status=$?
    cat "$work/log" >&2
    if [ "$status" = 0 ]; then fail "$3 $label"; fi
    [ "$status" = 1 ] && [ ! -e "$1/$2.olean" ] && grep -q counterexample "$work/log" ||
        fail "could not check: $label"
    echo "Rejected $label"
}

guard_mutations() {
    need_solver
    controls=${MAKOTO_ENCODER_CONTROLS:-$(literal_build encoder_controls)}
    freeze "$1" base || exit 1
    tool "$frames" symbols "$work/base/image" "$work/base/index" >"$work/symbols" || fail "no symbols in $1"
    jq -cn --slurpfile rows "$work/symbols" '{symbols:$rows[0]}' >"$work/metadata"
    number=0
    while :; do
        control "$3" "$number"
        tool "$reader" index "$work/changed/image" >"$work/changed/index" || fail "could not read: $label"
        mkdir "$work/proof-$number"
        guard_claim changed "$2" "$prepared" "$4" || fail "could not state: $label"
        guard_module "$work/proof-$number"
        disproved "$work/proof-$number" Prepared 'accepted mutation:'
        if [ "$(jq -r .last "$work/changed/header")" = true ]; then return; fi
        number=$((number+1))
    done
}

# A changed frame can also be refused before there is a goal to prove.
frame_mutations() {
    need_solver
    controls=${MAKOTO_ENCODER_CONTROLS:-$(literal_build encoder_controls)}
    freeze "$1" base || exit 1
    tool "$frames" symbols "$work/base/image" "$work/base/index" >"$work/symbols" || fail "no symbols in $1"
    family=frame
    printf 'null\n' >"$work/traced"
    if [ "$2" = release ]; then
        family='frame-release'
        freeze "$1" frame || exit 1
        printf '[["medium",300,2,false,null]]\n' >"$work/frame/cases"
        frame_packet frame release || exit 1
        jq -c --arg entry "$prepared" '[$entry]+.cases[0].symbols' "$work/frame/packet" >"$work/traced"
    fi
    jq -cn --slurpfile rows "$work/symbols" --slurpfile seen "$work/traced" \
        '{symbols:$rows[0]}+(if $seen[0]==null then {} else {seen:$seen[0]} end)' >"$work/metadata"
    number=0
    while :; do
        control "$family" "$number"
        jq -c '[.case]' "$work/changed/header" >"$work/changed/cases"
        tool "$reader" index "$work/changed/image" >"$work/changed/index" || fail "could not read: $label"
        denied=
        if frame_packet changed "$2"; then
            frame_module "$work/changed/packet" 0 "$work/proof-$number" ''
            disproved "$folder" FrameCandidate 'accepted changed'
        else
            [ "$denied" = yes ] || fail "could not check: $label"
            echo "Rejected $label"
        fi
        if [ "$(jq -r .last "$work/changed/header")" = true ]; then return; fi
        number=$((number+1))
    done
}

# altered KIND: state the claim which a changed public library must not have.
altered() {
    if [ "$1" = preflight ]; then
        guard_claim changed "$core" "$public" plan
    else
        jq -cn --arg kind "$1" '[["control",23,1,8,$kind=="admitted"]]' >"$work/changed/cases" ||
            fail 'could not write the control'
        frame_packet changed public
    fi
}

# Collect the live observations which public_frame checks and reports.
public_replay() {
    stage=$2
    request=$1/request
    core=$stage/library.core.json
    archive=''
    if [ -n "$3" ]; then archive=$(CDPATH='' cd "$3" && pwd -P); fi
    count=$(jq '.controls|length' "$request")
    printf '[]\n' >"$work/rejected"
    number=0
    while [ "$number" -lt "$count" ]; do
        name=$(jq -r ".controls[$number][0]" "$request")
        kind=$(jq -r ".controls[$number][3]" "$request")
        freeze "$1/$name.dylib" changed || fail "could not read altered native operation $name"
        denied=
        if altered "$kind"; then fail "accepted altered native operation $name"; fi
        [ "$denied" = yes ] || fail "could not check altered native operation $name"
        jq -c --arg name "$name" '.+[$name]' "$work/rejected" >"$work/next"
        mv "$work/next" "$work/rejected"
        number=$((number+1))
    done
    freeze "$stage/libnorito_string.dylib" frame || exit 1
    guard_proof frame "$core" "$public" plan "$stage/preflight" || exit 1
    guard_receipt frame >"$work/preflight"
    jq -c .tasks "$request" >"$work/frame/cases"
    frame_packet frame public || exit 1
    # Compile the streaming RUP reader before the workers need it.
    if [ -z "${MAKOTO_STREAM_RUP:-}" ]; then
        c++ -std=c++17 -O3 -Wall -Wextra -Werror "$native/rup.cpp" -o "$work/rup"
    fi
    count=$(jq '.cases|length' "$work/frame/packet")
    jobs=$(jq .jobs "$request")
    number=0
    while [ "$number" -lt "$count" ]; do
        echo "$number"
        number=$((number+1))
    done | xargs -P "$jobs" -I '{}' sh "$native/encoder_frame.sh" --public-case "$work" '{}' "$stage/frame" "$archive" >&2
    sh "$native/crc64_edges.sh" --image "$stage/libnorito_string.dylib" --symbol _mk_crc64_update \
        --mutations --receipt "$work/crc64" --proof-dir "$stage/crc" >&2
    sh "$native/release/crc64_progress.sh" --image "$stage/libnorito_string.dylib" \
        --out "$stage/crc-progress" --timed >&2
    written "$work/crc64"
    written "$stage/crc-progress/progress.json"
    jq -cjS -n --slurpfile preflight "$work/preflight" --slurpfile packet "$work/frame/packet" \
        --slurpfile rejected "$work/rejected" --slurpfile crc64 "$work/crc64" \
        --slurpfile progress "$stage/crc-progress/progress.json" '{preflight:$preflight[0],
            counts:(reduce $packet[0].cases[] as $x ({};.[$x.name]={caller_instructions:$x.caller,
                crc_calls:$x.crc,darwin_bzero_calls:$x.zero})),
            rejected:$rejected[0],crc64:$crc64[0],crc64_progress:$progress[0]}' >"$work/observations"
    cp "$work/observations" "$1/observations"
}

image='' core='' out='' release=false mutations=false
case ${1:-} in
    -h|--help) usage ;;
    --public-case)
        [ "$#" = 5 ] || bad
        frame_proof "$work/frame/packet" "$3" "$4" "$5" ;;
    --observe-checked)
        [ "$#" = 7 ] || [ "$#" = 8 ] || bad
        build_tools all
        frame_run "$2" timed "$3" "${8:-}" >"$work/report"
        jq -cj . "$work/report" >"$work/record"
        guard_proof frame "$5" "$prepared" checked "$6" || exit 1
        guard_receipt frame | jq -cj . >"$work/info"
        cp "$work/record" "$4"
        cp "$work/info" "$7" ;;
    --release-obligation)
        [ "$#" = 5 ] || bad
        build_tools guards
        freeze "$2" frame || exit 1
        guard_claim frame "$3" "$prepared" release || exit 1
        tool "$lifter" goal "$guard/binders" "$guard/proposition" >"$work/goal" || fail 'could not write the goal'
        guard_receipt frame | jq -cjS '{symbol,entry,checked_words,max_steps_to_partition}' >"$work/info"
        cp "$work/goal" "$4"
        cp "$work/info" "$5" ;;
    --release-frame)
        [ "$#" = 5 ] || [ "$#" = 6 ] || bad
        build_tools frames
        frame_run "$2" release "$3" "${6:-}" >"$work/report"
        jq -cjS . "$work/report" >"$work/record"
        jq -cj --slurpfile cases "$work/frame/cases" '[.cases|to_entries[]|.key as $i|.value|
            [.name,$cases[0][$i][1]>0,$cases[0][$i][3],.caller,.crc,.zero]]' "$work/frame/packet" >"$work/trace"
        cp "$work/record" "$4"
        cp "$work/trace" "$5" ;;
    --public-preflight)
        [ "$#" = 4 ] || bad
        build_tools guards
        freeze "$2" frame || exit 1
        guard_proof frame "$3" "$public" plan "$4" || exit 1
        guard_receipt frame | jq -S . | spaced ;;
    --public-replay)
        [ "$#" = 3 ] || [ "$#" = 4 ] || bad
        build_tools all
        partitions=${MAKOTO_PUBLIC_FRAME:-$(literal_build release/public_frame)}
        public_replay "$2" "$3" "${4:-}" ;;
    --state)
        # Print the goals of every path, or of the given cases, unproved.
        [ "$#" = 3 ] || [ "$#" = 4 ] || bad
        case $2 in timed|release|public) ;; *) bad ;; esac
        build_tools frames
        freeze "$3" frame || exit 1
        encoder_cases >"$work/frame/cases"
        if [ "$2" = public ]; then
            partitions=${MAKOTO_PUBLIC_FRAME:-$(literal_build release/public_frame)}
            tool "$partitions" tasks >"$work/frame/cases" || fail 'no public cases'
        fi
        if [ -n "${4:-}" ]; then cp "$4" "$work/frame/cases"; fi
        frame_packet frame "$2" || exit 1
        cat "$work/frame/packet" ;;
    --guards)
        shift
        while [ "$#" -gt 0 ]; do
            case $1 in
                -h|--help) usage; finished=yes; exit 0 ;;
                --release) release=true; shift; continue ;;
                --mutations) mutations=true; shift; continue ;;
            esac
            [ "$#" -gt 1 ] || bad
            case $1 in
                --image) image=$2 ;;
                --core) core=$2 ;;
                --output) out=$2 ;;
                *) bad ;;
            esac
            shift 2
        done
        [ -n "$image" ] && [ -n "$core" ] || bad
        mode=checked family=guards
        if "$release"; then mode=release family=guards-release; fi
        if "$mutations"; then
            [ -z "$out" ] || bad
            build_tools all
            guard_mutations "$image" "$core" "$family" "$mode"
        else
            [ -n "$out" ] || bad
            build_tools guards
            freeze "$image" frame || exit 1
            guard_proof frame "$core" "$prepared" "$mode" "$out" || exit 1
            guard_receipt frame | spaced
        fi ;;
    *)
        while [ "$#" -gt 0 ]; do
            case $1 in
                --release) release=true ;;
                --mutations) mutations=true ;;
                -*|'') bad ;;
                *) if [ -z "$image" ]; then image=$1; elif [ -z "$out" ]; then out=$1; else bad; fi ;;
            esac
            shift
        done
        [ -n "$image" ] || bad
        if "$mutations"; then
            [ -z "$out" ] || bad
            build_tools frames
            kind=timed
            if "$release"; then kind=release; fi
            frame_mutations "$image" "$kind"
        else
            [ -n "$out" ] && ! "$release" || bad
            build_tools frames
            frame_run "$image" timed "$out" '' >"$work/report"
            spaced <"$work/report"
        fi ;;
esac
finished=yes
