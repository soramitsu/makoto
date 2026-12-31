# Sourced by vector_segmented.sh --controls. Every refusal is observed in
# the program that a qualification runs, never in a copy of its rule.
: >"$work/errors"
# refused FUNCTION... ; keep the reason, or an empty string after a success.
# Status 3 is the refusal of a check. A failed copy, a missing program and a
# signal have another status and end the controls.
refused() {
    refusal=0
    "$@" >"$work/said" 2>"$work/reason" || refusal=$?
    case $refusal in
        0) : >"$work/reason" ;;
        3) [ -s "$work/reason" ] || refuse 'a refusal has no reason' ;;
        *) cat "$work/reason" >&2; refuse 'a control did not run' ;;
    esac
    jq -Rsc 'sub("\\s+$"; "")' "$work/reason" >>"$work/errors"
}
# limited SECONDS PROGRAM... ; a program that does not end is killed. That
# gives a status above 128, which no control accepts.
limited() {
    seconds=$1
    shift
    "$@" <&0 &
    child=$!
    (while [ "$seconds" -gt 0 ]; do sleep 1; seconds=$((seconds-1)); done; kill -9 "$child") >/dev/null 2>&1 &
    watch=$!
    ended=0
    wait "$child" || ended=$?
    { kill "$watch" && wait "$watch"; } 2>/dev/null || true
    return "$ended"
}
# flip FILE POSITION ; change the lowest bit of a byte, or bits of MASK.
flip() {
    old=$(od -An -tu1 -j"$2" -N1 "$1" | tr -d ' ')
    # shellcheck disable=SC2059
    printf "$(printf '\\%03o' "$((old ^ ${3:-1}))")" | dd of="$1" bs=1 seek="$2" conv=notrunc 2>/dev/null
}
# numbers POSITION COUNT FILE ; little-endian words as a JSON list.
numbers() { od -An -v -tu8 -j"$1" -N"$(($2*8))" "$3" | tr -s ' ' '\n' | jq -sc .; }
marks() { od -An -v -tx1 -j"$1" -N8 "$2" | tr -d ' \n'; }

if [ "$continuous" = 1 ]; then
    # answer KIND ; check the collected rows and add them to the output.
    answer() {
        jq -scj . "$work/rows" >"$work/answers"
        ask_checker "$SAIL_PACKETS" check "$1" "$work/answers" >"$work/checked.$1"
        printf '%s"%s":' "$separator" "$1" >>"$work/results"
        cat "$work/checked.$1" >>"$work/results"
        separator=,
    }
    printf '{' >"$work/results"
    separator=''
    ask_checker "$SAIL_PACKETS" requests basic >"$work/cases"
    : >"$work/errors"
    count=$(jq length "$work/cases")
    i=0
    while [ "$i" -lt "$count" ]; do
        jq -r --argjson i "$i" '.[$i] | map(. != null) | "\(.[0]) \(.[1]) false \(.[2]) false"' \
            "$work/cases" >"$work/case"
        read -r a b c d e <"$work/case"
        refused execution "$a" "$b" "$c" "$d" "$e"
        i=$((i+1))
    done
    # Three objects and eight columns of one byte, with an empty opening.
    mkdir "$work/empty"
    : >"$work/empty/opening.bin"
    : >"$work/none"
    { printf '\003\0\0\0\0\0\0\0\010\0\0\0\0\0\0\0'
        for i in 1 2 3 4 5 6 7 8 9 10 11 12 13 14; do printf '\001\0\0\0\0\0\0\0'; done; } >"$work/layout"
    printf xxxxxxxxxxx >"$work/memory"
    refused segment_ask "$SAIL_PACKETS" replay "$work/layout" "$work/memory" "$work/none" "$work/empty" 0
    mv "$work/errors" "$work/rows"
    answer basic

    if [ -n "${MAKOTO_TEST_SAIL_ADAPTER:-}" ]; then
        adapter=$(absolute "$MAKOTO_TEST_SAIL_ADAPTER")
        [ -x "$adapter" ] || refuse 'missing Sail adapter'
        ask_checker "$SAIL_PACKETS" requests transport >"$work/cases"
        : >"$work/rows"
        count=$(jq length "$work/cases")
        i=0
        while [ "$i" -lt "$count" ]; do
            # The packets have at most 1,032 bytes, written as pairs of digits.
            printf '%b' "$(jq -j --argjson i "$i" 'def digit: if . > 96 then . - 87 else . - 48 end;
                .[$i] | [scan("..")] | .[] | explode | map(digit) | .[0]*16+.[1] |
                "\\0\(. / 64 | floor)\(. / 8 | floor % 8)\(. % 8)"' "$work/cases")" >"$work/packet"
            mkdir "$work/run$i"
            code=0
            (cd "$work/run$i" && limited "${SAIL_ADAPTER_SECONDS:-120}" "$adapter") <"$work/packet" >"$work/out" 2>"$work/reason" || code=$?
            [ "$code" -lt 126 ] || { cat "$work/reason" >&2; refuse 'the Sail adapter did not run'; }
            left=false
            [ -z "$(ls -A "$work/run$i")" ] || left=true
            wrote=false
            [ ! -s "$work/out" ] || wrote=true
            jq -Rsc --argjson code "$code" --argjson wrote "$wrote" --argjson left "$left" \
                '[$code,$wrote,$left,.]' "$work/reason" >>"$work/rows"
            i=$((i+1))
        done
        answer transport
    fi

    if [ -n "$archive" ]; then
        segment_propose "$evidence" "$work/trial"
        archive=$(absolute "$archive")
        ask_checker "$SAIL_PACKETS" requests archive >"$work/cases"
        count=$(jq length "$work/cases")
        segment_continuous "$work/trial" "$archive" 0 "$work/result"
        jq -c '[.checkpoints,.pc_sha256,.controls.samples]' "$work/result" >"$work/errors"
        i=1
        while [ "$i" -le "$count" ]; do
            refused segment_continuous "$work/trial" "$archive" "$i" "$work/result"
            i=$((i+1))
        done
        mv "$work/errors" "$work/rows"
        answer archive
    fi
    printf '}' >>"$work/results"
    ask_checker "$files" shown "$work/results"
    return 0
fi

# The file reader keeps the three roles apart and follows no link.
mkdir "$work/archive" "$work/archive/archive"
for name in out pc.bin memory.bin; do printf '%s' "$name" >"$work/archive/archive/$name"; done
segment_read archive "$work/archive" "$work/roles"
for name in out pc.bin memory.bin; do jq -Rsc . "$work/roles/$name"; done >"$work/names"
roles=$(jq -sc . "$work/names")
rm "$work/archive/archive/pc.bin"
ln -s "$work/archive/archive/out" "$work/archive/archive/pc.bin"
refused segment_read archive "$work/archive" "$work/linked"
printf 'void write_mem(uint64_t address, uint64_t byte)\n{' >"$work/runtime"
refused segment_ask "$STEP_CONTROLS" segmented "$work/runtime"
refused execution true false false true
refused execution false false false false

# A state has the registers of the model in their exact ranges.
ask_checker "$SEGMENT_TRIAL" opening >"$work/first"
i=0
while [ "$i" -lt 34 ]; do cat "$work/first"; i=$((i+1)); done >"$work/states"
ask_checker "$SEGMENT_TRIAL" states "$work/states" >"$work/encoded"
jq -c '.[0]' "$work/encoded" >"$work/state"
ask_checker "$SEGMENT_FRAMES" snapshot "$work/state" >"$work/snapshot"
for change in '.registers.x31=0' '.registers.q31="wide"' '.registers.x18=false' '.registers.sp="large"' \
    '.registers.nzcv=1' '.registers.pc=-1' '.result|=.[2:]' '.stack+="00"'; do
    # jq would round the two wide integers.
    jq -c "$change" "$work/state" | sed 's/"wide"/340282366920938463463374607431768211456/
        s/"large"/18446744073709551616/' >"$work/changed"
    ! cmp -s "$work/state" "$work/changed" || refuse 'missing state change'
    refused segment_ask "$SEGMENT_FRAMES" snapshot "$work/changed"
done
echo '{"segments":[]}' >"$work/plan"
jq -c '.[:1]' "$work/encoded" >"$work/changed"
refused segment_ask "$SEGMENT_FRAMES" render "$work/plan" "$work/changed"

# The return publishes a permutation of the last ledger and nothing earlier.
i=0
while [ "$i" -lt 12 ]; do printf '%b' "\\0$(printf %03o "$i")\0\0\0\0\0\0\0"; i=$((i+1)); done >"$work/ledger"
i=0
while [ "$i" -lt 17 ]; do cat "$work/ledger"; i=$((i+1)); done >"$work/ledgers"
ask_checker "$SEGMENT_TRIAL" publication "$work/ledger" >"$work/published"
{ head -c 16 /dev/zero; printf '\0\0\0\100\003\0\0\0'; tail -c +9 "$work/first" | head -c 4872
    cat "$work/published"; } >"$work/last"
{ head -c 4896 "$work/last"; cat "$work/ledger"; } >"$work/unordered"
ask_checker "$SEGMENT_TRIAL" post 32 "$work/states" "$work/last" "$work/ledgers" >"$work/said"
refused segment_ask "$SEGMENT_TRIAL" post 31 "$work/states" "$work/last" "$work/ledgers"
refused segment_ask "$SEGMENT_TRIAL" post 32 "$work/states" "$work/unordered" "$work/ledgers"

# The emulator host counts small accesses and stops outside its objects.
"${CC:-cc}" -std=c11 -D_POSIX_C_SOURCE=200809L -Wall -Wextra -Werror -O2 -I "$sdk/include" \
    "$here/segment_trial/observe.c" "$sdk/lib/libunicorn.a" -lm -lpthread -o "$work/host"
ask_checker "$SEGMENT_TRIAL" probe 0 >"$work/probe"
"$work/host" <"$work/probe" >"$work/banks" 3>"$work/accesses" 4>"$work/after"
stopped=0
for i in 1 2 3 4 5; do
    ask_checker "$SEGMENT_TRIAL" probe "$i" >"$work/probe"
    code=0
    "$work/host" <"$work/probe" >"$work/banks" 2>"$work/reason" 3>"$work/fault" 4>"$work/after" || code=$?
    # The host refuses with status 3. Only the state at the start may appear.
    if [ "$code" = 3 ] && [ -s "$work/reason" ] && [ "$(wc -c <"$work/banks")" -eq 784 ]; then
        stopped=$((stopped+1))
    fi
    jq -Rsc 'sub("\\s+$"; "")' "$work/reason" >>"$work/errors"
done
# The first segment has five objects and 312 bytes of marks. The eight
# columns are the last 64 bytes of the second one.
columns=''
i=8
while [ "$i" -gt 0 ]; do
    columns="$columns${columns:+,}\"$(marks "$(($(wc -c <"$work/accesses")-8*i))" "$work/accesses")\""
    i=$((i-1))
done
{ printf '[%s,' "$roles"; jq -Rsc . "$work/snapshot"; printf ,; numbers 0 12 "$work/published"; printf ,
    numbers 16 2 "$work/accesses"; printf ',"%s",[%s],%s]' "$(marks 136 "$work/accesses")" "$columns" "$stopped"
} >"$work/observations"
jq -sc . "$work/errors" >"$work/list"
ask_checker "$MEMORY_FOOTPRINT" observations "$work/observations" "$work/list" >"$work/count"
{ printf '{"rejected":'; cat "$work/count"; } >"$work/results"

if [ -n "$archive" ]; then
    segment_propose "$evidence" "$work/trial"
    : >"$work/errors"
    trial=$work/trial/trial
    segment_read 31 "$archive" "$work/packet"
    segment_validate 31 "$work/trial" "$work/packet" "$work/record"
    ask_checker "$MEMORY_FOOTPRINT" plan >"$work/cases"
    jq -r '.[0] | to_entries[] | .key as $f | .value[] | "\($f) \(.[0]) \(.[1])"' "$work/cases" >"$work/edits"
    while read -r file at mask; do
        rm -rf "$work/edited"
        cp -R "$work/packet" "$work/edited"
        case $file in 0) name=out ;; 1) name=pc.bin ;; *) name=memory.bin ;; esac
        if [ "$at" -lt 0 ]; then at=$(($(wc -c <"$work/edited/$name")+at)); fi
        flip "$work/edited/$name" "$at" "$mask"
        refused segment_validate 31 "$work/trial" "$work/edited" "$work/record"
    done <"$work/edits"

    ledgers "$here/RetailPrefixes.lean" "$work/trial/plan"
    for at in $(jq -r '.[1][]' "$work/cases"); do
        segment_slice "$trial/prefixes" 672 96 >"$work/seventh"
        flip "$work/seventh" "$at"
        jq -c --arg row "$(od -An -v -tx1 "$work/seventh" | tr -d ' \n')" '.prefixes[7]=$row' \
            "$work/trial/plan" >"$work/plan"
        refused ledgers "$here/RetailPrefixes.lean" "$work/plan"
    done
    checkpoints "$work/trial/plan" "$trial/states" "$work/projection"
    jq -c '.segments[0].steps-=1 | .segments[1].steps+=1' "$work/trial/plan" >"$work/plan"
    refused checkpoints "$work/plan" "$trial/states" "$work/projection"
    for name in $(jq -r '.[2][]' "$work/cases"); do
        case $name in
            x*) at=$((8+8*${name#x})) ;;
            q*) at=$((272+16*${name#q})) ;;
            *) refuse 'unknown register' ;;
        esac
        cp "$trial/states" "$work/states"
        flip "$work/states" "$((4976+at))"
        refused checkpoints "$work/trial/plan" "$work/states" "$work/projection"
    done
    jq -sc . "$work/errors" >"$work/list"
    ask_checker "$MEMORY_FOOTPRINT" recorded "$work/list" >"$work/count"
    { printf ',"archive_rejected":'; cat "$work/count"; } >>"$work/results"
fi
printf '}' >>"$work/results"
ask_checker "$files" shown "$work/results"
