#!/bin/sh
# Run the linked grouped code on the pinned Arm Sail C model. The model
# runs in its own process. Makoto programs choose the inputs, predict every
# result and read the replies directly from that process.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
usage() {
    echo 'usage: vector_sail.sh --snapshot FILE --runtime DIR --gmp DIR --evidence DIR'
    echo '       [--extended-steps] [--extended-batches] [--retail --unicorn-sdk DIR]'
    echo '       vector_sail.sh --controls --unicorn-sdk DIR'
}
invalid() { usage >&2; exit 2; }
fail() { echo "$1" >&2; exit 1; }
snapshot='' runtime='' gmp='' evidence='' sdk=${UNICORN_SDK:-} family=0 cases=batches retail=0 controls=0
while [ "$#" -gt 0 ]; do
    case $1 in
        --help|-h) usage; exit 0 ;;
        --extended-steps) family=1; shift; continue ;;
        --extended-batches) cases=all-batches; shift; continue ;;
        --retail) retail=1; shift; continue ;;
        --controls) controls=1; shift; continue ;;
        --*=*) flag=${1%%=*} value=${1#*=}; shift ;;
        --*) [ "$#" -ge 2 ] || invalid
            case $2 in -*) invalid ;; esac
            flag=$1 value=$2; shift 2 ;;
        *) invalid ;;
    esac
    [ -n "$value" ] || invalid
    case $value in /*) ;; *) value=$PWD/$value ;; esac
    case $flag in
        --snapshot) snapshot=$value ;;
        --runtime) runtime=$value ;;
        --gmp) gmp=$value ;;
        --evidence) evidence=$value ;;
        --unicorn-sdk) sdk=$value ;;
        *) invalid ;;
    esac
done
if [ "$controls" = 1 ]; then
    [ -z "$snapshot$runtime$gmp$evidence" ] && [ "$family$retail$cases" = 00batches ] || invalid
else
    [ -n "$snapshot" ] && [ -n "$runtime" ] && [ -n "$gmp" ] && [ -n "$evidence" ] || invalid
fi
if [ "$retail$controls" != 00 ]; then [ -n "$sdk" ] || invalid; fi
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
sail='' checker='' watch=''
cleanup() {
    if [ -n "$watch" ]; then { kill "$watch" && wait "$watch"; } 2>/dev/null || true; fi
    if [ -n "$sail" ]; then kill "$sail" 2>/dev/null || true; fi
    if [ -n "$checker" ]; then kill "$checker" 2>/dev/null || true; fi
    rm -rf "$dir"
}
finished=
trap 'status=$?; cleanup; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
ask_dir=$dir
. "$here/ask_checker.sh"
digest() {
    if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -c1-64
    else shasum -a 256 "$1" | cut -c1-64
    fi
}
mkdir "$dir/tools"
tool() {
    sh "$here/../toolchain.sh" --ordinary "${MAKOTO_DRIVER:?set MAKOTO_DRIVER to the self-hosted package driver}" "$here/$1" "$dir/tools/$1" >&2 || return 1
    echo "$dir/tools/$1"
}
# The self-hosted driver cannot read every package yet. Kamotsu builds the others.
compiled() {
    src=$here/$1
    if [ "$1" = image ]; then src=$here/../image; fi
    mkdir "$dir/$1"
    cp -R "$src/src" "$src/Kamotsu.toml" "$dir/$1/"
    "${KAMOTSU:-kamotsu}" --package "$dir/$1" build >&2 || return 1
    echo "$dir/$1/target/debug/$1"
}
PATH_CONTROLS=${PATH_CONTROLS:-$(tool path_controls)}
MACHO_IMAGE=${MACHO_IMAGE:-$(compiled image)}
VECTOR_TRIALS=${VECTOR_TRIALS:-$(tool vector_trials)}
TIMED_CLOSURE=${TIMED_CLOSURE:-$(compiled timed_closure)}
VECTOR_CHECKS=${VECTOR_CHECKS:-$(compiled vector_checks)}
RETAIL_LINK=${RETAIL_LINK:-$(compiled retail_link)}
source=${SAIL_SNAPSHOT:-$(tool sail_snapshot)}
steps=${INSTRUCTION_TRIALS:-$(compiled instruction_trials)}
effects=${SAIL_TRIALS:-$(tool sail_trials)}
export PATH_CONTROLS MACHO_IMAGE VECTOR_TRIALS TIMED_CLOSURE VECTOR_CHECKS RETAIL_LINK
export SAIL_SNAPSHOT="$source" SAIL_TRIALS="$effects"
host=${SAIL_HOST:-$(tool sail_host)}
results=${SAIL_RESULTS:-$(compiled sail_results)}

# Print one reason, or give its place in the list of observations.
refused() {
    if "$@" >"$dir/said" 2>"$dir/reason"; then printf null; else jq -Rc . "$dir/reason" | tr -d '\n'; fi
}
patch() { printf "$3" | dd of="$1" bs=1 seek="$2" conv=notrunc 2>/dev/null; }
# The offset of a register in a bank of PC, X0 to X30, SP, NZCV and Q0 to Q31.
place() {
    case $1 in
        pc) echo 0 ;; sp) echo 256 ;; nzcv) echo 264 ;;
        x*) echo $((8+8*${1#x})) ;; q*) echo $((272+16*${1#q})) ;;
    esac
}
# Exercise the packets, the emulator stops and the comparisons themselves.
control() {
    row=$dir/row
    case $(jq -r '.[0]' "$row") in
        packet) ask_checker "$host" observe "$row" ;;
        reply|register) refused "$host" observe "$row" ;;
        snapshot)
            printf wrong >"$dir/wrong"
            mkdir "$dir/unpacked"
            code=0
            "$source" snapshot "$dir/wrong" "$dir/unpacked" 2>"$dir/reason" || code=$?
            [ "$code" != 0 ] || fail 'accepted wrong snapshot'
            [ "$code" = 1 ] && [ "$(cat "$dir/reason")" = 'different decoder snapshot' ] || { cat "$dir/reason" >&2; fail 'the snapshot reader failed'; }
            if [ -e "$dir/unpacked/armv9.c" ] || [ -e "$dir/unpacked/armv9.c.gz" ]; then there=true; else there=false; fi
            printf '["wrong Arm emulator snapshot",%s]' "$there" ;;
        upper)
            at=$(place "$(jq -r '.[2]' "$row")") bit=$(jq '.[3]' "$row")
            set -- word BSL 4294967296 "$(jq -r '.[1]' "$row")"
            ask_checker "$effects" program 2 "$@" >"$dir/program"
            ask_checker "$steps" plan "$dir/program" >"$dir/states"
            ask_checker "$effects" effects 2 "$dir/states" "$@" >"$dir/effects"
            ask_checker "$steps" probe "$dir/program" "$dir/effects" >"$dir/bank"
            low=false
            if [ "$(od -An -v -tx1 -j"$((at+8))" -N8 "$dir/bank" | tr -d ' \n')" = 0000000000000000 ]; then low=true; fi
            at=$((at+bit/8))
            old=$(dd if="$dir/bank" bs=1 skip="$at" count=1 2>/dev/null | od -An -tu1)
            patch "$dir/bank" "$at" "\\$(printf %03o $((old | 1<<bit%8)))"
            { printf 'LIAS\0\0\0\0\001\0\0\0\0\0\0\0'; cat "$dir/bank"; } >"$dir/reply"
            code=0
            "$steps" steps "$dir/program" "$dir/effects" <"$dir/reply" >"$dir/said" 2>"$dir/reason" || code=$?
            [ "$code" = 1 ] || fail 'accepted changed vector register'
            printf '[%s,%s]' "$low" "$(jq -Rc . "$dir/reason")" ;;
        cases) ask_checker "$VECTOR_TRIALS" labels >"$dir/labels"; jq -cSj . "$dir/labels" ;;
        stops)
            "${CC:-cc}" -std=c11 -D_POSIX_C_SOURCE=200809L -Wall -Wextra -Werror -O2 -I "$sdk/include" \
                "$here/retail_link/unicorn.c" "$sdk/lib/libunicorn.a" -lm -lpthread -o "$dir/unicorn"
            ask_checker "$host" frames "$row" >"$dir/frames"
            "$dir/unicorn" --trials <"$dir/frames" >"$dir/banks" 5>/dev/null
            ask_checker "$host" reached "$row" "$dir/banks" >"$dir/stop"
            printf '['
            ask_checker "$host" values "$row" "$dir/banks"
            printf ,
            refused "$RETAIL_LINK" stop "$dir/stop"
            printf ']' ;;
        boundary)
            key=$(jq -r '.[1]' "$row")
            head -c 784 /dev/zero >"$dir/a"
            cp "$dir/a" "$dir/b"
            printf abc >"$dir/c"
            cp "$dir/c" "$dir/d"
            case $key in null) ;; memory) printf abd >"$dir/d" ;; *) patch "$dir/b" "$(place "$key")" '\001' ;; esac
            refused "$RETAIL_LINK" boundary "$dir/a" "$dir/b" "$dir/c" "$dir/d" ;;
        *) fail 'unknown Sail observation' ;;
    esac
}
if [ "$controls" = 1 ]; then
    ask_checker "$results" requests >"$dir/requests"
    count=$(jq length "$dir/requests")
    printf '[' >"$dir/rows"
    i=0
    while [ "$i" -lt "$count" ]; do
        [ "$i" = 0 ] || printf , >>"$dir/rows"
        jq -c ".[$i]" "$dir/requests" >"$dir/row"
        control >"$dir/answer"
        cat "$dir/answer" >>"$dir/rows"
        i=$((i+1))
    done
    printf ']' >>"$dir/rows"
    ask_checker "$results" check "$dir/rows"
    echo
    finished=yes
    exit 0
fi

[ "$(printf '\1\0' | od -An -tu2 | tr -d ' ')" = 1 ] || fail 'little endian machine required'
sh "$here/sail_model.sh" "$snapshot" "$runtime" "$gmp" "$dir/model"
machine=$dir/model/sail-steps

# replay REPORT CHECKER ARGS... ; one emulator process answers one checker.
replay() {
    report=$1
    shift
    rm -f "$dir/in" "$dir/out" "$dir/frames"
    mkfifo "$dir/in" "$dir/out" "$dir/frames"
    "$machine" >"$dir/out" <"$dir/in" &
    sail=$!
    stdbuf -o0 "$@" <"$dir/out" >"$dir/frames" 2>"$dir/heard" &
    checker=$!
    exec 4<"$dir/out"
    code=0
    stdbuf -o0 "$host" relay "$report" <"$dir/frames" >"$dir/in" 2>"$dir/lost" || code=$?
    # The checker says why it refused a reply. Otherwise it is silent.
    if ! wait "$checker"; then checker=''; cat "$dir/heard" >&2; exit 1; fi
    [ ! -s "$dir/heard" ] || fail 'failed Sail replay'
    checker=''
    if [ "$code" != 0 ]; then cat "$dir/lost" >&2; exit 1; fi
    # All replies are read. The emulator must end without another byte, and
    # within 90 seconds.
    (left=${SAIL_SHUTDOWN_SECONDS:-90}
        while [ "$left" -gt 0 ]; do sleep 1; left=$((left-1)); done
        kill -9 "$sail") >/dev/null 2>&1 4<&- &
    watch=$!
    rest=$(head -c 1 <&4 | wc -c)
    exec 4<&-
    [ "$rest" -eq 0 ] || fail 'Sail shutdown'
    wait "$sail" || fail 'Sail shutdown'
    sail=''
    { kill "$watch" && wait "$watch"; } 2>/dev/null || true
    watch=''
}
# individual REPORT TABLE... ; every word alone, from inputs of its own.
individual() {
    report=$1
    shift
    ask_checker "$effects" program "$family" "$@" >"$dir/program"
    ask_checker "$steps" plan "$dir/program" >"$dir/states"
    ask_checker "$effects" effects "$family" "$dir/states" "$@" >"$dir/effects"
    replay "$report" "$steps" steps "$dir/program" "$dir/effects"
}
# assertion REPORT IMAGE COUNT ; the refused call in a new emulator. It must
# end within 90 seconds after the first byte of its reply.
assertion() {
    ask_checker "$host" request "$2" "$3" >"$dir/request"
    : >"$dir/reply"
    "$machine" <"$dir/request" >"$dir/reply" &
    sail=$!
    (left=${SAIL_SHUTDOWN_SECONDS:-90}
        while [ "$left" -gt 0 ]; do sleep 1; [ ! -s "$dir/reply" ] || left=$((left-1)); done
        kill -9 "$sail") >/dev/null 2>&1 &
    watch=$!
    code=0
    wait "$sail" || code=$?
    sail=''
    { kill "$watch" && wait "$watch"; } 2>/dev/null || true
    watch=''
    ask_checker "$host" check "$2" "$3" "$dir/reply" >"$1"
    [ "$code" = 0 ] || fail 'Sail shutdown'
}
# link KIND ; run the code that both timed builds hold.
link() {
    kind=$1 now=$dir/$1.link
    images=$(sh "$here/grouped_links.sh" "$evidence" "$kind" "$now")
    individual "$now.steps" grouped "$now/0/code"
    if [ "$kind" = chain ]; then
        ask_checker "$VECTOR_CHECKS" canonical "$now/0/image" >/dev/null
        individual "$now.caller" caller "$now/0/plan" "$now/0/image"
        [ "$(jq .words "$now.caller")" = 479 ] || fail 'missing linked caller'
    fi
    # A new emulator starts each full execution with fresh data.
    replay "$now.batches" "$VECTOR_TRIALS" "$cases" "$now/0/code"
    printf '{"images":%s,"individual":' "$images"
    cat "$now.steps"
    if [ "$kind" = chain ]; then printf ',"caller":'; cat "$now.caller"; fi
    printf ',"batches":'
    cat "$now.batches"
    if [ "$kind" = chain ]; then
        assertion "$now.resolver" "$now/0/image" 0
        assertion "$now.diagnostic" "$now/0/image" 18446744073709551615
        printf ',"resolver":'
        cat "$now.resolver"
        printf ',"diagnostic":'
        cat "$now.diagnostic"
    fi
    printf '}'
}
link chain >"$dir/chain.report"
link slices >"$dir/slices.report"
{ printf '{"chain":'; cat "$dir/chain.report"; printf ',"slices":'; cat "$dir/slices.report"; printf '}'; } >"$dir/links"
ask_checker "$results" summary "$dir/links" >"$dir/summary"
{ printf '{"counts":'; cat "$dir/summary"; printf ',"links":'; cat "$dir/links"; } >"$dir/joined"
if [ "$retail" = 1 ]; then
    sh "$here/retail_link/run.sh" "$machine" "$sdk" "$dir/chain.link/0/image" >"$dir/retail"
    jq -e --arg image "$(digest "$dir/chain.link/0/image")" '.image_sha256 == $image and .batch_calls == 16 and
        (.boundaries | length) == 17 and .column_bytes == 50000000' "$dir/retail" >/dev/null ||
        fail 'incomplete retail boundary checks'
    { printf ',"mixed_retail":'; cat "$dir/retail"; } >>"$dir/joined"
fi
printf '}' >>"$dir/joined"
ask_checker "$host" report "$dir/joined"
finished=yes
