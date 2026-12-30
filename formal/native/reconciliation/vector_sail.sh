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
sail='' checker=''
cleanup() {
    if [ -n "$sail" ]; then kill "$sail" 2>/dev/null || true; fi
    if [ -n "$checker" ]; then kill "$checker" 2>/dev/null || true; fi
    rm -rf "$dir"
}
finished=
trap 'status=$?; cleanup; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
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
export PATH_CONTROLS MACHO_IMAGE VECTOR_TRIALS TIMED_CLOSURE VECTOR_CHECKS RETAIL_LINK
source=${SAIL_SNAPSHOT:-$(tool sail_snapshot)}
steps=${INSTRUCTION_TRIALS:-$(compiled instruction_trials)}
effects=${SAIL_TRIALS:-$(tool sail_trials)}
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
        packet) "$host" observe "$row" ;;
        reply|register) refused "$host" observe "$row" ;;
        snapshot)
            printf wrong >"$dir/wrong"
            mkdir "$dir/unpacked"
            if "$source" snapshot "$dir/wrong" "$dir/unpacked" 2>/dev/null; then fail 'accepted wrong snapshot'; fi
            if [ -e "$dir/unpacked/armv9.c" ] || [ -e "$dir/unpacked/armv9.c.gz" ]; then there=true; else there=false; fi
            printf '["wrong Arm emulator snapshot",%s]' "$there" ;;
        upper)
            at=$(place "$(jq -r '.[2]' "$row")") bit=$(jq '.[3]' "$row")
            set -- word BSL 4294967296 "$(jq -r '.[1]' "$row")"
            "$effects" program 2 "$@" >"$dir/program"
            "$steps" plan "$dir/program" >"$dir/states"
            "$effects" effects 2 "$dir/states" "$@" >"$dir/effects"
            "$steps" probe "$dir/program" "$dir/effects" >"$dir/bank"
            low=false
            if [ -z "$(dd if="$dir/bank" bs=1 skip=$((at+8)) count=8 2>/dev/null | tr -d '\000')" ]; then low=true; fi
            at=$((at+bit/8))
            old=$(dd if="$dir/bank" bs=1 skip="$at" count=1 2>/dev/null | od -An -tu1)
            patch "$dir/bank" "$at" "\\$(printf %03o $((old | 1<<bit%8)))"
            { printf 'LIAS\0\0\0\0\001\0\0\0\0\0\0\0'; cat "$dir/bank"; } >"$dir/reply"
            if "$steps" steps "$dir/program" "$dir/effects" <"$dir/reply" >"$dir/said" 2>"$dir/reason"; then
                fail 'accepted changed vector register'
            fi
            printf '[%s,%s]' "$low" "$(jq -Rc . "$dir/reason")" ;;
        cases) "$VECTOR_TRIALS" labels | jq -cSj . ;;
        stops)
            "${CC:-cc}" -std=c11 -D_POSIX_C_SOURCE=200809L -Wall -Wextra -Werror -O2 -I "$sdk/include" \
                "$here/retail_link/unicorn.c" "$sdk/lib/libunicorn.a" -lm -lpthread -o "$dir/unicorn"
            "$host" frames "$row" >"$dir/frames"
            "$dir/unicorn" --trials <"$dir/frames" >"$dir/banks" 5>/dev/null
            "$host" reached "$row" "$dir/banks" >"$dir/stop"
            printf '['
            "$host" values "$row" "$dir/banks"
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
    "$results" requests >"$dir/requests"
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
    "$results" check "$dir/rows"
    echo
    finished=yes
    exit 0
fi

# The pinned model, its runtime and the adapter are compiled in a new folder.
work=$dir/model
mkdir "$work"
"$source" snapshot "$snapshot" "$dir" || fail 'wrong Arm emulator snapshot'
gzip -dc "$dir/armv9.c.gz" >"$dir/generated"
"$source" model "$dir/generated" "$work" || fail 'wrong Arm model'
rm "$dir/generated" "$dir/armv9.c.gz"
"$source" runtime "$runtime" "$work"
cp "$here/vector_sail.c" "$work/"
gmp=$(CDPATH='' cd -- "$gmp" && pwd)
(
    cd "$work"
    clang -I "$gmp/include" -DHAVE_SETCONFIG -O0 -w -Dmain=armv9main -c armv9.c
    clang -I "$gmp/include" -DHAVE_SETCONFIG -O2 -o sail-steps vector_sail.c armv9.o \
        elf.c rts.c sail.c sail_failure.c -L "$gmp/lib" -lgmp -lz
)
machine=$work/sail-steps

# replay REPORT CHECKER ARGS... ; one emulator process answers one checker.
replay() {
    report=$1
    shift
    rm -f "$dir/in" "$dir/out" "$dir/frames"
    mkfifo "$dir/in" "$dir/out" "$dir/frames"
    "$machine" >"$dir/out" <"$dir/in" &
    sail=$!
    stdbuf -o0 "$@" <"$dir/out" >"$dir/frames" &
    checker=$!
    exec 4<"$dir/out"
    code=0
    stdbuf -o0 "$host" relay "$report" <"$dir/frames" >"$dir/in" 2>"$dir/lost" || code=$?
    # The checker has already said why it refused a reply.
    if ! wait "$checker"; then checker=''; exit 1; fi
    checker=''
    if [ "$code" != 0 ]; then cat "$dir/lost" >&2; exit 1; fi
    # All replies are read. The emulator must end without another byte.
    rest=$(head -c 1 <&4 | wc -c)
    exec 4<&-
    [ "$rest" -eq 0 ] || fail 'Sail shutdown'
    wait "$sail" || fail 'Sail shutdown'
    sail=''
}
# individual REPORT TABLE... ; every word alone, from inputs of its own.
individual() {
    report=$1
    shift
    "$effects" program "$family" "$@" >"$dir/program"
    "$steps" plan "$dir/program" >"$dir/states"
    "$effects" effects "$family" "$dir/states" "$@" >"$dir/effects"
    replay "$report" "$steps" steps "$dir/program" "$dir/effects"
}
# assertion REPORT IMAGE COUNT ; the refused call in a new emulator.
assertion() {
    "$host" request "$2" "$3" >"$dir/request"
    code=0
    "$machine" <"$dir/request" >"$dir/reply" || code=$?
    "$host" check "$2" "$3" "$dir/reply" >"$1"
    [ "$code" = 0 ] || fail 'Sail shutdown'
}
# link KIND DIGEST REBUILT ; both timed builds must hold the same code.
link() {
    kind=$1
    i=0
    for suffix in '' -rebuild; do
        sh "$here/grouped_image.sh" "$evidence/niuepay-vector$suffix/$kind/measure" "$kind" "$dir/$kind$i"
        shift
        [ "$(digest "$dir/$kind$i/image")" = "$1" ] || fail 'wrong Sail trial link'
        i=$((i+1))
    done
    now=$dir/$kind
    cmp -s "${now}0/code" "${now}1/code" || fail 'different batch or fallback on rebuild'
    if [ "$kind" = chain ]; then
        for i in 0 1; do
            "$VECTOR_CHECKS" caller-plan "$now$i/image" >"$now$i/plan"
            "$effects" program 0 caller "$now$i/plan" "$now$i/image" >"$now$i/caller"
        done
        cmp -s "${now}0/caller" "${now}1/caller" || fail 'different caller on rebuild'
    fi
    individual "$now.steps" grouped "${now}0/code"
    if [ "$kind" = chain ]; then
        "$VECTOR_CHECKS" canonical "${now}0/image" >/dev/null
        individual "$now.caller" caller "${now}0/plan" "${now}0/image"
        [ "$(jq .words "$now.caller")" = 479 ] || fail 'missing linked caller'
    fi
    # A new emulator starts each full execution with fresh data.
    replay "$now.batches" "$VECTOR_TRIALS" "$cases" "${now}0/code"
    printf '{"images":["%s","%s"],"individual":' "$(digest "${now}0/image")" "$(digest "${now}1/image")"
    cat "$now.steps"
    if [ "$kind" = chain ]; then printf ',"caller":'; cat "$now.caller"; fi
    printf ',"batches":'
    cat "$now.batches"
    if [ "$kind" = chain ]; then
        assertion "$now.resolver" "${now}0/image" 0
        assertion "$now.diagnostic" "${now}0/image" 18446744073709551615
        printf ',"resolver":'
        cat "$now.resolver"
        printf ',"diagnostic":'
        cat "$now.diagnostic"
    fi
    printf '}'
}
link chain a53af1f7dcca9294ccf170d4cde4f04846d297b90104b02cc95ebbcde16d3a4f \
    217c1092f895f54c8d8ff79fd05fb857100483fa3fef1d2b1d623051bcd3a0e7 >"$dir/chain.report"
link slices 9b808576fdf646407b44747875b3a770f9e833104028affa96c188eeabb7e909 \
    20d2a17753f4820c326f1b18a1c51026e9a7964ad5d0af2e489030e31fba0864 >"$dir/slices.report"
{ printf '{"chain":'; cat "$dir/chain.report"; printf ',"slices":'; cat "$dir/slices.report"; printf '}'; } >"$dir/links"
"$results" summary "$dir/links" >"$dir/summary"
{ printf '{"counts":'; cat "$dir/summary"; printf ',"links":'; cat "$dir/links"; } >"$dir/joined"
if [ "$retail" = 1 ]; then
    sh "$here/retail_link/run.sh" "$machine" "$sdk" "$dir/chain0/image" >"$dir/retail"
    jq -e --arg image "$(digest "$dir/chain0/image")" '.image_sha256 == $image and .batch_calls == 16 and
        (.boundaries | length) == 17 and .column_bytes == 50000000' "$dir/retail" >/dev/null ||
        fail 'incomplete retail boundary checks'
    { printf ',"mixed_retail":'; cat "$dir/retail"; } >>"$dir/joined"
fi
printf '}' >>"$dir/joined"
"$host" report "$dir/joined"
finished=yes
