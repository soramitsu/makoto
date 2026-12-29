#!/usr/bin/env bash
# Keep the original binary unchanged. Only the generated C translation
# unit in the second build sees the four observation wrappers.
set -euo pipefail
data=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
here=$(CDPATH='' cd "$data/.." && pwd -P)
formal=$(CDPATH='' cd "$here/../.." && pwd -P)
root=$(CDPATH='' cd "$formal/../.." && pwd -P)
mode=${1:-}
case $mode in host|calls) shift ;; *) exit 2 ;; esac
usage() {
    printf 'usage: echo_%s.sh' "$mode"
    if [[ $mode == calls ]]; then
        printf ' --package PATH --verifier FILE --ofuda FILE --policy FILE --reviews DIR --generated-c FILE'
    fi
    printf ' [--lean-path DIR] [--lean-bin DIR]\n'
}
invalid() { usage >&2; exit 2; }
package=
verifier=
archive=
policy=
reviews=
generated=
modules=
bin=
while (( $# )); do
    case $1 in
        --help|-h) usage; exit 0 ;;
        --*=*) key=${1%%=*}; value=${1#*=} ;;
        --*) (( $# >= 2 )) || invalid; key=$1; shift; value=$1 ;;
        *) invalid ;;
    esac
    [[ -n $value && $value != --* ]] || invalid
    case $value in /*) ;; *) value=$PWD/$value ;; esac
    if [[ $mode == host && $key != --lean-path && $key != --lean-bin ]]; then invalid; fi
    case $key in
        --lean-bin) bin=$value ;;
        --lean-path) modules=$value ;;
        --package) package=$value ;;
        --verifier) verifier=$value ;;
        --ofuda) archive=$value ;;
        --policy) policy=$value ;;
        --reviews) reviews=$value ;;
        --generated-c) generated=$value ;;
        *) invalid ;;
    esac
    shift
done
if [[ $mode == calls ]]; then
    [[ -d $package && -x $verifier && -f $archive && -f $policy && -d $reviews && -f $generated ]] || invalid
fi
if [[ -n $modules ]]; then [[ -d $modules ]] || invalid; export LEAN_PATH=$modules; fi
if [[ -z $bin ]]; then lean=$(cd "$formal" && lake env which lean); bin=${lean%/*}; fi
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-echo.XXXXXXXX")
work=$(CDPATH='' cd "$work" && pwd -P)
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
build() {
    mkdir "$work/$1"
    cp -R "$here/$1"/{Kamotsu.toml,src} "$work/$1/"
    "${KAMOTSU:-kamotsu}" --package "$work/$1" build >&2
}
if [[ -z ${ECHO_LOOP:-} ]]; then
    build echo_loop
    ECHO_LOOP=$work/echo_loop/target/debug/echo_loop
fi
if [[ -z ${ECHO_TRACE:-} ]]; then
    build echo_trace
    ECHO_TRACE=$work/echo_trace/target/debug/echo_trace
fi
if [[ $mode == host ]]; then
    "$ECHO_LOOP" split > "$work/split"
    "$ECHO_LOOP" whole > "$work/whole"
    "$ECHO_TRACE" host "$work/split" "$work/whole" > "$work/Observed.lean"
    "$bin/lean" "$work/Observed.lean"
    echo 'echo host ABI: 2 loopback traces proved, 18 changed observations rejected'
    exit 0
fi

archive=$(realpath "$archive")
artifact=$archive
case ${archive##*/} in *.*) artifact=${archive%.*} ;; esac
cp "$archive" "$work/release.ofuda"
if ! KAMOTSU_EVIDENCE_CACHE=off "$verifier" --message-format json --package "$package" verify \
    --policy "$policy" --reviews "$reviews" "$archive" "$artifact" > "$work/events"; then
    tail -c 2000 "$work/events" >&2
    exit 1
fi
cmp "$archive" "$work/release.ofuda"
cp "$generated" "$work/echo.c"
cp "$root/crates/makoto-cgen/src/"{rt_switch_arm64.S,rt_abi.h,rt_internal.h,host_io.c,host_net.c,host_crypto.c,rt_sched.c} "$work/"
"$ECHO_TRACE" bind "$work/release.ofuda" "$work/events" "$work"
(
    cd "$work"
    cc -std=c11 -O2 -pthread -I. -Dmk_os_accept=observed_accept -Dmk_os_net_close=observed_net_close \
        -Dmk_os_recv=observed_recv -Dmk_os_send=observed_send -c echo.c
    cc -std=c11 -O2 -pthread -I. echo.o "$here/echo_calls.c" host_net.c host_io.c rt_sched.c \
        rt_switch_arm64.S -o observed
)
bash "$here/echo_loop/peers.sh" "$ECHO_LOOP" "$artifact" > "$work/original"
bash "$here/echo_loop/peers.sh" "$ECHO_LOOP" "$work/observed" > "$work/replay"
cmp "$work/original" "$work/replay"
cat "$work/calls" "$work/replay" > "$work/log"
"$ECHO_TRACE" report "$work/log"
"$ECHO_TRACE" calls "$work/log" > "$work/ObservedCalls.lean"
"$bin/lean" -s65536 "$work/ObservedCalls.lean"
echo 'Two overlapping TCP peers proved through EOF, 18 altered observations refused.'
