#!/usr/bin/env bash
# The front end exports only validated Core. Echo's two checks share the
# same bounded interpreter, with either a scripted or a TCP host.
set -euo pipefail
audit=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
here=$(CDPATH='' cd "$audit/.." && pwd -P)
formal=$(CDPATH='' cd "$here/../.." && pwd -P)
root=$(CDPATH='' cd "$formal/../.." && pwd -P)
mode=${1:-}
case $mode in core|delivery) shift ;; *) exit 2 ;; esac

usage() {
    printf 'usage: echo_%s.sh --package PATH' "$mode"
    if [[ $mode == core ]]; then
        printf ' [--observer FILE] [--ofuda FILE --executable FILE]'
    else
        printf ' [--observer FILE] --ofuda FILE [--lean]'
    fi
    printf ' [--lean-path DIR] [--lean-bin DIR]\n'
}
invalid() { usage >&2; exit 2; }
package=
observer=
archive=
executable=
modules=
bin=
lean=false
while (( $# )); do
    case $1 in
        -h|--help) usage; exit 0 ;;
        --lean) [[ $mode == delivery ]] || invalid; lean=true; shift; continue ;;
        --*=*) key=${1%%=*}; value=${1#*=} ;;
        --*) (( $# >= 2 )) || invalid; key=$1; shift; value=$1 ;;
        *) invalid ;;
    esac
    [[ -n $value && $value != --* ]] || invalid
    case $value in /*) ;; *) value=$PWD/$value ;; esac
    case $key in
        --package) package=$value ;;
        --observer) observer=$value ;;
        --ofuda) archive=$value ;;
        --executable) [[ $mode == core ]] || invalid; executable=$value ;;
        --lean-path) modules=$value ;;
        --lean-bin) bin=$value ;;
        *) invalid ;;
    esac
    shift
done
[[ -d $package && ( -z $observer || -x $observer ) ]] || invalid
if [[ $mode == delivery ]]; then
    [[ -f $archive ]] || invalid
elif [[ -n $executable || -n $archive ]]; then
    [[ -x $executable && -f $archive ]] || invalid
fi

work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-echo-${mode}.XXXXXXXX")
work=$(CDPATH='' cd "$work" && pwd -P)
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
build() {
    mkdir "$work/$1"
    cp -R "$here/$1"/{Kamotsu.toml,src} "$work/$1/"
    "${KAMOTSU:-kamotsu}" --package "$work/$1" build >&2
}
check_lean() {
    if [[ -n $modules ]]; then [[ -d $modules ]] || invalid; export LEAN_PATH=$modules; fi
    if [[ -n $bin ]]; then "$bin/lean" "$@"
    elif [[ -n ${LEAN_PATH:-} ]]; then lean "$@"
    else (cd "$formal" && lake env lean "$@")
    fi
}

# --observer names a program that prints the canonical Core of a package.
if [[ -n $observer ]]; then
    "$observer" "$package" > "$work/core.json"
else
    . "$here/production/tools.sh"
    production_makotoc
    "$MAKOTOC" emit-core --std "$root/std" "$package" > "$work/emitted"
    printf %s "$(cat "$work/emitted")" > "$work/core.json"
fi
if [[ -z ${ECHO_AUDIT:-} ]]; then
    build echo_audit
    ECHO_AUDIT=$work/echo_audit/target/debug/echo_audit
fi
if [[ $mode == delivery ]]; then
    if $lean; then
        "$ECHO_AUDIT" lean "$work/core.json" "$archive" > "$work/ObservedDelivery.lean"
        check_lean "$work/ObservedDelivery.lean"
        echo 'Echo delivery passed 1021 send schedules and 6 handler cases.'
    else
        "$ECHO_AUDIT" delivery "$work/core.json" "$archive"
    fi
    exit 0
fi

if [[ -z ${ECHO_TRACE:-} ]]; then
    build echo_trace
    ECHO_TRACE=$work/echo_trace/target/debug/echo_trace
fi
binding=(--standalone)
if [[ -n $executable ]]; then
    binding=("$archive" "$executable")
    if [[ -z ${ECHO_LOOP:-} ]]; then
        build echo_loop
        ECHO_LOOP=$work/echo_loop/target/debug/echo_loop
    fi
fi
for sample in text binary; do
    "$ECHO_AUDIT" "$sample" "$work/core.json" "${binding[@]}" > "$work/$sample"
    "$ECHO_TRACE" windows "$work/$sample"
    if [[ -n $executable ]]; then
        bash "$here/echo_loop/peers.sh" "$ECHO_LOOP" "$executable" "$sample" > "$work/client"
        tail -n 1 "$work/$sample" | cmp - "$work/client"
        echo 'The executable returned the same peer bytes through EOF.'
    fi
done
"$ECHO_TRACE" host "$work/text" "$work/binary" > "$work/ObservedCore.lean"
check_lean -s65536 "$work/ObservedCore.lean"
echo 'Echo handler Core over TCP: two traces proved, 18 mutations refused.'
