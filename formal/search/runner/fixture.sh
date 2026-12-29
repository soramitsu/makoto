#!/bin/sh
# Deterministic process fixtures for the search host, without compiler state.
set -eu
test "$1" = --package
pkg=$2
case ${pkg##*/} in
    data-0) echo 'Interpreter  running' >&2; exit 0 ;;
    data-1) printf 'error[E0668]: refused\n' >&2; exit 1 ;;
    data-2) printf 'Interpreter  running\nerror[R0100]: first failure\nerror[R0099]: other\n' >&2; exit 1 ;;
    data-3) printf 'error[E0890]: internal\n' >&2; exit 1 ;;
    data-4) printf 'Interpreter  running\nerror[R0100]: other failure\nerror[R0099]: later\n' >&2; exit 1 ;;
    data-5) exit 7 ;;
    data-6) printf 'error[E0668]: another\n' >&2; exit 1 ;;
esac
if [ "$3" = --message-format ]; then
    case ${pkg##*/} in
        collections-*)
            if [ ! -e "$pkg/seen" ];then
                touch "$pkg/seen"
                echo '{"kind":"proof-coverage","obligations":[{"id":"main::f2#s3.bounds.1","class":"bounds","replayed":false}]}'
            else
                echo '{"kind":"proof-coverage","obligations":[]}'
            fi ;;
        arithmetic-1) echo '{"code":"E0668","message":"no result","notes":[]}'; exit 1 ;;
        arithmetic-2) echo '{"kind":"proof-coverage","obligations":[{"id":"main::extra#s7.assert.1","class":"assert","replayed":false}]}' ;;
        *) echo '{"kind":"proof-coverage","obligations":[{"id":"main::run_f0#s3.bounds.1","class":"bounds","replayed":false},{"id":"main::f2_p#s4.assert.1","class":"assert","replayed":true}]}' ;;
    esac
    exit 0
fi
if [ -f "$pkg/seen" ] && [ ! -f "$pkg/ran" ];then
    touch "$pkg/ran"
    echo 'error[K0201]: repeat' >&2
    exit 1
fi
echo 'Interpreter  running' >&2
