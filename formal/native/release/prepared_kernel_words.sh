#!/bin/sh
# Replay one word store, or both word stores and their transitive importers.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
usage() {
    echo 'usage: prepared_kernel_words.sh --image FILE --proof RECEIPT --out DIR'
    echo '       kernel_words.sh {header|frame} IMAGE CORE ARCHIVE RECEIPT OUT'
}
bad() { usage >&2; exit 2; }
if [ "${1-}" = --word ]; then
    shift
    case ${1-} in
        --help|-h) usage; exit 0 ;;
        header|frame) [ "$#" = 6 ] || bad ;;
        *) bad ;;
    esac
    exec "${PYTHON:-python3}" -IB "$here/encoder/engines.py" check-word "$@"
fi
image='' proof='' out=''
while [ "$#" -gt 0 ]; do
    case $1 in
        --help|-h) usage; exit 0 ;;
        --image=*) image=${1#*=} ;;
        --proof=*) proof=${1#*=} ;;
        --out=*) out=${1#*=} ;;
        --image) shift; image=${1-} ;;
        --proof) shift; proof=${1-} ;;
        --out) shift; out=${1-} ;;
        *) bad ;;
    esac
    [ "$#" -gt 0 ] || bad
    shift
done
[ -n "$image" ] && [ -n "$proof" ] && [ -n "$out" ] || bad
exec "${PYTHON:-python3}" -IB "$here/encoder/engines.py" rebuild-words "$image" "$proof" "$out"
