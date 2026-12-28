#!/bin/sh
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
case ${1:-} in
    pairs|frames|probes|loans|stores|links) exec "${PYTHON:-python3}" -IB "$here/physical_returns.py" --stage "$@" ;;
    *)
        printf '%s\n' "usage: $0 pairs IMAGE OUT" \
            "       $0 links IMAGE OUT" \
            "       $0 stores IMAGE OUT" \
            "       $0 probes IMAGE GUARDS_JSON OUT" \
            "       $0 frames IMAGE LINK_REGISTER_DIR OUT" \
            "       $0 loans SLOTS_DIR PROGRESS_DIR GUARDS_DIR" >&2
        case ${1:-} in -h|--help) exit 0 ;; *) exit 2 ;; esac
        ;;
esac
