#!/bin/sh
# Check dispatch independently of proof success. An exact command with
# the right arity must attempt the absent file (1). An invalid command
# must fail usage (2) before opening any input.
set -eu
derive=$1
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-profile.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
expect() {
    status=$1
    shift
    rc=0
    "$derive" "$@" > "$work/out" 2> "$work/err" || rc=$?
    if [ "$rc" != "$status" ] || [ -s "$work/out" ]; then
        echo "Unexpected profile dispatch for $1 (status $rc)" >&2
        exit 1
    fi
}
# Revision endpoints and gaps come from the same independent lists
# that exercise the wire headers. The earlier archive-only versions
# 1 through 150 predate those headers.
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
. "$here/profile-revisions.sh"
set -- $archive_profiles
archive_count=$#
coverage_top=0
for revision in "$@"; do
    [ "$revision" -gt "$coverage_top" ]
    coverage_top=$revision
done
[ "$coverage_top" -ge 163 ]
set -- $model_profiles
model_count=$#
for revision in "$@"; do
    if [ "$revision" -gt "$coverage_top" ]; then coverage_top=$revision; fi
done
for family in archive-coverage archive-replay source-archive source-model; do
    set -- "$work/missing" digest
    case "$family" in
        archive-coverage) top=$coverage_top ;;
        archive-replay)
            top=92
            set -- "$@" kernel base "$work/slots" evidence
            ;;
        source-archive) top=$archive_count ;;
        source-model) top=$model_count ;;
    esac
    n=1
    while [ "$n" -le "$top" ]; do
        status=1
        if [ "$family" = archive-coverage ] && [ "$n" -gt 150 ]; then
            case " $archive_profiles $model_profiles " in
                *" $n "*) ;;
                *) status=2 ;;
            esac
        fi
        expect "$status" "$family-v$n" "$@"
        n=$((n + 1))
    done
    for suffix in '' 0 00 01 001 +1 -1 a1 '1 ' ' 1' '1.0' 1a "$n" 999 1000 18446744073709551617; do
        expect 2 "$family-v$suffix" "$@"
    done
    expect 2 "$family-v$top" "$@" extra
    expect 2 "$family-v$top"
done
echo "Checked coverage through $coverage_top, replay through 92, $archive_count archives and $model_count models, including gaps, malformed revisions and wrong arities."
