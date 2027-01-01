#!/bin/sh
# usage: test.sh [EXECUTABLE [UNICORN]]
# Judge recorded executions of three instructions, two of them edited.
# The verdicts and the 26 cases are those of the Python comparison. UNICORN
# is the Unicorn package directory with include and lib. With it, all
# cases are executed again.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d "${TMPDIR:-/tmp}/step-trials.XXXXXXXX")
finished=
trap 'status=$?; rm -rf "$dir"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
bin=${1:-$dir/step_trials}
if [ "$#" = 0 ]; then
    sh "$here/../../toolchain.sh" --ordinary "${MAKOTO_DRIVER:?set MAKOTO_DRIVER to the self-hosted package driver}" "$here" "$bin" >&2
fi
digest() { if command -v sha256sum >/dev/null; then sha256sum; else shasum -a 256; fi | cut -c1-64; }
"$bin" requests "$here/fixtures/cases.json" >"$dir/trials"
digest <"$dir/trials" | cmp - "$here/fixtures/trials.sha256"
gzip -dc "$here/fixtures/observations.gz" >"$dir/observations"
"$bin" verdicts "$here/fixtures/recorded.json" "$dir/observations" >"$dir/verdicts"
printf '%s\n' '[[null,false,true],' \
    '["Difference: closure trial 8: data memory mismatch",false,true],' \
    '["Difference: batch trial 0: nzcv mismatch",false,false]]' | cmp - "$dir/verdicts"

# A changed byte of the first execution must be noticed, and a missing
# execution refused.
{ head -c 4096 "$dir/observations"; printf '\377'; tail -c +4098 "$dir/observations"; } >"$dir/changed"
if cmp -s "$dir/changed" "$dir/observations"; then exit 1; fi
"$bin" verdicts "$here/fixtures/recorded.json" "$dir/changed" >"$dir/other"
if cmp -s "$dir/other" "$dir/verdicts"; then exit 1; fi
head -c 100000 "$dir/observations" >"$dir/short"
if "$bin" verdicts "$here/fixtures/recorded.json" "$dir/short" >"$dir/other" 2>/dev/null; then exit 1; fi

if [ "$#" = 2 ]; then
    "${CC:-cc}" -std=c11 -O2 -Wall -Wextra -Werror -I "$2/include" "$here/step.c" \
        "$2/lib/libunicorn.a" -lm -lpthread -o "$dir/step"
    "$dir/step" <"$dir/trials" >"$dir/all"
    "$bin" verdicts "$here/fixtures/cases.json" "$dir/all" | cmp - "$here/fixtures/verdicts.json"
fi
echo 'step trials: ok'
finished=yes
