#!/usr/bin/env bash
# The Makoto driver comes from the trusted local checkout. Each copy of a
# measured source file is hash checked. Only kernel.c enters the build.
source "$(dirname "$0")/receipt_probe.sh"
source "$(dirname "$0")/measured_sources.sh"

capture_sources() {
    mkdir "$work/sources"
    "$CAPTURE_ROWS" snapshot "$1" "$work/sources" >/dev/null
}

# The driver compares its own capture with the independent stream. The
# reader derives the archived report from the same bytes.
capture_execute() {
    measured_compile "$work/sources" observe
    "$CAPTURE_ROWS" stream >"$work/trace"
    "$work/sources/observe" capture "$work/trace" >&2
    "$CAPTURE_ROWS" trace "$work/trace" >"$work/report"
    fresh_record "$work/report" "$work/trace" "$work/sources/kernel.o" >"$work/record"
}

measured_probe capture "$@"
