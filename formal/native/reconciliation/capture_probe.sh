#!/usr/bin/env bash
# The observer comes from the trusted local checkout. Each copy of a
# measured source file is hash checked before it enters the build.
source "$(dirname "$0")/receipt_probe.sh"
source "$(dirname "$0")/measured_sources.sh"

capture_sources() {
    mkdir "$work/sources"
    "$CAPTURE_ROWS" snapshot "$1" "$work/sources" >/dev/null
    cp "$here/capture_probe.rs" "$work/sources/"
    "$CAPTURE_ROWS" input capture_probe.rs "$work/sources/capture_probe.rs" >/dev/null
}

capture_execute() {
    measured_compile "$work/sources" capture_probe.rs observe
    (cd "$work/sources"; ./observe) >"$work/trace"
    "$CAPTURE_ROWS" trace "$work/trace" >"$work/report"
}

measured_probe capture "$@"
