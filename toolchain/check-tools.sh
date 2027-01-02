#!/bin/sh
# Run the checks of the programs behind kamotsu and makotoc, part by part.
#   check-tools.sh [COMPILER [PART ...]]   (default target/toolchain/makoto-seed)
# A PART is one of the names in `parts` below. Without one all run, JOBS of
# them side by side (default 2). Parts share no files. Each builds what it
# needs from source, prints its own log when it fails and one line when it
# passes. A part that this host cannot run completely says so in its log,
# which is printed too. commands/check.sh and package-tests/check.sh test the
# finished kamotsu and are not among the parts.
# On Windows this runs in the shell of Git. Programs are then compiled by
# toolchain/host/windows/cc, which takes the compiler from WINDOWS_CC. There
# `ln -s` copies unless MSYS asks for links of Windows, which need the right to
# make them.
set -eu
root=$(CDPATH='' cd "$(dirname "$0")/.." && pwd -P)
case $(uname -s) in
    MINGW*|MSYS*|CYGWIN*) export CC="${CC:-$root/toolchain/host/windows/cc}" MSYS="${MSYS:+$MSYS }winsymlinks:nativestrict" ;;
esac
parts="host syntax certify core image validate interp front obligations nativeproof nativesearch prove stage rejected
    release archive recipe cgen harness lint sources publish wasm lean table speed compat
    contract_model equivalence equivalence_lean library general"
compiler=${1:-$root/target/toolchain/makoto-seed}
[ "$#" -eq 0 ] || shift
case $compiler in /*) ;; [A-Za-z]:[/\\]*) compiler=$(cygpath -u -- "$compiler") ;; *) compiler=$PWD/$compiler ;; esac
[ -x "$compiler" ] || { echo "check-tools.sh: no compiler at $compiler" >&2; exit 2; }
# The names have no spaces.
# shellcheck disable=SC2086
[ "$#" -gt 0 ] || set -- $parts
for name do
    case " $(echo $parts) " in *" $name "*) ;; *) echo "check-tools.sh: unknown part $name" >&2; exit 2 ;; esac
done
cd "$root"
logs=$(mktemp -d "${TMPDIR:-/tmp}/makoto-checks.XXXXXXXX")
trap 'rm -rf "$logs"' EXIT
trap 'exit 1' HUP INT TERM

run() {
    case $1 in
        syntax) COMPILER=$compiler sh toolchain/syntax/check.sh ;;
        core)
            # It also needs the checked compiler of an installed toolchain.
            mkdir "$logs/tools"
            ln -s "$compiler" "$logs/tools/makoto-seed"
            ln -s "$root/target/toolchain/makoto-checked" "$logs/tools/makoto-checked"
            sh toolchain/core/check.sh "$logs/tools"
            ;;
        archive) sh toolchain/recipe/archive-check.sh ;;
        table) sh toolchain/driver/dr_table_check.sh "$compiler" ;;
        compat) sh toolchain/driver/dr_compat_check.sh "$compiler" ;;
        # Only the listed modules of the package driver's library are older than std/.
        library) sh toolchain/maintainer/standard-source.sh "$compiler" listed ;;
        general) sh toolchain/general/test.sh "$compiler" ;;
        speed) sh toolchain/driver/dr_speed_check.sh "$compiler" ;;
        publish) sh toolchain/driver/dr_publish_check.sh "$compiler" ;;
        stage | rejected) sh "toolchain/prove/$1-check.sh" "$compiler" ;;
        *) sh "toolchain/$1/check.sh" "$compiler" ;;
    esac
}
part() {
    if run "$1" > "$logs/$1" 2>&1; then
        grep -E 'SKIPPED|NOT RUN|NOT COMPARED|not run' "$logs/$1" || :
        echo "$1: passed"
    else
        cat "$logs/$1" >&2
        echo "$1: FAILED" >&2
        return 1
    fi
}

status=0
while [ "$#" -gt 0 ]; do
    running=
    count=0
    while [ "$#" -gt 0 ] && [ "$count" -lt "${JOBS:-2}" ]; do
        part "$1" &
        running="$running $!"
        count=$((count + 1))
        shift
    done
    for process in $running; do wait "$process" || status=1; done
done
exit "$status"
