#!/bin/sh
# Portable comparisons across the two synthetic Windows producers.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
win=$(dirname "$here")
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
build() {
    sh "$here/../../toolchain.sh" "${MAKOTO_DRIVER:?set MAKOTO_DRIVER to the self-hosted package driver}" \
        "$here/../$1" "$tmp/$1" >&2 || return 1
    printf '%s\n' "$tmp/$1"
}
case $# in
    0) bin=$(build comparison) ;;
    1) case $1 in /*) bin=$1 ;; *) bin=$PWD/$1 ;; esac ;;
    *) echo "usage: $0 [CHECKER]" >&2; exit 2 ;;
esac
reader=${MAKOTO_REPORT_CHECKS:-$(build report_checks)}
fixture=${MAKOTO_QUALIFICATION_CASES:-$(build qualification_cases)}
plans=${MAKOTO_PROJECTION:-$(build projection)}
cases=${MAKOTO_DIAGNOSTIC_CASES:-$(build diagnostic_cases)}
io=${MAKOTO_IO_EXPECTATIONS:-$(build io_expectations)}
writer=${MAKOTO_WRITE_SOURCES:-$(build write_sources)}
entry=${MAKOTO_ENTRY_SOURCES:-$(build entry_sources)}
pair=${MAKOTO_PAIR_SOURCES:-$(build pair_sources)}
images=${MAKOTO_PE_CASES:-$(build pe_cases)}
loader=${MAKOTO_PE_READER:-$(build pe_reader)}
mkdir "$tmp/checks"
cd "$tmp/checks"
cp "$win/qualification_cases/cases.json" "$win/report_checks/module-names.json" .
cat >prelude <<'EOF'
open Windows
set_option maxRecDepth 100000
set_option maxHeartbeats 80000000
EOF
sh "$here/reports.sh" "$bin" "$reader" "$fixture" "$plans" "$writer"
sh "$here/observations.sh" "$bin" "$cases" "$io"
sh "$here/tables.sh" "$bin" "$reader" "$writer" "$entry"
sh "$here/diagnostics.sh" "$bin" "$cases" "$writer" "$pair" "$images" "$loader"
shasum -a 256 -c "$here/reference.sha256"

# Reuse these exact executables for the integrated schedule replay plans.
MAKOTO_PAIR_SOURCES=$pair MAKOTO_DIAGNOSTIC_CASES=$cases MAKOTO_PE_CASES=$images \
    MAKOTO_PE_READER=$loader MAKOTO_PROJECTION=$plans MAKOTO_COMPARISON=$bin \
    sh "$win/write_sources/test.sh" "$writer"
