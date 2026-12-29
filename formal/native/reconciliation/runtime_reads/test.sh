#!/bin/sh
# Exercise all four profiles with short records and independently checked rows.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    bin=$work/target/debug/runtime_reads
else
    bin=$(CDPATH="" cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
# The local build already owns $work/target. Keep the report fixture
# separate so the same checks run with a supplied binary or a fresh build.
mkdir "$work/fixture"
cd "$work/fixture"
reject() {
    code=0
    "$bin" "$@" >out 2>err || code=$?
    test "$code" = 1
    test ! -s out
    test "$(cat err)" = 'invalid runtime-read inputs, translation or observations'
}
digest() {
    if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -c1-64
    else shasum -a 256 "$1" | cut -c1-64
    fi
}

reject flags unknown
printf 'wrong patch\n' >bad
reject patch bad
mkdir target
echo '{"fixture":"test"}' >inputs.json
for mode in stock stock-no-fold fixed fixed-no-fold; do
    mkdir "$mode"
    case "$mode" in
        stock) width=32; after=1 ;;
        stock-no-fold) width=16; after=1 ;;
        *) width=16; after=0 ;;
    esac
    case "$mode" in
        *no-fold) flags="-c -O" ;;
        *) flags="-c -O -Oconstant_fold" ;;
    esac
    test "$("$bin" flags "$mode")" = "$flags"
    {
        echo 'unit zwidth(void)'
        if [ "$width" = 16 ]; then echo 'eq_z__InstrEnc(z__ThisInstrEnc, z__T16)'; fi
        echo 'unit zouter(enum z__InstrEnc zenc)'
        echo '    have_exception = true;'
        if [ "$after" = 0 ]; then echo '    goto end_block_exception_3;'; fi
        echo 'unit zmain(unit);'
    } >"$mode/output.c"
    cp "$mode/output.c" "target/$mode.c"
    echo '{}' >"$mode/tools.json"
    printf '0 32 0 1\n1 32 0 1\n2 %s 1 %s\n3 32 0 1\n' "$width" "$after" >"$mode/O0"
    cp "$mode/O0" "$mode/O2"
    "$bin" trial "$mode" "$mode" >"$mode/details.json"
    grep -Fq "$(digest "$mode/output.c")" "$mode/details.json"
    grep -Fq "[2,$width,1,$after]" "$mode/details.json"

    sed 's/^2 /4 /' "$mode/O0" >"$mode/O2"
    reject trial "$mode" "$mode"
    cp "$mode/O2" "$mode/O0"
    reject trial "$mode" "$mode"
    printf '0 32 0 1\n1 32 0 1\n2 %s 1 %s\n3 32 0 1\n' "$width" "$after" >"$mode/O0"
    cp "$mode/O0" "$mode/O2"
    sed 's/have_exception = true;/have_exception = true; have_exception = true;/' \
        "target/$mode.c" >"$mode/output.c"
    reject trial "$mode" "$mode"
    sed 's/zouter/zinner/' "target/$mode.c" >"$mode/output.c"
    reject trial "$mode" "$mode"
done
"$bin" report . target >target/report.json
"$bin" summary target/report.json >summary
test "$(tail -n 1 summary)" = "$(digest target/report.json)"
grep -Fqx 'fixed-no-fold [2, 16, 1, 0]' summary
reject archive . target
echo ' ' >>target/fixed.c
reject report . target
echo 'Checked 32 observed rows, the four compiler recipes and malformed records.'
