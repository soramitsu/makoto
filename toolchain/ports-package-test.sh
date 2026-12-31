#!/bin/sh
# Build the complete local ports closures with all examples and original tests.
set -eu
regular=${1:?supply the regular compiler}
checked=${2:?supply the checked compiler}
package=${3:?supply the package tool}
catalog=${4:?supply the ports libraries directory}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-ports.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "$lib check failed ($1)" >&2; exit 1; }
link() {
    set -- -std=c11 -pthread -Werror=return-type -DMAKOTO_TEST
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$tmp/case.c" -o "$tmp/program"
}
run() {
    lib=$1
    modules=$2
    tests=$3
    examples=$4
    "$package" lock "$catalog/$lib" > "$tmp/lock"
    "$package" source "$catalog/$lib" > "$tmp/source"
    "$package" locked "$catalog/$lib" "$tmp/lock" > "$tmp/locked"
    cmp "$tmp/source" "$tmp/locked" || fail drift
    [ "$(grep -c '^#file ' "$tmp/locked")" -eq "$modules" ] || fail files
    [ "$(grep -c '^#spec ' "$tmp/locked")" -eq "$modules" ] || fail contracts
    [ "$(grep -c '^example ' "$tmp/locked")" -eq "$examples" ] || fail examples
    [ "$(grep -c '^#\[test\]' "$tmp/locked")" -eq "$tests" ] || fail tests
    for tool in "$regular" "$checked"; do
        "$tool" < "$tmp/locked" > "$tmp/case.c" || fail compile
        [ "$(grep -c '^f_[0-9][0-9]*_.*();$' "$tmp/case.c")" -eq "$tests" ] || fail 'test coverage'
        if [ "$tool" = "$checked" ]; then
            [ "$(grep -c '^m_bool admitted=1;' "$tmp/case.c")" -eq "$examples" ] || fail 'example coverage'
        fi
        link
        "$tmp/program" || fail execution
    done
    echo "$lib passed $modules locked modules, $examples checked proposals and $tests offline tests."
}
run totp 9 14 165
run pbkdf2 7 13 68
run tungstenite 5 11 38
