#!/bin/sh
# Tests of the diagnostics, the lexer, the parser and the formatter.
#   check.sh [TOOLS [PART ...]]
# TOOLS is the directory with the compiler makoto-seed, target/toolchain by
# default. The parts are base, syntax and driver, and all by default. They
# share no files, so they can run side by side. COMPILER names another
# compiler, such as makoto-checked. OPTIMIZE and SANITIZE go to build-tool.sh.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../.." && pwd -P)
compiler=${COMPILER:-${1:-$root/target/toolchain}/makoto-seed}
[ "$#" -eq 0 ] || shift
[ "$#" -gt 0 ] || set -- base syntax driver
if [ ! -x "$compiler" ]; then echo "check.sh: no compiler $compiler" >&2; exit 2; fi
case "$compiler" in /*) ;; *) compiler=$PWD/$compiler ;; esac
# The module paths below are relative, so that they can be split at spaces.
cd "$root"
OPTIMIZE=${OPTIMIZE:--O0}
export OPTIMIZE
# Whether the shell is that of Git for Windows, where chmod changes nothing.
windows=
case $(uname -s) in MINGW*|MSYS*|CYGWIN*) windows=1 ;; esac
fail() { echo "check.sh: $*" >&2; exit 1; }
tmp=$(mktemp -d "${TMPDIR:-/tmp}/syntax-check.XXXXXXXX")
finish() {
    if [ -z "$windows" ]; then chmod -R u+w "$tmp"; fi
    rm -rf "$tmp" || fail "cannot remove $tmp"
}
trap finish EXIT
trap 'exit 1' HUP INT TERM
build() { sh toolchain/build-tool.sh "$compiler" "$@"; }

modules='toolchain/base/diag toolchain/syntax/syn_ast toolchain/syntax/syn_codes
    toolchain/syntax/syn_unicode toolchain/syntax/syn_lex toolchain/syntax/syn_check
    toolchain/syntax/syn_parse toolchain/syntax/syn_format toolchain/syntax/syn_utf8'

# The diagnostic list and its two renderers, canonical JSON and digests.
base() {
    printf 'fn main() {}\n' > "$tmp/base.mkt"
    build "$tmp/base.mkt" "$tmp/base" --tests "$tmp/base-tests" -- \
        toolchain/base/diag toolchain/base/diag_test
    "$tmp/base-tests"
    build "$tmp/base.mkt" "$tmp/canon" --tests "$tmp/canon-tests" \
        --std "bytes byte_index decimal hex unicode json json_string utf8 fs path file_buffer little_endian byte_writer
            float_shortest binary64 sha256 file_snapshot" -- \
        toolchain/base/diag toolchain/certify/cert_text toolchain/certify/cert_number toolchain/certify/cert_value \
        toolchain/certify/cert_json toolchain/certify/cert_digest toolchain/base/canon_test
    "$tmp/canon-tests"
}

# The unit tests, the case files and the stored sources.
syntax() {
    codes
    build "$here/case_main.mkt" "$tmp/run" --tests "$tmp/run-tests" \
        --std "bytes fs file_args byte_index" -- $modules \
        toolchain/syntax/syn_debug toolchain/syntax/syn_profile toolchain/syntax/syn_ast_test \
        toolchain/syntax/syn_lex_test toolchain/syntax/syn_parse_test toolchain/syntax/syn_format_test
    "$tmp/run-tests"
    for file in "$here"/cases/*.txt; do
        case "$file" in */driver.txt) continue ;; esac
        "$tmp/run" cases "$file"
    done
    "$tmp/run" sources "$here"/cases/corpus/*.mkt "$here"/cases/fixtures/*/*.mkt
    "$tmp/run" canonical "$here"/cases/fixtures/*/*.mkt
    # The runner itself must notice a wrong expectation.
    printf '%%%% expr\na + b\n= (+ b a)\n' > "$tmp/wrong.txt"
    ! "$tmp/run" cases "$tmp/wrong.txt" > /dev/null || fail "a wrong expectation passed"
    ! "$tmp/run" canonical "$here/cases/corpus/comments.mkt" "$tmp/wrong.txt" > /dev/null ||
        fail "a text that is not canonical passed"
}

# Every diagnostic code has a case that expects it. The one for a text that is
# not UTF-8 is in `driver` below.
codes() {
    sed -n 's/^pub const [A-Z0-9_]*: usize = \([0-9]*\);.*/\1/p' "$here/syn_codes.mkt" > "$tmp/codes"
    [ "$(wc -l < "$tmp/codes")" -ge 77 ] || fail "cannot read the list of codes"
    { sed -n 's/^= //p' "$here"/cases/*.txt; cat "$here"/syn_*_test.mkt "$here/check.sh"; } > "$tmp/expected"
    while read -r code; do
        name=$(printf 'E%04d' "$code")
        grep -q "$name" "$tmp/expected" || fail "no case for $name"
    done < "$tmp/codes"
}

package() {
    mkdir -p "$1/src"
    printf '[package]\nname = "p"\nversion = "0.1.0"\nedition = "2027"\n\n[toolchain]\nmakoto = "0.1.0"\n' > "$1/Kamotsu.toml"
    printf 'fn main() {}\n' > "$1/src/main.mkt"
}

# One package for each situation, in the current directory.
packages() {
    package messy
    printf 'mod a;\nfn main(){a::f();}\n' > messy/src/main.mkt
    printf 'pub fn f(){}//x\n' > messy/src/a.mkt
    printf 'spec fn g()->bool{true}\n' > messy/src/a.spec.mkt
    package clean
    package broken
    printf 'fn main() { let x = ; }\n' > broken/src/main.mkt
    printf 'pub fn f(){}\n' > broken/src/a.mkt
    package empty
    : > empty/src/main.mkt
    printf '\n\n' > empty/src/a.mkt
    package nested
    mkdir nested/src/sub
    printf 'fn  x(){}' > nested/src/sub/y.mkt
    package no-manifest
    rm no-manifest/Kamotsu.toml
    package no-src
    rm -r no-src/src
    package file-src
    rm -r file-src/src
    : > file-src/src
    package link
    ln -s main.mkt link/src/a.mkt
    package link-src
    mv link-src/src link-src/real
    ln -s real link-src/src
    package special
    mkdir special/src/a.mkt
    package loose
    mkdir loose/proofs
    : > loose/proofs/main.proof
    package case
    mv case/Kamotsu.toml case/k
    mv case/k case/kamotsu.TOML
    package names
    for name in 2a.mkt B.MKT _.spec.mkt a-b.mkt note.txt; do : > "names/src/$name"; done
    package wide
    : > "wide/src/$(printf '\303\251').mkt"
    package scripts
    mkdir -p scripts/proofs/main scripts/proofs/2x
    : > scripts/proofs/main/@example1.proof
    : > scripts/proofs/main/@example0.proof
    : > scripts/proofs/main/f.PROOF
    : > scripts/proofs/2x/a.proof
    package proofs
    mkdir -p proofs/proofs/main
    : > proofs/proofs/main/ok.proof
    ln -s main proofs/proofs/other
}

# What the formatter prints and leaves behind for each package, checked first
# and then formatted twice. `$1` runs it.
transcript() {
    for name in messy clean broken empty nested no-manifest no-src file-src link link-src special \
        loose case names wide scripts proofs missing; do
        for mode in --check '--check --message-format json' '--message-format human' ''; do
            echo "== $name $mode"
            rc=0
            "$1" --package "$name" $mode > "$tmp/out" 2> "$tmp/err" || rc=$?
            cat "$tmp/out" "$tmp/err"
            echo "status $rc"
        done
        [ ! -d "$name/src" ] || for file in "$name"/src/*.mkt; do
            [ ! -f "$file" ] || { echo "-- $file"; cat "$file"; }
        done
    done
}

# The host supplies the message for a missing file in both text and JSON.
expected_output() {
    if [ -n "$windows" ]; then
        sed 's/No such file or directory (os error 2)/The system cannot find the file specified. (os error 2)/g'
    else
        cat
    fi
}

# expect STATUS TEXT ARGUMENT ... : TEXT is all that the formatter prints.
expect() {
    want=$1
    text=$2
    shift 2
    rc=0
    "$tmp/makoto-fmt" "$@" > "$tmp/out" 2>&1 || rc=$?
    printf '%s\n' "$text" | expected_output > "$tmp/text"
    diff -u "$tmp/text" "$tmp/out" || fail "makoto-fmt $*"
    [ "$rc" -eq "$want" ] || fail "makoto-fmt $*: status $rc"
}

usage() {
    rc=0
    "$tmp/makoto-fmt" "$@" > "$tmp/out" 2> "$tmp/err" || rc=$?
    { [ "$rc" -eq 2 ] && [ ! -s "$tmp/out" ] && grep -q '^error\[K0001\]: ' "$tmp/err"; } ||
        fail "accepted the command line: $*"
}

driver() {
    build "$here/main.mkt" "$tmp/makoto-fmt" --host \
        --std "bytes little_endian path fs directory file_args byte_index decimal" -- \
        $modules toolchain/syntax/syn_scan
    mkdir "$tmp/work"
    cd "$tmp/work"
    packages
    transcript "$tmp/makoto-fmt" > "$tmp/transcript"
    expected_output < "$here/cases/driver.txt" > "$tmp/expected"
    diff -u "$tmp/expected" "$tmp/transcript"

    # Named files, which need no package.
    printf 'fn  f(){}\n' > one.mkt
    printf 'lemma l(){}\n' > two.proof.mkt
    printf 'fn f() {}\n' > want.mkt
    chmod 640 one.mkt
    expect 1 'error[K0601]: `one.mkt` is not in canonical format (run `kamotsu fmt`)
  --> one.mkt:1:1
   |
 1 | fn  f(){}
   | ^
      Misogi  2 files checked, 1 not in canonical format' --check one.mkt want.mkt
    expect 0 '      Misogi  formatted one.mkt
      Misogi  formatted two.proof.mkt
      Misogi  2 files, 2 reformatted' one.mkt two.proof.mkt
    cmp one.mkt want.mkt
    if [ -n "$windows" ]; then echo "syntax: the mode of a formatted file and a locked directory were NOT RUN on Windows"
    else case $(ls -l one.mkt) in -rw-r-----*) ;; *) fail "the mode of a file changed" ;; esac; fi
    expect 0 '      Misogi  2 files checked, 0 not in canonical format' --check one.mkt two.proof.mkt
    expect 1 'error[K0002]: cannot read `none.mkt`: No such file or directory (os error 2)
      Misogi  0 files, 0 reformatted' none.mkt
    # A text that is not UTF-8 stays as it is.
    printf '// \316\273\nfn main() {} // \342\202!\n' > bytes.mkt
    cp bytes.mkt bytes.was
    expect 1 "$(printf 'error[E0001]: source file is not well-formed UTF-8\n  --> bytes.mkt:2:17\n   |\n 2 | fn main() {} // \357\277\275!\n   |                 ^\n      Misogi  1 files, 0 reformatted')" bytes.mkt
    cmp bytes.mkt bytes.was
    if [ -z "$windows" ] && [ "$(id -u)" -ne 0 ]; then
        mkdir locked
        printf 'fn  f(){}\n' > locked/a.mkt
        chmod 555 locked
        expect 1 'error[K0002]: cannot write `locked/a.mkt`: Permission denied (os error 13)
      Misogi  1 files, 1 reformatted' locked/a.mkt
        chmod 755 locked
        [ "$(cat locked/a.mkt)" = 'fn  f(){}' ] || fail "a file that cannot be written changed"
    fi
    [ -z "$(find . -name '.kamotsu-write-*')" ] || fail "a temporary file was left behind"
    usage --chek
    usage --message-format xml
    usage --message-format
    usage --package
    usage --package clean one.mkt
    usage ''
    "$tmp/makoto-fmt" --help | grep -q '^usage: makoto-fmt '
}

for part do
    case "$part" in
        base|syntax|driver) (set -eu; "$part"); echo "$part: passed" ;;
        *) echo "check.sh: no part $part" >&2; exit 2 ;;
    esac
done
