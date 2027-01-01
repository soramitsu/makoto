#!/bin/sh
# Compare `kamotsu lint` with recorded answers, byte for byte.
#   check.sh KAMOTSU [CASE ...]
#   RECORD=NEW_DIRECTORY check.sh KAMOTSU [CASE ...]
#
# cases/NAME holds the sources of a package. A case without a manifest gets
# the one below. expected/NAME holds what the Rust `kamotsu lint` printed for
# it, in both message formats, each with and without --deny-division: standard
# output, then standard error, then the status. The directory of the package
# is written TMP. The line of the front end is left out because it has the
# digest of the Core program, which toolchain/front/check.sh compares.
#
# The names give the subject: h1 to h7 the rules, e the forms of the output,
# t the tests of the Rust linter and x packages that the front end refuses.
# With RECORD the answers of another program go to a new directory and nothing
# is compared. An answer that this toolchain gave is no expectation.
set -eu
[ "$#" -ge 1 ] || { echo "usage: check.sh KAMOTSU [CASE ...]" >&2; exit 2; }
program=$(CDPATH='' cd "$(dirname "$1")" && pwd -P)/$(basename "$1")
shift
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
[ -x "$program" ] || { echo "check.sh: $program is no program" >&2; exit 2; }
all=
if [ "$#" = 0 ]; then
    all=1
    for name in "$here"/cases/*; do set -- "$@" "${name##*/}"; done
fi
tmp=$(CDPATH='' cd "$(mktemp -d "${TMPDIR:-/tmp}/lint-recorded.XXXXXXXX")" && pwd -P)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
mkdir "$tmp/found"
fail() { echo "lint: $*" >&2; exit 1; }

answers() { # NAME
    package=$tmp/$1
    mkdir "$package"
    cp -R "$here/cases/$1" "$package/src"
    if [ -e "$package/src/Kamotsu.toml" ]; then
        mv "$package/src/Kamotsu.toml" "$package/"
    else
        printf '[package]\nname = "t"\nversion = "0.1.0"\nedition = "2027"\n\n[toolchain]\nmakoto = "0.2.0"\n\n[capabilities]\n' > "$package/Kamotsu.toml"
        printf '%s = true\n' io alloc fs net time rand env >> "$package/Kamotsu.toml"
    fi
    if [ -d "$package/src/dep" ]; then mv "$package/src/dep" "$package/"; fi
    for format in human json; do
        for option in '' --deny-division; do
            status=0
            "$program" --message-format "$format" --package "$package" lint ${option:+"$option"} > "$tmp/out" 2> "$tmp/err" || status=$?
            echo "== $format $option"
            cat "$tmp/out" "$tmp/err"
            echo "== status $status"
        done
    done | LC_ALL=C sed -e "s|$tmp|TMP|g" -e '/"component":"Makotoc"/d' -e '/^     Makotoc  front end checked/d' > "$tmp/found/$1"
    rm -rf "$package"
}

if [ -n "${RECORD:-}" ]; then
    mkdir "$RECORD"
    for name do answers "$name"; cp "$tmp/found/$name" "$RECORD/"; done
    exit 0
fi

wrong=0
count=0
for name do
    [ -d "$here/cases/$name" ] && [ -f "$here/expected/$name" ] || fail "no case $name"
    answers "$name"
    count=$((count + 1))
    cmp -s "$here/expected/$name" "$tmp/found/$name" && continue
    wrong=$((wrong + 1))
    echo "lint: $name differs" >&2
    diff "$here/expected/$name" "$tmp/found/$name" | head -n 10 >&2 || :
done
[ "$wrong" = 0 ] || fail "$wrong of $count cases differ"

if [ -n "$all" ]; then
    for name in "$here"/expected/*; do [ -d "$here/cases/${name##*/}" ] || fail "no case for the answer ${name##*/}"; done
    [ "$count" -ge 82 ] || fail "only $count cases"
    for code in 1 2 3 4 5 6 7; do
        cat "$here"/expected/* | grep -q "\"code\":\"H000$code\"" || fail "no finding of H000$code"
    done
fi
# A changed answer is noticed.
sed 's/== status [01]/== status 7/' "$here/expected/$1" > "$tmp/changed"
if cmp -s "$tmp/changed" "$tmp/found/$1"; then fail "missed a changed answer"; fi
echo "lint: $count packages have the recorded answers"
