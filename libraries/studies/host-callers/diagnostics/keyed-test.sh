#!/bin/sh
# Test the refusals of keyed.sh with stand-ins for the compared programs.
#   keyed-test.sh
# BIN names the toolchain directory (target/toolchain).
set -eu
export LC_ALL=C
[ "$#" = 0 ] || { echo "usage: keyed-test.sh" >&2; exit 2; }
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../../.." && pwd -P)
BIN=$(CDPATH='' cd "${BIN:-$root/target/toolchain}" && pwd -P)
export BIN
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-keyed-test.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
mkdir -p "$tmp/export/iroha/src" "$tmp/none"
printf '[package]\nname = "iroha"\nversion = "0.1.0"\nedition = "2027"\n\n[toolchain]\nmakoto = "0.2.0"\n\n[library]\nmodules = ["one"]\n' \
    > "$tmp/export/iroha/Kamotsu.toml"
printf 'pub fn one() -> u8 { 1 }\n' > "$tmp/export/iroha/src/one.mkt"
printf 'pub fn one() -> u8;\n' > "$tmp/export/iroha/src/one.spec.mkt"

tests=0
# refuse STATUS TEXT ARGUMENT...  keyed.sh must stop with STATUS and say TEXT.
refuse() {
    status=$1 text=$2
    shift 2
    found=0
    sh "$script" "$@" > "$tmp/out" 2> "$tmp/err" || found=$?
    if [ "$found" != "$status" ] || ! grep -qF -e "$text" "$tmp/err"; then
        echo "keyed-test.sh: expected status $status and \"$text\", not status $found:" >&2
        cat "$tmp/err" >&2
        exit 1
    fi
    tests=$((tests + 1))
}
# program CONTROL ANSWER TESTS  A stand-in that reads every case.
program() {
    # shellcheck disable=SC2016
    printf '#!/bin/sh\nif [ "$1" = --contract-control ]; then echo "%s"; exit 101; fi\ncat > /dev/null\necho "%s"\n' \
        "$1" "$2" > "$tmp/program"
    printf '#!/bin/sh\nexit %s\n' "$3" > "$tmp/program-tests"
    chmod 755 "$tmp/program" "$tmp/program-tests"
}
stop="Makoto runtime check failed"
lookup="1172 single and 60 batch replies matched (6 accepted, 1232 with contracts)"
schema="97 directory cases passed (15 accepted, 97 with contracts)"

script=$here/keyed.sh
refuse 2 usage:
refuse 2 usage: lookup
refuse 2 usage: trial "$tmp/export"
refuse 2 usage: lookup "$tmp/export" a b
refuse 1 "expected a client or peer export" lookup "$tmp/none"
program "$stop" "$lookup" 0
sh "$script" lookup "$tmp/export" "$tmp/program" > "$tmp/out"
[ "$(tail -n 1 "$tmp/out")" = "$lookup" ]
program "$stop" "$schema" 0
sh "$script" schema "$tmp/export" "$tmp/program" > "$tmp/out"
[ "$(tail -n 1 "$tmp/out")" = "$schema" ]
# A sample, the other study and an empty answer do not count.
for answer in "10 single and 60 batch replies matched (6 accepted, 70 with contracts)" "$schema" ""; do
    program "$stop" "$answer" 0
    refuse 1 "expected full coverage" lookup "$tmp/export" "$tmp/program"
done
program "" "$lookup" 0
refuse 1 "unexpected control result" lookup "$tmp/export" "$tmp/program"
# A program for another source lock says so on its standard output.
program "$stop" "This driver was built from another source tree" 0
echo 'exit 1' >> "$tmp/program"
refuse 1 "the program stopped: This driver was built from another source tree" lookup "$tmp/export" "$tmp/program"
program "$stop" "$lookup" 1
if sh "$script" lookup "$tmp/export" "$tmp/program" > /dev/null 2>&1; then echo "keyed-test.sh: failed tests passed" >&2; exit 1; fi
program "$stop" "$lookup" 0
sed -i.bak 's/exit 101/exit 0/' "$tmp/program"
refuse 1 "contracts are not enforced" lookup "$tmp/export" "$tmp/program"

# One changed byte in the generator.
mkdir -p "$tmp/tree/libraries/studies/host-callers/diagnostics"
ln -s "$root/std" "$root/toolchain" "$tmp/tree/"
changed=$tmp/tree/libraries/studies/host-callers/diagnostics
cp "$here/keyed.sh" "$changed/"
script=$changed/keyed.sh
program "$stop" "$lookup" 0
# change FROM TO NAME TEXT  FROM must be in one line of the generator.
change() {
    [ "$(grep -cF -e "$1" "$here/keyed_vectors.mkt")" = 1 ] || { echo "keyed-test.sh: changed generator near $1" >&2; exit 1; }
    sed "s/$1/$2/" "$here/keyed_vectors.mkt" > "$changed/keyed_vectors.mkt"
    refuse 1 "$4" "$3" "$tmp/export" "$tmp/program"
}
change 'at == 632' 'at == 631' schema "review the directory case inventory"
change '101, 108, 64, 48, 46, 48, 46, 50' '101, 108, 64, 48, 46, 48, 46, 51' schema "review the Rust directory vectors"
change 'b"cell"' 'b"call"' lookup "review the keyed lookup vectors"
echo "$tests refusals of keyed.sh passed"
