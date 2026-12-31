#!/bin/sh
# Check the package adapter with the pinned tools. The last case also
# needs the isolated compiler exercise for optional fixed arrays.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
host=$here/../../..
MAKOTO_TOOLS=${1:-$host/../target/toolchain}
export MAKOTO_TOOLS
seed=$MAKOTO_TOOLS/makoto-seed
checked=$MAKOTO_TOOLS/makoto-checked
resolver=$MAKOTO_TOOLS/makoto-package
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-records.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
unset MAKOTO_MEMORY_CHECKED
MEMORY_PARTS=$tmp/parts
export MEMORY_PARTS
sh "$here/build.sh" "$seed" "$MEMORY_PARTS"

# Reference digests cover all JSON fields including the serialized
# dictionary and all three SHA-256 digests of little-endian input rows.
reference() {
    grep -Fq "{\"schema\":\"makoto-memory/1\",\"item\":\"tone::$2\",\"as\":\"tone::preview\",\"selection\":\"static\",\"model\":" "$tmp/$1/learn.json"
    sed 's/^.*"selection":"static",/{/' "$tmp/$1/learn.json" > "$tmp/$1.json"
    if command -v sha256sum >/dev/null 2>&1; then
        actual=$(sha256sum < "$tmp/$1.json")
    else
        actual=$(shasum -a 256 < "$tmp/$1.json")
    fi
    [ "${actual%% *}" = "$3" ] || { echo "unexpected $1 report: $actual" >&2; exit 1; }
}
learn() {
    sh "$here/../learn.sh" "$tmp/$1" --item "tone::$2" --as "tone::$3" \
        --max-error 0 --samples "$4" --out "$tmp/$5"
}
reject() {
    rc=0
    learn "$@" > "$tmp/out" 2> "$tmp/err" || rc=$?
    test "$rc" -ne 0 && test ! -e "$tmp/$5" && test ! -s "$tmp/out" && test -s "$tmp/err"
}
for case_name in channels controls; do
    mkdir -p "$tmp/$case_name/src"
    cp "$here/cases/Kamotsu.toml" "$tmp/$case_name/"
    cp "$here/cases/$case_name.mkt" "$tmp/$case_name/src/tone.mkt"
    cp "$here/cases/$case_name.spec.mkt" "$tmp/$case_name/src/tone.spec.mkt"
done
learn channels channel preview 128 channel
reference channel channel a79a3acb44cc4d081ec4d80672b1330faed8c9bc0eaa364f0ce321c69e094fba
grep -Fxq '    r.channels[16]' "$tmp/channel/src/tone.mkt"
learn channels history preview 128 history
reference history history 4410a476c818f30c1cae58f687acf2f0370300d221a7d047c42231302c7bff69
cmp "$tmp/channels/src/tone.mkt" "$here/cases/channels.mkt"
learn controls combine alternate 128 combined
grep -Fq '"active_features":["index","values[1]","keep"]' "$tmp/combined/learn.json"
grep -Fxq '    if keep { (index & (!values[1])) } else { index }' "$tmp/combined/src/tone.mkt"
# The fit still succeeds, but an unrelated companion example fails.
cp -R "$tmp/controls" "$tmp/bad-example"
sed 's/forbids 1;/forbids 0;/' "$here/cases/controls.spec.mkt" > "$tmp/bad-example/src/tone.spec.mkt"
reject bad-example combine alternate 128 contradicted
grep -Fxq 'Makoto runtime check failed' "$tmp/err"
# Never execute a package entry point or resolve paths relative to a copy.
cp -R "$tmp/channels" "$tmp/binary"
echo 'fn main() -> u8 { 7 }' > "$tmp/binary/src/main.mkt"
reject binary channel preview 128 main
grep -q 'library without src/main.mkt' "$tmp/err"
cp -R "$tmp/channels" "$tmp/dependent"
printf '\n[dependencies]\nshared = { path = "../shared" }\n' >> "$tmp/dependent/Kamotsu.toml"
reject dependent channel preview 128 relocated
grep -q 'standalone library without dependencies' "$tmp/err"
reject controls spike preview 128 missed
grep -Fxq 'wide record random_holdout row 0: teacher 1, model 0, emitted 0' "$tmp/err"
reject channels channel wrong 128 mismatch
reject channels limited preview 128 precondition
reject controls dependent preview 128 indirect
grep -q 'matching, unrestricted' "$tmp/err"
reject channels channel preview 65537 over
reject channels channel preview 1 under
reject channels channel channel 128 same
if learn channels channel preview 128 history 2> "$tmp/err"; then exit 1; fi
reference history history 4410a476c818f30c1cae58f687acf2f0370300d221a7d047c42231302c7bff69

# A stale target must fail even if the model agrees with the teacher.
"$resolver" source "$tmp/channels" > "$tmp/channels.in"
"$MEMORY_PARTS/link" join tone history preview "$MEMORY_PARTS/runner" < "$tmp/channels.in" > "$tmp/check.in"
"$checked" < "$tmp/check.in" > "$tmp/check.c"
compile() {
    if [ "${SANITIZE:-0}" = 1 ]; then set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all; fi
    "${CC:-cc}" -std=c11 -O0 -fwrapv -fno-strict-aliasing -Werror=return-type \
        -Werror=incompatible-pointer-types "$@" "$tmp/check.c" -o "$tmp/probe"
}
compile -DMAKOTO_TEST
"$tmp/probe"
compile
if "$tmp/probe" validate 128 > "$tmp/out" 2> "$tmp/err"; then exit 1; fi
test ! -s "$tmp/out"
grep -q '^wide record training row ' "$tmp/err"

# The stock compiler must not be substituted for the development
# compiler or vice versa. Both check the same locked source.
mkdir "$tmp/reading-input"
cp -R "$here/cases/src" "$here/cases/Kamotsu.toml" "$tmp/reading-input/"
"$resolver" lock "$tmp/reading-input" > "$tmp/input.lock"
"$resolver" locked "$tmp/reading-input" "$tmp/input.lock" > "$tmp/input"
if "$checked" < "$tmp/input" > "$tmp/original.c" 2> "$tmp/err"; then
    echo 'The pinned compiler supports the fixture. Review the private array extension.' >&2
    exit 1
fi
grep -q 'unsupported or invalid' "$tmp/err"
if [ -n "${MEMORY_ARRAY_TOOLS:-}" ]; then
    MAKOTO_MEMORY_CHECKED=$MEMORY_ARRAY_TOOLS/checked
else
    sh "$host/maintainer/array-options/build.sh" "$seed" "$tmp/arrays" check
    MAKOTO_MEMORY_CHECKED=$tmp/arrays/checked
fi
export MAKOTO_MEMORY_CHECKED
learn reading-input exact preview 512 reading
reference reading exact bb8743e48132de7d204f6763a5a7f4d627b6809fc6911a51ded617cfc6857425
cmp "$tmp/reading-input/src/tone.spec.mkt" "$tmp/reading/src/tone.spec.mkt"
cmp "$here/cases/Kamotsu.toml" "$tmp/reading/Kamotsu.toml"
grep -Fxq '    r.signal.level' "$tmp/reading/src/tone.mkt"
"$resolver" locked "$tmp/reading-input" "$tmp/input.lock" > "$tmp/after"
cmp "$tmp/input" "$tmp/after"
cp -R "$tmp/reading-input" "$tmp/array"
cat "$here/cases/payload.mkt" >> "$tmp/array/src/tone.mkt"
cat "$here/cases/payload.spec.mkt" >> "$tmp/array/src/tone.spec.mkt"
learn array payload projected 512 payload
grep -Fq '"active_columns":[26,28],"active_features":["r.history.present","r.history.value[1]"]' "$tmp/payload/learn.json"
cmp "$tmp/array/src/tone.spec.mkt" "$tmp/payload/src/tone.spec.mkt"
echo 'Wide record memories matched the three reference reports and all 14,592 rows.'
