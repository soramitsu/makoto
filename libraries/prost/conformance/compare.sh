#!/bin/sh
# Compare prost with the reference in this directory and with protoc.
#   sh compare.sh
# BIN selects the Makoto tools. SANITIZE=1 adds AddressSanitizer and
# UndefinedBehaviorSanitizer.
set -eu
export LC_ALL=C
if [ "$#" -ne 0 ]; then
    echo "usage: $0" >&2
    exit 2
fi
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
bin=${BIN:-"$here/../../../target/toolchain"}
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-prost.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
digest() {
    if command -v sha256sum >/dev/null 2>&1; then sha256sum; else shasum -a 256; fi | cut -d ' ' -f 1
}
pinned() {
    if [ "$(digest < "$1")" != "$2" ]; then
        echo "${1##*/} has changed." >&2
        exit 1
    fi
}
compile() {
    source=$1
    output=$2
    shift 2
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" -std=c11 -O2 -Werror=return-type "$@" "$source" -o "$output"
}
"$bin/makoto-package" build "$here/reference" > "$work/reference.c"
compile "$work/reference.c" "$work/reference"

# The digests are those of the retired Python reference.
parts='varint push fields count encode packed utf8 zigzag'
while read -r part records answers; do
    "$work/reference" records "$part" > "$work/$part.records" 2> "$work/$part.count"
    pinned "$work/$part.records" "$records"
    "$work/reference" answers "$part" > "$work/$part.answers" 2> /dev/null
    pinned "$work/$part.answers" "$answers"
done <<'END'
varint 31d0b50b5b70e625b1ab30dafea47a99ea255a251ae8404bb94a2c42f0db1607 6c12bfd0fb3d7715ca6503ff8ec26d4baa55e86e99c161db6e5d6deb9d799aa5
push ed16c62d913da87a4088a38589e9c92c3704a6c8cd3ec991ec227004566f8054 473131ae04770fff02a2ee3cf4bb278a88ca4b96d9d673f61a248e2cd363700b
fields a0539fbf569d62d4001e9e9edc1cec3d0bef295769cbe448996a72f43bf02936 df34b0daa16a179c3709740ddc92752cbb8a53c4c78ea8a2eb5695f138017b7e
count 22e53dae961597c374f2bac04cdc0a41d7228b34315f5b4182cbf9d28598d3ab d2a44eb1549a929e0c512c119e90de4c400992849442f28a1be8d29adc0f1fa2
encode 3e0994d3c1d0c88f6705597612b3a98ab9cfe2ac86101e406432666f5d20d947 dc934745e761eb50000cf641a42b36693503f09b4aab2796574326e29efeb916
packed e7027dd4583532acd0609faa941ccddc875ddb841ee926a851cf6741cc91291e 985538003e54ad64c870beaf1a356958cd79b37e09f9e0f147cd15a6c275bdcf
utf8 2507fdfd21d26bdde17fd1d8d1ff4b0a95146f5d91abf44bb62e095132579b88 2b3826917c23bf4c01ceadc230e4b4f9d0aa93506d0ecf9edd021e70df2b1d0e
zigzag cb870925b51a26b7134227fd259b85bf3343562ddccdc5dc94649b30739d20a0 125c04c242513e4512d6af883cbe24463e31f9ee30f7ec2a8e3428d409947c31
END
gzip -dc "$here/cases/protoc.gz" > "$work/protoc"
pinned "$work/protoc" 4b33cfda6e84428ede4aeeaec446056cfd76629b5804440daa225c8fc10ad496
{ "$work/reference" protoc accepted; "$work/reference" protoc shown; } > "$work/expected" 2> "$work/protoc.count"
cmp "$work/protoc" "$work/expected"
echo "The C++ parser accepted or refused 13530 texts and read 200 messages like the reference."

for build in build build-checked; do
    "$bin/makoto-package" "$build" "$here" > "$work/driver.c"
    compile "$work/driver.c" "$work/driver"
    for part in $parts; do
        "$work/driver" < "$work/$part.records" > "$work/results"
        cmp "$work/$part.answers" "$work/results"
        echo "$build matched the reference on $(cat "$work/$part.count") $part cases"
    done
    # A record that ends early gets status 99.
    printf '\001\000\000\000\000\002\010' | "$work/driver" > "$work/results"
    printf '\143\000\000\000\000' | cmp - "$work/results"
done
# Run the linked tests and examples in a test build of the last program. The
# compiler omits an example that it cannot run and leaves a mark in the C code.
compile "$work/driver.c" "$work/tests" -DMAKOTO_TEST
"$work/tests" < /dev/null
"$bin/makoto-package" source "$here" > "$work/source.mkt"
tests=$(grep -c '^#\[test\]' "$work/source.mkt" || :)
examples=$(grep -c '^example ' "$work/source.mkt" || :)
omitted=$(grep -c '^#error unsupported Makoto example' "$work/driver.c" || :)
echo "$tests tests and $((examples - omitted)) examples held, $omitted examples omitted."
