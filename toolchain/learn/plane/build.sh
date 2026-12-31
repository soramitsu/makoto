#!/bin/sh
# Build one part of the learners for functions of a few small inputs.
# build.sh SEED NEW_FILE link|exam-input|FAMILY-rows|FAMILY-learn-input|general-digests|general-lookup|general-messages
# build.sh SEED NEW_FILE general-measure|general-fit|general-identity|learn-publish [NEW_TESTS]
# FAMILY is general, conic, radial or geometry. The input parts are framed source
# that `link` joins to a package.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../.." && pwd -P)
seed=${1:?expected the self-hosted Makoto seed}
output=${2:?expected a new file path}
part=${3:?expected a part name}
if [ -e "$output" ] || [ -L "$output" ]; then
    echo "refusing to replace $output" >&2
    exit 1
fi
flags=-O2
standard=''
extra=''
cousins=''
case $part in
    general-identity)
        exec sh "$here/../identity/build.sh" "$seed" "$output" ${4:+"$4"} ;;
    learn-publish)
        if [ "$#" -eq 4 ]; then set -- --tests "$4"; else set --; fi
        exec sh "$root/toolchain/build-tool.sh" "$seed" "$here/publish.mkt" "$output" "$@" \
            --std "bytes little_endian path fs directory file_args decimal byte_index" --host ;;
    general-measure|general-fit)
        exec sh "$here/../dynamic/build.sh" "--${part#general-}" "$seed" "$output" ${4:+"$4"} ;;
    general-messages)
        if [ "$#" -eq 4 ]; then set -- --tests "$4"; else set --; fi
        exec sh "$root/toolchain/build-tool.sh" "$seed" "$here/../general/messages.mkt" "$output" "$@" \
            --std "bytes decimal json sha256 byte_writer little_endian hex json_value json_string utf8 json_text file_args file_buffer file_snapshot path fs" ;;
    general-lookup)
        if [ "$#" -eq 4 ]; then set -- --tests "$4"; else set --; fi
        lookup=$here/../lookup
        exec sh "$root/toolchain/build-tool.sh" "$seed" "$lookup/learn.mkt" "$output" "$@" \
            --std "bytes decimal json sha256 byte_writer little_endian hex json_value json_string utf8 json_text file_args file_buffer file_snapshot path fs binary64 statistics" \
            -- "$root/toolchain/src/lex" "$root/toolchain/src/tokens" \
            "$lookup/bind" "$lookup/guard" "$lookup/stride" "$lookup/panel" ;;
    link) entry=$here/link.mkt; standard='bytes little_endian byte_writer fs decimal json hex' ;;
    exam-input) entry=$here/exam.mkt ;;
    conic-rows) entry=$here/rows.mkt; standard='decimal integer bytes'; extra=curve ;;
    radial-rows) entry=$here/rows.mkt; standard='decimal integer bytes'; extra='draw rings' ;;
    general-rows) entry=$here/rows.mkt; standard='decimal integer bytes' ;;
    general-digests)
        entry=$here/../general/digests.mkt
        standard='bytes decimal little_endian sha256 file_buffer file_snapshot' ;;
    geometry-rows) entry=$here/rows.mkt; standard='decimal integer bytes'; extra='heap forms tree' ;;
    conic-learn-input) entry=$here/../conic/learn.mkt ;;
    radial-learn-input|geometry-learn-input)
        entry=$here/../${part%%-*}/learn.mkt
        standard='binary64 float_parse bytes decimal json hex little_endian byte_writer float_shortest fs' ;;
    general-learn-input)
        entry=$here/../general/learn.mkt
        cousins='forms views'
        standard='binary64 float_parse bytes decimal json hex little_endian byte_writer float_shortest fs' ;;
    *) echo "unknown part $part" >&2; exit 2 ;;
esac
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-plane.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
mkdir "$tmp/all"
cp "$here/report.mkt" "$here/../real.mkt" "$here/../extrema/heap.mkt" \
    "$here/../general/model.mkt" "$here/../general/write.mkt" "$here/../general/distinct.mkt" \
    "$root/toolchain/src/lex.mkt" "$root/toolchain/src/tokens.mkt" "$tmp/all/"
case $part in *-rows|*-learn-input) cp "$here/../${part%%-*}"/*.mkt "$tmp/all/" ;; esac
# The probes of the general family come from the geometry one.
for name in $cousins; do cp "$here/../geometry/$name.mkt" "$tmp/all/"; done
# A family's table reader also needs the modules behind its fitter.
{ for name in $extra; do echo "mod $name;"; done; cat "$entry"; } > "$tmp/all/main_part.mkt"
modules=$(sed -n 's/^mod \([a-z_0-9]*\);$/\1/p' "$tmp/all/main_part.mkt")
# Both module lists are split on purpose.
sh "$root/toolchain/maintainer/reference-input.sh" "$tmp/all/main_part.mkt" "$tmp/src" \
    $standard -- $modules > "$tmp/input"
case $part in
    *-input)
        # A package may have modules with the same names, or its own copy of
        # a standard module.
        {
            echo 's/__std_/plane_std_/g'
            for name in $modules; do
                printf 's/^mod %s;$/mod plane_%s;/\n' "$name" "$name"
                printf 's/^\\(#[a-z]* \\)%s$/\\1plane_%s/\n' "$name" "$name"
                printf 's/^%s::/plane_%s::/\n' "$name" "$name"
                printf 's/\\([^A-Za-z0-9_:]\\)%s::/\\1plane_%s::/g\n' "$name" "$name"
            done
        } > "$tmp/names"
        sed -f "$tmp/names" "$tmp/input" > "$output"
        exit 0 ;;
esac
"$seed" < "$tmp/input" > "$tmp/driver.c"
if [ "${SANITIZE:-0}" = 1 ]; then
    flags="$flags -fsanitize=address,undefined -fno-sanitize-recover=all"
fi
"${CC:-cc}" -std=c11 $flags -Werror=return-type -Werror=incompatible-pointer-types \
    -fwrapv -fno-strict-aliasing "$tmp/driver.c" -o "$output"
