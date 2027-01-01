#!/bin/sh
# Recompute the large integer answers checked by command_check.sh large private.
# Also exercise a private teacher whose precondition is part of its definition.
set -eu
[ "$#" = 2 ] || { echo 'usage: answers_check.sh SEED KAMOTSU' >&2; exit 2; }
absolute() { case "$1" in /*) printf '%s\n' "$1" ;; *) printf '%s\n' "$PWD/$1" ;; esac; }
seed=$(absolute "$1")
driver=$(absolute "$2")
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/learn-answers.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
mkdir "$tmp/home" "$tmp/work"
export LC_ALL=C HOME="$tmp/home" TMPDIR="$tmp/work" XDG_CACHE_HOME="$tmp/cache" ELAN_HOME="$tmp/no-elan"
export OPTIMIZE=${OPTIMIZE:--O0}
cd "$here/../../.."
sh toolchain/build-tool.sh "$seed" "$here/answers_test.mkt" "$tmp/check" --host \
    --std 'binary64 byte_index byte_writer bytes decimal directory file_args file_buffer file_snapshot float_shortest fs hex json json_string little_endian path sha256 unicode utf8' -- \
    toolchain/base/diag toolchain/certify/cert_text toolchain/certify/cert_value \
    toolchain/certify/cert_number toolchain/certify/cert_json toolchain/learn/exact/lex_inputs_test toolchain/learn/training/ltrain_messages
cd "$tmp"
for group in large private; do
    mkdir "$group"
    awk -v to="$group" -f "$here/recorded.awk" "$here/recorded/$group.txt"
done
for name in affine distance jump private half residue; do
    case "$name" in
        affine) group=large; set -- 00 04 05 ;;
        distance|jump) group=large; set -- 00 01 ;;
        private) group=private; set -- 00 02 03 ;;
        half) group=private; set -- 00 ;;
        residue) group=private; set -- 01 ;;
    esac
    runs=$group/$name-json/.runs
    fit=$runs/$1
    ./check "$name" "$fit/stdout" "$fit/want/learn.json" "$runs/${2:-00}/stdout" "$runs/${3:-00}/stdout" ||
        { echo "wrong recorded answer for $name" >&2; exit 1; }
    echo "$name answers passed"
done
[ "$(grep -c 'requires x > 5' private/half-json/.runs/00/want/src/cost.spec.mkt)" = 2 ]
mkdir limited limited/src
cp private/private-json/pkg/Kamotsu.toml limited/
echo 'fn calculate(x: BigInt) -> BigInt requires x >= 5 { 3 * x + 1 }' > limited/src/cost.mkt
"$driver" --package "$tmp/limited" --message-format json learn --item cost::calculate --out "$tmp/learned" > events ||
    { tail -4 events >&2; exit 1; }
./check limited events learned/learn.json
grep -Fq 'requires x >= 5' learned/src/cost.spec.mkt
echo 'Private precondition passed'
