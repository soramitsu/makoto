#!/bin/sh
# Compile the trial worker and its separate command planner with the seed.
set -eu
[ "$#" -eq 2 ] || [ "$#" -eq 3 ] || exit 2
root=$(CDPATH='' cd "$(dirname "$0")/../../.." && pwd -P)
seed=$1 out=$2
if [ -e "$out" ] || [ -L "$out" ]; then
    echo "refusing to replace $out" >&2
    exit 1
fi
example=$root/crates/makoto-learn/examples/minimize_big
learn=$root/selfhost/learn
mode=${3:-case}
case $mode in
    candidate-tests)
        entry=$learn/big/candidate_tests.mkt
        standard='bytes utf8 decimal json json_string json_value json_text signed_decimal big_bits' ;;
    inspect|inspect-tests)
        entry=$learn/inspect/main.mkt
        standard='bytes utf8 decimal json json_string json_value byte_index json_text json_object little_endian hex byte_writer json_order fs' ;;
    case|tests)
        entry=$example.mkt
        standard='binary64 bytes decimal' ;;
    plan|plan-tests)
        entry=$example/plan.mkt
        standard='binary64 bytes decimal fs csv byte_index big_endian statistics' ;;
    *) exit 2 ;;
esac
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-big.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cp "$entry" "$tmp/main.mkt"
if [ "$mode" = inspect-tests ]; then
    cat "$learn/inspect/tests.mkt" >> "$tmp/main.mkt"
fi
modules=$(sed -n 's/^mod \([a-z_][a-z_0-9]*\);$/\1/p' "$tmp/main.mkt")
for name in $modules; do
    case $name in
        observations) file=$learn/inspect/observations.mkt ;;
        real) file=$learn/real.mkt ;;
        score|families|legacy) file=$example/$name.mkt ;;
        *) file=$learn/big/$name.mkt ;;
    esac
    cp "$file" "$tmp/"
done
# signed_decimal imports the packaged std::bigint and its companions.
if [ "$mode" = candidate-tests ]; then
    for suffix in .mkt .spec.mkt .proof.mkt; do
        cp "$root/std/bigint/src/bigint$suffix" "$tmp/__std_bigint$suffix"
    done
    { echo 'mod __std_bigint;'; cat "$entry"; } > "$tmp/main.mkt"
    modules="__std_bigint $modules"
fi
# shellcheck disable=SC2086
sh "$root/selfhost/maintainer/reference-input.sh" "$tmp/main.mkt" "$tmp/src" \
    $standard -- $modules > "$tmp/input"
"$seed" < "$tmp/input" > "$tmp/driver.c"
case $mode in *tests) set -- -DMAKOTO_TEST ;; *) set -- ;; esac
if [ "${SANITIZE:-0}" = 1 ]; then
    set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
fi
"${CC:-cc}" -O2 -std=c11 -fwrapv -fno-strict-aliasing -Werror=return-type \
    -Werror=incompatible-pointer-types "$@" "$tmp/driver.c" -o "$out"
