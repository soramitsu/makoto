#!/bin/sh
# Compile the trial worker, planner, inspector, live search or tests.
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
json='bytes byte_index decimal hex little_endian utf8 json json_string json_text json_value json_object byte_writer json_order'
case $mode in
    case|tests)
        entry=$example.mkt
        standard='binary64 bytes decimal' ;;
    replay-tests)
        entry=$learn/big/replay.mkt
        standard="$json" ;;
    inspect)
        entry=$learn/big/inspect.mkt
        standard="$json fs" ;;
    search|search-tests)
        entry=$learn/big/search.mkt
        standard="$json sha256 file_buffer file_snapshot path fs makoto_digest" ;;
    plan|plan-tests)
        entry=$example/plan.mkt
        standard='binary64 bytes decimal fs csv byte_index big_endian statistics' ;;
    *) exit 2 ;;
esac
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-big.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cp "$entry" "$tmp/main.mkt"
modules=$(sed -n 's/^mod \([a-z_][a-z_0-9]*\);$/\1/p' "$tmp/main.mkt")
for name in $modules; do
    case $mode:$name in
        search*:journal) file=$learn/big/journal.mkt ;;
        *:journal) file=$learn/big/count.mkt ;;
        search*:score) file=$learn/big/lesson.mkt ;;
        search*:cost)
            file=$root/examples/learn-bigint/src/cost.mkt
            cp "$root/examples/learn-bigint/src/cost.spec.mkt" "$tmp/" ;;
        replay-tests:score) file=$learn/big/replay_score.mkt ;;
        *:real) file=$learn/real.mkt ;;
        *:score|*:families|*:legacy) file=$example/$name.mkt ;;
        *) file=$learn/big/$name.mkt ;;
    esac
    cp "$file" "$tmp/$name.mkt"
    # Only the session links a recorder. Propagate its extra effects
    # through the search functions that can call the objective, keeping
    # filesystem and random access out of the benchmark and replay builds.
    case $mode:$name in
        search*:run|search*:joint|search*:newton|search*:planes|search*:motion|search*:wander)
            sed 's/uses alloc, time, io/uses alloc, time, io, fs, rand/' "$file" > "$tmp/$name.mkt" ;;
    esac
    # These module-local tests exercise private search state with the
    # benchmark objective. The replay tests link a different score module.
    case $mode:$name in
        tests:run|tests:motion|tests:joint)
            printf '\n' >> "$tmp/$name.mkt"
            cat "$example/$name.tests.mkt" >> "$tmp/$name.mkt" ;;
    esac
done
case $mode in
    search*)
        # Bind the identity to the frozen objective and its constants.
        # This example has no imported modules in its objective closure.
        cat "$tmp/cost.mkt" "$tmp/cost.spec.mkt" > "$tmp/objective"
        # The seed accepts wide typed literals in expressions, but not
        # as named constants. Expand the three constants in both files.
        # Substitute CENTER_SIGNED before its prefix CENTER.
        sed -nE 's/^pub const (CENTER_SIGNED|CENTER|FLOOR): (BigInt|BigUint) = ([0-9]+);$/s@\1@\3\2@g/p' \
            "$tmp/cost.spec.mkt" | LC_ALL=C sort -r > "$tmp/constants"
        [ "$(wc -l < "$tmp/constants")" -eq 3 ]
        for ext in mkt spec.mkt; do
            sed -e '/^pub const CENTER_SIGNED:/d' -e '/^pub const CENTER:/d' -e '/^pub const FLOOR:/d' \
                -f "$tmp/constants" "$tmp/cost.$ext" > "$tmp/expanded"
            mv "$tmp/expanded" "$tmp/cost.$ext"
        done
        if command -v sha256sum >/dev/null 2>&1; then
            digest=$(sha256sum < "$tmp/objective")
        else
            digest=$(shasum -a 256 < "$tmp/objective")
        fi
        printf '\npub fn digest(out: &mut Vec<u8>) -> bool uses alloc { std::bytes::append(&mut out,b"%s") }\n' \
            "${digest%% *}" >> "$tmp/score.mkt" ;;
esac
# shellcheck disable=SC2086
sh "$root/selfhost/maintainer/reference-input.sh" "$tmp/main.mkt" "$tmp/src" \
    $standard -- $modules > "$tmp/input"
"$seed" < "$tmp/input" > "$tmp/driver.c"
case $mode in *tests) set -- -DMAKOTO_TEST ;; *) set -- ;; esac
driver=$tmp/driver.c
case $mode in
    search*)
        sh "$learn/big/bind.sh" "$driver" "$tmp/bound.c"
        driver=$tmp/bound.c
        set -- "$@" -I "$learn/big" ;;
esac
if [ "${SANITIZE:-0}" = 1 ]; then
    set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
fi
"${CC:-cc}" -O2 -std=c11 -fwrapv -fno-strict-aliasing -Werror=return-type \
    -Werror=incompatible-pointer-types "$@" "$driver" -o "$out"
