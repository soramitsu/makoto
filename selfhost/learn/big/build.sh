#!/bin/sh
# Compile the trial worker, planner, inspectors, live search or tests.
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
    checked-tests)
        entry=$learn/big/checked_candidate_tests.mkt
        standard='bytes utf8 decimal json json_string json_value json_text signed_decimal big_bits' ;;
    trace|trace-tests)
        entry=$learn/inspect/main.mkt
        standard="$json fs" ;;
    layout)
        entry=$learn/big/layout.mkt
        standard='bytes hex little_endian utf8 json byte_writer' ;;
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
fixture=$root/examples/learn-minimize/scaling/big/layout
if [ "$mode" = search-tests ]; then
    { printf 'mod sample;\n'; cat "$entry"; } > "$tmp/main.mkt"
else
    cp "$entry" "$tmp/main.mkt"
fi
if [ "$mode" = trace-tests ]; then
    cat "$learn/inspect/tests.mkt" >> "$tmp/main.mkt"
fi
modules=$(sed -n 's/^mod \([a-z_][a-z_0-9]*\);$/\1/p' "$tmp/main.mkt")
for name in $modules; do
    case $mode:$name in
        layout*:lex|layout*:tokens|layout*:number|layout*:emit|layout*:modules|layout*:symbols)
            file=$root/selfhost/src/$name.mkt
            cp "$root/selfhost/src/$name.spec.mkt" "$tmp/" ;;
        trace*:observations) file=$learn/inspect/observations.mkt ;;
        search*:journal) file=$learn/big/journal.mkt ;;
        *:journal) file=$learn/big/count.mkt ;;
        search*:score) file=$learn/big/lesson.mkt ;;
        search-tests:sample)
            file=$fixture/sample.mkt
            cp "$fixture/sample.spec.mkt" "$tmp/" ;;
        search*:cost)
            file=$root/examples/learn-bigint/src/cost.mkt
            cp "$root/examples/learn-bigint/src/cost.spec.mkt" "$tmp/" ;;
        search*:calibration)
            file=$root/examples/learn-minimize/src/calibration.mkt
            cp "$root/examples/learn-minimize/src/calibration.spec.mkt" "$tmp/" ;;
        search*:meter)
            file=$root/examples/learn-general/src/meter.mkt
            cp "$root/examples/learn-general/src/meter.spec.mkt" "$tmp/" ;;
        search*:samples)
            file=$root/examples/learn-shapes/src/samples.mkt
            cp "$root/examples/learn-shapes/src/samples.spec.mkt" "$tmp/" ;;
        search*:pixels)
            file=$root/examples/metal-map/src/pixels.mkt
            cp "$root/examples/metal-map/src/pixels.spec.mkt" "$tmp/" ;;
        search*:codec)
            file=$root/examples/codec/src/codec.mkt
            cp "$root/examples/codec/src/codec.spec.mkt" "$root/examples/codec/src/codec.proof.mkt" "$tmp/" ;;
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
        # These modules are self-contained. Hash the frozen files
        # before expansion, keeping existing cost::loss histories usable.
        objectives='cost calibration meter pixels codec samples'
        set -- cost::loss cost::distance calibration::alignment calibration::level \
            meter::score pixels::opaque codec::decode samples::energy
        if [ "$mode" = search-tests ]; then
            objectives="$objectives sample"
            set -- "$@" sample::read sample::last
        fi
        for name in $objectives; do
            cat "$tmp/$name.mkt" "$tmp/$name.spec.mkt" > "$tmp/objective"
            if [ -f "$tmp/$name.proof.mkt" ]; then
                cat "$tmp/$name.proof.mkt" >> "$tmp/objective"
            fi
            if command -v sha256sum >/dev/null 2>&1; then
                digest=$(sha256sum < "$tmp/objective")
            else
                digest=$(shasum -a 256 < "$tmp/objective")
            fi
            printf '\nfn %s_digest(out: &mut Vec<u8>) -> bool uses alloc { std::bytes::append(&mut out,b"%s") }\n' \
                "$name" "${digest%% *}" >> "$tmp/score.mkt"
        done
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
        sh "$learn/big/build.sh" "$seed" "$tmp/layout" layout
        # shellcheck disable=SC2086
        sh "$root/selfhost/input.sh" "$tmp" $objectives > "$tmp/objectives"
        "$tmp/layout" "$@" < "$tmp/objectives" >> "$tmp/score.mkt"
        if [ "$mode" = search-tests ]; then
            cat "$fixture/checks.mkt" >> "$tmp/score.mkt"
        fi ;;
esac
# signed_decimal imports the packaged std::bigint and its companions.
if [ "$mode" = checked-tests ]; then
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
