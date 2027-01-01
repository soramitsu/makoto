#!/bin/sh
# Compile the trial worker, planner, inspectors, live search or tests.
set -eu
if [ "${3:-}" = search-locked ]; then
    [ "$#" -eq 6 ] || [ "$#" -eq 7 ] || exit 2
else
    [ "$#" -ge 2 ] && [ "$#" -le 4 ] || exit 2
fi
root=$(CDPATH='' cd "$(dirname "$0")/../../.." && pwd -P)
seed=$1 out=$2
if [ -e "$out" ] || [ -L "$out" ]; then
    echo "refusing to replace $out" >&2
    exit 1
fi
example=$root/crates/makoto-learn/examples/minimize_big
learn=$root/toolchain/learn
mode=${3:-case}
json='bytes byte_index decimal hex little_endian utf8 json json_string json_text json_value json_object byte_writer json_order'
case $mode in
    case|tests)
        entry=$example.mkt
        standard='binary64 bytes decimal' ;;
    box-tests)
        entry=$learn/big/box_tests.mkt
        standard='bytes' ;;
    fixed-tests)
        entry=$learn/big/fixed_tests.mkt
        standard="$json binary64" ;;
    replay-tests)
        entry=$learn/big/replay.mkt
        standard="$json" ;;
    checkpoint-cases)
        entry=$learn/big/checkpoint_cases.mkt
        standard="$json fs" ;;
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
        standard='bytes hex little_endian utf8 json byte_writer sha256 fs' ;;
    search|search-basic|search-locked|search-tests)
        entry=$learn/big/search.mkt
        standard="$json sha256 file_buffer file_snapshot path fs makoto_digest binary64" ;;
    plan|plan-tests)
        entry=$example/plan.mkt
        standard='binary64 bytes decimal fs csv byte_index big_endian statistics' ;;
    *) exit 2 ;;
esac
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-big.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fixture=$root/examples/learn-minimize/scaling/big/layout
compiler=$seed
sources=$root/toolchain/src
stage=${4:-}
isolate=false
case $mode in
    search-basic) stage=$root/toolchain ;;
    search-locked)
        # Validate the exact stream that the linker will read. Do not
        # reopen the original package after checking its source lock.
        package=${MAKOTO_PACKAGE:-$root/target/toolchain/makoto-package}
        compiler=${MAKOTO_CHECKED:-$root/target/toolchain/makoto-checked}
        "$package" locked "$4" "$5" > "$tmp/frame"
        "$seed" < "$tmp/frame" > /dev/null
        shift 5
        if [ "$#" -eq 2 ]; then isolate=true; fi ;;
    layout|search|search-tests)
        if [ -z "$stage" ]; then
            stage=$tmp/development
            action=compile
            if [ "$mode" = layout ]; then action=sources; fi
            sh "$root/toolchain/maintainer/signed-bytes/build.sh" "$seed" "$stage" "$action"
        fi
        sources=$stage/src ;;
esac
if [ "$mode" = search ] || [ "$mode" = search-tests ]; then
    compiler=$stage/compiler
    {
        if [ "$mode" = search-tests ]; then printf 'mod sample;\n'; fi
        printf 'mod window;\n'
        cat "$entry"
    } > "$tmp/main.mkt"
elif [ "$mode" = search-locked ]; then
    # Replace the example modules with the ones in the locked library.
    sed '/^mod cost;$/,/^mod estimate;$/d' "$entry" > "$tmp/main.mkt"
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
            file=$sources/$name.mkt
            cp "$sources/$name.spec.mkt" "$tmp/" ;;
        trace*:observations) file=$learn/inspect/observations.mkt ;;
        search*:journal) file=$learn/big/journal.mkt ;;
        *:journal) file=$learn/big/count.mkt ;;
        search*:score) file=$learn/big/lesson.mkt ;;
        # The linked objective owns history, and the exact solver owns
        # line and pool. Give the three fixed-width modules local names.
        *:fixed_history|*:fixed_line|*:fixed_pool|*:point|*:blocks|*:regions|*:schedule|*:early|*:later|*:projection|*:minimize|fixed-tests:probe_cost)
            sed 's/history::/fixed_history::/g; s/line::/fixed_line::/g' \
                "$learn/${name#fixed_}.mkt" > "$tmp/$name.mkt"
            continue ;;
        search-tests:sample)
            file=$fixture/sample.mkt
            cp "$fixture/sample.spec.mkt" "$tmp/" ;;
        search*:estimate)
            file=$root/examples/learn-minimize/guides/estimate.mkt
            cp "$root/examples/learn-minimize/guides/estimate.spec.mkt" "$tmp/" ;;
        search*:cost)
            file=$root/examples/learn-bigint/src/cost.mkt
            cp "$root/examples/learn-bigint/src/cost.spec.mkt" "$tmp/" ;;
        search*:calibration)
            file=$root/examples/learn-minimize/src/calibration.mkt
            cp "$root/examples/learn-minimize/src/calibration.spec.mkt" "$tmp/" ;;
        search*:meter)
            file=$root/examples/learn-general/src/meter.mkt
            cp "$root/examples/learn-general/src/meter.spec.mkt" "$tmp/" ;;
        search*:samples|search*:network)
            file=$root/examples/learn-shapes/src/$name.mkt
            cp "$root/examples/learn-shapes/src/$name.spec.mkt" "$tmp/" ;;
        search*:window|search*:history)
            file=$root/examples/learn-recursive/src/$name.mkt
            cp "$root/examples/learn-recursive/src/$name.spec.mkt" "$tmp/" ;;
        search*:pixels)
            file=$root/examples/metal-map/src/pixels.mkt
            cp "$root/examples/metal-map/src/pixels.spec.mkt" "$tmp/" ;;
        search*:codec)
            file=$root/examples/codec/src/codec.mkt
            cp "$root/examples/codec/src/codec.spec.mkt" "$root/examples/codec/src/codec.proof.mkt" "$tmp/" ;;
        box-tests:score) file=$learn/big/box_score.mkt ;;
        fixed-tests:score) file=$learn/big/fixed_score.mkt ;;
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
        if [ "$isolate" = true ]; then
            # Only the locked guide uses a local socket pair. Propagate
            # the seed's stream effect through its callers in this build.
            for name in main score session run joint newton planes motion wander; do
                sed -E -e '/^pub fn (predict|estimate_row|consult)\(/s/uses alloc \{/uses alloc, net {/' \
                    -e '/table: &score::Inputs, start:/s/uses alloc \{/uses alloc, net {/' \
                    -e 's/(uses [a-z, ]*io, fs, rand(, time)?) \{/\1, net {/' \
                    "$tmp/$name.mkt" > "$tmp/with-channel"
                mv "$tmp/with-channel" "$tmp/$name.mkt"
            done
            cat "$learn/big/isolated.mkt" >> "$tmp/score.mkt"
        else
            printf '\nfn prediction(s: &mut Source, a: &Source, x: &[BigInt]) -> Option<BigInt> uses alloc { evaluate(&a,&x) }\npub fn disconnect(s: &mut Source) {}\n' >> "$tmp/score.mkt"
        fi ;;
esac
case $mode in
    search-locked) ;;
    search*)
        # These modules are self-contained. Hash the frozen files
        # before expansion, keeping existing cost::loss histories usable.
        objectives='cost calibration meter pixels codec samples network history'
        set -- cost::loss cost::distance calibration::alignment calibration::level \
            meter::score pixels::opaque codec::decode samples::energy network::influence history::score
        if [ "$mode" != search-basic ]; then
            objectives="$objectives window"
            set -- "$@" window::drift
            cat "$learn/big/signed.mkt" >> "$tmp/score.mkt"
        fi
        if [ "$mode" = search-tests ]; then
            objectives="$objectives sample"
            set -- "$@" sample::read sample::last sample::second sample::twice
            cat "$learn/big/model_tests.mkt" >> "$tmp/main.mkt"
        fi
        set -- "$@" --guides estimate::alignment estimate::high estimate::second samples::preview network::preview history::preview
        if [ "$mode" != search-basic ]; then set -- "$@" window::preview; fi
        if [ "$mode" = search-tests ]; then
            set -- "$@" sample::outline sample::owned sample::direct sample::hidden sample::length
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
        sh "$learn/big/build.sh" "$seed" "$tmp/layout" layout "$stage"
        # Build both halves from the frozen module whose digest we saved.
        # The finite encoder admits at most eight readings per history.
        mkdir "$tmp/original"
        mv "$tmp/history.mkt" "$tmp/history.spec.mkt" "$tmp/original/"
        printf 'mod history;\nfn main() {}\n' > "$tmp/original/main.mkt"
        sh "$root/toolchain/input.sh" "$tmp/original" history > "$tmp/links"
        "$tmp/layout" --link-body < "$tmp/links" > "$tmp/history.mkt"
        "$tmp/layout" --link-spec < "$tmp/links" > "$tmp/history.spec.mkt"
        # shellcheck disable=SC2086
        sh "$root/toolchain/input.sh" "$tmp" $objectives estimate > "$tmp/objectives"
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
sh "$root/toolchain/maintainer/reference-input.sh" "$tmp/main.mkt" "$tmp/src" \
    $standard -- $modules > "$tmp/input"
if [ "$mode" = search-locked ]; then
    sh "$learn/big/build.sh" "$seed" "$tmp/layout" layout "$root/toolchain"
    "$tmp/layout" --locked "$tmp/input" "$@" < "$tmp/frame" > "$tmp/linked"
    mv "$tmp/linked" "$tmp/input"
fi
"$compiler" < "$tmp/input" > "$tmp/driver.c"
case $mode in *tests) set -- -DMAKOTO_TEST ;; *) set -- ;; esac
driver=$tmp/driver.c
case $mode in
    search*|checkpoint-cases)
        if [ "$isolate" = true ]; then
            sh "$learn/big/bind.sh" "$driver" "$tmp/bound.c" --guide
        else
            sh "$learn/big/bind.sh" "$driver" "$tmp/bound.c"
        fi
        driver=$tmp/bound.c
        set -- "$@" -I "$learn/big" ;;
esac
if [ "${SANITIZE:-0}" = 1 ]; then
    set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
fi
"${CC:-cc}" -O2 -std=c11 -fwrapv -fno-strict-aliasing -Werror=return-type \
    -Werror=incompatible-pointer-types "$@" "$driver" -o "$out"
