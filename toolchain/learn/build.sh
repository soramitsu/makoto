#!/bin/sh
# Build the checked-out example or a paired comparison with the pre-region
# policy. Keep the two states and their observation histories independent.
set -eu
root=$(CDPATH='' cd "$(dirname "$0")/../.." && pwd -P)
learn=$root/toolchain/learn
example=$root/crates/makoto-learn/examples
scale=$root/examples/learn-minimize/scaling
seed=${1:?expected the self-hosted Makoto seed}
output=${2:?expected a new executable path}
mode=${3:-current}
if [ -e "$output" ] || [ -L "$output" ]; then
    echo "refusing to replace $output" >&2
    exit 1
fi
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-learn.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
modules='real point history line blocks regions schedule early later projection minimize'
for name in $modules; do cp "$learn/$name.mkt" "$tmp/"; done
flags=-O2
standard=binary64
case $mode in
    current|previous|example-tests)
        cp "$example/minimize.mkt" "$tmp/main.mkt"
        cp "$example/minimize/ranges.mkt" "$example/minimize/landscapes.mkt" "$tmp/"
        modules="$modules ranges landscapes"
        if [ "$mode" = previous ]; then
            cp "$scale/regions/previous.mkt" "$tmp/regions.mkt"
        fi
        if [ "$mode" = example-tests ]; then flags='-O2 -DMAKOTO_TEST'; fi ;;
    tests|recovery-tests)
        flags='-O2 -DMAKOTO_TEST'
        if [ "$mode" = tests ]; then
            # Keep the fixture enum declarations within the seed's offset range.
            fixtures='pool region_tests projection_tests probe_cost'
            modules="region_tests projection_tests $modules pool probe_cost"
        else
            fixtures='probe_log sweep_cost sweep_tests recovery_tests sparse_tests window_tests review_tests'
            cat "$learn/probe_mode.mkt" >> "$tmp/minimize.mkt"
            modules="$modules $fixtures"
        fi
        for name in $fixtures; do cp "$learn/$name.mkt" "$tmp/"; done
        for name in $modules; do echo "mod $name;"; done > "$tmp/main.mkt"
        echo 'fn main() {}' >> "$tmp/main.mkt" ;;
    block-tests)
        flags='-O2 -DMAKOTO_TEST'
        # Exercise the paired timing cache and duplicate table without
        # changing the ordinary solver or its empty-prefix controls.
        cp "$learn/rounding_tests.mkt" "$learn/projection_checks.mkt" "$scale/overhead/index.mkt" "$tmp/"
        cat "$learn/block_checks.mkt" >> "$tmp/blocks.mkt"
        sh "$scale/overhead/columns.sh" "$seed" "$tmp"
        modules="$modules index rounding_tests projection_checks prefix"
        for name in $modules; do echo "mod $name;"; done > "$tmp/main.mkt"
        echo 'fn main() {}' >> "$tmp/main.mkt" ;;
    callback-tests)
        cp "$scale/coco/solver.mkt" "$tmp/main.mkt"
        flags='-O2 -DMAKOTO_TEST' ;;
    pack)
        cp "$scale/overhead/src/main.mkt" "$scale/overhead/src/fixed.mkt" "$tmp/"
        standard='bytes binary_io binary64 decimal fs'
        modules=fixed ;;
    timing|check-inputs|input-tests)
        if [ "$mode" = timing ]; then
            cp "$scale/regions/timing.mkt" "$tmp/main.mkt"
        else
            revision=${4:-6}
            case $revision in
                6) ;;
                -11|-10|-[1-9]|[0-5]) cp "$scale/regions/previous.mkt" "$tmp/regions.mkt" ;;
                *) echo "unknown previous policy $revision" >&2; exit 2 ;;
            esac
            sed "s/^const PREVIOUS: i64 = 6;$/const PREVIOUS: i64 = $revision;/" \
                "$scale/check_inputs.mkt" > "$tmp/main.mkt"
            grep -qx "const PREVIOUS: i64 = $revision;" "$tmp/main.mkt"
            standard='binary64 bytes fs'
            if [ "$mode" = input-tests ]; then flags='-O2 -DMAKOTO_TEST'; fi
        fi
        cp "$scale/regions/previous.mkt" "$tmp/"
        sed 's/regions::/previous::/g' "$learn/minimize.mkt" > "$tmp/prior.mkt"
        modules="$modules previous prior" ;;
    *) echo "unknown learning benchmark mode: $mode" >&2; exit 2 ;;
esac
sh "$root/toolchain/maintainer/reference-input.sh" "$tmp/main.mkt" "$tmp/src" $standard -- $modules > "$tmp/input"
"$seed" < "$tmp/input" > "$tmp/driver.c"

# The seed has only a wall clock. Bind the timing driver's one thread
# clock to the same checked POSIX implementation. Darwin's ordinary
# monotonic clock can round short samples to zero microseconds.
awk -v system_name="$(uname -s)" -v mode="$mode" '
    /^static m_i64 f_os_steady_ns\(void\)\{/ { capture=1; clocks++; print; next }
    capture && /^}/ { capture=0 }
    capture {
        cpu=$0
        changes+=sub("CLOCK_MONOTONIC,", "CLOCK_THREAD_CPUTIME_ID,", cpu)
        body=body cpu "\n"
        if (system_name=="Darwin") sub("CLOCK_MONOTONIC,", "CLOCK_MONOTONIC_RAW,")
    }
    /^m_i64 f_[0-9]+_thread_ns\(void\) \{$/ {
        hooks++
        print
        printf "%s", body
        skipping=1
        next
    }
    skipping && /^}/ { skipping=0 }
    !skipping { print }
    END {
        if (clocks!=1 || capture || changes!=1 || skipping || hooks!=(mode=="timing")) {
            print "unexpected seed clock binding" > "/dev/stderr"
            exit 1
        }
    }
' "$tmp/driver.c" > "$tmp/bound.c"
if [ "${SANITIZE:-0}" = 1 ]; then
    flags="$flags -fsanitize=address,undefined -fno-sanitize-recover=all"
fi
"${CC:-cc}" -std=c11 $flags -Werror=return-type -Werror=incompatible-pointer-types \
    -fwrapv -fno-strict-aliasing "$tmp/bound.c" -o "$output"
