#!/bin/sh
# Orchestrate private self-hosted builds, tests and replays in groups of three.
set -eu
umask 077
root=$(CDPATH='' cd "$(dirname "$0")/../.." && pwd -P)
here=$root/examples/learn-prizes
if [ "$#" = 0 ]; then
    set -- elf-calculator diophantine earth-moon squares ramsey no-three rule30 collatz heesch
fi
names=" "
for name do
    case "$name" in
        elf-calculator|diophantine|earth-moon|squares|ramsey|no-three|rule30|collatz|heesch) ;;
        *) echo "unknown study $name" >&2; exit 2 ;;
    esac
    case "$names" in
        *" $name "*) echo "duplicate study $name" >&2; exit 2 ;;
    esac
    names="$names$name "
done
seed=${MAKOTO_SEED:-$root/target/toolchain/makoto-seed}
test -x "$seed" || { echo "Set MAKOTO_SEED or bootstrap the snapshot first." >&2; exit 1; }
mkdir -p "$root/target/learn-prizes"
run=$(mktemp -d "$root/target/learn-prizes/run.XXXXXXXX")
echo "$run"
cp "$seed" "$run/makoto-seed"
export MAKOTO_SEED="$run/makoto-seed"
cp "$here/build.sh" "$here/check.sh" "$run/"
{
    date -u
    echo "studies=$names"
    echo "SANITIZE=${SANITIZE:-0}"
    echo "EXTENDED=${EXTENDED:-1}"
    "${CC:-cc}" --version
    uname -sm
} > "$run/environment"
# Independent single-file enumerations and certificate generators.
shift_check() (
    set -eu
    sed -n '/^    let keys = \[$/,/^    \];/p' "$root/examples/learn-ramsey/src/shift.mkt" |
        sed -n 's/^        \([0-9][0-9]*\)\(u64\)\{0,1\},*$/\1/p' > shift-keys.txt
    grep '^1,' "$root/examples/learn-ramsey/catalog/result.txt" | cut -d, -f3 > catalog-keys.txt
    test "$(wc -l < shift-keys.txt)" -eq 48
    cmp shift-keys.txt catalog-keys.txt
    if ./study --shift extra > shift-refused.log 2>&1; then exit 1; fi
    grep -q 'usage: ramsey' shift-refused.log
)
ratio_check() (
    set -eu
    grep '^new,' ratios.txt | cut -d, -f6-11 | sed 's/^/+,/' > ratio-sixes.csv
    ./six.study < ratio-sixes.csv > ratio-roots.csv
    grep -qx 'sixes=1871' ratio-roots.csv
    sed '1s/^+,23495464335964468277709257\//+,23495464335964468277709258\//' ratio-sixes.csv > ratio-bad.csv
    if ./six.study < ratio-bad.csv > ratio-bad.log 2>&1; then exit 1; fi
    grep -qx 'invalid six' ratio-bad.log
    if ./study --ratios < wedges-short.csv > ratios-short.log 2>&1; then exit 1; fi
    grep -qx 'invalid ratio rows' ratios-short.log
)
exchange_check() (
    set -eu
    {
        grep '^new,' wedges.txt
        grep '^new,' ratios.txt
    } | cut -d, -f2-5 > exchange-input.csv
    test "$(wc -l < exchange-input.csv)" -eq 2805
    ./study --exchange < exchange-input.csv > exchange.txt
    grep -qx 'baseline,1760,544,0' exchange.txt
    grep -qx 'direct,302416,185376,0,0,0,0' exchange.txt
    grep -qx 'graph,6368,630432,21856,1920,0,0' exchange.txt
    sed '$d' exchange-input.csv > exchange-short.csv
    if ./study --exchange < exchange-short.csv > exchange-short.log 2>&1; then exit 1; fi
    grep -qx 'invalid exchange rows' exchange-short.log
)
catalog_check() (
    set -eu
    { tail -n 2223 wedges-input.csv; cat exchange-input.csv; } > catalog-input.csv
    test "$(shasum -a 256 < catalog-input.csv | cut -d' ' -f1)" = 5ac5dec7e10e921007628549be406ed7beb4f82224c6cc108e1db47c35c7acba
    ./study --catalog < catalog-input.csv > catalog.txt
    grep -qx 'scan,3,67902,67940,11324,3,0,3' catalog.txt
    grep -qx 'scan,4,68190,68420,11412,27,0,27' catalog.txt
    grep -qx 'recover,4,11412,5706,5662,44' catalog.txt
    test "$(shasum -a 256 < catalog.txt | cut -d' ' -f1)" = 8be427aab17885801adc285827d070cdda2340369dbb33f5d963b6d1da302133
    sed '1s/^six,1,/six,2,/' catalog-input.csv > catalog-index.csv
    if ./study --catalog < catalog-index.csv > catalog-index.log 2>&1; then exit 1; fi
    grep -qx 'invalid catalog rows' catalog-index.log
    grep '^extra,' catalog.txt | sed 's/^extra,/+,/' > catalog-sixes.csv
    ./six.study < catalog-sixes.csv > catalog-roots.csv
    grep -qx 'sixes=44' catalog-roots.csv
    src=$root/examples/learn-diophantine/pair-check/main.mkt
    sh "$root/toolchain/maintainer/reference-input.sh" "$src" "$d/pair-src" -- > pair.input
    "$MAKOTO_SEED" < pair.input > pair.c
    set -- -std=c11 -O2 -fwrapv -fno-strict-aliasing -Werror=return-type -Werror=incompatible-pointer-types
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" -DMAKOTO_TEST pair.c -o pair.tests
    ./pair.tests
    "${CC:-cc}" "$@" pair.c -o pair.study
    grep '^set,' catalog.txt | cut -d, -f4-12 > catalog-claims.csv
    ./pair.study --issue < catalog-claims.csv > catalog-proofs.csv
    cut -d, -f1-9 catalog-proofs.csv | cmp - catalog-claims.csv
    ./pair.study --check < catalog-proofs.csv > catalog-checked.txt
    grep -qx 'rows=27 perfect=0' catalog-checked.txt
    rm pair.c pair.tests pair.study "$d/pair-src/main.mkt"
    rmdir "$d/pair-src"
)
wedge_check() (
    set -eu
    src=$root/examples/learn-diophantine/validation/check-six.mkt
    sh "$root/toolchain/maintainer/reference-input.sh" "$src" "$d/six-src" -- > six.input
    "$MAKOTO_SEED" < six.input > six.c
    set -- -std=c11 -O2 -fwrapv -fno-strict-aliasing -Werror=return-type -Werror=incompatible-pointer-types
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" -DMAKOTO_TEST six.c -o six.tests
    ./six.tests
    "${CC:-cc}" "$@" six.c -o six.study
    grep '^new,' wedges.txt | cut -d, -f6-11 | sed 's/^/+,/' > sixes.csv
    ./six.study < sixes.csv > roots.csv
    grep -qx 'sixes=934' roots.csv
    sed '1s/^+,1896131266184921529\//+,1896131266184921530\//' sixes.csv > bad-six.csv
    if ./six.study < bad-six.csv > bad-six.log 2>&1; then exit 1; fi
    grep -qx 'invalid six' bad-six.log
    sed '$d' wedges-input.csv > wedges-short.csv
    if ./study --wedges < wedges-short.csv > wedges-short.log 2>&1; then exit 1; fi
    grep -qx 'invalid wedge rows' wedges-short.log
    ./study --ratios < wedges-input.csv > ratios.txt
    ratio_check
    exchange_check
    catalog_check
    rm six.c six.tests six.study "$d/six-src/main.mkt"
    rmdir "$d/six-src"
)
moon_check() (
    set -eu
    label=$1
    src=$root/examples/learn-earth-moon/$label
    if [ "$label" = twelve ]; then src=$root/examples/learn-earth-moon/host/twelve; fi
    sh "$root/toolchain/maintainer/reference-input.sh" "$src/main.mkt" "$d/src" -- > "$label.input"
    rm "$d/src/main.mkt"
    rmdir "$d/src"
    "$MAKOTO_SEED" < "$label.input" > "$label.c"
    set -- -std=c11 -O2 -fwrapv -fno-strict-aliasing -Werror=return-type -Werror=incompatible-pointer-types
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" -DMAKOTO_TEST "$label.c" -o "$label.tests"
    "./$label.tests"
    "${CC:-cc}" "$@" "$label.c" -o "$label.study"
    "./$label.study" > "$label.txt"
    rm "$label.c" "$label.tests" "$label.study"
    if [ "$label" = heptagon ] || [ "$label" = octagon ] || [ "$label" = separate ] || [ "$label" = fifteen ] || [ "$label" = split-a ] || [ "$label" = triangles1 ] || [ "$label" = triangles2 ] || [ "$label" = split18 ] || [ "$label" = middle18 ] || [ "$label" = core12 ] || [ "$label" = core11pair ] || [ "$label" = bipyramid ] || [ "$label" = runs19 ] || [ "$label" = nineteen-a ] || [ "$label" = rainbow19 ] || [ "$label" = unequal19 ] || [ "$label" = equal19 ] || [ "$label" = all19 ] || [ "$label" = four-k ] || [ "$label" = cycle15 ] || [ "$label" = deletions16 ]; then
        cmp "$src/expected.txt" "$label.txt"
    elif [ "$label" = twelve ]; then
        grep -q ' survivors=0$' "$label.txt"
    elif [ "$label" != rare ]; then
        cmp "$src/witness.txt" "$label.txt"
        "$d/study" --patch < "$label.txt" > "$label-checked.txt"
        grep -q 'fixed_extends=no' "$label-checked.txt"
        grep -q 'other_extends=yes' "$label-checked.txt"
    fi
)
bipyramid_check() (
    set -eu
    src=$root/examples/learn-earth-moon/bipyramid
    set -- -std=c11 -O2 -fwrapv -fno-strict-aliasing -Werror=return-type -Werror=incompatible-pointer-types
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    for unit in extend check capacity capcheck; do
        p=bipyramid-$unit
        "$MAKOTO_SEED" < "$src/$unit.mkt" > "$p.c"
        "${CC:-cc}" "$@" -DMAKOTO_TEST "$p.c" -o "$p.tests"
        "./$p.tests"
        "${CC:-cc}" "$@" "$p.c" -o "$p.study"
        rm "$p.c" "$p.tests"
    done
    ./bipyramid-extend.study > bipyramid-search.txt
    head -n 40 bipyramid-search.txt > bipyramid-faces.txt
    cmp "$src/faces.txt" bipyramid-faces.txt
    tail -n +41 bipyramid-search.txt | cmp - "$src/search.txt"
    ./bipyramid-check.study < bipyramid-faces.txt > bipyramid-replay.txt
    grep -qx 'spheres=2 edges=59 shared=0-6 colors=9' bipyramid-replay.txt
    { tail -n 20 bipyramid-faces.txt; head -n 20 bipyramid-faces.txt; } > bipyramid-swapped.txt
    ./bipyramid-check.study < bipyramid-swapped.txt | cmp - bipyramid-replay.txt
    sed '$d' bipyramid-faces.txt > bipyramid-short.txt
    sed '2s/.*/0 1 6/' bipyramid-faces.txt > bipyramid-duplicate.txt
    sed '1s/^0/00/' bipyramid-faces.txt > bipyramid-padding.txt
    sed '1s/^0 1 6/0 1 8/' bipyramid-faces.txt > bipyramid-changed.txt
    for bad in short duplicate padding changed; do
        if ./bipyramid-check.study < "bipyramid-$bad.txt" > "bipyramid-$bad.log" 2>&1; then exit 1; fi
        grep -qx 'invalid decomposition' "bipyramid-$bad.log"
    done
    ./bipyramid-capacity.study > bipyramid-capacity.txt
    cmp "$src/capacity.txt" bipyramid-capacity.txt
    ./bipyramid-capcheck.study < bipyramid-capacity.txt > bipyramid-capcheck.txt
    grep -qx 'families=6 spheres=12 colors=9' bipyramid-capcheck.txt
    head -n 188 bipyramid-capacity.txt > bipyramid-prefix.txt
    # Substitute the independent (8,8) graph for the adjacent (8,7) case.
    { head -n 188 bipyramid-capacity.txt
      sed -n '45,88p' bipyramid-capacity.txt
      tail -n 48 bipyramid-capacity.txt
    } > bipyramid-wrong.txt
    for bad in prefix wrong; do
        if ./bipyramid-capcheck.study < "bipyramid-$bad.txt" > "bipyramid-$bad.log" 2>&1; then exit 1; fi
        grep -qx 'invalid family' "bipyramid-$bad.log"
    done
    rm bipyramid-capacity.study bipyramid-capcheck.study
    rm bipyramid-extend.study bipyramid-check.study
)
elf_blind() (
    set -eu
    label=blind
    src=$root/examples/learn-elf-calculator/validation/blind.mkt
    "$MAKOTO_SEED" < "$src" > "$label.c"
    set -- -std=c11 -O1 -fwrapv -fno-strict-aliasing -Werror=return-type
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" -DMAKOTO_TEST "$label.c" -o "$label.tests"
    "./$label.tests"
    "${CC:-cc}" "$@" "$label.c" -o "$label.gen"
    "./$label.gen" > "$label-input.csv"
    rm "$label.c" "$label.tests" "$label.gen"
    # Recompute Mix and charge it inside each serial pair's allowance.
    for arm in stride scatter relay; do
        set -- sh -ec '
            arm=$1
            ./study --example-mix blind-input.csv "blind-$arm-base.csv" > "blind-$arm-base.txt"
            ./study "--example-$arm" blind-input.csv "blind-$arm.csv" > "blind-$arm.txt"
            ./choose.study blind-input.csv "blind-$arm.csv" "blind-$arm-base.csv" "blind-$arm-pair.csv" > "blind-$arm-pair.txt"
        ' sh "$arm"
        if command -v timeout >/dev/null; then set -- timeout 900 "$@"; fi
        "$@"
        for tag in "$arm" "$arm-base" "$arm-pair"; do
            ./study --check-example blind-input.csv "blind-$tag.csv" > "blind-$tag-replay.txt"
            cmp "blind-$tag.txt" "blind-$tag-replay.txt"
        done
        cmp blind-stride-base.csv "blind-$arm-base.csv"
    done
    sed '$d' blind-stride.csv > blind-short.csv
    if ./choose.study blind-input.csv blind-short.csv blind-stride-base.csv blind-invalid.csv > blind-refused.log 2>&1; then exit 1; fi
    test ! -e blind-invalid.csv
    grep -q 'invalid inputs' blind-refused.log
    if ./study --check-example blind-input.csv blind-short.csv > blind-reject.log 2>&1; then exit 1; fi
    grep -q 'invalid batch' blind-reject.log
)
elf_rivals() (
    set -eu
    src=$root/examples/learn-elf-calculator/validation/rivals.mkt
    "$MAKOTO_SEED" < "$src" > rivals.c
    set -- -std=c11 -O2 -fwrapv -fno-strict-aliasing -Werror=return-type
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" -DMAKOTO_TEST rivals.c -o rivals.tests
    ./rivals.tests
    "${CC:-cc}" "$@" rivals.c -o rivals.gen
    ./rivals.gen > rivals-input.csv
    rm rivals.c rivals.tests rivals.gen
    for arm in span forest bridge mix stride scatter; do
        set -- ./study "--example-$arm" rivals-input.csv "rivals-$arm.csv"
        if command -v timeout >/dev/null; then set -- timeout 900 "$@"; fi
        if [ -x /usr/bin/time ]; then set -- /usr/bin/time -p "$@"; fi
        "$@" > "rivals-$arm.txt" 2> "rivals-$arm.time"
        ./study --check-example rivals-input.csv "rivals-$arm.csv" > "rivals-$arm-replay.txt"
        cmp "rivals-$arm.txt" "rivals-$arm-replay.txt"
    done
    for arm in forest span bridge; do
        set -- sh -ec '
            arm=$1
            ./study --example-mix rivals-input.csv "rivals-$arm-base.csv" > "rivals-$arm-base.txt"
            ./study "--example-$arm" rivals-input.csv "rivals-$arm-again.csv" > "rivals-$arm-again.txt"
            ./choose.study rivals-input.csv "rivals-$arm-again.csv" "rivals-$arm-base.csv" "rivals-$arm-pair.csv" > "rivals-$arm-pair.txt"
        ' sh "$arm"
        if command -v timeout >/dev/null; then set -- timeout 900 "$@"; fi
        if [ -x /usr/bin/time ]; then set -- /usr/bin/time -p "$@"; fi
        "$@" 2> "rivals-$arm-pair.time"
        ./study --check-example rivals-input.csv "rivals-$arm-pair.csv" > "rivals-$arm-pair-replay.txt"
        cmp "rivals-$arm-pair.txt" "rivals-$arm-pair-replay.txt"
        cmp "rivals-$arm.csv" "rivals-$arm-again.csv"
        cmp "rivals-$arm-base.csv" rivals-mix.csv
    done
    sed '$d' rivals-forest.csv > rivals-short.csv
    if ./study --check-example rivals-input.csv rivals-short.csv > rivals-refused.log 2>&1; then exit 1; fi
    grep -q 'invalid batch' rivals-refused.log
    if ./choose.study rivals-input.csv rivals-short.csv rivals-mix.csv rivals-invalid.csv > rivals-choose-refused.log 2>&1; then exit 1; fi
    grep -q 'invalid inputs' rivals-choose-refused.log
    test ! -e rivals-invalid.csv
)
elf_order() (
    set -eu
    src=$root/examples/learn-elf-calculator/validation/order.mkt
    "$MAKOTO_SEED" < "$src" > order.c
    set -- -std=c11 -O2 -fwrapv -fno-strict-aliasing -Werror=return-type
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" -DMAKOTO_TEST order.c -o order.tests
    ./order.tests
    "${CC:-cc}" "$@" order.c -o order.gen
    ./order.gen > order-input.csv
    rm order.c order.tests order.gen
    for arm in forest first balanced shuffle learn width; do
        set -- ./study "--audit-$arm" order-input.csv "order-$arm.csv"
        if command -v timeout >/dev/null; then set -- timeout 900 "$@"; fi
        if [ -x /usr/bin/time ]; then set -- /usr/bin/time -p "$@"; fi
        "$@" > "order-$arm.log" 2> "order-$arm.time"
        tail -1 "order-$arm.log" > "order-$arm.txt"
        ./study --check-example order-input.csv "order-$arm.csv" > "order-$arm-replay.txt"
        cmp "order-$arm.txt" "order-$arm-replay.txt"
    done
    sed '$d' order-forest.csv > order-short.csv
    if ./study --check-example order-input.csv order-short.csv > order-refused.log 2>&1; then exit 1; fi
    grep -q 'invalid batch' order-refused.log
)
elf_finish() (
    set -eu
    for batch in order rivals; do
        set -- ./study --audit-finish "$batch-input.csv" "$batch-finish.csv"
        if command -v timeout >/dev/null; then set -- timeout 900 "$@"; fi
        if [ -x /usr/bin/time ]; then set -- /usr/bin/time -p "$@"; fi
        "$@" > "$batch-finish.log" 2> "$batch-finish.time"
        tail -1 "$batch-finish.log" > "$batch-finish.txt"
        ./study --check-example "$batch-input.csv" "$batch-finish.csv" > "$batch-finish-replay.txt"
        cmp "$batch-finish.txt" "$batch-finish-replay.txt"
    done
)
elf_fraction() (
    set -eu
    src=$root/examples/learn-elf-calculator/validation/fraction.mkt
    "$MAKOTO_SEED" < "$src" > fraction.c
    set -- -std=c11 -O2 -fwrapv -fno-strict-aliasing -Werror=return-type
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" -DMAKOTO_TEST fraction.c -o fraction.tests
    ./fraction.tests
    "${CC:-cc}" "$@" fraction.c -o fraction.gen
    ./fraction.gen > fraction-input.csv
    rm fraction.c fraction.tests fraction.gen
    for arm in finish orbit orbit-two; do
        set -- ./study "--audit-$arm" fraction-input.csv "fraction-$arm.csv"
        if command -v timeout >/dev/null; then set -- timeout 900 "$@"; fi
        if [ -x /usr/bin/time ]; then set -- /usr/bin/time -p "$@"; fi
        "$@" > "fraction-$arm.log" 2> "fraction-$arm.time"
        tail -1 "fraction-$arm.log" > "fraction-$arm.txt"
        ./study --check-example fraction-input.csv "fraction-$arm.csv" > "fraction-$arm-replay.txt"
        cmp "fraction-$arm.txt" "fraction-$arm-replay.txt"
    done
    ./choose.study fraction-input.csv fraction-finish.csv fraction-orbit.csv fraction-pair.csv > fraction-pair.txt
    ./study --check-example fraction-input.csv fraction-pair.csv > fraction-pair-replay.txt
    cmp fraction-pair.txt fraction-pair-replay.txt
    for arm in finish orbit orbit-two; do
        grep '^row,' "fraction-$arm.log" | cut -d, -f7 > "fraction-$arm-rows.txt"
    done
    paste fraction-finish-rows.txt fraction-orbit-rows.txt fraction-orbit-two-rows.txt > fraction-rows.tsv
    sed '$d' fraction-orbit.csv > fraction-short.csv
    if ./study --check-example fraction-input.csv fraction-short.csv > fraction-refused.log 2>&1; then exit 1; fi
    grep -q 'invalid batch' fraction-refused.log
)
elf_audit_batch() (
    set -eu
    batch=$1
    arm=$2
    prefix=$batch-$arm
    answer=$prefix
    if [ "$#" = 3 ]; then
        prefix=$batch-$3
        batch=$prefix
        answer=$prefix-second
    fi
    set -- ./study "--audit-$arm" "$batch-input.csv" "$answer.csv"
    if command -v timeout >/dev/null; then set -- timeout 900 "$@"; fi
    if [ -x /usr/bin/time ]; then set -- /usr/bin/time -p "$@"; fi
    "$@" > "$prefix.log" 2> "$prefix.time"
    if [ "$answer" = "$prefix" ]; then
        tail -1 "$prefix.log" > "$prefix.txt"
        ./study --check-example "$batch-input.csv" "$answer.csv" > "$prefix-replay.txt"
        cmp "$prefix.txt" "$prefix-replay.txt"
    else
        ./study --check-example "$batch-input.csv" "$answer.csv" > "$prefix-part.txt"
        tail -1 "$prefix.log" | cmp - "$prefix-part.txt"
    fi
)
elf_quarter() (
    set -eu
    src=$root/examples/learn-elf-calculator
    set -- -std=c11 -O2 -fwrapv -fno-strict-aliasing -Werror=return-type -Werror=incompatible-pointer-types
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    for batch in quarter contest reserve fresh; do
        "$MAKOTO_SEED" < "$src/validation/$batch.mkt" > "$batch.c"
        "${CC:-cc}" "$@" -DMAKOTO_TEST "$batch.c" -o "$batch.tests"
        "./$batch.tests"
        "${CC:-cc}" "$@" "$batch.c" -o "$batch.gen"
        "./$batch.gen" > "$batch-input.csv"
        rm "$batch.c" "$batch.tests" "$batch.gen"
    done
    mkdir budget-src
    cp "$src/validation/budget.mkt" budget-src/main.mkt
    cp "$src/src/wire.mkt" "$src/src/replay.mkt" budget-src/
    for module in real point history; do
        cp "$root/toolchain/learn/$module.mkt" budget-src/
    done
    sh "$root/toolchain/maintainer/reference-input.sh" budget-src/main.mkt budget-src/frame \
        binary64 bytes csv decimal fs -- real point history replay wire > budget.input
    "$MAKOTO_SEED" < budget.input > budget.c
    "${CC:-cc}" "$@" -DMAKOTO_TEST budget.c -o budget.tests
    ./budget.tests
    "${CC:-cc}" "$@" budget.c -o budget.study
    rm -r budget-src
    rm budget.c budget.tests

    # Fix all four subsets before generating any Finish programs on these rows.
    elf_audit_batch quarter orbit
    for arm in learn chains length shuffle; do
        ./budget.study "$arm" fraction-input.csv fraction-orbit.csv fraction-finish.csv \
            quarter-input.csv quarter-orbit.csv "quarter-$arm-input.csv" > "quarter-$arm-base.txt"
        cmp quarter-orbit.txt "quarter-$arm-base.txt"
        test "$(wc -l < "quarter-$arm-input.csv")" -eq 17
    done
    for arm in learn chains length shuffle; do
        elf_audit_batch quarter finish "$arm"
        ./budget.study "$arm" fraction-input.csv fraction-orbit.csv fraction-finish.csv \
            quarter-input.csv quarter-orbit.csv "quarter-$arm-second.csv" "quarter-$arm.csv" > "quarter-$arm.txt"
        ./study --check-example quarter-input.csv "quarter-$arm.csv" > "quarter-$arm-replay.txt"
        cmp "quarter-$arm.txt" "quarter-$arm-replay.txt"
    done
    elf_audit_batch quarter finish
    for arm in learn chains length shuffle; do
        cut -d, -f1 "quarter-$arm-input.csv" | sed 's/$/,/' > selected-ids.txt
        grep -Ff selected-ids.txt quarter-finish.csv | cmp - "quarter-$arm-second.csv"
    done
    rm selected-ids.txt
    sed '$d' quarter-learn-second.csv > quarter-short.csv
    for trial in short shuffle-second finish; do
        if ./budget.study learn fraction-input.csv fraction-orbit.csv fraction-finish.csv \
            quarter-input.csv quarter-orbit.csv "quarter-$trial.csv" quarter-invalid.csv \
            > "quarter-$trial-refused.log" 2>&1; then exit 1; fi
        test ! -e quarter-invalid.csv
        grep -qx 'budget: invalid inputs or destination unavailable' "quarter-$trial-refused.log"
    done

    elf_audit_batch contest orbit
    elf_audit_batch contest finish
    for batch in quarter contest; do
        ./choose.study "$batch-input.csv" "$batch-orbit.csv" "$batch-finish.csv" "$batch-pair.csv" > "$batch-pair.txt"
        ./study --check-example "$batch-input.csv" "$batch-pair.csv" > "$batch-pair-replay.txt"
        cmp "$batch-pair.txt" "$batch-pair-replay.txt"
    done
    for batch in contest fraction quarter; do
        elf_audit_batch "$batch" scout
    done
    for arm in orbit finish scout; do
        grep '^row,' "contest-$arm.log" | cut -d, -f7 > "contest-$arm-rows.txt"
    done
    ./study --example-scout contest-input.csv contest-production.csv > contest-production.txt
    cmp contest-scout.csv contest-production.csv
    cmp contest-scout.txt contest-production.txt
)
elf_reserve() (
    set -eu
    for batch in fraction quarter contest refine; do
        elf_audit_batch "$batch" pivot
    done
    for arm in scout orbit pivot; do
        elf_audit_batch reserve "$arm"
        elf_audit_batch fresh "$arm"
    done
    ./study --example-pivot reserve-input.csv reserve-production.csv > reserve-production.txt
    cmp reserve-pivot.csv reserve-production.csv
    cmp reserve-pivot.txt reserve-production.txt

    # Fix all 19 subsets before requesting a Finish result on this batch.
    policies='learn chains length shuffle00 shuffle01 shuffle02 shuffle03 shuffle04 shuffle05 shuffle06 shuffle07 shuffle08 shuffle09 shuffle10 shuffle11 shuffle12 shuffle13 shuffle14 shuffle15'
    set -- fraction-input.csv fraction-scout.csv fraction-finish.csv reserve-input.csv reserve-scout.csv
    for arm in $policies; do
        ./budget.study "$arm" "$@" "reserve-$arm-input.csv" > "reserve-$arm-base.txt"
        cmp reserve-scout.txt "reserve-$arm-base.txt"
        test "$(wc -l < "reserve-$arm-input.csv")" -eq 21
    done
    shasum -a 256 reserve-*-input.csv > reserve-picks.sha256
    elf_audit_batch reserve finish
    shasum -a 256 -c reserve-picks.sha256 > reserve-picks.checked
    for arm in $policies; do
        cut -d, -f1 "reserve-$arm-input.csv" | sed 's/$/,/' > selected-ids.txt
        grep -Ff selected-ids.txt reserve-finish.csv > "reserve-$arm-second.csv"
        test "$(wc -l < "reserve-$arm-second.csv")" -eq 21
        ./budget.study "$arm" "$@" "reserve-$arm-second.csv" "reserve-$arm.csv" > "reserve-$arm.txt"
        ./study --check-example reserve-input.csv "reserve-$arm.csv" > "reserve-$arm-replay.txt"
        cmp "reserve-$arm.txt" "reserve-$arm-replay.txt"
    done
    rm selected-ids.txt
    ./study --audit-finish reserve-learn-input.csv reserve-learn-check.csv > reserve-learn-check.log
    cmp reserve-learn-second.csv reserve-learn-check.csv
    ./choose.study reserve-input.csv reserve-scout.csv reserve-finish.csv reserve-pair.csv > reserve-pair.txt
    ./study --check-example reserve-input.csv reserve-pair.csv > reserve-pair-replay.txt
    cmp reserve-pair.txt reserve-pair-replay.txt
    sed '$d' reserve-learn-second.csv > reserve-short.csv
    for trial in short shuffle00-second finish; do
        if ./budget.study learn "$@" "reserve-$trial.csv" reserve-invalid.csv > "reserve-$trial-refused.log" 2>&1; then exit 1; fi
        test ! -e reserve-invalid.csv
        grep -qx 'budget: invalid inputs or destination unavailable' "reserve-$trial-refused.log"
    done
)
elf_trace() (
    set -eu
    src=$root/examples/learn-elf-calculator/validation/trace.mkt
    "$MAKOTO_SEED" < "$src" > trace.c
    set -- -std=c11 -O2 -fwrapv -fno-strict-aliasing -Werror=return-type
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" -DMAKOTO_TEST trace.c -o trace.tests
    ./trace.tests
    "${CC:-cc}" "$@" trace.c -o trace.study
    for arm in finish once two draw predict orbit orbit-two; do
        grep -E '^(row|probe),' "refine-$arm.log"
    done > refine-traces.txt
    ./trace.study < refine-traces.txt > refine-summary.txt
    for mutation in '$d' '1s/400/399/'; do
        sed "$mutation" refine-traces.txt > changed-trace.txt
        if ./trace.study < changed-trace.txt > trace-refused.log 2>&1; then exit 1; fi
        grep -qx 'Invalid or incomplete refine trace' trace-refused.log
    done
    rm changed-trace.txt trace.c trace.tests trace.study
)
elf_refine() (
    set -eu
    src=$root/examples/learn-elf-calculator/validation/refine.mkt
    "$MAKOTO_SEED" < "$src" > refine.c
    set -- -std=c11 -O2 -fwrapv -fno-strict-aliasing -Werror=return-type
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" -DMAKOTO_TEST refine.c -o refine.tests
    ./refine.tests
    "${CC:-cc}" "$@" refine.c -o refine.gen
    ./refine.gen > refine-input.csv
    rm refine.c refine.tests refine.gen
    for arm in finish once two draw predict orbit orbit-two; do
        set -- ./study "--audit-$arm" refine-input.csv "refine-$arm.csv"
        if command -v timeout >/dev/null; then set -- timeout 900 "$@"; fi
        if [ -x /usr/bin/time ]; then set -- /usr/bin/time -p "$@"; fi
        "$@" > "refine-$arm.log" 2> "refine-$arm.time"
        tail -1 "refine-$arm.log" > "refine-$arm.txt"
        ./study --check-example refine-input.csv "refine-$arm.csv" > "refine-$arm-replay.txt"
        cmp "refine-$arm.txt" "refine-$arm-replay.txt"
    done
    ./study --example-orbit refine-input.csv refine-production.csv > refine-production.txt
    cmp refine-orbit.csv refine-production.csv
    cmp refine-orbit.txt refine-production.txt
    sed '$d' refine-orbit.csv > refine-short.csv
    if ./study --check-example refine-input.csv refine-short.csv > refine-refused.log 2>&1; then exit 1; fi
    grep -q 'invalid batch' refine-refused.log
)
elf_choose() (
    set -eu
    src=$root/examples/learn-elf-calculator
    mkdir selector
    cp "$src/validation/choose.mkt" selector/main.mkt
    cp "$src/src/wire.mkt" "$src/src/replay.mkt" selector/
    sh "$root/toolchain/maintainer/reference-input.sh" selector/main.mkt selector/src bytes csv decimal fs -- replay wire > choose.input
    "$MAKOTO_SEED" < choose.input > choose.c
    set -- -std=c11 -O2 -fwrapv -fno-strict-aliasing -Werror=return-type -Werror=incompatible-pointer-types
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" -DMAKOTO_TEST choose.c -o choose.tests
    ./choose.tests
    "${CC:-cc}" "$@" choose.c -o choose.study
    for s in validation holdout; do
        ./choose.study "$s-input.csv" "$s-stride.csv" "$s-mix.csv" "$s-combined.csv" > "$s-combined.txt"
        "$d/study" --check-example "$s-input.csv" "$s-combined.csv" > "$s-combined-replay.txt"
        cmp "$s-combined.txt" "$s-combined-replay.txt"
        if ./choose.study "$s-input.csv" "$s-short.csv" "$s-mix.csv" "$s-invalid.csv" > "$s-choose-refused.log" 2>&1; then exit 1; fi
        test ! -e "$s-invalid.csv"
        grep -q 'invalid inputs' "$s-choose-refused.log"
    done
    elf_blind
    elf_rivals
    elf_order
    elf_finish
    elf_refine
    elf_trace
    elf_fraction
    elf_quarter
    elf_reserve
    rm budget.study
    rm choose.c choose.tests choose.study
    rm -r selector
)
elf_validation() (
    set -eu
    label=$1
    dir=$root/examples/learn-elf-calculator/validation
    src=$dir/main.mkt
    if [ "$label" = holdout ]; then src=$dir/holdout.mkt; fi
    if [ "$label" = gaps ]; then src=$dir/gaps.mkt; fi
    "$MAKOTO_SEED" < "$src" > "$label.c"
    set -- -std=c11 -O1 -fwrapv -fno-strict-aliasing -Werror=return-type
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" -DMAKOTO_TEST "$label.c" -o "$label.tests"
    "./$label.tests"
    "${CC:-cc}" "$@" "$label.c" -o "$label.gen"
    "./$label.gen" > "$label-input.csv"
    rm "$label.c" "$label.tests" "$label.gen"
    # One fixed batch and a common wall-clock limit on hosts with timeout.
    set -- stride mix scatter stream relay
    if [ "$label" = gaps ]; then set -- stride span bridge forest; fi
    for arm do
        set -- "$d/study" "--example-$arm" "$label-input.csv" "$label-$arm.csv"
        if command -v timeout >/dev/null; then set -- timeout 900 "$@"; fi
        "$@" > "$label-$arm.txt"
        "$d/study" --check-example "$label-input.csv" "$label-$arm.csv" > "$label-$arm-replay.txt"
        cmp "$label-$arm.txt" "$label-$arm-replay.txt"
    done
    sed '$d' "$label-stride.csv" > "$label-short.csv"
    if "$d/study" --check-example "$label-input.csv" "$label-short.csv" > "$label-refused.log" 2>&1; then exit 1; fi
    grep -q 'invalid batch' "$label-refused.log"
)
study() (
    set -eu
    name=$1
    d=$run/$name
    cd "$d"
    date -u > started
    MAKOTO_PRIZE_INPUT="$d/test.input" sh "$here/build.sh" "$name" "$d/tests" tests
    "$d/tests" > tests.log
    MAKOTO_PRIZE_INPUT="$d/source.input" sh "$here/build.sh" "$name" "$d/study"
    cmp test.input source.input
    rm test.input
    "$d/study" > result.txt
    test -s result.txt
    if [ "${EXTENDED:-1}" = 1 ]; then
        case "$name" in
            earth-moon)
                "$d/study" --graph > best.json
                cmp best.json "$root/examples/learn-earth-moon/best.json"
                "$d/study" --replay 2921 > seed-2921.json
                cmp seed-2921.json "$root/examples/learn-earth-moon/seed-2921.json"
                for first in 0 256 512 768 1024 1280 1536 1792 2048 2304 2560 2816 3072 3328 3584 3840; do
                    "$d/study" --audit "$first" >> audit.txt
                done
                "$d/study" --flips > flips.txt
                "$d/study" --lift > lift.txt
                for first in 0 32 64 96; do
                    "$d/study" --critical "$first" >> critical.txt
                done
                "$d/study" --graph --critical 32 > critical-32.json
                cmp critical-32.json "$root/examples/learn-earth-moon/critical-32.json"
                "$d/study" --attachments > attachments.txt
                "$d/study" --coupled > coupled.txt
                moon_check rare
                moon_check small
                moon_check host
                moon_check twelve
                moon_check heptagon
                moon_check octagon
                moon_check separate
                moon_check fifteen
                moon_check split-a
                moon_check triangles1
                moon_check triangles2
                moon_check split18
                moon_check middle18
                moon_check core12
                moon_check core11pair
                moon_check nineteen-a
                moon_check rainbow19
                moon_check unequal19
                moon_check equal19
                moon_check all19
                moon_check four-k
                moon_check cycle15
                moon_check deletions16
                moon_check runs19
                moon_check bipyramid
                bipyramid_check
                for mutation in 's/^fixed 0/fixed 9/' 's/^face 0 /face 37 /' 's/^edge 0 /edge 0 0 /' '$d'; do
                    sed "$mutation" small.txt > changed.txt
                    if "$d/study" --patch < changed.txt > refused.log 2>&1; then exit 1; fi
                    grep -qx 'invalid patch witness' refused.log
                done
                rm changed.txt ;;
            ramsey)
                "$d/study" --attach > attach.txt
                "$d/study" --pairs > pairs.txt
                "$d/study" --diverse > diverse.txt
                "$d/study" --fresh > fresh.txt
                cmp "$root/examples/learn-ramsey/fresh.csv" fresh.txt
                "$d/study" --shift > shift.txt
                shift_check ;;
            no-three)
                "$d/study" --row-pairs > row-pairs.txt ;;
            rule30)
                "$d/study" --alternating > alternating.txt ;;
            diophantine)
                "$d/study" --wide > wide.txt
                "$d/study" --triples > triples.txt
                "$d/study" --families > families.txt
                "$d/study" --sixths > sixths.txt
                "$d/study" --cross > cross.txt
                "$d/study" --residues > residues.txt
                "$d/study" --quartic > quartic.txt
                "$d/study" --twins > twins.txt
                "$d/study" --slopes > slopes.txt
                "$d/study" --quartic-slopes > quartic-slopes.txt
                "$d/study" --joins > joins.txt
                if "$d/study" --joins extra > joins-refused.log 2>&1; then exit 1; fi
                grep -q 'usage:' joins-refused.log
                "$d/study" --triangles > triangles.txt
                if "$d/study" --triangles extra > triangles-refused.log 2>&1; then exit 1; fi
                grep -q 'usage:' triangles-refused.log
                "$d/study" --reseed > reseed.txt
                if "$d/study" --reseed extra > reseed-refused.log 2>&1; then exit 1; fi
                grep -q 'usage:' reseed-refused.log
                "$d/study" --arrivals > arrivals.txt
                if "$d/study" --arrivals extra > arrivals-refused.log 2>&1; then exit 1; fi
                grep -q 'usage:' arrivals-refused.log
                "$d/study" --further > further.txt
                if "$d/study" --further extra > further-refused.log 2>&1; then exit 1; fi
                grep -q 'usage:' further-refused.log
                "$d/study" --frontier > frontier.txt
                if "$d/study" --frontier extra > frontier-refused.log 2>&1; then exit 1; fi
                grep -q 'usage:' frontier-refused.log
                grep -E '^(next|triple),' frontier.txt > cascade-input.csv
                "$d/study" --cascade < cascade-input.csv > cascade.txt
                sed '$d' cascade-input.csv > cascade-short.csv
                if "$d/study" --cascade < cascade-short.csv > cascade-refused.log 2>&1; then exit 1; fi
                grep -qx 'invalid frontier rows' cascade-refused.log
                grep -E '^(beyond|trial),' cascade.txt > fans-input.csv
                "$d/study" --fans < fans-input.csv > fans.txt
                sed '$d' fans-input.csv > fans-short.csv
                if "$d/study" --fans < fans-short.csv > fans-short.log 2>&1; then exit 1; fi
                grep -qx 'invalid cascade rows' fans-short.log
                "$d/study" --secants > secants.txt
                if "$d/study" --secants extra > secants-refused.log 2>&1; then exit 1; fi
                grep -q 'usage:' secants-refused.log
                "$d/study" --local-powers > local-powers.txt
                if "$d/study" --local-powers extra > local-powers-refused.log 2>&1; then exit 1; fi
                grep -q 'usage:' local-powers-refused.log
                {
                    cat fans-input.csv
                    grep -E '^(beyond|trial),' fans.txt
                    grep '^six,' fans.txt
                    grep '^row,' local-powers.txt | cut -d, -f1-5
                } > wedges-input.csv
                "$d/study" --wedges < wedges-input.csv > wedges.txt
                wedge_check
                if "$d/study" --quartic-slopes extra > quartic-slopes-refused.log 2>&1; then exit 1; fi
                grep -q 'usage:' quartic-slopes-refused.log
                if "$d/study" --slopes extra > slopes-refused.log 2>&1; then exit 1; fi
                grep -q 'usage:' slopes-refused.log ;;
            collatz)
                "$d/study" --work > work.txt
                if "$d/study" --work extra > refused.log 2>&1; then exit 1; fi
                grep -q 'usage: collatz' refused.log ;;
            heesch)
                "$d/study" --deep > deep.txt
                "$d/study" --survivors > survivors.txt
                "$d/study" --larger > larger.txt
                "$d/study" --beyond > beyond.txt ;;
            elf-calculator)
                "$d/study" --compare > comparison.txt
                "$d/study" --windows > windows.txt
                "$d/study" --joint > joint.txt
                "$d/study" --reuse > reuse.txt
                "$d/study" --portfolio > portfolio.txt
                "$d/study" --basis > basis.txt
                "$d/study" --links > links.txt
                "$d/study" --links-input > links-input.csv
                "$d/study" --example-links links-input.csv links.csv > links-programs.txt
                "$d/study" --check-example links-input.csv links.csv > links-replay.txt
                cmp links-programs.txt links-replay.txt
                "$d/study" --example-basis links-input.csv links-base.csv > links-base.txt
                "$d/study" --check-example links-input.csv links-base.csv > links-base-replay.txt
                cmp links-base.txt links-base-replay.txt
                sed '$d' links.csv > links-short.csv
                if "$d/study" --check-example links-input.csv links-short.csv > links-refused.log 2>&1; then exit 1; fi
                grep -q 'invalid batch' links-refused.log
                "$d/study" --bank > bank.txt
                "$d/study" --bank-input > bank-input.csv
                "$d/study" --example-bank bank-input.csv bank.csv > bank-programs.txt
                "$d/study" --check-example bank-input.csv bank.csv > bank-replay.txt
                cmp bank-programs.txt bank-replay.txt
                "$d/study" --example-links bank-input.csv bank-base.csv > bank-base.txt
                "$d/study" --check-example bank-input.csv bank-base.csv > bank-base-replay.txt
                cmp bank-base.txt bank-base-replay.txt
                sed '$d' bank.csv > bank-short.csv
                if "$d/study" --check-example bank-input.csv bank-short.csv > bank-refused.log 2>&1; then exit 1; fi
                grep -q 'invalid batch' bank-refused.log
                "$d/study" --route > route.txt
                "$d/study" --route-input > route-input.csv
                "$d/study" --example-route route-input.csv route.csv > route-programs.txt
                "$d/study" --check-example route-input.csv route.csv > route-replay.txt
                cmp route-programs.txt route-replay.txt
                "$d/study" --example-bank route-input.csv route-base.csv > route-base.txt
                "$d/study" --check-example route-input.csv route-base.csv > route-base-replay.txt
                cmp route-base.txt route-base-replay.txt
                sed '$d' route.csv > route-short.csv
                if "$d/study" --check-example route-input.csv route-short.csv > route-refused.log 2>&1; then exit 1; fi
                grep -q 'invalid batch' route-refused.log
                "$d/study" --fuse > fuse.txt
                "$d/study" --fuse-input > fuse-input.csv
                "$d/study" --example-fuse fuse-input.csv fuse.csv > fuse-programs.txt
                "$d/study" --check-example fuse-input.csv fuse.csv > fuse-replay.txt
                cmp fuse-programs.txt fuse-replay.txt
                "$d/study" --example-route fuse-input.csv fuse-base.csv > fuse-base.txt
                "$d/study" --check-example fuse-input.csv fuse-base.csv > fuse-base-replay.txt
                cmp fuse-base.txt fuse-base-replay.txt
                sed '$d' fuse.csv > fuse-short.csv
                if "$d/study" --check-example fuse-input.csv fuse-short.csv > fuse-refused.log 2>&1; then exit 1; fi
                grep -q 'invalid batch' fuse-refused.log
                "$d/study" --weave > weave.txt
                "$d/study" --weave-input > weave-input.csv
                "$d/study" --example-weave weave-input.csv weave.csv > weave-programs.txt
                "$d/study" --check-example weave-input.csv weave.csv > weave-replay.txt
                cmp weave-programs.txt weave-replay.txt
                "$d/study" --example-fuse weave-input.csv weave-base.csv > weave-base.txt
                "$d/study" --check-example weave-input.csv weave-base.csv > weave-base-replay.txt
                cmp weave-base.txt weave-base-replay.txt
                sed '$d' weave.csv > weave-short.csv
                if "$d/study" --check-example weave-input.csv weave-short.csv > weave-refused.log 2>&1; then exit 1; fi
                grep -q 'invalid batch' weave-refused.log
                "$d/study" --blend > blend.txt
                "$d/study" --blend-input > blend-input.csv
                "$d/study" --example-blend blend-input.csv blend.csv > blend-programs.txt
                "$d/study" --check-example blend-input.csv blend.csv > blend-replay.txt
                cmp blend-programs.txt blend-replay.txt
                "$d/study" --example-weave blend-input.csv blend-base.csv > blend-base.txt
                "$d/study" --check-example blend-input.csv blend-base.csv > blend-base-replay.txt
                cmp blend-base.txt blend-base-replay.txt
                sed '$d' blend.csv > blend-short.csv
                if "$d/study" --check-example blend-input.csv blend-short.csv > blend-refused.log 2>&1; then exit 1; fi
                grep -q 'invalid batch' blend-refused.log
                "$d/study" --sprint > sprint.txt
                "$d/study" --sprint-input > sprint-input.csv
                "$d/study" --example-sprint sprint-input.csv sprint.csv > sprint-programs.txt
                "$d/study" --check-example sprint-input.csv sprint.csv > sprint-replay.txt
                cmp sprint-programs.txt sprint-replay.txt
                "$d/study" --example-blend sprint-input.csv sprint-base.csv > sprint-base.txt
                "$d/study" --check-example sprint-input.csv sprint-base.csv > sprint-base-replay.txt
                cmp sprint-base.txt sprint-base-replay.txt
                "$d/study" --example-eight sprint-input.csv sprint-eight.csv > sprint-eight.txt
                "$d/study" --check-example sprint-input.csv sprint-eight.csv > sprint-eight-replay.txt
                cmp sprint-eight.txt sprint-eight-replay.txt
                sed '$d' sprint.csv > sprint-short.csv
                if "$d/study" --check-example sprint-input.csv sprint-short.csv > sprint-refused.log 2>&1; then exit 1; fi
                grep -q 'invalid batch' sprint-refused.log
                "$d/study" --splice > splice.txt
                "$d/study" --splice-input > splice-input.csv
                "$d/study" --example-splice splice-input.csv splice.csv > splice-programs.txt
                "$d/study" --check-example splice-input.csv splice.csv > splice-replay.txt
                cmp splice-programs.txt splice-replay.txt
                "$d/study" --example-sprint splice-input.csv splice-base.csv > splice-base.txt
                "$d/study" --check-example splice-input.csv splice-base.csv > splice-base-replay.txt
                cmp splice-base.txt splice-base-replay.txt
                "$d/study" --example-eight splice-input.csv splice-eight.csv > splice-eight.txt
                "$d/study" --check-example splice-input.csv splice-eight.csv > splice-eight-replay.txt
                cmp splice-eight.txt splice-eight-replay.txt
                sed '$d' splice.csv > splice-short.csv
                if "$d/study" --check-example splice-input.csv splice-short.csv > splice-refused.log 2>&1; then exit 1; fi
                grep -q 'invalid batch' splice-refused.log
                "$d/study" --relay > relay.txt
                "$d/study" --relay-input > relay-input.csv
                "$d/study" --example-relay relay-input.csv relay.csv > relay-programs.txt
                "$d/study" --check-example relay-input.csv relay.csv > relay-replay.txt
                cmp relay-programs.txt relay-replay.txt
                "$d/study" --example-duo relay-input.csv relay-base.csv > relay-base.txt
                "$d/study" --check-example relay-input.csv relay-base.csv > relay-base-replay.txt
                cmp relay-base.txt relay-base-replay.txt
                "$d/study" --example-splice relay-input.csv relay-splice.csv > relay-splice.txt
                "$d/study" --check-example relay-input.csv relay-splice.csv > relay-splice-replay.txt
                cmp relay-splice.txt relay-splice-replay.txt
                sed '$d' relay.csv > relay-short.csv
                if "$d/study" --check-example relay-input.csv relay-short.csv > relay-refused.log 2>&1; then exit 1; fi
                grep -q 'invalid batch' relay-refused.log
                "$d/study" --scatter > scatter.txt
                "$d/study" --scatter-input > scatter-input.csv
                "$d/study" --example-scatter scatter-input.csv scatter.csv > scatter-programs.txt
                "$d/study" --check-example scatter-input.csv scatter.csv > scatter-replay.txt
                cmp scatter-programs.txt scatter-replay.txt
                "$d/study" --example-relay scatter-input.csv scatter-base.csv > scatter-base.txt
                "$d/study" --check-example scatter-input.csv scatter-base.csv > scatter-base-replay.txt
                cmp scatter-base.txt scatter-base-replay.txt
                "$d/study" --example-duo scatter-input.csv scatter-duo.csv > scatter-duo.txt
                "$d/study" --check-example scatter-input.csv scatter-duo.csv > scatter-duo-replay.txt
                cmp scatter-duo.txt scatter-duo-replay.txt
                sed '$d' scatter.csv > scatter-short.csv
                if "$d/study" --check-example scatter-input.csv scatter-short.csv > scatter-refused.log 2>&1; then exit 1; fi
                grep -q 'invalid batch' scatter-refused.log
                "$d/study" --mix > mix.txt
                "$d/study" --mix-input > mix-input.csv
                "$d/study" --example-mix mix-input.csv mix.csv > mix-programs.txt
                "$d/study" --check-example mix-input.csv mix.csv > mix-replay.txt
                cmp mix-programs.txt mix-replay.txt
                "$d/study" --example-scatter mix-input.csv mix-base.csv > mix-base.txt
                "$d/study" --check-example mix-input.csv mix-base.csv > mix-base-replay.txt
                cmp mix-base.txt mix-base-replay.txt
                "$d/study" --example-relay mix-input.csv mix-relay.csv > mix-relay.txt
                "$d/study" --check-example mix-input.csv mix-relay.csv > mix-relay-replay.txt
                cmp mix-relay.txt mix-relay-replay.txt
                sed '$d' mix.csv > mix-short.csv
                if "$d/study" --check-example mix-input.csv mix-short.csv > mix-refused.log 2>&1; then exit 1; fi
                grep -q 'invalid batch' mix-refused.log
                elf_validation validation
                elf_validation holdout
                elf_validation gaps
                elf_choose
                "$d/study" --basis-input > fixtures.csv
                "$d/study" --example-indexed fixtures.csv control.csv > control.txt
                "$d/study" --example-basis fixtures.csv basis.csv > programs-basis.txt
                "$d/study" --check-example fixtures.csv basis.csv > replay-basis.txt
                "$d/study" --check-example fixtures.csv control.csv > replay-control.txt
                cmp programs-basis.txt replay-basis.txt
                cmp control.txt replay-control.txt
                sed '$d' basis.csv > short.csv
                if "$d/study" --check-example fixtures.csv short.csv > short-refused.log 2>&1; then exit 1; fi
                grep -q 'invalid batch' short-refused.log
                "$d/study" --portfolio-input > synthetic.csv
                "$d/study" --example-indexed synthetic.csv indexed.csv > indexed.txt
                "$d/study" --check-example synthetic.csv indexed.csv > indexed-replay.txt
                cmp indexed.txt indexed-replay.txt
                if "$d/study" --replay synthetic.csv indexed.csv > indexed-refused.log 2>&1; then exit 1; fi
                grep -q 'invalid batch' indexed-refused.log
                printf '%s\n' 'id,starting_values,targets,value_limit,registers' \
                    'example_0001,[3],"[1, 2, 5, 8]",9,48' > example.csv
                "$d/study" --example example.csv programs.csv > example.txt
                "$d/study" --check-example example.csv programs.csv > replay.txt
                cmp example.txt replay.txt
                grep -qx 'instructions=4' replay.txt
                if "$d/study" --replay example.csv programs.csv > refused.log 2>&1; then exit 1; fi
                grep -q 'invalid batch' refused.log ;;
            squares)
                "$d/study" --csv > packing.csv
                "$d/study" --replay packing.csv > replay.txt
                "$d/study" --score packing.csv > score.txt
                "$d/study" --rectangles > rectangles.csv
                "$d/study" --score rectangles.csv > rectangles-score.txt
                "$d/study" --discover rectangles.csv > discovery.txt
                "$d/study" --staggered > staggered.csv
                "$d/study" --score staggered.csv > staggered-score.txt
                "$d/study" --wide staggered.csv > wide.txt
                "$d/study" --prior-wide > prior-wide.csv
                "$d/study" --score prior-wide.csv > prior-wide-score.txt
                "$d/study" --boundary prior-wide.csv > boundary.txt
                grep -Eq '^coordinate_estimate=[0-9]+\.[0-9]{6}$' score.txt
                test "$(wc -l < packing.csv)" -eq "$(( $(cut -d= -f2 replay.txt) + 1 ))"
                head -n 2 packing.csv > truncated.csv
                if "$d/study" --replay truncated.csv > refused.log 2>&1; then exit 1; fi
                if "$d/study" --score truncated.csv >> refused.log 2>&1; then exit 1; fi
                if "$d/study" --boundary truncated.csv >> refused.log 2>&1; then exit 1; fi
                if "$d/study" --wide truncated.csv >> refused.log 2>&1; then exit 1; fi
                grep -q 'invalid or unreadable' refused.log ;;
        esac
    fi
    date -u > finished
)
failed=0
while [ "$#" -gt 0 ]; do
    jobs=''
    for lane in 1 2 3; do
        if [ "$#" = 0 ]; then break; fi
        name=$1
        shift
        mkdir "$run/$name"
        study "$name" > "$run/$name/build.log" 2>&1 &
        jobs="$jobs $!:$name"
    done
    for pair in $jobs; do
        if wait "${pair%:*}"; then
            echo "passed ${pair#*:}" >> "$run/status"
        else
            echo "failed ${pair#*:}" >> "$run/status"
            failed=1
        fi
        tail -n 1 "$run/status"
    done
done
cmp "$run/build.sh" "$here/build.sh"
cmp "$run/check.sh" "$here/check.sh"
cd "$run"
if command -v shasum >/dev/null; then
    shasum -a 256 makoto-seed *.sh environment status */* > SHA256SUMS
else
    sha256sum makoto-seed *.sh environment status */* > SHA256SUMS
fi
exit "$failed"
