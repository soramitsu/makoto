#!/bin/sh
# Run warm starts of `kamotsu learn` from the command line to the published
# package.
#   command-check.sh KAMOTSU PROGRAM [CASE ...]
# KAMOTSU is the package command. PROGRAM is the test program of build.sh,
# which reads the reports. The independent typed checks use MAKOTO_SEED
# (default target/toolchain/makoto-seed). Without a CASE all of them run.
#
# recorded.tar.gz has the packages of the cases over small integers and what
# the command built from revision 48cecfbf did with them: exit status, both
# outputs, and the names, modes and bytes of all files. Each case had a witness
# cache of its own. The native case checks the host and the measurements
# separately. The checkout is newer in two places, see `newer` and `tried`.
#
# That revision has no warm start over wide integers. What the cases wide-*
# expect are the assertions of crates/kamotsu/tests/learn/warm_wide.rs and
# crates/kamotsu/src/commands/learn/cases/published.rs.
set -eu
umask 022
[ "$#" -ge 2 ] || { echo "usage: command-check.sh KAMOTSU PROGRAM [CASE ...]" >&2; exit 2; }
absolute() { case $1 in /*) echo "$1" ;; *) echo "$PWD/$1" ;; esac; }
command=$(absolute "$1")
program=$(absolute "$2")
shift 2
wanted=" $* "
root=$(CDPATH='' cd "$(dirname "$0")/../../.." && pwd -P)
seed=$(absolute "${MAKOTO_SEED:-$root/target/toolchain/makoto-seed}")
tmp=$(mktemp -d "${TMPDIR:-/tmp}/lwarm-check.XXXXXXXX")
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
gzip -dc "$root/toolchain/learn/warm_command/recorded.tar.gz" | (cd "$tmp" && tar -xf -)
saved=$tmp/recorded
mkdir "$tmp/home"
export HOME="$tmp/home" TMPDIR="$tmp" LC_ALL=C
failed=0
count=0
name=
fail() { echo "command-check.sh: $name: $*" >&2; failed=1; }
asked() { [ "$wanted" = "  " ] || case $wanted in *" $1 "*) return 0 ;; *) return 1 ;; esac; }

# A private copy of a package in work/NAME/package, and a run in it.
prepare() {
    name=$1
    count=$((count+1))
    mkdir -p "$tmp/work/$name" "$tmp/cache/$name"
    cp -R "$2" "$tmp/work/$name/package"
    chmod -R u+w "$tmp/work/$name/package"
    cd "$tmp/work/$name/package"
}
run() {
    code=0
    XDG_CACHE_HOME=$tmp/cache/$name "$command" learn --warm-start "$@" --out ../out > ../stdout 2> ../stderr < /dev/null || code=$?
    if [ -e learn.json ] || [ -L learn.json ]; then fail "published a report in the input package"; fi
    if [ "$code" = 0 ] && [ -f ../out/learn.json ]; then
        # Keep the original bytes when stands_alone removes the report.
        cp ../out/learn.json ../report.json
        printf '%s\n' "$name" >> "$tmp/reports"
    fi
}
modes() { (cd "$1" && find . | sort | while read -r file; do printf '%s %s\n' "$(ls -ld "$file" | cut -c1-10)" "$file"; done); }
same() { cmp -s "$1" "$2" || { fail "$3 differs"; diff "$1" "$2" | sed -n 1,20p >&2; }; }
get() { "$program" get ../out/learn.json "$1"; }
is() {
    found=$(get "$1") || found='(nothing)'
    [ "$found" = "$2" ] || fail "$1 is $found, not $2"
}
less() { [ "$1" -lt "$2" ] || fail "$3: $1 is not less than $2"; }
# The published package passes its tests without the report.
stands_alone() {
    rm ../out/learn.json
    XDG_CACHE_HOME=$tmp/cache/$name "$command" --package ../out test > ../tests 2>&1 < /dev/null || { fail "the published package fails its tests"; tail -5 ../tests >&2; }
}

# The checkout is newer than the recorded command in one place. It also says in
# each trial of a model how many rows the last fit had (numeric.rs). Only an
# error tree uses others than the whole search.
newer() {
    awk '
        /^ *"refit_rows": / { rows = $2; sub(/,$/, "", rows) }
        { print }
        /^ *"rank": / { line = $0; sub(/"rank".*/, "", line); print line "\"refit_rows\": " rows "," }
    ' "$1" > "$2"
    # Messages in JSON have the report on one line.
    rows=$(sed -n 's/.*"refit_rows":\([0-9]*\).*/\1/p' "$2" | sed -n 1p)
    if [ -n "$rows" ]; then
        sed "s/\(\"rank\":[^,]*,\)\(\"rejection\"\)/\1\"refit_rows\":$rows,\2/g" "$2" > "$2.new"
        mv "$2.new" "$2"
    fi
}

# The automatic search of the checkout also tries error trees and boosted trees,
# after the others. Without those that lose it is the recorded one.
tried() {
    awk '
        /^ *"trials": \[$/ { print; match($0, /^ */); pad = sprintf("%" RLENGTH "s", ""); inside = 1; kept = 0; next }
        inside && $0 ~ "^" pad "\\],?$" { for (i = 1; i <= kept; i++) print block[i] (i < kept ? "," : ""); print; inside = 0; next }
        inside {
            if ($0 == pad "  {") { text = $0; lost = 0; other = 0; next }
            if ($0 ~ "^" pad "  },?$") { sub(/,$/, ""); if (!(lost && other)) block[++kept] = text "\n" $0; next }
            if ($0 ~ "^" pad "    \"rank\": null,$") lost = 1
            if ($0 ~ "^" pad "    \"family\": \"(boosted|error-tree)\",$") other = 1
            text = text "\n" $0
            next
        }
        { print }
    ' "$1"
}

# ---- Small integers, against the recorded command ------------------------------

while read -r entry package arguments; do
    asked "$entry" || continue
    prepare "$entry" "$saved/packages/$package"
    set -f
    # The arguments have no blanks.
    # shellcheck disable=SC2086
    set -- $arguments
    set +f
    run "$@"
    [ "$code" = "$(cat "$saved/$entry.status")" ] || fail "exit status $code"
    for file in Kamotsu.toml src; do diff -r "$saved/packages/$package/$file" "$file" > /dev/null || fail "the package itself changed"; done
    if [ ! -f "$saved/$entry.files" ]; then
        same "$saved/$entry.stdout" ../stdout "standard output"
        same "$saved/$entry.stderr" ../stderr "standard error"
        [ ! -e ../out ] && [ ! -L ../out ] || fail "a refused run published something"
        continue
    fi
    [ -f ../out/learn.json ] || { fail "nothing was published"; tail -5 ../stderr >&2; continue; }
    if [ "$entry" = native ]; then
        # All three attempts use the same monotonic clock and compiler flags.
        # The recording identifies the machine that made it.
        os=$(uname -s)
        case $os in
            Darwin) os=macos ;;
            Linux) os=linux ;;
            MINGW*|MSYS*|CYGWIN*) os=windows ;;
            *) fail "unsupported native host $os"; continue ;;
        esac
        arch=$(uname -m)
        case $arch in arm64|aarch64) arch=aarch64 ;; esac
        is attempts.# 3
        for i in 0 1 2; do
            is "attempts.$i.native.arch" "$arch"
            is "attempts.$i.native.os" "$os"
            for member in accepted optimization ranks strategy candidate_steps teacher_steps native.clock native.flags \
                native.measurement native.order native.pairs native.rows native.warmup_pairs; do
                is "attempts.$i.$member" "$("$program" get "$saved/native/learn.json" "attempts.$i.$member")"
            done
        done
        best=$(get selected_attempt)
        is model.strategy "$(get "attempts.$best.strategy")"
        is selection native
        is validation.selection_rows.# 4
        # The report has the mean of the four rows. Compare in picoseconds.
        for member in teacher_ns candidate_ns; do
            (for i in 0 1 2 3; do get "validation.selection_rows.$i.native.$member"; done; get "attempts.$best.native.$member") |
                awk 'NR < 5 { if ($1 <= 0) bad = 1; sum += $1 } NR == 5 { d = $1-sum/4; if (d < 0) d = -d; if (d >= 0.0001) bad = 1 } END { exit bad || NR != 5 }' ||
                fail "$member is not the mean of the rows"
        done
        get "attempts.$best.native.speedup" | awk '{ exit !($1 > 1) }' || fail "no speedup"
        stands_alone
        continue
    fi
    newer "$saved/$entry.stdout" ../wanted
    same ../wanted ../stdout "standard output"
    same "$saved/$entry.stderr" ../stderr "standard error"
    newer "$saved/$entry/learn.json" ../wanted
    if [ "$entry" = automatic ]; then tried ../out/learn.json > ../found; else cp ../out/learn.json ../found; fi
    same ../wanted ../found learn.json
    modes ../out > ../files
    same "$saved/$entry.files" ../files "the list of files"
    (cd "$saved/$entry" && find . -type f) | while read -r file; do
        [ "$file" = ./learn.json ] || cmp "$saved/$entry/$file" "../out/$file" || exit 1
    done || fail "a published file differs"
    if [ "$entry" = affine ]; then
        # Preserve the recorded human output above. A separate invocation
        # emits the learn record as JSON for comparison with the report.
        XDG_CACHE_HOME=$tmp/cache/$name "$command" learn --warm-start "$@" --message-format json --out ../json-out \
            > ../messages 2> ../messages.err < /dev/null || { fail "no JSON report"; tail -5 ../messages.err >&2; }
        same ../report.json ../json-out/learn.json "the JSON run's published report"
        stands_alone
        # The new function keeps its contract on a grid of inputs.
        {
            printf '\n#[test]\nfn grid() {\n'
            for input in 0 1 157 255; do for target in 0 1 7 123 255; do
                echo "    let r${input}_$target = y_learned($input, $target);"
                echo "    assert ($input as i16) - (r${input}_$target as i16) <= $target;"
            done; done
            echo '}'
        } >> ../out/src/x.mkt
    fi
    if [ "$entry" = affine ]; then
        XDG_CACHE_HOME=$tmp/cache/$name "$command" --package ../out test > ../tests 2>&1 < /dev/null || { fail "the grid failed"; tail -5 ../tests >&2; }
        grep 'grid \.\.\. ok' ../tests > /dev/null || fail "the grid did not run"
    else
        stands_alone
    fi
done < "$saved/cases.txt"

# ---- Wide integers, against the assertions of the tests ---------------------------

wide=$root/examples/learn-warm-start-wide
# learned ITEM: the members that every published wide start has.
learned() {
    [ "$code" = 0 ] && [ -f ../out/learn.json ] || { fail "exit status $code"; tail -5 ../stderr >&2; return 1; }
    is item "$1"
    is as "$1_learned"
    is generated_target.contract teacher
    is proof.assumptions 0
    is model.target target
}
refused() {
    [ "$code" = 1 ] || fail "exit status $code"
    grep -F "$1" ../stderr > /dev/null || { fail "no message with: $1"; tail -5 ../stderr >&2; }
    [ ! -e ../out ] && [ ! -L ../out ] || fail "a refused run published something"
}
# Fifteen pairs near a base, ten of them asked for, two set aside.
probed() {
    is validation.probes.pool_size 15
    is validation.inputs 10
    is validation.seed.inputs 8
    is validation.seed.exact 8
    is validation.selection_rows.# 2
    for i in 0 1; do
        row=validation.selection_rows.$i
        tr -d ' \n' < "$1" | grep -F "$(get $row.input)" > /dev/null || fail "row $i is none of the inputs"
        is $row.teacher "$(get $row.input.1)"
        is $row.result "$(get $row.teacher)"
    done
}
faster() {
    i=0
    while [ "$i" -lt "$(get validation.selection_rows.#)" ]; do
        less "$(get "validation.selection_rows.$i.candidate_steps")" "$(get "validation.selection_rows.$i.teacher_steps")" "steps of row $i"
        i=$((i+1))
    done
}

# exact_cases of warm_wide.rs
exact() {
    asked "$1" || return 0
    prepare "$1" "$2"
    item=$3
    cp "$saved/rows/$4" calls.json
    run --item "$item" --inputs calls.json --probes 10 --architecture affine --max-error 0 --selection "$5"
    learned "$item" || return 0
    is model.seed.family affine
    is validation.seed.max_error 0
    probed calls.json
    faster
    if [ "$5" = native ]; then
        for i in 0 1; do get "validation.selection_rows.$i.native.candidate_ns" | awk '{ exit !($1 > 0) }' || fail "row $i has no time"; done
    fi
    stands_alone
}
exact wide-trim64 "$wide" wide::trim64 trim64.json static
exact wide-trim128 "$wide" wide::trim128 trim128.json static
exact wide-signed "$wide" wide::trim_signed trim_signed.json static
exact wide-unsigned "$wide" wide::trim_unsigned trim_unsigned.json native
exact wide-u256 "$root/examples/learn-warm-start-u256" x::y u256.json static

if asked wide-generated; then
    prepare wide-generated "$wide"
    run --item wide::trim_signed --samples 32 --selection static --max-error 0
    if learned wide::trim_signed; then
        is validation.sampling generated
        is validation.seed.exact 25
        is validation.selection_rows.# 7
        less "$(get validation.candidate_steps)" "$(get validation.teacher_steps)" steps
    fi
fi
if asked wide-bounds; then
    prepare wide-bounds "$wide"
    run --item wide::trim_unsigned --samples 32 --selection static --max-error 0
    if learned wide::trim_unsigned; then
        is validation.sampling generated
        is validation.seed.exact 25
        is validation.selection_rows.# 7
        for i in 0 1 2 3 4 5 6; do
            row=validation.selection_rows.$i
            a=$(get $row.input.0)
            b=$(get $row.input.1)
            # The smaller of two natural numbers of any length.
            least=$b
            if [ "${#a}" -lt "${#b}" ] || { [ "${#a}" -eq "${#b}" ] && [ "$(printf '%s\n%s\n' "$a" "$b" | LC_ALL=C sort | sed -n 1p)" = "$a" ]; }; then least=$a; fi
            is $row.result "$least"
        done
    fi
fi
if asked wide-adjacent; then
    prepare wide-adjacent "$wide"
    cp "$saved/rows/adjacent.json" rows.json
    set -- --item wide::trim_signed --selection static --inputs rows.json --probes 10 --max-error 0
    run "$@" --architecture constant
    refused "training error budget"
    run "$@"
    if learned wide::trim_signed; then probed rows.json; fi
fi
if asked wide-half; then
    prepare wide-half "$saved/packages/half"
    cp "$saved/rows/half.json" calls.json
    run --item wide::half --architecture affine --max-error 0 --inputs calls.json --selection static
    if learned wide::half; then
        is model.seed.model.divisor 2
        i=0
        # half.txt has each target with its half.
        while [ "$i" -lt "$(get validation.selection_rows.#)" ]; do
            target=$(get "validation.selection_rows.$i.input.1")
            is "validation.selection_rows.$i.result" "$(sed -n "s/^$target //p" "$saved/rows/half.txt")"
            i=$((i+1))
        done
    fi
fi
if asked wide-refused; then
    for entry in "trim64 bad64.json u64" "trim128 bad128.json u128" "trim_unsigned badu.json BigUint"; do
        # shellcheck disable=SC2086
        set -- $entry
        prepare "wide-refused-$1" "$wide"
        cp "$saved/rows/$2" bad.json
        run --item "wide::$1" --inputs bad.json
        refused "outside the range of $3"
    done
    prepare wide-refused-error "$wide"
    cp "$saved/rows/hard.json" .
    # 2^280
    run --max-error 1942668892225729070919461906823518906642406839052139521251812409738904285205208498176 --item wide::trim_unsigned \
        --architecture constant --inputs hard.json
    refused "training error budget"
fi
if asked wide-legacy; then
    prepare wide-legacy "$saved/packages/legacy"
    run --item x::y --architecture affine --samples 64 --selection static --max-error 0
    if learned x::y; then
        is validation.seed.max_error 0
        ! grep BigInt ../out/src/x.mkt > /dev/null || fail "the package has no BigInt"
        i=0
        while [ "$i" -lt "$(get validation.selection_rows.#)" ]; do
            # bc has no limit of 64 bits.
            want=$(printf 'd = %s - %s\nif (d < 0) d = 0\nd\n' "$(get "validation.selection_rows.$i.input.0")" "$(get "validation.selection_rows.$i.input.1")" | bc)
            is "validation.selection_rows.$i.result" "$want"
            i=$((i+1))
        done
    fi
fi

if [ -s "$tmp/reports" ]; then
    sh "$root/toolchain/learn/warm_command/report_build.sh" "$seed" "$tmp/reports-test"
    while read -r name; do
        cd "$tmp/work/$name"
        "$tmp/reports-test" "$name" || fail "report checks failed"
    done < "$tmp/reports"
fi
[ "$count" -gt 0 ] || fail "no matching case"
[ "$failed" = 0 ] || exit 1
echo "$count warm starts passed"
