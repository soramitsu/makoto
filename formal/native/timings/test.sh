#!/bin/sh
# Exercise the same native checker used in the release binding. Generate
# complete sweeps independently of its size table and mutate one fact at a time.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/timing-tests.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" -eq 2 ] && [ "$1" = --seed ]; then
    root=$(CDPATH='' cd "$here/../../.." && pwd)
    sh "$root/toolchain/maintainer/reference-input.sh" "$here/src/main.mkt" "$tmp/src" \
        bytes decimal fs sha256 utf8 -- > "$tmp/input"
    "$2" < "$tmp/input" > "$tmp/check.c"
    check=$tmp/check_timings
    "${CC:-cc}" -std=c11 -O2 -fwrapv -fno-strict-aliasing "$tmp/check.c" -o "$check"
elif [ "$#" -eq 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build
    check=$tmp/target/debug/check_timings
else
    echo "usage: $0 [--seed PATH]" >&2
    exit 2
fi
cd "$tmp"
printf 'timing report test' > image
digest=$(shasum -a 256 < image | cut -d ' ' -f 1)
echo "Benchmark executable SHA-256 $digest" > identity

rows() {
    echo '3 alternating samples, 1 MiB'
    for text in ASCII multilingual; do
        for n in "$@"; do
            if [ "$text" = multilingual ] && [ "$n" -lt 2 ]; then continue; fi
            width=1
            if [ "$n" -ge 128 ]; then width=2; fi
            if [ "$n" -ge 16384 ]; then width=3; fi
            echo "encode prevalidated on both sides: $text, $((40 + n + width)) wire bytes"
            denom=$n
            if [ "$n" = 0 ]; then denom=1; fi
            for clock in elapsed thread; do
                echo "$n $((1048576 / denom)) $clock 10 20 n/a n/a 0.50 3/3 +10 100"
            done
        done
    done
}

rows 0 1 2 7 8 15 16 31 32 63 > small
cat identity small > short
rows 64 127 128 255 256 511 1023 4095 4096 4097 16383 16384 65492 > large
cat identity large > standard

accept() {
    "$check" image "$@" > report
    hash=$(shasum -a 256 < "$1" | cut -d ' ' -f 1)
    jq -e --arg hash "$hash" --arg digest "$digest" \
        '.image_sha256 == $digest and .log_sha256 == $hash' report >/dev/null
}

reject() {
    if "$check" image "$@" > report 2> error; then
        echo "unexpectedly accepted $*" >&2
        exit 1
    fi
    test ! -s report
}

accept standard
jq -e '.cases == 26 and .sweep == "standard" and .paired_samples_per_clock == 78
    and .case_process_medians_faster_on_both_clocks == 26
    and .paired_wins == {"thread":78,"elapsed":78}' report >/dev/null
accept short --sweep short
jq -e '.cases == 18 and .sweep == "short" and .paired_samples_per_clock == 54
    and .case_process_medians_faster_on_both_clocks == 18
    and .cpu_speedup_range == [2,2] and .elapsed_speedup_range == [2,2]' report >/dev/null
reject short
reject short --sweep unknown
reject standard --sweep short

# Preserve all losses, including ties. Reject the same log in strict mode.
sed '4s/10 20/20 20/' short > tie
reject tie --sweep short
grep -q 'did not win' error
accept tie --sweep short --record-all
jq -e '.case_process_medians_faster_on_both_clocks == 17
    and .case_process_medians_faster_by_clock == {"thread":18,"elapsed":17}
    and .elapsed_speedup_range == [1,2] and .medians_tied_or_faster_in_rust == [
    {"process":1,"text":"ASCII","bytes":0,"clock":"elapsed",
     "makoto_ns_per_frame":20,"rust_ns_per_frame":20}]' report >/dev/null

# One slower elapsed result must remain visible even when the case median wins.
{
    cat identity
    echo 'Benchmark process 1 of 3'
    sed '3s/10 20/40 20/' small
    echo 'Benchmark process 2 of 3'
    cat small
    echo 'Benchmark process 3 of 3'
    cat small
} > three
reject three --sweep short
accept three --record-all --sweep short
jq -e '.processes == 3 and .cases_faster_by_median_process_speedup == {"thread":18,"elapsed":18}
    and .elapsed_speedup_range == [2,2] and .medians_tied_or_faster_in_rust[0].process == 1
    and .case_process_medians_faster_by_clock == {"thread":54,"elapsed":53}
    and .paired_samples_per_clock == 162' report >/dev/null

# The two middle ratios 1/2 and 3/2 average to exactly 1.
{
    cat identity
    echo 'Benchmark process 1 of 2'
    sed '3s/10 20/40 20/' small
    echo 'Benchmark process 2 of 2'
    sed '3s/10 20/10.50 15.75/;3s,3/3,1/3,' small
} > two
accept two --sweep short --record-all
jq -e '.processes == 2 and .cases_faster_by_median_process_speedup == {"thread":18,"elapsed":17}
    and .elapsed_speedup_range == [1,2] and .paired_wins == {"thread":108,"elapsed":106}' report >/dev/null

# Include the complete column labels from each generation of the driver.
table() {
    head -n 1 "$1"
    echo " bytes iterations   clock Makoto(ns/op) $2(ns/op) Makoto(ns/B) $2(ns/B)    ratio Makoto-wins paired-saved-ns sum"
    tail -n +2 "$1"
}
sed '3s/10 20/20 20/' small > tied
for label in Rust Reference; do
    table tied "$label" > "$label"
    cat identity "$label" > labeled
    reject labeled --sweep short
    grep -q 'did not win' error
    accept labeled --sweep short --record-all
    if [ "$label" = Rust ]; then
        jq -e '(has("reference") | not) and (has("medians_tied_or_faster_in_reference") | not)
            and .medians_tied_or_faster_in_rust[0].rust_ns_per_frame == 20' report >/dev/null
    else
        jq -e '.reference == "makoto" and (has("medians_tied_or_faster_in_rust") | not)
            and .medians_tied_or_faster_in_reference == [
            {"process":1,"text":"ASCII","bytes":0,"clock":"elapsed",
             "makoto_ns_per_frame":20,"reference_ns_per_frame":20}]' report >/dev/null
    fi
done
{ cat identity; table large Reference; } > labeled
accept labeled
jq -e '.reference == "makoto" and .cases == 26 and .medians_tied_or_faster_in_reference == []' report >/dev/null
for edit in '3p' '3s,Reference(ns/B),Rust(ns/B),' '3s,Reference(ns/op),Rust(ns/op),' \
    '3s/Reference/Unknown/g' '3s/$/ extra/' '3s/clock/wrong/'
do
    sed "$edit" labeled > broken
    reject broken --record-all
done
paired() {
    cat identity
    echo 'Benchmark process 1 of 2'
    cat "$1"
    echo 'Benchmark process 2 of 2'
    cat "$2"
}
paired Reference Reference > labeled
accept labeled --sweep short --record-all
jq -e '.reference == "makoto" and .processes == 2
    and (.medians_tied_or_faster_in_reference | length) == 2' report >/dev/null
for other in Rust small; do
    paired Reference "$other" > broken
    reject broken --sweep short --record-all
    paired "$other" Reference > broken
    reject broken --sweep short --record-all
done

for edit in '4s/1048576/1/' '5s/100$/99/' '4s/100$/267386881/' \
    '1s/.$/x/' '1p' '2p' '2s/1 MiB/0 MiB/' '2s/3 alternating/0 alternating/' \
    '3s/41 wire/42 wire/' '3s/ASCII/multilingual/' '4d' '4p' '4s/elapsed/thread/' \
    '4s/10 20/nan 20/' '4s/10 20/10 inf/' '4s/10 20/0 20/' '4s/10 20/10 -1/' \
    '4s,3/3,4/3,' '4s,3/3,1/2,' '4s,3/3,-1/3,' '4s/$/ extra/' '$d'
do
    sed "$edit" short > broken
    reject broken --sweep short --record-all
done
for edit in '2d' '2s/1 of 2/2 of 2/' 's/2 of 2/2 of 3/' 's/2 of 2/1 of 2/' \
    '$s/100$/99/' '$d' '3s/1 MiB/2 MiB/' '3s/3 alternating/2 alternating/'
do
    sed "$edit" two > broken
    reject broken --sweep short --record-all
done
printf '\377\n' >> short
reject short --sweep short --record-all
echo 'Native timing report checks passed'
