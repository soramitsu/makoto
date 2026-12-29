#!/bin/sh
# Run the frozen numeric comparison and malformed archives without COCO.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")/.." && pwd -P)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
if [ -z "${COMPARE_DRIVER:-}" ]; then
    sh "$here/compare/build.sh" "$tmp/build"
    COMPARE_DRIVER=$tmp/build/target/debug/trial_compare
fi
case $COMPARE_DRIVER in /*) ;; *) COMPARE_DRIVER=$PWD/$COMPARE_DRIVER ;; esac
export COMPARE_DRIVER
if [ -d "$here/archives" ]; then cd "$here/archives"; else cd "$here"; fi

# Digests of the original reports cover headings, every number and rounding.
golden() {
    expected=$1
    shift
    "$here/compare.sh" "$@" > "$tmp/out"
    if command -v sha256sum >/dev/null 2>&1; then
        actual=$(sha256sum < "$tmp/out")
    else
        actual=$(shasum -a 256 < "$tmp/out")
    fi
    if [ "${actual%% *}" != "$expected" ]; then
        echo "unexpected output for compare.sh $* ($actual)" >&2
        exit 1
    fi
}
reject() {
    if "$here/compare.sh" "$@" > "$tmp/out" 2> "$tmp/err" || [ -s "$tmp/out" ]; then
        echo "accepted or printed a partial report for $*" >&2
        exit 1
    fi
}

golden fbbca70c481c3caf5f98aa351ff12d8b0f9ddab1fde9f9466228eb3c9963a013
golden 3b6df65ecc756b30f2a99048049a0df065788ea1c51f3ceeed4161dd5e0a16bd \
    paired-times --budget 1024 --repeats 6 --dimensions 20,40,80,160,320,640 \
    --functions 1-24 --instances 11-15 --previous retraced/trials.csv.gz --current trials.csv.gz paired.csv.gz
golden 27513db71406cfd9be692b2e6b886fe5be56ab498db48a75f5e0c334123cd211 \
    checkpoints --scaled --dimensions 320,640 --functions 16,19,24 --instances 66-85 validation.csv.gz
golden 9a8ddbe849a4e008ba545f891199d3266988bfeb1bcafc02e670249127bcfdee \
    short-timing --intervals --field stop50 short.csv.gz short-repeat.csv.gz
# This older set includes fractional checkpoint gaps with denominator 10^37.
golden 86a6a774cbffecc0fb820d7246751639ec9de2bc2fa0bee45a4424e3a448b487 \
    short-timing --intervals regions/coco.csv.gz
golden a94989c93b7afd2481332db43559d86268b3e2493d2da013df77d969822629b8 \
    overhead --batch-size 5 --precision 4 ridge6/overhead-swap-1.csv.gz
golden 29f9cf53c5443526c5a7b7da6f5f57b380691139c27e23d5de18534e962a2ff9 \
    overhead --batch-size 5 --precision 4 --ranges ridge6/overhead-normal-*.csv.gz ridge6/overhead-swap-*.csv.gz

# Two valid repeats, then duplicate, missing and inconsistent observations.
gzip -cd < validation.csv.gz > "$tmp/validation"
head -5 "$tmp/validation" > "$tmp/pair"
"$here/compare.sh" validation-runs --scaled --dimensions 640 --functions 24 --instances 85 "$tmp/pair"
reject validation-runs --budget 1024 "$tmp/pair"
reject validation-runs --budget 0 "$tmp/pair"
reject validation-runs --scaled --budget 2048 "$tmp/pair"
reject validation-runs --scaled --dimensions 320,640 --functions 24 --instances 85 "$tmp/pair"
reject validation-runs --instances 85-84 "$tmp/pair"
for edit in '2d' '2p' '2s/,1,0,0$/,2,0,0/' '2s/,956,/,957,/' '2s/,0,0$/,1,0/' \
    's/,0,0$/,0,1/' 's/,0,0$/,2049,0/' '2s/,64002485,/,0,/'; do
    sed "$edit" "$tmp/pair" > "$tmp/bad"
    reject validation-runs --scaled "$tmp/bad"
done
cut -d, -f1-22 "$tmp/pair" | head -2 > "$tmp/reference"
"$here/compare.sh" validation-runs --previous "$tmp/reference" --current "$tmp/reference" "$tmp/pair"
sed '2s/,956,/,957,/' "$tmp/reference" > "$tmp/bad"
reject validation-runs --previous "$tmp/reference" --current "$tmp/bad" "$tmp/pair"
sed '2d' "$tmp/pair" > "$tmp/bad"
reject short-timing "$tmp/bad"
sed '2p' overhead.csv > "$tmp/bad"
reject overhead "$tmp/bad"
sed '2d' overhead.csv > "$tmp/bad"
reject overhead "$tmp/bad"
reject overhead --batch-size 5 overhead.csv
reject median-interval 1 2 3 4 5
[ "$("$here/compare.sh" median-interval 5 2 1 6 4 3)" = '1.0 6.0' ]
echo 'Seven archive comparisons matched, including both solver orders. Pairing and interval controls passed.'
