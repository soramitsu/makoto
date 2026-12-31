#!/bin/sh
# Read expected byte counts and labels in display order. A dash denotes a fit.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
study=$1
seed=$2
case $study in
    sequence|stream|stop|predicate|function|generalize) ;;
    *) exit 2 ;;
esac
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-$study-check.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$tmp/rows"
sh "$here/hidden-build.sh" "$seed" "$study" "$tmp/bench" "$tmp/tests"
"$tmp/tests"
if [ "${SANITIZE:-0}" != 1 ]; then
    # Exercise deep trees independently of the graph fit workspace.
    # Sanitizers add their own stack frames and run these cases in tests.
    case "$study" in
        sequence|stream|stop) (ulimit -s 64 && "$tmp/bench" --stack-check) ;;
    esac
fi
"$tmp/bench" > "$tmp/text"
"$tmp/bench" --jsonl > "$tmp/jsonl"

check_reports() {
    LC_ALL=C awk -v study="$study" '
function samples(item,    i,s) {
    s = item
    for (i = 1; i < 16; i++) s = s ", " item
    return "\\[" s "\\]"
}
function invalid() {
    print "unexpected " study " output in " FILENAME " at row " FNR, $0
    failed = 1
    exit 1
}
BEGIN {
    integer = "(0|[1-9][0-9]*)"
    tenth = "^" integer "[.][0-9]$"
    hundredth = "^" integer "[.][0-9][0-9]$"
    calls = "1"
    cap = study != "sequence" ? 32768 : 65536
    fitLine = study != "sequence" ? "Fit %-42s %10s µs" : "Fit %-40s %10s µs"
    prediction = study != "sequence" ? "    %-42s %11s → %11s ns  %7s×" : "    %-40s %10s → %10s ns   %6s×"
    for (n = 2; n <= cap; n *= 2) calls = calls "|" n
    batches = samples(integer)
    pairs = samples("\\[" integer ", " integer "\\]")
}
FILENAME == ARGV[1] {
    split($0, field, /[|]/)
    bytes[++count] = field[1]
    label[count] = field[2]
    next
}
FNR > count { invalid() }
{
    name = label[FNR]
    fit = bytes[FNR] == "-"
}
FILENAME == ARGV[2] {
    textRows++
    if (NF < 5) invalid()
    if (fit) {
        a = $(NF-1)
        if (a !~ hundredth || $0 != sprintf(fitLine, name, a)) invalid()
    } else {
        a = $(NF-4)
        b = $(NF-2)
        ratio = $NF
        sub(/×$/, "", ratio)
        if (a !~ tenth || b !~ tenth || ratio !~ hundredth ||
            $0 != sprintf(prediction, name, a, b, ratio)) invalid()
    }
    next
}
{
    kind = fit ? "fit" : "predict"
    # Labels can contain parentheses. Compare the prefix literally.
    prefix = "{\"" kind "\":\"" name "\",\"calls\":"
    if (index($0, prefix) != 1) invalid()
    start = "^(" calls "),"
    if (fit) payload = "\"batch_ns\":" batches
    else payload = "\"output_bytes\":" bytes[FNR] ",\"paired_batch_ns\":" pairs
    if (substr($0, length(prefix)+1) !~ (start payload "[}]$")) invalid()
}
END {
    if (!failed && (count == 0 || NR != count*3)) {
        print "expected", count, "rows per mode, got", textRows+0, "text and", NR-count-textRows, "JSONL"
        exit 1
    }
}
' "$tmp/rows" "$tmp/text" "$1" >&2
}
check_reports "$tmp/jsonl"
if [ "$study" = generalize ]; then
    # A regex built from the label would accept this altered name.
    sed '/odd tree /s/[()]//g' "$tmp/jsonl" > "$tmp/altered"
    if check_reports "$tmp/altered" 2>"$tmp/reason"; then
        echo "accepted an altered tree label" >&2
        exit 1
    fi
    grep -F 'unexpected generalize output' "$tmp/reason" >/dev/null
fi
cat "$tmp/text"
