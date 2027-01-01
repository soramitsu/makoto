#!/bin/sh
# Send many mixed requests to the demo server and watch its memory.
#
# usage: soak.sh DEMO PEER [TOTAL [REQUESTS]]
#
# DEMO is the program built from demo/ and PEER the one from peer/. PEER sends
# TOTAL requests (200000) on 16 connections and replaces each connection after
# REQUESTS requests (500). It checks every answer. `ps` reads the resident size
# of the server four times a second.
#
# The run passes when every answer was right, the server stops cleanly, and its
# memory is flat after the first tenth of the requests: the median of the last
# fifth of the samples is at most 2 MiB above the median of the first fifth, and
# the least-squares slope is at most 64 KiB for 10,000 requests. With far fewer
# requests than 200000 one or two new pages can already exceed that slope.
set -eu
usage() {
    echo "usage: $0 DEMO PEER [TOTAL [REQUESTS]]" >&2
    exit 2
}
[ "$#" -ge 2 ] && [ "$#" -le 4 ] || usage
demo=$1
peer=$2
total=${3:-200000}
limit=${4:-500}
case $total$limit in
*[!0-9]*) usage ;;
esac
for program in "$demo" "$peer"; do
    if [ ! -x "$program" ]; then
        echo "$0: $program is not a program" >&2
        exit 1
    fi
done
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/actix-soak.XXXXXXXX")
# shellcheck source=server.sh
. "$here/server.sh"
client=
finish() {
    if [ -n "$client" ]; then kill "$client" 2> /dev/null || :; fi
    drop_server
    rm -rf "$work"
}
trap finish EXIT
trap 'exit 1' HUP INT TERM

start_server c
"$peer" soak "$port" "$total" "$limit" > "$work/answers" 2> "$work/errors" &
client=$!
began=$(date +%s)
# The output of the peer has one line for each answer.
while kill -0 "$client" 2> /dev/null; do
    size=$(ps -o rss= -p "$server" || echo 0)
    echo "$(wc -l < "$work/answers") $size" >> "$work/samples"
    sleep 0.25
done
status=0
wait "$client" || status=$?
client=
spent=$(($(date +%s) - began))
answers=$(grep -c '^[0-9][0-9]*$' "$work/answers" || :)
stop_server

echo "$answers answers in $spent s, $(tail -n 1 "$work/answers")"
head -n 10 "$work/errors"
echo "server exit $ended: $(tail -n 1 "$work/server.c")"
good=true
[ "$status" -eq 0 ] || good=false
[ "$answers" -eq "$total" ] || good=false
[ "$ended" -eq 0 ] || good=false
grep -q 'stopped graceful true' "$work/server.c" || good=false

awk -v total="$total" '
    BEGIN { n = 0 }
    function median(from, count,    i, j, held, list) {
        for (i = 0; i < count; i++) list[i] = size[from + i]
        for (i = 1; i < count; i++) {
            held = list[i]
            for (j = i - 1; j >= 0 && list[j] > held; j--) list[j + 1] = list[j]
            list[j + 1] = held
        }
        return list[int(count / 2)]
    }
    # Samples from before the first tenth or after the last answer do not count.
    $1 >= int(total / 10) && $1 < total && $2 > 0 {
        at[n] = $1; size[n] = $2; n++; mx += $1; my += $2
    }
    END {
        if (n < 10) { print "too few samples after the first tenth: " n + 0; exit 1 }
        fifth = int(n / 5)
        first = median(0, fifth); last = median(n - fifth, fifth)
        mx /= n; my /= n
        for (i = 0; i < n; i++) { sxx += (at[i] - mx) ^ 2; sxy += (at[i] - mx) * (size[i] - my) }
        slope = sxx > 0 ? sxy / sxx * 10000 : 0
        printf "%d samples, first fifth %d KiB, last fifth %d KiB, slope %.1f KiB for 10,000 requests\n", n, first, last, slope
        if (last - first > 2048 || slope > 64) { print "the memory is not flat"; exit 1 }
    }' "$work/samples" || good=false

if ! "$good"; then
    echo FAIL
    exit 1
fi
echo PASS
