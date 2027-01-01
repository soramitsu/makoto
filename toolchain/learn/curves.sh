#!/bin/sh
# Keep timed runs serial. For full curves start at most eight independent
# workers and publish only after all cases have completed successfully.
set -eu
solver=${1:?expected the compiled minimize example}
limit=$(getconf _NPROCESSORS_ONLN 2>/dev/null || echo 1)
case $limit in ''|0|1|*[!0-9]*) exec "$solver" --landscapes ;; esac
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-curves.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
pids=''
count=0
for i in 0 1 2 3 4 5 6 7; do
    "$solver" --landscapes --part "$i" > "$tmp/$i" &
    pids="$pids $!"
    count=$((count+1))
    if [ "$i" -eq 7 ] || [ "$count" -eq "$limit" ]; then
        failed=0
        for pid in $pids; do wait "$pid" || failed=1; done
        [ "$failed" -eq 0 ] || exit 1
        pids=''
        count=0
    fi
done
cat "$tmp"/[0-7]
