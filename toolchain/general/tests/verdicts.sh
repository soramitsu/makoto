#!/bin/sh
# verdicts.sh COMPILER FILE...: small programs that the general compiler accepts or refuses.
# A case begins with "#case accept" or "#case refuse LINE REASON". The program follows in the framed form.
# A refusal has status 1, no output and exactly one diagnostic. An accepted program is C text that a second run repeats.
set -eu
compiler=${1:?usage: verdicts.sh COMPILER FILE...}
shift
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-general.XXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
awk -v dir="$work" '
FNR == 1 { file = FILENAME; sub(/.*\//, "", file) }
/^#case / {
    if (path != "") close(path)
    path = sprintf("%s/%05d", dir, ++count)
    print FNR " " file " " substr($0, 7) > (path ".want")
    close(path ".want")
    start = 1
    next
}
{ print > path }' "$@"
passed=0
failed=0
for want in "$work"/*.want; do
    case_=${want%.want}
    read -r at file kind line reason < "$want"
    status=0
    "$compiler" < "$case_" > "$case_.c" 2> "$case_.err" || status=$?
    problem=
    if [ "$kind" = accept ]; then
        if [ "$status" != 0 ]; then problem="refused: $(cat "$case_.err")"
        elif [ -s "$case_.err" ]; then problem="accepted with a message: $(cat "$case_.err")"
        elif ! "$compiler" < "$case_" | cmp -s - "$case_.c"; then problem='two runs differ'
        fi
    elif [ "$status" = 0 ]; then problem='accepted'
    elif [ "$status" != 1 ]; then problem="status $status"
    elif [ -s "$case_.c" ]; then problem='refused with C text'
    elif [ "$(wc -l < "$case_.err")" -ne 1 ]; then problem='not exactly one diagnostic'
    elif ! grep -q -F ":$line: $reason" "$case_.err"; then problem="another reason: $(cat "$case_.err")"
    fi
    if [ -z "$problem" ]; then passed=$((passed + 1)); else
        failed=$((failed + 1))
        printf '%s:%s: %s %s %s: %s\n' "$file" "$at" "$kind" "$line" "$reason" "$problem"
    fi
    rm -f "$case_" "$case_.c" "$case_.err"
done
echo "$passed as expected, $failed not"
[ "$failed" = 0 ] && [ "$passed" -gt 0 ]
