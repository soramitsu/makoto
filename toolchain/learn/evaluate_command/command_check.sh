#!/bin/sh
# Check `kamotsu learn --evaluate` against recorded answers.
#   command_check.sh KAMOTSU [GROUP ...]
# KAMOTSU is the package program with the programs that it starts beside it.
# recorded/GROUP.txt has what kamotsu at revision 48cecfbf printed for the
# packages of recorded/packages.txt, and its exit status:
#   options   usage errors, which come before the package is read
#   compare   rows, numbers, errors and limits of one package
#   shapes    the types and effects that a function may have
#   limits    preconditions, steps, call depth and packages without a proof
#   saved     models that the same revision had learned
#   places    packages and files in other directories and behind links
#   sizes     the bounds of the input files, which are made here
# Standard output, standard error and the status are compared whole, except
# for the lines that count the searches and the reused entries of the proof
# store. A usage error is followed by the help text, of which only the reason
# is compared. The packages with learned functions are the files that
# `kamotsu learn --out` wrote.
set -eu
if [ "$#" -lt 1 ]; then echo "usage: command_check.sh KAMOTSU [GROUP ...]" >&2; exit 2; fi
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
program=$(CDPATH='' cd "$(dirname "$1")" && pwd -P)/$(basename "$1")
shift
if [ "$#" = 0 ]; then set -- options compare shapes limits saved places sizes; fi
tmp=$(mktemp -d "${TMPDIR:-/tmp}/learn-evaluate.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
export LC_ALL=C XDG_CACHE_HOME="$tmp/cache"
# The words of a case have no pattern to expand.
set -f

# A line that starts with a bar ends with a newline, one with > does not.
unpack() {
    file=
    while IFS= read -r line; do
        case "$line" in
            'file: '*) file=$tmp/work/${line#file: }; mkdir -p "$(dirname "$file")"; : > "$file" ;;
            '|'*) printf '%b\n' "${line#?}" >> "$file" ;;
            '>'*) printf '%b' "${line#?}" >> "$file" ;;
            *) echo "unknown line $line" >&2; exit 1 ;;
        esac
    done < "$here/recorded/packages.txt"
    ln -s unit.json "$tmp/work/costs/link.json"
    ln -s absent.json "$tmp/work/costs/loose.json"
    ln -s src "$tmp/work/costs/folder.json"
}

counted() { grep -v -e ' native witnesses for ' -e '"message":"native witnesses for ' -e '"kind":"witness-cache"' "$1" > "$2" || [ "$?" = 1 ]; }

total=0
failed=0
answer() { # STATUS ARGUMENT ... in the package, against $tmp/out.want and $tmp/err.want
    want=$1
    shift
    total=$((total+1))
    code=0
    (cd "$tmp/work/$package" && "$program" "$@") > "$tmp/out.all" 2> "$tmp/err.all" || code=$?
    counted "$tmp/out.all" "$tmp/out"
    counted "$tmp/err.all" "$tmp/err"
    if [ "$want" = 2 ]; then head -n 1 "$tmp/err.all" > "$tmp/err"; fi
    if [ "$code" = "$want" ] && cmp -s "$tmp/out" "$tmp/out.want" && cmp -s "$tmp/err" "$tmp/err.want"; then return 0; fi
    failed=$((failed+1))
    echo "different answer in $package (exit $code, not $want): $(printf '%s ' "$@" | head -c 300)"
    diff "$tmp/out.want" "$tmp/out" | head -c 1500 || true
    diff "$tmp/err.want" "$tmp/err" | head -c 1500 || true
}

replay() {
    package=
    while IFS= read -r line; do
        text=${line#*: }
        case "$line" in
            'in: '*) package=$text; : > "$tmp/out.want"; : > "$tmp/err.want" ;;
            'run: '*) words=$text ;;
            'exit: '*) status=$text ;;
            'out: '*) printf '%b\n' "$text" >> "$tmp/out.want" ;;
            'err: '*) printf '%b\n' "$text" >> "$tmp/err.want" ;;
            '')
                set --
                for word in $words; do set -- "$@" "$(printf '%b' "$word")"; done
                answer "$status" "$@" ;;
            *) echo "unknown line $line" >&2; exit 1 ;;
        esac
    done < "$here/recorded/$1.txt"
}

# Generate large inputs locally. Compare the status, output line count,
# checksum and byte count, and any error lines.
sizes() {
    package=costs
    cd "$tmp/work/$package"
    awk 'BEGIN { printf "["; for (i = 0; i < 65536; i++) printf "%s[%d,%d]", i ? "," : "", i, i%256; printf "]" }' > most.json
    awk 'BEGIN { printf "["; for (i = 0; i <= 65536; i++) printf "%s[%d,%d]", i ? "," : "", i, i%256; printf "]" }' > more.json
    { printf '[["'; head -c 65536 /dev/zero | tr '\0' 9; printf '",1]]'; } > long.json
    { printf '[["'; head -c 65537 /dev/zero | tr '\0' 9; printf '",1]]'; } > longer.json
    { printf '[[5,7]]'; head -c 16777209 /dev/zero | tr '\0' ' '; } > full.json
    { cat full.json; printf ' '; } > fuller.json
    while IFS= read -r line; do
        file=${line%% *}
        text=${line#* }
        total=$((total+1))
        code=0
        "$program" learn --evaluate --item cost::cost --inputs "$file" > "$tmp/out" 2> "$tmp/err" || code=$?
        got="$code $(wc -l < "$tmp/out" | tr -d ' ') $(cat "$tmp/out" | cksum | tr ' ' -) $(grep '^error' "$tmp/err" || true)"
        if [ "$got" != "$text" ]; then
            failed=$((failed+1))
            echo "different answer for $file: $got, not $text"
        fi
    done < "$here/recorded/sizes.txt"
    cd "$here"
}

unpack
for group do
    before=$total
    if [ "$group" = sizes ]; then
        sizes
        recorded=$(wc -l < "$here/recorded/sizes.txt")
    else
        replay "$group"
        recorded=$(grep -c '^run: ' "$here/recorded/$group.txt")
    fi
    if [ "$((total-before))" -ne "$recorded" ]; then
        echo "$group: ran $((total-before)) of $recorded recorded cases" >&2
        exit 1
    fi
    echo "$group: $((total-before)) answers"
done
if [ "$failed" != 0 ]; then echo "$failed of $total evaluations have a different answer" >&2; exit 1; fi
echo "Evaluations: $total recorded answers passed"
