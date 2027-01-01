#!/bin/sh
# Compare the pairs of functions in cases.txt and check each verdict.
# Usage: sh cases.sh MAKOTOC ENGINE [CASES]
# ENGINE is built from engine_main.mkt. MAKOTOC only checks the sources and
# prints their Core programs, so the equality rests on ENGINE alone.
set -eu
test "$#" -ge 2 || exit 2
front=$1 engine=$2
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../.." && pwd -P)
cases=${3:-$here/cases.txt}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-compare.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
mkdir "$tmp/cases" "$tmp/std" "$tmp/p" "$tmp/p/src"
cp "$root/std/intrinsics.spec.mkt" "$tmp/std/"
awk -v dir="$tmp/cases" -f "$here/cases.awk" "$cases"
cat > "$tmp/p/Kamotsu.toml" <<'END'
[package]
name = "compared"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"
[capabilities]
alloc = true
END
good=0 bad=0
wrong() { echo "$name $mode $a $b: $*" >&2; bad=$((bad+1)); }
while read -r at name mode a b verdict rest; do
    core=$tmp/cases/$at.core
    if [ ! -f "$core" ]; then
        cp "$tmp/cases/$at.mkt" "$tmp/p/src/main.mkt"
        if ! "$front" emit-core --std "$tmp/std" "$tmp/p" > "$core" 2> "$tmp/err"; then
            : > "$core"; wrong "the front end refuses the source"; sed -n 1,4p "$tmp/err" >&2; continue
        fi
    fi
    # MODE:PATH,PATH observes these values. refine:JSON is a policy.
    set --
    case $mode in
    refine:*) printf '%s' "${mode#*:}" > "$tmp/policy"; mode=refine; set -- "$tmp/policy" ;;
    *:*) more=${mode#*:}, mode=${mode%%:*}; while [ "$more" != , ] && [ -n "$more" ]; do set -- "$@" "${more%%,*}"; more=${more#*,}; done ;;
    esac
    rc=0
    "$engine" "$mode" "$core" "main::$a" "main::$b" "$@" > "$tmp/out" 2> "$tmp/err" || rc=$?
    if [ "$verdict" = no ]; then
        if [ "$rc" != 1 ] || [ -s "$tmp/out" ]; then wrong "expected a refusal, got $rc $(cat "$tmp/out" "$tmp/err")"; continue; fi
        case $(cat "$tmp/err") in *"$rest"*) ;; *) wrong "other reason: $(cat "$tmp/err")"; continue ;; esac
        good=$((good+1)); continue
    fi
    if [ "$rc" != 0 ]; then wrong "not proved: $(cat "$tmp/err")"; continue; fi
    found=yes
    for field in $rest; do
        case $field in '!'*|*'>='*|most:*|bits:*|bit:*|inputs:*)
            if ! awk -v want="$field" -f "$here/facts.awk" "$tmp/out"; then found=no; wrong "expected $field in $(cat "$tmp/out")"; fi
            continue ;;
        esac
        key=${field%%=*} value=${field#*=}
        case $value in [0-9[]*) ;; *) value=\"$value\" ;; esac
        case $(cat "$tmp/out") in *"\"$key\":$value,"*|*"\"$key\":$value}"*) ;; *) found=no; wrong "expected $field in $(cat "$tmp/out")" ;; esac
    done
    if [ "$found" = yes ]; then good=$((good+1)); fi
done < "$tmp/cases/list"
echo "$good comparisons as expected, $bad others"
test "$bad" = 0
