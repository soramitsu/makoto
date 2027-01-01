#!/bin/sh
# Compare the Core pairs of pairs.txt and check the verdicts and Lean texts.
# Usage: sh pairs.sh ENGINE
# ENGINE is built from engine_main.mkt.
set -eu
test "$#" = 1 || exit 2
engine=$1
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-compare.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
good=0 bad=0 name='' mode='' text=''
wrong() { echo "$name $mode: $*" >&2; bad=$((bad+1)); }
run() { rc=0; "$engine" "$@" > "$tmp/out" 2> "$tmp/err" || rc=$?; }
compare() {
    mode=$1 verdict=$2 rest=$3
    core=$here/pairs/$name.json
    # depth:MORE:STEP is a program of depth.awk.
    case $name in depth:*)
        part=${name#depth:}; core=$tmp/core
        awk -v depth=32 -v more="${part%:*}" -v step="${part#*:}" -f "$here/depth.awk" > "$core" ;;
    esac
    rm -f "$tmp/lean" "$tmp/again"
    case $mode in
    refine:*) printf '%s' "${mode#*:}" > "$tmp/policy"; run refine "$core" test::left test::right "$tmp/policy" ;;
    back:*) printf '%s' "${mode#*:}" > "$tmp/policy"; run refine "$core" test::right test::left "$tmp/policy" ;;
    # The exact number of steps is enough, and one less is not.
    steps)
        mode=refine policy='"deadline_policy":null,"laws":null,"metrics":[],"mode":"timed","predicates":[],"resources":null,"states":[],"use_contracts":false,"via":[]}'
        echo "{\"deadline\":1000,$policy" > "$tmp/policy"; run refine "$core" test::left test::right "$tmp/policy"
        steps=$(sed -n 's/.*"candidate_maximum":{[^}]*"steps":\([0-9]*\)[,}].*/\1/p' "$tmp/out")
        if [ -z "$steps" ] || [ "$steps" -lt 64 ]; then wrong "$steps steps $(cat "$tmp/err")"; return; fi
        echo "{\"deadline\":$((steps-1)),$policy" > "$tmp/policy"; run refine "$core" test::left test::right "$tmp/policy"
        if [ "$rc" != 1 ] || [ -s "$tmp/out" ]; then wrong "proved with $((steps-1)) steps"; return; fi
        echo "{\"deadline\":$steps,$policy" > "$tmp/policy"; run refine "$core" test::left test::right "$tmp/policy" ;;
    *:*) run "${mode%%:*}" "$core" test::left test::right "${mode#*:}" ;;
    lean|traced)
        run "$mode" "$core" test::left test::right "$tmp/lean"
        if [ "$rc" = 0 ]; then "$engine" "$mode" "$core" test::left test::right "$tmp/again" > /dev/null; cmp "$tmp/lean" "$tmp/again" || wrong "another text for the same pair"; fi ;;
    *) run "$mode" "$core" test::left test::right ;;
    esac
    if [ -f "$tmp/lean" ]; then text=$(cat "$tmp/lean"); else text=$(cat "$tmp/out"); fi
    if [ "$verdict" = no ]; then
        if [ "$rc" != 1 ] || [ -s "$tmp/out" ]; then wrong "expected a refusal, got $rc $(cat "$tmp/out" "$tmp/err")"; return; fi
        case $(cat "$tmp/err") in *"$rest"*) good=$((good+1)) ;; *) wrong "other reason: $(cat "$tmp/err")" ;; esac
        return
    fi
    if [ "$rc" != 0 ]; then wrong "not proved: $(cat "$tmp/err")"; return; fi
    for field in $rest; do
        key=${field%%=*} value=${field#*=}
        case $value in [0-9[{]*) ;; *) value=\"$value\" ;; esac
        case $(cat "$tmp/out") in *"\"$key\":$value,"*|*"\"$key\":$value}"*) ;; *) wrong "expected $field in $(cat "$tmp/out")"; return ;; esac
    done
    good=$((good+1))
}
while IFS= read -r line; do
    case $line in
    ';'*) ;;
    '== '*) name=${line#== } ;;
    '-- '*)
        rest=${line#-- }; mode=${rest%% *}; rest=${rest#* }; verdict=${rest%% *}
        case $rest in *' '*) rest=${rest#* } ;; *) rest= ;; esac
        compare "$mode" "$verdict" "$rest" ;;
    '+ '*) case $text in *"${line#+ }"*) good=$((good+1)) ;; *) wrong "no text ${line#+ }" ;; esac ;;
    '> '*) first=${line#> }; case $text in *"${first%% ~> *}"*"${first#* ~> }"*) good=$((good+1)) ;; *) wrong "no texts in the order ${line#> }" ;; esac ;;
    '! '*) case $text in *"${line#! }"*) wrong "has the text ${line#! }" ;; *) good=$((good+1)) ;; esac ;;
    *) echo "pairs.txt: $line" >&2; exit 2 ;;
    esac
done < "$here/pairs.txt"
echo "$good checks of Core pairs as expected, $bad others"
test "$bad" = 0
