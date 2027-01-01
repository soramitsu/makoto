#!/bin/sh
# bytes.sh COMPILER: sources that a text file cannot show: NUL, lone carriage returns, broken UTF-8, a byte-order mark.
set -eu
compiler=${1:?usage: bytes.sh COMPILER}
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-general.XXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
bad=0
count=0
# check VERDICT REASON SOURCE, where SOURCE is a format of printf
check() {
    count=$((count + 1))
    # shellcheck disable=SC2059
    printf "$3" > "$work/in"
    status=0
    "$compiler" < "$work/in" > "$work/out" 2> "$work/err" || status=$?
    if [ "$1" = accept ]; then
        [ "$status" = 0 ] && [ ! -s "$work/err" ] && return
    else
        [ "$status" = 1 ] && [ ! -s "$work/out" ] && [ "$(wc -l < "$work/err")" -eq 1 ] && grep -q -F ": $2" "$work/err" && return
    fi
    echo "case $count: status $status: $(head -c 200 "$work/err")"
    bad=$((bad + 1))
}
text='a source file is UTF-8 text without NUL bytes and lone carriage returns'
check refuse "$text" 'fn main() { } // a\000b\n'
check refuse 'no valid token starts here' 'fn main() uses io { print_str("\000"); }\n'
check refuse "$text" 'fn main() { }\r// x\n'
check refuse "$text" 'fn main() { }\r'
check refuse "$text" 'fn main() { } // \377\n'
check refuse "$text" 'fn main() { } // \300\257 overlong\n'
check refuse "$text" 'fn main() { } // \355\240\200 surrogate\n'
check refuse "$text" 'fn main() { } // \364\220\200\200 too large\n'
check refuse "$text" 'fn main() { } // \342\202'
check refuse 'no valid token starts here' '\357\273\277fn main() { }\n'
check refuse 'no valid token starts here' 'fn main() { }\f\n'
check refuse 'no valid token starts here' 'fn main() { let \303\251 = 1; }\n'
check accept '' 'fn main() { }\r\n// line\r\n'
check accept '' 'fn main() uses io { print_str("\303\251 \342\202\254 \360\237\231\202"); }\n'
echo "$((count - bad)) of $count sources as expected"
[ "$bad" = 0 ]
