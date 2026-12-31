#!/bin/sh
# Run test cases and print one line for each: "ok NAME" or "FAIL NAME ...".
#   sh case.sh KIND SEED PROGRAMS FILE...
# same: both compilers accept the source and write the same bytes.
# refused: both refuse it. stricter: only the Core builder refuses it.
# agree: whatever the Core builder accepts, the seed writes identically.
# fault: the C compiled from Core stops with status 101.
# mutant: see mutant.mkt. The file name is NUMBER.EXPECTED-MESSAGE.
kind=$1 seed=$2 bin=$3
shift 3
work=$(mktemp -d "$bin/case.XXXXXXXX") || exit 2
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM

# The builder reports a refusal with status 1 and one line, and writes
# nothing. Any other status is an internal failure.
refusal() {
    [ "$core" = 1 ] && [ ! -s "$work/core.c" ] && grep -q '^core: byte [0-9]*: ' "$work/core.err"
}

for file do
    name=$(basename "$file") verdict=
    if [ "$kind" = mutant ]; then
        number=${name%%.*} message=${name#*.}
        { echo "$number"; cat "$file"; } | "$bin/mutant" > "$work/core.c" 2> "$work/core.err"
        core=$?
        "$seed" < "$file" > "$work/seed.c" 2> /dev/null || verdict='seed refused the source'
        if [ "$message" = corrupt ]; then
            case $core in 0|3|4) ;; *) verdict="status $core: $(cat "$work/core.err")" ;; esac
        elif [ "$number" = 0 ]; then
            [ "$core" = 0 ] && cmp -s "$work/seed.c" "$work/core.c" || verdict="the control differs"
        elif [ "$message" = misfit ]; then
            [ "$core" = 4 ] || verdict="status $core"
        elif [ "$message" = differs ]; then
            [ "$core" = 0 ] || verdict="status $core: $(cat "$work/core.err")"
            ! cmp -s "$work/seed.c" "$work/core.c" || verdict='the comparison missed the change'
        elif [ "$core" != 3 ] || [ "$(cat "$work/core.err")" != "ill-formed: $message" ]; then
            verdict="status $core: $(cat "$work/core.err")"
        fi
    else
        "$bin/main" < "$file" > "$work/core.c" 2> "$work/core.err"
        core=$?
        "$seed" < "$file" > "$work/seed.c" 2> /dev/null
        old=$?
        [ "$core" = 0 ] || refusal || verdict="status $core: $(cat "$work/core.err")"
        case $kind in
            same|fault)
                [ "$old" = 0 ] || verdict="seed status $old"
                [ "$core" = 0 ] || verdict="refused: $(cat "$work/core.err")" ;;
            refused)
                [ "$core" != 0 ] || verdict='accepted'
                [ "$old" != 0 ] || verdict='the seed accepts it' ;;
            stricter)
                [ "$core" != 0 ] || verdict='accepted'
                [ "$old" = 0 ] || verdict='the seed refuses it too' ;;
            agree) [ "$core" != 0 ] || [ "$old" = 0 ] || verdict='the seed refuses it' ;;
            *) verdict="unknown kind $kind" ;;
        esac
        if [ -z "$verdict" ] && [ "$core" = 0 ] && ! cmp "$work/seed.c" "$work/core.c" > "$work/cmp" 2>&1; then
            verdict="differs: $(cat "$work/cmp")"
        fi
        if [ -z "$verdict" ] && [ "$kind" = fault ]; then
            cc -std=c11 -o "$work/run" "$work/core.c" && "$work/run" > /dev/null 2> "$work/run.err"
            status=$?
            [ "$status" = 101 ] && grep -q 'runtime check failed' "$work/run.err" || verdict="ran with status $status"
        fi
    fi
    if [ -n "$verdict" ]; then echo "FAIL $kind $name $verdict"
    elif [ "$kind" = agree ] && [ "$core" != 0 ]; then echo "ok refused $name"
    else echo "ok $kind $name"
    fi
done
