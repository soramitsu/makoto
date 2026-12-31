# Every test and example of examples/0.2 in checked native code, for the
# scheduler seeds 0 to 15: the same cases as in the interpreter, all of them
# passed. The sanitizers are in service-sanitizers.sh.
. "$here/lib-package.sh"
kinds() { # MODE
    awk -v mode="\"mode\":\"$1\"" 'index($0, mode) && match($0, /"kind":"(test|example)"/) { kind = substr($0, RSTART + 8, RLENGTH - 9)
        match($0, /"name":"[^"]*"/); print kind, substr($0, RSTART + 8, RLENGTH - 9) }' said | sort > "cases.$1"
    # No case fails, is left out or comes twice.
    if grep "\"mode\":\"$1\"" said | grep -Eq '"passed":false|"skipped":true'; then cat said >&2; exit 1; fi
    must test -s "cases.$1"
    must test -z "$(uniq -d "cases.$1")"
}
native() { # ARGUMENT ...
    status=0
    "$tool" --message-format json --package "$name" test "$@" > said 2> errors || status=$?
    [ "$status" = 0 ] || { cat said errors >&2; echo "$0: $name $*: $status" >&2; exit 1; }
}
for name in amount split sorted router fees kvstore echo; do
    example $name
    for seed in 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15; do
        native --sched-seed $seed
        kinds interpreter
        cp cases.interpreter cases
        native --native --sched-seed $seed
        for mode in interpreter native; do
            kinds $mode
            must cmp cases.$mode cases
        done
    done
    record "$name: the cases of each seed" < cases
done
