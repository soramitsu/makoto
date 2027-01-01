# Two generators as native programs. The digests of their files are those that
# the original generators gave. They refuse arguments and inputs that are
# not what they expect, and leave no output then. They use modules of std that
# are newer than the reference program, so service-generators.txt has no line
# of it: what each run does is stated here.
. "$here/lib.sh"
start() { # EXAMPLE PROGRAM
    copy "$root/examples/$1" program
    chmod -R u+w program
    "$tool" --message-format json --package program build > said 2>&1 || { cat said >&2; exit 1; }
    must test -x "$2"
    note "$1 is built"
}
gives() { # yes|no ARGUMENT ...
    want=$1
    shift
    status=0
    "$binary" "$@" > said 2>&1 || status=$?
    case "$want:$status" in yes:0|no:[1-9]*) ;; *) echo "$0: $* ended with $status" >&2; cat said >&2; exit 1 ;; esac
    # A signal is no answer.
    must test "$status" -lt 128
    note "$*: $([ "$want" = yes ] && echo done || echo refused)"
}
sum() { must test "$(sha < "$1")" = "$2"; note "$1 has its digest"; }

binary=$work/program/target/debug/pixel_data
start metal-map/data "$binary"
pixels() {
    sum 'nested/data set/pixels.bin' 3498910cf39f146430cccf9c139644622ff9d0028570ff2e24739475f35180b6
    sum 'nested/data set/expected.bin' 5e7e317982117ec3e50fa72cd33a1987780ea17e22363537308d3040d0da7bb2
}
gives no 'nested/data set' extra
must test ! -e nested
gives yes 'nested/data set'
pixels
printf stale > 'nested/data set/pixels.bin'
printf stale > 'nested/data set/expected.bin'
gives yes 'nested/data set/'
pixels
gives no 'nested/data set/pixels.bin'
pixels

rm -rf program
binary=$work/program/target/debug/graph_fixture
start learn-function-table/fixture "$binary"
graph=examples/learn-function-graph
copy "$root/$graph" $graph
chmod -R u+w $graph
gives no teacher $graph extra
must test ! -e teacher
gives yes teacher
gives no teacher
sum teacher/Kamotsu.toml 99e1e6ac0a8c015c102d7684c1f0cbfc42c4d53a0d2145ff898f20f9feb9389f
sum teacher/src/flow.mkt 80bca32b148b3e2b01dba334d0bc4b71c0ba6346581e28e193d8964cc64e5486
sum teacher/src/flow.spec.mkt 0b3d4c14674c3b344576e80e7dda8ed7ec93af55895edfc4db8948496cc2bd8a
sum teacher/inputs.json 9ef0ad782647bad648e1b7a9256d65af7e5258d2f879383531cf53c210d1141e
sum teacher/domain.json cf9bd445888dc2f041636e832e672d00a146ecf25df9de603c9ad49aa9bc13b4
cp $graph/src/flow.mkt original
gives no $graph
must cmp original $graph/src/flow.mkt
gives yes copy $graph
note 'A text to replace that is there twice'
guard='if a == 0u8 { true } else { k >= (total as usize) + 257usize }'
once $graph/src/flow.mkt "$guard" "$guard /* $guard */"
gives no ambiguous $graph
must test ! -e ambiguous
note 'A file of the largest size, and one byte more'
pad() { # SIZE
    cp original $graph/src/flow.mkt
    printf "%$(($1 - $(wc -c < original)))s" '' >> $graph/src/flow.mkt
    must test "$(wc -c < $graph/src/flow.mkt | tr -d ' ')" = "$1"
}
pad 1048576
gives yes exact $graph
pad 1048577
gives no oversized $graph
must test ! -e oversized
