# What the contracts of examples/0.2/kvstore see when the interpreter runs
# them, apart from any proof: keys that share a bucket with each allocation
# failing once, and changes that only lose or add a step of the history.
. "$here/lib-core.sh"
store() { # DIRECTORY
    rm -rf "$1"
    copy "$root/examples/0.2/kvstore" "$1"
    chmod -R u+w "$1"
}
note 'Keys that share a bucket: a failed operation keeps the store, and one more try repairs it'
store shared
cp "$fixtures/kvstore_collisions.mkt" shared/src/main.mkt
# The lemmas of the harness that was there name its imports.
rm shared/src/main.proof.mkt
core shared shared.json
retries() { # RETRIES [ALLOCATION]
    retried=0
    interpret run shared.json --message-format json ${2+--alloc-fail-at "$2"} > out 2> err || retried=$?
    must test "$retried" = "$1"
    must grep -q "\"exit_status\":$1,.*\"kind\":\"run\".*\"unknown_checks\":0}" err
    if grep '"kind":"diagnostic"' err; then exit 1; fi
}
retries 0
attempts=$(sed -n 's/.*{"allocations":\([0-9]*\),.*/\1/p' err)
must test "$attempts" -gt 0
number=1
while [ "$number" -le "$attempts" ]; do
    retries 1 "$number"
    number=$((number+1))
done
note "each of $attempts allocations fails once"

# Run the tests of a store. For one of them: `passed`, or the checks that
# failed, and its number of allocations.
told() { # TEST [ALLOCATION]
    test_name=$1
    shift
    interpret test store.json --message-format json ${1+--alloc-fail-at "$1"} > out 2> err || :
    if grep -q 'K0507' err out; then cat out err >&2; exit 1; fi
    cat out err | grep "\"name\":\"main::$test_name\"" > row
    must test "$(wc -l < row | tr -d ' ')" = 1
    count=$(sed -n 's/.*{"allocations":\([0-9]*\),.*/\1/p' row)
    if grep -q '"passed":true' row; then echo passed > told; return; fi
    cat out err | grep "\"message\":\"test \`main::$test_name\` failed\"" | grep -o 'contract check `[^`]*` failed\|ill-defined[^"]*\|faulted[^"]*' |
        sed 's/^contract check `\(.*\)#s[0-9]*\.\(.*\)` failed$/\1 \2/' | LC_ALL=C sort -u > told
    must test -s told
}
undone=undo_restores_the_previous_view
note 'A push that loses the value before it'
store store
once store/src/kvstore.mkt 'key: recorded, prev: prev,' 'key: recorded, prev: None,'
core store store.json
told $undone
must grep -qx 'kvstore::put postcondition.5' told

note 'A step of the history after a failed growth'
store store
once store/src/kvstore.mkt 'return failure;' 'push_node(&mut s, b); return failure;'
core store store.json
written=put_then_get_returns_the_value
told $written
must grep -qx passed told
all=$count caught=0 number=1
while [ "$number" -le "$all" ]; do
    told $written "$number"
    if ! grep -qx passed told; then
        must test "$(cat told)" = 'kvstore::put postcondition.6'
        caught=$((caught+1))
    fi
    number=$((number+1))
done
must test $caught -gt 0
note "the sixth promise of put fails for $caught of $all allocations"

# Only the assignment in undo changes. push_node has one of the same text.
lose() { # ASSIGNMENT
    store store
    TEXT=$1 awk '/^pub fn undo\(/ { on = 1 } on && (at = index($0, ENVIRON["TEXT"])) { $0 = substr($0, 1, at-1) "s.undo = None;" substr($0, at + length(ENVIRON["TEXT"])); n++ } { print } END { exit n != 1 }' \
        store/src/kvstore.mkt > changed || { echo "$0: not one $1 in undo" >&2; exit 1; }
    cat changed > store/src/kvstore.mkt
    core store store.json
}
promises() { grep '^kvstore::undo postcondition' told | tr '\n' ' '; }
note 'Undo that loses the rest of the history'
lose 's.undo = mem_replace(&mut (*node).rest, None);'
told $undone
must test "$(promises)" = 'kvstore::undo postcondition.3 kvstore::undo postcondition.4 '
note 'Undo that loses the whole history when it fails'
lose 's.undo = Some(node);'
told $undone
must grep -qx passed told
all=$count caught=0 number=1
while [ "$number" -le "$all" ]; do
    told $undone "$number"
    if ! grep -qx passed told; then
        must test "$(promises)" = 'kvstore::undo postcondition.3 kvstore::undo postcondition.5 '
        caught=$((caught+1))
    fi
    number=$((number+1))
done
must test $caught -gt 0
note "the third and fifth promise of undo fail for $caught of $all allocations"
