# The tests and examples of examples/0.2/kvstore, with each allocation of the
# longest one failing. An example that fits its contract also gives the stated
# outcome, but for the failed push, which needs the failure.
. "$here/lib-package.sh"
example kvstore
cases() { # FILE ARGUMENT ...
    cases_file=$1
    shift
    "$tool" --message-format json --package kvstore test "$@" > said 2> errors || { cat said errors >&2; exit 1; }
    if grep '"mode":"interpreter"' said | grep -v '"passed":true'; then echo "$0: a case fails" >&2; exit 1; fi
    # Kind, name, allocations, contract and whether the outcome is the stated.
    awk '/"mode":"interpreter"/ && match($0, /"kind":"(test|example)"/) {
        kind = substr($0, RSTART + 8, RLENGTH - 9)
        match($0, /"name":"[^"]*"/); name = substr($0, RSTART + 8, RLENGTH - 9)
        match($0, /"allocations":[0-9]*/); count = substr($0, RSTART + 14, RLENGTH - 14)
        promise = same = "-"
        if (match($0, /"contract":"[a-z]*"/)) promise = substr($0, RSTART + 12, RLENGTH - 13)
        if (match($0, /"stated_outcome_matches":[a-z]*/)) same = substr($0, RSTART + 25, RLENGTH - 25)
        print kind, name, count, promise, same }' said > "$cases_file"
}
names() { cut -d ' ' -f 1,2 "$1"; }
cases plain
cp said all
record 'kind, name, allocations, contract, as stated' < plain
must test "$(grep -c '^test ' plain)" = 3
for minimum in kvstore:13 string:12 collections:9; do
    must test "$(grep -c "^example ${minimum%:*}::" plain)" -ge ${minimum#*:}
done
attempts=$(cut -d ' ' -f 3 plain | sort -n | tail -1)
must test "$attempts" -gt 0
number=1
while [ "$number" -le "$attempts" ]; do
    cases failed --alloc-fail-at "$number"
    names plain > one
    names failed | must cmp - one
    # What the tests do with the failure is part of the record.
    { echo "$number:"; diff plain failed | sed -n 's/^> /  /p'; } >> changed
    if [ "$number" = 1 ]; then cp failed first; fi
    number=$((number+1))
done
record "the cases that differ when allocation 1 to $attempts fails" < changed
# The examples of the contract that admit their outcome and do not show it.
grep ' admits false$' plain > unlike
must test -s unlike
while read -r kind name rest; do
    must grep -q "^$kind $name [0-9]* admits true\$" first
    must grep -qF "example $name (kvstore::push_byte contract admits the stated outcome)" all
    note "$name shows the stated outcome when the first allocation fails"
done < unlike
