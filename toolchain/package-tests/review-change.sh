# A pinned review holds while only the code changes, and refuses a change of
# the behavior that keeps every obligation: the goals have the same names and
# the package proves and tests well, but 24 of the 28 goals say something else.
. "$here/lib-review.sh"
copy "$root/examples/transfer" old
copy "$root/examples/transfer" new
review old
old=$pin
once new/src/bank.mkt 'return false;
    }
    from' 'return false;
    }
    // implementation only
    from'
json --package new check --expect-review "$old"
brief
review new
must test "$pin" = "$old"

note 'The code and then the contract refuse a transfer of the whole balance'
once new/src/bank.mkt 'from < amount' 'from <= amount'
json --package new check --expect-review "$old"
brief
once new/src/bank.spec.mkt 'old(from) >= amount' 'old(from) > amount'
json --package new test
brief
# The goals of a package with their digests. The step shows the counts.
coverage() { # PACKAGE
    json --package "$1" proof-coverage
    must test "$status" = 0
    grep '"kind":"proof-coverage"' "$log/$step.out" > "$log/coverage"
    flat "$log/coverage" > coverage
    grep '^\.translation_counts\.' coverage > "$log/$step.out"
    awk '/^\.obligations\[[0-9]+\]\.(id|replayed|goal_digest) / {
            at = $1; sub(/\]\..*/, "", at); name = $1; sub(/.*\]\./, "", name)
            if (!(at in seen)) { seen[at] = 1; order[++n] = at }
            value[at, name] = $2 }
        END { for (i = 1; i <= n; i++) print value[order[i], "id"], value[order[i], "replayed"], value[order[i], "goal_digest"] }' coverage > "$1.goals"
    must test "$(grep -c ' "sha256:' "$1.goals")" = 28
}
coverage old
coverage new
sed 's/ [^ ]*$//' old.goals > old.names
sed 's/ [^ ]*$//' new.goals | must cmp - old.names
record 'the obligations and whether they are replayed' < old.names
must test "$(paste -d ' ' old.goals new.goals | awk '$3 != $6 { n++ } END { print n }')" = 24
note '24 of the goals differ'
review new
must test "$pin" != "$old"
json --package new check --expect-review "$old"
brief
json --package new build --release --native-proofs --expect-review "$old"
brief
unpublished new
note 'The change is incompatible, with an input that shows it'
cd new
json compat --from ../old --to .
brief
