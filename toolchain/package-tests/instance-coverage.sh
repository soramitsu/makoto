# `proof-coverage` has a group for each generic item. It counts each concrete
# function once, and warns about an item with more than 32 of them.
. "$here/lib.sh"
language=0.2.0
package instances instances -
cd instances

# The record of the last step, or a report file, without its times.
groups() { # FILE
    grep '"generic_items"' "$1" > "$log/report"
    flat "$log/report" > "$log/flat"
    must grep -Eq '^\.generic_items\[0\]\.elapsed_us [0-9]+$' "$log/flat"
    if grep -E '^\.generic_items\[[0-9]+\]\.elapsed_us ' "$log/flat" | grep -Ev ' [0-9]+$' >&2; then exit 1; fi
    grep -E '^\.(generic_items|open )' "$log/flat" | grep -v '\.elapsed_us '
}
# The diagnostics of the last step, and its groups in place of the report.
report() {
    groups "$log/$step.out" > "$log/groups"
    grep '"kind":"diagnostic"' "$log/$step.out" > "$log/said" || :
    mv "$log/said" "$log/$step.out"
    brief
    cat "$log/groups" >> "$log/$step.out"
}

for n in 32 33; do
    note "$n values of a parameter, one of them twice"
    awk -v n="$n" 'BEGIN {
        print "fn size<const N: usize>() -> usize ensures result == N { N }"
        print "fn empty<T>() {}"
        print "fn main() { empty::<u8>(); empty::<u8>(); empty::<Option<u8>>();"
        for (i = 0; i < n; i++) printf "let x%d = size::<%d>();\n", i, i
        print "let duplicate = size::<0>(); }" }' > src/main.mkt
    json proof-coverage --report report.json
    report
    # The file is one record, or has a line for each member.
    tr -d '\n' < report.json > one-line
    groups one-line | must cmp - "$log/groups"
    rm one-line report.json
    must test ! -e Kamotsu.lock
done

note 'A search that fails has no bytes to replay'
file src/main.mkt 'fn status<const N: usize>() { assert N > 0; }
fn main() { status::<0>(); status::<1>(); }'
json proof-coverage
report

note 'Lemmas and specification functions'
file src/main.mkt 'spec fn model<T>(x: T) -> T { x }
lemma identity<T>(x: T) ensures model(x) == x {}
fn main() { proof { identity(4u8); identity(5u8); identity(3u64); } }'
json proof-coverage
cp "$log/$step.out" ../lemmas
report
grep '"generic_items"' ../lemmas > ../record
flat ../record | awk '
    match($1, /^\.generic_items\[[0-9]+\]/) { n = substr($1, 16, RLENGTH - 16) + 0; if (n >= groups) groups = n + 1 }
    $1 ~ /^\.generic_items\[[0-9]+\]\.item$/ { gsub(/"/, "", $2); item[n] = $2 }
    $1 ~ /^\.generic_items\[[0-9]+\]\.searches$/ { searches[n] = $2 }
    $1 ~ /^\.obligations\[[0-9]+\]\.id$/ { sub(/^[^ ]* "/, ""); id[++ids] = $0 }
    END { for (n = 0; n < groups; n++) {
        goals = 0
        for (i = 1; i <= ids; i++) if (index(id[i], item[n] "<") == 1) goals++
        print item[n] ": " goals " goals, " searches[n] " searches" (goals == searches[n] ? "" : ", MISMATCH") } }' |
    record 'the goals of each item'
