#!/bin/sh
# Exercise the same two-file interface with the frozen replay executable.
set -eu
work=$1
goal=$2
proof=$work/candidate
changed=$work/changed
rejected=0
request() {
    cat < "$1" > "$work/request"
    printf '\000' >> "$work/request"
    cat < "$2" >> "$work/request"
}
refuse() {
    status=0
    "$work/replay" < "$work/request" > "$work/out" 2> "$work/err" || status=$?
    if [ "$status" -ne 1 ] || [ -s "$work/out" ] ||
        ! cmp -s "$work/expected-error" "$work/err"; then
        echo "expected a clean refusal for $1" >&2
        cat "$work/err" "$work/out" >&2
        exit 1
    fi
    rejected=$((rejected + 1))
}
printf '%s\n' 'makoto-prime-laws/1: open goal or invalid evidence' > "$work/expected-error"

# Change BOTH copies of the claim. Comparing the headers cannot reject these.
mutate() {
    sed "$1" "$proof" > "$changed"
    if cmp -s "$proof" "$changed"; then echo "ineffective mutation $1" >&2; exit 1; fi
    head -n 5 "$changed" > "$work/alternative"
    request "$work/alternative" "$changed"
    refuse "$1"
}
mutate 's@laws/1@laws/2@'
mutate 's/^square 3 /square 5 /'
mutate 's/^square 3 /square 0 /'
mutate 's/^square 3 12/square 3 25/'
mutate '/^counts/s/ 2$/ 0/'
mutate '/^counts/s/ 1 1 / 0 1 /'
mutate '/^counts/s/ 1 1 / 1 0 /'
mutate 's/^counts -1/counts 2/'
mutate 's/^cubic -1 -1/cubic -1 0/'
mutate 's/^eta 1 23/eta 2 22/'
mutate 's/^eta 1 23/eta 1 47/'
mutate '/^eta/s/ 1 1$/ -1 1/'
mutate '/^eta/s/ 1 1$/ 1 0/'
mutate 's/^monic4 1/monic4 0/'
mutate 's/^image 0 2/image 0 1/'
mutate 's/^image 0 2/image 0 999/'
mutate 's/^irreducible 2/irreducible 5/'
mutate 's/^irreducible 2/irreducible 4/'
mutate 's/^ramification 23/ramification 19/'
mutate 's/23 3 10/23 10 3/'
mutate 's/^principal 0/principal 1/'
mutate 's/^pentagonal 6 -1/pentagonal 6 1/'
mutate 's/^weights 1/weights -1/'
mutate '/^exceptional/s/ 2$/ 3/'
mutate 's/^rotations 2/rotations 1/'
mutate '/^rotations/s/ -1$/ 0/'
mutate '/^reflections/s/ 0$/ 1/'
mutate 's/^square 3 /square 03 /'
mutate 's/^principal 0/principal -0/'
mutate 's/^principal 0/principal 1000/'
mutate 's/^weights /weights  /'
mutate '/^weights/p'
mutate '/^principal/d'
mutate 's/^ramification/assume/'
mutate '$d'

# These substitutions preserve the original goals and change the evidence.
sed -e 's/^image .*/image 0 -2 0 1/' -e 's/^principal .*/principal 1 -1/' \
    -e 's/^pentagonal .*/pentagonal -6 1/' "$proof" > "$changed"
request "$goal" "$changed"
"$work/replay" < "$work/request" > /dev/null

# Valid evidence for a different pair of goals must still be bound to them.
sed -e 's/^square .*/square 2 8/' -e 's/^counts .*/counts -1 2 1 0 -1 0 -1 2/' \
    -e 's/^monic4 .*/monic4 1 0 0 0/' -e 's/^image .*/image 0 1 0 -1/' \
    -e 's/^cubic .*/cubic -1 1/' -e 's/^ramification .*/ramification 23 20 13/' \
    -e 's/^principal .*/principal 1 -1/' -e 's/^pentagonal .*/pentagonal -6 1/' \
    "$proof" > "$changed"
head -n 5 "$changed" > "$work/alternative"
request "$work/alternative" "$changed"
"$work/replay" < "$work/request" > /dev/null
request "$goal" "$changed"
refuse "valid evidence for a different statement"
request "$work/alternative" "$proof"
refuse "different expected statement"
request "$goal" "$proof"
printf '\000' >> "$work/request"
refuse "trailing NUL"
request "$goal" "$proof"
cat "$proof" >> "$work/request"
refuse "second proof after end"
request "$goal" "$goal"
refuse "claim without a proof"
sed -n '1,5p' "$proof" > "$work/statement"
cat "$work/statement" "$proof" > "$work/request"
refuse "missing file boundary"
sed '$d' "$goal" > "$work/truncated"
tail -n 1 "$goal" > "$work/remainder"
cat "$proof" >> "$work/remainder"
request "$work/truncated" "$work/remainder"
refuse "claim trying to complete a truncated goal"
echo "Alternate theorems accepted, $rejected invalid requests rejected"
