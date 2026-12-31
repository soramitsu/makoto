#!/bin/sh
# Check the comparison of functions against recorded answers of Rust.
# usage: check.sh [COMPILER]   (default target/toolchain/makoto-seed)
#
# cases/cores.tar.gz has for each case its sources and the canonical Core of
# the Rust makotoc of revision 776a4a1c0. cases/answers.tar.gz has the
# requests about it, both functions first and second, and the answers of
# `learn --prove-equivalent all --equivalence MODE` of the kamotsu of the
# same revision: the certificate without the three members that the command
# adds itself (teacher_digest, candidate_digest, mode), or the text of the
# refusal. The requests with `refine` are those of `learn --check-refinement`,
# without its member `request`. No answer comes from the code under test.
#
# cases/independent.txt is a record, and is not run here: an interpreter of
# Core that has no part of this code or of Rust ran both functions of every
# pair that has a certificate and compared what the certificate says. A line
# has the kind of the run, its number of inputs, the case, `pair` or the
# request of a refinement, and a note. Only `all inputs` is a complete run.
set -eu
root=$(CDPATH='' cd "$(dirname "$0")/../.." && pwd -P)
cd "$root"
compiler=${1:-target/toolchain/makoto-seed}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/equivalence.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "equivalence/check.sh: $*" >&2; exit 1; }
here=toolchain/equivalence
sh $here/build.sh "$compiler" $here/eq_test.mkt "$tmp/unused" "$tmp/tests"
"$tmp/tests" > "$tmp/out" 2>&1 || { tail -5 "$tmp/out" >&2; fail "a unit test failed"; }
sh $here/build.sh "$compiler" $here/main.mkt "$tmp/equivalence"

mkdir "$tmp/cores" "$tmp/answers"
for file in cores cores-limits; do gzip -dc $here/cases/$file.tar.gz | (cd "$tmp/cores" && tar xf -); done
gzip -dc $here/cases/answers.tar.gz | (cd "$tmp/answers" && tar xf -)
programs=0; requests=0
for file in "$tmp"/answers/*.requests; do
    name=$(basename "$file" .requests)
    "$tmp/equivalence" "$tmp/cores/$name/core.json" "$file" > "$tmp/out" || fail "no answers for $name"
    cmp "$tmp/answers/$name.answers" "$tmp/out" >&2 || {
        diff "$tmp/answers/$name.answers" "$tmp/out" | cut -c1-300 | head -6 >&2
        fail "other answers for $name"; }
    programs=$((programs+1)); requests=$((requests+$(wc -l < "$file")))
done
[ "$programs $requests" = "470 10567" ] || fail "the archive has $programs programs and $requests requests"

# A request or an image that is not well-formed gets no answer at all.
refuse() {
    if "$tmp/equivalence" "$@" > "$tmp/out" 2> "$tmp/err"; then fail "accepted $*"; fi
    [ ! -s "$tmp/out" ] || fail "answered $*"
}
core=$tmp/cores/s-add-wrap/core.json
request() { printf "$1" > "$tmp/request"; refuse "$core" "$tmp/request"; }
request '0 1\n'
request '0 1 return-value'
request '0 1 return\n'
request '0 1 return-value 2\n'
request '0 1 return-value \n'
request 'x 1 return-value\n'
request '0  1 return-value\n'
request '0 1 refine timed\n'
request '0 1 refine timed deadline=18446744073709551616\n'
printf '0 1 return-value\n' > "$tmp/request"
refuse "$core"
refuse "$core" "$tmp/request" more
head -c 1000 "$core" > "$tmp/short.json"
refuse "$tmp/short.json" "$tmp/request"
echo "equivalence: $requests answers about $programs programs are those of Rust"

# Every certificate has a line in the record, and the record says what it does
# not cover.
record=$here/cases/independent.txt
awk -F '\t' '$4 == "pair" { print $3 }' $record | sort > "$tmp/pairs"
awk -F '\t' '$4 != "pair" { print $3 " " $4 }' $record | sort > "$tmp/refinements"
for file in "$tmp"/answers/*.requests; do
    name=$(basename "$file" .requests)
    paste -d ' ' "$file" "$tmp/answers/$name.answers" | awk -v name="$name" -v pairs="$tmp/pairs.all" -v refinements="$tmp/refinements.all" '
        match($0, / yes \{/) { request = substr($0, 1, RSTART - 1); split(request, word, " ")
            if (word[3] == "refine") print name " " request >> refinements
            else if (!pair++) print name >> pairs }'
done
for kind in pairs refinements; do
    sort "$tmp/$kind.all" | cmp - "$tmp/$kind" >&2 || fail "cases/independent.txt has other $kind than the certificates"
done
total() { awk -F '\t' -v kind="$1" -v pair="$2" '$1 == kind && ($4 == "pair") == pair { n++ } END { print n + 0 }' $record; }
[ "$(total different 1) $(total different 0)" = "0 0" ] || fail "the independent runs contradict a certificate"
echo "equivalence: recorded independent runs on all inputs: $(total 'all inputs' 1) pairs, $(total 'all inputs' 0) refinements"
echo "equivalence: recorded independent runs only on edges and samples: $(total 'edges and samples' 1) pairs, $(total 'edges and samples' 0) refinements"
awk -F '\t' '$1 == "not run" { print "equivalence: independent run not run: " $3 ($4 == "pair" ? "" : " " $4) " (" $5 ")" }' $record
