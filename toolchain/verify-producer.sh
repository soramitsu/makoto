#!/bin/sh
# Check the producer against an independent statement inventory before
# translating it. The verifier uses its own proof search and receipt checker.
set -eu
evidence=false
if [ "$#" = 3 ] && [ "$3" = --evidence ]; then
    evidence=true
elif [ "$#" != 2 ]; then
    echo "usage: $0 BIN NEW_DIRECTORY [--evidence]" >&2
    exit 2
fi
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
bin=$(CDPATH='' cd "$1" && pwd -P)
work=$2
mkdir "$work"
unset KAMOTSU
driver=$bin/makoto-package
derive=$bin/makoto-derive
seed=$bin/makoto-seed
lock=$here/source-pinned/producer.sources
inventory=$here/source-pinned/producer.stream
pkg=$work/producer
sh "$here/tools.sh" "$seed" "$work" "$here" --prepare-producer "$derive"
sh "$here/maintainer/lift-loans.sh" "$seed" "$work/lift"
sh "$here/maintainer/verifier-source.sh" "$work/lift/lift-loans" \
    "$work/tool-build/reissue" "$pkg" --producer

if [ "$evidence" = true ]; then
    "$derive" export-groups-v1 "$pkg" "$lock" "$inventory" "$work/claims"
    "$bin/makoto-reissue" issue-groups-v1 "$lock" "$inventory" "$work/claims" --trace-first > "$work/proofs"
    "$derive" verify-groups-v1 "$pkg" "$lock" "$inventory" "$work/proofs" --build > "$work/verified.c"
else
    "$derive" verify-locked-v1 "$pkg" "$lock" "$inventory" --build > "$work/verified.c"
fi
"$driver" build-locked "$pkg" "$lock" > "$work/plain.c"
cmp "$work/verified.c" "$work/plain.c"
set -- -std=c11 -O1 -Werror=return-type -Werror=incompatible-pointer-types
if [ "$(uname -s)" = Darwin ]; then
    set -- "$@" -Wl,-stack_size,0x8000000
fi
"${CC:-cc}" "$@" "$work/verified.c" -o "$work/stage"
if [ "$evidence" = true ]; then
    # Every byte emitted by the rebuilt producer must match a proof
    # already replayed by the independent checker.
    "$work/stage" issue-groups-v1 "$lock" "$inventory" "$work/claims" --trace-first > "$work/second.proofs"
    cmp "$work/proofs" "$work/second.proofs"
fi
sh "$here/complete-replay-test.sh" "$derive" "$driver" "$work/stage"
sh "$here/source-evidence-test.sh" "$derive" "$driver" "$work/stage"
sh "$here/source-groups-test.sh" "$derive" "$driver" "$work/stage"
sh "$here/constructor-producer-test.sh" "$work/stage"
sh "$here/selector-eligibility-test.sh" "$work/stage"
sh "$here/selector-order-test.sh" "$work/stage"
sh "$here/repeat-budget-test.sh" "$work/stage"
mv "$work/stage" "$work/makoto-reissue"
echo "Verified the producer, reproduced its C translation and replayed fresh proofs in $work."
