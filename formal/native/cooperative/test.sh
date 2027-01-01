#!/bin/sh
# The transcript controls use synthetic observations. The scheduler of this
# checkout then has to give the recorded observations. Supply --archive DIR
# to exercise every file of a recorded packet as well.
# COOPERATIVE_OBSERVER names a built observer. Without it the test builds one
# with makoto-seed from MAKOTO_TOOLS or target/toolchain.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
root=$(CDPATH='' cd -- "$here/../../.." && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" -gt 0 ] && [ "$1" != --archive ]; then
    bin=$1
    shift
else
    cp -R "$here/Kamotsu.toml" "$here/src" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    bin=$tmp/target/debug/cooperative
fi
reject() {
    code=0
    "$@" >"$tmp/out" 2>"$tmp/err" || code=$?
    if [ "$code" != 1 ] || [ -s "$tmp/out" ] || [ ! -s "$tmp/err" ]; then
        echo "Expected rejection for $*" >&2
        exit 1
    fi
}
awk 'BEGIN {
    split("5000 2550 625 420 256 256 256", n)
    for (i=1; i<=7; i++) for (j=0; j<n[i]; j++) print substr("shapklr", i, 1), j
}' >"$tmp/rows"
mkdir "$tmp/makoto" "$tmp/lean"
cp "$tmp/rows" "$tmp/makoto/makoto.txt"
cp "$tmp/rows" "$tmp/lean/lean.txt"
transcripts() { "$bin" transcripts "$tmp/makoto" "$tmp/lean" "$@"; }
transcripts >"$tmp/result"
echo "9363 observations Counter({'s': 5000, 'h': 2550, 'a': 625, 'p': 420, 'k': 256, 'l': 256, 'r': 256})" |
    cmp - "$tmp/result"
reject transcripts extra
for k in s h a p k l r; do
    sed "s/^$k 0$/$k 1/" "$tmp/rows" >"$tmp/lean/lean.txt"
    reject transcripts
done
for edit in '1d' '1s/^s/h/' '1s/^s/x/' '1s/ //'; do
    sed "$edit" "$tmp/rows" >"$tmp/lean/lean.txt"
    cp "$tmp/lean/lean.txt" "$tmp/makoto/makoto.txt"
    reject transcripts
done
echo 'Checked 9,363 observations, seven changed answers, four invalid pairs and an extra argument.'

# The record of December 2026 has these digests for the program and for the
# transcript of the interpreter of that time. Lean gives the same transcript.
compiler=${MAKOTO_TOOLS:-$root/target/toolchain}/makoto-seed
if [ -z "${COOPERATIVE_OBSERVER:-}" ]; then
    test -x "$compiler" || { echo "missing Makoto compiler $compiler" >&2; exit 1; }
    sh "$here/observer/build.sh" "$compiler" "$tmp/task-observer" >&2
    COOPERATIVE_OBSERVER=$tmp/task-observer
fi
export COOPERATIVE_OBSERVER
if command -v sha256sum >/dev/null 2>&1; then sum() { sha256sum; }; else sum() { shasum -a 256; }; fi
sh "$here/observe.sh" "$tmp/run" >"$tmp/said"
echo 'Makoto observer passed' | cmp - "$tmp/said"
for name in tasks.json observed; do sum <"$tmp/run/$name" | cut -c1-64; done >"$tmp/said"
cmp - "$tmp/said" <<'EOF'
b95f799740364839f558b5f820a2f27ffb9374c45b223a6284a0ba8ce79c229a
1ba83c119a8a3fc9911275e213490696c0f59a4dcbe1c7691578592b13d9c297
EOF
reject sh "$here/observe.sh" "$tmp/run"
observe() { "$COOPERATIVE_OBSERVER" "$1" "$2" "$tmp/new"; }
refuse() {
    reject observe "$@"
    if [ -e "$tmp/new" ]; then echo "The observer left a transcript for $*" >&2; exit 1; fi
}
tasks=$here/observer/tasks.json
locks=$here/observer/lock.json
for changed in "$tasks" "$locks"; do
    sed 's/^{/{ /' "$changed" >"$tmp/spaced"
    sed 's/"name":"main"/"name":"other"/g' "$changed" >"$tmp/renamed"
    head -c 4000 "$changed" >"$tmp/short"
    for file in spaced renamed short absent; do
        if [ "$changed" = "$tasks" ]; then refuse "$tmp/$file" "$locks"; else refuse "$tasks" "$tmp/$file"; fi
    done
done
refuse "$locks" "$tasks"
reject "$COOPERATIVE_OBSERVER" "$tasks" "$locks" "$tmp/new" extra
reject "$COOPERATIVE_OBSERVER" "$tasks" "$locks" "$tmp/run/observed"

# The build opens three private declarations. It has to notice another form.
mkdir -p "$tmp/tree/formal/native/cooperative" "$tmp/tree/toolchain"
cp -R "$here/observer" "$tmp/tree/formal/native/cooperative/"
for change in 's/^    random: u64,/    random: u32,/' 's/^fn finish_task(/pub fn finish_task(/' \
        's/^fn reschedule(x/fn reschedule(y/'; do
    rm -rf "$tmp/tree/toolchain/interp"
    mkdir "$tmp/tree/toolchain/interp"
    for name in int_sched int_exec; do
        sed "$change" "$root/toolchain/interp/$name.mkt" >"$tmp/tree/toolchain/interp/$name.mkt"
    done
    reject sh "$tmp/tree/formal/native/cooperative/observer/build.sh" /bin/sh "$tmp/built"
    grep -q 'is not in the form that the observer knows' "$tmp/err"
done
echo 'Matched the recorded transcript. Refused eleven observer calls, a used directory and three other interpreters.'
[ "$#" -gt 0 ] || exit 0
[ "$#" = 2 ] && [ "$1" = --archive ] || exit 1
export S1_COOPERATIVE="$bin"
launcher=$here/../../lean/audit/S1/cooperative_tasks.sh
sh "$launcher" --archive "$2"
cp -R "$2" "$tmp/packet"
refused() { reject sh "$launcher" --archive "$tmp/packet"; }
restore() { cp "$2/$1" "$tmp/packet/$1"; }
for name in report.json tasks.json makoto.txt lean.txt; do
    printf ' ' >>"$tmp/packet/$name"
    refused
    restore "$name" "$2"
done
# Another verdict in both transcripts, with a report that has its digest.
old=$(sum <"$2/lean.txt" | cut -c1-64)
for name in makoto.txt lean.txt; do sed '1s/.$/7/' "$2/$name" >"$tmp/packet/$name"; done
new=$(sum <"$tmp/packet/lean.txt" | cut -c1-64)
test "$old" != "$new"
sed "s/$old/$new/g" "$2/report.json" >"$tmp/packet/report.json"
refused
for name in report.json makoto.txt lean.txt; do restore "$name" "$2"; done
# Another module of the observer, another proof source and another count.
for change in 's/"toolchain\/interp\/int_sched.mkt":"./&0/' 's/"Tasks.lean":"./&0/' 's/"s":5000/"s":5001/' \
        's/Audited 460/Audited 461/'; do
    sed "$change" "$2/report.json" >"$tmp/packet/report.json"
    if cmp -s "$2/report.json" "$tmp/packet/report.json"; then echo "No change for $change" >&2; exit 1; fi
    refused
done
restore report.json "$2"
touch "$tmp/packet/extra"
refused
mv "$tmp/packet/extra" "$tmp/extra"
mv "$tmp/packet/tasks.json" "$tmp/tasks.json"
refused
echo 'Rejected four changed files, a rewritten transcript, four changed reports, a missing file and an extra file.'
