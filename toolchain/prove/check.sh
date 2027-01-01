#!/bin/sh
# Check the witness store and its keys.
#   check.sh [COMPILER]             (default target/toolchain/makoto-seed)
#   check.sh --built PROGRAM TESTS  with programs that were built before
# The tests inside the program cover one process. Here several processes ask
# for the same key at once.
set -eu
root=$(CDPATH='' cd "$(dirname "$0")/../.." && pwd -P)
cd "$root"
tmp=$(mktemp -d "${TMPDIR:-/tmp}/prove-check.XXXXXXXX")
trap 'rm -f "$tmp/marker" "$tmp/crash"; rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "${1:-}" = --built ]; then
    program=$2
    tests=$3
else
    compiler=${1:-target/toolchain/makoto-seed}
    program=$tmp/witness-cache
    tests=$tmp/tests
    modules=toolchain/base/diag
    for name in number json text names value toml digest semver codes schema report manifest files sources policy lock; do
        modules="$modules toolchain/certify/cert_$name"
    done
    # The module names have no spaces.
    sh toolchain/build-tool.sh "$compiler" toolchain/prove/cache_cases.mkt "$program" --tests "$tests" --host \
        --std "bytes little_endian path fs directory file_args decimal sha256 byte_index hex utf8 unicode git_tree file_snapshot file_buffer binary64 json byte_writer float_shortest" \
        -- $modules toolchain/sources/src_toml toolchain/sources/src_object toolchain/prove/pv_cache toolchain/prove/pv_keys
fi
fail() { echo "prove/check.sh: $*" >&2; exit 1; }
same() { [ "$1" = "$2" ] || fail "$3: expected $1 but found $2"; }
key=0505050505050505050505050505050505050505050505050505050505050505
other=0606060606060606060606060606060606060606060606060606060606060606
until_exists() { i=0; while [ ! -e "$1" ]; do i=$((i+1)); [ "$i" -lt 6000 ] || fail "nothing holds the key"; sleep 0.01; done; }

"$tests"
mkdir "$tmp/store"
printf candidate > "$tmp/candidate"
printf other > "$tmp/other"

# One of eight producers finds nothing and stores its witness. The others
# wait for it and read the same bytes.
pids=
for i in 1 2 3 4 5 6 7 8; do "$program" produce "$tmp/store" "$key" "$tmp/candidate" > "$tmp/out$i" & pids="$pids $!"; done
for pid in $pids; do wait "$pid"; done
printf 'miss\nstored\n' > "$tmp/first"
printf 'hit\ncandidate\n' > "$tmp/later"
stored=0
for i in 1 2 3 4 5 6 7 8; do
    if cmp -s "$tmp/out$i" "$tmp/first"; then stored=$((stored+1))
    else cmp "$tmp/out$i" "$tmp/later" || fail "producer $i"; fi
done
same 1 "$stored" "producers that stored a witness"

# Trimming leaves a key that another process holds, and that process keeps
# everyone else waiting. It ends when the marker is gone.
"$program" produce "$tmp/store" "$other" "$tmp/other" > "$tmp/out"
cmp "$tmp/out" "$tmp/first"
"$program" hold "$tmp/store" "$key" "$tmp/marker" & holder=$!
until_exists "$tmp/marker"
"$program" trim "$tmp/store" 0
[ ! -e "$tmp/store/$other" ] || fail "a free witness was kept"
same candidate "$(cat "$tmp/store/$key/evidence")" "the held witness"
"$program" produce "$tmp/store" "$key" "$tmp/other" > "$tmp/waited" & waiting=$!
sleep 1
[ ! -s "$tmp/waited" ] || fail "a producer did not wait"
kill -0 "$waiting" || fail "a producer did not wait"
rm "$tmp/marker"
wait "$holder"
wait "$waiting"
cmp "$tmp/waited" "$tmp/later"

# A process that dies gives its key back.
"$program" hold "$tmp/store" "$key" "$tmp/crash" & holder=$!
until_exists "$tmp/crash"
kill -9 "$holder"
wait "$holder" 2>/dev/null || :
"$program" produce "$tmp/store" "$key" "$tmp/other" > "$tmp/out"
cmp "$tmp/out" "$tmp/later"
"$program" trim "$tmp/store" 0
[ ! -e "$tmp/store/$key" ] || fail "a free witness was kept"

# A witness that is no regular file is refused, and a new one replaces it.
case $(uname -s) in
MINGW*|MSYS*|CYGWIN*) echo "prove/check.sh: a link in place of a witness was NOT RUN on Windows" ;;
*)
    "$program" produce "$tmp/store" "$key" "$tmp/candidate" > "$tmp/out"
    rm "$tmp/store/$key/evidence"
    ln -s "$tmp/other" "$tmp/store/$key/evidence"
    "$program" produce "$tmp/store" "$key" "$tmp/candidate" > "$tmp/out"
    printf 'rejected\nstored\n' | cmp - "$tmp/out"
    same other "$(cat "$tmp/other")" "the file behind a link"
    ;;
esac

now=$(date +%s)
same due "$("$program" due "$tmp/store" "$now")" "a first pass"
same early "$("$program" due "$tmp/store" "$((now+60))")" "a pass after a minute"
echo "prove/check.sh: passed"
