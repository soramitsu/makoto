#!/bin/sh
# Check compressed proof storage and its replay through the SAT adapter.
# No SAT solver, Lean installation or Makoto compiler is needed.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
store=$here/proof_store.sh
adapter=$here/core_lrat.sh
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
cd "$work"
unset MAKOTO_CORE_REPLAY_DIR MAKOTO_CORE_WITNESS_INDEX MAKOTO_CORE_CADICAL MAKOTO_PROOF_LIMIT
fail() { echo "$1" >&2; exit 1; }
sum() { if command -v sha256sum >/dev/null 2>&1; then sha256sum; else shasum -a 256; fi; }
# Names, types and contents of a whole directory.
snapshot() { (cd "$1" && find . -type f | sort | while read -r f; do printf '%s ' "$f"; sum < "$f"; done); }
awk 'BEGIN { for (i = 9; i < 9009; i++) print i, (i * 7919) % 5003 + 1, 0, i - 1, i - 5, 0 }' > large
printf '3 0 1 2 0\n' > small
printf 'p cnf 1 2\n1 0\n-1 0\n' > formula

# Compress large proofs only, below nested folders and unusual names.
run='run/a folder'
mkdir -p "$run/deep" run/small run/linked outside
cp large "$run/deep/refutation.lrat"
cp formula "$run/deep/problem.cnf"
cp small run/small/refutation.lrat
cp large outside/refutation.lrat
ln -s "$work/outside/refutation.lrat" run/linked/refutation.lrat
cp large run/other.lrat
sh "$store" pack run 2> err
[ ! -s err ] || fail 'packing reported a problem'
[ ! -e "$run/deep/refutation.lrat" ] || fail 'left the raw copy of a packed proof'
cmp small run/small/refutation.lrat
cmp large outside/refutation.lrat
cmp large run/other.lrat
[ -L run/linked/refutation.lrat ] && [ ! -e outside/refutation.lrat.gz ] || fail 'followed a symbolic link'
[ "$(wc -c < "$run/deep/refutation.lrat.gz")" -lt "$(($(wc -c < large)/2))" ] || fail 'did not reduce the proof'
sh "$store" unpack "$run/deep/refutation.lrat.gz" restored
cmp large restored
# Packing twice changes nothing.
snapshot run > before
sh "$store" pack run
snapshot run > after
cmp before after

# Keep a supplied compressed copy only if it holds the current proof.
mkdir reuse stale
cp large reuse/refutation.lrat
gzip -n -9 -c large > reuse/refutation.lrat.gz
cp reuse/refutation.lrat.gz supplied
{ cat large; echo changed; } > stale/refutation.lrat
cp supplied stale/refutation.lrat.gz
cp stale/refutation.lrat current
sh "$store" pack reuse
sh "$store" pack stale
cmp supplied reuse/refutation.lrat.gz
sh "$store" unpack stale/refutation.lrat.gz restored
cmp current restored
[ ! -e reuse/refutation.lrat ] && [ ! -e stale/refutation.lrat ] || fail 'kept a second copy'

# A failing or incorrect compressor must leave the raw proof in place.
mkdir bin
real=$(command -v gzip)
for fault in 'exit 1' 'case "$1" in -n) echo broken;; *) exec REAL "$@";; esac' \
    'case "$1" in -n) printf "wrong bytes" | REAL -c;; *) exec REAL "$@";; esac'; do
    printf '#!/bin/sh\n%s\n' "$fault" | sed "s#REAL#$real#g" > bin/gzip
    chmod +x bin/gzip
    rm -rf faulty
    mkdir faulty
    cp large faulty/refutation.lrat
    PATH="$work/bin:$PATH" sh "$store" pack faulty 2> err
    grep -Fq 'Kept the uncompressed proof' err
    cmp large faulty/refutation.lrat
    [ "$(find faulty -type f | wc -l)" -eq 1 ] || fail 'left a partial compressed proof'
done
# Two missing digests must not count as a match.
rm bin/gzip
printf '#!/bin/sh\nexit 1\n' > bin/sha256sum
chmod +x bin/sha256sum
PATH="$work/bin:$PATH" sh "$store" pack faulty 2> err
grep -Fq 'Kept the uncompressed proof' err
cmp large faulty/refutation.lrat

# Replay raw and compressed archives by explicit directory and by index.
mkdir old new index raw-out
cp formula old/problem.cnf
cp large old/refutation.lrat
cp formula new/problem.cnf
cp large new/refutation.lrat
sh "$store" pack new
digest=$(sum < formula)
digest=${digest%% *}
replay() {
    rm -rf out
    mkdir out
    : > result
    status=0
    env "$1" MAKOTO_CORE_LRAT_DIR="$work/out" sh "$adapter" formula result > log 2> err || status=$?
}
snapshot old > old.before
snapshot new > new.before
for archive in old new; do
    rm -f "index/$digest"
    ln -s "$work/$archive" "index/$digest"
    for source in "MAKOTO_CORE_REPLAY_DIR=$work/$archive" "MAKOTO_CORE_WITNESS_INDEX=$work/index"; do
        replay "$source"
        [ "$status" = 20 ] || { cat err >&2; fail "did not replay the $archive archive"; }
        [ "$(cat log)" = 's UNSATISFIABLE' ] || fail 'unexpected solver output'
        cmp large result
        cmp large out/refutation.lrat
        cmp formula out/problem.cnf
        sh "$store" pack out
        sh "$store" unpack out/refutation.lrat.gz restored
        cmp large restored
    done
done
cmp new/refutation.lrat.gz out/refutation.lrat.gz

# Refuse changed problems and every damaged or oversized archive.
refuse() {
    replay "MAKOTO_CORE_REPLAY_DIR=$1"
    [ "$status" = 1 ] || fail "accepted $2"
    [ ! -s result ] && [ ! -e out/refutation.lrat ] && [ ! -e out/refutation.lrat.gz ] || fail "returned $2"
    [ ! -s log ] || fail "reported a result for $2"
}
echo 'c changed' >> formula
refuse "$work/new" 'a proof of a different problem'
grep -Fq 'regenerated DIMACS does not match retained evidence' err
cp new/problem.cnf formula
size=$(wc -c < new/refutation.lrat.gz)
damage() {
    rm -rf bad
    mkdir bad
    cp formula bad/problem.cnf
    cat > bad/refutation.lrat.gz
    refuse "$work/bad" "$1"
    grep -Fq 'damaged or oversized compressed proof' err
}
printf '' | damage 'an empty file'
damage 'an uncompressed file' < large
head -c "$((size/2))" new/refutation.lrat.gz | damage 'a truncated proof'
head -c "$((size-4))" new/refutation.lrat.gz | damage 'a proof without its recorded size'
{ head -c "$((size/2))" new/refutation.lrat.gz; printf 'XXXXXXXX'; tail -c "+$((size/2+9))" new/refutation.lrat.gz; } |
    damage 'altered compressed data'
{ head -c "$((size-8))" new/refutation.lrat.gz; printf 'XXXX'; tail -c 4 new/refutation.lrat.gz; } |
    damage 'a wrong checksum'
length=$(wc -c < large)
MAKOTO_PROOF_LIMIT=$((length-1))
export MAKOTO_PROOF_LIMIT
damage 'a proof over the limit' < new/refutation.lrat.gz
MAKOTO_PROOF_LIMIT=$((length))
replay "MAKOTO_CORE_REPLAY_DIR=$work/new"
[ "$status" = 20 ] || fail 'refused a proof of exactly the permitted size'
unset MAKOTO_PROOF_LIMIT
snapshot old > after
cmp old.before after
snapshot new > after
cmp new.before after

for args in '' 'pack' 'pack missing' 'pack old new' 'unpack old' 'other old'; do
    status=0
    # shellcheck disable=SC2086
    sh "$store" $args > log 2>&1 || status=$?
    [ "$status" = 2 ] || fail "accepted arguments: $args"
done
echo 'Compressed proofs replayed exactly. Damaged and oversized copies were refused and older archives were unchanged.'
