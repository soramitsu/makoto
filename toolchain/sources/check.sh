#!/bin/sh
# Check the source store: exact commits, stored trees and refusals.
# usage: check.sh [COMPILER]   (default target/toolchain/makoto-seed)
# The expected tree digest was computed with libraries/checkout.py.
set -eu
root=$(CDPATH='' cd "$(dirname "$0")/../.." && pwd -P)
cd "$root"
compiler=${1:-target/toolchain/makoto-seed}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/source-check.XXXXXXXX")
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
# The answers name files, so the shell of Git for Windows must not give the
# programs other paths than it compares with.
windows=
case $(uname -s) in MINGW*|MSYS*|CYGWIN*) windows=1; tmp=$(cygpath -m -- "$tmp") ;; esac
modules=toolchain/base/diag
for name in text names value toml digest semver codes schema report manifest files sources policy lock; do
    modules="$modules toolchain/certify/cert_$name"
done
for name in toml object git strict lock index catalog graph solve fetch control; do modules="$modules toolchain/sources/src_$name"; done
# The module paths have no blanks.
# shellcheck disable=SC2086
build() { # MAIN PROGRAM
    OPTIMIZE=-O1 sh toolchain/build-tool.sh "$compiler" "toolchain/sources/$1.mkt" "$tmp/$2" \
        --std "bytes little_endian path fs directory file_args decimal sha256 byte_index hex utf8 unicode git_tree file_snapshot file_buffer json byte_writer float_shortest" \
        --host -- $modules
}
build main sources
build src_capture_test capture
sources=$tmp/sources

fail() { echo "check.sh: $*" >&2; exit 1; }

# Print what a command answers, without its own last line about the failed
# check, trailing blank lines and the name of the file.
answer() {
    file=$1
    shift
    if "$sources" "$@" > "$file.out" 2> "$file.err"; then cat "$file.out" > "$file.all"
    else { cat "$file.out"; sed '$d' "$file.err"; } > "$file.all"; fi
    awk -v name="$tmp/index/" '
        { while ((at = index($0, name)) > 0) { rest = substr($0, at + length(name)); sub(/^[a-z-]*/, "", rest); $0 = substr($0, 1, at - 1) "FILE" rest }
          text = text $0 "\n" }
        END { sub(/\n+$/, "", text); print text }' "$file.all"
}
# Each case is a file and the answer it must get.
cases() {
    mkdir "$tmp/$2"
    awk -v dir="$tmp/$2" '
        /^=== / { if (file) close(file); name = $2; file = dir "/" name; printf "" > file; next }
        /^--- answer$/ { close(file); file = dir "/" name ".want"; next }
        file { print > file }' "$1"
    n=0
    for want in "$tmp/$2"/*.want; do
        input=${want%.want}
        n=$((n+1))
        answer "$input" "$2" "$input" > "$input.got"
        case $(cat "$want") in accepted) grep -q '^sha256:' "$input.got" && continue;; esac
        cmp "$want" "$input.got" || fail "$2 $(basename "$input")"
    done
}
cases toolchain/sources/tests/locks.txt lock
locks=$n
printf 'format = 1\nroot = "\377"\n' > "$tmp/bytes"
if "$sources" lock "$tmp/bytes" 2> "$tmp/err"; then fail "accepted invalid UTF-8"; fi
grep -qF 'invalid Kamotsu.sources.lock: invalid utf-8 sequence of 1 bytes from index 19' "$tmp/err"
cases toolchain/sources/tests/indexes.txt index
indexes=$n
grep '^=== ' toolchain/sources/tests/differences.txt > "$tmp/pairs"
while read -r _ old new; do
    { echo "=== $old $new"; answer "$tmp/pair" diff "$tmp/index/$old" "$tmp/index/$new" < /dev/null; } >> "$tmp/differences"
done < "$tmp/pairs"
sed '/^#/d' toolchain/sources/tests/differences.txt | cmp - "$tmp/differences"

# A module that is also an input of the generator, with the bytes that the
# reader of the package captured before and with others.
zeros=$(printf '%064d' 0)
mkdir -p "$tmp/app/src" "$tmp/app/tools"
printf '[package]\nname = "app"\nversion = "0.1.0"\nedition = "2027"\n[toolchain]\nmakoto = "0.1.0"\n' > "$tmp/app/Kamotsu.toml"
printf '[generator]\ntool = "tools/copy.wasm"\ntool_sha256 = "%s"\ninputs = ["src/input.mkt"]\ninputs_sha256 = "%s"\noutputs = ["src/out.mkt"]\n' \
    "$zeros" "$zeros" >> "$tmp/app/Kamotsu.toml"
echo tool > "$tmp/app/tools/copy.wasm"
for name in main input out; do printf 'fn %s() {}' "$name" > "$tmp/app/src/$name.mkt"; done
captured() { [ "$("$tmp/capture" "$tmp/app" app/src/input.mkt "$1")" = "$2" ] || fail "a captured input: $2"; }
captured 'fn input() {}' accepted
captured different 'cannot capture generator for app: generator file `src/input.mkt` changed while taking the compiler snapshot'

# Eight writers of different bytes under one name: one of them wins, the file
# has its bytes and the others say so. The winner may write it again.
for n in 1 2 3 4 5 6 7 8; do
    { if "$sources" publish "$tmp/joint" lock "lock $n" 2> "$tmp/writer.$n"; then echo "$n" >> "$tmp/winners"; fi; } &
done
wait
winner=$(cat "$tmp/winners")
[ "$(cat "$tmp/joint/lock")" = "lock $winner" ] || fail "the winners of eight writers: $winner"
[ "$(grep -l 'exists with different bytes' "$tmp"/writer.* | wc -l)" -eq 7 ] || fail "a losing writer gave another reason"
"$sources" publish "$tmp/joint" lock "lock $winner" || fail "the same bytes were refused"
[ "$(ls -A "$tmp/joint")" = lock ] || fail "a writer left a file"

for name in $(env | sed -n 's/^\(GIT_[A-Z_]*\)=.*/\1/p'); do unset "$name"; done
export GIT_CONFIG_NOSYSTEM=1 GIT_CONFIG_GLOBAL=/dev/null
umask 022

# Every question about every world, from repositories that git makes here.
sha256() { if command -v sha256sum > /dev/null; then sha256sum; else shasum -a 256; fi | cut -c1-64; }
mkdir "$tmp/worlds"
awk -v dir="$tmp/worlds" -f toolchain/sources/tests/worlds.awk toolchain/sources/tests/worlds.txt
sed -n 's/^=== //p' toolchain/sources/tests/worlds.txt > "$tmp/names"
questions=0
while read -r world; do
    here=$tmp/worlds/$world
    for stream in "$here"/*.stream; do
        repo=${stream%.stream}
        git init -q --object-format=sha1 --template= "$repo"
        git -C "$repo" remote add origin "https://github.com/example/${repo##*/}"
        git -C "$repo" fast-import --quiet < "$stream"
    done
    echo "=== $world"
    while read -r question; do
        questions=$((questions+1))
        echo "? $question"
        # The words of a question have no blanks, and `*` is a range.
        set -f
        # shellcheck disable=SC2086
        if "$sources" solve "$here/store" "$here/index.toml" $question > "$tmp/out" 2> "$tmp/err"; then
            awk '/^format = / { lock = 1 } !lock { print "> " $0 }
                versions && NF { gsub(/ = "|"$/, " "); sub(/ $/, ""); print "> " $0 }
                $0 == "[registry.versions]" { versions = 1 }' "$tmp/out"
            echo "> lock $(sed -n '/^format = /,$p' "$tmp/out" | sha256)"
        else sed '$d; /^$/d; s/^/< /' "$tmp/err"; fi
        set +f
    done < "$here/questions"
done < "$tmp/names" > "$tmp/answers"
sed -n '/^=== /p; /^[?<>] /p' toolchain/sources/tests/worlds.txt > "$tmp/want"
diff "$tmp/want" "$tmp/answers" >&2 || fail "a world has another answer"

url=https://github.com/example/sample.git
sha=28b83cafaebf164ed7be81d72f269af91bb250ef4fc6809402590826b52e969f
repo=$tmp/sample
git init -q --object-format=sha1 --template= "$repo"
git -C "$repo" remote add origin "$url"
mkdir "$repo/src" "$repo/tools"
printf '[package]\nname = "sample"\nversion = "0.1.0"\nedition = "2027"\n[toolchain]\nmakoto = "0.1.0"\n' > "$repo/Kamotsu.toml"
printf 'fn main() {}\n' > "$repo/src/main.mkt"
printf '#!/bin/sh\n' > "$repo/tools/run"
chmod 755 "$repo/tools/run"
printf 'not a source\n' > "$repo/tools.txt"
commit() {
    git -C "$repo" -c user.name=Fixture -c user.email=test@example.invalid commit -q --no-gpg-sign -m "$1"
    git -C "$repo" rev-parse HEAD
}
# chmod changes nothing on Windows, so the index gets the mode.
git -C "$repo" add .
if [ -n "$windows" ]; then
    git -C "$repo" update-index --chmod=+x tools/run
fi
rev=$(commit source)

# Edits after the commit, tracked or not, never reach the store. Two
# fetches at once publish one tree.
printf 'dirty\n' > "$repo/src/main.mkt"
printf 'untracked\n' > "$repo/src/untracked.mkt"
git -C "$repo" add .
"$sources" fetch "$tmp/store" sample "$url" "$rev" "$sha" "$repo" > "$tmp/one" & first=$!
"$sources" fetch "$tmp/store" sample "$url" "$rev" "$sha" "$repo" > "$tmp/two"
wait "$first"
# A slash sorts after a period, unlike a comparison of path components.
cat > "$tmp/want" <<END
100644 101 Kamotsu.toml
100644 13 src/main.mkt
100644 13 tools.txt
100755 10 tools/run
END
bytes=$(wc -c < "$repo/Kamotsu.toml" | tr -d ' ')
sed "s/^100644 101 /100644 $bytes /" "$tmp/want" > "$tmp/exact"
cmp "$tmp/exact" "$tmp/one"
cmp "$tmp/exact" "$tmp/two"
test "$(ls "$tmp/store")" = "$sha" || fail "the store holds more than one entry"
test "$(cat "$tmp/store/$sha/src/main.mkt")" = "fn main() {}"
test "$(cat "$repo/src/main.mkt")" = dirty

# Refusals run side by side. `settle` collects them before the files they
# read change.
count=0
pids=
refuse() {
    count=$((count+1))
    attempt "$tmp/refusal.$count" "$@" &
    pids="$pids $!"
}
attempt() {
    log=$1
    want=$2
    shift 2
    if "$sources" "$@" > "$log.out" 2> "$log.err"; then fail "accepted $*"; fi
    test ! -s "$log.out" || fail "output from a refusal: $*"
    grep -qF -- "$want" "$log.err" || { cat "$log.err" >&2; fail "expected: $want"; }
}
settle() {
    # Keep the logs available until every concurrent refusal has finished.
    failed=0
    for pid in $pids; do wait "$pid" || failed=1; done
    pids=
    test "$failed" = 0
}
a40=$(printf 'a%.0s' 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24 25 26 27 28 29 30 31 32 33 34 35 36 37 38 39 40)
a64=$a40$(printf '%.24s' "$a40")
other=$tmp/other
pin="needs an HTTPS GitHub origin, a full lowercase Git commit ID and a tracked-file SHA-256"
refuse 'invalid pinned package name "../escape"' fetch "$other" ../escape "$url" "$rev" "$sha" "$repo"
refuse 'invalid pinned package name "_a"' fetch "$other" _a "$url" "$rev" "$sha" "$repo"
refuse "$pin" fetch "$other" sample "$url" "$rev" a "$repo"
refuse "$pin" fetch "$other" sample "$url" HEAD "$sha" "$repo"
refuse "$pin" fetch "$other" sample file:///tmp/repo "$rev" "$sha" "$repo"
refuse "$pin" fetch "$other" sample https://github.com/example/ "$rev" "$sha" "$repo"
refuse "$pin" fetch "$other" sample https://github.com/example/.git "$rev" "$sha" "$repo"
refuse "$pin" fetch "$other" sample "$url" "$(echo "$rev" | tr a-f A-F)x" "$sha" "$repo"
settle
test ! -e "$other" || fail "an invalid pin created a store"
refuse 'differs from pin' fetch "$other" sample https://github.com/example/different.git "$rev" "$sha" "$repo"
refuse 'tracked-file SHA-256 mismatch for sample' fetch "$other" sample "$url" "$rev" "$a64" "$repo"
refuse 'is missing offline and must be acquired' fetch "$other" sample "$url" "$rev" "$sha"
refuse 'is missing offline and must be acquired' fetch "$other" sample "$url" "$rev" "$sha" "$tmp/absent"
refuse 'expected an independent Git checkout for sample' fetch "$other" sample "$url" "$rev" "$sha" "$tmp/store"
refuse 'must be acquired from a complete Git checkout or with --online: git failed:' new "$tmp/store" sample "$url" "$a40" "$sha" "$repo"
tree=$(git -C "$repo" rev-parse "$rev^{tree}")
refuse "$tree is not a Git commit" new "$tmp/store" sample "$url" "$tree" "$sha" "$repo"
settle
test -z "$(ls -A "$other")" || fail "a refused fetch left files in the store"

# Git Bash can implement ln -s by copying a regular file. Store the link
# target and mode directly in the Git tree consumed by the source reader.
target=$(printf %s tools.txt | git -C "$repo" hash-object -w --stdin)
git -C "$repo" update-index --add --cacheinfo "120000,$target,link"
linked=$(commit link)
test "$(git -C "$repo" ls-tree "$linked" link | cut -d' ' -f1)" = 120000
refuse 'expected a regular Git blob at "link"' new "$tmp/store" sample "$url" "$linked" "$sha" "$repo"
cp -R "$repo" "$tmp/damaged"
id=$(git -C "$tmp/damaged" rev-parse "$rev:tools.txt")
rm -f "$tmp/damaged/.git/objects/$(printf %.2s "$id")/${id#??}"
refuse "missing Git blob $id" new "$tmp/store" sample "$url" "$rev" "$sha" "$tmp/damaged"

settle

# The store works without the checkout, and every read checks the digest.
rm -rf "$repo"
"$sources" write "$tmp/store" sample "$url" "$rev" "$sha" "$tmp/copy" > "$tmp/three"
cmp "$tmp/exact" "$tmp/three"
"$sources" read sample "$url" "$rev" "$sha" "$tmp/copy" > "$tmp/four"
cmp "$tmp/exact" "$tmp/four"
refuse 'expected package sam-ple_2, found sample' read sam-ple_2 "$url" "$rev" "$sha" "$tmp/copy"
exists='File exists (os error 17)'
if [ -n "$windows" ]; then exists='The file exists. (os error 17)'; fi
refuse "$exists" write "$tmp/store" sample "$url" "$rev" "$sha" "$tmp/copy"
settle
run=$tmp/copy/tools/run
# The store keeps the mode in a second stream of the file on Windows, which a
# copy of only the main stream lacks and a renamed file keeps.
if [ -n "$windows" ]; then mv "$run" "$tmp/marked"; cat "$tmp/marked" > "$run"; else chmod 644 "$run"; fi
refuse 'SHA-256 mismatch' read sample "$url" "$rev" "$sha" "$tmp/copy"
settle
if [ -n "$windows" ]; then rm "$run"; mv "$tmp/marked" "$run"; else chmod 755 "$run"; fi
mkdir "$tmp/copy/.GIT"
printf x > "$tmp/copy/.GIT/config"
refuse 'invalid tracked path ".GIT"' read sample "$url" "$rev" "$sha" "$tmp/copy"
settle
rm -rf "$tmp/copy/.GIT"
if [ -n "$windows" ]; then echo "sources: a pipe in a copy was NOT RUN on Windows"
else
    mkfifo "$tmp/copy/pipe"
    refuse 'expected a regular file at' read sample "$url" "$rev" "$sha" "$tmp/copy"
    settle
fi
printf 'different\n' > "$tmp/store/$sha/tools.txt"
refuse "cannot load pinned sample ($sha): tracked-file SHA-256 mismatch" fetch "$tmp/store" sample "$url" "$rev" "$sha"
settle
echo "Source store: 1 commit fetched twice at once, 2 exports read back, $count refusals, $locks locks, $indexes indexes, $questions questions, $(wc -l < "$tmp/pairs" | tr -d " ") differences"
