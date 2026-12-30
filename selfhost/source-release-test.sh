#!/bin/sh
# Small end-to-end release test. Only the source package and its trusted
# pin come from the fixture. The verifier directory contains no issuer.
set -eu
if [ "$#" != 1 ]; then
    echo "usage: $0 BIN" >&2
    exit 2
fi
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
bin=$(CDPATH='' cd "$1" && pwd -P)
release=$here/source-release.sh
fixture=$here/maintainer/complete-replay
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-source-release.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
export LC_ALL=C
pkg="$work/sample package"
pin=$fixture/source.binary
only=$work/verifier
plain="$work/plain bundle"
cp -R "$fixture/package" "$pkg"
mkdir "$only"
ln -s "$bin/makoto-derive" "$only/makoto-derive"
ln -s "$bin/makoto-package" "$only/makoto-package"

for dest in "$plain" "$work/checked"; do
    set --
    if [ "$dest" = "$work/checked" ]; then set -- --checked; fi
    BIN=$bin sh "$release" build "$pkg" "$pin" "$dest" "$@"
    [ "$(wc -l < "$dest/source.proof")" -eq 14 ]
    [ -s "$dest/program" ] && [ -x "$dest/program" ] || exit 1
    BIN=$only sh "$release" verify "$pkg" "$pin" "$dest" "$@"
done
cmp "$plain/source.proof" "$work/checked/source.proof"
BIN=$bin sh "$release" build "$pkg" "$pin" "$work/again"
cmp "$plain/source.proof" "$work/again/source.proof"
cmp "$plain/program" "$work/again/program"

# Match the C input and linker output basenames. ELF objects can retain
# the input name in a FILE symbol. Build independently from the lock.
"$bin/makoto-package" lock "$pkg" > "$work/source.lock"
"$bin/makoto-package" build-locked "$pkg" "$work/source.lock" > "$work/program.c"
for name in makoto-seed makoto-package; do
    "${CC:-cc}" -std=c11 -Werror=return-type -O2 "$work/program.c" -o "$work/$name"
    dest=$work/local-$name
    BIN=$bin sh "$release" build "$pkg" "$pin" "$dest" --link-name "$name"
    cmp "$dest/program" "$work/$name"
    BIN=$only sh "$release" verify "$pkg" "$pin" "$dest" --link-name "$name"
done
for bad in '' . .. ../escape; do
    rc=0
    BIN=$bin sh "$release" build "$pkg" "$pin" "$work/bad" --link-name "$bad" 2> "$work/err" || rc=$?
    [ "$rc" = 2 ] && [ ! -e "$work/bad" ] || exit 1
done

reject() {
    status=0
    "$@" > "$work/out" 2> "$work/err" || status=$?
    if [ "$status" != 1 ] || [ -s "$work/out" ]; then
        echo "Expected rejection from $*" >&2
        cat "$work/err" >&2
        exit 1
    fi
}

# The grouped path must produce the same native programs. Its receipts
# authenticate the separate source lock and stream inventory together.
stream=$fixture/source.stream
lock=$work/source.lock
for mode in plain checked; do
    dest=$work/group-$mode
    reference=$plain
    set -- --groups "$lock"
    if [ "$mode" = checked ]; then
        set -- "$@" --checked
        reference=$work/checked
    fi
    BIN=$bin sh "$release" build "$pkg" "$stream" "$dest" "$@"
    cmp "$dest/program" "$reference/program"
    BIN=$only sh "$release" verify "$pkg" "$stream" "$dest" "$@"
done
cmp "$work/group-plain/source.proof" "$work/group-checked/source.proof"
BIN=$bin sh "$release" build "$pkg" "$stream" "$work/trace" --groups "$lock" --trace-first
grep -Fq '"profile":"makoto-source-refutation/1"' "$work/trace/source.proof"
cmp "$work/trace/program" "$plain/program"
BIN=$only sh "$release" verify "$pkg" "$stream" "$work/trace" --groups "$lock"

# A library publishes a translation and its proofs without a host link.
# Reproduce the two modes with a verifier that cannot call the issuer.
lib="$here/source-pinned/adler2"
for mode in plain checked; do
    dest="$work/library $mode"
    set -- --library
    if [ "$mode" = checked ]; then set -- "$@" --checked; fi
    BIN=$bin CC=false sh "$release" build "$lib" "$lib.pin" "$dest" "$@"
    [ "$(wc -l < "$dest/source.proof")" -eq 69 ]
    [ -s "$dest/library.c" ] && [ ! -e "$dest/program" ]
    BIN=$only CC=false sh "$release" verify "$lib" "$lib.pin" "$dest" "$@"
    "${CC:-cc}" -std=c11 -Werror=return-type -DMAKOTO_TEST "$dest/library.c" -o "$work/suite"
    "$work/suite"
done
dest="$work/library plain"
cmp "$dest/source.proof" "$work/library checked/source.proof"
reject env BIN="$only" sh "$release" verify "$lib" "$here/source-pinned/ctr.pin" "$dest" --library
reject env BIN="$only" sh "$release" verify "$lib" "$lib.pin" "$dest"
reject env BIN="$only" sh "$release" verify "$pkg" "$pin" "$plain" --library
reject env BIN="$bin" sh "$release" build "$pkg" "$pin" "$work/refused" --library
[ ! -e "$work/refused" ]
printf '\n' >> "$dest/library.c"
reject env BIN="$only" sh "$release" verify "$lib" "$lib.pin" "$dest" --library
grep -Fq 'Rebuilt library translation differs' "$work/err"
dest="$work/library checked"
sed '$d' "$dest/source.proof" > "$work/truncated"
mv "$work/truncated" "$dest/source.proof"
reject env BIN="$only" sh "$release" verify "$lib" "$lib.pin" "$dest" --library --checked

# The proof format is an explicit caller choice. A valid selection may
# never be reinterpreted as weights or as a binary receipt.
lib="$here/source-pinned/aead"
dest="$work/selected"
BIN=$only CC=false sh "$release" build "$lib" "$lib.pin" "$dest" --library --selections
[ "$(wc -l < "$dest/source.proof")" -eq 54 ]
BIN=$only CC=false sh "$release" verify "$lib" "$lib.pin" "$dest" --library --selections
reject env BIN="$only" sh "$release" verify "$lib" "$lib.pin" "$dest" --library
reject env BIN="$only" sh "$release" verify "$lib" "$lib.pin" "$dest" --library --selections --checked

# Two archive versions commit to the same Adler-32 sources. The resulting
# library must agree while their serialized proof streams stay distinct.
lib="$here/source-pinned/adler2"
for version in 2 11; do
    archive=$lib.pin
    if [ "$version" = 11 ]; then archive=$lib-v11.pin; fi
    dest=$work/selection-$version
    BIN=$only CC=false sh "$release" build "$lib" "$archive" "$dest" --library --selections
    BIN=$only CC=false sh "$release" verify "$lib" "$archive" "$dest" --library --selections
done
cmp "$work/selection-2/library.c" "$work/selection-11/library.c"
reject env BIN="$only" sh "$release" verify "$lib" "$lib.pin" "$dest" --library --selections
reject env BIN="$only" sh "$release" verify "$lib" "$lib-v11.pin" "$work/selection-2" --library --selections
for name in model_sample zeroize; do
    lib=$here/source-pinned/$name
    dest=$work/selected-$name
    BIN=$only CC=false sh "$release" build "$lib" "$lib.pin" "$dest" --library --selections --checked
    BIN=$only CC=false sh "$release" verify "$lib" "$lib.pin" "$dest" --library --selections --checked
    reject env BIN="$only" sh "$release" verify "$lib" "$lib.pin" "$dest" --library --checked
done

# Rebuilding a substituted program must fail without ever executing it.
export MARKER="$work/ran"
cat > "$work/again/program" <<'IMPOSTER'
#!/bin/sh
touch "$MARKER"
IMPOSTER
reject env BIN="$only" sh "$release" verify "$pkg" "$pin" "$work/again"
grep -Fq 'Rebuilt executable differs' "$work/err"
[ ! -e "$MARKER" ]

# No host compilation is permitted after proof or identity failure.
cat > "$work/watch" <<'WATCH'
#!/bin/sh
touch "$MARKER"
while [ "$#" -gt 1 ]; do
    if [ "$1" = -o ]; then cp "$0" "$2"; break; fi
    shift
done
exit 1
WATCH
chmod +x "$work/watch"
export CC="$work/watch"
export BIN="$bin"
reject sh "$release" verify "$pkg" "$stream" "$plain" --groups "$lock"
reject sh "$release" verify "$pkg" "$pin" "$work/group-plain"
reject sh "$release" verify "$pkg" "$stream" "$work/group-plain" --groups "$stream"
reject sh "$release" build "$pkg" "$pin" "$work/refused" --groups "$lock"
[ ! -e "$work/refused" ]
printf '0\n' >> "$work/group-plain/source.proof"
reject sh "$release" verify "$pkg" "$stream" "$work/group-plain" --groups "$lock"
[ ! -e "$MARKER" ]
reject sh "$release" build "$pkg" "$pin" "$plain"
ln -s "$work/absent" "$work/link"
reject sh "$release" build "$pkg" "$pin" "$work/link"
[ -L "$work/link" ]
sed 's/ 14$/ 13/' "$pin" > "$work/changed.pin"
reject sh "$release" build "$pkg" "$work/changed.pin" "$work/refused"
reject sh "$release" verify "$pkg" "$work/changed.pin" "$plain"
printf '\n# same statements, different source log\n' >> "$pkg/Kamotsu.toml"
reject sh "$release" build "$pkg" "$pin" "$work/refused"
reject sh "$release" verify "$pkg" "$pin" "$plain"
cp "$fixture/package/Kamotsu.toml" "$pkg/"

for edit in '1d' "\$d" '1p' 's/\[\[1\]\]/[[0]]/'; do
    sed "$edit" "$work/again/source.proof" > "$plain/source.proof"
    if cmp -s "$plain/source.proof" "$work/again/source.proof"; then exit 1; fi
    reject sh "$release" verify "$pkg" "$pin" "$plain"
done
cp "$work/again/source.proof" "$plain/source.proof"
for file in program source.proof; do
    mv "$plain/$file" "$work/original"
    ln -s "$work/original" "$plain/$file"
    reject sh "$release" verify "$pkg" "$pin" "$plain"
    rm "$plain/$file"
    mv "$work/original" "$plain/$file"
done

# A successful issuer that omits a claim must not bypass replay in build.
export ISSUER="$bin/makoto-reissue" ORIGINAL="$work/full"
cat > "$only/makoto-reissue" <<'TRUNCATE'
#!/bin/sh
set -eu
"$ISSUER" "$@" > "$ORIGINAL"
sed '$d' "$ORIGINAL"
TRUNCATE
chmod +x "$only/makoto-reissue"
reject env BIN="$only" sh "$release" build "$pkg" "$pin" "$work/refused"
cmp "$ORIGINAL" "$plain/source.proof"
rm "$only/makoto-reissue"

# Even a C difference that preserves the compiled program must stop
# both operations. Exercise the separate locked build in both modes.
export DRIVER="$bin/makoto-package"
rm "$only/makoto-package"
ln -s "$bin/makoto-reissue" "$only/makoto-reissue"
cat > "$only/makoto-package" <<'DIFFER'
#!/bin/sh
set -eu
"$DRIVER" "$@"
case "$1" in build-locked|build-checked-locked) printf '\n' ;; esac
DIFFER
chmod +x "$only/makoto-package"
reject env BIN="$only" sh "$release" build "$pkg" "$pin" "$work/refused"
grep -Fq 'Verified and locked translations differ.' "$work/err"
reject env BIN="$only" sh "$release" verify "$pkg" "$pin" "$work/checked" --checked
grep -Fq 'Verified and locked translations differ.' "$work/err"
[ ! -e "$MARKER" ]

# An actual host failure must not publish even a partial bundle.
reject sh "$release" build "$pkg" "$pin" "$work/refused"
[ -e "$MARKER" ] && [ ! -e "$work/refused" ] && [ ! -L "$work/refused" ] || exit 1
for path in "$work"/refused.build.*; do [ ! -e "$path" ] || exit 1; done
echo 'Rebuilt 14 binary proofs and 69 library proofs in both modes. Rejected altered evidence, source, translations and programs.'
