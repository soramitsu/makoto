#!/bin/sh
# S2-22 over stored programs. The source-lowering test uses the same
# independent 0.1 fixtures and is a separate qualification.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../.." && pwd -P)
tools=${1:-$root/target/toolchain}
golden=$root/crates/makoto-core/tests/golden
tmp=$(mktemp -d "${TMPDIR:-/tmp}/stored-core.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

hash() {
    if command -v sha256sum >/dev/null; then sha256sum | cut -d' ' -f1
    else shasum -a 256 | cut -d' ' -f1
    fi
}

# Do not take paths from digests.txt. Check the entire ordered manifest,
# including the digest of the original bytes before decoding.
names='codec divrem fill ledger mask norito search transfer'
for name in $names; do
    file=$golden/$name.core.json
    size=$(wc -c < "$file")
    digest=$({ printf 'makoto.core.v1\000'; head -c "$((size-1))" "$file"; } | hash)
    printf '%s sha256:%s\n' "$name" "$digest"
done > "$tmp/stored"
diff -u "$golden/digests.txt" "$tmp/stored"

mask=$golden/mask.core.json
jq 'to_entries | reverse | from_entries' "$mask" > "$tmp/reordered"
jq -c '.package += "_changed"' "$mask" > "$tmp/changed"
head -c "$(($(wc -c < "$mask")-1))" "$mask" > "$tmp/no-lf"
{ cat "$mask"; printf '\n'; } > "$tmp/extra-lf"
ln -s "$mask" "$tmp/link"
sed 's/"entry":/"entry":null,"entry":/' "$mask" > "$tmp/duplicate"
sed 's/"hint":"Bits"/"hint":"Bit"/' "$mask" > "$tmp/hint"
sed 's/"Bytes":\[32\]/"Bytes":[256]/' "$golden/codec.core.json" > "$tmp/byte"
jq 'first(.. | objects | .Binary? | arrays) |= .[0:2]' "$mask" > "$tmp/tuple"

reject() {
    rc=0
    "$tool" "$@" > "$tmp/out" 2> "$tmp/err" || rc=$?
    if [ "$rc" -ne 1 ] || [ -s "$tmp/out" ] || [ ! -s "$tmp/err" ]; then
        echo "expected a clean refusal of $*" >&2
        exit 1
    fi
}

for kind in seed checked; do
    tool=$tmp/core-$kind
    sh "$here/build.sh" "$tools/makoto-$kind" "$tool" "$tool-tests"
    "$tool-tests"
    for name in $names; do
        file=$golden/$name.core.json
        "$tool" encode "$file" > "$tmp/rebuilt"
        cmp "$file" "$tmp/rebuilt"
        pin=$("$tool" check "$file")
        # The extended reader must omit the new fields on old programs.
        extended=$("$tool" check-02 Program "$file")
        test "$extended" = "$pin"
        printf '%s %s\n' "$name" "$pin"
    done > "$tmp/actual"
    diff -u "$golden/digests.txt" "$tmp/actual"

    # Regenerate the field order from typed values, retaining changed
    # data. The strict mode also requires canonical spacing and one LF.
    "$tool" encode "$tmp/reordered" > "$tmp/rebuilt"
    cmp "$mask" "$tmp/rebuilt"
    "$tool" encode "$tmp/changed" > "$tmp/rebuilt"
    cmp "$tmp/changed" "$tmp/rebuilt"
    pin=$("$tool" check "$tmp/changed")
    if grep -Fqx "mask $pin" "$tmp/actual"; then exit 1; fi
    for file in reordered no-lf extra-lf; do reject check "$tmp/$file"; done
    for file in link duplicate hint byte tuple; do reject encode "$tmp/$file"; done
    for edit in '.entry=4294967296' '.entry=-1' '.entry=1.5' 'del(.files)' \
        '.examples[0].positive=1' '.fns[0].span.file="1"' '.fns[0].partial=false' \
        '.fns[0].ret={"Int":"U7"}' '.fns[5].body[0].kind={"Return":{"value":{"Copy":-1}}}' \
        '.examples[0].args[0].before.kind={"Int":10}' '.types=[{"Enum":null}]'
    do
        jq "$edit" "$mask" > "$tmp/bad"
        reject encode "$tmp/bad"
    done
    reject check "$mask" extra
    echo "$kind matched all eight stored Core programs and digests"
    sh "$here/services-check.sh" "$tool" "$tmp"
    echo "$kind passed the 0.2 Core round trips, defaults and classifications"
done
