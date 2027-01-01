#!/bin/sh
# Exercise the archive reader without importing the production verifier.
set -eu
export LC_ALL=C
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
bin=${BIN:-$here/../../../target/toolchain}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/archive-goals.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
driver=$bin/makoto-package
"$driver" lock "$here" > "$tmp/lock"
"$driver" locked "$here" "$tmp/lock" > "$tmp/input"
"$bin/makoto-seed" < "$tmp/input" > "$tmp/goals.c"
"$driver" build-locked "$here" "$tmp/lock" > "$tmp/locked.c"
cmp "$tmp/goals.c" "$tmp/locked.c"
"${CC:-cc}" -std=c11 -O2 -Werror=return-type -Werror=incompatible-pointer-types \
    "$tmp/goals.c" -o "$tmp/goals"

# Independently calculated with jq's tojson and shasum over the
# domain-separated bytes. Include all short JSON escapes except NUL,
# which is the archive's field separator.
printf 'δοκιμή\n\000one#test.1\000a \134\042quote\134\042\t→\n\001\b\f\r\000<u64 as Ord>::lt#test.2\000True\000' > "$tmp/sample"
cat > "$tmp/expected" <<'EXPECTED'
one#test.1 sha256:7998f5b0c1be94d1084eff88848b4603f263dc37f7683920714a773ca6f11116
<u64 as Ord>::lt#test.2 sha256:10870d63bf2c800eeb1b129128b87e8c4c8090dd1dcc99a38c0b78940ac1268e
EXPECTED
"$tmp/goals" "$tmp/sample" > "$tmp/actual"
cmp "$tmp/expected" "$tmp/actual"
printf 'defs\000' > "$tmp/no-claims"
"$tmp/goals" "$tmp/no-claims" > "$tmp/actual"
test ! -s "$tmp/actual"

reject() {
    rc=0
    "$tmp/goals" "$@" > "$tmp/actual" 2> "$tmp/err" || rc=$?
    test "$rc" -eq 1 && test -s "$tmp/err" && test ! -s "$tmp/actual" || {
        echo "Invalid archive was accepted, crashed or produced partial output" >&2
        exit 1
    }
}
reject
reject "$tmp/missing"
reject "$tmp/sample" "$tmp/sample"
for bad in '' 'defs' '\377\000' 'd\000x' 'd\000x\000' 'd\000x\000P' \
    'd\000\000P\000' 'd\000x\000\000' 'd\000x\tq\000P\000' 'd\000 x\000P\000' 'd\000x \000P\000' \
    'd\000x\000P\000x\000Q\000' 'd\000x\000P\000y\000Q' \
    'd\000x\000P\000\377\000Q\000' 'd\000x\000P\000y\000\377\000'
do
    printf '%b' "$bad" > "$tmp/bad"
    reject "$tmp/bad"
done
# Optional exhaustive check of the same standard writer. Leave the ordinary
# archive comparison usable with a frozen package driver and seed alone.
if test "${1-}" = --canonical; then
    shift
    root=$here/../../..
    audit=$root/formal/lean/audit/NativeProof
    review=$audit/CanonicalStringSource.lean
    pkg=$tmp/canonical
    mkdir -p "$pkg/src"
    cp "$here/Kamotsu.toml" "$pkg/"
    cp "$here/canonical.mkt" "$pkg/src/main.mkt"
    # Use only the independent observation reader. Supply its explicit
    # effect for the bootstrap compiler, which requires this on io calls.
    sed -n '/^use std::/p; /^fn nibble(/,$ {
        /^pub fn table(/s/ -> bool {$/ -> bool uses io {/
        p
    }' "$audit/runner/src/writer.mkt" > "$pkg/src/alphabet.mkt"

    "$driver" lock "$pkg" > "$tmp/audit.lock"
    "$driver" locked "$pkg" "$tmp/audit.lock" > "$tmp/audit.input"
    # The installed driver and checkout can have different libraries.
    # Bind the first run to the reader's actual modules, then separately
    # exercise the checked-out writer when either module has changed.
    sh "$here/../reference-input.sh" "$pkg/src/main.mkt" "$tmp/current" \
        bytes utf8 decimal hex json_string -- alphabet > "$tmp/current.input"
    variants=audit
    for name in json_string utf8; do
        for input in input audit.input current.input; do
            awk -v module="__std_$name" '
                /^#(file|spec|proof) / { emit = ($1 == "#file" && $2 == module); next }
                emit { sub(/^use __std_/, "use std::"); print }
            ' "$tmp/$input" > "$tmp/$input.source"
            test -s "$tmp/$input.source"
        done
        cmp "$tmp/input.source" "$tmp/audit.input.source"
        { cat "$root/std/$name.mkt"; echo; } > "$tmp/source"
        cmp "$tmp/source" "$tmp/current.input.source"
        if ! cmp -s "$tmp/input.source" "$tmp/source"; then variants='audit current'; fi
    done

    compile() {
        "$bin/makoto-$mode" < "$1" > "$tmp/writer.c"
        "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types \
            "$tmp/writer.c" -o "$tmp/writer"
    }
    alphabet() {
        compile "$1"
        "$tmp/writer" > "$tmp/table"
        cmp "$review" "$tmp/table"

        # Change only the writer in a separate framed input. Escapes must
        # change the table. A changed ordinary scalar or an accepted bad
        # encoding must instead stop the traversal before any output.
        for fault in tab uppercase space invalid; do
            case $fault in
                tab)
                    edit='s/9 => 116,/9 => 110,/'
                    sed '/^  | 9 => /s/t/n/' "$review" > "$tmp/changed-table" ;;
                uppercase)
                    edit='s/87 + n % 16/55 + n % 16/'
                    sed '/^  | [0-9]* => "\\\\u00/y/abcdef/ABCDEF/' "$review" > "$tmp/changed-table" ;;
                space) edit='s/c < 32 || c == 34 || c == 92/c <= 32 || c == 34 || c == 92/' ;;
                invalid) edit='s/if !valid(&text) {/if false {/' ;;
            esac
            sed "/^#file __std_json_string$/,/^#file /$edit" "$1" > "$tmp/changed"
            if cmp -s "$1" "$tmp/changed"; then echo "Missing $fault edit" >&2; exit 1; fi
            compile "$tmp/changed"
            rc=0
            "$tmp/writer" > "$tmp/table" || rc=$?
            case $fault in
                tab|uppercase)
                    test "$rc" -eq 0
                    cmp "$tmp/changed-table" "$tmp/table"
                    if cmp -s "$review" "$tmp/table"; then echo "Missed $fault change" >&2; exit 1; fi ;;
                space|invalid)
                    test "$rc" -eq 1 && test ! -s "$tmp/table" || exit 1 ;;
            esac
        done
        echo "makoto-$mode ($variant) matched 1,112,064 scalars, rejected 12 malformed inputs and detected four writer changes."
    }
    for variant in $variants; do
        for mode in seed checked; do
            alphabet "$tmp/$variant.input"
        done
    done
fi

while test "$#" -gt 0; do
    test "$#" -ge 2 || { echo "Expected ARCHIVE IDS pairs" >&2; exit 2; }
    "$tmp/goals" "$1" > "$tmp/actual"
    cmp "$2" "$tmp/actual"
    shift 2
done
echo "Matched ordered goal hashes and rejected 18 invalid inputs without partial output."
