#!/bin/sh
# Compare original library exports with independent answers and models.
set -eu
export LC_ALL=C
operation=exports
if [ "$#" = 2 ] && [ "$1" = --blake3-stream ]; then
    operation=stream
    shift
fi
if [ "$#" != 1 ]; then
    echo "usage: $0 EXPORTED_LIBRARIES | --blake3-stream BLAKE3_PACKAGE" >&2
    exit 2
fi
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
catalog=$(CDPATH='' cd "$1" && pwd -P)
bin=${BIN:-"$here/../../target/toolchain"}
pkg=$bin/makoto-package
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-vectors.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM

# Run the BLAKE3 host study without a package export or a legacy driver.
# Only the private diagnostic copy gains accessors for the nine state fields.
blake3_stream() {
    study=$here/../../libraries/studies/host-callers/diagnostics
    src=$work/stream/src
    mkdir -p "$src"
    cp "$catalog/Kamotsu.toml" "$work/stream/"
    for name in blake3 blake3.spec blake3.proof; do
        cp "$catalog/src/$name.mkt" "$src/"
    done
    "$pkg" lock "$work/stream" > "$work/source.lock"
    case $(cat "$work/source.lock") in
        'makoto-seed/1 sha256:990e8e635232b9b23a190064194ad6d64b7f47cd8e2cd781c835fce314299603')
            echo "BLAKE3 host trial" ;;
        'makoto-seed/1 sha256:fd84774187d447a4b02e6c35b788e92708872ce8ce2275023d7e89d05dd873a0')
            echo "BLAKE3 standalone library" ;;
        *) echo "Unexpected BLAKE3 source lock" >&2; exit 1 ;;
    esac
    "$pkg" locked "$work/stream" "$work/source.lock" > "$work/locked"
    "$pkg" source "$work/stream" > "$work/source"
    cmp "$work/locked" "$work/source"
    cp "$study/blake3_vectors.txt" "$work/answers"
    if command -v sha256sum >/dev/null 2>&1; then
        sum=$(sha256sum < "$work/answers")
    else
        sum=$(shasum -a 256 < "$work/answers")
    fi
    [ "${sum%% *}" = 258f7f5157a33f2dc2ffa6d5923c25172793cf3c71db6d60779d68b65d10fae3 ]
    # Keep the original test and example input separate from the probe.
    printf 'mod blake3;\nfn main() {}\n' > "$src/main.mkt"
    sh "$here/../input.sh" "$src" blake3 > "$work/original"
    [ "$(grep -c '^#\[test\]' "$work/original")" = 2 ]
    cp "$study/blake3_runtime.mkt" "$src/main.mkt"
    for part in mkt spec.mkt; do
        printf '\n' >> "$src/blake3.$part"
        cat "$study/blake3_counters.$part" >> "$src/blake3.$part"
    done
    sh "$here/../input.sh" "$src" blake3 > "$work/runtime"
    cp "$study/blake3_reference.mkt" "$work/reference"
    # Change only the 193rd output byte, after three full output blocks.
    sed '1s/.$/0/' "$work/answers" > "$work/bad"
    if cmp -s "$work/answers" "$work/bad"; then
        sed '1s/.$/1/' "$work/answers" > "$work/bad"
    fi
    sed '1d' "$work/answers" > "$work/short"
    sed '1p' "$work/answers" > "$work/duplicate"
    for mode in seed checked; do
        for job in original reference runtime; do
            exe=$work/$job-$mode
            "$bin/makoto-$mode" < "$work/$job" > "$exe.c"
            set --
            if [ "$job" = original ]; then
                set -- -DMAKOTO_TEST
                if [ "$mode" = checked ]; then
                    [ "$(grep -c '^m_bool admitted=1;' "$exe.c")" = 12 ]
                    set -- "$@" -DMAKOTO_REQUIRE_ALL_EXAMPLES
                fi
            fi
            if [ "${SANITIZE:-0}" = 1 ]; then
                set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
            fi
            "${CC:-cc}" -std=c11 -O2 -Werror=return-type -Werror=incompatible-pointer-types "$@" "$exe.c" -o "$exe"
        done
        "$work/original-$mode" </dev/null
        "$work/reference-$mode" > "$work/generated"
        cmp "$work/answers" "$work/generated"
        "$work/runtime-$mode" < "$work/generated" > "$work/result"
        cmp "$work/expected" "$work/result"
        for bad in short duplicate bad; do
            status=0
            "$work/runtime-$mode" < "$work/$bad" > "$work/refused" || status=$?
            [ "$status" = 1 ] && [ ! -s "$work/refused" ] || exit 1
        done
        echo "$mode passed the BLAKE3 originals and rejected three altered streams."
        cat "$work/result"
    done
}

if [ "$operation" = stream ]; then
    cat > "$work/expected" <<'EXPECTED'
Matched 48 digest prefixes and 480 XOF outputs across 12291 byte updates
Matched 54 carry lengths, the final permitted byte and 7 atomic rejections
EXPECTED
    blake3_stream
    exit 0
fi

# Pin the answers and exact library inputs before either compiler runs.
copy_export() {
    [ ! -L "$catalog/$1" ]
    cp -R "$catalog/$1" "$work/$1"
    "$pkg" verify-tree "$work/$1" "$2" > /dev/null
}
copy_export blake3 e57ce838f52f70cc865431bee2d826000658940b7bbf7f68abf13444ed0e4cfd
copy_export zeroize 4eaf2d92b2dc28a7f7164f8ebdc0739ebbc6f036b4771f3ecb8e058515ba3e47
copy_export subtle f346a0f5fe1d2df884a7b6302a85d13bc0061273a81e75ef5c7bca3d86dade3e
copy_export byteorder 3c93b956604911a8e7a086b295a2208f4913a563fa5174a80d11761d4f98131e
copy_export percent_encoding dc86cdbbaf3217a8a7f6041d730e5f8c0d0c180b3d652cd879fc8b6f1bff5b47
copy_export hex 0614f7453f83ef7376c60436623592b1c8980dd88b48654718db4923d863e853
copy_export memchr 1d864e4804b890425a8efce0bb0d4709a4a8075f25c52cf643a0aca80dde8e44
copy_export getrandom a6f9547beb72fbc076b0762f15cf968d1da3f39e270621d2d8075e9b7382570a
copy_export tempfile 4810634157f49475911875eadc47d9c5c33bc351482de1562bbbb61293a535b8
copy_export arrayvec 46cd5c64151e6c8d1c34aa37f7d583da63bfdd7832219cace860c4ae4380082f

compile() {
    "$pkg" freeze "$1" "$work/$2.lock"
    "$pkg" locked "$1" "$work/$2.lock" > "$work/$2.input"
    for mode in seed checked; do
        exe=$work/$2-$mode
        "$bin/makoto-$mode" < "$work/$2.input" > "$exe.c"
        "${CC:-cc}" -std=c11 -O2 -Werror=return-type "$exe.c" -o "$exe"
    done
}

build() {
    project=$work/test_$1
    mkdir -p "$project/src"
    release=0.2.0
    if [ "$1" = getrandom ]; then
        # Keep the historical io grant used by the 0.1 host probe.
        release=0.1.0
        cp "$work/getrandom/conformance/host.mkt" "$project/src/main.mkt"
    else
        cp "$here/vectors/$1.mkt" "$project/src/main.mkt"
    fi
    cat > "$project/Kamotsu.toml" <<TOML
[package]
name = "test_$1"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "$release"
[capabilities]
io = true
TOML
    if [ "$1" = zeroize ] || [ "$1" = tempfile ]; then
        echo 'env = true' >> "$project/Kamotsu.toml"
    fi
    if [ "$#" = 2 ]; then
        printf '[dependencies]\n%s = { path = "../%s" }\n' "$2" "$2" >> "$project/Kamotsu.toml"
    fi
    compile "$project" "$1"
}
build blake3 blake3
build guarded
build zeroize zeroize
build subtle_cases
build subtle
build subtle_check subtle
build getrandom getrandom
build arrayvec
build arrayvec_check arrayvec
for name in byteorder percent_encoding memchr tempfile; do
    build "$name"
    compile "$work/$name/conformance" "${name}_check"
done

# The additional XOF answers are the two 32-byte reference arrays from
# rust_derive_key_and_extended_output_for_empty_and_tree_inputs.
cp "$work/blake3/conformance/vectors.txt" "$work/hashes"
cat >> "$work/hashes" <<'ANSWERS'
derive-key 0 XOF[0..2048] f0c2f61c128b1318094ccfe9d3d3ad3edf06dc97c7cced4caf2c2c6d7af2e0b3
derive-key 3073 XOF[0..2048] 20385e39423d04fa2beb70985e643e45a453c329bde5bcd5d65ee085f91a3c27
ANSWERS

expect_failure() {
    code=$1
    shift
    if "$@" > "$work/rejected"; then
        echo "Unexpected acceptance by $1" >&2
        exit 1
    else
        [ "$?" = "$code" ] && [ ! -s "$work/rejected" ] || exit 1
    fi
}
for mode in seed checked; do
    "$work/blake3-$mode" > "$work/digests"
    cmp "$work/hashes" "$work/digests"
    "$work/guarded-$mode" > "$work/expected"
    "$work/zeroize-$mode" 0 1 2 15 16 31 32 33 47 48 63 64 65 255 256 4096 > "$work/wipes"
    [ "$(wc -l < "$work/wipes")" -eq 5072 ]
    cmp "$work/expected" "$work/wipes"
    "$work/zeroize-$mode" 65533 > "$work/largest"
    [ "$(wc -l < "$work/largest")" -eq 65536 ]
    for bad in '' -1 1x . 65534 999999 00000000000000000000000000000000000000000000000000000000000000000; do
        expect_failure 1 "$work/zeroize-$mode" "$bad"
    done
    # Single-file tree from the published generator, with file name cases.
    mkdir "$work/corpus-$mode"
    cases=$work/corpus-$mode/cases
    "$work/subtle_cases-$mode" > "$cases"
    [ "$(wc -c < "$cases")" -eq $((66648 * 37)) ]
    "$pkg" verify-tree "$work/corpus-$mode" 615c276cd63377cb2d428b04f66909c075245f3dcc2ffd2941f20ebbcfe70b44 > /dev/null
    "$work/subtle-$mode" < "$cases" > "$work/model-$mode"
    "$work/subtle_check-$mode" < "$cases" > "$work/actual"
    [ "$(wc -l < "$work/actual")" -eq 66648 ]
    cmp "$work/model-$mode" "$work/actual"
    printf 'short' > "$work/short"
    expect_failure 1 "$work/subtle-$mode" < "$work/short"
    expect_failure 1 "$work/subtle_check-$mode" < "$work/short"
    "$work/arrayvec-$mode" > "$cases"
    "$pkg" verify-tree "$work/corpus-$mode" 9778d152d4cd724e8dd04c9a352cbee7effdc169fdd9a7ee56171b105e0bff02 > /dev/null
    "$work/arrayvec_check-$mode" < "$cases" > "$work/actual"
    printf '2002\n' > "$work/count"
    cmp "$work/count" "$work/actual"
    # One scenario of capacity one with one push of 42. Exercise bad
    # framing, a dishonest status, and a changed initialized byte.
    printf '\001\001\000\001\000\000\052\000\000\000' > "$work/push"
    printf '\001' > "$work/short"
    expect_failure 1 "$work/arrayvec_check-$mode" < "$work/short"
    cp "$work/push" "$work/wrong"
    printf '\000\000\001\000\052' >> "$work/wrong"
    expect_failure 2 "$work/arrayvec_check-$mode" < "$work/wrong"
    cp "$work/push" "$work/wrong"
    printf '\001\000\001\000\053' >> "$work/wrong"
    expect_failure 3 "$work/arrayvec_check-$mode" < "$work/wrong"
    for name in byteorder percent_encoding memchr; do
        rows=128
        if [ "$name" = percent_encoding ]; then rows=9; fi
        if [ "$name" = memchr ]; then rows=256; fi
        "$work/$name-$mode" > "$work/expected"
        "$work/${name}_check-$mode" > "$work/actual"
        [ "$(wc -l < "$work/actual")" -eq "$rows" ]
        cmp "$work/expected" "$work/actual"
    done
    printf '0 32 65535 4 8\n' > "$work/widths"
    "$work/getrandom-$mode" > "$work/actual"
    cmp "$work/widths" "$work/actual"
    sh "$here/vectors/tempfile.sh" "$work/tempfile_check-$mode" "$work/tempfile-$mode" "$work/publish-$mode"
    echo "$mode matched 13 BLAKE3 vectors, 16 guarded wipe cases, 66648 subtle records, 128 byteorder rows, 9 percent_encoding rows and 256 memchr rows"
    echo "$mode passed 2002 arrayvec operations, getrandom widths and tempfile publication, refusal and eight-writer controls"
done
cmp "$work/model-seed" "$work/model-checked"
