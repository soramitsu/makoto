# Shell functions of the two services JSON comparisons. Set $root first.
# shellcheck shell=sh
# shellcheck disable=SC1091,SC2034,SC2154

# The revisions of the original comparison.
KASUMI=ec0e5db0e5dd518a8ec1c07af0ed85ce971c0381
NIUE=d3111b81cc2aa89971a3d8c3c46c50969dfada85
here=$root/scripts/services-json
library=$root/libraries/serde_json
seed=$root/target/toolchain/makoto-seed
kamotsu=
kasumi=
report=

fail() { echo "$1" >&2; exit 1; }
digest() { # FILE
    if command -v sha256sum > /dev/null 2>&1; then sha256sum < "$1"; else shasum -a 256 < "$1"; fi | cut -d ' ' -f 1
}
same() { # FILE DIGEST MESSAGE
    [ "$(digest "$1")" = "$2" ] || fail "$3"
}
file() { # PATH  An absolute path of an existing file.
    [ -f "$1" ] || fail "no file $1"
    echo "$(CDPATH='' cd "$(dirname "$1")" && pwd -P)/$(basename "$1")"
}
revision() { # REPOSITORY COMMIT
    git -C "$1" cat-file -e "$2^{commit}" || fail "no revision $2 in $1"
}

# Build the program that prepares the inputs and compares the replies.
build_compare() { # NEW_PROGRAM [--tests NEW_TESTS]
    program=$1
    shift
    sh "$root/toolchain/build-tool.sh" "$seed" "$here/compare.mkt" "$program" "$@" \
        --std "bytes byte_index byte_writer decimal file_args fs hex json json_object json_order json_string \
json_text json_value little_endian sha256 utf8" \
        -- "$here/reply_text" "$here/writer_replies" "$here/receipt_cases" "$here/receipt_replies"
}

# Check the arguments that both comparisons have, and build their program.
start() {
    seed=$(file "$seed")
    [ -z "$kamotsu" ] || kamotsu=$(file "$kamotsu")
    [ -z "$kasumi" ] || revision "$kasumi" "$KASUMI"
    work=$(mktemp -d "${TMPDIR:-/tmp}/services-json.XXXXXXXX")
    trap 'rm -rf "$work"' EXIT
    trap 'exit 1' HUP INT TERM
    work=$(CDPATH='' cd "$work" && pwd -P)
    seed_digest=$(digest "$seed")
    build_compare "$work/compare"
}

# Stage the checked conformance driver of the library in $work/serde_json.
stage_checked() { # MODE
    mkdir "$work/serde_json" "$work/serde_json/conformance"
    for part in . conformance; do
        cp "$library/$part/Kamotsu.toml" "$work/serde_json/$part/"
        cp -R "$library/$part/src" "$work/serde_json/$part/src"
    done
    [ "$1" = typed ] || return 0
    # The driver has no operation for a receipt. Add it before the parser's.
    main=$work/serde_json/conformance/src/main.mkt
    anchor='                        if op == 118 {'
    [ "$(grep -cF "$anchor" "$main")" = 1 ] || fail "changed conformance driver dispatch"
    awk -v anchor="$anchor" '
        index($0, anchor) == 1 { print "                        if op == 116 { op_receipt(&data[0..n], root); }" }
        { print }
        END { print "" }' "$main" > "$work/main.mkt"
    cat "$work/main.mkt" "$here/receipt.mkt" > "$main"
}

# Build the client with the legacy checked compiler and require the same lines.
compare_checked() { # MODE
    tool=$kamotsu
    tmp=$work
    . "$root/libraries/studies/prover.sh"
    kamotsu_digest=$(digest "$tool")
    stage_checked "$1"
    (cd "$work/serde_json/conformance" && isolated "$tool" --package "$work/serde_json/conformance" build)
    "$work/serde_json/conformance/target/debug/json_vectors" < "$work/records" > "$work/checked.lines"
    cmp "$work/checked.lines" "$work/client.lines" >&2 || fail "checked package and self-hosted client disagree"
    same "$tool" "$kamotsu_digest" "changed Kamotsu"
}

# Run the reference and the client on $work/documents. The lines go to
# $work/reference.lines and $work/client.lines.
run_drivers() { # MODE OPERATIONS REFERENCE_DIGEST
    "$work/compare" records "$2" "$work/documents" > "$work/records"
    sh "$here/build.sh" "$seed" "$work" "$1"
    "$work/reference" < "$work/documents" > "$work/reference.lines"
    same "$work/reference.lines" "$3" "changed service reference output"
    "$work/client" < "$work/records" > "$work/client.lines"
    [ -z "$kamotsu" ] || compare_checked "$1"
    same "$seed" "$seed_digest" "changed Makoto seed"
}

# Create the report file. An existing one stays as it is.
create_report() {
    [ -n "$report" ] || return 0
    if [ -e "$report" ] || [ -L "$report" ] || ! (set -C; cat "$work/report" > "$report"); then
        fail "cannot create $report"
    fi
}
