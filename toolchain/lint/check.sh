#!/bin/sh
# Build the linter with its test driver and compare its findings.
# usage: check.sh [COMPILER]   (default target/toolchain/makoto-seed)
#
# cases/NAME holds a package, its Core and the findings with --deny-division,
# one JSON object on each line. `kamotsu lint` of revision 48cecfbf printed
# the findings, and `makotoc emit-core` the Core. That command refuses bare,
# instances, ledger, linked, outcomes and polarity, whose Core was derived from
# a variant that it accepts and has the digest that `kamotsu lint` reports.
# OPTIMIZE and SANITIZE go to build-tool.sh.
set -eu
root=$(CDPATH='' cd "$(dirname "$0")/../.." && pwd -P)
cd "$root"
compiler=${1:-target/toolchain/makoto-seed}
OPTIMIZE=${OPTIMIZE:--O0}
export OPTIMIZE
tmp=$(mktemp -d "${TMPDIR:-/tmp}/lint-check.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "check.sh: $*" >&2; exit 1; }
sh toolchain/build-tool.sh "$compiler" toolchain/lint/main.mkt "$tmp/lint" --tests "$tmp/tests" \
    --std "bytes decimal json sha256 byte_writer little_endian hex json_value json_string utf8 json_object json_text byte_index file_args file_buffer file_snapshot path fs" \
    -- toolchain/core/wire toolchain/core/declarations toolchain/core/execution toolchain/core/specs \
    toolchain/image/image toolchain/image/core_ids toolchain/image/core_types toolchain/base/diag \
    toolchain/syntax/syn_unicode toolchain/syntax/syn_codes toolchain/syntax/syn_ast toolchain/syntax/syn_lex \
    toolchain/lint/lint toolchain/lint/lint_test
"$tmp/tests"

# compare NAME EXPECTED [OPTION]: the findings, the count and the status
compare() {
    name=$1 expected=$2
    shift 2
    status=0
    "$tmp/lint" "$@" --message-format json "$name/core.json" "$name" "$name/lib/word" > "$tmp/out" || status=$?
    lines=$(wc -l < "$expected" | tr -d ' ')
    printf '{"component":"Harae","kind":"status","message":"%s lints","schema":"makoto.kamotsu.message.v0"}\n' "$lines" |
        cat "$expected" - | cmp - "$tmp/out" || fail "$name differs $*"
    [ "$status" -eq "$((lines > 0))" ] || fail "$name has status $status"
}
count=0
for name in toolchain/lint/cases/*; do
    compare "$name" "$name/findings" --deny-division
    # Without the option only H0007 is missing.
    grep -v '"code":"H0007"' "$name/findings" > "$tmp/default" || :
    compare "$name" "$tmp/default"
    count=$((count+1))
done
[ "$count" -ge 16 ] || fail "only $count cases"
cat toolchain/lint/cases/*/findings > "$tmp/all"
for code in 1 2 3 4 5 6 7; do grep -q "\"code\":\"H000$code\"" "$tmp/all" || fail "no case for H000$code"; done

# A changed expectation is noticed, and the form for people goes to stderr.
sed 's/H0004/H0005/' toolchain/lint/cases/unused/findings > "$tmp/changed"
if (compare toolchain/lint/cases/unused "$tmp/changed") > /dev/null 2>&1; then fail "missed a changed case"; fi
"$tmp/lint" toolchain/lint/cases/quiet/core.json toolchain/lint/cases/quiet > "$tmp/out" 2> "$tmp/err" && fail "no status"
[ ! -s "$tmp/out" ] && grep -q '^warning\[H0005\]' "$tmp/err" && grep -q '^       Harae  2 lints$' "$tmp/err" ||
    fail "the form for people"

# Nothing is reported about a program that cannot be read in full.
refuse() {
    status=0
    "$tmp/lint" "$@" > "$tmp/out" 2> "$tmp/err" || status=$?
    [ "$status" -eq 2 ] && [ ! -s "$tmp/out" ] && [ -s "$tmp/err" ] || fail "accepted $*"
}
clean=toolchain/lint/cases/clean
refuse
refuse "$clean/core.json"
refuse --deny "$clean/core.json" "$clean"
refuse --message-format xml "$clean/core.json" "$clean"
refuse "$tmp/none.json" "$clean"
refuse "$clean/core.json" "$tmp"
sed 's/"public":true/"public":1/' "$clean/core.json" > "$tmp/bad.json"
refuse "$tmp/bad.json" "$clean"
echo "Harae: $count packages, $(wc -l < "$tmp/all" | tr -d ' ') findings, 7 refusals"
