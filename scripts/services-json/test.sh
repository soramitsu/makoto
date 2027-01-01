#!/bin/sh
# Test the two services JSON comparisons and what they refuse. No service
# repository is needed.
#   test.sh [SEED]
# SEED is the self-hosted compiler (target/toolchain/makoto-seed). SANITIZE=1
# adds AddressSanitizer and UndefinedBehaviorSanitizer.
set -eu
export LC_ALL=C
[ "$#" -le 1 ] || { echo "usage: test.sh [SEED]" >&2; exit 2; }
root=$(CDPATH='' cd "$(dirname "$0")/../.." && pwd -P)
. "$root/scripts/services-json/drivers.sh"
seed=$(file "${1:-$seed}")
tmp=$(mktemp -d "${TMPDIR:-/tmp}/services-json-test.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
checks=0
# expect STATUS TEXT COMMAND...  The command ends with STATUS and names TEXT.
expect() {
    wanted=$1
    text=$2
    shift 2
    status=0
    "$@" > "$tmp/out" 2> "$tmp/err" || status=$?
    if [ "$status" != "$wanted" ] || ! cat "$tmp/out" "$tmp/err" | grep -qF -- "$text"; then
        echo "expected status $wanted and \"$text\", got status $status from: $*" >&2
        cat "$tmp/out" "$tmp/err" >&2
        exit 1
    fi
    checks=$((checks + 1))
}

# The references, and the comparison with its unit tests.
mkdir "$tmp/tests" "$tmp/generic" "$tmp/typed"
sh "$here/build.sh" "$seed" "$tmp/tests" tests
build_compare "$tmp/compare" --tests "$tmp/compare.tests"
"$tmp/compare.tests"

# Wrong commands end before anything is built.
generic=$root/scripts/check-services-json.sh
typed=$root/scripts/check-services-json-receipt.sh
for script in "$generic" "$typed"; do
    expect 0 "usage: " sh "$script" --help
    expect 2 "usage: " sh "$script" --unknown
    expect 2 "usage: " sh "$script" extra
    expect 2 "usage: " sh "$script" --seed
    expect 2 "usage: " sh "$script" --report ""
    expect 1 "no file $tmp/absent" sh "$script" --seed "$tmp/absent"
    expect 1 "no file $tmp/absent" sh "$script" --seed "$seed" --kamotsu "$tmp/absent"
    expect 1 "no revision $KASUMI in $tmp/absent" sh "$script" --seed "$seed" --kasumi "$tmp/absent"
done
expect 1 "no revision $NIUE in $tmp/absent" sh "$generic" --seed "$seed" --niue-payments "$tmp/absent"
expect 2 "usage: " sh "$typed" --niue-payments "$tmp/absent" --fixture "$tmp/absent"
expect 2 "usage: " sh "$typed" --require-parity
expect 1 "no file $tmp/absent" sh "$typed" --seed "$seed" --fixture "$tmp/absent"
for command in "" unknown documents "cases a b" "records v" "generic a" "typed a"; do
    # shellcheck disable=SC2086
    expect 2 "usage: " "$tmp/compare" $command
done

# A pin and an existing report.
echo pinned > "$tmp/file"
(same "$tmp/file" "$(digest "$tmp/file")" "changed file")
if (same "$tmp/file" "$(digest "$here/labels.txt")" "changed file") 2> /dev/null; then fail "A wrong digest passed."; fi
work=$tmp
echo new > "$tmp/report"
for report in "$tmp/file" "$tmp/link"; do
    [ -e "$report" ] || ln -s "$tmp/absent" "$report"
    if (create_report) 2> /dev/null; then fail "An existing report was replaced."; fi
done
if [ "$(cat "$tmp/file")" != pinned ] || [ -e "$tmp/absent" ]; then fail "An existing report was changed."; fi
report=$tmp/created
(create_report)
cmp "$tmp/report" "$tmp/created"

# Damaged copies of the lines in a file.
damage() { # NAME
    sed '$d' "$tmp/$1" > "$tmp/missing"
    sed '$p' "$tmp/$1" > "$tmp/extra"
    sed '1s/$/ /' "$tmp/$1" > "$tmp/first"
    sed '$s/^/x/' "$tmp/$1" > "$tmp/last"
    sed '1h;1d;$G' "$tmp/$1" > "$tmp/order"
    : > "$tmp/empty"
    # The last line has no end.
    size=$(wc -c < "$tmp/$1")
    dd if="$tmp/$1" of="$tmp/cut" bs="$((size - 1))" count=1 2> /dev/null
}

# The generic comparison on the archived documents.
gzip -dc "$library/conformance/cases/main.records.gz" > "$tmp/corpus"
"$tmp/compare" documents "$tmp/corpus" > "$tmp/documents"
"$tmp/compare" records vcr "$tmp/documents" > "$tmp/records"
sh "$here/build.sh" "$seed" "$tmp/generic" generic
"$tmp/generic/reference" < "$tmp/documents" > "$tmp/reference.lines"
"$tmp/generic/client" < "$tmp/records" > "$tmp/client.lines"
compare_generic() { # DOCUMENTS LABELS REFERENCE CLIENT
    rm -f "$tmp/result"
    "$tmp/compare" generic "$1" "$2" "$3" "$4" "$tmp/result" inputs kasumi niue reference seed
}
expect 0 "266 differences on 146 documents" compare_generic "$tmp/documents" "$here/labels.txt" "$tmp/reference.lines" "$tmp/client.lines"
expect 1 "cannot create $tmp/result" "$tmp/compare" generic "$tmp/documents" "$here/labels.txt" "$tmp/reference.lines" \
    "$tmp/client.lines" "$tmp/result" inputs kasumi niue reference seed
damage reference.lines
for name in missing extra first last order empty cut; do
    expect 1 "" compare_generic "$tmp/documents" "$here/labels.txt" "$tmp/$name" "$tmp/client.lines"
done
damage client.lines
for name in missing extra first last order empty cut; do
    expect 1 "" compare_generic "$tmp/documents" "$here/labels.txt" "$tmp/reference.lines" "$tmp/$name"
done
sed '$d' "$here/labels.txt" > "$tmp/fewer"
expect 1 "changed corpus" compare_generic "$tmp/documents" "$tmp/fewer" "$tmp/reference.lines" "$tmp/client.lines"
for name in documents corpus; do
    size=$(wc -c < "$tmp/$name")
    dd if="$tmp/$name" of="$tmp/$name.cut" bs="$((size - 1))" count=1 2> /dev/null
done
expect 1 "changed corpus" compare_generic "$tmp/documents.cut" "$here/labels.txt" "$tmp/reference.lines" "$tmp/client.lines"
expect 1 "malformed corpus records" "$tmp/compare" documents "$tmp/corpus.cut"
expect 1 "malformed documents" "$tmp/compare" records v "$tmp/documents.cut"
expect 1 "cannot read $tmp/absent" "$tmp/compare" documents "$tmp/absent"

# The typed comparison on a made-up receipt with the members of the historical
# one. Its cases have other digests than the pinned ones.
printf '%s' '{"payload":{"schema":"made-up/1","nonce_hex":"00ff","verifier_public_key_hex":"01","verifier_origin":"https://example.org","network_id":"none","genesis_hash_hex":"02","policy_chain_genesis_hash_hex":"03","checkpoint_height":41,"checkpoint_context_id_hex":"05","trusted_checkpoint_sha256_hex":"06","ledger_finalised_height":42,"ledger_context_id_hex":"08","ledger_block_hash_hex":"09","full_checkpoint_sha256_hex":"0a","proof_evidence_sha256_hex":"0b","projection_sha256_hex":"0c","policy_version":3,"policy_hash_hex":"0e","issued_at_ms":1700000000000,"expires_at_ms":1700000060000},"signature_b64":"bm9uZQ=="}' > "$tmp/receipt.json"
"$tmp/compare" cases "$tmp/receipt.json" > "$tmp/receipts"
"$tmp/compare" records t "$tmp/receipts" > "$tmp/receipt.records"
sh "$here/build.sh" "$seed" "$tmp/typed" typed
"$tmp/typed/reference" < "$tmp/receipts" > "$tmp/reference.lines"
"$tmp/typed/client" < "$tmp/receipt.records" > "$tmp/client.lines"
compare_typed() { # RECEIPT REFERENCE CLIENT
    rm -f "$tmp/result"
    "$tmp/compare" typed "$1" "$2" "$3" "$tmp/result" inputs kasumi niue reference fixture seed
}
expect 0 "typed Niue receipts: 150 agree, 18 canonical payloads, 122 reader refusals, 10 writer range refusals" \
    compare_typed "$tmp/receipt.json" "$tmp/reference.lines" "$tmp/client.lines"
for part in reference client; do
    damage "$part.lines"
    for name in missing extra first last order empty cut; do
        if [ "$part" = reference ]; then set -- "$tmp/$name" "$tmp/client.lines"; else set -- "$tmp/reference.lines" "$tmp/$name"; fi
        expect 1 "" compare_typed "$tmp/receipt.json" "$@"
    done
done
sed 's/,"policy_version":3//' "$tmp/receipt.json" > "$tmp/fewer.json"
sed 's/"network_id":/"network_id": /' "$tmp/receipt.json" > "$tmp/spaced.json"
sed 's/"nonce_hex"/"schema"/' "$tmp/receipt.json" > "$tmp/twice.json"
echo '{}' > "$tmp/other.json"
for name in fewer spaced twice other; do
    expect 1 "unexpected receipt layout" "$tmp/compare" cases "$tmp/$name.json"
done
expect 1 "changed Niue receipt fixture" sh "$typed" --seed "$seed" --fixture "$tmp/receipt.json"

# The whole generic comparison, with an existing report and the parity gate.
expect 1 "cannot create $tmp/file" sh "$generic" --seed "$seed" --report "$tmp/file"
expect 1 "canonical writer parity remains open" sh "$generic" --seed "$seed" --require-parity
echo "Services JSON: $checks commands ended as expected."
