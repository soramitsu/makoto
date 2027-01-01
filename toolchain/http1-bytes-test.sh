#!/bin/sh
# Exercise the original library from its package lock and independently
# exported statements. Both inputs and ordered inventories are rebound
# for each false control, so rejection cannot rely on a stale digest.
# The scope ends at h1_bytes. The other nine modules are input-bound only.
set -eu
derive=${1:?path to makoto-derive}
package=${2:?path to makoto-package}
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
library=${3:-"$here/../libraries/http1"}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-http1-proof.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
export LC_ALL=C

printf 'makoto-seed/1 sha256:c01b703f22c06e189b50c5be2699d2050fe3c2f10cadf2f614684246a3cae5be\n' > "$tmp/lock"
"$package" locked "$library" "$tmp/lock" > "$tmp/input"
"$derive" qualified "$tmp/input" "$here/http1-bytes.qualification"

reject() {
    code=0
    "$derive" qualified "$1" "$2" > "$tmp/out" 2> "$tmp/log" || code=$?
    if [ "$code" != 1 ] || [ -s "$tmp/out" ]; then
        echo "Expected a proof refusal for $3, got status $code" >&2
        exit 1
    fi
}


pin="$here/http1-bytes.qualification"
for prior in 1 2 3 4 5; do
    sed "s|statements/6|statements/$prior|" "$pin" > "$tmp/wrong"
    reject "$tmp/input" "$tmp/wrong" "profile $prior"
done
for name in main h1_head unknown; do
    sed "s/^through .*/through $name/" "$pin" > "$tmp/wrong"
    reject "$tmp/input" "$tmp/wrong" "scope $name"
done
sed 's/^count .*/count 45/' "$pin" > "$tmp/wrong"
reject "$tmp/input" "$tmp/wrong" "truncated count"

# The whole frame remains authenticated even for a scoped proof.
sed 's/const NEED_MORE: i64 = 0/const NEED_MORE: i64 = 1/' "$tmp/input" > "$tmp/changed"
reject "$tmp/changed" "$pin" "unselected source changed"
sed 's/assert same;/assert same; assert a == 122;/' "$tmp/input" > "$tmp/alternate"
cat > "$tmp/other" <<'PIN'
makoto-qualified-statements/6
through h1_bytes
input 598d775af101356664bcf944621b5b26def2a713c1fa05cb1cb4cc187a986adc
statements 4b93ec2199d5139be10268c49146490ad51b88307836783c2d12d754d6076f4b
count 47
PIN
"$derive" qualified "$tmp/alternate" "$tmp/other"
reject "$tmp/alternate" "$pin" "changed assertion"

refuse() {
    sed "$2" "$tmp/input" > "$tmp/changed"
    if cmp -s "$tmp/changed" "$tmp/input"; then
        echo "Mutation $1 made no change" >&2
        exit 1
    fi
    printf 'makoto-qualified-statements/6\nthrough h1_bytes\ninput %s\nstatements %s\ncount %s\n' "$3" "$4" "$5" > "$tmp/rebound"
    reject "$tmp/changed" "$tmp/rebound" "$1 rebound pin"
}

refuse closed_false 's/assert !short;/assert short;/' \
    2349c8064d8dfc8f41d5d9db2ef6e09678e72b3037f90230c51f92ce8102cb1a \
    2ca79df210cc435961200150648b5b69e973681850aa65ad9427c03427eb2aa1 46
refuse closed_true 's/assert same;/assert !same;/' \
    28359d39c0ee0ff22995a0e6cc252dbf53425027861237eb8af854f62c7ba22f \
    9f76f31645c10857ead501cd80e7dfd94f6eb589882db4d0f71ccfb6d1b83c49 46
refuse countdown '/^        dec(data,/s/dec(data, lo, hi - 1)/dec(data, lo, hi - 0)/' \
    cd578ce4010fa5ab317666a501ba8854508f59f09208e48be51298f2aedb5a3a \
    a7447e34817b3986a9bc887775277ff8ce8a8efc1d6cb5145ffcac96b6f27d1e 46
refuse example 's/example ascii_lower(65) == 97;/example ascii_lower(65) == 98;/' \
    9db198592f6902d2ca50d02cb3b691c69deb5027967e828649e24efd2e54c2c2 \
    16e6547a2ac13bd57ff40358f86570ae235b6fdd8ddb9c5a26ed7ee405d2e017 46
refuse old_contract 's/ensures result == lower(b);/ensures result != lower(b);/' \
    2eae43437cf032dbbb382cf3ce763d4e7542ec44594acc045437fd82069ad201 \
    6c027186d7b1895acc5e0026523e368171cc13e17d63662c30a38b1cba9a63fe 46
refuse quantified 's/lower(data\[s + j\]) == lit\[j\]/lower(data[s + j]) != lit[j]/' \
    15b31d234e19e88a26a6635edde83c4913a6ff75dfffcf8aeb9250cb79ae6be0 \
    f578e5ea097e4b05fe94c14dba054c8e7b8ceeb7b9a3ecf31b9751ef555c9430 46
refuse table 's/TCHAR\[b\] == 1/TCHAR[b + 1] == 1/' \
    e74c84aeb2774b378f9bbe264500e7f9ba3b00e688199be63d922246b88f3c4b \
    09e45b24224f4da5e8eaae678a9d9f0586a8cb899d125f8df7f67432795aa8ce 46
refuse unguarded_read '/^        dec(data,/s/data\[hi - 1\] - 48/data[hi] - 48/' \
    55c28b02025fcd6f02a70464befcf213d7fbce7d55384b52fbb7786e33df12ff \
    ffd68cb8f7854dce9cc6187f0ec957f302e51499bf8cb13182e1cb65a50a4c3b 46
echo 'HTTP/1 h1_bytes scoped proofs and mutation controls passed.'
