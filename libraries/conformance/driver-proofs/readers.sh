#!/bin/sh
# Compare the little-endian readers of the five IVM drivers with known numbers.
#   sh readers.sh LIBRARIES
# LIBRARIES is a directory made by verify.sh. BIN selects the Makoto tools.
# SANITIZE=1 adds AddressSanitizer and UndefinedBehaviorSanitizer.
set -eu
export LC_ALL=C
if [ "$#" -ne 1 ] || [ ! -d "$1" ]; then
    echo "usage: $0 LIBRARIES" >&2
    exit 2
fi
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
source=$(CDPATH='' cd "$1" && pwd -P)/ivm/conformance
. "$here/common.sh"
[ -f "$source/Kamotsu.toml" ] || fail "$source is missing."

# A program with the readers of the five drivers. It reads each number once
# with every reader and prints nothing for an incomplete record.
probe=$work/probe
mkdir -p "$probe/src"
awk '/^\[/ { skip = $0 == "[dependencies]" } skip { next }
    /^name[ \t]*=/ { print "name = \"reader_probe\""; next } { print }' \
    "$source/Kamotsu.toml" > "$probe/Kamotsu.toml"
i=0
: > "$work/reads"
: > "$work/writes"
for driver in '' /crypto /host /literals /memory; do
    # The two functions are finish_number and the reader that calls it.
    awk '/^fn finish_number\(/ { found = 1 } found && /^fn / { count++ }
        count == 3 { exit } found { print } END { if (count < 3) exit 1 }' \
        "$source$driver/src/main.mkt" > "$work/functions" ||
        fail "ivm/conformance$driver doesn't have the two reader functions."
    sed -E "s/(^|[^[:alnum:]_])finish_number\(/\1finish_$i(/g
        s/(^|[^[:alnum:]_])(read_)?number\(/\1next_$i(/g" "$work/functions" >> "$probe/src/main.mkt"
    first=
    [ "$i" -eq 0 ] || first="let first_$i = match read_byte() { Some(v) => v, None => { return 1; } };"
    cat >> "$work/reads" <<EOF
        $first
        let v_${i}_0 = match finish_$i(first_$i) { Some(v) => v, None => { return 1; } };
        let v_${i}_1 = match next_$i() { Some(v) => v, None => { return 1; } };
EOF
    for j in 0 1; do echo "        print_uint(v_${i}_$j); println();" >> "$work/writes"; done
    i=$((i + 1))
done
{
    cat <<'EOF'
fn main() -> u8
    uses io
{
    let mut remaining: usize = 100000;
    while remaining > 0
        decreases remaining
    {
        let first_0 = match read_byte() { Some(v) => v, None => { return 0; } };
EOF
    cat "$work/reads" "$work/writes"
    cat <<'EOF'
        remaining -= 1;
    }
    2
}
EOF
} >> "$probe/src/main.mkt"
build "$probe" reader

# The digests are of the bytes that Python's random and struct modules gave.
"$work/tool" readers records > "$work/records"
"$work/tool" readers answers > "$work/answers"
if [ "$(digest < "$work/records")" != 6281b2c319b6e8bb4663d0511a3602d23a4e841f6dab0ad20b9a6fdc774f17f4 ] ||
    [ "$(digest < "$work/answers")" != b5a605fbfe6c61d3168f0cf54e6dbd33c8203defca1bf43fa489a51375030baa ]; then
    fail "The records differ from the pinned ones."
fi
# check STATUS INPUT OUTPUT
check() {
    result=0
    alone "$work/reader" < "$2" > "$work/output" || result=$?
    if [ "$result" -ne "$1" ] || ! cmp "$3" "$work/output" >&2; then
        fail "Unexpected reader result for $(wc -c < "$2" | tr -d ' ') input bytes, exit $result."
    fi
}
check 0 /dev/null /dev/null
check 0 "$work/records" "$work/answers"
# One complete record of 80 bytes, then a part of another
head -c 80 "$work/records" > "$work/first"
tail -c 80 "$work/records" > "$work/last"
head -n 10 "$work/answers" > "$work/one"
cut=1
while [ "$cut" -lt 80 ]; do
    { cat "$work/first"; head -c "$cut" "$work/last"; } > "$work/cut"
    check 1 "$work/cut" "$work/one"
    cut=$((cut + 1))
done
echo "$(($(wc -c < "$work/records") / 80)) complete records matched. All 79 partial records rejected without partial output."
