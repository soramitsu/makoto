#!/bin/sh
# Compare toml_v1 with archived answers of transcriptions of the crates toml
# 0.8.23 and toml 1.1.8.
#   sh compare.sh
# BIN selects the Makoto tools. SANITIZE=1 adds AddressSanitizer and
# UndefinedBehaviorSanitizer, and leaves out one document of 70 kB.
#
# cases/documents.gz is the input of the driver. cases/answers.gz has a row for
# each document: where it comes from, why the two crates differ on it, why
# Python's tomllib differs from 0.8.23 on it, and the driver's line. A reason
# is - where they agree. cases/broken.gz has a row for each rule that was broken
# in a transcription: its name, a row of answers.gz and the wrong line there.
set -eu
export LC_ALL=C
if [ "$#" -ne 0 ]; then
    echo "usage: $0" >&2
    exit 2
fi
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
bin=${BIN:-"$here/../../../target/toolchain"}
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-toml.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if command -v sha256sum >/dev/null 2>&1; then sum=sha256sum; else sum='shasum -a 256'; fi
unpack() { # NAME DIGEST
    gzip -dc "$here/cases/$1.gz" > "$work/$1"
    if [ "$($sum < "$work/$1" | cut -d ' ' -f 1)" != "$2" ]; then
        echo "cases/$1.gz does not have the pinned digest." >&2
        exit 1
    fi
}
unpack documents 15aaaa9647041a1719be351ee8d0c5b9c3f4f77a819733e296bf61d0b1079c8e
unpack answers bf9447b3afd655a4b99957b632163bba1c91d93e9f0a1545e528b6902c581444
unpack broken 0df140494e380922a5a1eef1de316eaedeeccb56e34069db320fea1b63fff820
rows=11310
rules=34
# With the sanitizers this document, a float of 70 000 digits, takes hours.
# Both crates accept it. One broken rule belongs to it.
if [ "${SANITIZE:-0}" = 1 ]; then
    rows=11309
    rules=33
    mv "$work/documents" "$work/all"
    { head -c 59990 "$work/all"; tail -c +130019 "$work/all"; } > "$work/documents"
    mv "$work/answers" "$work/all"
    sed 2039d "$work/all" > "$work/answers"
    mv "$work/broken" "$work/all"
    awk -F '\t' -v OFS='\t' '$2 != 2039 { if ($2 > 2039) $2--; print }' "$work/all" > "$work/broken"
fi

# Compare the lines in a file with the answers and count the rows by reason.
compare() { # LINES
    paste "$work/answers" "$1" | awk -F '\t' -v rows="$rows" '
        function side(text) { return text ~ /^=/ ? "ok" : text ~ /^!/ ? "err" : "refused" }
        NF != 5 || $4 != $5 {
            bad++
            if (bad <= 40) print "9\trow " NR " (" $1 "): expected " substr($4, 1, 700) ", got " substr($5, 1, 700)
            next
        }
        {
            split($4, part, " ")
            count["1 from " $1]++
            count["2 0.8.23 " side(part[1]) ", 1.1.8 " side(part[2]) ", residual " part[3]]++
            if ($2 != "-") count["3 residual: " $2]++
            if ($3 != "-") count["4 tomllib: " $3]++
        }
        END {
            if (NR != rows) bad++
            if (!bad) for (name in count) printf "%s\t%6d  %s\n", name, count[name], substr(name, 3)
            printf "9\t%d documents, %d differences\n", NR, bad
            exit bad > 0
        }' > "$work/report" || { cut -f 2- "$work/report"; return 1; }
    sort "$work/report" | cut -f 2-
}
set -- -std=c11 -O2 -Werror=return-type
if [ "${SANITIZE:-0}" = 1 ]; then
    set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
fi
for build in build build-checked; do
    "$bin/makoto-package" "$build" "$here" > "$work/driver.c"
    "${CC:-cc}" "$@" "$work/driver.c" -o "$work/driver"
    "$work/driver" < "$work/documents" > "$work/lines"
    echo "$build:"
    compare "$work/lines"
done

# The line of a transcription with a broken rule must not pass.
awk -F '\t' -v wanted="$rules" '
    FNR == NR { row[FNR] = $2; wrong[FNR] = $3; rules = FNR; next }
    { for (i = 1; i <= rules; i++) if (row[i] == FNR && wrong[i] != $0) reported++ }
    END {
        print reported + 0 " of " rules " broken rules reported"
        exit rules != wanted || reported != rules
    }' "$work/broken" "$work/lines"
# Nor may a changed or a missing line.
for change in '100s/^/=/' '$d'; do
    sed "$change" "$work/lines" > "$work/changed"
    if compare "$work/changed" > /dev/null; then
        echo "A wrong line passed: $change" >&2
        exit 1
    fi
done
# The driver refuses a cut record.
dd if="$work/documents" of="$work/changed" bs="$(($(wc -c < "$work/documents") - 1))" count=1 2> /dev/null
result=0
"$work/driver" < "$work/changed" > /dev/null || result=$?
if [ "$result" -ne 1 ]; then
    echo "The driver ended with status $result on a cut record." >&2
    exit 1
fi
echo "A changed line, a missing line and a cut record were refused."
